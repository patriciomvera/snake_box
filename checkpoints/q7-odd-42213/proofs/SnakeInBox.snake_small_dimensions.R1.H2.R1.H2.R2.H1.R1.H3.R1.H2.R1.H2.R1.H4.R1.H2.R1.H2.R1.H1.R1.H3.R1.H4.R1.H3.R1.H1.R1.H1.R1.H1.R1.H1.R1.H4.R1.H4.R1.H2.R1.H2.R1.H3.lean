import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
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
private def s2753081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436636262) (lf 57349) (lf 57349)) (lf 8486322024707362447522) (lf 1794243) (lf 67076786634802)) (node (lf 11342520455) (lf 7449485359) (lf 46734814781461) (lf 3293463)) (node (lf 117110136283283) (lf 101717107974313) (lf 1008927827197329564) (lf 3277151)) (node (lf 1318945) (lf 4026925088) (lf 129757741613220) (lf 1335363))) (node (node (node (lf 1597587) (lf 139652204838996) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 8707854109071898083468) (lf 1007675)) (node (lf 918828892453707908) (lf 3288719401) (lf 51682885648454) (lf 3195179)) (node (lf 14429642899) (lf 4501284810151336230938) (lf 15101321435) (lf 3244399)) (node (lf 319523) (lf 15369674949) (lf 66527500755045) (lf 16644333688))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 483375) (lf 13893165199) (lf 69827176546398)) (node (lf 7674638247921714299016) (lf 3557187603) (lf 6241869907) (lf 3309887)) (node (lf 1270064576834265106) (lf 499757) (lf 53332622835744) (lf 117657408552976)) (node (lf 99517413531813) (lf 15503909063) (lf 13429720636300764741676) (lf 100067638165556))) (node (node (lf 10134610055) (lf 7315267629) (lf 14027432081) (lf 3293443)) (node (lf 1220629) (lf 103366442524820) (lf 6510321749) (lf 3260747)) (node (lf 121506572181645) (lf 11732696719070832541742) (lf 57731139264549) (lf 117658213859356)) (node (lf 56627600613383) (lf 118761216049288) (lf 17248936173) (lf 123157516910646)))) (node (node (node (node (lf 155655) (lf 1925315) (lf 155655) (lf 155655)) (lf 1384489) (lf 5436448837) (lf 2039991)) (node (lf 11342585993) (lf 4228243471) (lf 46734747664404) (lf 3178789)) (node (lf 117110136283269) (lf 101717040857256) (lf 53332690034775) (lf 3228003)) (node (lf 2214830097) (lf 680003) (lf 57731273252903) (lf 14362001443))) (node (node (node (lf 1409359877) (lf 14362173526) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 7449747535) (lf 8255283293)) (node (lf 13892722831) (lf 3288670225) (lf 999917878962077846) (lf 3326251)) (node (lf 963870385950048390) (lf 104466222637210) (lf 140202833862863) (lf 3252619)) (node (lf 1368227) (lf 125908377182341) (lf 1621353597059760168) (lf 100066832859176))) (node (node (node (lf 13221798021) (lf 15772467302) (lf 13221798021) (lf 13221798021)) (lf 1433773) (lf 53331750412305) (lf 1153061708313116862)) (node (lf 1204243) (lf 92484965266054652776169490) (lf 8255168603) (lf 3227973)) (node (lf 120407060603027) (lf 4094074909) (lf 141302345474209) (lf 9664552976)) (node (lf 99517413499013) (lf 127008023044231) (lf 1067481769849749676) (lf 117659824472116))) (node (node (lf 13355901063) (lf 11879686309) (lf 1843409) (lf 3178761)) (node (lf 46732801122323) (lf 34638307680279) (lf 6510321693) (lf 3211601)) (node (lf 8117414157133615939724) (lf 17114325175) (lf 59930430971973) (lf 10469859356)) (node (lf 88858040197222780681601030) (lf 745551) (lf 140753462198480) (lf 15772074038)))) (node (node (node (node (lf 9518817198302440767492) (lf 17047249022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 26940786663433) (lf 7315497029) (lf 1892567)) (node (lf 9887797121270329483268) (lf 12819243183) (lf 121510330671253) (lf 3309861)) (node (lf 5838659603) (lf 1531963) (lf 69825498701903) (lf 3342697)) (node (lf 794657) (lf 1613893) (lf 61029808136231) (lf 15301640227))) (node (node (node (lf 2483200005) (lf 125359358771296) (lf 2483200005) (lf 2483200005)) (lf 828759099802173604) (lf 7449862223) (lf 8188166236)) (node (lf 1187857) (lf 11879702673) (lf 136904298930391) (lf 3162419)) (node (lf 2214764553) (lf 499771) (lf 17114587355) (lf 9663963152)) (node (lf 29139809902597) (lf 47834057990151) (lf 909419) (lf 117659019165736))) (node (node (node (lf 2617319431) (lf 16644923512) (lf 2617319431) (lf 2617319431)) (lf 1532079) (lf 15101206735) (lf 17249018081)) (node (lf 1812127763) (lf 32988906012708) (lf 14967070875) (lf 3162439)) (node (lf 981886983818403986) (lf 1564735) (lf 9445746397716005126304) (lf 10469269532)) (node (lf 8412490009117514285188) (lf 14027382921) (lf 13503516619794991923246) (lf 12080472116))) (node (node (lf 1140924423) (lf 12684992677) (lf 5839167571) (lf 3244301)) (node (lf 3556941829) (lf 30239925518358) (lf 105180088500219139439820828) (lf 3162451)) (node (lf 12819062927) (lf 4228358177) (lf 486445941139456036) (lf 11274616867)) (node (lf 96218610196615) (lf 12175328519692063703106) (lf 140753461969072) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 126458065109076) (lf 1204359) (lf 1204359)) (lf 468400752277372964) (lf 15906480325) (lf 17249018041)) (node (lf 112711552868493) (lf 16040452263) (lf 120960574849172) (lf 3260711)) (node (lf 47832446984211) (lf 4228341811) (lf 12913288357932669026382) (lf 3309933)) (node (lf 15100813457) (lf 11953868503918561476612) (lf 468430992672604198) (lf 1925155))) (node (node (node (lf 10000343173) (lf 136354475212896) (lf 10000343173) (lf 10000343173)) (lf 828759099802157192) (lf 16040730831) (lf 2089087)) (node (lf 97316511015053) (lf 11879653521) (lf 16711950553) (lf 3309875)) (node (lf 2147663880) (lf 4094074925) (lf 1843297) (lf 100065222246416)) (node (lf 55528894275589) (lf 12027736546106338197510) (lf 1958123) (lf 11275165736))) (node (node (lf 4765048839) (lf 1053944579064430754) (lf 123709085573265) (lf 3195139)) (node (lf 10134659219) (lf 101716973625493) (lf 6510321755) (lf 3342663)) (node (lf 88521223397525) (lf 8523341879) (lf 106993846205060452603936802) (lf 100066027552796)) (node (lf 30239724216359) (lf 972891882010476680) (lf 17114718415) (lf 12214362166))) (node (node (lf 2751602697) (lf 8707709976289488437388) (lf 5839151123) (lf 3293461)) (node (lf 46732801122309) (lf 12416639127) (lf 123709890928845) (lf 3342685)) (node (lf 999903581619568790) (lf 4161241136) (lf 15839568068) (lf 12214255651)) (node (lf 127004935774343) (lf 1925325) (lf 1007667) (lf 15033983072))))) (node (node (node (node (node (lf 155653) (lf 876611) (lf 155653) (lf 155653)) (lf 8486285992611741450374) (lf 1925339) (lf 2089209)) (node (lf 92918464454789) (lf 4228243495) (lf 51132995510293) (lf 3162395)) (node (lf 99516339626117) (lf 136901614297269) (lf 1008927827197264028) (lf 3293535)) (node (lf 2214830097) (lf 1597507) (lf 1892455) (lf 1597603))) (node (node (node (lf 873787397950718084) (lf 123159664394326) (lf 873787397950718084) (lf 873787397950718084)) (lf 101716705222823) (lf 1695823) (lf 8523833435)) (node (lf 1216014783430647814) (lf 3288719377) (lf 51682885648406) (lf 3244331)) (node (lf 12282159239) (lf 12819341499) (lf 123710025162959) (lf 3285391)) (node (lf 417827) (lf 14295801989) (lf 57731273498665) (lf 17046683683))) (node (node (node (lf 13221601413) (lf 136354743648356) (lf 13221601413) (lf 13221601413)) (lf 876591) (lf 16040845519) (lf 69827176546366)) (node (lf 7674638256168252850316) (lf 3959873587) (lf 8255152219) (lf 3350935)) (node (lf 10537361555) (lf 499741) (lf 53332488618016) (lf 123154966773776)) (node (lf 125905692598437) (lf 14430036103) (lf 15906676941) (lf 12080144436))) (node (node (lf 11208351879) (lf 4094009381) (lf 15101206733) (lf 3318163)) (node (lf 1946329107) (lf 101167217803412) (lf 53332555767837) (lf 3293515)) (node (lf 6936696433977169445004) (lf 12819325111) (lf 59930162520133) (lf 123155772080156)) (node (lf 30239724199943) (lf 647245) (lf 17248919729) (lf 125356540198966)))) (node (node (node (node (lf 286727) (lf 16643981379) (lf 286727) (lf 286727)) (lf 26940786663461) (lf 6241787981) (lf 2089191)) (node (lf 756683911430455428) (lf 7449600047) (lf 414377900465750036) (lf 3195173)) (node (lf 810733704834072708) (lf 136351858475188) (lf 69825498701915) (lf 3342691)) (node (lf 6509830173) (lf 811075) (lf 61029808365639) (lf 14362632278))) (node (node (node (lf 2483101701) (lf 15772336214) (lf 2483101701) (lf 2483101701)) (lf 101716168319113) (lf 6375989319) (lf 8255283261)) (node (lf 11745222791) (lf 11215841098488869093392) (lf 123709622509781) (lf 3178801)) (node (lf 2214780949) (lf 1548349) (lf 15101321423) (lf 3187075)) (node (lf 1351717) (lf 8412670172895966150788) (lf 1621361843598311464) (lf 11274838056))) (node (node (node (lf 7231862348606289805445) (lf 136354877866086) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1417379) (lf 53331750395921) (lf 17249067257)) (node (lf 1543675923) (lf 1482805) (lf 4501428942933745877018) (lf 3260741)) (node (lf 120409073885339) (lf 103916399665309) (lf 9445746397716005191888) (lf 15771762704)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 1957999) (lf 123157382692916))) (node (node (lf 13356032135) (lf 12685025453) (lf 15101206673) (lf 3227913)) (node (lf 1946329093) (lf 34638307581975) (lf 6241820749) (lf 3244369)) (node (lf 8117414157133615890572) (lf 17114325167) (lf 57731139018789) (lf 15771861020)) (node (lf 88859811084653856798556166) (lf 876623) (lf 140753462198448) (lf 136351656640566)))) (node (node (node (node (lf 1106053) (lf 117661971955796) (lf 1106053) (lf 1106053)) (lf 57727112241161) (lf 7315628109) (lf 1892535)) (node (lf 86321394720901) (lf 16040468655) (lf 120960776315076) (lf 3326245)) (node (lf 3691175943) (lf 4228358203) (lf 69825364451415) (lf 3178861)) (node (lf 6509830161) (lf 55531042086981) (lf 495453140528414790) (lf 15302156388))) (node (node (node (lf 4630683653) (lf 126458870415456) (lf 4630683653) (lf 4630683653)) (lf 792726454291169416) (lf 7449731087) (lf 8188166204)) (node (lf 26939175837705) (lf 97318390276241) (lf 15101272277) (lf 3195187)) (node (lf 17593662603272) (lf 33539064504349) (lf 14967038159) (lf 10939924496)) (node (lf 55528894308389) (lf 56630151012359) (lf 876643) (lf 123156577386536))) (node (node (node (lf 4764803079) (lf 17046683755) (lf 4764803079) (lf 4764803079)) (lf 1925295) (lf 1712335) (lf 141304291852512)) (node (lf 3422740499) (lf 32988906012692) (lf 122060556427418) (lf 3211591)) (node (lf 1286173) (lf 4228341815) (lf 9445746397715736690848) (lf 10940022812)) (node (lf 8412526037914533249156) (lf 14564237449) (lf 13503584176538449985582) (lf 15772057652))) (node (node (lf 2751537159) (lf 11611185293) (lf 6107603027) (lf 3293455)) (node (lf 5704425477) (lf 34088551759894) (lf 123709890978005) (lf 3277139)) (node (lf 14966546575) (lf 4228259873) (lf 468429893160960036) (lf 11275624488)) (node (lf 127005338443943) (lf 1695949) (lf 140753327751344) (lf 14362001475)))) (node (node (node (node (lf 1335431) (lf 14227955796) (lf 1335431) (lf 1335431)) (lf 468396903785332744) (lf 13758931085) (lf 140754200232120)) (node (lf 95118293049477) (lf 12819226767) (lf 990910679573102740) (lf 3309863)) (node (lf 47832446984199) (lf 4228341787) (lf 12913288357382577635406) (lf 3342701)) (node (lf 123705863938193) (lf 11953940561512599404548) (lf 495453140528185382) (lf 1335403))) (node (node (node (lf 11074084997) (lf 139653010145376) (lf 11074084997) (lf 11074084997)) (lf 385069) (lf 14027448463) (lf 69827243663455)) (node (lf 97316511015049) (lf 797232803100295312) (lf 1117015867454570708) (lf 3326259)) (node (lf 2147647496) (lf 4094074909) (lf 53332690051105) (lf 9664225296)) (node (lf 88253503491431971867082756) (lf 14430101703) (lf 1941613) (lf 15771959336))) (node (node (lf 10134560903) (lf 1417261) (lf 14027448465) (lf 3227907)) (node (lf 10403094675) (lf 103915996881045) (lf 6241869909) (lf 3162443)) (node (lf 86322065875085) (lf 8523341871) (lf 1876069) (lf 10469531676)) (node (lf 56628003282983) (lf 114362498449544) (lf 17114718383) (lf 13087719478))) (node (node (lf 9740061023700435124228) (lf 1433647) (lf 102157552558725185994768402) (lf 3326229)) (node (lf 83418980840616371454885892) (lf 12819292327) (lf 123709890928797) (lf 3162463)) (node (lf 999903581619568782) (lf 4161241120) (lf 15839568036) (lf 12215148598)) (node (lf 100617059360903) (lf 1695939) (lf 811091) (lf 15301640259))))) (node (node (node (node (node (lf 286725) (lf 1925187) (lf 286725) (lf 286725)) (lf 8486322021408760414342) (lf 1053962173398220994) (lf 2040039)) (node (lf 9731907717) (lf 3154436111) (lf 50583239802948) (lf 3293467)) (node (lf 117108525670533) (lf 136901614297257) (lf 1008927826794610844) (lf 3318163)) (node (lf 270365) (lf 565315) (lf 57731273482311) (lf 14227767331))) (node (node (node (lf 1089541) (lf 125358687682646) (lf 1089541) (lf 1089541)) (lf 97318121824393) (lf 5436465223) (lf 8523833403)) (node (lf 9731956871) (lf 3288703017) (lf 47834259308566) (lf 3260715)) (node (lf 14429642887) (lf 12685107355) (lf 140202833862871) (lf 3309935)) (node (lf 811043) (lf 15369543813) (lf 66527500754985) (lf 17046986878))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 876603) (lf 8781650092566125265038) (lf 69827176415294)) (node (lf 7674638256168252850312) (lf 3691405331) (lf 6241869851) (lf 3178821)) (node (lf 12550643867) (lf 33538661785629) (lf 141302345490649) (lf 125353990062096)) (node (lf 99517145063557) (lf 15503777927) (lf 15906676909) (lf 13087703092))) (node (node (lf 13355835527) (lf 7315234853) (lf 123709085556881) (lf 3326211)) (node (lf 3556941843) (lf 103366241058964) (lf 6510321741) (lf 3342667)) (node (lf 8117288054694580748428) (lf 17114325179) (lf 59930162520101) (lf 125354795368476)) (node (lf 56628540203047) (lf 745549) (lf 15906513073) (lf 126456051843126)))) (node (node (node (node (lf 548871) (lf 16644595832) (lf 548871) (lf 548871)) (lf 22542605918217) (lf 7315529805) (lf 2089175)) (node (lf 15944059559941) (lf 4058562945784431820814) (lf 50583239688212) (lf 3227941)) (node (lf 1237015) (lf 136351858475176) (lf 53332690001999) (lf 3211625)) (node (lf 270353) (lf 1614019) (lf 61029808365607) (lf 15033172003))) (node (node (node (lf 4630585349) (lf 136353804124246) (lf 4630585349) (lf 4630585349)) (lf 101716705222793) (lf 7449731143) (lf 8255152189)) (node (lf 13892706439) (lf 97318524493969) (lf 14564384981) (lf 3211569)) (node (lf 1543675913) (lf 4094124085) (lf 17114603743) (lf 3219847)) (node (lf 29140078370853) (lf 1630279) (lf 1925227) (lf 13087604776))) (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 1513262256791076940) (lf 141304358969569)) (node (lf 3422724115) (lf 33538661834789) (lf 14967087323) (lf 3293509)) (node (lf 12550627475) (lf 103915996946589) (lf 8302034753247350751392) (lf 136349106503696)) (node (lf 125906229436549) (lf 14027382981) (lf 69826438291535) (lf 125356405981236))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 1712273) (lf 3293449)) (node (lf 3557007381) (lf 34088551858214) (lf 6241820701) (lf 3260753)) (node (lf 14966595727) (lf 1144019321196298414) (lf 59930162274341) (lf 136349911810076)) (node (lf 88859811120685952352403462) (lf 745539) (lf 130857723101360) (lf 139650191573046)))) (node (node (node (node (lf 1335429) (lf 123159530176596) (lf 1335429) (lf 1335429)) (lf 26940786647049) (lf 14027432133) (lf 1761463)) (node (lf 95118293082253) (lf 12819226791) (lf 120960776315028) (lf 3211559)) (node (lf 5838659591) (lf 4094124083) (lf 69825364418639) (lf 3195245)) (node (lf 10805813393) (lf 46734412128261) (lf 495453140528414758) (lf 15435874339))) (node (node (node (lf 4630814725) (lf 15033262176) (lf 4630814725) (lf 4630814725)) (lf 828755251310133384) (lf 4058707078566841466894) (lf 8188035132)) (node (lf 44533509398537) (lf 11879686313) (lf 136904298930389) (lf 3227955)) (node (lf 2147663892) (lf 4094124085) (lf 17114587343) (lf 92368640737296)) (node (lf 55528088969221) (lf 56630687883271) (lf 1007723) (lf 125355600674856))) (node (node (node (lf 2617434119) (lf 17047576702) (lf 2617434119) (lf 2617434119)) (lf 1532067) (lf 14027448465) (lf 3162371)) (node (lf 5570224147) (lf 29140413874196) (lf 1810525) (lf 3227975)) (node (lf 2213753419977885646860) (lf 8523341883) (lf 9445746396616225063072) (lf 92369446043676)) (node (lf 8412526040113556504708) (lf 14564335753) (lf 17114718439) (lf 136351522422836))) (node (node (lf 1140924421) (lf 15906218149) (lf 5704933395) (lf 3178773)) (node (lf 5704687637) (lf 105015777091735) (lf 123709890977949) (lf 3178845)) (node (lf 855771900466610318) (lf 4094042145) (lf 486444291670442020) (lf 12080021539)) (node (lf 100616656707719) (lf 1679555) (lf 1007715) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 15772319828) (lf 1597575) (lf 1597575)) (lf 468400752277372936) (lf 15906611405) (lf 1040507)) (node (lf 112711552966797) (lf 8781505959783715618958) (lf 1761367) (lf 3326247)) (node (lf 10256777044238822162438) (lf 8254906427) (lf 123710025195735) (lf 3162479)) (node (lf 1335331) (lf 14295867589) (lf 495452590436827174) (lf 1925283))) (node (node (node (lf 13221568645) (lf 126459138850916) (lf 13221568645) (lf 13221568645)) (lf 483373) (lf 14966972615) (lf 69827243532351)) (node (lf 97317584773257) (lf 3691421747) (lf 1794139) (lf 3211583)) (node (lf 1270064574820999186) (lf 499765) (lf 53332622934096) (lf 13087408144)) (node (lf 88255274378863047984037892) (lf 15503843527) (lf 7315693645) (lf 136350717116456))) (node (node (lf 11208302727) (lf 3288703013) (lf 15101206733) (lf 3252619)) (node (lf 10403111059) (lf 846777897163456660) (lf 6241869853) (lf 3195211)) (node (lf 103914386186381) (lf 69823216705591) (lf 59930430972003) (lf 13087506460)) (node (lf 30239321546759) (lf 118760544960648) (lf 16040714415) (lf 116560447045686))) (node (node (lf 92918464454791) (lf 3288719399) (lf 1744981) (lf 3227927)) (node (lf 99516339626131) (lf 12282290327) (lf 123709890863261) (lf 3211615)) (node (lf 999903581619536014) (lf 34088887386144) (lf 129757741613220) (lf 548899)) (node (lf 127005875298439) (lf 1794255) (lf 811059) (lf 15302418532))))) (node (node (node (node (node (lf 548869) (lf 1597547) (lf 548869) (lf 548869)) (lf 8486322024707295297670) (lf 1679437) (lf 2040023)) (node (lf 11342520453) (lf 7449468967) (lf 50583239802900) (lf 3326235)) (node (lf 117110136348821) (lf 136901614280873) (lf 1826911) (lf 3342687)) (node (lf 6509830173) (lf 581699) (lf 61029942616135) (lf 14228414548))) (node (node (node (lf 872488965) (lf 126458199326806) (lf 872488965) (lf 872488965)) (lf 101716705222821) (lf 6376005711) (lf 8255135803)) (node (lf 11745239183) (lf 3288702993) (lf 51682885550102) (lf 3309867)) (node (lf 14429905047) (lf 12819325083) (lf 15101321431) (lf 3342703)) (node (lf 1351843) (lf 125908377247941) (lf 66527500738601) (lf 98967321215016))) (node (node (node (lf 13221666949) (lf 15435915366) (lf 13221666949) (lf 13221666949)) (lf 10994736881380318609442) (lf 1712209) (lf 69826371108926)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 6376087635) (lf 3195205)) (node (lf 14698127515) (lf 4094074925) (lf 141302345474265) (lf 126453501706256)) (node (lf 125906229469349) (lf 118211393151111) (lf 15906480301) (lf 116560312827956))) (node (node (lf 11208417415) (lf 7315365933) (lf 14027432081) (lf 3350935)) (node (lf 5704425491) (lf 1499191) (lf 53332555702301) (lf 3178833)) (node (lf 8117414157133615939732) (lf 12819292335) (lf 55531981545509) (lf 126454307012636)) (node (lf 56628540137479) (lf 647235) (lf 17248690353) (lf 12214689846)))) (node (node (node (node (lf 548883) (lf 17046683715) (lf 548883) (lf 548883)) (lf 57727112241189) (lf 6241755205) (lf 2089143)) (node (lf 42333143965709) (lf 11879702695) (lf 121510599237781) (lf 3260709)) (node (lf 3691175955) (lf 136351858458792) (lf 69825498701911) (lf 3228009)) (node (lf 6509830161) (lf 1630403) (lf 56631493189671) (lf 15033720928))) (node (node (node (lf 1409392645) (lf 139652339056726) (lf 1409392645) (lf 1409392645)) (lf 6789194545579406164104) (lf 5302181903) (lf 7315628093)) (node (lf 13892968591) (lf 11879702697) (lf 15101272279) (lf 3309873)) (node (lf 2214780937) (lf 4094124061) (lf 14967070935) (lf 85771570872336)) (node (lf 55528357437477) (lf 56630687948871) (lf 893035) (lf 116559507521576))) (node (node (node (lf 1543577607) (lf 16643981419) (lf 1543577607) (lf 1543577607)) (lf 1433763) (lf 1513254010252525584) (lf 17249067233)) (node (lf 5570207763) (lf 29140480991253) (lf 14832853147) (lf 3342661)) (node (lf 14698373275) (lf 103916332482716) (lf 9445746397716005191840) (lf 139647641436176)) (node (lf 6641602578041397330052) (lf 14564253893) (lf 69826438291503) (lf 126455917625396))) (node (node (lf 1122313) (lf 15906250925) (lf 15101206673) (lf 3326217)) (node (lf 5704491029) (lf 34088551858198) (lf 6241755165) (lf 3293521)) (node (lf 10403111055) (lf 4228358193) (lf 486445941139456068) (lf 139648446742556)) (node (lf 100617059377319) (lf 876635) (lf 1153052362329948336) (lf 14227767363)))) (node (node (node (node (lf 1597573) (lf 125358553464916) (lf 1597573) (lf 1597573)) (lf 57727649128457) (lf 14832738501) (lf 2039929)) (node (lf 112710479126669) (lf 11745419407) (lf 118761551593620) (lf 3227943)) (node (lf 5838921751) (lf 8254890043) (lf 12913153249393756520526) (lf 3244397)) (node (lf 15100813469) (lf 55531042021381) (lf 4058752127208773959718) (lf 15436374118))) (node (node (node (lf 9463472261) (lf 15772418144) (lf 9463472261) (lf 9463472261)) (lf 828759099802173576) (lf 14966989007) (lf 7248511036)) (node (lf 2951623176328392572936) (lf 11879686289) (lf 16711885013) (lf 3277107)) (node (lf 1476558856) (lf 4094124061) (lf 9371954918371161194702) (lf 98965710602256)) (node (lf 55528894341157) (lf 12027664488512300269574) (lf 1941739) (lf 126455112319016))) (node (node (node (lf 4764917767) (lf 139654620758136) (lf 4764917767) (lf 4764917767)) (lf 1925307) (lf 15101206735) (lf 3187075)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 53332555817045) (lf 3293511)) (node (lf 3394471143134332092428) (lf 4228309039) (lf 6913040483) (lf 98966515908636)) (node (lf 1368103) (lf 118761216065732) (lf 16040911055) (lf 139650057355316))) (node (node (lf 2751537157) (lf 12684992653) (lf 6107619411) (lf 3277077)) (node (lf 46732801187861) (lf 12819308727) (lf 121510733455517) (lf 3293533)) (node (lf 999887088542466190) (lf 34088887386144) (lf 486445941139210276) (lf 12080930868)) (node (lf 127005875314855) (lf 1794253) (lf 1007699) (lf 15033172035)))) (node (node (node (node (lf 1335443) (lf 136353669906516) (lf 1335443) (lf 1335443)) (lf 468400752277356552) (lf 14832738445) (lf 1007707)) (node (lf 918828891648401540) (lf 1450033) (lf 52232641372183) (lf 3162411)) (node (lf 12282159251) (lf 3959840795) (lf 140202833862875) (lf 3211631)) (node (lf 303139) (lf 15369609413) (lf 130857387475110) (lf 16643981347))) (node (node (node (lf 10000375941) (lf 15301697636) (lf 10000375941) (lf 10000375941)) (lf 876589) (lf 16040714439) (lf 69826438225983)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 6376104027) (lf 3277119)) (node (lf 1270064576834273307) (lf 4094009373) (lf 53332622934048) (lf 116557896908816)) (node (lf 88255274414894044026257412) (lf 13893165191) (lf 7315693613) (lf 139649252048936))) (node (node (lf 13355786375) (lf 4094042157) (lf 1712333) (lf 3260675)) (node (lf 84672462880915) (lf 103366442524836) (lf 53332555767885) (lf 3244363)) (node (lf 103914386137229) (lf 69823216672815) (lf 57731139264581) (lf 116558702215196)) (node (lf 56628540153895) (lf 118761216065672) (lf 9372022478413690945710) (lf 117659958689846))) (node (node (lf 9731907719) (lf 4228259887) (lf 51132995625029) (lf 3277079)) (node (lf 117108525670547) (lf 855785096552431766) (lf 121510330736797) (lf 3244383)) (node (lf 999903581216882830) (lf 4161142816) (lf 15369535652) (lf 1597475)) (node (lf 6715398561535624495238) (lf 1925327) (lf 679987) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21661d7850d0941 0x40c0e4834d05b9 0x40c0e282dc8393 0x217630e864490b7) (w 0x58a42fc4710945 0x1212430c27104e6 0x1912431c6310bee 0x106c04f48658bee)) (q (w 0x21a607a82d290cf 0x17f4178486b857a 0x139429f486d8b32 0x21c608b813490df) (w 0x1012439c5f905dd 0x128a43ac52b0a42 0xaf417748778bfe 0x21ee238848690f3))) (q (q (w 0x8ae172822b05c1 0x21f629183bb0951 0x125a43fc2f905c1 0x220e08488818746) (w 0xcec442c0ed05a5 0x1a663918698910f 0x1282444c5570b25 0x176c14e488b88e2)) (q (w 0x223e39686dc911b 0x19021b4c36905fd 0x224e25088918bee 0x96244ac39d0925) (w 0x69c0e081c71082 0x22661e184a8912f 0x186a44dc3590c89 0x7e4036489d860e)))) (q (q (q (w 0x22862d08830913f 0xa16144828505d9 0x1552451c39d0935 0xaf416a48a588d2) (w 0x22a6303882e914f 0x198c34048ab8c06 0x1a9c38286e28cc7 0xb82340c24707e2)) (q (w 0x10cc44948ad8202 0xf0c011442f885e 0x91c33386a88867 0x224e2fe85728d53) (w 0x19f2457c35106fd 0x10541ef467d8e52 0x203401148b187ba 0x7bc17f480d8f42))) (q (q (w 0x22d60e382e49167 0x1222219c38f0865 0x188c32248b788e2 0x22ee2ff84889173) (w 0x154a353c6a7048d 0x7e411b48bd8a5a 0x22fe21f85de83f3 0x134a460c4190bd1)) (q (w 0x18543bd41498292 0x23161ac82f29187 0xb5a463c2bd05a5 0x1bc1f048c98366) (w 0x187431a48cb888e 0x233e1ac82ec919b 0x15fa268c4d10a6d 0x117c1f048d18742))))) (q (q (q (q (w 0x18d246ac39d11a7 0xd4417648d78bf2 0xfc4447871e91b3 0x86246ec5d111b7) (w 0x1ca432d48df8356 0x238e00886a311c3 0xfc400888e10dbd 0x239615e82d091c3)) (q (w 0x15c2473c7290dbd 0x143c25048e98bea 0x23b60c9854291d7 0xbb2477c35906fd) (w 0xaf417648f18bfa 0x23d60d9857291e7 0x5f40bb832706d9 0x19963338664864f))) (q (q (w 0x199e24285fb0add 0x86247bc0fd05c1 0x187431848f98366 0x23f62fd848891f7) (w 0x138447fc1910a7d 0x240e19e886a9203 0x121a482c33d05a5 0x9bc2f4490781ea)) (q (w 0x17a42e4826f8be2 0x242e19e83809213 0x24362878117094d 0x242a487c29f0701) (w 0x3bc3ab4911853e 0x245622385429227 0x245e2bd85bb0c61 0x187448cc33d0c69)))) (q (q (q (w 0x197432d80109237 0xb542ff84868cb7 0x24760c8813a8cbb 0x4e248fc14502f1) (w 0x1aa4393492180f2 0x249608681349247 0x1232493c4110c61 0x7cc12c492981c2)) (q (w 0x238e471824683e7 0xb8a495c1cb05bd 0x17e4169492d8606 0x246648c833d01ea) (w 0x138448c492f8f4e 0x1a8e35182469263 0x24ce24385f70c61 0x15ba49ac5f90c61))) (q (q (w 0x1b7c1f849378bea 0xd341a582588dbf 0x18d249dc2e11273 0x24fe242893d8bee) (w 0x14c44a0c14709a5 0x2516271848c9287 0xb824a3c195018d 0x9c41704949808a)) (q (w 0x253607a82d49297 0xb7a489c0f51225 0x514194494f8606 0x254e2fc864492a3) (w 0x137c2424955919e 0x195c32a801092af 0x195e0c881388cab 0x14fa4acc1170949)))))) (q (q (q (q (q (w 0x61c29f495b89c6 0x257e238895892bb 0x18d24b0c5070a7d 0x44c09c49638686) (w 0x259e0a3840492cb 0x12924b4c0e10269 0xd54491496b88e2 0x1904322828b0ba2)) (q (w 0x25b615e82f09247 0x12524b7c06f0271 0x25ce070897189aa 0x25d625285ff05e1) (w 0x18ca4bbc50f0a7d 0x3c409d4979867a 0x25f646b82d292f7 0x25d2341c72b0d05))) (q (q (w 0xadc061497f822e 0x3fc0a180de9303 0x26160a381669307 0x1bf24c3c0e1090d) (w 0x146c447c3f1111e 0x262e15483809313 0x226a4c6c271069d 0x2646287898f8c3a)) (q (w 0x6cc4c9c0f505ad 0x11044b34995867a 0xe3c43a817d02f2 0x265e293854c92cf) (w 0x1dba4ccc3910935 0x614438499b89f6 0xd0c0c28380933b 0x26862768634933f)))) (q (q (q (w 0x268e16a85fd0ae1 0x164a4d2c4ed10f5 0x1d624d3c4a50bf6 0x3bc4d249a981de) (w 0xb7c022887e9357 0x26b605380c490ff 0x253a4d7c4ed090d 0x1cb436349499292)) (q (w 0x18744d046c78dd2 0x17342e786809363 0x26d62fd85989367 0x21d24dbc45d0aa9) (w 0x154a43ac7c50fa6 0x13f42aa49b988ae 0xb84191898c9377 0x26d4252432385c6))) (q (q (w 0x26d61c88572931b 0x26f601c803b05b9 0x424dfc4690be1 0x11ac06246658cca) (w 0x270e053817c9383 0x17ca4e2c0a50189 0x9441a749c788d2 0x2726276863684a3)) (q (w 0x16524e5c1cd05c5 0x252c17149cd8aae 0xbfc14b817c9297 0x11bc06349cf86ce) (w 0x274e2ab859893a3 0xf7a4eac0a90889 0xe7c2bc49d788d2 0x3dc4d749d98b86))))) (q (q (q (q (w 0x277630e864293b7 0x275a4efc4b90c35 0xd0c3ac49e1878a 0x27961a1876693c7) (w 0xe6c1f888e70d91 0x10413981d091cf 0x219e021886693cf 0x8124f3c1a713cd)) (q (w 0x6a410042058352 0x177e2dc85de8403 0xeaa1e5c38f0795 0x12bc43e43ab871a) (w 0x7fe0d481fe90fb 0x80a103c1a9040d 0x16dc2e442038352 0x7460d381d08b93))) (q (q (w 0x74a0e7c1a7039d 0x69c0ea41d3834e 0x22fe2dc88be83ab 0x17024f4c65113bd) (w 0x6840f445c18b5e 0x7b60d081ec83d3 0xb220f5c1a103d5 0xe2423d42c98346)) (q (w 0xe6e1c2839a88f7 0xee21dbc387076d 0x67c0dd43b9870e 0x174e2d885d28377) (w 0x17421ccc3850731 0x16cc2ac45d18b62 0x6f60cf81bc8ab3 0x7e20dfc19f037d)))) (q (q (q (w 0xc0c4a441f98102 0x21fe17c887e9293 0x10ba4b3c19712cd 0x16c44d9442f8a2a) (w 0x198633080109367 0x4232cc6590021 0x1a7c12340118cbe 0x1a7e35082468cbf)) (q (w 0xb22123c6a5048d 0x1adc16446a18d6a 0x1ace35982c88d4b 0xb2235ac6b90591) (w 0x1aec16446b18d62 0x1ade36d83f08593 0xfc235cc6dd07e1 0x1b8c1f846bb8dc2))) (q (q (w 0xfc637283f08db7 0x11ea36ec6f308f5 0x1c242ac447b8de2 0x156638585588dc3) (w 0x1bea368c72b0da1 0x1cac38e46e38e56 0x197e395865e8dcb 0x1ada358c72b0d61)) (q (w 0x1cac23d46b78e56 0x1a2e396868a88f7 0x1962378c72d0e29 0x1cb434f46598e5a) (w 0x1ace39686b28d3f 0x19aa35cc72d0d71 0x1ca4346466b8e52 0x1a5e39486968d1b))))))) (q (q (q (q (q (q (w 0x1b52364c7290d91 0x1ca438746d58e52 0x1a8639486a08de7 0x1a3a370c7290dc1) (w 0x1c8c365468f8e46 0x1bb639186ec8d97 0x91a008c7230021 0x1c8c35d42478e46)) (q (w 0x19b6382866c8d77 0x19e2339c7050ce5 0x1c1434246798e0a 0x1b3638286cc8d0b) (w 0x1bba36bc7050dad 0x1c1437b46ef8e0a 0x1bee38287028def 0x1b6a330c7050cc1))) (q (q (w 0x1b0c34946db8e0a 0x1a1e36186868d27 0x19ba34ec6c30d39 0x1b0c33d466f8d86) (w 0xb2636182c88cf7 0x8a361c8090045 0xe3401143fb87f6 0x1c0e3bf8022871b)) (q (w 0x8a382c8070045 0xe3c01143838706 0xfd61fa8022871f 0x8a200c4010045) (w 0x1ff401147098f5a 0x1c3e3f880228e17 0x8a38ac8110045 0x1f6c011471d8fea)))) (q (q (q (w 0x1ca640080228e47 0x8a395c7f90045 0x1cf4011472d8f8a 0x8e3ae80228e7b) (w 0x1012010c0210809 0x5c202475d8f06 0x7600e8404802f 0x1b0a202c79d0eb9)) (q (w 0x67438146c38f3a 0x1c163cd87048e07 0x15621c1c7810705 0x6943704559834a) (w 0x1c263b987088dc3 0x1c3a385c7930e15 0x1e9438a470f8f0e 0x1c763c5871c8e2b))) (q (q (w 0x1ca2391c77b0e45 0x1e3c39547298f2e 0x1cb63bb872c8e57 0x8a399c7330e79) (w 0x6cc4d140238ea6 0x1d762dd85808e7b 0x224c168477f8c6e 0xafc47147838366)) (q (w 0xb4c0d8879b8582 0xe841f041b185ae 0xec0e8479d88d2 0x20323d6c2e31296) (w 0x214400b801d0042 0x11a41d283e08f8b 0x147c294801c8fb7 0x98420886808fe3))))) (q (q (q (q (w 0x1fd62b885730b5e 0x1d5a3fcc1c505c5 0x152a3fec33d0686 0x1262400c52908ae) (w 0x189444d48078722 0x204625684969013 0xe62449c04505bd 0x17d431849a38d8a)) (q (w 0x11cc47049eb8ae2 0x6ac2b949ed88ea 0x121407085fb05ba 0x22ec16949ef891a) (w 0x27c6087865a9177 0x1c3a45cc50b1171 0x34409e49f381fa 0x27d6075813a81a3))) (q (q (w 0x4724fbc1df1399 0x87233fc0110cfe 0x238a4fcc13905d6 0x67c10c49fb8586) (w 0x48406f49fd8342 0x280607e814313ff 0xbba501c12b05dd 0x281e0878a05858a)) (q (w 0x14fa504c0e10911 0xbba505c4d70a16 0x158c3004a0d8bfe 0x284607e880c941f) (w 0x1252509c0110ced 0x166250ac107095a 0x4241c14a1783be 0x41c24a4a198202)))) (q (q (q (w 0x287607186609437 0xbb250fc093018d 0x7741784a218bf2 0x5c00e87149447) (w 0x2140634a2590aa 0x1fc4e24a278126 0x28a62b88844938b 0x1e4223fc47f0c01)) (q (w 0x28ae0cf81a50ae2 0x22624f8c11313e1 0x13842a14a2d824a 0x16bc2da8632945f) (w 0x28ce2da86309463 0x233431a861f1311 0x28de03b8398946b 0xdfa51cc21f0aee))) (q (q (w 0xb0c3004a3b8516 0x28fe3108634947b 0x27144064337866e 0x4944064a41944e) (w 0x28543b64a438242 0x135427084e9103e 0x9fc1408642948b 0xe241c28484948f)) (q (w 0x292e070813a9493 0x1cc09c80550435 0x9f45108a46949b 0x197c3554a2184fe) (w 0x113c35b86e6949f 0xe6433286ce94a3 0x29561c2803314a7 0x295e09c821105e1)))))) (q (q (q (q (q (w 0x15c252cc0330275 0x1a843514a5b8b66 0x190a52fc31914bb 0x17f42cc4a618ba2) (w 0x9fc13e82f294c7 0x28ce2d78a3294cb 0x17be32185cb0bdd 0x18e414f836f0ca6)) (q (w 0x155c3004a678c3a 0x18c42dd8a6694d3 0x111c29c861d119a 0x97c31b4a678a86) (w 0x199a536c5bf14d7 0x113a537c5bd0726 0xcc4538c6a70dde 0x29242138a33146a))) (q (q (w 0x29ce1988a3e946b 0x17b251aca350a85 0x174c2cb87950baa 0x1b9c36886e5076e) (w 0x1e8c51585bb089e 0x28d40d0800b034a 0x111c536829f0542 0xaa45378543084e)) (q (w 0x102449b86308017 0x28cc53845978b7a 0x29cc2a18597084e 0xe64363844e8dcb) (w 0x140cf81a50ae6 0x109c53682a10dca 0x160c885430b2e 0x2132363ca1301f5)))) (q (q (q (w 0xaa400246e58c22 0x23fc0c88a670016 0x2e02b8598800b 0x1b9e140827d1399) (w 0x284e03b80f30275 0x27b251ac5570ae1 0x2924243848d0726 0x29c6218859294db)) (q (w 0x1dc52c4a758856 0x2e02a800a94b3 0x15ba53bc5d50be1 0x104c2bb4a798aae) (w 0x1c7c5304a7b881e 0x16cc34086b906aa 0x29ec2b88a350bea 0x16d42d8864094c3))) (q (q (w 0xd54312864494fb 0x2a062418a5494ff 0x15ca541c4130add 0x4d42fe82c51502) (w 0x2a0653d8a4d14ae 0x2a542c46d0bd9 0x11b41ed400b8aae 0x2a26195837a950f)) (q (w 0x14442a084290c81 0x296e2d78a5a9517 0x2a362df825f0c65 0x9142d986b10c01) (w 0x44c33a847b0d6e 0x4ec06586c701f6 0x1ac610a81b50272 0x18bc547c35506f5))))) (q (q (q (q (w 0x1ac452d8a610d02 0x138416581911516 0x291c27484d909ca 0x1d6a358c61d151a) (w 0x201a530c7ef142a 0x1d442b98807820e 0x2a360cf81a50f0a 0x2a4631485650c01)) (q (w 0x150249bc9370c65 0x2a4228dc51b089e 0xcc41bd89370632 0xe6428d83eb0cbe) (w 0x13a454684d909ca 0x1bb437184d509c2 0x19d433b847b0d96 0x4e409d80cb01f6))) (q (q (w 0x6d40c882a90542 0x1364165825d042a 0x13a45308a8d0d62 0x1b1a1f5c4d509c2) (w 0x1241c6447b8196 0x19d630686e48a37 0xe641bd862f0aed 0x197c35e86c506c2)) (q (w 0x19d233bca5b0d3e 0x19d633b862114d2 0x139433f80d501a6 0x13842748a8d14c2) (w 0x19de0c88a4d09aa 0x7b434d86630239 0x296410d85730aae 0x293433b800300ee)))) (q (q (q (w 0x33433a46638322 0x4d403b86c7019e 0x139416586630272 0x13842748a8d14c2) (w 0x198e0c88a4d09aa 0x8442fe835305d9 0x198409d85730d4e 0xa8452d847b14a6)) (q (w 0xdea108c10f054a 0x86c2bb82eb0c5e 0x2a04108807714b2 0xa841528a4d0cc6) (w 0x1ac427282cb0322 0x13842748a61151a 0x1600283eb09aa 0x2592108c9e7128d))) (q (q (w 0xc410d43eb80e6 0x20f409d81df0cc7 0x43c330861100ee 0x19d61f587fb0f22) (w 0x4e416280770cc1 0x20fc353867514ae 0x19d61f587fb0f22 0x19de1a9833106f5)) (q (w 0x64430a87e30cea 0x121a33ac2a50542 0x29aa06ac0e701aa 0x1024242467f84c2) (w 0x1600286748d63 0x1a7c35e8a8b06c1 0xdfc18989fd0d02 0x41c17246758702)))))))) (q (q (q (q (q (q (q (w 0x18343b788210d97 0xd6c14182190356 0xdfc19586750dc7 0x15ba33ac3810682) (w 0x16cc40d8769100e 0x13a4317862d0cea 0xe0426a84e509b2 0x6d403b821e8ceb)) (q (w 0x13a453086748ddb 0x834178467589aa 0x198451c82c5021e 0x27f432f86a70d8a) (w 0x6ac36548078dda 0x201c40d8a5b0ed2 0x13a4317834114c2 0xd5c19584d509ca))) (q (q (w 0xc4c33a83eb13f2 0x14270838106fe 0x1b2e08384988ceb 0x146a33ac1910ce9) (w 0x141c254451b834e 0x196c3754807821a 0x1e4536844f01ce 0x199a375ca4900e6)) (q (w 0x18c2333c409081a 0x1b7c24284c90ada 0x35402a865b13da 0x1bac09c821f043a) (w 0x109c5248a131466 0x27f42a1853f0cce 0x1bae288864481ab 0xcac1a086e30d3d)))) (q (q (q (w 0x27f41c0837f14e6 0x113c37480051466 0x150c29f84270b2e 0xd0c1c046e38cea) (w 0x1b8e03c80050dc6 0xa0c351867d0239 0x27f41bf8a7313f2 0x32c10e80551466)) (q (w 0x87c0d781390276 0x47633a80050dc6 0x19f62d785b30add 0x352371c6250c85) (w 0x35608e8675000a 0x30a08eca270755 0x35233ac0a908b6 0x841c740d58322))) (q (q (w 0xd6430a87e28dd3 0x6441bf860d108a 0x218a002c0d5000a 0x170206ac409081a) (w 0x17424a3c6db0e32 0x1b5436f49658e4e 0x28e61a088e293f3 0x169c2d286111079)) (q (w 0xa8451d4005800a 0xedc36a87210ba6 0x77c4fb89d3085a 0x183c41387df07d6) (w 0x28ee31c85a70c16 0x1a9a526c331151d 0x1a02529c2a1054a 0x295e1bf834106b6))))) (q (q (q (q (w 0x1b6c5268a530702 0x187427284d91516 0x296641487f30f12 0x295a530c35b06fd) (w 0x2334539859714ce 0x109c41487f30f12 0x169c29f850b0a86 0x20bc52c8005104a)) (q (w 0x1600288251476 0x8400b801d0e39 0x6440024a3b9056 0x29060ca8a40800b) (w 0x18da52bc61f0c69 0x1afc1b04a598b7a 0x299e03c821c8d7f 0x20b4534c60d10ad))) (q (q (w 0x18c2540c00514d7 0x18543f54a8d8b7a 0x2a4e002882d151f 0xa841528a8d0d01) (w 0x1874288850b06fe 0x226c546ca7306b2 0x2a4c540861d148a 0x210c405884f0f3e)) (q (w 0x1a02002c005105a 0x11cc2424a4594fe 0x2a4e2ab85729503 0x12a254ac6d9076d) (w 0xf7a54bc10d075a 0x117c3e24a998782 0x6440024a9b88a6 0xd64546885c800b)))) (q (q (q (w 0x14fa54ec4e1151b 0x7428d4a9f884e 0x258e27489629543 0x2a8e288850b0db5) (w 0x2a96288850b0dbd 0x289642a80211449 0x14fa553c20b0ae5 0x112c2a14aa989c2)) (q (w 0x14fa556c4df1557 0x69c16f4aaf89d2 0x27bc195893e9563 0x41c08480229567) (w 0xeec1e186e8956b 0x2ade30e89628dd3 0xdea55cc2b10185 0x4041c74abb8686))) (q (q (w 0x4341e084a8957b 0x22c41d583dc957f 0x2ad60808ab49583 0x2b0e03f846d07bd) (w 0xf61ef803d07ad 0x125a562c3ab07ad 0x224c1704ac78202 0x2b2630380049127)) (q (w 0x2422565c61d0c81 0x25c0b54acd8bb2 0xac405380c2959f 0x24ee083893a95a3) (w 0x2b24569c6090fbd 0x180c0024ad5800a 0x41c4b88a8c95af 0x1fcc3c48005096e)))))) (q (q (q (q (q (w 0x18744b187611052 0x2b2456a8191104a 0x25c60c88a9c800b 0x20bc4b880051025) (w 0x20a43f9878915ae 0x16564882515aa 0x12124b8c3410701 0x1b9c1bf4a8d8ad2)) (q (w 0x2b2652487ee953b 0xeda53aca750a81 0x1b3438c4ad580b2 0xcc56bc5c10736) (w 0x2a0256cc4870682 0xe4c4314adb8ad2 0x2a7c2a148638b7a 0x293e52782aa953f))) (q (q (w 0xbb256ec06f0465 0xbc256fc35703ca 0x1a8c33089f103ce 0x10942c94ae18d4e) (w 0x29d653a8ae38852 0x30a572c5d31399 0xe0201bc0c5006e 0x16ec31b4ae7854e)) (q (w 0x2bae13281ba95d3 0x2bb61cb80f30919 0x140628283f70a01 0x186a282c3a103a1) (w 0x62c4ad4aef896e 0x2bce29589b895e3 0xfc20f81610141 0xfe05f80c504da)))) (q (q (q (w 0x17ca0b0c43d0795 0x7ec17f4af58b86 0x2bde2838a2c83f7 0xe6a282c3a30a09) (w 0x31a57cc6550d8a 0x72c2bd4afb812a 0x48c3844afd8b8a 0x3f43844aff823e)) (q (w 0x2c0e282849a9603 0x124a217c42f0869 0x2c1625984358742 0x1252581c4b31605) (w 0x2c0c1714b078956 0x24ae1a6892a9613 0x2c02585c1031395 0x142429f4b018206))) (q (q (w 0x19fc1c04b0d89b2 0x7944fd4b0f8682 0x27ee17982ef140e 0x12bc588c4690aa5) (w 0x13ac1ca848c9627 0x121a1cac6b90cb2 0x2562263c4bf098e 0x122258ac389070e)) (q (w 0xe141c48b1781ea 0x2c6e0c281349633 0x125258ec61d0c01 0x26c258fc493008e) (w 0x61c2a14b218686 0x2c962708a489647 0x2c9e0c380ed0269 0x2512594c1910269))))) (q (q (q (q (w 0x2c543f9494581de 0x2cb659287ee9657 0x1922597c4ed1491 0x12bc2a54b318bb6) (w 0x25643f94b3388d2 0x4141d1849a966b 0xe1c2568b34966f 0x6642a64b358712)) (q (w 0x2cee235854c9673 0x1f0a59ec46f0aa1 0x1ffa59fc7ef1632 0xe1c2e9859d0c16) (w 0x1c9c407838b07ce 0x200c3be82a70d52 0x2d06057817c8b3b 0x23aa5a1c5a70ae5))) (q (q (w 0x8c25a2c389070e 0xc5c51e4b47838e 0x2d2e15e86009693 0x12925a6c38b0712) (w 0x19225a7c389070e 0xe0a5a8c5d90a52 0x125a5a9c021002e 0x10ec0be4b558742)) (q (w 0x2d5e306880e8877 0xe2c1c281b31685 0xe2c1c38a169687 0x2d062958b40942f) (w 0x19225acc52d0c91 0x1ffa5adc5d90a6a 0x2b125aec5a10c22 0xaf44424ac5807a)))) (q (q (q (w 0x2d5a442c75b0686 0x6141a1837b06b2 0x18745ab4b5f8eb6 0xe243e182bd0c02) (w 0x1f6458a87f30716 0x11a42a64b619106 0x149c5b2c19716c7 0x2c9426a87f716cf)) (q (w 0x1fcc5b087ef1592 0x1fca5b0c7d9162a 0x2dae58a8b69895e 0x1fdc59284ad0fdd) (w 0x2c543f98b6116d6 0x2c543f98b5f0fb2 0x50c5af4b618fb2 0x2d841c18b150fe6))) (q (q (w 0xe842be4b5f8fb2 0x2dae58a800496c3 0xde25b6cb190fdd 0x3d44384b6f86b2) (w 0x2dce5a287f696e3 0x125a5bac35906f5 0xdea5bbc495082e 0x6442a14b79867a)) (q (w 0x2df6154837e96f7 0x203a5bfc6510c35 0x141c2968b81931e 0x2e161ac86429707) (w 0x12a25c3c1990aa5 0xae41194b89878e 0x2e360cb854e9717 0xaf45c7c35905dd))))))) (q (q (q (q (q (q (w 0x2e4e295854a9723 0x15e25cac11705dd 0xae42f84b978742 0x2e6e58a87d89733) (w 0x125426a8af70a7d 0x2d7c5968191095a 0x2ca40708b9b0fe6 0x2bde57b885c965b)) (q (w 0x187457b82e90c01 0x1fbc1c58389095a 0x2e6c3f98b2d164a 0x1fcc5ab8b5f0fb2) (w 0x16843fd42e99736 0x14cc5164af78ffe 0x2da65cd8b68965b 0xdea44cc5271131))) (q (q (w 0x2e7e1a18b9d830a 0x2e8629384af1459 0xba43fb8b150fe6 0x1532174c7d916be) (w 0x13ec5644b5f88c6 0x11a42a84ac989aa 0x2e9603c813a9747 0x6643ad873b01de)) (q (w 0x1fbc5d3c181032e 0x2cbc3ad4ba9960a 0x23443f74b2f832e 0x2ea43d581c7165e) (w 0x141c3278b809753 0x11a45c0c54d0aaa 0x2eb61d0849a9757 0x2da43ec8ba91755)))) (q (q (q (w 0x2eae0cb875a9753 0xabc32f831104b1 0x6ec2f68689056a 0x16ec13285cb050e) (w 0x15cc2b785930b32 0x1ffc2d08a170f56 0xe1c58a87f31532 0x200c3be88050f02)) (q (w 0xb2c1c58385000e 0x286424a478188d2 0x2ebc59787ee975f 0x1e042348b810102) (w 0x1f645b48ba90ff6 0x2cbe30887f28f03 0x169c50b87ff12b2 0xe241c387810f56))) (q (q (w 0x1e063ec8ba90ff6 0x1d6c1a188cd16ad 0x135458a87f31592 0x2d4a3c0c7d90f02) (w 0x6241c04a17803a 0x285e4028a1696a7 0x2cfa5c0c52b0a99 0x9dc4334b3f8f02)) (q (w 0x11ac24d816702ca 0x2e0c169854d01c2 0xaf45b482e9067a 0x13ec3c087c30fb2) (w 0x285a433c197167e 0x221259fc52b0a42 0x1f643c087c310ce 0xe2c1c48b1c8f03))))) (q (q (q (q (w 0x22160cb854c90cf 0x19444054b1d89fa 0x3bc2454b698f02 0x13e427e87ef0eb6) (w 0x2e0c5b4854b09aa 0x122e3ec83850712 0x2e1a5b4c1171721 0xd0c5d54b838a5a)) (q (w 0x1354301880f119a 0x122c59f854b0aa6 0x202c32887811016 0x202c25c84690f02) (w 0xcf431b448b8f02 0x2cfe19e82d08f03 0x2e1e3038b9b0fe5 0x2e462338097018d))) (q (q (w 0x122c5cdcb250fed 0x2eae22985f09753 0x2ebe3ec8b351105 0x293e401877d149d) (w 0x2ebe5d48baf0fdd 0x28645d789ff0705 0x27fe5d487ef05d2 0x71c3fd8b5d0ae5)) (q (w 0x202c1c583851433 0x2d525aec1ab170e 0x2d743d58b6b166a 0x1fbc24587f70fb2) (w 0xf0c1ee4b5d9752 0x2dac0e58505166a 0x2ea43f787d90f56 0x28644ff848b0fee)))) (q (q (q (w 0x2d74070813b00de 0x202c1c583850356 0x122c3fb8191170e 0x135428384d29433) (w 0x114c2a18541142e 0x20445883df088e 0x1fdc1748b350786 0x2ea43f787d90916)) (q (w 0x27fc24587f70322 0x1eac4688b6a85d3 0x1fdc3ec8a1905d2 0x2cac5d487ef0916) (w 0x75c2ce42e98fb2 0x6ac12e8231149e 0xe041688357053e 0xcf430e862106f6))) (q (q (w 0x1fdc5a6830b0322 0xba43e182bd0916 0x122e10487d9170e 0x2d5419e80e1118d) (w 0x1eac5a187fb095a 0x1f0c58a87f30916 0x1f645d487ef05d2 0x150a174cb871016)) (q (w 0x15f2245c13b1196 0x16842b7459d8356 0xf823ecc38b070a 0x18543f948b188d2) (w 0xe1c31f84a11197 0x174a4ffc2e90712 0x1a5c0f64a17850e 0x293e307880e9433)))))) (q (q (q (q (q (w 0xe1c1c488eb05d2 0x12cc3fb4b2b8fe6 0x2c643f78b2b166b 0xba431d8a4e9657) (w 0xdec18a8a5c8c77 0x3c401877d14be 0xd823bec2e905ce 0x7a4152837f13fe)) (q (w 0x1a9435986990d7a 0x3c006877d047a 0x1ace14382e905ce 0x1fdc24484b30fdd) (w 0x180435981910256 0xe1c2c985990c76 0x18ee1c583850712 0x12242878b350fdd))) (q (q (w 0xb8c30780e1101e 0x1eac3fd8301038e 0x128431d85a50b42 0xe141c48387094a) (w 0xba459587c30fe6 0x18ec30987fe8c77 0xc04170463b85d2 0x1df6256863a8d67)) (q (w 0xc044ffc1c705c5 0x18ec2578b9a949f 0x2b3231dc77d0fde 0x1df632783f308ae) (w 0x1c3a52ec87705e1 0x207400e80170042 0x2cae1b28950959b 0xadc15882591272)))) (q (q (q (w 0xf24052889e966b 0x13f404b81648793 0xd4c06588e2913f 0x238e1768adf05e2) (w 0xf2a5a6c1c705bd 0xf5c1f0843f00be 0x104c25f83f096bb 0xd741af868096d7)) (q (w 0x8e41478234970f 0x166414381e89737 0xc1430d4ba98b26 0x275622a89d4975f) (w 0x24fa5d8c12f0a81 0x40406f4bb389c2 0x45c43b82ee976b 0x1e6e3cd82d2976f))) (q (q (w 0x22525dcc3470c69 0x1642524bbb89f2 0xee25dec11b05e2 0x45c1784bbf884a) (w 0x67c0d18b3e9783 0x2f16287885e9787 0x1c0a5e3c4b70929 0x13544664bc98246)) (q (w 0x1fe25e6c4991797 0x12b44414bcf8212 0x71401c82349107 0xc0406c82fd1792) (w 0xa7c037823885fb 0x1d440c283810276 0x3843cc819d1272 0x2f4618082df0656))))) (q (q (q (q (w 0x7bc17f82910461 0x2f4617e830117a2 0x7bc5e9c36705fd 0x7d406d870297ab) (w 0x9641b182ff0652 0x11416d81c117aa 0x1e640ce82fd17a2 0x12cc24a42fd8602)) (q (w 0x13a4276878d0f0a 0x24e43a888cd09aa 0x1c0e1958799033a 0xd9c17f811f1791) (w 0xb8c0e2870303de 0xbf617e830105c2 0xbf617e860f0f45 0x194a381c6130f29))) (q (q (w 0x18743d14bc9895e 0x12ec238864f0c02 0x28d43c883a10f0a 0x17b41ed83df0b76) (w 0x172c398846d0be2 0xa7c154806f075a 0x27f410d85990b2a 0x6940cf81a30342)) (q (w 0x16943814791893a 0x18243cf82fd0ee2 0x224644884a28f3f 0x17b42ea86530be5) (w 0x113c377872497a3 0x102c3208a8b0ba2 0x143c0c885410a7e 0x18243c8870297af)))) (q (q (q (w 0x1c0e17e87710f3e 0x1e2430e860d0f45 0x147437447918e06 0x66c3ed83df0a9a) (w 0x1e14270878d095e 0x13541a18751142a 0x28ac2e186310c66 0x6742dd879108da)) (q (w 0x1e4398806f0f32 0x1e7c0cf81a10436 0x1c0c3c482fd0ee2 0x2a643068bc8833b) (w 0x1d442ca87948ea3 0x11b42f985ed0b96 0x182414f81a50342 0x12bc1f041a58f3e))) (q (q (w 0x1e240ce81a48ea3 0x1bc03c87310e06 0x67c0d089fd0436 0x6763cf82fd0ee2) (w 0x67e0d181a1119d 0x2f020d2c11710bd 0x6743bc81a30342 0x68e104830c8343)) (q (w 0xf2217ec4ad16a9 0x1aec36e43c980fa 0x172c28386488e07 0x187428786408e63) (w 0x1e16287889a8ee3 0x18ca3c6c4e110f5 0x18343c447918b82 0x1de40cf87a30342))))))))) (q (q (q (q (q (q (q (q (w 0x60c09d419d833a 0x6745e18774833f 0x6861d08498833b 0x121a3bac5d91755) (w 0x3844cc477989c2 0x1e560a680de8f13 0x23fa3ccc2ad1359 0xd9c0be479f8a1e)) (q (w 0x11a425985548f47 0x10942fb88ea9333 0x6441c049fd9516 0x17cc21c85de9457) (w 0xa7c2f544398bd6 0x66c2358a269533 0x1b861c586e09757 0x10d22acc38b0ab1))) (q (q (w 0x12cc3ce4bc1895a 0x200632788008f3b 0x27324e9c5a113a5 0x16840054bc38b42) (w 0xf2609283c88017 0x2daa44fc19b113d 0x168451a4b6b8b5e 0x218e2758862946b)) (q (w 0x2df23bec3ff0ef9 0x168c4fb4bc9831a 0x2f662d18a9293ef 0x29ba584c94b1611) (w 0x102c3334a6f89d6 0x102e20585968ccf 0x20f206ac4eb01a9 0x1d322cbc5a50b4e)))) (q (q (q (w 0x1cd25edc7bd0112 0x1d1a5eecb0100fe 0x20325efc7450b42 0x5a25f0c7bd0102) (w 0xfc25f1c4170836 0x23d25f2c4d709be 0x3ac50e48f58aae 0x845504a1d833a)) (q (w 0x2f9e2d088f49543 0x86a5f4c7210ba5 0x2be25f5c1e100e6 0x193c59e4af9833a) (w 0x2fb63778718967b 0x2fbe23c81110949 0x2fc6189831505d9 0xa0413f88f10b29))) (q (q (w 0x2fce08b813691e3 0xe041bd835514a5 0x38450e82e50656 0x2fd60ce81850276) (w 0x2fde23484b30a95 0x4ec09c80cb14a9 0x4442514bf9833a 0x2ff62d387be97f7)) (q (w 0x128408883af11c1 0x1462470c19d10be 0x214c5ffc6b90dfa 0x42455e4c01901e) (w 0xfc426d8484957b 0x300e0ce866515f2 0x301608c82c505e1 0x301e27589270909))))) (q (q (q (q (w 0x121431a80331471 0x6fa51cc19d090e 0x1a240df4c0984ba 0x303608b8a5c9817) (w 0x1cca607c4e90e5d 0x1d2c00e80170042 0x118c27e85509823 0x114429485509827)) (q (w 0x1cf607a873c982b 0x2b9a60bc3410c69 0x17c2544c19831a 0x144c3204c1b80b6) (w 0x6640bb4c1d8c46 0x30864398642983f 0x1a02611c6d90771 0x30960ce85130a2a))) (q (q (w 0x5a434c2bf10d1 0x248a613c46508b2 0x6744d94923833a 0x6c60ce81b09367) (w 0x19523fac19d0fe9 0x6740084655833a 0x19660ce86588023 0x19924f6c19d13d9)) (q (w 0x67432d4665833a 0x19860ce86608cb7 0x1aa2353c19d0d4d 0x67435146a9833a) (w 0x197e0ce865e8d47 0x91a34fc19d0d3d 0x6745364247833a 0x29160ce8a4494db)))) (q (q (q (w 0x297a340c19d0d01 0x6745294a5f833a 0x1b1e0ce86c694a7 0x295223dc19d08f5) (w 0x6744f84a55833a 0x2b860ce8ae093e3 0x27ea1cac19d0729 0x67447149fb833a)) (q (w 0x2e1e0ce8b8691c7 0x7aa0cec19d0f35 0x1f923cdc6610d36 0x2092614c7e30b42) (w 0x19843534c2b91a2 0x30be32d8720985b 0x30c652882a70d01 0x17b2619c5df0bd9))) (q (q (w 0x19a261ac27504d2 0x1fb2334c07b0caa 0x30e63048c378c06 0x30ee351869703d1) (w 0x30f630186051099 0x8400b801d0e55 0x19941f84c3f906e 0xe041a98a529883)) (q (w 0x62c5574c4386f6 0xbc42fe8594988b 0x187c2de8680988f 0x312631a86370c42) (w 0x312e07a80ed0ebd 0x7ce2cf81a903e5 0x1bd635b86f509e1 0xb7a35fc2470d7d)))))) (q (q (q (q (q (w 0x142436f4c4d8602 0xa042e84c4f8a1a 0x13b407b897c98a3 0x2f3e1808bce81ef) (w 0x2e5a5cac2bd1729 0x197c3624c538b6e 0x1b7c36a83b898ab 0x31660ef88f298af)) (q (w 0x87262dc1df1819 0x18fc1794c5d83be 0x31861d6859e98bf 0x143c40e84b3106d) (w 0x318e08b84a712d6 0x128a611c6651845 0xcac1724c658232 0x194423785e898cf))) (q (q (w 0x257c40e4c69906e 0xd0c2a6876b09f6 0xdfc1bc85070302 0x1fa44158359131e) (w 0xa7c1d686130c22 0x11bc2f4864f10aa 0x93415d85b90b6e 0x6041934c6b84a6)) (q (w 0x19c031837f0a0e 0x1fa40ff8359131e 0x215414f859f0c26 0x16dc23785e90c9e) (w 0x94c12682bb0b72 0x1a4032832698db 0x1fa4631882a864f 0xeb442a86130c22)))) (q (q (q (w 0x17a43278c6d18d6 0xaec2db85b908de 0x2f5a631c253049a 0x23ac2fb886506b6) (w 0xf041d6882b0a1e 0x20dc058858310aa 0x94c12682bb18c6 0x5fc0ca81508163)) (q (w 0x19c031815182fa 0xdb40ff85370032 0x167c30586130c22 0x100c1ff82570b72) (w 0x94c12682bb18c6 0x11c06d838e90cb 0x2f5e0c888ee808f 0x2c630580b110c9))) (q (q (w 0x94c42088970af5 0xdfa432c5b704ae 0xcac16f4c638322 0x884305885516de) (w 0x2c6058829f0446 0x45c506ca0d12b1 0x2154415835916df 0x167c3058611075a)) (q (w 0xde2058c5b90162 0x31b614f8c6b867a 0x31be1ac860b10a9 0x31bc0588c6d0fa5) (w 0x2c430987e88163 0x31b615c874a8163 0x6343a54c6f8326 0x31ce1bf8c718572))))) (q (q (q (q (w 0xdfa63ac29f06b2 0x31b414f8c77831a 0x31c6638838098db 0x3844924c79853e) (w 0x1f4c18082e105fe 0x31e41958371067a 0x31d43f48c6d06a2 0xb8411382e4924b)) (q (w 0xdc408b813501c2 0x26d424c4c6d8656 0xa7c6368c70936b 0x183c3f4860d1056) (w 0xa7c639892510aa 0x146429d8c4898db 0x128c30083af0992 0x79c32d8479094a))) (q (q (w 0x1a8c2ab880505e2 0x31262d6869f0dfa 0x312408d82eb11c5 0xb4c1a981b70372) (w 0x16b41bc838105a2 0xaf456f829f100a 0xbae19e80b11092 0x21042bd81ab167d)) (q (w 0x31b43e982bd05d6 0x1834307882b0fd2 0xbae2db892510aa 0x23b2492c0f50919) (w 0xae42f4874b088e 0xbca624c5b70b72 0x31c64e98c6d893e 0x15c2639c0310375)))) (q (q (q (w 0x215263ac26304ce 0x210263cc3590c1a 0x1fa263dc5a118a6 0x194441b4c7d8c12) (w 0x320623685e898ff 0x31a414f8bd718f9 0xbac15d85b70b72 0xb5a5ebc253049a)) (q (w 0x298c4674c69867a 0x199436c4a6383be 0xb1424f842d076e 0xbcc321804f0056) (w 0x31744678a630432 0x18740ef8359131e 0x18543f44c7d8b4a 0x1eec5eb885118fa))) (q (q (w 0xa7c058884905d6 0xd6c52f4c83900a 0x1214073862f06f2 0x11c445b82650c02) (w 0x2f9c2ab856f0ae6 0xe941d18841103a 0x2141e583db0722 0x18742d683ff0026)) (q (w 0x2c44248c7d0b4a 0x2f9e4158805053e 0x50c60f80b902c9 0x22dc07080ef0ed6) (w 0x151c2a284b3103a 0x15ec1d540b98332 0x1daa2a3c5b707f2 0x1f4c5da8bf50286))))))) (q (q (q (q (q (q (w 0x151c629884111ea 0x87410f81e10356 0xe4405c83df00de 0x169414f88050b5a) (w 0x1daa05cc0b11092 0x5dc1a88143173e 0xf5c05d854502fa 0x1b0c08f80b907b6)) (q (w 0x31f43f483ff0796 0x20ac0cc8805053e 0x2e65f380b11092 0xcc405dc3410d01) (w 0xde428a85130b9e 0x11c4603885d0c86 0x12cc0be881d06a2 0xa7c40285ad0a8a))) (q (q (w 0x151630e80b11092 0x44407985151805 0x25ac45b855b0942 0x20741d58471180e) (w 0x187440285ad07f2 0x5740ba46c38722 0x1914083835105ca 0x153447a85070fa6)) (q (w 0x314c28284fb1082 0x151445883910d86 0x1b405f83ad0142 0x134091807f014a) (w 0x20ac0cc8be70172 0x187463e87e91906 0x16e441b846f0bd2 0xa7c40285b707f2)))) (q (q (q (w 0x1694129824d0576 0x2c442482eb0f76 0x17a205ccbd710a2 0x93415d846d0ca6) (w 0x14e42dc85b704a6 0x2e45eb82eb0c72 0x5461a881508173 0x16e4237864f0bd1)) (q (w 0x31e463145458b6e 0x46c4c646c3853e 0x98c1c0476b876a 0x196c3518191131b) (w 0x318c1a983570ed6 0x16b4361882b180a 0x2c4424829f100a 0x183c3f446c38056))) (q (q (w 0x86410e86c317af 0x21243dd85a5053e 0x21542a288370162 0x93417582bb0172) (w 0x77c5eb454584a6 0x1eec05888490a8a 0x151617580b910aa 0x1514428864b1901)) (q (w 0xbac15d80b910aa 0x16dc12985b9049a 0xbae34686a28173 0x136c31845458376) (w 0xd445ac46c38c3e 0x77c6388c5a97af 0x298c636895497cf 0x80a5fac1df06b2))))) (q (q (q (q (w 0x802112c05d044a 0x8842bd4c1f8c2a 0xf7a636c0b90b6e 0x93415d846d044a) (w 0x2e4129820300d6 0x5441bf4c718162 0x12cc41b85370322 0xffc12b863918e2)) (q (w 0x93415d829f0806 0x80c03180670032 0x2c412980b9183e 0x544307885482a3) (w 0x94c05880b90402 0x95e354872682a3 0xcf41ffc2df0fa5 0xa7c0c883810656))) (q (q (w 0x2e40a882210446 0x14de25989d68807 0x274c1d68403106e 0x75c0a88c6d1082) (w 0x212412980b9044a 0x8842be41518162 0x100c1d285468807 0x16843dd88410442)) (q (w 0x2c442485b70b4a 0xffa60fc1510172 0xa7c1c089110656 0x1d2c0c682210446) (w 0xf6a110c0b90572 0x1ac0a8855b0756 0xfe415d822508de 0x8841018013049a)))) (q (q (q (w 0x93605880b904a6 0x93442085470af9 0x80c00981510b6e 0x8640d580b104a6) (w 0xa7c05c81d70f76 0x93641b8c1f0442 0x2be42cc83b311cd 0x3a420885f50c3e)) (q (w 0x2ecc31a86370066 0x20142d6833d12fa 0x2c442480b903ae 0x54440e84e10ab6) (w 0x237c2bd42bb849a 0xa7c2db88650f76 0xece2ad80b903ae 0xaee1d982bb0fa5))) (q (q (w 0xe441d9c33d1765 0x1eec43284030fa6 0x16dc2ad82bb0b4a 0x207405888490172) (w 0x312215dc24d02a2 0x54440e85e709c2 0xfe61c883db049a 0xa7c19e8c6f0701)) (q (w 0xa7c47c87bb049a 0x21042d080b903ae 0xffe05888490576 0xfe2201c1910499) (w 0x274c1d68253044a 0x2c442482bb1082 0x27ba112c0b903ae 0x54440e822509c2)))))) (q (q (q (q (q (w 0xaec420824d0b42 0xffc3e980b11092 0xe02111c0b90446 0xa7c111832b0806) (w 0x174c31f853e8447 0xc4c354872717ca 0x6441c0837f0516 0x88c3dd8219035e)) (q (w 0x207414f88050b5a 0x274c4e6842d02a2 0xaec420824d0b42 0x2e40eb80b11092) (w 0x884304820082a3 0x214405880b904a6 0x187431940b182a2 0x16e405885ea8173))) (q (q (w 0x80632581518b6e 0x1fa4415878518fd 0x215430e86090c0e 0x26ca0a8c1510402) (w 0x6cc168420189b2 0x88e0d582d68443 0x1212112c50f0a79 0x394570424d88e2)) (q (w 0x27c4351425381e2 0x15cc575856e8577 0xffe15f82d087f3 0x1902201c2c305d9) (w 0x11ea2a3c5110b9a 0xafc35f45e78066 0x149c255854c8f0b 0x1fa600586608fa7)))) (q (q (q (w 0x6ea42ac4fb0fa5 0x136c54048658d22 0x244632f871291f3 0x2ea24f7c66114a5) (w 0x155c005849f022e 0x15bc0728aea983f 0x1c41cc86650ae6 0x307c09c81350052)) (q (w 0x1a6c364860d1056 0x1b6c1f886df0d22 0x314c420855714ea 0x1384272881d18f6) (w 0x16b42a1854109b2 0x5444288191100a 0x21063058848903b 0x20dc329874b103a))) (q (q (w 0x17b4223846908da 0x2c42db85b90412 0x76c1b0481d82a2 0x8741bf8c5d0662) (w 0x169415480790702 0x2124542874a9093 0x20ac28686db0d82 0x150426c84e50c1a)) (q (w 0x16dc2d685b90a86 0x18e40c880b1100a 0x17b22d6c15110a2 0x16dc2dc85ad088e) (w 0x14e432988410162 0x54640e87bb02a2 0x4da2d6c11f1305 0x15ca360c11101ce))))) (q (q (q (q (w 0x274a3a5c1b5072e 0x20160f087bb876a 0x54441b84690bd9 0x17ac05885b70b72) (w 0x2c605885b70b72 0x1aa20a8c0f51175 0x12bc4cb45b7850e 0x20762598b3a8b73)) (q (w 0x20ae35181dd0cb5 0x20de30f84bf0c61 0x210642f812b10f5 0x212608881150cc9) (w 0x214631083350c65 0x2de24cbc391116d 0x12cc2a64a858322 0x14c028897495d7))) (q (q (w 0x19ac03d4975822e 0xc6c09f4c49989e 0x314e0dd8576827f 0xdea636c69f0d29) (w 0x31b40f54c6f86a2 0xd6c1aa86a698db 0x301a63ccaa318e3 0x10b41f84c7b88e2)) (q (w 0x31fe0eb82f298fb 0x2aaa641c5090d01 0x79c3b54aab89ca 0xa0c14585948ed7) (w 0x23cc10582d0990b 0xf62643c2bd06f2 0x64c5be4c89888e 0x300e2168c0296fb)))) (q (q (q (w 0x322e0398115026d 0x323602980590439 0x21242528c8f8772 0x324635c83f10da6) (w 0x324e08180fd0e15 0x9640a183630651 0x29405387091272 0x1292194c0b10ee6)) (q (w 0x325e42f8c958856 0xa0c18982630d4d 0xe0410e821f0cc2 0x4ac096811506fe) (w 0x4c44c681be9933 0x12924c6c21d0432 0x21243328c9b876a 0xe6c25f8a80993b))) (q (q (w 0x25aa64fc6cf07e2 0x7841da821d009e 0xc6418a837883c3 0x2dac2b74ca18d6a) (w 0x132436f8393090a 0x326442f84a50856 0x16d407380f308e2 0x198432d8ca10c02)) (q (w 0x39c0798471193a 0xe020f0c55703c2 0x2d3c3ec812b0c5e 0x28d20f0c1e11492) (w 0x32840dd86010c56 0xe043308c750d22 0x1f662ab812b0016 0x121218fc31f0995)))))))) (q (q (q (q (q (q (q (w 0x1802265c3931506 0x16d41228a838d4a 0x274c21685d29947 0x82c21889cc994b) (w 0x136c2b986df11c2 0x11c43538a730906 0x19842ab82a1054a 0x328c07380f30cb6)) (q (w 0x39c07984710022 0x2a9c4e9420b8aae 0x132c1058387070a 0xb2c2388557100a) (w 0xdec0958c96954f 0x180426d83190dbe 0x1a9c3108a730662 0x3cc23886610cb6))) (q (q (w 0x174c2ca4c9781ce 0xbcc17883590bfa 0x45c64e81df0e4e 0x32a62618600994f) (w 0x16c452d820d1399 0x23841d78a709957 0x18042da83f114e3 0x11c464e86611942)) (q (w 0x1a042df8a34995b 0x26ca657c1db041a 0x6be4e68219035e 0x6bc1068a5b195d) (w 0x155c30e8601058e 0x1bf465586b8835f 0x129421581af0a32 0x32b408886c110be)))) (q (q (q (w 0x20142ab847109b6 0x103c1c282cb035f 0x11c42448397090e 0x32b62168aca9957) (w 0x2134657c5150942 0x11c426d8c910c1e 0x63403d4cb1908e 0x328c53886de9967)) (q (w 0x29c623880110cb6 0x1fd431482c70c01 0x129410a842b146a 0x29c408886c110be) (w 0xe142ab880509b6 0x12241cb8487081e 0x32c265ac2a108e2 0x121c244840f070a))) (q (q (w 0xe5c65587e508e2 0x27ba655c4710912 0x2134088811514fe 0x211c283852d10be) (w 0x110405283ca93df 0x1912658c3db018a 0x21241b983f10a2a 0x32c403781370276)) (q (w 0x2cf442684db0c3a 0x20cc234819913de 0xaa465a8747108e 0xb2c24e8cab053e) (w 0x103c1c2839109aa 0x11c42448397090e 0xf6c23484ba93df 0x18b41bc4cab87ba))))) (q (q (q (q (w 0x32840f686010506 0x159c32c86610d2a 0x4dc10e821f022a 0xe5c1c284710d82) (w 0x1a9c1418218996f 0xd0430085b30ace 0xe0465083130c5a 0x444097866106fe)) (q (w 0x1cc65583ad094a 0x11f430b8cb700de 0xe141c88487093a 0x160c2388489072e) (w 0x18ca65cc2cb196f 0x7b4310821b0ada 0x198451886950d4e 0x4ec08a83750cb2))) (q (q (w 0xe5c1c286c1026e 0x1802360c2a1054a 0x18cc1bd85630632 0x198435386210662) (w 0xeb42528111025e 0x1cc10a8cab14b6 0x11f430b86c100de 0xe5c1c28391093a)) (q (w 0xa942c184710912 0x1b064f78cb90542 0x27be2a08bbf0941 0x6bc6488cb7108d) (w 0xe5c243840f070a 0x131c3c684710912 0x296c4fc41af8856 0x6bc65a82150772)))) (q (q (q (w 0x1224243840f070a 0x1cc21584c708e2 0x1b020d7c4a5026e 0x19bc03d46c18f1a) (w 0x2cf25dfc3f113f3 0x32bc3df4c918a5a 0x6341f887351922 0x1ee409b813b1092)) (q (w 0x32de32787be996b 0x141c1f88ba30a2a 0xeb425284a11092 0x65c65a806f1956) (w 0x185c4d284db0eaa 0xe4426a849d08fa 0x121c244840f070a 0xe5c3d987b908e2))) (q (q (w 0x32d636084710912 0xfc4627885913dd 0x454424865b0db2 0x64426b81350222) (w 0xe5c36087b9196a 0x121c2448385081e 0xb2c0f086c188e2 0x129242cc6c1154e)) (q (w 0x27be4248665191a 0x2a9e252842b191d 0x3262646c47110be 0x196434a81ed0486) (w 0x32340968115043a 0x3cc23889ef0db2 0x18ec2a64c8d81ce 0x11a42838ba7196b)))))) (q (q (q (q (q (w 0x29243fb84a109aa 0x32366468471070e 0x1b8a65cc64f0c91 0x31c428a8cbb98a2) (w 0x328e2d98ca2997b 0x1c863908cbb0d45 0x314426585f50c85 0x1ae265dc72707e2)) (q (w 0xc8438f85fd0996 0x4f437186250ba2 0x4f665d86870d52 0x17d42b283310c65) (w 0x7b464b86a30436 0x196400886951946 0x11c409681150cb6 0xa8415280e701e6))) (q (q (w 0x1a8c26d8a728acb 0x136c52b4cbb8dbe 0x28c409e8bfe94af 0x4e41b9837514ae) (w 0x12942158c2300e6 0x11c4537856510be 0x39c07980ef0596 0x4f664682a1054a)) (q (w 0x11a40cd85071969 0x1d6c39d84a109aa 0x4f41c38a490fee 0x3bc2388c8d0552) (w 0x446518c98827b 0x3cc23881150aca 0x4f22b2ca6f01ce 0x82a09ec6c110b2)))) (q (q (q (w 0x155c40281e10996 0x1b7a0f0c471164a 0x21bc29f842509ae 0x1cee23885410942) (w 0x2f94333c6670a85 0x328c39d850d189e 0x454424865b0022 0x308a42cc19108e2)) (q (w 0x129409c850d00e6 0x644238885910be 0xb2c09e81e1164a 0x4f636080e701e6) (w 0x29fc31186b50c01 0x1a543078c1f0f7e 0x45432c866114e2 0x155c26587a90f56))) (q (q (w 0x90465d41e188e2 0x132430086b5047a 0xed41f8865b0cc2 0x78442f84a5075e) (w 0x11c42ab8c9d0996 0x1efa0f0c7b90f56 0x29c628a88598c1e 0x78460fc6130f6d)) (q (w 0x1b0407980e70f52 0x18ca09ec13d0596 0x16c462041e18b7e 0x1b060ef89f7180a) (w 0x1b4c1068a5b0d71 0x1b0461183b9180a 0x131c207839712ea 0x2c54243848917e6))))) (q (q (q (q (w 0x217c23889590856 0xd645f446c1822e 0x2f9c4fb865b06ae 0x10ac6114a5b900a) (w 0x8725f3c0e701e6 0x77403982f306e6 0x39c52d8be707d6 0x10ac58a86c101e6)) (q (w 0x45c42f847112b2 0x6344ba8bbe94b7 0x2fcc263840f072e 0x2c54243848910e2) (w 0x217c23889590856 0xd5c4fd4bbf822e 0xb0c51c8c1717cf 0xfc425f84c90c02))) (q (q (w 0x155c1da8c9d0996 0x11c44ac842b162a 0x39c079811710be 0x4f452d87b9177e) (w 0x10ac58a8c228997 0x45c42f847112b2 0x1ee45df80e701e6 0x2efe265813d14b6)) (q (w 0xd645f4c60b0f7d 0x2efc02c8c8d85e6 0x256452d84cb0f6e 0x4f6238813d022e) (w 0xc7e2fc831f0d69 0x7b2265c3190d69 0x2efe10d821f04fa 0x4d465ac84917c9)))) (q (q (q (w 0x11c4243853b0a1a 0x32fe03981369977 0x86a660c8490cca 0x45403984a500b2) (w 0x60c09f80d69987 0x199403d8a07058a 0x25d41f886870cde 0x2fcc263840f072e)) (q (w 0x10ac243848910e2 0x45c42f847112b2 0x33160888af8827f 0x1284663c387022a) (w 0x18843c84cc9881e 0x1a04665c7130f23 0x28c4666c4db0d6e 0x87c1ba81db054a))) (q (q (w 0xb401a8a130436 0x103c1c383af15f2 0x33463108632999f 0x328c669c5c10d3e) (w 0x1a5434c82a50de2 0x2efc10f837504fa 0xb401a8a130436 0x12242078ccf1992)) (q (w 0x11c425082cb090e 0x217c08a8111022e 0x87411d81ec999f 0x7b65df8c09037e) (w 0x198453f8a531931 0xdda66ac111022a 0x8f411d826306c2 0x18d21bbcc09037e))))))) (q (q (q (q (q (q (w 0x325c198862109d6 0x76c2c782a514a6 0x33541bb821b043e 0x1af43488ca303da) (w 0x196433080110d2a 0x333c079812b025a 0x44408b813d0596 0x12841c3885f022a)) (q (w 0xe1457c437788e2 0x1802667c111192f 0x163618a86e30b1a 0x1a0c32f80d10641) (w 0x17d431985c10e26 0x333421885930bfa 0xdd415283731462 0xe140c2827d093e))) (q (q (w 0xb401a821f0436 0x322c2078ccf1426 0x121c09e8489098e 0x334a341c37708e2) (w 0x1bc46518375054a 0x1a0c5df86950d32 0x9f45098111022e 0xb401a821f0436)) (q (w 0x322c243840f199e 0x11c424482cb027a 0x1d2423583da8d07 0x1e429d88e7106a) (w 0xeb4215806f00ee 0x1a0c2528137026a 0x131c1c88385081e 0x4f423884870912)))) (q (q (q (w 0xcc43c8468386ee 0x1c6464c8a53054a 0x198423880111946 0x45c08a80f301ce) (w 0x16341bd47498596 0x294c10d83550c4a 0x163628c8c991812 0x12fc3a483e309be)) (q (w 0x328c37e812b06ee 0x1a440f684710022 0x39c32c86950cc2 0x45434180f3025a) (w 0x1d26165813d022e 0x16323c8c115199d 0x4465186fd0256 0x1a54330869103da))) (q (q (w 0x45c08a812d0cb2 0xf9420485430596 0x1d24242879107c6 0x3cc1bb813d08e2) (w 0x7b6341812b01ce 0x2e9c2c6c63b16c5 0x135459285070fee 0x7b61bb81ed1492)) (q (w 0x27bc3328c091985 0x6fc66147498d26 0x8fc651868f0022 0x18942c88642847f) (w 0x302452983730436 0x18f41bc468f8d22 0x163c0df860104c6 0x1a3c10e821f1942))))) (q (q (q (q (w 0x10ac3308c230d22 0xdcc34687208d1f 0x323c12e82a11812 0x4e434783b51986) (w 0x1d2436c84a50856 0xc54300468f847e 0x1894371837b0b16 0x1c861528a5318e2)) (q (w 0x328431e858f0c01 0x1a44390837f131a 0x1cc09886611846 0x1c1c28c81318d1e) (w 0x39c5a78749047e 0x10ac165813d01e6 0x12fc23881ed094a 0x8fc5f2868306ee))) (q (q (w 0x1d241bb84a50856 0x3cc07381ed169e 0x11c4165813d0d06 0xbcc0ee8c228c7b) (w 0x18f4347c35917ea 0x129421584bf0a32 0x2d3c3a4870706ee 0x1a0c07980e703da)) (q (w 0x1c8623882cb027a 0xfac1218ca71845 0x18f4390853b17ca 0x1a0c07980e70e92) (w 0x10ac5a782cb027a 0xddc23881ed094a 0x1c861f28c9e8c7b 0x10ac09847918a32)))) (q (q (q (w 0x39c5a7823f094a 0x8fc3c8847101e6 0x1d2438384a50856 0x11c407980e7169e) (w 0x10ac5a7868e8263 0x1c8211fc471094a 0x4c411f851907de 0x1c1c1bb84a50856)) (q (w 0x39c0f68b4f0e92 0xb2c09e868301e6 0x10241cd413188e2 0x1b3c09881910a86) (w 0x39c0f68b4f0e92 0xb2c09e868301e6 0x4c6238863d090a 0x7b610d8c090439))) (q (q (w 0x2940bb815b017d 0x8fe39a8b0117ba 0x51412c83290f45 0xca617281670396) (w 0xb24300858b0ba1 0xa2c1ca83f10e3e 0x136c565885d085a 0x1eac1658a7f0c3a)) (q (w 0x121c244840f0f72 0x44408b84710942 0x2164098885f022a 0x4c442f81170f52) (w 0xe560168af886ef 0x103c3d5813d15f1 0x44423884870912 0xca231ec131022a)))))) (q (q (q (q (q (w 0x270a194c0b10ee6 0x8fc194893906ce 0x4ec0c6873508d6 0x1ea431e8025005a) (w 0x1ed43b9810d022e 0x121c26a8489027a 0x65c1bb850708e2 0x239a11fc0b10262)) (q (w 0x129409b842b005a 0x18f6016813a8653 0x12242438cbb0a76 0x26bc3aa468388e2) (w 0xca434187b3047e 0x1eac09e8377098e 0x121c244840f0f72 0xca211fc13108e2))) (q (q (w 0x1224207885f098e 0x1efa1bbc471090e 0xe6c208860f11f6 0x1a3e36787a90906) (w 0x1eac2388c031595 0x11c425088590f72 0x11c4347848509d6 0x23ec28c468f8f52)) (q (w 0x1c861f183e50822 0x1eac383848315f2 0x1eac5388c9e8f47 0x1e8c24284eb0f72) (w 0x1a3e3d484710d1e 0x1ac65f286b10a85 0x1a3c39d850d189e 0x45409588490cb6)))) (q (q (q (w 0x1ee43d58471022e 0x8fc07380f3027a 0x2fa43db468f8262 0x2be447383b50a26) (w 0x1e8e21587b90f56 0x1c843838c9d183d 0x164417947218f56 0x14641ac8c21131b)) (q (w 0x10ac32c8c230dfa 0x16464687b695f3 0x1c843d48af9076a 0x217c3d587a307ca) (w 0x4f42418471094a 0x1a3c11f80e701e6 0x8f465e47218262 0x180446286a11942))) (q (q (w 0x1b8402c85190c3a 0x1c0438f8665193a 0x1ae436d83f10dbe 0x10ac3dc87ab0d76) (w 0x121427584bf094a 0x3cc09e82cb0e42 0x1a3c42f823f01ce 0x150a09ec13108e2)) (q (w 0x1ac41f847218812 0x142409c80530cca 0x1ee43d5813d0322 0x10ac11f80e701e6) (w 0x1a3c42f8471094a 0x183c3eb41318262 0x8fe31782d6827b 0x2e8a347c73d0366))))) (q (w 0x1f5c358c64f0a5a 0xfc40cb842d1596 0x136c34787d10f96 0x121c244840f09aa) (w 0x11c425083871982 0x3d1c85f0222 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(5,544992186538844167),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(27,7674638256168252850309),(30,118761216065669),(31,66800826099900788803485832),(35,7342691439533838475398),(88,235),(92,8523710524),(93,262470492037476332793393266734),(104,1270064574820999191),(106,5704917069),(123,46733271146525),(142,4624914339080907636745215457599633),(152,6678478025947689443413),(158,100617394569268),(159,262473816915562198746639171604),(164,999920078253432979),(168,46733808074805),(176,1035950524204638342),(206,2150098844208105591415719610859524),(207,15944260919304),(208,125908847075476),(209,136351858475049),(210,51682885673015),(215,1349336658759172301587881058264986372307861524),(216,2150098844208105591415721020260358),(221,10773132750418941878276),(222,10773348923201055662084),(223,10773348927599370608644),(228,828761848849604741),(231,810742502202318980),(232,1026915284316102788),(233,1026919682362613892),(234,1026919682631049348),(240,67076987781165),(244,10846928735012546469894),(245,10847144907794660253702),(246,722988418703555085364703068164),(249,71939720383737310022566057),(252,1040432680804884615),(253,7010591510958125006983),(255,819750800968704134),(256,2576140873485902440565880637571116),(257,1035923583082487942),(258,1035927981128999046),(259,1035927981531652230),(261,9500909268517126610122043847099921375360475897862),(264,564563528550763975474492350600),(272,454896551270432809),(273,90713736257556),(274,572010485164728400),(277,846776247090577545),(287,490943490231140372),(291,1806001728584532012),(294,50583374045252),(296,103915594285212),(297,17614360195764928077464284904494039061),(299,1652879341253935148),(311,140753461969069),(322,30239925592079),(349,262463237744594295481530769412),(356,15089697890763104739346),(372,1491011),(373,1319612968828518444),(382,125908511531156),(399,8194326240411312030649116459950098),(401,860288696045502612),(403,76774980796214072717869191),(404,144296340851476987808024374821576117501972),(411,6174498845),(436,1148519072331514006),(443,32040223960462316294815764),(449,80273342496835),(454,887298196832829572),(455,896305396087570564),(458,30225949706249592599814150),(460,1459212463857246212),(461,1459221259950268420),(469,1026937276964839556),(473,53332018757685),(475,1468220762757849094),(476,1468229558850871302),(484,1040449722765156487),(485,1035945575865442438),(501,30239321489415),(504,15053020595190753755202),(506,923326993851793540),(508,722988418740655753939327975428),(509,932334193106534532),(511,32989308690468),(512,986377388634980484),(513,34088820334630),(514,119860593524899),(517,57181383303245),(535,38387453479846891496267846),(537,968383332164452484),(538,125908847100117),(540,9445877009802451091630),(541,8191295734861366821014),(573,207993875794555024665588318212),(575,4501446957881608413234),(581,7969876198701979140116),(611,52232909922324),(613,14905252968024146075666),(616,9371954918370892693659),(640,123160135106716),(642,959375034069352613),(653,108312969494662),(667,123709353934984),(674,262460819671553603842240454660),(675,572024229798355023),(684,224307217989731),(690,141574414344795455705906609469708533162005),(710,8302034753243591942211),(715,1035953266741813289),(718,129757741613093),(726,117110270566547),(731,15089936610131060293671),(732,1013430876867526816),(736,1639370194458083372),(740,130307430383788),(744,1648378493358686254),(745,1648386740299874350),(751,1144045712428351662),(755,207994783005536658841307095046),(759,77379960255384546129690686),(797,14563614787),(798,37935298805765),(810,1751936540138848260),(811,6509740040),(812,1769950938648330244),(813,1787965337157812228),(814,414377898519330836),(815,1751958533056086060),(816,1823994134176776196),(817,3837107435808439205893),(818,1842008532686258180),(819,31435797989182994966487072),(820,19948751844240868136501252),(821,3252489),(822,3318025),(823,3350793),(825,3318031),(826,932341890627543180),(827,3959873568),(828,3318037),(829,3350805),(830,58830852235332),(831,6174416941),(832,262470492037476332793191841836),(833,32040113316027771843526676),(834,3318043),(835,3350811),(837,3219749),(838,3252517),(839,31435797971164746018529300),(841,3350821),(843,3252519),(844,3285287),(846,3350823),(847,1769972931565568044),(848,14646976032994075500562),(849,1783483730447679532),(850,14757656497436332810258),(851,1819512527466643500),(852,1842030525603495980),(856,140202833838240),(857,846777347407683732),(858,14905230450026009223186),(859,14352044320389790793794),(860,14499618272979467206722),(861,14794766178158820032578),(863,38085074311363111413989420),(864,31435797944143148388524052),(865,7248502869),(867,207993875794555023565875363844),(868,3252549),(869,990909029164687517),(870,3318085),(872,3187015),(874,3252551),(875,3318087),(877,14942340130748496445506),(878,14757800630218742456338),(879,14610298737421724516418),(880,218259904036963),(881,69826370846779),(882,139652406165606),(883,468430992873758767),(884,70730204196258027511496836),(885,572024229395554366),(886,468429889805295621),(887,3318097),(888,3219821),(889,3252585),(890,2150173130585465956269840052797468),(891,3318109),(893,3318111),(897,2150158273189152981948456065581074),(898,80273342496875),(900,756685010740740136),(901,1026900988382969956),(903,954843394345042004),(906,1143994578694602878),(910,963850593599782998),(912,436899746557763616),(913,819735405523927094),(916,1035908187637710950),(917,1008886589873487968),(918,810728206269186100),(920,1153061705090981983),(921,657604719426961424),(925,980480551227332701892322541600),(926,3984965149813551570985),(932,67958890902716908795147193889167917060),(933,3837377684775725506565),(936,1013428127618597000),(942,125907236061293),(949,468430991934283783),(952,69826371133527),(954,140754602811568),(956,53332018872340),(958,140203035205839),(959,1031432077813973052),(960,7248511029),(961,3837377668281373466665),(962,311992928758668593755471593516),(964,990910679572062229),(966,53332153114644),(968,555398979095633246016793568039745943519236),(970,102814404739219),(972,7674633757517434462344),(973,252559716987521837668862312452),(974,125909182619784),(975,69825498677335),(977,245029392392113664353032875967332036542468),(982,8412544059460069523593),(989,4464575992130506637319),(994,1117012568181407864),(1001,8302025743299115614368),(1004,90552450345192613884011887178651272911795610219331588),(1005,1031448024222597253),(1012,1002768005627685544232784904196),(1016,9408893443614701092999),(1018,17282012711237326575327518455906025508),(1020,828761848581095557),(1022,12080873533),(1024,1148541614803321039),(1026,4464575992130506661895),(1027,972895730300346391),(1028,69825297080375),(1030,1116972980930379896),(1032,118211795779732),(1038,8302034753247149031569),(1045,17613609726801645310645872814238875652),(1051,7248535643),(1056,423388948346871841),(1060,1842020080779714564),(1064,7248240693),(1066,8302003224201131196573),(1068,100616589262888),(1069,6936804533563372576901),(1070,8523595838),(1071,51682885672982),(1072,6383316631413488566420),(1073,6778691661),(1074,14905203422929881440260),(1075,8523374642),(1076,46733271195701),(1077,46733271162933),(1078,3837386676579804168214),(1079,53332622811168),(1080,47832447057940),(1081,67624126308374),(1082,1013432525396541492),(1083,51682885394454),(1084,34088551882774),(1085,50583374045204),(1086,123709488226454),(1087,846777347407536261),(1088,118761551200389),(1089,118211795656837),(1090,8302034753247350751389),(1091,3557179421),(1092,495453140528439366),(1093,51682885673030),(1094,9408695258289840373902),(1095,12950091770787864870978),(1096,572017632124526614),(1097,103366442524805),(1098,120960776315085),(1099,6863004042621361627236),(1100,1013428677843796103),(1101,69827176415287),(1102,1153058408301502633),(1103,8301958157414907936913),(1104,8412724170455587283040),(1105,990910679573176468),(1106,1153045214430691488),(1107,30240126828564),(1108,139654687866966),(1109,16711139414),(1110,959370087072440467),(1111,12818186272),(1112,123709555245192),(1113,7010591510958125162646),(1114,1031427680908943508),(1115,47834460618772),(1116,69825498669118),(1117,382843355748802580),(1118,9445881507353825247392),(1119,1144045712428294318),(1120,1153052360450875589),(1121,14429741110),(1122,69822679662614),(1123,32989040254996),(1124,454896551270359060),(1125,12281626691),(1126,8523579452),(1127,69822679760934),(1128,15369674916),(1129,118761014722696),(1130,118761551667336),(1131,6174507059),(1132,105007051849766),(1133,13540387581146570522690),(1134,274854729019115366590001463342),(1135,743151116342337574),(1136,144296839291692997547935750815164783443972),(1137,17614360195764021198591594200123359236),(1138,32989040255012),(1139,262473514794756239832709087236),(1140,554002134774620196),(1141,572010484829143110),(1142,53332488618001),(1143,69822679744544),(1144,3837386668333064380454),(1145,34088551882790),(1146,3837386693623106936873),(1147,846777897163399315),(1148,6107603012),(1149,8523710556),(1150,54431530385428),(1151,6510329948),(1152,6510329941),(1153,5704704053),(1154,3557179412),(1155,50583239802933),(1156,9445804951108767580364),(1157,3557163040),(1158,572010484829044791),(1159,11878760480),(1160,1643872141999194156),(1161,98966516178965),(1162,114905475416096),(1163,125905088233564),(1164,6174711861),(1165,8523579445),(1166,6509723656),(1167,8191210155471317213334),(1168,22542136033297),(1169,38387896255756103330676780),(1170,50583239688245),(1171,67076383940677),(1172,81919790981188),(1173,1031425481885720733),(1174,1121496924677243028),(1175,810740298078134312),(1176,6510256181),(1177,59379802611732),(1178,7248511027),(1179,486445941139210300),(1180,8633927506343123763357),(1181,70730019589193055906054301),(1182,6174695484),(1183,50583239688252),(1184,122060556427421),(1185,140202498285725),(1186,53332018757661),(1187,269902968788186869195566759980),(1188,1121499673590669445),(1189,101167217877140),(1190,46732801359908),(1191,1121499673590669476),(1192,104466222637213),(1193,69825297104947),(1194,572008833883758630),(1195,436895898602676292),(1196,47834259308599),(1197,436900846605959197),(1198,53332622934045),(1199,47834460635191),(1200,122602056810528),(1201,8188076061),(1202,1837529677708247086),(1203,70730462401132714161053846),(1204,9999482902),(1205,47834460635158),(1206,30240126844950),(1207,9194176534),(1208,3221594144),(1209,118761550749717),(1210,47832446869511),(1211,572010485164728352),(1212,8188166197),(1213,29139205685253),(1214,50581561843732),(1215,47833453879334),(1216,7674624745369370738828),(1217,117108525678739),(1218,8117553784115428565140),(1219,81919790981202),(1220,311992929939422362203222278210),(1221,32988100558865),(1222,4095641094161963606038),(1223,8523595831),(1224,69825498636343),(1225,46733271146532),(1226,55531041890345),(1227,108307734503444),(1228,1153045214430666912),(1229,9371959420870940672028),(1230,47832447033364),(1231,393245),(1232,67075914039325),(1233,1747442840008957956),(1234,47834460299284),(1235,4058752127208035762198),(1236,819740899793092629),(1237,5839167517),(1238,7674638264415596716168),(1239,46734747344916),(1240,69824693108765),(1241,314470321470415540720478142508),(1242,66498779058369931112103972),(1243,9445746396616225038496),(1244,9445746397715736682656),(1245,77379554463061318959366301),(1246,846777897163235461),(1247,140753462108336),(1248,8301827554674377605256),(1249,8191210148874247389329),(1250,936845490254913671),(1251,140753327890608),(1252,59379332644893),(1253,1031425481885515909),(1254,495453140528439334),(1255,8191183131675536392342),(1256,8301827554674377588872),(1257,544992186539229222),(1258,1071978770998018193),(1259,123709555261576),(1260,1876173),(1261,46734747541533),(1262,8523726910),(1263,140754200305848),(1264,1040455223477338247),(1265,100066027610166),(1266,126454307012669),(1267,125355601207437),(1268,16711950520),(1269,486445941139406884),(1270,262468981064678267941168398340),(1271,8295763045718866702401844147273732),(1272,1787965339640979460),(1273,64079746868077093224218708),(1274,17594132267013),(1275,495452590638030889),(1276,15089616805076205092868),(1277,2150190453584733520903729460592644),(1278,4685909891720273322016),(1279,1031425481885687956),(1280,118209647976595),(1281,279253416822448149),(1282,34088551628819),(1283,4161200147),(1284,81919321194564),(1285,572010485097603104),(1286,391851654649405462),(1287,4501496501875354673202),(1288,74960079244608755796574328),(1289,46731995906053),(1290,990910129817165981),(1291,1648386740299874343),(1292,14647174191377277050886),(1293,990910679572979869),(1294,1823994134915096582),(1295,62870636594536924620849285),(1296,69822679752751),(1297,247725470047715335),(1298,1144034165945630846),(1299,7674638256169058181253),(1300,76775201828339497806086180),(1301,6510051376),(1302,122060287959175),(1303,53332018855968),(1304,876604),(1305,876636),(1306,544994935452770340),(1307,11953868503918561271817),(1308,20272877098944614066588075082010214406),(1309,981902380337037398),(1310,549493036112371767),(1311,6174507067),(1312,74961075454361527884324984),(1313,1117010915222388856),(1314,2576128491365168170659189658861612),(1315,69827176046639),(1316,6174711875),(1317,9999482888),(1318,8523309088),(1319,1031424932129874068),(1320,32039854998555396720312336),(1321,1819512527466668073),(1322,3099395315889445421062),(1323,6107603004),(1324,55531511849020),(1325,36573843421021260946530345),(1326,423386197419933718),(1327,262462330902642123870004674578),(1328,69822209974304),(1329,4685941425713019543593),(1330,30239858483222),(1331,468400752277372945),(1332,136353871282296),(1333,136347898544214),(1334,262473817100029646078455365636),(1335,57181383336013),(1336,6752264987947735572520),(1337,753723),(1338,3837386691975785865248),(1339,1153061707843240112),(1340,486445941273698372),(1341,468429892825489444),(1342,8523702366),(1343,8523595835),(1344,50583642480708),(1345,990388907281733631615105925138),(1346,6510067765),(1347,108864805675144),(1348,12684083232),(1349,572024229395554336),(1350,4021863141561068068946),(1351,136353871233078),(1352,4021845122763840700453),(1353,468430992873914404),(1354,1837515932202229766),(1355,999917878961037335),(1356,140753462198321),(1357,136354073288824),(1358,3837386693622704234528),(1359,53332488609824),(1360,8634058124478226407589),(1361,122408425186410819356295234),(1362,119688342092277903713206338),(1363,6612323053149729590709282486427670),(1364,53332622876704),(1365,53331481591825),(1366,436895898266763281),(1367,53332622442525),(1368,103366442524835),(1369,55617265892057517652615236),(1370,959366236432547868),(1371,8523620381),(1372,7674633752568625479820),(1373,4161011741),(1374,7859209291242790887558),(1375,1040453574210543639),(1376,8412688191692588777604),(1377,118760544542855),(1378,8412688191693260423366),(1379,972894630655205523),(1380,123709890469955),(1381,8523726942),(1382,981901280825409620),(1383,66498484090639526938181777),(1384,936844940499099788),(1385,136903559659574),(1386,1468220762757849127),(1387,4021840609817492029444),(1388,269901155104287026273338302525),(1389,4021863141561068118101),(1390,792726454291169289),(1391,56628540227631),(1392,17614360195764928077450771906454241284),(1393,468430992672694351),(1394,906210193757602915668940144678),(1395,32988368994321),(1396,15905554492),(1397,8302034753247149424800),(1398,55531511914501),(1399,140754200207544),(1400,53332622876701),(1401,1153045214162182304),(1402,1153047412648550576),(1403,1035953266741813315),(1404,15952663001182005323420496666931806212),(1405,62870636653085369849487496),(1406,15369412781),(1407,824251100920053800),(1408,6678478045741919027240),(1409,68010194880076613185478804),(1410,125909182677205),(1411,1013430876867567764),(1412,68010194880083211127685268),(1413,1031425481885589637),(1414,53332421566496),(1415,6174384160),(1416,1153045214564909216),(1417,1153045214564901024),(1418,5839020087),(1419,46734747664437),(1420,5704802357),(1421,1946337300),(1422,8302034751047790600349),(1423,120960776315013),(1424,8523522077),(1425,53332488618013),(1426,6510256195),(1427,53329870954518),(1428,6509740052),(1429,140200350539933),(1430,118761685901447),(1431,15502852163),(1432,1153061707239112879),(1433,1153045214564942039),(1434,77077654891907956163715217),(1435,990910679572783237),(1436,8302034753247350751377),(1437,8302034753247350358161),(1438,9408852909568585629841),(1439,3557179428),(1440,8301967182757513920662),(1441,544991084745760809),(1442,69825498636355),(1443,8449437547608025669798),(1444,441397847553171511),(1445,549493036112338997),(1446,1031427681110368425),(1448,1153061707440578750),(1449,32988570296337),(1450,125908578640020),(1451,14429438019),(1452,1153061708313141438),(1453,140754602811582),(1454,8818579613909079687364),(1455,8302034753247350726816),(1456,129757741752484),(1458,1013431976714764445),(1459,1013430876934693021),(1460,69824827285557),(1461,15053034108739421585474),(1462,14227628085),(1463,47833453936695),(1464,391859900516835360),(1465,123153825849411),(1466,69823015346208),(1467,118761551667348),(1468,4161183776),(1469,6510313552),(1470,53330475032593),(1471,136904298922168),(1472,8302025743848535875744),(1473,9445881507353825247377),(1474,69827176546359),(1475,2576128490155799620174094440783916),(1476,8191327264457945694343),(1477,761199607497760904),(1478,9445746397716005191837),(1479,69822679760918),(1480,7563957791726800871560),(1481,9445746396616225063119),(1482,47832917008437),(1483,15839568085),(1484,1153052360450580625),(1485,828758550046343304),(1486,4161241117),(1487,507933),(1488,15101255815),(1489,1153045214564941984),(1490,22542136016913),(1492,727940178971584252433408524294),(1493,1013406683718885509),(1494,1031445275444158612),(1495,1153058408301519017),(1496,436900846270341129),(1497,53332018757692),(1498,959366236768223379),(1499,51682885484599),(1500,67076383744045),(1501,123709555384525),(1502,391858251249369095),(1503,727940178934492589958258294790),(1504,125908847091925),(1505,544996034964398118),(1506,572010484829167638),(1507,136903963353236),(1508,4161085457),(1509,14832099388),(1510,959374482702590012),(1511,959367338091946117),(1512,9150648037080624136368),(1513,828762948495523990),(1514,828762948495548566),(1515,1153061708313141311),(1516,463926291520102436),(1517,1116968032187777040),(1519,8486529173794392449040),(1520,9150242661430939549736),(1521,7564052382712339865754),(1522,123314344747336099095494722),(1523,2150190453584475230457900507906052),(1525,468430988847120391),(1526,2990417),(1527,5839044627),(1528,33539064520742),(1529,47832446959624),(1531,1153045214564942037),(1532,3099395315890183536646),(1533,51682885648403),(1534,9371702663459204046949),(1535,311992929976338370547801489474),(1536,76771438557433324471173196),(1538,47832447107091),(1539,67075914219597),(1541,14315123789751604518916),(1542,51682885427238),(1543,702640713217318928),(1544,981897982155816976),(1545,9445746397714998100125),(1546,9445881507354093674656),(1547,8188035117),(1548,4026900497),(1549,999917878961578119),(1550,69826371084375),(1552,572017629976780822),(1553,30830486412040401280090116),(1554,2576128491667288936085707345477676),(1555,8634089656273022886021),(1556,8486529194685113376822),(1557,963887429252317270),(1558,262463237744553761983627837444),(1559,1652857348336697348),(1560,2150158271677774314969489413120046),(1561,76775497444674020832575662),(1562,130855843766437),(1563,136901412503606),(1564,16711139382),(1565,262460819745340580137078677510),(1566,16711139430),(1567,1008926177124515936),(1568,262470492037476332790507159556),(1569,14905446626106859135008),(1570,6510329885),(1571,4058752127205888016406),(1572,144295842390971137499199861702962712723460),(1573,116558701961237),(1574,846777347407683748),(1575,119687567288493311217205314),(1576,1648378493358686257),(1577,5922731030750571264488588374769668),(1578,1463728156904374316),(1579,262474119257666047147430658054),(1580,463904850171043881),(1581,463922444504588329),(1582,3837386668332997222408),(1583,4685972946511357853718),(1584,130857387212871),(1585,6510067760),(1586,423386199232012307),(1587,99516809379901),(1588,3557064724),(1589,4161183792),(1590,262474118076930293647676858374),(1591,12818284576),(1592,1819524075560099884),(1593,10773132750418941878293),(1594,468429893160902701),(1595,4161142801),(1596,314468810091802611547632033836),(1597,67076048461901),(1598,123314529255307582965866562),(1599,91813382119446),(1600,140753462198417),(1601,17614238573116594006839822205619388460),(1602,468430992672546863),(1603,279256165937225769),(1604,972886384317628497),(1605,47831507435527),(1608,1148541614802862225),(1609,8412530535465772695652),(1610,427889798859579414),(1611,3689691126247949647876),(1612,17614380530170430972451434583310876676),(1613,463918595878076423),(1614,123616465476733269268643844),(1616,14905212434527920979986),(1617,14757877189211370979346),(1618,906210194384828244073138995238),(1620,441403896880578610),(1621,9150548947441716592776),(1622,69825297244231),(1623,69824827506767),(1624,569517103277352646072343863432),(1625,9740061033046283960324),(1626,2150175606465433851069546549665796),(1627,1157548810567663656),(1628,1148548761964495038),(1630,67133437463521998369287479569699708972),(1631,22541464928263),(1633,3837314625581896466439),(1634,247614304797868557027942383620),(1635,30226355566147163803279364),(1636,247616421045323254727595712516),(1637,14315123802946817974316),(1638,17614299415393040341799765633323614252),(1639,30226355566146061204504580),(1640,7248248891),(1642,21103644626023467697563645397610700804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753081,get4 s2753081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d3e2d785b512f1 0x122442f87a31991 0xb5a3d1c471090e 0x1a3c3ab4b638676) (w 0x1e8c2388487134a 0x121c244885f1992 0x324439b47a388e2 0x217416b87d70f96)) (q (w 0x6040c6837306ea 0xb401a8a13043e 0x121c24484d50f46 0x335409e47a388e2) (w 0x3d407987d10f82 0xe1c42f81170f46 0x1e8e09884710942 0x322c3e88ccf0651))) (q (q (w 0x322c6624ba7870a 0x121c244840f070a 0xb043004bdd88e2 0xddc1ca85b50b66) (w 0x2e9e5d38bdd026e 0x21241f885150279 0x1b043e081af0fa2 0x103c1c284c70d1e)) (q (w 0x1e8c23884870912 0x322c5d341af8262 0x12242078385098e 0x4c40d78471090e) (w 0x82c64c41af8f46 0x39c07a81150aca 0x1ad2105ca6f14b6 0x180466185658cc2)))) (q (q (q (w 0x121453985630ada 0x11c425f84c9106e 0x294c65e85188d1f 0x27bc380871f054a) (w 0x1aec35c86db193a 0x1294215868f07e2 0x11c452d8a6f0416 0x3d43e887c301ce)) (q (w 0x187463d83f08417 0x4f4347c5130a2a 0x11c4073820b0e92 0x1f043d187c30fa2) (w 0x1b060d780f50262 0x1b044ac842b0f21 0x1d2438387d10d1e 0x3d43e187a30416))) (q (q (w 0x11c40d780e70262 0x1f5c28a8ccc835f 0xc3c1b482a506ea 0x2fcc00387c10fa2) (w 0x121c20787a31426 0x75c09b810d072e 0xd410d821f04fa 0x4c423880f30912)) (q (w 0x1e0d780770c2e 0x87c003837505ad 0x1dc5098489006a 0x1e23881af01e6) (w 0x1cea0d7c39312ad 0x3cc32d87d10256 0x217c08881150f1a 0x82e23884a1070e))))) (q (q (q (q (w 0x23842128bb1177d 0x19642d78be50d2a 0xe5c39e81b31092 0x217c08a8111022e) (w 0x135c24484a1070e 0x11c407a848709be 0xda41ca891c86d3 0x3d4243848909be)) (q (w 0x44408a83870416 0x82e238885f0942 0x196c42480730cad 0x14242868c4f07e2) (w 0x1f4434180e701e6 0x11c40d787c30416 0xda62048b7a835f 0x1d241f88be5090a))) (q (q (w 0x1a0c07980e7035e 0x143423887c30fa2 0x1c098820b0a12 0x2dc430787e6835f) (w 0x121c341853b10a6 0x143c0d78b1901ea 0x4c423880070416 0xce40db82d6800f)) (q (w 0x191c2618c7c835f 0x21243308c710c8a 0x103c07a8397035e 0x331a105c1150222) (w 0xdc44a944d7881e 0x135c01a894d05ae 0x1efc10583950276 0x103c3dc87ab0c1e)))) (q (q (q (w 0x1e9c07a84870912 0x45408884710942 0x4c442f81170f52 0x14c659420b800e) (w 0x129409b813509af 0xfc2341c66f1092 0x4fc3d4868314e2 0x103c3dc87ab072e)) (q (w 0x131c23884870912 0x4c43d380f50416 0xd463446c1800e 0x1efc28a83f11092) (w 0xddc08b87a90c1e 0x103c3dc87ab0d82 0x131c23884870912 0x1c3d380f50416))) (q (q (w 0xd040f041318262 0x82e3278ba283c3 0xf5a358c1970d61 0x6fc10c46c188d2) (w 0x1cee1988cd08e03 0x198a39eca190d45 0xc410f46638052 0x16cc30047498052)) (q (w 0x29403647918b6a 0x132c21686da8f47 0x29f42fc89530c82 0x18941898644923b) (w 0x27be212854092af 0x286627584db0dbd 0x18021ffc33507fd 0x1b9c18f86a30c4e)))))) (q (q (q (q (q (w 0x196c3328c2307e2 0x460088ca30cc2 0x1a8a051c2890145 0xc74300428986ae) (w 0x189e0cb8ba2863f 0x296e31b84110b81 0x1a42538c1df0b35 0x5525b8c39b0d9a)) (q (w 0x46450240918122 0x2e9e0ef83b8940b 0x172c2fe88d90c91 0x23660ef8a710b32) (w 0x24e212cc0b104b1 0x2c44b349398162 0x2426058890892cf 0x7200bc0b1002d))) (q (q (w 0x2c4010401d8162 0x1fc605887f08043 0x1ba249dc0b11275 0x2c459a46e98162) (w 0x2cd60588c2694e3 0x7ca550c0b11541 0x188451e40b18162 0x28f600b872c83e7)) (q (w 0x1a9a5d8c12305fd 0xb245074bdd86ae 0x843914a0f91f6 0x743944be9802e) (w 0x1a5fac0170042 0x32741f840078412 0x121452480e70726 0x300e2388aed090e)))) (q (q (q (w 0x2ffc21584311111 0x11c42428a490726 0x1a6c12081e89813 0x16541da86610aca) (w 0x159260fc5571112 0x174c12082870f76 0x33464e8727183e 0x11c43008aed090e)) (q (w 0x1f5a3ddc557000e 0x7451e4c1f920e 0x69c1714c278042 0x70c2e2857c98d3) (w 0x31f6195877e8387 0x323600b80210e11 0x962647c36b1661 0x3d43e04c9986d6))) (q (q (w 0x1f3c0738c9c993f 0x46c5324ca788e2 0xd5c502837f0cb6 0x29cc58786a69967) (w 0x18da659ccb31977 0x15b40de4cbd8b7e 0xe0413f837a9983 0x1e043e04cbb9976)) (q (w 0x18dc1b88872998b 0x14c2524cc798f6 0x39c42481390cca 0xfc4664c4710322) (w 0xcc52485090a1a 0x331a666c471090a 0x331e23884850822 0x3332667c5f905a1))))) (q (q (q (q (w 0x21ec238848506d2 0x3336180813086d3 0x2422669c2e917fd 0x11a43278c130baa) (w 0x28e45f38c2299ab 0x129460b8a7312ea 0x27ec6114be788e2 0x4e41b882f300b2)) (q (w 0x1aa42ac49fb97ce 0x18041ab85630b1e 0x15660668a05180a 0x331c37f86fb1965) (w 0xf8c01981170a32 0x1bee238848507ca 0x132452b8c1713f5 0x256408b842b17fe))) (q (q (w 0x2f9e3f686ff81ce 0x3024659ccd50fc9 0x65c367839b0ab6 0x334c21584a51092) (w 0x121401982e90a0e 0x1d641b487e108e2 0x32ca663c87b01de 0xba4283855b0f76)) (q (w 0x1eee1b487e1032e 0xcac3dd88b50fc5 0x331c1f484c914ae 0x38416580ef0eb2) (w 0x25623ddc13110f6 0x331e2388cb38856 0x45c252855913f5 0x132441b8a57182e)))) (q (q (q (w 0xda43dd8cc717fe 0x11c4242803305d2 0xda45f38a7310f6 0x11c4242803305d2) (w 0x71c633455990f6 0x1bec3f186370f52 0x1c2ac83930822 0x21ec07082e906d2)) (q (w 0x1f8a2acc471090a 0xb440d5856d0afa 0xcf42dd86350bf2 0x12141c887c1198a) (w 0x1bfa3ddc4710ab2 0x11c424384850066 0x1bfe17483690f76 0x1bfc20886fb1989))) (q (q (w 0x121424382e906d2 0x1a9a2acc4710ab2 0x213237dc32d0672 0xe6c60486ff8c1e) (w 0x129442486130d9e 0x29241b48bff0856 0x21ec23884850066 0x183c42243698ab2)) (q (w 0x4c452783690726 0x11c4242887b01c2 0xd0c3aa43698ab2 0x1eee19582e08d9f) (w 0x21ec0708ccd0c6a 0xda62ac83690992 0x11c41b4860f183d 0x182c3e743698ab2))))))) (q (q (q (q (q (q (w 0x27ee66786348ab3 0x2dc40de4be78ada 0x222450b89d296e3 0x30260c6872e942f) (w 0x154260bc36b0c91 0x543914c1f832e 0x26c3914cc5803e 0x59c0a2814304b2)) (q (w 0x332204dccc502d6 0x13841b44cc581e6 0x33264ac8758998f 0x1f84669c1970415) (w 0x10ac66489590a0e 0x12fc26a847117fe 0x13b41b484eb05d2 0x8da663ccc706d2))) (q (q (w 0x71c2bf4cc98572 0x331e3078cc699ab 0x12fc27084eb17fd 0x335e4af842b06d2) (w 0x4e266cc4bf17fd 0x33641b44cdb80e2 0x337630787e099b3 0x337e15782b504b1)) (q (w 0x4fe09f811706ed 0x6f2670c14504b1 0x15b41328ce38d12 0x17e401a86330caa) (w 0x4440a882d305ae 0x339600380f5022a 0x962673c1c71899 0x24ac1b1c36706c6)))) (q (q (q (w 0x22240eb884505fe 0x434309884d0b36 0x1e942158431094a 0x11c43eb8ccd1802) (w 0x1dbc27084eb097e 0x331c3f6836909da 0x33646728c948b37 0x13ac270880f08e2)) (q (w 0x166c663833d06d2 0xda6663880f19ae 0x12222cdc8410a7d 0x11c466288490c7a) (w 0x15042128be48c7b 0x12841c381910c7a 0xda4238859b10be 0x15040378c888b37))) (q (q (w 0x7046264c898276 0x8400e8022992b 0x293c4184cc5802e 0x183c3bd4cc78f96) (w 0x21043dd8cba99af 0x128402b866101c2 0x292423884850066 0x1eee42f887b0196)) (q (w 0x1eea1bec6e706f9 0x14b431347bb86d2 0x210632787590c4f 0x337426a84ed0c1e) (w 0x1f023ddc59b0f76 0x1eee3dd8a498c1e 0x8b4040877517d1 0x210460984f51956))))) (q (q (q (q (w 0x26a41c881970c9e 0x11f4243848501de 0xeb40988617093a 0x26a629684710942) (w 0x26a426a84ed1081 0xc2a420cccd0fc2 0x185c3dd88410c1e 0xda40d2859b06d2)) (q (w 0x1eee19e8ce48b37 0x210619c81b705a1 0x166c42f8b190f75 0x74646459b86d2) (w 0x2fa600e8be89353 0x2f92646c9ab0edd 0x18f60c8853f0c7a 0xe4c2ab8b0f0021))) (q (q (w 0x211450c8ab30fb2 0x4ac0798a4f0cb6 0x184c426880f01c2 0x463f687bf0fae) (w 0x2243ecc0a7017d 0x1d3c0af893908d6 0x21140c68a4f19ce 0x238401683970276)) (q (w 0x1224243840f09b6 0x26ac3b781970022 0x20ec08881150f4a 0x184c42683af0c7a) (w 0x1c3df87d7199a 0x11c425081a50fda 0x166c1b4880f10be 0x203c1b4885f0f76)))) (q (q (q (w 0xa0c0f540118b36 0xda66028a0502bf 0x21bc424842507e1 0x4ac07985411416) (w 0x1ca22cdc3870a1e 0x2124347463d8c26 0x2386003813e8f77 0x22ca559c1f51761)) (q (w 0xa1c0f54be586c6 0xd6461082f30b22 0x1a6c36b83b89977 0xa1c02c8cd983d6) (w 0x129461082f30b22 0x441ac851508e2 0xa1c66c4ce5800e 0x191c4aa842d0b22))) (q (q (w 0x128402b800706b2 0x2556008885f08e2 0x336608f81230e55 0x11c424183970d05) (w 0x16fc0dd4ce9800e 0x12242b7857301e6 0x20cc601855719d2 0x11c434786930c26)) (q (w 0x1fdc28a8513000e 0x442878131198e 0x196434a8cba9807 0x281c17980f300b2) (w 0xd6408b88e112be 0x1c3fb8c030fc2 0x1992601c0110a1e 0xca265dc0e701e6)))))) (q (q (q (q (q (w 0x1a3c289887b19d2 0x31ec23884a5070e 0x283a194c0110c3a 0x3cc24188e714e6) (w 0x1454289832901ce 0x11c425283870d1e 0x283e008861d18f6 0x22405382ad1381)) (q (w 0x6340b387391272 0x14c094813901ba 0x121465d84d5009a 0x4c424e8a0f0912) (w 0x11c425283870d1e 0x26ac3ac81970ef6 0x1ad24e0cc030022 0x23ec2b18601019a))) (q (q (w 0xcc24188e714e6 0x18f22b1c6db0c3a 0x39c0798c9d0ff2 0x1222663c38708e2) (w 0x4c46638ceb941e 0x11c425283870d1e 0x2704091811f0022 0x26a4e0c9c1199a)) (q (w 0xae406280a71272 0x63439c808908d6 0x135402680530272 0x283c24484851976) (w 0x12941c3868f0262 0x1d640cb877b08e2 0x283e60180111356 0x65c0b389cf1271)))) (q (q (q (w 0x331c3b387970286 0x13b465d804d076a 0x11c42b1848509aa 0x300c28a85130a0e) (w 0xe1c347861d18f6 0x4c466686130022 0x270423884a519d6 0x33543f149c1941e)) (q (w 0x32ec2448391072e 0x44238868f0f76 0x4c4507c11505d2 0x65c2c64cc79382) (w 0x3cc3dd875b1592 0x300c00885071356 0x51444b458d9382 0x273c49c816705ba))) (q (q (w 0x293c6348765032e 0x13541c287bb072e 0x163443d8489134a 0x300c008850708e2) (w 0x331c66689c1021a 0x45c672458d8262 0x12222c6c58d0f77 0x3322194c4710652)) (q (w 0x1d14649808903ea 0x18ca44bc3970eca 0x71c673832b0eba 0xb409d818d112e) (w 0xca45078849199a 0xfc41c8861d134a 0x1454289887b081e 0x11c40708489070a))))) (q (q (q (q (w 0x12241c288e10022 0x4c4238858d01c2 0x31ec23885628263 0x3cc42445638c3a) (w 0x187463d84db07e2 0x122424284a1070e 0x10b4008885f08e2 0x4423884a11596)) (q (w 0x28e23aec1310b1b 0x2472065c0cb0906 0x315c2c5860101a6 0x10b4065887b09b6) (w 0x21745658c7b06b6 0x15c1c38a7f0c3a 0x4442f84710942 0x2554098875d0197))) (q (q (w 0x184c65341318262 0x3cc3e087c30d1e 0x4c400884710912 0x31c04b89668b17) (w 0xf6c0e182b906c6 0x63439b808908d6 0xb40cb87cd0276 0x1a0c086875719d2)) (q (w 0x158c19489a510f6 0x1ddc3e184710d1e 0x162c1c8850f0f96 0x1e9c3e085130a2a) (w 0x4c60988011000e 0x6444f741c38b1a 0x4c406581c28653 0x32c3dd89548197)))) (q (q (q (w 0x4c613282d08197 0xde20e1cc7113b9 0x2c5a2b1c64318a2 0x9622c5c0cb08e2) (w 0xde22c6c363123e 0x9942e04683948e 0xcf431982d70ada 0x1b6c38c80cb0906)) (q (w 0x144c28a861d18f6 0x162e2c583850022 0xb5c13280351981 0x241a3aec33d0c66) (w 0x162e23880cb0b16 0x3a407c865b1431 0x1d723ddc489090a 0x18742418a190d1a))) (q (q (w 0x15c565842d0f76 0x10b62388b190942 0x255c07480f91859 0x10b446684871772) (w 0x128456580570516 0x187442e8b1910be 0x32c008800708e2 0x16d45c240118b16)) (q (w 0x211a065c0110b62 0x7a42ca80e98c26 0x16c41218ca30d32 0x1fe2216c7e70b66) (w 0x4d40c287690206 0x32408880e70e0a 0x12941da80e88193 0x3243f3842d022a)))))))) (q (q (q (q (q (q (q (w 0x11c432183511566 0x1c3dc85b10b6a 0x1f4406587e7199a 0x183c42940c98022) (w 0x32600887e70192 0x120c33e88b5107d 0xb457c40cb81c2 0x32c244813712ea)) (q (w 0x18cc318832b09c2 0x45c40183ef0b5e 0x1c3dc87d112be 0x11c42da8601058a) (w 0x69406480110b66 0x16bc2da89790192 0x24b43d040078022 0x2032008c1a70eee))) (q (q (w 0xb82064c123023e 0x182406489cf1272 0x27a43ea40cb8ff2 0x3a2216c00701d3) (w 0x4428381970196 0x1db2065c00701c2 0x32c304858b81de 0x182441c40cb800e)) (q (w 0x143c00380cb0cfb 0x1a6630788568197 0x18243ea475d8c12 0x1d76003875c8f77) (w 0x1d7243dc0ef0edd 0x2f9449c40cb8196 0x1fe406482e11296 0x1c07080118022)))) (q (q (q (w 0x1d7630480070b16 0x1282074c00701d2 0x166e238885f0b36 0x32c07489010f95) (w 0x13844bb40cb8eba 0x1d7641c80e98322 0x3252008c0070021 0xbfc1b383631272)) (q (w 0x40c40681f50192 0x1c3d0801101fa 0x1c4d2876c8023 0x22d6590876c912f) (w 0x18240658011112d 0x32e30187d68023 0x4600380110f75 0x4418283010fa9))) (q (q (w 0x16c0944011800e 0x1eee16e823501b2 0x225e66f8be1046d 0x1e84104814501ba) (w 0x27c0448cc891c3 0x23840b18167083e 0xa5c14a817a813f 0x241e0c68138883f)) (q (w 0xabc11b806f17b6 0x24763d082091272 0xf6c496cbe30755 0x3640948be100d2) (w 0x1eec47081c1013e 0x824234891d10b6 0x127423e8197021a 0x24e2034c0070ab6))))) (q (q (q (q (w 0x36406e82e1083e 0x141c03480670252 0x12743d08197131e 0x1c45a80070fd6) (w 0x440868bc51072 0x13d43e24067800e 0xa5c14a817c80d3 0x27e3d08939123a)) (q (w 0x8240a28143112d 0x3f45f040dd8f42 0x216c10482dd046a 0xc9c4968caa8253) (w 0xb8407e8be1101a 0x3740bb81790536 0x11f442d81970412 0x27c31c855b093a))) (q (q (w 0x65c08b898f0a0e 0x45c63f80070fd6 0x27e00387eb06b2 0x20e406ec1171789) (w 0x1c00887eb013e 0x19e00388b500ce 0x27e22c84650f89 0x1a2193ccb317fd)) (q (w 0x193c1058c130efa 0x1eee5958258883f 0x225e0cb852d083d 0x1c03388570ab6) (w 0x1ac1c88caa91c3 0x3f410388b717c2 0x11f416e812901c2 0x4a642d8209093a)))) (q (q (q (w 0x2562103c96f1735 0x7144b78ac1075a 0x156c238847d040e 0x64400387a11272) (w 0x4a40fc8a10840f 0x1eec0e082b505ba 0x8da094c85b0f42 0x2f8409482af03e2)) (q (w 0x81c42d88f7101a 0x82423e84bb022e 0x1c41c849d0fd6 0x19c42b801111c2) (w 0x162c4d74067800e 0x1c094c76d08e2 0x6143b6406780ce 0x81e29587c483f3))) (q (q (w 0x32e211bc5310f89 0xbcc1ac88570a5a 0x8c40eb8299052a 0x2d343d08939055e) (w 0x210c3f58129038e 0x1fac08b80071072 0x3841714295800e 0x13840e38471090e)) (q (w 0x19c4218011052a 0x24e43dd4067800e 0xa661a1876e852b 0x308a25dccbb07e1) (w 0x135c4ac47bb80b2 0x135e08b8135026e 0xfc442dc3930ae5 0x27a403348e19976)))))) (q (q (q (q (q (w 0x24b61ad885c923b 0x1a3a4aac0e90fc1 0x217c2388c9b1976 0x1814419468f822e) (w 0xe5c244468f8d1e 0x2864335896789ae 0x1454104848708e2 0x1a3c08b847110be)) (q (w 0x255408b8bc51062 0x2474033801105d2 0x2556301883a8d1f 0x2696033868f1871) (w 0x16f46278c9b0cb5 0x27be27086369383 0xb7434081ab10b5 0x27bc19583310682))) (q (q (w 0x14fc2868b0d1382 0x216e2ab847109c2 0x326c330886511c1 0x3842ab885b0476) (w 0x143458680f301ce 0x64423884e10a7e 0xba41048c3d022e 0x24743478955134a)) (q (w 0x211211dc01100ce 0x1a3c11d885b8c06 0xebc253423b80ce 0x64411d887091c3) (w 0x19c48e868f12aa 0x24e416f423b934a 0x1cac040823503e2 0x26bc3b180fd0206)))) (q (q (q (w 0x1de407084710f1e 0x3844f481c708e2 0x19e11d806713fe 0x7c627a84fd0041) (w 0x32a11dc0670859 0x8ec3e5842d978a 0x1f0400387d5022e 0x259a033c01100ce)) (q (w 0x28641f8866b1976 0x11c408b8c9b09d6 0x19bc65d84d68477 0x12141c9839707e2) (w 0x217c28985150476 0xba423881171936 0x1c00887eb0412 0x314a11dc067060e))) (q (q (w 0x158a347c3410c5e 0x1454079868f06b2 0x122430e811710be 0x120c26b468f88e2) (w 0x1a34392868f072e 0x13ac50c86db0cd6 0x217c289851508e2 0xc1c3f5823b022e)) (q (w 0xba40338209000e 0x78c17944d78022 0xd6408b86430ba2 0x1b6c65d87250c3a) (w 0x1214243839307e2 0x144c28a82e908e2 0x443f5811710be 0x135c0338307000e))))) (q (q (q (q (w 0x19c18388430476 0x225c09441e3800e 0x1c18388571072 0x212a0f1c06703c6) (w 0xfc464e823b8c16 0x2c345e2885705d2 0x14343bc80f301ce 0x45c23884e10a7e)) (q (w 0xc1c00381910fd6 0x29bc0f1801100ce 0x19c18380071086 0x135e669885683c7) (w 0x1714058834b05c9 0x33542bd83cf0bc2 0x2e8c2a68c9b1096 0x145450c81970cb6))) (q (q (w 0x4a40e3811708e2 0x39c070850709aa 0x135c234800701e6 0xc1c28384d50252) (w 0x1c1838839000e 0x1d345ed8b8a8163 0x63443843cf8412 0xbcc0eb81c7079e)) (q (w 0x1fac08b82e90162 0x135a058c007060e 0x4a428380b106b2 0x1c18388390fd6) (w 0x2f6c11940b189aa 0xdec1bc818d053e 0x1ac442b43cf8412 0x4a426a80b1131e)))) (q (q (q (w 0x1c18388390fd6 0x75c63383ce8163 0x11c44c381c705e6 0x1f121e7c307022e) (w 0x304c32484f50bb2 0xd44283864f0416 0x1c41c819710ae 0x2c41e7835910be)) (q (w 0xc1c3f58129022e 0xe442bf40b1800e 0x11c405884e1090a 0x19c00881e3038e) (w 0x1d5c26a8b8c80cf 0x1f543e584b909da 0x1f2c3288507000e 0x217c03380070faa))) (q (q (w 0x19c00887c1022e 0x65c3288b108163 0x141c00387d50972 0x2edc03387cb1226) (w 0x121c03380110f82 0x32a058c4710162 0x443e080b106b2 0x2c603380070faa)) (q (w 0x1c3ea81170859 0x2c400880670f82 0xebc28a84a08023 0x1a627e806880cf) (w 0x2c62e1839f0af9 0x4a628f85290f89 0x15ca0f1c535046d 0xd6c341420b859e))))))) (q (q (q (q (q (q (w 0xb3e1c88a08846f 0x15f21e7c5cb0b3d 0x50c406442d874a 0x1786590875889af) (w 0x1eea01ac0351175 0x129442f82f10856 0x21ac3f0468388e2 0x1ac602885988d1f)) (q (w 0x1eee27584db0d01 0x17022b3c5670911 0xd9448f48979222 0x244e18289de9223) (w 0x14b448ec4b91621 0x259e4ed8758923f 0x261e03783ad07b5 0x1a3e19e89310d1d))) (q (q (w 0x31024d2c697189d 0x247a4e0c3b5075e 0x79c616491f832e 0xf3e1d683ce93b7) (w 0x6f24efc0a90189 0xe5c65a42eb85d6 0x27be2388489090e 0xb5a4ffc35317b9)) (q (w 0x2246584a098056 0x284608d8c9a941f 0x248251cc35918b1 0x63c5d24921831e) (w 0x2b062908be894ff 0x167a564c11712d9 0x9cc0614b178bae 0x2cae04487989633)))) (q (q (q (w 0x1f2a5a6c4b90fc1 0x2ac12c4b8b93d2 0xe940e6857e971b 0x2e8e5fe88449737) (w 0x222a564c1df1591 0x2d2c3e8488b870e 0x2c5e1de8b169697 0x2ee62ea85d71449)) (q (w 0x166a5e2c36504b1 0xac44d6459b8a1e 0x52e0a584d297bb 0x1d8a5f1c2c105a9) (w 0x75c1e74be5830a 0x19041aa89b2879f 0xd9464c4bfd8c8a 0x2e4e2288b9286cb))) (q (q (w 0x4ea601c4490a81 0x1bea629c079031a 0x1b6c6384c598cc2 0x324e039813898cf) (w 0x23d264ac1ad05a1 0x66464848f58b46 0x21560cb88549923 0x27b248ec6511239)) (q (w 0x169462e49ed8712 0x308e1c38c2298bb 0x247a1cac3870729 0xe14473491f8ca2) (w 0x315e1c38c5691cf 0x23c24e0c3871381 0x241b448f183ca 0x248e53e892286d3))))) (q (q (q (q (w 0x2be2341cb150d05 0x14c1ca4af9870e 0x326618389e8872b 0x152a07bc34901ed) (w 0x2472560cb931582 0xefc1ed4c9b8a0e 0x81e29082069947 0x16361b189c30b19)) (q (w 0x26e24e1c1a50fd5 0x10c1d549b98a52 0x25be4b783da8087 0x241a653c18b16e9) (w 0x1bc1ed490780f2 0x32ce07787529957 0x1e8414a81e3182d 0x32d60778754982f))) (q (q (w 0x256417980591845 0x281423880f3022e 0x2cae2368b2a9973 0x147c3f880211479) (w 0x1ed42d087b68fe3 0x16944194a3d8b2e 0x16944264cc18f66 0x11445c04cc78f7e)) (q (w 0xddc28a8cb888a3 0x21321bbc1a5022e 0x1f3a65cc8450b42 0x20ca664c7cd0b42) (w 0x161c25048a19142 0x334e0918714999b 0x4e428689751845 0x6440d2811712b2)))) (q (q (q (w 0x337e23880e701e6 0x337c20485a1192d 0x256409c854300a6 0x1c0738191022e) (w 0x11c424384850066 0xe5421289ee992f 0x4ec4758a7d0a82 0x4d429f811109be)) (q (w 0x222c2388191116e 0x16843cb488b8a1e 0x182c3d247938f26 0x337e088813493df) (w 0x6bc16b81b90339 0x339608a84a2835f 0x1532674cc7106f5 0x1fc3d14ceb88b2))) (q (q (w 0x7f60fe83c50246 0x29823d1c0450935 0x65c40e4ced8542 0x24c082816a903b) (w 0x33c62158c2299df 0x51c0b78b35017d 0x5f259ac16502df 0x312679c52b0152)) (q (w 0x10de054817d086e 0x5ba67ac0531845 0x1a9a0b7c093032e 0x1a9a67bc32f067e) (w 0xb4a199c333068a 0x31845b74345857e 0x31fc08b8c210b96 0xd6467cc11718c3)))))) (q (q (q (q (q (w 0x11e43c8869e99f7 0xc4c0f5879b0d2a 0xa0c015897504c6 0x2e541788bf3118e) (w 0xb9c17482bd114e 0xf3c44841eb822e 0x1cb2131c90d14ba 0x116456643cf81fe)) (q (w 0xb5c12e83809123 0x45c131490d8672 0x2244ef42638a1e 0x2eb62598bac99fb) (w 0x101400e80210719 0xdea1d3c3a9074e 0x45464943a98322 0x294a67fca1d1927))) (q (q (w 0x34061c0837b06aa 0x33d20a4c1490041 0x33d625184a50a1a 0x144c681c4770945) (w 0x319623c8c649a0b 0x288a683c0a5017d 0x106c24c411b8236 0x1e0c3c482d68837)) (q (w 0x1aa44b247898366 0xb5c1608a5492cb 0x34262d0883e9447 0x2c9a446c0a71119) (w 0x17ec4da4d0b822e 0x5d4268817c9a1b 0x248221bc0a7086e 0x14d464744d1822e)))) (q (q (q (w 0x34460ef897e9a1f 0x152a689c0d90215 0x2f1222ec4b308ba 0x1cc25adcb5b1a1e) (w 0xa1c340473186a2 0x343e67b8c42978b 0x343c1ab82a106fd 0x34562ab8a749a1f)) (q (w 0x1dda68bc2b104b1 0x77c6234ab19562 0x4ec01381549a33 0x2714384402781d6) (w 0x1e0a68dc195144e 0x1e0e0d982211446 0x27d2511c0771091 0x1dc4bd49f580ee))) (q (q (w 0x27f64fe85409a3b 0x27f268fca7d10a5 0x172c2f649fd8a1e 0x190414585d09a43) (w 0x128c02b8c568ba3 0x11544d440578942 0x127c4b7464188c2 0xac421b449f875a)) (q (w 0x3c4072866492df 0x115622a89de9a47 0x1c5234dc6d70d35 0x47c66949df814a) (w 0x34961b18ab299a7 0x297652e8589094d 0x1a2432a88030cbd 0xafc1608115037a))))) (q (q (q (q (w 0x4d448682d704fe 0x3b41c0837b05a6 0x282409d48038676 0xcec07688031413) (w 0xd6c2e786429007 0x287466f86609a4f 0xdec1c0835514a6 0x172c5eb4d29830a)) (q (w 0x34b650e8cf69a57 0x3212697c19908a1 0x17c1eb4d318bfa 0x117c00b405f87c2) (w 0xed42534d3388a6 0x11e45fd4d35822a 0x2cee0cd8b3a97f7 0x200a692cd250e29))) (q (q (w 0x65c2284803830a 0x343c1f58a1c9a6f 0x153269cc1851636 0x197c3554d3b8302) (w 0xd643d44d3d8556 0xcac5184d3f8f7e 0x20a430a87e69a83 0x5c01087049a87)) (q (w 0x25e43e84d45803a 0x35260c9898a9a8f 0x20aa6a5c5c5039d 0x16ec4bc482b83b2) (w 0x1484279854c9a9b 0x33ae2958cea9a9f 0x10ee295843b0a99 0x2b8c21385fb0941)))) (q (q (q (w 0x20ac4f882f095c7 0x354615e80e501e2 0x67a4e6c1e51399 0x13dc4a14d5380f2) (w 0x4e401481349287 0x79c1da897e9aab 0xd041988c2492ff 0x143455583f09aaf)) (q (w 0xcc415186a9176e 0x2c341bd837f0682 0x2c3c53986a2976f 0x356e1d0849e9ab3) (w 0x357623682b7018d 0x4d409d804f14d9 0xd1c64a4d5f95da 0x5360a6834e992b))) (q (q (w 0xfc2192c325069d 0x1e7c4378d6189b2 0xd8430e8a8b0a1e 0x644354869f0d7a) (w 0x13c01689ec9ac7 0x4d409d848d090e 0x14402985989acb 0x2942005c00b0272)) (q (w 0x29cc05d4d678546 0x41c5834d69927e 0x35ae532837e960f 0x4e416180511859) (w 0x35ac17782f31aaa 0x1b2c0114051940e 0x135427084e90e1e 0x35b626a84988d97))))))))) (q (q (q (q (q (q (q (q (w 0x15f24c5c18d1315 0xb4c0d585f91a9a 0x30ca6a6c33d05ae 0x1e2a20ac3f3082a) (w 0x13d42024d6f8c22 0x35ce19e88e49ae3 0x23326b8c4fd1ae1 0x104c37a4d758ffa)) (q (w 0x223e44785169aef 0x1c8a610c3591841 0x135431b4d7986b2 0x35f62e6888e9af7) (w 0x1a025afc4fd16bd 0x11d42434d7f8856 0x360e0d388d09b03 0x121a4dbc4f9136d))) (q (q (w 0x2ad41714d85927a 0xb926c3c1a70036 0x1b8a6c4c777156a 0x2b542c94d8b86ba) (w 0x26443914ad58b2a 0xb8c083834e9b1b 0x9540d3824b1562 0xd0c6c44d8f8eee)) (q (w 0x69c00d832b067a 0x3646279854e9b13 0x26be276893d135d 0x2c1a6c9c1970b71) (w 0x144c6724b0789f6 0x394278866108ee 0x1bdc07880f501da 0x339667584048def)))) (q (q (q (w 0x365627c84f30809 0x16326cbc46b0b71 0xd044ff4d99824e 0x36761958ce69b37) (w 0x367e07380f30cc1 0x12626d0c09502c5 0x368e26a84e9156a 0x4ea6d2c5f70949)) (q (w 0xdfa2f3c1390bce 0x39432c4da793fe 0x155c642837c9b53 0x28145ca86c686fb) (w 0x15126d5c2e705d2 0xc743fa821504ba 0x3c1be838106f6 0x2b9210ac5570006))) (q (q (w 0x1c9c34481bb041a 0xc354865f0c3a 0x321454e420d862e 0x18ac2b8431d8aae) (w 0x85463a831d041a 0x33430087910992 0x155c09c813501ca 0x2b3432689b8841b)) (q (w 0x13f427d84f51042 0x1fc68342158972 0x18ae46b82208a8b 0x26e622c84651449) (w 0x26961b489a518c9 0xe041bd827f06c1 0xdea1b0c6210c5a 0x297428686db13fe))))) (q (q (q (q (w 0x16fc2de8191022e 0x20ec0c88b0d0aea 0xcac1c88a9316fe 0x22ac17087ed092e) (w 0x155c40788530c12 0x21141838605109a 0x18244ce87ec8c5b 0x384083876f1156)) (q (w 0x12dc0e381ab0c5a 0x18b642b87d71042 0x9c416d8505092d 0x30d216dc857096e) (w 0x26765508bb908a6 0x92413482750871 0x186424b85050873 0x1f5c25b82d90c0a))) (q (q (w 0x25a417046199042 0x1fb24b4c7d7022e 0x22a44b48a9d8c12 0x1f5c31682db0c32) (w 0xb6e0c8882110ae 0x51c1d389b91701 0x126c0b5816713ce 0x1dbc3a784fb020e)) (q (w 0xe9e0c08185031a 0x2d541c88bd91089 0xb643df8c3d092e 0x20ec25b89e90356) (w 0x215c3eb862d05b6 0xcec11142db9042 0xcf44fd422381da 0x18b602487a28c33)))) (q (q (q (w 0x1c523d1cd3307c1 0x1c524b4c121024a 0x35cc54e49b99306 0xb6e42b82db0356) (w 0x13cc512896910f9 0x4d254ec4ad1776 0x201e0c38c89100e 0x38445386150fd9)) (q (w 0x1c541e1880695cb 0x1f5c08381010ede 0x6ac54e883b15ca 0x3845e083a1095a) (w 0x201e41082fd008a 0x124022c045092d 0x25a62558969153b 0x6ac3eb84d50c31))) (q (q (w 0x2b9624e80048c33 0x2b9430c84ad0c59 0x18664b4883b0f7e 0x1864572c00503a5) (w 0x1efc24e89691076 0x1efc24e8ae48c33 0x12b454e4969900e 0x1124b4c82112d2)) (q (w 0x148c5c440458956 0x13cc0808a250e2a 0x74c249849709f2 0x1c52022c4ab008a) (w 0x74c25581011132 0x25a441d80450092 0x226641088070c32 0x2ddc279887d1541)))))) (q (q (q (q (q (w 0x12ac0228899092a 0x208430c89691076 0x37c38a4045900e 0x133426784a90786) (w 0x213465c8a928957 0x21140d586110c33 0x5b406348998722 0x201c44c416d8182)) (q (w 0x1864422489985b6 0x25a63088cb88c33 0x43407084ab0935 0x20ec0c781390276) (w 0x114c234845f144a 0x22fc61a44ab87ae 0x2b1c0ea4a9d8492 0x12ac1e083d1153a))) (q (q (w 0x224040874f0e2a 0x10e21e8c06f0076 0x1c5456381d50ca6 0xccc3b744398c2e) (w 0x135427b86cd13f6 0x71431683990fae 0x10441438439004a 0x15cc2b885991112)) (q (w 0x117c4268a250aae 0xeb41dd83c10786 0xf441ee83e11162 0x25a442281ab10a6) (w 0xb6c40380451132 0x11641084ad1042 0xcce13382610701 0x20aa1e8c0ed16c5)))) (q (q (q (w 0x325407280f1066a 0xaf417888a711ca 0x203c42987d70873 0x12ae3df81170356) (w 0x18b61e2807f07b5 0x299403b8c2f0ba5 0x301410c821b188e 0x45c68881df075e)) (q (w 0x18b6236862c900f 0x20ec44cc4b30d81 0xf14316874f1242 0x25a62158c568c5b) (w 0x12f408d84a3094a 0x26742fe85fb0b7a 0x14141ce85730aee 0x46e2c181ab0722))) (q (q (w 0x2d541c885731089 0x24ea2bbc5fb092e 0x1e943b7819517ba 0x2084022882f0956) (w 0xb6c30b8209061a 0x2874687499d85ce 0xfac037846d133a 0x24840c8874f0272)) (q (w 0x203c022882f022e 0x46c422499d90a6 0x201c42686c10742 0x45c0d5880f10a6) (w 0x330c1d684b30412 0x20ec2598577094a 0x6ac08b80e1133a 0x46e4108045105e))))) (q (q (q (q (w 0x12cc5818271074d 0x20ec083857789f6 0x2c6c59481350ede 0x82425581170236) (w 0x46e4108045105e 0x22b40d0832b1af5 0x18b42dd87150202 0x2e8c0e683a10af2)) (q (w 0xc3408b811b198e 0x82425582e70c2e 0x208416d8045105e 0x12ae3548b6a8237) (w 0x1f5c2fa81c71451 0x18b60d588e50c66 0x36942518bbd12d1 0x18cc20785f70986))) (q (q (w 0x15d2261c5690c6e 0x3ea403c6330bea 0x4e45f9818506d2 0x1a540af800112ea) (w 0xbc44ff869f0cf2 0x45c177835706a6 0x16fc26188068cf3 0x35cc08b86790682)) (q (w 0x6446b544c38b42 0x1bd434089ff133b 0x103c1a083430db6 0x24d43198575106e) (w 0x71c422880f10a6 0x1efc0d58d730fae 0xb0c2fe85f90236 0x21dc2ff84a50856)))) (q (q (q (w 0x15d6022882f022e 0x20ec5e881911229 0x8ac17082270a6e 0x18bc1a1876f020e) (w 0x89e2dd87d70656 0x1aa45ff83571339 0x89c31a8b6b097e 0x10ac2ba85bf0b7a)) (q (w 0xb0c43b84a5075a 0x32e426185f90bfe 0x45c30b880f10a6 0x35cc3eb81c7108a) (w 0xb6c022882f1042 0x89e08d87bf0356 0x15d42b985bd14a9 0x71c42285fd058a))) (q (q (w 0x4e44ba8b290fae 0x35cc08d87bf0322 0x20bc11381170356 0x26943cd422b808a) (w 0x130e4f58a3514f6 0x16f433c8d150d01 0xd4c1ab84c30b7e 0x25d411582ef05e2)) (q (w 0x64458681391aaa 0x211408b880f10a6 0x20bc6b987d7038e 0x1efc0d582db008a) (w 0x17b2115c2270236 0xe444588b5d0452 0x19e423485830c32 0x211442985bb0b7e))))))) (q (q (q (q (q (q (w 0x20bc6b987d7038e 0x1efc0d582db008a 0x8ac41d84b30236 0xd0433c44c39042) (w 0x214c261862d146a 0x35cc3eb81c7108a 0x6ac16d8045105e 0x130e113811b0f7e)) (q (w 0x12941c883ad0d81 0x130c2fe85ff0ae6 0x89c115883b0966 0x35cc3eb81c7108a) (w 0x6ac08b811b0f7e 0x46e022882f1042 0xf5c0408abd092d 0x1e9425984691162))) (q (q (w 0xe0449d8298844f 0x8ae3d2829f055e 0x150c1b18ab31b45 0x64411585f3088e) (w 0x1e94113883b0ca6 0x89e3eb83010c2e 0xc043d281011a49 0x13542fe89b48457)) (q (w 0x8ac359832b0c6a 0x32e214cc5f90fae 0x7040e282990c26 0xa662ad81ab0fae) (w 0x1ab408a8cdb0555 0x9fc353869f0cc2 0x3002261c38106f6 0x21dc252842b097e)))) (q (q (q (w 0x3c426181910256 0xb0415f82d713f6 0x214c3df8299067a 0x17fc41781ab101e) (w 0x169c19e87828533 0xa0c18c8c548a6f 0x8641bc86ed0732 0x197c16386548aeb)) (q (w 0xe9a163c3990d8a 0xea441d83a78966 0x74452f813b04e2 0x9400180770066) (w 0x46c4078853058e 0x20bc4108cc30412 0x1f5c2ff81ab008a 0x156c42985750542))) (q (q (w 0x330c29b85fd0ae6 0x11441785ff0b4e 0x28da138c1ab05b6 0xdd452985e70d9a) (w 0x2fec3688aa68aeb 0x159436281db0222 0x8643768399058e 0x9c419883430aea)) (q (w 0x169c2b98cc30a6e 0x214c2df85bd0532 0x20bc41081ab101e 0x46c3f682db008a) (w 0x1f5a0edc5ff0bfa 0xcac19e883b074e 0x9c61bc8c6306fe 0xc6414cc2830d7d))))) (q (q (q (q (w 0x6ac429821904e2 0x2e5c42242c78412 0x76e41085bb03b6 0x1a8408880cd0269) (w 0xc6615083750d46 0xb1c1d3c613198d 0x41c35987bf0632 0xcc41a187d70ede)) (q (w 0x18cc4bc832b0682 0x208442985f903b6 0x1fb416d8045105e 0x2e8c2b841db8236) (w 0xa6413842c7908a 0x1efc0d588530432 0x1dbc08386b3074e 0xcac1a083310686))) (q (q (w 0x2cfc3eb811b0fda 0x208416d81ab03b6 0x6ac5d682c68533 0x24ec6698bd4858f) (w 0xb1c18cc301038a 0x61441d876f020e 0xe042fa84d50322 0x1e9414c86330c6e)) (q (w 0x6ac0ed8b3f0fae 0x46c3f682db1042 0x2acc66989b88533 0xde40c283510ede) (w 0x8ac359832b0702 0xb1e18081c1038a 0xe9e0c885771075 0x1e43a781951ab9)))) (q (q (q (w 0x9cc5d1821f00de 0x14de0d587bf0396 0x2e8a2b9c4fb1605 0xcc46b14575972e) (w 0x15cc19983811076 0xa0c4078853074e 0x9c42dd85750432 0x1fb416381ab0f7e)) (q (w 0x1dbc3f682c70a6e 0x1dbc083882f133e 0x1f5c08d8299133e 0x20840d581db167e) (w 0x113a138c2db008a 0xa662a1853f084e 0x260c51389c50e29 0xb1e09c810d032a))) (q (q (w 0x260c51389df0189 0x84229bc10d032a 0x2fec23c84a51ab6 0x1dc29b81350d8e) (w 0x11b4163806f00e6 0x203c10482a90e9e 0xa7c0d581db167e 0x114417882104e2)) (q (w 0xe44113421182a6 0x71c0e086130c32 0x2cfc3eb82110f7e 0xb6c41081ab03b6) (w 0x8462dd811b0fda 0xc0404487991275 0x41c3d283a708d6 0x1d3c0c8883b0302)))))) (q (q (q (q (q (w 0x1e9418c4227831a 0x1fb41138210858f 0x76c59f87d70236 0x14fa108c8210356) (w 0x15cc282883b1ada 0x1e942c68507044e 0x1f5c083811b0fda 0x20840d581db167e)) (q (w 0x1efc154874f032a 0x13544f5431984e2 0x33bc4228ba3074f 0x5aa282c1ab039a) (w 0x9cc4228ba3074e 0x334c18c81ab0396 0x41c08d87ed0a0a 0x6ac0ed8b3f0fae))) (q (q (w 0x654108882105b6 0x9c43df82a90e9e 0x1af411383608633 0x334431986370d3e) (w 0x1f5c42983190656 0x20840d581db167e 0xa84108811b0fda 0xb1c13887bf054a)) (q (w 0x6ac0ed8b3f0fae 0x84608d87ed1042 0x19642e08d0d1985 0x1bc5df42278de2) (w 0x279c30080c70aae 0x1c642e0855b1a1a 0x3841138695143a 0x196c33880910356)))) (q (q (q (w 0x11e407180d68123 0x11bc64980910222 0x16ec41d85750332 0xc6c26a841309d2) (w 0x1afc539862119a2 0xaa415289f50e9e 0xa7c40788530f7e 0xd0c0c2837b04fe)) (q (w 0x1acc1928bb48123 0x2acc1158cd30e2a 0x24418081c1038a 0x6141a1837b06a2) (w 0x1f5c13882110ede 0x46c3f681db167e 0x2084022882f0356 0xd0c5a9404585b6))) (q (q (w 0x35342b588448123 0x1c45b839105ae 0x35e19e80f510ae 0x2baa08dc3c10d81) (w 0x40424a41db89f6 0x89e1a18b748423 0x150a115c64f14ed 0x140a138c4e101aa)) (q (w 0x5a163c3f307fa 0x309a16dc6e90776 0x42a18cc46508b2 0xd643e0431b8026) (w 0xd8630a87c0864b 0x2bd21d3c2c31055 0x48439643c188be 0x14de14f85ec8a0b))))) (q (q (q (q (w 0x111c23688ed0e6d 0x15ae23484d50f96 0x28ba2b9c191176d 0xbc09d45758322) (w 0x1d42017c075016e 0x14cc61340b788d2 0x64c1bf45778a5e 0x18660c887ca8bcf)) (q (w 0x1024316c03311cd 0x2e0a32cc485090e 0x11b45cc467188d6 0x12a451685048cf3) (w 0x17462e886448d67 0x287a35ec1951b31 0x15ac2a746d18106 0x27b4242454f8aa6))) (q (q (w 0x13fc085456b81e6 0x15dc1ce8b770926 0xf0c00980190952 0xf3a1e1c125095a) (w 0x1ddc16d43cf820a 0x13fc4ae87568dd3 0x1bc6283857709aa 0x148c3a8c4f9184d)) (q (w 0x133626686f10f96 0x15da282c1250a09 0x37a266c4cd1146 0x1acc28282db099e) (w 0x1ddc1e183a30e5a 0x2f1206fc495099a 0x277417782f30586 0x13364c7850b170e)))) (q (q (q (w 0x35d206fc0df092d 0x37a267c4d509f6 0x155c0f940df96ee 0x1b743e789b30b82) (w 0x1c64087861113ba 0x2a8c26686bb170e 0x23ec4c782670a16 0x11f424e87d10f86)) (q (w 0x1d5c1e183ce8a0b 0x1ace06f84e90787 0x141635985051199 0xa2c05dc9570175) (w 0x1ace30e86451596 0x1f2c203850506c1 0x1bc630887ce8dbb 0x1f2c30e86dd0a8e))) (q (q (w 0x13dc4a046dd9776 0x49425483c7184e 0x1b7406f83cf0aee 0xc6e00c831a824b) (w 0x144447d840d0a09 0x1f0426a853f1646 0x4943ab81870c2a 0x124c02384d2878f)) (q (w 0x12a437483c7008f 0x4d408686dd0eee 0xc6c0708757030e 0x1b742bb80df024a) (w 0x14742918c26824b 0x2a401f87d2878f 0x60c03787370632 0x38409a81370302)))))))) (q (q (q (q (q (q (w 0xfc086887c807f 0x4943e580df184e 0xd641b0403f8dba 0x15340c0834306f6) (w 0xfc27986dd078e 0x1f2c23481250f96 0xfe06f83c3024a 0xdfa06fc3590751)) (q (w 0x14406f812584be 0xd860c8831986b2 0x30a01fc4ad007d 0x18343eb43c3814a) (w 0x1421e7c03f078f 0xccc340450584be 0x1d422bbca79063a 0x2c61646dd89e6))) (q (q (w 0x36a2373c5570dce 0x109457146e981e2 0x3c401588a68e5b 0x11842a2475192f6) (w 0x1f4e07687608f33 0x17444ab828b04ad 0x18742898c1d10ba 0xe6601683988517)) (q (w 0x12a2e8c3430ebd 0xa8435f404b8206 0x1f5400387c8906f 0x12fc46e48778f8e) (w 0x191432182810862 0x25e42098a3106f2 0x245619e88cd0c3a 0x250627984f91351)))) (q (q (q (w 0x1a024abc2a90121 0xdec31b827f081a 0x25765878a730702 0x57e1dc869b02bd) (w 0x196a0cfc0ed033d 0x236a34dc9f51926 0x233431985630826 0x187431a84bf0c3a)) (q (w 0x25ee4ee885d0862 0x22f24c1cd890751 0x193c1a8837b0302 0x1e3c23484b31b12) (w 0x15fa45ec3511306 0x11c43c982e5059e 0x1c724cec1a7000e 0xcf43bb899d0c1a))) (q (q (w 0x6c00a801f0656 0x35c24cec63913de 0x1ccc3278c910eea 0x6140c6878f0046) (w 0xde41bd829f0322 0x5400f8351133a 0x22f645e87870036 0x120c3bb8c7d05c9)) (q (w 0xe440d380e101ea 0x26760cd8b3c8eef 0xbcc6aa80591b55 0x269608b8b6f10e2) (w 0x45c5b7858905e5 0x26e6095837a936b 0x95a2b5c56b0919 0x18ca12bcc511442))))) (q (q (q (q (w 0xde61a0837904c2 0x271627984f90f89 0x7fa4efc11705e5 0x11143098063052e) (w 0x5140bd41ff8b3e 0x279e0cc8cf2852f 0x2eea22ec4f908b9 0x6646cb49eb8966)) (q (w 0x46e257811a93db 0x25920afc05902bd 0x6542c649658b62 0x105620c84148b1b) (w 0x35aa50fc0e517c5 0x90c6b34a2986ae 0x28cc6ac42439862 0x2e2d0800a946f))) (q (q (w 0x2572359ca7d0d65 0x1684373495d9466 0x8ae234822a8dcf 0x103c09b839512d5) (w 0xe5645b8471090e 0x16d42d98b4b0fcd 0xc21588e694ab 0x29964b5839510be)) (q (w 0xbc4453820f03d5 0x45c00380f5057a 0x265e4cb8d4c841f 0x16ec2ce4a7781ea) (w 0xe44241878113f6 0x35041724483867a 0x12122cec8b701c2 0x11c44b583b11432)))) (q (q (q (w 0x3cc65d884905d2 0x8242d486f30e22 0x184c17485830ab6 0x33541c880070b3a) (w 0x33541c888b7038e 0x167628a86b88763 0x83e3eb820f0fd9 0x69463d85130b39)) (q (w 0xba43e887c10c3a 0x35c3eb459d94ee 0x182c10747118c1e 0xec42c186170e22) (w 0x83c1d8859c841f 0x156c10485a90e1a 0x83e3098583000e 0x12142438a330c59))) (q (q (w 0x16762d78d468763 0x22dc3098cfb193d 0x1c362dd85788c5b 0x32bc2c180570d86) (w 0x352c2bc471188e2 0x144c47380250afe 0x156c31683910e22 0x295430e8c7b041e)) (q (w 0x18b62388caf0c26 0x14ac0ffc3bd03fd 0x22da388c4690bae 0xe00180cd11ce) (w 0x158e26583150ac5 0x1c7c30080030d4a 0x1aec35c86db0dc2 0x160c67d87e70dbe)))))) (q (q (q (q (q (w 0x31ec65784bd05d2 0x15a352c4710c3a 0x175c0ff46bb9a3e 0xd646a2837683ff) (w 0x1aec28381ff17d2 0xba431c858308d2 0x11c4657861d18f6 0x1b0c133828a83ff)) (q (w 0x1a940ff83ef14ae 0x18b416589d9195e 0x160c2ad84710c26 0x2b6454041ff841e) (w 0xf9426d8a570d86 0x182c512428b88e2 0x27640ff820f0e22 0x17e45de8cba841f))) (q (q (w 0x13ac6038707090e 0x25ac2158c010a32 0x203c2388539034a 0x307a1f7c7ed022e) (w 0xfba316c4f50a42 0x83c25e860b0c26 0x12f41f741ff83fe 0xdb418889b2841f)) (q (w 0xd4414d89dd06f2 0x1874174817902ee 0x180400184ca8537 0x25ac2c3858513ba) (w 0x51c53b829b021a 0x156c0038521032e 0x11c465786db0fca 0x31ec17487e7097a)))) (q (q (q (w 0x83c4d587590c3a 0x16c41bb429b83fe 0x1c1ac8b85136a 0xa6c1bbc61d06db) (w 0x83e174855b041e 0xe5214dc5f9180d 0xed46028af901e6 0x25ac0d280070b12)) (q (w 0x18b43b34395822e 0x156c2348539072a 0x83c32784bd03fe 0x18b43ac44cb9356) (w 0x83c32784691356 0x158c164420f8996 0x1c7c3008a770006 0x1b7c35c86db0dc2))) (q (q (w 0x31ec65782c987e2 0x211c3ff884d0c3a 0x12f40ff855b08e2 0x332a265c20f05ce) (w 0x16c435b89b31aae 0x18ec44245638b9e 0x367451845858eb6 0x70a352c7b90fa2)) (q (w 0x15f20e1c6db0ac6 0xb3e0e38a4f059e 0x1cdc15c8b2b1865 0x7342164563859e) (w 0x1e9c39a858d15fe 0x6042b187730eaa 0x306405c85bb0666 0x1a940e1825b0682))))) (q (q (q (q (w 0x1c2d2855b14ee 0x32bc4d5861d18f6 0x2e2216c50708e2 0x339c167832b0b76) (w 0x141c2c2842c859f 0x83c1fe81ff08d2 0xec426a89ab0996 0x12f430e8c7b195e)) (q (w 0x2b2a1fec4710ab6 0x1c1fe8563999a 0x24aa1fec4cb08e2 0x35c1b187d70602) (w 0x14840cb814702f2 0x2992265c7a5021a 0x384243848909d6 0x132c06b87d7149e))) (q (q (w 0x11c430b89ab0ede 0x331c10784bd0ab6 0xff442981ff000e 0x1f02107c20f0c1e) (w 0xeb44af8c9f132e 0x71c1cf822907b6 0xa2c1f743fd8162 0x21321f7c55b0c9e)) (q (w 0x7fc29c87ed072a 0x2fa2265c55b0516 0x132c3ba8bf5072a 0xf0410781ff0a72) (w 0x1a961f7855b0516 0x1bcc5148a19146d 0x211c3a385a9031a 0x6944ac83950856)))) (q (q (q (w 0xa2c2388007022e 0x6344578648872b 0x2fa439c85d90a52 0x7fc29c84cb072a) (w 0xff42ad82e9041e 0x11a4352829f0572 0xa6c4e0439587de 0x162407980e705e2)) (q (w 0x1c145896b027e 0x1edc3dc811708e2 0x156c1ca829b8f52 0xa6a1cac2e903fe) (w 0xae467e429b85d2 0x132e1a08c1887fb 0x1ce426581c317f9 0x71c0588be907fa))) (q (w 0x11a453b87c1032e 0x1d643f382e9041e 0x31ec65783b109da 0x11c42ad828b0c3a) (w 0x7fc14d836d0fca 0xe5430e855b05d2 0x537 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150183033198975198640224734699539),(2,1026920227353051177),(3,66527433515093),(5,4464575992131244785671),(8,6235476935654773530676),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,270233571774644229),(23,360305563516649477),(26,3136216737647807332357),(27,7674638256168252850309),(30,118761216065669),(31,968391029953650740),(33,1026937276964839565),(34,139649050722388),(35,4503239691824614978154168151351430),(37,59244043621148172366184581),(40,32038969469258819210313750),(43,262474119405294048980687765580),(47,118761216049287),(51,572013783364026447),(52,9150598491985956544632),(72,3221463057),(77,4462595633270683776317297701994550),(79,9150598490336890331256),(81,1216014784571498502),(88,15369609380),(91,123709488136328),(92,8523710524),(93,2576128491365168170659189658984494),(100,1116993323036344440),(101,136901278285876),(104,1270064574820999191),(106,5704917069),(107,9372062951427111821365),(110,572010484829167671),(111,69825498415159),(116,69825498636373),(123,5704687645),(141,127008694264004),(142,4624914339080907636745215457599633),(146,34088954470432),(148,9408956494009484279928),(152,490925348289396781),(158,100617394569268),(159,32039744336098754493218836),(164,8191345273908451582099),(165,999920078253678749),(166,851274898043265171),(168,46733808074805),(175,3763487110844574400551),(176,1035950524204638342),(182,8228184702363708260488),(183,68007870329103000978653317),(206,2150098844208105591415719610859524),(207,29139004432392),(208,125908847075476),(209,136351858475049),(210,51682885673015),(215,262473816140686350512724017158),(216,2150098844208105591415721020260358),(221,10773132750418941878276),(222,10773348923201055662084),(223,10773348927599370608644),(225,172881056756116695473998427377197927383084),(228,828761848849604741),(231,810742502202318980),(232,1026915284316102788),(233,1026919682362613892),(234,1026919682631049348),(237,8302034749398522790045),(240,8188108845),(241,1148554259388268664),(244,10846928735012546469894),(245,3763527634444456624148),(246,722988418703555085364703068164),(248,1013431426018943123),(249,53881573171255),(252,136349911810081),(253,7010591510958125006983),(254,127005875118215),(255,8523427210071659700309),(256,2576140873485902440565880637571116),(257,1035923583082487942),(258,1035927981128999046),(259,1117016417612955768),(261,31435797993673398306627605),(262,2109625644956748708408587375001619),(263,8449622216079777128533),(264,990910679572979859),(266,75263934301227324539912276),(272,454896551270432809),(273,11073396765),(274,572010485164728400),(275,69822679613469),(277,140203236532400),(283,69827176136751),(285,140204376522854),(287,490943490231140372),(289,262470492148165809932799000625),(291,1806001728584532012),(294,50583374045252),(296,103915594285212),(297,17614360195764928077464284904494039061),(299,2576140874392781205153698860638252),(300,102266259734690),(305,1040401339421220919),(311,140753461969069),(312,53332018831392),(322,30239925592079),(324,14610298722576975192108),(325,54981689008213),(330,9408654724793481052317),(331,8191210155471317213326),(332,12396648917279309037584),(333,69219305027492348024234024),(349,262463237744594295481530769412),(355,123160135065756),(356,171369746003509773179086780630412613277021415567540278),(359,69217755496512947757949010),(365,981902929958592674),(372,1491011),(373,262473513614020486333089488900),(382,125908511531156),(396,38387305919393554151768086),(397,98966516703367),(398,468430992873742368),(399,441397847687389234),(401,860288696045502612),(402,819754096751271988),(403,20937491106743614927114551351960944695),(404,53332622827591),(409,7315234848),(411,6174498845),(418,32989308690452),(432,4685950429613470965782),(433,105015642783906),(434,140200551743650),(436,10847144930335655264275),(438,314473646680547309649115234359),(443,38387859335238111206064183),(444,8187789357),(446,3837386693622570016800),(449,80273342496835),(454,887298196832829572),(455,896305396087570564),(460,1459212463857246217),(461,1459221259950268420),(467,2150098842696874520912291057254404),(468,6510067772),(469,1026937276964839556),(472,30226540096645993136242764),(473,53332018757685),(475,1468220762757849094),(476,1468229558850871302),(480,140752857964720),(481,7674638256168252833927),(483,118209580613684),(484,1040449722765156487),(485,1035945575865442438),(487,118211795648564),(488,3557064733),(501,30239321489415),(503,77681933532435663622430805),(504,15053020595190753755202),(506,923326993851793540),(508,722988418740655753939327975428),(509,932334193106534532),(510,936862533289246865),(511,3959857188),(512,986377388634980484),(513,34088820334630),(514,119860593524899),(517,57181383303245),(522,9371981930071911170222),(525,990909029768396941),(527,631424381849088776791628423288),(534,190086376571364368828369440494394508547960031712813122),(535,38387453479846891496267846),(537,968383332164452484),(538,125908847100117),(539,42207532655818064223487422742362464392),(540,32038969437732522105798678),(541,68010194893606654997430422),(552,1013430876934627488),(554,932341890627543176),(558,1153045214564884685),(573,207993875794555024665588318212),(575,4501446957881608413234),(577,1031371048542969877),(581,7969876198701979140116),(591,7674728292422779461664),(597,2211045118801780238390740591689772),(605,262470492295739762522475110406),(609,17614035677211874224287235610173915140),(611,52232909922324),(613,368657),(614,2576128492271419804499694959558678),(615,1013431426488893567),(616,436896996302069777),(619,9150292210922579591288),(640,123160135106716),(642,262463237892195274617109348374),(653,108312969494662),(667,130857723101233),(674,936836693155217543),(675,572024229798355023),(679,77379554490087313092378676),(684,140199812972596),(689,4685945929314257789010),(690,163425616602537183589726994436),(691,3726688205987186515988),(693,32039928803546090068017158),(697,32040113279987428408877073),(698,6510256208),(699,144297005627761392682585259240564497793056),(706,68010268698597893469659164),(709,1116978477548609557),(710,67102135271651103778979985),(715,1035953266741813289),(717,4685950429614880497685),(718,12080595051),(726,117110270566547),(731,15089936610131060293671),(732,1013430876867526816),(736,1639370194458083372),(740,130307430383788),(744,116558702215229),(745,1648386740299874350),(751,1144045712428351662),(752,819740902611918902),(755,53330475089937),(759,77379960255384546129690686),(780,123157382332449),(787,1153061707440685213),(789,454914143926263849),(790,1153045214363517085),(797,14563614787),(798,824239005151297638),(800,981899629007347752),(810,1751936540138848260),(811,6509740040),(812,262473514868597264271750602830),(813,1787965337157812228),(814,414377898519330836),(815,1751958533056086060),(816,1823994134176776196),(817,468396903785209861),(818,1842008532686258180),(819,31435797989182994966487072),(820,19948751844240868136501252),(821,3252489),(822,3318025),(823,3350793),(824,1153061707440652433),(825,3318031),(826,932341890627543180),(827,3959873568),(828,140753461649553),(829,3350805),(830,123157584216160),(831,6174416941),(832,262470492037476332793191841836),(833,252566065286988412263367589892),(834,3318043),(835,3350811),(837,3219749),(838,3252517),(839,123157516820533),(841,3350821),(843,3252519),(844,136351723798648),(845,119989097627480888594112530),(846,3350823),(847,1769972931565568044),(848,14646976032994075500562),(849,1783483730447679532),(851,1819512527466643500),(852,1842030525603495980),(856,3837386691973973352455),(857,38386863166017186210267197),(858,14905230450026009223186),(859,14352044320389790793794),(860,14499618272979467206722),(861,628904371033766610350828535884),(862,67103315912816914985099409),(863,38085074311363111413989420),(864,123709555261636),(865,7248502869),(867,207993875794555023565875363844),(868,3252549),(869,59244043540070734152605789),(870,3318085),(871,92369446215720),(872,62870636635070971340005509),(874,3252551),(875,3318087),(877,14942340130748496445506),(878,8302030245798761365556),(879,14610298737421724516418),(880,218259904036963),(881,69826370846779),(882,139652406165606),(883,164714279950016639465063052577125869699076),(884,1769950940997263366),(885,572024229395554366),(886,468429889805295621),(887,3318097),(888,118209580417076),(889,3252585),(890,2150173130585465956269840052797468),(891,8214690355266556165292224770646037),(893,1819512527668027438),(895,126456119148646),(896,5922721126019523290836145675747332),(897,2150158273189152981948456065581074),(898,80273342496875),(900,756685010740740136),(901,1026900988382969956),(902,15369535597),(903,954843394345042004),(906,1143994578694602878),(910,963850593599782998),(912,436899746557763616),(913,819735405523927094),(916,1035908187637710950),(917,1008886589873487968),(918,468430991934496847),(920,1153061699789250623),(921,657604719426961424),(925,884795),(926,262474118076966323544475885574),(932,468400752277233669),(933,3837377684775725506565),(936,30240126795781),(942,9150593936703510732885),(949,468430991934283783),(952,69826371133527),(954,140754602811568),(955,1031413930570326037),(956,53332018872340),(958,140203035205839),(959,1031432077813973052),(960,7248511029),(961,257522056647699677509469937670),(962,311992928758668593755471593516),(964,544758907138607916221928480809),(966,53332153114644),(968,7181320242),(969,1035953269560516713),(970,102814404739219),(972,923325894273106055),(973,252559716987521837668862312452),(974,125909182619784),(975,69825498677335),(977,981903479177019525),(982,8412544059460069523593),(989,262471398990104467996261335084),(994,1117012568181407864),(1001,963856087936049173),(1004,7674633752568625463432),(1005,1031448024222597253),(1012,1002768005627685544232784904196),(1016,77077323039681759478710324),(1018,17282012711237326575327518455906025508),(1020,828761848581095557),(1022,12080873533),(1024,1148541614803321039),(1025,450407795049955357),(1026,4464575992130506661895),(1027,486444289657110564),(1028,69825297080375),(1030,1116972980930379896),(1032,118211795779732),(1038,8302034753247149006993),(1045,2150098843603716459575852614696964),(1051,311992928758686608703602655273),(1056,55528894382125),(1060,1842020080779714564),(1064,7248240693),(1066,1013428127954239645),(1068,100616589262888),(1069,136904499511396),(1070,8523595838),(1071,51682885672982),(1072,6383316631413488566420),(1073,6778691661),(1074,14905203422929881440260),(1075,8523374642),(1076,46733271195701),(1077,46733271162933),(1078,3837386676579804168214),(1079,53332622811168),(1080,47832447057940),(1081,67624126308374),(1082,1013432525396541492),(1083,9150548947440507879476),(1084,34088551882774),(1085,1144000075715485717),(1086,123709488226454),(1087,846777347407536261),(1088,118761551200389),(1089,118211795656837),(1091,3557179421),(1092,495453140528439366),(1093,572010484829167636),(1094,9408695258289840373905),(1095,262472306053458114634320543810),(1096,68010121088617062100770900),(1097,103366442524805),(1098,120960776315085),(1099,32947139744644019507281964),(1100,123709353935044),(1101,69827176415287),(1102,1153058408301502633),(1103,8301958157414907936913),(1104,8486529217774857560160),(1105,990910679573176468),(1106,1153045214430691488),(1107,30240126828564),(1108,139654687866966),(1109,16711139414),(1110,959370087072440467),(1112,123709555245192),(1113,7010591510958125162646),(1114,1116978478018658389),(1115,47834460618772),(1116,69825498669118),(1117,382843355748802580),(1118,140200551669881),(1119,1144045712428294318),(1120,1153052360450875589),(1121,14429741110),(1122,69822679662614),(1123,32989040254996),(1124,454896551270359060),(1125,12281626691),(1126,8523579452),(1127,69822679760934),(1128,15369674916),(1129,118761014722696),(1130,118761551667336),(1131,6174507059),(1132,633902377325937933076073472041),(1133,13540387581146570522690),(1134,274854729019115366590001463342),(1135,743151116342337574),(1136,463922444504784918),(1137,17614360195764021198591594200123359236),(1138,32989040255012),(1140,554002134774620196),(1141,572010484829143110),(1142,53332488618001),(1143,69822679744544),(1144,468430989786751023),(1145,34088551882790),(1146,463926291520200745),(1147,846777897163399315),(1148,6107603012),(1149,8523710556),(1150,54431530385428),(1151,6510329948),(1152,6510329941),(1153,5704704053),(1154,3557179412),(1155,2751643665),(1156,1153052361793077452),(1157,3557163040),(1158,29140078297108),(1159,11878760480),(1160,9408839379524223475862),(1161,1153058408905498793),(1162,572013232198762549),(1163,125905088233564),(1164,6174711861),(1165,8523579445),(1166,136904298971296),(1167,140204444491933),(1168,53329065590801),(1169,4686022489958167199788),(1170,50583239688245),(1171,67076383940677),(1172,81919790981188),(1173,1031425481885720733),(1174,8523595823),(1175,810740298078134312),(1176,6510256181),(1177,59379802611732),(1178,7248511027),(1179,486445941139210300),(1180,851279847053607069),(1181,7859141737249185743005),(1182,6174695484),(1183,50583239688252),(1184,8302030245798761267240),(1185,140202431127709),(1186,53332018757661),(1187,269902968788186869195566759980),(1188,1121499673590669445),(1189,101167217877140),(1190,46732801359908),(1191,1121499673590669476),(1192,104466222637213),(1193,69825297104947),(1194,136904231075936),(1195,2751701009),(1196,47834259308599),(1197,436900846605959197),(1198,27808614629904193937702944),(1199,47834460635191),(1200,122602056810528),(1201,8188076061),(1202,4095636594410358423596),(1203,6715317451106894135349),(1204,32040297783470157602545670),(1205,47834460635158),(1206,30240126844950),(1207,5152286701149666038394332898271368),(1208,3221594144),(1209,118761550749717),(1210,47832446869511),(1211,572010485164728352),(1212,8188166197),(1213,4685950432362250092604),(1214,50581561843732),(1215,56630687752199),(1216,7674624745369370738828),(1217,117108927897662),(1218,8117553784115428565140),(1219,114362363207689),(1220,311992929939422362203222278210),(1221,4026867729),(1222,4095641094161963606038),(1223,8523595831),(1224,69825498636343),(1225,46733271146532),(1226,55531041890345),(1228,1153045214430666912),(1229,9371959420870940672028),(1230,9408852909568585605265),(1231,393245),(1232,67075914039325),(1233,1747442840008957956),(1234,3210111805282712813596),(1235,4058752127208035762198),(1236,981897982156013608),(1237,5839167517),(1238,7674638264415596716168),(1239,46733270949908),(1240,69824693108765),(1241,314470321470415540720478142508),(1243,9445746394417000456352),(1244,34088887181333),(1245,77379554463061318959366301),(1246,846777897163235461),(1247,140753462108336),(1248,262474421489161483201370275844),(1249,9150404781669125644373),(1250,9150598491986426708088),(1251,140753327890608),(1252,59379332644893),(1253,1031425481885515909),(1254,4058752127208975163439),(1255,8191183131675536392342),(1256,8301827554674377588872),(1257,544992186539229222),(1258,1071978770998018193),(1259,123709555261576),(1260,1876173),(1261,17614360195764928077432756408097587204),(1262,8523726910),(1263,47832917008422),(1264,1040455223477338247),(1265,100066027610166),(1266,126454307012669),(1267,1013423728363749521),(1268,16711950520),(1269,15101239501),(1270,123709823836305),(1271,15503483006),(1272,1787965339640979460),(1273,64079746868077093224218708),(1274,22542136090629),(1275,495452590638030889),(1276,15089616805076205092868),(1277,50581561843748),(1278,572010484829118496),(1279,1819512527802261548),(1280,118209647976595),(1281,279253416822448149),(1282,47832917008403),(1283,4161200147),(1284,270245116848013317),(1285,572010485097603104),(1286,391851654649405462),(1287,569517103277352646072947966097),(1288,463918595878346759),(1289,46731995906053),(1290,990910129817165981),(1291,906210194384796718875747663942),(1292,14610298739071461736514),(1293,990910679572979869),(1294,1823994134915096582),(1295,3557064723),(1296,69822679752751),(1297,15089828501748629823497),(1298,1144034165945630846),(1299,7674638256169058181253),(1300,30239724142614),(1301,6510051376),(1302,122060287959175),(1303,53332018855968),(1304,876604),(1305,876636),(1306,544994935452770340),(1307,217709476692000),(1308,572013781216305193),(1309,981902380337037398),(1310,1035953269896061033),(1311,6174507067),(1312,74961075454361527884324984),(1313,1117010915222388856),(1314,2576128491365168170659189658861612),(1315,69827176046639),(1316,140199812579380),(1317,9999482888),(1318,8523309088),(1320,32039854998555396720312336),(1321,1819512527466668073),(1323,6107603004),(1324,55531511849020),(1325,13429680096205456506924),(1326,3874280177923510427670),(1327,262462330902642123870004674578),(1328,69822209974304),(1329,4685941425713019543593),(1331,468400752277372945),(1332,136353871282296),(1333,136347898544214),(1334,262473817100029646078455365636),(1335,57181383336013),(1336,9408654726442077364369),(1337,753723),(1338,3837386691975785865248),(1339,125899920547893),(1340,486445941273698372),(1343,53329065574417),(1345,990388907281733631615105925138),(1346,6510067765),(1347,108864805675144),(1348,12684083232),(1349,572024229395554336),(1350,4021863141561068068946),(1351,136353871233078),(1352,4021845122763840700453),(1353,468430992873914404),(1354,1837515932202229766),(1355,999917878961037335),(1356,140753462198321),(1357,136354073288824),(1359,53332488609824),(1362,119688342092277903713206338),(1364,53332622876704),(1365,53331481591825),(1366,436895898266763281),(1367,53332622442525),(1368,103366442377268),(1369,855785096552456327),(1370,959366236432547868),(1371,8523620381),(1372,7674633752568625479820),(1373,4161011741),(1375,1040453574210543639),(1376,633893310309008307954044551222),(1377,118760544542855),(1378,8412688191693260423366),(1379,972894630655205523),(1380,463918594066391081),(1381,8523726942),(1382,981901280825409620),(1383,66498484090639526938181777),(1384,936844940499099788),(1385,136903559659574),(1386,98531513050719486512644174),(1387,4021840609817492029444),(1389,4021863141561068118101),(1390,792726454291169289),(1391,56628540227631),(1392,17614360195764928077450771906454241284),(1395,32988368994321),(1396,15905554492),(1398,55531511914501),(1399,140754200207544),(1400,53332622876701),(1401,1153045214162182304),(1403,1035953266741813315),(1404,1947346557761475209648865485570052),(1405,62870636653085369849487496),(1406,15369412781),(1407,824251100920053800),(1408,6678478045741919027240),(1410,125909182677205),(1411,1013428127954018461),(1412,68010194880083211127685268),(1413,1031425481885589637),(1414,53332421566496),(1415,6174384160),(1416,1153045214564909216),(1417,1153045214564901024),(1418,5839020087),(1419,15503843494),(1420,62870636653088118829883534),(1421,1946337300),(1422,8302034751047790600349),(1423,120960776315013),(1424,8523522077),(1426,6510256195),(1427,53329870954518),(1428,6509740052),(1429,96218610139281),(1430,118761685901447),(1431,15502852163),(1432,1153061707239112879),(1433,1153045214564942039),(1434,37388999907751830774237726857619374213),(1435,990910679572783237),(1436,8302034753247350751377),(1437,8302034753247350333585),(1439,3557179428),(1440,8301967182757513920662),(1441,544991084745760809),(1442,69825498636355),(1443,8449437547608025669798),(1444,441397847553171511),(1446,1121515616441466934),(1447,876597),(1448,1153061707440578750),(1450,125908578640020),(1451,14429438019),(1452,1153061708313141438),(1453,1153061706232332450),(1454,8818579613909079687364),(1455,8302034751047588905117),(1456,129757741752484),(1458,1013431976714764445),(1459,1013430876934693021),(1460,69824827285557),(1462,14227628085),(1463,47833453936695),(1464,30225949706237499448532996),(1465,123153825849411),(1468,4161183776),(1469,6510313552),(1470,53330475032593),(1471,136904298922168),(1473,9445881507353825247377),(1474,69827176546359),(1477,1121497474365390900),(1478,837764099563708551),(1479,69822679760918),(1480,7563957791726800871560),(1481,1153045214430691535),(1482,47832917008437),(1483,15839568085),(1485,15369412741),(1486,4161241117),(1487,507933),(1488,15101255815),(1490,22542136016913),(1491,98530332310453589293457414),(1492,727940178971584252433408524294),(1493,1013406683718885509),(1494,1031448024491663508),(1495,1153058408301519017),(1496,855785096552431751),(1497,53332018757692),(1498,959366236768223379),(1502,391858251249369095),(1505,544996034964398118),(1507,136903963353236),(1508,4161085457),(1509,14832099388),(1510,959374482702590012),(1511,959367338091946117),(1513,828762948495523990),(1514,828762948495548566),(1515,1153061708313141311),(1517,1116968032187777040),(1518,936844940499099784),(1519,8486529173794392449040),(1520,9150242661430939549736),(1522,123155772080161),(1523,4021845122213212553269),(1525,468430988847120391),(1526,2990417),(1527,5839044627),(1528,33539064520742),(1529,47832446959624),(1530,1035947774888738918),(1531,1153045214564942037),(1532,3099395315890183536646),(1533,6308945939),(1534,314473646016437503046470615084),(1537,436900846203306001),(1538,47832447107091),(1539,67075914219597),(1540,85771570913308),(1541,14315123789751604518916),(1542,51682885427238),(1543,702640713217318928),(1544,981897982155816976),(1545,9445746397714998100125),(1546,9445881507354093674656),(1547,5192928282917045557590630790832248),(1548,4026900497),(1549,999917878961578119),(1550,69826371084375),(1552,69826370789398),(1553,3763487110841554223108),(1554,2576128491667288936085707345477676),(1555,981897982156111924),(1556,8486529194685113376822),(1557,963887429252317270),(1558,262463237744553761983627837444),(1563,136901412503606),(1564,16711139382),(1565,262460819745340580137078677510),(1566,16711139430),(1567,1008926177124515936),(1568,262470492037476332790507159556),(1569,14905446626106859135008),(1570,6510329885),(1571,4058752127205888016406),(1572,144295842390971137499199861702962712723460),(1573,116558701961237),(1574,846777347407683748),(1575,119687567288493311217205314),(1576,1648378493358686257),(1577,2751627281),(1579,32040297760945562395926534),(1580,262463237855265752722788368388),(1581,463922444504588329),(1582,4464575966839121977352),(1583,4685972946511357853718),(1584,8522967767039405907990),(1585,6510067760),(1586,51682885427219),(1587,314468809833471633322033012780),(1588,101167217795220),(1589,4161183792),(1590,262474118076930293647676858374),(1591,12818284576),(1592,1819524075560099884),(1593,10773132750418941878293),(1594,468429893160902701),(1595,4161142801),(1596,314468810091802611547632033836),(1597,67076048461901),(1599,91813382119446),(1600,140753462198417),(1601,17614238573116594006839822205619388460),(1602,468430992672546863),(1603,279256165937225769),(1605,47831507435527),(1606,1144000075715502165),(1607,140754602934447),(1609,47831507533831),(1610,29140413947945),(1611,4464548965584940474423),(1612,136904298635433),(1613,136904298463327),(1614,123616465476733269268643844),(1616,14905212434527920979986),(1617,936862535100989575),(1618,906210194384828244073138995238),(1619,572010483016982557),(1620,441403896880578610),(1621,114362498449417),(1622,69825297244231),(1623,69824827506767),(1624,569517103277352646072343863432),(1625,89620667342869),(1626,756690505009790997),(1627,1157548810567663656),(1628,9371981942711529709673),(1629,1842018981268070406),(1630,55531511709741),(1631,22541464928263),(1632,8486511172590022500448),(1633,3837314625581896466439),(1634,981897982155915292),(1635,9371981909726180876393),(1636,8486529193585601749044),(1639,67623992074276),(1643,17114095670),(1644,1008906931979452512),(1645,17593662578695),(1646,140202765713462),(1647,47830903455763),(1648,783720904035377307),(1649,14315123785353289572356),(1650,557139516642253234127217361041),(1651,1031427681043259561),(1652,14905541226988136923168),(1653,8302025743848468381841),(1654,69822142816288),(1656,3763563672035219521540),(1658,252569087675446006927650267140),(1659,1819512527667970077),(1660,1040401338749927479),(1661,127002116546615),(1663,122406949266710146943524885),(1664,14905541226988136898592),(1665,51683154124822),(1666,69825095983126),(1667,7674566190327542120583),(1668,1026887242675462247),(1669,436896996302168093),(1671,14905446623357140467741),(1673,810733704968315012),(1675,837766849014022289),(1676,4058752127205888040982),(1677,62870636630565721706995752),(1678,29139809861637),(1680,129756332163183),(1681,1842008535035191302),(1683,69827176489007),(1684,2576128489248662461534013315137540),(1685,1153061707439792191),(1686,32038969464750270773895174),(1687,1013430876934627473),(1688,468430990323638319),(1690,56631157776391),(1691,1013430876934627485),(1692,3911007011441152860182),(1693,8302034753247350751265),(1694,32038674262801896899411984),(1695,1144014372185038888),(1697,7181353014),(1700,53330340814865),(1702,125907235151892),(1703,8302021240249244057760),(1704,8052379075887457752606388582162453),(1705,22541934690321),(1706,2147663877),(1707,314468810017979606455774847022),(1709,69218862422713875655352352),(1710,779210706197250184),(1711,32040260876468462656159764),(1712,123314344747336098625716290),(1713,2150175604651270259306319262892076),(1714,32039928803546090067722260),(1716,2150163226158272814053234070536238),(1719,15503482966),(1720,1013431426018992285),(1721,3691421732),(1722,98966516523100),(1723,2211045119104011747347490360803356),(1724,6715272442052011352127),(1725,14831943740),(1726,21103746043025966528323443807335579714),(1727,2150170653798176453410861072367660),(1728,50583239294995),(1729,15369674915),(1730,50583239622676),(1731,959367887847710748),(1732,14295523389),(1733,69826370822199),(1734,55011511845290076996902999),(1735,117110337724468),(1736,77379554490088964776173728),(1737,1013430876867526813),(1738,1013431426489106595),(1741,1819512527802310711),(1742,1031424932129873981),(1743,1824004582758588422),(1744,56825896815999337094086801),(1745,7859195780442029301853),(1746,67625804152854),(1747,14905446623357610328096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eea1bbc55b06ed 0xbcc188863103b2 0x16ec12c887306f2 0x17a413783510522) (w 0x60424f41d98c92 0x141c234839f1826 0x1dd42ec81d88523 0xfbc663829117ea)) (q (w 0x10ac4d5876706ee 0x11a40d2896b0a0e 0xba43cb8209041e 0x16943f28117108e) (w 0x7660ff80070536 0xa460ec81ff0dfd 0x35c1c08d9d0fad 0x19e414f874f031a))) (q (q (w 0x323214dc617137e 0x35c3eb8ce71272 0x28921bbc7a50c2e 0xa6c15785dd0782) (w 0x76410787bf06ee 0x183c00382910b4a 0xc045a3420f83b2 0xddc3eb82af03de)) (q (w 0x83c32787bf01ae 0x1c30b82910b4a 0x306439b40d783b2 0x10b40e183fd0682) (w 0x29dc3e18757032e 0x13b431c81ff08d2 0x187463d8caf0762 0x764167855b0516)))) (q (q (q (w 0x1c23880d70ac6 0x18740ec82cf0b3a 0x1f3a107c0d708e2 0x11c4167820f14ee) (w 0x83e06b81d903fe 0xa2c42387ff0591 0x32bc30e8c7b0ab6 0x24c025429188e2)) (q (w 0x2bfc1d28085039a 0xd0460c87350b1a 0x29dc0e187a704b6 0x1ee43d587550a0e) (w 0xa442d285630ee6 0xb9c0ff8007041e 0x32bc1d884ed03b2 0x35c145861d18f6))) (q (q (w 0x32aa025c4710ab6 0xeb445b81370722 0x2245ef40d792d6 0x28f424f83db031a) (w 0x34ec09c41c3875a 0x10a0ecc06f07a6 0xae459580c7082a 0x6342a88bdf0c9e)) (q (w 0x10e51e84690302 0x32ec6118d0907e1 0x764021813900a6 0x121426a84db09d6) (w 0x3cc07381c30722 0xe1c215850701ae 0x11c423e896b10be 0x10e003804b08d2))))) (q (q (q (q (w 0x21242b2879107e1 0x25e408a8111022e 0xfc42d785b5048a 0xae450741c39092) (w 0x4ec0cb818d17be 0xe441cb802d0eca 0x11a424e80f3116e 0x766003804b147a)) (q (w 0x136c3618adb0515 0x183c65c41ff800e 0xa2e603861d041f 0xa2c0e18caf041d) (w 0x10c08b8c2903b2 0x12c0ff8af708e2 0x31c2021c9ab000e 0x187448a89790b7e))) (q (q (w 0x76654688fa8387 0x2304484420f8762 0x25e419886b48517 0x3282148c61d0172) (w 0x170413082651326 0x180400182910c5e 0x1adc36d86e10e26 0x83c41f836d1432)) (q (w 0x7fc657861d18f6 0x35a001c00708e2 0x34e65080cd01a6 0x604309809b0eb1) (w 0x3144026827b06fe 0x38465d832b1aae 0x31c445b880713ba 0x157c2b0855d0e3e)))) (q (q (q (w 0x18041f886b90db6 0x32bc4d585830f22 0x11c40ec84d510c6 0x18740f0800719f6) (w 0x34c62889dc8137 0x1b6c38f81c318e2 0x11c465781ff0d72 0x34e30e81e110c6)) (q (w 0x26c06986130fcd 0x160c65786bb19f6 0x11c431c81ff10c6 0x1aec26a85070b0a) (w 0x26ac65781d910c6 0x11a4003847103fe 0x26e31c80430b06 0x12c04d87fb0005))) (q (q (w 0x2112001c0430b06 0x10c001804b0c16 0x26e30580428097 0x14e43f683270349) (w 0x7fc407885308e2 0x184c025800310c6 0x1112001c0430136 0x924128404388ae)) (q (w 0x187c25f86348097 0x4e40898cba8137 0x171c21040d38276 0x9742b8409d813a) (w 0xc5418982ee81af 0x76604b87988387 0x128a107c0ff0929 0x94608b895912d2)))))) (q (q (q (q (q (w 0x2562148c5890d05 0x31ec62b429b8b12 0x310c6cd837e8593 0x324c4388d9f14a6) (w 0xc562378ab8859f 0x32b2193c4c7111d 0x109c565436d8856 0x14846c843778852)) (q (w 0xf063288bae872b 0xd641f7c1df13bd 0x12e43268670882b 0x10b627d8b368853) (w 0x21b222bc3010ff1 0x281a263c5a503be 0x195416180cf063e 0x9941fc86890cbe))) (q (q (w 0x155c5498a790062 0xc7e5af82da819f 0x15760a384f509a5 0x1422afc4f31609) (w 0x916122823d06a6 0x35722b0c32b1a91 0x16240af4563812a 0x4646028a0512d6)) (q (w 0x13dc0d04119800e 0x2874087813482bf 0x6144fa8d0f0cc2 0x4ec03a82aa8acb) (w 0x162627286308b0b 0x277419886eb04ad 0x23bc12f83590c3a 0x29e212bc19101be)))) (q (q (q (w 0x288c09d459d8b42 0xa944b845a9826a 0x19261e787c68b8f 0x1f3466483910aed) (w 0x1ec6ad849f1556 0x355407d800917de 0x1f1c3e881350272 0x25741a1844714e6)) (q (w 0x1f0c29f84270a12 0x19bc2c181910a86 0x45c52440098cf6 0x6541fe40098012) (w 0x101c5558c270e6e 0xfc4004855881f7 0x25743fe894301f6 0x150c2138509088e))) (q (q (w 0x6443e187d10a7e 0x19243e487a70f8e 0xff404b8c268013 0x2242368195018e) (w 0xe0414f82a70e6e 0x1f444d289ff0682 0x1b6c4a18a490eae 0x1f0c3e8853b0a1a)) (q (w 0x1d5c27284d90f4e 0x1f1c1e787c909d2 0x16fc63a80b881f7 0xff6287892c879f) (w 0x2fda29dc5b70e4d 0x1adc4d145778c9e 0x1f044c880ca8b6f 0x6043fe837a8c9b))))) (q (q (q (q (w 0x263c283854f032e 0x180c3e087d706b2 0x153e32884b50c12 0x45c238829b05e5) (w 0x164164429b86b2 0x14541ac811705e6 0x187414d898f0a26 0x12943e880110f82)) (q (w 0x45c2a787c708e2 0x8b44e340118f82 0x244c00880ca8593 0xadc68b40118ca2) (w 0x2e2c30483088197 0x26ea008c0110a72 0x10fc484454f832e 0x107416488b08cf7))) (q (q (w 0x181c3e442c9882e 0x367c35340118022 0x1a9627089608d07 0x181c3e486090c99) (w 0x932008c0110f96 0x13a42a1424d89c2 0x2fbc363464d8316 0xfc42e086c28d6b)) (q (w 0xccc05c46bb8e36 0x358c26c86b30dc3 0x2a2c42e853f10de 0x18740c88a4d07fa) (w 0x1f0c3e886b38a1e 0x1ff45ce471185ce 0x2544c047278eae 0x1e5e30a87c88eeb)))) (q (q (q (w 0x1f2a066c0cd0c01 0x1f0c3e880030d66 0xb9c3cb80110faa 0x13546ba46b3827a) (w 0x1e5e25981db0a9a 0x141c3cb81970e4d 0x1c443e4479790ba 0x1c4635987c7007e)) (q (w 0x11a44f5887503b5 0x1c443e58757032e 0x2ff2388c6b30f8e 0xd541ad8261184a) (w 0x1f0c3e88727133e 0x137427781530c3a 0x1c441a188cd0172 0xfc3e486130f9e))) (q (q (w 0x4f609e86b30f8e 0xd0c359c95d0a85 0x35544e0471189d2 0x14f420686308e4f) (w 0x1aa435d453d89ca 0x1b7c4f884cc8eaf 0x142c09e87c10f86 0x251c57687d111fe)) (q (w 0x23fc288850b0f86 0x13363e384e10fa2 0x17fc24683591405 0x1f041388c070822) (w 0x133430e84e1027a 0x187431a863104ce 0x1f5a266c7c709c2 0x26443e787998c16))))))) (q (q (q (q (q (q (w 0x1f043e488770b4a 0x4f400887a70faa 0xd5c32f43c7878e 0x1f2c26683c68f9b) (w 0x30140ef8558878f 0x45c09a8d550d8e 0x19241f587c90aca 0x1f0c3e887d70322)) (q (w 0x1f043e583c708fa 0x1f22266c13d0f4e 0x13342acc03f1322 0xf1c09e87cb0f82) (w 0x1f042ac87ca878f 0x4f419244cd827a 0xa7c2f38736864b 0x16ec32985eb0cf2))) (q (q (w 0xc944ee85cb11f6 0xf1c26687c709c2 0xc963e580110c72 0x129a266c4d911b9) (w 0x1f0428681170652 0x27e2194c7cb027a 0x45c09c89751aaa 0xfc406a80088ab3)) (q (w 0x8243e187d10ab2 0xca419287d7078e 0x4f43e087cb161a 0x222acc0110faa) (w 0x156422583f11976 0x2c3409c813512ea 0xf1c10487c30fa2 0x45c19483250fae)))) (q (q (q (w 0x1f5409e87c10f96 0x2dec3e581910022 0x3ec63240098f96 0x4d46aa89750d8e) (w 0x138427486190272 0x1f043e181170012 0x1f5c1e38209027a 0x1c42004c7cb064a)) (q (w 0x18343e440fb8316 0xc943eb80090653 0x2423487968013 0xc9609e87c106b2) (w 0x16945318a9705e5 0x1bc41e3c35903be 0xc3e484af0a4e 0x243e083250f8e))) (q (q (w 0x1e9c00887d5027a 0x222acc799064b 0x45c194456597ae 0x77c2b282f30653) (w 0x311a2f3c13d0f82 0x77c2f385cb0652 0x1f542d2813d0f82 0x193c2ac87cf0022)) (q (w 0x243d383250fae 0x2fdc1ce87f0864b 0x1b7423484b316ba 0x18343e480030f8e) (w 0x193c00887d50bb2 0x31dc39b40118012 0xc944df8679053e 0x44004864f0aca))))) (q (q (q (q (w 0x23ec39d87ba8023 0x16ec1bc85cf0b9a 0x1cda194c61d13ba 0xa7c15c88ef031a) (w 0xc96192813d0f82 0xc9423483290bd9 0x1f0c3e8803f0f8e 0x1f041ac87cf0012)) (q (w 0xc9600887d7027a 0x2774194c98d16dd 0x1f043e48559822e 0x172c4ee4565827a) (w 0x1f5c1ac8565064a 0x4f43e087cf0022 0x13ac26d88dc8023 0x2afa120c24114e6))) (q (q (w 0x259414382f3095e 0x149c42e84310482 0xfc3e389dd06f2 0xd6430e8cf90f92) (w 0x243e087c30fa2 0x1e640088583027a 0x65c0ed40098022 0xc7a01fc52d0023)) (q (w 0x317c606413d895e 0xd644ee4241822e 0x15962158592864b 0x28ea207c40f124d) (w 0x36122f3c51f0a52 0x17ae27680ef81de 0x1b1a30cc10f15c1 0x198c3634649980a)))) (q (q (q (w 0x1b7601985b68cf3 0x1894161835d0641 0x5ec0ae8ad08643 0x26121aec0a7032a) (w 0x18ec405462589ee 0xe9e16283a68c77 0x15e2878caf00ad 0x1bc62708aed14d9)) (q (w 0xa322aec5210ab9 0xa142e781e511e2 0xcd451f428586be 0xd7e0d98438851b) (w 0x276a39bc41115ad 0xaf443c82f10506 0x1e6627c88a28f2f 0x150a3d3c3bf07ad))) (q (q (w 0x2a7c6af47c1884e 0xd2427488d68f87 0x313c6014349910e 0x1eec24347c787e2) (w 0x107620e85c88f93 0x19723e5c5df0be1 0xc410465d81ea 0xc3c547cf905e)) (q (w 0xc3af47d18f0e 0xc56647d58ec2 0x16c17f47d79476 0x12cc3cc405b80ba) (w 0x209c00188188f33 0x1fe613282d68fe3 0x10342278bed0b81 0x1384274875e889f)))))) (q (q (q (q (q (w 0x201e26a81a08ffb 0xe62436c03907f5 0xe6651a8a930822 0x3402100c4e50401) (w 0x25e237dcced0df6 0x11942aa48738bf2 0xc26165830890eb 0x1aa243bc04d035d)) (q (w 0x21cc16948858682 0x221e26a891890e7 0x1e263c484d50c55 0x24ba002c0050011) (w 0x13d400b48a38596 0x3d409d48af89fa 0x235e49880049183 0x239e3af810313e5))) (q (q (w 0x1c42482c2bd1209 0x1fc38a49138136 0x14246814927810a 0xbbc1d382f2925f) (w 0x321a1d3c2e705d2 0x25a61ac8961867a 0x5ea474c8e912f1 0x36821b5c0a706d6)) (q (w 0x50c1b582951272 0x25414a497181fa 0xe3a4c0c36b02c6 0x1eba0f8c8af03e2) (w 0xd0c3b049019202 0x2fc13680a0930b 0x66c43a40a1818a 0x21d6218888e84db)))) (q (q (q (w 0x281c1f58a131859 0xb9c1748a4d19da 0x2adc3b0499386b2 0x268e4c88812932f) (w 0x89a4dac10f1651 0x24c440949bb830a 0x33c425149db9046 0xd1c098863293e7)) (q (w 0x231c6a886a28263 0xaf417382e9192a 0x280e183800893f3 0x72502c5271049) (w 0xa4c45f4a0f8a42 0xe7c20c828b0be6 0x20445889d7141e 0x11a425c86510c0a))) (q (q (w 0x14840104a0f8c06 0x177c20c824f071a 0xf411689bf138e 0x283c0b089d707ae) (w 0x27a423486030c0a 0x283e25c86510c0e 0x110c4eb822d137d 0x12e44f48a0f087a)) (q (w 0x17244e3422d8ca2 0x242445f82930492 0x22c2124c469158a 0xc1c5bf44438972) (w 0x26fe48188bf8012 0x283e30184b91042 0x2fdc279867b1449 0x12e4328846913ae))))) (q (q (q (q (w 0x110c507839d0742 0x26fa221c603045a 0x404171467b8972 0x13ec1074307860e) (w 0x4cc08b88a8937f 0x244df876f01da 0x19ec4108045060e 0x2043a78715031a)) (q (w 0x110c03780870112 0x1fb2183c6030972 0x12e430183070782 0x924164854a860f) (w 0x18143288b7f08d2 0x6ac48b42c98972 0xb242a582d709aa 0x187419e865108d2))) (q (q (w 0xc1c25c822d0c06 0xb3423f42c981ea 0x12e416488be859b 0xf061ac8b788593) (w 0x19445d78b690fb9 0x110e25c8c990012 0xb2422186071025 0x61460442c9860e)) (q (w 0x2fdc44e84ce8887 0xb2425c83070ca2 0x180c3df422d845a 0xc1e1a987cc8593) (w 0xda136c4fd04d9 0x368c00440378196 0x18c42b483b088ff 0xbc2267c47118f6)))) (q (q (q (w 0xcc26785f90522 0x9343c6811912d6 0x2208cc4e1000e 0x287435342919126) (w 0x7940f38682899f 0x15a600187ae83cf 0x251427187211ac9 0x19ee3dc8755196a)) (q (w 0x28b425481210e11 0x1c22341c4ad1106 0x159c4a6478d945a 0x159e07a85fd0bf6) (w 0x1f363d780070f61 0x2572370c6e118e1 0x15a43de48938136 0x22222b4c4b90966))) (q (q (w 0xf361d683cd1a42 0x22763aa86cf1361 0x22454cb070011 0x1b3c19e8107820e) (w 0x251630487a8917f 0x253619e84e912f9 0x5f24b5c33d12f9 0x26a20acc17f02b2)) (q (w 0x136429f417f8a66 0x1ec44c882c88a67 0x224a2c607128a 0x164412049499292) (w 0x614076890c93af 0x25e412e8cce941f 0x288e19c83330702 0x3312448c4651121)))))))) (q (q (q (q (q (q (q (w 0xd340044a2d8686 0x7060e08008869b 0x2216fc2df0011 0x72400442e385c6) (w 0xb8617080088393 0x22181c3030011 0xb7400442e585ca 0x42e165810a85bb)) (q (w 0x22081c1030011 0x40400440fd81fa 0x42608480088203 0x2216cc2d90011) (w 0xc0400441c5838a 0xd2e1a580088603 0x220e3c1c70011 0x73400441cb8396))) (q (q (w 0xc3e165830e839b 0x73a185c2cb0615 0xb2c0e941cf8596 0x75616581d483a7) (w 0x224a7c94f0011 0x21fc00449399272 0x26f64de800890ff 0x224a5c94b0011)) (q (w 0x272c00443238646 0x280650080089397 0x223d6c7ad0011 0x2ad4004493b9276) (w 0x285650a8008946b 0x2251dcb010011 0x2c24004492b9256 0x29265858008947f)))) (q (q (q (w 0x22527cbb50011 0x29c400448839106 0x29965e7800894ab 0x22536cc4d0011) (w 0x23dc0044295852a 0x29c6673800891ef 0x2253bcc690011 0x2e6c0044a7b982e)) (q (w 0x1b2e365800894fb 0x344a540cd870011 0x8440044a8d8596 0x2a5e56380088423) (w 0x22456c8ad0011 0xb2c18d4a9d95fa 0xc6e22b80088597 0x2222bc8e70011))) (q (q (w 0x260400448e792e2 0x260650d800892e3 0x2062004c6830011 0x32fa341c81f0c0a) (w 0x21d442e4a1b8226 0xb5a43ac61d0c86 0x108201ac0f9006a 0x1c72210c097073e)) (q (w 0x198254fc123023e 0x102c3404aa1821e 0x2a9e1a582e49547 0x221255ac5251625) (w 0xdac49c48858662 0x13d44ce436b92e2 0x38c66f49718a3e 0x196c08a8132933b))))) (q (q (q (q (w 0x502046c08d0166 0x2340aa8157098a 0x1a9c35182c10d0a 0xd0c4cf84cb05a6) (w 0x15da046c0ed030a 0x11c01040b38a4a 0x42c43e84a9003e 0x27ac2578b1f151a)) (q (w 0x4ce5d08507008f 0x60c05982270e29 0x84451a87330e46 0x2e844f681331106) (w 0x11a059c615095e 0x36443e80210a3a 0x27ac25780190422 0x1c8c4c787148033))) (q (q (w 0x1854257860d163e 0x6600c8ba10166 0x2152023cd8906f5 0x125400c80b388d2) (w 0x48443e4019895e 0x6427c84f30042 0xf6460d886c81b3 0x22041fd41338922)) (q (w 0x1e92099c3bb0266 0x2e84099877b064a 0x11a406c8019095e 0x55630a85230c1a) (w 0x1ccc0c18359008d 0x543bd87530f4a 0x10c030813313aa 0x6427d81550b96)))) (q (q (q (w 0x21f4306846901b2 0x18541dd84af0a46 0x18745168634808f 0x13ec023860d144a) (w 0x6426a84f309f2 0x1d7c2e88b9c8033 0x13d418f803c808f 0x2e8450085b90e1e)) (q (w 0x1860cb8787095e 0x18440989d716dd 0x11a442e8507008e 0x1c3a030c35913ba) (w 0xc7c2548121007a 0x1e1c0cb854d09ea 0x2e8425784690a4e 0x4ce3278b8281b3))) (q (q (w 0x277442e84dd1af9 0x13bc4664155919a 0x35da0aac34302aa 0x60e46680b90136) (w 0x206c0aa80d90ebd 0xd6424e85390fde 0x5560cb8c1281b3 0x19846968c1913fd)) (q (w 0x2dbc5f783570d8e 0x77c1208c46844f 0xc7e67d88128483 0xc7c40c8b6900c1) (w 0xc7e40989a3102a 0x318a06bc26101ad 0x205432985cb1532 0x185c1ac8061170a)))))) (q (q (q (q (q (w 0x2052192c61d0c72 0x2e1439d83410402 0x187431987ef00c2 0x18619285bb11f6) (w 0x2a52192c32b1795 0x37c1b088850226 0x277421588150b9e 0x169453180d910ba)) (q (w 0xc7c24e87ef1036 0x184440c40df86b2 0x37e18f87af01be 0xae41e486d10e1d) (w 0xdfc0c6873f08de 0xde440c89651442 0x280440a81970c3a 0x60c1988915063e))) (q (q (w 0x2774218804702a6 0x1fbc1ac885d04ae 0x13544f640479036 0x11e02380de84af) (w 0x36440a8a8500c1 0x11e0238359063e 0x1e22030c7d50ed9 0x104c2e040d9867a)) (q (w 0xcf431a897901bf 0xf26545868086c3 0x15f21ecc88f17f9 0x2b5c3614491838e) (w 0xc1c67145c187ca 0xcf42418bb28da3 0x37a241c4e112d6 0x8f41ff88510366)))) (q (q (q (w 0x14fc286891281bf 0x1ec43d986cf0eaa 0x2156476872e8ea7 0x21b63b1819f0e85) (w 0x11b4436834910a9 0xf5c037844708d2 0x215626a83a107ba 0x184c453894d0eb1)) (q (w 0x23440d58b5501c2 0x215424e82c70796 0xe846a642c78a72 0x122a436c2fd01c2) (w 0x21b43e98761030e 0xb1e26a83a1058e 0xb1c3b1822311a1 0x17c42a481768447))) (q (q (w 0x8a421e8441087e 0x2a340e780db0042 0x2d5401d82750216 0x11a41d0857f0af2) (w 0x36e3ce84f90abe 0x2f62a980bd0be1 0x36e42a80db0445 0x353201cc03916a9)) (q (w 0xb2c5aa422381c2 0x36e1d0849301b6 0x8a600e84530f4d 0x11b4399818f0915) (w 0x3fc1c7872b07ae 0x13546c18b5501c2 0x13fc27b822909f6 0xb1e1d080db086a))))) (q (q (q (q (w 0x13dc16380390f45 0xe61d080db086a 0x36e01c810716a9 0xf5c24984690a05) (w 0x2a5c6c1838f07ea 0xb1e06d83a10072 0xb1c114845f00bd 0x8a601c8a7d0742)) (q (w 0x1d8c3a18d530f65 0x11b446881c716f6 0x38426a805f088e 0x157c2008b550926) (w 0x2a5c06d8a7d0452 0xe61d08d830072 0x30444a182250e9d 0x61c0c787410e5e))) (q (q (w 0x57e083815e81b7 0x36e25680db0a85 0x8961d082230341 0x114c23680db09aa) (w 0x8a601c844708be 0x303c2748ba50ea9 0x8a424c80e1020e 0xe8406d84d50322)) (q (w 0x117c23684470072 0x38440340db88a6 0xe8419e8d4d13f6 0x71c163c1ab0453) (w 0x36e46880db0597 0x3b40d084f70ec5 0xe8421acd4d01c2 0x114c06d8c3f087b)))) (q (q (q (w 0x10fe01c84b308be 0x35544ba8af9044d 0x303408b88710272 0xc040eb87e1180a) (w 0x17940c682390466 0x11f421f81c70922 0x20d43fb83d50742 0x12f4411846d0e86)) (q (w 0x114c06d84ad187e 0x89e01c84b308be 0x30fc4ab815f0ec5 0x36c3d9846d0e86) (w 0xe4259845f08a6 0x36c61f83a1086a 0xe4259845f08a6 0x12cc21e40db844e))) (q (q (w 0x71c468415f8072 0x328a0afc15f044f 0x200c3b143d58102 0x12cc25688230ab6) (w 0xfea21ac2090072 0x360c21a810501fe 0xf561d080db07aa 0xf540d084d50f01)) (q (w 0x2c42be8c3f0b76 0x12cc113815f0742 0x15fa0afc2cb0072 0x15f2113c3a1058e) (w 0x86a165c5c50396 0x45c0ef84c7130e 0x6ac3f088331982 0x36c2bf860f0c16))))))) (q (q (q (q (q (q (w 0x57c3d984ad1046 0x57e1d080390966 0x68408383430ec5 0x16ec47d863309aa) (w 0x187411383a10af2 0xe4259815f1076 0x41a113c99102bf 0x6ac0d080e1114e)) (q (w 0xe4256855b1856 0x23ec26a84e90ec2 0x57c01c84ad044e 0x261c2cc42278b76) (w 0x16941eac1df0436 0x90221ac7b1104e 0x15e2120c1170b4a 0x33d2113c3a1044e))) (q (q (w 0x301417880770bfe 0x20aa21ec1170436 0x18d431881c304ce 0x369432d8c4f09ca) (w 0xf6c1d684a717de 0xb9c174806f00ee 0x10f432b81dd022e 0x36c1d083d5108e)) (q (w 0x2fba0e1c11702be 0x35cc3638bfb093e 0x29d46aa897f0e22 0x70c0c887b7026a) (w 0xba40af847d125e 0xe8406d811705ce 0x127c38886b48387 0x29746b989750a1a)))) (q (q (q (w 0x1edc09a8d550272 0xb9c174847d0322 0x19220eec117125e 0x4e410b8213133e) (w 0x6445948c931aaa 0x10e408b82e705d2 0x70c0ee85a5108e 0x36c1d0847d022e)) (q (w 0x70e17382e902be 0x24bc2c7858904a1 0x17f408b895905e2 0x16ec2d985fb0bea) (w 0x17f42fd8bbd0af2 0x70e0af83a10386 0xe840e181ab0afd 0x234430580448387))) (q (q (w 0x70e113847d0386 0xa9403b82bb05e1 0x86410d85fd11e2 0x169446881ab086a) (w 0x1ec41d0882703be 0x36c5cb85bb0e76 0x12b417382e91052 0x20bc30581c30072)) (q (w 0x89c01c84ad0386 0x6ac6b981c681b7 0x15f206dc0db11a2 0x1e020e1c3a1058e) (w 0x70e26a81c30b76 0x77626a870d11f5 0xb942dd832b0c6d 0x13540ee80450afa))))) (q (q (q (q (w 0x84e2e5853683bb 0xe4247847d03b9 0x77630783a10386 0xb9417081c70619) (w 0x1434284895d0656 0xba40c8853f0a86 0x123c0ee84ad0fbe 0x12dc0af80db09aa)) (q (w 0x3ea0e1c1c30072 0x1d64622850d0a12 0x70c0d082e9020e 0x36c01c84ad0fbe) (w 0x70c0d040db82be 0xe8406d822303bb 0x85e0e1822481b7 0xff428785470175))) (q (q (w 0x13944c287690ece 0x23ec05c84d909d2 0x15e402285bb0c3a 0x184c1d0847d0c1e) (w 0x18ec0ee8107095a 0x12dc06d821702be 0x2ee1d0857f0072 0x36e4c8836510ad)) (q (w 0x77629f850f0d31 0x12cc41c84d50322 0x85e25684b7105a 0x64425681dd1059) (w 0x12cc25b80bb1072 0x41c0d041dd8072 0x7740d0c4e90eda 0x12dc10b84b31072)))) (q (q (q (w 0x6820eec0390176 0x12dc259883909aa 0x8120d0c0bb0072 0x178c14e8445077e) (w 0x1f1453d860b015e 0x36c2bc89d903c6 0x360c14a85db1286 0xe8416588d1038e)) (q (w 0x7743f5899110ae 0x12cc41c84ad105a 0x2be05d8039096e 0x1db41a18ae90af1) (w 0x2ec1d081a1015e 0x8ea057c039096e 0x24843a640db83be 0x71c3de80af08da))) (q (q (w 0x7743f5811711a2 0x12dc41c84ad105a 0xe601c80bb0966 0xe2057c5dd0bd9) (w 0x2ee0d580398452 0x23420d0c33d10e5 0x38c2d440bb8176 0x324c69141dd8d36)) (q (w 0xa7c68d41e38b52 0x1eac3a942059216 0x13a43d987550316 0x1bd210bc53902a6) (w 0x28ac4cf87b30006 0x1eac3dc8bfd04c2 0x187431a80b90826 0x2e1210dcacb0b9a)))))) (q (q (q (q (q (w 0x45c1ac82238652 0x2e7c0088754844b 0x161c3d984690f9a 0x21744ee85070a1e) (w 0x6340174011893a 0x7642038735089a 0x353c21d87091352 0x2bfc0cb84fb0b5a)) (q (w 0x1ecc23484b3004a 0x18d4262821a804b 0x1d543678185004e 0x8043cf402f8c3a) (w 0x1984051802f004a 0x78463886730dde 0x2fec3e680bb0f6a 0x1eac3dc863f0b0e))) (q (q (w 0x187411287a9093a 0xd541a883b5075e 0x11a40ed40118022 0x141c017c197004b) (w 0x1ecc00187af1596 0xccc25540a38ee2 0x1b3c0c286350172 0x18743d587b90eaa)) (q (w 0x1454051835506b6 0xe451e40a39596 0x30ec17285990356 0xcac19e8341117e) (w 0x11c423b87af0436 0x4469a84a10bf6 0xd6c1aa80a30c7e 0x187411285830f72)))) (q (q (q (w 0x2e7c01787548023 0x143c3d980030f5e 0x46008885d0a0e 0x33aa017c6e106f5) (w 0x32da01cc4fb0336 0x154c26a86cf119a 0xe40cc852b19d6 0x193c5a8403988b2)) (q (w 0x13bc26e8c668147 0xd4405187bf119a 0x624048837b054e 0x108c3d587b90d9e) (w 0xe601c87350eaa 0xe601c84fb1a6d 0x38445f8877020d 0x10b43cc87b50e12))) (q (q (w 0x24b43d485ad0176 0x118c58e85071136 0xe43d587b91352 0x148401240918c3a) (w 0x9a048c1970122 0xa9c52684c30282 0x267401783810d0a 0x12f46a781990e6a)) (q (w 0x1b3c3aa87ab0f72 0x9e04880190f62 0x250401388951351 0x1d52013c4690072) (w 0x9e0138091030a 0x1efc048c52d0aed 0x12cc01c8941004e 0x1e7c00884cc804f))))) (q (q (q (q (w 0x1dc43d587b906da 0x1ecc287853d07fa 0x237201cc61d004e 0x1ee40c8801113fa) (w 0x14f41fe87710f56 0x23ac23b861d0a1e 0xe601387b30072 0x45c0a0c60f0f51)) (q (w 0x150421284a70313 0xe40c887bf0a1a 0x19920ecc0270f66 0x129c6aa813900a6) (w 0x21bc26c83f10312 0x1eac3dc8bfb0a7e 0x1ecc01c81910f7e 0x346a100c1d9004e))) (q (q (w 0x19042d6820514aa 0x1c44ba87350f52 0x1d544a181910ee6 0x9c3d9849d042e) (w 0x2162102c0390f7e 0x72c172421b8072 0x86e10d87a8844b 0x288c0728ae118d9)) (q (w 0x28a412282bd12da 0x19b4555807a844f 0x8a60c889ff0d02 0x132c58784e51891) (w 0x91451489a50452 0x355409c82050436 0x85c23e87ab0f72 0x14240ec8191093a)))) (q (q (q (w 0x62401387b30402 0x2b9a01cc0390f7e 0x18343df4189910a 0x80601c87b103b3) (w 0x13641308a4d0791 0x64411b838109ca 0x187419e88cd12f2 0x85e2858532840b)) (q (w 0x8120bfc52f02fd 0x9c3d987ab0f72 0x13fc56742018402 0x1ec427f8a148437) (w 0xb6c00442298072 0x1ec43b9822902fe 0x2852004c2010072 0xe43d8800909ee))) (q (q (w 0x109c62240098402 0x18d430f854301f6 0x1d54367803989d2 0x1ecc3d581910012) (w 0x19445fb4009804e 0x9e5e580090f7a 0xcf40bfc4fb1301 0x1ef425a80270d9e)) (q (w 0xb243de40278012 0x1eca013c0270012 0x243de8027128a 0x1efc69f885c804f) (w 0x9c29680270a0e 0x243de89450f66 0x2600487bd0c12 0xd12013c0591875))))))))) (q (q (q (q (q (q (q (q (w 0x182469f4059865a 0x1ec4008885d0f7a 0x185469f40118c72 0x46008885d0c72) (w 0x26ba100c0091201 0x1ebc3aa86cf196a 0x149459942298012 0x1efc10087b30c9e)) (q (w 0x180c3de42458022 0x9143d8800304a3 0x443df82010f66 0x5aa008c0090f5e) (w 0x1eca122c0930206 0x1ef43d880030402 0x184400487af0c0a 0x1aea008c0110f6e))) (q (q (w 0x8fc32e4201884e 0x4941bd423f81ea 0x1ecc2838b64824b 0x1ebc276875509c2) (w 0x13843d984af0012 0xa7600487af0022 0x103437e85750a2d 0x225c34f83e307ca)) (q (w 0x1ebc539849d0f72 0x23ec1338d270012 0x156c30e829d0c6a 0x99e30887b70022) (w 0x1a7c2fa86d315a9 0x268214ec6e30c86 0x190a153c7550d9e 0x762109c37f0426)))) (q (q (q (w 0x138c3e041d984ce 0x243d787550cf6 0xec406a857484cf 0x1ecc27084710ab6) (w 0x1ec400487af0006 0xc3d9850d0a12 0x1ebc0ec87b10022 0x94612881d98012)) (q (w 0x1ecc163c1971935 0x440ec87bd128a 0x9443df861d054e 0x2772008c0090f5e) (w 0x15443c41d98b9e 0x2b4036425191e6 0x1d54133895a80db 0x2b600487af0322))) (q (q (w 0x99e24684091ac9 0x346c2b5844b0e69 0x233c177829f00aa 0x18543d48d3f11de) (w 0x99c07a84811402 0x111c28886590bfe 0x150c505853f0f62 0x13542ad87b90f3e)) (q (w 0x1ebc0c886390022 0x4202ac0ad0012 0x2b600485390a02 0x1eac213833d1125) (w 0x4426a85430a7e 0x1dcc14a42a78322 0xd1649482e48653 0xca416581cb0722))))) (q (q (q (q (w 0x1aec354827b1272 0xa9c1388b0f14e6 0x64429f8543084e 0x156c3d587730f72) (w 0x1543df801109aa 0x15605680090f5e 0x141c48e81971139 0xb2430487a9131e)) (q (w 0x243d780030f7a 0xc32056c0550f66 0x2b43d886070c2a 0x1d5436780ee854f) (w 0x26a2077c0090f5e 0x1ecc00884fd09ea 0x135407742c980aa 0x4843c640ef8022))) (q (q (w 0x1ecc05687b1095e 0x21f42918a4900aa 0x1ec415380ef0592 0x15602a87b3015a) (w 0x135400488a30f5d 0x2eca008c0550022 0x138419e878117ce 0x1c7c2e98ad480ab)) (q (w 0x196c51b40ad8da6 0x1f0c00580e701df 0x4862ab831d15da 0x1ee430887b7147a) (w 0x64400887b50f56 0x25143de80090f5e 0xa9e00487af09c2 0x28ec195830d05c1)))) (q (q (q (w 0x12a448c88cd024e 0x247426a84f5027a 0x149c5d081970b72 0x243d787730f7e) (w 0xa9c3d98469095e 0x367c43242a78c1a 0x18bc24642c981e6 0x19443be82488653)) (q (w 0x147c2a543a18c0a 0x11a41fb84f50492 0x241d089a88763 0x11a41d8854f0022) (w 0x194430280110ad2 0x243d780030f7a 0x4621d0c2a70f62 0x46608b885f0a1a))) (q (q (w 0x218c02b87bf0282 0x1ef43e685a103fe 0x11c41d087b3128a 0x1ed43dc82a70f62) (w 0x8a400487af0022 0x1f143028bf48013 0x347433086fa8023 0x23dc148880c80af)) (q (w 0x2acc3d08bd51272 0x40c18d41418602 0x20320a0c1410192 0x1f6004808300fa) (w 0xddc2e68515085d 0x8a60f08c708107 0x18d2153c6f909e1 0x29c4004437792e6)))))) (q (q (q (q (q (w 0xec627089328743 0x43e08781130ca9 0x1fb21e4c4e10fb9 0x24c441043d591f6) (w 0x1f7400187de87c7 0x8b400443e58fc2 0xff603b813a87ef 0x298202bcbeb00ad)) (q (w 0xfc40178885148e 0x64c55582170db6 0x8e4004402f8c3a 0x102660387568473) (w 0xa520e3c1c70011 0x10965ee8a5515f6 0x231a217c5a5000d 0x8d4004437786ee))) (q (q (w 0xd5c1a982ba846b 0x10d60d988e88577 0x5f40bc80a509ad 0x10ee21889648873) (w 0x17e44a9843d970a 0x283c13f819c887f 0x4d41c0804f06f6 0x1106076833b0276)) (q (w 0x10b2226c605104d 0x6445f2442d8966 0x1d34001873e88b3 0x48c0fd44638e82) (w 0x126417183670a36 0x41c540893b0b5a 0x1f620fdc15309f6 0x1cfc44880930076)))) (q (q (q (w 0x604001818d0e1e 0x118a240c11f0246 0x63401d8041166a 0x48c08f84810e3a) (w 0x86201dc6170302 0x75c2d2885d06e6 0x273c17f80090a0e 0xea020c1811166)) (q (w 0x6ac1b180411796 0x252c53b832b1272 0x1fc42ae82e105c6 0x183c0fd87cf0c26) (w 0xc22b403b8c2a 0x1c72020c123153e 0x341a240c4570006 0x5d400e815b08ca))) (q (q (w 0x157417d805d13ce 0x11ac2a2405d814a 0x17417f8363012a 0x120400d818d08c6) (w 0xec08180fd0082 0x54c0c0861503f6 0x5bc0b1403b8c2e 0x1d0a02ec093137a)) (q (w 0x184c45041638322 0x2f3440a416f800e 0xb8c0b7832b0092 0x336408189cb10fe) (w 0xbfc14784368093 0xc6c1b189390f5a 0x40c4e581c90522 0x1cac02d843683f7))))) (q (q (q (q (w 0x24ec2d682b106ce 0x1240fd8007102a 0x6443c788231076 0xec0c681630c2a) (w 0x29c20fdc1810c1e 0x22846608bd51272 0x208c309804903f6 0x18540c8878f1076)) (q (w 0x19f201dc60f0076 0x2fa024c03b0322 0x40c4e580930f5a 0x1574064809f0282) (w 0x27e1b380a70c12 0x32202ec10300b9 0x17649c805d0c12 0x27c02e89e90f41))) (q (q (w 0x176024803b0302 0x27e0c689e90e99 0x176024803b00ba 0x27e024803b013d) (w 0x16c10380971a0d 0x2943ba83630b1a 0x1f1202dc46f0f42 0x80c2ae8ad1012e)) (q (w 0x184c17f89e70282 0x203205fc05b08de 0xd8c49c81c911ee 0x1e8402d80bf06ce) (w 0x12402e809f0c12 0x2c6201dc1810076 0x6c1b182df04d2 0x9dc0614049814a)))) (q (q (q (w 0x294235804904d6 0xd8c22c81810886 0x7e2024c03b0036 0x27ac662405d8c12) (w 0x61429585210faa 0x18540fc806302fa 0x48c024860905fe 0x12601d84590302)) (q (w 0x1f540258a3505c1 0x12e17f86150406 0x49c3ea8a35147d 0x82446684d50096) (w 0x1f545328022813f 0xd3a05fc127023e 0x252c17080230f2a 0x18543ea8a3514ca))) (q (q (w 0xcac04f40bf817e 0x12c08f80230522 0x116430980bf0012 0xec0c2876f0092) (w 0x28d4191404b8c1e 0x61402586150faa 0x174024803b08b2 0x175c4ea403b8076)) (q (w 0x1e64662852b077a 0x7f42598a351a9e 0x1f54221818108de 0x7e430a876708b2) (w 0x1260c2803b0606 0x12e2de840f0b39 0x173c2e68d570305 0x17630e864310ba))))))) (q (q (q (q (q (q (w 0x1a8c3768bfb0cb5 0xd6c1b98355184a 0x20140f0804b00ba 0x1762d2861d030a) (w 0x12402e815f0ec9 0x18543b087d50006 0x11640c883010012 0x6143b787690eb6)) (q (w 0xec18181f90c1e 0x5c403481688093 0x25415b87750cea 0x11bc1b383631272) (w 0x25c568825880bb 0x294103877512a2 0x91440680c90872 0x81a04fc05d08de))) (q (q (w 0xd740538315012e 0xda05fc46f1272 0x279c05480c9052e 0x11bc27e8069040e) (w 0x50c07e81668187 0x2fc061809f0283 0x5d202ec74d00ba 0x41c2408041014a)) (q (w 0x504122815302ce 0x12040ad83c28083 0x7204fc153020e 0x1c3a05fc12313ce) (w 0x1c741c680030932 0x27c0b58097017e 0x1040a381450196 0x1060a0824508de)))) (q (q (q (w 0xadc0b5809f02d1 0x5040208363012a 0x5d2020c46f048a 0x29c18a815d05f2) (w 0x27e1a6893906c6 0x30e0bd82f502ed 0x51405f8037071d 0x1dd406183630286)) (q (w 0x141c3eb80a90086 0xdc44ee885d0b96 0x13ec3e7861d0c6a 0x10426a84f509fa) (w 0x63402e846f013e 0x60401d83030092 0x92020c60f0c2a 0x106c0b240438a56))) (q (q (w 0x9429081731822 0x24e2012c10709f6 0x1760b3817506ce 0x1740a387991821) (w 0x12408384fb0302 0x10b4399405d831a 0x10c012805d0246 0x60402084630b5a)) (q (w 0x634024803b0606 0x148420240258c2a 0x1e1c083879903b6 0x10618187a10006) (w 0x13ec020852b1039 0x1ccc001846f0f0e 0x5400d87a10f16 0x60430a8025003e))))) (q (q (q (q (w 0x634024803b0606 0x2e42dd8c80804b 0x2b2c42e85cb06e2 0x20ec0c681630ca6) (w 0xec18180250c1e 0x51c61f40418322 0x17bc16c886108ce 0x23ec1b885bb04f2)) (q (w 0x19d41a6861d119a 0x10e0c082b7012a 0x29400e84670ee9 0x9140b4872b028e) (w 0xadc33a804309aa 0x280435e834d012a 0x10428386530f1e 0x604024818d02c6))) (q (q (w 0xc0c012860f1076 0x3382021c1910076 0x1bc3ba80c317ba 0x30fc10f845b0152) (w 0xb9410d86250356 0x60c083832b06ea 0x208c0038515102a 0x60402085070086)) (q (w 0x1240a983010012 0x1e3c3fb818d02c6 0x20e4307883b106a 0x64401d8303004a) (w 0x1043098cc08083 0xc040c880251072 0xfc2012c03b0606 0x143401dcc4f03ba)))) (q (q (q (w 0x187c31b853f081a 0x61c00485430c6a 0x148c202404189d2 0xc346c740438a3a) (w 0x1f446c1870b06be 0x241c187050c2e 0x1c7408b82e7071a 0x180c46287148093)) (q (w 0x1e84302872903be 0x2438e81170092 0xdb44444049871a 0x187452683d91366) (w 0x153432781810e2a 0x99447c85271666 0xe0c3828a930ade 0x11a425785390722))) (q (q (w 0x105c203870b0aae 0x6438787290756 0xe3424e8d6f0f26 0x152c29285de80bb) (w 0x1743d086510516 0x93c1d583f3082e 0x641c6849d1ade 0x15ea02ec469095e)) (q (w 0x8a04fc8fb0b76 0x1354276854d032e 0x10c3068715013e 0x11a4387805d073e) (w 0xe3428d8019095e 0x6646a78ce48087 0x233426a898b0e66 0x11a41c68d890012)))))) (q (q (q (q (q (w 0x29b202ec39d0966 0x1ccc011834f011a 0x6040cc8197149a 0x92c28d83830e0a) (w 0xe34021871d04aa 0x353c2288404811b 0x35e410940a58966 0x8dc0528181011a)) (q (w 0x187402e88cd09aa 0x92c2e48d8908d2 0x203202ec39d071a 0x365430180a3117a) (w 0x147c202408d871a 0xe3404685771002 0x1c52046c4b3073a 0xe346c1808d00ba))) (q (q (w 0x1824024872280bb 0x1c3c00187a1045a 0xe34021871d00ba 0x17a430185de8087) (w 0x1261c68605049e 0x143c02ec6070e39 0x192c38a84e10a7e 0x10c39581910092)) (q (w 0x10641f9845f0e1e 0x23d400240498756 0x2c16486f0811b 0x9942ab819114ea) (w 0x2a4c53c808d0766 0x1c146b787290f26 0x1c2c1c683910706 0x10c3958049101a)))) (q (q (q (w 0xe4412640498e1e 0x12438780430e56 0x2966b787928093 0x14ca05fcd6f0719) (w 0x1ab435c80c38136 0xc746c483810556 0x18343d2415b8322 0x64453a815b005e)) (q (w 0x23453c82650b7a 0x2fc39485571526 0xe441c18705014a 0x1c2c021872b071a) (w 0x1e82046c0490e3a 0xe3438e808d0c0e 0x2a2c10b8a44811b 0x275205fc61d0a1e))) (q (q (w 0x10141e685350bb2 0x1e944f789430e52 0x9fc2de8733017e 0xdec011829f04c2) (w 0x10451589371a92 0xe0c38285c91b12 0x234385824b0722 0x644024839d0412)) (q (w 0x1061c680430e56 0x4e20adc11719ad 0x2fc3d2815b15ba 0xa7c130827f0b7a) (w 0x36244c18a2b126e 0xe441c187050322 0x1c2c1c681a90a36 0x234021872b0092))))) (q (q (q (q (w 0x3632020c0410012 0x180c3d040498c12 0x2fe3d289ef0f26 0x23402180490e55) (w 0x1261c68041017e 0x1e4c13186130ef5 0x10405f8049101a 0x10c395838d011a)) (q (w 0x2ecc19583448083 0x126270892509c2 0x1cac28d83910e1e 0x1041c68d830086) (w 0x1c8c4c887148083 0x23651a84568087 0x2a7a05fc5250bcd 0x6340b14127824e))) (q (q (w 0x5763278c1482b7 0x7c20afc4b3136d 0x5401b41639ae2 0x5962d78896806f) (w 0x27320b3c0410d95 0x16c446e41698b9e 0x5c62d7894682d7 0x1b720b9c3850b6d)) (q (w 0x7c4734175870a 0x5ee2d08a1682ef 0xdaa0c1c61d046d 0x11bc05e41c9832a) (w 0x20e1d78082817b 0x22005c5570015 0xad400441dd8566 0x7060e0800883e3)))) (q (q (q (w 0x220fdc3050011 0xabc00441fd8572 0x85e15680088427 0x22044c0890011) (w 0x71400440818102 0x86e1808008838b 0x220f7c1ef0011 0x21c00441f783ee)) (q (w 0x7d60fa8008810f 0x2210fca030011 0x8bc004422d8462 0x261198008845f) (w 0x742101c2090405 0x8240e741d18412 0x74e10481d2839f 0xc3a045c2090115))) (q (q (w 0x82418442318412 0xdfc282837a8413 0x138438686308467 0x12bc36042378c3a) (w 0x92c11b8c3e8497 0xfec2008041071e 0x8de05d870f07ea 0x8dc127c60d0e29)) (q (w 0x9560e3857e846f 0x1ca2130c0bb0e1d 0x9d40e742638c22 0x125a0e7c5790afe) (w 0x104517870f1496 0x282c25d86f084d3 0x4e438a87230226 0x1124225860d0c2a)))))))) (q (q (q (q (q (q (w 0x22425687330e1e 0x111c1ed83d700de 0x1c2c1c187050a86 0x10041258c3f046e) (w 0x1041c783f507f6 0x9d60448a8684d7 0xf5c037844704d1 0x138438784ad07ba)) (q (w 0x9d4399818f04d6 0xe3c020824b187e 0x92e1fd840107ea 0x1ca42d0831d1545) (w 0x12640e1870b0c16 0x143428480fb011a 0x29cc587853f0a86 0x11f438283830322))) (q (q (w 0x2034395804108fe 0xea4151878481f7 0x9d43998b3f1456 0x2ec0ea81d304b6) (w 0x6ac02087051ae6 0x18e439581a7071e 0x23ec38a41c3867a 0xaf446141d38c16)) (q (w 0x1c2c11b833d05a6 0x3532134c0f5132a 0x92a135c04101ea 0x542052c49d014a) (w 0x3d411f856d0652 0x23ec16680b882a3 0x15bc30687150c3a 0x2942b381510ae2)))) (q (q (q (w 0x546135870b04d2 0x186c0fd89030e45 0x24c439586510962 0x5460a8880d04d2) (w 0x1c141c18205049d 0x8fc00c872a847f 0x25aa0a8c1510e1e 0x8c24d80ed09aa)) (q (w 0x248a085c0410216 0x30940b281af1a6a 0x193c38a8183195e 0x17fc15f81971332) (w 0xb5c13286290826 0x3844b581a105a6 0xcf408584fb0936 0x1c7402087050706))) (q (q (w 0x132c674410b82a2 0x12cc085423f831a 0x1e0c2ff8cc28217 0x1824021426985a2) (w 0x42c3958aef0c96 0x1c52021c1510e3a 0x1c8c135c9910c06 0x1c74085872b03f6)) (q (w 0x1e22021c04302a2 0x73c38585a3096e 0x10430287290086 0x37c51b4043867a) (w 0x394330865b14a6 0x324c68e871b0362 0x1f1a0e7c33d03c6 0x1ab451b82ab09ca))))) (q (q (q (q (w 0x394374865b0cca 0xcf406181af01e2 0x30e542827f0322 0x2c0f1c60b0e51) (w 0x73c2bf870b0186 0x70c5428a2304fe 0x2034102890b0e2a 0x1c141c181910086)) (q (w 0x1c74085872b0082 0x10a438a404382a2 0x2e540c683590e66 0x54438e80f510e2) (w 0x10c38789310e56 0x1c8c0fd89e88217 0x1c3c498872b0216 0x24c4395410b8086))) (q (q (w 0x1c3c0a8871d0006 0x58405e41c38086 0xf845ae83d7017b 0x1ccc32884690972) (w 0x42c4988c530e56 0x3d40e1880d0c0a 0x1040a880430e1e 0xf5c05e808a8087)) (q (w 0x12e410f83e116ba 0x10c02089e908d2 0xb3a045c6510c0a 0x1caa05ec1910cee) (w 0x22e24e826b0116 0x203404586090e45 0x93a02ec80d00ba 0x193c55a408b86b2)))) (q (q (q (w 0x367c3538a210e2a 0x8c45481970e1e 0x4ec19883430682 0x1c141c1837f06f6) (w 0x22c17981130086 0x32cc0b18d928047 0x92c1eb813b0776 0x12bc387872903be)) (q (w 0x8c00c811b08d2 0x185439140238082 0x291c69e40238046 0x1bc02080b68117) (w 0x2241f040238046 0x1ca43278715078e 0x10408d84af1626 0x10c01287230302))) (q (q (w 0x634399846f00ba 0x10fa011c0230a4e 0xbbc17982c3050e 0x1c3c0208810816f) (w 0x109c04d86b28217 0x234085409b8a86 0xe0c29f809b0686 0x1cac0c8804302ce)) (q (w 0x230c125408d8046 0xcac6c2410b85ce 0x8dc53b8ab101c2 0x59c24e810b000a) (w 0x234011872b0086 0x16ec3bb83b08217 0x8dc0d380490b02 0x104085821b000a)))))) (q (q (q (q (w 0x8c395849d0086 0x185c0d14049811a 0x3ba024c05d0092 0x98c077c00b063a) (w 0x2bb40c887c301ce 0x12412a870b014a 0x59c02087050706 0x8c395808d0086)) (q (w 0x39c077404980ba 0x224399818f0f86 0x69c0d482350e52 0x294576824b1ade) (w 0x1c141c1870b000a 0x2340218167093a 0x12402e80230e56 0x26e04d853e811b))) (q (q (w 0x8dc558832b0322 0x1cac0b38049011a 0x12602183830046 0x16942dd81d30e51) (w 0x10c02082550af2 0xc39584e1000e 0x236024871d00ba 0x3a4052c60b0e29)) (q (w 0x23438585a10e52 0x17400380030e56 0x1c72046c0490e3a 0x1c8a074c04919f6) (w 0x29605280e90c26 0x3a602e85a10e52 0x1c8a085c17307f1 0x4ec08dcbf3004a)))) (q (q (q (w 0x1c740218c730056 0x46c5fc41518092 0x544549839902ea 0x1a44362810b0002) (w 0x1c141c186db0d6e 0x155c1e7808d0086 0x1ca4041861d0096 0x12438e80e9014a)) (q (w 0x45c52f400180ba 0x173c251885d17f6 0x11dc60e85130c02 0x1c1430e83cf0002) (w 0x29439485570086 0x6024871d01d2 0x24bc1d688990e55 0x183c391811712b2))) (q (q (w 0x12438e804108ee 0x1c9a085c08d0e1e 0x2264395818f0096 0x25641d682750e66) (w 0x1c142fc85ff058a 0x42c046870f0082 0x29439480010e2a 0x12438e811700ba)) (q (w 0x2aac0ba80ce8237 0x1ccc395818f10e2 0xeb41d782751132 0x10c02087050706) (w 0x1c54085808d0e1e 0xbc40f2876b0002 0x29439481170236 0x46e024871d01d2))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5387052824449547804712),(1,123703179010133),(2,1026874047126208553),(3,66527433515093),(4,792724804889280552),(5,544992186538917895),(8,981897982155620454),(11,119860593524869),(12,15101255893),(14,119860593524871),(16,119860593524883),(17,1013428123457339524),(18,12281348129),(19,262464748901864310168371920935),(23,4685950429614276362257),(26,46733271146501),(27,7674683292164526555269),(28,436885451765448733),(29,144295842390978568464424461939687890878493),(30,118761216065669),(31,1148541614333493405),(32,108311694327940),(33,80273342496821),(34,139649050722388),(35,954832948111769655),(36,118207298977924),(37,549505681905721421),(40,32038969469258819210313750),(42,55531847458869),(43,21103644626026187005835980423169310738),(44,3959857172),(45,41210631867110462402795968649508216952),(46,80273342496888),(47,118761216049287),(48,9150598488138068492316),(51,572013783364026447),(52,9150598491985956544632),(54,7637843850511506276487),(62,9150242665829321605160),(64,9195020328),(65,69825901289551),(67,9195003944),(68,9731907624),(69,314473646126955815360006520848),(70,80273342496853),(72,140202833838293),(77,436899745819492384),(78,8117504253867792375965),(79,125905088274524),(80,515044717463179285298995593348),(81,140202833731774),(82,127003392000132),(86,970583075800442688314964295726),(87,1062963875161702575),(88,15369609380),(89,123709488275613),(91,38387490409350090360979478),(92,8523710524),(93,1876181),(94,32040113279997874037776425),(95,1148541615004549206),(97,17614319707706768327837589186973859846),(100,1116993323036344440),(101,102266460979345),(102,549493036112060435),(103,1182081070102621274382749162847808696671707142),(104,1270064574820999191),(105,15089819494550314680328),(106,5704917069),(107,468429893160804397),(108,7969952763744539287593),(109,9408956436273848197159),(110,572010484829167671),(111,1639361395613409321),(116,657599221734383717),(119,2454429084703589992141838750990340),(123,5704687645),(125,5172628534898366375716754830319668),(126,86321663205428),(128,117107988783156),(129,86321663090740),(131,117108525670452),(132,117107988668468),(133,1148498178321973339),(135,1751936542622015492),(140,36573585117064633111732264),(141,44130736737876399951896616),(142,4624914339080907636745215457599633),(144,20106723629187501392628396712067088416),(146,4161118240),(147,100615448461398),(148,9408956494009484279928),(152,67073766473773),(153,1148541614534819985),(158,557140121105158535093331165341),(159,32039744336098754493218836),(160,8117414157133615882292),(164,8191345273908451582099),(165,999920078253678749),(166,851274898043265171),(170,1153045214564819101),(172,8191210138977971642510),(173,15033565217),(174,1148541614803247264),(175,1153045213960839328),(177,8302030241950000717958),(178,4021840609816753848364),(180,4685941425715099918383),(181,33551455035463848864268334),(182,8228184702363708260488),(183,68917036683604143542820949),(184,32946918338680239438708780),(186,32039855012066195602448405),(187,77077212075463598836686900),(189,110621361619237330831917126),(191,1013428677709635636),(193,8523317295),(196,15089914059146702094353),(206,2150098844208105591415719610859524),(207,29139004432392),(208,7248191508),(209,136351858475049),(210,51682885673015),(215,262473816140686350512724017158),(216,2150098844208105591415721020260358),(221,10773132750418941878276),(222,10773348923201055662084),(223,10773348927599370608644),(224,95118829191208),(226,90718635196456),(227,125905154768936),(228,631416521395984781813470076980),(229,125905692565556),(230,125905155432500),(231,2150150839503144320321109140774944),(232,1026915284114505769),(234,1026915284114505781),(236,69825901084719),(237,8302034749398522790045),(238,97318390079528),(240,8188108845),(241,1148498178321973350),(243,2150190459327278751542655389589525),(244,10846928735012546469894),(245,3763527634444456624148),(246,722988418703555085364703068164),(247,100617059360808),(248,11879686184),(249,53881573171255),(250,100616522227752),(251,127005875298344),(252,136349911810081),(253,136901614297128),(254,11879456808),(255,66526561099861),(256,8275485591804860788178994969722924),(257,1035923583015108649),(258,572015433302425653),(259,1117016417612955768),(260,101717039816745),(261,31435797993673398306627605),(262,2109625644956748708408587375001619),(263,990910679572783251),(264,990910679572701236),(265,11879702568),(266,75263934301227324539912276),(267,97318524297256),(269,101717106917416),(271,136901613223976),(272,454896551270432809),(273,38387896242237055963684886),(274,1031427680371900468),(275,17613609719373400390608801323645190148),(276,14905541235787317420095),(277,140203236532400),(278,828759099600830504),(279,6789194543930004275240),(280,136351857418281),(281,3911007015290383106070),(284,828759099466383400),(285,140204376522854),(287,1819524075560075281),(288,4686017986907825692713),(289,262470492148165809932799000625),(290,66497856775238581174181940),(291,1806001728584532012),(292,633902075390189448031935037644),(294,53332153114692),(296,34088551882759),(297,17614360195764928077464284904494039061),(298,125907235143720),(299,123709487718493),(300,102266259734690),(304,1031404588010340436),(307,32039928803547739469381652),(308,2109620688964945342835172097466404),(310,9445746394416463192209),(311,140753461969069),(312,53332018831392),(322,4685941425712012869679),(324,14610298722576975192108),(325,1153052361793077445),(326,6174498869),(328,103366442131508),(330,9408623198495906701364),(331,8191210155471317213326),(332,12396648917279309037584),(333,4685945929313788010551),(334,21103725760616665366321801553984733228),(339,123313975794438577060413468),(349,32038969473762418837610500),(355,136904298438751),(357,125907236134964),(365,981902929958592674),(366,846777896022474804),(367,103366442385460),(368,103366442254388),(369,101166076821556),(370,103365100077108),(372,1491011),(373,262473513614020486333089488900),(382,125908511531156),(385,136901614297140),(387,1751958533391704108),(389,136351858475061),(396,38387305919393554151768086),(398,468430992873742368),(399,963886877013344311),(400,571990141984759834),(402,14832607359),(403,2150173131189781296628164591108116),(409,7315234848),(411,6174498845),(420,6509994013),(421,103916399468596),(422,103915459944500),(430,67103057689934427164221585),(432,1639377341283475500),(433,105015642783906),(434,140200551743650),(436,10847144930335655264275),(438,8523472967),(443,7969952773637392490549),(444,8187789357),(446,3837386693622570016800),(449,80273342496835),(455,896305396087570564),(458,9445746396066469290144),(460,802221719300356454291347898377),(461,1459221259950268420),(464,1031427681042202664),(467,32038821863774984626946052),(468,6510067772),(475,1468220762757849094),(476,1468229558850871302),(480,69822679785504),(484,954863183070994486),(485,1035945575865442438),(488,3557064733),(490,1144014368158744630),(497,1144030862041161781),(498,7896161326732369723446),(501,30239321489415),(503,463918594536169513),(504,15053020595190753755202),(507,16711950376),(509,932334193106534532),(510,22542136016901),(511,3959857188),(513,34088820334630),(516,20272877118751654695208207074776694828),(517,57181383303245),(522,572013783363805225),(526,130307430523052),(527,631424381849088776791628423288),(528,71335072956955161271705745),(530,631412290155629643059306758196),(534,123709353599109),(535,544992185599828009),(537,968383332164452484),(538,486445941139087401),(541,4095636603756207259692),(542,314473645979548500905083387948),(544,3911007010341037252612),(550,136903559790678),(551,4021840612566875078672),(552,1013430876934627488),(554,932341890627543176),(556,15033663521),(558,1153045214564884685),(561,9150598488138068394000),(573,207993875794555024665588318212),(577,125900591636533),(609,17614035677211874224287235610173915140),(613,368657),(615,262463237744553761984366157830),(616,436896996302069777),(665,53332622925856),(669,13540410107939457957927),(670,67076719624269),(675,572024229798355023),(679,9445746394416664912029),(684,572013783363862583),(686,15101288605),(688,103910358720529),(689,779210707002597512),(690,4058752127208774164559),(697,32040113279987428408877073),(698,6510256208),(699,1148541614937571541),(706,752682354924100121503320932357),(709,1116978477548609557),(710,67102135271651103778979985),(715,1035953266741813289),(717,4685950429614880497685),(726,117110270566547),(732,1013430876867526816),(736,3689758689041876090884),(739,3020234784),(740,130307430383788),(744,116558702215229),(751,1144045712428351662),(752,819740902611918902),(757,5704744989),(780,17614360195764928077450771906454282244),(787,1153061707440685213),(789,454914143926263849),(790,1153045214363517085),(798,824239005151297638),(806,6510215197),(812,262473514868597264271750602830),(813,1787965337157812228),(815,1751958533056086060),(816,1823994134176776196),(817,468396903785209861),(819,31435797989182994966487072),(820,19948751844240868136501252),(821,3252489),(823,3350793),(824,1153061707440652433),(826,932341890627543180),(827,3959873568),(828,17281667831034415822194456043303616518),(830,123157584216160),(831,6174416941),(832,262470492037476332793191841836),(833,116556286443604),(835,3350811),(837,3219749),(838,3252517),(839,123157516820533),(841,3350821),(843,3252519),(844,136351723798648),(845,119989097627480888594112530),(846,3350823),(847,1769972931565568044),(848,14646976032994075500562),(849,1783483730447679532),(850,122602056753184),(851,1819512527466643500),(852,1842030525603495980),(856,3837386691973973352455),(861,1010191112280821755587106193452),(863,38085074311363111413989420),(865,7248502869),(867,207993875794555023565875363844),(868,3252549),(870,3318085),(872,262473513798528459466831339524),(874,3252551),(875,3318087),(877,14942340130748496445506),(879,14610298737421724516418),(882,139652406165606),(883,164714279950016639465063052577125869699076),(884,1769950940997263366),(885,572024229395554366),(886,468429889805295621),(887,3318097),(889,3252585),(891,8214690355266556165292224770646037),(893,14905541226987667136544),(895,126456119148646),(896,5922721126019523290836145675747332),(897,2150158273189152981948456065581074),(898,80273342496875),(901,1026900988382969956),(903,954843394345042004),(906,1143994578694602878),(910,963850593599782998),(912,436899746557763616),(913,819735405523927094),(916,1035908187637710950),(918,468430991934496847),(920,1153061699789250623),(923,490947339595644932),(926,262474118076966323544475885574),(932,468400752277233669),(933,3837377684775725506565),(936,30240126795781),(942,9150593936703510732885),(949,468430991934283783),(952,69826371133527),(954,7674624745370176069774),(956,53332018872340),(958,140203035205839),(959,1031432077813973052),(960,7248511029),(968,7181320242),(971,17614360195764928077464281604348329988),(972,123709353992340),(973,252559716987521837668862312452),(975,69825498677335),(989,262471398990104467996261335084),(994,1117012568181407864),(996,2150145892579612871030002589990932),(997,77380624437267988963786926),(999,9371959417022582866041),(1000,1013427578130948217),(1001,963856087936049173),(1002,8301998720048258031644),(1003,68010121097625910757654649),(1005,1031448024222597253),(1012,1002768005627685544232784904196),(1016,8486515701484524347494),(1018,17282012711237326575327518455906025508),(1020,490925348289355796),(1022,116558702321757),(1025,450407795049955357),(1028,69825297080375),(1051,311992928758686608703602655273),(1056,55528894382125),(1060,1842020080779714564),(1064,7248240693),(1069,136904499511396),(1070,8523595838),(1071,51682885672982),(1073,6778691661),(1075,8523374642),(1076,46733271195701),(1077,46733271162933),(1079,53332622811168),(1080,47832447057940),(1081,59377654865940),(1082,314468810054886610900305330238),(1085,1144000075715485717),(1089,118211795263540),(1091,14831755317),(1092,495453140528439366),(1093,572010484829167636),(1094,9408695258289840373905),(1095,262472306053458114634320543810),(1100,123709353935044),(1103,8301958157414907936913),(1104,8486529217774857560160),(1106,1153045214430691488),(1109,16711139414),(1110,959370087072161844),(1111,1013431426018943109),(1112,123709555245192),(1114,1116978478018658389),(1115,47834460618772),(1116,69825498669118),(1117,382843355748802580),(1120,46732801212424),(1123,32989040254996),(1124,454896551270359060),(1125,12281626691),(1126,8523579452),(1127,69822679760934),(1129,118761014722696),(1130,118761551667336),(1131,1026874047126478889),(1132,633902377325937933076073472041),(1133,13540387581146570522690),(1135,743151116342337574),(1136,463922444504784918),(1137,17614360195764021198591594200123359236),(1138,32989040255012),(1143,69822679744544),(1147,846777895552704564),(1148,6107603012),(1149,8523710556),(1150,54431530385428),(1151,6510329948),(1153,5704704053),(1154,3691421716),(1155,2751643665),(1156,1153052361793077452),(1157,3557163040),(1158,29140078297108),(1159,11878760480),(1160,9408839379524223475862),(1162,572013232198762549),(1163,125905088233564),(1164,6174711861),(1165,8523579445),(1167,140204444491933),(1168,53329065590801),(1171,1143994579432841342),(1173,1031425481348718644),(1175,53332421566486),(1176,6510256181),(1178,7248511027),(1180,851275997957562420),(1181,7859141733400089698356),(1182,6174695484),(1183,50583239688252),(1185,140202431127709),(1188,1121499673590276148),(1189,101166680801332),(1191,1121499673590530100),(1192,104466222637213),(1194,136904231075936),(1195,2751701009),(1196,47834259308599),(1199,47834460635191),(1200,34088551882793),(1201,8188076061),(1202,4095636594410358423596),(1203,6715317451106894135349),(1204,69822679785513),(1205,6174449684),(1207,5152286701149666038394332898271368),(1208,1148541614735728785),(1210,47832446869511),(1211,572010485164728352),(1212,8188166197),(1213,4685950432362250092604),(1214,50581561843732),(1215,56630687752199),(1216,990910679572783156),(1218,117658213859389),(1220,311992929939422362203222278210),(1222,4095641094161963606038),(1223,8523595831),(1224,69825498636343),(1225,38387305865344310571245600),(1227,963856090687873110),(1229,9371959420870940672028),(1231,393245),(1233,7896161296494189248567),(1234,3210111805282712813596),(1235,4058752127208035762198),(1237,5839167517),(1238,7674638264415596716168),(1240,69824693108765),(1241,314470321470415540720478142508),(1242,53330005098515),(1243,9445746394417000456352),(1244,34088887181333),(1245,8523276317),(1247,1013428677709635731),(1248,262474421489161483201370275844),(1249,9150404781669125644373),(1250,9150598491986426708088),(1251,140753327890608),(1252,59379332644893),(1256,8301827554674377588872),(1257,544992186539229222),(1258,1071978770998018193),(1260,1876173),(1261,1008923978502946869),(1262,8523726910),(1263,47832917008422),(1264,1040455223477338247),(1265,100066027610166),(1266,126454307012669),(1268,16711950520),(1269,15101239501),(1272,1787965339640979460),(1273,252566065176379990021716885508),(1274,22542136090629),(1275,495452590638030889),(1276,32038748090315536790306857),(1277,50581561843748),(1279,1819512527802261548),(1280,118208037281844),(1282,1026944425064693846),(1283,4161200147),(1284,270245116848013317),(1285,572010485097603104),(1286,391851654649405462),(1288,463918595878346759),(1289,46731995906053),(1292,14610298739071461736514),(1293,30239321391111),(1294,1823994134915096582),(1295,3557064723),(1296,69822679752751),(1297,3557138464),(1298,1144034165945630846),(1299,7674638256169058181253),(1300,30239724142614),(1301,6510051376),(1303,53332018855968),(1304,876604),(1305,876636),(1307,217709476692000),(1308,572013781216305193),(1312,74961075454361527884324984),(1313,1117010915222388856),(1316,1031425480274780212),(1318,8523309088),(1319,959351393092788276),(1320,32039854998555396720312336),(1321,1819512527466668073),(1322,9408636703796895031348),(1323,6107603004),(1324,55531511849020),(1325,13429680096205456506924),(1327,262462330902642123870004674578),(1329,4685941425713019543593),(1331,468400752277372945),(1332,136353871282296),(1333,136347898544214),(1335,57181383336013),(1337,753723),(1338,3837386691975785865248),(1342,15369019444),(1343,53329065574417),(1345,990388907281733631615105925138),(1346,6510067765),(1348,12684083232),(1349,572024229395554336),(1351,136353871233078),(1352,4021845122763840700453),(1353,468430992873914404),(1357,136354073288824),(1358,15369347124),(1360,14942159967518256578564),(1362,119688342092277903713206338),(1363,842263300809064500),(1364,53332622876704),(1365,53331481591825),(1366,436895898266763281),(1367,53332622442525),(1370,1153061707440644256),(1373,4161011741),(1376,633893310309008307954044551222),(1377,118760544542855),(1378,8412688191693260423366),(1380,463918594066391081),(1381,8523726942),(1382,981901280825409620),(1385,136903559659574),(1391,56628540227631),(1392,17614360195764928077450771906454241284),(1398,55531511914501),(1400,53332622876701),(1401,1153045214162182304),(1414,53332421566496),(1415,6174384160),(1416,1153045214564909216),(1418,5839020087),(1419,15503843494),(1421,1946337300),(1422,8302034751047790600349),(1424,8523522077),(1426,6510256195),(1427,53329870954518),(1428,6509740052),(1430,118761685901447),(1431,15502852163),(1432,1153061707239112879),(1435,990910679572783237),(1436,8302034753247350751377),(1437,8302034753247350333585),(1440,8301967182757513920662),(1441,544991084745760809),(1442,69825498636355),(1444,441397847553171511),(1446,1121515616441466934),(1447,876597),(1451,14429438019),(1452,1153061708313141438),(1453,1153061706232332450),(1455,8302034751047588905117),(1456,129757741752484),(1459,1013430876934693021),(1460,69824827285557),(1462,14227628085),(1463,47833453936695),(1464,30225949706237499448532996),(1465,123153825849411),(1468,4161183776),(1470,53330475032593),(1474,69827176546359),(1478,837764099563708551),(1479,69822679760918),(1480,7563957791726800871560),(1481,1153045214430691535),(1482,47832917008437),(1486,4161241117),(1487,507933),(1488,15101255815),(1491,98530332310453589293457414),(1492,727940178971584252433408524294),(1493,1013406683718885509),(1494,1031448024491663508),(1496,855785096552431751),(1497,53332018757692),(1505,544996034964398118),(1507,136903963353236),(1508,4161085457),(1509,14832099388),(1513,828762948495523990),(1517,1116968032187777040),(1518,936844940499099784),(1520,9150242661430939549736),(1525,468430988847120391),(1527,5839044627),(1528,33539064520742),(1533,6308945939),(1537,436900846203306001),(1538,47832447107091),(1539,67075914219597),(1541,14315123789751604518916),(1548,4026900497),(1552,69826370789398),(1554,2576128491667288936085707345477676),(1556,8486529194685113376822),(1563,136901412503606),(1564,16711139382),(1565,262460819745340580137078677510),(1566,16711139430),(1568,262470492037476332790507159556),(1569,14905446626106859135008),(1570,6510329885),(1573,116558701961237),(1575,119687567288493311217205314),(1576,1648378493358686257),(1577,2751627281),(1580,262463237855265752722788368388),(1581,463922444504588329),(1582,4464575966839121977352),(1584,8522967767039405907990),(1585,6510067760),(1586,51682885427219),(1589,4161183792),(1591,12818284576),(1592,1819524075560099884),(1596,314468810091802611547632033836),(1599,91813382119446),(1601,17614238573116594006839822205619388460),(1602,468430992672546863),(1605,47831507435527),(1606,1144000075715502165),(1607,140754602934447),(1609,47831507533831),(1610,29140413947945),(1611,4464548965584940474423),(1614,123616465476733269268643844),(1618,906210194384828244073138995238),(1619,572010483016982557),(1620,441403896880578610),(1623,69824827506767),(1624,569517103277352646072343863432),(1628,9371981942711529709673),(1629,1842018981268070406),(1630,55531511709741),(1644,1008906931979452512),(1645,17593662578695),(1646,140202765713462),(1647,47830903455763),(1654,69822142816288),(1659,1819512527667970077),(1661,127002116546615),(1663,122406949266710146943524885),(1666,69825095983126),(1669,436896996302168093),(1671,14905446623357140467741),(1676,4058752127205888040982),(1681,1842008535035191302),(1684,2576128489248662461534013315137540),(1685,1153061707439792191),(1686,32038969464750270773895174),(1687,1013430876934627473),(1688,468430990323638319),(1690,56631157776391),(1692,3911007011441152860182),(1697,7181353014),(1700,53330340814865),(1702,125907235151892),(1703,8302021240249244057760),(1706,2147663877),(1710,779210706197250184),(1712,123314344747336098625716290),(1716,2150163226158272814053234070536238),(1721,3691421732),(1723,2211045119104011747347490360803356),(1725,14831943740),(1727,2150170653798176453410861072367660),(1728,50583239294995),(1733,69826370822199),(1735,117110337724468),(1743,1824004582758588422),(1746,67625804152854),(1747,14905446623357610328096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c402588db02f5 0x46c4d38da5094e 0x42c3828383022e 0x29439480010e2a) (w 0x174024871d01d2 0xe3c44c80fa814b 0x294391821b1b1e 0x10c02080010e2a)) (q (w 0x12438e805d0c2e 0x1c52000c08d0e1e 0x2a0a020c7230c1e 0x1b6c612847717f6) (w 0x18742ab80830096 0x78431e82470d4e 0xe0c0128ced149a 0x12438e80430e0a))) (q (q (w 0x1874391800100ba 0xbca020c70b0082 0x77c4fb8c5b0e62 0x1c7400081e3022e) (w 0x193c07d40a58092 0x17430b8043014a 0x23438780490e3a 0x2e140f080b6814b)) (q (w 0x90405bc61d06b2 0x10408b80a50e2a 0x174024871d0002 0x23413040018e16) (w 0x66c4e840018002 0xb52020c09303fa 0x12607881370056 0x1102049c1f70011)))) (q (q (q (w 0x296076833b1412 0x360433040e9830a 0x84c12c40fb9b3e 0x13843c0410b83e2) (w 0xb4c01881bc8237 0x1a7c19a82bf07fe 0x169c06c41518d16 0x3d417e881481b3)) (q (w 0xe7c469416181c2 0x30413981d482cf 0x7f4032806b0012 0x4e009846d1586) (w 0x50c0a28b8d00b9 0xb8a02ec17902fa 0x10ac2514065838e 0x27fc201406b894a))) (q (q (w 0x592060c2a514a6 0xd6c0ec41458826 0x2b2c6428d7e82e7 0x155c4d986431112) (w 0x6dc2b8417d8c3a 0x2ec45041a78b7e 0x17140f885f28353 0x222429d817a836f)) (q (w 0x5c000417b93a6 0x10a00bc021003a 0x7600f80150036 0x5a010c9b7002d) (w 0x2c42021c3950a56 0x147c00b41c38966 0x57e0af81c30a52 0x74e3ee80070fbd))))) (q (q (q (q (w 0x6f60de868d0e2d 0x1cda0eac90d0c31 0x1b0c07380f301de 0x113c49a41d991f2) (w 0xdfc151827d05da 0x109c35d86a906ae 0x14fc1388b0f0a86 0x13845198a73164a)) (q (w 0x7962608ca883c7 0x1fbc3fe85d10135 0x1b443f487968137 0x288c1bd835313fe) (w 0xbca0f8cd73067a 0xd820f3c12b03ce 0x2a400b41bd837a 0x5400d8022846b))) (q (q (w 0x15b45b84023803e 0xb5c45d84eb04ca 0xcf448c81a1006a 0x11a42dc423781ea) (w 0x7c607281f08483 0x91e02c81650341 0x1afc31081bd07fd 0xaac555824701e2)) (q (w 0xdec13f81510d5a 0xcf40c88a231456 0x154241883c82a3 0x1d7c0c5809a837b) (w 0x13942de87808137 0x54400580c28497 0x93e0c8890b1446 0x24143b58751044d)))) (q (q (q (w 0x20540c8824f022e 0x20643f7881b0c72 0x89e30682371026 0x1641698d310d7d) (w 0x25c05487d6849f 0x25e0cc80c7018a 0x1462130c60f0fb9 0x17dc30f84a300d6)) (q (w 0x1ba457086fd0262 0x1dac024835301ca 0xaf45ca890515be 0x206c31c8261022e) (w 0x8dc40988190fde 0x4c611385390c1a 0x89e40d863902a1 0x2414018819103e1))) (q (q (w 0x206c40a82271ae6 0x18b462540318fde 0x2c44828b5b002e 0x11a400e8d730356) (w 0x6dc30787dd0c9e 0x205c01884690c9e 0x8dc40c81310b42 0xc61a185ea803b)) (q (w 0x2c3c13381d91311 0x356554842701aa 0x99c47c80330b81 0x9c458784271312) (w 0x15d2019c5751552 0x208c0c884e101aa 0x183441388290fe6 0x4f206ac0070c72)))))) (q (q (q (q (q (w 0x2cec0cd83df09ea 0x12bc011846b0112 0x1844c289c88047 0x176413741318c2e) (w 0x5543168295002e 0x11a43e8852d191e 0xc4030413d8c9e 0x185c06a860d027a)) (q (w 0x6c04640d5803a 0x8e209ec01f002a 0xe0409d829f00de 0x138449e877883b3) (w 0x209c2708c9683e3 0xe443bf42279066 0x13b41a18237927e 0x9ae2d0882484c7))) (q (q (w 0x209a08cc1ff0231 0x2284614811904d6 0x2aa4213865884d7 0x6442ba847103fe) (w 0x1f9c3f087df09c2 0x78e0c881e284df 0xebc65d87070a31 0x257c09f81ff076a)) (q (w 0x78c41a8823034a 0x9ac2ad826f044e 0x354307863905d2 0x13b411b413f8c1a) (w 0x323c14a8061130a 0x71c0db80b1017e 0x168441284690c9e 0x183409f80030fe2)))) (q (q (q (w 0x7430b80d5027a 0x11e41068c6481ab 0x45c4388d550d8e 0x75c004413f8016) (w 0x1b1c08581a5980a 0x25d40148153154e 0x4e404d80e100de 0x1fbc3c381c7026a)) (q (w 0x1c82014c191022e 0x29d40ba813f09ce 0x155c4ba80cf125e 0x28a409a81390b42) (w 0x206c0c88029102e 0x35ea014c1170fde 0x15ec2e884d30b76 0x1f5c14a8259029e))) (q (q (w 0x14b45ad83651662 0x1e1c0e381b70162 0x26e40a864f08d2 0x18b40aa877d0fad) (w 0x3062067c52d0c9e 0x8cc33489ff19ee 0x3ac50e8a290272 0x1d7c0c28b1b01c6)) (q (w 0x11a404d897f019e 0x1f7408b8029102a 0x183c40987ef1036 0x7406a88190c1a) (w 0xa609e8786803b 0xdfa00ec60b0039 0x1b6c06989ff016a 0xb9c174844907e2))))) (q (q (q (q (w 0x774063409b8322 0x26a05ac195012a 0xda432d409b8896 0xd3411240c78d2e) (w 0x4b434481ec819f 0x722069c663021e 0x122206ac531028e 0x6b439b40eb8736)) (q (w 0x12144fd80550236 0x13844be80f9127a 0x353207cc01d067a 0x169c45b88310722) (w 0x1834411800701ea 0x1c0207cc01d01f2 0x1afc35d82830d26 0x156c1a08271084e))) (q (q (w 0x6445098a2f1552 0x2c946a188d71456 0x1f92087c4e114e6 0x74c2d2812d8c16) (w 0x1c087413d803a 0xb2a087c01d0c72 0x9ec14a824d0722 0x209c42389e50d7e)) (q (w 0x169401486390b2e 0xcc40878613003a 0x4f401283810682 0x20ca07cc0f90c1a) (w 0x4f62d2810f8c26 0x59207cc0f919b9 0x46c5d98c950822 0x15619e82bd00aa)))) (q (q (q (w 0x2eca08dc3071815 0x150a09fc4e114b6 0xdc4138853f0402 0xc1c3548713027e) (w 0xd5c1a982e705d2 0xd040a7c4e11466 0x12740028a2b0ab6 0x3e41a9835700aa)) (q (w 0xd045154175803a 0x120e4c5a7029e 0xd5c02a814f0ab6 0x22320a7c00706a6) (w 0x295410c829503ae 0x62c3a082650ec2 0xd045878d490c6e 0xa4003814f04b6))) (q (q (w 0x154270817506a2 0x7407c835306ae 0x15607c801d0392 0x1c07cc60d1045) (w 0x16943058832829f 0x1540a78175803a 0x183430787de80ab 0x46a0a7c0550006)) (q (w 0x17f401588e3120a 0x16544fb821900a6 0x1fc462e81df11b2 0x14b45ac85cb0baa) (w 0x193c1a8860d1052 0x53c00e82e705d2 0x1fc2029c0550006 0x1694306811b8c16))))))) (q (q (q (q (q (q (w 0xa54098414f803a 0x77c10c81ad04ca 0x14b4647860b0fe2 0x96c306860f07ca) (w 0xc327814f00a6 0x7401480550a72 0xbca029cc630053 0x15662e81df025e)) (q (w 0xa43068c631045 0x941bf412f800e 0xa4635860d07ca 0x2ad2098c12f0a72) (w 0xa4327837f0302 0x15408d41ad825e 0x4c400e81ad06fe 0x5d2014c029025e))) (q (q (w 0xa2029c02900a6 0xa62014c053029e 0x1c4c09f837504e2 0x29cc353865f0dde) (w 0x156c46b405389c2 0xa94029405580a6 0x26d2029c2a90542 0xb9c17486611b3e)) (q (w 0xaa415080548237 0x138433f8a33000e 0x1c07c801d0052 0x3e6308882280ab) (w 0x169c2708a3300a5 0x5d400e802900aa 0x1fc046405380aa 0x2eac2968177012e)))) (q (q (q (w 0x240c3ea819b12e2 0xa7c30783e50062 0x1834231846f0a72 0x14c01482a90c2e) (w 0xcf44fc4029803a 0x73a029c35706a6 0x64451585c70542 0x23603f800080ab)) (q (w 0x21c204bc02904c1 0x369a097c1df0cc6 0x4bc33041318182 0x1fbc40d85c70262) (w 0x743b581df180a 0x25c40c81910052 0xa43068813102a 0x4c60d98268825f))) (q (q (w 0xbca097c60b025d 0x204c08b8d191a56 0x193c01481df0c1a 0x25e04b801d025e) (w 0x25c097c60b1031 0x169409740978052 0x76014801d012e 0xaf456f81d51651)) (q (w 0xd0c01c40298322 0x231c19680288073 0x22014c1910ea2 0x6c0004097838e) (w 0x1d6200ac01f002a 0xe200dc2e9014a 0x61400d401f8316 0x1bc117401b8eb2))))) (q (q (q (q (w 0x5c44284039853e 0x14c4b040a5847a 0x2934017808a80a7 0x2e4411a80c4825f) (w 0x53e0fe813f832a 0x16d42d88b851a85 0x6b622d801682eb 0x7260fe8b91027e)) (q (w 0x73e64a822102c9 0x1d320e4c1950391 0x53e54d8bdb029e 0xf020eac28112c9) (w 0x29a454781dd8322 0x183441d41e38c0e 0x7fe00c881e83db 0x13540f18b671071))) (q (q (w 0x78c41c84af0c0e 0x65c12042018c0e 0x55400b420d89aa 0x5560cb815d0c9e) (w 0x8043b684ed03fd 0x57630381e31072 0x5a0f1c4e11041 0x246a0ffc4ff09ee)) (q (w 0x576306885702ba 0x24e2100c01504b1 0x541fd4221802a 0x89e00a893a844b) (w 0x2952117c01505b5 0x541b14235802a 0x8f600a8294846f 0xd92126c0150b19)))) (q (q (q (w 0x540654259802a 0x96e00a84328197 0x172130c0150849 0x54085405d802a) (w 0x5600a80d48217 0x1faa06ac55d002d 0x2cb411242658c1e 0x9a627c8016844b)) (q (w 0x2062135c2b70499 0x181c0ae41bd837a 0x9be4b487e482bb 0xfa139c2071671) (w 0x63c66d427588d2 0x1b7c2778156831f 0x55e19e85130a2a 0x55627d894302a9))) (q (q (w 0x18ca13bc3671681 0x9e630e88cd1aee 0x47c064807d0081 0x5ae0b58aca80fb) (w 0x93213dc1b3048d 0x23c0ab427d8a42 0x1d4424865b07e2 0x3b409d85150a26)) (q (w 0x2712047c111022a 0x66413980a10152 0x23541d1808f0e9a 0x2c6c40f84b31162) (w 0x4ec037846901ee 0x202c427850f1072 0x20b40fc876d01da 0x2324421408f82ba)))))) (q (q (q (q (q (w 0x20b443882648143 0xa06076815782ba 0x1db40fc808f10ae 0x21240168488811f) (w 0x11c407a88c1026a 0xb648c84eb07e2 0x29041e9809d0291 0x25415b8d5d0cea)) (q (w 0x45c3f5824d012b 0x246426a854d021a 0x207c016818d0e9a 0x11a4283819703b6) (w 0x144c28a850f1072 0x213c0ae882d011e 0x3240bc409d9016 0x1040a387eb046e))) (q (q (w 0x1d340a78b69016a 0x1bc289802d031a 0x3d428a809d026e 0x141c0cb81db103e) (w 0x20b4287883908d2 0x202c427815d011e 0x196c16082d28083 0x4dc020807300ee)) (q (w 0x3d448c8a19013a 0x11a40cb81db103e 0x202c28785151072 0xcf4283882d109e) (w 0x313a020c15d011e 0x1de03a865b1556 0x65452089110195 0x45408880770e9a)))) (q (q (q (w 0x16b409d8135021a 0x213c40588710fd6 0x250c54d81910a0e 0x10442b8931103e) (w 0x1de0ae882d011e 0xfc404ec4e514b1 0x202c09c8849026f 0x14240c8833d109e)) (q (w 0x2ec421882d0a1a 0x3c40ae8931103e 0x348c09b414780ee 0x243c09f407180e2) (w 0x51c03780710e9a 0x250c4218a9b00ee 0x1434498881f0176 0x213c40581910a12))) (q (q (w 0x574047833d105a 0x215a03bc04110ae 0x207c07a804102ae 0x215c03b883902aa) (w 0x4de283808f0082 0x11a40c088870aa1 0x20e40aa881f0c9e 0x23c020885700ee)) (q (w 0x6ba020c1370a0e 0x6bc421407786b6 0xd6c07b881f0176 0x213c405885706f6) (w 0x7e40768135022a 0x574416876d0676 0x23e0fc876d0502 0x198209bc1fd1481))))) (q (q (q (q (w 0x11b409b413f80ea 0x215c03b8a84826f 0x4d408a884f1016 0x574416833d0322) (w 0x24c440f80bb1086 0x64443887eb0c1e 0x8fa03bc15d105a 0xcf403a81478cc2)) (q (w 0x53c05a827c80eb 0x80a0abc74d08d2 0x8c417f805b0c26 0x1d43a68bdd02ae) (w 0x43408a813b00de 0x213c405813519be 0x65c0ae882d08d2 0x1fac03b8839011e))) (q (q (w 0xcf41bd8351118e 0x1f40ab417990ae 0x203ec74d17b6 0x15320abc42d0b5a) (w 0x1354234824d012a 0x16c0ab881f1232 0x1d3403e8231032e 0x263c3f58179031a)) (q (w 0x23c03b88390082 0x170c210409590ae 0x135404a82070142 0x16c0ab881f1232) (w 0x1d340cb8469067a 0x263c3f5807d0462 0x1040bc818d10ae 0x16e04780771072)))) (q (q (q (w 0x48c0ab885f103d 0x263c3f5805b021a 0x20b403b8839011e 0x16e42b804102ba) (w 0xfc40f860f1385 0x1040ae8469105a 0x16c03b8839011e 0x16e1df806c807f)) (q (w 0x26443f586131095 0x1b44e084a680db 0x14cc07280f1109e 0x574416885710de) (w 0x1b601f80410322 0x1d340368115028d 0x3c4427880b026e 0x23c19e85ad01ca))) (q (q (w 0x20b442b89910fd6 0xfc07a881f02ba 0x31c4649866080db 0x1874542806d03c2) (w 0x3c4427880b0322 0x207c05d884301ca 0x20b442b803f01ea 0x81c0ed406d82ba)) (q (w 0x20e42348799032e 0x207c070808f00da 0x8ea036c03f01ea 0x4e203bc4a7075e) (w 0x213c405807700e2 0x20b40c880410a66 0xcf405d884302ba 0x3d440f8943029e)))))))) (q (q (q (q (q (q (q (w 0x1c6047806d007e 0x1f14211886f07e1 0xfc203bc84f1016 0x212403b84071806) (w 0x213c405814f00e2 0x644020853301e2 0x207c4a1815d105a 0x1b4047803f01ea)) (q (w 0x1b447282648083 0x2ec42180410366 0xcf401f80f5103e 0x1e6409481548083) (w 0x207c03680411072 0x23c01f80e101ea 0x1061b3896e807f 0x1b6340862112c5))) (q (q (w 0x13a468589770fd9 0x21c040800080e3 0x1f6091800080ef 0x20615e88410d01) (w 0x20ea043cd4f002d 0x20ca047c8211262 0x47c03e4095837a 0x43630188208143)) (q (w 0x57401f81dd15a5 0x18241bb87de823f 0x187408f8823096a 0x574409803f067a) (w 0x209208fc03f1156 0x23406241238176 0x1f7a046c195144e 0x276c4f481fb1206)))) (q (q (q (w 0x47c23e815d007e 0x27a43048208818b 0x47c23e80c513b6 0x2da4062c03f02ba) (w 0x92c2118080823f 0x21141ab849503fe 0x2c343b780e10103 0x12dc05d8b790cee)) (q (w 0x20ec0c88d0b1652 0x31408b82e910a6 0x43401f8603007e 0x1d208fc03f023e) (w 0x38439c813b19be 0x424a804d0026 0x2ec59b820f00ee 0x25dc3ac84d5096e))) (q (q (w 0xba42878aaf0027 0xfc0c887e7018a 0x47c3f087dd186e 0x266c5e3404d807e) (w 0x70a03ac0e101da 0x1d443881810086 0x12d43018b6913d6 0x312a021c03f018a)) (q (w 0xf0409a8821123e 0x10c01f80c5022e 0x8543af4075809a 0x6040c2855516d2) (w 0x10c25c846900ea 0x10e026803f018a 0x65c2ae8b930041 0x13544be402189f6))))) (q (q (q (q (w 0x3b423489eb1582 0x12d419e80210eb2 0x13402187dd007e 0x2292010c03f0c12) (w 0x1d640cb8043969a 0x2c8448c84d51206 0x843478931007e 0xfc48f8966809b)) (q (w 0x240c3f6868f08e2 0x13602680c50042 0x1fdc41a80670059 0x11c423e8605012a) (w 0x246426d803f1262 0x7ec4f480c50042 0x20ea016c03f009a 0x8449880678c1e))) (q (q (w 0x7ec4f4802d009a 0x1f2a016c03f009a 0x2240fe8bdd08aa 0x604302815b08da) (w 0x1340fd863913d2 0x19a016c02d007e 0x1340fd802d13d2 0x8601f80211262)) (q (w 0x1f9c3f080710025 0xba432583c10fba 0x31401086510d1e 0x2da43f04013807e) (w 0x8432880130322 0x202009c03f018a 0x1dbc07084b70176 0x2ca4586867706f6)))) (q (q (q (w 0xcf408b8191164e 0x20843f6883b10a6 0x192c174868f0026 0x31401f80210ca2) (w 0x9ba009c03f0c12 0x15a010c03f0c0a 0x1f8c0d985a3143e 0x2aa43f387dd0176)) (q (w 0xba40c8850f1322 0xb60098021018a 0x844f48a390fc1 0xfc0098209005a) (w 0xb601f8c3d0043 0x840628ac9186d 0x18240168013007e 0x60c0d84013807e))) (q (q (w 0xb657980168043 0xfe1eb805f0795 0xb5a026c9b905a5 0x165202bc86905d6) (w 0x1c62013c593004e 0x214406f84130dee 0x2134306882680bf 0x1f7c30687ec80cf)) (q (w 0x1d628e801680e3 0x20d2040c7031521 0x1f8204ac5b10ee2 0x3165a782e9040a) (w 0x3145a78205021d 0x7b441140df96d2 0x14b40aa8766821f 0x21343ff87f101d2)))))) (q (q (q (q (q (w 0xaf4129411f8026 0x136404080a4828f 0xafc1ff8851051a 0x94462c804c8103) (w 0xaf41428359171e 0x214a026c0e501e2 0x1fca052c8290c1a 0x1fe4439414f96ae)) (q (w 0x13c09d4155868e 0x17f4105404f826a 0x2114306882482af 0x5e604481c882bb) (w 0x6b20d7cb2f0ffd 0x1e40cf41ad88c2 0xce4196814680f3 0xaf456f82e705d2))) (q (q (w 0x9741a98146833f 0x67c1c0837b11ca 0xb9c17481910052 0x26b2014c2bd15be) (w 0x17d42b24147842e 0x5d45c2829d0c8e 0x17341db419f86b2 0x1a9c36b80271752)) (q (w 0x20c2013c69f0d2a 0x44409f416182c2 0x13e09a813b009e 0x1fba09fc11519b5) (w 0x20820d8c7f30032 0x6f6306883b0032 0x2d3c1028b45035d 0x1dbc30687608387)))) (q (q (q (w 0x1d4415d813883b7 0x97411c806f150a 0xc2c51581ab053e 0x4c30b82e71ae6) (w 0x20ba0eec191067a 0x77403886110c1e 0x70c0d780a500ce 0x77600e8820835f)) (q (w 0x1d441a980e50985 0x2a1419e81eb162a 0x7ae0c88a23169e 0x5e408a818f0e8d) (w 0x21344a181510186 0x7741a487ff0ece 0xcf45158b4f1262 0x7ac00981911446))) (q (q (w 0x16b403b80088187 0x182c3b787ed03ee 0x1afc1ff81ab0186 0x288c13f829f03d6) (w 0x6445428b4f1456 0x6bc49881dd067a 0x30e00983490386 0x14e406288cb0409)) (q (w 0x29d4040418f969e 0x2d840ae85a10aae 0x39427281ab0b76 0x16414683ff10a2) (w 0x1afc00981dd029e 0x288c014827f031e 0x24c45428b4f1456 0x206061833d0322))))) (q (q (q (q (w 0x14e45a280950409 0x6be2728d60829f 0x70e286872d0a81 0x21242fd86b10271) (w 0x6bc4e08d23193a 0x39407884e509b2 0x16840a841c38386 0x2d3c01481910386)) (q (w 0xe2c30041518026 0xa3431081510712 0x9fc35f82bf00b2 0x2d3c5158a230052) (w 0x53c19e8191150a 0x20ca014c0c30102 0x114406a408181f2 0x30e27d84b30f32))) (q (q (w 0x3563f682750eb1 0x341425081150771 0x3e61f4851308ee 0x8a2061c1970185) (w 0x1d6c3b289150dee 0x18745a78bad0186 0x233405c841309aa 0x1f720a8c0e1067a)) (q (w 0x2da40a888190c26 0x13c20e1c0130006 0x1aa436c86f901f2 0xc0e1805902aa) (w 0x2e42098183169e 0x3e6009833d119a 0x24a06fc7f701bd 0x1ffc0d5813b00de)))) (q (q (q (w 0xf440c2801b053e 0x54c076899f01d2 0x2d3c5b480df01f2 0x24e115880e8037) (w 0x37e3b7860b0ecd 0x278408f40f98186 0x41407f80770002 0x37e25980f901be)) (q (w 0x3a414f80930ffd 0xc0ee80df133e 0x24e0098b4f093a 0x130c06fc17902b5) (w 0x250c024884101ca 0x2e5408b890506a6 0x20c430787e1057a 0x3a400e80bb0ec6))) (q (q (w 0x6c04987f71076 0xa40098b4f067a 0x16840ab81e48037 0x1d6c3b282790aae) (w 0x2eb424d83910186 0x4c5a7833d0966 0x1cfa024c0e109aa 0x1bdc25e823f02f2)) (q (w 0x1245b6875f04f2 0x2e42098083169e 0x4c001833d119a 0x34d40ce409381da) (w 0x2ea207cc3ed0a26 0x3e434089c1001a 0xb040dc86950b42 0xb5c34f81650bfa))))))) (q (q (q (q (q (q (w 0x2d3c02c815505a6 0x104c0418b6902e6 0x4c19e88cd0172 0x8fc0bc8742801b) (w 0x1fdc13c86f7097a 0x3d407680930ec6 0x2e40418413001a 0x365a7833d119a)) (q (w 0x24e00b84f30aed 0x30c3b7877d0a5a 0x3b407cc7990176 0x4c00181dd01c2) (w 0x42c283814a820b 0xefc00484a1002e 0x23541ef81f5075a 0x3fc23480770002))) (q (q (w 0x1dba08fc4b3085a 0x3e406a811f0122 0xf9c2d0817a8123 0x2440748803070e) (w 0xb5c26a85ff0356 0x1644b5815505a6 0xc0ee8105120a 0x1660098b4f067a)) (q (w 0x348c0f28413054d 0x3bc00582bf10a2 0x250c0bc815b0986 0x1d8c19e80f101ca) (w 0x11f45a787f701d2 0x2ec4188557034e 0x160c41d801d0352 0xa400d800d00b2)))) (q (q (q (w 0x250c06f40918026 0x244482824f06f6 0x6a44188557034e 0x3a400e80bb0ec6) (w 0x3402c87f71076 0x4c5a7801b0b06 0x1f4a006c33d0052 0x6e07080190186)) (q (w 0x11c40986150fb9 0x3d4009801b00b3 0x2fc2bb4091801a 0x77427d882f0f32) (w 0x4c04881db037a 0x3d4070800d0052 0x1343f0409181da 0x58404086150b42))) (q (q (w 0x20d43fb8823021e 0x3401480130122 0x11a446a8086809b 0x65c07f845100ee) (w 0x12cc3b084fb0186 0x60c02b40818032 0x68445d82d70ada 0x21ac01a81551a86)) (q (w 0x20402c4035867a 0x9a202bc0350026 0x350c074408189e6 0x6c402b833d118e) (w 0xd6026800d006a 0x208c48286150fc1 0x1340068029006a 0x15dc3be8080806b))))) (q (q (q (q (w 0x20bc02bc52d0176 0xa408780818032 0x2082043c00d006a 0x4c043801d01ee) (w 0x9d44174087806a 0x8344b540918032 0x76c048801d105e 0x13401a810f010e)) (q (w 0x360098029001a 0x6400980d90245 0x9ea014c00d0966 0x13ac0aa82d70306) (w 0x16419e80f512d6 0xa6014800d0026 0x63c01ac6151045 0x340ba8053018a))) (q (q (w 0x36400940298052 0x8619e8020809b 0x122043c155048d 0x104c04381510106) (w 0x23344bc818301d2 0x14e430e804d067a 0x12625980130006 0x4c5a180bb0ff5)) (q (w 0x82024cb4f0092 0x9e2010cc8b02aa 0x4ac2ff8d05195e 0x17c026c6fb039e) (w 0x3a420980210dee 0xcf446689790306 0x206c5b685390c3a 0x12602480130006)))) (q (q (q (w 0x17c20986f70099 0xcf446689790306 0xa2026c0ed0c3a 0x82024c00d0092) (w 0x53c0264021812a 0x2dcc04a802101ea 0x8600680290092 0x12cc41781330e81)) (q (w 0x25aa014c4690032 0x743e7874f04ae 0x1260098c530052 0x8407a801b03b9) (w 0x8400680490026 0x14c51188368037 0xcf40c88a851456 0x2ec0ae81b307fe))) (q (q (w 0x741f14049814a 0x6c08780130092 0x36200dc021001a 0x4c00181dd0966) (w 0x1d9403c87448093 0x211432782750ce2 0x77402480bb0966 0x4c2024c0130006)) (q (w 0x13621a862b0826 0x8400d80490019 0x4c2d3804c8093 0x1fec02a404d867a) (w 0x13405d833d1062 0x11f4024801b001a 0x74047400d969e 0x84024800d0026)))))) (q (q (q (q (q (w 0x59c2918074801b 0x4e25780890046 0x22c44f083a30001 0x177a00dc4b300ee) (w 0x58c0a440218526 0x13ac26d88748047 0x64408b83188093 0x1bac0978c62809b)) (q (w 0xba41ac819106f2 0x19a2029c61d05ce 0x15633086a70996 0x33b4526843d131d) (w 0x41c061405f8c3a 0x2fbc0358ba680eb 0x1b5432d8479180a 0x1e608b82e705d2))) (q (q (w 0x20ca043c40d02e1 0x1d6006876700ea 0x592047c00d0cf1 0x592048c4ef0666) (w 0x293446680b909de 0x6144f182a50542 0x4ea05fc759133e 0x86c012899f0072)) (q (w 0x51405c4039801a 0x8940ff40c5919a 0x35600689811402 0x1a0206cc00d02fd) (w 0x62c55d40df8996 0x3a612d83de81cb 0x2ec00e80471041 0x3c60ba805281db)))) (q (q (q (w 0x3c442981e30065 0x2ec00e855b01da 0x2ec1e440338322 0xcc038809f01eb) (w 0xce00681c705d2 0x74410881b0099 0x325c06e81e2809b 0x222a026c01d009a)) (q (w 0x1f743f387ed0b36 0x13600e82e9009a 0x362c0ef8a8b18a1 0xdec52980c1062e) (w 0x6441ac817511de 0x740f140c18e4a 0x38417040dd8176 0x14fc2a1842704ce))) (q (q (w 0x214c621832b01ba 0xfac509811b0182 0x68c0c8801d01da 0x3405d804d0066) (w 0x9c439b8d688183 0x1f9c17483d50b8e 0x14445058a1319da 0x1c407a81910a7e)) (q (w 0x156c01980c10fba 0xce05d804d003a 0x26c6cf86af0555 0x14fc2a1851104ce) (w 0x288412f811309c2 0x23bc505823306f6 0x1360c8835902ea 0x14fc2a1850b010d))))) (q (q (q (q (w 0x138440f40879516 0x71c48b409b8176 0x26c060c00d0c3a 0x18c2ec844481bb) (w 0x412d801700b6 0xe9403b84bd1486 0x127412a8a011312 0x2c42838857109e)) (q (w 0x27fa02dc00d038e 0x14242b986db0996 0x213c555805b105a 0x207c2ba8427088e) (w 0x26c05d81910a7e 0x654130405b81ba 0x1d345ed8063801a 0x111c06e885700b6))) (q (q (w 0x16e05d881f0aea 0x64446683411325 0x2ac0ac82e081bb 0x8f412c80011486) (w 0x132448b81cb039a 0x215c427849d1312 0x2ae00688f70a0e 0x3b63f584d11059)) (q (w 0x2aac07685610155 0x64429f842705d2 0x207c2ba81a30136 0x2902055c0bb0066) (w 0x1d3411a819502ee 0x14fc22385070156 0x37442b81910aea 0x2ec40f884f0136)))) (q (q (q (w 0xcc3f582e900b6 0xd0c0f8405b801a 0x1db42c580bb103e 0xcc05d881f00b6) (w 0x341a582de8067 0x181c4d1882080b7 0x30204dc0bb0c06 0x38417140ab89c2)) (q (w 0x2ac4178471090e 0x71c10f86030c0e 0x2ae006809b09c2 0x3062708a3301b9) (w 0x30442980bd1155 0x26e301809b0156 0x181c3f689770fbd 0x2ec1e480330c06))) (q (q (w 0xcc174809b0322 0x1fc04280008067 0x216006834c80ff 0xb8204dc00d05c5) (w 0x3417240ab801a 0x37600682dc8183 0x402076c00d020d 0x3408440f5801a)) (q (w 0x3fe00681ba81ef 0x732080c00d037d 0x344a74105801a 0x4260068220820f) (w 0x252a08dc00d1291 0x34500411f801a 0x4be00686a08247 0x1b1a098c00d14bd))))))))) (q (q (q (q (q (q (q (q (w 0x3423d4133801a 0x1600680048277 0xa420a2c00d044d 0x34495414b801a) (w 0x5460068a48829f 0x220a0aac00d149d 0x3411a4157801a 0x58600682de82b3)) (q (w 0x23da0b1c00d0479 0x3453e4165801a 0x5c6006821082cf 0x2a720bdc00d1159) (w 0x344c0417f801a 0x3f600680fc8317 0x5da0c7c00d0605 0x340814177801a))) (q (q (w 0x67600682448207 0x87a0d0c00d154d 0x340e341a7801a 0x6c600681c48353) (w 0x920a0c00d0281 0x3410d4025801a 0x6e600681c08367 0x1920ddc00d0741)) (q (w 0x340674065801a 0x34e00680d2819f 0x25a00ac00d0029 0xb0c204400d801a) (w 0x5cc1b683790bfe 0x77c5318359119e 0x10ea04bc5a50c3a 0x21744ee83310682)))) (q (q (q (w 0x136c44741bd92f6 0x6a4218809f09d6 0x156c04b898f170a 0x187440a883505d2) (w 0x2ec00e883b093a 0x34c3e441bf8066 0xbb417985ff0586 0x208c14d800681a7)) (q (w 0x205400e883b037e 0x20ca0dfc0bb0066 0x70601981bf0c22 0x20cc0e08cfb1045) (w 0x2ec00e883b037e 0x181c41c41bf8066 0x8b20e0c033037e 0x20ec085835918fe))) (q (q (w 0x6a40d3860300b6 0x10544aa41c3822e 0x20cc4d587630386 0x2ec01988150c0a) (w 0x6fc41c81c11046 0x1f6c00041bf8066 0x48c5d080770383 0x12fc32241c3895e)) (q (w 0x12404f41c58c46 0x2ec02389dd0b62 0x1261ac803305d2 0x40c07e8be101d1) (w 0x3a454480c081d3 0x12bc009874d031a 0xd6430381a908d2 0x6fc24e81a90092))))) (q (q (q (q (w 0x2ec024881f116a 0x4e0d48607093a 0x7740e1826303b5 0x29a40d4849d0176) (w 0x4e0df86070026 0x702074c1030001 0x48c2578ba100fe 0x6140c687670e8e)) (q (w 0xde4308809700be 0x156c02389dd0b62 0x18741ac82e90176 0x202fc1bf0026) (w 0x68c5d0812302a2 0x2ec40f88b50c0e 0x6fc303801300be 0x13d4117803c8027))) (q (q (w 0x2e841208b5f0002 0x48c2938469095e 0xc40ed803d832e 0x6fc05d849d03ba) (w 0x181c0098a690026 0x16940b980d28027 0x18741bc85b103be 0xd644ee898f0862)) (q (w 0xf14011800080bf 0xc9a011c59f162e 0xbcc2ff812b180e 0x8c0eb8097919e) (w 0x1f5402f87f113b2 0x4140d48993030a 0xc019855b0092 0xba42d885cb063e)))) (q (q (q (w 0x10c4283861d06f2 0x1f3c1ac89dd131e 0x4c0df80bb003a 0x684085800c8047) (w 0x4d409c80e100de 0x12608b81a903ae 0x1d345ed81fd0019 0x277c0eb8049031a)) (q (w 0x2ec40f88b506b2 0x4c01183f7105a 0xfbc409400d837e 0x42024c3590d06) (w 0x276463f8b170aba 0x22d408b83ef1096 0x340248359105a 0x6fc00980230176))) (q (q (w 0x65c2ae802c8023 0x1d82069c4b90ca2 0x277c06989851362 0x1d9a069c35903be) (w 0x209c4d5898f058e 0x4430289d901a6 0x4c01180bb0092 0x58a006c00d037e)) (q (w 0x26ac0db8061191e 0x20b442b81290c9e 0x11a41fb80b1103e 0x189a008c1a90176) (w 0x193c1a880a300d2 0x36c4d5806105e6 0x207c4168857022e 0x2892008c0110176)))))) (q (q (q (q (q (w 0x1dbc0cb862d15e6 0x43430189d91356 0x4432884b91156 0x8c00680bb08d2) (w 0x21d2006c1bf0026 0x5aa008c9dd0b62 0x4e27584db111e 0x13b4011c03d0eb1)) (q (w 0xcc3f081a9013e 0x12600680bb0fba 0x1242ad803d017d 0x12600680330fc2) (w 0xb60cb862d0059 0x2d34021846909fa 0x17843f081970ca2 0x1f7402483e50fd6))) (q (q (w 0xce019800d0176 0x1fb400e86030fd5 0x3605d800d0066 0xc8434380d1171d) (w 0x1a041f882c30662 0x10e226882c8067 0x20ba024c1dd103d 0x20ea04fc82d003a)) (q (w 0xb2058c01d0006 0x6a40ec402d8a9e 0x19407081bb0656 0x19600680250366) (w 0x6bc043c08711f5 0x20542a385c70d52 0x33b430e87ef0ab6 0x184c05d8819149a)))) (q (q (q (w 0x2fe032800d004a 0x3461c3838b0b31 0x2c9430e84e1010d 0x11d427580ea810f) (w 0x156c6cf866101f6 0x874015810081a7 0x1854006402b8432 0x2134217885681b7)) (q (w 0x124032800d0c26 0x206c05f40eb8176 0x2fac06940bf8176 0x1a9c34686c90202) (w 0x284c2e38a4d0d46 0x20b404f85a519da 0x2ec40980250ab6 0x184c41387f31a86))) (q (q (w 0x19400682e701b6 0x802069c00d0c12 0x27640bf8acd04ee 0xbe417b89510aba) (w 0x36e0cb800d0176 0x17b42e280a10499 0x27745d585070b96 0xaa41b7873f10ba)) (q (w 0x11a40068065053e 0xaa050c0bb0ba2 0xbfa015c0650ab6 0x36c0b3816500fa) (w 0xdfc1a8802b03ae 0xcac2e8868d0142 0x29342e380c50d46 0x1242d28ced017e))))) (q (q (q (q (w 0x156c40d8819103e 0x3430980250176 0x21c09e402b80ca 0x942ad80070b8e) (w 0x34c0158065001a 0x21e069802b0eba 0x172050c19700b9 0x59c4ec817f040e)) (q (w 0x65c00682f705f2 0x1d3415b8a4080bb 0x8dc0678bc901fa 0x196032800d06a2) (w 0x32405089d9040d 0x1740328151029e 0xc45a800d08d2 0xae01580d3010e))) (q (q (w 0x34015860f01d5 0x36006860901a6 0xae0ab84ad01a9 0x176006800501e1) (w 0x27c43558d2d0b09 0x144351865f0226 0x28840ba825f065e 0x1461ac88ef06f6)) (q (w 0x1d62032c6eb03a9 0x174174802b003e 0x187403289dc80bb 0x207c02387dc80cb) (w 0x20a4029405d80ba 0x34002805d0fbe 0xd0c015876280a7 0x1761ac881506f6)))) (q (q (q (w 0x208c02e802b08b1 0x14e02987e1102a 0x202ec14b03a1 0x26a043c0f501ee) (w 0x2ee07b80a18362 0x10205fc61500a5 0x5143a08077032a 0x2a2c3b0802f0b5a)) (q (w 0x2ec093861d003e 0x204c3f980050366 0xb9c6a18639017e 0xd40068053004a) (w 0x137c333403580a6 0xcc437582428083 0x318c1d4861d0aea 0x1f8c0208a0b02ea))) (q (q (w 0x6441748005009a 0x78463c4053801a 0x14c30e84e111fe 0x1343f181910082) (w 0x340ba82e9000a 0x97c19880648083 0x14e0c88c6306f6 0x2aa40f0886318f1)) (q (w 0x1042d080530c3a 0x1343f1819102ea 0x10600682e9000a 0x223c0d583931525) (w 0x2d240eb84730012 0x262ab8bf11012 0x2437387bb15d9 0x5d4503819f0b9a))))))) (q (q (q (q (q (q (w 0xa7c1ac812506f6 0x1dc0de88ef1442 0x23bc3b18a210246 0xd64418817500a2) (w 0x17242f94009801a 0x11b45c886530ac6 0x56c09181fd00fe 0x18e4004818108b2)) (q (w 0xd402087e105d2 0x4944c94009801a 0x17402d405386b2 0x4ac1d3405b801a) (w 0x218c218832701e6 0x18744c781e113ba 0x20c4174800900a6 0x5d402087e106b2))) (q (q (w 0x2282004c00d006a 0xd402080090c22 0x90c1bf4009801a 0x233419885750896) (w 0x14441ac81911172 0x48c09b874d11fe 0xba43f5884f09c2 0x26cc2d540419072)) (q (w 0x112c55286f30c86 0x23341a083310aea 0x23fc1ac88b90c3a 0xcbc556868080a7) (w 0xaaa02ec33f0322 0x288432f805d0d56 0x329c197833f06fe 0x1043b68af10a22)))) (q (q (q (w 0xd6400281911172 0x243f5884f1072 0x185400682e9006a 0x1fcc002804c8013) (w 0x3400480351046 0x2a2c0178a508083 0x282c30e8863145e 0x208c02087df004a)) (q (w 0x243f988251052 0x372004c00d006a 0x5ec00080f70362 0x10607e80e8806b) (w 0x1361cb88fd0e95 0x1760b48a6f0d01 0x62a032c6070011 0x12dc07680ab064a))) (q (q (w 0x2e4408e40bf834e 0x6540fe846d1962 0x1dc0298741018b 0xcc41a0816500ba) (w 0x217446685110656 0x2fc40984e11172 0x1fcc0d3860506b2 0x185c02188251052)) (q (w 0x194569800d0012 0x1944cb40438012 0x181c41140438086 0x12004c0430012) (w 0x144114043801a 0x26006800900ca 0x14e0d981ef17a5 0x1760d981f51761))))) (q (q (q (q (w 0x150401784d914a1 0x2dcc04a8a8b0f3e 0x2428781910a7a 0x114c057402f8c3a) (w 0x47c10981ff083a 0x3407681450316 0x742032c1a7096e 0x263405b4077823e)) (q (w 0x45c1ac8c21141a 0x240178831012b 0x20c41940af801a 0x13bc26e86810c26) (w 0x1d8c1a188cd0306 0x2ec66c8053028a 0x78441a87f70366 0x9452688310c3a))) (q (q (w 0x2de0068009005e 0x1bb430084770fe9 0x2fe330812f036a 0x44423c80cd0269) (w 0x1fdc2ab8083017e 0x1a8c3538c93027a 0x20c430e81e119da 0x1f840128a4d106a)) (q (w 0x3360068009005e 0x11e45f7806b0771 0xff2067cc930222 0x1a6c330808f811e) (w 0x1b5c066873d019e 0x33b464986a70d46 0x9452680b7027a 0x20c40f080af0fc2)))) (q (q (q (w 0x187423e88350fee 0x2de0068009005e 0xd6400481170445 0xbc30288330c3a) (w 0x33430487e0819b 0x2de01780b71072 0x45c1f58d5500f1 0x2dc0b7881480f3)) (q (w 0xbc05787e10012 0x2bc3f0867d001a 0xbe00c8009805e 0x456283bb115d) (w 0x65c0918b1d0482 0x345d08469095e 0x1d940c28050815f 0x1fec02f8a05015e))) (q (q (w 0x209401788170012 0x25c1bf402f801a 0x2429c8a21050e 0x2e144c7843106b2) (w 0x29cc4b240518c3a 0xbc29c80510026 0xd641bc883f0ff6 0x245c2898f0862)) (q (w 0x1d92009c00d0c3a 0x4c40b80b3173e 0x34004882506b2 0x4c30388428027) (w 0x2092009c00d104a 0x4c00687e30c2a 0x164416189648027 0xbcc5c78515050e)))))) (q (q (q (q (q (w 0x263c5b78b8506f2 0x4c30e8359022e 0x17e07680c2805f 0xd0c46680910171) (w 0xbc3f18025149a 0x1f40294091801a 0x1f605d81450b5a 0x2461a181830121)) (q (w 0x205c048805f0ec9 0x3400980090006 0x2460c789e88027 0x210c004802f0fc6) (w 0x3ba009c00d0026 0x155c07981f303ce 0x6f41938473038a 0x2e7c02888630066))) (q (q (w 0x217421880090a72 0xb9c17489dd0b62 0x4c503861d06f2 0x64023402f86b2) (w 0x11e004802f0067 0xfa452b833112c9 0x218c02883790022 0x2429c89dd0b62)) (q (w 0xb9c17483590026 0x168401980118c3a 0xce0098009008e 0x11e004801900b1) (w 0x8a028c527015d 0x2402380310c2a 0x136c07d40238066 0xce431800b02fa)))) (q (q (q (w 0x17c3b089851739 0xd64004802f1026 0x5c44c28bca805f 0x204c259801b137e) (w 0x16842d388270022 0x8c0098009005e 0x5cc00580268023 0x18740f08a4d0aae)) (q (w 0xbe3098826804f 0x1f7c0128829004e 0x5c402e8000804f 0x12cc05d835109aa) (w 0xba023c37b119a 0x17c4098a130066 0x33b435380090fe6 0x20a430e81e1004e))) (q (q (w 0x1f7c0128013149a 0x2352019c0230022 0x5c46a7801700fe 0x135425981991a5e) (w 0x255c46688130e82 0xcc3b089850062 0x8c0088013004e 0xba013c00908d2)) (q (w 0x1f7c00980270b42 0x22d2008c0230022 0x2400c881f00a2 0xb2011c6070022) (w 0x20b432884b908d2 0x9e00480230022 0x1f7c01389bb0ec1 0x24008882d0122))))) (q (q (q (q (w 0x4c04a80118046 0x9e02f80088047 0x22c027813f1439 0x6144cf835518e2) (w 0x7841748759173e 0x1f9c00980110c3a 0x9c0e9402d8046 0x4424e8023005a)) (q (w 0x2f2c0b8402f8366 0x12cc02f801b13c6 0x14e401183e51852 0x34008849d0012) (w 0xbe0d9802f0037 0x1ab450e804f0555 0xd5406b869f0d4e 0x4c008837b0702))) (q (q (w 0x2fec09786008067 0x13e61286a308ee 0x9c01640598d02 0x1da43ad8058805b) (w 0xcc61d80d080b3 0x2c02c83431462 0x155c02581730106 0x293430e81e10046)) (q (w 0x2019c0130022 0xd4402e84b302e2 0x1ffc466897b09aa 0x2ec01989e5108e) (w 0xb4012861300fa 0x2794023402d8012 0x6c012861300fa 0x4c004802d0b42)))) (q (q (q (w 0x5cc027817c8037 0x1fc42ab85a10096 0xf940128613149a 0x78400d881b0fde) (w 0x127429c861d0046 0x4c00880090006 0x7e455d401b805e 0x17c016c3590eda)) (q (w 0x3184425402f8012 0x441ac85588067 0xce1ac81170066 0x6c0d987eb0022) (w 0xbe00d802e808f 0xd0c05580ed0ed9 0x5340aa404f8656 0xd40438001023e))) (q (q (w 0x31bc02e40018176 0x13c03e80c90002 0xbc3f580250176 0xca000c01b008e) (w 0x2aa017c0110036 0x322019c05d0082 0x10408480530142 0x582019c05d0066)) (q (w 0xcc11b81b9010a 0x207c45a802f0fd6 0x600d80470002 0x20c6128bfb017d) (w 0x4c2d385570096 0x1a9c35180110c3a 0x3c09888668037 0x2e7c4fa8a311a52)))))))) (q (q (q (q (q (q (w 0x3e6768c930686 0x12c041805f00b1 0x187400980090aae 0x23c32d402f8022) (w 0x1a8c39e86d9019e 0x1d6c019cc930d52 0x3c017805f0ed2 0xc0128ced149a)) (q (w 0x169c30e81e10012 0xbe01180110026 0x1d62007c185001d 0x8c007802f004e) (w 0x44009861d03c2 0x293400d8032804f 0xf940128c9319da 0x3c013881b0fde))) (q (q (w 0x14e430e81e10046 0x169c0048003093a 0xe00880130002 0x3f40a1889f0291) (w 0x16a007c0691482 0xac406582b70212 0x141c2e589d5001e 0x263c1d68b850e9a)) (q (w 0x207c4af8469120e 0x68c30e802d00be 0x1fac08b80010012 0x26a007c0110006) (w 0x9ca00dc00d00ee 0x255c3a68bcb13d6 0x12cc02f876d0686 0xc004800108d2)))) (q (q (q (w 0x3241358a408047 0xd72013c19d0282 0x322016c10906ce 0x8dc1268297006e) (w 0x9c03480a90eea 0x1d3442e8507005a 0x11a445a81971792 0x284c33040278012)) (q (w 0x367a017c1150222 0xbc09c813500e6 0x4430e81e118e2 0x8c40f80270026) (w 0x213c405800f004a 0x2b02000c0010006 0x172c5c289e31796 0x3644f589090c3a))) (q (q (w 0x425a865108d2 0x271a001c00d0012 0xfc20c828b0042 0x12e4234824907e6) (w 0x1814008849d0c72 0xc00480010ca2 0x2440044003801a 0x3fa000c0030002)) (q (w 0x37a001c65f0d12 0x11e43a2806b1556 0x25d409989430392 0x19dc6aa876500de) (w 0x2c345948a290272 0x7423e8191003e 0x57441f8117108a 0x20c2004c001001a))))) (q (q (q (q (w 0x211400e800900ae 0x210c3f18001001a 0x2f0a004c00d05d2 0x2b2007c001194a) (w 0x85c0b140118002 0x132c3a04013816a 0x29400881790d3e 0x4015882f1286)) (q (w 0x155c0c88a75063a 0x138409040118b42 0x122010c1910b42 0x76c33b80210022) (w 0x1c41748191003e 0x460008009014a 0x76a010c0010101 0x12404f803100a2))) (q (q (w 0x4008810f0042 0x440008a6a8023 0x4e0098a408023 0x13640d781890d01) (w 0x14fc5878c828043 0xc7453a8aab0042 0x64c2d085570cee 0x19ac0d78a368043)) (q (w 0x1e44010807b0cde 0x355409982c508f2 0x29d4594831d0272 0x45c00385570322) (w 0xe62010c5a112fe 0x35544ff80030d9a 0x19dc4d2831d0272 0x5e43a1815b0996)))) (q (q (q (w 0x3e441d88351286 0x8400380ed022e 0x42d082e902a6 0x8600f80208007) (w 0x8e00080570edd 0xdf433b80d7099d 0x6144cf8b1b1462 0x9e2d085570686)) (q (w 0x8401380230ec5 0xba408b897f0006 0x1c940f4800e8007 0x2c341f886db0d3a) (w 0xba40bc87391556 0x155c53a81910fce 0x1d640c8831d0016 0x250c2d082e9003e))) (q (q (w 0x1fb4174801f0eb2 0x1f82005c0010006 0xc3f6800b00ae 0x242d080070092) (w 0x3112001c0010022 0x11c4508400b8a1a 0xd045558680801f 0x2382010c3570322)) (q (w 0x27406f40238a1a 0x15cc01183570042 0x51c0b14023822e 0x2f6c0ca81ad016a) (w 0x19dc4a180230e9a 0x9d441c8191161a 0x215c427800905d2 0x400880030fd6)))))) (w 0xd0c65e806c8047 0xd0c013ca5909d2 0x2c3455d835709d2 0xb8016))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,1116992771267026984),(2,125350835830825),(3,66527433515093),(4,136351656476712),(5,262473817284506087420084879389),(6,229),(7,463918596079673351),(8,1116992770058928168),(9,5172628530060597061928030244372520),(10,1148538312040022161),(11,14631420108),(12,15101255893),(13,101165002948649),(14,17114497145),(15,6510100509),(16,17614238560734473088111479228021006353),(17,9150544427346662580264),(18,1499169),(19,17614319707708280370668422349107609629),(20,1013427022603141136),(22,8191291221365665013905),(28,6752256018678477463572),(29,144295842390978568464424461939687890878493),(30,15101255837),(33,6510264361),(34,139649050722388),(36,136353669955668),(38,3837377677625946963973),(42,2150098843603384400155480936202244),(43,17114603733),(47,15101239453),(48,9150598488138068492316),(49,1148532264726044808),(50,136903493132328),(51,126452293746774),(56,100064014549046),(58,1035945019129462812),(60,1787976884513218592),(63,9799082121),(67,14295408774),(68,9731907624),(70,7674638254519052542094),(73,9408852909568116244684),(77,12349374612),(79,1117010369560166486),(81,140202833731774),(88,7821987007332795211861),(94,32040113279997874037776425),(96,12617810068),(98,569521334739154273306640711720),(99,982955222011022847953982242820),(114,6510067741),(118,14295474325),(131,136901815623844),(132,12685000861),(133,12483698728),(134,136903425769556),(135,123153758814294),(140,4464548962836026941480),(141,136901815623813),(150,140199947190326),(153,25389877308237277976117252),(157,25389877308238377689071620),(172,140199612096657),(175,1153061707440627872),(178,103366442328211),(182,8228184702363708260488),(184,120960776315027),(187,9408839364680615092369),(188,119857304707112),(199,16711622839),(208,102815344337044),(209,136351858475049),(210,53198787207637242189512723),(211,16711622696),(214,14631444625),(217,12416639016),(232,1026915284114505769),(237,85770363387932),(250,100616522227752),(252,136349911810081),(256,12483674284),(285,140204376522854),(292,633902075390189448031935037644),(310,9445746394416463192209),(324,14610298722576975192108),(372,1491011),(398,468430992873742368),(411,6174498845),(517,57181383303245),(527,631424381849088776791628423288),(552,1013430876934627488),(556,15033663521),(558,1153045214564884685),(561,9150598488138068394000),(613,368657),(616,436896996302069777),(689,779210707002597512),(697,32040113279987428408877073),(726,117110270566547),(739,3020234784),(806,6510215197),(827,3959873568),(844,136351723798648),(849,1783483730447679532),(850,122602056753184),(863,38085074311363111413989420),(882,139652406165606),(895,126456119148646),(932,468400752277233669),(956,53332018872340),(968,7181320242),(973,252559716987521837668862312452),(1069,136904499511396),(1085,1144000075715485717),(1109,16711139414),(1135,743151116342337574),(1151,6510329948),(1155,2751643665),(1168,53329065590801),(1171,1143994579432841342),(1185,140202431127709),(1195,2751701009),(1196,47834259308599),(1210,47832446869511),(1231,393245),(1234,3210111805282712813596),(1237,5839167517),(1268,16711950520),(1273,252566065176379990021716885508),(1293,30239321391111),(1299,7674638256169058181253),(1300,30239724142614),(1324,55531511849020),(1331,468400752277372945),(1343,53329065574417),(1357,136354073288824),(1360,14942159967518256578564),(1373,4161011741),(1414,53332421566496),(1421,1946337300),(1428,6509740052),(1470,53330475032593),(1517,1116968032187777040),(1518,936844940499099784),(1564,16711139382),(1568,262470492037476332790507159556),(1570,6510329885),(1606,1144000075715502165),(1609,47831507533831),(1628,9371981942711529709673),(1663,122406949266710146943524885),(1671,14905446623357140467741),(1692,3911007011441152860182),(1700,53330340814865),(1703,8302021240249244057760),(1706,2147663877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753081 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x7e400580571071 0x2417480230eda 0xc3f58857109e 0x3102011c0010022) (w 0x15cc010800f14b2 0x39c0798677161a 0x23fc28681910ef2 0x4a007c47109c2)) (q (w 0x65400a8177035a 0x141c007874d17b6 0x13843bc88ff01c2 0x11c442b884f05d2) (w 0x8c02489ab0eda 0xc00487eb0022 0x107c42b40098002 0x14b40cb8001001a))) (q (q (w 0x26ac3b680091072 0xc42b80230092 0xe2001c0010022 0x3b4043876f03ea) (w 0x6cc022809b01c2 0xc307800108fa 0x1c30a882e8013 0x24024801d1972)) (q (w 0x3400080030b06 0x2434c80028013 0x20bc37280038002 0x46405840098002) (w 0x4ca008c00108fa 0x1bc4ba810b034a 0x64459481391aaa 0x3b402f81a11076)))) (q (q (q (w 0x45c00880450ede 0x132c35140138002 0x38c4ba8054802b 0x19dc09c8a291aaa) (w 0x214c00981851636 0x440248001022e 0x417487ed0012 0xc033860b0013)) (q (w 0x543a340118002 0x35540bc8975018e 0x64409c86771452 0x211c3b380751286) (w 0xba4305801d022e 0x17fc4f989588027 0x38c4ba879b05e2 0x2c6c09c8a291aaa))) (q (q (w 0xba408b8013030a 0x240088003025a 0x215c001823a8013 0x1bfa004c0010012) (w 0x2400186130002 0x1dbc22c800a8007 0xba44f480651076 0x20bc42287ed10a6)) (q (w 0xc0d388210c0e 0xc301800d0002 0x1d3c04480c48013 0x20bc4d5800f0ede) (w 0x2423e82e90c0e 0x1814426884510a6 0x400687ed0006 0x20ea004c0030c06))))) (q (q (q (q (w 0x69c301800113d2 0xa004c0030012 0x6a001c0090c12 0x5642368195144e) (w 0x2e1ab80e48013 0x1afc060828311bd 0x2df46a483130656 0x3e00080030552)) (q (w 0x46236807f00c5 0x28a403c85c70d45 0x1408b81910cee 0x214c009c00d0006) (w 0xaa453340158002 0x11b4046401b8006 0x4243a780a70562 0x16b407680c1001e))) (q (q (w 0x7c0c885c70ede 0x211440788530b4e 0x3400180010fda 0x3c3048856801f) (w 0x402280150fda 0x203c4298d38801f 0x17c3b780010006 0x6441787ed022e)) (q (w 0x4007883b0002 0x2f7404c82008043 0x153403f801702da 0x353c26a817108a2) (w 0x1afc0cc8311066e 0x267c13f874f053e 0x17c3b78abb12ae 0x12cc42980250b8e)))) (q (q (q (w 0xc00082e708d2 0x4007883b0042 0x11e43c88012801f 0x324c6aa8133058a) (w 0x1408b81911652 0xba4009c00d0006 0x1d2409d401782a6 0xc53f89210552)) (q (w 0x8400487388043 0x169c0d181911926 0x54c07680170fc6 0xc002861705d2) (w 0x7c0094017801a 0x142401d401385d2 0x1934622840b084e 0x1f8c3ac85a7030e))) (q (q (w 0x1400b80130fce 0x34001800f05d2 0x5e48380028027 0x68c00b80090e85) (w 0x183441181170c2e 0x2607680030fc2 0x11646878cff1635 0x243b18003022e)) (q (w 0x4c3f088351046 0x26007860d05d2 0x18a009c0430005 0x134409c874d00de) (w 0x250c54d8003022e 0x9a00bc6030322 0x2c1a1853f0a1a 0x2c3400b876d09d2)))))) (q (q (q (q (q (w 0x210c42782e90322 0x3400780130c06 0x2400786030fd6 0x2c30188388017) (w 0x3a004c00f0012 0xa2004c0090c1e 0x1d841a183810552 0x2e00180010032)) (q (w 0x269433b80790511 0x4e00187590ed2 0x28c296845d0125 0x4c1a1837b06a2) (w 0x57c0c0800b0b8e 0x3c001805f0c9e 0x26007860f0012 0x4004810d0091))) (q (q (w 0x4002810e8013 0x22002c003001a 0x1c002400b88fa 0x2442b88450b4e) (w 0x3e00680030002 0x286c0c28aa11a1d 0x21ec0ed804d1636 0x169c003880f10a6)) (q (w 0x40048003108a 0xf40074013801a 0x1c038809f0026 0x442b88450b4e) (w 0x2c00680030012 0x169c003809f0c2a 0x24001884510ae 0x1e00680010016)))) (q (q (q (w 0x202c42780bd0009 0x1c00e87eb1072 0x1600580030012 0x2df4198831d0d7d) (w 0x400185c71a92 0x1c3078004801f 0x4e3068006800b 0x66c29681770021)) (q (w 0x26ac030890708c6 0x743f5809f022e 0x400480030016 0x1c00280130c1e) (w 0x12003c607000b 0x168c00740118c06 0x158a007c003004a 0x46c0b281d1124e))) (q (q (w 0x63c0ca802d020e 0x34001800108da 0x464680088027 0x5c3528012802f) (w 0x1fb4012800f0e9e 0x2134417883b002a 0x1c3028853108a 0x340008009000a)) (q (w 0x12003c0050c06 0x12007c0011156 0x4e000800d10b6 0x6c3b7826d0e9d) (w 0x12e430182491356 0x168c0ef800f0c0a 0x1c00286510026 0x3400580090002))))) (q (w 0x4442640038006 0x400286050006 0x461c80048007 0x6) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h32 h44 h58 h59 h62 h64 h76 h79 h100 h116 h120 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R u1 Z3 1),(R u1 Z3 1)⟩,Z984,(R u101 Z1898 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u100 Z177 100),(R u21 Z1133 21),Z2126,Z3428⟩,⟨Z495,Z1422,(R Z2378 u126 126),Z3754⟩,⟨Z777,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z2592 u113 113) u122 122),Z3991⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,Z1957,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z298 u69 69),(R u32 Z1187 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3519⟩,⟨(R u79 Z551 79),(R Z1470 u157 157),(R u79 Z2412 79),Z3821⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1752 100),Z2649,Z4012⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1050 21),(R u101 Z1997 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z402,(R u57 Z1245 57),(R u37 Z2281 37),Z3611⟩,⟨(R (R Z644 u5 5) u15 15),(R u62 (R u32 Z1515 32) 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩,⟨Z920,(R u100 Z1799 100),(R Z2776 u56 56),Z4034⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1080 21),(R u100 Z2050 100),Z3325⟩,⟨Z459,(R (R Z1337 u89 89) u122 122),(R u62 Z2341 62),Z3666⟩,⟨Z715,(R Z1579 u15 15),Z2545,Z3951⟩,⟨Z946,(R (R u100 Z1870 100) u116 116),(R u120 Z2887 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4094,(R u1 Z9 1),(R u1 Z9 1)⟩,Z989,(R u37 Z1906 37),(R u123 (R u121 Z3029 121) 123)⟩,⟨(R u100 Z186 100),(R u21 Z1143 21),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3488⟩,⟨Z505,(R (R Z1441 u76 76) u96 96),Z2383,Z3769⟩,⟨(R u32 Z791 32),(R u37 (R u1 Z1677 1) 37),Z2604,Z3997⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4127,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R u37 Z1961 37),(R u62 Z3166 62)⟩,⟨(R u79 Z335 79),(R u32 Z1199 32),(R Z2218 u105 105),Z3525⟩,⟨(R Z562 u76 76),(R (R Z1496 u89 89) u125 125),Z2416,Z3854⟩,⟨(R u85 (R u65 Z868 65) 85),Z1758,(R (R Z2670 u36 36) u56 56),Z4018⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1060 85),Z2020,(R Z3261 u125 125)⟩,⟨Z406,Z1256,(R u37 Z2290 37),Z3635⟩,⟨Z651,(R u62 Z1519 62),Z2477,Z3912⟩,⟨Z926,Z1811,(R Z2804 u126 126),Z4040⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1103 85),(R u120 (R u100 Z2054 100) 120),Z3351⟩,⟨Z469,Z1353,(R u62 Z2345 62),Z3690⟩,⟨Z721,(R u79 Z1598 79),Z2553,Z3955⟩,⟨Z957,(R u37 Z1879 37),(R u120 (R Z2906 u116 116) 120),Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4102,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z995,(R u37 Z1911 37),(R u123 (R u121 Z3039 121) 123)⟩,⟨(R Z270 u5 5),(R u85 Z1157 85),Z2161,Z3495⟩,⟨(R u12 Z516 12),Z1447,Z2390,Z3800⟩,⟨(R u32 (R u12 Z796 12) 32),Z1712,Z2613,Z4001⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4133,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1037 u116 116),(R u37 Z1972 37),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z353,(R u120 Z1218 120),Z2255,Z3553⟩,⟨(R u12 Z576 12),(R u62 (R u32 Z1504 32) 62),(R u79 Z2424 79),Z3898⟩,⟨Z897,Z1783,(R u37 (R u21 Z2716 21) 37),Z4024⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4157,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1066 85),(R u100 Z2042 100),(R u120 Z3307 120)⟩,⟨(R u1 Z417 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3642⟩,⟨(R Z669 u69 69),Z1553,Z2485,Z3941⟩,⟨Z932,(R u100 Z1851 100),(R Z2829 u56 56),Z4044⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1107 85),(R u57 Z2067 57),Z3375⟩,⟨(R u12 Z473 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2351,Z3697⟩,⟨(R u79 Z764 79),(R u32 Z1609 32),(R (R Z2563 u58 58) u178 178),Z3981⟩,⟨Z968,(R u37 (R Z1888 u5 5) 37),(R u120 (R Z2910 u116 116) 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4117,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1937 101),(R u123 Z3085 123)⟩,⟨Z289,(R u85 Z1168 85),(R (R Z2168 u105 105) u122 122),Z3503⟩,⟨Z528,(R u21 Z1458 21),(R Z2406 u15 15),Z3816⟩,⟨(R u79 Z812 79),(R Z1734 u36 36),(R (R Z2618 u59 59) u179 179),Z4006⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4138,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1041 u116 116),(R u101 Z1987 101),Z3211⟩,⟨Z382,(R u120 Z1227 120),(R u100 Z2266 100),Z3560⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u32 Z1511 32),Z2435,Z3902⟩,⟨Z903,(R Z1788 u36 36),(R u101 (R u85 Z2742 85) 101),Z4028⟩⟩,⟨⟨(R u1 Z104 1),(R u85 (R Z1075 u69 69) 85),Z2046,Z3319⟩,⟨(R u65 Z434 65),Z1328,(R u62 Z2332 62),Z3651⟩,⟨Z698,(R u32 Z1560 32),Z2511,Z3945⟩,⟨Z941,(R u100 Z1866 100),(R u120 Z2840 120),Z4051⟩⟩,⟨⟨(R u12 Z158 12),Z1128,(R u57 Z2080 57),Z3418⟩,⟨Z479,(R u123 Z1377 123),Z2366,Z3749⟩,⟨(R u79 Z773 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3985⟩,⟨Z972,(R u101 Z1892 101),(R u57 Z2925 57),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R u1 Z5 1),(R u1 Z5 1)⟩,Z985,(R u101 Z1901 101),(R u123 (R u121 Z3026 121) 123)⟩,⟨Z179,(R u21 Z1140 21),Z2135,Z3441⟩,⟨Z502,Z1424,(R Z2379 u126 126),Z3755⟩,⟨(R u12 Z788 12),Z1659,Z2594,Z3992⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4124,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1020,Z1958,(R u57 Z3117 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u32 Z1190 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3521⟩,⟨(R u79 Z555 79),(R u85 Z1475 85),Z2413,Z3823⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1753 100),Z2651,Z4015⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4145,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1052 21),(R u101 Z1998 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z403,(R u57 Z1248 57),(R u37 Z2284 37),Z3613⟩,⟨(R u79 Z645 79),(R u62 (R u32 Z1516 32) 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3909⟩,⟨Z922,(R u100 Z1800 100),(R u120 Z2791 120),Z4036⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1081 21),(R u120 Z2051 120),Z3326⟩,⟨(R u12 Z460 12),(R (R Z1338 u89 89) u122 122),Z2342,Z3668⟩,⟨Z718,(R u79 Z1591 79),Z2547,Z3952⟩,⟨Z953,(R u37 Z1873 37),(R u120 Z2900 120),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4097,(R u1 Z10 1),(R u1 Z10 1)⟩,Z990,(R u37 Z1907 37),(R u123 (R u121 Z3036 121) 123)⟩,⟨(R Z188 u76 76),(R u21 Z1144 21),(R (R Z2142 u58 58) u170 170),Z3489⟩,⟨(R Z506 u76 76),(R (R Z1443 u76 76) u96 96),Z2385,Z3774⟩,⟨(R u32 Z793 32),(R u37 (R u1 Z1678 1) 37),Z2606,Z3998⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1029,(R u37 Z1969 37),(R u62 Z3167 62)⟩,⟨(R u79 Z343 79),(R Z1205 u56 56),Z2250,Z3545⟩,⟨(R u12 Z566 12),Z1500,(R u79 Z2417 79),Z3866⟩,⟨Z883,Z1763,(R (R Z2672 u36 36) u56 56),Z4020⟩⟩,⟨⟨⟨Z87,Z4151,Z87,Z87⟩,(R u85 Z1061 85),Z2026,(R u120 Z3295 120)⟩,⟨(R u1 Z408 1),Z1288,(R Z2299 u173 173),Z3637⟩,⟨Z654,Z1532,Z2482,Z3913⟩,⟨Z927,Z1817,Z2806,Z4041⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1104 85),(R u100 Z2055 100),Z3353⟩,⟨(R u12 Z470 12),Z1358,(R u62 Z2346 62),Z3691⟩,⟨Z723,(R u79 Z1599 79),Z2557,Z3956⟩,⟨Z959,(R u37 Z1880 37),(R u120 (R Z2907 u116 116) 120),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4114,(R u65 Z19 65),(R u65 Z19 65)⟩,Z999,(R u37 Z1913 37),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z284,(R u85 Z1159 85),(R (R Z2164 u105 105) u122 122),Z3496⟩,⟨(R u12 Z520 12),(R u21 Z1449 21),Z2394,Z3810⟩,⟨(R u32 Z797 32),Z1729,(R (R Z2615 u59 59) u179 179),Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1038 u116 116),(R u37 Z1974 37),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z365,Z1220,(R u100 Z2260 100),Z3555⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),Z1506,(R u79 Z2426 79),Z3899⟩,⟨Z898,Z1784,(R u37 (R u21 Z2719 21) 37),Z4025⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1068 85),(R u120 (R u100 Z2043 100) 120),(R (R Z3313 u96 96) u126 126)⟩,⟨(R u1 Z420 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2325 u105 105) u125 125),Z3644⟩,⟨Z671,(R u32 Z1554 32),Z2486,Z3942⟩,⟨Z933,(R u100 Z1859 100),(R Z2830 u56 56),Z4045⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1108 85),(R u57 Z2070 57),Z3388⟩,⟨(R u12 Z474 12),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2356,Z3703⟩,⟨(R u79 Z765 79),(R u32 Z1614 32),(R (R Z2565 u58 58) u178 178),Z3982⟩,⟨Z969,(R u101 Z1889 101),(R u120 (R Z2911 u116 116) 120),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4118,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1938 101),(R (R Z3104 u116 116) u122 122)⟩,⟨Z290,(R u85 Z1169 85),(R Z2169 u122 122),Z3505⟩,⟨Z532,(R u21 Z1461 21),(R Z2408 u15 15),Z3817⟩,⟨Z818,(R Z1735 u36 36),(R (R Z2619 u59 59) u179 179),Z4007⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4140,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1044 21),(R u101 Z1988 101),Z3225⟩,⟨Z385,(R Z1229 u96 96),(R Z2272 u76 76),Z3561⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u32 Z1512 32),Z2439,Z3904⟩,⟨Z904,(R u100 Z1796 100),Z2753,Z4029⟩⟩,⟨⟨(R u65 Z116 65),Z1076,(R u120 Z2047 120),Z3321⟩,⟨(R u65 Z437 65),Z1331,(R u62 Z2335 62),Z3661⟩,⟨Z702,(R u32 Z1562 32),Z2541,Z3947⟩,⟨Z943,(R (R u100 Z1867 100) u116 116),(R u120 Z2841 120),Z4052⟩⟩,⟨⟨(R Z164 u36 36),Z1129,Z2086,Z3420⟩,⟨Z484,(R u123 Z1385 123),Z2368,Z3750⟩,⟨(R u79 Z774 79),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3986⟩,⟨Z979,(R u101 Z1894 101),(R u57 Z2926 57),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4092,(R u1 Z6 1),(R u1 Z6 1)⟩,Z986,(R u101 (R Z1904 u69 69) 101),(R u123 (R u121 Z3027 121) 123)⟩,⟨(R u100 Z180 100),(R u21 Z1141 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3447⟩,⟨Z503,Z1429,(R Z2381 u126 126),Z3756⟩,⟨(R u32 (R u12 Z789 12) 32),(R u37 (R u1 Z1666 1) 37),Z2597,Z3995⟩⟩,⟨⟨⟨Z35,Z4125,Z35,Z35⟩,Z1021,(R u37 Z1959 37),(R u57 Z3118 57)⟩,⟨(R u79 Z331 79),(R u32 Z1193 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3522⟩,⟨(R u79 Z556 79),(R u85 Z1481 85),Z2414,Z3824⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1754 100),Z2656,Z4016⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1057 21),Z2009,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u57 Z1251 57),(R u37 Z2285 37),Z3632⟩,⟨(R u79 Z647 79),Z1517,Z2467,Z3910⟩,⟨Z923,(R u100 Z1801 100),(R u120 Z2792 120),Z4037⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1083 21),Z2052,Z3327⟩,⟨(R u12 Z462 12),(R (R Z1339 u89 89) u122 122),(R u62 Z2343 62),Z3670⟩,⟨Z719,(R u79 Z1595 79),Z2548,Z3953⟩,⟨Z954,(R u37 Z1875 37),(R u120 Z2901 120),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4098,(R u1 Z11 1),(R u1 Z11 1)⟩,Z992,(R u37 Z1908 37),(R u123 (R u121 Z3037 121) 123)⟩,⟨Z258,(R Z1154 u151 151),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3491⟩,⟨Z512,(R (R Z1445 u76 76) u96 96),Z2387,Z3794⟩,⟨(R u32 (R u12 Z794 12) 32),(R u101 (R u65 Z1692 65) 101),Z2607,Z3999⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4130,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u37 Z1970 37),(R u62 Z3168 62)⟩,⟨(R u79 Z344 79),Z1214,(R u100 Z2251 100),Z3546⟩,⟨(R u12 Z567 12),(R u32 Z1501 32),(R u79 Z2418 79),Z3868⟩,⟨Z894,Z1765,Z2700,Z4021⟩⟩,⟨⟨⟨Z88,Z4153,Z88,Z88⟩,(R u85 Z1064 85),(R (R Z2032 u36 36) u56 56),Z3296⟩,⟨(R u1 Z414 1),Z1293,(R u101 Z2304 101),Z3639⟩,⟨(R u79 Z656 79),Z1543,Z2483,Z3915⟩,⟨Z929,(R u100 Z1845 100),Z2823,Z4042⟩⟩,⟨⟨Z139,(R u85 Z1105 85),(R u120 (R u100 Z2056 100) 120),Z3357⟩,⟨(R u12 Z471 12),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2348 62),Z3692⟩,⟨(R u79 Z759 79),(R Z1601 u96 96),Z2560,Z3958⟩,⟨Z962,(R u37 Z1882 37),(R u120 (R Z2908 u116 116) 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4115,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R u101 Z1932 101),(R u123 (R u121 Z3041 121) 123)⟩,⟨Z287,(R u85 Z1166 85),(R (R Z2166 u105 105) u122 122),Z3500⟩,⟨(R u12 Z521 12),(R u21 Z1452 21),Z2399,Z3811⟩,⟨(R u79 Z805 79),Z1730,(R (R Z2616 u59 59) u179 179),Z4003⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1039 u116 116),(R Z1983 u167 167),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z372,(R u120 Z1221 120),Z2261,Z3557⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u62 Z1507 62),(R u79 Z2428 79),Z3900⟩,⟨Z899,Z1785,(R u37 (R u21 Z2720 21) 37),Z4026⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1069 85),(R u100 Z2044 100),Z3317⟩,⟨(R u1 Z421 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3645⟩,⟨(R Z692 u142 142),(R u32 Z1557 32),Z2487,Z3943⟩,⟨Z934,(R u100 Z1862 100),(R u120 Z2837 120),Z4047⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1109 85),(R u57 Z2074 57),Z3412⟩,⟨(R u12 Z475 12),Z1373,Z2359,Z3742⟩,⟨(R u79 Z771 79),(R u32 Z1620 32),(R (R Z2566 u58 58) u178 178),Z3983⟩,⟨Z970,(R u101 Z1890 101),(R u57 Z2923 57),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1939 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z293,Z1180,Z2170,Z3506⟩,⟨(R Z538 u15 15),(R u21 Z1462 21),Z2409,Z3818⟩,⟨Z830,(R u100 Z1749 100),(R (R Z2620 u59 59) u179 179),Z4008⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4141,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1046 21),(R u101 Z1995 101),Z3227⟩,⟨Z396,(R u57 Z1239 57),Z2276,Z3608⟩,⟨(R (R Z640 u5 5) u15 15),(R u62 (R u32 Z1513 32) 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3905⟩,⟨Z906,(R u100 Z1797 100),(R u62 Z2770 62),Z4031⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1077 21),(R u100 Z2048 100),Z3322⟩,⟨(R u65 Z443 65),(R Z1335 u89 89),(R u62 Z2339 62),Z3663⟩,⟨Z705,Z1566,Z2542,Z3948⟩,⟨Z944,(R (R u100 Z1868 100) u116 116),(R u120 Z2842 120),Z4054⟩⟩,⟨⟨Z173,(R u21 Z1130 21),Z2117,Z3425⟩,⟨Z491,(R u123 Z1387 123),Z2370,Z3752⟩,⟨(R u79 Z775 79),(R (R (R u32 Z1630 32) u64 64) u160 160),(R (R Z2590 u113 113) u116 116),Z3989⟩,⟨Z982,(R u101 Z1895 101),(R u57 Z2927 57),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4093,(R u1 Z7 1),(R u1 Z7 1)⟩,Z988,Z1905,(R u123 (R u121 Z3028 121) 123)⟩,⟨(R u100 Z183 100),(R u21 Z1142 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3449⟩,⟨Z504,Z1435,Z2382,Z3757⟩,⟨(R u12 Z790 12),(R u37 (R u1 Z1672 1) 37),Z2600,Z3996⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4126,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1026,(R u37 Z1960 37),(R u57 Z3124 57)⟩,⟨(R u79 Z334 79),(R u32 Z1196 32),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524⟩,⟨(R u79 Z557 79),(R u85 Z1487 85),(R u79 Z2415 79),Z3825⟩,⟨(R u85 (R u65 Z862 65) 85),Z1755,Z2662,Z4017⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z405,(R u57 Z1254 57),(R u37 Z2287 37),Z3633⟩,⟨(R u79 Z648 79),(R u62 Z1518 62),Z2473,Z3911⟩,⟨Z924,Z1809,(R u120 Z2795 120),Z4039⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1085 21),(R u120 Z2053 120),Z3328⟩,⟨(R u12 Z463 12),Z1341,Z2344,Z3689⟩,⟨Z720,(R u79 Z1596 79),Z2551,Z3954⟩,⟨Z956,(R u37 Z1878 37),(R u120 Z2905 120),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4101,(R u1 Z16 1),(R u1 Z16 1)⟩,Z993,(R u37 Z1910 37),(R u123 (R u121 Z3038 121) 123)⟩,⟨Z262,(R u85 Z1156 85),Z2156,Z3493⟩,⟨(R u12 Z515 12),(R (R Z1446 u76 76) u96 96),Z2388,Z3795⟩,⟨(R u12 Z795 12),(R u101 (R u65 Z1698 65) 101),Z2610,Z4000⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4132,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1036,(R u37 Z1971 37),(R u62 Z3178 62)⟩,⟨(R u79 Z346 79),(R u120 Z1215 120),(R u100 Z2254 100),Z3550⟩,⟨(R u12 Z570 12),(R u32 Z1503 32),(R u79 Z2421 79),Z3896⟩,⟨Z896,Z1782,(R u37 (R u21 Z2710 21) 37),Z4023⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4156,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1065 85),(R (R Z2034 u36 36) u56 56),(R u120 Z3298 120)⟩,⟨(R u1 Z415 1),Z1296,(R u101 Z2311 101),Z3641⟩,⟨(R u79 Z660 79),(R (R Z1550 u96 96) u126 126),Z2484,Z3917⟩,⟨Z930,(R u100 Z1846 100),Z2824,Z4043⟩⟩,⟨⟨Z141,(R u85 Z1106 85),(R u120 Z2057 120),Z3359⟩,⟨(R u12 Z472 12),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2349 62),Z3694⟩,⟨(R u79 Z761 79),(R u32 Z1608 32),(R (R Z2562 u58 58) u178 178),Z3960⟩,⟨Z967,(R u37 Z1885 37),(R u120 Z2909 120),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4116,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1008,(R u101 Z1936 101),Z3052⟩,⟨Z288,(R u85 Z1167 85),(R (R Z2167 u105 105) u122 122),Z3501⟩,⟨(R u12 Z522 12),(R u21 Z1456 21),(R Z2404 u15 15),Z3813⟩,⟨(R u79 Z807 79),Z1732,(R Z2617 u179 179),Z4004⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4136,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1040 u116 116),(R u101 Z1986 101),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z375 u136 136),(R u120 Z1224 120),(R u100 Z2263 100),Z3559⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u62 Z1510 62),Z2429,Z3901⟩,⟨Z901,(R Z1787 u36 36),(R u101 (R u85 Z2736 85) 101),Z4027⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4166,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1073 85),(R u120 Z2045 120),Z3318⟩,⟨(R Z429 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2330,Z3649⟩,⟨(R Z697 u142 142),(R u32 Z1558 32),(R u57 Z2490 57),Z3944⟩,⟨Z936,(R (R u100 Z1865 100) u116 116),(R u120 Z2838 120),Z4049⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1110 85),(R u57 Z2076 57),Z3417⟩,⟨Z478,(R u123 Z1374 123),Z2362,Z3747⟩,⟨(R u79 Z772 79),(R (R u32 (R Z1627 u28 28) 32) u160 160),(R (R Z2567 u58 58) u178 178),Z3984⟩,⟨Z971,(R u101 Z1891 101),(R u57 Z2924 57),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4121,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1940 101),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z296 u69 69),Z1182,Z2188,Z3517⟩,⟨(R u79 Z550 79),(R u21 Z1464 21),Z2411,Z3820⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1750 100),(R (R Z2643 u113 113) u116 116),Z4011⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4142,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1048 21),(R u101 Z1996 101),Z3231⟩,⟨Z401,(R u57 Z1242 57),(R u37 Z2278 37),Z3610⟩,⟨(R (R Z642 u5 5) u15 15),(R u32 Z1514 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3907⟩,⟨Z908,(R u100 Z1798 100),(R u62 Z2771 62),Z4033⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1078 21),(R u120 (R u100 Z2049 100) 120),Z3323⟩,⟨(R (R Z455 u89 89) u105 105),(R (R Z1336 u89 89) u122 122),Z2340,Z3665⟩,⟨Z714,Z1571,Z2544,Z3950⟩,⟨Z945,(R (R u100 Z1869 100) u116 116),Z2858,Z4055⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1131 21),Z2122,Z3427⟩,⟨Z492,(R Z1388 u89 89),Z2373,Z3753⟩,⟨(R u79 Z776 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3990⟩,⟨Z983,(R u101 Z1896 101),(R u57 Z2928 57),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
