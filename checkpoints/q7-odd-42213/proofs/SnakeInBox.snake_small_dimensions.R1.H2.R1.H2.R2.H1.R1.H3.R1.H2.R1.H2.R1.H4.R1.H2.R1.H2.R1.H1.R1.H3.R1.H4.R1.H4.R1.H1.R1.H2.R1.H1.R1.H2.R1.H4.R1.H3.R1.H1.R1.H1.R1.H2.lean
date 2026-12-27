import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597547) (lf 57349) (lf 57349)) (lf 3984766962290204639244) (lf 1695939) (lf 17114718439)) (node (lf 86321394720901) (lf 12148170899) (lf 5839167571) (lf 8523833403)) (node (lf 6107144219) (lf 139100905971869) (lf 16980287693) (lf 3178821)) (node (lf 125905692598437) (lf 125907571875973) (lf 1892455) (lf 548899))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 4228243495) (lf 13758931085) (lf 130857723101360)) (node (lf 2951695242168969052172) (lf 99517749035156) (lf 117112149942421) (lf 572024230805094462)) (node (lf 2214780943) (lf 12953575599) (lf 8523620447) (lf 3342691)) (node (lf 11745435815) (lf 98531217785703672605851654) (lf 9076870068535266164902) (lf 109962437656616))) (node (node (node (lf 4764803079) (lf 15033262176) (lf 4764803079) (lf 4764803079)) (lf 8781505959783715618958) (lf 14966972615) (lf 2056439)) (node (lf 46732801122323) (lf 4501284810151336230938) (lf 1108007568621101254) (lf 3260675)) (node (lf 6510092321) (lf 106115691421857) (lf 1144037465621479630) (lf 98965710602256)) (node (lf 468400752277372936) (lf 44535120453701) (lf 128108608430249) (lf 123157382692916))) (node (node (node (lf 9731907719) (lf 17047715966) (lf 9731907719) (lf 9731907719)) (lf 97318390276241) (lf 14027448521) (lf 7852433461)) (node (lf 99516339626117) (lf 11658630518499585654812) (lf 1827035) (lf 3211559)) (node (lf 319523) (lf 1859779) (lf 15504023779) (lf 105563585773596)) (node (lf 876603) (lf 119310502109321) (lf 1639370194860736556) (lf 15772155968)))) (node (node (node (node (lf 1106053) (lf 17046683715) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 1925339) (lf 17114718383)) (node (lf 918820095555379332) (lf 1482805) (lf 14430150867) (lf 16980599003)) (node (lf 119859250954395) (lf 9298010295745849426076) (lf 1135030266031145116) (lf 3211591)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 61029808136231) (lf 14362001443))) (node (node (node (lf 13221568645) (lf 15772319828) (lf 13221568645) (lf 13221568645)) (lf 7449468943) (lf 1695823) (lf 958547)) (node (lf 7674566190327676371080) (lf 135252682358950) (lf 1761367) (lf 4686022498755334094910)) (node (lf 4228079639) (lf 17114325167) (lf 69825364418639) (lf 3342701)) (node (lf 15503532199) (lf 127008023060679) (lf 57731273498665) (lf 125355600674856))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 35737416622097) (lf 14966972559) (lf 2056419)) (node (lf 10182836931262867980292) (lf 16845873339) (lf 14564384981) (lf 3178761)) (node (lf 53330676293649) (lf 106115624304816) (lf 53332622835744) (lf 109960827043856)) (node (lf 128104447402149) (lf 468418346611163204) (lf 15638012073) (lf 15772057652))) (node (node (lf 13490004103) (lf 11879686289) (lf 14027448465) (lf 974935)) (node (lf 5838659591) (lf 139101174472891) (lf 14967070875) (lf 3162411)) (node (lf 29140078370853) (lf 55531042054213) (lf 55531981545509) (lf 116558702215196)) (node (lf 1925293) (lf 8560262138234951729288) (lf 16980484301) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 123158724870216) (lf 1597575) (lf 1597575)) (lf 12684992653) (lf 7315529805) (lf 9372022478413690945710)) (node (lf 9961593105863934074886) (lf 270245118056103956) (lf 14430134419) (lf 16846119099)) (node (lf 270233571774644236) (lf 4362592303) (lf 1826911) (lf 3162443)) (node (lf 1026915284316102788) (lf 47834058006599) (lf 4353927054535982366758) (lf 876579))) (node (node (node (lf 11074183301) (lf 125358687682646) (lf 11074183301) (lf 11074183301)) (lf 11879702671) (lf 5436465167) (lf 974899)) (node (lf 7674638256168252833928) (lf 135252682358950) (lf 531472590289027094) (lf 1148555359906676926)) (node (lf 423355958903881742) (lf 35738356162593) (lf 123710025195735) (lf 3342703)) (node (lf 15503515783) (lf 118211393151111) (lf 7047258153) (lf 16912810024))) (node (node (node (lf 11208351879) (lf 15435915366) (lf 11208351879) (lf 11208351879)) (lf 35737416572945) (lf 53331750412361) (lf 1859763)) (node (lf 99516339626131) (lf 1548349) (lf 123709622493385) (lf 3178773)) (node (lf 15100813469) (lf 1597507) (lf 15101321433) (lf 125353990062096)) (node (lf 8560081976655523119240) (lf 114912455614661) (lf 909419) (lf 13087801408))) (node (node (lf 13490004101) (lf 12953460881) (lf 15101206733) (lf 17114783975)) (node (lf 14563942537) (lf 106115557138605) (lf 16980336853) (lf 3326251)) (node (lf 55528088969221) (lf 55531042021381) (lf 4280113054993776934948) (lf 126454307012636)) (node (lf 1417261) (lf 745549) (lf 139104127590573) (lf 14362894422)))) (node (node (node (node (lf 2483101701) (lf 15772221512) (lf 2483101701) (lf 2483101701)) (lf 3288719399) (lf 1712333) (lf 16040730801)) (node (lf 26940249612297) (lf 4279914870218672078868) (lf 63777379336212) (lf 139105000063164)) (node (lf 12684894365) (lf 8523341871) (lf 69825498701911) (lf 3342667)) (node (lf 56628003282983) (lf 56629748359175) (lf 9076870068535266394310) (lf 98967321215016))) (node (node (node (lf 1105927) (lf 16913186902) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 14027448519) (lf 811091)) (node (lf 14161191059) (lf 8254890043) (lf 9076798002144061571270) (lf 3187075)) (node (lf 4362346525) (lf 35738289143840) (lf 140202833862863) (lf 3342715)) (node (lf 22542605918217) (lf 8486430125394151096454) (lf 128108608659657) (lf 13087703092))) (node (node (node (lf 40134925950983) (lf 2064491) (lf 40134925950983) (lf 40134925950983)) (lf 106114751783057) (lf 53331750363153) (lf 958549)) (node (lf 14295474325) (lf 35738221977645) (lf 1008925627905638600) (lf 3244321)) (node (lf 15101075617) (lf 811075) (lf 1013431976446263456) (lf 139647641436176)) (node (lf 385069) (lf 119310502125705) (lf 1958123) (lf 123158187999296))) (node (node (lf 13490266249) (lf 3557187603) (lf 14027399313) (lf 2023655)) (node (lf 14496727176) (lf 139101174472877) (lf 15101239453) (lf 3178813)) (node (lf 88255274378863047984037892) (lf 125907840344261) (lf 1062977070778040484) (lf 139648446742556)) (node (lf 4094009381) (lf 1695949) (lf 69826438291535) (lf 15302418532))))) (node (node (node (node (node (lf 286725) (lf 1925315) (lf 286725) (lf 286725)) (lf 11879686309) (lf 1794255) (lf 16040911055)) (node (lf 112709673787525) (lf 1532083) (lf 6107603027) (lf 8255135803)) (node (lf 10404369013426366930962) (lf 139100905906333) (lf 16980287645) (lf 3227973)) (node (lf 99517145063557) (lf 125908377247941) (lf 61029942616135) (lf 1597475))) (node (node (node (lf 9463472261) (lf 125358553464916) (lf 9463472261) (lf 9463472261)) (lf 3154436111) (lf 1941709) (lf 130857454665904)) (node (lf 2951695242168969035784) (lf 846776247694688404) (lf 119311307415701) (lf 572024230804963390)) (node (lf 4228128791) (lf 17114341567) (lf 69825364451415) (lf 3178861)) (node (lf 96218610196615) (lf 118211393167559) (lf 1908841) (lf 116559507521576))) (node (node (node (lf 2617368583) (lf 15772418144) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 16040714439) (lf 2023651)) (node (lf 46731190509573) (lf 12819341499) (lf 1108007568553951430) (lf 3293443)) (node (lf 35736342732817) (lf 106115691323553) (lf 1144036915530088654) (lf 105562780467216)) (node (lf 468400752277356552) (lf 57729259987013) (lf 15638241481) (lf 125356405981236))) (node (node (lf 92918464454791) (lf 11879686313) (lf 114912858284177) (lf 2023543)) (node (lf 117110136348821) (lf 11658617006051033448476) (lf 2056411) (lf 3227943)) (node (lf 417827) (lf 1613893) (lf 1053968771944571074) (lf 10469531676)) (node (lf 10994736881380318609442) (lf 8560262142083443769540) (lf 16980484325) (lf 16913006656)))) (node (node (node (node (lf 1204357) (lf 17047249022) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 1053962173398220994) (lf 16040714415)) (node (lf 918828892453707908) (lf 33538661834773) (lf 14698586323) (lf 16980598971)) (node (lf 1286173) (lf 1564735) (lf 1135030266031079580) (lf 3227975)) (node (lf 125905692565637) (lf 8412634141899923931268) (lf 4353927054535982596166) (lf 15033172003))) (node (node (node (lf 10000375941) (lf 16913170516) (lf 10000375941) (lf 10000375941)) (lf 4058562945784431820814) (lf 5436465223) (lf 958515)) (node (lf 7674638247921714299016) (lf 16510337202) (lf 531476438915366982) (lf 1148555360443678942)) (node (lf 4228046863) (lf 1144019871287689390) (lf 6376054863) (lf 3211631)) (node (lf 127004935774343) (lf 118210990497927) (lf 7047274569) (lf 126455112319016))) (node (node (node (lf 9597689991) (lf 15772450916) (lf 9597689991) (lf 9597689991)) (lf 35737416605737) (lf 16040714383) (lf 2056403)) (node (lf 10537312403) (lf 12819325083) (lf 123709622509769) (lf 3211529)) (node (lf 10625756967207516209168) (lf 106115624304800) (lf 6510329888) (lf 116557896908816)) (node (lf 128104984289445) (lf 468414498119122952) (lf 1049465172316979368) (lf 16912908340))) (node (node (lf 110512261111943) (lf 106114751733905) (lf 123709085556937) (lf 8523800679)) (node (lf 10805747849) (lf 103916399665309) (lf 15101288661) (lf 3195179)) (node (lf 55528357437477) (lf 46734143692805) (lf 57731139018789) (lf 117658213859356)) (node (lf 1532079) (lf 8560262142083443769480) (lf 16980484269) (lf 14227767363)))) (node (node (node (node (lf 1597587) (lf 125357748158536) (lf 1597587) (lf 1597587)) (lf 15906349229) (lf 7315497029) (lf 16040960233)) (node (lf 113261375774854) (lf 522450545680990244) (lf 14698569875) (lf 9372081034554964132026)) (node (lf 270233571774595084) (lf 69823350956079) (lf 69825498701915) (lf 3195211)) (node (lf 1026919682362613892) (lf 56630151028807) (lf 128108608413863) (lf 1925155))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 16040468655) (lf 6375989319) (lf 1007715)) (node (lf 1204243) (lf 4228358203) (lf 531476438915268630) (lf 1148553160883421374)) (node (lf 423372451980984334) (lf 35738221944865) (lf 140202833862875) (lf 3252619)) (node (lf 1035923583082487942) (lf 127008023044231) (lf 57731139051561) (lf 139649252048936))) (node (node (node (lf 13356032135) (lf 15772467302) (lf 13356032135) (lf 13356032135)) (lf 11215908654132681342992) (lf 53331750412305) (lf 1728691)) (node (lf 117110136283283) (lf 35738222026805) (lf 15101272277) (lf 3227925)) (node (lf 123708011454621) (lf 565315) (lf 15101321377) (lf 126453501706256)) (node (lf 1044928033423917192) (lf 128106595147973) (lf 876643) (lf 109964048269376))) (node (node (lf 11342585993) (lf 7084346957107568115856) (lf 123709085556881) (lf 17114783959)) (node (lf 10738630792) (lf 106115557138589) (lf 16980336797) (lf 3244337)) (node (lf 55528894341157) (lf 97926090784102505085681668) (lf 128108474179749) (lf 10469859356)) (node (lf 3288703013) (lf 876621) (lf 130307497500845) (lf 15033172035)))) (node (node (node (node (lf 4630585349) (lf 16913072200) (lf 4630585349) (lf 4630585349)) (lf 4228259887) (lf 15906513101) (lf 130857723298000)) (node (lf 44533509398537) (lf 522450545680875540) (lf 522464291522641940) (lf 2089087)) (node (lf 2214813719) (lf 11732696719620923932718) (lf 6510338135) (lf 3178833)) (node (lf 56627600613383) (lf 56630687948871) (lf 9076870068535266394278) (lf 105564391079976))) (node (node (node (lf 1006706695) (lf 139652339056726) (lf 1006706695) (lf 1006706695)) (lf 12819226767) (lf 14966989007) (lf 811059)) (node (lf 945853788618653843) (lf 8254906427) (lf 999917878962176198) (lf 3195139)) (node (lf 6509830173) (lf 35738289045536) (lf 140202699612375) (lf 85771570872336)) (node (lf 26940786647049) (lf 8486466154191170060422) (lf 128108608659625) (lf 109963242962996))) (node (node (node (lf 40134925950981) (lf 2064619) (lf 40134925950981) (lf 40134925950981)) (lf 12953460911) (lf 12396576851988690042896) (lf 958517)) (node (lf 12147925125) (lf 35738221977629) (lf 1794139) (lf 3178789)) (node (lf 123708011454609) (lf 1614019) (lf 1859683) (lf 10469269532)) (node (lf 368675) (lf 128106595147913) (lf 1925347) (lf 125357211287616))) (node (node (lf 7379454313395251101828) (lf 11289668610479358230546) (lf 15101206673) (lf 2023639)) (node (lf 14496825480) (lf 139101174472861) (lf 16980385997) (lf 3244349)) (node (lf 88255274414894044026257412) (lf 112713432342661) (lf 1044961022799544484) (lf 11274616867)) (node (lf 3020201997) (lf 1679555) (lf 69826438291503) (lf 15435874371))))) (node (node (node (node (node (lf 286727) (lf 2064451) (lf 286727) (lf 286727)) (lf 12685025453) (lf 1925327) (lf 16040911023)) (node (lf 95118293082253) (lf 1466515) (lf 5704933395) (lf 13946306040904549089338)) (node (lf 102814874558611) (lf 7084401006900703232156) (lf 16980222109) (lf 3293509)) (node (lf 125906229469349) (lf 125907840311429) (lf 61029808365639) (lf 13422362659))) (node (node (node (lf 10000343173) (lf 126458065109076) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1679501) (lf 129757943038128)) (node (lf 88520417992841) (lf 103366241058964) (lf 14295802005) (lf 572024230268092478)) (node (lf 6375612439) (lf 140200686117039) (lf 6376087639) (lf 3195245)) (node (lf 127005338443943) (lf 127007486189767) (lf 7047274597) (lf 117659019165736))) (node (node (node (lf 2617434119) (lf 16913268832) (lf 2617434119) (lf 2617434119)) (lf 35737416622121) (lf 13893165199) (lf 2023635)) (node (lf 46732801187861) (lf 12685107379) (lf 123709622509781) (lf 3326211)) (node (lf 53328528777233) (lf 106115557105825) (lf 1843297) (lf 9664225296)) (node (lf 97318121824421) (lf 40136939708425) (lf 15638241449) (lf 126455917625396))) (node (node (lf 110510650499207) (lf 106114751766673) (lf 15101206735) (lf 1040503)) (node (lf 117110136283269) (lf 106115557187765) (lf 1794203) (lf 3309863)) (node (lf 811043) (lf 46734412161093) (lf 1876069) (lf 13087506460)) (node (lf 1433773) (lf 7969930299079227113608) (lf 15906676941) (lf 139650862661696)))) (node (node (node (node (lf 1597573) (lf 116561655005256) (lf 1597573) (lf 1597573)) (lf 11611185293) (lf 1679437) (lf 140203773452495)) (node (lf 3154255887) (lf 29140480991253) (lf 14295916691) (lf 17114816731)) (node (lf 33537051025429) (lf 4362592315) (lf 1135026967093543068) (lf 3293511)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 4353927054535982596134) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 139652204838996) (lf 11074117765) (lf 11074117765)) (lf 11879702695) (lf 6376005711) (lf 1007735)) (node (lf 7674638256168252850316) (lf 16510238886) (lf 423386199232135190) (lf 1148555360443678910)) (node (lf 6375858199) (lf 1581121) (lf 8523604055) (lf 3244399)) (node (lf 11745419399) (lf 127007083520135) (lf 7047274537) (lf 11275165736))) (node (node (node (lf 11208302727) (lf 16913301604) (lf 11208302727) (lf 11208302727)) (lf 26941055115281) (lf 8781650092566125265038) (lf 2056371)) (node (lf 12147925139) (lf 16845889723) (lf 15101272279) (lf 3244301)) (node (lf 10805813393) (lf 106115624206496) (lf 53332622835744) (lf 117657408552976)) (node (lf 792726454291169416) (lf 468418346611163144) (lf 1925227) (lf 139650057355316))) (node (node (lf 9731907717) (lf 12953460905) (lf 14027432137) (lf 8523800663)) (node (lf 14563942549) (lf 139100906021045) (lf 16980386011) (lf 3244331)) (node (lf 29139809902597) (lf 55530236715013) (lf 4280131071041755430980) (lf 123155772080156)) (node (lf 1925295) (lf 8560262142083443753096) (lf 15906480301) (lf 14228676692)))) (node (node (node (node (lf 106662426886276) (lf 126457259802696) (lf 106662426886276) (lf 106662426886276)) (lf 15906218125) (lf 5167947789) (lf 16040960177)) (node (lf 1187857) (lf 522450545680990228) (lf 1744981) (lf 139105067180221)) (node (lf 103914386186381) (lf 8523358271) (lf 6510338139) (lf 3244363)) (node (lf 1026919682631049348) (lf 56630687899719) (lf 127008828350631) (lf 2064419))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 7449731143) (lf 1007699)) (node (lf 1543675923) (lf 4094124083) (lf 122610110881991) (lf 9408965512754617893054)) (node (lf 1318945) (lf 292768064666468384) (lf 123710025162959) (lf 3187075)) (node (lf 1384489) (lf 8486466157489772093634) (lf 7047028777) (lf 105565196386356))) (node (node (node (lf 891803995215036551) (lf 16913317990) (lf 891803995215036551) (lf 891803995215036551)) (lf 106114751783081) (lf 53331750395977) (lf 1126035161941164210)) (node (lf 10537312389) (lf 35738222026781) (lf 14564368585) (lf 3244315)) (node (lf 12953329809) (lf 581699) (lf 15101272273) (lf 15771762704)) (node (lf 1044931881915957384) (lf 110514274869385) (lf 1007723) (lf 116561118134336))) (node (node (lf 13490069641) (lf 1466419) (lf 14027432081) (lf 2089207)) (node (lf 118757994430600) (lf 139101174472885) (lf 15101239501) (lf 3277107)) (node (lf 55528894275589) (lf 97926681079912863791333380) (lf 130307497435301) (lf 15771861020)) (node (lf 4094042157) (lf 745551) (lf 9298226494919463764140) (lf 15033983072)))) (node (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 3288719375) (lf 1679557) (lf 130857723297968)) (node (lf 2951623176328392572936) (lf 103366241173668) (lf 63777379221524) (lf 69826438225983)) (node (lf 4228128795) (lf 12953575611) (lf 69825498701903) (lf 3211601)) (node (lf 10846892702916925472774) (lf 56630687883271) (lf 8781695141208057757862) (lf 11274838056))) (node (node (node (lf 1543577607) (lf 125359358771296) (lf 1543577607) (lf 1543577607)) (lf 16040583343) (lf 16040730831) (lf 679987)) (node (lf 1220629) (lf 3959840795) (lf 1108007568621101266) (lf 3227907)) (node (lf 4362346513) (lf 35738154827808) (lf 140202699579599) (lf 9663963152)) (node (lf 468400752277372964) (lf 8486466157489704943750) (lf 15638257865) (lf 116560312827956))) (node (node (node (lf 40134926016521) (lf 17046683755) (lf 40134926016521) (lf 40134926016521)) (lf 11879702673) (lf 12396644407632502292496) (lf 7852564565)) (node (lf 14295408773) (lf 35738221912093) (lf 8255135771) (lf 3227941)) (node (lf 1008911880453062800) (lf 1630403) (lf 6913040483) (lf 92369446043676)) (node (lf 483373) (lf 119311039013061) (lf 2056427) (lf 126456722931776))) (node (node (lf 1155085) (lf 1482931) (lf 8265082710607389065360) (lf 2056315)) (node (lf 118757994430600) (lf 103915996946589) (lf 15101173917) (lf 3244351)) (node (lf 99517413531813) (lf 125908377215173) (lf 1062975421309026468) (lf 12080021539)) (node (lf 7315234853) (lf 1794253) (lf 13503516619794991923246) (lf 15436636262))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 2064579) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686285) (lf 1794243) (lf 17114718415)) (node (lf 95118293049477) (lf 12550824083) (lf 6107619411) (lf 17114833147)) (node (lf 119857237680274) (lf 9298023808194401632412) (lf 1008926177527169180) (lf 3342661)) (node (lf 125905424130181) (lf 125908377182341) (lf 56631493189671) (lf 14227767331))) (node (node (node (lf 11074084997) (lf 14227955796) (lf 11074084997) (lf 11074084997)) (lf 7449600047) (lf 15906480269) (lf 958563)) (node (lf 6493974569610265067656) (lf 12752142502) (lf 972894631594852500) (lf 572022031244836926)) (node (lf 1812127759) (lf 17114325179) (lf 8523604059) (lf 3309933)) (node (lf 11342766215) (lf 113812943986823) (lf 57731273498697) (lf 123156577386536))) (node (node (node (lf 4764917767) (lf 139653010145376) (lf 4764917767) (lf 4764917767)) (lf 26941189333009) (lf 16040845519) (lf 2023603)) (node (lf 46732801122309) (lf 12685107355) (lf 119311441764553) (lf 3350935)) (node (lf 53330676293661) (lf 869299194305052832) (lf 6510329936) (lf 13087408144)) (node (lf 92919941079177) (lf 57729796874311) (lf 128108474212521) (lf 12080472116))) (node (node (lf 11342520455) (lf 12953460909) (lf 123709085573265) (lf 974951)) (node (lf 7822230220957683957892) (lf 106115557187741) (lf 14967070931) (lf 3326247)) (node (lf 1351717) (lf 55530505183301) (lf 59930162520101) (lf 109961632350236)) (node (lf 1532077) (lf 8560226109437932765320) (lf 15906676909) (lf 13422362691)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 15906218149) (lf 5436448837) (lf 140203773452463)) (node (lf 3154239495) (lf 33538661720085) (lf 14698602707) (lf 17114816699)) (node (lf 33537319477269) (lf 69823350956091) (lf 1135030265628426396) (lf 3342663)) (node (lf 810742502202318980) (lf 1630279) (lf 4353900032388126785574) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 123159664394326) (lf 13221601413) (lf 13221601413)) (lf 12819243183) (lf 7449747535) (lf 974931)) (node (lf 7674638256168252850312) (lf 16510337190) (lf 531476438915366934) (lf 1148555360443547838)) (node (lf 279240770828025870) (lf 35738356260913) (lf 8523604047) (lf 3285391)) (node (lf 15503581351) (lf 127008023109831) (lf 7047258185) (lf 15771959336))) (node (node (node (lf 13355786375) (lf 139653278580836) (lf 13355786375) (lf 13355786375)) (lf 35737416605713) (lf 1712209) (lf 1859795)) (node (lf 14295408787) (lf 9224227824150620029082) (lf 14564384969) (lf 3244303)) (node (lf 12953329821) (lf 106115489988768) (lf 6510215200) (lf 123154966773776)) (node (lf 1044931881915957412) (lf 468418346611146760) (lf 893035) (lf 12885450816))) (node (node (lf 11342520453) (lf 11879653521) (lf 114912724066449) (lf 7986798679)) (node (lf 14563844233) (lf 139100906021021) (lf 15101288605) (lf 3309867)) (node (lf 55528894308389) (lf 55531042086981) (lf 4280131071041755430948) (lf 125354795368476)) (node (lf 128655344124076) (lf 647245) (lf 139104127590605) (lf 14362001475)))) (node (node (node (node (lf 1409359877) (lf 13422649416) (lf 1409359877) (lf 1409359877)) (lf 8707709976289488437388) (lf 14027432133) (lf 16040927409)) (node (lf 26939175854089) (lf 522446697188851732) (lf 63777379336260) (lf 16980484285)) (node (lf 10805813397) (lf 8523341883) (lf 53332690001999) (lf 3293515)) (node (lf 1368103) (lf 47833655336967) (lf 131407143297191) (lf 17046683683))) (node (node (node (lf 7231862348606289805445) (lf 15772336214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 7449862223) (lf 1007667)) (node (lf 3422724115) (lf 4094124059) (lf 135804250415303) (lf 3162371)) (node (lf 2214830097) (lf 35738289143856) (lf 140202833862871) (lf 3219847)) (node (lf 26940786663461) (lf 7896134315035445444742) (lf 15638257893) (lf 12080144436))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 11879702697) (lf 44535388905489) (lf 958565)) (node (lf 12147990677) (lf 33539064504349) (lf 15101272265) (lf 3293467)) (node (lf 15100813457) (lf 680003) (lf 15101206689) (lf 16912613392)) (node (lf 1044931881915941000) (lf 128107668906183) (lf 1941739) (lf 117660629778496))) (node (node (lf 110512261177481) (lf 3959857203) (lf 15101206729) (lf 16577781975)) (node (lf 14496825492) (lf 106115557073053) (lf 16980386005) (lf 3309875)) (node (lf 88253503491431971867082756) (lf 117111747322053) (lf 1062977070778040516) (lf 16912711708)) (node (lf 7315267629) (lf 12175328519692063703106) (lf 1957999) (lf 15301640259)))) (node (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 7449485359) (lf 15906480325) (lf 1071986469257216176)) (node (lf 2951695233922430500872) (lf 103366241173652) (lf 14295916741) (lf 572024230805094494)) (node (lf 6375612443) (lf 140200686117051) (lf 6510338127) (lf 3318163)) (node (lf 10847144907794593103878) (lf 98530627489893313900199942) (lf 9076843046387410583718) (lf 13087604776))) (node (node (node (lf 2617319431) (lf 126458870415456) (lf 2617319431) (lf 2617319431)) (lf 16040452239) (lf 14027448463) (lf 4501537042519412064306)) (node (lf 46731190509587) (lf 8254873627) (lf 1108004270019068102) (lf 3252619)) (node (lf 6509830161) (lf 106115691421873) (lf 1008928926708973774) (lf 92368640737296)) (node (lf 468396903785332744) (lf 1646665) (lf 15638257833) (lf 117659824472116))) (node (node (node (lf 9740205138888510980100) (lf 17047576702) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751766697) (lf 123709085573321) (lf 7852564533)) (node (lf 14295670933) (lf 33538661785629) (lf 549490837693284378) (lf 3309861)) (node (lf 303139) (lf 1728707) (lf 106993846205060452603936802) (lf 98966515908636)) (node (lf 483375) (lf 114912455598217) (lf 1941613) (lf 12885778496))) (node (node (lf 9887797121271134789636) (lf 12550840499) (lf 1728595) (lf 8523833435)) (node (lf 3959660571) (lf 139100905971885) (lf 16980385949) (lf 3350935)) (node (lf 95119098552453) (lf 117111478853765) (lf 1062977070777794724) (lf 12885426211)) (node (lf 7315365933) (lf 1925325) (lf 13503584176538449985582) (lf 1925187))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12aa342c5d50d09 0x191c1574863872a 0x9f415542a7854e 0x219624084ae855f) (w 0xc7e18f832503dd 0x219e31786350d45 0x12b2434c5c107cd 0xa7a256c4b30c5e)) (q (w 0x14f425c44b385e6 0xe54256462f8ce6 0x191c328859a90d7 0x21be33a86aa90db) (w 0x21c6322864b0d55 0x12f2439c4810931 0x191426048758ce6 0x14d41d184bb8976))) (q (q (w 0x3941bf84a68983 0x1f2c2f187c290ef 0x20ac2f1882290f3 0x21f62ae858a90f7) (w 0x1e9a43fc7370e25 0x20ba440c7a309a6 0x203a441c811099e 0x220e44184cd09ae)) (q (w 0x15da442c6390ae1 0x22261be88878bc6 0x1532445c3a9097d 0x196424e488d8a32) (w 0x1f4c26b87d8893b 0x207426b8846911f 0x224e34386989123 0x14dc44ac3ab0975)))) (q (q (q (w 0x22662d2883c912f 0xa7a44dc17d03dd 0x97c0f7489d8c8e 0x2286136834e913f) (w 0xa4614d862b0521 0xa6e40680df0f75 0x20b2315c64d0d31 0x1a8a451c7cd01be)) (q (w 0x1c7c38b48a58cca 0x229e0f183f70dde 0xab2454c60903dd 0xa0414f48ab834e) (w 0x9b41a448ad81a6 0x22c61d58014915f 0xaaa459c6090c39 0x1b1c37848b58616))) (q (q (w 0x19d415546f183c6 0x22e60d382a6916f 0xaaa45dc4810935 0x18ec2b848bd850a) (w 0x230613e829e917f 0x105e1f4841707d5 0x52461c20303dd 0xc0414f48c5850a)) (q (w 0xa9a464c0e3118f 0xc9c0f748cb8342 0x1f040ac87b4919b 0x22c61ae88b0919f) (w 0x234641081590fa9 0x15c2469c26d03ad 0x53c3ec48d58aba 0x196445d48d782a2))))) (q (q (q (q (w 0x236629888949177 0x186a46dc67f0d45 0x194c15648dd8bc6 0x178c30e48df8c8a) (w 0x238e33a82ac91c3 0x78a472c63d0935 0x6ac0ea46ef8dde 0x110c30848e78b82)) (q (w 0xeb446282ac91d3 0x75a462c1a90cf2 0x98c31248eb84c6 0x35c07e48ed8bd6) (w 0x19ec15648ef829e 0x231e13e88c691e3 0x23ce2e4826d03a9 0x23d60a782fb069d))) (q (q (w 0x3d2271c4e30ca9 0x1d407d48f780ea 0x23ee05e80f891f3 0x15ea47ec0d501f9) (w 0x1a4432a48ff86fa 0x240631e82948d23 0x17f41fb887f0e55 0x21fe18a833a8bfb)) (q (w 0x1a1c35549038282 0x241e39986bc920b 0x7ba484c0070dda 0x1c52485c2ed05fe) (w 0x241e1fb8007120e 0x1c5244dc89b0541 0x1464255490d8e66 0x17bc2bb490f8cda)))) (q (q (q (w 0x17be2f785789223 0x244e177830303dd 0x1b1248ac5210a99 0xa0405d46c58d8e) (w 0x125c31c856c8d8f 0x125c1b18576922f 0x246e0b781bc9233 0x195248ec28303dd)) (q (w 0x31424c491f8d12 0x15c2491c6611243 0xd2a492c16f0b66 0xda43e94927863a) (w 0x17b420549298fb6 0xd74311861d0872 0x188c104861a9257 0x24be30d85f5125b))) (q (q (w 0x125a498c68f03dd 0x113c2a7493386d2 0x1afc35e8006926b 0x8d411683488d7b) (w 0xa5c31e84988d7f 0x24e62478690926f 0x24ee3dd83690f85 0x24f60d7891d0555)) (q (w 0x7ba49fc27d0539 0xc2c3504941834a 0x242648481e29287 0x78a4a2c189127d) (w 0x1c541fb46ed8dda 0x251e17281ee8e2b 0xbae17e82eb03dd 0x177432682c91135)))))) (q (q (q (q (q (w 0x198447282968593 0x226e105829e85fb 0x126a4a4c5f10af1 0x18dc351494b86c6) (w 0x1ae435b8006929b 0x1ae62ee89308d6f 0xb3a498c5110a95 0x1a1c35642cf8506)) (q (w 0x25461c3857a929f 0x254e0b785b3037d 0xaaa4aac5110979 0x9a4056495784ea) (w 0x256e142865492b3 0x6a43cd495d891a 0x258609a854c92bf 0x2a24b1c66110e5))) (q (q (w 0x3144b1496580da 0x259e09d854a92c7 0x12f24b4c929092d 0x2044b2496b8912) (w 0x25b603c80fc8103 0x251a4b7c2510679 0x82c183494785e2 0x25ce24484a692e3)) (q (w 0x25d629683150d45 0x106e311841b0c39 0x162a4bbc2370125 0xa724bcc4b10c72) (w 0x82434c864d0406 0x132c23b83e48413 0x7940f3832a92f7 0x123c29884b892fb)))) (q (q (q (w 0x260624884be92ff 0x221424d49838cf6 0xa924c2c65d06d2 0x1aba4c3c34f0406) (w 0x262633d83230a6e 0x262e17a885b128d 0xb9e17382f703dd 0x16324c6c3630af9)) (q (w 0x64414e498f8aba 0xab24c8c1e704fe 0x17ec453499380a6 0x18e42c749958bf2) (w 0x266611a81b2932f 0x266e32988df0556 0x26624cec04d01f5 0x12fc15682ab1326))) (q (q (w 0x267e12d834c9333 0xd341a7832105cd 0x7bc17389269343 0x249e4d0826704b6) (w 0x15624d1c3c1092d 0x14d42ac49a588ca 0x1c447e49a788ca 0x20e4296886091fb)) (q (w 0x12fc2c982ac9353 0x26b60cb82ac9357 0x26be07d802501ed 0xa8414f82c312e1) (w 0x26c6116834c92e3 0xc74190826703dd 0x163a4d9c34b069e 0x26de2ae89b5872a))))) (q (q (q (q (w 0x7ba4dcc38f0b1d 0xc8c15449bb863a 0x9c15249bd8cea 0x17dc2cc49bf804a) (w 0xe544cb84aa9383 0x16d42d68814932f 0x27162f186989387 0x12c24e3c4cd01f5)) (q (w 0x8bc46149c9872a 0xa7c152827f1187 0x19a443249cb869e 0x273606f84a690cb) (w 0xa824e7c6510539 0x12244e649d18ca2 0xd3411986ac93a7 0x109c04549d5863e))) (q (q (w 0x1b163628006884f 0x96c1a6823d0c41 0x276629b84ba93af 0x15842db86770b3d) (w 0x277602e83ce93b7 0xaa24efc25b128d 0xab24d8c3211362 0xc844a349e18362)) (q (w 0x16424f1c34f069a 0x19b44ba49e5872a 0x279e161832a92eb 0xc1a466c3291199) (w 0x63415049e983d6 0x27b62fb86ac93d7 0x1ab44f7c2390551 0x27c633a86870652)))) (q (q (q (w 0x9f415782350559 0x190434581ef13e7 0x27de33c82ae93eb 0x279a4fcc38f0955) (w 0xa824fdc2af13e6 0x14dc43a489b9136 0x27fe18582a693fb 0x163a500c8cd055d)) (q (w 0x27ec14f4a038aba 0x19d450049fb84fa 0x26de33789b69403 0x28161918675055d) (w 0x281e13e89f11215 0x642504c6b90d59 0x282e15084a706fa 0x283623b85bd07d5))) (q (q (w 0x283e17c82e903dd 0xc224e0c38f1381 0x253a508c1e503d6 0x1ab2509ca0f0466) (w 0x15842cc4a158c9a 0x286601484a6942f 0x1ae250dc3ad1419 0x287635986af0c12)) (q (w 0xdd41fb890d0e05 0x278c4ef89b28e07 0xbc4133834e921b 0x278e324857c93bf) (w 0x272c32685d70d31 0x272e17a834b053e 0x1ac635886410d65 0x1ace40d83691099))))))) (q (q (q (q (q (q (w 0x1a4a4bbc05112ed 0x176430846938bba 0xef61ae83bc8c23 0xee21dac35d0769) (w 0xd842b143b986ba 0xede1ae83b68ac7 0xe221c6c35b0719 0xd6c1c5438986b6)) (q (w 0x130626584c08717 0x17d21ddc35d0775 0x176447445f58bae 0x274e26489d291d3) (w 0x1782259c0d70965 0x5840ce45e18b9e 0x67e0b0819e833b 0xdd213dc16304f5))) (q (q (w 0xd541cf437586a6 0xe861aa83a0873f 0x17fa0bbc15f02ed 0xd4c1b945ff8ba2) (w 0x157e2e9855e86e7 0x5ea0bcc15f02f1 0x132c44b417b82be 0x239e03588e6912f)) (q (w 0x26da040c14d0101 0x19bc43149b78b4e 0x249632f8924943f 0x24f2104c2ff0411) (w 0x7a4495493d8cf2 0x266e322899a9257 0x26aa462c35d1189 0x17444ca49ab8cee)))) (q (q (q (w 0x272633789c8932b 0x1a361c6c3000d 0x1b0400346bb8d76 0x1b0637481e2800f) (w 0x9ea0f1c6eb03c5 0x1bdc13d46e98dea 0x1bae38883f684f7 0xfda37ac71307ed)) (q (w 0x1c641fb46f78e2e 0x157e390855e87ef 0x1b02342c7390d09 0x1cd437546c18e6a) (w 0x1c4639b87248dd7 0x78a35dc7370d75 0x1cdc37a41e38e6e 0x1b4e39986d28deb))) (q (q (w 0x1b8a36ec7330db9 0x1ccc38546e38e66 0x1e39780068e17 0x1c1236bc71f0dad) (w 0x1c7c38647058e3e 0x1b0e38f86c28e1b 0x1b9a37bc71f0ded 0x200c00a46e78dfe)) (q (w 0x100620080148dff 0x521afc35f0029 0x1e0c00a435b86b6 0x1c5e40080148e27) (w 0x521a8c3510029 0xd8400a435d86ba 0xfee1fd801486c3 0x52203c4070029))))) (q (q (q (q (w 0x1fe400a47198f3e 0x1c863f480148e3f 0x52392c7ed0029 0x201c00a472f8fa2) (w 0x1cd640580148e67 0x5239bc7f10029 0x1fd400a47398ffa 0x1e7e3dc80148f07)) (q (w 0x523a3c7470029 0x4c20540158eca 0x36006840a8027 0x157a008c0110815) (w 0x24f4153440b82ca 0x1d9619f8a128abf 0xa5a3dcc67b1331 0x22fc14947d18c76))) (q (q (w 0x286a3f6c16f0fd3 0xb6c3bb47f180d2 0x16d42d888128feb 0x9e413b89088ff3) (w 0xa4414a816d0ffb 0x170c1be83ec9003 0x642403c4771007 0x202e150889b004e)) (q (w 0xfb23f6c65f0fd9 0x22fe2e184770702 0x167a49ec2db0679 0x284e0d489998cf2) (w 0x15e413f85e7060d 0x6144e882a50542 0xc1c14f49d18b8a 0x286e326868f1136)))) (q (q (q (w 0x614510c2810541 0x289646688b69447 0x126a513c3150671 0x17241f54a29818a) (w 0xb6c5134a2b88ee 0x1eec1ca87c4945b 0x14ac29286f6945f 0x213c1b4881c9463)) (q (w 0x28d60c182a09467 0x16bc4274a3784fa 0x69c1af4a39903a 0x196c3e14a3b91be) (w 0x16bc3e14a3d8cae 0x16bc40d4a3f8f76 0xc9c4614a41909a 0x21b40ea81d30552))) (q (q (w 0x6a433a86010b7e 0x18042df886c9487 0x291e0d4859a948b 0x29260b7865f0525) (w 0x283c3b283250699 0x96413289ba8ecb 0xd32132c34f0696 0x1d941a549bb8642)) (q (w 0x292e018829c8ecb 0x7bc4c8c99104fe 0xd3c1a58209045e 0x120c4834a4d9396) (w 0x59c2b84907890a 0x2f431c82a5149f 0x294632e849d092e 0x2422529c8e50529)))))) (q (q (q (q (q (w 0x1aba484c1990336 0xbd45264a558d0e 0x9fc4c8829e949b 0x295e290854a9323) (w 0x12fa46dc51311b5 0x14542a54a598c96 0x17dc28886aa94b7 0x5840af81bc94bb)) (q (w 0x298605e849a94bf 0x2952289c5130a95 0x199c2c54a638ce6 0x299e16e833c94cb) (w 0x18ba1d3c3a707c9 0x4c3974a698746 0x1cd2535c00d0022 0x29b642f800d0022))) (q (q (w 0x148418bc3170d45 0x15bc3c64a6f8d02 0x1532538c15f02ca 0xc4419d4a738a3e) (w 0x86c10f86a094eb 0xd5c1a9849694ef 0x1a842fb862094f3 0x1c7452d86f494f7)) (q (w 0x1c8c2f04a7d88b6 0x1c6a391c5cf0dd6 0x178222dc45b0dd6 0x1b1438346eb83ee) (w 0xdce1a9801f06e6 0x15ba383c6011209 0x8e4485471b8ba6 0x157431f4a7f8bb2)))) (q (q (q (w 0x5840af81be9503 0x2a16023858e9507 0x2a1e10f8219131d 0x195c544c55d0add) (w 0x12741b789069517 0x162a546ca790932 0x2a3e2198437886e 0x2a4617a82f30eed)) (q (w 0x2a12549c2f51181 0x18043114a85808a 0x2a5e2ae856c952b 0x1ca254cc2f5127d) (w 0x2a6e2e786eb0de2 0x2a762ea85d10d3d 0x2a7e18786811149 0x18042de83a90b31))) (q (q (w 0x199c2ae8a849543 0x280e3338a029547 0x1c6a552c2d10671 0x10c42a645cf8b9e) (w 0x1c6e01a835a8863 0x1c7a553c459079d 0x2aa600680130022 0xaba555c667131d)) (q (w 0xc2c3514aad8cf6 0x29ae3f08a6a955f 0x2ac62078411122d 0x142a559c6810d41) (w 0x241255ac4a7083a 0x17ac4494ab78c0e 0x7ba17fc2ff1573 0x65c1584abb9322))))) (q (q (q (q (w 0x2afe009835c957b 0x2b0604285eb042d 0x1bba561c70b0e29 0xcea562c2450496) (w 0x6bc2cd4ac78626 0x4439b4ac98c0a 0x2b2e41b8013001a 0xa04069889b1415)) (q (w 0xeac25f4a0b90ee 0x23343574acd8cf6 0x2aea567c68705fe 0x18b43524abb9216) (w 0xc7c50446a58d4e 0x106a353c26704b6 0x1a9c504c5bd0c02 0xea41f54ad18c02))) (q (q (w 0x17dc3544ad38b7a 0x129c20e838a95ab 0x2e00580d315af 0x218256cc68b0d31) (w 0x17ac34c4adb8a42 0x2b7e0f7890b15bb 0x130a570c0110e35 0x120c24b49b99372)) (q (w 0x217c0098a6c95c7 0x99c12d81ee94db 0x1774355885e95cb 0x11643a54ae78bb2) (w 0x2bae17f831e95d3 0x2afa576c64d0541 0x2b255fc3a30756 0xe341f4425d84ba)))) (q (q (q (w 0x11e41f54aef882e 0x176c2b14af180ca 0xfac01483e28ac7 0x2bd61c683e295e7) (w 0x263a525ca4b053d 0x12441af4af78bee 0x2bee30486ac95f3 0x38e07182eb053d)) (q (w 0x11441e484330a99 0x9261248a7495fb 0x10da53aca870675 0x29e43f544378726) (w 0x29ce2288a7295ff 0xe7a547ca8f0a99 0x10ac2c5439f8092 0x2a3e547842f885e))) (q (q (w 0x29d2580c1670541 0xf243f34a758622 0x12e2581c35506a6 0x7f40bb4b058a76) (w 0x2a863398aa0960f 0x152a584c5f70b19 0xff42844b0b8a36 0x8c04545098a1e)) (q (w 0x152a011c0ad015e 0x18d450f450f828e 0x2c3e22083bc961b 0x261e18f82f1130d) (w 0x2292588c675129d 0x19d43b24b138a22 0x2b944dd47658646 0x2c564d982e9141e)))))))) (q (q (q (q (q (q (q (w 0x1a9a4f0c67913c1 0xf2a58bc6710c02 0x13c1dc4b1986d2 0x12f425f85351637) (w 0x2c7e2f2857e963b 0x3e2590c5e50c49 0x224a591c2ad009a 0x182450783490c2a)) (q (w 0x6b41534b25929e 0x8e42cb81b2964f 0x1b407e4b2980a6 0x2cb609a854a9657) (w 0xb9a597c8df097d 0xd7a4eac2f713aa 0x11041dc4b3180d2 0x2cd625f84bd1667))) (q (q (w 0x2cde4ef831f0695 0x2ce63d085ab0f55 0x1c0635b870106e9 0x21ca59dc89b0321) (w 0x153259ec659017a 0xbdc1a34b3f8276 0x179c0c485789683 0x2d1628d854c9687)) (q (w 0x19744994b478282 0x2d262b085789267 0x2d2e06a806d01e5 0x12fa4f7c23d13dd) (w 0x34438c4b4d8912 0x2d3e5758b2481a3 0x26f25a8c44f0c41 0x26f60d7860f142a)))) (q (q (q (w 0x15c450ac1fd0e45 0x1b7636e871496a7 0x1ae25aac3950799 0x233435886af13de) (w 0x2d5e1b4857093df 0x2d66153822d0365 0x226a5adc4770c49 0xda424e4b5d817a)) (q (w 0x34607080d096bf 0xee2070c4770ab1 0xa0438d4b618ac2 0x143a5b1c2a5053e) (w 0x146c4b34b658a32 0x1fdc1be87e696cf 0x2dae1d2859896d3 0xa925b6c5b10ae1))) (q (q (w 0x18043554b6f830a 0x4f443f4b718ce2 0x14e43584b7384a2 0x341a84b758c0e) (w 0xb6c14a4b778026 0x53c0834b79818a 0xd542da83ca820f 0x5bc5b64b7b86a6)) (q (w 0x2db632d835906a6 0x23d25bec58b0ff5 0x1e407c4b7f84da 0x222e33b888a9703) (w 0x1faa5c1c37d094d 0x2bcc57a4b858936 0x1a1c17c869895eb 0x110425f4b878be2))))) (q (q (q (q (w 0x56407b4b89897a 0x12fc22085409717 0x2e3e03980f2971b 0x152a5c8c41d094d) (w 0x94419d4b938282 0x2e5e1d884ba972b 0xa525ccc1410675 0x19c0ea4b9b817a)) (q (w 0x2e7e1d58416973b 0x12f25d0c44f0a8d 0xf925d1c6410c96 0x2bfa5d2c46b06f2) (w 0x9b43124ba789f2 0x2eae119861a9753 0x33414084910175 0x130446c8010975b))) (q (q (w 0x2ebe03c83ec91b3 0x2b625bbc01116ed 0x1ffc5bb4ad98bc6 0x2ec6117862096ef) (w 0x22fa5d9c535172d 0x2e9446c48bf80e2 0x3d246cc0690756 0x12345c14ba5817a)) (q (w 0x2ede2b0857a976b 0x2ee61a983550795 0x2dda5ddc26b069d 0x1e725dec5310a6a) (w 0x10f43584bbf8b92 0x1c41f24bc18876 0x2f160ac85589787 0xd425e3c48f0979)))) (q (q (q (w 0x12444454bc9819e 0x2f2606e8bc89797 0x27125e6c0791015 0x188a5e7c6870602) (w 0x182c30e4bd188c2 0x2f560da85ca97a7 0xf925ebc1470671 0x2f6625d80690876)) (q (w 0xd425edc0690801 0xce25eec06700de 0x2f6c1f44bdf8282 0x1ffc55f8b771306) (w 0x2f8624e87ea97b7 0xa1405d80bd019e 0x12f456684e906a2 0x19ec1a98bdb091e))) (q (q (w 0x2f6e23683ec89d3 0x222c3dc44e989d2 0x1a41a882850922 0x2f82274c4e900f2) (w 0x1c407c80bd01ba 0x2e12274c35309d2 0x258407d47b981be 0x12f42888bbd0fe6)) (q (w 0x2e16227867b091e 0x2ddc21c843b0975 0x2043b14b85970a 0x2dec02e8a290e8a) (w 0x19640c6879d0f6e 0x15ec3f58351030e 0x122424883b1088a 0xd5c25e84bb0c9e)))))) (q (q (q (q (q (w 0x13a43f3867b06a6 0x15dc2f188048103 0x20422084bf0c9e 0xa0c46140818cf6) (w 0x74c0ea82ad054e 0x16d43fd879d0352 0x12f2514c7ff0b56 0x2045bb848f09c2)) (q (w 0x2012040c67b170a 0x193c2bb4b858a02 0x2f8647d849a977b 0x1fac32c835306ae) (w 0xd42040c081170a 0xa14026857b004e 0x2f8e15582a70ca2 0x2f745f2c2850559))) (q (q (w 0x16d43fd879d0352 0x15c5dc8be78b56 0x19ec27487e70102 0x13a623b83ec8103) (w 0x12aa5f4c51b0fe5 0xd5c1aa8beb8a36 0x1fbc5f7c66917db 0x1f9a5f9c08117e3)) (q (w 0x2fcc3f94b7b96f6 0x1edc16d833897e7 0x4b424d87eb01be 0x1f3c3b184b10956) (w 0x4d40ac8151017a 0xd5c1aa80fb01f2 0x2043f7866906a6 0x2e9c3b14bf597e6)))) (q (q (q (w 0xc2c092833905b6 0x20225d3c67517c6 0x12c45f98ba70a5a 0x1fbc1aa86690956) (w 0x2065fa83570102 0xd4c1ab80bd0f71 0x1e7412887448f73 0x61409a8157067a)) (q (w 0xa7c15080f705a2 0x2043db827d0f72 0x1a45bd408197e6 0x33c5ee83510f3a) (w 0x26bc05e849b0fd6 0x2043e7815901ee 0x15c5f9835306ae 0x19e43fd408197ea))) (q (q (w 0x2e9e0d481d296f7 0x3ea5dac0cf1769 0x1a5c5de4bdd80d2 0x9f406f829f139a) (w 0x196c40287eb0f6e 0x2f82040c0810cb2 0xd4c1ab8bb900ae 0x11045bb4bbd8cb2)) (q (w 0x2e1425f84bd09c2 0x1faa5c2c67b0912 0x2042d18b85177a 0x3e41ed8b2e970b) (w 0x126c2c780bd032e 0xd4c1ab83550cb2 0x199c33d85a306b2 0xd425dec5b90ff6))))) (q (q (q (q (w 0x2ed42538acd01ba 0x1f9c5de87eb0912 0x2025c2c081170a 0x2fa42554bbd8b86) (w 0x17407d874502ae 0xd5c1aa8bb900ae 0x168c2e2879d0cd2 0x1fbc5de87e70102)) (q (w 0x135c3f34081970a 0x1ffc466855e970b 0x2f861078576977b 0x2f845f1c5e70afd) (w 0x19944048561177a 0x1fec2db86670ff6 0x2f9c5144bbd8cce 0xd5429684aa9453))) (q (q (w 0x196453c4be186ae 0x2f9e33d82b094f3 0x1fba5f4c2250bfd 0x134c26487f317da) (w 0x2ef40408a790fd6 0x2ef6146863e8103 0x25ca5f6cb6d0f39 0x2fbc3f78bf38992)) (q (w 0x13c59680fa97eb 0x12fc2888bf51792 0x19ec2648489097a 0xa9a5f7cbef0fde) (w 0x1e45f64bf58646 0x2bfe32b8afe97db 0x16c43fd81a90f39 0x29e43f54bf78b4a)))) (q (q (q (w 0x1fdc5f78afe94f3 0x11dc5d74aff8102 0x16bc2d887e70f3a 0x2bfc3f980810fee) (w 0x2045f687f6975f 0x2ee404d8b0297db 0x1f3c3a28763127a 0x4d40ac815702a2)) (q (w 0x2fbe3f38aff0fe6 0x2bfc3f98bed09d1 0x2ee402b80fa97f3 0x2fe43f38bfb97de) (w 0x194c1554bf9975e 0x15c53080f297fb 0x1f9c2d78bb917de 0xd5c26984d70fd6))) (q (q (w 0x195c57f87f306a6 0x2fea3f5c0810fee 0x1fac5fc85a3077e 0x24f41288bbe94c3) (w 0x5443e787450ec6 0x3ec09a815902ae 0x2fe457f87f317da 0x29843f347eb8fd6)) (q (w 0x168c5d747eb8fd6 0x2ebe0d482ac94c3 0x29825dcc0df0541 0x2043fb85af170a) (w 0x15c2530caff0fe6 0xd641a987b91602 0x9f404087f70cae 0x20653087eb0f6e))))))) (q (q (q (q (q (q (w 0x1ee6014803301f1 0x12844fe8a271011 0x1f3c3b180e705b6 0x3ec09a815902a2) (w 0x3c04087b90f6e 0x1340278b2e8943 0x94449e47eb8cf6 0x2bfe1fe854094c3)) (q (w 0x1fca4b5c67b12d5 0x2c0626984c917e2 0x1fac1ea815500f5 0xf563dc80f901ee) (w 0x2c0a5c2c1591365 0x5543f9874508b2 0x16ac5bd8a288e8b 0x4e45164a298b46))) (q (q (w 0x28b42818762945b 0x2dee27b88049607 0x2df25dfc6690955 0x1fbc2fb860d0cd2) (w 0x144418588750d6a 0x51c16d854b0672 0x127c2818b770ec6 0x19d4343850109e2)) (q (w 0x1fcc040835906aa 0x127e4028b0116f6 0x201424f8b031011 0x243c33d87ee893f) (w 0x226c500880913f6 0x127c3db827d01be 0x1ffc1aa8b7b0fe6 0x2a4a24fc32d06ae)))) (q (q (q (w 0x13c45bb476381be 0x12f425f8b910882 0x201433d84c90912 0x12843a287e69603) (w 0x2f243f583ab01f6 0x132424484bf1602 0x19945f087ef0cf6 0x201424f87cf0ec6)) (q (w 0x19d41918b248943 0x127c3e784a11012 0x167a24fc8050ffe 0x1fec3ce8651118a) (w 0x2fdc2d285b1055a 0x1f9c1be837f0fee 0x127c2d180811452 0x28a42d28b688943))) (q (q (w 0x20425086790ff6 0xa82040ca79093e 0x334150449f84fa 0x1e407d44a1830a) (w 0x3e23f3c4d70e8b 0x54407947f7979a 0x28a629b86aa8ff7 0x67a53cc539156d)) (q (w 0x50419e4ab78dc6 0x2c0e0c2849e9603 0x4400680130e49 0x36c3924b699052) (w 0xecc57c4b77819a 0x2be633b84bb097a 0x2dee0c2827f0539 0x75244fc255113d))))) (q (q (q (q (w 0xaa25bec1a504ae 0x13c1de4bc98cf2 0x2f361f183ed0886 0x129601984a50719) (w 0x16825f0c6710b31 0x63a5f6c6010ce2 0xc043b04bef806a 0x163c112819c97e3)) (q (w 0x15845094bf78b16 0x30406386c497f3 0x123406986c697f7 0x2c464668b1097ff) (w 0x300601880250399 0x2c123fec7fd0529 0x3f2582c673091e 0x1532601c07909aa))) (q (q (w 0x226a602c459027e 0x1d426c4c0781b6 0x12ea604c0f301ee 0x16ec5fc4c0b899a) (w 0x275432689b097f3 0x19d4191834b05ce 0x10ae21583a09363 0x16943bd8b030f19)) (q (w 0x36c4f549d58b5a 0x2d765ae8498981b 0x5940b0866f1369 0x303e29a83b8936b) (w 0xce251ac0e51469 0x14dc6054c118272 0x5940af8b569827 0xd8c4e98788982b)))) (q (q (q (w 0x30542b889b50f0e 0x1e343c2878f0cae 0x57c2e285c90b7e 0x127260bc5a302ca) (w 0x1e2433d89fb017a 0x1e3c2c789b5078a 0x5942e185b70f0a 0x5840df832d0d36)) (q (w 0x1dec2d1866502be 0x1c443654c19982e 0x3054209805f0bc2 0x1b2e3c68a710ae2) (w 0x297c0df82511832 0x57c002800302c2 0x305c3bd81db02ca 0x219a388c5a30cb2))) (q (q (w 0x1e24556830b0a42 0x2a4c05e88730932 0x1e5432c87110efe 0x51c1688a268e23) (w 0x37c3ad877f053e 0x1c443c388c90ec6 0x2aea388c79504fa 0x281c4f882ff138a)) (q (w 0x2326343827d0f26 0x305c3ca87110f2e 0x1e4c0ac8b148e23 0x29c6388878b0f2a) (w 0x2aee3c78b090c41 0x57c00280030d95 0x2aea001c1db02ca 0x196400185e30b6e)))))) (q (q (q (q (q (w 0x1cf423d84f70f0e 0x297c0df824304a2 0x58446487970cca 0x1e542d1816502be) (w 0x29c43bf87110f16 0x36c51b4003836a 0xc60b877a800b 0x76e09c8a268007)) (q (w 0x196443946cb85a2 0x2f406f87870e23 0x1e2a464c67b0f12 0x135c09a844f111a) (w 0x1e43fb80f307ce 0x163c1b18785071e 0x57c0b08571136a 0x198c001827d02ca))) (q (q (w 0x19ec3c486750f2e 0x195c33c878f13aa 0xf9e4648b030f1a 0x28040f7831d13f5) (w 0x27cc3c9849f02fa 0x1c4a446c3e7055e 0x2234464c0cd01b6 0x9f41f382ad034e)) (q (w 0x2236549879487cf 0x2ac30f802d084d 0x1cf40798479029a 0x26d412880570f0a) (w 0x22343bf8a5f037e 0x58411c8237045a 0xf9c3bd800302be 0x1e2413e82a103ca)))) (q (q (q (w 0x19e43c789d50cf6 0x231c608875a805b 0xc2c190877f0f2a 0xa7c168802d054e) (w 0x135443b402d84fa 0xb601689f2846f 0x27ca4eac4770c3d 0xe3c02a4a718cf2)) (q (w 0x8ec0df858f00ae 0x33406d8713054e 0xb40b2815f02c2 0x29c43c785ad0cce) (w 0x2322538c3e70ef6 0xb60168a71035a 0x1e143c683a913b5 0x1e1a538c5b50b62))) (q (q (w 0x222632c87951112 0xde4248891f0025 0x178c2bc85770e36 0x6c42cc86030f2a) (w 0x19e43c98a710752 0x1e3c2d8878d0ac2 0x29c62da87850b5a 0x1e1c55dc481092d)) (q (w 0x178c2bb836306fa 0x9f453887890f2a 0x1e342b080031112 0x1e142d6878f0b62) (w 0x22261f3877b0b6a 0x1e2a538c52112cd 0x28143cb8a71170a 0xb60168793128e))))) (q (q (q (q (w 0x2c2623d8157015d 0x120c1e2840f08b5 0x51c24c849d0a9e 0x94439e8b090f16) (w 0x163421a802d0efe 0x1e3c32c86670b1e 0x6c402887870eb6 0x2f446480df01ae)) (q (w 0x90c3c8878102ca 0x5840df805714be 0xf9c3bd888902be 0xa7a3c0c27d055a) (w 0x5543bf833905a2 0x22343bf4791826a 0x3cc3c8873d04a2 0x9f4157830b0f02))) (q (q (w 0x5840df805714be 0xf9c3bd888902be 0x12cc016875a8f03 0x11e4311402d84fa) (w 0xb43bf82510e7a 0x26d42c687850bee 0x19ec33c87890f1e 0xc0b287810cc6)) (q (w 0x22240b08a5f0486 0x2a82001c3e70ef6 0x280c3c7402d8ac2 0xf9e0b0838f0752) (w 0x3ea2a9c55301ed 0x17a444946638fd6 0x1e4632982a08f03 0x3400880130e25)))) (q (q (q (w 0x22360c489489113 0x232624484c71705 0x297e3008671129d 0x2c262fb85110d61) (w 0x6fa5c2c41f0711 0x17941c44c1780ae 0x300a60cc5790af6 0x282a601c15901be)) (q (w 0xb945bd4a0b891a 0x30761e085469837 0x277c4a3831f133d 0x19c079499f966e) (w 0x1bc142871293bf 0x277c0798b37855a 0x12a41dd86790352 0x26d21ddc9df077e))) (q (q (w 0x181c5e849b58b56 0x1bc0bf81d697a3 0x68444f871303de 0xa9c1428283034e) (w 0x307e1918793116e 0x3052610c2830551 0xc3be86610b5e 0x1264062875a9847)) (q (w 0xc3be866109fe 0x25b626b896c984b 0x30962408c250f29 0xeec3c78bf90f19) (w 0x3ca1ddc9b51846 0xeee1dd878500f2 0x3dc079807909b1 0x15dc1f080f6936b))))))))) (q (q (q (q (q (q (q (q (w 0x1e143c785e30ac2 0x16c42da85ad0f1a 0x58402b81bf0b46 0xeec3bd80f302be) (w 0x4d458543bb8f2a 0x57c0b1829687c3 0x2f4613c0030efa 0x30943c583e10776)) (q (w 0xeee001877d0cc2 0xa5c06284ff0eb5 0x1df4330815f02c6 0x140c3ad43e18006) (w 0xb441494c2585b6 0xc612877c9853 0x30ae3048a0e984b 0x17ac3bf831f1649))) (q (q (w 0x1e4c33a8893184a 0x2cb44d94c2d85a2 0x1dfa617c2d10f26 0x1e5c28c8c2f184a) (w 0x1e541dd8787185a 0x196c0af81630526 0x1e2a612c0030efa 0x1e1c3ca8c2509ee)) (q (w 0x14642a543bb8776 0x30b633f863e984b 0x6a40ea8b9d166d 0x2cde13685bf0cf2) (w 0x1e121eac3d5097d 0xeec3c48c1507ce 0xf9e001877d0cb6 0x280a444c7931111)))) (q (q (q (w 0xf843c34b9d8b4a 0x10f430843e189ee 0x17ac60ac61d0c4a 0x1e4c190831d03de) (w 0xa9c0d08a0e9863 0x9b460f8c310692 0x15c47d4c1f8f26 0x1dec2d68a83052e)) (q (w 0x57c0b1878f183e 0x23ee001877d0cb6 0x1e1c24483d5094d 0xc3be80bd018a) (w 0xa5c1dd87890cf6 0x53c3ad88fb166e 0x57c3c98163162a 0xa5e001877d0cb6))) (q (q (w 0x196c61380bd01ed 0x25521eac0030efa 0x1e143898c050922 0x3e43f5807900de) (w 0xcec39e82510ef6 0x1d6c1ea8135029a 0xa4c1f082db0f16 0x57c0b18c27017a)) (q (w 0x19ec001877d0cb6 0xa5c3bf83bb0f12 0x17a4614889287ab 0x58c29e853b1112) (w 0x196c1dd878902be 0x1e5a1f0c0030efa 0xf541f08713862a 0x1c4a1f0c2970efe))))) (q (q (q (q (w 0xa5c3bf830b14c6 0xeec3c483e107aa 0xf5601a8388852f 0x19242bc85770a0a) (w 0x1d6c14982d1138a 0x1e342f18c27018a 0x133c3c387851846 0x57c0b182970992)) (q (w 0x1df432d83bb0f12 0x133c44542978006 0x1c4e2488a3a87c3 0xf9c3c68c291389) (w 0x12ec32584890f0e 0x57c0b1867b097a 0x1df432d83bb0f12 0xf9e14b85a30006))) (q (q (w 0x1cf61dd867b0f11 0x199c3cb87070f1d 0x26e43c747078cca 0x1e344e285b70c96) (w 0x5841498c2305a2 0x196c0b2815f02c6 0xa5c2d180030efa 0x133c3c2873d0e0e)) (q (w 0xeec3c484c90f0e 0x11ec2ac416187ce 0x14445c9416582ae 0x1dfa1f3c161052f) (w 0x58428883e7185e 0x196c0af87950526 0xe0b180030efa 0x14d429884fb1111)))) (q (q (q (w 0x1e540b080030f16 0x102a001c3bb0f12 0x1074252415f86b2 0x58e06f8b7682c3) (w 0x2f2a1acc4d51769 0x134440343bb899e 0x102e26b87f087cf 0x2a8a252c5a51555)) (q (w 0x19ec5a647078b4a 0x1d6e26b88be8e7b 0x2df23bdc67b1155 0x1a1c50d477d8b7e) (w 0x1e162d28a8a8eff 0x9223c3c67b165d 0x133c46c4249827a 0x1e2e3308a528f13))) (q (q (w 0x2b423c6c675159d 0x197448b478f8ce2 0x1e5632e8ab08f27 0x25e23cbc6791379) (w 0x53c4d847f18cde 0x222633a89ee900f 0x16762ce86430b41 0x2a250c2810941)) (q (w 0xffc3c7400b891a 0x1e3e19487968b43 0x1e5e1f4803315dd 0x22ae2d685b11091) (w 0x15c245fc17d1531 0x23662ae816f0cbe 0x2ce247dc01315c1 0x169446c49179386)))))) (q (q (q (q (q (w 0x19fc5de849a92ab 0x6401f8723120e 0xf241e5841103fa 0x15742b68571173a) (w 0x6600186670b4a 0x17fa208c65b0529 0xc38049798e5a 0x17ac13486248e03)) (q (w 0x26e627f87609363 0xe2a1eac41d07a9 0xe2e5c880350ae6 0x15742b9c3950b15) (w 0x27be4258aa8937b 0x286e34386750ca9 0x28ee29b84cd02c9 0x294e31c86270931))) (q (q (w 0x74a313c6270fa1 0x1eca3e8c067034e 0x240734a838b62 0x123c2614a8b801e) (w 0x1b440644aa38ce6 0x5ea368c0030d6e 0x36c5954aa983e6 0x2ac606680f69557)) (q (w 0x2b3e06f8b3b1771 0x2b46269815901f9 0x73251ac27d1469 0x101c2854ae18472) (w 0x146c41d4aef87f6 0xbd442d4b2f8a42 0x2bbc0d182a6966f 0x2cdc4a382f305ea)))) (q (q (q (w 0x37c0798341146a 0x251e27281088347 0xb940d18b3797fe 0x2cdc57741a385e6) (w 0xb9417981a300ce 0x37c4608a3505ea 0x28d6597854a8347 0x1cea465c3211195)) (q (w 0x1782577c13b027e 0x18a42b8856d03fa 0x4c3a346298c72 0x2cde3aa8011001a) (w 0x2ce633985370985 0x2e0698a230015 0x12ea511c0530975 0xea44bf4b3b809e))) (q (q (w 0x1c3c1d04b778cee 0x2656001899496fb 0x2422400c0031001 0xc35b49098006) (w 0x1e00180068d6f 0x241a35dc0030d75 0xc36249078006 0x1af600186bc8d8b)) (q (w 0x1bba361c0030d85 0xc37846ef8006 0x1bb600186ec8de3 0x78a360c0030d81) (w 0xc54641e38006 0x229e00188a6951b 0xdca562c0031589 0xc54d43738006))))) (q (q (q (q (w 0x1ff600187fc9537 0x14fa001c00317f5 0x18c44a64bb589c2 0x19c0d381d48c63) (w 0x2ef618a8bde929b 0x2e325e5c4e10a81 0x2440994b8d89e2 0x2ffe43682ac97f7)) (q (w 0x307e418816f0f49 0x308e40d84590ead 0x23642b784130bc1 0x309e0b7865f0aba) (w 0x30a610782030c3d 0x1e0a364c6b70d91 0x210c009800d0022 0x17a4236861a985f))) (q (q (w 0x30ce36283f69863 0x124461ac67b0979 0x30e62f18624986f 0x30ee34c86890a0d) (w 0x1672615cc2b129d 0x2cec07a4c3d9282 0x194c32282aa987f 0x14a41c884aa9883)) (q (w 0xc0af45298cca 0xc12621c395072e 0xa4a0f5c1e503d6 0x23da622c65b02e6) (w 0x2d436848f7899e 0x28940d0891c988f 0x19845bc491d854e 0x31261b28c3296f3)))) (q (q (q (w 0x1eba5d7c679175d 0x31362d88c4b84da 0x175c2ec84770c35 0x175c2ee8698989f) (w 0xcfc629c85b18a3 0x315e191885e98ab 0x291a62cc04f076d 0x1740e14a478cf2)) (q (w 0x31760b781c298b7 0x292a62fc0b90dfd 0x14fc5734c618c8e 0x312a631c409080a) (w 0x14846174c4b8b5a 0x90c62d881898cb 0x10242028271166e 0x176c2bc816707fe))) (q (q (w 0x5142a74c5b8bae 0xffc2028c2f0eea 0xf741ef88ef0812 0x2fbc2278c5b189e) (w 0x7a42bb85790c36 0x1ebc2ed85d70bb2 0x10242028271166e 0x59c4c643dd87fe)) (q (w 0x176c2eb81c3079e 0x26360cb82a691df 0x170c40c805d0382 0x1ebc62a824307ba) (w 0x10242028271166e 0x151a1eecc4b07fe 0xf744254c4b8a42 0x313e33a86ac87bb))))))) (q (q (q (q (q (q (w 0x216a62dc38f1739 0x262c6304c679532 0x9f41558c670322 0x159462a81ed03d2) (w 0x8dc5674c6187ba 0x90c4c681bc846f 0xf740b785a918aa 0xf7663087c90f5e)) (q (w 0xf724c6c0dd15a1 0x19ec32a43dd84da 0x9f42ed85dd0912 0x2b4660181a2959f) (w 0x2df2601c6710d59 0x262c6284b7d8d8a 0x3172630c85b03da 0x16dc40c89ef00ba))) (q (q (w 0x10141ff85a30b7a 0x15e44254c5d8812 0x15da633c16702de 0x7a4634c57917de) (w 0x166a0f4c5db0bae 0x214c2ec85db0cf2 0x319c0de4c6b87ba 0x175c1218c6b032e)) (q (w 0x319e2ed826d0f5e 0x319c62681e91095 0x2cda0f4c28904da 0xffc121827118ba) (w 0xf744298409080a 0x3ca0f4c7af03d2 0x22f437f4b3781aa 0x7a613681e88dff)))) (q (q (q (w 0xf744298c5513ed 0x21fa0f4c1e90f92 0x33c07c43dd8272 0x313618a8336917b) (w 0xd7262ac2431205 0x53407a80d50196 0x314e1688c5298cf 0x291e2ed85d9148d)) (q (w 0x311246fc8df0979 0xa3c24e4c4585b2 0x31b613e82ac98d7 0x31be0fc81ff0add) (w 0x17642ee86731451 0xb4c16c86f09453 0x31ce03a83ea98e3 0x31ca63ac6c50e1d))) (q (q (w 0xda446c4c73899e 0x17e364805e91b3 0x17642ee830b189d 0x12045d284988d93) (w 0x313e1688698974b 0x90c2eb85dd066e 0x216c0f487e10d92 0x237e33d88de8d93)) (q (w 0x2c6e25f8b1b01e9 0x19643e48acf1051 0x314c6264acf8cb6 0x217c0f487e10486) (w 0x4f419e41e98d92 0x31de02984be8d93 0x1dd263cc0530771 0x36407b4c7b85e6))))) (q (q (q (q (w 0x31fe23f849898fb 0x1292640c2d10529 0x2c1c2b64c83832e 0x17e434f4b078ae2) (w 0xdc42b84c858a3a 0xe745ce417182e2 0x742b8439d8336 0x2ace1878ab2990f)) (q (w 0x318a08ec11d09bd 0x21ba631c85f0cea 0x15f2437c5d90bba 0xce2644c5db0bae) (w 0xc3c3774c8b8616 0x50c19c4c8d8626 0x11ec1688755191f 0x175c2ec862118a2))) (q (q (w 0xc5427f877503d2 0x3246630885b0fc2 0x31741e6839510a5 0x20643aa825100ba) (w 0x1884227847708f6 0x7a42eb85d90c3a 0x26dc2c480189927 0x157429483690ae6)) (q (w 0x212c40c848110a6 0x171423b88290b7e 0x187431084f70f5e 0x175c2e685d91926) (w 0x1f2432d81e90ffe 0x1f8442d86651922 0x23bc2e540199086 0x1ebc1288c5d00ba)))) (q (q (q (w 0x317c58e45cd9032 0x3ec4d780f70fd6 0x16fc2ab867b099a 0x11dc23d87550b9a) (w 0x176430e8621089e 0x1f243f081e90bae 0x210c00c88371922 0x39c248895a8033)) (q (w 0x133433d89af01ee 0x23d43ba8963106e 0x1f240f485db0bba 0x13dc41481591922) (w 0x66421801910b6 0x216c2ec85511209 0x21ba2a8c85f0cea 0x120424c80bd0aa6))) (q (q (w 0x216c27b88290cb2 0x6442f88430aa2 0x4b409283388aa3 0x173623d86208aa7) (w 0x217c2a88a29106d 0x206200cc8430032 0x17642da855193aa 0x168c42181e90bae)) (q (w 0x16ac2a847ff8032 0x210c0f485d70bb2 0x214a2a8c0190b46 0x1ffc3d78551148e) (w 0x2e4a00cc0190b46 0x1ffe00c85518a32 0x210e2a684590ea9 0x16323ffc7ff10bd)))))) (q (q (q (q (q (w 0x1741e6486f8c66 0x256e5a8854c91df 0x23d42278b3f0ee9 0x175c2ec885b0c42) (w 0x6442f851903d2 0x318a3bac7ff0fc2 0x15143ba869b0952 0x2f7c00c47758032)) (q (w 0x6f413a8abc8fff 0x37407c49d58526 0x217c5de80189453 0x17642ee86ad0fc2) (w 0xc2c3ba88370cf6 0x17743ff87e08bbb 0x133c1e984be8bbb 0x1324014838887a7))) (q (q (w 0xffe1ff80f701e6 0xffc09a81551085 0x15f42bc83d31032 0x2f40b3816f1096) (w 0x176c2eb82950526 0x17743ba88370032 0x2ab415587c904ea 0x20dc567867b1882)) (q (w 0xd1a1e9c7af0eea 0x7a409a814518f6 0x175c2ec895b0032 0x1d522ecc01903d2) (w 0x4d400c88f7027e 0x1ffe18583d28fc3 0x1d540aa898b068d 0xc2c0f481ed0bb2)))) (q (q (q (w 0x2cb407941ed8bba 0x1bfc0378295017a 0xa9c15581a704ea 0x20dc18580190cf6) (w 0x1f2432d87ff0eea 0x30143aa41ed83da 0x1f84079881900e6 0xd1e05e8019026a)) (q (w 0x2e3a2ecc4cf1701 0x11643f0c75502aa 0xd1c2a685d91032 0x212a1a3c0bd0032) (w 0x133c2e384bf18b6 0x210e63085dc8fff 0xffa523cb2d0031 0x31421ffc0f7099e))) (q (q (w 0x212c64483ff0682 0xa4c05e816702de 0x217c42d8631052a 0x1dd441b83d30646) (w 0x1ebc32d81ed0bba 0xaaa1e9c8430f92 0xffe13a863118ae 0x176440c8c050fc1)) (q (w 0x212c5af88188f5f 0x75c2be88290ffe 0x214c037803301ba 0x65c0d381a90dfe) (w 0x176c2eb82a71882 0x3ea2ebc67b03d2 0x176e2678079148e 0x29c261802b0e25))))) (q (q (q (q (w 0x7340d4897718f2 0x30143aa815500e6 0xc8c2a085db1032 0x7a420484050bae) (w 0x1ebc33d80190a8a 0x641a3829902ce 0x20dc33d83ff0cb6 0x210c3e481ed0eea)) (q (w 0x2b320f4c5dd07a6 0x189c49241ed899e 0x7a214cc16f06d2 0x17140ca41e998a6) (w 0xf4e03780f2868f 0x1d121ffc36b0939 0x53c63e4405899e 0x175e1b488848813))) (q (q (w 0x7a4288852115cd 0x5245ca40198032 0x20dc33d801883d3 0x18f449140198eea) (w 0x31c35e45db96f2 0x10402481c08bbb 0xb7464643a18742 0x11c6234627867a)) (q (w 0x120433488650956 0x840e146ff8102 0x1d5663a842a8e27 0x125a15ec2bd09bd) (w 0x1ba431f477586de 0x17fa0f0c5d503c2 0x6dc4c78b9d086a 0x1ca439886eb0f0a)))) (q (q (q (w 0x10ac25546e9950e 0x7862e981e08dd7 0x2fc23d7c7950a9d 0xaf413d47c985ea) (w 0x8640cf42bd8c6e 0x6fa3f0c1bf0386 0x7640cf47ff8092 0x1f84554817b0382)) (q (w 0x1b9e37387e09033 0x1b0c37086df1031 0x2aa40e048298d76 0x19d442b4837837e) (w 0xcea421c2ad0cf2 0x189e54f8ac50c4e 0x1a92425c2db0521 0x4c3cf45898b12))) (q (q (w 0x63a429c00d0022 0x764170485b8406 0x217e00c8a0083b3 0x22162de847707c5) (w 0x1a4399492589ae 0x178c2e18624948f 0x231e06b88c6957b 0x16243ee4acf8ec2)) (q (w 0xa9c156830b0cf2 0x57a573c19704fa 0x57e0df85870dce 0xe461b583911865) (w 0x1f8a373c2f5069d 0x2adc3764acf959e 0x2cfe32882b0956f 0x1c4a5a8c8c70ef1)))))))) (q (q (q (q (q (q (q (w 0x2b3c3da401b8036 0x2b3e19182aa8e27 0x21825c7c6590931 0x644fa4bf1940a) (w 0x31460d8859e93eb 0x190433e8aaf0555 0xc7419081ee955f 0x70a629c0190556)) (q (w 0x162262bc017003a 0x1bb437187e1062a 0x315c0df82450496 0x16260238017003a) (w 0x18fa62dc27d11c5 0x189a62ec5d50ba6 0x2b9c60b46278272 0x1f741ca888f01f2))) (q (q (w 0x27ec150867902ce 0x784313869b04fa 0x11c00386c30512 0x2b9e04086690956) (w 0x15c1e2888f1749 0x19a42558659092e 0x2f45734ba58902 0x125c00f8c47016a)) (q (w 0x120425580470102 0x19a4144871110ca 0x91c3764ae78cb2 0x1b9e0ac86e6848f) (w 0x2b9c38880bd1525 0x1f841ca881a982f 0x1aca630c1b718bf 0x15c63088370aca)))) (q (q (q (w 0x56407b80f309ae 0x12ac0238659092e 0x211443284810cd2 0x70c0b3849e98c3) (w 0x21140ac80f300ae 0x1aec370828918c2 0x12ac02386c30dbe 0x20443284810cd2)) (q (w 0x125c00f8ae7182e 0x120432c8865016a 0xa42573c711017a 0x1bb260bc16905b2) (w 0xa3c16c81bd044a 0x2b1418a83370d4a 0x31c06086bd0d86 0x1b0c3134c618102))) (q (q (w 0x11c0408589188e 0x1f1c3da8a9f016a 0x19a42558ae70e22 0xc5a2c4c8650902) (w 0x19fc1fb43178d02 0x189e35286a3086a 0x3182351c0c51371 0x2a743518c47953e)) (q (w 0x120433484ab008e 0x30b2351c71110ca 0xda41b283911886 0x1f62616c0c10902) (w 0x2a7438886a3188e 0x19a425580470b12 0x20a22c4c8650902 0x125c351c01f06d2))))) (q (q (q (q (w 0x135c02b87bb072a 0x20432c80f701e6 0x120433484ab008e 0x20a643280b5017a) (w 0x135c23b85c307c5 0x1f044678828988f 0x16241968ae70e22 0x26ce00c89b29053)) (q (w 0x5640794c6382b2 0x31ee00c8b1498eb 0xe543f04c7d82b2 0x28402f4c89878a) (w 0x324663e8588991b 0x3143b688d71629 0x324400c832d0e22 0x1f2a2c4c5891052))) (q (q (w 0x1f8a414c58915ce 0x11c42c831718c2 0x206c616849695cf 0x21140ac80f709ae) (w 0xa3404080bd0902 0x2b9c02388590cb2 0x120443284ab0e22 0x15c62f4b158cd2)) (q (w 0x56407b80f309ae 0x1b845738b15108a 0x2f406380c10d76 0x12ac02380810e22) (w 0x20a433488650902 0x7c24b45898b12 0x19644b386ff1053 0x1624573c7110902)))) (q (q (q (w 0x48c2078626962b 0x125c2a5854718bf 0x2a7404087110006 0x19a432c84ab008e) (w 0x162458a88650902 0x18042b08be08b13 0x17c0e14b158b6e 0x1b8456282491912)) (q (w 0x1af435d86c30dda 0x2b3a630c0470102 0x4f419a4c918cea 0x1bb40e0831100be) (w 0x20436186bd158a 0xac2649c0811212 0x22445c54c958cea 0x2c4264bc7e5108e))) (q (q (w 0x644664b118032 0x91a64ccc95119b 0x201c3ef4247849a 0x93600c885d0ee6) (w 0x326e41e84ff0edd 0x327640884ff0ecd 0x327e2f185c30afd 0xa2c56282011925)) (q (w 0x328604086c304ee 0x2e924dcc9b90fb1 0x1d825d2cc950646 0x9d41918ba511ae) (w 0x70c32c829313aa 0x2e9633a81bd032e 0x91c10c805f037d 0x325604086bd0dda)))))) (q (q (q (q (q (w 0x77c15c8a81033d 0xc3418886ec9503 0x88c02f81c09947 0x4343768133011a) (w 0x328c09c833505aa 0x1a8a652c0810d7a 0x1ed2351c395078a 0x223c4424ca798b6)) (q (w 0x32a63ec87d30fba 0x1f0449d89250f89 0xd8c6548a0506c6 0xcdc188819e924b) (w 0x9dc1458ac5037a 0x17fc43782c09953 0x18fc145833c9957 0x6f402f8587027a))) (q (q (w 0xcda656c0810386 0xe446518683158a 0xa341478c5d0c7e 0x310c1b28c8902d2) (w 0x1b8436186bd0902 0x32aa62ec0c70d76 0xce40ef81b70236 0xa3c6518c93066e)) (q (w 0x2d435e8169051a 0xb4c6304c938102 0x32841498c6185b2 0x104c20a8b7d1926) (w 0x317438083ef07e6 0xc39880b5018e 0x32b21f9c0470102 0x18dc13b8ca9158a)))) (q (q (q (w 0x24cc2e78c610526 0x120424b83f302de 0x1b8436186690cb2 0x2d402380c70d76) (w 0x88c09943f38102 0x86c09942238442 0x317611181bd043a 0xc6e62e831b17f5)) (q (w 0x87410d814b0265 0x48c050421d848e 0x70402f808d0456 0x18fc2c2821d0102) (w 0x1a1448486ed0206 0x11c35e86d90daa 0x32340e0408d8102 0xb042c381270236))) (q (q (w 0x8ae02380810c7e 0x27e0a58121013d 0x27c09980a30121 0x18cc15f858d0372) (w 0x1af436c86cf0456 0x77c040804716fa 0x17c2c381c08123 0x4ac15d80a10c7e)) (q (w 0x2df42ff80910246 0x2460ef8081008e 0x28e0ef85ff0b19 0x46e091811b0581) (w 0x27409581270581 0x28c31982530236 0x77c04881b70376 0x32540de408d811a))))) (q (q (q (q (w 0xc6a048c0811212 0x24410082470296 0x1bf413b828b0206 0x1af436c86d50d9e) (w 0x6f204ec24d0102 0x1a140fa863f0b0e 0x25c09940a385c2 0x17c0de80998132)) (q (w 0xadc31f815f0b0e 0x88a08dc2b90566 0x1bb410e81c1013e 0x1fc31f84dd0d06) (w 0x32241c88169051a 0xf141e08c4306ca 0x1b6436680c50902 0x31c35d86e10d7a))) (q (q (w 0x1fe04080b5008e 0x5a4146828f0119 0x2df435e86f30e62 0x23605a8081008e) (w 0x20435e86fb0145 0x23404e82930236 0x103c209841516fa 0x1fc38083ef07e2)) (q (w 0x11c0638003092e 0xfcc1268081016a 0x120433486590956 0x24ca03fc0c510ca) (w 0x7640cf408d8902 0x17c12381bd174a 0x325c0b786fb0fc2 0xfcc126808d017a)))) (q (q (q (w 0x31c35e86bb0dc2 0x11c2c4807f018a 0x1c4443280b50956 0x27624086690102) (w 0x2440ff81f71749 0x2f464b816f0f0a 0x31c1f9824d011a 0x11c2c4807f018a)) (q (w 0x1c4443280b50956 0x24604e84810cd2 0x246c0df809900bd 0xa4c54082b3056e) (w 0x5bc046809104ee 0x31c35d86e100fe 0x1c4405a85890102 0x19a432c84ab008e))) (q (q (w 0x125a03fc8650902 0x120432c808d8d46 0xb5419c40918102 0x1af46528ca3158a) (w 0x26609c80810d86 0x78404c824b14cd 0x20437f80070272 0x19642558047016a)) (q (w 0x20a443284810cd2 0x11c38880b50122 0x120433486590956 0x232048c07f10ca) (w 0x49c088408d8902 0x70402f81370142 0x2df4342863f0b0e 0xfbc1f8840f04f6))))))) (q (q (q (q (q (q (w 0x1c040ee81f903f6 0x1b0c36f86c502f6 0x4ca04cc0470102 0x17c1138229026e) (w 0x2df448481c1131e 0x1af437683f50202 0xe6c492409d8102 0x18fa050c38f013f)) (q (w 0xaf404e80a38d06 0x15a41b780a107ee 0x1b1404c856502d6 0x11c00381e10d86) (w 0x1f0204cc4810102 0x65c6538a0518ea 0x2640e181bd00ae 0x28c3764099992e))) (q (q (w 0x2df41fb8a87057a 0x78436186bd0d8a 0x15a41b7809f000e 0x12040f98aa90aca) (w 0x20436186df071e 0x1a140af863e813b 0x1b1413d824700be 0x1c0f086c30d7a)) (q (w 0x1bcc12940078102 0x57a04fc0810d7a 0xae4099863f012e 0x4dc08882b3056a) (w 0x7740ef80ff013e 0x1c041f88415000e 0x1ba449240078102 0xdbc2b280810d8a)))) (q (q (q (w 0x125c04c809d000e 0x20437f808d192e 0x11c1c780b5017a 0x120433486590956) (w 0x1c442c4882910ca 0x24403f84810cb2 0x1fe34b857c800f 0x12ac32c8c1d092d)) (q (w 0x1f6a046c4810cd2 0x103c2a3409198f6 0x125c05a80c70e02 0x11c04086590932) (w 0x219424086690956 0x1522046c007011a 0x1a8c380813b081e 0x11c00f80b50102))) (q (q (w 0x125c255801f0dfe 0x1204334865910ca 0x2360468711000e 0x1f8204bca930f99) (w 0x275204cc1c30dd2 0x2763f28675119a 0x643bc814f124d 0x27413a8c99013f)) (q (w 0x7c40ff81970526 0x26c3c28c271236 0x17c09f85490856 0x1ca4387816f0132) (w 0x20402386bb0dc2 0x20400189230b12 0x2e3c06380c11726 0x19a42558865008e))))) (q (q (q (q (w 0x1c24b836f1266 0x17e04686590902 0x1bfa04cc98b0549 0x196424b837112ce) (w 0x17c388808d000e 0x25c43040078902 0x210427f877280bf 0x32740b38c9e811b)) (q (w 0xfdc13b83650526 0xcd436286c3158a 0x31c092812d01d2 0x31404683630182) (w 0xe4204bc5250a56 0x22a204dc365072e 0x190c50e89050586 0x170c64f85770416))) (q (q (w 0x6434389c50bc6 0x25c04d84b0813b 0x23406084810a4a 0xb4404e8c9d018a) (w 0x1a1c2888081138a 0x31464d80c506c6 0x25e24084970a36 0xfdc25880e90005)) (q (w 0x30424083650136 0x28626b80e08137 0x26e29585250135 0x544050881b092e) (w 0x1ddc42c85110902 0x146c42240a3818a 0x19a432c80970146 0x25e00387110102)))) (q (q (q (w 0x1de427f8b2f108d 0x1c44062809710c2 0x1ffa04bc0070952 0x38607484b10082) (w 0x14ac29283f70006 0x120424b836f0902 0x19640b785cf0102 0x1c43980ff8cd2)) (q (w 0x1a04bc0970cb2 0x27a04bc0970a5a 0x326c4dc8c9d013a 0x93428880810136) (w 0x2112080c363018a 0x125c04081010146 0x14b4439851b0902 0x28c07f84988147))) (q (q (w 0x12043348007012e 0xc8c52a40978cb2 0x201c3bb40a38cea 0x3fe00c88610fc6) (w 0xa42080c0570381 0x1b12088c16905be 0x1804601411b84f2 0x19d419186ae8243)) (q (w 0x27241e288188247 0x1e3442e41258962 0xdd438286de824f 0xf402283cd106e) (w 0x4219842d0962 0x20dc02284b08257 0x1c0c36f839700b2 0x116000812b0dee)))))) (q (q (q (q (q (w 0x218413e889b1401 0x214a095c0190f96 0x1f3427684fb14f2 0x52e33a80190f82) (w 0x114619415f8f9a 0x49a0bdc5250a56 0x1b9409241278032 0x11438180b50dbe)) (q (w 0x14ac00f817b1462 0x643c640458a4a 0x29b4221861a824b 0x178c2e18477188e) (w 0x213c423881d09da 0x1142068365024a 0x14440408481024e 0x57c1b180bd0256))) (q (q (w 0x2f409584970cd2 0x1ed2022c6590902 0x382051c7cd0146 0x14b4022412b82ce) (w 0x146c3888097000e 0x16dc2bb4045800e 0x5ee2f8818e82bf 0x21e40afc56102bd)) (q (w 0xc7a0dcc7c30f8a 0x640f741bb8032 0x77600c855e83b3 0xbaa0efc0191225) (w 0x6417341e18032 0x7d600c892e83df 0x24320fdc0191341 0x6446142018032)))) (q (q (q (w 0x88e00c8a0e843b 0x281a114c0191215 0x64512422b8032 0x93600c8a42848f) (w 0x2932006c0190019 0x6413242538032 0x4600c801084cb 0x1a9a009c0190025)) (q (w 0x6456f427b8032 0x38e00c80e28517 0x2d3a146c019130d 0x6459242938032) (w 0xad600c8ae48567 0x2baa15bc019133d 0x6458b42b98032 0xaf600c87648577))) (q (q (w 0x2afa15fc019124d 0x6444442df8032 0xb9e00c878885c3 0x23ea175c019113d) (w 0x6461e431b8032 0xdd600c8940863f 0x24721c8c0191855 0x146c00340198032)) (q (w 0x434087812e872f 0x53c0ac876c821b 0x4be006879e821f 0x434258821b0741) (w 0x1af4047839d01d2 0x19a438a88a70e16 0x5c42ae87e0811f 0x3240008017003a))))) (q (q (q (q (w 0x1f02000c6d30dc6 0x28a064c8451526 0x14b438980ff1526 0x120424c80bd017e) (w 0x1c28880970cb2 0x2643c78854821b 0x28c3e540999526 0x17e02f80990147)) (q (w 0x59c02f849f0f69 0x1c5435e80e1073a 0x1444040852b0a4a 0xdbc086852d0cd2) (w 0x11404b800706e2 0x120432c8499017a 0x17e32c8481092e 0x2cc0a888fd0e65))) (q (q (w 0x626b80010eee 0x2154258838f1109 0x2fc362839d01d2 0x1c541fb8b230002) (w 0x149413e867509ae 0x2114430881b0a56 0x25c00386690f96 0x2f449983970102)) (q (w 0xdbc1b883630932 0x11432c8481092e 0x9f444d82e08003 0x126405e80070a22) (w 0x1af204cc4810cb2 0x9f405f82a10256 0x149438a809916a2 0x1c04086690a56)))) (q (q (q (w 0xdbc1b88499017a 0x11432c8481092e 0xb5404740998002 0x94405f833505ba) (w 0x55c0a887410ebe 0xc2c23b8559026a 0x14ac29284d714aa 0x1f043e687bb0cea)) (q (w 0x20404b80010132 0x12641cb80070a22 0x125c1b783711266 0x11432c848100be) (w 0x1cca000c0070a5a 0x4439c40458026 0x49a02fc00d0026 0x25c3e380070a22))) (q (q (w 0x1c296800110b2 0x1e0cb8af68003 0x23e0d485bf17d9 0xd341a782f10375) (w 0x262c0dd834a812f 0x25e04b825504be 0xd341a782f70375 0x1e42e484e88133)) (q (w 0x2fe26b8b808167 0x3a60098011025d 0xd2c1a7825f0375 0x6042f38578821b) (w 0x31408741278b8a 0x17140c08be28257 0x5c64668a1c825f 0xae4457421b8cea)))))))))) (q (q (w 0x34009871885e3 0x6ec175834c85ef 0x43608682f905d2 0x2282178c2f505e1) (w 0xbac4dd433585ea 0xd2e45082e90446 0x2fda1b8c22b1181 0x1cc3a44397950a)) (q (w 0xe862dd8bb68737 0x11600680110089 0xf0616982d90ddd 0x1acc1e2cb3d017d) (w 0x28aa1f7c0010f62 0x125a1f8c4d700f2 0x1964240856507de 0x1f7c51b108a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,57180443811881),(1,15089819494550180372486),(2,12148088965),(3,8818295833249102749797),(5,7969952816526467080339),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,140200484634793),(13,468412297619251205),(17,515044718053547161499015979150),(22,1148544913942175945),(34,138553096519884),(47,1035947774888738918),(63,9335083949869669785764),(64,67),(70,139095402348572),(71,140203236311209),(72,1139536060788539456),(75,1148524019999645856),(76,1148524019664027805),(77,19608263108480400939470256204157460501),(78,9408979014206577254596),(79,139650929770524),(80,123709957939360),(81,999898081778991156),(89,1013428676904648873),(95,123708548391060),(100,1008912429335969844),(104,6678478045741919027240),(112,35667148993257142550298631),(113,959366238379032733),(116,981897982156111924),(127,138546921340956),(128,617050326775963686),(131,981890832444645522),(134,1148557006153785504),(135,106113677393948),(136,238715522013962260),(141,15089733919010300411908),(142,4501428942383385927713),(144,140204511649982),(145,140204511576257),(146,140204712902837),(147,125909249401001),(149,7121168344774156394517),(151,125907236135081),(165,9408978987262099062836),(175,129757876101316),(176,15302434965),(177,99515802632276),(178,123709958062225),(184,140204243140780),(187,10773132750418941878276),(188,10773348923201055662084),(189,76473302878739515617616004),(206,1324083581899038726),(207,1324114368627269638),(209,1008923427472842921),(220,882804489857040436),(221,140200686117036),(236,12483674284),(237,69823350931485),(238,15503704236),(239,139100905914525),(240,103915996954781),(241,1769972931565568044),(244,436884902143926289),(245,864795044384989340),(246,118211594494087),(247,106115557081245),(250,9298230997419579539660),(253,106114684551325),(256,12953493664),(260,139100369068205),(269,17114579116),(270,105015844151461),(273,139101174472878),(276,139100905971886),(277,140204712632501),(283,68916630976875698041798824),(291,17114218668),(292,4362461201),(294,140203236073608),(297,9335079428127093751968),(302,7674633752568625479820),(306,106115489857681),(317,1148553160883183793),(325,1139548157161939118),(326,9408708777335462297748),(328,32988905898004),(329,1148557009710751925),(331,14966071361),(332,3726625148993387438100),(333,900801844728102964),(339,1556646),(343,16510337205),(345,1148557009710751934),(346,12953534641),(347,140200686035104),(348,1148557006153965749),(349,140203236270257),(350,140204712665248),(351,12953321629),(356,9261116804849248575636),(359,1126004373065261210),(367,8043748802220925706372),(368,140202632167596),(371,1031448024156020871),(373,106115355779241),(376,1148557006153883817),(379,8043708269822064246824),(382,382843355278901268),(383,140204712566957),(395,69826907979835),(397,981897982156251301),(399,71939646596761015184359593),(410,1139516820744904864),(419,8596993480850920480900),(421,139101174309024),(424,80273342496835),(428,125908377215123),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(440,140204712566932),(441,25390246441303524251942918),(442,1040433780048076967),(452,954875284611965060),(453,576945348160505239364827390100),(454,1026937276964839556),(456,9408979023550479843517),(459,727944410248868925175312482327),(461,900812843401150480),(462,463926292795170823),(463,12027664488512367419431),(464,1040457421158686884),(467,65289669037080275546341511),(474,1035945575865450695),(475,963883583378350214),(476,1035941177416278150),(477,127008023060627),(478,1035945575865442438),(480,14905446628856040955950),(482,1013420428419063893),(489,92919471177861),(490,116561655931045),(494,69823350833181),(496,127008023134409),(499,1031448024021803144),(503,9297627443042573803605),(504,123708548628649),(507,15053020595190753755202),(509,112709740839044),(511,46734143291397),(512,113809252466820),(514,118210990252192),(515,120406322233476),(516,118761551569053),(517,127008694149255),(520,32988906012692),(523,8560262140434176327816),(525,130857454641328),(531,1067447680156934276),(535,4353900032388126875727),(536,436900846203305999),(539,35667149065323536305479753),(557,262470492148165809933201719312),(590,5704810516),(591,12148048020),(592,125906229469331),(594,60480052568102),(598,51682885550102),(601,106115020243101),(605,122060287959238),(608,123709488226505),(625,1108009767845642418),(628,8560302678878136598664),(644,138553499222172),(647,53332622712861),(649,69825498669088),(660,572004986935435337),(680,69825498636353),(681,52231164887063),(689,15436906723),(697,35667370430758769427931209),(718,1071984270166769830),(720,1148544912331448513),(742,1071986468787191953),(743,522476387627212836),(747,35062686146501874832449572),(748,118210990252180),(749,46733606690845),(750,119989023840511190087385094),(752,200118431744044),(759,9335097462319832735908),(762,1135037413527748780),(766,274854729019115366590001463342),(767,1648386740299874350),(776,1144045712428351662),(787,8275537590727082831315641160974398),(788,13429698115552707969092),(789,139104060145843),(791,9408812373322977894598),(792,69825297104947),(817,118761685516423),(840,9076816018191502762162),(841,1144052860663316666),(850,69826371108926),(856,140203706269886),(857,1135032463845400645),(859,1751936540138848260),(860,140204578291884),(862,1787965337157812228),(863,106115489980583),(864,1751958533056086060),(865,1823994134176776196),(866,1842008532686258180),(867,945855437886095507),(868,35738154827793),(869,103912372183069),(872,19949194611137382822494212),(875,3318043),(878,10810269458237556883522),(881,3252519),(883,1139534413736353968),(885,6612357715470792687868834457649158),(886,1783483730447679532),(887,1819512527466643500),(888,1842030525603495980),(890,14499618272979467206722),(891,14942340130748496445506),(896,247610980104290664207699984388),(899,56631627014151),(902,3318087),(904,5839167508),(905,105557411659804),(906,14610298737421724516418),(907,80273342496875),(908,756685010740740136),(909,108312969494662),(911,1026900988382969956),(912,900800198816596040),(913,4021795574921199894572),(914,954843394345042004),(919,864771401797632064),(921,138548264091780),(922,1143994578694602878),(923,963850593599782998),(926,118761685950662),(930,118760746066080),(931,657604719426961424),(938,252564251418715710793019604996),(941,125909182521477),(945,139102516682933),(954,522473087817105485),(957,118209446748295),(958,127005338443912),(959,9408969986663605567636),(960,140204712763580),(961,1008886589873487968),(962,59380540940324),(963,118761685827750),(965,382843355748802580),(968,116010624778388),(969,486445941139349572),(970,468429892288651341),(971,574473094970082794893888102536),(975,810728206269186100),(983,3837377684225969987616),(988,14497128581),(996,1139514621720789020),(1000,127554691563655),(1011,123708548391072),(1012,35062686146492527439945764),(1013,118761685328007),(1014,3837377668281373466665),(1016,4058752127208035762198),(1018,1134992872366907445),(1019,8412688185644134318228),(1020,125357748199465),(1021,123705595429000),(1022,19275956037725488262696618093675855876),(1024,19275956037725488262696618095085256710),(1025,8449581680390435315848),(1029,8412530547011919970441),(1057,97867675975782),(1061,292763115253374996),(1069,810745250981388420),(1071,17114243244),(1073,4353895523839958990921),(1074,51682885672982),(1075,69825297276990),(1076,69823140833611887920095368),(1077,463922444504735766),(1078,1071984270166614182),(1079,4538430527368699109414),(1080,140203706269907),(1081,63777513578516),(1082,1148539965267435730),(1083,7969952822025367494789),(1084,130304208306228),(1085,130306355789908),(1086,4353927054535982620742),(1087,69823350833184),(1088,977373484559269928),(1089,119303454769224),(1090,8523409190730717511876),(1091,1139538264443338948),(1093,1040450275608510665),(1094,9335097462319832539309),(1095,977386678698704960),(1096,1144033610820223048),(1097,140204713017532),(1098,999917878962102407),(1099,1148541614467653767),(1100,1026943867390058592),(1101,99517749108884),(1102,135802303979668),(1104,106115489931424),(1105,1143996227424780340),(1106,69827176415294),(1107,262470492037476332793191841836),(1109,126459138875433),(1110,117110606307475),(1111,106115624304809),(1112,968384434159108228),(1113,1148547662922252463),(1114,16510238783),(1115,17114316978),(1116,12752068743),(1117,47834460618772),(1118,118761551192200),(1119,1139516820744937641),(1120,12617949332),(1122,1040442028197224580),(1123,16980025501),(1124,1031442526463664276),(1125,12953444521),(1126,17114325164),(1127,810736450055700532),(1128,954851638131720256),(1129,1044941227764777096),(1130,4280113056093489889316),(1131,88521222914112),(1132,31435871794169839217975337),(1133,572022030372397118),(1134,1139541563179573456),(1135,122060287959206),(1136,1139541563179573424),(1137,17114218662),(1138,522464290582978580),(1139,1040442026653720711),(1140,1144045712428294318),(1141,1044930232648499336),(1142,1139538263033618601),(1143,3837283095438648746001),(1144,14429864102),(1145,905329639316308104),(1146,139101174366365),(1147,968384431541878929),(1148,118760745992337),(1150,972888031169323141),(1151,8560320698775009566884),(1152,522463190534496276),(1153,69825498456112),(1154,1148557009711120606),(1155,262468981064678267941168398340),(1156,2150190453584585897409895756611588),(1159,572010484829143110),(1160,9335097462319832735940),(1162,69825498578976),(1163,126457260343401),(1164,71335183677961889806721106),(1165,3837377660034230853670),(1167,9335160511064878760114),(1168,522464291522519069),(1169,46734747541533),(1172,8412616123095850721344),(1173,8781695134059420057773),(1174,130857454665901),(1176,14966071328),(1177,55531042127945),(1178,14026547232),(1179,522464289576222740),(1180,9076816018191838306482),(1181,8412616116498780954676),(1182,292763116058705949),(1183,12617949348),(1185,860257356004376686),(1186,125906699329709),(1187,12483526811),(1188,9335097462319832473764),(1189,887272903971323924),(1190,127555161366663),(1191,1148557009711120574),(1192,8560320698775009263749),(1193,3726571094801937383432),(1194,463926291520200745),(1195,16510337075),(1196,7674624745369370738828),(1197,8781713125361339580448),(1198,1126035161941188755),(1199,1040437078246555688),(1200,88517196365904),(1201,47834460495901),(1202,7674566190327676371077),(1203,6510329885),(1204,68916151280418252613369920),(1205,122060287959253),(1206,1013420428419661972),(1207,292766963879641105),(1208,76169411045732989051043988),(1209,972895731307806868),(1210,69827176357953),(1211,13825794191),(1212,1783494729120989230),(1213,8302003217603390636168),(1214,139650863194285),(1215,9076811514592278274246),(1216,1108004270018969747),(1217,118761685827731),(1218,3837377677628094578708),(1220,1148555359034204353),(1221,106115557138606),(1222,1013427027099844741),(1224,1026924081684324520),(1225,135253286338695),(1226,314470321470415540720478142508),(1227,35667149065321336745304102),(1228,1044962122311188646),(1229,126457998540934),(1230,118758464290951),(1233,4280027476154355621959),(1234,1013431976446255264),(1235,1013428677844263072),(1236,139654889914463),(1237,8597223188624259563698),(1238,16510238759),(1239,14496825477),(1240,1139538263033618577),(1241,12953551008),(1242,8265105231901711663252),(1243,463926292795432998),(1244,1139516265283977244),(1246,35667370430758769629257801),(1247,103366240837765),(1248,9076843046387409870919),(1249,126457259827241),(1250,139105000005820),(1251,123709487841416),(1252,463918595878494230),(1253,1139516820744831124),(1254,972894631594852533),(1255,124807187701924),(1256,76170776109298042581254292),(1257,118211795779765),(1259,1062963874222170272),(1260,1148541614534877382),(1261,1040457422433992870),(1262,3837283095438514528273),(1263,92919471177863),(1264,15503605895),(1265,1130533264211607716),(1266,35667370430758768689618982),(1267,1144019871287713966),(1268,9298023808193663434908),(1269,1031423832416747653),(1270,1148555360443285615),(1271,1026940575633997924),(1272,140204712542383),(1273,16510263471),(1274,139105066721452),(1275,15503704245),(1276,896281203341713490),(1277,1144049558168707220),(1278,1148541614534877394),(1279,1359935),(1281,468430992873930790),(1282,17114341557),(1284,1148544912331448496),(1285,7969952817076222886035),(1286,8523409190730717511816),(1288,1135011022027219100),(1289,1044962122311188649),(1290,4021795574921199894565),(1291,9076870068535266418886),(1292,7969952822021810364549),(1293,1148557008368713906),(1294,1148553159809417388),(1295,463922444504809545),(1296,99516809379987),(1297,999917878961823879),(1299,69823350931488),(1300,118761551102085),(1301,8302007721203017785480),(1302,69823350874141),(1303,8486403092793753395252),(1305,9371972920119111884869),(1306,139652338819104),(1307,99517144924293),(1308,1144039663100477545),(1309,140202833797265),(1310,15302295669),(1311,1026930678283706420),(1312,138553767559273),(1314,1148544910586355878),(1315,1135017616814973060),(1316,454896551270432809),(1317,103366241173637),(1319,6087948019062310453316),(1320,6936790980428728803396),(1321,6644473876),(1322,1148557009710989502),(1323,8523620384),(1324,1130538760897487046),(1325,6510305312),(1326,1148555360442638431),(1327,140204712976574),(1328,2398315442904628437009),(1329,1148557008100319422),(1330,495453140528414790),(1332,9408812373322977894601),(1333,981897982156210240),(1334,1144034165945630846),(1335,69826908004411),(1336,8523620381),(1337,53331616145440),(1338,35667149065325183559393312),(1339,572024230804594735),(1340,1148557009711014095),(1341,71334297995501146074955838),(1342,2150175602838324310296637072474128),(1343,1139542110049312935),(1345,1144006672785416293),(1347,4353900032388327940143),(1348,4280131071041889673252),(1349,954862087519248519),(1350,287234129375053163189678161924),(1351,35667149065323536439697440),(1352,106115557138460),(1353,139101174407316),(1354,1148545463832150192),(1355,4280131071041889673284),(1356,139101174407332),(1357,4021732513529488326700),(1358,69826908086366),(1359,69825297129531),(1360,1148544913740849353),(1361,1148539965468762310),(1362,103908211408928),(1363,3837359656632179630088),(1365,972877036052947077),(1366,14429962421),(1367,1130501371528659038),(1368,118759403815059),(1369,572022031244599355),(1370,623989487689483388551901184148),(1371,32040297616812779986280454),(1372,140204712624301),(1373,63777513578564),(1374,1139536613766406320),(1376,76471494859125663271723153),(1377,12064648055249806393410),(1378,14905446628855839596585),(1379,571992890025566240),(1380,1108013067185963183),(1381,981902380337037398),(1382,972895731106521223),(1383,140204242903218),(1384,959377234502000809),(1385,8523368657784785150088),(1386,8818115691463970635838),(1387,68916741670855888258367620),(1388,139103590383803),(1389,139654888955999),(1390,139104999669933),(1392,8818336396986193051784),(1393,63777782014020),(1395,436900846740611124),(1396,7822068058931142991945),(1398,138000857333908),(1399,85771571437601),(1400,8560262138234951311495),(1401,8560262142083443769477),(1402,574473094970082798742581878982),(1404,1040453574210543748),(1405,1148555360443285679),(1406,3837359659931050475552),(1407,1144037465621381325),(1408,53330676514864),(1409,125906229469332),(1410,1148538315999994054),(1411,5922750837791199965689772211765252),(1412,140200484135007),(1413,6510272544),(1414,553999385324347465),(1415,1035950524204638342),(1416,140204713033900),(1417,122604070322238),(1418,140203236565190),(1420,3837377677628094857224),(1421,4990042280206309504228332823380116),(1422,609136020865042665328319463561),(1423,1044961021390258340),(1424,1044961021591658672),(1427,12752117895),(1428,131404995559591),(1429,972865490375549061),(1430,10805321822),(1431,139652338819167),(1432,950370032092782724),(1433,1035950523265114246),(1434,74357424381469331744686214),(1435,87971467427973),(1436,1148541614467727558),(1437,999917878961578119),(1438,9999933525),(1439,135255165485222),(1440,7121298993149721706653),(1441,1044961022799421613),(1442,53332153073696),(1443,53332153073729),(1444,1062977070912282788),(1445,87971467501701),(1446,1108004270019092678),(1448,1144053405720756252),(1449,19276016979050135353452984489724117058),(1450,3837386685927331012616),(1451,35062686146509021792247844),(1452,1035932379779498118),(1453,1062977070509400240),(1454,6678523090532070760530),(1455,55531042054164),(1456,8449631216137508806790),(1457,887312492832915590),(1458,572010484829003805),(1459,6510272541),(1460,981901280825409620),(1461,74357719601440902302261449),(1462,55529833930793),(1463,1031427680908943508),(1464,140204511650014),(1465,69823350775825),(1466,140202833731774),(1467,8523409192380991725769),(1468,382841706011574301),(1469,1031427681311695017),(1470,252563344724350999821138575364),(1471,139101174309021),(1472,118760746066068),(1473,8449581680390569533588),(1474,1067469673342738564),(1475,1148557008569901229),(1476,1108004270019068111),(1477,123709555220628),(1478,5152358511344605742167895496630482),(1480,972894631594926228),(1481,6510329921),(1482,292768063391268881),(1483,999917878962151559),(1484,53330676531248),(1485,671100120179580978),(1486,56631627399206),(1487,70125667499474967975755911),(1488,14026547294),(1489,138003609223383),(1491,1044962118485704840),(1492,1062977069368484009),(1493,1062977069368352943),(1494,118209647952019),(1495,15503605929),(1496,1071986467646464175),(1497,1013428677844263047),(1498,123160269340878),(1500,117110136520868),(1501,869298093518225553),(1502,69825498456124),(1503,51682885648454),(1504,140201759989950),(1505,7969930299079227113605),(1506,1013431976446263489),(1507,1108007568822436055),(1508,127006345150630),(1509,139653010940110),(1510,591805464962424588981524570308),(1511,1148557008569802909),(1512,1148545462221480112),(1513,1062977069301235887),(1514,1049465172316979241),(1515,436884902144081949),(1516,65289927291497307614773383),(1517,8560262140434176311432),(1518,118760745992327),(1519,53330676531260),(1520,9408911461862038323398),(1522,16510140563),(1523,118210252128422),(1524,1648386740299874343),(1525,531478088182808646),(1526,1148545463832068262),(1527,887308094182588581),(1528,138551418593406),(1529,118211795779732),(1530,17114341542),(1532,127008962560169),(1534,16510509246),(1535,1108016365787996326),(1536,792726454291046533),(1537,1148555359906750654),(1538,53332622778385),(1539,99517749108869),(1540,8265105231901107585169),(1541,123709958054086),(1542,125906229543045),(1543,69521536667095274670841990),(1544,35738289143837),(1545,140202833797318),(1546,9372008966515296960686),(1547,292763115857453076),(1548,70126147164364328548991108),(1549,1031430430090764457),(1551,8412679160296561352741),(1552,135252682432678),(1553,1135017066924613713),(1554,69825498636320),(1555,110016086971624876998492201),(1556,1071984268623061157),(1558,95043462333967462457727414593742225031099345015054342),(1559,1008926177124515936),(1560,1139541563179376841),(1562,122060287959250),(1563,122060287959187),(1564,1139538264443191472),(1565,76473265962750964663812252),(1567,8191327264454791561351),(1568,1728702),(1570,454899300049502253),(1572,17614096571487847391846150224063021060),(1573,8523620432),(1574,69823350931504),(1575,139105000063037),(1576,9076843046387410583687),(1577,135252883685548),(1578,97315302678593),(1579,468400752277233669),(1580,963883583378350217),(1581,17114243238),(1583,555361926702991462843680771187019614527511),(1585,15101075644),(1586,8265123243004034801759),(1587,7969889742489767706758),(1588,71335183677961894102401192),(1589,382843355815911461),(1590,16510263462),(1591,4280113054993776877613),(1592,15089914069593136472110),(1593,8560257638483816398993),(1595,9076770979996205637767),(1596,1035941177416278183),(1597,16980123808),(1598,16980385985),(1599,116006262054932),(1600,851244104804614164),(1601,91816603738213),(1602,4686022498754864357455),(1603,35062686146509020650971141),(1605,105007723020320),(1607,292768064666312721),(1608,17114341554),(1614,1139520663330553884),(1617,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfbc4268b3d1605 0x206a1f7c0010f62 0x1ddc0a8896d0136 0x126424b80bd018a) (w 0x201442283ef0f96 0x1964240851b0f62 0x15fa1f7c0010cd2 0x2ca1f9c5c50bc6)) (q (w 0x2d7417040b389ae 0x432c84810f66 0x2cf41b842e184fa 0x28cc44887f686e3) (w 0x2c0c42784971266 0xfd613e86590902 0x146c1708371167a 0x3f2170c3ef0a22))) (q (q (w 0x17245ad40fd80e6 0x1d7405f876686e3 0x320c0ea441582a2 0x1724131883f107a) (w 0x23343008079013a 0x26c20a87a71022 0x17dc52a80810cd2 0x2f433a8511120a)) (q (w 0x30ba20ac363018a 0x1db4303850509e6 0x26c0508c9c8857 0x125c06284150856) (w 0x1204482814b0932 0x19d400086690cb2 0xfbc170851b0102 0x26c40e414b8a22)))) (q (q (q (w 0x2cbc423815112da 0x125c05e80c50ef2 0x1ecc40487cd0932 0x120425482e10296) (w 0x26e00086690cb2 0x7520a5c0710e31 0xe82170c26f0b92 0x135c07b43a1830a)) (q (w 0x10560d388e287df 0x10ce1c78bf9145d 0x12c606580d50f05 0x137612b826303b1) (w 0x1d82292c5c903a2 0x1f4a295c15902a2 0x24fa2afc88f0e8a 0x1d1440e4569830a))) (q (q (w 0x97c5a045859122 0x161e5f887ca84bf 0x13622c4c4430d55 0x3cc07b804d0296) (w 0x248c05e875d029e 0x2b3c15382850932 0x12543cd86750646 0x151432c84810952)) (q (w 0x4d44da414b8002 0x125438880bd0a96 0x14fa341c5450952 0x1a1652a894f088e) (w 0x29aa00cc8cd0031 0x1a0c0a546a389e6 0x640a7825e8297 0x52c573425f8646))))) (q (q (q (q (w 0x17dc43e414b8136 0x137430486208d4f 0x1a6420c82ed0452 0x1e6235dc6870bd2) (w 0x52366c75d118e 0x1b3e00680130022 0x52e04d8b930295 0x20f2369c92d1199)) (q (w 0x25a236ac7c11606 0x1c4405e8b03017e 0x105236cc6590902 0x226c42f441584fa) (w 0x2ca36fcb3d04fa 0x28bc25546e186c6 0x6042f8857d0ac2 0x120424b83631276))) (q (q (w 0x43cc86690cb2 0x43cc80190f96 0x1f040008799078a 0x17c604d814b0dbe) (w 0x1b7e23b85c90c45 0x30bc40885c917a1 0x141441e84f31266 0x1db418189c504c6)) (q (w 0x643438481018a 0x211424c80010f4e 0x17c40a586590902 0x1acc5fc88548dcb) (w 0x1bce1428bae8dd3 0x14ac07f82bd1371 0x1b942f8814b018a 0x93c65140ff8e22)))) (q (q (q (w 0x52e09e833d0672 0x14ae0a881570e75 0x1bee3d884ff0eb9 0x1d9c1ca808f0ee1) (w 0x23e1c78151017e 0x52e12483c10295 0x2ebc3b846fd8eae 0x1d9c00a8395050a)) (q (w 0x1bc03986fd09fe 0x23c4b689df01e6 0x31405e80010df6 0x11c06386bd0d86) (w 0x1872047c0810182 0x1bee2df860104c6 0x1204334808f0955 0x1b9407f809b10ca))) (q (q (w 0x4417b408f8be2 0xbde3f3881a81ff 0x1964240808f0931 0x17c618e81d8811f) (w 0x23c04d8ae7108d 0x2ebc43188568dcb 0x5642c2866904fa 0x12043e686e50a8a)) (q (w 0x1f9400087b30136 0x248c3bc46e5811e 0x1bf63f28481029e 0x1b9437e8b3d1369) (w 0x12a404780010f66 0x16fc50946e5892a 0x215c37ecbaf0ca2 0x43d9838f072a)))))) (q (q (q (q (q (w 0x161433484810956 0x1b942a281590136 0x23c00087b30fca 0x1b9613e8bae8b0b) (w 0x161404d8b9307e9 0x23c00087b3017a 0x1bcc39a43f58e22 0x3cc1ca806f10ae)) (q (w 0x2fc0a8881d13be 0x3143bc8b93108e 0x12ac00087b3017a 0x161404783f50f9a) (w 0x23e04d84810cd2 0x17045d786511425 0x23e04787108137 0x43cc8a930f61))) (q (q (w 0x23a1fac711017a 0xfd43cd45858a5a 0x177c2b743f58002 0x6a45e446ff82ce) (w 0x1c1654988448e07 0x1c12385c4dd03a9 0x17c2382c1590d06 0x22fc45c85f18642)) (q (w 0x1ce63418783108a 0x56438280cd01b6 0x314a382c58507ea 0xa940be889d04fa) (w 0x1d14465898a8e8b 0xe54374474587ea 0x19c07d84d71036 0x126c255838f0e66)))) (q (q (q (w 0xcd433486590902 0x2f406680db0e72 0x16141fa87050e8a 0x1a0c36c87d88dd3) (w 0x1b66374858507ea 0x752374c683119d 0x18721a3c1cd068e 0x1c163e188790b8a)) (q (w 0xfd43748c7b0f69 0xfd636c85850f96 0x312236cc4d717b9 0x1b343d846e986d6) (w 0x23c1fa800116ca 0xfbc09a8a268d9b 0x19e43d583950f42 0x9f414f89fb05a2))) (q (q (w 0x1e9c59e832d0d36 0x12042c284ab0d9a 0x19a404783f50002 0x7ce0f9833c8d9b) (w 0x1ce640980bf1079 0x25d433f86e9092d 0x2d4255804706aa 0x1964240852910ca)) (q (w 0xfd42c2808f0cd2 0x2c0c39c47458e22 0x1b1400f8c868e73 0x10d439c877507ee) (w 0xc54319867f0d4a 0x11c1aa86cd12ea 0x19a432c84810956 0x161443280b50e8a))))) (q (q (q (q (w 0x16145c9808f07ea 0xfd659e871107ea 0x24ea21ac6591575 0x1a0c3e044338866) (w 0x43cc80bd017e 0x120425584330e22 0x10d400087990cd2 0x21321fac3f50b0a)) (q (w 0xa0c38544338122 0x6a404d8baf07b2 0xd2c2af43d98b92 0x1f4a2afc54505ee) (w 0x231404d46cd8166 0x1c2e0a78c7a8137 0x1f4c40d8b7f0ecd 0x1d1610781d88e73))) (q (q (w 0x189c31b812909bd 0xd942948c2d0dd2 0x11c00180c1092e 0x196424c86690956) (w 0x52c1cd41298902 0x1d9c0a8855f01e6 0x11c35e86c30252 0x23c43280bf0956)) (q (w 0x2f433480810b0a 0x126406380c50182 0xe6e1fa84810cb2 0x1d3c35e86c30295) (w 0x12ac0a688d7008e 0x31406389b50eda 0x1c4434180bd0182 0x204254849510ca)))) (q (q (q (w 0x52e240866907ea 0x52a26fc4610c21 0x1ec20a5c5850736 0x1e821cdc15918f6) (w 0x1d74094815107de 0x196424c80bd018a 0x12043ce83f5011e 0x1614000814b10ca)) (q (w 0x151c0018c5e8253 0x1e9c24b84990a96 0xfd404786590252 0x19a425580470f3a) (w 0x40a588650902 0xc2c381408f8b0a 0x19a42b986a110a2 0x4a62e985d10baa))) (q (q (w 0x1754334852d0d3d 0x21420a5c08f0ba2 0x17440cb81a90b1a 0x19a415683ef8ba6) (w 0x217433a80010f5a 0x1f1c13e814b07eb 0x2cc420414b811e 0x54c15f45298a36)) (q (w 0x31428d808c82a7 0x236047814b10b2 0x174409485731085 0x175431f83ef04ea) (w 0x1eb432c85d30902 0x4a6334808f0002 0x23424d83630a51 0x120432c80010f5a))))))) (q (q (q (q (q (q (w 0x60478129102e 0x1744000869f07e9 0x1754334863f04ea 0x23c2e986590902) (w 0x7ec12a81ee8003 0xf92046c14f1142 0x27ea047c46b06f6 0x4a613e889b18a6)) (q (w 0x25220a5cc5903a9 0x146c5c942558302 0xfd6305862087df 0x14a6114869704ae) (w 0x157e2f185c50af1 0xe222b9c94903b1 0x56419a4585883a 0x2cc27d838c8ba7))) (q (q (w 0x2dec4e785728c4f 0x74c0eb822d0452 0x1bc03387328ae7 0x1a0e5c285788c7f) (w 0x1c0e06b81e10549 0x2e122b9c1850ae5 0x1d262bd85790066 0x1d9632186470542)) (q (w 0xa9413f817d03b1 0x13f4009427f853e 0x1194294477389de 0x1bc03383608a53) (w 0x12842e285730abe 0xde42bf4789830a 0x1384283478d8bca 0x2dbc4e787488f1f)))) (q (q (q (w 0x137430487048fc3 0x3a2382c2ef03be 0x52a3fbc4ed09f6 0xa0c436844309ba) (w 0x1bf60d48baf0dfa 0x171c0c383810afd 0x1ffe010878a8aff 0x151a403c99306b9)) (q (w 0x11b431246eb8dd6 0x77c26e8bd2902f 0x17c41a442ef85de 0x1de240cc26d0bd6) (w 0x14143514829818a 0x20de0b7856e8d47 0x2e1c0dd48518aba 0x1ab42238a5490a7))) (q (q (w 0xd4c37448638d0e 0x21b62f581ba8dd3 0x222652f85eb1199 0x188a447c20b031d) (w 0xf542bc48918c06 0x15842f185b70aee 0x53c06b89ca87ab 0x15dc1bc8c3a913f)) (q (w 0x22a6116859c9143 0x5ee2bb817b0af5 0x180452f886d0c39 0x178c450486d8576) (w 0x6342bd48a18ac2 0x6342c243818702 0x1bac001870e9187 0x196433484810932))))) (q (q (q (q (w 0x1bae43280470007 0x1c3e2408519121e 0xde418d84610c49 0x15e42bb8689056a) (w 0x1e841ea87f8918b 0x1dbc30288e09197 0x168c3ae85b10446 0x16c441e48cf85f6)) (q (w 0x56404848e18f4e 0x31f43d348e3907a 0xad456c88e30b62 0x56445088e091c7) (w 0x22862d1834f11ea 0x232c040870f11c6 0x233a471c001092a 0x238c17482b51246))) (q (q (w 0x1bf2467c0010902 0x238e0d481d500f2 0x242e13688fb8952 0x752486c2831791) (w 0x242c467491385d6 0x2312467c0010b46 0x178c4e28ad90c92 0x24764918770918b)) (q (w 0x1eac45588c505f6 0x23448e49258b46 0x12044678815124a 0x2a0c42748cf8002) (w 0x232c462886d124b 0x178c42748cb8b46 0x1ecc30285b10c3a 0x168c15a886d0446)))) (q (q (q (w 0x242a465c8cb05d2 0x183c2cd490b8b46 0x125448588ca8c1f 0x88c15a88b2924f) (w 0x22ac2f189c505d2 0x2472459c6870b46 0x215c45987ab04be 0x424088cf124e)) (q (w 0x1f0c2d8879884bf 0x5644508810919f 0x264409a82b5184a 0x228624a88cf04a6) (w 0x15e42bb88c30f75 0x22842b085e3118a 0x97c00085a3092a 0xad4302861c9143))) (q (q (w 0xbd446782230bc6 0x42d188a105d2 0x168c47d48a184be 0x2286450826d0002) (w 0x230e2d188c51155 0x174c41f813b1849 0xbd43b888c30f56 0x228440a87c5113e)) (q (w 0x1eaa2e9c25f0002 0x227e46588571166 0x242c42b82f10f89 0x125412f85d3113e) (w 0xf543d4425f8002 0x16142bb42f1922e 0x157c2f181870b0b 0x10f423e45d38ac2)))))) (q (q (q (q (q (w 0x18740ac81550832 0x9b42f1834f0c4a 0xbc42d1890b1092 0x12541df85b50b5e) (w 0xc7c21c814a913f 0x9b411186050c46 0x52e17482f906ea 0x52a18fc5f103b9)) (q (w 0x8f4153414b8952 0x88c2f1861d0472 0x227c0a5884904da 0xefc2da85af05e2) (w 0x42d1849504be 0x30c02387548297 0x243c4328547016a 0x146432c84810932))) (q (q (w 0x1e8446287a88187 0x30ec20c862484bf 0x152c41e42f18bc6 0x4d40ac852d05e2) (w 0x125413688f5069e 0x213a3aac0010b46 0xd240ac82f10646 0x125413688f5069e)) (q (w 0x42d1825f0eaa 0x52c00085ad0b4a 0x244c11c861c84bf 0x1e411185e30eab) (w 0x1d7439c876f05d6 0x97c4b182fb05d2 0x42d285ad0b46 0xbac3aa47398296)))) (q (q (q (w 0x1e6443c80790446 0xbd417487390f76 0x16942d685a304be 0x246212fc14b0002) (w 0x1ce62f189c50c92 0x52c12f85ab0001 0x97e2de886c8297 0x17c23aac5c31189)) (q (w 0x11dc55e4865917e 0x20443aa883c90db 0x340088720913f 0x15ac14848a18026) (w 0x1814111456b9176 0x2b6415a48b38c3a 0x1f860c287e0917f 0x1874344860314d5))) (q (q (w 0x82c101841d138a 0x15842bc8c690aee 0x16b43ed87dd0bc6 0x230e2d181b50b62) (w 0x1f64462c13f0a95 0x65401a86cd0a5a 0x75417082630e86 0x16943ee81a9174e)) (q (w 0x1e400085a30aca 0x118435142e18fa6 0x1374436862505e2 0xb843ed8ad90bc6) (w 0x1f4c3cd85a3092a 0xb860a580011186 0xbc627684fb14d5 0x16ac3ed85d30fb9))))) (q (q (q (q (w 0xb842e9c3bf0b5e 0x230c3cd85a3092a 0x2f22170c14b0002 0x75426e82c50586) (w 0x1e6c2d1807912be 0x1f743e982e11186 0x1b360a580010b4a 0xc0c12b81a1068d)) (q (w 0x248c3b0434783be 0x12042f1857f068e 0x1b343ed82e10f6a 0x4461879b00f2) (w 0x174a170c14b0fa6 0xd1e461879b0b46 0x1e4170824d0fc9 0xd1c3e988c30f36))) (q (q (w 0x9360a584950002 0x1d82177c2ef0d45 0x178c4e282ef1242 0x9343ee85a50fb6) (w 0x1ed42d186590902 0x1f9434388c30f36 0x1254000834705c2 0x17ac37d424d8296)) (q (w 0x7641ba860e85c3 0xde448842ef8ce2 0x18640b08868868f 0xeb40d588e70b3a) (w 0x9fc06d80cd0e5e 0x5863cd80790efa 0x18920d5c4611121 0x5822e9c46d0bd2)))) (q (q (q (w 0x16c42d287dd0aca 0x16bc3e9824d0b46 0x1f620b0c14b0002 0x181412b86df0186) (w 0x1f3c0b082290f92 0x1f4c2d8879b049a 0x42d287dd0b5e 0x180458840c38296)) (q (w 0x30c3f2816185fe 0x52c00085a50fba 0x118430d40c3849a 0x1a240ec8a6b0c0a) (w 0x183e2f189c515b2 0x186c30e83d11151 0xde430782290c0a 0x1f742b0888d0aee))) (q (q (w 0x168c2da85ad0fa6 0xf7c29243d18bc6 0x1f4c30e862514fe 0x8a417685ab04ae) (w 0x19242b089c50fba 0x1e6c0c283f30af2 0x30c3ed85e307a2 0x9340a580010b46)) (q (w 0x18043018a6c8187 0x17ac102861c8297 0xf4633c8bfe849b 0x2c421efc60316d5) (w 0x77e0ef83030c12 0x15e21f9c5a91511 0x762292cc690406 0x16dc5a4460f9592)))))))) (q (q (q (q (q (q (q (w 0xc1616183048c33 0xa52366c14d01e5 0x1640e046df8c62 0x1df62658b768df7) (w 0x25aa3e4c53b1545 0x9f460648698992 0x1e362e1878c911b 0x2b22448c4c91179)) (q (w 0x16f41ef48a98cf2 0x22f61ab890687bf 0x1b420fbc1f71535 0x19bc4de46d18102) (w 0xd4e1a987009187 0x2df22d9c5b311b1 0x19ac642470186aa 0x236633089369197))) (q (q (w 0x15c2337c66f132d 0x16a461345718cba 0x23ee3268aae91cf 0x1bf22d4c5a910a1) (w 0x197454646fd8b7e 0x230e2d388c290a3 0x1c122d4c65f0b51 0x2d943b843018602)) (q (w 0x65c337465f907e 0x241e10786988e0b 0x242e230860b0c45 0x32488c5c3110d) (w 0x178222fc46b08be 0x26443a2446b8e52 0x27c4115829d1126 0x2704352429d84fa)))) (q (q (q (w 0x2cc3dc86268bc3 0x1ca617689908167 0x1d163b380c50f75 0x1dc248ec8290f99) (w 0x9fa493c7c5018a 0x1fe43d0427f8452 0x1ea42d287aa925f 0x16b441f49379156)) (q (w 0x16c43b749418f4e 0x44708b650eba 0x188c11782b09293 0x42d181af0c0a) (w 0x16bc3d446058cf2 0x215a4b1c7f9125e 0x1ea24b4c7b30b5a 0x1dba4b5c5af0b6a))) (q (q (w 0x1c3c47084ff145a 0x25ac49b85810102 0x25b60618001119e 0x15ae06282db0ad5) (w 0x125a4c3c67d12e9 0xc54352498f8cb2 0x120428c890f0b06 0x2f824cfc001132f)) (q (w 0x1b424d0c51113f2 0x152c00f80b5028e 0x11c24b84990006 0x120425784ab06aa) (w 0x160406186590cd2 0x1a1c5b8851112d6 0x3fa001c001126e 0x29e429989ef0b62))))) (q (q (q (q (w 0x19c4618800311c2 0x168c343860116e2 0x44b5892f126e 0x1c3c46388ce8007) (w 0x23844a4890f06aa 0x24dc2c0896b0902 0x1d42368c0c30002 0x15ac3ae470f9362)) (q (w 0x233c27f896d0b62 0xc49286d10186 0x824312456b8002 0x9f430281d90bd6) (w 0x24dc2d1856b0e52 0xc49286d108ee 0xe000896b125e 0x15dc2b5c363131d))) (q (q (w 0x15dc1b184348c0b 0x168c00185e30ac2 0x158448c44358002 0x103c1a946d18bc6) (w 0x12ac2a380b5008e 0xd8c04e8511095e 0xefc24c8497003e 0x10d448b894112d2)) (q (w 0x196400086690902 0x1f1204ec0030aca 0xd5400085830dd6 0x190c32882aa86a7) (w 0xc2c2f186050e53 0xc2d183530d4a 0x14644878917077e 0x27400084351282)))) (q (q (q (w 0x2cf409446058902 0x178c2d185770c86 0x274000869b0006 0x276240856b0c0a) (w 0x181c02f85ad01fd 0x11dc30d84ed09f6 0x178c2d1891712d2 0x2740018001086a)) (q (w 0x18641058c68886b 0x90c626456b8ac2 0x168c2b5891710da 0x21b2302c2d10bc6) (w 0x8a448b84771756 0x10d439c86050da2 0x120400185e3013a 0x406185a30cb2))) (q (q (w 0x14b42f084aa8007 0x1bac255409d862a 0x20243e68b2f0b5e 0x19a424084a9109e) (w 0xb8446644358002 0x10d442342e194be 0x18044d08b70886b 0x168c24084350d0e)) (q (w 0x178633485810002 0xf0c00f84290e01 0x126424b853f016a 0x12bc255804709c2) (w 0x192421a8b710a22 0x424084a90bc2 0x11e32c86690b02 0x22ea05ac4ff1239)))))) (q (q (q (q (q (w 0x451c80b50dc2 0x6a45f640b58006 0x2dc428884ab071e 0x120402380b50d0e) (w 0xc00085a30cd2 0x2ce26b80b2808f 0x2d642785a510ad 0xf0e3e185a50f89)) (q (w 0x42d283ef107d 0x12be4768018886b 0x10d441e8b47089e 0x11c05a80030b46) (w 0x20fa2f0c0c30002 0x11dc25746059132 0x16bc2d28815095f 0x1b4600180010b46))) (q (q (w 0x21242d584af1025 0x2d400185a30da2 0x11e2f080470002 0x17dc158830b0d49) (w 0xe3c2cf859d0ca2 0x12be28c8679121e 0x120404e8651175d 0x433c85a30cd2)) (q (w 0x167606180470006 0x10d4424899f1079 0x11e06180470b3a 0x16bc2d280b31029) (w 0x10d60018001092a 0x21242d580b31025 0x12542ce8047086a 0x1bf2023c0030002)))) (q (q (q (w 0x18640c384a90136 0x2ce02385e30006 0x23aa21ac3ef0185 0x24843b6459d80f2) (w 0x10d4423889303be 0x11c2f186590902 0x90c49a8624886b 0x1d7c0a385e1867a)) (q (w 0x1f04449830105a2 0x168c06184350f9a 0x11c2f185650002 0xf1c1a940478006) (w 0x243c18a8b470d4a 0x30c00084810a32 0x1a942c184aa8603 0xc0441f83150a5a))) (q (q (w 0x30c33480010902 0x249a023c0470166 0x2fc3a2430189fe 0x2f418085ab09fe) (w 0x2cc00180010e22 0x139c02f4047808e 0x49435d8b11088e 0x139c4f740b385fe)) (q (w 0x49435d8b11088e 0x286c17f80b30b4a 0x9f43728563016a 0x2ce02380030002) (w 0x42d18481095d 0x1b9400143018352 0x16943b74353808e 0x30c5b288c70cbe))))) (q (q (q (q (w 0x2cc02380010c0a 0x11c001878906a6 0x16bc2d288148167 0x204c2d588488187) (w 0x1b9431380c38186 0xc0008495000a 0xd82002c0b3008e 0xd4e0088013001a)) (q (w 0x13ec32489c50a52 0x140c2855f09da 0xe00180470166 0x2f24328828305dd) (w 0x2faa002c1a9119a 0x5445454047871e 0x2ce1de80bf0fce 0x3fa05fc03f033d))) (q (q (w 0x2b120cfc4f10a02 0xc2c4ab42ef85a6 0x2dc21e3c339052a 0x2b1a21ac6871262) (w 0x13ec5b444ab848a 0x16e447f44af89da 0x8bc0ec45298ac2 0x7de0fb856e8abf)) (q (w 0x160e2b0818712a1 0x13dc302c4ff0ed1 0xd841ae8a128c4f 0xb5416e86ee8cbf) (w 0xb7631b897485ab 0x7ce16c81f30521 0xe0c008801306b5 0xd5c5df4383870e)))) (q (q (q (w 0xc3c562435586aa 0xcf2187c33d0672 0x140407443578782 0x50421a463789e2) (w 0x1b46516876c8d77 0xf6404d807101f5 0x20dc41e409b8dfa 0x1b421ecc5df0bc6)) (q (w 0x9b447146e18a06 0x17ac18f46e58b7e 0x772375c8fb0d32 0x14b4375834105f2) (w 0x1bae37087d918f6 0x1c0633484f7108e 0x1c04388c4f70f81 0xc16d86268e03))) (q (q (w 0xb7616e8a488c4f 0x13ec01a886d0711 0x16dc30c85770a4a 0xb7443d88230ac2) (w 0x12a404d87a30c4e 0x1c0441687bd1042 0x31ec3ea409b8006 0x26e00187010136)) (q (w 0x23440a88a2d0ed1 0x208441687bd0136 0xaca04dc0030e02 0x189e33a82dd8646) (w 0x1ce61118341164d 0x88c34b834507e9 0x18942f585f08e8b 0x191c11b47898692))))))) (q (q (q (q (q (q (w 0x10ec31042378c8a 0x191e4828697040a 0x29ac3428607119a 0x23342f588930cea) (w 0x151425484f10d0a 0x1a5e31386750a02 0x15aa40ac07911e5 0x2c422b5c5e30b6e)) (q (w 0x19d41c848378c0e 0x1a1243dc2f90376 0x13c42f581bb0cea 0x12a42a2887b1126) (w 0xbe40dd839090f7 0xe4627886848377 0x1e9c41e85a9107d 0x1d144eb45a98f82))) (q (q (w 0x30bc0ec88531782 0x224c27b84f105d2 0x1a162f18501170e 0x1a64320864d0559) (w 0x90c1a485f10bd6 0x1744a981c3032e 0x19e41ef489982de 0x177c1ec85a90ab6)) (q (w 0x28f43e088e10f4e 0x18841858ad487b3 0x19f434582b50556 0xf6434c86410c9a) (w 0x19b444c881108c2 0x5543a7852d11c2 0x1f043d3883d18f6 0x1d3c1ca88ee87b3)))) (q (q (q (w 0x113c23084691022 0x1404617860b0c42 0xad441f894109e2 0x1e9c174856b0446) (w 0x2d5441f44698bc6 0x1d3c22785b700ba 0x17dc0aa86210c3a 0x16d4336852d0d52)) (q (w 0x19f41a4834f0616 0x11a444f89c5117e 0x11a62f185650f4e 0xfd22b5c4470c41) (w 0xba61748223056a 0xfd633a88cd0721 0x181c33a86471621 0x1aa62998b708c8f))) (q (q (w 0x13c461782ff106d 0x37c06448378a02 0x37c14f48998512 0xbd44e2864d113f) (w 0x90421f87449177 0xd2c0d085f1115e 0x30bc30581e504da 0x26da120c50109e2)) (q (w 0x11843c4434b935a 0x2042305c26d0b92 0x1904326860b0696 0x20643728699107e) (w 0x20f412082230952 0x90628084f1185e 0xfd41a5c6471571 0x182e23083ea87eb))))) (q (q (q (q (w 0x30bc42384a907e9 0x30ba372c50109e2 0x88a3a2c4f10a02 0x1cb23c4c26d17a6) (w 0x2c243f8472d8dc6 0x238e308862091a3 0x1e141b38c6f0e45 0x16bc0b789551492)) (q (w 0x5643f343678aba 0x89421b89788fcf 0x1af446189b7143e 0x18f405b801f06e6) (w 0x224c1688a490522 0x25542b784130bbe 0x2db42ae816f073a 0x196c334869b0006))) (q (q (w 0xdce41b87c0816f 0x17dc449824d1621 0x1e1446185cb0bbe 0x1f4c3ed816f0b02) (w 0xd2c466424d8f36 0x2dc452f84f10a7e 0x1a1c254824d0fba 0x24b4588424d8c4e)) (q (w 0x230c5a385f7089e 0x245c05b87a70f42 0x113c387434b8b02 0x146c5a38c05119a) (w 0x19d441e84a90722 0x16042e5834b1026 0x140c3b8434b849a 0x10de3d58a4905b6)))) (q (q (q (w 0x177c02f86471125 0x18ec50d856f0916 0x1eac21b816f04ea 0x196c2808563122e) (w 0x14fe35d87a6886f 0xb4444985eb1621 0x2b1407086c28d77 0x18f413b8279003e)) (q (w 0x173c52487ed0522 0x196c33485b102de 0x1aec19b853f003f 0x1804288830b06aa) (w 0x1a1c21b8b7114be 0x1dba070c24d0696 0x212421a8503028e 0x9341a580e1107a))) (q (q (w 0x189c14e87b481c3 0xfbc1b9424d81c2 0x31ea070c24d01c2 0x17e41b3424d82aa) (w 0x287c461863d090e 0x53c39d42798cb6 0x30144b38c7b049a 0x1d8214ec4a9165e)) (q (w 0xa744b3834b8a06 0x31ea14ec4a9165e 0xa743e98355965a 0xd9a14ec4a9165e) (w 0xdb429183f70236 0x25541ce82790826 0x26c214883f0b52 0x1e9c4088745108e)))))) (q (q (q (q (q (w 0x38414e87f31082 0x1d4208dc65b0512 0x213c28c824d180a 0x46c41e88130fb6) (w 0x7c49e411b81c2 0xd9e0a3829d85b6 0x20241b385030ef1 0x46c07085510f66)) (q (w 0x1a7400f833686cf 0x1db413c88c305b6 0x211c04d8503107e 0xd9c3f987a71022) (w 0x7e08d828901c2 0x7c41e8551109d 0x1f3200fc0e10236 0x94a08dc7e50ec6))) (q (q (w 0x9343a04253965a 0x1c4a13cc7b5180a 0x9e428c825312ce 0x38400f811b0a32) (w 0x1eec12987d284f3 0x7c08d851904f2 0x22643ec425381c2 0x94e129801f0f82)) (q (w 0x143a13cc4550a9d 0x140c2548779165e 0xd9e07082530aa2 0x9f451382d1113d) (w 0x1db41cec13906db 0xd9c3e088470a06 0x7e00f80e104a6 0x30943cd86270f65)))) (q (q (q (w 0x38409a8c7a81c3 0x180436940e18f36 0x1f72129c5bd14be 0x151c22782530c4e) (w 0x1f92129c5b1016e 0x94e28d825306aa 0x94c08d887b0f69 0x218c5da40e181c2)) (q (w 0xbfc33a8125119a 0x12a407082890236 0x14641aa40e1803e 0x46c09d834a8237) (w 0x38607085190a96 0x46e3ed8627109d 0x46c61281350121 0x2dc41f409181c2))) (q (q (w 0x1e9c00f825f06e6 0xf6205bc8e1107a 0x16a423085df05d2 0x7c14486eb0e8a) (w 0x1f6405b88470cd2 0x22643e0401f8122 0x7e04887d9003e 0xfd43a2409187de)) (q (w 0x1f0205bc0910952 0x16f40d540e186da 0x1db414e80e08237 0x20f43d387f30a06) (w 0x24405b8847003e 0x140c09c876c816f 0x7e00f8091016e 0x1a5c048c13b0ef1))))) (q (q (q (q (w 0x88a05bcb0b0a06 0x1882070c13513ae 0x19f434f85f7117e 0x14642f180e1138a) (w 0x6ae09d876081c3 0x113c281866901c2 0x2dc28c854b0a8e 0x211a05bc3ef003e)) (q (w 0x7c45d84690d0a 0x191c3a240e1816e 0x2dc00f85e31126 0x1db436587d884a7) (w 0x94c42380e10a06 0x261c4e2425f816e 0x1f64129884704be 0x7e00f80b701c2))) (q (q (w 0xe0c009836100fd 0x14042788011001a 0x9640aa834c80ff 0xbe417d8aef0be2) (w 0x6c45e440b78446 0x94e26a8b8281c3 0x7a12fc1391279 0x2a7442e429d8a8a)) (q (w 0x65c4ff886685d3 0xbee28c866f143e 0x20021aac64f0af9 0x7ce49e81f3048a) (w 0x20521b3c867143d 0xc64352436d8342 0x2dc5dd8aee8633 0x33c39a40b7826a)))) (q (q (q (w 0xf665a887cc86e7 0x1b321facb9b01f1 0x23d405b441380e6 0x259c2a5834b04da) (w 0x2de2a58141053a 0x135403c85c707d9 0x13545c0429d86fa 0x271416885e08697)) (q (w 0x1f3421ac5e30d0e 0x2de28d80b6886f 0x22ba1e3c0bd078d 0x1f6a234c2f510ca) (w 0x42243c7dd0b4a 0xfa421c83bd0a02 0x135403c829d09e2 0x140423e429d86fa))) (q (q (w 0x2ea4126861d087a 0x1f4a23ec5e304da 0xc12291c7dd0b56 0xe44323807f0416) (w 0x178c33a88930a06 0x215c2d5881c80ff 0x244c18e890c860b 0x14fe27b801e8723)) (q (w 0x15464ba852d1619 0x193415545a99022 0x2dc12087d88b9f 0x178627b82418a7e) (w 0x1d12313c0b70dc1 0x95c40885c91216 0x1f042a880df04fe 0x2dc37280b70c4e))))))))) (q (q (q (q (q (q (q (q (w 0x189e16d8c1084ff 0x13dc29f827f0bc1 0x1d143c4889284ff 0x171427b87d9108e) (w 0x1fc42345e18bc6 0x178419682890952 0x171c14e407f89ee 0x14fc05b807e853b)) (q (w 0x171423e407f84fe 0x2dc25487d9053a 0x11f627b827f0a7e 0x2dc254829d0b51) (w 0x11f403f827f0a7e 0x37c36a407f89ee 0x9fc03f85650f82 0x1fe27b80b70a7e))) (q (q (w 0x20fa13fc511143d 0x1fe03f80b709ee 0x26a14ec31d059d 0xb84423409b8d36) (w 0xb3e03f80b7003e 0x26e05b807f0136 0x26c120839d059d 0x26c281876c8137)) (q (w 0xcda04dc4f7016e 0x1438042418626 0x15842dd8255016e 0x1e0a002c07f0136) (w 0x14250857300ce 0x2dc00f85bb0b06 0x1627b807f0136 0x22a42cc892b03b1)))) (q (q (q (w 0x300c324868d0d1e 0x7e19186010576 0x28a203fc3690ae1 0x16b42c5409b80e2) (w 0x9562d68a64816f 0x1f7a167c0e513d5 0x1c5a16ec85d05ba 0x2f1c27d8011001a)) (q (w 0x110c29b867b186e 0x276429b867b120a 0x122426284b885c3 0xce41688ab88627) (w 0x50415e87de873b 0x11f649882bd826a 0xc2c46682bd0739 0x19ec16e847d14c6))) (q (q (w 0x133417042bd90ba 0x216442e82bd1082 0x148442042bd906a 0x194c28884bd099a) (w 0x1a6c174867b0556 0x17442ea89430cca 0x5244b742dd8cca 0xba62488b1c85c3)) (q (w 0xaf21cec603142d 0x126215ec83505ba 0x184461442dd9202 0x11f60f283f908da) (w 0x20ac42683e71035 0x143eb43e7908a 0x31f43ea44c58faa 0x15c60a18a608a7f))))) (q (q (q (q (w 0x1efa2b9c0530561 0x48a2c1c7bd0006 0xc39241238a66 0xda454b4533800a) (w 0x1746332883a8b53 0x17c1ad82df1109 0x132c0088013001a 0x175633d84be80bf)) (q (w 0x1786565800316d1 0x241231ec64f0971 0x11c407446478ce6 0x1a163208a588cdf) (w 0x12ec25f84e70a81 0x18341d78be089cf 0xa0c175832a8c1b 0x8be15382ad045e))) (q (q (w 0xbae339853714a9 0x1a5e3a080750f75 0x192c33e8b130979 0xb1c183469d8c82) (w 0x124414280ba860f 0x1b2e637884c8d77 0x1b2c19b824b0f61 0xd741af84b88d97)) (q (w 0x1b5600087d68d9b 0xb6c5de44c5898a 0x77411e83d08dc3 0xad211ec1e5035e) (w 0xaac1a686e58506 0x1fc452e84ac8dd7 0x1f44037865e895b 0x197e37981a903a6)))) (q (q (q (w 0x1c0600180051041 0x1c3e29e853b01d1 0x160e3df80050b05 0x156230cc5e30c31) (w 0x14444344713899a 0x1fc629b86468f13 0x19ec4348b33097d 0xf223f9c4c90912)) (q (w 0x1fca400c42f0726 0x4f43a34809877e 0x20de34389c4902b 0x1af22eec0c10bb9) (w 0x121424c46bd8732 0x21261dc84c29083 0x162a389c5370e25 0x286a1cfc58d073e))) (q (q (w 0x1334632458d84fa 0xfec20084070d9a 0x150426148658a22 0x226606e84a690f7) (w 0x22ee06680db0e6d 0x1cda3fdc0d70ff5 0x1cda461c06d00c2 0x2392475c06700de)) (q (w 0x1b22472cb79018a 0x175c24b46c984a2 0xebc1ce45d78cba 0x80c1078c14873b) (w 0xe2c25348ed83ca 0x2c421f80a68717 0x23b40a5861c887f 0x15da477c20f0406)))))) (q (q (q (q (q (w 0x9640f748f38bca 0x314c14181d884b3 0x23bc0e482ac91ff 0x1a6428084f10c9a) (w 0xd2443085f11032 0x29b240cc26d05a2 0x23be29a853109ea 0x12241ac8acd0e69)) (q (w 0x20b44648031098e 0x23bc1d88bca9193 0x1cd426488690e7a 0x1cf64168031019e) (w 0x23be41688ef10d1 0x3d409a87890a95 0x211c416873d0992 0x138418d478991de))) (q (q (w 0xe3c30f84bb088e 0xf3c1e58243089e 0x2e440b387b30386 0x129c2ba83630716) (w 0x1cf440e84890992 0x1e2402b882d1192 0x1cc55387588637 0x132425383630636)) (q (w 0x232439e881d0912 0x15c4778847105a 0x11041c1431b8f12 0x19dc57c84bf09c2) (w 0x129c01a831b060a 0x232441684890992 0x111c25d431b8e7a 0x235442b438b8886)))) (q (q (q (w 0x2b5c1b1888b0e7b 0xa2445184c913a6 0x195c24481670326 0x20b418d8925109e) (w 0xc401a8bf28f13 0x23523c4c82d0f12 0x59c4458857016a 0xd8c42786570912)) (q (w 0x222e01a848915ae 0x222a39ec6570e79 0xecc1b9488b8992 0xd42448677097e) (w 0x1cf21b9c88b0946 0x213c0b38373016a 0xc6e416831b06c6 0x20621b9c13b0a9d))) (q (q (w 0x59c45182910cf6 0x128e4168789017a 0x128c3f2884b1145 0x129c05e85030ef2) (w 0xc6c244816710c2 0xc6e41684c9105a 0x20ec251c00510c1 0x2f1a18dc82d0636)) (q (w 0x9b40e745318a62 0x1e261d488848e7b 0xcda40cc37f1131 0xa3c24c488b8fea) (w 0x19842da8337037a 0x1d46338a0c9133 0x226440d84d70816 0x215443f813d0eae))))) (q (q (q (q (w 0x1a9443382250bf6 0x17ee12283151116 0x157439386cb11cd 0x10342d6884d0dee) (w 0x1b3402288550eb6 0x225461b84c10752 0x26a433d85311816 0x216418a852f0a4e)) (q (w 0x135c3d8869b100a 0x272365c6610a22 0x1ccc1dd88390902 0x199433c840b0ac2) (w 0x187a366c75b0b86 0x17943c685f710b6 0x14c426080450d4a 0x16b400088390cf6))) (q (q (w 0x170c3ad86cd10aa 0xc5423b84d70512 0x11aa366c7b10d96 0x18cc622856f0de2) (w 0x2a7c4528631081a 0x14c426080450bf6 0x5bc00088390cf6 0xc54366884d0b62)) (q (w 0x198442c84d70d96 0x4f45ca446b8f62 0x1b2e2f688168bf7 0xb7e16f83a30019) (w 0x138421d841901d1 0x8fe11f80928d9b 0x19ba402c9a70fed 0x160c3e5466f88ca)))) (q (q (q (w 0xf2e1cc83ca90b7 0xd22445cbc10ab1 0x53c04c46e58dca 0x7ec12c82648133) (w 0x96600187ca83f7 0x19cc19182b30f95 0x96612c87bf0f9a 0x22fa44cc46d1641)) (q (w 0x2ea451c25b0446 0x19dc1ce40bb850e 0xe762f2815e850f 0x1ef211fc44b047d) (w 0x133426987bf0002 0x15542ab88048897 0x113c62545558b06 0x1f322aac5550f82))) (q (q (w 0x160c21e85550c8e 0x113c1b945558d9a 0x106407484f30ebe 0xdce2aa87f70f82) (w 0x1f2a2aac4cf1869 0x17dc05b437386e6 0x22961c986e88d9b 0x10e445fc8710c5d)) (q (w 0xf843e24439887a 0x1c443de443d8cce 0x1f2c207836f0a8e 0x1d7c12183dc881f) (w 0x17dc1b984ff0c42 0x31f43da83150d4a 0x2dc2388c7cb0bc6 0x88c3aa48c98e1e))))))) (q (q (q (q (q (q (w 0x180461888c891cf 0x23262c185a30d0e 0x11e43a0813f1229 0x1e41f587c1089e) (w 0x233c2d184cf07e2 0x23243e685830752 0xdcc31243c38786 0x178c2d188a31193)) (q (w 0x168c46448cf8786 0x1f12477c3c30bc6 0x1e6429285ad0ac2 0x13b43e049018b46) (w 0x13ec16f83f09217 0x178c48087c11216 0x243647785830786 0x19ec3c681c50559))) (q (q (w 0x10de43f8436921f 0x244e16f860b01d1 0x1d044868149086d 0x23bc121890104de) (w 0xf0c2f188cf0f6a 0x14c40ae43c38b46 0x1764489879f0196 0xa0c487877b080a)) (q (w 0x9bc26785c30cf6 0x101603c826d09ba 0x10de2c184c10fed 0x178c2c1857f0809) (w 0x51c633875e880b 0x7a419d87410d2e 0x163c0cb8be70616 0x10dc1c783ab0f82)))) (q (q (q (w 0x133c1e183bf097e 0x1f143cc8583087a 0x1944327855b0ac2 0x178c20285250c86) (w 0x228c3da82430b86 0x10162fb839e83d3 0x178c2e181e91191 0xea426784ba83d3)) (q (w 0x10f60388b30886f 0x2bfa292c5210f99 0x1fdc3e0455b87f2 0xe8c2a28bca8aff) (w 0xe8c2bf869b0b06 0x23143e046438b06 0x144432187cd0a6e 0x1f32321c7410b06))) (q (q (w 0x21f42fb864714ae 0x1f14333838f0786 0x4fc0f487c30752 0x160c1d186430afe) (w 0x1a5e12686438e82 0x177c2b781b71205 0x191c3e6855d0b1e 0x15fc51e887d0bee)) (q (w 0xe3c0f487c30746 0xea43e283c30cce 0x1a5c3da87990b06 0x160c24785548ef7) (w 0x153c289845a9193 0x103404180b1026a 0x30dc3cf88c905be 0x1dec30f83d707b6))))) (q (q (q (q (w 0xefc3e387b718aa 0x190c23c80950756 0x17dc32387cd0bf2 0x1f0c1d1857f10fa) (w 0xf0c333838f03d2 0x1ed42c183a90f8a 0x1bfc0e840838d2e 0x172413780770c3e)) (q (w 0x163c2fb81970106 0xe3c51e83c310fa 0xea43e2855d0cce 0x11e40f487c30b06) (w 0x293c0e840838c86 0x25603b826f0b92 0x157404a81971405 0x172403b83ed06c6))) (q (q (w 0x7a451e87c30786 0x11e41d487c5071e 0x160c04184b50c86 0x315458887cc80ef) (w 0x9a43da80b70bee 0x1574333838f04e2 0x1f0c2c183a90f8a 0x1dc3cc864303d2)) (q (w 0x136c18b8994812b 0x15bc16f840f02d6 0x18842ef85e9152e 0xf0c3db887d0bee) (w 0x1574333838f147a 0x1f0c2c183a90f8a 0x1444321847903d2 0x25403b87990106)))) (q (q (q (w 0x17a43668620816f 0x25405b87cd0e1e 0x1f142ae8667071e 0x11e40f487c30752) (w 0x1e642c180830c86 0x160c1d1857f00ee 0x20e27d87c080ef 0x90c38684050c41)) (q (w 0x199451383dd05aa 0xd8c052897a812b 0x184c3a08a97089a 0xc5404a85fb0bbe) (w 0x5642ae87b50956 0x17242de87990f8a 0x13dc27f8af50ebe 0x20c07484290a6a))) (q (q (w 0xf0c1df84a90f8e 0x1dc0f48a3d0f86 0x201409a84771216 0x20e2c187c10996) (w 0x1f343398a790afd 0x20e2c187c10106 0x124420e843d07c9 0x1dc58284b901d2)) (q (w 0x133c1b985830ce6 0x3a204ac7cd0b06 0x20a052c50509e6 0x9643da81410a96) (w 0x144438785010f7a 0x20c2c187cd012a 0x2de1688bbc812b 0x139a0b5c7951895)))))) (q (q (q (q (q (w 0x151403b85830cf6 0x133c04a80830d36 0x133c5c440838b06 0x25604185830cf6) (w 0x191a0e8cb53152d 0x742134c6070a7a 0x10f41f2836315c6 0x1f142ae8775099e)) (q (w 0x124424483df0f7a 0x254322847f0c9e 0x1dc041842908c2 0xf0c0f487c3147a) (w 0xa1a03bc5830f6e 0x11442a340838b6e 0x1edc39180958a3a 0x7f40b580770f76))) (q (q (w 0x16bc5718b570ada 0x24ca0e8c0770f76 0x1f0c49d81d10c72 0x74603b87bb147a) (w 0x15fc0e886370f79 0x96612c87b483d3 0x1e4c2eb8ae31429 0x152c2a7842d08aa)) (q (w 0x1d7c12c8147050f 0x18dc3de893b014a 0x1edc0f487f70f82 0x1f0c03b87bb0b5e) (w 0x120c45240a5947a 0x126424e858f090a 0x15620f4c65914a6 0x30143dd425986e6)))) (q (q (q (w 0xf0e33d8be4862f 0x28e28885210145 0x28621ebc2710b99 0x18dc3e543db81ba) (w 0x1324244867b1712 0x12d425b86b487cb 0x2bc0a6808a880b 0x10841c4440f8156)) (q (w 0x1a3c26e402f805e 0x157a1c4c6230d56 0x1742102c2c3040a 0x1814410442d8cd2) (w 0xc4418686c0889b 0x19e41d68c5088b7 0x12de24984e2896b 0x12e62dc85611685))) (q (q (w 0x1140ec84930d21 0x179433c83df1152 0x12d41c0873304fa 0x124e25c85b90ac2) (w 0x15840c484b91831 0x9f4161829e8973 0x27da05cc0b913ee 0x19e405c8655059a)) (q (w 0x76205cc27d0ac2 0x2e42b081af1686 0xa8a05cc67918da 0xa8e0c485790426) (w 0x6341c0874913d5 0x12d42f185848587 0xd6c2bb43818ac2 0x158416183810bc6))))) (q (q (q (q (w 0x3821c0c0b904fa 0x2e425c87330be2 0x3862b0827d0586 0xcc3a484b506b5) (w 0x15840c482a30af6 0x2662151c0b904fa 0x158433c81b11326 0xe0405c873304fa)) (q (w 0x23cc00842c3911a 0xb3432a848b0706 0x9f42cb83b70562 0x15844548b4303b2) (w 0xb3630186790586 0xe062bd895106b5 0xe040c685e30e65 0x2e4166859f0362))) (q (q (w 0x15dc33c82c30ac2 0x167c0d883810e36 0xb0c05c8561059a 0x6341c042cd8cf2) (w 0x166c2cc81b106ba 0x19e416180b90ac2 0x15dc2f184928363 0xb0c0d882cd06fa)) (q (w 0x1c6c4e941b18ac2 0x15840d880b90702 0x19e41d98c508587 0xe14301800c859b) (w 0x219434f438186b6 0x19540a5867d0cca 0x15ec0c683fb06be 0xa8c0ec89390702)))) (q (q (q (w 0x167c2cc81af0bee 0xb0c05c827d0cf2 0x52e2b081b1059a 0xe1400689390c1d) (w 0xa8c1ae818d0af6 0xb0c05c827d0cf2 0x52c1d78561059a 0x123c48f40b98362)) (q (w 0x6341c2857c8297 0x2e62db80b88363 0xa8e2f8898b1289 0x9f444d824713f5) (w 0x1e8c00187a48587 0xede09e874e8703 0x1e4a1c1c3830aed 0x374200449386d2))) (q (q (w 0x13d407f44b9819e 0xa0c10e44db89d6 0x2ebc15381d5043b 0x138e2e0865f00f2) (w 0xfa204dc4d50135 0x14761ae835b0b7a 0x138a1bbc37717b5 0x6940f044e38352)) (q (w 0x1d945b789d10b36 0x16fc2b081850e92 0x2e745f4887c834b 0x13dc257455f8cce) (w 0x15b627b8744895f 0x48a2b7c1590e25 0x170c44c41238d1a 0x161626587888aff)))))))) (q (q (q (q (q (q (w 0xa8a21cc53d0871 0x16bc58c42a38642 0x166632e85a88b2f 0x22fa00fc675003d) (w 0x19743ba459f8a7a 0x17061b485d68b53 0x2722e6cb891635 0x8c4049409d8cda)) (q (w 0x2152049c0b10152 0x2132118c81b0b56 0xd722e8c8550b4a 0x223425081850fa2) (w 0x11dc54a45d787e2 0x306c1ba873c8c0b 0xdd62b08b43030a 0x183e00085a30cbd))) (q (q (w 0x135c03c840b0a39 0x102e30781870de6 0x1f2c06281530eed 0x1f2c23587e28c1f) (w 0x183c439446b8006 0x2e4205865908d6 0x564050440b8006 0xe761bc839c88d7)) (q (w 0x44006835d1629 0x1262307ca6d0026 0x180430d4613923a 0x183c2f284fd0c26) (w 0x196405c867907be 0x11dc00085a30902 0x1aa2307c40b0ac2 0x183c43086138d1a)))) (q (q (q (w 0x11aa205c0030816 0x2cc1f8460f89c2 0x21542d687b10bae 0x424a84a90b46) (w 0x2ce201840b0006 0x1141bc812f02e1 0x5c633a83890c0e 0x13740e288cd1841)) (q (w 0xde43c6857f025e 0x19d40b88539008a 0x5443bb412f88ee 0x1f2c3f18a2d05ee) (w 0x21841df85d70fce 0x1ec405985a3025e 0x420588550b5a 0x16c43d840b38006))) (q (q (w 0xc1e2812f909a 0x166a059c0b30002 0x19c432486b9045a 0x1d9c2d5877082e3) (w 0xe840c28682838b 0x12a437e422d8ac2 0x16d43d842f78166 0x2e43dd43899036)) (q (w 0x16d405c8798878b 0xbdc1c443c5878a 0xbde00080030166 0x15e4014861503ad) (w 0xe840c2822d034a 0x8c20d2c3750ac2 0x400180b305ee 0x1df41bc805e8167))))) (q (q (q (q (w 0x17e2c085850106 0x1752116c1e513d1 0x208a17bc35d06be 0xe8641883758006) (w 0xfc633d800f1091 0x102e3ea80b30fad 0x13762f189e31389 0x209212ec47b04b9)) (q (w 0x15e64198003000a 0x1944141812703b1 0x1ec400287a2824f 0x88411385908aff) (w 0x20ac05988388443 0x1562113c4d3099a 0x55c07e44398872 0x161635983ce81fb))) (q (q (w 0x21122eac47f1265 0x272180c0b30602 0x19e4180812f0ac2 0x218400085a30902) (w 0x2cc4cb8844813b 0x218404e88550002 0x2344b38776813b 0x1ddc0a782be811b)) (q (w 0x215407087cb1246 0x2343d8812f0b5a 0x120424a809d0fc6 0x218428c80010b46) (w 0x1cca046c0b3108a 0x105404ec0db019a 0x2534101801881c3 0x8c2180c7330fa2)))) (q (q (q (w 0x16762d1865f0b3a 0x60418086f30ba1 0x642d1859d02fe 0x1afa00cc08d0002) (w 0x11c58a43019422 0x1ec409785ad10aa 0x19a4000808d0032 0x6605988450902)) (q (w 0x291a023c0bd0931 0x226c183408d80e2 0x123414086c7115a 0x25c445c8732860f) (w 0x20ac183827d146e 0x89c5c544818032 0x20ac24081a3044f 0x13415341a38032))) (q (q (w 0x1ccc1ac807a8903 0xa7c16783410902 0x3e400c882b1016 0x1522167c0f702aa) (w 0x1ccc034848d9846 0xb3c329828107b6 0x3e409a81550a36 0x211400c882b01ee)) (q (w 0x308c4b042cf844e 0x68c16784d502aa 0x211428d80191056 0x9f44054549844e) (w 0x5145a2459d8172 0xa9a0a2c7571846 0xa8c28c88550e0a 0x206c14485870b3a)))))) (q (q (q (q (q (w 0x1ccc140880b0712 0x3cc0a2806100da 0x20ac16784d50a92 0x68c11388450032) (w 0x16f41de41458eee 0xb3e26a80f6844f 0xef603680610e65 0x1ccc24580311705)) (q (w 0xfa423083ad008a 0x13541ac808d07da 0x20ac1ce837d0a52 0x1ec42d688550032) (w 0xe762d1812f0712 0xde423684cf07c5 0x11424783e0875b 0x20e41d48083075a))) (q (q (w 0xe242d68855073a 0x4be3d885a3025e 0xe2606f86750585 0xe240ac828d1115) (w 0x11426980df0a72 0xa3642284eb09ea 0x134c1c4c0df01ed 0x2dcc3ab439d908a)) (q (w 0xe740ac81570fc6 0x21143d8828d10c2 0xe7651387e2851b 0x218433985890c5d) (w 0x56411682c9073a 0x1ddc07e8757026e 0xb440d188390a6a 0x14d45cb8b6301ee)))) (q (q (q (w 0x68c41c89d30912 0x13d402284f9051a 0x37c42284d309d6 0xd2c505808c81fb) (w 0xc1a0d1c0df01f2 0x2cea08cc8ad0232 0xa455a807b09c2 0x51441c89d30912)) (q (w 0x3f42a28155029e 0xa606f80f90712 0x37c005863f01f1 0xef456d848c8017) (w 0xa444d8119048e 0x68c005827d01f2 0xe2409a80fd01be 0xa6611854e8017))) (q (q (w 0x1f8c13e80b7113d 0x2de123886101fa 0x37c13e889b0966 0x3f40a280b681fb) (w 0x132441c827d1136 0x7a2005c0df0016 0xe44f088550cce 0x3340708733025e)) (q (w 0x21641618c07017a 0x19cc1568197048e 0x2c41580191072 0x33440340b784fa) (w 0x266a07ec27d01b6 0x1d461a8a2315a6 0x17ec2a587570a22 0x5043d8854f089e))))) (q (q (q (q (w 0x3842ec4119899e 0x2c41580191072 0xc2c05b881b0232 0x1f8c13e82ab055a) (w 0x20ac00c88390ce6 0x69411840b78016 0x38600585a31482 0x21842908b930fc5)) (q (w 0x2b6c2874119816e 0x642ec8838825f 0xfaa0a2c00b1056 0x28ac2e488451742) (w 0xeac25d851100f2 0x36c26780cd0e66 0x2c41580191072 0x19cc3564145828a))) (q (q (w 0x2c41580191072 0x3e4510863e8347 0x7a656d854a834b 0x25e4308097016d) (w 0x18fc61184a10b09 0x206c070805700e6 0x8b6005882b028a 0x2b6c08c89671521)) (q (w 0x7a204bc0970d36 0x2b840d1428d826a 0x262c1a08345051a 0xa9404b8aed0232) (w 0x211404b80f10347 0x20e415281a5099a 0x25e005882b0032 0x46409a81550051)))) (q (q (q (w 0x8b407941a5828a 0x71c1e1422d834a 0x8b442284cd01f2 0x20e404b81830e66) (w 0x25e005882b0032 0x59c0c285c11099 0x51440d80e10346 0x19c07c84cd108a)) (q (w 0x20ac00c8839012e 0x31fc4fe40978016 0x3b405e80191072 0x2c4158659012e) (w 0x22f2070c1a5108a 0xd941b588670a5e 0x218418a849d0932 0xe405e885901c2))) (q (q (w 0x20ac0a2881b0cb2 0x36c06687330016 0x21140ac87e3012e 0xadc05b40e1834a) (w 0x38407d84cd108a 0x20e404b80cd0c7e 0x68e005882b0032 0x69624184850dd1)) (q (w 0x2184023849d012a 0x133442286590346 0x1ccc01c80e101f6 0x2f406d80cd0c7e) (w 0x21640a2881b012e 0x2c41580191072 0x12740d28498812f 0x1c3)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6980034645),(1,16979255381),(2,16980287575),(3,8818295833249102749797),(5,16913178805),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,16912146517),(13,468412297619251205),(15,140203303690433),(17,515044718053547161499015979150),(20,1135017066924613664),(22,1148544913942175945),(23,116561655931021),(34,138553096519884),(35,81921401593938),(47,1040457423105220809),(59,139101711269940),(63,3837377684775725768740),(64,67),(65,127008962699471),(70,138551955177609),(71,68010047270111171421732997),(72,1144000075715584033),(73,62871743399174749788635270),(74,69825498570825),(75,16912916649),(76,140200685994141),(77,14295834757),(78,138550613024902),(79,139650929770524),(80,123709957939360),(81,810701265616502836),(82,1139536063876202548),(89,15100207189),(90,1144040764491153513),(91,1148556456330960993),(92,15504023733),(93,945858736420978835),(95,1324114368627269641),(97,126459139653737),(100,1008912429335969844),(104,6678478045741919027240),(112,35062759861416726670508038),(113,959366238379032733),(116,981897982156111924),(126,135253286363285),(127,981897982156013608),(128,617050326775963686),(131,981890832444645522),(134,1148557006153785504),(135,106113677393948),(136,238715522013962260),(140,138551351484513),(141,127007486189744),(142,4501428942383385927713),(144,140204511649982),(145,140202833830081),(146,140204712902837),(147,125906095292585),(148,139654486990996),(149,7121168344774156394517),(151,1144052850327298077),(165,9335160511064878801074),(169,15101075613),(175,129757876101316),(176,140204712976565),(177,99515802632276),(178,123709958062225),(181,4685941424615320100941),(184,77078282337941882249027756),(187,10773132750418941878276),(188,10773348923201055662084),(189,626467786025566774630070681732),(206,1324083581899038726),(207,1139527817538895912),(213,864776896872185889),(216,8707894651364148945029),(220,882804489857040436),(221,1148557009710751933),(226,1035937875927834652),(232,76472970616640665281011764),(236,12483674284),(237,69823350931485),(238,15503704236),(239,140204712632477),(240,103915996954781),(241,1769972931565568044),(244,139654888955936),(245,864795044384989340),(246,118211594494087),(247,106115557081245),(249,157908631861059581364281974464574323326982),(250,9298230997419579539660),(251,2353017036080757977688354706538532),(253,106113610784913),(256,12953493664),(258,12819341489),(260,139100369068205),(269,17114579116),(270,105015374389413),(272,4353900032386247680047),(273,139101174472878),(275,8597146621932096512134),(276,139100905971886),(277,140204712632501),(279,1144049557161975974),(280,138553901777001),(283,9113718510239037694120),(286,15571148975),(287,16040190086),(288,571992890830880815),(291,17114218668),(292,4362461201),(294,16980123793),(297,1031441426750709908),(298,495452590436827177),(300,8302034751045911183412),(302,8301823051074750234764),(303,35737685065757),(306,106115489857681),(308,140204712845519),(316,53331481927712),(317,1148553160883183793),(319,1004359347591594057),(323,2353017036080721124740851546210336),(325,1139548157161939118),(328,32988905898004),(329,1148557009710751925),(331,14966071361),(332,3726625148993387438100),(333,900801844728102964),(334,1126006022332702874),(337,125907034955957),(339,1556646),(343,16510337205),(345,1148557009710751934),(346,12953534641),(348,1148557006153965749),(349,140203236270257),(350,876630),(351,12953321629),(353,135252816601236),(358,1044962122311327879),(359,117111478550676),(362,14905446628856040898589),(366,522464290046124052),(367,981902929958609095),(368,436884902009708561),(371,1031448024156020871),(372,609136020865042665327647940745),(373,1148557008301646014),(375,122105418783588687511167017),(376,1139534414608859200),(379,972895726811005060),(381,4685941425714831745097),(382,382843355278901268),(383,140204712566957),(384,9298028306845488439452),(386,1144040762612105321),(391,122106193731489567527477280),(393,9076811516241478590662),(395,7379508330749369942033),(396,69826371108911),(397,139649050722388),(399,15503728812),(410,1139516820744904864),(419,9335097462319832735945),(424,80273342496835),(425,124809201172684),(426,1062975420302393508),(427,122105418783584289129087008),(428,125908377215123),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(435,4685936917166730846270),(438,110513872036009),(440,1062973220607885481),(441,14027227188),(442,1139536064278200407),(443,8560262144832491298952),(448,1139528367697362984),(449,71335183677961896652873934),(453,131406136795343),(454,1026937276964839556),(456,8560329687829369372808),(459,727944410248868925175312482327),(461,123708011511848),(463,6612357717889013334045957464637512),(464,1139536064413335652),(467,65289669037080275546341511),(474,1035945575865450695),(475,1008885487811174433),(476,1035941177416278150),(477,127008023060627),(478,138548264181897),(480,14905446628856040955950),(481,14429765779),(482,8523427196330918617140),(483,74354435558486954620657696),(485,3837386678229943779335),(488,130857454854310),(489,92919471177861),(490,1139537714687410376),(491,1071986468787331217),(492,1144053402029162524),(493,972894631594369157),(494,69823350833181),(495,1108012517094449353),(496,127008023134409),(498,118211795648564),(499,9297771557680960929864),(503,6510272577),(504,69521425950599287018160275),(505,4280131070491999150116),(506,7969605993167550062642),(507,15053020595190753755202),(509,112709740839044),(511,46734143291397),(512,113809252466820),(514,77078245444445487419154622),(515,120406322233476),(516,118761551569053),(517,1013427578131185728),(519,515044718053547153251739172996),(520,32988906012692),(521,92919269851281),(522,140199880630407),(523,8560262140434176327816),(525,130857454641328),(531,1067447680156934276),(533,9408979019704268750876),(534,17047404663),(535,4353900032388126875727),(536,436900846203305999),(537,125355063803968),(538,77078356097894921062064160),(539,127008492937417),(540,77077323035183658147897504),(542,116011966808201),(543,7637744768020833730696),(549,1013429225250422836),(550,1139527260400418844),(557,1751958533525987372),(559,1013429776953188485),(564,139101174407337),(565,123709957939393),(574,76775349870719781553152165),(576,12751806599),(579,1035953271506542656),(582,9298059812246435643424),(585,486445941139349577),(590,5704810516),(591,12148048020),(592,125906229469331),(593,139652271947863),(594,60480052568102),(597,571992889958408224),(598,631424986975536369779006291990),(599,139103322095700),(600,1008892638194090080),(602,1044962122311213191),(603,1108009767845380243),(604,117111881113734),(605,122060287959238),(608,123709488226505),(610,1139528366354661440),(621,1013427027972522024),(622,1139536612960993444),(623,9372022476213258363054),(625,15503794345),(627,76775866352538295910121670),(628,8560302678878136598664),(644,138553499222172),(647,53332622712861),(649,69825498669088),(654,69823435981488475943780484),(657,1035937878343753792),(658,1144013267908943924),(661,123705862881296),(664,1108009218089877719),(665,1139490979067232343),(671,1139534415010627648),(680,572013783363952705),(681,52231164887063),(682,122060220809417),(685,139653010940109),(687,110621361542676137166618694),(689,15436906723),(692,125906699329705),(693,1062972121566273712),(694,139102516789344),(695,1148541614467711169),(696,292763115588919313),(697,1107994922492248199),(700,139103657705574),(703,92364815892520),(705,139102583685172),(710,1148557008368713909),(715,454910296508121096),(716,3984965150914137202761),(719,9408911453064871403718),(720,1148544912331448513),(724,55531042127949),(729,3800484189480675614761),(736,468429892288585764),(742,609136020532996765652469678228),(743,16846340286),(744,138553902006377),(745,1139538262832521392),(746,116005255422025),(749,46733606690845),(750,14647097636781151133702),(752,9335034403677772824780),(759,9335097462319832735908),(760,12953575596),(762,1135037413527748780),(765,35738288988177),(766,274854729019115366590001463342),(767,1648386740299874350),(770,9408884439714115428528),(773,8560262141533687955592),(774,9408884439714182652111),(775,123709756612801),(776,1144045712428351662),(777,140203236532443),(780,139103724937380),(787,35738289086493),(788,13429698115552707969092),(789,139104060145843),(791,9408812373322977894598),(792,69825297104947),(798,9076820523440800456902),(817,118761685516423),(823,1013429776953016372),(834,138003206561990),(841,1144052860663316666),(846,1130522268155240510),(849,1139523968308584512),(850,69826371108926),(851,8818075149170713075782),(856,140203706269886),(859,1751936540138848260),(861,118207835963539),(862,119989687954832939647385604),(865,1823994134176776196),(866,1842008532686258180),(867,945855437886095507),(868,35738154770449),(869,1044947826982125741),(871,981897982155915292),(872,8264843976389180268597),(873,1148548762434142399),(874,963875880353570880),(875,3318043),(876,123708548317319),(878,10810269458237556883522),(879,38387674840762030773149716),(880,572010483352510493),(881,3252519),(882,106115624304819),(883,1139534413736353968),(884,262470492295739760873408970758),(885,135252883783840),(886,1783483730447679532),(887,1819512527466643500),(888,1842030525603495980),(889,15503532179),(890,14499618272979467206722),(891,14942340130748496445506),(893,3837251556495415623687),(895,8744499848655498158178),(896,139103254085719),(897,99517480599709),(899,56631627014151),(901,16980123805),(902,3318087),(904,8449622194639703097396),(906,14610298737421724516418),(907,80273342496875),(908,756685010740740136),(909,108312969494662),(911,1026900988382969956),(912,900800198816596040),(913,4021795574921199894572),(914,954843394345042004),(916,1859774),(918,3006759),(919,864771401797632064),(921,138548264091780),(922,1143994578694602878),(923,963850593599782998),(924,1139516821281710215),(931,657604719426961424),(938,1139536613296578748),(941,125909182521477),(945,139102516682933),(953,123708883837075),(958,1040455223679312073),(959,9408969986663605567636),(960,140204712763580),(961,1008886589873487968),(962,59380540940324),(963,118761685827750),(965,382843355748802580),(966,125907840344228),(967,1008928926306238620),(968,116010624778388),(969,486445941139349572),(970,468429892288651341),(971,574473094970082794893888102536),(975,810728206269186100),(983,3837377684225969987616),(988,14497128581),(996,140202431144134),(1008,70126147101307335890870441),(1012,35062686146492527439945764),(1013,118761685328007),(1014,3837377668281373466665),(1016,1148557009174143191),(1017,1035946126091026566),(1018,1134992872366907445),(1019,1139534414608760884),(1020,125357748199465),(1021,123707206115464),(1022,19275956037725488262696618093675855876),(1023,3136216737647807332357),(1024,35667149065323535231688772),(1025,8449581680390435315848),(1027,1107994921686679684),(1028,1035946126090485833),(1034,5387097861545668386849),(1035,1062977069167222960),(1036,972894631594893445),(1044,9371648620261259255829),(1051,140204712960188),(1056,63777378828307),(1057,97867675975782),(1061,292763115253374996),(1064,32040260844939413081341956),(1065,1148557008569901247),(1069,14362771508),(1071,17114243244),(1073,1148557009710866622),(1075,69825297276990),(1076,14899929301),(1077,463922444504735766),(1078,1139536614907257008),(1079,4538430527368699109414),(1080,140203706269907),(1082,1148539965267435730),(1083,7969952822025367494789),(1084,130304208306228),(1085,628947897160002727295239962822),(1087,69823350833184),(1088,977373484559269928),(1089,119303454769224),(1090,8523409190730717511876),(1091,1139538264443338948),(1092,140204713025767),(1094,15369412741),(1095,851279296895164548),(1096,118211795378312),(1097,140204713017532),(1098,999917878962102407),(1099,1148541614467653767),(1101,99517749108884),(1102,135802303979668),(1104,981897982156275784),(1105,139103590424753),(1107,262470492037476332793191841836),(1108,127558852821167),(1109,126459138875433),(1111,106115624304809),(1112,968384434159108228),(1113,76473265998790206305050800),(1114,16510238783),(1115,17114316978),(1117,963869836059918422),(1118,32039670540121858879045636),(1120,12617949332),(1121,963850594338021462),(1122,6510329873),(1123,16980025501),(1125,572024229798355023),(1126,17114325164),(1128,631406847849362325410199158806),(1129,1044941227764777096),(1130,4280113056093489889316),(1131,88521222914112),(1132,46732801245204),(1133,572022030372397118),(1134,1139541563179573456),(1135,122060287959206),(1136,1026943871617933408),(1137,76775497444674020832575662),(1138,4280027468456700321821),(1139,1139536613296578734),(1140,1144045712428294318),(1141,963863238788849750),(1142,1144041864137384101),(1144,14429864102),(1146,139101174366365),(1147,968384431541878929),(1148,118760745992337),(1149,137997233078366),(1150,972888031169323141),(1151,135252883652780),(1154,1148557009711120606),(1155,1139548157296091301),(1156,2150190453584585897409895756611588),(1160,1139536614974365892),(1163,126457260343401),(1165,3837377660034230853670),(1169,46734747541533),(1172,8412616123095850721344),(1174,130857454665901),(1176,14966071328),(1177,55531042127945),(1179,126459139391593),(1181,8412616116498780954676),(1182,292763116058705949),(1183,12617949348),(1187,12483526811),(1189,887272903971323924),(1191,1148557009711120574),(1196,7674624745369370738828),(1197,8781713125361339580448),(1198,1126035161941188755),(1199,1040437078246555688),(1201,125357748715625),(1202,7674566190327676371077),(1203,6510329885),(1209,972895731307806868),(1210,69827176357953),(1211,13825794191),(1214,139650863194285),(1215,9076811514592278274246),(1216,1108004270018969747),(1217,118761685827731),(1218,3837377677628094578708),(1220,1148555359034204353),(1222,1013427027099844741),(1224,1026924081684324520),(1225,135253286338695),(1226,314470321470415540720478142508),(1229,126457998540934),(1230,118758464290951),(1233,4280027476154355621959),(1234,1013431976446255264),(1235,1013428677844263072),(1237,8597223188624259563698),(1239,14496825477),(1241,12953551008),(1243,463926292795432998),(1247,103366240837765),(1249,126457259827241),(1250,139105000005820),(1251,123709487841416),(1252,463918595878494230),(1253,1139516820744831124),(1254,972894631594852533),(1257,118211795779765),(1260,1148541614534877382),(1261,1040457422433992870),(1262,3837283095438514528273),(1264,15503605895),(1265,1130533264211607716),(1266,35667370430758768689618982),(1267,1144019871287713966),(1270,1148555360443285615),(1273,16510263471),(1274,139105066721452),(1277,1144049558168707220),(1278,1148541614534877394),(1282,17114341557),(1284,1148544912331448496),(1285,7969952817076222886035),(1290,4021795574921199894565),(1294,1148553159809417388),(1295,463922444504809545),(1299,69823350931488),(1302,69823350874141),(1305,9371972920119111884869),(1306,139652338819104),(1308,1144039663100477545),(1309,140202833797265),(1311,1026930678283706420),(1314,1148544910586355878),(1316,454896551270432809),(1317,103366241173637),(1320,6936790980428728803396),(1321,6644473876),(1322,1148557009710989502),(1323,8523620384),(1325,6510305312),(1327,140204712976574),(1329,1148557008100319422),(1332,9408812373322977894601),(1333,981897982156210240),(1335,69826908004411),(1336,8523620381),(1337,53331616145440),(1338,35667149065325183559393312),(1339,572024230804594735),(1340,1148557009711014095),(1341,71334297995501146074955838),(1342,2150175602838324310296637072474128),(1347,4353900032388327940143),(1349,954862087519248519),(1351,35667149065323536439697440),(1353,139101174407316),(1354,1148545463832150192),(1355,4280131071041889673284),(1356,139101174407332),(1359,69825297129531),(1360,1148544913740849353),(1362,103908211408928),(1365,972877036052947077),(1366,14429962421),(1368,118759403815059),(1369,572022031244599355),(1371,32040297616812779986280454),(1376,76471494859125663271723153),(1377,12064648055249806393410),(1378,14905446628855839596585),(1381,981902380337037398),(1384,959377234502000809),(1387,68916741670855888258367620),(1388,139103590383803),(1389,139654888955999),(1390,139104999669933),(1393,63777782014020),(1396,7822068058931142991945),(1399,85771571437601),(1400,8560262138234951311495),(1401,8560262142083443769477),(1405,1148555360443285679),(1406,3837359659931050475552),(1408,53330676514864),(1409,125906229469332),(1411,5922750837791199965689772211765252),(1415,1035950524204638342),(1422,609136020865042665328319463561),(1423,1044961021390258340),(1428,131404995559591),(1429,972865490375549061),(1431,139652338819167),(1434,74357424381469331744686214),(1435,87971467427973),(1436,1148541614467727558),(1437,999917878961578119),(1439,135255165485222),(1445,87971467501701),(1446,1108004270019092678),(1452,1035932379779498118),(1455,55531042054164),(1456,8449631216137508806790),(1457,887312492832915590),(1459,6510272541),(1460,981901280825409620),(1464,140204511650014),(1466,140202833731774),(1468,382841706011574301),(1476,1108004270019068111),(1478,5152358511344605742167895496630482),(1481,6510329921),(1482,292768063391268881),(1483,999917878962151559),(1484,53330676531248),(1487,70125667499474967975755911),(1488,14026547294),(1489,138003609223383),(1494,118209647952019),(1495,15503605929),(1496,1071986467646464175),(1497,1013428677844263047),(1500,117110136520868),(1505,7969930299079227113605),(1506,1013431976446263489),(1507,1108007568822436055),(1509,139653010940110),(1510,591805464962424588981524570308),(1511,1148557008569802909),(1514,1049465172316979241),(1515,436884902144081949),(1516,65289927291497307614773383),(1517,8560262140434176311432),(1518,118760745992327),(1519,53330676531260),(1527,887308094182588581),(1530,17114341542),(1534,16510509246),(1536,792726454291046533),(1537,1148555359906750654),(1538,53332622778385),(1540,8265105231901107585169),(1541,123709958054086),(1543,69521536667095274670841990),(1545,140202833797318),(1547,292763115857453076),(1551,8412679160296561352741),(1553,1135017066924613713),(1556,1071984268623061157),(1559,1008926177124515936),(1562,122060287959250),(1563,122060287959187),(1564,1139538264443191472),(1565,76473265962750964663812252),(1567,8191327264454791561351),(1568,1728702),(1573,8523620432),(1575,139105000063037),(1579,468400752277233669),(1581,17114243238),(1585,15101075644),(1587,7969889742489767706758),(1588,71335183677961894102401192),(1589,382843355815911461),(1592,15089914069593136472110),(1593,8560257638483816398993),(1595,9076770979996205637767),(1596,1035941177416278183),(1597,16980123808),(1598,16980385985),(1600,851244104804614164),(1605,105007723020320),(1607,292768064666312721),(1608,17114341554),(1617,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef46118adb0a8d 0x25407080bd01e6 0x3c430865910b2 0x2c415881b0072) (w 0x68e2668662828b 0x6441c8145108a 0x2f720a2c00b1056 0x9f447841a5899e)) (q (w 0x20e40d28144838f 0x516005882b0032 0x1cca116c5b71099 0x19ec094428d804e) (w 0x6441c8145013a 0x2da0a2c00b1056 0x2de0a28845140a 0xade266849113f9))) (q (q (w 0x133444b809d01e9 0x51405b82b7011a 0x2c41580191072 0x14dc1c586aa811b) (w 0x19cc26689fd0c96 0x6441c8145016e 0x2132164c00b1056 0xef403d85970362)) (q (w 0x25c07a8c3f00ae 0x193c046881b056e 0x108c4ec838f13fa 0x19cc29882c9008a) (w 0x20e426681450a6e 0x2dc005882b0032 0x27f423f8659008e 0x6441c84cd028a)))) (q (q (q (w 0x23605b800b1056 0x2cec248828d0f21 0x4bc3bb40b7897a 0x1d5c0ab814d108a) (w 0x4d4430887f04a2 0x276407e82c2825f 0x2114266812f0ce6 0x6441c87e30232)) (q (w 0x2343d8800b1056 0x24c405b4097812e 0x20e4339813501f2 0x25c0ac88450032) (w 0x2de005882b011a 0x12fc28883ab0919 0x274023847f10ea 0x20e43398155026a))) (q (q (w 0x56442286590032 0x2c415808d012e 0x133c0144047816e 0x4d400c8839008e) (w 0x2114005882b02aa 0x7a4046809702b2 0x4d404b8159108a 0x169454b400b811a)) (q (w 0x4d451a40298cae 0x2360d48390808f 0x1f2a04bcb290809 0x13ec3e5409d80ee) (w 0x14c45cb80e8816f 0x3a41dc897e8233 0x100c53c850c81d3 0xf94339811901d2))))) (q (q (q (q (w 0x23e2074c25902a2 0x1d4633411982aa 0x11442a6412f8756 0x2160428958828b) (w 0x302a146cab3114d 0xc1e1d782c98a6a 0x1f043e585830fee 0x7c42fe828c8697)) (q (w 0x18641b18bef15fa 0x12ac13c85130372 0x19942c087b70f8e 0x159403b87bb036a) (w 0x1dc0e883c50282 0xd2c3e687bd036a 0x9343e541b98f96 0x14942a384590e82))) (q (q (w 0x6e43da809d0f76 0xf9442d41b98696 0x49a0dcc1b9051b 0x1f342df81d1047a) (w 0x160c5d783e50f7a 0x7463e581b90f32 0x1e7c0378c0101f1 0x19e43c3822f0766)) (q (w 0x6e43cc81a90de6 0x216c0e887c10896 0x8f40938a3e83a3 0x7442d184e3175e) (w 0x210a093c1b90f32 0x49c2c0869b148a 0x193c1f041b98352 0x297c3e541d19542)))) (q (q (q (w 0xa343de422f824e 0x17ac1b98620847b 0xcec12186010f96 0x233419187b50282) (w 0xa36093822f0616 0x8f40598a3b0f7d 0x1d0414687c1024e 0xc8c3da87990bf6)) (q (w 0x49c0dc822f0616 0x27405b80e8824f 0x12f204ec127099a 0xcb44be84cd17fa) (w 0x9ca04ec09d0cf6 0x15dc2be81eb0396 0x24ec43c89c50c42 0xe2c24b893306c6))) (q (q (w 0x9640b281510fee 0x193c3e580770f76 0x12f4337864b08fe 0x196419684cd0a62) (w 0x29204ec09d0cf6 0x14d428887cb0e22 0x27604e85370f9a 0x2de04e8b930f81)) (q (w 0x2941858aa51389 0x1f2c343826914c6 0x2dc28885210f9a 0x27604e87c10282) (w 0x2743df85830031 0x29606a8b2a813b 0xcec10c821f0b21 0x8f205bc6670442)))))) (q (q (q (q (q (w 0x1dc18b409d813a 0x1de04e87cb0146 0x130c61a864d012d 0x19ec6208c9117ea) (w 0x9343da40978646 0x1dc3a087cb013a 0x28e620855480ef 0x2743da8c7d0f95)) (q (w 0x109a03bc0770f82 0x2cbc4b3409d842a 0x228c4c882b481d3 0xbd43738335024f) (w 0xbd4093416582b2 0x11c1a7412784da 0xd2415c8165105e 0x2692023c2f5024e))) (q (q (w 0x185c5e641658a72 0xc8c33a834d04f6 0x1ac410286208373 0x2b2c29c860708ca) (w 0x178c4e284ed09f6 0x297c41941cb8d0e 0x13b427d8aca83d7 0x88617a8076842b)) (q (w 0xdd2117c6450585 0x14407423d800a 0x9ce3bf807684b3 0x20aa13dc27d1771) (w 0xd3a146c8390032 0x187215cc2f5024e 0x2f1a18bc62509be 0xd2e33983358a76)))) (q (q (q (w 0x86a1b5cb6312e5 0xc0447f43738a6e 0x17c433d8aad054e 0xc2416282aa8603) (w 0xc2637282aa858b 0xdd663e81530601 0x31f4155827d0589 0x16f41d48af2858b)) (q (w 0x14d4189850c8713 0x184447483f90806 0xcfc10986210627 0x11dc63e85f10642) (w 0xd14375433f8cf6 0xb140f28312868b 0x19ec23b8c7d0c42 0xc4e1098374858b))) (q (q (w 0x19ec19f83450589 0x173c4c442c582a6 0xb121a2c67b0646 0xd1433d83090626) (w 0xb1626584770712 0xd14162833f18c5 0x11dc265838902a6 0x19a43338832858b)) (q (w 0x13a4113808e8627 0xfe400484d700e2 0x32047c2c506f6 0xe94442422789d6) (w 0xd0e1a18b58867f 0xcfc0048b0f08d5 0x2f0c268837f044e 0x89e23b84d106fe))))) (q (q (q (q (w 0x31f430781530a19 0x20ec059882c867f 0x23c113833e86eb 0x2cc3b4408f858a) (w 0x2cc5b442278ed6 0x56437542c59596 0x11aa1bfc6750646 0x3da1bfc37f0a86)) (q (w 0x13440ac86d90972 0xcfe307833f06fe 0x132c4c1853105bd 0x1304008437f8cf6) (w 0xe2633d84cb0a62 0xe24265837f05ed 0x238a047c08f067e 0x17c419082b50bda))) (q (q (w 0x184219fc3f9063a 0x17b42de8621068a 0xc040f282670d96 0xfe423b8c7d02a6) (w 0x20cc059882482a7 0x10742d081b88603 0x56426b846b0a86 0x54c1fe83f908ee)) (q (w 0x23e63e881b011e 0xc8c0a9ca571039 0x6e61a78349026a 0x99c0dc82f91035) (w 0x19ec0dd81528373 0x31ec0018135101e 0x19ec40741539036 0x22bc48b83090002)))) (q (q (q (w 0x54e0dc85f102a6 0x54e0a981b9063d 0x53c0dccc7b1035 0x23c0a9881086ff) (w 0x12241ed80f882a7 0x206c06e82590992 0xe2e52f881a8713 0x21a21c8c2591035)) (q (w 0x19ec2648489171a 0x966191881b04b2 0x23fc40d873915b9 0x19341428721035a) (w 0xe261c482ab054e 0xe261c4867b0721 0xe221c8cc7717e9 0x54c0dc880d04b2))) (q (q (w 0xa2c03b4153811e 0x2e00580768373 0x11b436585bd067d 0x1d8c61d42598646) (w 0x45c0c885eb04b2 0x49c52587550692 0xbd454c8a930572 0x1dc13e800b08d2)) (q (w 0x129a08bc153011e 0x64c018803509aa 0x240d982ac806b 0x49c0aa8088824f) (w 0xc842de8035042e 0xc7415a85f104b2 0xd6326864b0c82 0x11842a088691595))))))) (q (q (q (q (q (q (w 0x239c63d80350c4a 0xc7415a82590642 0x140c00286990d12 0x15aa01ac5f10bd6) (w 0x30ea044c54108c2 0xad412c803511ea 0x23c2f885eb063a 0xd60a981170512)) (q (w 0x172418b80790119 0x17c415a85eb006a 0x88c190831d02a6 0x1c0441740358642) (w 0x41c0078342811b 0xad4320829d09ca 0x22bc63d83490612 0x99c0ee400f806a))) (q (q (w 0x3e01a800f0692 0x19e445481af167d 0x307c1f941078b7a 0xe02093c7a51062) (w 0x1411e878502de 0x49e32d8579024e 0xb7c203807107e9 0x1a5432a8275050a)) (q (w 0x158c168865b0bd2 0x64e267867b097e 0x64c044c4e10111 0x49c0518c410e72) (w 0x88c083825b18f6 0x96c04480a2820f 0x28e4ad808c8113 0xa9a093c23d1061)))) (q (q (q (w 0x23459780a30472 0x177c63d8089026a 0xd40a9808f020e 0x45c007822304b6) (w 0x178c3948c688113 0xa240a980890b86 0x3c17c8035022e 0x54c007822306da)) (q (w 0x12ac1e0830e801f 0x2261c2800c806b 0x28e3b480030ed5 0x62083cc050e95) (w 0x1841af40198006 0x1da0a9c0f5014a 0x294403b419386d6 0x1e841b487a2835f))) (q (q (w 0x8e622f8af283bb 0x22a12cc00d06bd 0x22e05780a9040e 0x81e3ea80030fad) (w 0x143212cc01104b1 0x100c1fc855902a2 0xa2e179807684b7 0x14f431784431209)) (q (w 0x9a407f429d8ce6 0x310215ac50509e6 0x32420f6c1ed0646 0x7b438c82f3850a) (w 0x133c06a80f683db 0x1cfa0f6c1ed029e 0x25c2888c0503f6 0x7b60f687a1029e))))) (q (q (q (q (w 0x1d7409d8931012d 0x292c03b409783da 0x25c5b387a483db 0xbd6281838083f7) (w 0x1ec217cc0190f49 0x25c0fd875d05ea 0x14e426d40978f66 0x25c44041fb8ab2)) (q (w 0x119426d42f5892a 0x1e9c17a815903f6 0x3fa0fdc7b3012e 0x15bc4d38471178e) (w 0x14dc33984cd02b2 0x7ec3d180b30f4a 0x25e3d980970f4e 0x1ec20fdc0b30f45))) (q (q (w 0x25c1df869b001e 0xc3e1d18bd885eb 0x258a11cc77d0471 0x2e4a18bc9170106) (w 0x16f4302431d8a42 0xcfe27d80fe8643 0x2ec43564343934e 0x145c0a2436b8c12)) (q (w 0x35e06b8076828b 0x209a140c28100ed 0x1da21b6c859000a 0x16ec3f043898276) (w 0x5f60be8076873b 0x1da150c2a100ed 0xa7c03b42af855e 0xb961728076853f)))) (q (q (q (w 0x1da06fc0df00ed 0xa2407342a5854a 0x336066807681cf 0x1da069c0d300ed) (w 0x39403b40db81b6 0x60e0c1807681cb 0x1da13ec27d00ed 0x61403b42ed85da)) (q (w 0x6260c48076830b 0x63a0c6c18d00ed 0xa240ca418f8512 0xe9649f8076832b) (w 0x1da0f0c1e100ed 0x26fc03b43ad940a 0xf164e68076875f 0x1da1edc9d300ed))) (q (q (w 0x226c03b42098412 0x8a6114807687cb 0x1da1f9c9fb00ed 0x217c03b422b8456) (w 0xff64e5807687eb 0x1da201caad00ed 0xbfc03b4125824a 0x1016460807685ff)) (q (w 0x1da213ca0b00ed 0x38c03b444b90ee 0xa4e149807681c7 0x1da068c0d100ed) (w 0x2eb403b445f96c6 0x58e0b1807688d3 0x1da235cbcf00ed 0x1b1c03b446d9772)))))) (q (q (q (q (q (w 0x129e5818076891b 0x1da24fc49f00ed 0x2ac403b44a18942 0x12e655580768967) (w 0x1da268c2891515 0x27cc03b44db95a2 0x138e446807689bf 0x1da272c9f500ed)) (q (w 0x316c03b4513918e 0x4a609480768a2f 0x1da292c56900ed 0x227403b42018402) (w 0x14e638180768a53 0x1da0bdc28902f5 0x8dc03b416182c2 0x15063fd8076846f))) (q (q (w 0x1da144c289111d 0x163403b4415882a 0xa8e15180768a87 0x1da161c2c300ed) (w 0x2e403b41b18362 0x71e0e380768173 0x1da07ec0fd00ed 0xae403b427b84f6)) (q (w 0x11e02380768573 0x1da2a4c8bb00ed 0xe7403b422f845e 0xcd6266833480ef) (w 0xa4606387ff0521 0x8021cecc7d0519 0x106c1a9420182b2 0x18b443743538b36)))) (q (q (q (w 0x12242638a688837 0x13b427d82de8aab 0x1a3429d86aa8ad3 0x17c3ed456b8ce6) (w 0x12e60ab84b880bf 0x29aa21cc5370871 0xb722b7c2df0c16 0x170c2bb42dd8cc2)) (q (w 0x10122bbc3790bca 0x88441c458381be 0x20e22c2c7d70b06 0x161e16d876b09fe) (w 0x16264a782050c39 0x1d322c6c1670541 0x166e1218251014e 0x20ea253c0df094d))) (q (q (w 0xc2c18a82af0cea 0x134c07b459d97be 0x161406f859d105e 0x173c16884048b9f) (w 0x1b243a645cf81be 0x16142ce882f02ae 0xb4425387a50b9e 0x2712253c0df080a)) (q (w 0x20e41d2818909ca 0x35c3b5418985a2 0x139609a813901e6 0x20ec185827d116d) (w 0x6242728a270672 0x1632250c4a111d6 0x15c46181bf0502 0x4e43b5458581e6))))) (q (q (q (q (w 0x65c08085408b1b 0xc2c0a182a70ed6 0xb8419b833d105e 0x8ec12e410184a2) (w 0x78408a8197054e 0xa7c2c288c3091a 0x5340798c09045e 0x1d3413e832d01ae)) (q (w 0x2e441985ad0202 0x129c0c484a10f4a 0x12341638946822b 0x230c2a4899b053e) (w 0x4043a6827d00c2 0x1e9405c88330b5a 0x78608a81890942 0x14415384e51915))) (q (q (w 0xfe4233808a80a3 0x59c394857c8117 0x27419b81bd0616 0x2bc0548243005e) (w 0xed402a819708f6 0x20cc2d684d70116 0x1f42cd402f81f6 0x20bc0a3833d0226)) (q (w 0x2f42a48051005e 0x1d3427181e101e6 0x2e441985ad0202 0x129c0c484a10f4a) (w 0x3a2017c1150ed6 0xce4417830b116e 0x1dac017813502ae 0x16b4080874d022a)))) (q (q (q (w 0x1e9413e80b91066 0x20e2017c1890942 0xbc3eb8047808e 0x19d40dd8838805f) (w 0xc8c33a83090fae 0x36412940518fae 0x10f426a880280ab 0x118412c407d86b2)) (q (w 0xd64245807d0832 0x22e23183a680fb 0xfb41f1806906b9 0xf9c577854e813b) (w 0x1594034801109e2 0x113c02a8495077e 0x27423084790832 0x1f41ac88190b86))) (q (q (w 0x5ea054c37d09aa 0xd841f4850b00f2 0x11dc054835d080e 0x20642e1809d0832) (w 0x135403e83c500aa 0x23202ac37d06b2 0x194045407d89ee 0x22e00c857e80cb)) (q (w 0x1ec204ec4f70f61 0x10436240a98a06 0x3a618e879a815f 0x67a080c31d0f65) (w 0xc743d3411384d2 0x44c3d94115813a 0x1ec404587a5022a 0x1e6c53880968227)))))))) (q (q (q (q (q (q (q (w 0x1e9c054875d0226 0x29c43ae409d813a 0x44e2668c348153 0x4561b284550791) (w 0xfda0bdc0c505b9 0x106a0c4c5270a5e 0x67e3358a770432 0xce409a84cd0871)) (q (w 0x2cc3d282eb0616 0x1eca0f0c09d0f46 0x13b407f81e103b6 0x76e3ae87b109f6) (w 0xa7438c865303d9 0x14d42668b97056e 0x192c22184c283c3 0x27142f186210c82))) (q (q (w 0x4d42ab887f0486 0x13ec27680ff0a6a 0x2743d180b30f4a 0x1e9426684ed0686) (w 0x1ecc04e87a30166 0x76c16882db03c2 0x13b407f8c7d0f36 0x2cc3d287b109f6)) (q (w 0x76e04e87a30eba 0x76e0ed84ff0f61 0x3820f0c09d03f5 0x1eb405e80d10072) (w 0x1b72068c09d0f46 0x840bc848306ca 0x5e623587b08043 0x27142f1836b0451)))) (q (q (q (w 0x1d740a3854f089e 0x1a1c0ed87a702f2 0x643d286730f62 0x25c3cd809d0f46) (w 0x176c3d141798d36 0x1a6c04b879b013a 0x7b415a875c83db 0x643d287b102f2)) (q (w 0x3820bcc09d0f46 0x1e9a0f6c6610bba 0x5e43d981db1896 0x1e6c451862083f7) (w 0x17dc0fd844f063a 0x76c3d387b10bc6 0x162a0fdc1790f66 0x1a7c31986351346))) (q (q (w 0x2743d186610a42 0xc5c0fd8c4b0cd6 0x1eac3d081db0f4e 0x13cc28280ff0106) (w 0x1e8c00c87a50f62 0x7ee0bc87b3013a 0x248c24e80950041 0x31446c82dd03f2)) (q (w 0x1e743d681fb0eba 0x1e840ed87a70aca 0x5e43d9809d0f46 0x76c05487a68043) (w 0xff2054c1790f66 0x344080879b029e 0x1e9c32c80950042 0x1ecc04e87a303b6))))) (q (q (q (q (w 0x1ec405487a102f2 0x3140b3884a8043 0x108c20e81b10afa 0x30dc32785070e32) (w 0x133c61a834b112a 0xe043ae80210f46 0x152c288809d0a12 0x51c2a2831d0f66)) (q (w 0xad43d840d18eba 0xc743d980d10203 0x3441f787a481a3 0x34417a879a81a3) (w 0x7843d340d18042 0x13bc07f417981a2 0x130406887a709fa 0x1e9c0bc87a50152))) (q (q (w 0x3fa010c02101a2 0x2a627e84ef0982 0x2a43d382f501d1 0xd2c28280fe8153) (w 0x2a43d987b104d2 0x17fc1cf40a9899e 0x1bd4384872b01a3 0x1e54229824914b6)) (q (w 0x24dc2ae86670a9e 0xc743d981d10f56 0x2743d1879d0f5a 0xefc25480210f52) (w 0x1e542178a7c81d3 0x1eb449b86670a9e 0x157404e87a30f3a 0x3fe01087a90f56)))) (q (q (q (w 0xc7407f81d10f65 0x1e6c1df814101d2 0x181c2cf40e985ea 0x10435b40ff85be) (w 0x1e5408a86db079e 0x1214391817702f3 0x170449981ff003a 0x19745718793012a)) (q (w 0x31ac2e04177893a 0x1c8a0bbc1770363 0x5cc3c9809502d6 0x1974571879d0fd2) (w 0x2743d180210f52 0x12140bc8b0682d7 0x24cc2b38723003a 0x2b8c3c98095093a))) (q (q (w 0x17040fe801d8cba 0x258c0bb816b0926 0x843d481dd0f3a 0x1ecc04e87a30f42) (w 0xd0a04ac0a90202 0x54426680a989da 0x844b141018f62 0x125c241872282d7)) (q (w 0x1e9a0b9c1fd0cba 0x1e8c17c80950202 0x130419f4095813a 0x1ec404587a509da) (w 0x5de29b81248203 0x25c3cd88e50f62 0x2543ae865d0f66 0x1ea40ee808b0f4a)))))) (q (q (q (q (q (w 0x40404e87a30042 0x289c16881ae82f3 0x239426680a9026a 0x5e43d8839b0f36) (w 0x197408081dd02d6 0x2743d180210f52 0x22c3d280950eba 0x7740b582868153)) (q (w 0x1ea432e879d0f42 0x51c04e87a30042 0x1e92080c0950eba 0x1e9c080808b01d2) (w 0x31400e408b8152 0x124c2e08b5f03fa 0x25c3d081dd02d6 0x1e9c045879b05ea))) (q (q (w 0x2743d1879d0152 0x2543ae80210f52 0x862da86fa803b 0x6ba045c1830549) (w 0x1242cb409586d2 0x149400e403f807e 0x16f423c8c288093 0x2762d38598812f)) (q (w 0xf3c1e48017015d 0x20b4001883a802f 0x340448b1e8153 0x1d2c001874c8113) (w 0x2be19680508007 0x21fa074c4ff0b19 0x289c3eb41018486 0xb440e5883b18fa)))) (q (q (q (w 0x3a663e87d701d2 0x4e418a810114f5 0x85433e876b08ca 0x10b407489c509fe) (w 0x1f5c0e585e31076 0x13fc3b540e998fa 0x31f43eb824307ba 0x188c30185788203)) (q (w 0x124a0a3c5a30b4a 0x180c40786210bbe 0x119408081470236 0x8a08dc0e91062) (w 0x55c05084ff0892 0x172400e85fb0e9a 0x177c2f58599101e 0x4040a3831507f2))) (q (q (w 0x15e463e87d708ca 0x8e07488310236 0x172c3a681570141 0x31f43eb81b50bf6) (w 0x16a450a40a181d2 0x1fbc407809d00fe 0x28400e416b8aba 0x18d433f816b06e2)) (q (w 0x8c3108a7b088e 0x4040a383150852 0x15e463e87d708ca 0x8e07488310236) (w 0x19fc1cf836f1585 0x177c35085990052 0x8c31186250bee 0x51c08d85790aba))))) (q (q (q (q (w 0x1fbc41a83150202 0x3a44188c7d0fae 0x852011c4650852 0x207a014c67514f2) (w 0x10b410a802300fa 0x8e2a280291076 0x2d32014c0511075 0x109c225835b0756)) (q (w 0xf6c26d8055046e 0x2b5a03ec4890992 0x122426480df0f72 0x1f6023807d07b6) (w 0xa2c172894708d1 0x37c1ed845f06b6 0x14a4110850a8143 0x13c59d8b4d09c2))) (q (q (w 0x3dc07c840902b2 0xf6c20e84c901be 0x2841c3807c8203 0x1f602383db0202) (w 0x72050c0db01f1 0x884005411b83ae 0x28605083af028f 0x63441e88e10129)) (q (w 0x36c11082a50116 0x208405088830016 0x133407b408b80fa 0x11c06d808b02b2) (w 0x2c110829e8117 0x1e0c06682810143 0xe32045c08b0402 0x5ae18783eb0b86)))) (q (q (q (w 0x5e64e28bcb1745 0xec40bc80951079 0x1e3a04ac5ab0d36 0x20fa0bcc4bb0ab6) (w 0x20840bc83b3012a 0x25640882210d36 0x2c04a83ab02f1 0x25619688d70d36)) (q (w 0x22c04a83ad108d 0x20f204ac07d008e 0x16bc41f801d00ee 0x32203bc5ab0b6a) (w 0x7204ac09501da 0x59c4c240c984da 0x72e0c2801c831b 0x3cc05e818d0749))) (q (q (w 0x71c151804d107a 0x20840d2881100ee 0x1f404580950806 0x270a03bc147008e) (w 0x68a03ec7f913b6 0x11c045807702b2 0x33414082a080ef 0x2561df81168117)) (q (w 0x4d40aa8ae90a9d 0x3f40768178822f 0x51e33d8221080a 0x37c26481010325) (w 0x4042a281468203 0xae40a782b90442 0x1de0058077008e 0x2c03b86730525))))))) (q (q (q (q (q (q (w 0x146c4104047808e 0x28613e80a080ef 0x2bbc3b681370e9d 0xae40aa81068203) (w 0xeb441685190016 0x37c41080950536 0x41e02382010142 0x245c033818511a5)) (q (w 0x1c8400085a30186 0x28406680db008e 0x16ac08380950b02 0x25602381070002) (w 0x72023c019008d 0x9f44f0406780ce 0x37c0238163104a 0xe42023c0950142))) (q (q (w 0x188204ac2f70ce6 0x2e245e540a18bce 0x56404a84bd020f 0x25633d889101f6) (w 0x7209bcc050e75 0xeec28e414783a6 0x10643104179899e 0x63620c861a830b)) (q (w 0x19c455083a90c79 0xda40d887ec8327 0x6c600e85b10347 0x70a0e8c267042d) (w 0x2fe0b7891b017e 0x74e27084231595 0x76e27085011595 0x1db400089c70ed5)))) (q (q (q (w 0x14e42d181390ed2 0x9840be81d708da 0x1cc09a827d03ca 0xf4a0ebc14107ea) (w 0xb0a0eec13501b6 0x205406681e18cea 0x75c20a832d03ba 0x1db4609822683af)) (q (w 0x14c07980d701be 0x137c28b81b3009a 0x4d40a081d70272 0x5041db40538cea) (w 0x19d406b82c283af 0x7e609c822683bb 0xcb40f041fb899a 0x33409c801483c3))) (q (q (w 0x7740f081fd81b6 0xcb413e805313c2 0x77626981fa80a7 0x7e20f0c13501ed) (w 0x37c0fe899d038e 0x77609a81dd03c2 0x2a0f0c0d707e5 0x1e0a0eec1dd0a26)) (q (w 0x154441741f98282 0x19e433d8811107e 0x35c07981e100ea 0x5040eb876d108e) (w 0x4d419681dd0272 0x218c0e9405380a6 0x19d446681251126 0x23720ebc2ff03a7))))) (q (q (q (q (w 0x221a0eec4770b86 0x6c439041e18b8a 0x1c7c2998737099e 0x6c6299873705ee) (w 0x1c940fdc4c905ed 0x6c629987370362 0x1ccc00281fb0e6d 0x178426782f683f7)) (q (w 0x10041fd840703f6 0x172400e41fd8e66 0x101c0fe88a083ff 0x1c7a0fec40107f6) (w 0x16d42d7801d03c2 0x282100c35b06c2 0x15f410185211742 0x1ccc2f1835b06c2))) (q (q (w 0x20dc0f287350c22 0x15f40af8289031e 0xd6c1b081e10bc6 0x1cca0afc4010e66) (w 0x520d8c15f0362 0x1cbc13688f514e2 0x7860d88733063a 0x43409a89310985)) (q (w 0x1784339835f06ba 0xfec399840703f6 0x104c3a3410d8802 0x2f4060801708b2) (w 0x1bdc39386290936 0x7e4539827907ee 0x1cbc4728ae3002a 0x6c40f08735021a)))) (q (q (q (w 0x1c5c0af871f06d2 0x7ec392866106a2 0x151439981fd0402 0x5e26682f6802b) (w 0x7ec2f080150f06 0x10041fd8733080e 0x43600c836c802b 0x292095c12b008d)) (q (w 0x5345a540a5829a 0x6c61928afa82bf 0x2b020f0c49107e1 0x19cc19a41e58606) (w 0x4be267812e83f3 0x157a0cfc21f033d 0x5340a941fd8b4a 0x806130801c82a7))) (q (q (w 0x72101c2630039 0x5f400e417f82fe 0x856135801c82fb 0x7210bc5c50039) (w 0x171c00e42198b76 0x8862df801c843f 0x72117c26f0039 0x1cc00e423784ae)) (q (w 0x1e603c801c80e7 0x72037c06f0039 0x1ac00e406380c6 0x60e0c1801c80d7) (w 0x720d0c1a10039 0x60400e41a98352 0x61e0c3801c8303 0x720e4c1c90039)))))) (q (q (q (q (q (w 0x73c00e41a7834e 0x7360e6801c839f 0x6ca00ec1d50039 0x6d40c841b3836a) (w 0x63e0da818e8323 0x178203dc1b500f5 0xfec2008407002e 0x21ea00bc73303f6)) (q (w 0x541b0867b0a86 0x101c2f0835f06ba 0x1ccc1fd81fb0802 0x32400e4015802e) (w 0x6d633a831a802f 0x46a0eac1a70e5d 0xc8c18440eb81d6 0x8ee32c884083f7))) (q (q (w 0x94e03783c30029 0x76212bc1a70029 0x1e1a12cc203046e 0x7fc1f5425d834e) (w 0x12c056426180f2 0x33c07b404b8162 0x9ae037898c84c7 0x9b607d84810029)) (q (w 0x52137c4d30811 0x2032140c0fb00ce 0x32c00a4287800a 0x3dc4d786630513) (w 0x31dc59a428b829e 0xa4e33d82a71882 0xa9a14dc0670129 0x1cc07d429d834e)))) (q (q (q (w 0x3dc3f582888547 0xca40d9428981f6 0xeec14283c3116e 0x1c403c8069002a) (w 0x41405d42b581f2 0x41644a81b28177 0x65c32689ed0949 0xc8c33a8bf51922)) (q (w 0x25dc21080aa8573 0x7fc117801d07da 0x174a055c46f07f2 0x2ac0ae42c783fe) (w 0x243f580948157 0x122414d40958912 0x11f40c7429b8012 0x74141825885c3))) (q (q (w 0x170c5ed42e591e2 0x110463c42f586f2 0x36c0c182a485f3 0xc3e0d482528607) (w 0x6ca18bc2db191d 0xa141e182ab046a 0xab410e801c846b 0x6840ec421d854e)) (q (w 0x91c4668283054e 0xc96101811a848f 0x211219ac1cb093d 0xd0e254833f811a) (w 0xd460d482210039 0xd664e48553143d 0x1ac1adc21d028d 0x17a40c6435d834e))))) (q (q (q (q (w 0xd7e2b08910831b 0x30ea0e4c1c911d9 0xab40d381a90fe6 0x17ac0e8862b084a) (w 0x19ec06483490be2 0xd8606488f483a3 0xdaa1b6c6730375 0x17a43c082290832)) (q (w 0xbfc1fa436b8d0e 0x20821bcc84506e3 0x15ac21585db09e2 0x176c410437d811a) (w 0x9a41be8c2f0a02 0x14143b64381811a 0xde41be8c2f0702 0x211404682690fb2))) (q (q (w 0x30bc215856a86f3 0x2343b682690a0a 0x9a42b6437d908a 0x20842ed837c8703) (w 0x1f64422808d0702 0x29ac304856a86fb 0x9a4339836b0452 0x5ec3ea438186da)) (q (w 0x1d8416884f1070f 0xe041b682690d46 0x14041c34391906e 0x1d84168839114d6) (w 0xe041b682690d46 0x13c41c64381906e 0x1f221c3c41d14d6 0x133c43a438d8772)))) (q (q (q (w 0x124429d838d871a 0x1e41f643918b02 0x12721cdc9810772 0xe6c267839f9252) (w 0x1d8406285810ce6 0x2d7c3e9439b8faa 0x1f54062839b03fe 0x29ac280836b0832)) (q (w 0xe043ed86730722 0xe6e13486a30ec2 0x8842b5818d14d5 0xe1c1cd87dd0c02) (w 0x63600a838104d2 0xe1e0b780c511b1 0x14ec5b883910fb9 0x1d821c8c2690d0e))) (q (q (w 0xdac3ea83870a0a 0x6341c88a6b0a02 0xe0413486730fb6 0x200450a418d802a) (w 0xe462ae809d11aa 0xe3629d848f0719 0xb4416e439b84d2 0x46c0ff839e874f)) (q (w 0x1bc123817f0406 0x1f543b080c5070e 0x3428285010fb6 0xd4a1cdc2690736) (w 0xe1c110895f04b2 0x180419385050ec2 0x14043ea836b14be 0x18042b582690fb6))))))))) (q (q (q (q (q (q (q (q (w 0xaec0c242598ce6 0x15ac00885e904b2 0x21420c2c2690c02 0x199c46c8175151e) (w 0x1d84062813b0aba 0x121c3ef80390d46 0xe043ed81850fba 0xb440fd413b84d2)) (q (w 0x19cc02380c505ba 0x5d63bb8495051a 0x1ac0ff81a7002d 0x20ac2648094802f) (w 0x16842b5804480d7 0xae442a40458c02 0x1542aa884d008a 0x3242022c82b1036))) (q (q (w 0x18041918c030c9a 0x11641580451012 0x6c435686010365 0xc8c1538c910c9a) (w 0x15411840958ce6 0xe9c1a441858ba2 0x2643bb80c50646 0x1d541ea41b18192)) (q (w 0xc3a0d9c5e31166 0xaee064835100ce 0xbe64c182f9186d 0x1bc0788253002a) (w 0x7240e840f180ce 0xd840d0822311fe 0xd0448341c98cf6 0xa9c0e6864d0be2)))) (q (q (q (w 0xefc07881c9055a 0x3240078c7b0cf6 0x6ca0e8c2bb0393 0x13720d9c8a30b6e) (w 0xb440b38c3b083a 0x213c2f182dd11b2 0x88e24a8387018a 0x5215dc1ff102d)) (q (w 0x3600680110026 0x1842008c4fb09da 0x7fc15d861b046e 0x179c10186248027) (w 0x5ea10dc21b042e 0x96a15dc7770fea 0xb9c00a425b88ca 0xe3428642e78eb6))) (q (q (w 0xeac45884e906f6 0x132c0ff826100f2 0xc9e0a882b708ee 0x2a540b8c92d02e1) (w 0xe144f143498c02 0x2f520c5c5f30316 0x119430386230142 0xd462698bc48143)) (q (w 0x62c00a85731671 0xdcc2f6862517aa 0x26240f0864b0c9a 0x3423886750a6e) (w 0x48e091832316ea 0x11940c5c4eb0019 0xa020f0c35109ea 0x134c0ac826304d6))))) (q (q (q (q (w 0x19c037801484d7 0x10fc4bb80a680cf 0x80408d801d041a 0x5fc12b406f80e6) (w 0xa1403340a7843a 0x8a40be83a48403 0x83633984df07ea 0xce210ec0cd0585)) (q (w 0x18c0e64257916a 0x69c0e34063834e 0xd4636a87d48503 0xce21a9c93114c5) (w 0x17ac1a9830b189e 0x5ca1bdc687048e 0x2741b4807f151e 0x77c41b88310aba))) (q (q (w 0x20cc40780a304f2 0x4040837b0626 0xe44426409d8bb6 0x46c1b1821715c6) (w 0x354043817f006e 0xa741428067002a 0x91c1018081116e 0x53410b806e806f)) (q (w 0x9245438757109a 0xb4c52d8a73114e 0xdc18583390676 0x20432c88550eee) (w 0x91c0f882790bb6 0x27442a86671036 0x74a01bc001057a 0x2c17f820d0456)))) (q (q (q (w 0xde0a08001006e 0x153c288844f0435 0x20dc0ef81c50a1e 0xdc0a082310186) (w 0x1be10b8434806f 0xdea043c5050ecd 0x27601b882b0282 0x7f4383872d0339)) (q (w 0x51405b823d136e 0x16ac1ca869b00de 0x3ec039874a816f 0x12b405b81350292) (w 0x1a1c40f83950cea 0x27426c882b0b56 0xde01b880d104a 0x454535838f0f91))) (q (q (w 0x1f6c5718391081a 0x1f3c13483811252 0x16ac1a886670cb2 0xdc3e987d50fba) (w 0x2a01bc0370fc6 0x4417837d041a 0x2084408883f0b56 0x4d412b4037806e)) (q (w 0x133408980fb0ca6 0x19cc29b82b700ce 0x2de1858626813b 0xa3204ec09d006d) (w 0x2cc04e80c38046 0x9a4008409d806e 0x51627e800c822b 0x14dc26681f904b6)))))) (q (q (q (q (q (w 0xdc04e81150fea 0xdc059809d0b0e 0x194c4c983b8813b 0x44c605825b0293) (w 0x4940054173899a 0xdc0bb800a82ff 0x2cc061409d813a 0x27601b809d02ef)) (q (w 0x44c60582690291 0x526339853702e6 0x19d40b9ca79095d 0x27601b809d1056) (w 0x27401b81490815 0x540338b36806f 0x5261b681fa813b 0x19cc0fd836d0361))) (q (q (w 0x21120cec037008e 0xd320a4c6730292 0xdc0648323022e 0xd140ce8821101a) (w 0x16ac4084117806e 0x6c600c8050833b 0x74e08b8037065a 0x2643b4807712cd)) (q (w 0x74c40f80c91042 0xdc1ce8117006e 0x2ac16f4037822e 0x60405387970196) (w 0xd2c0ff820301d6 0x19cc07d82b5048e 0x1de01b84cf00f2 0xe0409d839b0319)))) (q (q (q (w 0x13cc00640998fc6 0xc9a053c2690a0a 0x156413083a30ad2 0x1dc265853708ee) (w 0x1c4184077806e 0xc2c037801d129e 0xcf419c828d0486 0x40ff86750282)) (q (w 0x1cc4068400780f2 0x2a3c1e08c710e1a 0x50400ec55d14ea 0xb4414688371062) (w 0xdc1df869b000e 0xc4c41788351066 0x77c41b40078002 0x1be418876b051a))) (q (q (w 0x20c2055c5db0032 0xb4400c828d106e 0x2ae2d280aa81a3 0x2ac075c57910a9) (w 0x3ea003c077000e 0x2ae26b815100f2 0x1e03b8177000d 0x1dc00382070519)) (q (w 0x207c1f78820800f 0x1c03b87d5022f 0x218c16382c48277 0x189c19e830b0486) (w 0x2ac11382db0272 0x17d20bbc4ed0cea 0x46c107841f0aea 0x4e449e82430c4a))))) (q (q (q (q (w 0x89c23b81ff09d2 0x5dc03c84d70156 0x1dc00387d5006e 0x9f40a540078276) (w 0x5f41924077801a 0x13bc07f800c8277 0x1a9a07fc4cb09fa 0x4ec123414b871e)) (q (w 0xdc0ff800700f2 0x4ee29d800c800f 0x1e408d820b048d 0x19d40fd80c903fe) (w 0xd6a003c007006e 0x158416681a9061e 0x133446f40378432 0x22242c4889282ef))) (q (q (w 0x29aa0c6c6010ce2 0x1f8c13482590ad6 0x6a41e841d38c02 0x1c0f8c6010442) (w 0x1834238800c83f3 0x14dc5b886490692 0x15ac00641fd8c26 0x2c101c26906d6)) (q (w 0xcec1778338841b 0xc445628356841f 0x30411d4219861a 0x8f62ee87fc8437) (w 0x9262b085b9068d 0x9b212bcc5707fd 0x29cc37b4259935e 0x206a12dca5b04f2)))) (q (q (q (w 0x152a15ac767014e 0x64c42a412d825a 0x4c428882b794c6 0x10e36189090086) (w 0x5b4063801b05f9 0xc2c09680428037 0x10e00c82bd0102 0x64c2ff859110a9)) (q (w 0x4c4288851f14c6 0x70401e80410076 0x1a6c15a84cf0086 0x40c37887310616) (w 0x1b0c36b825f14b6 0x50412d821b0036 0x20418683110dde 0x6e0fc8019057a))) (q (q (w 0x6c068801d017d 0xdf40a0833d04b6 0x1bbc040832d0d36 0x328c371830d0622) (w 0x6e0fc8019057a 0xad42678931056d 0xc2c0a085db0077 0xf60fc85b50b5a)) (q (w 0x1064228a5f107d 0x1042ed803d00dd 0xc2c00d85ad0b62 0xea00dc1f90032) (w 0xb6c040825b0616 0xc443778141067a 0xee00c82bd061a 0x270a01ec1eb0519))))))) (q (q (q (q (q (q (w 0x10e0fc85b50716 0x16c44558a5f1099 0xec01e406f83f2 0xc2c00d86670082) (w 0x143c171401b8032 0xcb41bc8141067a 0x6c00581250a22 0x6415e845b0df2)) (q (w 0x2c041be401b861a 0xde201dc2d9065a 0x494288832d1726 0x6e00d803b0016) (w 0xee00c809900a1 0x1443398a5f0566 0x7bc0ba40418032 0x25415381ad03f6))) (q (q (w 0x19cc0fc80410fc6 0xdf2020c01900a2 0x6402880410292 0xb41c088548083) (w 0x7e42d6804300de 0xc2c00d80408087 0x1be1b8800a8037 0x8f4651401b8036)) (q (w 0x15dc00640958622 0x1f6c01687d28133 0xdac09d401f803e 0x2fe3398a6304d2) (w 0x2a068c23b0d85 0x192c08940bf817e 0xc2c33985370d5e 0x6c05980c30036)))) (q (q (q (w 0xc842de81708037 0x48623b86010242 0x23c13383bf0245 0x262091c1f90fc6) (w 0x22ac4e186490d1a 0x19cc29b81fd0d5e 0x2662d18b7503f2 0x2641808121101d)) (q (w 0x2660fc85ad0b6a 0x48633985371439 0xcb45cc837d00a5 0x1ba096c01b0676) (w 0x4c609680418082 0xea09dc3230fc5 0xe04191806f03a6 0xc8c1bc403b8276))) (q (q (w 0x4c4096806f8076 0x1445cc882e8263 0x4c6000801b0262 0x4542fd8a3b0ead) (w 0x30c0fc81310036 0x48a00dc1310002 0x298c09086b10c02 0x14408a813b0a6e)) (q (w 0x4c4000801b0243 0xb41ea881a8037 0xb40c6884c805b 0x7e42d885b50b46) (w 0x4c60b0828c8247 0x7c3ee83230085 0x16c42da85ad0b46 0x4b400fc1b103f2))))) (q (q (q (q (w 0x30dc17340438036 0x270c096c5370996 0x7e42d683011156 0x1b4a0a4c0430036) (w 0x18040fe880f08ee 0x7e42da85a30292 0x10c00d80b30132 0xc3412d86ee8037)) (q (w 0x133c63383ea8087 0xad42e1807508f2 0x1d5c04a80430072 0xcbc14883530eee) (w 0x91412882bd0662 0x10e2ed80810496 0x83a04ac14106a5 0x415e809984b6))) (q (q (w 0x31ca0a4c1f90102 0x206c2e18479025e 0x1d5c0a0814902c3 0x176c02180950eee) (w 0xcb4000865906f2 0x2560fc801b04a2 0x26604081410131 0x20dc3bb81610ead)) (q (w 0x50404c833905a2 0xde404a85db0616 0x9441968001057a 0x4ca04ac1f90036) (w 0x2fa099c51f0862 0xbfc00540bf812a 0x25604a80bf119a 0x4ec01d885306f1)))) (q (q (q (w 0x1dba01dc0950082 0x7da04ac84d014e 0x1fb431d827706de 0x1bda05fc16f1492) (w 0x296c08181330f5e 0x504081c21b0dae 0xb4c19780810bb6 0x91432c80bf0782)) (q (w 0x415e801b03f2 0x1da099c5db012a 0x4cc005826906d6 0xec2b1867306f2) (w 0x1bc020403b865a 0x49201dc03b0083 0x1be2ed850f0a22 0x2fc2d983330039))) (q (q (w 0x20dc1d081d7048a 0xa34037876b03be 0x4028801b0d36 0x20bc189865903f2) (w 0x415e803b1066 0x11e461c8854803b 0x270c00f82510ea6 0x742d185ad1156)) (q (w 0x7600d824303f2 0x20dc10186090451 0xc2c021401f8ce6 0x196401680b90132) (w 0x415e801d0036 0x634146402d83f2 0x742db802d0077 0x11d40d18750805b)))))) (q (q (q (q (q (w 0x17a45048621010e 0x7e4134856b001a 0x10e300801b0486 0xccc19780810205) (w 0x213405f83c105a6 0x7412885db0086 0x415e8659005a 0x83400d81f9048a)) (q (w 0x10e00e86010ce2 0x68c0f28097101d 0x20c4466806f0146 0xf414681310e9a) (w 0x7e4128802d0086 0x18042c0801b0486 0x142016c001003a 0xde201ec0010082))) (q (q (w 0xb601e832d005a 0xee2d181230075 0x51200ec02d003a 0x28408a82bb09de) (w 0xdcc00d81f90486 0xb600e812d003a 0x213404a80b705d5 0x14dc0bf801d005a)) (q (w 0x1fc4116402d803a 0x74016860103fa 0x20c4074828c805b 0xb600e80b3005a) (w 0x215407f85b31035 0x2fc16d81150eee 0x7e432c817f048a 0x7429b802d0036)))) (q (q (q (w 0x180443881128037 0x30c00e85370036 0x48200dc01d0166 0xc02016c01d0166) (w 0x16b401d8855022a 0x740fc802d0036 0x298c05b87688037 0x6c41580a7024a)) (q (w 0x7600d8821052e 0x7600e801b022d 0x7400d81731055 0x6ec415401d8cea) (w 0x6c33a801d0faa 0x19d400e87d503f6 0x2244458401b8036 0x122403c809b097e))) (q (q (w 0x61c08d401d898e 0xee434801a805b 0x11201ec0dd0029 0x140424a87e300d6) (w 0xec29e853b001a 0xec2888b930036 0x3428088448083 0x10400d853d0a76)) (q (w 0xdda01dc03b0a6e 0x6aa020c1ff00f2 0x176c3bc40438282 0x1cd2022c7e5105a) (w 0x19a028c0cb01aa 0x8840d482e50786 0xe402880f280d7 0x217428a871503da))))) (q (q (q (q (w 0x11443ac8073029a 0x9e401d854f08b2 0x20401d882d0a96 0x85c0ca406f8a42) (w 0x75403182e500ef 0x1cc07980cb002a 0x152a031c22f029a 0xc743e9406f80de)) (q (w 0xec40e881b06c2 0x744022406f80de 0x14842a2803b10c2 0x272022c54b00de) (w 0x19ec14e82ab050a 0x21e0a0804480df 0x1d0c4be815f00c5 0x4d401d813f00de))) (q (q (w 0x1140438135057e 0x1be0c0811a80c7 0x1484043c03b0121 0x22d2048c04500c6) (w 0x12640738867050a 0x3cc05880bd0056 0x10c10a867b00e6 0x151c227813515de)) (q (w 0x18c04380910cb6 0x1140318389008a 0x28e433b8036808b 0x1d8201bc03b060a) (w 0x96c10c4063863a 0x12a415e80990282 0x1f94085809e80e7 0xec022808100e6)))) (q (q (q (w 0x1d5a043c31d00e7 0x952048c74318f6 0x232c2fc83930c66 0x265418c88a6812b) (w 0x1d0c0a78090812f 0x1640cd81be8123 0x25c0f681690133 0x47446d40978e2a)) (q (w 0x115404b84830cfe 0x148453785470a96 0xaf40228081012a 0x25603986650952) (w 0x25e1ea824d0fb9 0x187a039c52100e5 0xb342f38085047e 0x9c42b085b7063e))) (q (q (w 0x10cc04b87e310aa 0x113c22c81350122 0x68c03985470a96 0x1ce0228087012a) (w 0x21601d831d1039 0x1cc042837f0fa5 0x1de4111886080e7 0x1cc18e80878a8a)) (q (w 0x1d82048c0450076 0x152c09a8c7b14e2 0x29c43bb40958a42 0x1cc0438091012a) (w 0x23da039c03b008a 0x13fc41f4087829a 0x119c239800c8123 0x25e0ab82a2812b)))))))) (q (q (q (q (q (q (q (w 0x132c26085310019 0x2b411f83d68137 0x17c410882130096 0x11ec0ad8265069a) (w 0x2761d482388097 0x1ba04fc0cf00cd 0x22d4318406f843e 0x61c2bd40a184ea)) (q (w 0x30dc00a864f0f72 0x19ec29a8b971712 0x1c417040a7899a 0x2b62e182f50f1a) (w 0xf84273864f07bd 0x2c61d48677099e 0x3ec07b80cb00cd 0x17342488152816f))) (q (q (w 0x11841d182608187 0x13345d940dd899e 0x6640cf81c081d3 0x40e09784be81ff) (w 0x6a4156820106b5 0xf2085c6790442 0x3e41ae803d819e 0x24c2228964819f)) (q (w 0x12e138804a8227 0x456179832304d9 0x5208bc0551099 0x45c40d411d8072) (w 0x48e039882c8243 0x4963bb80050ed5 0x4b61ca88d110d5 0xb02098cc7d0fad)))) (q (q (q (w 0x14fc415411f823e 0x4ee0d082a88267 0x20b2098c1311071 0x66c2c8413f89ee) (w 0x13dc09941458732 0x12a425183748293 0x20fc022883282a7 0x211c039883a82b7)) (q (w 0x20ca0afc01b105a 0x20e20b0c8570076 0x20aa0b4c8610076 0xec3eb416f80e6) (w 0xec42341718fca 0x9dc2084173905e 0x1af42c7417585a6 0x606041801082ff))) (q (q (w 0x17dc31c827f0d61 0x61e1ca89e50b1e 0x24642a80910ee1 0x196c13b82d70529) (w 0x4c6098882e831b 0x211a0c9c1331041 0x5a4098803b18fa 0x213c01d88308333)) (q (w 0x67e00787d68337 0xaf20d5c0731019 0x64406410d821a 0x6c05441ad901e) (w 0x2cc00281328153 0x5c2059c08d0262 0xa1c40741338332 0x203c01d881c8333))))) (q (q (q (q (w 0x1de401d876a8363 0x70600d882c8377 0x16b42d8805f0fb9 0xcfc011883880bf) (w 0x2420e9c06b0047 0x25c3a98315062e 0x2152048c161099a 0x74c04887dd18fa)) (q (w 0x1ac41f40918046 0x652035c0230122 0x8dc07981cd01aa 0xa0c142832b00ce) (w 0x24615382ad12fa 0x27e07b809f01f5 0x53c0aa851b026d 0xa61968028826f))) (q (q (w 0x328c37183970259 0xd64127830b0c72 0x1ddc3fa825f0c4e 0x25c04f875702a2) (w 0xe541f7833f09a6 0x4343f188611036 0x42c189823101d6 0xf407c410d800a)) (q (w 0x1e426a80ce825b 0x33e430867503fe 0x204a086c005021a 0x82c0c3811b042e) (w 0x2fd447f82b9032e 0xc2417980670192 0x2fd40d086750646 0xc4c11880eb10c2)))) (q (q (q (w 0x33c08680050216 0x218c0ed40cf800a 0xb6c5eb830b14aa 0x1f5c33a85030ed6) (w 0x33c41d8839021b 0x33c01480cf0046 0x1e400b812c8053 0x1544014401789aa)) (q (w 0x7d2067c10b01d6 0x7fc02082610296 0xa428c854d089e 0x42c189818501d6) (w 0x27c09a811700aa 0x1f8c067881b09aa 0x28b43bb4041800a 0x10419f80ab013f))) (q (q (w 0xa43f180cf1036 0x5c40d4041800a 0x104135833f05f6 0x42c00280eb030a) (w 0xc7401440178052 0x1d32020c0170046 0x33e5978c05049a 0x203c02087d70262)) (q (w 0x5c41c80290d36 0xefc020819e822f 0x1a6c00b8839022e 0x6441640178052) (w 0xa60858017000e 0xa2020c5ab05f5 0x5c1468207063a 0xa42a8880c822f)))))) (q (q (q (q (q (w 0x81c00c810b01d6 0x89a096c017051a 0x23409680ab145a 0x5c1468207022e) (w 0x104007408d8052 0xa3407580190326 0x1c014808d065a 0x20ea014c10b002e)) (q (w 0x5c0038029063a 0x10601480230216 0x67c1268c050005 0x42c0038b2f040e) (w 0xa40208131051a 0x107c0094003802e 0x7fc06e83ed0ade 0x1e266807908ee))) (q (q (w 0x21140ac80c9069d 0x3ec09a8a568027 0x5e00184cf00f2 0x35417b88b104b9) (w 0x133c03c80f90196 0x10627d809a8053 0x5c33d876d0eee 0x1f62046c0030052)) (q (w 0x28b43ec8531000e 0x133c01d810b011a 0x1e00180170cf6 0x1324244810710d1) (w 0xec2a28045002f 0x1da046c0030cf6 0xa740e6835b12fa 0x12c41218077834e)))) (q (q (q (w 0x54407c887f01aa 0x2dc09a80f111ae 0xc33d810b0076 0x242055c007011a) (w 0x12c40d3835b042e 0xc33d803b01e6 0xec00480768123 0xcaa004c0030cf6)) (q (w 0xf0c05d82ab0342 0x1de33d82850922 0x2d7a016c2170059 0x20f42ae807f051e) (w 0x2403b8783005a 0x3b443f83390486 0x220c0358091026a 0xc5426488210952))) (q (q (w 0x1c04684cd0fb2 0x26001803b0156 0xec03380ef00ed 0x2605580090006) (w 0x1dba03bc6d10fb1 0x1da44e28b890baa 0x1fd427d84f70d9e 0x4f419c869d05a2)) (q (w 0xc5451687670e76 0xc04b867b0a62 0x24627b84d080ff 0x2ae0bb8c0f0f0d) (w 0xe7c10b80a70111 0x2ac17c80e70062 0x1f8c04887f30faa 0x2f433d85310216))))) (q (q (q (q (w 0x19a044c00301f2 0xc33d810b05d2 0x29c03f8088814f 0x1c046800900ee) (w 0xc0048077099a 0xf1a003c007011a 0x196c07d80f9026a 0x2da004c0030cf6)) (q (w 0x5cc266807f82a2 0xc2548029011a 0x20b426480088113 0x9d41428b7900ce) (w 0x2616d80030076 0x5cc3ac84cd012d 0xc2c19c8bd70286 0x6ec16d80090556))) (q (q (w 0x12a400381710112 0x1e001867b0076 0x16ac441807f1021 0x12a4014808d00d6) (w 0x103a004c0070006 0x11e44bb802d00de 0x121c17a80dd045e 0x42c031815d0dc2)) (q (w 0x1e41ad80fb0012 0x168c001867b011a 0xa60048077000e 0x684474841f0c35) (w 0x11dc1ad841707da 0xec08580790136 0xb6001867b0b46 0xb42918a2d0389)))) (q (q (q (w 0x24003810b0052 0x56c046819c8053 0x42c26684c9099e 0xb600380030952) (w 0x3e441680bd05b9 0x6ec03c801d05b6 0xb40148171006e 0xec25480070012)) (q (w 0x23fa003c0030cf6 0xb9408d81a111da 0x1e433d80c903fe 0x42c001803b0013) (w 0xa6c3f9401d800e 0xc085801d008a 0x724009401d800e 0x2414980fb0682))) (q (q (w 0x1c001810b0076 0x19c17c82528027 0x7400480130fd6 0x1c001810b0076) (w 0x3ec03c80a68013 0x26004800702b2 0x1c001803b03a1 0x4e2b18654800f)) (q (w 0x133c02280071089 0xc00484c9099a 0xec5e588688007 0x1e33d84891712) (w 0x192004c5211189 0x139c23f82f71296 0x40c05280bd0196 0x243a18087025e))))))) (q (q (q (w 0xec29089670ec2 0xc743ea865b0cf6 0xc743ea4009800e 0x24014c073003b) (w 0x5341444009800e 0x1dc2fd874f014a 0x243ec8003062a 0xc12282408013)) (q (w 0x12a42818168805b 0x1bdc20682de806f 0x144428f84bb178e 0xc441e08a5b1726) (w 0x1d64128833b067a 0x20401b8123010e 0x50415e867b0006 0xde01d88470952))) (q (w 0xb6c003817b1059 0xec25480370376 0x156c21d816a800f 0x22c4034889509ce) (w 0x36406580d50246 0xec423867b00a2 0x37800e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,434216),(2,16980287575),(3,554662427526876106846412218421),(4,67707815860238557834444853),(5,2064436),(6,14631420108),(7,139654956851272),(8,16980385998),(9,9224480048822248685746),(10,9798992004),(11,1144049560316469461),(12,712789),(13,2089172),(14,954868682642432084),(15,1148557008570081332),(16,328789163828887559),(17,14362083414),(20,532378297340715483991127105589),(22,571992890830921775),(23,125908443381812),(26,122106193731489567057715232),(27,554662427526916639243058552885),(29,2089175),(30,14295408774),(31,454910296507867143),(32,1139545960756207817),(33,105563586043937),(35,1581108),(36,125906698272808),(37,15101075601),(41,4362502177),(42,15369674953),(47,68010010358603671449108521),(57,64987585124550677579341877),(61,7379346223155702169641),(62,7933000780483373375529),(64,67),(65,127008962699471),(66,968383877557583937),(69,11007057972),(71,15101075528),(72,9335065896985098772533),(73,62871743399174749788635270),(74,123709689569425),(76,3837386678228132069383),(77,1108009217821343945),(78,70126220946839223790018693),(79,1134992876527689781),(80,135248453812275),(81,1139528367697264668),(84,139102583947390),(86,628943061641182696818218541097),(87,140202095419478),(88,1144041313979261129),(89,139102582997056),(90,1144040764491153513),(92,15504023604),(93,945858736622305427),(95,2353017036080278290282095441199145),(97,4990042280206309459167044896456849),(102,10000425012),(103,76776124561906679266590793),(104,14942245541958289244164),(105,117107988783156),(107,10537312308),(109,10000310324),(111,14295408692),(112,35062759861416726670508038),(113,959364588843016244),(114,117107988668468),(115,7822122130718134927413),(116,123709488226439),(117,15436791910),(126,135253286101044),(127,4685941425711475925000),(128,123155772473377),(130,569519521424225362647801192489),(133,1892392),(134,631425892489800401321798058037),(135,106113677393948),(136,238715522013962260),(137,515043206305855224667444396165),(138,1148536665188597892),(140,118760746262673),(142,9798975495),(143,36875742658876360848982049),(144,138552760107080),(145,628938527542097742421432213557),(146,117662039638044),(147,139103523487844),(148,139654486720564),(149,869283245211688981),(153,69275675705408),(155,7121168345324046589980),(157,1107989973884592168),(159,1144053408673546324),(162,35667370430758767749832711),(163,1044926384022028328),(164,139103321096256),(169,139653077254231),(175,67707668218695688320106549),(177,81922609545268),(178,1148541614534811808),(180,16912466006),(183,76170259690546412259123253),(184,105561572687936),(185,123153758814294),(186,35738087759892),(188,8523364146483743998084),(190,95118829191208),(191,65965332872682342717066262528634535940),(192,1139537714687516887),(193,90718635196456),(196,15053115179580162408514),(197,123709354000588),(198,32439150026772),(199,774709854475821097),(200,1026915284114505769),(201,116554675683392),(204,1139528366891368520),(205,125352782102614),(207,9372085517803693080640),(209,3837377677628094717993),(210,118210990178439),(211,11208286248),(212,15503515688),(213,64987585124550677579235381),(214,117661972889672),(215,6936444201607079952436),(216,109959619199048),(217,1139537714687410369),(218,135800760025172),(220,1139548157161881652),(221,85770363387932),(224,14228111444),(227,14429765684),(229,125905154768936),(231,1044931881714614312),(236,12483674284),(238,1139541562978214089),(240,123709958037697),(241,1769972931565568044),(244,139654888955936),(248,17114652712),(249,157908631861059581364281974464574323326982),(258,12819341489),(260,139100100599860),(267,15638241320),(269,5704687635),(270,135252816322612),(276,139100905914420),(277,140204712632372),(282,9076834030386760695849),(286,540387674626535049003241433035461971984388),(291,17114169384),(292,1139537714687353033),(294,16980123793),(299,3837305613435309203461),(300,118760007794834),(305,118761551298707),(311,123709353894045),(313,9408969986661927780404),(317,14295531572),(318,1466420),(320,118206560108584),(324,972895727750717572),(325,118761685786781),(326,16913187028),(332,3726625148993387438100),(335,103366039601204),(336,97867541938228),(338,103365100077108),(343,16510337076),(350,876630),(351,12953321629),(353,135252816330804),(356,123709488226502),(359,117111478550676),(362,14905446628856040898589),(366,46733271146516),(374,139100906020916),(376,1139534414608859200),(379,972895726811005060),(384,1035951623716372582),(385,103363018915880),(387,127008694264015),(397,139649050722388),(398,8523620417),(410,125904013918248),(415,15034138720),(417,15033172055),(424,963886881375584320),(426,1062975420302393508),(431,1139537714687320260),(435,4685936917166730846270),(449,71335183677961896652873934),(466,12617809972),(470,17114341428),(476,1035941177416278150),(477,127008023060627),(478,138548264181897),(481,14429765779),(485,3837386678229943779335),(490,1139537714687410376),(492,1144053402029162524),(495,1108012517094449353),(498,97868145918004),(503,6510272577),(539,127008492937417),(550,1139527260400418844),(564,118207835955252),(576,12751806599),(590,5704810516),(597,571992889958408224),(601,118757994422324),(602,1044962122311213191),(603,1108009767845380243),(604,1013428673146036276),(605,122060287959238),(610,1139528366354661440),(623,16510214196),(625,15369019444),(627,76775866352538295910121670),(647,53332622712861),(649,16979828788),(661,123705862881296),(664,1108009218089877719),(689,15436906723),(696,292763115588919313),(700,139103657705574),(705,14295728180),(715,454910296508121096),(749,46733606690845),(752,9335034403677772824780),(759,9335097462319832735908),(765,35738288988177),(780,139103724937380),(792,69825297104947),(817,118761685516423),(834,138003206561990),(841,1144052860663316666),(846,1130522268155240510),(850,69826371108926),(861,118207835963539),(865,1823994134176776196),(868,35738154770449),(879,38387674840762030773149716),(884,262470492295739760873408970758),(886,1783483730447679532),(888,1842030525603495980),(895,8744499848655498158178),(901,16980123805),(909,108312969494662),(953,123708883837075),(965,382843355748802580),(988,14497128581),(1020,125357748199465),(1027,1107994921686679684),(1044,9371648620261259255829),(1057,97867675975782),(1078,1139536614907257008),(1087,69823350833184),(1089,119303454769224),(1107,262470492037476332793191841836),(1109,126459138875433),(1118,32039670540121858879045636),(1132,46732801245204),(1147,968384431541878929),(1149,137997233078366),(1150,972888031169323141),(1156,2150190453584585897409895756611588),(1198,1126035161941188755),(1202,7674566190327676371077),(1203,6510329885),(1210,69827176357953),(1214,139650863194285),(1217,118761685827731),(1230,118758464290951),(1235,1013428677844263072),(1237,8597223188624259563698),(1239,14496825477),(1241,12953551008),(1249,126457259827241),(1250,139105000005820),(1262,3837283095438514528273),(1267,1144019871287713966),(1299,69823350931488),(1302,69823350874141),(1305,9371972920119111884869),(1321,6644473876),(1336,8523620381),(1359,69825297129531),(1371,32040297616812779986280454),(1388,139103590383803),(1400,8560262138234951311495),(1422,609136020865042665328319463561),(1456,8449631216137508806790),(1476,1108004270019068111),(1482,292768063391268881),(1487,70125667499474967975755911),(1538,53332622778385),(1541,123709958054086),(1547,292763115857453076),(1563,122060287959187),(1597,16980123808),(1598,16980385985),(1600,851244104804614164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x196c01e803903e5 0x12a415e80030102 0x20b2022c2db017a 0xb6c022c04505ba) (w 0x1c05e80370376 0xec42384a90282 0x1e254800902e2 0x1324267802902bd)) (q (w 0x5fa004c0070952 0x86c529816d036e 0x21141ea883f11b2 0x204255887f0dda) (w 0x12a40af8665057a 0xa6441e8c1702ea 0x82014c0031042 0x22f435088a7044a))) (q (q (w 0xd9431a84830852 0x127424c8257001a 0xccc422850509e6 0x208433280810cb6) (w 0x1f6460b8175062a 0xd940c440218006 0xa543c586f10c62 0x305c0148021005a)) (q (w 0xaf4040865b02ea 0xc5441088830006 0x133c0af80090fb2 0x8625480070992) (w 0x20fc01f83d51079 0x211402c8099037e 0xd451386c3051e 0x12a40af82bd0102)))) (q (q (q (w 0x208406380c10006 0x18d437484968053 0x1a94350852f0a4e 0x242402c8ab7044a) (w 0xccc14781bd0386 0x20432d82d905a6 0xc540018665057a 0xf2a01ac0c70182)) (q (w 0x47c54f403780b2 0xfe18a82770d02 0xf342fc836508b9 0x1641cc8145006e) (w 0x1bb40f1823d0e3a 0x20f41ea883f007e 0xcdc12580bf108a 0x31c0148035005a))) (q (q (w 0x196c18a85fb0042 0x57c33282bd0102 0x220c3ec8003099e 0x132400488210952) (w 0x20842ed876d000e 0x1c26480090fb2 0x1a4c0568012800f 0x124405d84ff0006)) (q (w 0x23f417b83bb050a 0x14c401d809b00d2 0x19ec0a884cd01ea 0xc1c3b94009800e) (w 0x17ec3ab80c3077a 0x3d433d8003062a 0x2427f8151099a 0x13fc0b44009800e))))) (q (q (q (q (w 0x2600480070952 0x1c0a884cd0511 0xa004c00901aa 0x2404f40138d92) (w 0x16542c985ee8043 0x79c158876f031e 0x4241658597001a 0x1aec1c78535163a)) (q (w 0x260c61b82850922 0x1b40308767002a 0x3d447b876900ae 0x19ec298800309ee) (w 0x2d8432a4029899a 0x30dc14284910a6a 0x302a016c67b1306 0x259404981130892))) (q (q (w 0x1dbc01680e70056 0x24401e87690532 0x25434e80410ece 0x2f4266867b0a62) (w 0x17ec295873b0052 0xae0018a2d062a 0x25f43b7818f0bdd 0x26ac2ca8299001a)) (q (w 0xf0c3b485350556 0x30dc11a82850922 0x543b3803d1306 0xc012807500c2) (w 0x133433d85310076 0x1cec014802b017a 0x28b418a85fb0a56 0x1c00480210006)))) (q (q (q (w 0x962b880028043 0x1aec016868b0211 0xec414813e8053 0x54014819a8057) (w 0x6c4030806d0532 0x13dc47b80f5105a 0x14c401d84a90006 0x55c01584cd0cf6)) (q (w 0xac0098759008a 0x6ec16d813902d2 0x1c01d84a90042 0x13fc3f180098012) (w 0x19ec0204013800e 0x8600487e3000e 0x1c26689a705e1 0x42014c0090fc6))) (q (q (w 0x243f1800701d2 0x1c26680f88057 0x541dd8234805b 0xd633d800300e2) (w 0x6042f183551639 0xa6401387b90fb6 0xb401a87d300f6 0x31401481570056)) (q (w 0x1c26680030292 0x4c3b087e30cf6 0x6041dc40138012 0x13344c18c370a6a) (w 0xc14c87db000e 0xac01e87d50fa6 0x243f18013017a 0x2e242f18354804f)))))) (q (q (q (q (q (w 0x1f6c01980310022 0x1f4c0138299002a 0x133433d80030042 0x1f5405e87e3000e) (w 0x24009802b007a 0x1a4026807c800f 0x215a004c003009e 0x19dc009c83f063a)) (q (w 0x12ec1f5843b09ce 0x16b42d1803b0756 0x139a010c0090006 0x1fe433b83b30106) (w 0xec00180211386 0x541dd80128043 0xc2d6803b00e2 0x1c41dd8014804f))) (q (q (w 0xa404e81788053 0xc2d680128053 0xfac21d84e68027 0x9c00983a9086e) (w 0x4e2d1803b0042 0x262d18009173d 0x2401480ad1155 0xc2d1803b0136)) (q (w 0x2633d80130cf6 0x3451684fd0ecd 0x19ec04288110a62 0x20c25485b50362) (w 0xc00489c30ff2 0xc740d84009800e 0x12a400484cf1106 0x2600180070b6a)))) (q (q (q (w 0x16b43ee803b0161 0x1c2da87d300be 0x2112003c0090006 0xefc080800f03d2) (w 0x1c26781190516 0x23c00340098076 0x20f2004c009077e 0x5a006cc7d0366)) (q (w 0x9343a5400f8cf6 0x1cc0b78521180a 0x151400781230356 0x4e00480070076) (w 0x23ec0508c811389 0x277200bc6650cb6 0x5c0c4845706ca 0x17441f80ff0de2))) (q (q (w 0x4440c6800d107a 0x43c09581a30e9e 0x1c0408c7b049a 0xc25482bd0cf6) (w 0x3c0c980091022 0x4c099803b108a 0x362548007065a 0x3ec331804b00f5)) (q (w 0x340ac84cd135e 0x3600380090006 0x178c0d984f10705 0x1fe440d80830ac2) (w 0x342d185b51386 0x1e00180070012 0xc7419f40098046 0x1f5c067819e801b))))) (q (q (q (q (w 0xcfc41c869b063a 0x2bc086400f800e 0x207c41c800f1076 0x49a007c007067e) (w 0x1514004401380aa 0xd42007c00f0013 0xcfc054870b063a 0x20e400784950146)) (q (w 0x2a419f8a71000e 0x1c00784951072 0xcfc1f780098012 0x49427c800f800e) (w 0x13d40c54017800e 0x4dc15f402182ca 0x206c0a782ce804f 0x2400280d90fc6))) (q (q (w 0x2401387e28053 0x2400b80050052 0x1c0928007067e 0x9c13787e2804f) (w 0x5e0048005002e 0x5e00b80070249 0x1c19f851b0011 0x1c19f801712ce)) (q (w 0x845168152804f 0x14012875702ae 0x2401384d3002e 0x2f418586de802f) (w 0x8632d80f704b2 0x26bc010811510c1 0x5641318009000a 0x1444168802709a6)))) (q (q (q (w 0x1f8c0ac81e11366 0x240138005002e 0x20b4516844c802f 0x400b85450036) (w 0x400b882b0012 0x28a007c00f0012 0x20ac1a8870b12ce 0x3c0c98519000e)) (q (w 0x400b801b105a 0x4c0cc40098012 0x242d885b5000e 0x16d409084950006) (w 0x3e00180090b62 0xc00485b50359 0x12da009c007001e 0xf7c38d85e1050a))) (q (q (w 0xa34124835f0c32 0x158425a8679001e 0x16b400380eb0026 0x4e00485a30006) (w 0x3c00981270519 0xc00380090b62 0xec33d81288007 0xba003c00301be)) (q (w 0xc003800b000a 0x26001800a800f 0x2e00182ed15b1 0x11a007c003005d) (w 0x81424040138006 0x5e0d381cf028e 0x86001804702e1 0x36c066811d01c1))))))) (q (q (q (q (q (q (w 0xa82012c003017a 0xc14f40278006 0xae00182a48053 0x34a016c0030199) (w 0xc06d402f8006 0xce00180e48063 0xe9201ac00304f9 0xc10440378006)) (q (w 0xfe00183e48077 0x8aa020c0030451 0xc0d740458006 0x12e0018272808f) (w 0x38a026c0030371 0xc234404f8006 0x15600184b280a3 0xf6202bc00309c5))) (q (q (w 0xc28940598006 0x17e001812880bb 0xb0a030c0030759 0xc06f40638006) (w 0x19e00180b880cb 0x3f2034c003038d 0xc13d406b8006 0x1be001816280db)) (q (w 0x12e2038c00301ad 0xc0e540738006 0x1e6001818280ef 0x5f2029c00300a5) (w 0xc26f407b8006 0x1fe001808a80fb 0xcd2024c0030091 0xc2c140838006)))) (q (q (q (w 0x21e0018302810b 0xa02044c0030439 0xc00f408b8006 0xe00182ae803f) (w 0x21b401d823303b1 0x20ea01dc00b03ba 0x85c00b408d8036 0x20c024807700de)) (q (w 0x15c03f801480df 0x20e045807f80ee 0x42d1801700fd 0x20c007804900ee) (w 0xc74410401780de 0x7e003801f105a 0x1f440386850099 0xd402b8089099a))) (q (q (w 0x7c005c00b0cf6 0x7e003882b065a 0x1d423c880707d5 0x15c04488830b86) (w 0xc5418e85fb0e9e 0x12a433d832d006a 0x572024c3bf002e 0x5440381a515e2)) (q (w 0x15c02e8089099e 0x1362e1867b006a 0xe40df805b01a1 0x2f40b3819705aa) (w 0xdc034876d002a 0x15c02e80890052 0xc74513881105a2 0xaf433d832d006a))))) (q (q (q (q (w 0x14c00f84ab0952 0x16b40248081002e 0x20fa014c009002e 0xa60338029063a) (w 0x6c42a784510049 0x14c196804d00c6 0x12a40b982bd0cf6 0xa40b4801f0cb2)) (q (w 0xcb4005401f8952 0x70200fc01f0012 0x3c0038019063a 0x2032012c01f067e) (w 0xc54296803b06ce 0xa3400c85790382 0x7c0078067000e 0x10c2a5401f804a))) (q (q (w 0x1f64031852100e2 0x1f8a012c01f0026 0x9400f80130016 0xd42005c00f0cf6) (w 0x12a400987dd0b5a 0x7c00b8067000e 0x1c00f8020800f 0x9a003c0070016)) (q (w 0x18a005c03300f2 0x22c0058015005e 0x762007c67b006a 0x14401582cb00f6) (w 0x5e0438015005a 0x133c21b810500d1 0x64200fc67b00fa 0x104018803712fa)))) (q (q (q (w 0x19ec001807d00c6 0x1040044021800e 0x1f4001808b002e 0x8400440258cf6) (w 0x1f5a010c69b004a 0x360098021001a 0x34002c0050011 0x4c0068019003a)) (q (w 0x1c093884c8033 0x641a1800c803b 0x1ac1648010801b 0x19ec006869b00be) (w 0x1c42688310023 0x64254801c8033 0x764ce80148033 0x151400480110045))) (q (q (w 0x279c00b4011801a 0x22c33d800300fa 0x1bfc01b40178026 0x19f431982d10d32) (w 0x144ba8a27051a 0x6432b84a900a6 0x131400440218022 0x4401084a90026)) (q (w 0x1408583008047 0x8c2d2800d0952 0x22002c0110032 0x8e25485450166) (w 0x1400c85b10041 0x44011800c800b 0x91c41d4005800a 0xd40078065007e)))))) (q (q (q (q (w 0x5c046400d800a 0x14196800d0036 0x54025895c801b 0x1b40da8062801f) (w 0x46002849500ca 0x70400d80b50001 0x1604196800d0022 0x4ea006c005000e)) (q (w 0x5633a80350652 0x3e33a803d001d 0x13c00781a70559 0x5433a80350016) (w 0x215c008801a8017 0x6a4421400f800a 0x340028035001e 0x4c3f2400d865a))) (q (q (w 0x2a006c005001a 0x7040f8856300c2 0x2e0028007001a 0x3400584950035) (w 0x1418d806c8017 0x2140228008801b 0x3600281c1001a 0x164430400f892a)) (q (w 0x1400f85110a1e 0x10402340118016 0x28cc33d807d0012 0x2343f281730022) (w 0x3442785b10002 0x1c0058005001e 0x1cc02a801c8013 0xc2c5ca875902ae)))) (q (w 0x14c33d800300d2 0x404687e5099a 0x14004884f0b62 0x1c006800f0016) (w 0x9800f0036 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h44 h60 h62 h64 h75 h76 h81 h91 h92 h110 h120 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4093,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1102 u150 150),(R u101 Z1894 101),(R u120 Z2837 120)⟩,⟨Z284,(R u121 Z1271 121),(R u57 Z2067 57),(R u57 Z3118 57)⟩,⟨(R u15 Z622 15),Z1545,(R u110 Z2372 110),Z3632⟩,⟨Z922,Z1754,Z2594,Z3989⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1140 21),(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨(R Z377 u136 136),(R (R Z1338 u92 92) u122 122),Z2152,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u15 Z729 15),(R u91 Z1584 91),(R u15 Z2392 15),Z3774⟩,⟨(R u91 Z967 91),Z1788,Z2645,Z4022⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1180,(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨Z469,(R Z1470 u157 157),(R Z2221 u75 75),Z3323⟩,⟨(R u15 Z787 15),Z1635,(R Z2432 u79 79),Z3901⟩,⟨(R (R Z1014 u28 28) u148 148),Z1819,Z2683,Z4041⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4167 u62 62),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1220,(R u120 Z2043 120),(R u57 Z2956 57)⟩,⟨Z502,(R Z1524 u62 62),(R u110 (R u101 Z2304 101) 110),Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1704 65) 101),(R u121 Z2516 121),Z3946⟩,⟨(R u21 Z1057 21),Z1859,(R (R Z2777 u56 56) u62 62),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4101,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u101 Z1901 101),(R u120 Z2841 120)⟩,⟨(R Z295 u69 69),Z1288,(R u121 Z2093 121),(R u121 Z3137 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1551,(R u110 Z2378 110),Z3644⟩,⟨Z927,Z1760,Z2613,Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4119,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1145 21),Z1958,(R u57 Z2917 57)⟩,⟨Z401,(R (R u91 Z1389 91) u92 92),Z2170,(R Z3237 u191 191)⟩,⟨(R u15 Z736 15),(R u91 Z1597 91),Z2399,Z3817⟩,⟨(R u91 Z971 91),Z1799,Z2651,Z4026⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1190,(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨(R Z480 u12 12),(R u85 Z1482 85),(R u76 Z2253 76),Z3351⟩,⟨Z797,(R (R Z1654 u92 92) u128 128),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3906⟩,⟨Z1019,(R (R Z1839 u44 44) u164 164),(R u120 Z2692 120),Z4045⟩⟩,⟨⟨(R u76 Z176 76),(R u120 Z1224 120),(R u120 Z2047 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u15 Z530 15),Z1530,(R u101 Z2317 101),Z3517⟩,⟨Z894,Z1726,Z2551,Z3950⟩,⟨(R u85 Z1064 85),Z1868,(R u120 Z2793 120),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4105,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1110 85),(R u37 Z1908 37),Z2858⟩,⟨(R Z323 u5 5),(R (R Z1309 u28 28) u154 154),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨(R (R Z695 u46 46) u142 142),(R u15 Z1561 15),Z2382,Z3661⟩,⟨(R Z932 u81 81),Z1770,(R Z2619 u179 179),Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1158 85),(R u37 Z1962 37),(R u57 Z2922 57)⟩,⟨Z405,(R u91 (R Z1393 u75 75) 91),(R (R Z2194 u44 44) u171 171),(R Z3261 u128 128)⟩,⟨(R (R u15 Z746 15) u143 143),Z1614,Z2409,Z3825⟩,⟨(R u91 Z982 91),Z1809,(R u60 Z2662 60),(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4148,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1199,Z2016,(R u121 Z2943 121)⟩,⟨Z491,Z1500,Z2260,Z3412⟩,⟨(R u76 Z816 76),Z1659,(R u110 Z2462 110),Z3910⟩,⟨Z1038,Z1845,(R u37 (R u21 Z2716 21) 37),Z4066⟩⟩,⟨⟨(R u76 Z182 76),(R u120 Z1228 120),(R u120 Z2051 120),(R u121 Z3036 121)⟩,⟨(R u76 Z609 76),Z1537,(R u110 Z2361 110),Z3525⟩,⟨Z899,Z1732,(R Z2565 u178 178),Z3954⟩,⟨Z1076,(R u37 Z1875 37),Z2797,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4109,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1130 21),(R u110 (R u101 Z1933 101) 110),(R u120 Z2895 120)⟩,⟨Z370,(R Z1313 u154 154),(R (R (R Z2140 u44 44) u46 46) u170 170),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u110 Z713 110),(R u15 Z1573 15),Z2388,Z3670⟩,⟨Z943,Z1775,Z2641,Z4017⟩⟩,⟨⟨⟨Z88,(R Z4131 u62 62),Z88,Z88⟩,(R u85 Z1168 85),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨(R u65 Z441 65),(R u21 Z1456 21),Z2217,Z3318⟩,⟨(R u15 Z780 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2416,Z3872⟩,⟨Z992,Z1814,Z2676,Z4037⟩⟩,⟨⟨⟨Z151,(R Z4158 u62 62),Z151,Z151⟩,Z1216,Z2029,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u76 Z498 76),Z1511,(R Z2270 u124 124),Z3471⟩,⟨(R u76 Z822 76),(R u37 (R u1 Z1678 1) 37),(R Z2486 u128 128),Z3917⟩,⟨(R u21 Z1044 21),Z1853,(R u101 (R u85 Z2742 85) 101),Z4070⟩⟩,⟨⟨(R u76 Z187 76),(R u57 Z1245 57),(R u120 Z2056 120),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z1541,(R u110 Z2368 110),Z3598⟩,⟨Z906,Z1750,(R Z2589 u122 122),Z3960⟩,⟨(R u21 Z1081 21),(R u101 Z1889 101),Z2823,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4094,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1103 85),(R u101 Z1895 101),(R u120 Z2838 120)⟩,⟨Z286,(R u121 (R u91 Z1274 91) 121),(R u57 Z2070 57),(R u57 Z3124 57)⟩,⟨(R Z643 u5 5),Z1546,(R u110 Z2374 110),Z3635⟩,⟨Z923,Z1755,Z2600,Z3990⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4116,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1141 21),(R u110 (R u101 Z1939 101) 110),(R (R u120 Z2910 120) u128 128)⟩,⟨(R Z379 u136 136),(R Z1339 u122 122),Z2158,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u15 Z730 15),(R u91 Z1586 91),Z2394,Z3810⟩,⟨Z968,Z1796,Z2647,Z4023⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4136,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨Z477,(R u85 Z1475 85),(R Z2222 u75 75),Z3325⟩,⟨Z791,Z1640,(R Z2434 u79 79),Z3903⟩,⟨(R (R Z1015 u28 28) u148 148),Z1821,(R u120 Z2685 120),Z4042⟩⟩,⟨⟨Z173,(R u120 Z1221 120),Z2044,Z2999⟩,⟨Z504,(R Z1525 u62 62),(R u110 (R u101 Z2310 101) 110),Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),Z1712,(R Z2537 u81 81),Z3947⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1865,(R u120 Z2790 120),(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4102,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R u101 (R Z1904 u69 69) 101),(R u120 Z2842 120)⟩,⟨(R Z298 u69 69),Z1294,(R u121 Z2096 121),(R u121 Z3138 121)⟩,⟨Z671,Z1553,(R u110 Z2379 110),Z3645⟩,⟨Z928,Z1761,(R Z2615 u179 179),Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4122 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1154 u151 151),(R u37 Z1959 37),(R u57 Z2918 57)⟩,⟨Z402,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R Z2191 u44 44) u171 171),(R Z3258 u128 128)⟩,⟨(R u15 Z741 15),(R Z1603 u79 79),(R u15 Z2400 15),Z3820⟩,⟨Z972,Z1800,(R u60 Z2655 60),Z4027⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1193,(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨(R u76 Z486 76),(R u85 Z1487 85),Z2254,Z3352⟩,⟨(R Z803 u12 12),(R (R Z1655 u92 92) u128 128),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3907⟩,⟨Z1028,(R (R Z1842 u44 44) u164 164),(R Z2697 u124 124),(R Z4048 u62 62)⟩⟩,⟨⟨Z177,Z1225,Z2048,(R u57 Z3010 57)⟩,⟨(R u76 Z602 76),Z1532,(R u110 Z2356 110),Z3519⟩,⟨Z896,Z1727,Z2557,Z3951⟩,⟨(R u85 Z1066 85),Z1869,(R u120 Z2794 120),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4106,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1111 85),(R u37 Z1911 37),(R u120 Z2886 120)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1310 u28 28) u154 154),(R u121 Z2109 121),Z3155⟩,⟨(R (R Z697 u46 46) u142 142),Z1562,Z2385,Z3663⟩,⟨(R Z933 u81 81),Z1771,Z2630,Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1159 85),(R u37 Z1969 37),(R u57 Z2923 57)⟩,⟨Z406,(R u21 Z1449 21),(R (R Z2195 u44 44) u171 171),(R Z3262 u128 128)⟩,⟨(R (R u15 Z748 15) u143 143),Z1620,Z2411,Z3854⟩,⟨(R Z985 u81 81),Z1811,Z2663,Z4033⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1206 u56 56),Z2020,(R u121 Z2944 121)⟩,⟨Z495,Z1501,(R u76 Z2262 76),Z3415⟩,⟨Z819,(R u37 (R u1 Z1666 1) 37),(R u110 Z2465 110),Z3911⟩,⟨(R Z1039 u92 92),Z1847,(R u37 (R u21 Z2719 21) 37),Z4067⟩⟩,⟨⟨(R u76 Z184 76),Z1229,Z2052,(R u121 Z3037 121)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1538,(R u110 Z2365 110),Z3547⟩,⟨Z901,Z1734,Z2583,Z3955⟩,⟨(R u21 Z1077 21),(R u37 Z1876 37),Z2798,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4112 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R (R u120 Z2906 120) u128 128)⟩,⟨Z372,(R (R Z1314 u28 28) u154 154),(R (R Z2141 u44 44) u170 170),Z3211⟩,⟨(R u15 Z725 15),(R Z1575 u27 27),(R u15 Z2389 15),Z3689⟩,⟨Z946,Z1782,Z2642,Z4019⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4132,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 Z1169 85),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨(R Z455 u75 75),(R u21 Z1462 21),(R Z2218 u75 75),Z3319⟩,⟨(R u15 Z781 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2420,Z3896⟩,⟨Z1001,Z1815,Z2677,Z4038⟩⟩,⟨⟨⟨Z157,(R Z4159 u62 62),Z157,Z157⟩,(R u120 Z1217 120),(R Z2034 u56 56),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u76 Z499 76),Z1512,Z2276,Z3488⟩,⟨Z823,(R u101 (R u65 Z1692 65) 101),Z2488,Z3941⟩,⟨(R u21 Z1045 21),Z1854,(R u101 (R u85 Z2745 85) 101),Z4071⟩⟩,⟨⟨Z190,(R Z1256 u27 27),(R u120 Z2057 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z1542,(R u110 Z2369 110),Z3601⟩,⟨Z908,Z1751,(R Z2591 u122 122),Z3981⟩,⟨(R u21 Z1082 21),(R u101 Z1890 101),Z2824,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4099 u62 62),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1104 85),(R u101 Z1896 101),(R u120 Z2839 120)⟩,⟨Z287,(R u121 (R u91 Z1277 91) 121),(R u57 Z2074 57),(R Z3129 u62 62)⟩,⟨Z650,Z1547,(R u110 Z2375 110),Z3639⟩,⟨Z924,Z1757,Z2606,Z3993⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4117,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R u110 (R u101 Z1940 101) 110),(R (R u120 Z2911 120) u128 128)⟩,⟨Z384,(R (R Z1340 u92 92) u122 122),(R u110 Z2161 110),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u15 Z731 15),Z1588,(R u15 Z2395 15),Z3811⟩,⟨Z969,Z1797,(R u60 Z2649 60),Z4024⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4139 u62 62),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1187,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨Z478,(R u85 Z1478 85),Z2250,Z3327⟩,⟨Z792,Z1646,Z2435,Z3904⟩,⟨Z1016,Z1822,(R u120 Z2686 120),Z4043⟩⟩,⟨⟨Z174,Z1222,(R u120 Z2045 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z505,Z1527,(R u110 (R u101 Z2311 101) 110),Z3505⟩,⟨(R u21 (R u1 Z849 1) 21),Z1723,Z2541,Z3948⟩,⟨(R u85 Z1060 85),Z1866,(R u120 Z2791 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1108 85),Z1905,Z2849⟩,⟨(R u15 Z308 15),Z1296,(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨Z677,(R u15 Z1556 15),(R u110 Z2380 110),Z3649⟩,⟨Z929,Z1763,(R Z2616 u179 179),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4123,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1156 85),(R u37 Z1960 37),(R u57 Z2919 57)⟩,⟨Z403,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R Z2192 u44 44) u171 171),(R Z3259 u128 128)⟩,⟨(R u15 Z743 15),Z1606,(R u15 Z2401 15),Z3821⟩,⟨(R u91 Z979 91),Z1801,(R u60 Z2656 60),Z4028⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4146 u62 62),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1194,Z2009,(R u121 Z2941 121)⟩,⟨(R u76 Z488 76),(R u85 Z1488 85),(R u76 Z2256 76),Z3375⟩,⟨(R u76 Z814 76),(R (R Z1657 u92 92) u128 128),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3908⟩,⟨(R Z1036 u92 92),(R (R Z1843 u44 44) u164 164),Z2700,Z4049⟩⟩,⟨⟨(R u76 Z178 76),(R u120 Z1226 120),(R u120 Z2049 120),(R u57 Z3011 57)⟩,⟨(R u76 Z604 76),Z1533,(R u110 Z2358 110),Z3521⟩,⟨Z897,Z1728,(R Z2562 u178 178),Z3952⟩,⟨(R u85 Z1068 85),Z1870,(R u120 Z2795 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4107,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u85 Z1112 85),(R u37 Z1912 37),(R u120 Z2889 120)⟩,⟨Z353,(R (R Z1311 u28 28) u154 154),Z2117,Z3193⟩,⟨Z705,(R u15 Z1563 15),(R u15 Z2386 15),Z3665⟩,⟨(R Z934 u81 81),Z1773,Z2636,(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R u37 Z1970 37),(R u57 Z2924 57)⟩,⟨(R u1 Z408 1),(R u21 Z1452 21),Z2201,Z3263⟩,⟨Z777,(R (R Z1627 u28 28) u160 160),Z2413,Z3866⟩,⟨Z989,Z1812,(R u60 Z2667 60),Z4035⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4152 u62 62),(R Z139 u75 75),(R Z139 u75 75)⟩,Z1213,Z2022,(R (R u121 Z2945 121) u122 122)⟩,⟨(R u76 Z496 76),Z1503,(R u76 Z2264 76),Z3445⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1672 1) 37),(R u110 Z2472 110),Z3913⟩,⟨(R Z1040 u92 92),Z1848,(R u37 (R u21 Z2720 21) 37),Z4068⟩⟩,⟨⟨(R u76 Z185 76),Z1235,(R u120 Z2053 120),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u76 (R Z613 u75 75) 76),Z1539,(R u110 Z2366 110),Z3559⟩,⟨Z903,Z1735,Z2586,Z3956⟩,⟨(R u21 Z1078 21),(R u37 Z1879 37),Z2804,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1132 21),(R u110 (R u101 Z1936 101) 110),(R (R u120 Z2907 120) u128 128)⟩,⟨(R Z375 u136 136),(R (R Z1336 u92 92) u122 122),(R (R (R Z2143 u44 44) u46 46) u170 170),Z3231⟩,⟨(R u15 Z727 15),(R u91 Z1580 91),Z2390,Z3690⟩,⟨(R Z957 u27 27),Z1785,Z2643,Z4020⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4133,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1170 85),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨Z459,(R u21 Z1464 21),(R Z2219 u75 75),Z3321⟩,⟨(R u15 Z785 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2425,Z3898⟩,⟨(R (R Z1011 u28 28) u148 148),Z1817,(R u120 Z2679 120),Z4039⟩⟩,⟨⟨⟨Z160,Z4160,Z160,Z160⟩,(R u120 Z1218 120),(R Z2035 u56 56),(R u57 Z2954 57)⟩,⟨(R u76 Z500 76),Z1514,(R u37 Z2296 37),Z3491⟩,⟨(R Z827 u79 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3943⟩,⟨(R u21 Z1046 21),Z1855,(R u101 (R u85 Z2746 85) 101),Z4072⟩⟩,⟨⟨Z247,(R u121 (R u91 Z1265 91) 121),Z2059,Z3105⟩,⟨(R (R u76 Z617 76) u92 92),Z1543,(R u110 Z2370 110),Z3609⟩,⟨Z920,Z1752,(R Z2592 u122 122),Z3983⟩,⟨(R u21 Z1083 21),(R u101 Z1891 101),(R Z2829 u56 56),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4100 u62 62),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1105 85),(R u101 Z1898 101),(R u120 Z2840 120)⟩,⟨Z290,(R u121 Z1280 121),(R u57 Z2076 57),(R u121 Z3132 121)⟩,⟨(R (R Z666 u69 69) u79 79),Z1550,(R u110 Z2377 110),Z3641⟩,⟨Z925,Z1758,Z2610,Z3995⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4118,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1144 21),(R u101 Z1941 101),(R u57 Z2916 57)⟩,⟨Z400,(R (R u91 (R Z1388 u75 75) 91) u92 92),(R Z2167 u122 122),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u15 Z735 15),(R u91 Z1592 91),(R u15 Z2398 15),Z3816⟩,⟨(R u91 Z970 91),Z1798,Z2650,Z4025⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4140,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1188,(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨Z479,(R u85 Z1481 85),Z2251,Z3328⟩,⟨Z793,(R Z1653 u92 92),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3905⟩,⟨Z1018,Z1824,Z2689,Z4044⟩⟩,⟨⟨(R u76 Z175 76),(R u120 Z1223 120),Z2046,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z510,Z1529,(R u101 Z2313 101),Z3506⟩,⟨Z883,Z1724,Z2548,Z3949⟩,⟨(R u85 Z1062 85),Z1867,(R u120 Z2792 120),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1109 85),(R u37 Z1906 37),Z2850⟩,⟨(R u15 Z317 15),Z1305,(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨Z683,Z1557,(R u110 Z2381 110),Z3651⟩,⟨(R Z930 u81 81),Z1765,(R Z2618 u179 179),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u57 Z2921 57)⟩,⟨Z404,(R (R u91 (R Z1392 u75 75) 91) u92 92),(R (R Z2193 u44 44) u171 171),(R Z3260 u128 128)⟩,⟨(R (R u15 Z745 15) u143 143),Z1608,(R u15 Z2402 15),Z3823⟩,⟨(R u91 Z980 91),Z1808,(R u60 Z2661 60),Z4029⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1196,Z2011,(R u121 Z2942 121)⟩,⟨(R u76 Z489 76),Z1496,(R u76 Z2258 76),Z3385⟩,⟨(R u76 Z815 76),(R (R Z1658 u92 92) u128 128),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3909⟩,⟨(R Z1037 u92 92),(R (R Z1844 u44 44) u164 164),(R u37 (R u21 Z2710 21) 37),Z4065⟩⟩,⟨⟨(R u76 Z181 76),(R u120 Z1227 120),Z2050,(R u57 Z3013 57)⟩,⟨(R u76 Z606 76),Z1536,(R u110 Z2359 110),Z3524⟩,⟨Z898,Z1729,(R Z2563 u178 178),Z3953⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1873 37),Z2796,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4108,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1128,(R u101 Z1932 101),(R u120 Z2892 120)⟩,⟨Z359,(R (R Z1312 u28 28) u154 154),(R (R (R Z2138 u44 44) u46 46) u170 170),(R u110 Z3204 110)⟩,⟨(R u110 Z710 110),(R u15 Z1569 15),Z2387,Z3668⟩,⟨Z936,Z1774,Z2639,Z4015⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,(R u85 Z1167 85),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨(R u1 Z414 1),(R u21 Z1455 21),Z2204,Z3317⟩,⟨(R u15 Z779 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2414,Z3868⟩,⟨Z990,Z1813,(R u120 Z2674 120),Z4036⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,(R u120 Z1215 120),Z2024,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u76 Z497 76),Z1506,(R u76 Z2267 76),Z3447⟩,⟨(R u76 Z821 76),(R u37 (R u1 Z1677 1) 37),(R u110 Z2476 110),(R Z3916 u62 62)⟩,⟨(R Z1041 u92 92),Z1852,(R u101 (R u85 Z2736 85) 101),Z4069⟩⟩,⟨⟨Z186,(R u57 Z1242 57),(R u120 Z2054 120),(R u121 Z3039 121)⟩,⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z1540,(R u110 Z2367 110),Z3560⟩,⟨Z904,Z1749,(R Z2588 u122 122),(R Z3959 u62 62)⟩,⟨(R u21 Z1080 21),(R u37 (R Z1888 u5 5) 37),Z2806,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u120 Z2908 120)⟩,⟨(R Z376 u136 136),(R (R Z1337 u92 92) u122 122),(R u110 Z2148 110),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u15 Z728 15),Z1583,(R u15 Z2391 15),Z3756⟩,⟨(R Z962 u27 27),Z1787,Z2644,Z4021⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1171 85),(R u101 Z1988 101),(R (R u57 Z2929 57) u185 185)⟩,⟨Z466,(R u21 Z1467 21),(R Z2220 u75 75),Z3322⟩,⟨(R u15 Z786 15),Z1634,(R Z2430 u79 79),Z3900⟩,⟨(R (R Z1013 u28 28) u148 148),Z1818,(R u120 Z2680 120),Z4040⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4161,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1219,Z2042,(R u57 Z2955 57)⟩,⟨(R u76 Z501 76),Z1517,(R (R Z2299 u46 46) u173 173),Z3495⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1703 65) 101),Z2511,Z3944⟩,⟨(R u21 Z1050 21),Z1857,Z2753,Z4073⟩⟩,⟨⟨(R Z272 u5 5),(R u121 Z1268 121),Z2064,(R u57 Z3117 57)⟩,⟨(R u15 Z621 15),Z1544,(R u110 Z2371 110),Z3613⟩,⟨Z921,Z1753,(R Z2593 u122 122),Z3987⟩,⟨(R u21 Z1085 21),(R u101 Z1892 101),(R Z2830 u56 56),Z4092⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
