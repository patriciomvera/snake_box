import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436636262) (lf 57349) (lf 57349)) (lf 57177826181128) (lf 15906611405) (lf 2056403)) (node (lf 900799099506311300) (lf 3691405331) (lf 1098999269653364884) (lf 3326211)) (node (lf 7822230220957683957892) (lf 12953575611) (lf 1144037465285902542) (lf 3277139)) (node (lf 10805813393) (lf 56630687948871) (lf 15638241481) (lf 14228414548))) (node (node (node (lf 2483101701) (lf 139651399532616) (lf 2483101701) (lf 2483101701)) (lf 1053944579064430754) (lf 13893165199) (lf 17114783927)) (node (lf 13892722831) (lf 12148056213) (lf 16846135515) (lf 3326235)) (node (lf 14429642899) (lf 4362469408) (lf 486445941139456068) (lf 3252619)) (node (lf 319523) (lf 1646665) (lf 15906676941) (lf 12080144436))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 3288719399) (lf 14027448465) (lf 17114816699)) (node (lf 12013707411) (lf 16711688373) (lf 53332555702301) (lf 3244331)) (node (lf 12550627475) (lf 1613893) (lf 495453140528414758) (lf 126453501706256)) (node (lf 88255274414894044026257412) (lf 1044949476249747592) (lf 140203773452463) (lf 116560447045686))) (node (node (node (lf 13356032135) (lf 16644923512) (lf 13356032135) (lf 13356032135)) (lf 4362477613) (lf 102157552558725185994768402) (lf 17249067257)) (node (lf 10537312403) (lf 864795044787683500) (lf 15101288663) (lf 3293509)) (node (lf 8117414157133615890572) (lf 117111478853765) (lf 57731273498697) (lf 126454307012636)) (node (lf 88859811120685952352403462) (lf 1053962173398220994) (lf 1007699) (lf 126456722931776)))) (node (node (node (node (lf 1106053) (lf 16643981379) (lf 1106053) (lf 1106053)) (lf 483373) (lf 1695823) (lf 9224480056518695862450)) (node (lf 112709673787525) (lf 12148170899) (lf 1761367) (lf 3326221)) (node (lf 1252030384766599174) (lf 140200686117039) (lf 6510313504) (lf 3228003)) (node (lf 1581217) (lf 98531217785703672605851654) (lf 893035) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 53331750412361) (lf 2039929)) (node (lf 114908697043081) (lf 30239992635415) (lf 16846119067) (lf 3293473)) (node (lf 14429905047) (lf 12953460897) (lf 128108474179749) (lf 9663963152)) (node (lf 1368227) (lf 44535120437257) (lf 1957999) (lf 117659824472116))) (node (node (node (lf 2617319431) (lf 136354475212896) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 15101206733) (lf 999532)) (node (lf 1220629) (lf 8254906427) (lf 6241820701) (lf 3178801)) (node (lf 51129505521691) (lf 55531042054213) (lf 131407277777063) (lf 10469269532)) (node (lf 810742502000967812) (lf 876623) (lf 16040960209) (lf 126456051843126))) (node (node (lf 4899020807) (lf 106114751783057) (lf 14698602707) (lf 17249018081)) (node (lf 117108525670547) (lf 864795044384964764) (lf 17114603735) (lf 3293511)) (node (lf 1564827) (lf 125907840311429) (lf 7047274569) (lf 12080021539)) (node (lf 127005875298439) (lf 7315529805) (lf 679987) (lf 139650862661696)))) (node (node (node (node (lf 1204359) (lf 116561655005256) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 5302181903) (lf 16443547861)) (node (lf 112710479093893) (lf 6863008549520194945170) (lf 47834259308566) (lf 3277077)) (node (lf 14429642899) (lf 12819292335) (lf 1153045214430625952) (lf 3195245)) (node (lf 10805813393) (lf 118210990497927) (lf 1941739) (lf 1335403))) (node (node (node (lf 10000343173) (lf 139652204838996) (lf 10000343173) (lf 10000343173)) (lf 15906250925) (lf 53331750395921) (lf 1153058410315284712)) (node (lf 7674638256168252850312) (lf 30239925518358) (lf 53332555816989) (lf 3326245)) (node (lf 1319049) (lf 565315) (lf 8707908163813707907236) (lf 105562780467216)) (node (lf 3557138469) (lf 468418346611146760) (lf 13503516619794991923246) (lf 12080472116))) (node (node (node (lf 4765048839) (lf 15772450916) (lf 4765048839) (lf 4765048839)) (lf 12819243183) (lf 14027399313) (lf 2089087)) (node (lf 29139004465157) (lf 12550824091) (lf 123709890977949) (lf 3244351)) (node (lf 103914386186381) (lf 55531042021381) (lf 9076870068535266394310) (lf 105563585773596)) (node (lf 1368103) (lf 1679555) (lf 15638077617) (lf 139650191573046))) (node (node (lf 9740205138888510980100) (lf 11879686289) (lf 51132995510293) (lf 3162371)) (node (lf 14295474325) (lf 35738356211759) (lf 2089185) (lf 3244363)) (node (lf 35736342732817) (lf 8412670172895966150788) (lf 8121032777) (lf 12885426211)) (node (lf 3288653861) (lf 7315496973) (lf 2007267) (lf 14228676692)))) (node (node (node (node (lf 1597587) (lf 126457259802696) (lf 1597587) (lf 1597587)) (lf 1532079) (lf 1712335) (lf 16712130791)) (node (lf 1215997189231337478) (lf 29140413874196) (lf 1108003719927611542) (lf 3227927)) (node (lf 12282159239) (lf 35738356162593) (lf 15504023779) (lf 3244399)) (node (lf 123705863938193) (lf 127008023044231) (lf 1941613) (lf 17046683683))) (node (node (node (lf 11074117765) (lf 14362173526) (lf 11074117765) (lf 11074117765)) (lf 12684992653) (lf 14027448521) (lf 1007675)) (node (lf 5570207763) (lf 1499317) (lf 53332555767885) (lf 3309863)) (node (lf 12550643867) (lf 1614019) (lf 1892455) (lf 116557896908816)) (node (lf 6778429477) (lf 114912455598217) (lf 16040911023) (lf 105565330604086))) (node (node (node (lf 11208351879) (lf 15772467302) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 6107603027) (lf 8523726910)) (node (lf 10182836931262867980292) (lf 103916399665309) (lf 123709890863261) (lf 3350935)) (node (lf 8117288054694580748428) (lf 117111747322053) (lf 9076870068535266164902) (lf 116558702215196)) (node (lf 6912663591) (lf 1794255) (lf 1153052362329948336) (lf 116561118134336))) (node (node (lf 9731907717) (lf 3691421747) (lf 50583239688212) (lf 3252619)) (node (lf 99516339626117) (lf 69823216672815) (lf 17114521807) (lf 3178833)) (node (lf 1297071879269613584) (lf 43435608825863) (lf 16712016103) (lf 1597603)) (node (lf 3288637449) (lf 14027432077) (lf 2023651) (lf 15033983072))))) (node (node (node (node (node (lf 155653) (lf 1925187) (lf 155653) (lf 155653)) (lf 57177826164744) (lf 14832738445) (lf 1859795)) (node (lf 9887797121270329483268) (lf 92484965266054652776169490) (lf 1098995421161226388) (lf 3350935)) (node (lf 1237015) (lf 140200686117051) (lf 1843297) (lf 3178845)) (node (lf 12953329821) (lf 56630151012359) (lf 16712016073) (lf 14362001443))) (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 1417261) (lf 1958095) (lf 16577781975)) (node (lf 927837190414786694) (lf 9002857884217955877012) (lf 1794259) (lf 3178785)) (node (lf 118209782145171) (lf 12953575613) (lf 486445941139456036) (lf 3187075)) (node (lf 417827) (lf 44535120453701) (lf 15906676909) (lf 13087703092))) (node (node (node (lf 7231862348606289805445) (lf 126458870415456) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4228259887) (lf 123709085556937) (lf 1144052309766652090)) (node (lf 12013723795) (lf 2039989) (lf 6510321693) (lf 3260715)) (node (lf 14698111123) (lf 46734412161093) (lf 468430992672604198) (lf 15771762704)) (node (lf 99517413499013) (lf 1044949476249731208) (lf 131407143362735) (lf 117659958689846))) (node (node (node (lf 7305658333200028598407) (lf 17046683755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288702993) (lf 14430150867) (lf 17249067233)) (node (lf 12147925139) (lf 864795044787683484) (lf 17114603739) (lf 3342661)) (node (lf 1319067) (lf 125907571875973) (lf 7047274597) (lf 15771861020)) (node (lf 100617059360903) (lf 1679437) (lf 1007667) (lf 12885778496)))) (node (node (node (node (lf 1204357) (lf 16644595832) (lf 1204357) (lf 1204357)) (lf 483375) (lf 5436465223) (lf 16712114405)) (node (lf 95118293082253) (lf 12550856883) (lf 47834326425623) (lf 3211535)) (node (lf 1252047976952643590) (lf 17114341567) (lf 6510215200) (lf 3309923)) (node (lf 1843361) (lf 118211393167559) (lf 909419) (lf 15302156388))) (node (node (node (lf 4630814725) (lf 14227955796) (lf 4630814725) (lf 4630814725)) (lf 11879686309) (lf 53331750412305) (lf 16712130793)) (node (lf 6493974569610265067656) (lf 34638307581975) (lf 1810525) (lf 3326241)) (node (lf 118209782145159) (lf 17248559281) (lf 130307497435301) (lf 10939924496)) (node (lf 1466531) (lf 468418346611163204) (lf 69826438291535) (lf 123157382692916))) (node (node (node (lf 4764803079) (lf 139653010145376) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 123709085556881) (lf 999516)) (node (lf 29139004465171) (lf 549473243359494170) (lf 6241755165) (lf 3277107)) (node (lf 51129237069845) (lf 46734143692805) (lf 128108608413863) (lf 10940022812)) (node (lf 1026919682631049378) (lf 876635) (lf 16040927409) (lf 12214689846))) (node (node (lf 1140924421) (lf 12953460911) (lf 14430134419) (lf 17249018049)) (node (lf 117110136283283) (lf 1564735) (lf 1843415) (lf 3342663)) (node (lf 1564815) (lf 125908377182341) (lf 66527500738633) (lf 12080930868)) (node (lf 819750800901554310) (lf 6241755205) (lf 67076786634802) (lf 13422362691)))) (node (node (node (node (lf 1335431) (lf 117661166649416) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 7449731087) (lf 16443547829)) (node (lf 112711552966797) (lf 1482805) (lf 5839044630) (lf 3293461)) (node (lf 1237127) (lf 17114325175) (lf 1859683) (lf 3309933)) (node (lf 12953329821) (lf 127007083520135) (lf 1958123) (lf 1925283))) (node (node (node (lf 11074084997) (lf 123159664394326) (lf 11074084997) (lf 11074084997)) (lf 12684992677) (lf 53331750363153) (lf 2056315)) (node (lf 7674638256168252833928) (lf 34088551759894) (lf 6241869909) (lf 3211559)) (node (lf 87970997764232) (lf 581699) (lf 9003056068993060733092) (lf 9664225296)) (node (lf 3020201989) (lf 114912455614661) (lf 13503584176538449985582) (lf 15772057652))) (node (node (node (lf 10134560903) (lf 136354743648356) (lf 10134560903) (lf 10134560903)) (lf 12819226791) (lf 15101206673) (lf 8523825262)) (node (lf 46731190509573) (lf 16845856923) (lf 121510733455517) (lf 3277119)) (node (lf 121506572181645) (lf 97926090784102505085681668) (lf 9076870068535266394278) (lf 10469531676)) (node (lf 3691372583) (lf 1794253) (lf 1153052362330144976) (lf 12885450816))) (node (node (lf 9731907719) (lf 12953460881) (lf 50583239802948) (lf 3187075)) (node (lf 12147925125) (lf 69823350956087) (lf 17114554583) (lf 3260747)) (node (lf 53328528777233) (lf 1630279) (lf 15638257893) (lf 12886237248)) (node (lf 2617548809) (lf 14027432133) (lf 2007251) (lf 14362001475)))) (node (node (node (node (lf 873787397950718084) (lf 13422649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925295) (lf 14027448463) (lf 16712130775)) (node (lf 9731956871) (lf 3557064724) (lf 6241869907) (lf 3277079)) (node (lf 14429642887) (lf 4362584112) (lf 1876069) (lf 3285391)) (node (lf 15100813457) (lf 7896134315035445444742) (lf 7315693645) (lf 17046986878))) (node (node (node (lf 13221601413) (lf 15772336214) (lf 13221601413) (lf 13221601413)) (lf 15906349229) (lf 114912858284177) (lf 8523833435)) (node (lf 1812127763) (lf 1581239) (lf 6510321749) (lf 3326247)) (node (lf 14698127515) (lf 1630403) (lf 61029808365639) (lf 117657408552976)) (node (lf 6778298373) (lf 1044949476249747652) (lf 17114718415) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 5704933395) (lf 69827176546366)) (node (lf 10182981046450943836164) (lf 106115557138589) (lf 121510330736797) (lf 3178821)) (node (lf 8117414157133615939732) (lf 125907840344261) (lf 9076870067985174806694) (lf 117658213859356)) (node (lf 6912532487) (lf 1925327) (lf 1153052362061512880) (lf 117660629778496))) (node (node (lf 110510650499205) (lf 3959857203) (lf 117112149942421) (lf 3260675)) (node (lf 117108525670533) (lf 11732417495893935570990) (lf 1761487) (lf 3293521)) (node (lf 1297089471455658000) (lf 56630687899719) (lf 15638257865) (lf 13422362659)) (node (lf 26390829498376) (lf 14832738501) (lf 2023635) (lf 15301640259))))) (node (node (node (node (node (lf 155655) (lf 1597547) (lf 155655) (lf 155655)) (lf 385069) (lf 15906480269) (lf 1859763)) (node (lf 9887797121271134789636) (lf 12282405043) (lf 9003002017000365523092) (lf 3178761)) (node (lf 47832446984211) (lf 140200686117047) (lf 6510313552) (lf 3318163)) (node (lf 15100813469) (lf 56630687883271) (lf 1117020816129425608) (lf 14362632278))) (node (node (node (lf 2483134469) (lf 123159530176596) (lf 2483134469) (lf 2483134469)) (lf 3288703013) (lf 1695887) (lf 16577781943)) (node (lf 1187857) (lf 1499191) (lf 2056411) (lf 3211553)) (node (lf 12282159239) (lf 12953559217) (lf 468429893160960036) (lf 3219847)) (node (lf 811043) (lf 40136939708425) (lf 15906480301) (lf 109963242962996))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 14027432137) (lf 8255283293)) (node (lf 12013756563) (lf 2040001) (lf 6241820749) (lf 3309867)) (node (lf 981886983818403986) (lf 55530505183301) (lf 495453140528185382) (lf 136349106503696)) (node (lf 125906229502117) (lf 647245) (lf 9372022478413690945710) (lf 123157516910646))) (node (node (node (lf 1122313) (lf 17047576702) (lf 1122313) (lf 1122313)) (lf 4362477585) (lf 14698586323) (lf 17249067201)) (node (lf 14295408787) (lf 864795044787617948) (lf 1843419) (lf 3211591)) (node (lf 1564833) (lf 125908377247941) (lf 66527500755017) (lf 136349911810076)) (node (lf 127005875364007) (lf 5436448837) (lf 811091) (lf 15772155968)))) (node (node (node (node (lf 1335429) (lf 17046683715) (lf 1335429) (lf 1335429)) (lf 876603) (lf 7449747535) (lf 16712114389)) (node (lf 112710479126669) (lf 12282388627) (lf 5839142982) (lf 3178773)) (node (lf 1237139) (lf 12819325111) (lf 53332488618016) (lf 3342691)) (node (lf 12953329809) (lf 127007486189767) (lf 876643) (lf 15436374118))) (node (node (node (lf 2508919334607006007301) (lf 15772319828) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12685025453) (lf 53331750395977) (lf 17249018101)) (node (lf 7674566190327676371080) (lf 34088551858214) (lf 53332555817045) (lf 3178789)) (node (lf 1237129) (lf 9445602264933595480224) (lf 9003074085041039229124) (lf 98965710602256)) (node (lf 1859747) (lf 468414498119122952) (lf 69826438291503) (lf 125356405981236))) (node (node (node (lf 2617434119) (lf 126459138850916) (lf 2617434119) (lf 2617434119)) (lf 4058562945784431820814) (lf 14027432081) (lf 8188166236)) (node (lf 46731190509587) (lf 12819341499) (lf 105180088500219139439820828) (lf 3162431)) (node (lf 51129505521685) (lf 55530236715013) (lf 127008828350631) (lf 98966515908636)) (node (lf 1026915284114751620) (lf 12175328519692063703106) (lf 17248886993) (lf 15772074038))) (node (node (lf 4899020805) (lf 11879702673) (lf 14698569875) (lf 17248821441)) (node (lf 10537312389) (lf 35738356244535) (lf 17114603727) (lf 3162443)) (node (lf 855771900466610318) (lf 7822338331541218279556) (lf 8121032805) (lf 12214255651)) (node (lf 1035927981531652258) (lf 7315497029) (lf 2023669) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 123158724870216) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 495439944778039310) (lf 16443416757)) (node (lf 918828891648401540) (lf 3557179428) (lf 14430134471) (lf 3326229)) (node (lf 1499287) (lf 17114325167) (lf 6913040483) (lf 3342701)) (node (lf 15100813469) (lf 127008023109831) (lf 1925347) (lf 16643981347))) (node (node (node (lf 13221568645) (lf 125358687682646) (lf 13221568645) (lf 13221568645)) (lf 11611185293) (lf 12396576851988690042896) (lf 1040507)) (node (lf 1204243) (lf 12282290327) (lf 51133398294557) (lf 3227943)) (node (lf 1270064576834265106) (lf 680003) (lf 9003074083391570215076) (lf 13087408144)) (node (lf 6778363941) (lf 110514274869385) (lf 17114718439) (lf 136351522422836))) (node (node (node (lf 11208302727) (lf 139653278580836) (lf 11208302727) (lf 11208302727)) (lf 11745419407) (lf 1728595) (lf 69827176546366)) (node (lf 46732801187861) (lf 9224227824150620029082) (lf 123709890928845) (lf 3309887)) (node (lf 121508719730837) (lf 97926681079912863791333380) (lf 8781695141208057757862) (lf 13087506460)) (node (lf 6912598055) (lf 1925325) (lf 1153052362330144944) (lf 13087801408))) (node (node (lf 110510650499207) (lf 864788446912544912) (lf 50583239802900) (lf 3195139)) (node (lf 14295408773) (lf 69823350956079) (lf 1794263) (lf 3293515)) (node (lf 53330676293661) (lf 47834058006599) (lf 136904835916005) (lf 548899)) (node (lf 7046750245) (lf 14832771277) (lf 2007219) (lf 14362894422)))) (node (node (node (node (lf 1089541) (lf 15772221512) (lf 1089541) (lf 1089541)) (lf 1532067) (lf 1695943) (lf 17114783975)) (node (lf 96216999387271) (lf 12148170917) (lf 8255152219) (lf 3293463)) (node (lf 14429905047) (lf 4362584096) (lf 59930162520101) (lf 3309935)) (node (lf 15101075617) (lf 8486430125394151096454) (lf 7315693613) (lf 100067638165556))) (node (node (node (lf 11074183301) (lf 136353804124246) (lf 11074183301) (lf 11074183301)) (lf 15906218125) (lf 15101206735) (lf 8523833403)) (node (lf 3422740499) (lf 2039991) (lf 53332555767837) (lf 3162411)) (node (lf 102814874558611) (lf 1728707) (lf 61029808136231) (lf 123154966773776)) (node (lf 55528894341157) (lf 936859236700815496) (lf 17114718383) (lf 13087719478))) (node (node (node (lf 11208417415) (lf 139653412798566) (lf 11208417415) (lf 11208417415)) (lf 4362477615) (lf 6107619411) (lf 17249067259)) (node (lf 10182981059645553156114) (lf 106115557073053) (lf 1008927827197329612) (lf 3195205)) (node (lf 8117414157133615939724) (lf 112713432342661) (lf 1908841) (lf 123155772080156)) (node (lf 56628540203047) (lf 1794243) (lf 1153051262549885104) (lf 123158187999296))) (node (node (lf 13490004101) (lf 3557187603) (lf 1098999269653364932) (lf 3293443)) (node (lf 117110136348821) (lf 11732696719620923932718) (lf 2089175) (lf 3342673)) (node (lf 1297089473536073756) (lf 47833655336967) (lf 136904835915977) (lf 13423108168)) (node (lf 57177826181156) (lf 15906480325) (lf 2023603) (lf 15302418532))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1925315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 368675) (lf 8707854109071898083468) (lf 1728691)) (node (lf 86321394720901) (lf 12550840499) (lf 1098999269653250196) (lf 3244301)) (node (lf 47832446984199) (lf 12953575599) (lf 53332488618016) (lf 3162467)) (node (lf 1319057) (lf 98530627489893313900199942) (lf 1925227) (lf 15033172003))) (node (node (node (lf 2483200005) (lf 125358553464916) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 1712209) (lf 16577650871)) (node (lf 2951695242168969052172) (lf 34638307680279) (lf 1794203) (lf 3244321)) (node (lf 14429642887) (lf 17248559293) (lf 486445941139210276) (lf 85771570872336)) (node (lf 1351843) (lf 44535120453641) (lf 1067481769849749676) (lf 116560312827956))) (node (node (node (lf 1543577607) (lf 15772418144) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 114912724066449) (lf 8188166236)) (node (lf 7748434236364146507923) (lf 136352328237236) (lf 51132995575837) (lf 3326251)) (node (lf 1286173) (lf 42336097181701) (lf 135805726957799) (lf 139647641436176)) (node (lf 125906229436549) (lf 745551) (lf 17248936173) (lf 125356540198966))) (node (node (node (lf 1140924423) (lf 139654620758136) (lf 1140924423) (lf 1140924423)) (lf 11215908654132681342992) (lf 14295916691) (lf 141304358772929)) (node (lf 99516339626131) (lf 851282596235411612) (lf 15101255887) (lf 3227975)) (node (lf 1269903) (lf 117111747289221) (lf 8121032807) (lf 139648446742556)) (node (lf 127005338427527) (lf 6241787981) (lf 811059) (lf 136352327729216)))) (node (node (node (node (lf 1597573) (lf 17047249022) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 7449731143) (lf 16712114357)) (node (lf 112711552868493) (lf 12550824083) (lf 5839142934) (lf 3227925)) (node (lf 12282159251) (lf 17114325179) (lf 17248821469) (lf 3178861)) (node (lf 15101075617) (lf 127008023060679) (lf 1007723) (lf 876579))) (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (lf 11879686285) (lf 44535388905489) (lf 17249018089)) (node (lf 7674638256168252850316) (lf 34088551858198) (lf 6510321755) (lf 3309861)) (node (lf 1220745) (lf 1597507) (lf 9003074085041039229092) (lf 100065222246416)) (node (lf 1351717) (lf 468418346611163144) (lf 13503584176538450182190) (lf 126455917625396))) (node (node (node (lf 4764917767) (lf 15301697636) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 15101206729) (lf 884828)) (node (lf 46732801122323) (lf 12685107355) (lf 123709890978005) (lf 3211583)) (node (lf 414347110381682700) (lf 55531042086981) (lf 131407143297191) (lf 100066027552796)) (node (lf 1026919682161262724) (lf 1695949) (lf 17248886961) (lf 136351656640566))) (node (node (lf 4899086345) (lf 12953460909) (lf 1744981) (lf 1157564758855778496)) (node (lf 12147990677) (lf 69823350956091) (lf 1843407) (lf 3195211)) (node (lf 1318945) (lf 8412634141899923931268) (lf 7047258185) (lf 12215148598)) (node (lf 1035923583015338118) (lf 7315628109) (lf 2056437) (lf 14227767363)))) (node (node (node (node (lf 1335443) (lf 125357748158536) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 14027448519) (lf 17114800375)) (node (lf 918828892453707908) (lf 3557179412) (lf 14430036119) (lf 3211543)) (node (lf 1761431) (lf 1581121) (lf 106993846205060452603936802) (lf 3211631)) (node (lf 106113677893777) (lf 127007486173319) (lf 2056427) (lf 16644333688))) (node (node (node (lf 10000375941) (lf 126458199326806) (lf 10000375941) (lf 10000375941)) (lf 15906218149) (lf 12396644407632502292496) (lf 1007707)) (node (lf 1543675923) (lf 9076653868811560468630) (lf 6241869853) (lf 3260711)) (node (lf 10537361555) (lf 811075) (lf 9003074085041038983332) (lf 109960827043856)) (node (lf 3557072901) (lf 128106595147913) (lf 16040911055) (lf 139650057355316))) (node (node (node (lf 13355786375) (lf 15435915366) (lf 13355786375) (lf 13355786375)) (lf 16040452263) (lf 5839167571) (lf 8523825214)) (node (lf 46732801122309) (lf 106115557187741) (lf 123709890928797) (lf 3326271)) (node (lf 6936696433977169445004) (lf 97926681115943859833552900) (lf 9076843046387410583718) (lf 109961632350236)) (node (lf 3691307015) (lf 1695939) (lf 1071986469257216176) (lf 109964048269376))) (node (node (lf 13490004103) (lf 1466419) (lf 46734747664404) (lf 3227907)) (node (lf 14295670933) (lf 69823216705591) (lf 2089179) (lf 3342667)) (node (lf 53330676293649) (lf 56630151028807) (lf 128108608659657) (lf 1335363)) (node (lf 3288653833) (lf 15906513101) (lf 2056439) (lf 15033172035)))) (node (node (node (node (lf 1409359877) (lf 136352864600136) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 16040714439) (lf 17114783959)) (node (lf 11745239183) (lf 12685058213) (lf 1810651) (lf 3326231)) (node (lf 12282159251) (lf 35738289045536) (lf 59930162274341) (lf 3342703)) (node (lf 303139) (lf 8486466157489704943750) (lf 13429720636300764741676) (lf 105565196386356))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488437388) (lf 123709085573265) (lf 17114816731)) (node (lf 10134659219) (lf 1581237) (lf 6510321741) (lf 3195179)) (node (lf 120407060603027) (lf 1859779) (lf 495453140528414790) (lf 125353990062096)) (node (lf 55528894275589) (lf 1044945627757707400) (lf 140203773452495) (lf 109963377180726))) (node (node (node (lf 13355901063) (lf 16643981419) (lf 13355901063) (lf 13355901063)) (lf 3288719377) (lf 5839151123) (lf 9445881521099734106302)) (node (lf 10182981059645083369476) (lf 103915996946589) (lf 1008927827197264028) (lf 3227973)) (node (lf 8117414155484147122316) (lf 125908377215173) (lf 66527500755045) (lf 125354795368476)) (node (lf 56628540137479) (lf 1925339) (lf 1007715) (lf 125357211287616))) (node (node (lf 13490069641) (lf 3959873587) (lf 990909030104334484) (lf 3318163)) (node (lf 117110136283269) (lf 11732696719070832541742) (lf 2089167) (lf 3227987)) (node (lf 1319069) (lf 56629748359175) (lf 16712016101) (lf 14227767331)) (node (lf 57177155076104) (lf 13758931085) (lf 2056419) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1232434c37b0919 0x18d432b486b8702 0x21be22b848e90db 0x21c632385e108e5) (w 0xc0e18183090441 0x252439c5e10cad 0xdec249487587fe 0x14c42f8853690ef)) (q (w 0xbe40e982ac8a63 0x19dc33c86c1041e 0x13941f04537800e 0x17a4247487989de) (w 0x121c2f9847e90f7 0x121e13c82ae88ff 0x55a43ec45708e9 0x6a43fc13701ce))) (q (q (w 0x512440c10d0226 0x1ada0a2c28d0516 0xc1c11046b78e36 0x145429f43018602) (w 0x221607b84809107 0x962443c4570919 0x1c9437748898b7a 0x223630686309117)) (q (w 0x1eda447c18b0265 0x1262448c7a909fa 0x17843294893871e 0x11f244bc48d112b) (w 0x1854442489986b2 0x226e1798656910b 0x5b244ec6970211 0x3dc3ac489f82fe)))) (q (q (q (w 0x1a5c08548a18e9a 0x22961ac847e9147 0xa62453c44f0a21 0x19fc34e48a984f2) (w 0x1a760e882ac8cff 0x22ae3db80f71061 0xf3436287050de9 0x104c44b48ad841e)) (q (w 0xe4400d44138822 0x83c34186c6912f 0x22be23184808d8f 0x4ca458c5e70a49) (w 0x1c8434c48b382fe 0x3bc07887a68d33 0xfcc1e048a19142 0x1a0c34f48b5877e))) (q (q (w 0x6a45bc1090d3f 0x1e7a405c7971016 0x225a45cc7ab033a 0x65409948978676) (w 0x22f631d86569177 0x83a45fc5e908ed 0xfec1f046c58d8a 0x144420e88c1893e)) (q (w 0x1e143fa88809187 0x43c00d4881822e 0x231640787d10232 0x2082463c4c30c95) (w 0x6e414d48c989fa 0x233613c82969197 0x6a467c4db1149 0x4ca468c0f501ca))))) (q (q (q (q (w 0x230424048d380fe 0x190a460c8d10906 0x86c10c84a50cba 0x235631a864a91a3) (w 0x1e9a46bc4631181 0xb0c3ce48d98586 0xaf43e048db857a 0x237e17982ac91bb)) (q (w 0x1074470c4a70a01 0xd7c29948e382da 0x239e22283c291cb 0x178c32548e986b2) (w 0x23b62f4829691d7 0x222e1e6888b0e2d 0x6bc0fe48ef8b62 0x23ce330863091e3))) (q (q (w 0x23d646f85e31135 0x19da47bc1770a15 0x1c36088f98e42 0x23f61b983aa91f7) (w 0xf3400388f90de1 0x23fe01581fe91f3 0x1bc2480c2790529 0x177c29149038e42)) (q (w 0x241e1a48472920b 0x1492484c2790559 0x1a0c340490b8372 0x1a0e14480c68d03) (w 0x1482486c5990c8d 0x1822487c4730bca 0x12ec32549118516 0x7f248ac6351227)))) (q (q (q (w 0xbcc48449178372 0x12f406a84749233 0x191c2cc85d29237 0x16941f0491d8c6a) (w 0xcec2ed85d5082e 0x176c11885d2923f 0x2486189865e8463 0x248e32f85ef0c61)) (q (w 0x24962e982310b4d 0x882493c24f03d5 0x105c2ed49298c82 0x24b62b781fe9257) (w 0x1a497c6350c8d 0x11d233bc6790cee 0x182c29646798bd2 0x19e633c82989263))) (q (q (w 0x17542ed83f70b4d 0x24d61a483ac9267 0x1eb249bc1030565 0x1c7a49cc7a50692) (w 0xfb4323493b8d8e 0x23ee47d820e927b 0x1eda49fc4330a19 0x1b0410749418cc2)) (q (w 0x250e2f382ac8d83 0x251623a85e10c8d 0x14824a3c5e30c8d 0x1bc41e649498bbe) (w 0xb7c16c82208de3 0x253633088649297 0x11cc4a7c5e10c95 0x316062829092a3)))))) (q (q (q (q (q (w 0x1a4a9c5e30cad 0x11d2338c6730ce2 0x12f42844673897a 0x250647a894092ab) (w 0x249a494c5971251 0xbbc49d49278352 0x194c32b824b0b62 0x255e48c88309277)) (q (w 0x24b24acc2790561 0x12ac240492d8372 0x17a4158495b8192 0xdac299495d8922) (w 0xbac08188e292bf 0x56a4b0c2ad0562 0x23ac14b4963826e 0x259e200847c92cb))) (q (q (w 0x231a4b4c5e90919 0x9c4057496b8c6a 0x23de21988f692db 0x14024b7c36b08fd) (w 0x197620e865d094a 0x3a44b8c137018d 0x25d6233828d12e7 0x2b24a0c9410f3d)) (q (w 0x9e44b0497780f2 0x4ec0ad49618a06 0x25ee09b816c92f3 0x25f60f582111265) (w 0xa5a4bfc1030561 0x226c3a8498181aa 0x3144c0889f0e9e 0x1254468860904ee)))) (q (q (q (w 0x7ac10c825504a6 0xa4c03081a9058a 0x226c3ed49838c6a 0x18d44c187c3058a) (w 0xdcc30c8887057a 0x1f624c1c62d0a9a 0x235c3e082c51136 0x23d43ec48d78352)) (q (w 0x128c46087c1058a 0x6a40e888d70a02 0x107428180610676 0x230410d81ea9183) (w 0x18b403081a9057a 0x1822460c9830c6a 0x7aa168c2d305a2 0x43430482910432))) (q (q (w 0x197428084a3022a 0x1840d48497083a 0x140c2a686191182 0xc82148c62d0526) (w 0x61c3a382d384ca 0x234430444978fd2 0x45c0b680c5092a 0x6a40e889610432)) (q (w 0x9543e882930a9a 0x5bc24b40c584a6 0xaf416281eb018a 0x18b403086190352) (w 0x21c4bb40c58522 0x95612a80a28523 0x2502062c6610189 0x74446d82c3058a))))) (q (q (q (q (w 0x166432740c5818a 0x125e0c38746892b 0x856171821505d1 0x184171c1a903d5) (w 0x18c4305893285d3 0xba4108821b049e 0x152c2a780c5057a 0x182c4be40c58c32)) (q (w 0x219431882bd124e 0xaf40f542e98352 0x6a4174892304a6 0x153c2a5861900c2) (w 0xba61a0847e83d7 0x7ac06286691095 0x18b623184828a9b 0x7ae0f586610a99))) (q (q (w 0x21f22a6c4c90c95 0x230606a865d8992 0xfde2ed83f70ba9 0x11d2468c09f0161) (w 0x14642ab48d78992 0x582491c6190aea 0x170411049338116 0x48c23584989283)) (q (w 0x15242ee49618c4e 0xb7411045498bb2 0xd0429a42d785ae 0x1b7639286dc92ef) (w 0x5822a6c6350a99 0x16b4456497d846a 0x17942a149838b56 0x261e22783c2930b)))) (q (q (q (w 0x21e24c4c5190aa5 0x144243cc7a30f66 0xdcc2ad498b89b2 0x263e255847e931b) (w 0xb524c8c9850921 0x16a42a842d58272 0x265609c815a9327 0x265e2b885671031)) (q (w 0x120a4ccc0570aad 0x17fc32f499b81ee 0x1854231899a933b 0x26862028096933f) (w 0x154a340c681000d 0x188c2ab49a38c3a 0xec24d2c5190ae6 0xdec2a249a780de))) (q (q (w 0x26ae28a85409353 0x150a4d6c03902c1 0x26c61bd89af8a2a 0xf024d9c9290cbd) (w 0x18224dac44f0af6 0xdcc4c949b78c66 0x235e06a88d69327 0x120a4dcc5190aa1)) (q (w 0x18d432a49bb806a 0x26fe1c989b4937b 0xd541e689030dbd 0xe411a81cc9207) (w 0x21d601d88749383 0x270212ac05904a9 0x6a40f649c1834e 0x190e2cb864283db))))))) (q (q (q (q (q (q (w 0xe7a2e2c5930b89 0xcec1ce439f8676 0xe6e19d839a873b 0xdb21b8c33906e1) (w 0xce41b7436d8672 0x7be0d481ee86df 0x7322d3c5910b4d 0x69c0e441cd834e)) (q (w 0x73e0d381ce8393 0x167a0e5c1a70395 0x6840f0459f8b12 0xa0e0d1828283c3) (w 0xd5a230c33508c1 0xcc41aa43578662 0xe1e199838686ab 0x16ca1c4c3330711))) (q (q (w 0xcc41a945b38b16 0x16be2c585ae86a7 0x145a2d8c58b0b61 0x67c0e045178b1a) (w 0x23163cd88c48383 0xa42472c61111c9 0x18444af42918322 0x266e30a899a92bf)) (q (w 0x230a4d8c5611361 0x85c48f48c38672 0x260e2c58982923f 0x1a29bc19f0a6d) (w 0x19d4003467d8cfa 0x1e33d80068ceb 0x83a33dc6bd041d 0x1b0c10746bd8d7e)))) (q (q (q (w 0xa0e3658282841f 0xf3235fc6ed0799 0x1bcc1e646c38dde 0x1bb637a83cc8d97) (w 0x11821e6c6f70799 0x1c0423046ef8dfe 0x1bce384851688c3 0x145a37ac70d0a2d)) (q (w 0x1c1c28b46f78e16 0x1b3639186cc8a2f 0x1afa33dc7230cf5 0x1c8c28b46bf8e46) (w 0x1bfe39287108a2f 0x1af233ac7250ce9 0x1c9436146bd8e4a 0x1a3e390868e8d87))) (q (q (w 0x1b7a35ac7210d69 0x1c8437346df8e42 0x1bbe39086ee8dcf 0x1a379c7210de5) (w 0x1c6c10740078e36 0x1b2e38d86ca841f 0x1aa2349c7050d25 0x1c1437046a98e0a)) (q (w 0x1ba638286e88dc3 0x19f237dc7050df5 0x1c14376467d8e0a 0x1b5e36c86d68ddb) (w 0x1a82358c6d90d61 0x1b6435d46a18db2 0x1a5636c86948d77 0x1aaa344c6d90d11))))) (q (q (q (q (w 0x201c00d46ab8db2 0xf5e1eb801a8db3 0x6a19ec33d0035 0x201400d43398672) (w 0xcbe197801a8e03 0x6a19dc33b0035 0xf4400d433f867e 0xf761ee801a87a3)) (q (w 0x6a382c7fd0035 0x1fc400d47078fda 0x1c2e3ea801a8e13 0x6a386c80f0035) (w 0x1ef400d47118fea 0x1c86400801a8e37 0x6a391c7f90035 0x1cd400d47258f46))) (q (q (w 0x6e3aa801a8e6b 0xf8200cc01907c1 0x3c1f047558ef2 0x5600a83e0801f) (w 0x1b621f0c7930ea9 0x1e4438046d98f26 0xcbe3bb832e8e03 0x1bd219fc1ad067d)) (q (w 0x69437b46f5834a 0x145e0d285168def 0x1c12379c1a50de5 0x1df438347058f16) (w 0x1c263c087088e0f 0x1c32385c7730e15 0x1e14388470d8f36 0x1c6e3b7871a8e23)))) (q (q (q (w 0x1c8a390c78d0e41 0x1dac39247238f12 0x1cae39587348e4b 0x1c2a00dc74b0035) (w 0x14d239ac119021e 0x12ac301864f0b32 0x1d2e308847f0906 0x1d560dc88b10529)) (q (w 0x205a3b7c077137d 0x23ea3b9c5710ada 0x6dc3bcc27d04f6 0xf0a3d1c29b052e) (w 0x113c3dec58106be 0x5400c880a8fab 0xf0a3f6c861001e 0xd8e2c0844f06c6))) (q (q (w 0x1fc608c810f0671 0x1fd608c810f1015 0x1fe62d084490ba5 0x1ff627184ed0029) (w 0x20063d2837b0f5d 0x124c22f837d0ced 0xd244104805891e 0x119c19c480790aa)) (q (w 0x1eb2407c47f110a 0x1c92458c7a50ad6 0x12124dfc119021e 0x177c32349c38682) (w 0x116447c49c58a46 0x76c47d48f988b6 0x7440fe49c783aa 0x19405949c9835e)))))) (q (q (q (q (q (w 0x273607387089397 0xb524e7c1d91355 0x67c0fe49d1850e 0x48406349d38342) (w 0x4dc14489d588d6 0x32423b40e781ce 0x2766256847293af 0x1422256c4ad0a11)) (q (w 0x13cc3f649db8956 0x12c6258850893bb 0x150a4efc3ff012d 0x278e28a89e183b2) (w 0x1c2a4f2c0fd0901 0x279e00780150032 0x1c324f4c1d70561 0x27ae432800f002a))) (q (q (w 0xcb24f6c167015d 0xe3c3b049ef8616 0x163c32449f18eae 0xec1b749f38b12) (w 0x3f40b0848507fe 0x163c32349f58c2a 0x27e631c864a93ef 0x27ee09081271015)) (q (w 0x27f612182450ca9 0x27fe19a833108e5 0x280631381290931 0x27ba501c1af03fd) (w 0x19ec36449ef8cca 0x1afc37c426784ce 0xab237cc4350d93 0x1b8a502c27f05ee)))) (q (q (q (w 0xcc401483530d02 0x28262c68522940f 0xab2505c5e70a85 0x16244fb4a0d8486) (w 0x283e28a85ea93ef 0x28460d0819f03fd 0x243e2cd834f121d 0x27ba509c57b0bad)) (q (w 0x14742f5418d831a 0x285602785428a3b 0x285250bc5150a45 0xa42924a15809a) (w 0x286e2da85da9433 0xada50ec5150a41 0x28863138a1f8252 0x288e2c7858b0ca5))) (q (q (w 0x2896177863d0cad 0x15ec513c38f0aa1 0x10343294a298b6a 0x2822516c50b1457) (w 0x16743244a098b12 0x28c6177831c945f 0x28ce30a846313c9 0x192228ec6450a39)) (q (w 0x13f43e846459292 0x28d621483ae9293 0x28ba51bc0410671 0x7fa482c59d120a) (w 0x543824a39804e 0x193a51dc00f0032 0x118c4494a3d844e 0xadc0e88200947f))))) (q (q (q (q (w 0x290e0f482b69483 0x279a51bc1a7146d 0x163429049e78fca 0xfec26f4a458b12) (w 0x11040574a478906 0x74415b4a498142 0x293600c833a9497 0x293e37687130b3d)) (q (w 0x192a528c71f0b61 0x16d42a94a538c6e 0x9843624a558af6 0x7942a94a5784ba) (w 0x543884a598b72 0x296e41d8019001e 0xc72369c6d305fd 0x4ac24c4a5d85da))) (q (q (w 0x22b252fc6270722 0x11642394a61944a 0x9ac18189b294c7 0xeb2181c66504de) (w 0x145429249b3869a 0x299e38e85b094cb 0x150a534c3e90c8d 0x14542b189cf081e)) (q (w 0x16d41fb4a6b83b2 0x16d41818a6d8af6 0xbac4394a6f8cca 0x15ec1c783c094e3) (w 0x10e422287ec94e7 0x120c1fd836e94eb 0x2c0758a778902 0x137c0c080ac94f3)))) (q (q (q (w 0x29ee1ec80a10882 0xeb253ec2f310d9 0x5451b4a7f8682 0x2a0e26185089503) (w 0x142a542c5e311bd 0x11644ec4a878852 0x276613f82ac88b3 0x27ae432801913d5)) (q (w 0x2032544c4fd1061 0x12ec2844a8b89fa 0x13d427d89e6951b 0x278e2b189e2951f) (w 0x882218c4310a19 0x6a548c26f04d6 0x293207fc0fd01fe 0x3fa526c38b0722))) (q (q (w 0x95c17140ff81d6 0x237a12bc5570aa2 0xeea549c1a10346 0xeea54ac3c1006a) (w 0x3ac2414a9786e2 0x2a6e0ec81fc9533 0x1ec1ae84470779 0x2a7e1b883bc953b)) (q (w 0x2aa550c6350ca5 0x2340b04aa38456 0x9b404f80ae954b 0x23ce30b88f2954f) (w 0x14861a2859b0a41 0x1c4a554c051070d 0x2aae2cf83550dc2 0xd3e2cd834f10e1)))))))) (q (q (q (q (q (q (q (w 0x2ab617881dd0559 0x14fa557c1df0561 0x16ca558c40d0816 0xbc0574ab38e2e) (w 0x77c2a14ab58162 0x15ec2a84ab78706 0x187c5144ab98b6a 0x7ae0f585529453)) (q (w 0x2aee30b86510aa2 0x2bc058802f012d 0x2afe0ba8954957b 0x25a560c0970165) (w 0x8bc01b840302a6 0x120a01bc0ad0162 0x16d418141538c1a 0x15c1ce43038c3a))) (q (q (w 0x2b162cc85309587 0x14c24ccc0551331 0x16842ee4ac78b42 0x2b2e019895e9593) (w 0xcf2566c09f02d9 0x10741ce4acf80ee 0xd52569c49915a3 0x2ca56ac6710db6)) (q (w 0x26144344ad78116 0x168c0e2852e930b 0x1544062855295b3 0x2b6e28c852e818b) (w 0x126256ec45710d1 0x7444d84adf88c6 0x104e209841495c3 0x11f220ac46308f9)))) (q (q (q (w 0x4ac56f4ae386be 0x2b9625785088257 0xab2573ca3d0641 0x2032574c1a10346) (w 0x14643044aeb8c6a 0x2bbe0ec82b095db 0x27fe3fb84bb13fd 0x2bc607d836108fd)) (q (w 0x12321b1c07d06c5 0x1542579c3350666 0x18742df8af5871a 0x2bde2b685248b7f) (w 0x3b457cc0790265 0x2bf613c85ea95f7 0x4ca513c623144d 0xeb257fc47f006a))) (q (q (w 0xccc0328b018ae2 0x2bcc3f94b038662 0xcba582c4eb15e7 0x2352583c019001e) (w 0x9e44c04b098956 0xcc41998b009617 0x2c3631184989603 0xcdc2f584fd15d5)) (q (w 0x2bae19a87a104f2 0xcdc19881b915ed 0x2bae15f8aea95ef 0x1d2a587c2370391) (w 0x12443f94b1186be 0x35409b87529627 0x224e3118892962b 0x2a5a58bc35f0905))))) (q (q (q (q (w 0xbc0994a97952a 0xc6a017c0ed02c2 0x107424c4b1985e6 0x2c760c388d29637) (w 0x18c258fc58311e5 0xbcc18e4b218c32 0x12041fd84829647 0x291e5238480964b)) (q (w 0x1fca593c265063d 0x15e43184b29891a 0x15d45904b2b8c32 0x2cb626a847e9643) (w 0x2a2a597c8d51515 0x19a43184a8b94fa 0x17424c4b318c36 0x2cd622485109667))) (q (q (w 0x14b255dc5b51575 0x76447a4b3786be 0x6bc064874a91eb 0xa5a59cc295052e) (w 0x184458b4b3b8192 0xcd44eb8132962f 0xe4445a49d78662 0x2bac54587d2967b)) (q (w 0x11fa3ddcaf30f76 0x2bae07b8a8b86be 0x2c1a579c4670901 0x5c41904b07802a) (w 0x2c1e4018b06967f 0x2c5a5a0c1030265 0x1940994b4388ce 0xcc419983ac968b)))) (q (q (q (w 0x188c1c78558968f 0x2d2e17982ae9693 0x224a5a6c0e5065d 0x3d45a64b4f88d6) (w 0x183407888ae969b 0x2d4e04680b296a3 0x2c144ff4b55889a 0x2c1621c85da93ff)) (q (w 0xc725abc38d0781 0x1dc1eb4b5982ea 0x2d7603b813296b7 0x11ca5afc2e30aa5) (w 0x3dc4574b618976 0x2d961af841496c7 0x2c1c4b08b5b077d 0x1eec4018777149a))) (q (q (w 0xbac15b4b5b89ea 0x2d6e4738b5a96cf 0x5dc18f82eb1481 0x13ac3fb4a4184ca) (w 0x159c15d87d31482 0xa3423588930ffe 0x1fc03b8733065e 0x202408e8b5b00ca)) (q (w 0x29063dd8627057a 0x105c27a8445160d 0x290403e83c3077e 0x1d4c0c887329483) (w 0xccc1d589550866 0x2c1e4eb816f0662 0x184423e84ab165d 0x2c1c3f74b2f88c6)))))) (q (q (q (q (q (w 0x202408e8571165e 0x29043f587bb057a 0x66c0378732960f 0x2c1c3fb8b4713ae) (w 0x4742b88b2f0fde 0x1fac3dd82bd1012 0x29043f58b031482 0x275e3dd82bd1012)) (q (w 0x180c2998b0f0a59 0x2c5423b4a418be6 0x29040638331066a 0xcbc1468b430fde) (w 0x2c043f5807d00ee 0x1e84032812f025a 0x1eec15e88090572 0x4cc0bf87529607))) (q (q (w 0x124406480d50206 0xcc419a833308ee 0x6bc48685308ea7 0x12ac14b829b0bc6) (w 0x1844241847d0192 0x1e8458187530fde 0x275c3f987bb0572 0x11fc255864e921b)) (q (w 0x14b407a8599160f 0x184448686031482 0x1e8458187530fde 0x275c3f987bb0572) (w 0x24360728b428ea7 0x2c4a4ebc5810ea5 0xcd41998103023a 0x2c3e2b987fe9607)))) (q (q (q (w 0x2c3a589c2eb0635 0x32414d81f30a86 0x1bc39981870266 0x275c3f58b0100ca) (w 0x1d4c2ae83370666 0xaf440482b90f42 0x1d4e3dd8b030f76 0x5840ac813905c1)) (q (w 0x2c3e31382b693af 0xaf43d08af71011 0x1fec57bc7bb0572 0x189c59447538ea6) (w 0x2c563dd83350666 0xc6c3ff82eb1485 0x7cc0fc82770a86 0x3245a6829b052e))) (q (q (w 0xae43d083370666 0xd7c3f585711602 0x1f4c3a98af70ff6 0x1eec15e88090576) (w 0x61c0328b150266 0x1fac580806f0e66 0x1d4c57b87fb06be 0x2c0c3dd82bd1012)) (q (w 0x171c29747338f76 0x1ccc4ff87ee8ea7 0x1f4e11a81c88e67 0x4fe236813f018d) (w 0x11b621b86fb0d71 0x1ae63108313056d 0xdc203dc07b0779 0xdc61dd8a9507fa))))) (q (q (q (q (w 0x1c223f5c87b0561 0x20b400a800f0032 0x274618789d08fff 0x9b411089291296) (w 0x3cc38449ff84e2 0x3b438440e381c6 0x2340ac4af781c2 0x2dc47d4b0189b2)) (q (w 0xab455682b105da 0x2ab630e855091f7 0x154c2aa86230735 0x28fe3118a3e9607) (w 0x1562488c6251221 0x22b258ac5b50c3a 0x722594c2f705f2 0x35c3404b2f8082))) (q (q (w 0x12ec4a84b43819e 0x119c0758682968f 0x1a0e3bc829681d7 0x22ca3bcc61116c9) (w 0xe8c37c4b4d8226 0x141431b83e90816 0x2544325864f091a 0x22625adc4570976)) (q (w 0x41c4f4489989aa 0x2d96362867d13d3 0x2da614a82290c9d 0x41c15880510921) (w 0x2db6205838896d7 0x1da40cf81a30529 0x2dbe22b85ea8ed3 0x2a0a5b8c3730925)))) (q (q (q (w 0x113c2eb4b7382ea 0x26260f2898896eb 0x123a5bbc38f1349 0x14645144895912a) (w 0x2dee2318b1696f3 0x2dba5bec3ed0755 0x21f25b7c1a50346 0x167c324487d8976)) (q (w 0x149438985e116ff 0xea425786ed091a 0x1424214842d074e 0x28444e983190a16) (w 0x81c0d2819f0ae2 0x1e54574878f0eea 0x67e15c876d0586 0x1dfc22a89db1109))) (q (q (w 0x68c0d28b6f0bd6 0xc8413286f8834b 0x142424684bf0816 0x18dc2f0878f0eea) (w 0x696285819f034a 0x1d2439480ef1639 0x1dec0d2817502ee 0x68c1588103033e)) (q (w 0x67e15c876d0342 0x1db454984f10f31 0x67e0cf87870572 0x1db454984fd0f31) (w 0x67e0cf87830572 0x67e0cf82bf0ee1 0x6862aa84171605 0x1da20d1c3a30a09))))))) (q (q (q (q (q (q (w 0x107c1cd419f833e 0x16ec58241a58aa6 0xe8e25d8474840f 0xba21d3c6010909) (w 0x106428842e98192 0x107e3128988882f 0x2aea37cc4270a15 0x4445a747298af2)) (q (w 0x1da6020836c8e93 0x1bda3b6c0650761 0xcdc37946f7866e 0x1bd619b86f48de7) (w 0x22ba28bc3370a2d 0x3dc07147718c1a 0x1dd630a8b6281c7 0x26aa3bdc55f135d))) (q (q (w 0x9cc0c6477f8abe 0x31630c80c4831b 0x4aa3c1c61115c5 0x664580412b8c4e) (w 0x1e1e30a8a788333 0x203a1a7c4c5069d 0x1874537478f81ee 0x1e662b189ce8f2b)) (q (w 0x29ea407c2251209 0x17e42ac48af879e 0x119c3c345558aaa 0x17e61ea87948ab3) (w 0x21323c3c4c5121d 0x22a23cac5670ada 0x145448549058372 0x243e00c8a809217)))) (q (q (q (w 0x24024c4c55f1215 0x1bd42f549af8372 0xdec08282a70d02 0x1234247886d06fa) (w 0x273e0cf82a50f76 0x11cc22b83490696 0x6fc14c49d388ae 0x29be22b89069423)) (q (w 0xeba53cc19f15a9 0x7644d84a7b884e 0x90c4a185409503 0x14a41b74943848a) (w 0x14fa294cb250082 0x2aee28a8a9386f6 0x12341d584551385 0x28ee4288a3a9387))) (q (q (w 0x1c3256ac57b077d 0x11ca574c11b0222 0x29e4580c3cd0966 0xac2582c19f0d02) (w 0x11ca5a7c1050502 0x3625b1c4c5127a 0x2dbe0cf86710d1a 0x14325c0c2250381)) (q (w 0x130c2198b8382e6 0x44c0868722970b 0x156c2c98940970f 0x6439549418c3a) (w 0x2e263a18015001e 0x42a5c5c4bb0a09 0x2e3615782ad009a 0x2a7a03dc36100f5))))) (q (q (q (q (w 0xe2254fc00900ea 0x15ac1d54b8f8dd6 0x17c430184849723 0x142c1f385089727) (w 0x24ee0cf893a972b 0x1e8a4c1c19f1305 0x67c4e347a3833e 0x19c60cf8670938f)) (q (w 0x19d2003c19f000d 0x67c47c4675833e 0x1a060cf868091f3 0x19f233bc19f0ced) (w 0x67c362467d833e 0x1b1e0cf86c68d8b 0x19ea360c19f0d81 0x67c35e467b833e))) (q (q (w 0x83e0cf820e8d7b 0x2982402c19f1009 0x67c4564a61833e 0x295e0cf8a56915b) (w 0x281a133c19f04cd 0x67c47d4a07833e 0x2ca60cf8b2891f7 0x2d0a341c19f0d05)) (q (w 0x67c5b24b43833e 0x2d9621488ac833f 0x2e5e07080ed1015 0x1b125ccc58111c9) (w 0xdfc2a14b9b8cfa 0x1c6633b8718973b 0x175a5cfc5c50bad 0x1a125d0c2370456)))) (q (q (q (w 0x186442e4ba38ce2 0x543914ba58c2e 0x2e9e4238019001e 0x102c5d4c6810799) (w 0xc841768a569757 0xdd41d54bad863a 0xbe44844baf8852 0x58c0b04bb183ba)) (q (w 0x6e414c415f82be 0xa660ce851082c7 0x8ee11e823b02c1 0x133635f87030999) (w 0x1bd2381c3750919 0x2ece1bd837d1686 0x1b4a44ec6751139 0x2dc5b7420f841e))) (q (q (w 0x2dbe12285b08da7 0x13245dac0d512c9 0x3341a18ba8976f 0x115c32e847301a6) (w 0x11fa5dcc37d06ea 0x174a5ddc36101ea 0x2ef62c88593089e 0xf5429687690a5d)) (q (w 0x156a3b4c5950b22 0x15dc59b4bbf83a2 0x2cde2ca85910c22 0x21425e0c0570735) (w 0x1bc1014bc38a62 0x2f1e2b98552978b 0x6e41014bc990a2 0x154c03085509797)))))) (q (q (q (q (q (w 0xe225e6c5950b26 0x1d8a5e7c6f10dce 0x3dc077882d0cba 0x7641564bd18192) (w 0x274e31a89d297a7 0x2f4a5eac1d90401 0x18442964bd384f2 0x2f5e2ca859106be)) (q (w 0x24c429782c1165d 0x164410b860b0afe 0x12f428642c18b2a 0xf6c5d3876302e6) (w 0x2f6641683df07aa 0x5824bbc1af12ed 0x109c5de8bd909ba 0x174c3b48b2f0542))) (q (q (w 0xf542c982170a5e 0x13762ca859107be 0x7645ecc2bb0f99 0x2074037820117b7) (w 0x21d426e858117bb 0xf7c1ed8b89042e 0x2f1440e44dd87aa 0x14b429a8581035e)) (q (w 0x16542c884dd178b 0xf541ef83db1712 0x164412d8bc489bb 0xf6c1398b890b2a) (w 0x1b625e2c3d507be 0x1f3452d812b12c2 0xeb40ec837306f6 0xf7c1ed83d50402)))) (q (q (q (w 0xd7c1b5881d00de 0xc9426e8bc50682 0x2e2412d832b0652 0xf541ef83db04e6) (w 0xca616088610ace 0x2ef42138b8b174d 0xf542c985810ba6 0x2f742c883df07b6)) (q (w 0xca4308882d0656 0x2e2416088610ace 0xf6c1ea825b04e6 0x1eca160c85107be) (w 0x7f40dc8329857e 0x76448b44dd84b6 0x6e45ed81fc92c3 0xca4160856304b6))) (q (q (w 0xca630e865e8583 0x29425c7c681171d 0xfc1b64a518d8e 0x2f160dc87b2977b) (w 0x207451d806f1795 0xf542ae857b0ae6 0x14ba5edc3df07b6 0x6e42a988510bda)) (q (w 0x80410181d1035e 0x96c2b8806f17bb 0x21841398b890b22 0x16541608859058a) (w 0x164c1ea83db07be 0x16442c98bdc97bf 0x2cbc2964bdd8b2a 0x16542c882170a5e))))) (q (q (q (q (w 0xecc19585d2965f 0x20b2195c5910b26 0x3241958483110e 0x289c41d81f31152) (w 0x164c2ca8bdf103a 0x13741b982c110b2 0x18943e68b2f1476 0x154c2aa85ed0bf6)) (q (w 0xf7c2ca8bdd0526 0x21642c983d507b6 0xb8a195c25b0582 0x17b426ecbcd0576) (w 0x6bc0dc88510a5e 0x96c19581d103fa 0xb0442c85910436 0x13742a9432b8b2a))) (q (q (w 0x15b44288b2f0bda 0x2184149821b0656 0x16541608859058a 0x117c2f5432b8b26) (w 0x9cc5ed8b8889bb 0xf7c1ed83d504b6 0xb0619582c110b2 0x802195c105091d)) (q (w 0xb043d94a2780de 0x114c2e942c1857e 0x164c06288470cd2 0x2cea5edc5950b22) (w 0xe6c2468b1d0bd2 0xf6c3d984eb1076 0xb0410d821704ea 0x18544164bdd86e6)))) (q (q (q (w 0x165c22a84570c12 0xae45ee4bdf8b2a 0x86c5e682e3056a 0xad62c985950aa6) (w 0xad43128b190f99 0x198c43287e504b6 0x164c2c884530ba6 0x86c10b82c104ea)) (q (w 0x2f7653e87cc856b 0x1f942ca85510c4a 0x114c2e9866310ca 0xb0413a85930b22) (w 0xad615a821b042e 0x16441a083491785 0x2f8615c87b29787 0x2f7e3d9828517bd))) (q (q (w 0x154455686230a01 0x16541ef83db0b26 0x12242804be3856a 0x2f9615a83df07b6) (w 0x20ec311839916bd 0x165410d859317ca 0x18445de4b5f97c6 0x6e44288b2f0a62)) (q (w 0x61c09982b90f66 0x7f403281af023a 0xe3c40e85710402 0x218412d859107aa) (w 0x86c10b827517b6 0x154c0e88be30582 0x164c2ca8b5f0c4a 0xad41ef83db0a02))))))))) (q (q (q (q (q (q (q (q (w 0x7f40dc8bde96bf 0x20b459b88510ada 0x12241cd848d08ae 0xdcc5ed886107b6) (w 0x18742a981d1179a 0xcea5dec5930b2a 0x64409980ed01c2 0x1d8c0ba832097bf)) (q (w 0x804032811d17be 0x20ec1c7881d0ae2 0x2f340e882e3177a 0x2f8c5af861d0aa6) (w 0x2f6c43082b5108e 0x96c2ca87930b26 0xb0410b82750fca 0x96c19042b58436))) (q (q (w 0x211a5afc2c10fca 0x2d7c0ba8bbd89d6 0x1eca5afc2c10fca 0x1945edc2b91796) (w 0x4745af876317be 0x157413a825b0f26 0x86c10b857310a2 0x2d7e1cc82b50582)) (q (w 0x2f8e0fe81b917c1 0x156c0e8885104b6 0x18942ca859316be 0x2d7e15a855d0ae6) (w 0x12425edcbdb10a1 0xa542f4827d113a 0xa9440182b90f66 0x2f6c03682b9178a)))) (q (q (q (w 0xf6c1b9839b008a 0x20ec428881d04b6 0x156c0e88be2978b 0x164c3128b5f178a) (w 0x15ec2ae825b0b2a 0x2d7e15a857310a2 0xca25e2c1b90529 0x165c58c88651626)) (q (w 0x1f942e7825b0b26 0xb0415a8b5f0f9a 0x2c4e4a982ac856b 0x219258cc0ef0ec5) (w 0x2f6e1798b5f89fa 0x15944288bd71039 0x21cc4344bd78abe 0x2f96334884697c7))) (q (q (w 0xf024b0c56312c1 0xb0c3d94be780fe 0x216412d885112c2 0xb0c5974961856a) (w 0x271a4b0c9610c16 0x1f325f4c27b04fa 0x14ba4b0c961057a 0x6dc14a4beb8c22)) (q (w 0x285444e87b317db 0x17a42f2845f0572 0x124c53e848d0f9a 0xad442c85671006) (w 0xdec5f7c2c10fca 0xad442c84eb1076 0x25844308847103a 0x76450588de97e3))))) (q (q (q (q (w 0xf6c1cf8be697e7 0xdcc5f74be7856a 0x49403a809b00c6 0x1f345de883b17ce) (w 0x211c2298bf114fa 0x218410d821704ea 0x2ef616087e512c2 0x9d4228866f0ba5)) (q (w 0x164c2c8821b042e 0x2ef44b086510a06 0x5bc1904bbd8582 0x2f9e16087e504b6) (w 0x21425f7c3491215 0x2cbc14a8bf18372 0x9dc2fa82850f66 0x45c18d82eb161e))) (q (q (w 0x2fd616087e504b6 0xa045fbc6751145 0xacc46f806900da 0x1f340ec82f317aa) (w 0x2074401848917ea 0xad442c8567177a 0xb043f2896110c2 0x6dc1014bf584b6)) (q (w 0x227415c806d0f66 0x117c50a87cd1006 0x21a42498bf30bca 0x20745fa883b06f6) (w 0x25844308567177a 0x216416087e504b6 0x2cbc5f84961856a 0xadc15c85f50f66)))) (q (q (q (w 0x9dc14a87b2965f 0x45459782b70572 0x21945dec6210626 0x198c2e94bf192c2) (w 0x16442c9845317eb 0x19d41bd88a297f3 0xab42f382810a86 0x216440182eb0566)) (q (w 0x2612451c7cd056a 0x13f441d498586f6 0x2fc43e681d9130a 0x219415a88590ace) (w 0x3bc4694bf192c2 0x5d43d981030ec6 0xc7c48482b302de 0xb043f2825b17b6))) (q (q (w 0x2e8e5d1807097f7 0x26461c281071321 0x2fec41d8b4f1746 0xad442c80a51006) (w 0x2cba5fdc021103a 0x1f343108313022a 0x96c0fe820117f6 0xad442c856717e2)) (q (w 0x25844328bf9108e 0xb0410d821704ea 0x7645de87cc965f 0x219415a8859165e) (w 0x2e2c4164b2f92c2 0x174c2138617111a 0x21842c985910cc2 0x21945fc8847165e)))))) (q (q (q (q (q (w 0x86c10b827512c2 0x1b445149618582 0x1f340ec8bd500d2 0xad442c825b0626) (w 0x2cbe0ec89849147 0x187c310883b0f9a 0x2ef62c985970cbe 0x157415a88591146)) (q (w 0x2fec0fe48a392c2 0x2fc63e681d917aa 0x85c13a825b0c42 0xb0415a88590436) (w 0x197c1898bf097f3 0x85c13a88a317f2 0x96c10d85930b2e 0x157415a88590582))) (q (q (w 0x5d458c48a392c2 0x25842e788a29633 0x18dc25986469147 0x1f9412d831a97e3) (w 0x282c1564bf98582 0x13c44234a0b83b2 0x23d442c48a39146 0x219416087e5056a)) (q (w 0x2b0c0994bfb9146 0x3244698bfd8932 0x181c14287b3052e 0x4a45f382b704ee) (w 0x85c13a8bf905d6 0xb0415a83db0436 0x4a65fd87cd0c4e 0x4a41ef83db0a01)))) (q (q (q (w 0x2c2428841299146 0x96c190816f0252 0x228c43282c10fca 0xa16067889c8253) (w 0x25842e785d10251 0x20742c088508253 0x228e02a81ee8ba3 0x7bc0f680610255)) (q (w 0x2cce0308b3292c3 0x159409481d11309 0x2fee2f2848c97cf 0x2f9c40e4bff8a86) (w 0x20ea5f3c2b510b2 0xad410d8be712c2 0x26245f04be78252 0xef41a0835f10a2))) (q (q (w 0x9d422881ed1146 0x2f9c0f78061042e 0x216416081290436 0x2a7c0f74be1856a) (w 0x146c3bd837304ea 0x216416083d5042e 0x86c15a812903a2 0x7ba54fc44f17c2)) (q (w 0x21442c083c100c2 0x4a4451844f153e 0xe7254fc2b50436 0x173c288439d80c2) (w 0x66c09980370a62 0x9d40fe8453035e 0x2402e805906da 0x96c2c883d5042e))))) (q (q (q (q (w 0x4a445181d10582 0x7bc5f0821b056a 0xad4094821b10a2 0x13ac41d4037953e) (w 0x207401b89b100bb 0x74415a8859153e 0xad442c85670252 0x23544324037908e)) (q (w 0x2fe41758bbd0976 0x20742b280370b9e 0x2f8441682b510b2 0xb060d7829484eb) (w 0x192c5a385e31786 0x1da430987b30976 0x2f84416881d04ea 0xe0c4814275806e))) (q (q (w 0x177c31b8a790a86 0x193c01480cf07da 0x161c4b28b470c96 0x216409481d11006) (w 0x9d41d0851b056a 0xdc5f0882d0976 0x184c478852e806f 0x74412d85950b22)) (q (w 0xdc3d943838252 0x159c13a85810706 0x245a01bc2b510b2 0x157c09481d104b6) (w 0xad442c803710a2 0x1ecc15c81ec806f 0x4a415a821b006e 0x86c15e81ec806f)))) (q (q (q (w 0xdc43082b50252 0x4a631a8648806f 0xdc2c885930ba9 0x253215ac66b04eb) (w 0x1f343d981d91232 0x31442c82bd0586 0x1f9413a85950b26 0x9d613a8be5056a)) (q (w 0x2a4a15ac4af1305 0x11ca1c1c8690bca 0xd34292466b88ae 0x2f4c3e647698376) (w 0x216415e82c30f66 0x219432f82eb0af2 0x165c13a862f0c56 0xd044c7462b8b26))) (q (q (w 0x15e45e988588c5f 0x1f9413a862b05e6 0x1f3416187b3058a 0x6bc29a4275857a) (w 0x228e25785048c57 0x18d425789830ca5 0x253613d829491e3 0x298a4c7c5ab0ca5)) (q (w 0x1232531c3490966 0x2f0e1bd8a9f88ba 0x27f45f0c67b0e1d 0xc841f782270b3e) (w 0x18d42c388d50c92 0x271c2a14be59462 0x14f629e81fe97cf 0x80a5fcc67d14ad))))))) (q (q (q (q (q (q (w 0x10da600c1b504c2 0x47c4b946c98d92 0x14924b9c467051a 0x1dea601c1bb06a2) (w 0x2142602c1db070a 0x75c33b4b37966e 0x18e43244c078d82 0x164c2cb89209813)) (q (w 0x1b12490c8650c42 0x2072605c2f505de 0x222c5b74b37966e 0x303622b8b629117) (w 0xafc3f282b917b9 0x6dc0d889c6981f 0x200c2c382030402 0x304e312855a9823))) (q (q (w 0x20b260ac09502c1 0x3840728763176e 0x306631282b6982f 0x80460881d110b2) (w 0x304618d82eb05de 0x24b42c281d11825 0x21b418c8be50a36 0x114c40e839b0bae)) (q (w 0x30441328743163a 0xa3460b813300ca 0xf6c2c986d9016a 0x122401b85950b22) (w 0x303c3d9818b022a 0x6c43d14c1184ea 0x200c2c38c138536 0x1d8c0398c14982f)))) (q (q (q (w 0x305c064814d0266 0x85c190831b05ea 0xf5602284ab07aa 0x1d0c06480730265) (w 0x9844fe82650f46 0x161c608804507aa 0x45446a86351006 0xf5660787b30316)) (q (w 0x2edc41680f515fd 0x12ac1ea802f0ec6 0x1ecc0c5811511aa 0x87c17087e5181e) (w 0x1744238c0f042e 0xbe3f28bdd108e 0x14dc37b82f717a5 0x33c2f58b6b0cfa))) (q (q (w 0x9e4401858708ae 0x20721eac1b9004e 0x12041af8455139e 0xf54416861108fe) (w 0x12ac31a81b910a2 0xa5411480270192 0x18d432588cd0c92 0x1f3460787b304f2)) (q (w 0x1cc5a643d58576 0xbc1ea805c95ff 0xedc2a9402f908e 0x9945ea88591282) (w 0x164c10b807f0e86 0x1942ca821f0f26 0xeb44bb885080bb 0x7641bd89b103fe))))) (q (q (q (q (w 0x20745e0855b10b2 0x16441ed859300ba 0x17603284890b2a 0x211c01784f110c9) (w 0x9d42b88860805f 0x16442c98b7487ab 0xbc2ae8847006e 0xbe01783d5103a)) (q (w 0x114428581770e85 0x14021eac02f084e 0x12241ef83db0a06 0xd243aa43df805e) (w 0x61c1698742908f 0x177c2a0497782de 0x2dd603783ae969b 0x9f443d80291139))) (q (q (w 0x6e44c482950536 0x160442c8851180a 0x164c1ea85d70af6 0xa9401b88030b22) (w 0x22724c4c27510c2 0x9f44b4887b06fa 0x6e43aa8295069a 0x22725e0c2a51006)) (q (w 0x76c2f4845f17da 0x200c4348877130a 0x2f341cd4bdd854a 0x2f7442c85730aa2) (w 0x262440e8bc110a2 0x188415c87b30b2a 0xf7c24483db0b26 0x194449086650fca)))) (q (q (q (w 0xf54509492187be 0x262601b85910b26 0x7441558b711281 0x165410f8793042e) (w 0x21442b9852e9427 0x8433e86c5036a 0x7f41008107035e 0x161c5098b4f0fd6)) (q (w 0xf7c40185950b22 0x24843e682f105da 0x7f40108ba29427 0x26444c28bd5169e) (w 0x1854509885903b2 0x5dc18c8b5b105a 0x24843e688030b0e 0x1fc5a04a13805e))) (q (q (w 0x10a4205881d0926 0x99425787430dda 0x2eb4284850b172a 0x1d8c0bf8a130642) (w 0x1f34401858716e6 0x284e0178bd11242 0x16c2e6c5cd0161 0x25042a9805d0736)) (q (w 0x87c3c98593042e 0x122401b859507b6 0xf7c30e89210f9a 0x2f3402c85cc80bb) (w 0x262402e82e300aa 0xf7c01b821b0c3a 0x40c58e40599242 0x7644c282b3103a)))))) (q (q (q (q (q (w 0x20b430a805910b2 0x2f44401858716b6 0x9943a1831d02de 0x1f340178a130636) (w 0x9fc34e40599242 0x2164456861d0ab6 0x270c1b9837b06ea 0x207425584bf095e)) (q (w 0x185421383d50a0a 0x2d6c02c882d0bb2 0xc6c132826104ba 0x16442c385931426) (w 0xf7c01b88030b2a 0xbc5e889210f9a 0x12fc21840598f66 0xafc02c87e480bb))) (q (q (w 0x41c33b40598f66 0x87e14982c6842f 0xf56490827500b2 0xa545de81b90ba1) (w 0x199419485d510b2 0x16442c985970616 0x1f3402c8279006e 0x1661ea83df1242)) (q (w 0x15020efc1df1321 0x292a1eac2470496 0xf7e14a81fd04ee 0x16442c9866f0ba9) (w 0xbc2818275006e 0x2c3c3038bfc8863 0x189c08e83db03a2 0x3245a245978192)))) (q (q (q (w 0x80418c8be48b9b 0x20ec08e85970b9a 0x165e4bb82eb00b2 0x1e8c2f381db1739) (w 0x216440e8597052e 0x214421885730b02 0x200c2c381b90362 0x219417a82b90f66)) (q (w 0x23c449d44318fca 0x9845168509172a 0xa541ef85e30632 0x161c4328a250862) (w 0x20ec313811d1006 0x1ecc01782eb00b2 0x20ec27e87e50572 0x21b443243df80b2))) (q (q (w 0xf7c02c883b09fa 0xdcc51a8b6e87bf 0x7dc363855b0e3e 0x2c4c512865903a2) (w 0x14e431184fd10ca 0x2f6c2ca85870b26 0x98401780591076 0x2c4c5af443184ba)) (q (w 0x2f6c218885903b2 0x234c40e80591076 0x2c643a1831b022e 0xbc18e816f02ee) (w 0x1f3402c883b17b6 0xa52218c7e507be 0x9e418d890903e2 0x2f6c21887b30b2f))))) (q (q (q (q (w 0xf7c3e680591076 0x1c34d43df8fca 0xaec1ef4431971a 0x1b644bd87628ba3) (w 0x1dc03e81730146 0x86c46981330e86 0x28e0b7802f07b6 0x1a9417b82f90d79)) (q (w 0x13f40bc88650437 0x29fa1edc0d50b0e 0x4cc29a837300ca 0x20b423186110932) (w 0x5bc2ca859107b6 0xbac06480a3103a 0x2f521edc0591076 0xbdc17c82670b9a))) (q (q (w 0x187c311886510b2 0x5bc3d9858707b6 0x20b21edc0591076 0xd0423885350c22) (w 0x10cc03785050762 0x1644051881d07b6 0x324175802f0b2a 0x219417b88f08147)) (q (w 0x15cc2ec88590cca 0x200c2c885930bae 0x2e54213802f006e 0xbc05185090a16) (w 0x6c442882bf062e 0x45c14a81af0372 0xafc3d98279119a 0x20ec1ef85d10f9a)))) (q (q (q (w 0xafc1ef40a380b2 0x6e43118bc887b7 0x2f4c14a81d110b2 0x16542c982791212) (w 0xf7c5ec80591076 0x1661ed87b30146 0x11e2051c28d12e1 0x5dc59343db8696)) (q (w 0x26042f4891a87bf 0x175c2138b8a8b0f 0x157401b85910b26 0x2cda017c02f00b2) (w 0x2f5c42c856d0ae2 0x9d4430802f105a 0x1b4a017c0590aba 0x115c437848d009e))) (q (q (w 0xac10140378e66 0x83414185ea80b3 0xd54580420d8b1e 0x12742f542758dc6) (w 0x16462078aa08507 0x12cc5294593891a 0xf3453183888b2b 0x2ea22e8c6810dd6)) (q (w 0x7643cc8b4f0b16 0x80c12081e08bab 0x13644f3469d83fe 0x1440ff46d989a2) (w 0x1d0e36782fc80a3 0x1c3c3b1c63916fd 0x1e4e25986bf115a 0x704100820503c1)))))))) (q (q (q (q (q (q (q (w 0x1fa23d9c69d1702 0x1eca3e6c7dd09e2 0x19d433e86b30d5e 0x2f545c081fe8fcb) (w 0x19f45c786af03b2 0x7fc5c082009007 0x8c1d28a78903b 0x288c20788ac905b)) (q (w 0xa6a41dc3331542 0x92c41d41bd837a 0x299a41dcaa110da 0x1ee2374c3890dd2) (w 0x6d40fe48518572 0x218615c87c490b3 0x1b9c05e8a0f0711 0x103c1e686f10d02))) (q (q (w 0x21960278aa10c6a 0x11d41f587330966 0xd241a8886f091a 0xeea478c45708ee) (w 0x26aa48dc57b089e 0xc6c17f81d50496 0x17ac3e6863914ae 0x1bb436b8681017a)) (q (w 0x13c28a8381079a 0x201c48d885c8daf 0x1efa490c51b0682 0x6543b049418572) (w 0x250433188a71236 0x1ccc22b86d71242 0xdcc1f583410956 0x24824a0c34906a2)))) (q (q (q (w 0x1a041e6838109e2 0xfac3998941020a 0x115c246804f06e6 0x1eda490c35110de) (w 0x12cc490894189e2 0xe042ea86d69243 0x11141dd46d7809e 0x10242bd84f7174e)) (q (w 0x212c36b8bcf1086 0x12cc32e8921102a 0xfac1a0873311e2 0x1234027837308ea) (w 0x11dc1a4835110de 0x25043d546d788ae 0x2194490c2bf11e3 0x21bc39986d70966))) (q (q (w 0xd4423a83eb091a 0x1b5e22b84770692 0x1c10685d5171d 0xf2c2c685eb017a) (w 0xd2436b858f0792 0x11dc1f5873306a2 0x115c246804f08ea 0x1ad43d9420d90de)) (q (w 0xf2635f86f10d5a 0xe941bd89cf0f65 0x1aec35886351206 0x14f45e743cb879a) (w 0xf2c1a580230056 0x1ad62598aa1081e 0x1bd435686bb0f65 0x1ccc35a46bf8a2e))))) (q (q (q (q (w 0x115c246804f07d6 0x12741e446b590de 0x1f9405e86bf0bd6 0x1bc434c81088793) (w 0x19fe33f8108893b 0x1afe42e891b1041 0x212c42185771629 0x1e7a36bc841102a)) (q (w 0x7040fe47b390a2 0xc6c17f8205048e 0x1ac42f5863914ae 0x1b8c37086cd0a2e) (w 0xd541c080bd0db6 0x13c1f5890314f2 0x1bfc3b186bc8a2f 0x1e4c1c0869d0d66))) (q (q (w 0x80c0ff824104c2 0x1ace1f580230056 0xdd41d2837b0791 0x115c3d986b30a2e) (w 0xf26259804f07d6 0xdec0ec88ff14f1 0xdd45d44517905a 0x13c435f46b38696)) (q (w 0xac0ff81d10dae 0x20b428b86b314f2 0x1ad425983c9020a 0x11dc1f583410e66) (w 0x1234027837308ea 0xf26106886f08ae 0xafc35ac2bb0f39 0xac29e83888d7f)))) (q (q (q (w 0x1bc41e586e70696 0x12340278aa1081e 0x1ccc490886f08ae 0x1afa1c4c4b307d6) (w 0xf241c4882d020a 0x11d423b83eb0e66 0x21bc22b848d009e 0x1b02106c9f3041a)) (q (w 0x8c02c438990b2 0x11d425d820c80b3 0x7a42ab420d88ae 0x12d42638ba88793) (w 0x7c51c43cb81a6 0x21b401b82ab098f 0x21bc15c87b90992 0x34c44e453d841a))) (q (q (w 0x7c01382028daf 0x20ec01b82610dcf 0x289426484c50966 0x115c246820d0a7a) (w 0x1b9c33f8a568a7b 0x19fe44e804f016e 0x1bfe1ba86c90761 0x65433188a70f7e)) (q (w 0x1f2c3e887c50e9e 0x99426284b30572 0x1ccc01b801f0dce 0x115c24684710956) (w 0x13c05b87330dae 0x1d8e4378457091a 0x12cc37f8b1d1041 0x1e4e4318747098a)))))) (q (q (q (q (q (w 0x163e2c7858d0bd5 0x2054416c57b1629 0x163c37f84f11086 0x7643c984c50966) (w 0x7fc13281d10552 0xdc00f80270dce 0x40c23880c90e66 0x115c246837310de)) (q (w 0x1f3426486ff8ec6 0xa4c15f820d0a7a 0x1234027889c8a7b 0x18ec2d8865a8f27) (w 0xd0c1e6463b878e 0x21bc22b87929077 0x153436947938e66 0x83429e84730052))) (q (q (w 0x123402787330526 0x1b0229ec86f08ae 0xaac31d485184be 0xdec40e86b303a6) (w 0x1a0438f83490686 0x1234027867d0d5e 0xa6a357c86f08ae 0x35c14248598362)) (q (w 0x19fa432c733050b 0x289405b804f0e66 0x250615282c68cff 0x8343d8879f0cfe) (w 0x115c246853d0c52 0x89c101467f90de 0x2276399889c92ef 0x1acc10582f70c75)))) (q (q (q (w 0x1c7c53c85170a6e 0x22a434081b90362 0x12340278279020a 0x11d423b83eb10de) (w 0xd243f2451788ae 0x103c2d8463b8052 0x18f4156865b03b2 0x82e10582f704fe)) (q (w 0x196e22785810775 0x115c24683a50d5d 0x22a40db85168d5f 0x29e0538ba28a2f) (w 0x14de13c81b10a6d 0x1bd23f2c2bb0f89 0x14ec26386810ba2 0x1ad415582a70bd6))) (q (q (w 0x21b45508b63081e 0x1ec405b867f0c6a 0x13c29e8733041a 0x14ee4378457091a) (w 0x1e4c29ec27d052d 0x1ccc142829b036e 0x21bc22b848d009e 0x19fe04d80628ba3)) (q (w 0x1c7c10585370529 0x41428b80d71686 0x288c2e8820b84f2 0x21bc246804f0a76) (w 0x1b5a28bc73308ae 0x1a7229dc0b70e66 0x1a6c36186b710d6 0x116425c81090d2e))))) (q (q (q (q (w 0x7c014802708e6 0x288c399853b006e 0x2dc22b848d009e 0xf9421a453b90de) (w 0x14140b986af0816 0x12f44aa86fd08e6 0x288c39986d30d02 0x2dc22b848d009e)) (q (w 0x222a2e8c53b10de 0x76425c8659081e 0x7fc23984590556 0x7c01480270dce) (w 0x1ccc106853b0ba2 0x288c22b848d10de 0xa1443e44598a2e 0x115c246804f0e66))) (q (q (w 0x1164105828590de 0x12340278a230e66 0x82e28b886f08ae 0x15cc2da85191559) (w 0x29e425986b288b3 0xfac39981b70372 0x13c23a84770536 0x12e64378457091a)) (q (w 0xdd41bd86ed0ded 0x14ee15d87d08a2f 0x8344f9853d0971 0x14f60ca88a68973) (w 0x1bc22e8c53b0fd1 0x214232cc4c50966 0xaec3f1426384c6 0x9045d181fe8d5f)))) (q (q (q (w 0x1ccc33b86c104c6 0xdec1d2863a8d6b 0x18ee35f87b2874b 0x1f8235bc6390c99) (w 0x1afe3ee87d71236 0x1eac49c891b0f5d 0x29c10046d78682 0x13c43284b8814f)) (q (w 0x1bf64378457091a 0x1a7413283e708d9 0x7c01386e70762 0x1d8c3d883cb006e) (w 0xdd41bd83a508e6 0x22721d2c73308ae 0x1234027846d816e 0x1cb234ec86f08ae))) (q (q (w 0x9943b187a5163a 0x1a7401486e708e6 0x40c064820b074a 0x123402784b9016e) (w 0xe9637e886f08ae 0x782053c733014d 0xdd41bd83cd0d76 0xe9437e863a83c3)) (q (w 0x1acc37b8282874b 0x11d423b81b907d6 0x115c13c858f1152 0x74c360428386f6) (w 0x11dc1f58a788973 0x76447d463b88ea 0x35c0db88a88d3b 0x2414141863a8d67))))))) (q (q (q (q (q (q (w 0xa0e359867d08ae 0x11ca31dc2430401 0x17ac32c86371076 0x115c13c858f1766) (w 0x196448346bb86ea 0x9e42c783750d76 0x1acc33b868108ae 0x1aee08281070506)) (q (w 0xc6c16482f10d81 0x5ec37b82650bd6 0x24040d88bad0d3a 0x1a9c13c858f0e66) (w 0x18e425c80a68d3b 0xf1420885eb010a 0x163c5c78b6d0dee 0x1a1c34086eb0cfa))) (q (q (w 0x193a042c7330cee 0x2c1423980a787da 0x1b02208c6770cb2 0x7c431c89090486) (w 0xe0437b80850bd6 0x9e42c781b10822 0x1ccc33e867708ae 0x1a740be829501aa)) (q (w 0x1a9c33e845704f2 0x2f1406a87330cee 0x9e435982830d76 0x21608381050e66) (w 0xd244838a450795 0xaa412686c082fb 0x1e620f8c27f054e 0xb242f5424d8b66)))) (q (q (q (w 0x147c3264283855a 0x7642ea81fd0c6e 0x1b5a153c48d171e 0xa9c1c086bf057e) (w 0x41c082848d06e6 0x1e1c28d873310de 0xdc26484730682 0xf1420842a788ae)) (q (w 0x27dc2ca8bb914f2 0x83401b84c908e6 0x41422b848d010a 0xe9443781070e66) (w 0x115c1ba817c8593 0xbc4176838882fb 0x19dc153831b0556 0x41c26489f702fa))) (q (q (w 0xdc43781050e66 0xab2153c457091a 0x74c121851f128e 0x98c52b82670d6a) (w 0x27dc4fc82a7147a 0xb240be84c908e6 0x1ccc01b86770cfa 0x2141068107020a)) (q (w 0xe944378457091a 0x98e49087cc82fb 0x11cc13186ff11e1 0x8340be802901a6) (w 0xe94437848d010a 0x11ca042c20b08ae 0x115c24684bb0346 0x102c1f2827481a7))))) (q (q (q (q (w 0x27dc28280d71686 0x34c25d847508e6 0x115c437848d009e 0x212069c0850e66) (w 0xa4236417d8976 0x5cc5d1420b809e 0xf141f288030a0e 0x82c0d1873314f2)) (q (w 0x1234014804f006e 0x115c43780b708e6 0x5f4069820d010a 0x102c2ca83cc806f) (w 0x2d0c25d834f0a0a 0x2824246804f0746 0x1ccc22b81b910de 0x2eaa069c037010a))) (q (q (w 0x11cc28283510b2a 0x13c25d834f13ee 0x115c43780b7091a 0x83401b80850e66) (w 0x12c028403781a6 0x13402381fe80a3 0x1f4a028c0510922 0x16d419440858072)) (q (w 0x5f61f6859e81a7 0x16d45e341a38c9e 0xeb2105c61d0a32 0x1512106c37d00d2) (w 0x464391426383b2 0xa9e1328b3e84eb 0x1e74164c2bb0f3d 0xe262b9852c86a3)))) (q (q (q (w 0x1eb43db820b0f5d 0xf2e31482c6874b 0x82a208c14d0639 0x14ca25ccb4f03a2) (w 0x14641c445078ae6 0x88601782208713 0xc022c7c02f1185 0xbc4a54301805e)) (q (w 0xb5e01782d68bab 0x3a32cc02f1249 0xbc00a400f805e 0x660178018802b) (w 0x2a42343c02f0ff9 0xbc181469d805e 0x1a9e0178a4c8607 0x243a35ac02f13fd))) (q (q (w 0x9fc141402f805e 0x1aee11481c08507 0x1e3213ac10f04e9 0x6a43c5879b0416) (w 0x1b5e10588428d7f 0x1bae0d7825b03f9 0x1c9237ec8610f55 0xbc436246ff801e)) (q (w 0x92412389bc8ec7 0x148c2ef86488f0f 0x1e4e2f186488a47 0x1f3600780190e35) (w 0x3c00c80150e41 0x1ff613c8b6a8fa7 0x200e00c80150dfd 0x88241dc047075d)))))) (q (q (q (q (q (w 0xb042984315862a 0xb0632585990bc6 0xa52428c0870085 0x16d432c48618bc6) (w 0x1bd636386f490cb 0x147c435c8610c95 0x41c1be84909117 0x5fc0c5875c8923)) (q (w 0x5fc0c387269187 0x243e04f80aa91e3 0x248607080ed0e45 0x2496188830d0441) (w 0x279a4a5c6370bd5 0x227a4bdc4f709fe 0x13fc5d34989813e 0x66c393499189ee))) (q (q (w 0x543e649cf832a 0x27fe25e87668f9b 0x16c2507c2250641 0x8a414a45b18496) (w 0x28e64fe831a9427 0x291606780d71735 0x155a1f3c3e70755 0x200444141a5834a)) (q (w 0x110c1ae83bc8aaf 0x434089880a9107 0x29362dc85529497 0x2742531c4d10fd9) (w 0x24fa4e8c2211252 0x114c288493f82ee 0x29e627787ec94cf 0xeaa53fc4f70fd9)))) (q (q (q (w 0x43438d4a9187d2 0x274e25d89d2955b 0x1c12580c1770a11 0x4343924b05821a) (w 0x134426c8018961f 0x2c5625589069627 0x23f258cca7d0f6d 0x136453148fd884e)) (q (w 0x16841ad853094c7 0x138c27687ec964f 0x2d0627f8a7e966f 0x28e25a1c2791695) (w 0x16a42aa4a3985ea 0x2d7e1be8ba89697 0x1c32556c1131559 0x10d25b5c113021a))) (q (q (w 0x10841de443582ee 0x131425988ac96db 0x2dc65f0859e96df 0x1fb25bfc91510cd) (w 0x144420b84e50892 0x2e2e18882b69703 0x5625c6c4450bb9 0x110c4f34b8f8276)) (q (w 0xe141c08ba88887 0x2ea62f88728973b 0x2e6a5a5c3731695 0x1d8a5cdc2ed05e2) (w 0x2934110476385da 0x249415b86050516 0x10cc1d74a4d8c4a 0x434089870a9757))))) (q (q (q (q (w 0x2ece15e87c8975b 0x14da5dcc0d50ecd 0x15f43184537836e 0x16c1cd4bbd8c32) (w 0x269e21989a680b7 0x2f062bc857f1099 0x1e7a5e3c2bd0f71 0x15525e4c2c50586)) (q (w 0xdcc1d64bcd8b6e 0x2f5e03b880a97a3 0x1eb25ecc56d10a9 0x15a45f74bdb8ada) (w 0x2f86465885297bb 0x5160b684e50289 0x19d25f2c38d1799 0x16dc4f54bef803a))) (q (q (w 0x9b44684c0f8b6a 0x2f5e03e8bd691a3 0x285a57ac5b715e9 0xbcc5e94a178ac6) (w 0x305615288da9823 0x2d2a038c17700e1 0x9ec5f34b4b83a2 0xc525f3c5e704fa)) (q (w 0x15bc423430f861e 0x305e4618510862b 0x2b6a60dc1150265 0x6142884adb8ae6) (w 0x307e15e87c4983b 0x2e2a610c27b1159 0x170420f41e583ca 0x17060468406883f)))) (q (q (q (w 0x7925c5c1b10529 0x1a410041e58c4a 0x3096039880a9847 0x2bda4efc03b13bd) (w 0x4545564af781e2 0x2c9e2c08b26955b 0x2c825f2c57b17c9 0x158c4854b218c16)) (q (w 0x29663128a589217 0x23e257ac57b15e9 0x159c5ea4335866a 0x2e8e3998ba291f3) (w 0x2742369c7330da5 0x15b40fe49d18baa 0xcc61988902984f 0x145a481c333179d))) (q (q (w 0xccc5ce4337866e 0x250e0ee89428a2f 0x24ea0f0c37d03c1 0x158455d493b9446) (w 0xcde2c683368ac3 0x29e20f0c33303c1 0x1dc1e0433389ca 0x2aee022880a94f3)) (q (w 0x2e763ce80d50e9d 0x1d7a5e7cbb90f6d 0x6437f4c2981aa 0x1a1e27684e30d0e) (w 0xdb237fc56710b9 0x1e321b6c3b307e6 0x268a1d9c78b0abe 0x6a40d6879b0b6a)))))))))) (q (q (w 0x2c3e0898b0e9347 0x1a0a615c46712e1 0x6f60de829b037e 0x2c2616c03d08fd) (w 0x882617c0a10832 0x9ec14b425184a2 0x2d2e5a588949863 0xa6a4b1c0e912c5)) (q (w 0x9941014a0f941e 0x5400c83389867 0x30d61b5836507c2 0xec41d7834516bd) (w 0x67e0d8819e96bf 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(23,981897982156251301),(27,66527433515093),(40,468422195505561607),(44,57179235549189),(45,963883583378350223),(46,53331481591825),(56,653661659850430338636724617220),(61,7859249834636969386117),(66,12080947341),(81,7748456756011550802067),(83,6174646341),(98,9187550532977523703905),(105,1153061709118496958),(113,99515802632276),(115,118209647976595),(117,959366236768223379),(127,959366236432547868),(148,1040492),(149,968391031162069127),(159,8080475631340185878675),(162,557130448407167381872800088206),(169,1121513419298078868),(175,990895282651824268),(177,55528894382100),(190,1639370194458026028),(198,140200686092433),(204,8301958157414907936913),(207,144294180267714720978841614323494137511940),(208,589329584920792349826102902918),(209,1639365246118830124),(210,609136625549358436973267959942),(222,32040260759357278010900486),(224,10773348927599370608644),(228,98967590576260),(229,125356406571173),(230,125355869642884),(231,125356406513796),(239,468430991934283783),(240,2150158273491089243907087965470759),(242,1040432131183337622),(245,616568497283720817802066059390),(246,126456052433063),(247,126455515504774),(248,8032106581893267862889342724923406),(259,9445881511201511907504),(261,140203236565158),(262,468422194901843975),(263,38085074311363111413989420),(266,105565801316508),(267,119989097627488584571437060),(269,10662790090035141468204),(271,136352328237109),(272,102266259734690),(280,1153052362061512877),(285,8744747577974843482260),(294,110621361538171436483928110),(296,860289795288826018),(298,113260906021007),(299,74357498236005667501949062),(305,495453140528185399),(307,32038895664264827462058000),(314,1008906931979452512),(321,441397847418920998),(322,436896998315442229),(328,936835043887792261),(332,1153045214430625985),(339,4362313745),(346,2576140873485902440565880637571116),(352,8560320682275354935349),(356,100617394061364),(360,9076897086833086128283),(361,4362338321),(362,9224227824150620029085),(363,869298643609600157),(369,100067236438150),(372,120960573808661),(384,106115691282594),(385,1148544911525945506),(391,140200551743650),(394,55531042054197),(404,9445881521099197178046),(405,47834259185683),(407,80273342496835),(408,262473514794756239832910438404),(409,136354543009912),(410,32039670540121858879045636),(411,30226798351064124178899015),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(423,6778691661),(424,98960341909556),(425,11953868503918762827780),(426,11953940561512800755716),(427,11953940565911115702276),(433,125909182521477),(438,954878033323925636),(439,1026932878649892996),(440,71637415128354257066598598),(449,495453140528324681),(451,12027664488512367419398),(452,1099008066954502340),(461,963883583378350214),(462,1035941177416278183),(463,1035945575865442438),(465,53332018872340),(466,6641575533349660557364),(467,9261364524271848161428),(473,1035953269560516713),(484,74357498236005667501957255),(485,105565331554425),(486,15053020595190753755202),(488,923326993851793540),(490,468430992672546863),(491,932334193106534532),(493,414377899861377029),(494,986377388634980484),(495,53330676531217),(496,119860593524899),(499,3837341644433029382212),(507,1153052362061488304),(520,418870503634346005),(521,4685968438515362029638),(522,1098999269787607236),(523,1153045214430617760),(527,9408884439714383716527),(536,212945636320753039272520499204),(538,831925025839625061987854589985),(545,68010121075104613750276160),(556,140203236565190),(560,14757800630218742456338),(566,243207025671061508),(575,120960574849172),(579,34088551882774),(584,391858252457369607),(586,1941596),(587,139648782286864),(590,2150158270771006118239627001348102),(598,53332421550112),(600,53332421115933),(604,9408879935005714210835),(611,57177154953221),(614,2150173130585465956269840052797468),(622,549493036447842323),(643,9003051565393433362596),(651,262474421489161483201370275844),(654,4021845122763840700453),(656,468429893161033801),(657,59380608049188),(660,604185166959516967586600624276),(664,1062977070777794724),(667,2576128482901506738140630264987654),(669,139650929770550),(670,1153045214430568605),(676,9445795942258902958247),(678,8523522077),(682,1071984270166769830),(683,4665449439261318984403349282676788),(684,1026937826452086931),(688,495452590638293065),(707,53332018634781),(711,9445746390018014355616),(712,8523472967),(713,69824827506767),(714,745557),(715,35738289102901),(719,1639370194458083372),(723,130307430383788),(727,1648386740300070958),(728,1648378493358686271),(729,1648386740299874350),(735,9408884439714182586569),(736,71334740861516989099909265),(738,1144045712428351662),(742,87970996723721),(744,139646432968758),(746,851279847053607069),(764,9408879921819226218658),(789,9003074083391570214949),(790,1098996520874180756),(791,117107921231941),(797,468408999017234440),(801,139654822838458),(802,59380608049220),(812,9445804950009255952588),(813,1031448023216472260),(814,47834460299284),(821,50583374045252),(824,1751936540138848260),(825,436895898602283028),(826,1769950938648330244),(827,1787965337157812228),(828,414377898519330836),(829,1751958533056086060),(830,1823994134176776196),(831,7305658333200229924999),(832,1842008532686258180),(833,262463237560086321246666539012),(835,1148541613729284148),(836,3350797),(839,3252501),(841,3318037),(842,3350805),(844,3252503),(846,106115355779234),(847,3350807),(848,3350811),(851,65894390187793823386845316),(852,3318049),(853,3350817),(855,12281798720),(856,3350821),(857,46732935602181),(858,9408654726442077364369),(859,7248511035),(860,1148518522240155798),(861,10773389486384832880644),(862,1769972931565568044),(863,89618654216292),(864,1783483730447679532),(865,14499618272979467206722),(866,1819512527466643500),(867,1842030525603495980),(868,262472305868950137102397882384),(869,14794766178158820032578),(870,3187007),(873,1918587497101152796676),(875,9408870925062982385760),(876,8302030241949530955840),(878,3219781),(879,3252549),(880,3318085),(883,57177826041861),(884,33551454981417354465230854),(885,97317852872742),(886,14942340130748496445506),(887,14647120165776485146642),(888,14610298737421724516418),(889,218259904036963),(890,32040297805993102333558828),(891,222108194734179),(892,14026547232),(893,3318097),(894,123151745204276),(895,1144040757646008425),(896,80273342496875),(897,47834259382345),(898,1026900988382969956),(899,900800198816596040),(900,954843394345042004),(901,864771401797632064),(902,1143994578694602878),(904,963850593599782998),(908,1652857348336697348),(909,819735405523927094),(912,1035908187637710950),(913,1008886589873487968),(914,810728206269186100),(916,140204444541154),(917,657604719426961424),(921,67),(922,864791743903596608),(929,14462814842529937571886),(932,127008023060627),(933,1031441425810882708),(937,77682486997835764396212388),(938,57181383196725),(945,14905446628856175190060),(948,468429893161000965),(950,617050328923709508),(951,127008694149255),(952,1121517267924459668),(953,125357748330601),(954,120960709206197),(956,1031445275377049801),(957,544992186539229222),(959,544996034964398118),(961,1031445275242807497),(963,8523210791),(967,8117526758669507674244),(969,884787),(970,126459139006569),(972,60480052568119),(977,32038969428721474761555974),(985,105557411676212),(989,1491011),(990,1031441426616492168),(998,981897982156128310),(1001,1035947774888738918),(1002,1031448024021803144),(1010,123158255108150),(1013,47832447107094),(1014,1117012568181407864),(1016,887309742778802308),(1018,1116993323036344440),(1020,9445804950009323200717),(1022,391858251249393671),(1023,981901280825409620),(1024,8486403092793753395252),(1025,981897982156111924),(1026,14647106647829568995332),(1027,9371972920119111884869),(1029,1116972980930379896),(1031,57181383041069),(1038,88255422205023813929861124),(1046,1148544912062988454),(1053,3837283095438648598535),(1059,468429892288585781),(1064,59243416400319521383055493),(1068,3557138452),(1072,8254824484),(1074,77380661339775981498007756),(1076,56630687973449),(1077,6174449700),(1078,1040446),(1079,5839167510),(1080,59379802611780),(1081,8523505726),(1082,108313439240333),(1083,56630687899670),(1084,123708749807668),(1085,5838888982),(1086,53332153114644),(1087,6936791011218812985484),(1088,10134519894),(1089,8301958181607116439685),(1090,120960574963893),(1091,5839167558),(1092,9408695258289840373902),(1093,490947890895167541),(1094,1153058410315186389),(1095,123705125666952),(1096,98964502921268),(1097,1040449725517078678),(1098,69826371051542),(1099,7933005284632488460420),(1100,9003024534998502449353),(1101,69827176177719),(1102,243207025469734916),(1103,855770251199168654),(1104,81919253839900),(1105,6510305360),(1106,990909029768831124),(1107,1153045214430568608),(1108,30240126828564),(1109,1143996227424780340),(1110,262470492037476332793191841836),(1111,8265136754348713410696),(1112,8412616116501197168692),(1113,86321730322568),(1114,1044947826982305928),(1115,1842001935952134150),(1116,810736450055700532),(1117,1013396237888684168),(1118,8523571262),(1119,46733808001044),(1120,47834460495901),(1121,10805313564),(1122,1143997327339405366),(1123,8188076061),(1124,118210922790984),(1125,6778429460),(1126,3691421716),(1127,959379434061930644),(1128,936844940499099784),(1129,905311496099233937),(1130,1040476),(1131,46734747541533),(1132,136903425425460),(1133,16710549556),(1134,136903425425462),(1135,571992890495352870),(1136,1144037465017401499),(1137,628941247698974383220416757902),(1138,8560320698775009566884),(1139,1044947826982289544),(1140,1044952225297277064),(1141,753715),(1142,5570469908),(1143,274854729019115366590001463342),(1144,10804756496),(1145,140204444647656),(1146,69825901109303),(1147,53331213426705),(1148,544992183452041224),(1149,144296838723723621971026709771024144056324),(1150,941361730507317316),(1151,468412296947892229),(1152,3691421732),(1153,262474119257666047147497807878),(1154,55529028624404),(1155,454914145604223049),(1156,34088551882790),(1157,56631627382837),(1158,125908377215123),(1159,6494042131851214160008),(1160,75566866777478066511241399),(1161,8188076117),(1162,8523620437),(1163,468429890140897318),(1164,571992890495377446),(1165,1040455222471213252),(1166,9445804950007913111644),(1167,77380034150470326601253037),(1168,1008892638194090080),(1169,1121523316177813670),(1170,105015642783906),(1171,100067437764742),(1172,1148555905367113890),(1173,9445804950007846592688),(1174,454903698095915016),(1175,8523710556),(1176,9187541525778134745284),(1177,66497856833787026402869393),(1178,3837377677628094857224),(1179,83017289097254),(1180,8412616116498780954676),(1181,4686022489957093351468),(1182,67076383940677),(1183,436899746289295377),(1184,136352328220727),(1185,468430989786751023),(1186,59379802611732),(1187,7248511027),(1188,118209714831414),(1189,53882177339442),(1190,3959857188),(1191,753747),(1192,6174711876),(1193,8523333683),(1194,53332018462749),(1195,76774611343354311962173478),(1196,30240126844950),(1197,1098995421160382485),(1198,391851654179504150),(1199,8560320698775009263749),(1200,1035946126090813607),(1201,8117526762517664342163),(1202,6174449684),(1203,9003078578194030895300),(1204,5839044659),(1205,8523620381),(1206,7674624745369370738828),(1207,1031445275242299525),(1208,7748434238013413949587),(1209,117110270566547),(1210,959367336481177747),(1211,490949537008222216),(1212,8117553784115428565140),(1213,140201424322624),(1214,66497856833789775383339156),(1215,83016819294246),(1216,46732801359901),(1217,314470321470415540720478142508),(1218,468430991934431270),(1219,1044958822098567304),(1220,7010550964266418225297),(1221,9445746390018416705693),(1222,9076870067985174544455),(1223,69827176489039),(1224,140202766598240),(1225,9076843046387409870919),(1226,8117414171977224265876),(1227,126457259958377),(1228,9076843046387410083975),(1229,117112082825397),(1230,9445881518900173889726),(1231,118211795779765),(1232,1067447680156934276),(1233,127558852305022),(1234,1040457422433992870),(1235,468427692459982865),(1236,4058752127208035786790),(1237,495453140528439334),(1238,66497856797758229383905413),(1239,6778445877),(1240,463926292795432998),(1241,3837377671030823256069),(1242,1040455222471213192),(1243,9076897086833086054523),(1244,9076870068535266418886),(1245,9002970490149545255045),(1246,8523726910),(1247,824257697989820468),(1248,15302172813),(1249,4949452701289053749911101880475718),(1250,486445941139406884),(1251,262474420603587145679784525828),(1252,91820294733872),(1253,7674638256168252833801),(1254,64079746868077093224218708),(1255,123705862881296),(1256,9408654724793481052317),(1257,4685909891720541708343),(1258,968371786755506323),(1259,544751652366511396798814388364),(1260,34088820334630),(1261,14831853600),(1262,9408956488510785290360),(1263,108313439338637),(1264,468430992672604215),(1265,56631627399223),(1266,9003002017000365400221),(1267,981897982156210240),(1268,47832447205383),(1269,1144034165945630846),(1270,7674638256168923963532),(1271,1148524020469465248),(1272,7932996253789706584092),(1273,107),(1274,4624934147632914851794182187778205),(1275,876636),(1276,753723),(1277,1117010915222388856),(1278,69827176046639),(1279,9371648620262064889941),(1280,118211594469559),(1281,90716688924680),(1282,69822948237350),(1283,25390246441303524251942918),(1284,58830852235300),(1285,468430990793490487),(1286,247725470584791078),(1287,292763115857379348),(1288,454892702778163205),(1289,59926940893229),(1290,468430992672219143),(1291,59380540940324),(1292,3837377684772437008389),(1293,9445881511203122577584),(1294,486445941273698372),(1295,9076766462650871070886),(1296,968378385771675814),(1297,1040491),(1298,8523358267),(1299,468414496642482193),(1300,1148544913740849353),(1301,69827176308815),(1302,572024229395554336),(1303,8188108845),(1304,69823350923296),(1305,990910129817165981),(1306,3837359659931050491912),(1307,108312969494662),(1308,69827176177711),(1309,1026940575633997924),(1310,6174416941),(1311,1040449725718405270),(1312,8560320690527531335812),(1313,74357461157846294518218887),(1314,2150145887743171664255145149112326),(1315,73752740119739232385466516),(1316,932341890627543180),(1317,136349576364152),(1318,70126220757663846895992982),(1319,269902968788186869195566759980),(1320,33551602663459632861003820),(1321,753755),(1322,9408947490108965724326),(1323,1819512527936503857),(1324,1044962122311065775),(1325,981902380337037398),(1326,35738087776288),(1327,968389382095954055),(1328,2576128490155799620174094574927916),(1329,9150598491985956544632),(1330,468430992873914404),(1331,1153045214430232721),(1332,67076383973453),(1333,56631627472951),(1334,9445881510651621875888),(1335,454914145738465353),(1336,12818833491),(1337,1040449725382860936),(1338,1117012568382709880),(1339,73752887671172173986431108),(1340,1044949476249747591),(1341,941309501624598536),(1342,8523358263),(1343,1148554258247417976),(1344,463926292795433015),(1345,6509821981),(1346,572024777003687974),(1347,53331616145440),(1348,118211728097364),(1349,1031445275242733716),(1350,6510256160),(1351,118211191767104),(1352,4021858624766025973828),(1353,4058752127208774099017),(1354,1044949476249747589),(1355,70126110207823587592184006),(1356,9002970490152766840979),(1357,468430989786742820),(1358,923348437818286213),(1359,6107619398),(1360,1040494),(1361,52292129844532700460974216),(1362,66498484090639526938181777),(1363,936844940499099788),(1364,12027664488512367419431),(1365,32946918275626545650696196),(1366,10134519862),(1367,463901001544548359),(1368,468430992672694351),(1369,1765480330611507246),(1370,7674638256168252850309),(1371,3837386691974577709063),(1372,9408947490108965724358),(1373,1116972980796063751),(1374,515044718053547161499015979150),(1375,53332018733085),(1376,4219246330294658346999938901147780),(1377,1035941177416278153),(1378,1044961020786016365),(1379,1044961021390258340),(1380,9445777926760882086064),(1381,8560320698775009042565),(1382,7010550965915685666961),(1383,7785431311700773118084),(1384,126457260597382),(1385,74357424376962982666748038),(1386,1040442028130336904),(1387,62870636653085369849487496),(1388,9003056068993060610221),(1389,1099008066954502308),(1390,56630687998025),(1391,1108003720128938134),(1392,752157769398411337),(1393,9003042553245503996105),(1394,6510305312),(1395,50581897322528),(1396,1144032512986611838),(1397,1031445275242733749),(1398,75566940623003906559590578),(1399,56628540227606),(1400,990909029500035205),(1401,1098999269652856979),(1402,1108012517094449353),(1403,86321663098964),(1404,720658413684662405),(1405,720662262109577349),(1406,549493036112338997),(1407,86321596080263),(1408,53332488495121),(1409,589329584920792348176835461254),(1410,1026903737162039396),(1411,117111142908012),(1412,1810559),(1413,46732935602205),(1414,1040449725517054102),(1415,98966181019700),(1416,1031441426146427028),(1417,1013431426018943123),(1418,995351048691007561),(1419,1031441426750709908),(1420,1144013265761132596),(1421,1108003719927685270),(1422,110510986133649),(1423,140204444647625),(1424,140754200355045),(1425,69823350890528),(1426,1098995421161300116),(1427,125907840344228),(1428,2576128490155799620174094440783916),(1429,140754200461543),(1430,1013427027905642644),(1431,468430991934431287),(1432,1121530463204942039),(1433,1108003719927357575),(1434,1153045214430601376),(1435,1148554259522486392),(1436,1031441425809973298),(1437,9999654962),(1438,8560257636834548449415),(1439,35737349365777),(1440,140204377211000),(1441,571992890495377430),(1442,87970997764105),(1443,6510256196),(1444,8781695141207319584934),(1445,70126220505415532142714902),(1446,554003234286264358),(1447,47832447107091),(1448,1121517267924459677),(1449,62871706577752443885592712),(1450,7563957791726800871560),(1451,8560329696078257004680),(1452,53330676531229),(1453,3911146640624740483088),(1454,905311496099233927),(1455,1182081069770091215976833608105109136569597956),(1456,53332018872388),(1457,67075914219597),(1458,17614238560735380151456110419145769004),(1459,9076622340864584368191),(1460,50581092057133),(1461,139648111247486),(1462,7674777890300112265352),(1463,262471398990104467996261335084),(1464,32947139744644019507281964),(1465,6510092317),(1466,468418346611163153),(1467,1040457422434017446),(1468,1148544913942175945),(1469,1031442526463664276),(1470,4021858626415561875526),(1471,1144050652847808597),(1472,9445849982156701696120),(1473,436899746758762513),(1474,53331213131793),(1475,123155436830816),(1476,981897982155816976),(1477,3557179437),(1478,9445795942808457650352),(1479,8117553768722064375948),(1480,4464566973385440542788),(1481,1022438075987951764),(1482,6510190624),(1483,1116979029250982008),(1484,1031448573777617060),(1485,2150098845719631841347876782391300),(1486,6715425576530815139861),(1487,628944875140655635248625090734),(1488,1071984268623061157),(1489,2656412220204165152772),(1490,136905774579814),(1491,1008926177124515936),(1492,140204444655847),(1493,3837359656632313847816),(1494,105563250786368),(1495,3837359664329499680836),(1496,572013781216305199),(1497,136904633532470),(1498,50583239565341),(1499,5704687645),(1500,9371648620261259255829),(1501,120960574890117),(1502,1153058410180960457),(1503,9076870067985174806567),(1504,136904834859108),(1505,56630956449865),(1506,6778429490),(1507,136902083084342),(1508,16710631476),(1509,468429890140897288),(1510,1044962121036120230),(1511,9371756723147742289941),(1512,896273505350877192),(1513,56629010030645),(1514,468430989786742792),(1515,1117003218305491064),(1516,1144039658134380649),(1517,1026919679208005684),(1518,463926292661215285),(1519,60150036978055297937506438),(1520,1117018059966947348),(1521,572013783363952702),(1522,127007486189734),(1523,2150192940647671120549324127567876),(1524,262474420603564631530274086916),(1525,8707908163813708046500),(1526,3557179397),(1527,1769987775509184518),(1528,7248502869),(1529,4685941425713019625527),(1530,9408911464061128679632),(1531,3173137230899041058820),(1532,262463238002862224959869075460),(1533,6644490310),(1534,4990042279903893563866238705385620),(1535,468430991934406694),(1536,468429890946179080),(1537,468429893161099269),(1538,544992186539368455),(1539,2150098843603716468584701136879620),(1540,884795),(1541,14905541226988472623148),(1542,67076048461901),(1543,1076487319165960318),(1544,572013781887410229),(1545,3911007010341976702982),(1546,16711606324),(1547,9445746396615687274524),(1548,8523251546600273920150),(1549,100616052572296),(1550,1153045214430625949),(1551,136904230830134),(1552,2150158270771006118239079124811820),(1553,468414496642482183),(1554,9150242665829321703544),(1555,544991083470569508),(1556,8412417914134711410709),(1557,7859114702455671259283),(1558,990909029164556421),(1559,932341890627543176),(1560,3959857172),(1561,468410097790492680),(1562,1031444175731146949)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc8418e82ef14ad 0x1eec13c819e986f 0xd4056419f854a 0x123a01dc36f0076) (w 0x1a3406d4c3988ba 0xa5261dc7330ce2 0xcaa61ecc3b004e 0x117c247432b88be)) (q (w 0x242261fcc3b08da 0x512620c2f903a6 0xd460d41458136 0x39407a87229837) (w 0x311604d80ac9887 0x6e43aa82e90535 0x311e15d87dc85d3 0x1202624c0d10cf9))) (q (q (w 0x9f45034c4b88ca 0x27c4444a078536 0x313613c8aee9113 0x2cba627cbc510a5) (w 0x23840b64c518ad2 0x80a470c09f185e 0x1eda629c1b90ade 0x10cc5ba4c55857e)) (q (w 0xf84232860896eb 0x18c262bc1ab035a 0x15bc3b446318b06 0x79c1cb855a8ed3) (w 0x17ec24245c38b86 0x316e1f0833c98b3 0x19f262ec2f70d89 0xaec3eb4c5f80a2)))) (q (q (q (w 0x1432631c7bf18c3 0x30ca260c42d0982 0x119c5674c3380de 0x31965dd84810266) (w 0xce255ec0a11579 0x319423f8113021a 0x2ab415b4c659776 0x31a6136822098cf)) (q (w 0xbcc3e28275056d 0x2d3c61d427585d6 0x131c13c89e903b2 0x30ea635c1d9119a) (w 0x1fc1de4c6d8656 0x31c603f83c298df 0xa6a639c2f1033d 0x281c3aa4c75829a))) (q (q (w 0x218a503c1b9178a 0xd045c84c779446 0x31e613083209723 0x21cc2d8c5b10ca5) (w 0x13c48148738bc2 0x1b6a481c48d091e 0x7a40314c7b8ce2 0x9b613688e080c7)) (q (w 0x85a61ecc3d1199 0x9245594217820a 0x8c1ab46c38d86 0x2d5a559c3af0756) (w 0x9e461e4c7d8876 0x840118526987b 0x21742b288208a4f 0x1ebc2b287a498ff))))) (q (q (q (q (w 0x320e1da84829903 0x21dc642c45f1139 0x3d45204c8790d2 0x322e09282b69913) (w 0x3a646c055056d 0x2a4a647c439088a 0x1841cd4c918bbe 0x31f2649c5510aa6)) (q (w 0x7a46454c7d80fe 0x325605b8c3a9917 0x1f5a4c6c98d0759 0x5dc3934c97858a) (w 0xbdc32b4c9982ea 0x4744494c9b8c7a 0x154448f8220993b 0x17fc31f864114b2))) (q (q (w 0x19942da83030652 0x1de44154305860a 0x19064fb84ab0976 0x282642781b91411) (w 0x29665d4857911e5 0xb4a5d4c5670a7d 0x159c2a04c9f82ee 0x26e22c6c58d0b16)) (q (w 0x2a5419c49b98b6e 0x23b647684749943 0xf3c22285c51741 0x840fe45c58422) (w 0x2e860e98c068043 0xa52603c6391212 0x11f2651c279033e 0x20a644c47f1912)))) (q (q (q (w 0x2fec558408387e2 0x7760ee89aa97f7 0xb562fb85fd05a9 0x1f022fbc34b08ed) (w 0x6b430449ab8576 0x18415b4ca58356 0x32a6301855a994f 0xa62655c4491005)) (q (w 0x9c405942998892 0x15d42a84cad88a2 0x1e92657c6190a32 0x1caa658c72d00fe) (w 0x32ce03f807d021a 0x32d622c80610415 0x30d465bc4d508f9 0x17d43038b249973))) (q (q (w 0x2a0e0b98a829977 0xf3261fcc6d187d 0x48c0634c6d895e 0x1c32091c46b051a) (w 0x32f62d485b50caa 0x32fe10e821305c9 0x2354660c4fd0e19 0x1caa662c4ab1987)) (q (w 0x2d1c3844cc785a6 0x1c4466287751993 0xdc3ed4cc58682 0x33362d48aa09997) (w 0xfcc5cf4ccf818a 0x18ac14d4b9f879e 0x2a2c57180c90c06 0x192c32484ab0b32)))))) (q (q (q (q (q (w 0x3282315c35f0c22 0x188c3a483bb1666 0x19a45954ae3871e 0x1b9414186bc9657) (w 0x7f2141c387066a 0xcd60da8a17044e 0x1c5c158827f0d79 0xdc14185b3142a)) (q (w 0x5c1798cbc8507 0x1e3431a8013001a 0x285e15e871a870f 0x2cce009800d002e) (w 0x6a43c683870aa5 0x30443cd861b035a 0x1c2c16187251666 0x1e6c009800d002e))) (q (q (w 0x15e43c6438789fa 0xb0c3b54ca19822 0x5c38583871942 0x13f43cd8013001a) (w 0x26bc39243879666 0x1c6c00b800d0026 0x3400982c3057a 0xe6a599c797002e)) (q (w 0x154c2db85c7177a 0x6a400986191246 0x182c0d3857f0a5e 0x30443cd452f835a) (w 0x5c15e88f30e36 0x182c2bf8013001a 0x2ccc3c5852f0e42 0xb0c39283870e16)))) (q (q (q (w 0x5c00680130f2e 0x1c6c17989a2870f 0x6ac00b82eb143e 0x6a43118013001a) (w 0x16a44de89a28a5f 0x6a40d686230aa6 0x30d41b7452f8a5e 0x14be297878c8b8f)) (q (w 0x6b40d480130349 0x1e6c53e871a834b 0x694491c61d0c4a 0x343c6870b0a5e) (w 0xf9a0d2c0170026 0x45435c43e787d6 0x6ac00b82ed0e36 0x14be0d48013001a))) (q (q (w 0x1c3430e841d0ab5 0x4c3c681ad0352 0x3062599c00d002e 0xbac179871b155a) (w 0x6ac599886d1833 0x5c385878d0352 0x156a599c013001a 0x6a4599839b1246)) (q (w 0x343c6870b035a 0x1332491c0170026 0x21b46604b3387de 0x32860098017001a) (w 0x287c38d82f31981 0x6ac6508cbd85d6 0x3400b870b0352 0x6ac65e4ca18026))))) (q (q (q (q (w 0x188c6504cbd8352 0x1c6a491c9230f1a 0x26f417582f318ce 0x16a42a385b50f36) (w 0x6a40d581a51246 0x4c00680170e16 0x2a844d141a58f1a 0x5c60c45478af6)) (q (w 0x6a4009800d0356 0x6942a3878c9247 0x3465e87108a8f 0x1c4260cc013002e) (w 0x5c0068c6789fa 0x16a42a34ca18026 0x1e34491886c8a8f 0x18742bd85529247))) (q (q (w 0x6942a389230e1a 0x1c2c0d681a90f1a 0x696009800d002e 0x178c31581b90e09) (w 0x3dc39282970536 0x4c00680170192 0x145c25787888a8f 0x315c2a18b4f09da)) (q (w 0x1c6c2fd860103b2 0x1dac30a82b9110a 0x145429281bb0372 0x11fc382834106b2) (w 0x192c1f784ab1516 0x4c00680170c92 0x23e2315c55d0f22 0x1cac099826500ca)))) (q (q (q (w 0xac40818b1d02fe 0xae4172871b03b2 0x6ac10986150546 0x694385821d034e) (w 0x248e00680170026 0x1c945888bc50e09 0x151c31585e31246 0x69c2ae80370e12)) (q (w 0x4c0068017034a 0x248c5e287248c57 0x12ac32585e31247 0x69c472870508fe) (w 0x3400b8013035a 0x239449187049517 0x3400b81ad034e 0x31b43c449238026))) (q (q (w 0x29ac14084ed0d02 0x1c6c62b8c050376 0x221415c85fb0c02 0x12ac0dc876b0c2a) (w 0x166c49185e30c96 0xd041ac8a1d0a4a 0x1c141d985151516 0x1ddc0d681a711ca)) (q (w 0x5c0d285390f22 0x248e3158013001a 0x1e04545c567006d 0x248e0d2892318af) (w 0x239439288cb0e09 0x324545870901c6 0x6b40d3862b1246 0x4c0068017034a))))))) (q (q (q (q (q (q (w 0x248e15c876a8c57 0xd0447a890b0e36 0x12ac588847f0e0a 0xdc38488d50a8e) (w 0x5c00981a70aba 0x281c4914547801a 0x1c1447a8c050e36 0xecc32488d507de)) (q (w 0x4c23786350a72 0x69c472800d002e 0x315c2a383a1035a 0x694385862b0f36) (w 0x151e00680170026 0x18ae0d681a717d5 0x16742d685ab14c1 0x166431587050ac2))) (q (q (w 0x23543248a9f07de 0xdec3c887770c6a 0x4c2b280370e12 0xeba491c00d002e) (w 0x96c2eb842703ee 0xbfc155887683ef 0xc6c29786bd0d9e 0x1e442cc859d03ee)) (q (w 0x16a4491870d06f6 0x15942b089b10492 0x7de00680170026 0xbfe32485e10919) (w 0x150a0fbc37b03ee 0xf9c5588a930d86 0x193c1d585df0c6e 0x14cc2cc83410c92)))) (q (q (q (w 0x7dc3c586110c56 0x1ddc0d681a71246 0xdc384837b0f22 0x3400b80130aca) (w 0xbfe1bd82fe83ef 0x1240ec806d190d 0x166429a8341075a 0x18440d681a705fe)) (q (w 0xdec01b87090f16 0x151c38381a50aca 0x5c009800d070e 0x1c1c2b2837b17fe) (w 0x5c1c381a50a8e 0x161217fc013001a 0x1c1c0fb82ff0a36 0x3400b870b0a8e))) (q (q (w 0x69429c86290026 0x47456941f7870e 0x2c1a17fc4630c4e 0x1b2a297c3410a3e) (w 0x2e42308007156e 0x1e443bb851d0936 0x19142cd8cc30a2a 0x9e448081bf0a5e)) (q (w 0x34388855f0e12 0x2fa205cc013002e 0x2f14407877b0052 0x126418d83731216) (w 0x189c50f811d05d6 0x6a40d580b90e36 0x1c2423187910eee 0x5c00687110abe))))) (q (q (q (q (w 0x69446580c90026 0x4c00b800d0e16 0x1594472877c8173 0x11860d681a70aba) (w 0x1c34319861f1949 0x120425588d50c96 0x1c2423188cd0192 0x1c6c0098017001a)) (q (w 0x5c006870905fe 0x1e2c3088b990026 0x14e40d681a70172 0x5c3888709034a) (w 0xb9205cc013001a 0xa8c662878909ae 0x38c30a87751336 0x1c2423180b90ed6))) (q (q (w 0x8740d381ab0426 0x4c00680170e22 0xac450a86d28173 0x11d42f185df0052) (w 0x12ec4a7864b168e 0x34274871081c7 0x1e6a172c013002e 0x38c3c482e514fa)) (q (w 0x159c0ec8cbf028e 0x6940d381ab0546 0xe1c0fb80b90e16 0x4c006871b0ed6) (w 0x328438640e3802e 0x5c00684c911aa 0x5c05c801b0026 0x1dac0778013001a)))) (q (q (q (w 0x126460c89368173 0x1c140ec877b06e6 0x38c2f685f30c26 0x1c2c388871b0172) (w 0x7dc009800d002e 0xae41c381a50ed6 0x21b43cd40b98ed6 0x287c175811d0d72)) (q (w 0x1c440d581a90c4e 0x38e00b8013001a 0x38c0d2c2930795 0x33c06b843081c7) (w 0x7dc07141ab84f2 0x11d205cc0b9070e 0xf82071c0cf08b6 0x14120fbc4fb09ea))) (q (q (w 0x5c39582e58866 0x5e217fc013001a 0x13f4284879b0436 0x29405c83170f22) (w 0x1c1c25d8b6905fe 0x1c4446680d504f2 0x86e0098017001a 0x86c4d78b270f15)) (q (w 0x5c38881a703ee 0x1e5a10dc00d0026 0x86c3c442ff858a 0x4c00b871109d6) (w 0xeca10dcbd3001a 0x2e621c3c53908c2 0x14d21d9c1ad034e 0x13ec0fb8c3512ce)))))) (q (q (q (q (q (w 0x6b40d3861109ea 0x26bc38241ad88c6 0x5c00681ad03ef 0x1c4410d87090026) (w 0x6b6009800d002e 0x1b142ef83d5180d 0x130c5b489f90c96 0x34433e82790f22)) (q (w 0x86e3bb88cd0196 0x1b1433382f70f35 0xbac12d8943065a 0x1945e98b8b11f2) (w 0x19f410d87890266 0xb9c46680cb01a2 0x3400b82130036 0x1e443bb821d0026))) (q (q (w 0x2cec05c81890526 0x31aa109c279070e 0xe1c0ef8213028e 0xb1405c421388de) (w 0x84e109821b8f2e 0x6b410981031899 0x1e0454582fe8427 0x6b605c81ad0426)) (q (w 0x6b4109c2bb0e35 0x2e4009800d002e 0x8764a78474835b 0x2e40d682bf0ed5) (w 0x1504554853e835b 0xbfe26b847e85cf 0xcb626a84cf07c1 0x8ec29a823312f9)))) (q (q (q (w 0xe1e3b1831e8477 0xf2e08781190e21 0xf5603c80730e21 0x10c64c080d5117d) (w 0x2a5a03ac0751889 0x2f12230c57d071a 0x31cc603449b91d6 0x112c4f5451d8362)) (q (w 0xdec5d1444b887e 0x271c2a18201070a 0x217440688630dfe 0x14be16187b6870b) (w 0x120a1cac3951371 0x14bc43345298a52 0x14fe30686308a5f 0x2b22a3c0411859))) (q (q (w 0x1d1a2bec0a10882 0x106c055461f915e 0x6bc48040ab8166 0x106e43382bd0fa2) (w 0x14ba0a9c46302a5 0x256c14d441b8836 0x32dc4f5452f90d6 0x118c27384e1186a)) (q (w 0x297c3e846318c22 0x22ac48688a90e1a 0xf40648463035e 0x1fa2322c83116f6) (w 0xa6c45546678576 0x20c2361c1af0192 0x10cc24b46d38c62 0x12ac099816f0a1a))))) (q (q (q (q (w 0x120c0208ae90902 0x1b0c410861108c6 0x1b4c42588310c8a 0x108c24f802e892f) (w 0xec412d84270bae 0x2c9424081af0406 0x120c29583410a52 0x1b0c410861108c6)) (q (w 0x125c03288310c8a 0x127c20e8c34805f 0x31fc31184978932 0x12040208ae9005e) (w 0x1844231841b0906 0xbe36186451062 0x125e3118463092d 0x191626d84d3001d))) (q (q (w 0xd044498a6510b9 0x1854455899f14ee 0x118c0d781cf0526 0xbc08b8bd910aa) (w 0x2582369c8310836 0xb1c3378a1f0a92 0x27ac1fa81650312 0x17d424c849f083a)) (q (w 0x4cc2a384830bda 0xf4020803308c6 0x72c108822b046e 0x140c3698041133e) (w 0x106c01781170c52 0x139c4f5402f9062 0xbc275884a8083 0x72e1f985d8805f)))) (q (q (q (w 0x2cd22a4c6151531 0x89c19046d389aa 0x1dd623385488dff 0x1c3238cc7190b65) (w 0xd8c3ea877780ee 0x1fc059477d921a 0x96c13287470336 0x113c3be89c10642)) (q (w 0x1e045b9884a8f03 0x10dc205848c8f03 0x27044e5443787d2 0x167c1ba851b075e) (w 0x1e463638715115a 0x71c0e280651581 0x14841f688550762 0x1bec21b879107c6))) (q (q (w 0x177c31b87b714ae 0x21ac4a789f90c9e 0x6bc40688630c96 0x98412e825b0ae2) (w 0x277a21bc2650e8e 0x24043db4521846a 0x7fc1d6878f03c2 0x1484059806500e6)) (q (w 0x12dc2a3847f0682 0x114c21b84ab0996 0x1b0c5b9884b0336 0x96c132825d0e8e) (w 0x1e0441085710642 0x6bc431879b028e 0x106c418802f107e 0x120430881ce8a43)))))))) (q (q (q (q (q (q (q (w 0x29244f546c38f1e 0x5623c0c4db09a6 0x6440788781026e 0x96c01980730e1a) (w 0x1fc41085710406 0x17723c0c065035e 0x135c295866f0152 0x184436185490a52)) (q (w 0x96c3c089c1010a 0x1c342b884670406 0x1e6c03f80731042 0x3c418b8629035e) (w 0x1dda054c03300ca 0x15c45ec8821121a 0x14a603282650406 0x6bc01980a90e8e))) (q (q (w 0x14ae5b581328153 0x243c3a3454981e2 0xc8464f822104b6 0x5640b082cf0466) (w 0x126c42a42cf8f36 0xe44ed82ce8bbb 0x212c26b8546859f 0x2a40bf8549059e)) (q (w 0x20c4290876701e2 0x5dc30f40a98836 0x136c269884b13d6 0xcc01c854709ae) (w 0x3c40b7852a859f 0xfc40164521859e 0x1bb433e80dd07da 0x18dc02884090d26)))) (q (q (q (w 0x192c4a789eb14ae 0x134c4fc886b0c9e 0x203443184ab09b6 0xbc41f8203028e) (w 0x119c36181af1062 0x20843868571016a 0x14a43a3807f00e6 0x3c4167852100ca)) (q (w 0x106c41881af0f36 0x112c21b402d8152 0x80c36184ab099e 0x1c342b8846701ca) (w 0xcc03f80731042 0x212c0d7879b00ca 0x8ac01c809681bb 0x112c05080b1015a))) (q (q (w 0x8ae26a84cf13d6 0x2140e4809b1545 0x4cc07280f70e1a 0x374115854716d6) (w 0x5c40ba87471096 0x106c418802d0ece 0x2a40b7802f107e 0x1edc48087d0805b)) (q (w 0x1fa40d782bf0576 0x233429d402d805a 0x2152017c0c91156 0x174413c8bc50efa) (w 0x25fc09940a99062 0x290206ec06503e6 0xdec241885d0ae6 0x15c41d883af0682))))) (q (q (q (q (w 0xd5a115c8310c22 0x2e8431d42cf87ca 0x193435b8c07033e 0xf960db84cb07d2) (w 0xf941e6845d1295 0xeb41bd83750dee 0x1b8c06e822b059e 0x32c42a867d0d02)) (q (w 0x2e2c5e289e9036e 0x218c13c8901119a 0x3762b88293101a 0x30f2115c66d0a21) (w 0x9e44f480dd0656 0xbe0ce802f0a76 0xc5c01780a91041 0x16e42ea402f98aa))) (q (q (w 0x181c301855b0546 0x1d9c26b88850bf6 0x99447c885d167e 0x1cc02a80570e8e) (w 0x19430a802d0f36 0x20c415c87d10266 0x133c27789ea8153 0x2dac054878f09aa)) (q (w 0x20c401787e90f36 0x18446258c348153 0x4cc29481b910aa 0x135c23f8b6b09de) (w 0x3760c582a70ece 0x1cc16387f10265 0x4cc1f4876c87cb 0x18dc20488c50de2)))) (q (q (q (w 0x193c4f586770a3a 0x133c0db89f90c96 0x119c240852f0956 0x8341f2870d016a) (w 0x20841a083650ae2 0x1e6c3088b110e96 0x18a4016880d10c6 0x2a43db80dd0e8e)) (q (w 0x20c401787e90316 0x126c317875481bb 0x3741f2c85517b2 0x20c40c580a90f6e) (w 0xbac3128a428153 0x231412e831b070a 0x179c13d827d0fa2 0xa9c60981b704ee))) (q (q (w 0xa6c14b88cd008a 0x3c442c870d0ece 0x2a406488ab01ca 0x2034431802f0fd2) (w 0x232c42a402f9062 0x20c406488ab0c62 0xf92054c02f107e 0x2c9402040dd8c62)) (q (w 0x118c06e87b70c2a 0xbc41f80a909c2 0x13d461a402f9062 0x2a626984808083) (w 0xbfa06ec36b10a1 0x93c33f42ff81e2 0xe1604d88e311c2 0x14645d281eb195d)))))) (q (q (q (q (q (w 0xf963318a1a83d7 0x155a1f8c5a51719 0xd941ac87ad1162 0x1dc392441b8f5e) (w 0x112e0888498886f 0xf661e783d909bd 0x137e2618a530de1 0x124c5b9810706a1)) (q (w 0x10a426f867706fa 0x53a1a8c7a10f62 0x9c01286a1026a 0xd345d78525079a) (w 0x4d62618504804b 0x1ec43d0802506a1 0x2ec236814e804b 0x1404188050656))) (q (q (w 0xf3434480250006 0x167409a842909be 0x193c2ef86370b36 0x22c45c289f90c96) (w 0xe843d687b10f42 0xe2c00740258986 0xfd440140838d4e 0x120205dc49f0832)) (q (w 0x11bc25584c31142 0x53e1b28b2c826b 0x1edc5e48a7d11b5 0x3b4099435189e2) (w 0xe2e0cd8a6686fb 0x44608d81110e49 0x1f421d8b6d0521 0x137e58f87b68877)))) (q (q (q (w 0x23e228ec43d1955 0xe64095452180de 0x185c4ce80c48257 0x14ae13f8ba08a53) (w 0x1ea2297c2c50f69 0x184493453b9502 0x190a030c5510aa6 0xb4616886090952)) (q (w 0x12a655089930919 0x41c20782f90dd1 0x21bc2468aa110da 0x18fc32f454788ae) (w 0x16d417188030612 0xc0c65a85bf14da 0x151c3db83a50c3a 0x1ebc28c82bb0f3a))) (q (q (w 0x2f6c2b885670f4a 0x1dac01b855d0ada 0x148439643098a5e 0x96c18182730f5e) (w 0x1ea21d2c52f0ed6 0xc263db830909fa 0x55a290c4451591 0x2cfc3a645478272)) (q (w 0x155e14780c68a93 0x200a2f3c4bb127d 0x1e9230fc6111972 0x1294304462f8ae2) (w 0x30c30440c18182 0x120424184a1092e 0x188c30884630182 0x188c1ca40c18a32))))) (q (q (q (q (w 0xe562d083888187 0x2ec1dd4497986a 0x159c3d744a1871e 0x18bc1af87790942) (w 0x2eec08844a18aba 0x129627a88028223 0x1212250c4a117b5 0x24bc0e484ab007a)) (q (w 0xe2429985990b46 0xf62b985190c22 0xfcc1dc861106dd 0x1cb21dcc47f0902) (w 0x182621384511706 0x18be22c8cb50735 0x18c63db8a7d0f39 0x129231dc5a30711))) (q (q (w 0x10642f6847d06b2 0x118c05d81110932 0x190e50a8aae894b 0x193627a84fb1005) (w 0x2c72198c0290661 0x1f45674689822e 0xd7404884068d43 0xd2c01384768123)) (q (w 0x15cc06141c18382 0xd2e2d886568187 0x10a4329840f0755 0x16c60398c4488ef) (w 0x20a1ccc3991619 0x44422580c7094e 0x17b423f83590ed6 0x20e23184810bea)))) (q (q (q (w 0x12941de83590c99 0x4463d2839100ee 0x2242252c0f51375 0x1522253c4891612) (w 0x129c041454984ca 0x44403e872501ca 0x2f4424c40838f4a 0x120423f85ed0682)) (q (w 0x20c253812f08c6 0x171a041c0650942 0x54c592849f076a 0x15c39280e50ee2) (w 0x186c25284991636 0x118c04187b50c1a 0x3c445d4083822e 0x1d3445088b28223))) (q (q (w 0x20c237896b02a7 0x20e27e87b7022e 0x20c1dac4eb0f55 0x49e09383988107) (w 0x1b4a252c14113a9 0x134c5c744a78cda 0x1a9e04d80ae8b8f 0x18a35bc2f307bd)) (q (w 0x2fea031c0770726 0x43c384440b8816 0x8b412846c38232 0xedc561422d859a) (w 0x2952128cb1b0932 0x1d2166c5f10bda 0x9540b64075888e 0x9561458139056e))))))) (q (q (q (q (q (q (w 0xe6a011c02306a5 0xe4c1e44353883a 0x184c56c43938c4a 0xf2612e820e876f) (w 0x1d92223c6251915 0x1ba641787b51302 0x1e9c3da80370f51 0x1db604284068def)) (q (w 0x1dde07280f507ad 0x5bc0c382d30e89 0x18140b584468ef3 0x18e031857b0726) (w 0x1df607280f51015 0x18ee308835f0c75 0x4cc58e807d0e55 0x246a3c0c0f112ea))) (q (q (w 0x1f419d87230672 0x25d43c0813302ee 0x1caa3c8c16f01e2 0x2f2a3cbc01b02e2) (w 0x5c43af874d0ada 0x1044465479b84ca 0x6e410183190936 0x1cfc65887270ada)) (q (w 0x1fc3cb890d0f36 0xae41d0806500fa 0x5d44da8ba68823 0x6c19d83d107ba) (w 0x4cc07280f50eee 0x10460b787910822 0x1dde19d833915a9 0x15ec1e1849f191d)))) (q (q (q (w 0x623c8cbbb06c2 0x17c42bd8af511d2 0x4cc0a1818b148e 0x119c072828d018e) (w 0x189408a87910eee 0xc823bbc3170172 0x45418b80b90822 0x100c200823f04b6)) (q (w 0x73c03b835908fe 0x854099807d121a 0x50411082b912ea 0xa340f28467018e) (w 0x73e18b80b9022a 0x198c25588d5005d 0x17c41188c65148e 0x6457a85b70872))) (q (q (w 0x1ddc098857b039e 0x7940a181410442 0x39414680c712ea 0x11bc005801108ce) (w 0xc5c05c8625022a 0x331c03e87908023 0x45403184110022 0x1dda008c3170172)) (q (w 0x29403f81870f02 0x4608a80630022 0x202c4ba8b3f0ec9 0x4cc3a2807d04ca) (w 0x1de4031877d163a 0x4615e81150022 0xbe025804912b9 0x1261e783d30a01))))) (q (q (q (q (w 0x7aa025c6691641 0x149c1d840638aea 0x17a42484131869a 0x73e2bd89a28287) (w 0x2d920f5c61115d9 0x2e54284850b095e 0x24bc1a38a90842b 0x260c36283e70cfa)) (q (w 0x89c324423f8b5a 0x117411f43478636 0x21b417b832b10d2 0x1eec2c5837b03be) (w 0xd341d54411854a 0x162c376840d0b3e 0x149c1e28a508a4f 0x162c36387150d8a))) (q (q (w 0x10340988ab28be3 0x17c449783e70dda 0xbe436286e10cfa 0x162c083823f10da) (w 0x117c01b82a50f76 0x24bc1f48b7c8263 0x20ec33b423f87ce 0x117c4568527081a)) (q (w 0x2a84249848d08ba 0x1b1436386c10e2a 0x21b41258aa08a4f 0x1dde27889908be3) (w 0x18a1e5c11d0795 0xa3c25240638a72 0x12960298cb2851f 0x14823bcc5731371)))) (q (q (q (w 0x11ac22545218b02 0x1df62b589348897 0x372182c6210609 0x162c52840dd81f6) (w 0xff61fe8b9e8f03 0xcd23c8c1a915c5 0xf3c23043358ac6 0x516092814488c3)) (q (w 0x2ff23cbc6111911 0xfc60d479b9636 0x17de06b85f6900b 0xf920d5c7330355) (w 0xb0432743e5889e 0x582160c34108e2 0x21604289d70466 0x2c9a119c87513ad))) (q (q (w 0xcc23b6c5a10eda 0xcc6239847513ee 0xe52407c5990711 0x31dc481483b86b6) (w 0x194429c83a110df 0x115c2c98635181a 0xcec22c48918b2a 0x27ac00c8015001e)) (q (w 0x22440e784ef1163 0x22ee03085d69167 0x16d43db88d70ecd 0x184c3b684d91176) (w 0xd6c2d0883b0bda 0xdc2ae84571166 0x22ce4488519089e 0x2fd245fcbcf08e9)))))) (q (q (q (q (q (w 0x12ac26c88bf0b6a 0x22c41ad85a10eda 0x22cc15c862515ea 0x113c01b855d08ae) (w 0x73e44881cf0a32 0x229a09fc28d027d 0x1db6336819d093e 0xcc20e7c4e5039d)) (q (w 0x240a198cc0d0b26 0x11cc3e984c50812 0xdcc32d834106b6 0xe8422b8595091a) (w 0x73c545885709ca 0x73c3ca8036839f 0x164c606886e8cb7 0x115c448c5950c6a))) (q (q (w 0x194432d85390742 0x22ce1b9848c9163 0x16d433185d306e2 0x115c23788b117b2) (w 0x73c22780370aba 0x93c2a941cf8cb6 0xdc630e85ff1252 0x20822e9c571006d)) (q (w 0x13c422b85d31122 0x240a2e9c539039e 0x165431a8593181a 0x73c2e989968cb7) (w 0x89c09441cf806e 0x6ce0d9822783fa 0x174e09482291201 0xcec19e8a010e35)))) (q (q (q (w 0x24c2d284069123 0x1f640e787da8b4b 0x28340fe48b18fce 0x1d60468074917f) (w 0x22ea462c0e915e5 0x188c2a881c706da 0x15cc1c48adb0a32 0x15fc598436d8c26)) (q (w 0x23862068aa09177 0x1516123824b0a89 0xb3e1d782cf0759 0xdf2472c60d1655) (w 0x22c656437d80fa 0x95e1cd825691d3 0x14a633085b50a51 0xba1cfc57b073d))) (q (q (w 0x199450d402f808e 0x1194267888491d7 0x240e27f8384899f 0x2c7a487c55f1439) (w 0x1e9c3d287b50c1a 0xc741e483209237 0x1ec40a9817518f2 0x32c21e4c79d022a)) (q (w 0xf264fc83c9193e 0x1d340a98973086d 0xf2425584c31776 0x1e7408a82bb0f3e) (w 0x13c43d586510f4e 0xc5c16343c98f4a 0xf24152891b0c52 0xf0c1cf83bc9247))))) (q (q (q (q (w 0xd8403e8bbb0176 0x24d60418113161e 0x16041b9877b0f59 0x5249bc3c3077a) (w 0x76449b835909ee 0x15ec18188ea9297 0x13fc3b5894b0f5e 0x3d407287250c12)) (q (w 0x6240a981330986 0x13fc49a84f10f56 0x2ec1dc46098f4e 0xb34641882c8773) (w 0x23e410087af03a2 0x6ec38c42cd80ca 0x7fc602879914d6 0x15ec475482d83b2))) (q (q (w 0x97c3cf882d0f5e 0x1ea43d0825b04ca 0xf2416686510106 0x24343d68bdb0772) (w 0x1c9405a846701ca 0x19403e80771962 0xb363d3891b0f4a 0xee611e84050b4d)) (q (w 0x4a21e4c4a710f1 0x12bc46a44058b3a 0x270c26188a0905b 0xaac084494b8a0a) (w 0x1a6c38e85b317c6 0x102c21686cb0dda 0x285454982491296 0x26142f2845d08be)))) (q (q (q (w 0x1e843d888690926 0x150a34dc37b0f4e 0x226c24e454383aa 0xdec2b2823f0b56) (w 0x127622f845d0bc2 0x1a1e33186d30d0d 0x1cb2365c18b0f55 0x15843d7471d854e)) (q (w 0x28d24a5c5a90b6a 0x2efc0ff495b86ea 0x15bc3b481bb0a26 0x25861b3847e92bb) (w 0xadc12a81e30441 0x31a2092c125124a 0x6144c5496784e2 0x25f627587a892eb))) (q (q (w 0x126245dc60b1175 0x13f458c497f822e 0x262e314852f0f3e 0x262e4c582bd0f39) (w 0xe461c8807f17bd 0x1e9a26fca7d09bd 0x24e6306860b1272 0x19aa4c8c8f30c61)) (q (w 0x264e3d3866b8976 0x1e7c15e891b0c61 0x11bc1d086290a5e 0x246e15e89908c63) (w 0x115c1a88b610f55 0x18c44c587a90f4e 0x26761b988869323 0x1ea44c88341077e))))))))) (q (q (q (q (q (q (q (q (w 0x18c43d385831316 0x15fc479499180ca 0x29bc3d689a38c16 0x12ec46d89d30f6e) (w 0x262c3d483510f56 0x1e7a4dac9910f4a 0x1834314852f1236 0x14ea48dc9b50f4e)) (q (w 0x236c4c887a51316 0x15fc2bc87ad0f5e 0x182c26f453b9236 0x1e9446d852f0f3e) (w 0x26743d344df8c52 0x262c3d48631077e 0x8e404a43bf8b06 0x2ec222815b02b2))) (q (q (w 0x1ebc52c8b188473 0x8e41dd837313c6 0x1fc03e8725026e 0x5fc1df8077025e) (w 0x160c46d852f0f3e 0x137c3d686290f4a 0xd043188992825f 0xd443d587a5025e)) (q (w 0x4be3a6898b0f52 0x23cc2bf8a810f59 0x20042b483ad1272 0x262c3d48a590f5e) (w 0x4bc1d088db0a76 0x18a4297879f1632 0xd443d58b7311b6 0x4be314852f0f3e)))) (q (q (q (w 0x1c541e6859f17e1 0xd463088ada8473 0x4a21ddc08b12d9 0x1c921dfc8d51666) (w 0x3d40728607088e 0x21b40a7861f05d6 0x1edc43c84ef09ca 0x4bc3da81cf0f4e)) (q (w 0xed63d583b50f52 0xd439682ff0a91 0x137e07a813300f2 0x24ea297cb0908fd) (w 0x14bc1a083ad06ea 0x14be31a813300ca 0x7a41758145056d 0xa9c392886d0e5a))) (q (q (w 0x14bc45080f101ca 0x28bc00887a509be 0x4540c582bb0f3e 0x14e423780830f52) (w 0x2f6c3d686350c4a 0x1ed43db87ab076a 0x13ac37b4145825e 0x1eac1da8bdb028a)) (q (w 0x1e9a0a2c12f0f6a 0xed60a287b7122a 0xf142c885270251 0x1e843d88a2f0f02) (w 0x28942f88aa10c6a 0x137e09787b50ae2 0x12ac2cc808515b5 0x1eb4308864b0252))))) (q (q (q (q (w 0x440bf87a509be 0x1e7c5b9874d1142 0x20c3d486350576 0x14e40a283b508de) (w 0x1b44d940858f6e 0x15b400886f6828b 0x12321dac12f0f6a 0x1b2c34344df88aa)) (q (w 0x257229dc7ab0a5f 0x5160a2806d06e6 0x18942ad86050d71 0x1ed401287a88a93) (w 0x1e40a9461f825e 0x1d344b98725022a 0x1cb41328a268c63 0x18c60e881e90c62))) (q (q (w 0x1142498c850919 0x18c42a4835306e6 0x1e9408a81450c3e 0x146c31282a5076a) (w 0x16d429d87a9006e 0x4bc3da856d0dee 0x24420a2c2c9010a 0x184431d82211252)) (q (w 0xed62bb841f0a32 0x137c1da88870f4d 0x2143b5845906e6 0xed60a287ad0f52) (w 0xd4e65a835308b1 0x5143d683b5010a 0x19443328308828b 0x51427e80848613)))) (q (q (q (w 0x112c1c88ad2810b 0x1dac57d872508d6 0x5dc546414582fe 0x2342d881448723) (w 0x5fc1c8872d089a 0x19343d58abf0e9a 0x21437b862709d6 0x159c08a812f08de)) (q (w 0x2143d7812f0f6a 0x179450a849c828b 0x1e843d8887710d2 0x1e94640812f0f6a) (w 0x20c3d4812f0f6a 0x2143d781450f4e 0x298451787ac876b 0x12ac25b84cb0f06))) (q (q (w 0x1e843d8874d11aa 0x1694092441f8c6a 0x22641ac80750bea 0x2bc4277872510f2) (w 0x107c26b8973030a 0x16b42d583b5089e 0x1e9c3d7876b1542 0x10da092c085028a)) (q (w 0x1d340bf815306fa 0x1234026849c82a7 0x32044008877130a 0x1ebc4b981530f4a) (w 0x1d343d887a1010a 0x1e9c04187a916e6 0x2a8409787b5028a 0x106c44c83b4883f)))))) (q (q (q (q (q (w 0x4942f687a908fa 0x107c3d588d50956 0x4bc3da8083010a 0x1eac43c81450f4e) (w 0x1e92092c115083e 0xed604287af10ee 0x1e9c3a6897302a5 0xed41d089228837)) (q (w 0x20c3d481250f6e 0x4221dac1450f4e 0x21a434f804d08be 0x2f0c21683cd130a) (w 0x1ebc15287a10f62 0x1e9c04187a9010a 0xed42828429028a 0x4bc3da8c810f4a))) (q (q (w 0x51408a8b730836 0x2b843d64109810a 0x1ebc2fa86110d72 0x12ac34d43b5810a) (w 0x1e9464083b50212 0x2143d78b730836 0x20c3d481250f6e 0x4bc3da81450f4e)) (q (w 0x102c1e64109822a 0x42608487aa876b 0x4943db85030a5d 0x4260a287a70212) (w 0x2eec1b080bb0779 0x1d340cd871c8177 0x1c9423d811116ba 0x1a8405d83bd137e)))) (q (q (q (w 0x2143b583731002 0x147423187a908ce 0x5143d3810908ca 0x1a1c43687b68177) (w 0x1cb415b819b05d6 0x1d343bd82a703a2 0x1a843ea81110f5a 0x119c30385fb0ed6)) (q (w 0x42404287af0176 0x4bc3da81450f4e 0x2ec43487a48177 0x1ea422a80850f5e) (w 0x5143d3810908c6 0x21a43d740bb822a 0x118c3d48455010a 0x2160a287a70212))) (q (q (w 0x123c5b981030835 0x2143d287a908aa 0x5143d3810908c6 0x1412042c0bb0f56) (w 0xb2205dc4bf14d2 0x23543db4085810a 0x1e9c3d584bb0612 0x496178867a8213)) (q (w 0x516042812f058d 0xcac63d41098212 0x256c559802f00da 0x116440042c986ea) (w 0xd4c3d7430986e6 0xc2424685e513c2 0x1edc042879d0742 0xc263d680830f52))))) (q (q (q (q (w 0x1e743da82cd0c11 0x11bc3d28085025e 0x200a184c7b70612 0x1dac2fc841b89ee) (w 0xb3449b441f89fe 0x13dc401844506b2 0x13fc20f87af03b2 0x1e7409787b50742)) (q (w 0x1212166c46f010a 0x228425585990396 0x11bc012864b0c92 0x20c3d4812f0f6a) (w 0x17bc30086330cca 0xc2c27b83291006 0xe94332810909fe 0x2143ce87ab0f4a))) (q (q (w 0x1e944a58a810f5e 0x1ea4184851b059a 0x2143ce81090106 0x21409782c70f6e) (w 0x23bc0ec8334804b 0x17d44b841cb9652 0x4d43a688a102a6 0x24d422a85050986)) (q (w 0x72c2048593081a 0x17c423787a10f62 0x1ea405d886d1542 0x18d4042879d0106) (w 0x115401e87ae826b 0x1ea431a8593131e 0x6cc34041538106 0x23bc1e681d903be)))) (q (q (q (w 0x17c43d081531652 0x2ec436832b1542 0x4d43d6835f0c6a 0x1e7404187a9105a) (w 0xb2209ac7b1010a 0x10a42498131080a 0x2cbc477870306ea 0x326c05d81350f4a)) (q (w 0x1ea42f88aa1105a 0x1ec401280830c6a 0x1ed43d5879d0f42 0x4242378085025e) (w 0x1edc2df841a804b 0x184441d85190aba 0x15c43d285670f5e 0x4bc3da802517b6))) (q (q (w 0x115425440838212 0x1ea4041803d0bf6 0x1ebc3d2835f0a32 0x159c2b88bdb0942) (w 0x1ed408480250aba 0x16842eb4025825e 0x20e11e89a0807b 0xf22042c5a91239)) (q (w 0x140c0a283171172 0x73c4be4109804a 0x4bc3da81090f4e 0x74c45f4025804a) (w 0x4be15f80248213 0x4c659386eb0a41 0x296a09ac3eb1279 0x19520a2c4e309da))))))) (q (q (q (q (q (q (w 0x54e17981d9150a 0x6ce28c8573076d 0x18f413f82f70595 0x50e0a189e88397) (w 0xa4c18b86291281 0x8f64f48c3e83a7 0x1c1215fc1131609 0x4dc1108a3b1206)) (q (w 0x1e2c44f81390276 0x23404582bf0302 0xb2653e8854858f 0x249418787df0f8e) (w 0x1202166c78b0602 0x13bc51d43098c1a 0x13d451d43a589ca 0x134c4bc43c989f6))) (q (q (w 0x54456682d687d7 0x213c5ad41518302 0x20d442080a50ff6 0x1cc382440d904e) (w 0x6040b682c7026e 0xafc04683c9074a 0x3842ab42c7810e 0x28ec11087050946)) (q (w 0x28404f809b02ce 0xafc046808b0f16 0xb3416343a5810e 0x28ea163c08b074a) (w 0x127c05783f50832 0x1e2c0ab8159045a 0xb1c0c0816b01c2 0xc1c16b416b826e)))) (q (q (q (w 0xbb41788ca2845b 0x213c2cb896501ae 0x13f416440b5816a 0x103205ac0b5106a) (w 0x209c05a87c70246 0x127c5898a3b09b6 0x9405084ab02aa 0x4dc0b6809f0baa)) (q (w 0x56205ac78b0302 0x60415f80b501c2 0x2d60b58137058e 0x56424f83f51475) (w 0x5b405780bf0832 0x1f7c16b809f04d2 0xb1c0c0878b016a 0x259204fc16b026e))) (q (q (w 0x12ac01280b58192 0x27c0ae887f02ae 0x27e1638181026e 0x9205fc4f913b9) (w 0x13544b041558572 0x5ae140852a82bb 0x2ca2134c4ef0f99 0x18d42e9886d0176)) (q (w 0xafe1f68aaa8573 0x2da4435864f0a3e 0x25942f080d708e6 0xb2613c84bb1226) (w 0x11e4015851f1555 0x2292166c8a9128a 0xe9607b830789aa 0x13721e4c42502d9))))) (q (q (q (q (w 0xe3c54a440d84fa 0x9bc1f8441b8af6 0x261c1cf888284df 0xd741e7800900fa) (w 0xfc624f851086bb 0x107e41f81cf1061 0x10a63ad81cf0eb1 0x10de52d81cf0ffd)) (q (w 0x24ba108c2110b4d 0xfc41f0444b8956 0x20dc0e7882887c3 0x17642d0858488f7) (w 0x27412c449d8bb6 0x1b3c17d409d83c6 0x1a7416b899483c7 0x1d6212cc18304d6))) (q (q (w 0xad2135c4bb0986 0x1af40f142b5897e 0x198455087d083c7 0x14643e280c50b52) (w 0x2c843348b210aea 0xb5e20487cc818b 0x31217dc0610bb5 0xda400740c5857a)) (q (w 0x6160c289d686d3 0x126a24fc793052d 0x128e17484a18956 0x2e7446544a98ade) (w 0x1f1c5de860f004a 0x19a444687c1018a 0xca226ec6190af2 0x137e39485b50bfe)))) (q (q (q (w 0x582090c1210e35 0x13643e6451d8baa 0x118426e8c1d09a2 0x19a444680c5089e) (w 0x307c15e86190af2 0x134418a87be89a3 0x1f1c3e082c3004a 0x307c334888d057a)) (q (w 0x13462bc80c50c32 0x1f4226ec7c1122a 0x1f1a26ec4dd14b2 0x236c26e80c50952) (w 0xc7417a81bc89bb 0x14ae5b9874e837b 0x14be21c84450f99 0x1c6a090c0530241))) (q (q (w 0x1264301846b1332 0x14bc539841b0242 0xe3c2bc861909ea 0x48626e87bf0f86) (w 0x221c3e683590f81 0xf0c1e08373071a 0xf06213850486b3 0x12ec4438373152e)) (q (w 0xc2220dc7bf0f82 0x14ac23284d301e2 0xc2626882c50f72 0x249c17182110bad) (w 0x2f941ac80550423 0xc24280852f0b6e 0x186429f86610092 0x13442818579018a)))))) (q (q (q (q (q (w 0x48424484dd0f7e 0x296423085008093 0x14bc2688503018a 0x48424484dd0f7e) (w 0xf4c20d43098092 0x137409080490612 0xaf42688579018a 0x24ec1ba85268093)) (q (w 0x1d6407c89cc818b 0xc264d780488243 0x2c8414a81af0ea5 0x1464305804904f2) (w 0xc2442a80630aea 0xc26161802480c7 0x1cc19e406380c6 0x10521acc13315f6))) (q (q (w 0x19144b044158c1a 0x1340d5441b801e 0x6ae13c82af055a 0x1eec157816b0565) (w 0x11244f3416b854a 0x2c54288841709ca 0x2c843ef818b0fae 0x26043a8446188ae)) (q (w 0x139422144d18db2 0x2f2413c84d10a22 0x62c024846109de 0x110c47287d88887) (w 0x1f7427587db0cd2 0x110e024806305e6 0xb1422182eb09bd 0x110e16284430cc2)))) (q (q (q (w 0xb0e16185970049 0x1f74230c0490886 0x75c52244d1858a 0x24240b18b8b129a) (w 0x9e415287bb1882 0x223403187d90372 0x18642bc866914b2 0x118402487e30886)) (q (w 0x1f7a221c2c509a2 0x134423084430096 0x12e2308bc9058a 0x1f7a221c9af0fbd) (w 0x1d42230c519178a 0x118466744d192d6 0x29645e4806304f2 0x11862bc804b0092))) (q (q (w 0xe345f28a790421 0x137602a8ca88423 0x2a2230c2c508c1 0x61c2d840a988ca) (w 0x14be179859689bf 0x1eec2cb89e91735 0x18a29dc279054a 0x12417582f30a52)) (q (w 0x12e2bc84610096 0xb0a031cba10559 0x12602484610096 0x316a025c8bd1159) (w 0x8bc04b42c3801e 0xf3204bc0b1015a 0x5416140ad885e 0x14640048256845f))))) (q (q (q (q (w 0xb0e27a8ba684af 0xa5a217ca130c91 0x9e459188d5029a 0x14a626b88c488c3) (w 0x92092c2ed0249 0x3c446742db85b6 0x65c1398b528a7f 0x9ce2f783a6832f)) (q (w 0x2521d3c57b1691 0x60c1f585c705ba 0x2184324409587a6 0xf4e1af879685bb) (w 0x921f2c57b07c9 0x30d41c4454981fa 0x3be07780248aeb 0x922bcc18715f1))) (q (q (w 0x308414b42898512 0xc741908243141e 0x10be2f4842e8b2f 0x125a07ec0fd0a39) (w 0x3d40ae44978c22 0x1924112886082bb 0x92112c6ff0642 0x70c01242df85be)) (q (w 0x3de07b80248387 0x92151c2a30049 0xa4c08040f981f2 0x3ce07980248203) (w 0x92150c2a10049 0x184c012451d8c2a 0xa7614e80248b63 0x92143c2870049)))) (q (q (q (w 0x71401242d985b2 0x71e0e38024838b 0xb820e4c2930391 0xa7c01242e18526) (w 0x17be4428024853f 0x922eac5d50049 0x267c01245ff9336 0x39e07380248c03)) (q (w 0x92304c78f0049 0x1564012460f93ea 0x3fe07f80248ab3 0x92309ca330049) (w 0x3ac012461595d6 0x186635a802481d7 0x275a30fc9d10049 0x1dd401246318526))) (q (q (w 0x18f614986e88c77 0x92119c2930465 0x133c01243b7876e 0xdb61b68024899f) (w 0x612090c1210049 0xe9401241858526 0x6ce0d98024874b 0xf4a326c9e50049)) (q (w 0x3f401242938526 0x20bc0248828804b 0x1a4238868281fb 0x15c41d783ab00da) (w 0x20e433688a71026 0x208c255818f0fe6 0x174c5b788e10b22 0x20e417c82f7025e)))))))) (q (q (q (q (q (q (q (w 0x21b441187c30fe6 0xf4e2248974831f 0x63e31a818f0c95 0x1a0e4708591075d) (w 0x63e0c784f1083d 0x63a343c0ed10a1 0xbdc29b418f8576 0xa1c16c82a28d37)) (q (w 0x2e84611867c850f 0x1a7e07a896e85b3 0x1bb45ac8c791815 0x2e444846b582ea) (w 0x1fac5a584928d97 0x1bae59489bc8dd3 0xb32113c1b1044d 0x18d425d8479026a))) (q (q (w 0xac43218bf6859b 0x1d92321c5e908b6 0x6c44bb46f78852 0x16842c0852c8dff) (w 0x46c099471d86b6 0x3841e8472580ee 0xaf43e1472981da 0x1d361f7859e8e5b)) (q (w 0x1cb23a9c64b0c92 0x20dc479883f1822 0x1dae16287db0092 0x20f441a89af0e59) (w 0x1dd62338a768e5b 0x18c20d5c2f30355 0x234138853107f6 0x2d1a3c5cb550b42)))) (q (q (q (w 0xb0625d89650582 0x1cb4305857f0ed5 0x1cb641e8309107a 0x24223b5c5e50c85) (w 0x30aa3c7c2490496 0x1e406e47938512 0xa0408540dd838e 0x282c46f82b3009e)) (q (w 0x1e0434c81d90ace 0x1d32140c2f30d82 0x8244a68c090372 0x1d364d788348d33) (w 0x13dc52d83f70ae6 0x19943c283030b6a 0x29ec24e478589fe 0x16a452d81311026))) (q (q (w 0x11c027826309ee 0x233426380b717ee 0x18a433287f3064a 0x20d40ec895909fe) (w 0x1e1441b8567135e 0x2332131c72d025e 0x1ac0338bf7016e 0x27bc39d825b11f2)) (q (w 0x7644ac8263031a 0x1cb43f98785106e 0x1f0a035c189025e 0x1ae3ed806b0576) (w 0x24341d986a10f79 0x98e2c08292831b 0xa4e1fa8439045d 0x98c4868465031a))))) (q (q (q (q (w 0x98c149861484c7 0x6364868465031a 0x1e0c25580b5162d 0x6361af818d0bfe) (w 0x8ba0f5c61d03d5 0x329a117c46708ca 0x1254298405f80be 0xa4e31a80c484c7)) (q (w 0x29220e2c1c50545 0x19521afc619010e 0x136c55243b38f1e 0x22b45b78a5287eb) (w 0x27f41208b4c88cb 0x1b142d689bc8483 0x134243449d9816 0x178c5b4404d9212))) (q (q (w 0x19561a0880e8c2b 0x12ec327888b168d 0x1c5c2d982e68f07 0x15c461142e78dca) (w 0x1fb402487d28dcb 0x1eec16c86c48f0b 0xb6617882ed054a 0x2aca1d9c2f90765)) (q (w 0x1e3e37886c90dbe 0x104e47085ab0825 0x30c2018c0310c59 0x27523cbc9f908e2) (w 0x174c62e479d826e 0x12ec3e0479f85f2 0x1f040e787c28f43 0xda456347a58f8a)))) (q (q (q (w 0x11a44db4369801e 0x616111818488d3 0x30da3d3c1550f85 0x5dc02e8ae50dda) (w 0x1ea6035883e80bb 0x1eae3b989a5132d 0x1d123c6c1ad0f19 0x2b5c30f47ad993e)) (q (w 0xda3d7c8d10c32 0x1ec638287090ada 0x20ba3dac8e11385 0x136414c47b7857a) (w 0x1f1c0c687be8533 0x1f364d7875e8f7b 0x1f143e9c9af1081 0x1fae261864e8fab))) (q (q (w 0x212c3f9c5990251 0xdec421845915b6 0x6e442081af06e6 0x2104308848d0ff7) (w 0x24aa3ffc8250372 0x11642da862f0606 0x212c400c5730cca 0x242416c869b0fba)) (q (w 0xb3c42181f303f2 0x19c43fd86db13c2 0x21042f2845f0c22 0x24040db81b90ffe) (w 0xdc41289e91716 0x211415287bb0912 0x15c41d082790f12 0x23ac20c8ba683e7)))))) (q (q (q (q (q (w 0x18fc3c4830307ee 0x16d430e830b0cbe 0x7cc09741f98cca 0x15ec40a82bb0f8a) (w 0x212427e883303f2 0x6e429141f98092 0xb0e27d82c28607 0x13420cc0271929)) (q (w 0x1d2a243c4870a47 0xbfc361474b86d6 0x43c08c801b0fe2 0x1d140e787388f13) (w 0x73c3c447fb8e76 0x4d448747ff8796 0x26c0b648038b36 0xdd61ba87b482db))) (q (q (w 0x1e323dac45118dd 0x624115482d8ae6 0xce41f983fb0172 0x149c1bd82928457) (w 0x6843c64293944a 0x6a419f862b0b92 0x8ac227836f0672 0xce4227836f105a)) (q (w 0x20b419c41a18456 0x163c5e6832c8457 0x8ac3c6819d0a22 0x68433683390352) (w 0x1c6c4d7812e8343 0x684382822b8576 0x86a0d0c3390172 0x1c440d08709039e)))) (q (q (q (w 0x2e20d0c33909d6 0x86e38283390456 0x68439183411991 0x1afc3f983508343) (w 0x8ae28d81ad0f1a 0x8aa196c62716cd 0xce410d81a1146e 0x3fe07f81208343)) (q (w 0xb0a090c4e90289 0x64457d414589d6 0x1d60c080748437 0x106a051c11f0145) (w 0xf3c24b40fb81f6 0x2e005809e823f 0x65a04fc51d0c99 0x1e43434197889a))) (q (q (w 0xb0e2c48b708457 0x23ba0eec5ad03b9 0x162452743398b16 0x546116815087e7) (w 0x952116c2450481 0x18d451c4241861a 0x9560c88358848b 0x104a186c00d06bd)) (q (w 0x6dc0cf43598702 0xd7e2b28410833f 0xa02208c73317ed 0x2454386441384fe) (w 0xf4427584fd174e 0x1c3220dc3d707ba 0x106c3844497925e 0x149e37f81288837))))) (q (q (q (q (w 0x25ac00d80f10905 0xcf40d084fd0e1a 0x6c27587228037 0x251a00dc41b0c22) (w 0x8dc0e4441b8b32 0x182c4988533046f 0x14cc11b852c8b13 0x1f5c0c687d8846f)) (q (w 0x26c4388458f8fbe 0x18ae30e8ab88c17 0x1c842b3803718cd 0x193619f833b0c56) (w 0x1c142ff855f0945 0x1c843268709031a 0xcf419f81a10c56 0x20b411b455f8676))) (q (q (w 0x12a438286110036 0x18ae388833f0342 0x18ac383818d03ed 0x63438342138426) (w 0x18ae2b685710e0a 0x2e400d84a30e09 0x84e31587110426 0xa5c42c81b717cd)) (q (w 0xdec24180c90536 0x15cc3c68721067a 0x6343088707046e 0xcfc0d08701065e) (w 0x128a109c2130c56 0x84e10987050c56 0x2fe2197c25305c5 0xcf4241462b80d2)))) (q (q (q (w 0x3dc28e812f0172 0x1c42109c1a10426 0x120e28d87b109d6 0xd245a3464d8426) (w 0x1ed435b872a8d0f 0x1c1c2af870d0d96 0x1c4432687230d0e 0x1c240d0851b0f62)) (q (w 0x1c2c05c833b0426 0x116424b455f825e 0x159c29687210b32 0x1c8c01b84bb0aba) (w 0x16c400d84370e22 0xf741eb855f0e0a 0x4bc05c833b07a2 0x84c384833f0342))) (q (q (w 0x84c160870887a3 0xf5e382855d07a2 0x1afc2b98ac5125d 0x6c0d381ad0f1a) (w 0x12ec1eb80370e22 0x1c1410987090342 0x16842e483e0835b 0x67433685311606)) (q (w 0x2e45bb85730186 0x6c0d381a90f1a 0x6b439181cf0e22 0x1c2419f81a10e0a) (w 0x84c241801b8426 0x69e02384108173 0x2e439184bb10d5 0x84c384801b0372))))))) (q (q (q (q (w 0x16240fb401b87a2 0x68415e83090e36 0x2e600d880b067e 0xcec19e861b12fd) (w 0x6c40580490f1a 0x1c142c187070c16 0x1c840ec80b90afe 0x68600d880b0092)) (q (w 0x202c0d08c150e35 0x26bc50b41a18036 0x68405c857f0e0a 0x14200dc01b1016) (w 0x2e614a8a070bd2 0x2e3af800b0e7d 0x1f820d0c51d0545 0x245a0d4c049058a))) (q (q (w 0x6b62b7892d0c56 0x6a0fbc4bb0c9d 0x3e00c8015001e 0x662d083650a61) (w 0x101c11a80390391 0x21dc3df42138a6a 0x2bc219dc7c30f92 0x13dc5d3433d8c8a)) (q (w 0xf4607888cf067f 0x436089810d0035 0x28a1ebc56d0945 0x4f42ab43dd88d6) (w 0x19e033817a827b 0x2b7a1f0c89715bd 0xdac316440795a2 0x120e2e281c88823)))) (q (w 0x125e1ad858111cd 0x3ca296c36b0c01 0x2b7a079c133043e 0xd4018455780ae) (w 0x14e02985568063 0x9e416288df0fb9 0xaf43e281d90612 0x2abc0491086))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(5,1026901535856230416),(7,14631420108),(8,1040448625401323585),(10,119860593524871),(12,1044961021927202980),(13,9798992004),(16,468400752075808773),(17,11953868503918762827785),(18,544757999005658408721193205812),(22,139649050722388),(23,47832446869511),(24,1098996520873697413),(27,66527433515093),(29,564563529583925776382690467982),(30,8781695140107338227888),(32,1031442526463705285),(36,2040039),(37,2576128486528948329315716445880364),(38,34088551882759),(40,468422195505561607),(41,1108003720128438407),(44,57179235549189),(45,963883583378350223),(46,38387305919400151960002577),(47,9076694405056833142919),(48,74357719601440902302056625),(49,2150098844812753009199468085657604),(51,10625756950164750278663),(53,140202094542912),(56,653661659850430338636724617220),(58,923348435066822791),(61,7859249834636969386117),(65,130302598029444),(66,9445777915210573406300),(72,71334740861516989435453573),(74,66196547806157397262729348),(75,515044717463179285298995593348),(78,71938096854073946101915783),(79,990909030104014900),(81,945856537599049875),(83,6174646341),(84,1098998719897116820),(85,7637744768020833730696),(86,1010191111911868859714204352529),(90,9999974453),(92,257522056758416179546114400292),(93,8188076109),(95,1148554258851397752),(96,8523427206779434082451),(97,127008962699471),(98,95043827631324189813554111189616103304507271021969452),(105,1153061709118496958),(110,8449568138800999211060),(113,50583239565331),(115,118208037281844),(117,959351393092788276),(119,10537312308),(121,74960485185574416478699653),(123,14295408692),(124,86321663090740),(125,981901830580838533),(126,116556286443604),(127,671110017394835484),(128,7822122130718134927413),(132,468404601172123684),(134,1237124),(136,1013427024684040328),(143,1040457422635442381),(144,140202833707094),(145,968374535534575763),(146,14352044306644888641580),(147,127008023134343),(148,1040492),(149,1040449725718257799),(151,1581108),(152,9445764402767389851686),(154,8187912261),(158,7748474770410060284051),(159,8080498149338322731155),(161,47833655205895),(162,14430077024),(167,1031448024021835924),(168,58337644395335181254402189),(169,572017632728326199),(170,1499188),(174,123709353992325),(175,990895282651824268),(177,55528894382100),(181,3910988997042844647428),(182,7010483408622471749767),(190,1639370194458026028),(194,557139515682756799128435859501),(198,15369674953),(199,8301998720050741059670),(203,923344037020311688),(204,8301958157414907936913),(207,262469584605147276133123006482),(208,7859159749997756579892),(209,1639365246118830124),(210,105565331071029),(211,387322213545615364),(212,16710942784),(213,38386567995586860485615637),(214,17614319648279299544715391237986861060),(217,127008962355252),(222,2576128493479902852709810834669574),(224,722987209224468274106188791845),(225,95118829854772),(226,73752924452052736723288116),(227,125905155432500),(228,94569074032693),(229,69822948237338),(230,125355869642884),(231,123703179010133),(233,66524816007221),(238,4685941425715099918383),(239,468430991934283783),(240,2150158273491089243907087965470759),(241,32038895686787773938122796),(242,1040432131183337622),(245,77078245412926886963200178),(246,126456052433063),(247,126455515504774),(248,8032106581893267862889342724923406),(249,67704310442878469377810485),(251,7248552021),(252,1148544913606451296),(259,9445881511201511907504),(261,140203236565158),(262,468422194901843975),(263,38085074311363111413989420),(264,4827787959671204712251981032923318),(265,4949492320208892375097999659401269),(266,262472607473148177262026522656),(267,14647106643980540108804),(269,86321730297989),(270,6174711828),(271,136352328237109),(272,102266259734690),(274,35737685041184),(275,572014330837835814),(277,882795697455374469),(278,572014334193311791),(279,117112150016204),(280,1153052362061512877),(281,4462617919213631675222523984871477),(283,73753035317191153525227573),(284,1010191112280821755587106193452),(285,4949474988141426546028659145416852),(286,26297235877348036929822724),(287,572014332448677958),(288,609128765908023778923515134096),(290,8523358255),(294,110621361538171436483928110),(296,74357535124984168784773257),(298,63776814436899185663033489),(299,4990047236500454996152754202132613),(300,8117436684477937197204),(305,1044961020786016348),(307,32038895664264827462058000),(308,1013429776617488438),(309,116558702321757),(310,5152286701149666038394332898271368),(311,9445777913566272692397),(313,1130524467044843668),(314,4990027413439234661082624713826367),(320,172883549220882921580418994889439752601644),(321,51839470470605192897086062602406794460996067511730340284512649220),(322,436896998315442229),(323,9002853371271070253108),(324,12013690932),(327,118210050556051),(328,936835043887792261),(329,172881555277472244730351849498571671191596),(332,1153045213423870109),(334,12013838388),(335,12684927028),(336,11074183220),(337,9002857882567748780084),(339,4362313745),(346,314470321470447075263718572076),(348,314468810091780094649006743605),(351,4021840607618468773892),(352,1044961014141591605),(353,4021840609816753848364),(355,1026907036435193956),(356,436895897931407413),(358,314466089565883026525785522196),(359,802216581217963555740656402436),(360,76775866442615785679896731),(361,4362338321),(362,1112493574183149725),(363,981896881167261750),(364,17614380495507808194471269580350308356),(365,106115556941876),(366,7248191524),(367,103915459944500),(368,864795044787617845),(369,100067236438150),(370,53332488560657),(371,7951016556957226502676187510800430),(372,990909022990016565),(381,633899657833716141650653872310),(383,123709353918621),(384,106115691282594),(385,59380608049205),(386,9408884439711967797410),(387,1013427027905683604),(388,2039860),(390,77076658673141387415822388),(391,140200551743650),(394,55531042054197),(404,9445881521099197178046),(405,5838921747),(406,7932924208294592167999),(407,105015575634054),(408,2576168107259887873275469148864584),(409,136354543009912),(410,56631627194406),(411,30226798351064124178899015),(412,33551455035463848864268334),(413,8486466154190028062742),(414,959379983817744517),(415,1148541064107884640),(419,67074571878445),(421,1648387290794082382),(423,6778691661),(424,1062976521022120100),(425,1148544913942167752),(426,11953940561512800755716),(427,11953940565911115702276),(428,69825901289551),(430,1013427577661497477),(431,314473344080171035315707240492),(433,125909182521477),(436,8560320694376492990597),(438,589330793846625478553500041268),(439,1026932878649892996),(440,631425288912419899384035377314),(442,4949452701289053853503239628644425),(446,905311496569012357),(449,495453140528324681),(450,42207532655818064186526375102639046791),(451,122105418783585388640698400),(452,1099008066954502340),(453,140752589652113),(456,53332018733073),(457,8560329705973458854023),(458,1099005318041018564),(460,1040449725516660871),(461,963883583378350214),(462,1035941177416278183),(463,8597146621932096512134),(465,53332018872340),(466,1013427027905683508),(467,1071983719337238694),(473,572024226576769071),(474,8275485593014081778220100504617026),(475,1044961022799355956),(476,15906668685),(477,7674624745370176069774),(479,314468810054886609800927920156),(480,14026547292),(484,932349587209011350),(485,100615448461398),(486,15053020595190753755202),(488,77077286101157615584387168),(489,140752589529245),(490,963850594338021462),(491,117106109358133),(492,123160135065756),(493,414377899861377029),(494,968374535735902355),(495,53330676531217),(496,609131486950429669564389408900),(498,1148544913673625776),(499,468425493705203782),(501,8080633274370245238932),(504,1153045214363517088),(505,32946918338680239438708780),(506,64382863906313925882445969),(507,1153052362061488304),(510,76775349870719781284741294),(514,8523653165),(515,74357424376964631934189702),(517,468430991934496847),(518,549493036447866899),(520,9003042550496724418693),(521,172883549220882921580418994887790216724524),(522,1121517267924459716),(523,1153045214430617760),(524,3099219652964123844614),(525,15905554483),(527,9371959417022582866041),(532,8301998720048258031644),(535,67075779764269),(536,46733808017437),(538,831925025839625061987854589985),(539,68010121097625910757654649),(541,7637857377803532640389),(545,1026926272452157493),(547,1040435979809603719),(549,14832099436),(556,140203236565190),(560,571992890495377437),(562,262468980880201814506723459116),(564,74357940935341591244456059),(566,243207025671061508),(571,38387896246746154290192452),(573,8486515701484524347494),(575,120960574849172),(577,628943666140936450482885394485),(579,25389729855899471700000789),(584,391858252457369607),(586,1941596),(587,125907840344200),(589,6778748981),(590,122106193731510458584088620),(591,7248191508),(592,14831886389),(593,117104968507445),(594,110511053152272),(595,1013427027905618080),(596,117104766951477),(598,53332421550112),(600,53332421115933),(604,9408879935005714210835),(608,436891499951816733),(611,57177154953221),(614,2150173130585465956269840052797468),(615,123709756710964),(616,864776898885722176),(622,74357719596926305678991495),(623,114358941220999),(643,9003051565393433362596),(651,262474421489161483201370275844),(654,16443416628),(656,1153047412447191216),(657,207992666979528472166406479893),(659,572014330837835784),(660,1099002018432000147),(661,819740900598489142),(662,1031442526463107124),(663,69823350890549),(664,1062977070777794724),(667,2576128482901506738140630264987654),(669,262469584863401693164922355716),(670,1153045214430568605),(671,117111747322013),(673,468430992672604207),(674,468430990793498671),(675,6936818032816577216652),(676,117108525670452),(678,8523522077),(682,1071984270166769830),(683,136904231084128),(684,1026937826451808308),(688,495452590638293065),(698,73753182900152593200881870),(700,82473305383045),(702,932333093527847048),(707,53332018634781),(710,66527634972710),(711,864746109674258496),(712,8523472967),(713,69824827506767),(714,745557),(715,2150158270771006118245676328681492),(719,1639370194458083372),(722,8117504253867792375965),(723,130307430383788),(727,1648386740300070958),(728,16443547700),(729,1648386740299874350),(735,9408884439714182586569),(736,71334740861516989099909265),(737,9076838540037728886919),(739,8080633258976881049740),(742,87970996723721),(744,139646432968758),(745,69822679785517),(746,851275997957562420),(750,1144039658134143029),(755,436895897998598161),(759,120960574963764),(760,1040431),(763,382851053202612229),(764,9408879921819226218658),(767,117112082825268),(768,118211795779636),(772,8117526748222268145716),(775,4624934147632914851794180778467380),(777,990910129816969268),(778,67626139557933),(780,9408636703796895031348),(783,9408623198495906701364),(790,1098996520874180756),(791,9408879935014238273736),(792,544751652071309446774061629493),(797,117111142899764),(798,9150539909450900611122),(800,1031442525657587809),(801,17282053276055325211179734345282011140),(810,1099005318040232005),(812,9445804950009255952588),(813,38387305941923099174387784),(814,47834460299284),(819,139650258681920),(821,53332153114692),(824,1751936540138848260),(825,436895898602283028),(826,1769950938648330244),(827,1787965337157812228),(828,414377898519330836),(829,1751958533056086060),(830,1823994134176776196),(831,7305658333200229924999),(832,1842008532686258180),(833,572014332582895624),(835,55531847458889),(836,118210990080145),(839,3252501),(841,3318037),(842,3350805),(844,200117357862965),(845,2576128482901691205581367360503814),(846,106115355779234),(847,125908847075461),(848,950370033166598281),(851,7674638256168252833927),(852,3318049),(853,3350817),(855,12281798720),(856,3350821),(857,46732935602181),(858,2576128492271862535370161540046877),(859,572010483352526865),(860,1148518522240155798),(861,10773389486384832880644),(862,1769972931565568044),(864,1783483730447679532),(865,954863736451006548),(866,1819512527466643500),(867,1842030525603495980),(868,262472305868950137102397882384),(869,7932964723096904826934),(870,3187007),(873,1153045213960839328),(875,9408870925062982385760),(876,8302030241949530955840),(878,3219781),(879,3252549),(880,3318085),(882,544975690307780615),(883,57177826041861),(884,8560329651539981819926),(885,2576138398512259912545276376047660),(886,14942340130748496445506),(887,14647120165776485146642),(888,14610298737421724516418),(889,218259904036963),(890,32040297805993102333558828),(891,9150598488138068492316),(892,14026547232),(893,3318097),(894,123151745204276),(897,47834259382345),(898,1026900988382969956),(902,1143994578694602878),(908,311994440469399473598249353220),(910,1099004218328064201),(914,968384431541878919),(916,923326994590113926),(918,14362280022),(921,67),(922,864791743903596608),(929,14462814842529937571886),(932,127008023060627),(933,1031441423663267973),(934,1026938368556458037),(937,200119304355884),(938,57181383196725),(945,14905446628856175190060),(948,55531914469381),(949,2109625640422907954469257880059908),(950,123709756612801),(951,127008694149255),(952,1121517267924459668),(953,125357748330601),(954,73752887671166672938623108),(955,17114431584),(956,1108012517295775942),(957,544992186539229222),(958,4464566976134219612168),(959,544996034964398118),(960,4095636594410358423596),(961,55531847458869),(962,981897982155620454),(963,8523210791),(964,68008829591320030394089500),(965,315820089812379624606413799558427511423029),(967,1182081069604059418390190195560087866774667280),(968,70126220901799928511668391),(969,7859020123015071555636),(970,126459139006569),(971,46733875175477),(972,60480052568119),(973,609136020496080754006671147156),(974,968371786956832915),(975,14905541226988338339893),(976,954863183070994486),(977,32038969428721474761555974),(978,7896161326732369723446),(979,117653515976756),(980,117656200593472),(981,7933000780483373506665),(982,1116971880478941249),(983,631412290155629643059306758196),(985,105557411676212),(987,116560514449492),(989,1491011),(990,959366782899519542),(998,1026906480638861340),(1001,1026943866785685557),(1002,1026943872557383733),(1010,123158255108150),(1013,7248551965),(1014,1117012568181407864),(1016,887309742778802308),(1018,1116993323036344440),(1020,9445804950009323200717),(1021,9150598488138068394000),(1022,391858251249393671),(1023,68008829591320030394392604),(1024,77077544427636639535734946),(1025,549505681905721421),(1026,108314177568901),(1027,9371972920119111884869),(1029,1116972980930379896),(1031,1099005318040944749),(1038,88255422205023813929861124),(1053,1099005318041018569),(1059,468429892288585781),(1068,3557138452),(1074,77380661339775981498007756),(1076,56630687973449),(1077,6174449700),(1078,1040446),(1079,628904370886179144213222490184),(1080,59379802611780),(1081,1648387289451749454),(1082,108313439240333),(1083,56630687899670),(1085,5838888982),(1086,53332153114644),(1088,10134519894),(1091,5839167558),(1092,9408695258289840373905),(1094,1153058410315186389),(1095,123705125666952),(1096,7932829615108083712054),(1097,1040449725517078678),(1098,69826371051542),(1101,69827176177719),(1102,243207025469734916),(1103,855770251199168654),(1105,6510305360),(1108,30240126828564),(1109,1143996227424780340),(1110,262470492037476332793191841836),(1111,8265136754348713410696),(1112,9150598488138068787264),(1113,13355376722),(1114,1044947826982305928),(1115,1842001935952134150),(1117,136904567431383),(1120,47834460495901),(1121,10805313564),(1123,8188076061),(1124,118210922790984),(1125,6778429460),(1126,3691421716),(1128,936844940499099784),(1129,905311496099233937),(1130,1040476),(1131,46734747541533),(1132,136903425425460),(1134,136903425425462),(1135,571992890495352870),(1136,8523489359),(1137,628941247698974383220416757902),(1140,7416370328338242347144),(1142,50583239565332),(1144,10804756496),(1146,69825901109303),(1147,53331213426705),(1148,544992183452041224),(1149,144296838723723621971026709771024144056324),(1150,941361730507317316),(1151,468412296947892229),(1152,3691421732),(1154,55529028624404),(1155,454914145604223049),(1156,34088551882790),(1157,56631627382837),(1161,8188076117),(1162,8523620437),(1163,468429890140897318),(1164,571992890495377446),(1167,77380034150470326601253037),(1168,1008892638194090080),(1170,105015642783906),(1172,1148555905367113890),(1174,454903698095915016),(1175,8523710556),(1177,66497856833787026402869393),(1181,4686022489957093351468),(1183,436899746289295377),(1185,468430989786751023),(1187,7248511027),(1188,118209714831414),(1190,3959857188),(1191,753747),(1192,6174711876),(1193,8523333683),(1194,53332018462749),(1195,76774611343354311962173478),(1196,30240126844950),(1197,3837359664329499680776),(1199,8560320698775009263749),(1201,8117526762517664342163),(1202,6174449684),(1203,102266460979345),(1204,5839044659),(1205,8523620381),(1209,117110270566547),(1210,1153045213625295005),(1213,140201424322624),(1216,46732801359901),(1217,314470321470415540720478142508),(1218,468430991934431270),(1220,7010550964266418225297),(1222,4990062091780815524022745003753480),(1223,69827176489039),(1227,126457259958377),(1228,9076843046387410083975),(1233,17114800357),(1235,468427692459982865),(1236,4058752127208035786790),(1237,116561185243190),(1238,66497856797758229383905413),(1239,6778445877),(1240,463926292795432998),(1246,8523726910),(1250,486445941139406884),(1252,91820294733872),(1255,123705862881296),(1257,4685909891720541708343),(1260,34088820334630),(1268,47832447205383),(1270,7674638256168923963532),(1271,1148524020469465248),(1272,7932996253789706584092),(1273,107),(1275,876636),(1276,753723),(1277,1117010915222388856),(1278,69827176046639),(1279,9371648620262064889941),(1281,90716688924680),(1282,69822948237350),(1284,125351507066933),(1288,454892702778163205),(1292,3837377684772437008389),(1296,968378385771675814),(1297,1040491),(1298,8523358267),(1300,1148544913740849353),(1301,69827176308815),(1302,572024229395554336),(1303,8188108845),(1304,69823350923296),(1310,6174416941),(1311,1040449725718405270),(1316,932341890627543180),(1317,136349576364152),(1318,70126220757663846895992982),(1323,1819512527936503857),(1325,981902380337037398),(1326,35738087776288),(1327,968389382095954055),(1329,9150598491985956544632),(1330,468430992873914404),(1333,56631627472951),(1336,12818833491),(1338,1117012568382709880),(1339,73752887671172173986431108),(1342,8523358263),(1343,1148554258247417976),(1344,463926292795433015),(1345,6509797393),(1347,53331616145440),(1348,118211728097364),(1349,66527366406229),(1350,6510256160),(1351,118211191767104),(1357,468430989786742820),(1358,923348437818286213),(1359,6107619398),(1360,1040494),(1363,936844940499099788),(1366,10134519862),(1368,468430992672694351),(1369,802216581217963559589350285382),(1370,7674638256168252850309),(1373,1116972980796063751),(1374,515045625780947561594479673489),(1381,8560320698775009042565),(1389,1099008066954502308),(1390,56630687998025),(1391,1108003720128938134),(1395,50581897322528),(1399,56628540227606),(1400,990909029500035205),(1402,1108012517094449353),(1403,86321663098964),(1406,549493036112338997),(1407,86321596080263),(1408,53332488495121),(1412,1810559),(1413,46732935602205),(1417,1013431426018943123),(1421,1108003719927685270),(1422,110510986133649),(1423,140204444647625),(1425,69823350890528),(1426,1098995421161300116),(1427,125907840344228),(1435,1148554259522486392),(1436,1031441425809973298),(1437,9999654962),(1438,8560257636834548449415),(1439,35737349365777),(1440,140204377211000),(1441,571992890495377430),(1442,87970997764105),(1443,6510256196),(1446,554003234286264358),(1447,47832447107091),(1448,1121517267924459677),(1450,7563957791726800871560),(1451,8560329696078257004680),(1455,1182081069770091215976833608105109136569597956),(1457,67075914219597),(1461,139648111247486),(1465,6510092317),(1466,468427692459999249),(1468,1148544913942175945),(1471,1144050652847808597),(1472,9445849982156701696120),(1474,53331213131793),(1475,123155436830816),(1476,981897982155816976),(1477,3557179437),(1480,7268562156127181676614),(1481,1022438075987951764),(1483,1116979029250982008),(1488,262463237744594294381683556356),(1492,544996034964373574),(1493,3837359656632313847816),(1494,105563250786368),(1496,572013781216305199),(1497,136904633532470),(1498,50583239565341),(1499,5704687645),(1500,9371648620261259255829),(1501,120960574890117),(1504,136904834859108),(1505,56630956449865),(1506,6778429490),(1507,136902083084342),(1513,56629010030645),(1514,468430989786742792),(1515,1117003218305491064),(1518,463926292661215285),(1520,1117018059966947348),(1522,127007486189734),(1524,262474420603564631530274086916),(1526,3557179397),(1527,1769987775509184518),(1529,4685941425713019625527),(1536,468429890946179080),(1537,468429893161099269),(1538,544992186539368455),(1540,884795),(1541,14905541226988472623148),(1543,1076487319165960318),(1544,572013781887410229),(1545,3911007010341976702982),(1547,9445746396615687274524),(1551,136904230830134),(1554,9150242665829321703544),(1555,544991083470569508),(1556,8412417914134711410709),(1559,932341890627543176),(1560,3959857172),(1561,468414497783316497),(1562,1031444175731146949),(1563,1819524075560116256),(1564,6107619350),(1565,3099179116718851145732),(1566,3099300731501647380486),(1568,69822679785519),(1569,1008923424519667808),(1571,123157584019520),(1572,122406174444905658178486278),(1574,56628540252182),(1575,1117018059966947378),(1576,56630687899703),(1577,454903698095996936),(1580,9113790571682171748500),(1583,1002762867102570803308039127044),(1584,109963444289600),(1585,109955995140150),(1586,73752592523262044281241748),(1590,123314344747336098625716290),(1592,1044949476249731217),(1594,418863904819781661),(1595,2080875),(1596,4362444832),(1598,1044962121036144785),(1606,74355948493304302285168775),(1608,4538394495273078022217),(1609,609138438975003871660595593416),(1611,136902620020800),(1612,702640713217089569),(1613,8523309111),(1614,1040449725517078711),(1615,6510092305),(1626,140203236565127),(1629,117111747141780),(1637,7896071221203576725568),(1638,1958015)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f4c2ab89a31095 0x155e15e83090f8a 0x7644668b8b11f5 0x3044421455f84f2) (w 0x5522bfcc1f0092 0x13322c1c9f90d32 0x28bc325878f167e 0x1c4c2c1849d14ae)) (q (w 0xdec5e1823f0dda 0x1fdc1ac80370c6a 0x127647a87c5108a 0x63442083d702a9) (w 0x23d43e2849d102a 0x155c4248037104a 0x2052266cc47093b 0x63433e81ff00da))) (q (q (w 0x2d3c420879f0d36 0x7644d781df17a6 0x1f7409784cd0f8a 0x1fdc01b8825093a) (w 0x159c2ab8849108a 0xe220efc5571092 0x21ba24ec61106d6 0x115c25985710b26)) (q (w 0x127441284b3806e 0x19241f785990ca2 0x155c42486350c96 0x12ca24ec1df1086) (w 0x192c32483ef0ca2 0x155c42481df0c6a 0x119c16880c68967 0x20943088c4305a3)))) (q (q (q (w 0x146424e801b0966 0xbac22386250ca2 0x77c421811510da 0xdc14980b8888f) (w 0xfbc2b681b9145e 0xa4e31a864b0c92 0x111c13b8b8b0585 0x9141f782931082)) (q (w 0x21b432482ef0c96 0x1fdc0aa82bb0fba 0x155c4248635108a 0xa4c0f987c48527) (w 0x63440a85571092 0x110417d4447904a 0x1f7217dc5190ae6 0x111c24ec12f14fa))) (q (q (w 0x1f72223c2930f8a 0x1f12259c12f1136 0x1bd224ec293093a 0x174c1d98afd1936) (w 0x146c2238457093a 0x1f140ef8635108a 0x18d41a544478526 0x174c42286c70e3e)) (q (w 0x1f140ef86350766 0x6fc50c41df8526 0x124c10b856d1422 0x77c2c985910bca) (w 0x111c42088450d82 0x18d41d982790ba6 0x212414987c50fee 0xa4c3e28c9b0aae))))) (q (q (q (q (w 0x18d414987c50966 0xbc412e831a837f 0x1d720efc1550f8a 0x3dc07788250cba) (w 0x16fc19f42938192 0x210c40a8519164e 0x15c40d788410767 0x7ec2ae856d0ace)) (q (w 0x15c41d941fb8402 0x13dc61a43b38ace 0x210a223c6110a66 0x111c28985190a82) (w 0xecc01b882509fe 0x6fc42585571092 0x19c435580668767 0x7c3a9870f0e2a))) (q (q (w 0xa6c63a85e304fa 0xecc0d7829510d6 0x7ec19087f71082 0x21240df884b0fba) (w 0x15b448b40678aae 0x26a42b9884283f7 0xdc412818d102a 0x7ec42080670aba)) (q (w 0x97418d82470496 0x155c42487dd03be 0x7e44254067840a 0xece03381df837e) (w 0x155c424877f1081 0x15944d444479086 0x155c424818d102a 0x2092223c4471086)))) (q (q (q (w 0x212442184471516 0x7e412582470aae 0x7e603381bf1096 0x210c0ea89090fc9) (w 0x7e4033812f0766 0xac01488a880cf 0x7e635e87428057 0x21040c681f31029)) (q (w 0x209415d87c5135e 0x210c0978567006e 0x77e2ab884903be 0x7ce2e585cf0cbd) (w 0x6fc42580190eed 0x15cc43488428033 0x660c688150032 0x8943738c751875))) (q (q (w 0x9f41f782c304c2 0xa5416e886b129a 0x15c400c81af00a2 0x19c28d818d102a) (w 0x77c41288490fba 0xf5c42440198aae 0x210216ec8250aae 0x2aca00cc2dd0032)) (q (w 0x210c4cb8ab10702 0xd4437686e1102a 0x16641f78713031a 0x192c3a981af1082) (w 0xa545c58bc50c92 0x17a42f085e508ba 0x21143fb88250032 0x116200cc5571092)))))) (q (q (q (q (q (w 0x210442182dd9166 0xdc22b856d0ace 0x21240df884b0032 0x2bd419f40198aae) (w 0x16c430e85190e3a 0x15c44208843102a 0x6fc425856d0ace 0x1a4219fc5571092)) (q (w 0x50c003c0df000e 0x1f141c0cb4f098e 0x1fdc105815503a2 0x63440a81bf1096) (w 0x6419f8037104a 0xe021d9c5571092 0xecc42186fd03b2 0x20943fb818d102a))) (q (q (w 0x155c424833f006e 0x131c38c43818032 0x7643cc8a6b169e 0x6fc3fb8c050dfa) (w 0xcfc2ab884900ce 0xece1c088410032 0xbc1598c010ec5 0x1a343498671020e)) (q (w 0x1a017cb4f01be 0x1e01781d70656 0xdcc2bd83ad1029 0x1494289855b0aa6) (w 0x131c014801f03a2 0x1c37e401f8376 0x210c30e85b5003e 0xdc1c088410766)))) (q (q (q (w 0x21143fb8019067e 0x77c3ee81bf1096 0x17fa003c5571092 0x2e840dd85250682) (w 0xac41578a2f05da 0x178422a85e508be 0x1f7442287f70bd2 0x212401b882503be)) (q (w 0x1bf419f848f0aae 0x1cf4153875c8033 0x2f9458e83d1003f 0x2632017c825102a) (w 0x1da41a6806d0a26 0xbe2da861d005e 0x1b439e8b1d1029 0x74461381ff04ca))) (q (q (w 0x802017c1bb005e 0xa9c13288c3168a 0x37e40a8b1d0e7a 0x6d416c81f10559) (w 0x1d8c4ec41f183fa 0x2621c0c26114ae 0xe0410081f100de 0x19f4081884501be)) (q (w 0x1fdc33a868b0cee 0x27e40a482ca8133 0x99452b817b0c72 0xaac154831d0636) (w 0x1c7c35185af0132 0xbc34086710cfa 0x640818105020e 0x212c42287f71086))))) (q (q (q (q (w 0x1f741498067037e 0x212419f803703be 0x1c5a00cc6fd0aae 0x37c2d98b8717de) (w 0x2a043cc8a6b169e 0x1fdc00c8c0503b2 0x1f741498067037e 0x155c424833f03be)) (q (w 0x1c0c37840198dfa 0x178431b817b0996 0x1aec324864f0642 0xe0440e81fd00de) (w 0x19f433b86a30d5a 0x50c42287f70ce2 0x2094420818d102a 0x155c4248b4f006e))) (q (q (w 0x210a017c1df0fba 0x2661b9837b08b2 0x15cc0e88a030a65 0xba06fc20b0a32) (w 0x37c42181d911fe 0x1bf428e83ad0682 0x20940c688150132 0x155c424833f006e)) (q (w 0x6fc42580191082 0x7440ec86d68133 0x205404c806d005e 0x1bf400c8841031a) (w 0x212419f8037104a 0x660df884b0aae 0x30c40dc83ef0585 0xa6c42c849f12ca)))) (q (q (q (w 0x1e03380070032 0x212a00cc9831541 0x12f433c402f89fa 0x1fe2033c1b901aa) (w 0x8c41b840998ae6 0x52631f800e81bf 0x1b4c27284ed001d 0x6a0efc19d02f7)) (q (w 0x3600b800d0026 0x1394009c4ef001d 0x138414c800e802f 0x129c00b41f189ce) (w 0xa4e66587d88463 0x1f0a14cc0071065 0x3a154c7c1006e 0xd045a342cb96aa))) (q (q (w 0x9ae1358508867f 0x3a1b8c4f7001d 0x13cc00743b38142 0x127a223c4fb07a3) (w 0x213224ecc310586 0x13fc007449f8582 0x5d413544b389ee 0xe8a135c7d90eb2)) (q (w 0x98a266c4bb129e 0x12c2131c9510682 0x494346451382ea 0x121e01380db090e) (w 0x14960d785e90529 0x1b022a0c6391225 0x1ccc071867713f2 0x7f40d782868aa7))))))) (q (q (q (q (q (q (w 0x94e0e882530442 0x3e607c89ad0545 0x7162d882df0389 0xf6a151c1170af1) (w 0xb6616c82df8dce 0x178422f80bb0a2d 0x30e42478493003a 0x7641581030d86)) (q (w 0x9e44f48c3b1199 0x86010820087b7 0x1c3c12386e50ce1 0x6c40be82bf041e) (w 0x21ac3c1879703ee 0x33c399894f08e6 0x27cc25d896501ae 0xa6206bc651019f))) (q (q (w 0x252206bc0d709fa 0x145e06b81550ca2 0x13dc1c6871d001d 0x1f1c22c85190b62) (w 0x15c42b687c90f7e 0x145c0aa82a90ace 0xaec3f040d781ae 0x155e09787b88a2f)) (q (w 0x20ca2adc12f0fbd 0xfb4161458389fa 0x1e0c0fb8b471716 0x68c5a341f784f2) (w 0x162638781a38976 0x16be25d89f7024a 0x1dec19a8c030505 0x7643cc8a6b0a2a)))) (q (q (q (w 0x80c00280708507 0x1b9c0ba851f01b2 0x8741908b470c9e 0x49434686850976) (w 0x16bc25d89f70d0e 0x1617682f103ee 0x7f430f81d11111 0x1cec114875b0c32)) (q (w 0x2b9c64f864f02ea 0x3401b80050446 0x7dc25d84fd05d6 0x1606b82ed05e2) (w 0x74441b820b1069 0x36405b82b1091e 0xfb41aa86e30d2a 0x5d42f185e10052))) (q (q (w 0x192c2668b470c9e 0x15c42b685af15ce 0x12ec0fb80050ace 0x35c17682f109fa) (w 0x38c35981a6800b 0x8042b882c880e3 0x2e2c5d0895900e2 0x1acc13c854101c6)) (q (w 0x12ec4fb82a50f76 0x1ac40e0810880e3 0x1c3c38a82bf0cf6 0x253c37385e30c72) (w 0x192c5a381a30c9e 0x49625d89f7043a 0x16602c86e708f1 0x18e428f810903f1))))) (q (q (q (q (w 0x192c5a3864f0bc6 0x1c409284bb13ee 0x1bc0bc850c80e3 0x1aa41aa80cd0752) (w 0x1b3c36a86dd0cea 0x7f410181d705fa 0x2d1c32783ed0452 0x16415287bb043a)) (q (w 0x16610282090976 0x1640da859d1389 0xafa02cc4bb00e2 0x13345a3864f0052) (w 0x15b42b880718976 0xbf2084c059019b 0xfb41aa86db0d9a 0x12ec3288b470c9e))) (q (q (w 0x814104856d0ae2 0x13340148b46824b 0x16408481250347 0x1406b86510912) (w 0x336066803680b3 0xbf43688217091d 0xa40668209040a 0x1ac22b887d0cd6)) (q (w 0x1eec328800500b2 0xb0a002c0d7054a 0x1663258649098a 0x1400380050b05) (w 0x21045bc8298800b 0x15b442180d7902a 0x12092c5670ae2 0x15ec06f400589e2)))) (q (q (q (w 0x198c2da80d307ca 0x13a423d8813089e 0x37e00685670ae2 0x6a0d3c0050635) (w 0x1e45aa41b580e6 0x15040718ba08383 0x27dc15287bb1212 0x4bc3f040e38976)) (q (w 0x82c65a832e83af 0x13f418d806a83fb 0x1aa101c037000a 0x9e45c5420589fa) (w 0x159c28b87c8842f 0x34c20e8148843b 0x1f1c33285f908b2 0x1f7a069c7b90f7e))) (q (q (w 0x1574069830505ba 0x7f43e340d388ae 0x15c400680d30626 0x87427e806b0ada) (w 0x1a22069c203034e 0x2d8c161414981de 0x7d44804229928e 0x1f8409781f59212)) (q (w 0x34c1018567000a 0x140fa42bf834e 0x111a0fac0d30406 0x156c2da836d0b42) (w 0x106c15642dd8ada 0x82c2d881d10712 0x1f7c2fc84b285fb 0x12ec1a082fd0ee6)))))) (q (q (q (q (q (w 0x7d416e806b0cd6 0xa9409281a7057e 0x15b4002800d01a6 0x7f441a40058406) (w 0x34c15282bf09d2 0x15b400281cf01be 0x19ec2c440058406 0x1efa069c4bb13f2)) (q (w 0x5543a7872f0292 0x1e0c343850902ea 0x9944f984bb01a6 0xa6a06fc26104ba) (w 0x1e0c0aa414988e2 0x20cc12e826101a6 0x27cc27e806b0552 0x34a0d3c005006e))) (q (q (w 0x215c0fac25d04c2 0x159c2b6821d1086 0x7da0d3c005034e 0x1acc2a080e30486) (w 0x20da0fbc4bb147a 0x1a1c14181fd89fa 0xdc12e80d3069e 0x1425d8a3d13ee)) (q (w 0x9fc11442038ca2 0x7e210ec5e30bd2 0x250c10e82ad0a82 0x12ec51e89f703b2) (w 0x300c321890683f3 0x7e41a785150506 0x80c0eb81d91286 0x194425d89f703ee)))) (q (q (q (w 0xdc15287bb000a 0x69e0d380370b06 0x1994103852107a1 0x215c3ca81f50fc2) (w 0x1412d85670ada 0x1aa0ebc9970aba 0x28f40fa81d7019a 0x15b409288570976)) (q (w 0x33600281a70ace 0x1e0c06f81550551 0x27cc12e826101a6 0x3c213803c81a7) (w 0x15cc06184f30a0a 0x96c06685b50976 0x14069820481bf 0x2dc0b540d3806e))) (q (q (w 0x5d426681a301b2 0x1b0434785090632 0x28f44fb825d13f2 0x37c03540d98976) (w 0x1406981f701b2 0x111400740df806e 0x180c27c84f30f22 0x1f5c2bd83a71452)) (q (w 0x156c343812f0b6a 0x7dc06c806b01be 0xdc066800501a6 0x126c0a4875480d7) (w 0x1ac2c140d38372 0xbc419406b806e 0x12ec51e8070805f 0x14035856d0ae2))))) (q (q (q (q (w 0x1ac2b8856d01ae 0x2a22002c4f1019a 0x702035c0050ca2 0xa34145801b12ce) (w 0x7426f81ef0d72 0x604226808d154e 0x13dc27f8739001e 0x9ac414800d193e)) (q (w 0x1441288230f82 0x233200ec4fd062e 0x1c64808217090e 0xb2a066c381070d) (w 0x1bb206bc30d00f2 0x142c06684af0816 0x3360ec8c790a12 0x5dc39c807f0f5d))) (q (q (w 0x2dcc0bf8071019a 0x20441f1844504d6 0x13dc27f8c51001e 0x208c00e81d9169e) (w 0x20ac006882909fa 0x1441283170fde 0x1c60dc80b8803b 0x23406489ed02b1)) (q (w 0x64410784b31862 0x12ac213825b04ba 0x1424285831d0642 0x1ce44158651044a) (w 0x314a05cc005193e 0x18bc099882700ca 0x272459340cd8742 0x204403888270416)))) (q (q (q (w 0x3361f18823019a 0x18bc0ac84a10015 0x1e403f81670036 0x33412d8b55015e) (w 0x113404684df15ee 0x5bc08a84ff0966 0x327c39c84fd0172 0x209400e826b028e)) (q (w 0x55400287c1062e 0x14ea005c0050f82 0x6e40db88270972 0x13f44118901042e) (w 0x2c00e80051056 0x7657f801a8017 0x175407f816702ad 0x23455386a7015e))) (q (q (w 0x13dc27f800f089a 0x327c39c81810c32 0x34005826b028e 0x13c40028825062e) (w 0x1e2c292848c8017 0x2bdc03f81910966 0x11641b98cb50aba 0x327c39c831704d6)) (q (w 0x209c5bc882302aa 0x20442b388290ada 0x2be002800b0ae2 0x13dc00784450079) (w 0x157405782e3049e 0xe3465a820b0b6a 0x20442b6882708b2 0x2c2b388290ae2)))))))) (q (q (q (q (q (q (q (w 0x264007403d800a 0x2662da866309c6 0xe3404c803d1049 0x20a4408882708b2) (w 0x2c2b385710ada 0xaec3ec400b800a 0x72201ec0050016 0x4c425940918122)) (q (w 0x199409789af104e 0x159c002800b0fb2 0x208c628881103b2 0x20a401e87c100d6) (w 0x2004413403d800a 0x13fc00785f9135e 0xca431f812f001a 0x2c3ec86650616))) (q (q (w 0x1427e803d0b6a 0x1f6415d80050f82 0x2aca002c0050016 0xfcc604400b8dc2) (w 0x1844208403d8412 0x2be34a86e280d7 0x2d5205cc0f50035 0x3dc59240cd8322)) (q (w 0x1dca06fc51d08c6 0x20c207fc997023e 0x3b4386412593fe 0xecc05840ed81c2) (w 0x3a098c181019a 0x245441041498882 0xcb44a9415789fa 0x33c18d416b84ee)))) (q (q (q (w 0x17444f9868703ea 0x722067c91509fa 0x177c5d441a38446 0x69e4c785ab06ee) (w 0x1d42067c0cf02ad 0xc5c10f41578576 0x7dc08480e28383 0x23543598489042e)) (q (w 0x33e06784bb03a6 0x1d4a071c1390791 0xbd436387151196 0x33c41584fd1062) (w 0x178c13d895310b2 0x13f40678831052e 0x2e2c5e282c28213 0x131c0d682c283a7))) (q (q (w 0x9f451081d1044e 0xbac17781d304ee 0x91443686350c92 0x20ac3998109097e) (w 0x13f406788311022 0x75e4d587d88213 0xfcc370835708ed 0x25345e28713036e)) (q (w 0x82413d8c090d32 0x6de25784bf0c6a 0x33c3e0810903ad 0x12042f6879a8213) (w 0x118c078811702fe 0x17d43ce801a83af 0x120458d84f501f6 0x118c0788117024e))))) (q (q (q (q (w 0xf820ebc1d70c46 0x26bc3e7862712e6 0x634578885313f6 0x34417876503ae) (w 0x7de2b184a283af 0x2420fcc9a3104d 0x3c43b040918b4a 0x816078875e8407)) (q (w 0x814020c4fb0081 0x1dc41a082031216 0x7e2103c049082a 0x304441881f9935e) (w 0x81c07e87b70f42 0x12ac25d84c303ae 0xd6c0488b2681fb 0x1c941be801a8123))) (q (q (w 0x8260c888d2840f 0x3a020c0411081 0x139c33484e107a6 0x212c4d187d4841f) (w 0xaf43e281d91232 0x83c07e80491086 0x210c4858040841f 0x209420a83410092)) (q (w 0x13243ae404189d6 0x11242648c16843b 0x139c33484e1001e 0x83c020821d0956) (w 0x2122020c0fd0956 0x10602080fd09d6 0x1f6407ec4bb0fb9 0x87625d8828841f)))) (q (q (q (w 0x1702112c4bb1061 0x562114c5a1089a 0x3a409b896302a2 0x75a074c00d0306) (w 0x12ac42484bb0986 0x19b40f8415189d6 0x1f7426187508307 0x75e0a882c50082)) (q (w 0x12ac0eb8b51041d 0x75e0208151058a 0x22ec3ef89af178d 0x1040a881d7058a) (w 0x136c269800e8083 0x75e52487ec82a3 0x8820f8c4f5001d 0x341804221801a))) (q (q (w 0xa0e006892884d7 0x1fc2145c00d0ba9 0x342fc42ad801a 0xb2e006869c857f) (w 0x249216ec00d0c31 0x3430f42f5801a 0xc060068a4c85fb 0xc12185c00d18c9)) (q (w 0x341874305801a 0xc3e00686a0861b 0x259a18cc00d1121 0x3412c4329801a) (w 0x956006825484b3 0x1822012c00d0049 0x34394432d801a 0xd3e00687fe865f)))))) (q (q (q (q (q (w 0x1e221aac00d0f5d 0x34129435b801a 0x94e27e8866801b 0x1aa1b6c04111a9) (w 0x26bc429406b81ea 0x94e1b6825286ef 0x120a1b6cb0b105d 0x160424b8b2700fa)) (q (w 0xb940bc8a8c8703 0x2f4c17b86bd0d4a 0x11ac12a42e59762 0xb0442943878f36) (w 0x8b4100438d8f06 0xaf43e3422d83aa 0xea62758840874f 0x2c9406488cd178d))) (q (q (w 0xb14231860d151e 0x2e2c5da82e48767 0x1243f087e304f2 0xb143eb83b30fb2) (w 0xb143f482c5178e 0x5405a8b2485cb 0x118c30684071636 0x13d408b861b0092)) (q (w 0x1d1c4788386802b 0x24fc5db80c91772 0x2354410883112ca 0x45c172861b0092) (w 0x14bc3e44015802a 0x212c2bf87dc816b 0x13f400a82c509d6 0x3c1c08442802b)))) (q (q (q (w 0xb1402484fb09ea 0xaf416287b9002a 0x3c1c085dc85cb 0x12429784fb09ea) (w 0x1f4200ac2e5002a 0x13f415e801511aa 0x88200ac04104a6 0x202c1e4809d0272)) (q (w 0x2841dd8ab50fea 0x20ba020c5b70882 0x108402d409d9182 0x28404b405b91c6) (w 0x94e0c68376812f 0x216c15d8c4d0f9d 0xc8e191893285cb 0x124c2078b8b0f01))) (q (q (w 0x21b417c82f7112a 0xd4c62743b384f2 0x2bbc42d83b310ce 0x20f415d87cf04f2) (w 0x15a44c243c9802a 0x219c15f8b4087a3 0xb943e785390766 0xf2400a883d0576)) (q (w 0x314442d42e58fce 0x122c19b85ea8767 0x26bc31a8279075e 0xcde21988a300de) (w 0x195c17c83391541 0xf2631a88090812 0x18441b58c5904ad 0x8dc04a8c3484af))))) (q (q (q (q (w 0xf2428c861104ae 0xcdc2ae856f10a6 0x228c05284ab097e 0x2a0c3b280f10866) (w 0x314442d89d3105e 0xaec3e7881f10ce 0x10cc2828015107a 0x4ec44f40a5903e)) (q (w 0x8dc00d8c350136 0x3c408183c904ae 0x219c4e9882f0c22 0x1f3c00a883d103e) (w 0x95e42d85730a32 0xdda135c32304d5 0x3a413587cf04ae 0x12fc261876501e2))) (q (q (w 0x62408184ab095e 0x2943a289d3105e 0x1f3c40f886718a2 0x192c00a883d0576) (w 0xdda052c8670c6a 0x2941d9801506a6 0x20f440f82bb0f9e 0x2963f382e5002a)) (q (w 0x1f3c25d8253105d 0x94e31a864b0576 0x20bc3b2853f14fd 0x151a12bc4bb0986) (w 0xb2c19281c90072 0x1fb42908b2704de 0x18f44b284f70192 0x62415d87cf04f2)))) (q (q (q (w 0x6342c084ff0cca 0x13fc12b89af10a6 0xaec3e7825310ce 0xa52052c7e7014a) (w 0x9e40828c9b033e 0x13fc0a88258833f 0x64e0c980f113de 0x94e4338a7d0149)) (q (w 0x26c05cc0e50171 0x12c454386b484af 0x19fa12cc1750982 0x202412c41e983d2) (w 0x29440f886710be 0x16c538848c84d7 0x1e4612426f86e6 0x2d5402087ec85cb))) (q (q (w 0xc8e45781508083 0xbac02082710c62 0x6c04385c710da 0x3c44b982e503d2) (w 0x45413787450eca 0x23dc47882530f9e 0x29418b826b103e 0x5441e850310ce)) (q (w 0x7a65bf882e8083 0x18c41388b5503ad 0x7a20ebc0f10b8e 0xc4413640418082) (w 0x140c19181d684db 0x227a0ebc0a5062e 0xbd4110809b0272 0x75c043808b1016))))))) (q (q (q (q (q (q (w 0x20bc4b982e504da 0x10442d837b110e 0x23dc3a288f1022a 0x20f440f82530f9e) (w 0x1d940528503002a 0x2aec0de404184d6 0x2c7406480e501ea 0x6344298c9f0e8a)) (q (w 0x20240ba854d105e 0x294020886710be 0x4e612987cf022a 0x25cc0788bd70265) (w 0x2dfc0bf8115105e 0x94c3e781390eca 0x23c05940418082 0x6f62208abc8273))) (q (q (w 0x292129cb730149 0x2340eb426b8382 0x327c3a284b305ca 0x1d94135817f12e6) (w 0x75e052804104a6 0x9b60eb8a8d105d 0x7bc1ca890710a5 0x5642f986b907f6)) (q (w 0xb9409b80a3051a 0x20bc22b84bb0266 0x137c5538b9703ae 0x454259808d089a) (w 0x9b40b781770e8a 0x207c129876504d6 0x5441e80a50082 0x22b431c88c682df)))) (q (q (q (w 0x4cc12b80b083df 0x31c2129c115030e 0xd8403d83d9073e 0xe3203dc4511776) (w 0x2344138828303e6 0x5dc3a2807f0262 0x5fc27b8a75151a 0x9ac310816f0626)) (q (w 0x20bc5db87650082 0xcca020c0a503ae 0x21240ce80a5894e 0x62c42441318082) (w 0x4c410f416f8082 0x75e26c8332833b 0x1f9c33681951702 0x23043b2886714fa))) (q (q (w 0x20bc3e780411092 0x67600a883d033a 0x67402084f11091 0x95e2b48bd4843f) (w 0x20f446080a5105d 0x21243b2816f002a 0xa9c3f340a58082 0x2963b280a504d7)) (q (w 0xba4429426d8e8a 0xffc2e781c90a62 0x137c1298083011e 0x87c07280b905ca) (w 0x5741c5881f0ad2 0x10442484530666 0x31c0a083288107 0xb9455383fd08ce))))) (q (q (q (q (w 0x4cc65d83ff0b0a 0xccc041847f029e 0x216c0b7826d08a6 0x45458480411092) (w 0x5441e88c1105e 0x20e10f876510ce 0xccc08f84a910a5 0x207c460882f09ca)) (q (w 0x1d940418015107a 0x2cda041c0411092 0x2740cd86630da6 0x212441e80a50e8a) (w 0x5404187650082 0x214c1b283328107 0x207c03782ff18a6 0x20c15d87e704ca))) (q (q (w 0x23e10f80411092 0x23c04ecadd105d 0x216c00a883d103e 0x14a412a8480811f) (w 0xec402861106b6 0x6540a383cf084a 0xee07882ff08de 0x4544b982e50221)) (q (w 0x1044248083043e 0x216c00a883d013a 0x23e0478745103e 0x15cc28c8ccd1925) (w 0x18942778c5310a6 0x99440f806f011e 0xaec3f380150e8a 0x87c43380411092)))) (q (q (q (w 0x2760b383ba811f 0x137c5cb81990c62 0x87c15d8333011a 0x23c2298083032a) (w 0x20c0eb80411092 0x212427880411092 0x5c459140838082 0x1f9c098836c811b)) (q (w 0x219c3b28745011a 0x1f3c15d826a811b 0x2363b28745011a 0x2e5c3b7838117c1) (w 0x212404683330192 0xb82047c0830082 0x56c2fd80930482 0x2f5c09b80a302b2))) (q (q (w 0x14bc3e7808f0266 0x25d4525866d0fce 0xccc277835d09b2 0x6542278867002a) (w 0x20c0208849011a 0xccc24b8be0811b 0x67408a81330192 0x2340cd808300fe)) (q (w 0x212427880411092 0xb143ef40418082 0x2360c6884c8107 0x23e410818d10a9) (w 0x1f42049c2450f45 0x31443dc40a5857a 0x1040d482c5057a 0x1cb2072c0150e5a)))))) (q (q (q (q (q (w 0x227208fc01510ee 0x76c1e8413197da 0x23d4246845f0262 0x47c00a872d06f6) (w 0xaf405a411f92d2 0x2d602080e50092 0x39405a837b023d 0x1d8a05ac0150e5a)) (q (w 0xbc410b8c131892 0x47e61e81d91212 0x9e45778105020e 0x217443187330263) (w 0x5439680410092 0x2d405280e5016a 0x2a0404140b58082 0xb1415e89a30f72))) (q (q (w 0x2d400a872d0352 0x1dd400d40838082 0x1f244d78bc082b7 0x12441482bd111a) (w 0x10405a86170cc2 0x1f1c427813082cf 0xaf400a872d0e66 0x10404181671346)) (q (w 0x15a425140b5816a 0x47a05ac167016a 0x41c082882b0e66 0x59c13c808315de) (w 0x1cb402080b511ba 0x26bc2c74083802a 0x217205ac041058a 0x41602080490a5e)))) (q (q (q (w 0x41460889af011d 0x1245d940b5816a 0x7dc15e87bc820f 0x20c02080b5020e) (w 0xaf44d787be816b 0x2d44d18b1f102e 0x20e04180410c1a 0x20a446e81d912ad)) (q (w 0x23740fc80410092 0x10416280830fb2 0x1245e0849e8107 0x12ec22b89070082) (w 0x2b7404180150e5a 0x2d600a872d0106 0x213208fc4ef0db1 0x10402481051346))) (q (q (w 0x268c431855e8093 0x124402080e51822 0x1cb404184570bee 0x2152098c733002a) (w 0x124608813109e2 0x5405a829901ca 0x2a0427881048093 0x39405a82990092)) (q (w 0x41c024c0150e5a 0x139400740e58082 0x144420b8449020b 0x12ac04184c91186) (w 0x2d414c80410cd2 0x235405240b5802a 0x10402480b5014b 0x41e4d183a6816b))))) (q (q (q (q (w 0x211c0208049016a 0x12604180e50ad2 0x2d628484350a09 0x20c25d80a50081) (w 0x29604180490592 0x10405282c9020d 0x5439680070092 0x1e0c00340a58106)) (q (w 0x543968083014a 0x1d4408f853c814b 0x1cb40418c971182 0x19a402482c5002a) (w 0x39629780a50082 0x208407282bd0f7d 0x9a2024c0410092 0x65429e83f109b2))) (q (q (w 0x20c0728bb70e9e 0x19a402482bd089e 0x4a072c041014a 0x65429e83f109b2) (w 0x20c22b88d70ece 0x12422780150e5a 0x39402080a50cd2 0x1d6200ac0a509e2)) (q (w 0x20c2020c015019e 0x21b2024c015019e 0x7f442e408383c6 0x212c067883e814b) (w 0x39600a80051062 0x20a2083c9490f85 0xd2a08fc015019e 0x21ca098c635145a)))) (q (q (q (w 0x1f020b3c6ef078e 0x1e1c100416f819e 0x1f6a0b8c63513fa 0x218a0ccc7e909fa) (w 0xd2a0cec83909fa 0x6a631a8bab0b22 0x18d4161856b0189 0x253429182ae818b)) (q (w 0x8e20e4c27905ee 0x6ac20c41d78b56 0x11844668901009a 0x1baa026c2f31686) (w 0xdec11f835906be 0x6ae00a85651786 0x10b425f80a70755 0x7de2d487f8814f))) (q (q (w 0x7e631a842f0919 0x1a434681710cf5 0x9f40148c3b01b6 0x253414a829b0eaa) (w 0x5c600a85710372 0x4c40bc806f0351 0x310435e86a50e2e 0x15c40dc894d12d6)) (q (w 0x1e1c0fd41a9802a 0x7ee31a801513fa 0x542b881b713f1 0x1a940378178836f) (w 0x8543c086bd12b6 0x17c44b58aa1036e 0x542b880370e66 0x164447083aa83fb))))))))) (q (q (q (q (q (q (q (q (w 0x12dc1c483f30682 0x4a446a859907de 0xbbc1f780c4843f 0x21b409488d5048a) (w 0x906276862e8473 0xdc2f881b70d89 0x22b2129c0150ae2 0x1e3c01e806f045a)) (q (w 0xf600a8571047e 0xf40dc894d0031 0xd6411f86ed04a6 0x542b880371786) (w 0x2a7c1da401986f6 0xdec00a80371566 0x29c01ec6c70dc6 0xdec00a85710e66))) (q (q (w 0x10640ed8984845b 0x30c44fc894d0986 0x76e00a8571006e 0xfcc389840b0015) (w 0x30241f38a9f0d32 0x542b8803713f2 0x7e400c400b86f6 0x151418d401986f6)) (q (w 0x16cc648423f84ba 0xf141f3871f0c96 0x15c4005803d0d8e 0x2e00c837b002a) (w 0x26c45e2834d17d1 0x20d2005c00b1216 0x288201ec85509fa 0x33c408425385ea)))) (q (q (q (w 0x2d343294269802a 0x204a0eac5ad03aa 0x13f43ad426b9192 0x14418426d8ece) (w 0xabe25f8c6c84df 0x5a15ec6150c95 0x63c3ed4017860e 0x10144a68082831f)) (q (w 0x1272041c1b903f6 0xfbc03841fb90b2 0x542b683030936 0x8c60c4823080e3) (w 0x34e00a856d01a5 0x8f204cc4ed0131 0x9e414b8295004e 0x8f614287c0804f))) (q (q (w 0x36a0f8c4fb03e1 0x402382cf015e 0x62c0bd4001816e 0x69400a40478cc6) (w 0x327c1eb873e815f 0x63452f80b90d12 0x17a05bc463002a 0x2b7c3cd8cbb02ca)) (q (w 0x2c6c27a800f080e 0x17e313811d08c6 0x2b7c1ce816b1676 0x189c08e84631636) (w 0x3ec36540b7816e 0x23c206dc2a512e6 0x96c48f416592d6 0x7442a5854f0402))))) (q (q (q (q (w 0x48c1108169056e 0x4740f28627051e 0xa8c4b587268247 0x4cc03281230d96) (w 0x19bc06d8c9f02ca 0x2e427a800f1976 0x13f431480b70256 0x2c6c56f8015054a)) (q (w 0x2bc313811d08c6 0x7440b58294816f 0x163c3f081b90ef6 0x11bc00a83a1147e) (w 0x4743138adf06e6 0x78c0254123815e 0xf8c06488591862 0x7540d38a8f00be))) (q (q (w 0xa944f987330fc2 0x48c3eb80af002a 0x36c268404b816e 0x2dc025812b09ea) (w 0x47431384631636 0xf7418c404b815e 0x5fc1be872500bf 0x1ce205bc11d054a)) (q (w 0x10ac393412385a6 0x161c256850b0dda 0x2dc64c8c370246 0x27cc08e8733163a) (w 0x24a091c1f107c6 0x1ccc1978093808a 0x32442c81f113e6 0x232c1c088268257)))) (q (q (q (w 0x48c06484fd122a 0x59602580af03e2 0x2a741de8c990df1 0x48c0958101007e) (w 0xe3c64e830f03e2 0x12c05781650e92 0x1d440b98954807f 0x47458e80b70e62)) (q (w 0x297c22a83a28203 0x48e06481f1065e 0x11543ef88930701 0x48c3a8867300ce) (w 0x1f640f881010192 0x2bc08e84fd007e 0x2bfc02f403f8096 0x42449f87390436))) (q (q (w 0x9a4067811d054a 0x1ccc12c405f802a 0x2bdc42c809280cf 0x19c020805f0192) (w 0xfc06782690fb2 0x2bc4f987330096 0xf5c1d4403f802a 0x12e00a818d0083)) (q (w 0x47458e80b7003d 0x1ccc0498920803f 0x17e064885913e6 0x7c02f8bb70eb9) (w 0x1f74057804b104a 0x2c6c06d401f807e 0x189c27a846300a6 0x181c13a831a8097)))))) (q (q (q (q (q (w 0x15439e849904ca 0x189c0048aff00ae 0x14e08e817f0266 0x14d40e885a304a5) (w 0x99401a80330402 0x180c39e80811082 0xe1c5ee85f30c0e 0x205431388430f36)) (q (w 0x4740bf813300ca 0x21042b9836880cf 0xdcc18c877d0066 0x5458d84990146) (w 0x19431384f5054a 0x24e08e817f0266 0xcc18a85071081 0x180c2358319006a))) (q (q (w 0x14c03380930be6 0x5fc099804b104a 0x1f74057811d054a 0x14e01f801f102a) (w 0x51459286110081 0xeba020c01508c6 0x22b403483791456 0x178c25a82451826)) (q (w 0x23b461888590686 0x209406a84311302 0x1ccc029875d0082 0x7c40a87dd13e6) (w 0x2edc412401f807e 0x91460980451886 0x7c064805f0eba 0x27cc399803f0fba)))) (q (q (q (w 0x20c409288ec803f 0x4cc02580e4807f 0x122408e817f016e 0x9b2020c0af003e) (w 0x13f4425804116e6 0x10600f84890332 0x3c03a83910e8d 0x3c427d80491062)) (q (w 0x12e27a84fd01da 0xc7419082431825 0x27cc39980b9008a 0x9b40ba803f0192) (w 0x212c02080c90096 0x13f4244801f0332 0x1543d5401f89d6 0xfe00a805700ee))) (q (q (w 0x118c1cc808d132d 0x46c00a85670ada 0x1f43a4801a8083 0x157401f8b3c808b) (w 0x541c08794807f 0x1141c788b48097 0x13f40f8803f0096 0xb043b9403f8aba)) (q (w 0x542b888110aba 0x1142758814808b 0x30c27a800f01fe 0x15c401f89970ee6) (w 0x1c7200fc015003e 0x45c0f888930be6 0x2c7404a40458a32 0x14fc19e80f1001e))))) (q (q (q (q (w 0x12c4b587cc8097 0x13ec08b801f031a 0x19cc359876a80a7 0x26bc413875f1852) (w 0x7c202fc73303b2 0x209a033c4fd0702 0x1d613c82cd02c6 0xc9c1dc840102bd)) (q (w 0x16a422283f70bae 0x17f4550800f04a2 0x4f406382cb09ea 0xdf400d846b026e) (w 0x4cc392806709f6 0x1f608b801f0312 0x32403e805f0ec1 0x14c2e9896b00ea))) (q (q (w 0x14e03383a10912 0xc5c02980830f8d 0x1f540338a09003e 0x19c01e405380ce) (w 0x12240298107135e 0x21041d1882680a7 0x32422a8a3f120a 0x15dc00f81890266)) (q (w 0x45c449830f116a 0x17e0f8838f0e92 0x1f143e087a108e9 0xc3c09980c900be) (w 0x1d244498a3f08aa 0x7c0c4811700a6 0x20a45db876080a7 0xaec275805280bf)))) (q (q (q (w 0xb0a01fc01f007e 0xabc007892f07c6 0xbdc36384fb09ea 0x2f4c4d7898f0b1a) (w 0x5410b873303b2 0x5e2029c6351882 0x18b40988341134e 0x1af42f686a90e2e)) (q (w 0x80c0db879b0d8a 0x25ac029881910ae 0x85c01f83170e66 0x7c0c481171882) (w 0x112a033c46308de 0xf8c308847d0586 0x13d40a28841186a 0x26bc17b84eb09f6))) (q (q (w 0x118c620821717a6 0x13ac421407580ce 0x47a033c06700ea 0x75a029c03f00a6) (w 0x514550882507c6 0x163417b86c709d6 0x1ccc0ec8bd3135e 0x1d66208015042e)) (q (w 0x1d4421818300bd 0x14e00f806700a6 0x13d40728c351671 0xfc24484eb09f6) (w 0x122402989af007a 0x5bc00a405384f2 0x60c3a7405f807e 0x1f0402f8bb70f8a))))))) (q (q (q (q (q (q (w 0x13ec0074067803e 0x1e6c2f680a9164a 0x1f444b5874f01e2 0x45c01f805309fa) (w 0x1d6231801f0312 0x1d403ec4eb0f89 0x14e029806700a6 0x54400d80e90101)) (q (w 0x6a44f8406781f6 0x7c18b896b0ebe 0x1d44d7803c80eb 0x2c9463b861100ce) (w 0x2c6c56f8133001e 0x85c08b818909ea 0x13f401f801f0912 0x49c05c86230a72))) (q (q (w 0x1f4a01ec05308c6 0x2c6c0078b250c22 0xf408b84f509d6 0x188c23181270172) (w 0x4d41ab403d80a6 0x59c0bc8003134e 0x1aa438b85eb0262 0x1b1435e86df0de6)) (q (w 0x1ccc0db81a90d82 0x9e402985390912 0x33c4158c4104d2 0x18d410b801f062e) (w 0xfc01e804912d6 0x2092001c01509fa 0x65c39e404989d6 0x119203ac06500de)))) (q (q (q (w 0x21b417b80750d06 0x85c00f873307c6 0x1d7401f8815108a 0x13f44258c41176e) (w 0xf40018049028a 0x19c099400389d6 0x13d427d812701e2 0x17c4b584630e9e)) (q (w 0xc3e88053007e 0x7c0c4811709fa 0x7c15d800300fa 0x8dc0608c348007) (w 0x10403586110036 0x1dcc06185190aba 0xfc00a8003132e 0x60c1648814807b))) (q (q (w 0x204400f8b0b0eae 0xc2b8803f007a 0xc2b88c63002a 0x5400f8317007e) (w 0x7e11882988007 0x164c02788b7055d 0x17a413e887b091a 0x4a405d82ef03a6)) (q (w 0x17c431a886d11aa 0x14461d403d8e66 0xa6c2f4827d069a 0xfe0dc8bc50eaa) (w 0x167c0be83e90761 0x1ccc34182af125e 0x1bc0bc82148083 0x1b1c354870f0082))))) (q (q (q (q (w 0x1ccc0db86c50cf6 0x724618404192d6 0xc0c6874c8093 0x85c4d78040809f) (w 0x11bc02788131882 0xc3d480031072 0x164415c4041862e 0x131c1558c390926)) (q (w 0xcac36088cd0cee 0x25ac4368a230092 0x27a410b87331882 0x14fc007404f84f2) (w 0x1412028c4ff09ee 0x1a0438a859f07d2 0x130c3f580cb01a2 0x1ccc4d78027119a))) (q (q (w 0x10413c89e9042e 0x99a00fc01f08de 0x1b9c34183b1015a 0xf6c22e802b00da) (w 0x1bcc20685eb119a 0x9e402486c10d8e 0x85c0d586351882 0x81400b402b8e66)) (q (w 0x7c0574041831a 0x12bc0f0401f8006 0x7f40fc82270c96 0x17c431a87330032) (w 0x14c04187bc80a7 0x2bc18b82990176 0xc00f87c30f96 0x17e05782310c6a)))) (q (q (q (w 0x76c2f48b8b0459 0x21a4033c3d10492 0x1f0c3e583830676 0xd4c3e487bd0532) (w 0x63402f87d10006 0x1c2035c01f0f8e 0xc00f87c308de 0x130c24d407580d6)) (q (w 0xa640358075007e 0x7c00187c308de 0x17c3e8866503be 0x20fa00fc01f015e) (w 0x17e0028823122a 0x54001801f0532 0xdc027883080d7 0xaa4002829900d6))) (q (q (w 0x13e00a8003003e 0x107c154804d031d 0x5400f8005009e 0x7dc550404d8006) (w 0x1db42778581086e 0x54002841f1022 0x72a035c66d0006 0x32c46a85370296)) (q (w 0x1ac01588cd1202 0x9e44f48733104e 0xdc53e88b11056 0x1420f82a9009a) (w 0x18a400f8003009e 0x1b4341402b802a 0xaa44d7802a809b 0x7e00a8003003e)))))) (q (q (q (q (q (w 0xcf2015c2bb0fb5 0xf2c027c3610876 0x644078807f0266 0x1b9c0348c3a80db) (w 0x74c130852704fa 0x6dc25f81fb0586 0x1ccc12288d50252 0x54461a822880d3)) (q (w 0x1d627f84f70966 0x11bc28d8069107e 0x327c39d806d1026 0x1a600f80030eb6) (w 0x5c40e886b9107d 0x9dc13e859d035a 0x2f14181894d069a 0x1a441a81b90eaa))) (q (q (w 0x1cec0368813022a 0x7c399846f193e 0x17c001875b1072 0x7c0158003002a) (w 0x8ba02fc0030532 0x18440a7848109de 0x52034c4d701e2 0x1a441a406d87ae)) (q (w 0xc02f875b00da 0x7ec2e6852680d3 0x34c3ad819500b2 0x21b417781150c6a) (w 0x208c46a84c5048a 0x107c00f82bb0fb6 0x54034800500be 0x17e5b980598006)))) (q (q (q (w 0x1394064814f14b5 0x91426581fb09de 0xa6402c851b11aa 0x1b4a034c00300be) (w 0x20fc33181210336 0x164153873b00d2 0x17e001805f0532 0x5402f83d71069)) (q (w 0xac00f405f8006 0x208a015c05f0006 0xc02c802b176e 0xbd407182208057) (w 0x16605084410776 0x17e1f583f5001d 0x21c17a816d0035 0x25cc09d85c70116))) (q (q (w 0x18440548c3480d3 0x135c21f803a80db 0x634038873e8077 0xac64f80370742) (w 0xfe43184081802a 0x2e4c11d85a10426 0x3c40a88c351712 0x23c427b84ff0c22)) (q (w 0x20439b803f0e7e 0x327c01b87270e8e 0xa940018299007a 0xac18b89f3003e) (w 0x1a42804081802a 0x234414881b480d3 0x1a422080590142 0x3c4001811512e6))))) (q (q (q (q (w 0x423640598322 0x2c0fd82610dce 0xdec43b823f014e 0x1ccc01b801f054a) (w 0x162000c0150056 0x166040801f00ea 0x43c08c804f0e09 0x1c440b807f0266)) (q (w 0x540158037003e 0x562034c19101e2 0x136c2268631013a 0xfc42a82c70966) (w 0x3c40c8805900d2 0xc14c803d006e 0xc5c4f9801f054a 0x16604080150056))) (q (q (w 0x1d5c00083530ec1 0x1643b3851b031a 0xa940018299007a 0x601589f3003e) (w 0xac01b803f00e1 0x43af4069802a 0x1d02000c06900b2 0x97439b800b0ef2)) (q (w 0xadc175831b04ca 0x8cc02b80550446 0xec2fd86070222 0x30d4240834f0036) (w 0x135c29480a906d6 0x1ccc078819505fe 0xac18b89f3003e 0x18440c68001002a)))) (q (q (q (w 0x2c11c87668077 0x8040d88247008e 0x994619806f0636 0x5401589f30e66) (w 0x63401d87570002 0x156331817a8017 0x1d8427784e50ae9 0x1d9c09480190b32)) (q (w 0x1d5c00589cf00aa 0x1ccc0c686110076 0x2e000802b13e6 0x11c42a80190471) (w 0x8cc1118041102e 0x81418b89f30e66 0x1d7c26b82ff032a 0x5401583d70016))) (q (q (w 0xb1c0c2403b8002 0x91451283ef0586 0x15442a812911aa 0x8140ca84d70076) (w 0xf5c18b800b0ebe 0x442000c0150002 0x6c2fd8607191a 0xdac2948481069e)) (q (w 0xbfc07880150c22 0x318400f400b89ae 0x2ec029403b831a 0xac00f82a50c6a) (w 0x104333801e8083 0x21a403383828083 0x145a029c02b10ee 0x7c001804106a6)))))))) (q (q (q (q (q (w 0x7c357851b00a6 0xc14c80010076 0x1dc00d403b831a 0x4544b9837d0266) (w 0xaec0bf80f10fae 0x97c0f04041803e 0x228c629892d1756 0x269c219806f068a)) (q (w 0x7c15287310fbe 0x7a029c02b1412 0x10402980598576 0x13c39a40418002) (w 0x3c43eb807f0266 0x13e00f82bb0322 0xac01b803f0fbd 0x104027803f802a))) (q (q (w 0x400182990076 0x400f815700b2 0x3c400b87d68077 0x401d801f0576) (w 0x13b443687e8802f 0x3c4005806d05d6 0xec00f82bb05fe 0xaec00b803f0002)) (q (w 0x1d42005c001003e 0x2c000803b0462 0x163a005cb730003 0xdc00f80710576) (w 0xa6400580150056 0xd5c106400b8006 0x32c13d8681178a 0x165c45686df01a2)))) (q (q (q (w 0x2a1c12e83cd0de2 0x27cc19084c118f2 0xdc399851302ea 0xac00182990002) (w 0x8b200bc00b002a 0xd443f0837b0a86 0x27e415e89f30016 0x231c2ef87eb0b32)) (q (w 0x126c3ef886b035e 0x400182990986 0x7c15d80170056 0x31e451882c28017) (w 0x91426581fb029a 0x23a00bc12911aa 0xaec2c78017008e 0x400584a3006e))) (q (q (w 0xee00f80150056 0x168423e86030425 0x18440078c3509aa 0x215422984e509de) (w 0x128c00b82a70e8e 0x15201fc0010016 0x11c01f40418336 0x68c1a8403f8016)) (q (w 0x1a7c11887e1043e 0x6446a85990956 0x128c01d87330252 0xac00089f30016) (w 0x2ce2000c611007e 0x21a41d685e90682 0x13e015803b06f6 0xfc00f80010ccd))))) (q (q (q (w 0x411887de8003 0x601f800b0946 0x1f84398806f009d 0x198c0ef404f8076) (w 0x1f7c120804e80a7 0xfc000804100a6 0x128c01d83a10006 0x2f0c4c140018016)) (q (w 0xf414c400b8ac2 0x20c400f82a50006 0xdc000882b000a 0x10da01dc0150056) (w 0x113c277809109ca 0x12ac32485991022 0x1441886350c96 0x54214802b006e))) (q (q (w 0xf601d80030002 0x88c11381d10601 0x6423d82390ae6 0x1ccc28d8017007a) (w 0x20c408a882b0006 0x401d801f000a 0x5e00a802b006e 0xa42f4827d18bd)) (q (w 0x2f1414d894d0d8a 0x1ccc0dc84050eaa 0x1441882451056 0x5401580370002) (w 0x33 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14295040053),(1,1761333),(2,17114497145),(3,15033172055),(5,2576121065840441953229850540458028),(6,4949380888375986761804326619217968),(7,14631420108),(8,1040448625401323585),(9,15101280460),(10,983093),(11,125901061234741),(12,57181383172149),(13,9798992004),(14,707146515156705412),(15,12214665269),(16,57177826181125),(17,11953868503918762827785),(18,66498779175494311507755060),(19,391859350761021468),(21,6980026421),(22,139649050722388),(23,123153758814294),(24,1098996520873697413),(27,66527433515093),(34,127008962699465),(35,17114603733),(36,4685851329530209673244),(37,7859240827437379199126),(38,572014332582895621),(40,140202028376221),(45,628941247698978891769859801238),(46,38387305919400151960002577),(47,64382900799802073301549201),(48,74357719601440902302056625),(49,2150098844812753009199468085657604),(53,69219305162639919062515765),(61,554661822990418030512663740549),(62,118209714585654),(66,9445777915210573406300),(71,1144031411797000264),(72,584376917663376681140766351413),(75,515045625780875495203341926532),(76,140203236565217),(79,990909030104014900),(81,945856537599049875),(82,126452293746774),(84,1098998719897116820),(85,7637744768020833730696),(90,101553347930353202100764737),(92,14295408774),(93,8188076109),(95,1148554258851397752),(97,127008962699471),(98,11602018589779279333436335587578429974671150923820),(102,923334691171475592),(107,631415312986687513696110944308),(108,3579051192005798821937),(110,8449568138800999211060),(111,118211795853364),(115,118208037281844),(117,959351393092788276),(119,10537312308),(121,74960485185574416478699653),(123,14295408692),(124,604181237028121879175312220212),(125,981901830580838533),(126,1008911875889078336),(130,15101182156),(131,100064014549046),(134,1237124),(136,1013427024684040328),(148,1040492),(151,1581108),(156,62871706577759590912499848),(159,8080498149338322731155),(161,47833655205895),(162,14430077024),(164,119860794851473),(167,1031448024021835924),(168,121510330744989),(169,572017632728326199),(170,1499188),(173,73752887671166672938516612),(174,123709353992325),(198,15369674953),(199,8301998720045908934720),(201,1148535015921385629),(204,105561572687936),(206,8456593494),(207,38387305874351510430007319),(208,7859159749997756579892),(217,127008962355252),(218,80274080735364),(222,62569438229367236443996305),(223,123153825923159),(224,136351656190005),(225,95118829854772),(226,8449410521610939695156),(227,125905155432500),(230,125355869642884),(231,123703179010133),(233,4021732513529756794926),(238,4685941425715099918383),(244,1144050659022012513),(245,77078245412926886963200178),(246,126456052433063),(247,2150175605558407404426252838600733),(249,9408965512754282086577),(250,3911160156921180725297),(258,1026937823028871196),(259,64987179116066211489808530),(260,905309846831792273),(261,140203236565158),(263,1008922877649199168),(264,4827787959671204712251981032923318),(267,3691421741),(269,86321730297989),(270,1035944469373657181),(272,12483674284),(274,1144030862041161821),(277,882795697455374469),(280,15101239489),(283,73753035317191153525227573),(284,2576165633193566953299840564994092),(286,7822239195717184176181),(288,9408879935014976536776),(294,110621361538171436483928110),(298,7785233146720233341073),(299,463910897484955656),(305,1044961018637942869),(309,109959619199048),(310,85770363387932),(311,116556689252436),(313,1130524467044843668),(320,172883549220882921580418994889439752601644),(321,140204578291884),(322,436896998315442229),(323,9002853371271070253108),(324,12013690932),(325,103915527053364),(329,7896161332229927927872),(332,15034138720),(334,12013838388),(335,12684927028),(336,11074183220),(339,4362313745),(340,7896161326732369788982),(342,108314177495172),(346,314470321470447075263718572076),(351,1148544912331448513),(352,1044961014141591605),(356,436895897931407413),(360,5152341179579666578956135802503315),(362,1112493574183149725),(363,981896881167261750),(364,144297005404615267822745345146314331357202),(365,106115556941876),(366,1148515222295814196),(367,3837337145231448342533),(369,100067236438150),(370,1116972981668618360),(371,7951016556957226502676187510800430),(381,633899657833711636950239592593),(382,1148513574035103796),(383,123709353918621),(386,1148545463832027319),(387,1013427027905683604),(388,2039860),(389,9003002016999761248404),(390,17114325164),(404,12483698833),(405,5838921747),(406,990909025003536436),(408,2576168107259887873275469148864584),(410,56631627194406),(412,33551455035463848864268334),(415,13221240917),(419,67074571878445),(425,1148544913942167752),(426,77076695566629534834950196),(428,69825901289551),(433,125909182521477),(439,1026932878649892996),(440,17114448076),(442,4949452701289053853503239628644425),(446,905311496569012357),(450,42207532655818064186526375102639046791),(452,1099008066954502340),(457,8560329705973458854023),(458,1099005318041018564),(461,963883583378350214),(466,1013427027905683508),(475,1044961022799355956),(479,314468810054886609800927920156),(480,14026547292),(485,100615448461398),(490,963850594338021462),(495,53330676531217),(514,8523653165),(521,172883549220882921580418994887790216724524),(527,9371959417022582866041),(532,8301998720048258031644),(539,68010121097625910757654649),(564,74357940935341591244456059),(573,8486515701484524347494),(575,120960574849172),(586,1941596),(587,125907840344200),(594,110511053152272),(601,2089164),(615,123709756710964),(622,74357719596926305678991495),(623,114358941220999),(654,16443416628),(660,1099002018432000147),(661,819740900598489142),(662,1031442526463107124),(663,69823350890549),(671,117111747322013),(676,117108525670452),(678,8523522077),(681,262471096758536963352227266564),(682,1071984270166769830),(683,100059853537332),(684,1026937826451808308),(685,125351036977204),(700,82473305383045),(702,932333093527847048),(710,66527634972710),(711,864746109674258496),(714,745557),(723,130307430383788),(728,16443547700),(737,9076838540037728886919),(745,69822679785517),(755,436895897998598161),(759,120960574963764),(760,1040431),(768,118211795779636),(775,4624934147632914851794180778467380),(777,990910129816969268),(791,9408879935014238273736),(797,117111142899764),(800,1031442525657587809),(810,1099005318040232005),(812,9445804950009255952588),(813,38387305941923099174387784),(821,53332153114692),(826,1769950938648330244),(830,1823994134176776196),(831,7305658333200229924999),(836,118210990080145),(847,125908847075461),(857,46732935602181),(859,572010483352526865),(862,1769972931565568044),(865,954863736451006548),(866,1819512527466643500),(867,1842030525603495980),(868,262472305868950137102397882384),(884,8560329651539981819926),(891,9150598488138068492316),(893,3318097),(918,14362280022),(921,67),(933,1031441423663267973),(951,127008694149255),(953,125357748330601),(960,4095636594410358423596),(962,981897982155620454),(969,7859020123015071555636),(970,126459139006569),(972,60480052568119),(976,954863183070994486),(978,7896161326732369723446),(979,117653515976756),(980,117656200593472),(982,1116971880478941249),(985,105557411676212),(989,1491011),(990,959366782899519542),(1021,9150598488138068394000),(1022,391858251249393671),(1025,549505681905721421),(1027,9371972920119111884869),(1031,1099005318040944749),(1053,1099005318041018569),(1074,77380661339775981498007756),(1078,1040446),(1080,59379802611780),(1082,108313439240333),(1088,10134519894),(1095,123705125666952),(1097,1040449725517078678),(1105,6510305360),(1109,1143996227424780340),(1112,9150598488138068787264),(1123,8188076061),(1128,936844940499099784),(1130,1040476),(1132,136903425425460),(1135,571992890495352870),(1140,7416370328338242347144),(1144,10804756496),(1146,69825901109303),(1147,53331213426705),(1148,544992183452041224),(1150,941361730507317316),(1155,454914145604223049),(1161,8188076117),(1175,8523710556),(1181,4686022489957093351468),(1183,436899746289295377),(1192,6174711876),(1197,3837359664329499680776),(1199,8560320698775009263749),(1205,8523620381),(1213,140201424322624),(1220,7010550964266418225297),(1223,69827176489039),(1227,126457259958377),(1228,9076843046387410083975),(1235,468427692459982865),(1246,8523726910),(1268,47832447205383),(1276,753723),(1282,69822948237350),(1297,1040491),(1298,8523358267),(1303,8188108845),(1317,136349576364152),(1325,981902380337037398),(1326,35738087776288),(1329,9150598491985956544632),(1330,468430992873914404),(1333,56631627472951),(1338,1117012568382709880),(1339,73752887671172173986431108),(1342,8523358263),(1344,463926292795433015),(1345,6509797393),(1351,118211191767104),(1357,468430989786742820),(1360,1040494),(1366,10134519862),(1381,8560320698775009042565),(1389,1099008066954502308),(1390,56630687998025),(1402,1108012517094449353),(1403,86321663098964),(1407,86321596080263),(1408,53332488495121),(1412,1810559),(1417,1013431426018943123),(1422,110510986133649),(1440,140204377211000),(1447,47832447107091),(1450,7563957791726800871560),(1451,8560329696078257004680),(1455,1182081069770091215976833608105109136569597956),(1461,139648111247486),(1465,6510092317),(1466,468427692459999249),(1474,53331213131793),(1480,7268562156127181676614),(1481,1022438075987951764),(1494,105563250786368),(1499,5704687645),(1505,56630956449865),(1522,127007486189734),(1529,4685941425713019625527),(1538,544992186539368455),(1541,14905541226988472623148),(1543,1076487319165960318),(1559,932341890627543176),(1562,1031444175731146949),(1568,69822679785519),(1576,56630687899703),(1592,1044949476249731217),(1596,4362444832),(1598,1044962121036144785),(1613,8523309111),(1615,6510092305),(1626,140203236565127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x400c8017104d 0x5e00a802b006e 0xc00f82bb0525 0x600a8001002e) (w 0xc409818d1069 0x54000856d0ae2 0x11bc01387be802f 0x15c40c6801712d6)) (q (w 0x154200cc0150002 0x64312811500b6 0x16a43ab82eb02fe 0x1944550896b10da) (w 0x15c4281855d0006 0x540c689970a32 0xd4c04740198002 0xc0c689970032))) (q (q (w 0x54000856d0ae2 0x1e04204804a8033 0x85c02481030b1e 0x159c2ae86e914fa) (w 0x2a843b9879508de 0x5c4b5875f0be2 0x42b680190ae2 0x442c74017802a)) (q (w 0x11bc00b87bd0576 0x1e543b9856d0ae2 0x5e00080150032 0x7e00a86290381) (w 0x7c2c782bf0965 0x5c047877308de 0x643ca85710ada 0x4ca00fc001002a)))) (q (q (q (w 0x31c40c88361055a 0x81439f807f08a2 0x163c5b98c9f0ebe 0x5c047801f060a) (w 0x157400c87730f2a 0x42b6857108de 0x8c42c74017802a 0x90400cc08f0a5e)) (q (w 0x15c4237818d132e 0xa6400a80010ada 0x219200fc003002e 0x2e418380190cc6) (w 0x1dcc3ca876f089e 0x15c4237855d003e 0xa6400a80010ada 0xb4200cc003002e))) (q (q (w 0x2664565801b051a 0x904308855d0266 0x6344cb86250a32 0x62c00c87bd022a) (w 0x54000856d0ae2 0x7e00180170532 0x8dc27784e51869 0x265c28c801f01ea)) (q (w 0xa642ae818d0c22 0x5400080170006 0x1dcc0088794802f 0x1ef415d858f002e) (w 0x15b42b8846f0032 0x154a008c0150002 0x174c35985f113d2 0x217442b821d04f2))))) (q (q (q (q (w 0x159c3e48829106e 0x5400880050002 0xb243e140178006 0x4400085711046) (w 0x24200cc003002a 0x1ba200fc5a1088a 0x288c11e8c41033e 0x5c00880010aba)) (q (w 0xb243e840178032 0x42b880171062 0x5e00a8011000a 0x63c45881cf00d5) (w 0xa643d2841f0a5e 0x15c40018629002e 0x5400880050002 0x208422b865a802f))) (q (q (w 0x15c440988111036 0x4400280010ace 0x154a00cc003002a 0x1ff414c85f10976) (w 0x115c0e786b30ba6 0x213c41a88550f8e 0x42b68017104e 0xc00a8011000a)) (q (w 0x15741608822802f 0x9e00180110002 0x163c3248a2503a5 0xdcc24685e90576) (w 0x189405d85a90aa2 0x18d42f88aa10a32 0x15c42ae88311052 0x5c00085670ada)))) (q (q (q (w 0x9c00a8011000a 0x9e000855d0582 0x4fc2f9883b14b5 0x189457a80e10146) (w 0xe4c1b1801b0796 0x11ec00c80170a32 0x159c00880270532 0xc000855d002a)) (q (w 0xa45db84288053 0xc01382991046 0x10da014c0150022 0x2bdc589813f003e) (w 0x6c361862515ea 0xe4c01481cf06c6 0x11ec00c80170a32 0xc00880270532))) (q (q (w 0x42ae80150ace 0x10a415387fa803f 0x5c15d88b1003e 0xa6400880150c52) (w 0x41200fc003004e 0x2bd400f807f092e 0xa6423d85190c4a 0x440008567004e)) (q (w 0x5c00c8003002a 0x73c14282988033 0xa9400c8827106a 0x42b68011002e) (w 0xc24000c0150006 0x98401086748007 0x2f408582810d2e 0x237c159837f04fe)))))) (q (q (q (q (q (w 0x16ac0ec8bf30b5a 0xbcc2b8873302a6 0x5600081548023 0x2a3a00bc1550f9d) (w 0x453e87db01be 0x7e00087928033 0xca42aa800d05a9 0xbec617839704b6)) (q (w 0x6cc2d8805f0846 0x1552006c0010ae6 0xdd419c402191fa 0x2ec46a84ab095e) (w 0x21b45508c5105f2 0x29f43f3858f0ae2 0x1eec23785b10a36 0x407b8635054a))) (q (q (w 0xa62678012804f 0xae00080f7029e 0x4bc00c8027037e 0x743a340198002) (w 0x3dc27e852d01ce 0x3340a4401d8002 0x7c1ea802786aa 0x13dc16e80d71102)) (q (w 0x3dc00e883f0e76 0x9b464f800102fe 0x4097819916e6 0xa60008028803b) (w 0x3dc00e802f029e 0x1cc013401d8002 0x35c086801f0036 0x13dc0bf80f705ba)))) (q (q (q (w 0x327c39b40278002 0x2dcc3ab803b804e 0x4097818d0fae 0xf600c851b011e) (w 0x217464f80270e81 0x79c010403f8ec2 0x7c2dc801b0bb6 0x43419482210682)) (q (w 0x1d1c4af82870a66 0x11bc2d8802d0cde 0x6cc28c812f01ee 0xd4c3b380010ae6) (w 0x2dcc628803f193e 0x742818489031a 0xd4c3f040218ae2 0x4bc01087e918a2))) (q (q (w 0x400e8489031a 0x1a010c019007a 0x6400e80210056 0x1cb406f80be803b) (w 0x99412b40218002 0x2dcc3b2402b80de 0xac3a28027007b 0x409787e710ce)) (q (w 0xac1a9885a8057 0x122414c8867103e 0x219c01084f1031a 0x17ba00cc019003a) (w 0x7600081071612 0x72010c0010f4d 0x8600a802108c6 0x340f6402b8032))))) (q (q (q (q (w 0x1cc1c2867f0516 0x6340bf805b01ee 0x406e400d8002 0x104006801a8083) (w 0xbac47b801f0e5e 0x3dc328886d0cde 0x2dcc3a78571025e 0x1ef42ab84890532)) (q (w 0x400c802b0a36 0x1cbc1bd8b74801b 0x1f441a980270f92 0x2dcc3a78571001a) (w 0x6342ab84890532 0x64015851b0f7a 0x24fc397400d8002 0x43434f80410956))) (q (q (w 0xa645b9874f001a 0x146c3de85570912 0x3600080190056 0x941bd85c30f91) (w 0x9540328875075a 0x17ec1a080f70266 0x71408980010c06 0xdac2f7832d0c0e)) (q (w 0x65417f84d70a52 0x3dc0a7800f0b62 0x1f22012c001099e 0x18cc1d6837b03d6) (w 0x235432583410fa2 0x12ac23382890c76 0x1cc03c832d0036 0x1d2a020c00100ca)))) (q (q (q (w 0x1040998aad038e 0x1d3c153872f0336 0x3dc2b8800d004a 0x6428d87bd0aae) (w 0x3600a80010056 0x5a012cb730ead 0xc000800d0032 0x27c27d8150801b)) (q (w 0x27a00bc00108c6 0x20a200cc00109ae 0xae41887c111ea 0x2a6a020c58104c5) (w 0x8243a040498ace 0x12405287610d6e 0x6bc0e382a11102 0x10600084bb0082))) (q (q (w 0x263c344805d0e5d 0x41c3a7863501de 0xac0fa80410f92 0x3428d8b730c82) (w 0x7a400080450f76 0x44414402b801a 0x106418882b1022 0x6c04d83c10161)) (q (w 0xa1c19f83290456 0x3bc073817f0e8e 0x2354135826d127e 0x23e40248065035e) (w 0x10406c84bb0b62 0x292020c001001a 0x1065b9804114fa 0x3c14e84690c8d))))))) (q (q (q (q (q (q (w 0xe241ca85330b32 0x29f44188225067e 0x146431180c30ae6 0x400685b10082) (w 0x1e8446a81068083 0xac0f4800d0082 0x39c103402b801a 0x408b80ef02fe)) (q (w 0xae27e802a8083 0x19bc25d80851379 0xbcc2c084510a06 0x20fc3e186b70e76) (w 0x344118317000a 0x24ba022c02b107a 0x16c419f84bb101e 0x204c00888370002))) (q (q (w 0x20e4002883f008a 0xac41e87c31046 0x4bc0cc4011801a 0x244c3ec402b8002) (w 0x431a800d025e 0x4bc3ed402b8056 0x4401540458002 0xae09787e68023)) (q (w 0x18d42b885950661 0x1f0415487a108ae 0x1224006851b14fa 0x217424a83888093) (w 0xdc23985670682 0x12441884bb08ae 0x4400680050b62 0x18140e240498002)))) (q (q (q (w 0x1d12025c001076e 0x16842eb83291602 0x16f427b8b4114ea 0x3bc02582fd0432) (w 0x12ec2c08b730eca 0x12e000800d105e 0x71417e830d1311 0x6c5258289026e)) (q (w 0xb7427b8aff01ae 0x13e000817f01de 0x207c00685e7105d 0x93c1e781bc80a7) (w 0x82c3178cb505c6 0x216a02ac0010366 0x61c027805515ba 0x12c40f80530e8a))) (q (q (w 0x20bc3e78a7d10ce 0x1240088489001a 0x24bc32a87e08093 0xa4c2d8856708e6) (w 0x3f422b80050fd2 0x122409785030fb2 0x1240088001001a 0x4600080490056)) (q (w 0xae000818106a9 0x126000800d11b1 0x176a008c0030021 0x2f94171824f0a1e) (w 0x12e2db843d0ede 0x1244178a7d04dd 0x4006812f0fb2 0x13e00081c28093))))) (q (q (q (q (w 0x1472029c0010a91 0x42d840558002 0x16e000829e80b3 0xa2a02ec00111b1) (w 0x4300405f8002 0x19e00080e680cb 0x1562034c0010c1d 0x4309406b8002)) (q (w 0x1c600080ea80db 0x1eca039c00105b9 0x445540758002 0x20e00083a48103) (w 0x3ba042c001099d 0x407b408b8002 0x23e00082da811b 0x4ba048c001050d))) (q (q (w 0x40d040938002 0x276000855a812b 0x3e204fc0010aad 0x406f40a18002) (w 0x600080d88147 0x24c3ee88f5005d 0x6d2053c011000e 0x2b604581330436)) (q (w 0x16ac46f83470825 0x18d417981530b5a 0x16340e7841f1162 0x2be0ec8629000a) (w 0x219a05bc54d0ded 0x2bc53e800309e2 0x29c275800d0126 0xc45840af8092)))) (q (q (q (w 0x24c05384eb015e 0x29f401740a7801a 0x4400380930fba 0x107a05cc4eb015f) (w 0x24c458800514fa 0x2bc05c8629001a 0x2b6c02d81608173 0x1e142d0839507fe)) (q (w 0xc42d805914c6 0x13bc272808b032a 0x124275800d016e 0x29c42d809910ce) (w 0x12605c80af0006 0x166024801100f9 0x1643d280030f9d 0x360088049001a))) (q (q (w 0x20fa008c26f105d 0xba024c83d000a 0x540064059800e 0x16e04987d8801b) (w 0x118c44980170ec1 0x23c40794017822e 0x5c1b783df0062 0x194051811711ea)) (q (w 0xbcc02a8635118e 0x5e231801d001a 0x5e00b8a7d0f81 0x2c741e183610219) (w 0x23403f857b08a2 0x5c53e87c2803b 0x1f6c0518a8e802f 0x51200bc0170fb2)))))) (q (q (q (q (q (w 0x5c41288330146 0x1e8446a4017802a 0xc600b8a7d08de 0xc60188a7d0f89) (w 0x5c237820f11a9 0x1e0200bc0150062 0xc64368aa105f2 0x5e0018093002d)) (q (w 0xbdc20282b511a9 0xa943dd886d1542 0x2c37d80b480cb 0x101405d8c0b056a) (w 0x2a84177858b0b56 0x1f3a005c63510da 0xb5c49d407d802a 0x2c51780a90a7e))) (q (q (w 0x1ccc02a86350f8e 0x1efc006805314fa 0x2c51780c50a56 0x2ec00a87c70252) (w 0x29f451185f1144a 0x343998635002e 0x1f653e807c8017 0xdd43eb400b8016)) (q (w 0x19419c817f0616 0x2ec3a8808d00aa 0x235425784ab0c6a 0x25ac550886d0496) (w 0x2c3f387df0ada 0x1d400680170e66 0x15b4154400b8016 0x122453e80150f8e)))) (q (q (q (w 0x19603e800d002e 0x1f7c3f3856d0525 0x2c032807d801a 0x24c00180170912) (w 0x2c00380168017 0x2e00a87c6800f 0x2c0068a7d0139 0x29f4010400b801a)) (q (w 0x862758006802f 0x19653e80150f49 0x5c00385030042 0x5c010872c802f) (w 0x1c2758044802f 0x2f0c1df4017802e 0x5c00381cf0a06 0x154584830a8043))) (q (q (w 0x116003818b011a 0x135c1ba80210471 0x2c31a8a2f028e 0x5c046800700aa) (w 0x11fc3648b908043 0x132c25b837b06b2 0xa9c46a82390956 0x1143df80210e9e)) (q (w 0x140c0468a7d0f96 0x15b431a8a2f000e 0x1ccc00a800b002e 0x1c244850300ca) (w 0x8c5324021802e 0x1b8c33e81bb03fe 0x2814011c6c70d8a 0x764202858d169e))))) (q (q (q (q (w 0x2a0460281dd1006 0x2c2b68007039e 0x1d42022c635002e 0x12c00740658126) (w 0x1f84183857b0616 0x234042818b0fae 0x19f2025c0550126 0x1b141958031009a)) (q (w 0x326c00b800b0ada 0x136046888e8063 0x1140a185f10061 0x1f8a018c733002e) (w 0x1014018408b8126 0x1c04f80450096 0x8404587330016 0x24c03e4007802a))) (q (q (w 0x8400b8489000e 0x25411a81cc800f 0x14c02a81610142 0x29f43f3400b801a) (w 0x5400387cf0126 0x1a4303800a800f 0x1e00180068017 0xb9a00bc0930fcd)) (q (w 0x1041364021800e 0x1060a8806c8063 0x1762010c6bd0041 0x13e402040458b4e) (w 0x11fc27f81508083 0x1a604987e88097 0x1fc19488e90089 0x16a464f87470322)))) (q (q (q (w 0x2dcc3b3853f0f32 0x208404987e910aa 0x1962022c007001a 0x11442e857b181e) (w 0x244054800f0872 0x19bc5b987670a7e 0x5400187e90fa2 0xb4040809300aa)) (q (w 0x3442588211062 0x1740084045800e 0x12ac5804011800e 0x9c0bf830b0e7e) (w 0x205c0468b730ebe 0x17600680550fbe 0x8617882ed0041 0xf7c08182090e75))) (q (q (w 0x76419a80210566 0x15b440988390a2a 0x2942bd82108043 0x102421c85bb0042) (w 0x204c054853f001e 0x14c02a8199107a 0x86003800d0082 0x6a020c53f12f5)) (q (w 0xdf40998077003e 0x7e0a388f100a6 0xbb42f188030045 0x40c15982b105e2) (w 0x16340208c9f003e 0x30140ec8b4f066a 0x9c39b40238ac6 0x8c01d87d68083)))))))) (q (q (q (q (q (q (w 0x1af438b824c8047 0xc7c52e82f118f2 0x5dc003826510be 0xec01387448077) (w 0x2a429f800f0812 0x1ccc0118017103e 0x174010805300aa 0x327c3eb40178022)) (q (w 0x15ec5ab402180a2 0x51c00f803f094a 0x154054800f0872 0x7e003853f00a6) (w 0x1f84398857b18f9 0x2a429f800f003e 0x84020805300aa 0x29200bc011002e))) (q (q (w 0x18dc00e81ef14d6 0x193c325873b0b36 0xc8463c82f104ca 0x9b40ba84c3063a) (w 0x1c27e826b033a 0x4402c805d0e66 0x760038199008a 0x43400fc11300f5)) (q (w 0x2dcc64f8727163a 0x1d42010c08d0912 0x7c5d640239506 0x840118731163a) (w 0x1f5a00fc08d0912 0x4402c801f004a 0x11400b8007003a 0x64a00bc00700b2)))) (q (q (q (w 0x24c00b401d811e 0x327c013872e802f 0x27c5b9801f8e9e 0x1140088059002e) (w 0x5e00a8003000e 0x5c41080830051 0x13c400b4021800e 0x52200bc0110042)) (q (w 0x604039802b16aa 0x21c05580fa8043 0x2bfc056815b025a 0x3402a806b0152) (w 0x23c43a380910652 0xe845b98c9f0ece 0x204003884b00aa 0x1c0348007005a))) (q (q (w 0x23dc39d4023802e 0x13f45b9875b004e 0x43427f80fa804b 0x15c26e402d89ee) (w 0x3402a815b14ee 0xec01a804a8077 0x5fc029802d0266 0xe8401f85b50c3a)) (q (w 0xb6003805916e6 0x9cc5c981f300c1 0x137c04d83ff0162 0x11342da861d011a) (w 0xca41ff80b2806b 0x119c0388141090a 0x43402a80350036 0x1c201ac44d011a))))) (q (q (q (q (w 0x2cc00d83290282 0x113401a840309be 0x3e08684f7001e 0xdc4138844d0271) (w 0x25a007c00f061a 0xec00783cf0882 0x3e2da861d011a 0x12cc1b380890085)) (q (w 0x6e046800f00f2 0xb8c14181f30aa9 0xdc422688d10166 0x242da861d0736) (w 0xe4027857d061a 0x2600d800f0066 0x1d8464f872711e2 0xe8427e8c51005a))) (q (q (w 0x8c02c802516e6 0x2dcc00f8007002e 0x3e003802300b2 0x22005c00d0015) (w 0x540074009830e 0xd341958b5e801f 0x10cc4d3895b1146 0x74013873100de)) (q (w 0x3404e808b0ade 0x1f8400487308037 0x6c0328b850126 0x13f402c87a91502) (w 0x27404f87bb0742 0x8c00b800d000e 0x24c03a4009801e 0x440078009054a)))) (q (q (q (w 0x20fc05180288013 0xec088400f800e 0x123c07d85b90206 0x17ec22a84ef00be) (w 0x21426b80190016 0x15e40da400b8316 0x5740094019809a 0xa9c3a3801916d6)) (q (w 0x2a0442e800b0ece 0x21541d0806b010a 0x1f44007800d000e 0x2400b88310102) (w 0x11c008400b800e 0x2e00a80090016 0x16c023800700d1 0x11bc004c0090016))) (q (q (w 0x15b401b80308017 0x34004800710aa 0xb64031400f96e6 0x27e42ce85e908b6) (w 0x4438890705be 0x41c004856d0976 0x2084403856d006e 0x203442a87e9001e)) (q (w 0x24006800710c6 0xdc024802f002a 0x2443388550ada 0x600680070016) (w 0x15b401b84eb0091 0x34003885510ce 0x6000800b0012 0x1eb403f84510055)))))) (q (q (q (w 0x1401e800b000a 0x21243f3881f0016 0x1e0058001000a 0x1427b82e50041) (w 0x269c3a2400f8016 0x15bc1a48067001e 0x24000800510a6 0x2542007c00d0016)) (q (w 0xd240078765097a 0x24000800510a6 0x1441e800b001a 0x14424800b0002) (w 0x19ac00580070002 0x212442980070692 0x2c0048001000a 0xc00084f1001a))) (w 0x126 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h15 h20 h28 h30 h44 h58 h59 h62 h64 h76 h79 h92 h108 h111 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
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
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨(R Z190 u84 84),(R u57 Z1251 57),(R Z2166 u108 108),Z3327⟩,⟨Z510,(R u79 Z1582 79),(R u111 Z2429 111),Z3703⟩,⟨(R u79 Z805 79),Z1782,(R u120 Z2685 120),Z3996⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4113,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R u121 Z3038 121)⟩,⟨(R u79 Z335 79),(R u92 Z1328 92),(R u101 Z2310 101),Z3449⟩,⟨(R u79 Z551 79),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3854⟩,⟨(R u21 (R u1 Z842 1) 21),Z1818,(R u120 Z2791 120),Z4036⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1130 21),(R u120 Z2047 120),(R u121 Z3144 121)⟩,⟨(R u65 Z440 65),(R u92 Z1433 92),Z2344,Z3521⟩,⟨(R u79 Z656 79),Z1712,(R (R Z2616 u59 59) u179 179),Z3911⟩,⟨Z908,(R Z1869 u108 108),Z2850,Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u20 Z1193 20),Z2086,(R u120 Z3295 120)⟩,⟨(R u76 Z486 76),(R Z1548 u126 126),(R u111 Z2409 111),Z3639⟩,⟨Z723,Z1753,Z2650,Z3954⟩,⟨Z962,(R u101 (R Z1904 u69 69) 101),(R u57 Z2924 57),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4097,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),Z1958,(R u121 Z2945 121)⟩,⟨Z286,(R u121 Z1271 121),Z2170,Z3380⟩,⟨(R (R Z533 u12 12) u15 15),Z1588,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3769⟩,⟨(R u79 (R u76 Z809 76) 79),Z1788,(R u37 (R u21 Z2710 21) 37),Z4000⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1083 21),Z2016,Z3052⟩,⟨Z392,Z1355,(R u101 Z2322 101),Z3473⟩,⟨(R u79 Z557 79),(R u92 Z1649 92),Z2583,Z3898⟩,⟨(R u85 (R u65 Z868 65) 85),Z1831,Z2806,Z4040⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4138,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R u120 Z2051 120),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z459,(R u21 Z1462 21),(R u62 Z2348 62),Z3545⟩,⟨Z675,Z1726,Z2627,Z3941⟩,⟨(R Z930 u84 84),(R u37 Z1880 37),(R u120 Z2888 120),Z4058⟩⟩,⟨⟨(R u20 Z151 20),Z1216,(R u121 Z2102 121),(R u120 Z3307 120)⟩,⟨Z492,(R Z1552 u126 126),(R u111 Z2414 111),Z3649⟩,⟨(R u111 (R u79 Z766 79) 111),Z1757,(R u20 Z2657 20),Z3983⟩,⟨Z982,(R u37 Z1908 37),(R u57 Z2928 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4103,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1971 37),(R u121 Z2980 121)⟩,⟨Z291,Z1282,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u76 Z542 76),(R u79 Z1596 79),(R Z2487 u108 108),Z3811⟩,⟨(R u76 Z814 76),Z1800,(R u101 (R u85 Z2736 85) 101),Z4007⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1106 85),Z2026,(R Z3099 u108 108)⟩,⟨Z404,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2333,Z3496⟩,⟨(R u92 (R u76 Z608 76) 92),(R u37 (R u1 Z1666 1) 37),Z2590,Z3903⟩,⟨(R u20 Z894 20),(R (R Z1844 u44 44) u164 164),(R Z2829 u56 56),Z4044⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4143,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1157 85),(R u120 Z2056 120),Z3211⟩,⟨Z476,(R u85 Z1490 85),Z2359,Z3609⟩,⟨Z705,Z1732,Z2641,Z3946⟩,⟨Z936,(R u101 Z1890 101),(R u120 Z2904 120),Z4064⟩⟩,⟨⟨(R Z163 u12 12),(R u120 Z1224 120),Z2135,Z3317⟩,⟨(R u76 Z498 76),Z1558,(R u111 (R u79 Z2418 79) 111),Z3665⟩,⟨Z791,Z1763,(R u20 Z2667 20),Z3987⟩,⟨(R u20 Z990 20),(R u37 Z1915 37),(R u121 Z2932 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1066 85),(R u111 (R u101 Z1986 101) 111),(R u121 Z3027 121)⟩,⟨(R (R Z321 u5 5) u15 15),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2220 u108 108),Z3425⟩,⟨(R u76 Z546 76),Z1614,(R u121 Z2516 121),Z3821⟩,⟨Z818,Z1811,Z2753,Z4015⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4127,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1110 85),(R u120 Z2043 120),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u1 Z415 1),(R u92 (R u76 Z1423 76) 92),Z2340,Z3505⟩,⟨(R u79 Z647 79),(R u101 (R u65 Z1692 65) 101),Z2594,Z3907⟩,⟨(R u20 Z898 20),Z1857,(R u120 Z2839 120),Z4050⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,(R u57 Z2070 57),(R (R (R (R Z3236 u47 47) u59 59) u64 64) u191 191)⟩,⟨(R Z480 u12 12),Z1532,Z2370,Z3613⟩,⟨Z719,Z1749,Z2645,Z3950⟩,⟨(R u20 Z945 20),(R u101 Z1895 101),(R u120 Z2909 120),Z4068⟩⟩,⟨⟨(R u76 Z178 76),(R u57 Z1239 57),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨Z502,Z1571,(R u111 Z2425 111),Z3689⟩,⟨(R (R Z798 u12 12) u15 15),Z1772,(R u120 Z2678 120),Z3992⟩,⟨(R u20 Z1001 20),(R u101 Z1935 101),(R u121 Z2936 121),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4092,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),(R u101 Z1940 101),(R u121 Z2942 121)⟩,⟨(R Z270 u5 5),Z1256,(R Z2167 u108 108),Z3328⟩,⟨Z512,Z1583,Z2435,Z3742⟩,⟨(R u79 Z806 79),Z1784,(R u120 Z2690 120),Z3997⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1076,(R u111 (R u101 Z1998 101) 111),(R u121 Z3039 121)⟩,⟨(R Z349 u69 69),Z1339,(R u111 (R u101 Z2313 101) 111),Z3469⟩,⟨Z554,(R u92 Z1633 92),(R (R Z2563 u58 58) u178 178),Z3866⟩,⟨(R u21 (R u1 Z847 1) 21),Z1819,(R u120 Z2792 120),Z4037⟩⟩,⟨⟨⟨Z87,Z4134,Z87,Z87⟩,(R u21 Z1131 21),Z2048,(R Z3155 u126 126)⟩,⟨(R u65 Z446 65),(R u92 (R u76 Z1436 76) 92),(R u62 Z2345 62),Z3522⟩,⟨(R u79 Z657 79),Z1723,(R (R Z2618 u59 59) u179 179),Z3913⟩,⟨Z926,(R Z1870 u108 108),Z2851,Z4055⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R u20 Z1194 20),(R u121 Z2093 121),(R u120 Z3298 120)⟩,⟨(R u76 Z488 76),(R Z1549 u126 126),(R u111 Z2411 111),Z3641⟩,⟨(R u111 (R u79 Z754 79) 111),Z1754,(R u20 Z2651 20),Z3956⟩,⟨Z979,Z1905,(R u57 Z2925 57),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4098,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1050 21),(R u37 Z1959 37),(R u121 Z2974 121)⟩,⟨Z287,(R u121 Z1274 121),Z2185,Z3384⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1589 79),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3773⟩,⟨(R u79 (R u76 Z810 76) 79),Z1796,(R u37 (R u21 Z2716 21) 37),Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1103 85),Z2020,(R u92 Z3087 92)⟩,⟨Z400,Z1358,Z2329,Z3475⟩,⟨Z558,(R u92 Z1650 92),Z2586,Z3899⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z1839 u44 44) u164 164),Z2823,Z4041⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z2052,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z465,(R (R Z1470 u30 30) u157 157),(R u62 Z2349 62),Z3559⟩,⟨Z678,Z1727,Z2630,Z3942⟩,⟨(R Z931 u84 84),(R u37 Z1885 37),(R u120 Z2892 120),Z4059⟩⟩,⟨⟨(R u20 Z153 20),(R u120 Z1217 120),(R u121 Z2106 121),(R u120 Z3308 120)⟩,⟨Z495,Z1553,(R u111 (R u79 Z2415 79) 111),Z3651⟩,⟨(R u111 (R u79 Z770 79) 111),Z1758,Z2661,Z3984⟩,⟨(R Z983 u84 84),(R u37 Z1910 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4104,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u37 Z1974 37),(R u121 Z2981 121)⟩,⟨Z293,Z1288,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),Z3418⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1598 79),Z2488,Z3816⟩,⟨(R u76 Z815 76),Z1801,(R u101 (R u85 Z2742 85) 101),Z4008⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4124,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1107 85),Z2029,Z3105⟩,⟨Z405,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2335 62),Z3500⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 (R u1 Z1672 1) 37),Z2591,Z3904⟩,⟨(R u20 Z895 20),Z1845,(R Z2830 u56 56),Z4045⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4145,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1166 85),(R u120 Z2057 120),(R (R (R (R Z3232 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z477,(R u85 Z1493 85),Z2362,Z3610⟩,⟨Z715,Z1734,Z2642,Z3947⟩,⟨(R u20 Z941 20),(R u101 Z1891 101),(R u120 Z2906 120),Z4065⟩⟩,⟨⟨(R u76 Z172 76),(R u120 Z1228 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3318⟩,⟨(R u76 Z499 76),Z1560,(R u111 Z2420 111),Z3666⟩,⟨Z792,Z1765,(R u120 Z2674 120),Z3988⟩,⟨(R u20 Z992 20),(R u101 Z1932 101),(R u121 Z2933 121),Z4083⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4108,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1068 85),(R u101 Z1988 101),(R u121 Z3028 121)⟩,⟨(R u79 Z331 79),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2281 37),Z3427⟩,⟨(R u76 Z547 76),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2541,Z3823⟩,⟨(R u76 Z821 76),Z1813,(R u62 Z2770 62),Z4016⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4128,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1111 85),Z2044,(R u57 Z3117 57)⟩,⟨(R u1 Z417 1),(R u92 (R u76 Z1426 76) 92),(R u62 Z2341 62),Z3506⟩,⟨(R u79 Z648 79),(R u101 (R u65 Z1698 65) 101),Z2606,Z3908⟩,⟨(R u20 Z899 20),(R Z1865 u108 108),(R u120 Z2840 120),Z4051⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4151,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u57 Z2074 57),(R (R (R Z3237 u47 47) u59 59) u191 191)⟩,⟨(R Z481 u12 12),Z1538,Z2373,Z3632⟩,⟨Z720,Z1750,Z2646,Z3951⟩,⟨(R u20 Z946 20),(R u101 Z1896 101),(R u120 Z2910 120),Z4069⟩⟩,⟨⟨Z180,(R u57 Z1242 57),Z2152,Z3323⟩,⟨Z503,(R Z1574 u15 15),(R u111 (R u79 Z2426 79) 111),Z3694⟩,⟨(R (R Z799 u12 12) u15 15),Z1773,(R u120 Z2679 120),Z3993⟩,⟨(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1936 101),(R u121 Z2937 121),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4093,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1044 21),(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨(R Z272 u5 5),(R u121 Z1265 121),Z2168,Z3351⟩,⟨Z528,Z1586,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3756⟩,⟨(R u79 Z807 79),Z1785,(R Z2697 u84 84),Z3998⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4115,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1077 21),(R u111 (R u101 Z1999 101) 111),(R u121 Z3040 121)⟩,⟨Z353,Z1341,(R u111 (R u101 Z2316 101) 111),Z3470⟩,⟨(R u79 Z555 79),(R u92 Z1643 92),(R (R Z2565 u58 58) u178 178),Z3868⟩,⟨(R u21 (R u1 Z849 1) 21),Z1822,(R u120 Z2795 120),Z4038⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u21 Z1133 21),(R u120 Z2049 120),(R u62 Z3166 62)⟩,⟨(R u65 Z449 65),(R u92 (R u76 Z1439 76) 92),(R u62 Z2346 62),Z3524⟩,⟨(R Z669 u69 69),Z1724,(R (R Z2619 u59 59) u179 179),Z3915⟩,⟨Z927,(R u37 Z1873 37),Z2858,Z4056⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R u20 Z1199 20),(R u121 Z2096 121),(R u120 Z3299 120)⟩,⟨(R u76 Z489 76),(R Z1550 u126 126),(R u111 (R u79 Z2412 79) 111),Z3644⟩,⟨(R u111 (R u79 Z760 79) 111),Z1755,Z2655,Z3958⟩,⟨Z980,(R u37 Z1906 37),(R u57 Z2926 57),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4101,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),(R u37 Z1961 37),(R u121 Z2975 121)⟩,⟨Z288,(R u121 Z1277 121),(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),Z3412⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1591 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3774⟩,⟨(R u79 Z811 79),Z1797,(R u37 (R u21 Z2719 21) 37),Z4004⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4119,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1104 85),Z2022,(R u92 Z3091 92)⟩,⟨Z401,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2330,Z3488⟩,⟨(R u92 (R u76 Z599 76) 92),Z1656,Z2588,Z3901⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1842 u44 44) u164 164),Z2824,Z4042⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4141,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1154 u151 151),(R u120 Z2053 120),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z466,(R u85 Z1475 85),Z2351,Z3606⟩,⟨Z684,Z1728,Z2636,Z3944⟩,⟨(R Z932 u84 84),(R u37 (R Z1888 u5 5) 37),(R u120 Z2902 120),Z4060⟩⟩,⟨⟨(R u20 Z157 20),(R u120 Z1218 120),(R u121 Z2109 121),(R u120 Z3310 120)⟩,⟨(R u76 Z496 76),Z1554,(R u111 Z2416 111),Z3661⟩,⟨(R u79 Z771 79),Z1760,(R u20 Z2662 20),Z3985⟩,⟨(R Z984 u84 84),(R u37 Z1911 37),(R u121 Z2930 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4105,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R (R Z1983 u47 47) u167 167),(R u121 Z2982 121)⟩,⟨(R Z296 u69 69),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u111 Z2207 111),Z3420⟩,⟨(R u79 (R u76 Z544 76) 79),(R u79 Z1599 79),(R u57 Z2490 57),Z3817⟩,⟨(R u76 Z816 76),Z1808,(R u101 (R u85 Z2745 85) 101),Z4011⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4125,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1108 85),(R Z2034 u56 56),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z406,(R u92 Z1375 92),Z2336,Z3501⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 (R u1 Z1677 1) 37),Z2592,Z3905⟩,⟨(R u20 Z896 20),Z1848,(R u120 Z2837 120),Z4047⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4147,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1167 85),Z2064,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z478,Z1496,Z2366,Z3611⟩,⟨Z716,Z1735,Z2643,Z3948⟩,⟨(R u20 Z943 20),(R u101 Z1892 101),(R u120 Z2907 120),Z4066⟩⟩,⟨⟨Z174,(R Z1229 u84 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3319⟩,⟨(R u76 Z500 76),Z1562,(R u111 (R u79 Z2421 79) 111),Z3668⟩,⟨Z793,Z1770,Z2675,Z3989⟩,⟨(R u20 Z993 20),(R u101 Z1933 101),(R u121 Z2934 121),Z4084⟩⟩⟩,⟨⟨⟨⟨Z35,Z4109,Z35,Z35⟩,(R u85 Z1069 85),(R u111 (R u101 Z1995 101) 111),(R u121 Z3036 121)⟩,⟨Z332,(R u92 Z1316 92),(R u37 Z2284 37),Z3428⟩,⟨(R u76 Z548 76),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2548,Z3824⟩,⟨(R u76 Z822 76),Z1814,(R u62 Z2771 62),Z4034⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1112 85),(R u120 Z2045 120),(R u57 Z3118 57)⟩,⟨(R u1 Z420 1),(R u92 (R u76 Z1430 76) 92),Z2342,Z3517⟩,⟨Z650,(R u101 (R u65 Z1703 65) 101),Z2613,Z3909⟩,⟨Z901,(R Z1866 u108 108),(R u120 Z2841 120),Z4052⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4153,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u20 Z1187 20),(R u57 Z2076 57),(R u111 Z3240 111)⟩,⟨(R Z482 u12 12),Z1540,(R Z2376 u126 126),Z3633⟩,⟨Z721,Z1751,Z2647,Z3952⟩,⟨Z954,(R u101 Z1898 101),(R u120 Z2911 120),Z4070⟩⟩,⟨⟨(R u76 Z182 76),(R u57 Z1245 57),(R Z2164 u108 108),Z3325⟩,⟨Z504,(R Z1577 u15 15),(R u111 (R u79 Z2427 79) 111),Z3696⟩,⟨(R (R Z800 u12 12) u15 15),Z1774,Z2681,Z3994⟩,⟨(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 Z1937 101),(R u121 Z2938 121),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1045 21),Z1957,(R u121 Z2944 121)⟩,⟨Z284,(R u121 Z1268 121),(R Z2169 u108 108),Z3375⟩,⟨Z532,(R u79 Z1587 79),(R (R (R Z2457 u44 44) u47 47) u176 176),Z3765⟩,⟨(R u79 (R u76 Z808 76) 79),Z1787,Z2700,Z3999⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4116,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1080 21),Z2011,(R u121 Z3041 121)⟩,⟨(R Z377 u136 136),Z1353,(R u111 (R u101 Z2317 101) 111),Z3471⟩,⟨(R u79 Z556 79),(R u92 Z1645 92),(R (R Z2567 u58 58) u178 178),Z3896⟩,⟨(R u85 (R u65 Z862 65) 85),Z1825,(R Z2804 u126 126),Z4039⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4136,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z2050,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z455,(R u92 (R Z1442 u84 84) 92),Z2347,Z3525⟩,⟨Z671,Z1725,Z2625,Z3917⟩,⟨Z929,(R u37 Z1879 37),(R u120 Z2887 120),Z4057⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4166,(R u20 Z147 20),(R u20 Z147 20)⟩,(R Z1206 u56 56),(R u121 Z2100 121),Z3300⟩,⟨Z491,(R Z1551 u126 126),(R u111 Z2413 111),Z3645⟩,⟨(R u111 (R u79 Z765 79) 111),Z1756,(R u20 Z2656 20),Z3960⟩,⟨Z981,(R u37 Z1907 37),(R u57 Z2927 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1970 37),(R u121 Z2976 121)⟩,⟨Z289,(R u121 Z1280 121),(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),Z3415⟩,⟨(R u76 Z541 76),(R u79 Z1595 79),(R u111 Z2464 111),Z3810⟩,⟨(R u79 Z813 79),Z1799,(R u37 (R u21 Z2720 21) 37),Z4005⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4121,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1105 85),Z2024,(R u92 Z3096 92)⟩,⟨Z403,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u62 Z2332 62),Z3495⟩,⟨(R u92 (R u76 Z605 76) 92),Z1659,Z2589,Z3902⟩,⟨Z883,(R (R Z1843 u44 44) u164 164),(R Z2828 u56 56),Z4043⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4142,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u120 Z2054 120),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z469,(R u85 Z1481 85),Z2356,Z3608⟩,⟨(R (R Z696 u30 30) u142 142),Z1729,Z2639,Z3945⟩,⟨(R Z933 u84 84),(R u101 Z1889 101),(R u120 Z2903 120),Z4062⟩⟩,⟨⟨(R u20 Z160 20),(R u120 Z1223 120),Z2117,(R Z3313 u126 126)⟩,⟨(R u76 Z497 76),Z1557,(R u111 (R u79 Z2417 79) 111),Z3663⟩,⟨Z777,Z1761,(R u20 Z2663 20),Z3986⟩,⟨(R Z985 u84 84),(R u37 Z1913 37),(R u121 Z2931 121),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u101 Z1985 101),(R u121 Z3026 121)⟩,⟨(R Z298 u69 69),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u111 Z2214 111),Z3424⟩,⟨(R u79 (R u76 Z545 76) 79),Z1606,Z2511,Z3820⟩,⟨Z817,Z1810,(R u101 (R u85 Z2746 85) 101),Z4012⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4126,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1109 85),(R Z2035 u56 56),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u1 Z408 1),Z1393,(R u62 Z2339 62),Z3503⟩,⟨(R u79 Z645 79),(R u37 (R u1 Z1678 1) 37),Z2593,Z3906⟩,⟨(R u20 Z897 20),Z1854,(R u120 Z2838 120),Z4049⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4148,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1168 85),(R u57 Z2067 57),(R (R (R (R Z3234 u47 47) u59 59) u64 64) u191 191)⟩,⟨Z479,Z1529,Z2368,Z3612⟩,⟨Z718,Z1737,Z2644,Z3949⟩,⟨(R u20 Z944 20),(R u101 Z1894 101),(R u120 Z2908 120),Z4067⟩⟩,⟨⟨(R u76 Z176 76),Z1235,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u76 Z501 76),Z1566,(R u111 (R u79 Z2424 79) 111),Z3670⟩,⟨Z797,Z1771,Z2676,Z3991⟩,⟨(R u20 Z995 20),(R u101 Z1934 101),(R u121 Z2935 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4111,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u101 Z1996 101),(R u121 Z3037 121)⟩,⟨(R u79 Z334 79),(R u92 Z1325 92),(R u111 (R u101 Z2304 101) 111),Z3430⟩,⟨(R u79 Z550 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2560,Z3825⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,(R Z2776 u56 56),Z4035⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1128,Z2046,(R u121 Z3143 121)⟩,⟨(R u65 Z434 65),(R u92 (R u76 Z1432 76) 92),(R u62 Z2343 62),Z3519⟩,⟨Z651,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179),Z3910⟩,⟨Z903,(R Z1868 u108 108),Z2849,Z4053⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u20 Z1188 20),(R u57 Z2080 57),Z3259⟩,⟨(R Z483 u12 12),Z1543,(R Z2379 u126 126),Z3635⟩,⟨Z722,Z1752,Z2649,Z3953⟩,⟨Z956,(R u101 Z1901 101),(R u57 Z2923 57),Z4071⟩⟩,⟨⟨(R u76 Z185 76),(R u57 Z1248 57),(R Z2165 u108 108),Z3326⟩,⟨Z505,(R Z1579 u15 15),(R u111 (R u79 Z2428 79) 111),Z3701⟩,⟨(R u79 (R u76 Z804 76) 79),Z1775,(R u120 Z2684 120),Z3995⟩,⟨(R (R (R u20 Z1013 20) u28 28) u148 148),(R u101 Z1938 101),(R u121 Z2939 121),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
