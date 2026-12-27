import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2749861 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1597603) (lf 57349) (lf 57349)) (lf 55528894308389) (lf 6778560517) (lf 1071984270166999206)) (node (node (lf 2751668233) (lf 17046683715) (lf 2751668233) (lf 2751668233)) (lf 1433773) (lf 15906480269) (lf 1908913)) (node (lf 83417800140907063963435012) (lf 11879653521) (lf 9002984002601856041108) (lf 3187075)) (node (lf 119859250954395) (lf 4362575901) (lf 8523604055) (lf 3211631))) (node (node (node (lf 873787397950718084) (lf 17046986878) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436549) (lf 6912794631) (lf 136904835916005)) (node (node (lf 112710479126669) (lf 15301697636) (lf 112710479126669) (lf 112710479126669)) (lf 7315234853) (lf 14966972615) (lf 1859795)) (node (lf 117108525670533) (lf 33538661720085) (lf 972895731106496662) (lf 3293461)) (node (lf 8117414157133615890572) (lf 851282596235411612) (lf 6376103969) (lf 13087408144))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 127004935774343) (lf 57179302821896) (lf 1958123)) (node (lf 7674638247921714299016) (lf 7449468967) (lf 1728595) (lf 1007707)) (node (lf 118207768879239) (lf 12819259559) (lf 14967087323) (lf 3326251)) (node (lf 4362346521) (lf 1144019871287689390) (lf 59930430971941) (lf 116558433779736))) (node (node (node (lf 11208351879) (lf 136352327729216) (lf 11208351879) (lf 11208351879)) (lf 128104984289447) (lf 1925339) (lf 13503584176538449985582)) (node (lf 7748434236364146507923) (lf 11215841098488869093392) (lf 51132995625029) (lf 2089087)) (node (lf 119307280507029) (lf 16845873339) (lf 761933) (lf 3227975)) (node (lf 106113677861009) (lf 869299194305052832) (lf 9003074083391570215076) (lf 117658213859356)))) (node (node (node (node (lf 286739) (lf 14362632278) (lf 286739) (lf 286739)) (lf 88253503491431971867082756) (lf 125908377247941) (lf 1908841)) (node (node (lf 92919001325703) (lf 126458065109076) (lf 92919001325703) (lf 92919001325703)) (lf 1433763) (lf 6376005711) (lf 1007667)) (node (lf 99516071190675) (lf 3959857203) (lf 51682885648454) (lf 3260675)) (node (lf 33537319477269) (lf 4094009373) (lf 1040479) (lf 3342703))) (node (node (node (lf 1409392645) (lf 13087604776) (lf 1409392645) (lf 1409392645)) (lf 8412526037914533249156) (lf 98531217821735768159698950) (lf 136904835915945)) (node (node (lf 918828892453707908) (lf 15435915366) (lf 918828892453707908) (lf 918828892453707908)) (lf 12684992677) (lf 14966972559) (lf 16712114405)) (node (lf 7822230220957683957892) (lf 270245118056103956) (lf 119311441764505) (lf 3227941)) (node (lf 6375858209) (lf 69823350956091) (lf 51683221176352) (lf 9664552976))) (node (node (node (lf 1105927) (lf 12080472116) (lf 1105927) (lf 1105927)) (lf 8486285992611741450374) (lf 745549) (lf 7315693645)) (node (lf 1204243) (lf 12819226791) (lf 6107619411) (lf 17114816731)) (node (lf 963853893275631750) (lf 12752142486) (lf 14967070875) (lf 3260721)) (node (lf 532513) (lf 292768064666468384) (lf 468429893160960036) (lf 10201423896))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 6241787981) (lf 17114718415)) (node (lf 46730922074131) (lf 11879702697) (lf 50583239802948) (lf 69827176415294)) (node (lf 119307817394325) (lf 16845856923) (lf 6241820701) (lf 3260747)) (node (lf 303139) (lf 680003) (lf 56631493189671) (lf 15771861020)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 95119098552453) (lf 954875284410613892) (lf 8121032807)) (node (node (lf 92919001391241) (lf 139652204838996) (lf 92919001391241) (lf 92919001391241)) (lf 1925307) (lf 7449731143) (lf 67076786634802)) (node (lf 117110136283283) (lf 12550840499) (lf 119311441748167) (lf 3211529)) (node (lf 88521223348365) (lf 103916399665309) (lf 69825364418639) (lf 83572547584016))) (node (node (node (lf 2508919334607006007301) (lf 126455112319016) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56627600613383) (lf 963883583311200390) (lf 16712016041)) (node (node (lf 113811198713999) (lf 16643981419) (lf 113811198713999) (lf 113811198713999)) (lf 15906349229) (lf 663631) (lf 16443547829)) (node (lf 1677910023) (lf 103915996881045) (lf 119311374647448) (lf 3227943)) (node (lf 423372451980984342) (lf 8523341883) (lf 6174670880) (lf 85772107743256))) (node (node (node (lf 1543626759) (lf 12885450816) (lf 1543626759) (lf 1543626759)) (lf 468400752277372964) (lf 1695949) (lf 15906676941)) (node (lf 5570224147) (lf 16040583343) (lf 14430150867) (lf 8255283293)) (node (lf 18143619751945) (lf 1531963) (lf 6241869909) (lf 3178813)) (node (lf 4362346525) (lf 35738289045536) (lf 130307497681093) (lf 10469269532))) (node (node (node (lf 1677795335) (lf 15435874371) (lf 1677795335) (lf 1677795335)) (lf 385069) (lf 7315628109) (lf 131407143362735)) (node (lf 29139004497941) (lf 106114751766697) (lf 117112149942421) (lf 17114718399)) (node (lf 7969714099905612644488) (lf 4362575931) (lf 121510666338460) (lf 3227987)) (node (lf 1351843) (lf 1728707) (lf 468430992672604198) (lf 11275624488)))) (node (node (node (node (lf 1335431) (lf 1925283) (lf 1335431) (lf 1335431)) (lf 125905424130181) (lf 5839118407) (lf 66527500738601)) (node (node (lf 1155085) (lf 15772336214) (lf 1155085) (lf 1155085)) (lf 4094042157) (lf 4058707078566841466894) (lf 2007219)) (node (lf 99516071190661) (lf 12550824083) (lf 119311441649815) (lf 3326223)) (node (lf 8117288054694580748428) (lf 103915996946589) (lf 140202699579599) (lf 92368640737296))) (node (node (node (lf 13221568645) (lf 139649252048936) (lf 13221568645) (lf 13221568645)) (lf 96218610196615) (lf 5436399625) (lf 909419)) (node (node (lf 44533509398537) (lf 139654620758136) (lf 44533509398537) (lf 44533509398537)) (lf 4228259887) (lf 663569) (lf 16712016089)) (node (lf 5838659591) (lf 1098981675319574676) (lf 6376104027) (lf 3195179)) (node (lf 2214830105) (lf 12953575599) (lf 15504023779) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 125357211287616) (lf 10134560903) (lf 10134560903)) (lf 468400752277356552) (lf 1695939) (lf 1957999)) (node (lf 10403111059) (lf 26941189333009) (lf 14430134419) (lf 8188166204)) (node (lf 17593863946248) (lf 4228341811) (lf 6241869853) (lf 3227973)) (node (lf 4362346513) (lf 12953575601) (lf 9003074085041039229124) (lf 105563585773596))) (node (node (node (lf 2751537157) (lf 1597547) (lf 2751537157) (lf 2751537157)) (lf 385059) (lf 14832738501) (lf 1958065)) (node (lf 46732801155093) (lf 12953460909) (lf 134704738771093) (lf 2089153)) (node (lf 972865490711117960) (lf 35738221977629) (lf 6376087639) (lf 3178861)) (node (lf 1351717) (lf 6778626117) (lf 128108608413863) (lf 12886237248))))) (node (node (node (node (node (lf 286725) (lf 14227767331) (lf 286725) (lf 286725)) (lf 55528088969221) (lf 55531042086981) (lf 1044962122311188646)) (node (node (lf 79790579942186610048679940) (lf 17047249022) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1417379) (lf 8707854109071898083468) (lf 1071986469257216176)) (node (lf 83418980732527781374738436) (lf 12953460881) (lf 9003002017000365523092) (lf 3195139)) (node (lf 119859250946194) (lf 33538661785629) (lf 778327) (lf 3244399))) (node (node (node (lf 1089541) (lf 98967321215016) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 56630687948871) (lf 128108608659625)) (node (node (lf 112710479093893) (lf 15772450916) (lf 112710479093893) (lf 112710479093893)) (lf 7315365933) (lf 16040714439) (lf 1859763)) (node (lf 117110136348821) (lf 32988906012708) (lf 999917878962077846) (lf 3326229)) (node (lf 4228128795) (lf 864795044384964764) (lf 6376005665) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 11745419399) (lf 57179973926920) (lf 1925347)) (node (lf 7674638256168252850316) (lf 7449600047) (lf 5839167571) (lf 1007675)) (node (lf 14429659287) (lf 12013854871) (lf 16846135515) (lf 3178801)) (node (lf 270361) (lf 1581121) (lf 59930162274341) (lf 117657945423896))) (node (node (node (lf 13355835527) (lf 139650862661696) (lf 13355835527) (lf 13355835527)) (lf 128104447385737) (lf 1053962173398220994) (lf 17114718439)) (node (lf 1220629) (lf 11215908654132681342992) (lf 51132995624981) (lf 69826438225983)) (node (lf 119307817394327) (lf 12819325083) (lf 6241755165) (lf 3162443)) (node (lf 105563922071696) (lf 1597507) (lf 9003074085041038983332) (lf 125354795368476)))) (node (node (node (node (lf 548883) (lf 15301640227) (lf 548883) (lf 548883)) (lf 88255274378863047984037892) (lf 117111747289221) (lf 66527500755045)) (node (node (lf 84122371432581) (lf 14227955796) (lf 84122371432581) (lf 84122371432581)) (lf 1532079) (lf 7449747535) (lf 811091)) (node (lf 117108257235091) (lf 3557187603) (lf 51682885648406) (lf 3293443)) (node (lf 3394471143134332141588) (lf 95507501207548606221221916) (lf 69825364451415) (lf 3252619))) (node (node (node (lf 2483200005) (lf 116559507521576) (lf 2483200005) (lf 2483200005)) (lf 8412526040113556504708) (lf 127008023109831) (lf 16712016101)) (node (node (lf 1171471) (lf 15772467302) (lf 1171471) (lf 1171471)) (lf 11611185293) (lf 16040714383) (lf 16712114389)) (node (lf 1237015) (lf 32988905898004) (lf 136903762043033) (lf 3309861)) (node (lf 6375858199) (lf 4362592303) (lf 6308986912) (lf 15771762704))) (node (node (node (lf 1543577607) (lf 15772057652) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 647235) (lf 7315693613)) (node (lf 1543675923) (lf 11745419407) (lf 5839151123) (lf 17114816699)) (node (lf 1253401) (lf 11946737814) (lf 16846119067) (lf 3326257)) (node (lf 35736342732825) (lf 35738289143856) (lf 486444291670442020) (lf 15771828248))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 1044928033423917192) (lf 7315529805) (lf 17114718383)) (node (lf 29139004465171) (lf 106114751783057) (lf 50583239802900) (lf 69826371108926)) (node (lf 119307280490633) (lf 9224227824150620029082) (lf 121510733455517) (lf 3293515)) (node (lf 319523) (lf 811075) (lf 61029808136231) (lf 136349911810076)))) (node (node (node (node (lf 1335429) (lf 876579) (lf 1335429) (lf 1335429)) (lf 125905692598437) (lf 1026932878448541828) (lf 66527500754985)) (node (node (lf 684626317392527492) (lf 125358687682646) (lf 684626317392527492) (lf 684626317392527492)) (lf 1053944579064430754) (lf 5302181903) (lf 2056437)) (node (lf 86321931657349) (lf 12148170899) (lf 119311441748119) (lf 3293449)) (node (lf 121508719763613) (lf 106115557138605) (lf 8523604055) (lf 85771570872336))) (node (node (node (lf 9463472261) (lf 11275165736) (lf 9463472261) (lf 9463472261)) (lf 10846892702916925472774) (lf 1035941177349128326) (lf 1117020816129425576)) (node (node (lf 113261375774854) (lf 16644923512) (lf 113261375774854) (lf 113261375774854)) (lf 8707709976289488437388) (lf 5436465169) (lf 16443416757)) (node (lf 5838675991) (lf 134702322458773) (lf 136354006220952) (lf 3309863)) (node (lf 423372451980984334) (lf 8523341871) (lf 1859683) (lf 10200834072))) (node (node (node (lf 2617434119) (lf 13087801408) (lf 2617434119) (lf 2617434119)) (lf 3837138962656239321096) (lf 1679555) (lf 15906676909)) (node (lf 10134659219) (lf 16040452239) (lf 14698586323) (lf 8255283261)) (node (lf 144128933447761928) (lf 4228358203) (lf 761947) (lf 3277119)) (node (lf 35736342700049) (lf 35738154827808) (lf 125909316706469) (lf 10940022812))) (node (node (node (lf 2751537159) (lf 15436636262) (lf 2751537159) (lf 2751537159)) (lf 368675) (lf 7315496973) (lf 9372022478413690945710)) (node (lf 46731190542357) (lf 97318390276241) (lf 121510599237829) (lf 17114587327)) (node (lf 972865490711134356) (lf 4094124085) (lf 121510666272924) (lf 3277139)) (node (lf 1368227) (lf 1859779) (lf 495453140528185382) (lf 12080021539)))) (node (node (node (node (lf 1597575) (lf 16643981347) (lf 1597575) (lf 1597575)) (lf 99517413499013) (lf 6912860231) (lf 7047258153)) (node (node (lf 9887797121271134789636) (lf 136353804124246) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288702989) (lf 14027448519) (lf 2056419)) (node (lf 117108257235077) (lf 1482805) (lf 122609976533143) (lf 3178773)) (node (lf 8117414157133615939732) (lf 864795044787683500) (lf 122610177982670) (lf 98965710602256))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 127005338443943) (lf 7047094341) (lf 876643)) (node (lf 2951623176328392572936) (lf 3288719375) (lf 14027448465) (lf 136905574121688)) (node (lf 10268893331) (lf 1098977826827436180) (lf 6241869907) (lf 3244331)) (node (lf 4362346525) (lf 17114341567) (lf 8634112179769926238370) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 126456722931776) (lf 11208302727) (lf 11208302727)) (lf 97318121824421) (lf 1794255) (lf 69826438291535)) (node (lf 12013723795) (lf 35737416622097) (lf 14698569875) (lf 8188035132)) (node (lf 17593863929864) (lf 4228341787) (lf 6241820749) (lf 3293509)) (node (lf 88521223381137) (lf 12953575585) (lf 9003074085041039229092) (lf 10469531676))) (node (node (node (lf 22541666230281) (lf 1925315) (lf 22541666230281) (lf 22541666230281)) (lf 483375) (lf 15906480325) (lf 1941737)) (node (lf 29139004465157) (lf 11879686289) (lf 9003002018649834406084) (lf 2040001)) (node (lf 102814874558611) (lf 4362575925) (lf 8523604059) (lf 3244397)) (node (lf 29140078370853) (lf 5167947781) (lf 127008828350631) (lf 548899))))) (node (node (node (node (node (lf 548869) (lf 14228414548) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 55531042021381) (lf 1071984270166769830)) (node (node (lf 84122371432583) (lf 117661971955796) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 1695823) (lf 1007715)) (node (lf 83418980840616371454885892) (lf 7084346957107568115856) (lf 9003002018649834291348) (lf 3227907)) (node (lf 1286173) (lf 4094074925) (lf 8523604047) (lf 3285391))) (node (node (node (lf 1409359877) (lf 105564391079976) (lf 1409359877) (lf 1409359877)) (lf 8412526040113757855906) (lf 47834057990151) (lf 16712016103)) (node (node (lf 112711552966797) (lf 136354743648356) (lf 112711552966797) (lf 112711552966797)) (lf 11879686309) (lf 13893165199) (lf 1728691)) (node (lf 117110136283269) (lf 32988906012692) (lf 999917328870719638) (lf 3178789)) (node (lf 4228128791) (lf 1564735) (lf 6241787937) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 125356405981236) (lf 13221798021) (lf 13221798021)) (lf 15503581351) (lf 57179973910536) (lf 2056427)) (node (lf 7674638256168252850312) (lf 12819243183) (lf 6107603027) (lf 8523833435)) (node (lf 14429642899) (lf 12819161239) (lf 14832853147) (lf 3211569)) (node (lf 4362346513) (lf 35738356260913) (lf 486445941139456068) (lf 125354526933016))) (node (node (node (lf 11208417415) (lf 14227767363) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 1679437) (lf 16040911055)) (node (lf 15944596496403) (lf 106114751783081) (lf 46734814781461) (lf 69827176546398)) (node (lf 119307280507017) (lf 16845889723) (lf 761885) (lf 3195211)) (node (lf 105563922038928) (lf 565315) (lf 1892455) (lf 126454307012636)))) (node (node (node (node (lf 9518817198302440767492) (lf 15302156388) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 125907840311429) (lf 7047274597)) (node (node (lf 92918464454789) (lf 15772319828) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 5436465167) (lf 811059)) (node (lf 99516339626131) (lf 11289668610479358230546) (lf 47834259308566) (lf 3326211)) (node (lf 3394471143134332092428) (lf 106115557187765) (lf 6376087639) (lf 3187075))) (node (node (node (lf 4630683653) (lf 117659019165736) (lf 4630683653) (lf 4630683653)) (lf 1368103) (lf 118211393151111) (lf 15638241449)) (node (node (lf 5301739535) (lf 136354877866086) (lf 5301739535) (lf 5301739535)) (lf 15906218149) (lf 8781650092566125265038) (lf 16712114357)) (node (lf 1677910035) (lf 103915996995749) (lf 136903762026649) (lf 3326245)) (node (lf 279240770828025870) (lf 69823350956079) (lf 51683221176352) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 136351522422836) (lf 2617319431) (lf 2617319431)) (lf 26940786663433) (lf 745551) (lf 7315497005)) (node (lf 1812111379) (lf 16040452263) (lf 6107586579) (lf 16846119099)) (node (lf 18143619768341) (lf 12752044182) (lf 9224371956933029675162) (lf 3227955)) (node (lf 2214830105) (lf 35738289143840) (lf 486445941139210276) (lf 136349643374616))) (node (node (node (lf 22541129293831) (lf 15301640259) (lf 22541129293831) (lf 22541129293831)) (lf 1044931881915957384) (lf 6241755205) (lf 140203773452495)) (node (lf 46732801122323) (lf 12953460911) (lf 46734747664404) (lf 17114816735)) (node (lf 119307817394313) (lf 1548349) (lf 121510330736797) (lf 3342667)) (node (lf 417827) (lf 1614019) (lf 495453140528414790) (lf 139648446742556)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 1026937276495052932) (lf 7047274537)) (node (node (lf 756683911430455428) (lf 126458199326806) (lf 756683911430455428) (lf 756683911430455428)) (lf 1417261) (lf 7449862223) (lf 2007267)) (node (lf 99516339658901) (lf 1532083) (lf 122610110881991) (lf 3260685)) (node (lf 103914386137229) (lf 106115557138589) (lf 8523604047) (lf 9663963152))) (node (node (node (lf 10000343173) (lf 15771959336) (lf 10000343173) (lf 10000343173)) (lf 10847144907794593103878) (lf 5436399685) (lf 1925227)) (node (node (lf 1187857) (lf 17046683755) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 663629) (lf 2039929)) (node (lf 47830433718279) (lf 846776247694688404) (lf 136354006204568) (lf 3326247)) (node (lf 423372451980951566) (lf 11732696719620923932718) (lf 6913040483) (lf 10939990040))) (node (node (node (lf 4764917767) (lf 116561118134336) (lf 4764917767) (lf 4764917767)) (lf 468396903785332744) (lf 1794253) (lf 15906480301)) (node (lf 12013707411) (lf 1450033) (lf 14295916691) (lf 7315628093)) (node (lf 17593863946260) (lf 4094124083) (lf 6241869853) (lf 3350935)) (node (lf 2214797329) (lf 106115691421857) (lf 128108474179749) (lf 92369446043676))) (node (node (node (lf 22541666164741) (lf 876611) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 14027432133) (lf 1958125)) (node (lf 29138736029701) (lf 11879686313) (lf 134705007239381) (lf 1148555359906676926)) (node (lf 972861642219094152) (lf 4094124061) (lf 121510263619740) (lf 3318163)) (node (lf 1466531) (lf 1613893) (lf 495452590436827174) (lf 12080930868)))) (node (node (node (node (lf 1335443) (lf 16644333688) (lf 1335443) (lf 1335443)) (lf 125906229502117) (lf 6912925767) (lf 8121032745)) (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 7315267629) (lf 14966989007) (lf 2056403)) (node (lf 117110136316053) (lf 33538661834773) (lf 999917878962176198) (lf 3227925)) (node (lf 8117414157133615939724) (lf 864795044787683484) (lf 139652943790286) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 11342766215) (lf 5436383241) (lf 1007723)) (node (lf 6493974569610265067656) (lf 7449485359) (lf 14027432081) (lf 2056315)) (node (lf 118207768879251) (lf 9002857884217955877012) (lf 6376087635) (lf 3260715)) (node (lf 270365) (lf 17114325179) (lf 1876069) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 12885778496) (lf 13355786375) (lf 13355786375)) (lf 128104447402149) (lf 1925327) (lf 69826438291503)) (node (lf 14161207443) (lf 35737416605737) (lf 8043744303020015894674) (lf 67077457805372)) (node (lf 88520954929301) (lf 12819341499) (lf 761941) (lf 3342661)) (node (lf 106113677893785) (lf 12953559201) (lf 8707908163813707907236) (lf 13087506460))) (node (node (node (lf 1677860873) (lf 16643981379) (lf 1677860873) (lf 1677860873)) (lf 876591) (lf 13758931085) (lf 1941681)) (node (lf 46732801187861) (lf 106114751733905) (lf 8117540287063797563540) (lf 17047683264)) (node (lf 120407060603027) (lf 35738221912093) (lf 778331) (lf 3309933)) (node (lf 55528357437477) (lf 6778691653) (lf 131407143297191) (lf 1597475))))) (node (node (node (node (node (lf 548871) (lf 14362001443) (lf 548871) (lf 548871)) (lf 55528894275589) (lf 97926681115943859833552900) (lf 1071983720075411622)) (node (node (lf 92918464454791) (lf 125358553464916) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 5436465223) (lf 1007699)) (node (lf 86321931657363) (lf 1466419) (lf 1761367) (lf 3252619)) (node (lf 33537319477275) (lf 4094074909) (lf 778319) (lf 3309935))) (node (node (node (lf 4630585349) (lf 11274838056) (lf 4630585349) (lf 4630585349)) (lf 8412490009117514285188) (lf 56630687883271) (lf 15638257833)) (node (node (lf 918828891648401540) (lf 139653278580836) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685025453) (lf 16040845519) (lf 1126034062429536434)) (node (lf 6641530511650192507012) (lf 29140413874196) (lf 136903762043093) (lf 3195173)) (node (lf 6375612439) (lf 4362592315) (lf 6308986960) (lf 126453501706256))) (node (node (node (lf 7231862348606289805445) (lf 126455917625396) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503515783) (lf 647245) (lf 1941613)) (node (lf 7674638256168252833928) (lf 11879702671) (lf 5704933395) (lf 8523833403)) (node (lf 14429642887) (lf 12752142502) (lf 16846151899) (lf 3244337)) (node (lf 270353) (lf 35738221944865) (lf 486445941139456036) (lf 126454038577176))) (node (node (node (lf 13355901063) (lf 14228676692) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957412) (lf 5436448837) (lf 16040911023)) (node (lf 29138736029715) (lf 97318524493969) (lf 51132995510293) (lf 69827176546366)) (node (lf 88520954912905) (lf 12550824091) (lf 6241820749) (lf 3244363)) (node (lf 1335331) (lf 581699) (lf 61029808365639) (lf 10469859356)))) (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 125908377182341) (lf 57731273498665)) (node (node (lf 92919001325701) (lf 136353669906516) (lf 92919001325701) (lf 92919001325701)) (lf 1532067) (lf 6375989319) (lf 679987)) (node (lf 117108525670547) (lf 1482931) (lf 51682885550102) (lf 3350935)) (node (lf 88521223397525) (lf 106115557187741) (lf 8523604059) (lf 3219847))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 56628003282983) (lf 127008023044231) (lf 136904835899561)) (node (node (lf 9961593105863934074886) (lf 139653412798566) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 12684992653) (lf 1712209) (lf 16443547861)) (node (lf 47830433718291) (lf 99517816152213) (lf 136354006221012) (lf 3211559)) (node (lf 423355958903881742) (lf 8523358271) (lf 6308888608) (lf 139647641436176))) (node (node (node (lf 4764803079) (lf 139650057355316) (lf 4764803079) (lf 4764803079)) (lf 26940786647049) (lf 12175328519692063703106) (lf 13429720636300764741676)) (node (lf 5570207763) (lf 12819226767) (lf 102157552558725185994768402) (lf 1144052309766652090)) (node (lf 13745439023113) (lf 104465551376534) (lf 1810525) (lf 3277107)) (node (lf 2214830097) (lf 292768064666468384) (lf 128108474425541) (lf 139648178307096))) (node (node (node (lf 22541666164743) (lf 15302418532) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915941000) (lf 7315497029) (lf 140203773452463)) (node (lf 15944596496389) (lf 11879702673) (lf 50583239688212) (lf 17114816703)) (node (lf 720660063086346376) (lf 35738222026805) (lf 121510666338508) (lf 3162451)) (node (lf 811043) (lf 1630403) (lf 495453140528414758) (lf 11274616867)))) (node (node (node (node (lf 1204359) (lf 1335403) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 1630279) (lf 8121032805)) (node (node (lf 756688309476966532) (lf 14362173526) (lf 756688309476966532) (lf 756688309476966532)) (lf 3288703013) (lf 7449731087) (lf 2007251)) (node (lf 117108525703317) (lf 1466515) (lf 122610110881943) (lf 3293455)) (node (lf 6936696433977169445004) (lf 106115557073053) (lf 140202699612375) (lf 10939924496))) (node (node (node (lf 11074084997) (lf 136350717116456) (lf 11074084997) (lf 11074084997)) (lf 11745435815) (lf 4765294601) (lf 893035)) (node (node (lf 44533509398541) (lf 17047576702) (lf 44533509398541) (lf 44533509398541)) (lf 3288719399) (lf 5436448785) (lf 16712114393)) (node (lf 5838659603) (lf 1098981675319574692) (lf 1794139) (lf 3162411)) (node (lf 1318945) (lf 12953575611) (lf 106993846205060452603936802) (lf 92369177608216))) (node (node (node (lf 4765048839) (lf 117660629778496) (lf 4765048839) (lf 4765048839)) (lf 468400752277372936) (lf 1925325) (lf 1067481769849749676)) (node (lf 14161191059) (lf 35737416622121) (lf 14698602707) (lf 8188166236)) (node (lf 13745371906056) (lf 4094124059) (lf 6241869909) (lf 3178821)) (node (lf 4362346521) (lf 12953575613) (lf 130307497435301) (lf 98966515908636))) (node (node (node (lf 1677795333) (lf 1925187) (lf 1677795333) (lf 1677795333)) (lf 876589) (lf 14832771277) (lf 1958097)) (node (lf 46730922074117) (lf 106114751766673) (lf 134704738771141) (lf 2089209)) (node (lf 972865490711134344) (lf 35738221977645) (lf 1826911) (lf 3309923)) (node (lf 1859747) (lf 5704884293) (lf 131407277777063) (lf 12885426211)))) (node (node (node (node (lf 1597587) (lf 17046683683) (lf 1597587) (lf 1597587)) (lf 125905692565637) (lf 5839052807) (lf 15638257893)) (node (node (lf 95118293082253) (lf 126459138850916) (lf 95118293082253) (lf 95118293082253)) (lf 4094009381) (lf 14027448463) (lf 2056371)) (node (lf 99516339626117) (lf 29140480991253) (lf 999917878962176150) (lf 3277077)) (node (lf 8117414155484147122316) (lf 864795044787617948) (lf 6376104017) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 15503532199) (lf 57179973926980) (lf 1941739)) (node (lf 7674566190327676371080) (lf 4228243495) (lf 114912791199888) (lf 1040507)) (node (lf 10268893319) (lf 1098981675319459988) (lf 4501428942933745877018) (lf 3309867)) (node (lf 2214797329) (lf 17114325167) (lf 59930162520101) (lf 13087473688))) (node (node (node (lf 10134610055) (lf 15772155968) (lf 10134610055) (lf 10134610055)) (lf 97318121824393) (lf 1794243) (lf 13503516619794991923246)) (node (lf 12013756563) (lf 35737416572945) (lf 1744981) (lf 7248511036)) (node (lf 84122774184073) (lf 12685107355) (lf 6241820701) (lf 3211591)) (node (lf 106113677893777) (lf 12953460897) (lf 9003056068993060733092) (lf 116558702215196))) (node (node (node (lf 2751602697) (lf 16644595832) (lf 2751602697) (lf 2751602697)) (lf 10994736881380318609442) (lf 15906611405) (lf 1908945)) (node (lf 46732801122309) (lf 12953460905) (lf 9003002018649834406036) (lf 3162371)) (node (lf 120409073885339) (lf 4362575917) (lf 6376054863) (lf 3342701)) (node (lf 29139809902597) (lf 5704818693) (lf 1071984270166999238) (lf 1335363))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55245dc41d0a11 0x1a6419f48bd81f2 0x86c1cc8335866a 0xc3c1a448bf823e) (w 0x47c10a83349183 0x231635f86e89187 0x13a2463c4c30a15 0x1ba2464c6d70d0e)) (q (w 0x160c28748cb8d0e 0x233e1ca8338919b 0x16aa468c6150881 0x1a542f148d38ac2) (w 0x1a8c30045dd8bba 0x6841af81828bc7 0x1a3c28548d58332 0x141434b84fc91af))) (q (q (w 0x141626184ea89fb 0xc9246cc6bf0db5 0x4cc46648db81e2 0x237e2da85ec91bb) (w 0x1d92470c11d09fd 0x1a2c2e448e38f1e 0x239e34386e491cb 0x1acc47048e98a12)) (q (w 0x85c451829291c3 0xa4a475c1f1041e 0x4743ef48ed841e 0x4540b748ef8fae) (w 0x23ce178829291e3 0x23d6427811d1121 0x113c39f87750ed5 0x19ac14948f784fe)))) (q (q (q (w 0x8f41a548f98c82 0x444189833891f7 0x23fe088802091fb 0x124e249849711d1) (w 0xd2224bc20f0669 0x1c3c3a048e9874a 0x77441d474184fe 0x1aec34b85209203)) (q (w 0x241626884fe9207 0xd32483c3bb0691 0xc5c1a44909847a 0x243634685c89217) (w 0x2102487c3a507a1 0x23be4778115022e 0xce2488c6990695 0x24563598913861e))) (q (q (w 0x8248bc2a50525 0x181243fc81d10fe 0x8dc1a64919847e 0x24761de82929237) (w 0x9aa48fc2ff04dd 0x1ba2490c1f103e6 0x1a941a549238d8a 0x249e34784ec924b)) (q (w 0x19ca39fc73f04fd 0x5f42a649298946 0x232c285492b89b6 0x77408a8178925b) (w 0x24c62b2818c925f 0x24ce0f981f50695 0x220c09f813b0041 0x15941c386da926b))))) (q (q (q (q (w 0x23fe09288fe926f 0x215a49cc5650db5 0x191c341493b8df6 0x24fe37b8890927b) (w 0x21524a0c6f70f9d 0x41c01049438df6 0x44c0bc49458226 0x252616f87a2928f)) (q (w 0x25024a5c6cd0d4d 0x14224a6c6db0d7e 0x7242d5494f8b06 0x113c471878092a3) (w 0x9424a9c65f11c7 0x17e435d495583f2 0xebc1e849578d56 0x1c124adc1c912b3))) (q (q (w 0x3439d895d8f16 0x25862a7850292bf 0x16044b1c3af1189 0x344ae876692cb) (w 0x25943e1495d889e 0xd241b286ce92cf 0x1eea4b4c3170d4e 0x255c29386fb12ce)) (q (w 0x23b6476833a92af 0xcea4b3c6850b8d 0x255c4a0496b861e 0x255e2c085089283) (w 0x255a4b6c3fd09d1 0xdb419c496f8986 0x25ce10085c892e3 0x1c324bac5890b5d)))) (q (q (q (w 0xc4c070470d8e1e 0x13a434585c48e1f 0x47c086802092ef 0x1ec418789798672) (w 0xdb41bd83810f72 0x1b3418a86a692f7 0xfbc4bd86da92fb 0x1f042ae806903e6)) (q (w 0x1afc37d87bb1282 0x25324bdc6f70f9e 0x1ee437d87bb06f6 0x1f042ae897b0d5a) (w 0x80412849419282 0x25ee18a8292929b 0x13aa4b1c57712c5 0xc9a4bfc55f01fa))) (q (q (w 0xdec36d498183f2 0x17224c2c6bf1307 0x16ba4c3c2010c36 0xff442c49898972) (w 0x263632885d89317 0xf4a4c7c6cb0525 0x4cc0ac499186f6 0x2044cac1c31327)) (q (w 0x264e0408992932f 0x1b624ccc2d507a5 0x8fc415499b8c8e 0x267e0958158933b) (w 0x2044d0c61b04a9 0x12bc2d849a38402 0x269e32386d6934b 0x1c1400649a98bb6)))))) (q (q (q (q (q (w 0x1aa44d447058e0e 0x26a634784ea8e0f 0x13ba4d5c6a90bb1 0x26be42c89ad87fa) (w 0x56a4d4c9a9064d 0x11024d8c0810386 0x16242d549b38c36 0x26de1fe8440936b)) (q (w 0x5624dcc0810c36 0x11d420849bb80f6 0x26f62ed8683008a 0x118c4dfc4d71295) (w 0x18fc32986510526 0x26ce04089b29383 0x26ca4e1c3fd1089 0x1d043c449c5882e))) (q (q (w 0x27260958154938f 0x1a0a4e5c46f0dad 0x269434149cd895e 0xf4416a89a7134b) (w 0x273e35f855d03ae 0x7cc122897b0691 0x1aec31f851913a3 0x17e435489ab0ca6)) (q (w 0x1aea4e9c3f50bf6 0x270c35688c10a32 0x260c4e783a513a6 0x157435f85fd0bf2) (w 0x27441a089c0939f 0x18fc32981f3048a 0x1aa44de89aa8683 0x115422b8968937b)))) (q (q (q (w 0x176c02280210822 0x14441a089699356 0xfbc35486bb0a32 0x17ec2fc806903e6) (w 0xd0637084df0856 0x26924e0c0450829 0xd9414949a58aba 0xc3c35388c10c8a)) (q (w 0xcda4e9c2a5044a 0x157427749d5861e 0x2766040825693af 0x3e442288230c36) (w 0xb5415389d513ae 0x27761b286a693b7 0x7cc14989d1062a 0xc3c42549df848a))) (q (q (w 0x277c32286a71306 0x14444d289d313b6 0x8b40f986b70a32 0x15742fd85fd0bf2) (w 0x274e122823f03ae 0x273c42289c51045 0x1afc2ae89830682 0xc4c01049c5847e)) (q (w 0x278619c88c313b7 0x271435689d30d75 0xd044e786bf0bf2 0x157435f8941134e) (w 0x271637d883a934f 0x27164e280f909dd 0x146428886a912d1 0x25a61f786a90d76))))) (q (q (q (q (w 0x277a4e7c6fb1315 0x18fc15685190a22 0x1aa44d585df0d76 0x17e44e283f5139e) (w 0x9fa288c55d0bf6 0x14444a0495f92be 0x27524e2c9a70a23 0x7cc4b449cf843a)) (q (w 0x1b5a4b4c6f700d2 0x136418986a70d7a 0x7cc1f782210042 0x274e32386a900d2) (w 0x11ec208804312d5 0xfbc4b489d30bbe 0x1bec43149698d52 0x3e4344832493a7))) (q (q (w 0x218a4c1c98306f6 0x15744c189df8dee 0x279637b884e93c7 0xd044b486fb13c6) (w 0x137c4a085fb0bf2 0x1bec4ef43418aba 0xc6c4c1851092d3 0x9fa288c55d1282)) (q (w 0xe9437a473b8e76 0x13ac34386d693c7 0x27a634285c493cf 0x157437b89ad114d) (w 0x27b6040844093d7 0x26be2ae86fb135d 0xa4a3b3c767089d 0x269c4d749ef871a)))) (q (q (q (w 0x20924d7c34113d6 0x262c42c84171366 0xe4414949eb8df6 0x8ec4f089f18732) (w 0x1bec42f87d913d6 0xfbc4d389c50d5a 0x38c1a0806903e6 0x269e4a089af01e6)) (q (w 0xcfc19c821513b5 0x217c4f887d8867f 0x276e37b88b6938b 0x276c4f886f70fd9) (w 0x1a7c1b088ec93b7 0x276c19f48ed8c8a 0x1a40f983ef0476 0x12e43d7433f8d5a))) (q (q (w 0x278634386da93b7 0x26e441c49eb89d2 0x105c19f86f7114e 0x269c4f280f301c6) (w 0x25041a08511135e 0xd06035815a867f 0xce2288c927064d 0xdc04b49a78082)) (q (w 0x26e61548338935f 0x6824f9c0f9064d 0x1f43cc49f5813a 0x7343ec49f78102) (w 0x1a2437449f983ae 0x27f62ad84e893f7 0x1bfe38086ff0019 0x1c0618789f112f1))))))) (q (q (q (q (q (q (w 0xf824bcc0dd0d4d 0x105c46e49ff86da 0x280e2af85aa9403 0x143a502c1cd0b55) (w 0x260c49d4a078256 0x157450088431413 0xe944604a0b8d5a 0x19144c74a0d8256)) (q (w 0x7a40f689f2931f 0x28042ae8a0893e7 0x24ea504c941067e 0x13ac34386db0702) (w 0xfbc12287010fc2 0x282c2ae806903e6 0x280450488431132 0x1c02507c941067e))) (q (q (w 0x1f84380c1f3048a 0x28244218a0f01e6 0xfbc5058a011132 0xcfe19f894100d2) (w 0x4ac500c0e302a9 0x282e46e889c9413 0xb0c32f83a9138d 0x26824e3c6e50dd2)) (q (w 0x283446549a18402 0x28362c089570a1e 0x215a507c40f0bbd 0xf4c4314a1187a6) (w 0x285604081589427 0xb545088a0d1425 0x8411086570d06 0x27e437a86a709aa)))) (q (q (q (w 0xa4c1c6836106ba 0x117424d84a10e02 0x149c1b6843108a2 0x25ac35d83390552) (w 0xfbc47f8245061e 0x17e403481f3082e 0x1ab44a085fb0bfa 0x28362c085aa91ff)) (q (w 0x159437b88d91121 0x284619f88ff0702 0x223450887010fbd 0xcfc1f780690d5a) (w 0xcfc47f894311fe 0x23fe34c83488e03 0x221a508c0f502b5 0x26f61f789bd1342))) (q (q (w 0x1bec42a837b1335 0x266e37b88910d7e 0xdec4cd89991379 0x20437d885503ae) (w 0x17ec2fe85f9045a 0xcfc38088411282 0x10c219fc33f133a 0x27c06145fb87de)) (q (w 0x266634486da8e03 0x39c0aa499b864a 0x26f635f8936933b 0x2502509c2fb0185) (w 0x215c11f88251326 0x264e4a081c30df6 0x264c50bc5270d75 0x264e19f86ab0bf2))))) (q (q (q (q (w 0x231250cc40f09f9 0x28761d78a1b8b12 0x82505c4171416 0x38c2814a1f8066) (w 0x10ac5054a21864a 0x1a9a4a0c6f71282 0x264a505c4d5062e 0x8fc41249419282)) (q (w 0xfbc50b84309327 0x17e419f89410d56 0x22c05f433f80d2 0x250635586ba8863) (w 0x14ac35d4a238a5a 0x289e07e8324944b 0x2272514c37b0645 0x25442bb85830a3e))) (q (q (w 0x157435b869712d2 0x22724b4c6ab1122 0x25a40958143119a 0x162428748cd882e) (w 0x105c4a8893b12d3 0x28ae0a1812b0b12 0x28ac2ae850f1109 0x162420b812b0286)) (q (w 0x38450f819e9457 0x7741e0836306ba 0x1f7c4a2817302ea 0x287e2a7855d0aca) (w 0x16aa516c1bd0b55 0x25140b98a2f836e 0x251437d87d8928b 0x23fc50f8951145a)))) (q (q (q (w 0x1aac34c869707de 0x1aac51585890d6e 0x1a40f98245119a 0x134428f48cd867e) (w 0xda41b386a6928b 0x1ba41d7894286cf 0x105c4b785890d7e 0xda619f85f91446)) (q (w 0x22142ae89511275 0xcfc2fc8a2306d2 0xcfc2fc8a250b12 0x160c4a84369919a) (w 0x157444e89d3143f 0x288c35d88910a56 0xcfc2fc88cd06d2 0xda604e8430867f))) (q (q (w 0x1bd2218c35f0735 0xf4a2fcc6cb077a 0xe1c3ec48cd85be 0xcfe37b833e9457) (w 0x2542518c6ad0d75 0x28d62ae8a338b12 0xce44f7c39313dd 0xaa41cf4a37848a)) (q (w 0x28ee2c185aa9473 0xe761ce82850745 0xe8e2ef847b0bb5 0x140251ec3f509f9) (w 0x72c1e94a3f89a2 0xebc3744a418702 0x15a436d4a438b26 0x285e3558a16948b)))))) (q (q (q (q (q (w 0x522523c2cb0165 0x31a524c01d0032 0x10744b44a4b836e 0x143434585ec92d3) (w 0xa0414283c0949b 0x18842dc8602949f 0x44007814894a3 0x295604f81a094a7)) (q (w 0xa4a52bc699068d 0x269c4ea4a598cde 0x148252dc30f134f 0x21fa52ec14509b2) (w 0xe5c1494a5f828a 0x1afc5224a61871e 0x19c034834a948b 0x34c020887e94c7))) (q (q (w 0x2996187833913aa 0x299e32d865d11ed 0x1802534c68b0be1 0xb241244a6b8b72) (w 0x1a94492834914db 0x29c611685ee94df 0x29b2539c05b02ed 0x14841a5834914c6)) (q (w 0xdc19d4a6d8286 0x24ca53ac11902f2 0x29b65368a778286 0x29e632c84170c0d) (w 0xd2a53dc3a51189 0x5ca53ec22d0256 0x1aea53fc177006a 0x2a0e3108a818d52)))) (q (q (q (w 0xcec19c835d1471 0xff42b484e89473 0x2a1e1228346950b 0xd1a544c41d0a1d) (w 0xfd42e44a8b8776 0xd401b8334951b 0x2a462c988c4951f 0x245a549c41d0a19)) (q (w 0x1743014917858a 0x2a5e08e8500952b 0xcda54cc593118d 0xcea54dc6950d46) (w 0x2a5a54ec6950d46 0x3254fc6b309a2 0x187c301470d8e1a 0x1fc2224aa18b72))) (q (q (w 0x50c54c88989547 0x91c1a54aa58256 0x2aa61ae83c0954f 0xcea48ec3bf1239) (w 0xd1a555c6b10442 0xb241a54aad859a 0x17ba557c30f1182 0x2abc5544ab18b6a)) (q (w 0x26e419d4ab39182 0x2ad61d2834c9373 0x291255bc3610d4d 0xe941a34a458702) (w 0x2aee48e88c09573 0x107455ec5b50be1 0xc3c5598338957f 0x2b0e1dd88c09583))))) (q (q (q (q (w 0x2b1602d80610179 0xd1a563c0d70d4d 0x16e42ff4ac980ca 0x2b3601c85009597) (w 0x89a567c6bf0dcd 0x291a568c03d0556 0x7c45684a4780c2 0x1b3e32286ce95a3)) (q (w 0x10ca339c6410ce5 0xfcc2dd443387de 0x13761f884dc8b77 0x104a208c3ed0821) (w 0xfb420a441387da 0x9260f98248882b 0x89a32bc63f0cad 0x7c4111422783e2))) (q (q (w 0x8a60f882288447 0x892115c1f10455 0x1904494422583e2 0x2b4e35689d49253) (w 0x25aa4e0c3ed1381 0x14a454f496b8d5a 0x245e0f88916953f 0x193a467c115119d)) (q (w 0x7ac119464f8c6e 0x8d60f582348467 0x133a186c1ed0619 0xf9420344cf87d2) (w 0x10a61f38428880f 0x1982104c1e90411 0x18e432f46618c72 0x16de31d85b68cbf)))) (q (q (q (w 0x832105c1e90415 0x208449a420d83d2 0x27163fc89c4926b 0x283a1b4c1db06d1) (w 0x1acc54b4a0f8d5e 0x2afe3068abe952f 0x23b256ac13312d1 0x164424948ed8d26)) (q (w 0x2b5e2b28a2c8927 0x32533c63914cd 0x1c0c006470b8e16 0x36384800c8e07) (w 0x9fa384c73704fd 0x1cf413f47378e72 0x1ce63a6830c84ff 0x113a186c74f0619))) (q (q (w 0x1d94227473d8ec6 0x1d3e3b4844e8e9b 0x113a3b1c76b089d 0x1dc4267444f8eda) (w 0x1da63b984ce8ecb 0x16da267c76f099d 0x1e3438445b78eee 0x1cf63c6873c8e13)) (q (w 0x1c9a267c78d099d 0x1e3c38147278f1e 0x1cde3c787368e07 0x1c723a6c78f0e99) (w 0x1e2c394471d8f16 0x1cc63c587308e53 0x1d823acc78b0eb1 0x1e2c39c47618f16)))))))) (q (q (q (q (q (q (q (w 0x1d963c587648e73 0x1d2238ac7850e29 0x1e1400647498f0a 0x9fe3c2827e801b) (w 0x1c4a3a7c7850e9d 0x1dd438b47138eea 0x1c863ba87208e2f 0x1c2a3adc7750eb5)) (q (w 0x1dd43b1470b8eea 0x1c663aa87188ec7 0x1cd2396c7550e59 0x1d5439147358eaa) (w 0x1d2e3aa874a8e47 0x823aac87b0041 0xfc4010445988b2 0xfb61f6802087e3))) (q (q (w 0x823b5c7fd0041 0xf8c010476d90f2 0xfbe1f7802087c7 0x821f9c3f30041) (w 0x117c010445388a6 0x1dbe414802088bf 0x823b8c86f0041 0x214c010477390ce)) (q (w 0x1dde44180208eeb 0x823c2c86b0041 0x1efc010478b90e6 0x1e3e41f80208f1b) (w 0x823d0c7a10041 0x7c23140218fba 0x1efe4008462803f 0x118a00ac01508c5)))) (q (q (q (w 0x20643df401b8036 0x1d5640c875488c7 0x1daa2ddc1f70b75 0x205c3b6476b83ce) (w 0xf8e3ff83e28edb 0x296a1f9c1f707e5 0x7bc2db47bf8d5a 0x1dbe3f8876e8b6f)) (q (w 0x1dca3b8c80d0ee1 0x1fe43ba4773900a 0x1dde41087768eeb 0x1e2a3c2c8090f09) (w 0x1ed43c6478b9022 0x1e3e3fa878e8f1b 0x823cbc7970f41 0x27441a640218fa6))) (q (q (w 0x1f760e489748f43 0x1ff609f813b0ee9 0x200636f86470bc1 0x13f4280854f0d42) (w 0x243419148298d5e 0xc244af483f8402 0xdc11348538616 0x21fa433c33b1372)) (q (w 0x22cc00a801b003e 0x4fc09d83ec90d7 0x4fc09d887e90df 0x21e611f860290e7) (w 0x1b2c4dc839f0671 0xc4c19d487b8d3e 0x24741a44883842e 0x27461d783cc92eb))))) (q (q (q (q (w 0x1c1252dc37907a5 0x142c28784cb083e 0x2b6e1fe88a695b3 0xc3c56ec2150675) (w 0x2b8630b88a695bf 0x21ea571c617110d 0x8f41f8487b8d26 0x185c4224ae5924a)) (q (w 0xd1c1de891695cf 0x189c2f1826d04d6 0x178a574c23f0cc6 0x1dba575c6630c4e) (w 0x1e3a576c13f0276 0x1802577c13f0276 0x2bce3318af1847e 0x140a57ac62d0b72))) (q (q (w 0x2b141a54af787ea 0x2b440d04af9828e 0x1a1436b4afb866a 0x13144ae4afd8b8e) (w 0x3cc2774aff898e 0xcd40fc85c89603 0x13bc27480e30d16 0x2c160378afe9607)) (q (w 0xc92583c5770a49 0x8c44af4927924e 0x8b4128495f845e 0xbac1494b0983f2) (w 0xe941f042eb85ee 0x248e2bd892285ef 0x56a585c10d0ee5 0x15f42d54b0d81de)))) (q (q (q (w 0x7ac0f48250961f 0x22cc17587ac9623 0x1d458242eb903a 0x157c079815b09d6) (w 0x2c4e2a884e8960b 0x154458ac57b0b55 0x94453e8154962f 0x2c6e2a88b0e9633)) (q (w 0x2c76074812d02a9 0x21aa58fc54f0b55 0x7e419e4b218b2e 0x1c7a591c30f01c6) (w 0x155458a4b25801a 0x7e40718b18962b 0x2c6618789d50672 0x2c9e088812507c5))) (q (q (w 0x31a594c12509fd 0xff42224b2b813a 0x6c3bb4b2d8102 0x2f2597c8b7002a) (w 0xec43744b31813e 0x3dc20280309667 0x562018c20300ea 0x2cde0378b358262)) (q (w 0x7a40f785c71015 0x2cee0fc89d49673 0x1dda4b0c0e312c1 0x15742d84b3d828e) (w 0x18dc31e86d8967f 0x2d0e3a8838a9683 0x104a5a2c3bb0de9 0x140c5a3c47d007e)))))) (q (q (q (q (q (w 0x2d2635981230342 0x1b6a5a5c63d0dad 0x2d3e1ba8b4d8d86 0x1b9a52fc14714bd) (w 0x13a25a8c2b9057a 0x1baa5a9c3e907ca 0xb8a5aac2b9057a 0x257213bc27704fa)) (q (w 0x2d6658d8b578262 0xcf25adc0e302b5 0x14c12a4b5d861e 0x1d0a5afc06f02b2) (w 0x2d8e1718b618e12 0x56a5b2c02d02b5 0x2da60718b678102 0x2dae1f383e51365))) (q (q (w 0x1cea5b6c63b0b8d 0x2dbe1ac87398e72 0x2d2a5b8c20304a9 0x7a412a4b4b8c6e) (w 0xa6436f4b7383d6 0x25da5bbc64b16eb 0x27aa5bcc6490806 0xb8c13d83fd0716)) (q (w 0x2c6c39e87430ea2 0x12245bb8b4b160a 0x9ee5bc8b530b62 0x9ec1c5c08116e5) (w 0x1d461b88b4c84f7 0x12245a58b1b11ed 0xe2c3a88b530b62 0x2de45bb827b05ae)))) (q (q (q (w 0xc40748b5884f7 0x2dc0ad815916e6 0x2d4c5bc827b00f6 0xc62d884891696) (w 0x19245b5857d0e99 0x2d8c3a286c30dae 0x12245bb8b4b05c6 0x80c38240b78b62)) (q (w 0x56412a812d0262 0x220213dc7670102 0x9ea582c8510df2 0x2c142448b4b0afa) (w 0x27a436b427b8b62 0x9ea582c64908ce 0x16c458280b7056e 0x23da05bc38b0386))) (q (q (w 0x12245a58b6b0afa 0x9ee3a885b1160a 0x2ddc05b82d70716 0x16fc34840b78386) (w 0x2c9659281048b7f 0x16c42c484b9016d 0x70c2d540b78386 0x17c205bc0b716b3)) (q (w 0xadc5584b7780aa 0x3dc0ad4b7b857a 0x16d42e34b7d80ea 0x123c24a85ec96ff) (w 0x2d9603a8b649703 0x17125bbc05316ed 0x20412a4b838b6a 0x2e1e2588766970b))))) (q (q (q (q (w 0x138c29d80cf099d 0x18f431c86e4899f 0xea436386e889c7 0x2e260988b248a77) (w 0x6d615c82bb0369 0x140a15dc5b516ed 0xd5c0d94b8b89a2 0x1c1439d83a7079a)) (q (w 0x20422141b3966e 0x16bc24586e486af 0x18dc5b64b8d8b0a 0x192c14c86d896db) (w 0x2e461d483cc971f 0x2e4e268812315ed 0x200c3e885c90d66 0x2ea5cac1e903de))) (q (q (w 0x1b442df4b978972 0x1b464f486d88b7f 0x9dc39e84b10885 0x1c543a4809b172e) (w 0x1c6c38f805500a2 0x56c0658105164a 0x158418d81c302b2 0x15945b58b950aa6)) (q (w 0x93c14b854f0aba 0x32c5c440518406 0x1440eb815902b6 0x2e5418d824f0406) (w 0x153c2ae856516d6 0x26e0658b2480a3 0x161c0d9848d0b5d 0x6ce0eb870d089e)))) (q (q (q (w 0x1732127c04507d9 0x4b40d942778daa 0x2e545b585530ac2 0x2db42a7855d0aca) (w 0x1cda0d9c1d716be 0x8d41e6872f074e 0x17242e685b50daa 0x2db403a8b6504aa)) (q (w 0x15742b28b950366 0x6ce0eb8b5f0a9e 0x1c561b883a70799 0x161c2d7848d035d) (w 0x2c94066871511ee 0x6cc0ac815500ea 0x2dac2a985610636 0x153c2ae8565172a))) (q (q (w 0xb740eb8b5f16da 0x6ce05b805105ae 0x2e5418d809b16cd 0xb8c3988746891b) (w 0xadc2da829d046a 0x2d9412a85c90b9a 0x2ea246c48d00ea 0x1cbc3a684b3015a)) (q (w 0x2d942e485b5046a 0x56c0658b250052 0x123403d82d904aa 0x28545b68b950636) (w 0x1112014c1c316be 0x259c5c740ad8972 0x6cc01440bb8c96 0x154c2b28b6b00a2))))))) (q (q (q (q (q (q (w 0x2dc2a7855d0ac2 0x1494378859c8053 0x18cc341830f069e 0x114422a847b045a) (w 0x10a420982550bca 0x26c3b080230056 0x56c3b3812b00aa 0x1694258841702b2)) (q (w 0x2042228441095e 0x13440918b8b07ea 0x159444387e30d66 0xc6c2ae85610aa6) (w 0x202c45082d50496 0x1462a7802910da 0x12d42208b65080d 0x134429284170102))) (q (q (w 0x4ac50a40b7910e 0x8345af870c8367 0x5640ad8b650196 0x1d7404084410e5a) (w 0x6cc29280b7082e 0x1344436880b0636 0xac12a40b7910e 0xb740eb80b685b3)) (q (w 0x3a406884ea816f 0x1ca41068b5e891b 0x1d4439f873b0e16 0x202c450831b091a) (w 0x28540eb8b7d10da 0x2dc0eb82dd05ae 0x75c2d585b10aee 0x12362c488a6816f)))) (q (q (q (w 0x5400f801b0ee1 0x216437c848c8de3 0x1d1e32786d6891b 0x16aa4b3c29d16e9) (w 0x14405b81c3091a 0x12c42d740298052 0x2de33186f480a3 0x962246c3f51715)) (q (w 0x9624f4c20300ea 0xeac1e84b5f8102 0x56c029809a96cb 0x204588825702b2) (w 0xc6c2b289e916d6 0x2e26116825696eb 0x9625bac02916e9 0x2dd2591c15b1646))) (q (q (w 0x48c2814b758aba 0xe943744b8f89a2 0x2dd60e18b74972b 0x148a127c1f1049d) (w 0x15f43b34b978aee 0x113c32587409733 0x2e762c488909737 0x2e7e233846b12ed)) (q (w 0x2b0a5cbc417172d 0x14c57f4ba18256 0x95c5a984e90c6e 0x2e7c258897702b2) (w 0x7a40ad80f7088a 0x25de04083fd04b2 0x197a5cfc6bd0de9 0xc0c3d74ba38f06))))) (q (q (q (q (w 0x2e9e1c083d2974b 0x17125d4c3d110a1 0x113a5d5c6370c76 0x32c3868b4b0afa) (w 0x5640ad825700a6 0x12240408b6b096a 0x2c444f485b10b56 0x15ca5b5cb750052)) (q (w 0x1fb25bac50108f2 0x70c5b54bad8df2 0x4ac116834e96d7 0x56412b8699175f) (w 0xdb404083a51646 0xa40eb83d107a6 0x2322591cb6b10b2 0x25725d8c46708d6))) (q (q (w 0x2df458d8b37163a 0x2e865d08a1492bb 0x1acc3f183951631 0x2ece2b289b49633) (w 0x1df43274b199632 0x2ede1518bb58ec6 0x16c446c86d71762 0x2c5e35f8b170aba)) (q (w 0x2e3458b8b19110d 0x229c43688a10d7e 0x1e2432f4b179742 0x2c8c0e18b169633) (w 0x16aa014c02916d6 0x11ac47b4b178aba 0xa630e80289647 0x1d7c1168b710e05)))) (q (q (q (w 0x179433184290c0e 0x1b0436d4b6b882e 0xdb4227855516e3 0x80c5ae809b0e1a) (w 0x22542da85c903f2 0x15424384b516d6 0xfd43508441088a 0x137c35984fd09fe)) (q (w 0x225c43488070636 0x2dae06580e30c32 0x2cb425884b512b9 0x2c54227495d8c32) (w 0x2e86065809b0e1a 0x1a142da8589138d 0x80c4f485c905ba 0x15424384b51742))) (q (q (w 0xfd444e8441088a 0x257444284fd16d6 0x2040ac815b01c6 0x201c18d814b0a66) (w 0x186442b889710d2 0x9ea4aec0291126 0x18642d582d705ba 0xafc4aa8b5c938f)) (q (w 0xdfc3f0827b0246 0xf4c1e88ba706da 0xdc45c8427b938e 0xb5c16e873e92ab) (w 0x199c1228600938f 0x16ac403827a93d3 0x153c359861910ae 0x9ee014889312ba)))))) (q (q (q (q (q (w 0x9ec442803112ed 0x25742a785ab0636 0xc601488930c32 0x1acc1ca81231225) (w 0x5400d878484f7 0x1f824aec899003e 0x15742b2888504f6 0xc437c889d136a)) (q (w 0x1112014c1c30052 0x302018c0810b3e 0x60c00b80970166 0xa9422884550f5a) (w 0x12bc25c8281050a 0x11140cf82270826 0x52c5ae8ad1008a 0x2045c783f50496))) (q (q (w 0x15943f581230d66 0x1574447889b0a9e 0x1c5447b49778052 0x22c415a881b05ba) (w 0x2184018805110fa 0x2e3c1fa85530ac2 0x153c2b287eb0d66 0xf4c2ae888f1136)) (q (w 0x1fac4bb836d13e2 0x2184459881d0aca 0x32c08240318052 0x2dae3a888f692ef) (w 0x22c440d84b50afa 0xa416e82d710fa 0x2daa5c8c5b10912 0x2d9447b4ba18756)))) (q (q (q (w 0x206c1e9837106fe 0x12242be887d1162 0x2e442d884b50b62 0x218401885ab0052) (w 0x1a6c37a40318052 0xc430d88a49723 0x297c28f40318052 0x2eee26885249773)) (q (w 0x11025dec22d04a9 0x14ec47b4bbf87ea 0x2f0e37c88b89783 0x1b725e2c0290062) (w 0xa5c14c85c70d0a 0x100422046dd853a 0x2f162c48bc4978f 0x1594447827b0fd5))) (q (q (w 0xc45e285ab0aba 0x105c29140298052 0x2f1600b80b28063 0xa25e4c09d0185) (w 0xdb41e640298386 0x140423c84129797 0x440888bcd89fe 0x2f4624485aa979f)) (q (w 0x56c0718bcb0671 0x1efc1134bd3874a 0x18125eac6ad13aa 0x2df43824bd78cce) (w 0x140259bcb37163a 0x293c5ea4b7d977e 0x267c559c8c11566 0x93a5dfc24b0dee))))) (q (q (q (q (w 0x2efc0144bd98036 0xe0436d4bbf8102 0x15ec3b14bdb8aca 0x15ec3b34bdd8b0a) (w 0x13145894bdf8b0a 0x22dc00f8b2e9627 0x134429384fe965f 0x2e265c4834697c3)) (q (w 0x5625f1c99f0695 0x128c37a4be58356 0x2fa62c48a0297cf 0x16aa25bc4b70b61) (w 0xbb41494beb8aca 0x7c419b42ed85f2 0x12e43d14bed83ea 0xa437d8bbe97df))) (q (q (w 0x2efe34f833a8053 0x4ac5f8c4170a49 0x2c0c1b689ea97e7 0x48c092802097eb) (w 0x2fe618187aa97ef 0xfba014c1c30051 0x4445fb4bfb8222 0x2ff632185ba97ef)) (q (w 0x1b925ffc4d907e1 0x2840d04c018d7e 0xe0435e86da9807 0x27c419c4c058aca) (w 0xe9450d4c078246 0x302e03e80ac9813 0x10fc606c48f0b5d 0x24743358b9e981f)))) (q (q (q (w 0xdb41cc89f10db6 0x100439682088cd7 0x1b0414f85c5089e 0x1b5c57e86df0d0a) (w 0x303e2588c0e9823 0xf4c1e682b905c1 0x2d72609c64b0daa 0x173436881f906da)) (q (w 0x303c227874b1826 0x48c5c783f51816 0x15842a9882b0faa 0x20cc2a7855d0aca) (w 0x56260ac825104e 0x100421e815b12ee 0x305e038815892ef 0x3dc2628aff16ae))) (q (q (w 0xff427784e901d2 0xb6e16d8b6496af 0x1b745b2c37f07a5 0x30665bd83d08dbb) (w 0x306e1fc86490b89 0x2e6e5a58b9b1821 0x24f25a9cb5310c9 0x1eb46088c1d8602)) (q (w 0x12bc58284b90962 0x21fa60fc87d1162 0x8c1898aeb0482 0x1cb40918209067a) (w 0x113c3f581f9111e 0xdfc1c085cb09d2 0x1a1434386c106da 0x1a0c32386d70dbe))))))))) (q (q (q (q (q (q (q (q (w 0x12c421d87ad0602 0xc6c25784b50972 0x22b4331887d1162 0x171221dc6170c1a) (w 0x1d1438e8c1312ee 0x15942ae874d0ece 0x172e25c85530ac2 0x222c5d58b930fcd)) (q (w 0xdfc03b82089727 0x105c36885cd0882 0x1ca42ff8c1312ee 0x1d9c2d987450e3a) (w 0x15942ae85cb0e9a 0x308625c85530ac2 0xfac3cf8c1d0b89 0x12bc3318c2107ca))) (q (q (w 0x2e3c4444c1d8972 0x7e41344c218fca 0x12c42c385ae9847 0x10fc0388428984b) (w 0x2e042d74c27888a 0x192420188c89853 0x2f465e885b08807 0x17b25b0cb6105c1)) (q (w 0x30a4615c48b090e 0xad4603882a9853 0x12c42be8b9b16ae 0x1c542d885ab096a) (w 0x1fc418d8617182a 0x209c3f788351066 0xa4417830f106e 0x19242588b9a982b)))) (q (q (q (w 0x1b7c2d882b90d82 0x2e9c1e68b4f0db6 0x2e6e2b283810c2e 0x20dc4178c150faa) (w 0xa418d87ef104e 0xf443ca8ba0982b 0x191c34182d50602 0x2ba25d0cb4b1822)) (q (w 0x21dc1f2844100d6 0x12bc25c8ba107ce 0x15f43318627160a 0x22241878c069743) (w 0xadc5f68ab11156 0xf341e8836d057a 0x2dac5ab82b50756 0x19845584b6b9696))) (q (q (w 0x2dac0f58279101e 0x2dae5a587630f0e 0xfac2e4866b1675 0x2cee3ff887707ca) (w 0x2c1436e857d16d5 0x15dc5d08b3b0b56 0xa418d86dd0b56 0x16ac2d884890dc2)) (q (w 0x10f40ad4b3b8c2e 0x30b63c0866096d7 0x83c07189c91575 0x19ac4e4c9d50672) (w 0x203418785ab0aee 0x3072335cb3b1146 0x25c43684b3b8c4e 0x25dc609830f0246))))) (q (q (q (q (w 0x16d4391874b1112 0x61418d85cb089e 0x12e42a985610aba 0x48c0fc833a8da3) (w 0xfac43285c9061e 0xefc1a3497187ca 0xc3c6038977846e 0x12c459d86d09827)) (q (w 0x1b462ae89710636 0x2ba411f806b17c5 0xfd45c7888d061e 0x309a5f1c5e5184e) (w 0x306260ecc2107ea 0x10841194c198756 0x30643308ab10bda 0x1d7c5f18c1d0b6a))) (q (q (w 0x1d8c3a687350f0e 0x6145c986e1089e 0x1b442d7858712e2 0x61401486171726) (w 0x154c2b0855d0a9e 0xf9c1f2843e8da3 0x1b46368866a8ebf 0x20344518c13110d)) (q (w 0x19ae335855d0da2 0x1b463138663183d 0x223c4b8c3fd17e9 0x2e4e40e88b31826) (w 0x8fc0358bd3068d 0x2e4c30688ad15d2 0x30a5c9c8b3061e 0x22925e9c0c50066)))) (q (q (q (w 0x22fc32b4b939726 0x1a0a45fc47b0826 0x223a5f1c6270cc6 0x22cc5c9855d1826) (w 0x2722335c66b103a 0x8dc1a349c9861e 0xe644f8891d1727 0x230260ec30f1392)) (q (w 0x307e377887b1412 0x2d4c3ef88031735 0x2ff460f86a709a2 0x1b742d584891742) (w 0x185c18780290636 0x1b0459146dd8b62 0x1b7c2d889670572 0xf4c1e687510db6))) (q (q (w 0x21b43f1838117a2 0x1b7636e88a11016 0x27aa591c61712e1 0xe042d880f316d6) (w 0x1b7636e8b230fc6 0x172c59d85b50fc9 0x15943ed87e70962 0x198c4f145cb8c2e)) (q (w 0x1a9c1b685bb079a 0x15dc1878c1f1392 0x1f7c26885cb0b5e 0x15943e987e90fc6) (w 0xa418d86dd0aba 0x189c21d86d08b97 0xc3c60286a70b76 0x229445986fd0636)))))) (q (q (q (q (q (w 0x172c01487eb0aca 0x10ee37e8c150cd6 0x134444783fd13d5 0xe042b285b10876) (w 0x19ac2e588a50fd6 0x147221dc6fd182a 0x307441245bb8b2e 0x172e42f87f90052)) (q (w 0x2ff41878c1f0d4d 0x21543238be309a2 0x1e745ab8c110602 0x12bc25a84b90962) (w 0x172c3ec85650b62 0xa4412831b0c2e 0x217442887f710b2 0x70c37e843b10c2))) (q (q (w 0x172e3138af28877 0x101620280f709dd 0x1a1437a86590bdd 0x1802335c6db0d7a) (w 0x1b62368c5ff067e 0x146c2fd46dd86f6 0x60a3e9c0670942 0xd9436749c981b2)) (q (w 0x11542b846ef8dde 0x7544c445718aea 0x2bce35585008aeb 0x236259dc5770a11) (w 0x191c2ee4b578a9e 0x2a5602d8a9496d7 0x2e6e1a5805b02e9 0x2b5a5d0c1430a3d)))) (q (q (q (w 0x17f41244bd18b12 0x5e2166c069059a 0x189435d4c058116 0x305649285209823) (w 0x12842194c1d8286 0x1484610c51f183f 0x30be045876e984f 0x89a618c6111061)) (q (w 0x288a619c0450baa 0x1640bc4c358c56 0x26e41134c3782e6 0x27c0634c398676) (w 0x30f625280b29877 0xce261fc5830b4d 0x29a445d4c418d66 0x4ac1a6822d14d3))) (q (q (w 0x18444628a89074a 0x8742ed4c43883a 0x12bc0624c458ca6 0x7242c185ae988f) (w 0x312e2dc85da9893 0x1c8e2588723089d 0x3136089808b02dd 0x313e31085b91355)) (q (w 0x1482556c2d11559 0x8b455f4c5189a2 0x294262ac34718a7 0x2b244604a51848e) (w 0xff45804c57861e 0x316603282489603 0x316e31085b90da1 0x2b6409781350e19))))) (q (q (q (q (w 0x126262ec767089e 0x1ca43b344938926 0xff42e444998412 0x31862c4883898bf) (w 0x318e4ea83b7122d 0x2c02632c399139d 0x47c5554c678ad2 0x31ae0a38c5098d3)) (q (w 0x31b62a985790b55 0x31be1bf896707a5 0xf941f4855d09d1 0xfa407c84ec98e3) (w 0x16e43534c7387ca 0x1afc3484c758d52 0x13ec02184fe98ef 0x1e7a63dc6ab18f3))) (q (q (w 0x1ac03e826d05fa 0xce4189824e98fb 0x3c40aa4c7f866a 0xe5463f85029903) (w 0x12f42414c838246 0x321e30c85c8990b 0x255a644c2170669 0x1432645c3e907ce)) (q (w 0xf8a646c3e907ce 0x220a647c01f002a 0x187422048838d62 0x324e1f283e71923) (w 0xfac1f28201190d 0x32561568222990f 0x7743ed855f16a5 0x14344344c9790ca)))) (q (q (q (w 0x324e0408c929933 0x25ca64dcabd10e1 0x60a64ec3eb07ca 0x12842904c9f86c6) (w 0x149c28f4ca18a3e 0x3296250859c9947 0x1402653c09102dd 0x9b2654c4ff08f2)) (q (w 0x2dd427f4cab8602 0x32b616f83d096eb 0x209a657c6590bd9 0x7040ac4cb18c62) (w 0x1474033851e9967 0x32de0e483d0996b 0x32e626885271969 0x32ee035830104d1))) (q (q (w 0x148265ec4110bbd 0x198c3684cbf80ca 0x330e03e81589983 0x28ba662cc7110c9) (w 0x9045504a2f8a9e 0x7041e64cc7885e 0xc4c26c80e09993 0x13fa665c13d0212)) (q (w 0x6c6474ccd89aa 0xf9c2204c8f90ee 0xfa463b4ccf87ca 0x135c65a4cd187d6) (w 0x46c08583e2996b 0x1aac08b8be099a7 0x335e05080c699ab 0x324c4134cd9897a))))))) (q (q (q (q (q (q (w 0x21d43fd8b6099b7 0x33762bb85ae96c3 0xf3266fc1f90bb9 0x23c1f14ce183a2) (w 0x10cc28e4ce38112 0xf9430585c499cb 0x7241e64ce787d6 0x474294890499d3)) (q (w 0x33ae1d2834e920b 0xd2c1a68315122d 0x209c11f826b04da 0x21dc308861d10e2) (w 0x338c18b834a99db 0x18744388827047e 0x32542ec4ce38c22 0x1a8634b86a10bbe))) (q (q (w 0x253e1f483e7129d 0xdec1e64c9590d2 0x33c611f826a99df 0x32625cdc13f1735) (w 0xfa41f3812b0286 0x33d61d283ca99e7 0x2ea2671cce319d9 0xd340db8c97074a)) (q (w 0x1cca5d4c4df02de 0x2e411980830e26 0x160038005049a 0x38c11682c11752) (w 0x13b42f885ed0ebe 0xfa41f38ccf00d6 0x18440a583eb07ca 0x1c4e16086608173)))) (q (q (q (w 0x21945d4c5291929 0x8b42f840b98172 0x8b411f8c9a992f 0x2fac2b687da9937) (w 0x5cc2a081b7191e 0x1484250857709fa 0x14a40a184d10a3e 0x13ea676c94f10d2)) (q (w 0x17434c8177145e 0x15dc6768cd314c6 0x14a4268851f0a42 0x334e4a788690286) (w 0x333a676c3bb0699 0x334c6624cf780d6 0x21b464e8cb099a7 0x8fc1a54cb18c12))) (q (q (w 0x474359833a99f3 0xe4021817499f7 0x16c02e8c1c99fb 0x33fe22a859c983b) (w 0x288a680ccf702ed 0x16f4643887d1962 0x340e3188a229963 0xb040028cf50699)) (q (w 0x17b42f8875f045a 0x18243138871199e 0x33d60a583eb07ce 0xf2a64dc3e71935) (w 0xd3413383a505aa 0xf942e481f91936 0x21f467a861707d6 0x326e65888271a06))))) (q (q (q (q (w 0x1acc4dc8abb1581 0x326c41e830f023a 0x326e43b87ff10a2 0x32c608b8ad70fb5) (w 0x2440db89890f3d 0x15dc658817502e6 0x21a429484d10a3e 0x15dc4a24cb1929e)) (q (w 0x6dc4a785ab10d2 0x326c0ee87db0aca 0x1bec43e86191a02 0x2ea464d8cb1104e) (w 0x30740f080949937 0x33d667e817502e6 0x33d408e8c871079 0x2ea46698cb1104e))) (q (q (w 0x20f447789149963 0xdb426f837b0702 0x253c6588868922b 0x245442886fb10fa) (w 0xaf40024c9b9936 0xf4c2f885ed0ebe 0x2e46678d01036e 0xf9c304861f10e2)) (q (w 0x30d443e814b07d6 0x1664d886d122a 0x20f41a483070649 0xf34071811d074a) (w 0x6dc667806b02ea 0x21f46718ba91a02 0x326c4368915186a 0x12e43af4005800a)))) (q (q (q (w 0x214468081e10f3e 0x18246714005800a 0x2e45d480048173 0x326c4368c3510fa) (w 0x11d4341400599e6 0xc3c358833a8173 0xf2616f83c8922b 0x1ac410b81090675)) (q (w 0x160028cc49753 0x38264dc2ab0445 0x32c626d817d82fa 0x8fc43886110be1) (w 0x334e1f583e7045a 0x176a671c6110bd9 0x189c1344cf38ca6 0x1ce267ac23f05aa))) (q (q (w 0x1fec5b783cd06aa 0x282a005c00b10ea 0x93c1498c8f0d9a 0x176c2ec82130812) (w 0xd5635788770ffe 0x1944149897d191d 0x10bc33383550ca6 0x1abc55086010856)) (q (w 0x134443b87ff0b72 0x308a1aac23f0c4e 0x1f43cf85c90602 0x21b430b8ccf00d6) (w 0xf94313823f06aa 0x1ef4649882707d6 0x1ad437e46cd800a 0x1e7e37086fc8e73)))))) (q (q (q (q (q (w 0x8cc39a87890cc2 0x18442f685f10582 0xf9c64986cd10e2 0x1ad41f580070896) (w 0x325400287bd0786 0x25f610b89148d9b 0x13b40718b6f99b6 0x31cc41e83e907ca)) (q (w 0x143de86cd10ca 0x2c0a884409847 0x17b415082c10b7e 0x182c55e8ce70b92) (w 0xfac1f38c2310da 0xf942768b5318e6 0x219400287bd07d2 0x33d41e9400b8d9a))) (q (q (w 0x333c413806b02a2 0x17140fc86d51926 0x13b45a983eb0b92 0x143de83e907ca) (w 0x2c43886cd10ca 0x2dbc436400b8c2e 0x20f427680e30016 0xfa4366886518e6)) (q (w 0x2e00287bd07ca 0x1b360028c930f79 0x21c463e8611199d 0x334c43483550c5a) (w 0x1ef43668827129e 0x33140058851000a 0xfac1f285c886ab 0x4ac0a38c98929f)))) (q (q (q (w 0x2c9c1dc8243069a 0x7e44ea833b13de 0xc3c3598617129e 0xfa443b87ff07ce) (w 0x2c9e638886510da 0x7e417f8cf704c9 0x209c30b8cd3129e 0x21b4593883d190e)) (q (w 0x2e005885106aa 0xd5608481190ee5 0x148c28f842f17fd 0x41c0898772929f) (w 0x2d4e2958a80964f 0xb944794b6f8c56 0x8ec174826c91e7 0x11c429c844e97ff))) (q (q (w 0x31f633186049847 0x8ca643c0450445 0x323e2f685f10582 0xcea649c5b910f1) (w 0x3256355830f0246 0x326607680ff0e19 0x1e32662c55d13d5 0x1f2c00a801b003e)) (q (w 0x1354088870e99a7 0x339e1ae829299b7 0x992640c1b91901 0x992019c03d0066) (w 0xc9267ac041006a 0x135c2dd485390a6 0x33de1c286da8b77 0x340625c81c70b5d))))) (q (q (q (q (w 0x130c682c1330a15 0x342629781729a0f 0x1b7a649c6231925 0x342e1c283230542) (w 0x28a2686c583118d 0x1daa687c1e903da 0x34460b98a7f020e 0x1fca689c6ad1581)) (q (w 0x72458b4d159a1e 0x24b268cc5831a2f 0xd1a68dc593075e 0x79c18786b3146e) (w 0x130c5494a37902a 0x38c0958d129a3b 0x1fba689c15b02b2 0x7ac3048631170a))) (q (q (w 0x2046894b8583d2 0x344e0eb83c30dc2 0x104a68fc5810a15 0x25f417488bf0172) (w 0x1145c28d130fde 0x2ab42d5854f0a06 0x79c6038123192a 0x1604356830f102a)) (q (w 0x2fac3e848bf83ae 0x160468f84c1117e 0x22fe54c880303ae 0x22fc0958a7b1181) (w 0x46455548bf8b02 0x4fc09d876b170b 0x22fc0144d13861e 0x2ff41b28ac6917f)))) (q (q (q (w 0x8f411f82930ed6 0xc3c40a81e7041e 0xe2c3f74ac78d5a 0x28260e08a089a3f) (w 0x2852690c41d0be1 0xf32691c12b03ae 0xc3c1a38d25874a 0x2ff44bc4d2786da)) (q (w 0x8fc3b588ed12f3 0x8546938065046e 0x79c69187ef12fa 0x25ac356833903ae) (w 0x1fda504c30f1412 0x28265048d238df6 0xf325c9c3b91725 0x27c43fb87d10396))) (q (q (w 0x20540f3836d13de 0x282446083a5155e 0x2b1e10b8ac69a4f 0x3023eec4af0fb9) (w 0xf420c8c0c50322 0x1843ee819105aa 0x1e54086876b00b6 0x2b1c3f781c1195a)) (q (w 0xce43df83370696 0xe94356830f1a4e 0x2abc0f38abb103e 0x1f7650488c1102a) (w 0x1f44694c3810799 0x70410e87dd1a57 0xc3c6938337074a 0x1f7650488c10d5a)))))))) (q (q (q (q (q (q (q (w 0x1f7437b88bf103d 0xcdc1a58ac70fde 0xc3c69383390f7e 0x28244608aaf0d5a) (w 0x7ac69047bf9a46 0x14b454b47dd83de 0x13041fa83fd1006 0x7a40f686910b92)) (q (w 0x1824315880b03de 0x207c35f87bf0f66 0x10744b748bf8dee 0x14ac40188071413) (w 0x203c45f86bb1446 0x207c3df87b30d5a 0x130c34848bf8dee 0x14ac4018807158f))) (q (q (w 0x7bc0f686bb1446 0x1afc3df87b30d5a 0x22fc31286f7103e 0x22fe0a185208f7f) (w 0x187c3168a630491 0xe9446285770a4a 0x201c4608aaf0696 0x1a44260830f0986)) (q (w 0x344c0f681ef0d7e 0xdb45ab85029a4f 0x33ec19c85d51a5b 0x1ac46938803023a) (w 0x1afc34884c1061e 0xce2693c1ed03de 0x34b6359811d1a5a 0xfd469683fd1005)))) (q (q (q (w 0x1304693880b0b92 0x7bc0f481ed0d22 0x349e35f8609061e 0x18241c5862d0fdd) (w 0x34be62f880a9a5b 0x18240f781e91a5a 0x1acc0928adc9a63 0x2abc476833895bb)) (q (w 0x1acc18781450222 0x34d60a388fa9a67 0x1a9c56e8d330ed6 0x203c5fe87dd100e) (w 0xe2c26087ef0c4e 0x200c3598d2d0d22 0x1afc69387b31a62 0xc3c0f781e703da))) (q (q (w 0x24741a34d278c12 0x79c19d89b904ba 0x552696c30f102a 0x4ac3fb8d318376) (w 0x8f4699c34b1516 0x47408887b30ed6 0x304c3e88d2d01c6 0x207c187881503ce)) (q (w 0x3382609c6b31a4e 0x1fdc1d28d378702 0x34cc0328ac30692 0x47409187b30fa2) (w 0x2b22699c30f01c6 0x34cc4dc8abb123a 0x1acc187881503ce 0x34ce1c587b29593))))) (q (q (q (q (w 0x4444dc8abb0276 0x20540f38ac90ed6 0x349c40f8609061e 0x200c60987ef0d66) (w 0x304e0e88bea9593 0xa4c3e885f90aee 0x28dc12287f7180e 0x247431983470bee)) (q (w 0x20540f389b91556 0x49469687bf061e 0x207c40186b31592 0x8f43b545f79a4e) (w 0x2ea41a581190bf3 0x28de1878d1312fa 0x18240f781e91a5e 0x7a462f4ac98bee))) (q (q (w 0x4ac4744d2d83de 0xdb40e08155079a 0x85c4be833701c6 0x1ecc696880b0d62) (w 0x17dc304830f1592 0x15a41c089ea9593 0x31942f887d1086e 0x344c30f8abb101e)) (q (w 0x954696880b0d62 0x2b243f7838b0f66 0x7a440a81e703d6 0x349c40f860903de) (w 0x1be43fb45f78bee 0x349c40f85f71593 0x50c68688068bef 0x202a686cac30256)))) (q (q (q (w 0x4ec3b54d279a5a 0xe945484d2f827e 0x231c2bb866a9a73 0x2a643e8881f0ad2) (w 0xd1411b860b13e2 0x33c4135836d101e 0x8540478803066a 0x34bc4038add0232)) (q (w 0x79c0f5812b0286 0x202c2fb830f102a 0x2a663df881b146e 0xcd413782a719cd) (w 0x20540f38215011e 0x1f442b4897099cf 0x33ec19a880313e2 0x182c557881503ce))) (q (q (w 0x2a641a5823f101e 0x206c51b880b061e 0x1a5c0704a378f7e 0xa4c1db83631582) (w 0x1dac51b820f1576 0x17dc40a81e719ce 0xd2c11e88c1155e 0x1daa51bc30f1532)) (q (w 0x28dc673c1090232 0xc3c54c834b047a 0xa4c5fe89dc946f 0x79c199820f042e) (w 0x29143fb49dd902a 0x2a661de83b7103e 0x202a694c1cb1a51 0x319e3e886b118ce)))))) (q (q (q (q (q (w 0x1fdc13781cb0681 0x319c19b89ef054e 0x1f444ee8a990526 0x44406b810d1006) (w 0x1ecc2fb881503ce 0x230455780e3146e 0xd06187834b047e 0xa4c1538c67134d)) (q (w 0x200c3e8826f1532 0x2b7410a811f006a 0x230411e83410ed6 0x20540f3834b155e) (w 0x28dc3d985f7061e 0x85401a826a8683 0x1fdc68d881e93bb 0xcc41078c63123a))) (q (q (w 0x201c135826d0666 0x27743b5814700b2 0x17dc40a81e7068a 0x1fda198c0d30256) (w 0x1f441378d3105fe 0x1dac10a811f006a 0x34c198834700ca 0x17dc18783410256)) (q (w 0xd60718a370f66 0x31da198c1331a35 0x7b435988030986 0x25e40a4433383de) (w 0x200c032823f0d66 0xe940798349068e 0x27c43e883cd02aa 0x20540f3836d11da)))) (q (q (q (w 0x141c01a897d061e 0x28dc3d981c10266 0x8f406c81488683 0x2474149834706d6) (w 0xcd4349820f1576 0x20540f383410672 0x207c2838035061e 0x25dc51b87b30662)) (q (w 0x1ecc1878331103e 0x8541334341946e 0xd1c0a282c50ed6 0x34d42fb8237155e) (w 0x3cc3e848ed861e 0x200c19a89f102aa 0x1dac0e08add042a 0x20540f3812b028a))) (q (q (w 0xc3c69a8a370f66 0xd41a0880711da 0x34a44f887d092ef 0x79c10a8979866a) (w 0xd451b87b3102a 0x25dc46083a511da 0x25e254cc341100e 0x3841b18293041e)) (q (w 0xe9454c876b09b2 0x34d447689771182 0x20540f38341100e 0xd451b87b3061e) (w 0xd1c06c85f88683 0xa4c1db836b1182 0xcd43498215041e 0x20540f389ef0672))))) (q (q (q (q (w 0xd043fb8035061e 0xc3c1a087f71726 0x207c2c9892c806b 0x2afa06cc3a5077e) (w 0xd1c122880f03d6 0x201c689880b01b2 0xc3c557812b0286 0x15dc28540d98f66)) (q (w 0x91453543418dea 0xd468f80d88bf3 0x203c2fc880a81b3 0x2ab406c86130c32) (w 0x17dc3df881b061e 0x274206cc0350fde 0x10dc2f848ed8382 0xd430e87ee925b))) (q (q (w 0x28b23dfc7bf1036 0x25e62af89778b12 0x17c42af843709dd 0x91c40187d1101e) (w 0x38c673811d022a 0x7a40f5825503de 0xd2c01a87ef0f7e 0x34ac3fb4a37861e)) (q (w 0x29ae0db81e103b6 0x5bc535807f0f29 0x1ac46083a5146e 0x1efc0f481eb04aa) (w 0x312251bc0350fde 0x203c3318683095e 0xb5468d881f0fba 0x200c686881e94d7)))) (q (q (q (w 0x27bc48986b30666 0x171c3238a6b0fee 0x50c4058ce7100e 0x28dc0958d13027e) (w 0x7bc0f4881503ce 0x1efc58880d90bee 0x142a06cc0350fde 0x36469941e791ce)) (q (w 0xd63df80350fde 0xcea06ccc1d02ed 0x7c3b543338d4a 0x10fa2fbc0150036) (w 0x1d3c3b447bf88de 0x28de23d841091cf 0x2b1a535c417160d 0x1b9254cc1ef03da))) (q (q (w 0x1412563c6bf0b02 0x12e42d84b078aba 0x8ee11d8bd698c7 0x19825ebc4350b4d) (w 0xe1c3e84c6791c6 0x7b407181170652 0x31de01a87f303d2 0x339e30084a30bf5)) (q (w 0x343609f808902dd 0xd2c04783170ed5 0x344e11f8d0d02de 0x8fc17f862704d9) (w 0x23c2c18a89101e 0x1f7268dc12b1a5e 0x1fc1714d1f8c22 0x952588cb731622))))))) (q (q (q (q (q (q (w 0x344c03587ef0c3a 0x34a60f481eb02de 0x9e4139861d1621 0x9cc68d87ee84e7) (w 0x77468f880f1a52 0x1bec40d42738fee 0x40c38f874904e6 0xc8c3fb83870fa2)) (q (w 0x52c63b8d0f064e 0x200c0f480090006 0xe0f680350fe6 0x348c139c0351a29) (w 0x15b42b585f684f3 0x2a542fd45f7902a 0xbfc300826d0cca 0x1fbc2dc823f1926))) (q (q (w 0x185c30e880f1016 0xd3238fc6090c22 0x1ac033826d07b2 0xfd425184410bf6) (w 0x324c2818601082e 0x1d2611f86af0b72 0x1a5454a8ce710f1 0xfd417f850304da)) (q (w 0x7a43a4880b0b92 0x8fc40d871f03de 0x140434a86008e93 0x202c2e483f50cca) (w 0x180240ac1ef03d2 0x20542dc8c930946 0x189c3a485f70a66 0x1f743f7880f047e)))) (q (q (q (w 0x1304283871f0716 0x9cc3fb81ef0d22 0xc9c07887d101c6 0x7b440182791036) (w 0x1fcc00187b303d2 0x17dc51e4003806a 0x1d260e18a3a8e3f 0x207a3eec2731591)) (q (w 0x1fdc51dc6bf0df2 0x1f42001c00304e6 0x288a564c1dd17a2 0x28ec54c4b118c4a) (w 0xe00182730fee 0xca251dc2ff07c1 0x7a40f6838701fa 0x13aa54cc0350fe6))) (q (q (w 0x185c6964c778aba 0x7a40f683269a1f 0x28f268ac0350fe6 0x70c2d74a3d81c6) (w 0x347e25785ae9a37 0x1a8c2878a7903cd 0x16041a683470256 0x348e0eb83d294f3)) (q (w 0x1b6a660c6251981 0x18c435d4d2b8aba 0x34be04781789a5b 0x201a698c14302e5) (w 0x1042699c0030286 0x13645724d3b808a 0x18243168d269a7b 0x13f43578b469a4f))))) (q (q (q (q (w 0xe2a5a3c4ff0342 0xdc3b5438b8c3a 0xd2c1368267062e 0x324c11f842f0a32) (w 0xbfc69fc003100e 0x203c40587dd0dfa 0x1fbc30486110c2e 0x350613c881b0716)) (q (w 0x242bd876517bd 0x350e00188130ff6 0x1b942d386591399 0x306c32386d51a86) (w 0x189c69f880b1672 0xbfc6a081e90646 0x1afc34889f30dfa 0xe2c3f781ef03da))) (q (q (w 0x206c40f80350fe6 0x1b545eb49cd84f2 0x306c5bf85c91a86 0x111259cc1ef03d2) (w 0x16c46a1815108de 0x191c34184af0b4e 0x239a69fc6bf0dae 0x18b469f85610aa6)) (q (w 0x124432c8b391016 0x273440785f10bde 0x1bf435f82ff0d22 0x1fec0f7800903d6) (w 0x7b419383231026 0xe2c3f789f303d2 0x350400180350fe6 0x1f7413c881b103e)))) (q (q (q (w 0x1fee0db89b48013 0x18744078d130fdd 0x204e13c881b0c22 0x12bc69382ff0d05) (w 0x95422286590fde 0x5bc407806b0bde 0x139432388131a52 0x345407186910dae)) (q (w 0x7ac37086bf0dfa 0x206c0f781e903da 0x15743d98d3304f2 0x1f763ee881e9027) (w 0x207e0db88139026 0x12e43ca81db1025 0x15743d9881f0b62 0x14a44018a990fa2))) (q (q (w 0xc40380090f66 0x42c54c88028013 0x3074688876b0fa2 0x2b240b98a7f02ee) (w 0xc40381430012 0x205438f85c88f2b 0x7bc0f485bd0c2e 0x134400482791036)) (q (w 0x17da38fc003100e 0x1abc64984ff0856 0x2411f871f1016 0x17de001880709a2) (w 0x1dac357854f18f1 0x2974635880b1a7e 0x17bc20b8b390cb2 0x17dc40786110be2)))))) (q (q (q (q (q (w 0x200c34884d10646 0x34543e880e301f2 0x7a40f681eb126e 0xc403800903de) (w 0x9e440d87950f66 0xe35f80350fe6 0x17de0bb83db0699 0x1a441918b390be1)) (q (w 0x18b4407880b1a1e 0x7a40f681eb0c4e 0x206c01a87f303de 0x7ae35f860904f2) (w 0xe0f582ff0005 0x1f7400182730fed 0x1ecc69981748007 0x2dcc03580090716))) (q (q (w 0xc3f7832701c6 0x1fcc0f682791036 0x1fbc30e81e9006a 0xe13c881b0006) (w 0x16da002c0050f79 0x1aac5f0400987d6 0x7a62688ca2806b 0xd520f5cc730009)) (q (w 0x1acc48241ed823a 0x9ce3598b8e83df 0x2ac213cc60b1579 0x182c15d43558c16) (w 0xe2e3588c648577 0x2ffa2dbc6b31651 0x18dc611471f8c4e 0x8ee313823a8ed7)))) (q (q (q (w 0x2f3a3cac60b16fd 0x159c20147b38d66 0x7160e282da8807 0x301a16dc61b1659) (w 0x1acc64147bd8d66 0x2ee14b80ba8fa3 0x1eca3eec3131751 0x159c5bc47b389aa)) (q (w 0x1fce2348b048fdf 0x227a3fbc5671761 0x113a401c6130c32 0x25ca2adc5510ab6) (w 0xe145b148078b6a 0x2f62405c00306e6 0x1874618480f803e 0x205630588069027))) (q (q (w 0x25b240dc207064d 0x1bc12a481f8986 0x32642ad49058462 0x25ce001896d09da) (w 0x1074265812f0a19 0x27ce3178266939b 0x2a6602285d50825 0x2241f84abd9952)) (q (w 0x7c4352803710ce 0x2b2620e85ec90cf 0x130457b4b058b6a 0x1bc257bc509087e) (w 0x1a2c27546f19146 0x2cb602682329653 0x9aa59cc12f0a15 0x1dda5b9c089047a))))) (q (q (w 0x20e25bcc141027a 0x4945fd4b8f8c32 0x135e26b85249753 0x2ec62b389cb09d1) (w 0xc37f871b0201 0x2f6608c8c04979f 0x2f8609e810902e5 0x16c25fdc30f15b9)) (q (w 0x2ffe2b284b9039e 0x117c1f685730a05 0xbfc1324c0588a6 0x1a941898c0500ca) (w 0xe54359833b03ea 0x180f 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,35),(2,548888),(4,222108194734179),(5,991299),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(20,1026920226614485017),(24,999917878961684551),(25,792726454290980997),(26,1121517267924459668),(40,6308880416),(77,1703885830509216145508482672541700),(86,57179168186376),(91,1148555359436914878),(92,8781713156154913759408),(93,57181383041069),(108,7969961801733610061959),(190,66196437058138960729112723),(200,62870636581021727692275848),(217,83015879622681),(218,423365306162085910),(226,4362461201),(243,572017632124526614),(244,1121518367436087446),(245,5704802357),(246,815235655193903188),(247,990910129817165977),(260,10773132750418941878276),(261,10773348923201055662084),(262,10773348927599370608644),(273,810742502202318980),(274,1026919682631073957),(275,1026915284316102788),(276,1026919682362613892),(277,1026919682631049348),(281,1324083581899038726),(282,1324114368627269638),(285,127006881996969),(292,1035923583082487942),(295,108312969494662),(313,8117535783463230546077),(315,3837377682025805750308),(316,544992186539229222),(317,117110941851805),(319,14794766160564486242338),(349,544992186538844167),(358,131404995559591),(364,3837107435808439205893),(365,454910296977645593),(373,9150454357554480742416),(374,1053948428160475298),(379,869298093987987519),(390,1801471740275482642),(408,69824827367449),(409,1098994319703179412),(410,103366241058964),(415,136904701436071),(416,77078245444430635421286422),(426,544996034964398118),(427,468418346409599001),(435,1099002567986733211),(436,7674552683927042113669),(453,125906229502109),(462,105565801316508),(465,9003056068993060806820),(484,2398355985747239239697),(497,80273342496835),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(513,6778691661),(514,454914145603756037),(515,11953940565911115702276),(520,116561924366468),(521,125358017388676),(522,125358554259588),(532,12027736550504854511622),(536,864795044384964763),(537,126457663250566),(541,614092012373228785826326560793),(551,15053020595190753755202),(553,923326993851793540),(556,932334193106534532),(559,986377388634980484),(561,119860593524899),(582,9003002018100078084165),(585,38387453479846891496267846),(587,846776247359185044),(588,17614096554156082120610028742137651204),(603,50582702522385),(615,1751951388109856789),(619,999919528229519510),(622,981902380739747986),(625,8523702366),(638,990910679573102740),(642,50583374045204),(648,382843355278901268),(669,69825297129531),(685,15053020596840490975298),(696,14832795804),(698,6308438033),(731,8117540287063797440645),(733,1148538315999994054),(735,4021845122763840700453),(741,140203236540585),(750,1062977070777794724),(753,1071984270166614182),(763,7969862725840342794376),(764,1071984270167023791),(765,117661570228358),(807,1639370194458083372),(811,130307430383788),(815,1648378493358686254),(816,1648386740299874350),(821,631416522428763731119649030182),(825,1144045712428351662),(848,70126147096801536703266948),(870,8120721449),(871,139654822838458),(872,1121527164670107874),(878,67077457584181),(887,16846110911),(888,1026940575633997924),(895,14351864145614343290884),(896,62870636653085369849487502),(897,14499438098204019703812),(898,14647012050793696116740),(899,75264192591709437846044764),(900,14352044302795457003554),(901,14942159955973048942596),(902,15089733908562725355524),(903,7748447747163028619411),(905,1648386740299874343),(906,4362559520),(907,3318031),(908,3350799),(910,3252501),(911,127005338443912),(912,3318037),(913,10219973647879052558402),(915,3219749),(916,3252517),(918,3350821),(920,3252519),(922,3350823),(923,14499618255385133416482),(924,17047224441),(925,14610298719827390726178),(926,14352044320389790793794),(927,14905446625006743552034),(928,15089914065743839068194),(931,13429779179796848803884),(932,6174728217),(933,3350833),(934,14499618272979467206722),(935,14794766178158820032578),(936,6174548027),(938,129202415255684),(940,3252549),(941,3318085),(943,6979977283),(944,3252551),(945,14942340130748496445506),(946,14647120165776485146642),(947,14610298737421724516418),(948,14757800630218742456338),(949,15053034108739421585474),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(954,864771401797632064),(955,1143994578694602878),(962,963850593599782998),(965,1035908187637710950),(966,684627416702812184),(967,810728206269186100),(970,544994935452770340),(971,657604719426961424),(975,16644571263),(976,1053969319149797526),(985,1026939476591943827),(990,70730019575680607756501149),(991,490949539357368390),(1000,66498779337642041645703302),(1001,14966907031),(1006,1031423831812808851),(1015,57181383336013),(1017,57181383303245),(1019,5704917069),(1021,10805567580),(1022,864775251229179968),(1024,73752924623199417563578428),(1025,1035953266741813289),(1027,3837386693623106936873),(1029,32038895677777825568768016),(1031,8634058124478226407589),(1033,126455112474729),(1034,4464575992129231691817),(1037,454892702778163205),(1039,55531511930965),(1044,69218973125751846554730556),(1055,3837377668281373466665),(1065,17613609731752801004877582749682155524),(1075,4949472507726437166052916226834569),(1077,1117012568181407864),(1079,887298197302730884),(1081,1116976830361927800),(1084,1044962122311188649),(1085,9408969986663605567636),(1087,1116972980930379896),(1089,1031423831812767891),(1117,56631157776466),(1118,382835107532316694),(1119,972895731106496665),(1120,12752167062),(1121,846776247090651269),(1122,8523595838),(1123,51682885672982),(1124,59379802611780),(1125,69825297276990),(1126,292766963879641105),(1127,9002880402216092672153),(1128,463909249089871880),(1129,6308864032),(1130,66498963579883003948712076),(1131,51682885394454),(1132,8523579452),(1133,270245118056046617),(1134,5839044633),(1135,495453140528439366),(1136,8117540287063797440665),(1137,13540387581146570522690),(1138,468429892154327076),(1139,2150158273189152981948456065581074),(1140,11946606655),(1141,6863004042621361627236),(1142,69823350931481),(1143,689132662241525788),(1144,6678442016945168629896),(1145,8633945523490613698722),(1146,9371635122109512581172),(1147,2150158270771006118241827568320546),(1148,1148549309102653602),(1149,97867877499015),(1150,1098995419684708499),(1151,16443228310),(1152,6641553032397376192564),(1153,9187523502582592487574),(1154,3837386660635610390535),(1155,140200686010518),(1156,104464947265671),(1157,12751913107),(1158,468429891147554852),(1159,105007722922016),(1160,16443031702),(1161,134153036538004),(1162,125906229428372),(1163,1053947328648847525),(1164,1071984270166769833),(1165,104465350074518),(1166,1148546560659128482),(1167,1044941227764777096),(1168,127554691555464),(1169,8523571262),(1170,14161330326),(1171,382843355748802580),(1172,1144045712428294318),(1173,9224371956933029240979),(1174,3837386691973906481161),(1175,7969862734086948462728),(1176,270233571774595084),(1177,1335446),(1178,1143998428126150782),(1179,8187715613),(1180,8187772957),(1181,136903559659584),(1182,1071984268623085677),(1183,136903425769556),(1184,136904768684245),(1185,136903425425472),(1186,999917878962200726),(1187,7969714102104837128325),(1188,7822068051783042080809),(1189,9003029041896664555698),(1190,3837377660034230853670),(1191,69823657410009289765077124),(1192,6308986945),(1193,274854729019115366590001463342),(1194,69823350923296),(1195,69824827506758),(1196,69823350833184),(1197,8523358256),(1198,981902380337037398),(1199,17614360195764927671581866039235985412),(1200,9002970490152766119957),(1201,14966317121),(1202,8523538497),(1203,6174416941),(1204,69825901289494),(1205,136901345706132),(1206,55531511914578),(1207,69824827531334),(1208,815208713937453141),(1209,2150185507567711995911055348244486),(1210,9408893417772754944150),(1211,8523579421),(1212,8523522077),(1213,1053940730773733538),(1214,125906229469332),(1215,46734747541533),(1216,90713266470932),(1217,414377899324776473),(1218,69825162911797),(1219,454917442998018089),(1220,6308495377),(1221,1026926273861558336),(1222,9003056068993060806852),(1223,1148555905367113890),(1224,35737685065760),(1225,1040437078246555688),(1226,5838675976),(1227,5838807065),(1228,6174507059),(1229,50581561843732),(1230,238708374114582547),(1231,83015275585544),(1232,454892702174330888),(1233,454892702174330905),(1234,8781713156152966684704),(1235,1098981675319574661),(1236,414377898519330836),(1237,9187541525778134745284),(1238,55531511914516),(1239,756695457309204614),(1240,2751668244),(1241,454902049835130905),(1242,8523579424),(1243,468429892288561160),(1244,1098977826827509908),(1245,184665178586136593),(1246,8523259933),(1247,9003029041897000100018),(1248,125358554259621),(1249,1026919676791791668),(1250,7084401004151520624668),(1251,122105418783587037975224354),(1252,119859250946199),(1253,67076383940677),(1254,56630687506451),(1255,1099004215777730733),(1256,69823350931488),(1257,139654687866944),(1258,134153036538020),(1259,5704810516),(1260,468400752277372953),(1261,139647641436241),(1262,8560104494653659848837),(1263,136902083592256),(1264,6174695484),(1265,1148555359906676799),(1266,136901278285876),(1267,59379802611732),(1268,127558852821167),(1269,50583239688252),(1270,468412848717242393),(1271,8633945525140149616802),(1272,8633927506343123763357),(1273,9187509969790390550692),(1274,66497856775238581375606917),(1275,92368640614409),(1276,105563585519641),(1277,69825297104947),(1278,46734747738180),(1279,869299193499615293),(1280,81915763957782),(1281,51682751021085),(1282,51683220758553),(1283,83019436843078),(1284,69825901289557),(1285,1126034062429560979),(1286,69825163092000),(1287,8560320698775009263749),(1288,238708374114467845),(1289,7674624745369370738828),(1290,22542136057878),(1291,136904768676053),(1292,8449599696438547349637),(1293,1040446),(1294,1040449),(1295,6174728257),(1296,604181237950603217833564741682),(1297,136904768659609),(1298,1121530463204860057),(1299,382838957232504861),(1300,35737685082148),(1301,864776894657568821),(1302,6308986909),(1303,14832377950),(1304,136904768684213),(1305,8523579457),(1306,8523522113),(1307,130306356584580),(1308,73751559406503730701631636),(1309,869299194304995488),(1310,990910679572062229),(1311,9002984003701568995476),(1312,35737349365785),(1313,69827176357953),(1314,69824693149725),(1315,13825794191),(1316,117658684162199),(1317,7674638247921580048417),(1318,4058752127208035762198),(1319,139650863194285),(1320,1121523316177813639),(1321,117657945956485),(1322,66497856833787026402869393),(1323,16443228326),(1324,77077839598069161934553250),(1325,292763116058705949),(1326,118761685827731),(1327,1117010915222388856),(1328,8633945525139679756445),(1329,13356122247),(1330,74962403673991224975474808),(1331,2576140873485644109582156943425570),(1332,3837386689776091447334),(1333,968389378672681031),(1334,69521204589670400624230553),(1335,8486452625797618516102),(1336,752161617890566242),(1337,7969745628951496278151),(1338,73752444805181622010978437),(1339,14429741209),(1340,1040435978668335191),(1341,12818833502),(1342,11945697303),(1343,972865490711134341),(1344,136904768790744),(1345,136904701681880),(1346,55531042127901),(1347,127006345150639),(1348,56631157776406),(1349,140200686010534),(1350,887266307975430180),(1351,103366240837765),(1352,8523538494),(1353,56630687973398),(1354,1044962122310688903),(1355,7969952822025031950489),(1356,128106796458149),(1357,124807187701924),(1358,124806717800596),(1359,968391031027835033),(1360,127008962560166),(1361,468418346275381265),(1362,1058430035206070357),(1363,127005539614855),(1364,1144019871287713966),(1365,1031423832416747653),(1366,16040476847),(1367,12148138134),(1368,495453140528439334),(1369,76775977051003940255367318),(1370,11141300287),(1371,9003029036947452944562),(1372,11946737727),(1373,9408893419422022385814),(1374,604185167070210948325298184340),(1375,56631627538470),(1376,9372044973318794821780),(1377,140200686035094),(1378,6494006103054195196039),(1379,8523726935),(1380,495453140528414807),(1381,1071984270167023814),(1382,73752444949314401467441285),(1383,8523726910),(1384,125355601207437),(1385,136901815607460),(1386,69825901289497),(1387,770077),(1388,119989355976487256732123140),(1389,1144039658134085701),(1390,959366238378991749),(1391,1098977826223325317),(1392,1144039658134380649),(1393,1026937271394050132),(1394,7785287196512965771396),(1395,1026919679208005684),(1396,1148546563343458440),(1397,1148544910586355878),(1398,756688860172288040),(1399,810732055700734004),(1400,1071984270166999209),(1401,9187451443338951557268),(1402,140203236565161),(1403,4949452701289053749914950640992326),(1404,64986330637898063820193927),(1405,564567155771003225575670390932),(1406,486445941139406884),(1407,2150145892881844370974053398265860),(1408,454914145603788825),(1409,56826191711672146827321412),(1410,495453140528439383),(1411,5839167508),(1412,752191854459879465),(1413,64079746868077093224218708),(1414,144131132672245765),(1415,6174760992),(1416,136904701550745),(1417,6107603012),(1418,69825095532573),(1419,6308929568),(1420,1837529677708247086),(1421,6107602976),(1422,46731391868947),(1423,14831829024),(1424,77078171589914098054824056),(1425,815218059786289237),(1426,1703885830509216145507382959587332),(1427,7822126636516986896468),(1428,54432000286740),(1429,62870636594536924620849285),(1430,1324083581899038729),(1431,1144034165945630846),(1432,53199119357155448965939336),(1433,69827176415291),(1434,17593863831559),(1435,119989023840504593890148377),(1436,423386199231766547),(1437,122601385640006),(1438,9371914346387263750270),(1439,5704908832),(1440,876604),(1441,117268165960611931365933084),(1442,1148555359906676929),(1443,544758907139085345617897300116),(1444,564567156693471044646867304605),(1445,876636),(1446,6174507067),(1447,6174498845),(1448,69827176046639),(1449,1121523865933766809),(1450,69825296998447),(1451,14832099388),(1452,6308986905),(1453,81915763957768),(1454,1098981675319459988),(1455,468400752277356569),(1456,20251647521559262446026768),(1457,262462633281657466569179283472),(1458,35737349496864),(1459,22542136057876),(1460,81916367994905),(1461,1044961020786016365),(1462,58830852235300),(1463,136904567349401),(1464,6174761020),(1465,1044928033289609351),(1466,73752518749803148616106132),(1467,468430992672219143),(1468,9371914347487110922366),(1469,468430992873758767),(1470,604180029024783576819063898120),(1471,486445941273698340),(1472,468430992672809039),(1473,486445941273698372),(1474,1031423832416788613),(1475,14610298737421925843010),(1476,7010564445921127768072),(1477,9003002018100078477460),(1478,69827176292384),(1479,9371702663459204046949),(1480,1148548762098712766),(1481,106114818891945),(1482,105011884277854),(1483,972895727079120967),(1484,14610298740170503585858),(1485,972875386315767943),(1486,139652204585044),(1487,1148548761762906235),(1488,999917878962176153),(1489,1783486482179801134),(1490,1144020420103487504),(1491,35737349390365),(1492,7859209291242790887558),(1493,58830852235332),(1494,106113342095388),(1495,104465550336023),(1496,67075914219597),(1497,8523087901),(1498,269902968788186869195566759980),(1499,269902968788186869195566759997),(1500,74961592143371466978656376),(1501,999917329072046230),(1502,752158315127275528),(1503,1130537659036631188),(1504,172881056573550245101896349177195809570850),(1505,136352394887288),(1506,113261375807631),(1507,468429891281420293),(1508,62870636594536924620898437),(1509,103908211408928),(1510,73752887684684622807072900),(1511,163423802254450952530827460612),(1512,1040413),(1513,7674638256168252850309),(1514,9187505472788638302376),(1515,51683221102661),(1516,7969808679346279424133),(1517,8187813917),(1518,14942434715137905098818),(1519,14610393321811133169730),(1520,7969961813278951940243),(1521,9408902454111483855017),(1522,427876601364160520),(1523,9408965499558397796542),(1524,69824692879389),(1525,6308495389),(1526,134153036538019),(1527,116557896908881),(1528,999917328870326343),(1529,999917328869679127),(1530,6678189784575616131140),(1531,959366236432547868),(1532,129205569724432),(1533,117110136447109),(1534,15436906723),(1535,237585),(1536,8523726942),(1537,66498484090639526938181777),(1538,4949435369222326132931065436749956),(1539,35394610360822934867405160957265117316),(1540,1564799),(1541,57179168251921),(1542,43985767292960),(1543,57179906801696),(1544,136905574113496),(1545,6308765725),(1546,972895730300928150),(1547,17593863946247),(1548,3837386693622905561120),(1549,57181383442509),(1550,972895727280791687),(1551,126458804101254),(1552,69521204589670402033369222),(1554,647200),(1555,8486475169637499846790),(1556,468430992672677920),(1557,468430992672694351),(1558,1765480330611507246),(1559,50780529785106249844572200),(1561,1049447026616762533),(1562,136904567333017),(1563,972865490711117959),(1564,73752887527039391577047172),(1565,62870636653085369849487496),(1566,109413085077638),(1567,6174728272),(1568,959370086871089300),(1569,572023680042516567),(1570,9003056068993060610221),(1571,6493974569610265034833),(1572,5839126593),(1573,9003074085041173471396),(1574,5903665252851260727429),(1575,1121526065091354820),(1576,972895731307823254),(1577,91816133959767),(1578,855781792648306775),(1579,12752167047),(1580,1035923583082487959),(1581,136905171460325),(1582,17614177713508382658974747613263503364),(1583,468429893161099300),(1584,139649251794984),(1585,6174277649),(1587,311994441502525245713119985710),(1588,1031423832416821381),(1589,972895731307823239),(1590,6107619360),(1591,50581897322528),(1592,696387),(1594,9224493560170953719986),(1595,5704925204),(1596,9003002018649834406021),(1597,9187469459386929922181),(1598,1148545463832068262),(1599,9002898420463094104198),(1600,29139004497942),(1602,8707854107422026244236),(1603,887308094182588581),(1604,1031427680908943508),(1605,8523538499),(1606,5839020054),(1607,88859885128367218314510342),(1608,544974042382540808),(1609,127008962560169),(1610,1121513417351659677),(1611,752158319288533062),(1613,810740302977540228),(1614,468429891080462377),(1615,119859586490514),(1616,972895731106570390),(1618,139652943790279),(1619,6235720156976914792593),(1620,9002984002601856114836),(1621,1044928033423761544),(1622,292768063391268881),(1623,1076417492459208774),(1624,8080475631340185878675),(1625,35735805804552),(1626,999919528296767623),(1627,4362584112),(1628,1121518367436087431),(1629,8560050449808729710601),(1630,604184865318429938479590047876),(1631,7969961829224420794503),(1632,140204444541154),(1633,17593863946257),(1634,5704810556),(1635,1040457422433755271),(1636,35738289143833),(1637,968373436022988947),(1638,9003002018649833898131),(1639,6979870728),(1640,8523374642),(1641,981897982155882520),(1642,9187469458837173674137),(1643,62871706577752443885592712),(1644,7563957791726800871560),(1645,959366236768223379),(1646,14965932064),(1647,1062977070777794597),(1648,35738289143837),(1649,544996034964373574),(1650,69521425955105635693084806),(1651,70126220951341722831732870),(1652,4362584124),(1653,97867676172351),(1654,140200685912214),(1655,35738289086496),(1656,1044962118485704840),(1657,9003056068993060544676),(1658,792726454291046533),(1659,67076383744045),(1660,127005539770518),(1661,959366238378950809),(1662,972885831676248197),(1663,139652943691981),(1664,770065),(1665,136903493230745),(1666,51682885648409),(1667,51682885672985),(1668,74961296977421648721526932),(1669,50581092057133),(1670,761196308224704647),(1675,6308929601),(1676,5839167553),(1677,6308888601),(1678,56630687997974),(1679,14026522656),(1680,468430992672743462),(1681,35738154827801),(1682,105007723020320),(1685,8187977788),(1686,136905573990569),(1687,7969754636150751002757),(1688,972895727750684820),(1690,118209446748295),(1691,4362584093),(1692,12818833495),(1693,116561924366501),(1694,7933050304136087781508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749861,get4 s2749861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2272611c4130a05 0x1be4618c5890b06 0x2a2438f87e498cb 0xe543f487e113de) (w 0x301c0f88c6515ae 0x4ac2948bfb023a 0xf740b74c0782ca 0x31ce602808918cb)) (q (w 0x85c19d81f50d4a 0x2fec08e86b30fba 0x31ca641cc07072a 0xcec0fa86a50626) (w 0xe545fd811d0d66 0x13544338c6498e7 0x118420985730a06 0xe5408e86b308ae))) (q (q (w 0x301411c834c98cb 0x27bc1ca86b315ca 0x31cc0f88bfb18ca 0x301c0b783d51906) (w 0x151461143d5823a 0x135466d818108aa 0x47435983d50303 0x301c1ca838d17f6)) (q (w 0x1acc0c043d59906 0x1acc4338c048303 0x2240c081f1023a 0x301c6418c7307aa) (w 0x2fec08e838d072a 0xf5661885aa8303 0x47435981811225 0x219e11c82648303)))) (q (q (q (w 0x474044813f02e9 0x219c1494ae58302 0x3014230808911e6 0x7d4352831316ea) (w 0xcec1c9838d072a 0x2fec08e86b3066a 0xfc4602438d8302 0xce43528bcc90cf)) (q (w 0x6045fd811d0d66 0x219a602c38d042e 0x30141ca8ae50f66 0x6041c681f1042e) (w 0x60608e86b317f6 0xe360de81c70f25 0x219e303864114b1 0x6c00a801f0f2d))) (q (q (w 0x14f43b44a598f56 0x2b961bf86da8a7b 0x2fee03280690a45 0x301602c805d0a45) (w 0x301e362858b0dc9 0x308e099859303cd 0x1636099858d0a15 0x32ca632c617087d)) (q (w 0xc5334c738266 0x257e001895e94cf 0x3237fc0030dfd 0xc381400d8006) (w 0x2bfe0018afe8e07 0x1c12386c0030e19 0xc38547058006 0x1cfe001873e8e17))))) (q (q (q (q (w 0x1cea3a0c0030e81 0xc384473b8006 0x1cde00187368e13 0x2b6213fc00304fd) (w 0xc5e04ad98006 0x23de00188f69783 0x2d8a4e3c003138d 0xc59b4b638006)) (q (w 0x2c960018b24966f 0x317204dc0030135 0xc4294c5d8006 0x214e25888f68007) (w 0x320e3e685291135 0x320c293852d0f85 0x221429587c09907 0x41c089887e9933))) (q (q (w 0x343e095850a9947 0x33a2688c5410b39 0x1c2c39f4d13875e 0x1c2c39982329a2b) (w 0x6c2693c0cb16ee 0x32620d8c0cb019a 0xd2a64cc6b51906 0x188c3004d298bc6)) (q (w 0x67a699c5b9047e 0xa943414d3f8306 0x1c2c3954d41855a 0x1cc41194d438416) (w 0x18bc5404d458e76 0x351e386844e8c5f 0x352626c81450a3d 0x1b0c360864911ed)))) (q (q (q (w 0x99a6a5c6db0dbe 0xd226a6c26d006e 0x25126a7c6a50286 0x10cc2914d518286) (w 0xac6a14d53929e 0x17726a1c323064a 0xc944274d55843e 0x355e36d86890d7e)) (q (w 0x35662c884190a11 0x1cec6adc1310e09 0x90421786029abb 0x15fc2bc87668483) (w 0x358615e865e9abf 0xd244bdc23712f5 0x25ec4ba4d63869a 0x3f44cd497b869a))) (q (q (w 0x247437a4d658ad2 0x289e1bc8a269acf 0x34126b4c3f71a8d 0x1a344c34d058b26) (w 0x20d26b6c3271ad7 0x34ec2ed4d6f85fe 0x190c31f84570bb2 0x35c61dd88b69a77)) (q (w 0x23126b9c61d1add 0xeec45b8d759862 0x17ea6bbc507074a 0x17744514d7980ba) (w 0x35f630f86009af7 0x2a5a6bfc20104b1 0x30dc19c8c7f0d4a 0x17fa54bc6b3023a)))))) (q (q (q (q (q (w 0x190c320860100d2 0x360e0a1834a9b03 0x5e206cc14101b1 0x1d526c2c17701a6) (w 0x35ba6c3c13b027e 0x1ec5fc4d6f8c26 0x23142c78a6680f7 0x6fc0ac4bf98dce)) (q (w 0x10744ae814319a6 0xfd41a684410256 0x95c0fc822d0bc2 0x118422e845704b2) (w 0xb5403f86430c7e 0xc0c52c883507b2 0x35bc22b846108ba 0x55a0dfc6fb1166))) (q (q (w 0x16242d34d8981f2 0x1a6403f8b889b17 0x1bec4598d6f037e 0x115c16a830314b2) (w 0x20d41ec846108ba 0x5dc0a08754837f 0x285c69d4b899b0a 0x13446724d6f8d52)) (q (w 0x6fc4514ce59972 0xd3460e8248837f 0x5da6c6c5e5051a 0x50c1ec8d8d07be) (w 0x261c460884a87bf 0xf7c294888d07fa 0x20d42da83d90286 0x1ec12c43df837e)))) (q (q (q (w 0x334c014884b0402 0x183c2de82d507be 0x1174230895d106a 0x5da03dc1bf08ae) (w 0xdcc39f43df8286 0xd1c62c834892bb 0x230462c8346930f 0xf641468c59861e)) (q (w 0x4ac4b44d8d8bca 0x9441168969869a 0x22dc30783d905aa 0x6fc100807b0df2) (w 0x1ee6c6884b106a 0x1a9a0dfc1c31429 0x3636321864509a2 0x1ea6c7c6b3061e))) (q (q (w 0x1894455407b85fe 0x190c32086d100f6 0x17fa6c8c07b1156 0x1afc36b4d938c86) (w 0x2c663a08b189b2b 0x365e1a78417140d 0x366612b822d0c01 0x35cc17f88350102)) (q (w 0x22cc321864105aa 0x11742308cd31b22 0x1a0403d88ab08ae 0x1bc403f8d7e9b23) (w 0x117422b86090c3e 0x1fc6cc46f188c2 0xc0c52c82d51ae6 0x1b4445982ff106a))))) (q (q (q (q (w 0x1184321807b1156 0x35ce320845708ba 0x321e2ed8c870bb1 0x3666321863f050e) (w 0x29626cdc4cb0d21 0x115c16a83030de2 0x1ec455846108ba 0x367637a88b68de3)) (q (w 0x367e28785770b26 0x242a6d0c11302dd 0x20d26d1c7551b0e 0x16c2378cd730de2) (w 0xbfc3784d738a9e 0x296403f82568de3 0x117422b82d50606 0x182441a822d08c2))) (q (q (w 0x212c1878347047e 0x1ec45583d90de2 0x17fc20b8d9e94b3 0x4ac0a1889914b2) (w 0x190c32086451182 0x364403d88ab07b2 0x1d5203dc6f11096 0x228a1ecc1090232)) (q (w 0x19453946f187fa 0x4f4085817494b3 0x190c32086d094e7 0x1a9c359888c9b23) (w 0x190c32284c10986 0x364e3208d929b3f 0x369622e85070bf5 0x18fc1fa83fd1af5)))) (q (q (q (w 0x1ec6c886fc9af7 0x36a61d28cb69b4f 0x19142fd85150dea 0x217c16a845d0c82) (w 0x369e6c08da700f6 0xfba6d2cd811b49 0x76c0b88113020e 0x1fa40e88ba69b57)) (q (w 0x2043e581431b56 0x226430e825700d6 0x18046c0822d1b4a 0x36444598d931b4e) (w 0xb5432188190c82 0xa1c182883510be 0x2562182c28d00f6 0x20463949598382))) (q (q (w 0xc163408304974f 0x36060ec83010f55 0xa3445188eb0bb5 0x3646321863f0522) (w 0x2bc6321864115e1 0x2bc26c9c9250a3d 0xc161828da58c4e 0x140a6d3c37b1095)) (q (w 0xdec42f4a8d951a 0x4ac6754dad80f6 0x36b40e483d29b5f 0x36c603d885f05aa) (w 0x1d526d9c59b0de9 0xc3c1a34db5842a 0x228c3588d909b6f 0x36ee0e083d09b73))))))) (q (q (q (q (q (q (w 0x367c6dec12b1525 0xc14455830f0696 0x36fe6d8884b1132 0xc3c69a8db504d5) (w 0x212c187834b028a 0x1f2a6dacdbf1b62 0xd2c09581431966 0x36fc6da806b061e)) (q (w 0x1ec42f8db11096 0x36fe16a895a9b6b 0x257a6e0c8cb1175 0x260a6e1c3090616) (w 0x130c45d4dc58aba 0x37264c1884a9b8f 0x35bc44680290aba 0x2b3a6b7c8990a4e))) (q (q (w 0x1abc2ed4dcb875e 0x373e1bf88f69b9b 0x36fe03d8dbf10bd 0x1ec42f830f1b4d) (w 0xf4c1e881591b5e 0x20d416a81d70102 0x369e03d885f1b6a 0x1ec42f82d51b51)) (q (w 0x11740a1859a9b53 0x1bd41a68daf88c2 0x19146d387cb1b52 0x369e6df88b70c82) (w 0x1bd2534c41d14d1 0x1a046d34da99b5e 0x1b042ab86d69b4f 0x4ac55a88ca9b5f)))) (q (q (q (w 0x36d604e80be956b 0x97e02d825f0491 0x36fe124806918d5 0x212a65fc069197d) (w 0xd0c56e81c91322 0x10cc52e85210eaa 0x11741468dbf197e 0x369c03d885f05aa)) (q (w 0x1a9a6dfc4d1060a 0x212c3598dd1861e 0x1f2c0eb83d306f6 0x19142688dbf0a52) (w 0x1ec42f82d50c86 0x98412d85da9b7f 0x8b42c18a689ba7 0xc1445586111b4e))) (q (q (w 0x190c31f8dd29bab 0x375444c4dd39b4e 0x1d043c44dbf9b7e 0x10ca6ebc6611bab) (w 0x18444554dd980d2 0x37760fc83229bb7 0x1b6c66286891af6 0x1ac4425855d06f6)) (q (w 0x36fc44686811a76 0x20a69dc07b10be 0x111438881d903ae 0x36b425a870307a6) (w 0x25cc1038aff098e 0x92c1fe84210b92 0x223416a88770c6a 0x2ac424885b51b7e))))) (q (q (q (q (w 0x1ec42f860b04f2 0xc144558d3b1146 0x253441a8da7045a 0x182c6d3822d05aa) (w 0xc144558d3b1146 0x1c460e4885e8107 0x15744d6497380f6 0x36fc446833501c6)) (q (w 0x20c4258d3b1146 0xf4a6bdcda704b6 0xb546bd836d12e6 0x1fa24b9c07b10be) (w 0x75c0e887cb11e2 0x97c03d885f036e 0x97e14683051b4e 0x156c33086e30b55))) (q (q (w 0xb0c1a987410f12 0x7f412f83d307a2 0x20d4124825100ca 0xa34041884b12e6) (w 0x223416a88770c6a 0x9e455884911b7e 0x228c03d885f0c16 0x8b418288ab1a76)) (q (w 0x47c1cf40839b4e 0x25ac35380d70eaa 0x1914143830f15a6 0x96c03d86430522) (w 0x369c04188b30d5a 0x217a12fcda7047a 0xf022adc07b1b02 0x1a5c47f851f0de6)))) (q (q (q (w 0xa440a1852b0d76 0x369c130828d00f6 0xf3a371c0831166 0x156c16a88ff074a) (w 0x369c13086bb06f6 0x97c42580831166 0x22da1e7c07b10be 0xf3c1a289651b52)) (q (w 0x1ec42f86410c8a 0xf3e37188991b4e 0x1adc6e98abf1145 0x22ac3718899079e) (w 0x20c459822d060a 0x2afc45543cf9b4e 0x228c6d3822d060a 0x223412f8dc88ab7))) (q (q (w 0x22cc6d38261142e 0x1f2c03d885f0106 0x285c446855d079e 0x20c4598da704c2) (w 0x1adc6e9855a8dc7 0x1b8c44c80831166 0x20c35d88b28ab7 0x9862ad8da704c2)) (q (w 0x9843558dc51119 0x97c42583cf0f96 0x20c459807b10be 0x14ac6b787ca84bf) (w 0x137428386810d76 0x212c356830f0d4e 0x118432284df1b62 0x1ec41a885f0c86)))))) (q (q (q (q (q (w 0xa3412f8249002e 0x20c45983051b4e 0xb5430a89d880f7 0x288c3e588ab045a) (w 0x369c03d888d0d02 0x20d404188b3060a 0x1afc36c407b84be 0x288c504888c8107)) (q (w 0x190432186d11156 0x22dc3568a251132 0xdec689425f8dee 0x22dc37d885f04c3) (w 0x97e12f884b0dee 0x1cca182c1f904dd 0x156e64783cf8e16 0x75c34185811a3d))) (q (q (w 0x18fc3208a171132 0x1f2c37d885f00f6 0x2692371c8b704be 0x1ec31f864103ae) (w 0x97c3e586fb10be 0x97e37b86e3111a 0x2e22371c55314cd 0x2f845ec8755010a)) (q (w 0x104c27d48f183c2 0x25ce1ca87e891ff 0x269645d868b1591 0x104a4ecc5650fd1) (w 0x13fc27e86a515ba 0x15ca504c4570246 0x2ac627d8af3022e 0x2e2612f86311069)))) (q (q (q (w 0x212a5ecc68f1175 0xa1c1b6837b17aa 0x2e2412586fb10be 0x17225eac25f0c56) (w 0x1c145f0c2030802 0x4bc2d585530ece 0x75c0ac88d3026a 0x34ee43b86350102)) (q (w 0xfc1cd89c9033d 0x30cc2098c9519fa 0x15943f4811709fa 0x115c14882870a9e) (w 0x223435c824b08c2 0x196c69d87cb12de 0x22dc20e8581158e 0x189445585b50dee))) (q (q (w 0x217c5c4862b1146 0x272612f86090df6 0x23625c4c11702e5 0x1bdc45b8bd51392) (w 0x11742ce8ce49393 0x97c31286b908c2 0x97e4e488990dee 0x1c4235cc589116d)) (q (w 0x2c5c44647118df6 0x1bdc35c825f1393 0x804191425f8e22 0x2f5603184328e23) (w 0x2f7c3b385530b4d 0x110a67ec8770c6a 0x187469dc081082e 0x190457888350bfe))))) (q (q (q (q (w 0x35be12f88b30c86 0x310a6bdc55d1645 0x35ec4464c438b02 0x97c4598db91b1e) (w 0x1c14073832a9b03 0xc126d3c4010b86 0xc1622285c900d6 0x299c6d4c22d06a9)) (q (w 0xc8c1838309068e 0x16d432583050b86 0x22cc308807b10ee 0xc1c6ee430584be) (w 0x228c3578d8d0bb6 0x15742b0888d060a 0xdb446c86d90aa6 0x26f43f481df07c2))) (q (q (w 0x310c44c8d811096 0x1afc03d86430c7e 0x22cc6b788ab1812 0x202c6d3430584be) (w 0x1e5412c822f19fa 0x18d410089a107f2 0x1084040844510ee 0x1be445b83570836)) (q (w 0x97c459861110be 0x366434c89869b03 0xa344258d811146 0xc1441a8c09016a) (w 0x22ac22b845d097e 0x1ec34184af1ade 0x1be445b863f0c82 0x30241828c5910be)))) (q (q (q (w 0x1a0c25784bf1ade 0x117422b828d0c82 0x1be445b807b0c7e 0x344348430590be) (w 0x1c14073830b02ae 0xc92068c4450802 0x39c18581df13fe 0x1dc03e87050f56)) (q (w 0x108420d8cfd01a2 0x306c35f807b10ee 0x26f43f488ab0b6a 0x1cc467e40d1916e) (w 0x17b4038865b191e 0x16d460d80d10886 0x34645b8c091156 0xc9434880e70ec9))) (q (q (w 0x1b943b38a6706b2 0x154c2ae864b118a 0xdb446c86d90b3e 0x12e43d581df07c2) (w 0x302462180d10962 0x1afc03d88770c6a 0x22ac2da8c1b0496 0x97c45989bd0fd2)) (q (w 0x2262068c609116e 0x97c4598c431b1e 0xe544ec88d886b3 0xd6444644bf86da) (w 0x228c068884b1af6 0x22dc313862d1156 0x34612f88b30df2 0x39c1b9838512bd)))))))) (q (q (q (q (q (q (q (w 0x95419383230046 0x18d414381f90446 0xd66425883510ee 0x7fc3b2c0e71a8d) (w 0x236419183250aa6 0x10840ef83e106da 0x11043d584b50962 0x17841fa8c0b088a)) (q (w 0x261c183869906b2 0x190c31f8635051a 0x20d4040807b10ee 0x1fa460485e51096) (w 0x1be445b884b137a 0x97c30485e50c66 0xc24191435981a2 0x202e4058b6313b3))) (q (q (w 0x2f7c02a87610851 0x2e340ac83f90b02 0x754605857506ae 0x2d4405d880b0972) (w 0x187c451820104b2 0x18d442583591156 0x22dc30486bf10ee 0x34441a80810df2)) (q (w 0x31621acc85f060a 0x22dc2f2828d1812 0x343a405c85f0df2 0x27fe18783491b3e) (w 0xa42c088c5074a 0xd6440588ab0c3e 0x22dc18280d1106a 0x1b92068c85f0df2)))) (q (q (q (w 0x1f2a182c5850cb6 0x278c1e640d181a2 0xd66320864506f6 0x97c1e1843b1131) (w 0x141c2998a088877 0x1fa46c885bd0876 0xd6442586b30aca 0x1bf42d785770a9e)) (q (w 0x16c42ae888d0786 0x202e3e5825f03ae 0x10844f1c02d0135 0x5640ad84451413) (w 0x202c41a808106ae 0x15dc2ae856506b2 0x1a0c25785af0b62 0x1ec43b863f0c82))) (q (q (w 0x18441e186fd03ae 0x97c45987cb01a2 0x1d142ba82e09017 0x154c1ac874d0aee) (w 0x2ec60d8c291a96 0x92c31688a30b6a 0xae430888770c6a 0x22cc1bd83d3079a)) (q (w 0x1f2c06881d704be 0x18d41d38d5c86b3 0x1d742034bdf90ee 0x32c5ef4cfd8e1a) (w 0xb74508815902b6 0xae41ac88350102 0x75c1bd83d3079a 0x17221acc7cb01a2))))) (q (q (q (q (w 0x2c4c2028c6f0932 0x21dc31a855d07fa 0x1d32202cc1b03ae 0xb04330878118da) (w 0x1acc21d8abf160a 0x306c6148405111a 0x92c31688a30b6a 0x1b840eb88770c6a)) (q (w 0x22cc30883c30dfa 0x2822202c84b04be 0xd5c222855d0aca 0x22cc30888770b62) (w 0x223221dc08104be 0x1266425855d1b1e 0x1d04360877f0e8d 0xe941e882d711ee))) (q (q (w 0x31bc3a885770dea 0x190432284990b56 0x22ea24cc8770c6a 0x226418785831b3e) (w 0x10ec25a84b10932 0x2042de815902b6 0x212c20288350c66 0x75c2f2880b06b2)) (q (w 0x3441e186fd0f96 0x12bc69d435984be 0x18fc32086830bfe 0x22cc30e807b0c86) (w 0xc246ae440584be 0xf4c15b832305ba 0xdec50889a10402 0x56406588770c6a)))) (q (q (q (w 0xa221dc08102b6 0x228c21d884b18e6 0x20d404084050c3e 0x75c1ac88ab1b4a) (w 0x249a068c7cb01a2 0x34521acc0f907fa 0x1cac10444058176 0x17142e4870b0c96)) (q (w 0x12661fe8b128877 0x1074264858b0a11 0x202e38487788f97 0x9e2493c9c707a5) (w 0x16c2504c231084e 0x2f7e25a844508da 0x1dc03887030e89 0x2042224d0f85c2))) (q (q (w 0x1b0429c86d69a77 0x4bc09a870c9a97 0x1b0c1b986d89abb 0x360667c84329adf) (w 0x23ac6c6c6b10bc1 0x75c6774d919146 0x36962b28a049b33 0x1cfa6c8c3f51b21)) (q (w 0x2d126d3c3ad0752 0x13f25a2c6410c8a 0x48450c4dad8072 0x5dc04483d89433) (w 0x22326d8c0d102e6 0x3445528d8715ba 0x234c4294aa5861e 0x312449182dd05ae)))))) (q (q (q (q (q (w 0x18d41d7895b0392 0x2b762c0853b10ee 0x361e2d784b90f55 0x2b7641a8add116d) (w 0x27fe2c08d7713fd 0x1ec46284bf05ed 0x2b744ff885e897f 0xebc6e049ff916e)) (q (w 0x2a9467c88ab0b02 0x2a964ff88b7061e 0x160425f81b7162d 0x2a9442f8181111a) (w 0x12fe45b80d113fe 0x23da4ffc6850bdd 0x2d544698aa58916 0x3124375892306ee))) (q (q (w 0xebc689895b0392 0x160443b86350a76 0x14ee25f884b116e 0x368c008809d11a9) (w 0x22ac08b8a79048e 0x1574621854f111a 0xf841b683a111b2 0xa1c68087ab03c2)) (q (w 0x160403d84610522 0x12fc45b825f1166 0x35dc068853b10be 0x36ca1d0c53b10be) (w 0x11743208645074a 0x12fe1d0850708c2 0xb5c38a855311ed 0xf442d588d305ba)))) (q (q (q (w 0x14240e48c49090e 0x21dc31a830f1b3e 0x724677453b8b06 0x14ec43bc84b0c6b) (w 0x14ee25f885f106a 0x367c2e588bb1155 0xe842c18643061e 0x217c25f88770a76)) (q (w 0x12da1d0c3a10df2 0xb0c2f744b78ac2 0xe9467444bf857e 0x3440a188c10a77) (w 0x5d243bc3a11132 0x76c5a348ab8236 0x45c26885290f56 0x153c3f4888d05be))) (q (q (w 0x2544609855d07a6 0xa1c41a839b0392 0xe8444c80d10522 0x22321cdc85f10ee) (w 0x14a44e4495b8aba 0x23c0b78175036e 0x8f4192875501c6 0xd241a68307062e)) (q (w 0x226406881430736 0xe9443b884b0742 0x33a442f439b90be 0xe4208439b8736) (w 0x115c0b9816f0a52 0x7846c3487781a2 0x228c2f08877036e 0xc8c07181f90402))))) (q (q (q (q (w 0x344321863f064a 0x1a641cd83a11132 0x23041a4884b060e 0xe8444c80d10286) (w 0x25cc1f049c9906a 0x25ce03d81b7039e 0x16ac2a781ef12b5 0x280a4adc0d112e6)) (q (w 0x22343f48973837a 0xf84294839515bb 0x256c3d581e111e2 0x3441d0889900f6) (w 0x256e1d289c891e3 0x22346bd8d911989 0x18fc148828d0302 0x256c12f88b30c86))) (q (q (w 0x2232677c39b01a2 0x14a42d587e90abe 0x5bc0ba81b703ba 0x368c047832501c6) (w 0xd341a4823d060e 0xe8444c83a50286 0x212c1cd80d112b6 0x34043d5495b99de)) (q (w 0x3440db816f0122 0x7846534cef81c6 0x16bc25c8ca78f56 0x33be07180d119de) (w 0x22da478c8f10735 0xe6c45bc3bb118a 0x21da478c8f112b6 0x2a7c08e81ef145e)))) (q (q (q (w 0x26b4475487781a2 0x5ac3f482650abe 0xa4414680e3022a 0x1fa2146c0d100f6) (w 0x3440db81dd1406 0x1f7437884448523 0x2243d587550972 0x344035808f0122)) (q (w 0x2b140e787aa8de3 0xa343f480a91406 0x5bc08c811507b2 0x115c1438db10de2) (w 0x604446829100f6 0x22dc4e441cf81a2 0xd22146c95b0736 0x23ae18389fb1ae2))) (q (q (w 0x26b24e4cd01194d 0x1fa444688a30abe 0x10c089811b0bc2 0xd2411e86991b46) (w 0x344321863f069a 0x149401d8d3c8c87 0x8fc5238dd9017a 0x1eac0f0809104ca)) (q (w 0x190c1dd859d1a02 0x1ec230845d1032 0xca40fc89c901a2 0x226447580d119de) (w 0x23c4425895b0742 0x3440a1839b051a 0x2232146c3a11132 0xe8444c8d8f1a2e))))))) (q (q (q (q (q (q (w 0xff46b643299096 0xdec146439b8402 0x2602194c85f0652 0x8f469a8265060e) (w 0x1d54068808900f6 0x3440718113020e 0x71425988f688bb 0x1186316822a838b)) (q (w 0x23da321c3ff09dd 0x45456e4755856e 0x244a40cc0d1023a 0x5bc01b82270d62) (w 0x34419a82870522 0xca440c828d06da 0x206443b888c9033 0xca240cc3a11132))) (q (q (w 0x3440a18819039e 0x22da0e7c3a11132 0x1ec14883e1074a 0xa46194828d06da) (w 0x2e2240ccb1f09f9 0xe1c3f4487783ba 0xa44446852910ee 0x212c14683a11132)) (q (w 0x50c19480d1039e 0x73e1d0889901a2 0x2a45fd816915f1 0xa1c08c811507b2) (w 0xe8444c807b08ae 0x34418781cf0aee 0x15741fe8b0282d3 0x5a419c86b11146)))) (q (q (q (w 0xf441b682df0f56 0xd2c1d281c9079a 0x5a641a830f1182 0x3672146c3fd11c9) (w 0x5a442542918b12 0xe94148416990be 0x73c2bb86410c8a 0xca60ec8cac8523)) (q (w 0x5a442f82910c69 0x289c347897e82d3 0x15dc5a286b88523 0x5a60e7816907b3) (w 0x223426885290a3d 0x226406881690c8b 0x5a60e785770742 0x1eac35cc4b9167d))) (q (q (w 0x5bc446c1b703b6 0x5a406881150de2 0x76425c8d728de3 0x24405387ab0342) (w 0x115c143816f011e 0x2234068428781a2 0xe946868da288af 0xa1c047836d19d2)) (q (w 0x34422e845702de 0x212c0b483a11132 0x228a143c85f0de2 0x12bc341862d12e2) (w 0x1ec31f86410b62 0x157c42f81d102d2 0x212a03dc2870fd2 0xa1c3f4807b0522))))) (q (q (q (q (w 0xf640e7407b90be 0x2264068864500f6 0x50c0e785770742 0x1ee1d0889901a2) (w 0x22cc03d861d1069 0x2bc46ed40d184be 0x97c459807b0c12 0x3fc382407b81a2)) (q (w 0x1c34213850c81a3 0x124460041699aba 0x97e2ab8b70839f 0x1b62143c5510ecd) (w 0xadc11a43a18c96 0x9521ecc25504b2 0x1be445a445780ae 0x154636186d888bb))) (q (q (w 0x341a31fc3951225 0x1b7442e46418b06 0x1bc631b863d0c8b 0x193a3d5c3790655) (w 0x75c2d847e995ca 0xddc102832a906b 0xe861bf83a09097 0x217e08a839515f5)) (q (w 0x15422f3c5e70d21 0x77442f488d86e2 0x2266123860290bf 0x228e35e8b950691) (w 0xedc1dc81f30525 0x22ce03d83490696 0x96216cc02505b1 0xd2a45bc0250056)))) (q (q (q (w 0x18ec34848e5861e 0x1cbc1ec48eb8c7a 0x256e3638b3291e3 0x1ba24b8c29d04b1) (w 0x2b2a4bfc6c706a6 0x224c0c61f0cc6 0x1fe448e40098ec6 0xa1a4e4c07b0776)) (q (w 0xdcc4ec42878ace 0xe9c1d5873a93b3 0xb741be83d29407 0x113c39a823486fb) (w 0x1b7a513c419083a 0x1a2436b4a2f88de 0x15745eb84e8948f 0x25b2562c4c30a12))) (q (q (w 0x115a56ec4c30aba 0x115e09c850d009e 0xd1a572c03d1935 0xcaa578c1f503e6) (w 0x193a1c1c1fb0706 0x2bee36f8af988de 0x35f2599c6530bc1 0x11025a2c5b90cc6)) (q (w 0x17625b8c41f00e6 0x8b45a24b898c3e 0x2e262dc8b88972b 0x1e82149c07b0525) (w 0x1ec4f847a180f6 0x27be03d89ee93e3 0x245a530c07b14c1 0x1ec48e491780f6)))))) (q (q (q (q (q (w 0x2aee03d8aba923b 0x2ba24bac07b12e9 0x1ec00a4ae980f6 0x6e03d801a802b) (w 0x1ef200fc07b003d 0x1ec17647bd80f6 0x23ce03d88f285db 0x358a407c07b101d)) (q (w 0x1ec6b34bd780f6 0x1ee03d897a9937 0x20424bdc5831589 0x7cc4068821168a) (w 0x329e4f78334958b 0x1e3a31fc63f0fd9 0x1ac44674cad802a 0x341e33185fe99df))) (q (q (w 0x2b3a686c1dd0fd9 0x2d0a69ec2c1057e 0x1a2436c4b438e12 0x359e15c873e9ac7) (w 0x5400f801b0f15 0x35c60f98a8a9adb 0x35de2478489087d 0x32b26b8c1f51ae1)) (q (w 0x33ca656c01f0036 0x2002679c62d0426 0x7c3b7480186da 0x2ddc6474d7d802a) (w 0x363e1bd86de9b0f 0x1cfa6c8c6890645 0x1f526cec36f06ee 0x364436d4d9f8702)))) (q (q (q (w 0x9e22e1c5c31b47 0xcea389c8df0e26 0x17226d8c1f503e2 0x6e40aa4db38b6a) (w 0x36fe16786f49b73 0xd2a6e0c3710799 0x125a524c1f31492 0x125e1df891d13e2)) (q (w 0xa4a484c13f1211 0x23da6e4c2e905ea 0x85c4ea4dd38756 0x16d46474ddb8d62) (w 0x324e64988ae9bbb 0x1ea6eec72f1bb9 0x47c3c6407b923a 0x14fa6efc7b1021a))) (q (q (w 0xc5c3c74de18d82 0xb541324de399f2 0x379e18b8cf89bcb 0xa4a6bec01b1af9) (w 0x189c43c4de9876e 0x33e26f5ccf90d46 0x379c3bb4ded861e 0x37c611f83469bdf)) (q (w 0x1e4a6f9c6a3068d 0xee46f447939a02 0x994230826c9bd3 0x35a61ff8d6888c3) (w 0x3a607480f70e19 0x11126fac2c30cbd 0xa841914df788d2 0x1b9c6b083ca9bf3))))) (q (q (q (q (w 0x37ee5a883ca9ac3 0x10fa6fec7310ecd 0x17bc4544dff88d2 0x18ec31c822d047e) (w 0x339e67386029c03 0x3cc3e64e038c52 0x298c3014e058fd6 0x994153891c9c0f)) (q (w 0x29ec1a44e09868e 0x2a1654287ea9c17 0x2cb2706c8731575 0x22cc5604e0f879e) (w 0x2d0a708c30f1372 0x384e1618b438546 0x283270acb9313dd 0x38660eb8e178aba))) (q (q (w 0x2c5a578c3c115e1 0x34e41a34e1b8b06 0x38561878e149c3b 0xbd470fcd7904d9) (w 0x21e416884a30526 0x1a8c1a686290bc6 0x23da710c34b062a 0x1bec4264e23852a)) (q (w 0x389e33386009c4b 0xf82714c1d918c5 0x2243bb4e2b83be 0x4544f883349c5b) (w 0x176c0218a369c5f 0x83c14940438bbe 0x28de19c83350622 0x108c2274e3193e2)))) (q (q (q (w 0x380c007822a9c67 0x1a54135826d054a 0x38de03e879a9c6b 0x387a71cc9651171) (w 0xc542f184a31b92 0x372611f8cf91bd6 0x37ea522ca450fd5 0x8fc7104dfb875a)) (q (w 0x19b633685fa9c3f 0x3312701c23f1c05 0x298c1f74e2187ea 0x38f633c8d4c9c77) (w 0x21aa17bc36d05ed 0x202c3274e3f894a 0x39063828a029017 0x38d26bcc4a31af1))) (q (q (w 0x1a5411f8e03152a 0x361c3988d5e952b 0x7c40f982669c6b 0x109c2118d469c87) (w 0xbcc1738292884f 0x2bae5758cf89c8b 0x110a713ce270525 0x3f43f64e478972)) (q (w 0x2a8e25c8aa281fb 0xd2a4ddc1d51375 0xf946b44e4981a6 0x392e0798db89ad3) (w 0x27ee1838ab913f5 0x9b255cc315068d 0x229a479c92111e6 0x18644114921971e))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c4514b8f908a 0x393617f8e429147 0x1532727c61110b5 0x394634b869302fe) (w 0xc9a5bfc60f16fd 0x344c45c4e538616 0x1b941d48a669cab 0x8b44d04e578dd2)) (q (w 0x396e4f482929cb3 0x562625c61f1895 0x75c5b34e5d80de 0xf3e1e782349cbf) (w 0x5ba730c30911ed 0x19bc2fc4e6383b6 0x399e0fd83229ccb 0x60a4fac11313e9))) (q (q (w 0x1cc12b41838a92 0x2c9e08b8b269cd3 0x354226bc59709ad 0xc3c5c24d518a52) (w 0x201e3078806970b 0x2bfa539c52914e5 0x13242c64aff87d2 0x2f3e0028bce8b1b)) (q (w 0x2922672c52719c9 0x36c47184a4983ea 0x28de5f68a369c63 0x2a52213c3e7084d) (w 0x189c6e44a958c52 0x289e20f8a269b93 0x3592582c60d1609 0x1aa454a4d65870e)))) (q (q (q (w 0x289e1f38a26952b 0x56a735c22d14d1 0x74e0e98e6d80fa 0x1eb2737c69f069d) (w 0x7fc19343c98792 0x7440eb87b09ce3 0x2e144dc8e0c9ce7 0x5c2706c81d061e)) (q (w 0x182c4184e758116 0x20ba401c803105e 0x22ba73bc61d0c2e 0x20e273cc8390c26) (w 0x182c4574e7b8c3a 0x184444f4e7d914e 0xd3c1d286ea9cff 0x180c30286a30cb2))) (q (q (w 0x255c28584170256 0x18444574e818b02 0x3a1630888469d07 0x39fa743c6170ee1) (w 0x198c3004e7f8c2e 0x3a260f981f71042 0x344a745c6171019 0x75c0ad4d1386f2)) (q (w 0xcac10380029d1b 0x13411a484b9096 0x3a4602084fc9d1f 0x1ec2749c36f138d) (w 0x7fc1ec4e95837a 0x27409081a09d2f 0x3a6e24e80c49d33 0x18a4701806710f1))))) (q (q (q (q (w 0xb1616282929c07 0x3a762dc8219141d 0x196430285e31b2d 0x1a1c46586e5074a) (w 0x21e26cbc5811d02 0x14fa740c3f307de 0x1b162c584c90d8a 0x81c40d84011219)) (q (w 0x243623a84129037 0xd3a74fc0270b91 0x189c6cb4ea1862a 0xc241924ea3847e) (w 0x3a9e087878e9d4b 0xddc195829707a5 0x6c00f83ec9d53 0x118e207840908c6))) (q (q (w 0x1422755c14f1919 0x2e8a756c3e707d2 0x143c0f38ad90922 0x23c638188f09747) (w 0x101a757c1510889 0x119c2204eb18eae 0x397609a8e5c9d67 0x232a75ac3311075)) (q (w 0x2e8c0f3850b0586 0xf341d489c683cf 0xe945e54ba387a6 0x24ae495801e9797) (w 0x2fa75bcc7310c5 0x2fe209803f0072 0x40a75cc4c90a15 0x1437f8ebb8e36)))) (q (q (q (w 0x1c1409c8ad89d7b 0x16bc58a8b868273 0x4ec6f34b1591a6 0x379e10085c6970f) (w 0x80441f8a3d0655 0x1e866f487a0947b 0x2a3275fc68b0a11 0x1eb2546c4c10d16)) (q (w 0xadc5b14ec180fa 0x3b164cb87ce9d87 0x2f82763c0f102b5 0x29f455f4be18c36) (w 0x216a53ec41d0a1e 0x34c0934ec995aa 0x3b1e0e58ec69d97 0x1c2a766c1b902b5))) (q (q (w 0xc2c01689c708ae 0x20fc195868f0612 0x18641008b6d0e22 0x22ec1168ab49d9f) (w 0x2ad62c08a691512 0x3a52768c763138d 0x56274ac5ab0e92 0x158c2d84ed38372)) (q (w 0xb5c1e84563896a 0x3b5e0e187ce9dab 0x3b5276cc5b51851 0x153c5164ed5875a) (w 0x3b760de87ec9db7 0x1fd276fc1bd0fb1 0x9fc3a94bed97da 0x1d4e08e850284ff)))))) (q (q (q (q (q (w 0x3b86183812b0691 0x4de56c81370271 0x284209cc0751619 0x138c45a4ad980ea) (w 0x1a8635084fa89c7 0x143a586cdf50dc9 0x22ec20e868b1b0e 0x15e42aa85aa9beb)) (q (w 0x3b8e17e82648aab 0x3af2375c3b30dd5 0x21bc0ba4ee58056 0x2c14454486f89fa) (w 0xb046164ee78c72 0x2c1455f8c2d8e9a 0x9c2034ee79dce 0x357a774c443087e))) (q (q (w 0x324a775cee90eb2 0x1c32649c417083a 0x143a776c0f501ce 0x3a7a777c5af0872) (w 0x2a2274fca11040e 0x185c42c4ef18266 0x3bd630b87e29de7 0x2ae277bc6110f8d)) (q (w 0x27b2479c8f3076e 0x6a454449ed883a 0x2ae61e983cb034a 0x101c6aecd5d0eb9) (w 0x72e0e5813902b2 0x1f3a77cc4a50189 0x4943c64efb91ea 0x5dc0858e2c9dfb)))) (q (q (q (w 0x1dc5e34e2d94fe 0x3bfe0168440978f 0x156a59cc4cb1671 0x2b222adc41d139a) (w 0x4cc7694f018d0a 0x36de11f8db69e07 0x15ba782c0cb1d79 0x2e5412a45458a8a)) (q (w 0x1f240fc80810052 0x1acc091883316ba 0x1f9c4458db703de 0xe042a7855d1092) (w 0x2d045a586dd06da 0x22d444b863d0c6e 0x27522b7c85d1152 0x1b74424821d0d62))) (q (q (w 0x205c48e863d0c6e 0xe940e483cd06da 0x2bd430e8832972b 0x39c038870a95eb) (w 0x70443a815502b2 0x85470483349e0f 0x222a704c30f047e 0x153c2ae87c903de)) (q (w 0x15bc5ca8b4b0052 0x2b0c6f6885d1066 0x3c2644b88b51152 0x15bc5ca8de71141) (w 0x22d431d863710ba 0x22841008b6c8adf 0x22d437c856e96db 0x240e29589028adf))))) (q (q (q (q (w 0x1f9a5cac6f71169 0x2aac08f80e31b72 0x5140a387c90eda 0x379e187812b0286) (w 0x22a44508af51e12 0x20ca785c897116a 0x3c2c424856f0b96 0x22c445085b915ea)) (q (w 0x15be45a88a9172a 0x18f431b845d0c89 0x2e5430b88b08c8b 0x38244194af58ade) (w 0x564071806b0052 0x1f243b681c102aa 0x4ac0a18145028e 0x212422e8f0910ba))) (q (q (w 0x15bc2de8af50c8a 0x22a445a8897102e 0x15be6ec834c88bb 0x24922fac22d0be9) (w 0x20470746458a26 0x5540ac842101ce 0x212430885ed0bde 0x159444587e70fa2)) (q (w 0x21745a5854f0aba 0x21d431d863904fa 0x8c0e185130256 0x144e0a281470eda) (w 0x3c1c39980811659 0x1f460e1815904fa 0x20cc1e8821b1bc9 0xd1c01483a5123a)))) (q (q (q (w 0x1f44424830f1bce 0x18e440b85ef045a 0x51c3b680230c76 0x4ac0ac806b028a) (w 0x22d422e85130386 0x144e22e8611112e 0x1f9a492c1251555 0x2aec42e838b17b6)) (q (w 0xe2e31e88171586 0xeec3088a710699 0x18f431b86dd10ba 0xe2c424863b0c72) (w 0x1c0a538c8b50717 0x217439787d1025a 0x380402b8ced0466 0x80441988df06aa))) (q (q (w 0x9f431b8795040e 0x9f630588750c72 0x1f461878da90695 0x29c4450827d1092) (w 0x22d422e86390a26 0x144e31c87d084fb 0x237c70084171829 0x21243ca82011066)) (q (w 0x18e431b860b0a26 0x144c1c588a08a27 0x153c5a5438b916a 0x3e43f3888b1432) (w 0x144e0e181551902 0x4ac2898de71091 0x144e0a281470eda 0x5645d5843711bd))))))) (q (q (q (q (q (q (w 0x70c28988a10c16 0x18e413e838b0256 0x22c213ec45d112e 0x9f645a827d0dee) (w 0x1f221c5c6130bd9 0x105c2fa427d84fa 0x18ec31c85231b26 0x1b7442445138286)) (q (w 0x153c2ae888b03de 0x18f431b81c90b56 0x1f9c0ee8a7e8beb 0xc5c65f8ad70eda) (w 0xeec483834d1a9e 0x144c2bb85f510ba 0x15745a545138286 0x9f428985291116))) (q (q (w 0x9f644b88b508ba 0x2b2a0ecc1d91199 0x1a5c28e445d8cca 0x17d621985248a27) (w 0x18f6370858909c5 0x18ee31d863919c5 0x3af213ec63d04f9 0x1c143b382870ab2)) (q (w 0x50c1a74287800a 0x30ac2448ebe8ab3 0x146453185fa8c7b 0x1804301834b0cca) (w 0x5645f984428fa3 0x4b4098870c90eb 0x7dc35348a1889e 0x1a41a748cd83ea)))) (q (q (q (w 0x268415b82589433 0x2e0a538c2010102 0x2047664acb87fa 0x2e5633b86f495eb) (w 0x2eae0a3814507d9 0x2f6e0ac802502a9 0x75c5b2c2dd16c9 0x26040348b44982b)) (q (w 0x338e1c28e6680d3 0x364e34c86a51951 0x113a1afc35f073d 0x9c57f4da98aa6) (w 0x56c27784eb0096 0x13c2f84de582aa 0x379e15d8159009a 0x38064f587511b9d))) (q (q (w 0x136418b814501c1 0x1dcc13980209c13 0x383e2a7855d0aca 0x215a5f1cbe30df9) (w 0x23bc19c4e6792f6 0x3afe18d836d0702 0x1bcc1ed8b6f1565 0x7b45fd823d14b2)) (q (w 0xc3c0a1834b1182 0x26e448e8e1094b3 0x32640a188c114b2 0xc3c0a58805110a) (w 0x259442a4a598d5a 0x1bdc52c88910df6 0x2ace31085de94b3 0x215219fc33f1221))))) (q (q (q (q (w 0x296442086fb04c2 0x160c5f54911927e 0x39ac1a64a598376 0x3c1e0ed87a297f7) (w 0x21546968ba71055 0x141c29887c10df6 0x34e462a4f099222 0x22444438f090d32)) (q (w 0x396452b4f098dee 0x20435688411a72 0x2a5441589110f82 0x304444485070d5a) (w 0x141c29888891122 0x1bdc4438f091222 0x33c63148cf0952b 0x9ac5b9808f1d01))) (q (q (w 0x23da5b9cb87047e 0x153c1ea4b878572 0x316c20985030dee 0x17ec22880110946) (w 0x37435580d300ce 0x7dc3014c5b8392 0x165c6564e5983e6 0x7cc3034f098b32)) (q (w 0xa245784f0b83ee 0x2bc640e86f7051e 0x7d42acc3a50ab1 0x2b3c7444f0d83e6) (w 0x7cc0fb86010cb2 0x118c2094f0f9e1a 0x3c3e78788109e23 0x7dc0f9801919cd)))) (q (q (q (w 0x3c3e4088f0f19cf 0x1fd447786b30679 0x7d41b6837b0702 0x74009877303e2) (w 0x69c1e64f138032 0x1af437a83a51e2b 0x278436d85090a1a 0x743bb8607082e)) (q (w 0x7dc40880130032 0x14e42844f1783e6 0x11b46ff4f198992 0x271c31387f09bff) (w 0x3c6e40b87ff0ec6 0x1fd447786b315ed 0x3b3c0e885a10b4a 0xf3456286270ede))) (q (q (w 0x25ec78987730796 0x181c20b87ff0a9e 0x18240f981f71022 0x3b3e009801d0032) (w 0xf4c0d481a50a1d 0x37fc76783a71e36 0x105c2508f171e32 0x20440fb81f30c0e)) (q (w 0x1214304897b1e26 0x743ba8f0f12ca 0x181a767c0190026 0x7cc4048ecf0bf6) (w 0x3b3e00c881103ee 0x33a278bc5771aa1 0x7400987751e26 0x7cc0fa85590032)))))) (q (q (q (q (q (w 0x3c767868ece8ab3 0xf442d887f71e35 0x7242be85870ea2 0x156478e8d170aba) (w 0x4c40887751d9e 0x1566787801d0032 0x156432c8acf1041 0x20442ac86631e1a)) (q (w 0x198c4b288209d9f 0x1dd42ac8ecf1012 0x204400c8013003a 0x7c40fa8cfa8ab3) (w 0x7dc0f88dcc9d9f 0x196c2c08bc09b9b 0x1dc4582864b0cba 0x3c6423886471b9a))) (q (q (w 0x1ffc35f88d90db2 0x1dcc789841d102e 0x4c00e801912f6 0x93413487f09e1b) (w 0x1a0c257844300d6 0x2ae40f981f105aa 0x25ec789841d0c8e 0x18445828abf0cb2)) (q (w 0x1ccc0fe8d869e1f 0x142424a876311ee 0x171c34386c11526 0xb0478786d90aa2) (w 0x16d45828abf1836 0x3c4c20e88170ffe 0x17c2787c61112f6 0x37fc6158ac9185a)))) (q (q (q (w 0x1b7c21f86850d82 0x177c32383f50db2 0x3c3c40686af1b9a 0x1ffc0fb81f11e1a) (w 0x3c4c3b9841d102e 0x7400c861112f6 0x12546334c2d8026 0x2b242f885090582)) (q (w 0x1a1c35f86c11bfe 0x1ffc36c86df0d0a 0x319e308841d102e 0x18b43b7824d1571) (w 0x17841fa8441185a 0x7c47898c670c8e 0x1dcc40686af03ee 0x1564308841d12f6))) (q (q (w 0x4c3da8af10eea 0x1422126c01d0032 0x1a1434586db0b3e 0xfd421f824d0be2) (w 0x1abc63386470bc2 0x10740fb81f1101a 0x18444bd87731e26 0x743ba8af10ab2)) (q (w 0x9363da80190026 0x25ec789859f0db5 0x1afc3608ee69573 0x2f047734c678bca) (w 0x1b6455c8f190c96 0x1ffc31e8c670db6 0x3c4c20e85e5102e 0xb042da8c1b12f6))))) (q (q (q (q (w 0x2ae63088b05157e 0x1cbc28684cb0e05 0x1e3c4258b2d1a4e 0x10fc013804d1d9e) (w 0xb041258ab90886 0x16d45828abf0c66 0x3c4c616824d0b7a 0x1074308897b0ee6)) (q (w 0x743ba88170ffe 0x179435a80190026 0x93657887b50ab2 0x50c6a88c1f0a41) (w 0x10fa2acc52909a2 0x2332319cc2b0836 0x29dc3da484b8d7a 0x74009824d0f0a))) (q (q (w 0x2cc061424d8032 0x34607680d08187 0x3b607684c709d5 0x10ca55cc30307c1) (w 0x34e44b44af18936 0x35c44108a771012 0x25a612687b503e6 0x13aa596c36d13c1)) (q (w 0x161c2d34c1f93c2 0x7dc0f883a2985b 0x7d45fb833a8747 0xcf2633c1f10032) (w 0xe6a69cc7f517ee 0x48c1cf439b81f2 0x7d41418bed0676 0xa0e3fa828f03e2)))) (q (q (q (w 0xdb41bd83811a71 0xa3e0f8801903ea 0x34e60f981f11dc5 0x24ca6b8c3a51991) (w 0x1abc2804ee38256 0x3c3e2938af29e1b 0x376a789c0811b11 0x2fdc2814f1b9c2a)) (q (w 0x3c76359854f0aca 0x2ac6355852d1561 0x352e2648d4b0a11 0x14323a9c6b30ea5) (w 0x278c0ad450d8d0e 0x1945454f1f82b2 0x1e12790c30f1586 0x1e12791c1090232))) (q (q (w 0x3102792c13b027e 0x2143c24c41823a 0x23c3c24f278116 0x39c3814f298112) (w 0x3cae2da8de70e07 0xcd46548a9915e5 0x26643884a998d5a 0x159428383d495e7)) (q (w 0x2ddc5494f2d836e 0x22042de8d431d06 0x312a797c8af0496 0x3482798c6af0c8e) (w 0x3cc44578e7912be 0x22d441c8201114e 0x7e436d86851102 0x1422690c6df0542)))))))) (q (q (q (q (q (q (q (w 0x229c32484271862 0x141c45a88af1e5e 0x1b0434386850d12 0x348436f82a10db6) (w 0xc6c6ab80fb01d6 0x2d3c6b288911b46 0x2dca284c565070e 0x14240fc88210c4e)) (q (w 0x3ec07587cf1a42 0x22446d18d5701e2 0x15946b28387169e 0xa3427440f18636) (w 0x1a9454c86ba851b 0x142629686ab1882 0xe7c588828b130d 0x29d41ee81931472))) (q (q (w 0xaa429686ab1872 0x64e61a8509065a 0x64c27e8c330d75 0x14b435585090552) (w 0x213c44888f51a06 0xf7660c88f68327 0x32aa284c6ab1a59 0x1c42ad49878c62)) (q (w 0x107446e455b80ee 0x149c44e87cf1533 0x316c3bb4b739122 0x2ab4136860500b2) (w 0x387c31482931c8a 0x218c11f830f0a4e 0x20844278db71bd2 0x1ddc04389869867)))) (q (q (q (w 0xa2c1ae8a370222 0x1aac68087af1866 0x30c44278db7047e 0x14245b988af0a4e) (w 0x213c4488215041e 0x16c2284c8b90326 0x3ada4c3c4b50ac2 0x227441c80810df6)) (q (w 0x117251bc7cf0a4e 0x18ac50b445d8856 0x3b1444e802916e7 0x64c28488390f9e) (w 0x64e44888b9109e 0x368a284cabd0a01 0x274c55ec54f06f6 0x3a42619c8b903f2))) (q (q (w 0x34fc3f64cab808a 0x13c437d88631d8e 0x13c63e784d509a6 0x13fc0718e8d13a5) (w 0x20431586a109e2 0x88c14282a90556 0x1aac6198cab0452 0x22e43e788390636)) (q (w 0x31c24f80bc89e3 0x13c2350c1df093f 0x32aa278c8b9146e 0x218c29681f9157a) (w 0x28dc61a8228946f 0x22e4278831b0df6 0x13c468188b889e3 0x30ce2bf850e946f))))) (q (q (q (q (w 0x3c3a61ac4d11e1d 0x340e26880450082 0x294c1158c9311b9 0xe94501829517ae) (w 0x39c07a87051b32 0x22740998155182e 0x22d44108631142e 0x1f3c0e0831b1102)) (q (w 0x13c445c86fb10c6 0x149c69644f1946e 0x22442788192946f 0x22cc18a82928327) (w 0x16e4120883889e3 0x2f5e3048e830c3a 0x2f5c41c82190eed 0xd941a74bd78c3a))) (q (q (w 0xc5c505823f0526 0x1fb260bc14513d2 0x85c091883915ea 0x20e2649c0e31122) (w 0x1ddc69a80e31362 0x1041c387ed021e 0xc9c1958307109e 0x22443e78c93109e)) (q (w 0x218a649c0e303f2 0x32fc02e87ab0bee 0x1fb4268852918d6 0x2de447a81170eee) (w 0x38c0208c930216 0x16aa3d5c1f91122 0x153c0b881b71e2e 0x14040228b7909fe)))) (q (q (q (w 0x1eac35784d10a52 0x150440748f59122 0x105c3418523094e 0x111422082d5095e) (w 0x13fc0fc883904b2 0x175c1fa85091952 0x14a4280804516f2 0x22443d586af09a2)) (q (w 0x1eba649c8f500d6 0x324c04880ad815a 0x1344294850107ea 0x1ac44887ab0d5e) (w 0x128423148f591ea 0x253e4a785210a82 0x1145bc88f51d06 0x2084294850109fe))) (q (q (w 0x224435784d10326 0x13444a748f58f56 0x150c22e8462929f 0x2f5c4a780db0d4e) (w 0x1abc26888211d06 0x2eaa649c5d3008a 0x14040228d219042 0x224435787ab09a2)) (q (w 0x1a0c5d286fc9a5b 0x128c25385229a7f 0x1ebc25d8d3e9aaf 0x10fc5cb85a69cf3) (w 0x2a460280c0972f 0xa0417782d31aa6 0x203c339856b0a82 0x2e5c2578d3f1aae)))))) (q (q (q (q (q (w 0x1f3c35a8c0b0f5e 0x175c1fa8ca911ea 0x64c2848c930a9e 0x13fc0228d2d129e) (w 0x1abc3d584d10a02 0x351a054c8211122 0x12c425a85370192 0x203c3bb807100ee)) (q (w 0x10ac2178441087e 0x220445a8525082e 0x1102177c04507ea 0x13441fa8b9797e2) (w 0x14dc6fe4c939122 0x17cc40782b50466 0x1a0c32c84a31252 0x12bc25884b50602))) (q (q (w 0x22d42928417087e 0x20e445783f51102 0x175c649808100e2 0xbbc1fa8c0b0f5e) (w 0x134447a87cf0812 0xc8c42742ef9122 0xcb63538307065a 0xb541808b5f1071)) (q (w 0x324e2538e788947 0x1fb40cd81df0df9 0x15240e185ab0aca 0x15dc3d78c93101e) (w 0xfd460585d70d6a 0x203c2a3832c9a5b 0xbbc696836d1926 0x134435a81f91816)))) (q (q (q (w 0x23d43e787ab0d5e 0x10242e983f50326 0x2a444884f30bae 0x20e41098c168153) (w 0x2a47418bd70c3a 0x64c35788210ba6 0xab460b40a99122 0x18742dc8b891072)) (q (w 0x1abc4108e8317ae 0xe1c489884e85df 0x70c5ef432d86da 0x2d7c15b829911ee) (w 0x2cd2279c08104aa 0x1d9c2e9c70500e2 0x70c2d884b50baf 0x3d42428881116a))) (q (q (w 0x85c427832701ce 0x2cbc24284f31072 0x1b0c19687ed0ad6 0x1b5c52386df0d82) (w 0x7e444088b50c8e 0x1abc5c582ef0a9e 0x23d43e780a90f56 0x562196c8910326)) (q (w 0x323c279c07100a6 0xb0433087890e6a 0x149420b85f10bda 0x70c2d585771702) (w 0x203e2a784d10496 0x149434182d11251 0x16ac2d88577095e 0x2d7c11682d5069e))))) (q (q (q (q (w 0x153c26881f904aa 0x203c41c80810d46 0x17642d98b89115e 0x2a45c582ef065a) (w 0x22440c987ab0d5e 0x1f3c0e188f50f9e 0x2fc42f6432d91ea 0x34fc2d586590aee)) (q (w 0x16cc45785b10972 0x1fb42ec8b89039a 0xcb42b6847f08ee 0xbbc2a784d10d6a) (w 0x2a43d586af1716 0x22440c988f50f9e 0xbbe47a8ed68153 0x56401680cb19f9))) (q (q (w 0x2045b389050882 0x18b42928839082e 0x16c42d584b50aee 0x16f426881f91102) (w 0x153c30488f50f9e 0x1abc05485d51716 0x22bc17787ab1122 0x6ca054c0a90c3e)) (q (w 0x1f3c05482ef8386 0x51459e432d91ea 0xcb441c82190f57 0x1a8400a40a98152) (w 0x52196c56d0ad6 0x1eba407c56d0ad6 0x1f3c59789bb0d42 0x218c0a1856d0ad6)))) (q (q (q (w 0x368c1c3837b0fda 0x894152854f0256 0x2b4441c81f9109e 0xa43e748f5806e) (w 0x26ee2838a9f1253 0x32ac29481bf0f9d 0x4ac02289bb11ea 0x24a411441bf9072)) (q (w 0x20e428381bf16f2 0x23d66d988ae837f 0x3bec3e785291799 0x8a418d86b30052) (w 0x2a441c84d10a0e 0x150465242299122 0x14a465585210a3e 0xe1c6d1492989a2))) (q (q (w 0x2cbc2b687ed148f 0x148428f85410942 0x13440fc8cab0a9e 0x2cf66428b2e966b) (w 0x15240cf8da50fd9 0x12740604bd78aee 0x1ebc5eb8b3d0952 0x30259ec5770aea)) (q (w 0x12bc25c87af187a 0x2cf4292841706ae 0x318a27ac4d109ea 0x29c41b98b6303aa) (w 0x22d455e8da316be 0x2cd427a8b8b0a9e 0xab415489290f9e 0x8941408295054a))))))) (q (q (q (q (w 0x11402089bb109e 0x7e4114800f006e 0x24845688839114e 0x22440c980a9037e) (w 0x22bc73e8db2837f 0x8a62178dee844b 0x348447a859d0a4a 0x2b84209845108aa)) (q (w 0xfd445384d103f2 0x64c05481bf008a 0x89445344f59122 0x23d669a8776844b) (w 0xe1c18387ed021e 0x2486071832b064e 0x213c088832f11e9 0x6fc0fc80411242))) (q (q (w 0x276c2d8432f9122 0x1f3a47ac1b703be 0x1a0c0e1826302f2 0x15dc24e84a70b56) (w 0x237c1608dd69243 0x10ac45785b50be2 0x24a624288b5082e 0x23d449489210a25)) (q (w 0x15b42b582ff165e 0xdec1b987ed10c6 0x191c3258da3070e 0x153c3598afd109e) (w 0x7e419784fd0a02 0x6fc27a8ae109a2 0x22440c980a9114e 0x8a61148dea865f)))) (q (q (w 0x2cba289ca2910c5 0x15ac30382930ce2 0x1a8c18a8b8b0ada 0x32041a38a570fda) (w 0x104108884f1bd2 0x4ac28c87ab042a 0x8fc29487cf1042 0x1e8410882288c0f)) (q (w 0x16c2114c8210c0e 0x1cbc2a78c8f086a 0xc9c0718f2b1716 0xc1c34c830f109e) (w 0x16d46f384011102 0xc0f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,548888),(4,262474119626695511910847709250),(5,991299),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,1026920226614485017),(24,999917878961684551),(25,792726454290980997),(26,1121517267924459668),(33,73753035317191154599231637),(40,6308880416),(52,140203236565127),(61,1148512474322190486),(65,8523710524),(77,207993875794555024665588318212),(84,9371977431967694045268),(86,9371594577067006001160),(91,1148555359436914878),(92,8781713156154913759408),(93,57181383041069),(95,68916446482411162749247630),(97,515045322516465976012119834758),(104,14647097636781151133702),(108,972895727750684807),(116,15089819494548301324294),(118,50583239565331),(120,9371513509523793289245),(126,9371648620261259255829),(155,1787980734951604228),(156,184665178854596613),(180,1012666085185398941849200246788),(190,66196437058138960729112723),(192,959372835650085017),(193,122608030015634),(200,62870636581021727692275848),(201,1144005023518097492),(216,423372451980943379),(217,83015879622681),(218,423365306162085910),(223,9371914355734387605588),(226,2150158271677700482956648545353745),(229,136127403826740140794585016614442246545416),(231,69825297244231),(233,35735805788177),(236,35738154770449),(243,38387158331941711203450884),(244,1121518367436087446),(245,5704802357),(246,815235655193903188),(247,990910129817165977),(260,10773132750418941878276),(261,10773348923201055662084),(262,10773348927599370608644),(273,810742502202318980),(274,76775276074692851381338148),(275,1026915284316102788),(276,42207674640120487172418918644756815998),(277,1026919682631049348),(281,1324083581899038726),(282,1324114368627269638),(285,127006881996969),(288,8560329705974398263431),(292,1035923583082487942),(294,12886237208),(295,108312969494662),(303,6107603004),(304,8523358261),(313,8117535783463230546077),(315,3837377682025805750308),(316,544992186539229222),(317,117110941851805),(318,876630),(319,1436706559140151340),(321,1098995419952996404),(323,2150165698411241641351949769031684),(326,3837377681477190844452),(327,1098995418006036541),(328,46733606690845),(329,102266259734690),(349,544992186538844167),(354,860289795288826018),(358,131404995559591),(364,468396903785209861),(365,454910296977645593),(373,9150454357554480742416),(374,106115355779234),(375,10133774361),(379,869291495843684413),(386,69827176489039),(390,1801471740275482642),(404,35738288988177),(406,4482939943200919493154118489407621),(407,9371918885172538228820),(408,69824827367449),(409,1098994319703179412),(410,103366241058964),(415,1121531012893434006),(416,77078245444430635421286422),(426,544996034964398118),(427,468418346409599001),(428,454910295635566617),(431,864795043847962779),(435,1099002567986733211),(436,7674552683927042113669),(446,292758717542432797),(449,238715522013962260),(453,4464607518428148318249),(454,10470162465),(461,454910295165706265),(462,105565801316508),(464,67076987822125),(465,1099005867796832419),(484,614061785242566088755213836320),(487,30830043577577798159613956),(490,139652338778144),(492,88859885123832280323784710),(494,1182081070102621328855738443689696616910258208),(495,972895727750684808),(497,80273342496835),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(513,6778691661),(514,17614380564832752441413005195878645764),(515,11953940565911115702276),(520,116561924366468),(521,125358017388676),(522,125358554259588),(531,262474421489161483201370275844),(532,12027736550504854511622),(536,864795044384964763),(537,126457663250566),(541,17282012711230677040534719933947363332),(551,15053020595190753755202),(553,923326993851793540),(555,3837314625581896466439),(556,932334193106534532),(558,1044962122512654543),(559,986377388634980484),(560,54408155911284314405404804),(561,1031444175731146949),(582,9003002018100078084165),(585,38387453479846891496267846),(587,77076068471913219095765140),(588,6778740821),(591,7637744768020833730696),(593,76773320346022267956002841),(603,5167644689),(607,468430992672546863),(615,1751951388109856789),(619,1148538315932745878),(622,981902380739747986),(625,17046528094),(632,869290397138174102),(633,21442624430087),(634,9371914371677306208340),(638,990910679573102740),(642,50583374045204),(644,73753072152125359902728340),(646,67625804152854),(648,382843355278901268),(649,9371810749845697085476),(669,12818325564),(670,14757823148216879308818),(674,121510263619739),(680,7248248891),(682,50033617797149),(684,1035946126090641542),(685,257522661627167861781488148489),(689,5167644701),(695,1035941177349095574),(696,14832795804),(698,6308438033),(710,6107619353),(731,8117540287063797440645),(733,1148538315999994054),(735,4021845122763840700453),(737,4021845122213212553269),(741,140203236540585),(745,14647012049694654349316),(747,2150158270771006118227532507660292),(750,1062977070777794724),(753,1071984270166614182),(755,4501505510174121058354),(762,69521425950599287017750662),(763,7969862725840342794376),(764,1071984270167023791),(765,117661570228358),(771,1557176371078406729545530051620161343282022338889452355609),(791,136904567357609),(793,468430992672677956),(794,4362584117),(797,66527634972742),(798,3837386685927398170694),(799,76775792425931166672994332),(800,5839167513),(801,50583239294981),(802,119311441748134),(807,1639370194458083372),(811,130307430383788),(815,1648378493358686254),(816,1648386740299874350),(821,631416522428763731119649030182),(822,9408915964910768808070),(825,1144045712428351662),(848,62569032400989367489888392),(860,5704515601),(866,572007736318550042),(870,8120721449),(871,139654822838458),(872,1121527164670107874),(878,67077457584181),(881,314470321470429051519360253996),(885,69826371108911),(887,16846110911),(888,12885778485),(895,1751936540138848260),(896,62870636653085369849487502),(897,118779396986059571631013892),(898,1787965337157812228),(899,75264192591709437846044764),(900,1751958533056086060),(901,1823994134176776196),(902,1842008532686258180),(903,7748447747163028619411),(904,454896551270432809),(905,906210194384796718875747663942),(906,4362559520),(907,3318031),(908,3350799),(910,3252501),(911,127005338443912),(912,3318037),(913,10219973647879052558402),(915,3219749),(916,3252517),(918,3350821),(920,3252519),(922,3350823),(923,1769972931565568044),(924,17047224441),(925,1783483730447679532),(926,14352044320389790793794),(927,1819512527466643500),(928,1842030525603495980),(931,13429779179796848803884),(932,6174728217),(933,3350833),(934,14499618272979467206722),(935,14794766178158820032578),(936,6174548027),(937,8117526774614708363417),(938,2150158270771006118241827769647143),(940,3252549),(941,3318085),(943,6979977283),(944,3252551),(945,14942340130748496445506),(946,17614096554156082120614521895129235460),(947,14610298737421724516418),(948,14757800630218742456338),(949,15053034108739421585474),(950,80273342496875),(951,756685010740740136),(952,1026900988382969956),(953,954843394345042004),(954,864771401797632064),(955,1143994578694602878),(962,963850593599782998),(965,1035908187637710950),(966,684627416702812184),(967,810728206269186100),(969,85771571413020),(970,544994935452770340),(971,657604719426961424),(975,16644571263),(976,1040437628338716822),(981,1144032512986611838),(985,1026939476591943827),(990,7859128224801036189853),(991,490949539357368390),(997,69825901322327),(1000,8560329705974532554918),(1001,14966907031),(1006,1031423831812808851),(1012,110016751081432581168267329),(1015,57181383336013),(1017,57181383303245),(1019,5704917069),(1021,10805567580),(1022,864775251229179968),(1024,73752924623199419241889884),(1025,1035953269896061033),(1027,463926291520200745),(1029,32947139744644019507281964),(1031,995412629462950021),(1033,126455112474729),(1034,4464575992129231691817),(1036,7969952814325228617760),(1037,468429890140667909),(1039,55531511930965),(1044,69218973125751846554730556),(1050,50582904119321),(1055,3837377668281373466665),(1061,134154512785531),(1065,262470492148156797235449151532),(1071,68916889154720540321357977),(1075,631419243840446821342454792354),(1077,1117012568181407864),(1079,544758907138869153593524551812),(1081,1116976830361927800),(1082,549710364953614057675222622216),(1083,7969952812676565639318),(1084,1044962122311188649),(1085,9408969986663605567636),(1087,1116972980930379896),(1089,1031423831812767891),(1094,7248289851),(1100,1044962122311188615),(1104,262470492037476332790977060868),(1105,137998776655966),(1109,7969952790685863182469),(1113,106114818867350),(1115,468400752277233669),(1117,56631157776466),(1118,382835107532316694),(1119,972895731106496665),(1120,12752167062),(1121,846776247090651269),(1122,8523595838),(1123,51682885672982),(1124,59379802611780),(1125,69825297276990),(1126,137455329755299),(1127,9002880402216092672153),(1128,463909249089871880),(1129,6308864032),(1130,66498963579883003948712076),(1131,51682885394454),(1132,8523579452),(1133,270245118056046617),(1134,5839044633),(1135,495453140528439366),(1136,8117540287063797440665),(1137,13540387581146570522690),(1138,12148064406),(1139,2150158273189152981948456065581074),(1140,11946606655),(1141,7181320242),(1142,69823350931481),(1143,689132662241525788),(1144,2109623158496576760461501847879684),(1145,1044941227764793480),(1147,262470492037476332793191841836),(1148,1148549309102653602),(1149,97867877499015),(1150,1098995419684708499),(1151,604183656060523895077528502404),(1152,6641553032397376192564),(1153,9187523502031695454358),(1154,3837386660635610390535),(1155,140200686010518),(1156,104464947290247),(1157,12751913107),(1158,125358352932996),(1159,105007722922016),(1160,136903425990740),(1161,134153036538004),(1162,125906229428372),(1163,105015844151461),(1164,1071984270166769833),(1165,104465350074518),(1166,140200551743650),(1167,1044941227764777096),(1169,8523571262),(1170,1031441424804364421),(1171,122105418783588138090831904),(1173,75566055071188231870718099),(1174,3837386691973906481161),(1175,7969862734086948462728),(1176,270233571774595084),(1177,1335446),(1178,1143998428126150782),(1179,8187715613),(1180,8187772957),(1181,136903559659584),(1182,1071984268623085677),(1183,136903425769556),(1184,136904768684245),(1185,136903425425472),(1186,999917878962200726),(1187,7969714102104837128325),(1188,7822068051783042080809),(1189,9003029041896664555698),(1190,3837377660034230853670),(1191,38386103597323469354081110995491799172),(1192,6308986945),(1193,274854729019115366590001463342),(1194,69823350923296),(1195,69824827506758),(1196,69823350833177),(1197,8523595835),(1198,14905446626656480772140),(1199,2150190453584585897409895756611588),(1200,9002970490152766119957),(1201,14966317121),(1202,8523538497),(1203,6174416941),(1204,10939588632),(1205,136901345706132),(1206,55531511914578),(1207,69824827531334),(1208,4021858607171692167176),(1209,6308929565),(1210,1148515773058400406),(1211,8523579421),(1212,8523522077),(1213,712789),(1214,125906229469332),(1215,69825297096763),(1216,140203236565190),(1217,414377899324776473),(1218,69825162911797),(1219,630816),(1220,6308495377),(1221,1026926273861558336),(1222,9003056068993060806852),(1223,1148555905367113890),(1224,35737685065760),(1225,1040437078246555688),(1226,5838675976),(1227,5838807065),(1228,6174507059),(1229,50581561843732),(1230,238708374114582547),(1231,83015275585544),(1232,454892702174330888),(1233,454892702174330905),(1234,495453140528382039),(1235,1098981675319574661),(1236,414377898519330836),(1237,9187541525778134745284),(1238,55531511914516),(1239,756695457309204614),(1240,2751668244),(1241,454902049835130905),(1242,8523579424),(1243,468429892288561160),(1244,1098977826827509908),(1246,8523259933),(1247,9003029041897000100018),(1248,125358554259621),(1249,1026919676791791668),(1250,7084401004151520624668),(1251,14905446628855839596585),(1252,140200551743552),(1253,67076383940677),(1254,56630687506451),(1255,1099004215777730733),(1256,69823350931488),(1257,139654687866944),(1258,134153036538020),(1259,5704810516),(1260,3959857188),(1262,8560104494653659848837),(1263,136902083592256),(1264,6174695484),(1265,207994783005536658841307095046),(1266,136901278285876),(1267,59379802611732),(1268,127558852821167),(1269,50583239688252),(1270,3837386685926525444121),(1271,869298644079460514),(1272,851279847053607069),(1273,9187509969790390550692),(1274,66497856775238581711151237),(1275,92368640614409),(1276,105563585519641),(1277,91267988701235),(1278,46734747738180),(1279,554003234286264358),(1280,81915763957782),(1281,1783483730917580844),(1282,51683220758553),(1283,83019436843078),(1284,4464575992130506661895),(1285,1126034062429560979),(1286,69825163092000),(1287,8560320698775009263749),(1288,238708374114467845),(1289,7674624745369370738828),(1290,22542136057878),(1291,136904768676053),(1292,896320791397974151),(1293,1040446),(1294,1040449),(1295,6174728257),(1296,604181237950603217833564741682),(1297,136904768659609),(1298,1121530463204860057),(1299,32039855025575894637199399),(1300,35737685082148),(1301,864776894657568821),(1302,6308986909),(1303,50582702825532),(1304,136904768684213),(1305,8523579457),(1306,8523522113),(1307,1121530462063993001),(1308,73751559406503730701631636),(1309,869299194304995488),(1310,544758907138607916221928480809),(1311,9002984003701568995476),(1312,35737349365785),(1313,69827176357953),(1314,9150287691928849522753),(1315,50581091942429),(1316,14362632344),(1317,7674638247921580048417),(1318,4058752127208035762198),(1319,139650863194285),(1320,1121523316177813639),(1321,117657945956485),(1322,66497856833787026402869393),(1323,16443228326),(1324,5839003677),(1325,292763116058705949),(1326,118761685827731),(1327,1117010915222388856),(1328,869298643609600157),(1329,13356122247),(1330,74962403673991224975474808),(1331,314470321470415540720478142508),(1332,468430992404308006),(1333,968389378672681031),(1334,69521204589670400624230553),(1335,8486452625797618516102),(1336,3837377660034163744793),(1337,968391028141875336),(1338,73752444805181622010978437),(1339,14429741209),(1340,1040435978668335191),(1341,12818833502),(1342,801697365299544151),(1343,972865490711134341),(1344,136904768790744),(1345,136904701681880),(1346,9150287688079283757138),(1347,127006345150639),(1348,56631157776406),(1349,140200686010534),(1350,604181237950323944081884602404),(1351,103366240837765),(1352,8523538494),(1353,56630687973398),(1354,1121521665768611924),(1355,7969952809929397239961),(1356,6912925721),(1357,124807187701924),(1358,124806717800596),(1359,968391031027835033),(1360,127008962560166),(1361,57179168382993),(1362,2251609936497483573855380341899308),(1363,127005539614855),(1364,1144019871287713966),(1365,1031423832416747653),(1366,16040476847),(1367,12148138134),(1368,75263676010808986532610201),(1369,75264635322576059558822052),(1370,69825968529495),(1371,9003029036947452944562),(1372,869299194304921745),(1373,1148517422325842070),(1375,56631627538470),(1376,9372044973318794821780),(1377,140200686035094),(1378,89618654216292),(1379,8523726935),(1380,495453140528414807),(1381,486445941273698389),(1382,73752444949314401467441285),(1383,8523726910),(1384,125355601207437),(1385,136901815607460),(1386,69825901289497),(1387,770077),(1388,238713322386694149),(1389,1144039658134085701),(1390,6778708053),(1391,1098977826223325317),(1392,1144039658134380649),(1393,1026937271394050132),(1394,98967322140813),(1395,1026919679208005684),(1396,140203236073608),(1397,1148544909915242646),(1398,756688860172288040),(1399,810732055700734004),(1400,126457864577158),(1401,454914143926263849),(1402,22541934731284),(1403,4949452701289053749914950640992326),(1404,1639370194458026028),(1405,13429680096205456506924),(1406,486445941139406884),(1407,32039670540121858879045636),(1408,454914145603788825),(1409,56826191711672146827321412),(1410,60480052568151),(1411,5839167508),(1412,752191854459879465),(1413,64079746868077093224218708),(1414,110621398517228527652814911),(1415,6174760992),(1416,136904701550745),(1417,6107603012),(1418,119688342092276252499247133),(1419,6308929568),(1420,33551602663459632861003820),(1421,6107602976),(1422,46731391868947),(1423,14831829024),(1424,77078171589914098054824056),(1425,815218059786289237),(1426,207993875794555023565875363844),(1427,707149264137011284),(1428,54432000286740),(1429,62870636594536924620849285),(1430,12684329043),(1432,53199119357155448965939336),(1433,9003042556542897725604),(1435,14647097636780345917465),(1436,51682885181459),(1437,122601385640006),(1439,5704908832),(1440,876604),(1441,269902967459890680502558244892),(1442,140203236565158),(1443,544758907139085345617897300116),(1444,564567156693471044646867304605),(1445,876636),(1446,6174507067),(1447,6174498845),(1448,69827176046639),(1449,1121523865933766809),(1450,69825296998447),(1451,14832099388),(1452,6308986905),(1453,81915763957768),(1454,1098981675319459988),(1455,468400752277356569),(1456,20251647521559262446026768),(1457,32038895664264827462058000),(1458,35737148137504),(1459,22542136057876),(1460,81916367994905),(1461,1044961020786016365),(1462,1026879545892315177),(1463,136904567349401),(1464,468422194566078471),(1465,136904567349461),(1466,73752518749803148616106132),(1467,468430992672219143),(1468,9371914347487110922366),(1469,468430992873758767),(1470,604180029024783576819063898120),(1471,486445391383175204),(1472,468430992672809039),(1473,486445941273698372),(1474,125906229338245),(1475,2150158270771006118244577152737324),(1476,1099008066954502340),(1477,9003002018100078477460),(1478,69827176292384),(1479,8412526037911579992116),(1480,1148548762098712766),(1481,106114818891945),(1482,1148555358832828606),(1483,67103316034402006403153928),(1484,14610298740170503585858),(1485,972875386315767943),(1486,139652204585044),(1487,1148548761762906235),(1488,999917878962176153),(1489,122106193731489567527477280),(1490,1144020420103487504),(1491,47833118220313),(1492,7859209291242790887558),(1493,968382232652865668),(1494,106113342095388),(1495,104465550336023),(1496,67075914219597),(1497,8523087901),(1498,269902968788186869195566759980),(1499,269902968788186869195566759997),(1500,74961592143371466978656376),(1501,999917329072046230),(1502,752158315127275528),(1503,1130537659036631188),(1504,21103644601263457654040081686669410348),(1505,136352394887288),(1506,113261375807631),(1507,468429891281559557),(1508,62870636594536924620898437),(1509,105016044560416),(1510,73752887684684622807072900),(1511,15717068780756244143063044),(1512,1040413),(1513,7674638256168252850309),(1514,126457663250575),(1516,56631157776435),(1517,17593863946245),(1518,14942434715137905098818),(1519,57179772289032),(1520,55531914207237),(1521,74962108719755675758362793),(1522,427876601364160520),(1523,9408965499558397796542),(1524,69824692879389),(1525,6308495389),(1526,134153036390452),(1527,116557896908881),(1529,999917328869679127),(1530,6678189784575616131140),(1531,959366236432547868),(1532,314473646016356425058098823212),(1533,7010438345135252815959),(1534,15436906723),(1535,237585),(1536,8523726942),(1537,66498484090639526938181777),(1538,999917878961578119),(1539,69826371084375),(1540,1564799),(1541,57179168251921),(1542,43985767292960),(1543,57179906801696),(1544,136905574113496),(1545,6308765725),(1546,35737148137497),(1548,3837386693622905561120),(1549,57181383442509),(1550,972895727280791687),(1551,50583239622676),(1552,69521204589670402033369222),(1553,69826371051545),(1554,647200),(1555,8486475169637499846790),(1556,468430992672677920),(1557,468430992672694351),(1558,6174670927),(1559,50780529785106249844572200),(1560,17047404639),(1561,47834057981974),(1562,1121514519011033236),(1563,972865490711117959),(1564,73752887527039391577047172),(1565,62870636653085369849487496),(1567,6174728272),(1568,959370086871089305),(1569,69827109380183),(1570,9003056068993060610221),(1571,6493974569610265034833),(1572,5839126593),(1573,1099008066954502308),(1574,5903665252851260727429),(1575,1121526065091354820),(1576,972895731307823254),(1577,91816133959767),(1578,855781792648306775),(1579,12752167047),(1580,1035932380047982760),(1581,616563962926367961414462758977),(1582,2150168177918503742550628370685956),(1583,468429893161099300),(1584,139649251794984),(1585,6174277649),(1586,544991085618315332),(1587,1098995419214798876),(1588,1031423832416821381),(1589,972895731307823239),(1590,6107619360),(1591,50581897322528),(1592,696387),(1593,47833118089224),(1594,9224493560170953719986),(1595,5704925204),(1596,9003002018649834406021),(1597,9187469459386929922181),(1598,1148545463832068262),(1599,9002898420463094104198),(1601,977398225181523992),(1603,604186074354943536044875022504),(1604,1031427680908943508),(1605,8523538499),(1606,5839020054),(1607,88859885128367218314510342),(1608,544974042382540808),(1610,1121513417351659677),(1611,752158319288533062),(1612,1121515609998917656),(1613,9408965508355497230498),(1614,468429891080462377),(1615,119859586490514),(1616,972895731106570390),(1617,9150292209824074612856),(1619,7121258459652959781012),(1620,9002984002601856114836),(1621,990910679572848773),(1622,981897982156111924),(1623,1076417492459208774),(1624,8080475631340185878675),(1625,35735805804552),(1626,999919528296767623),(1627,4362584112),(1628,1121518367436087431),(1629,8560050449808729710601),(1630,604184865318429938479590047876),(1631,972895731106242695),(1632,140204444541154),(1633,17593863946257),(1634,5704810556),(1635,1040457422433755271),(1636,35738289143833),(1637,968373436022988947),(1638,9003002018649833898131),(1639,6979870728),(1640,8523374642),(1641,981897982155882520),(1642,9187469458837173674137),(1643,62871706577752443885592712),(1644,7563957791726800871560),(1645,959366236768223379),(1646,14965932064),(1647,1062977070777794597),(1648,35738289143837),(1649,29140413947945),(1650,9187514498681872752846),(1651,127558852722851),(1652,4362584124),(1653,97867676172351),(1654,140200685912214),(1655,8449478080004806123673),(1656,1121523312151003272),(1657,1099004218327802025),(1658,792726454291046533),(1659,67076383744045),(1660,127005539770518),(1661,959366238378950809),(1663,139652943691981),(1664,770065),(1665,1121514519010779269),(1666,69824827506713),(1667,1148545463832297670),(1668,74961296977421648721526932),(1669,50581092057133),(1670,9371815272693489451036),(1671,1338760365869130634451910846971913),(1672,139652943814862),(1673,69823350874141),(1674,262463237744553761983627837444),(1675,6308929601),(1676,5839167553),(1677,6308888601),(1678,56630687997974),(1679,14026522656),(1681,35738154827801),(1682,105007723020320),(1683,17282053276049279143041953820531924996),(1684,1071984270166507670),(1685,8187977788),(1687,7969754636150751002757),(1688,972895727750684820),(1689,130857387729065),(1690,118209446748295),(1691,4362584093),(1692,869287647754985608),(1693,468418346275381273),(1694,8523210791),(1696,1071984268623061157),(1697,2028404386586195586886435954900998),(1698,32038674249289998237229062),(1699,262470492037476332790507159556),(1700,122060287959187),(1701,59379735519302),(1702,1044931881915957381),(1703,118211661512857),(1704,122060220833945),(1706,8707908163811694452869),(1708,69824827506767),(1709,14647012045846229434372),(1710,11990775497364351410180),(1711,14610298740171107565634),(1712,906210496653136089734894305340),(1713,7248248883),(1714,5704687645),(1715,14905446627756327968812),(1716,32039855016569794759639046),(1717,454900949316952105),(1718,1035947774888738918),(1719,7248240693),(1720,105007723020313),(1721,14831714336),(1722,139652339064894),(1723,57180980633668),(1724,131406002446473),(1725,99513923313749),(1726,981897982156013608),(1727,3837377660034230853640),(1728,7600954872562059493510),(1729,118209446723737),(1730,972865490711109768),(1731,88859885128367218314510359),(1732,382835107062530056),(1733,8523579472),(1734,8707894651363544965284),(1735,59379802447925),(1736,67623992074276),(1737,972894631259168916),(1738,8523710556),(1739,1044962118284075095),(1740,35738289086489),(1741,549493036447842323),(1742,14905446628856040955950),(1743,756690503667785768),(1744,5903665252851260653701),(1745,50581561843748),(1746,6308470809),(1747,14905541226988472623148),(1748,15053020596840021196866),(1749,4381493223491685054086858595696774),(1750,8117540287059636330629),(1751,7248502869),(1752,134152566628500),(1753,468430992873914404),(1754,62870046285209169761992837),(1755,127006345175209),(1756,15944596504596),(1757,35738289045529),(1758,83020040822866),(1759,9408965508355497255055),(1760,35738289135648),(1761,2150190453584401461496005454520324),(1762,46733606690841),(1763,56631157776469),(1764,1040449173009481878),(1765,8523726913),(1766,1062977070777933987),(1767,2150158270771006118245676865765422),(1768,1126034062429536437),(1769,2150158270771006118245676999983148),(1770,1652879341253935148),(1772,126457663250599),(1773,125906699329705),(1774,118478567708927282362253318),(1775,6678405983748827086872),(1776,423388948615282714),(1777,69822107671802179669229620),(1778,262471096758649569834780794900),(1779,299612925378856203508879925255),(1780,106115691282594),(1781,127006881947798),(1782,127005741097110),(1784,127006345150633),(1785,15235268774),(1786,10847153946333620658216),(1787,468425493705162760),(1788,490925348289396781),(1789,572024227247915055),(1791,57180846399558),(1792,17614137148688570892724093505833017390),(1793,9187519004480455909527),(1794,9150287705672744869909),(1795,8560329705971915210887),(1796,118207835963539),(1797,97866602242142),(1798,631424382439402579008385351800),(1799,64986994743195018181247069),(1800,1144048457918627988),(1801,2251617368972795316747496375877660),(1802,869298644079419554),(1803,69824827531296),(1804,572004987136647193),(1805,5839167520),(1806,97867675983959),(1807,9187518997880366186646),(1808,13221142588),(1809,428359293447726618612752400430),(1810,106114952658996),(1811,70126220951326327857004706),(1812,6174547985),(1813,7121298999746992775313),(1814,5152266893806031186597338716217470),(1815,6678505071188846551193),(1816,9002826355171669549204),(1817,1010191112391524742975302721602),(1818,144297005627753966553838862871627854839831),(1819,810727101253754889),(1820,1144050652847726657),(1821,896314193254432900),(1822,1076487865633128581),(1823,9150566957442246238328),(1824,262463238002884740209226858500),(1825,127555161366691),(1826,837766848812695697),(1827,57179302404104),(1828,97867676164243),(1829,46731190542358),(1830,127556302217379),(1831,1035933475532513344),(1832,9039904516195933970589),(1833,29139474219027),(1834,1144050652847546428),(1835,2576168108166656024956687278940204),(1836,127558852591779),(1837,8560329705972452130978),(1838,391835709717291015),(1839,35736879570964),(1840,2150158270771006118239079124811820),(1841,5792966772361092276360),(1842,1148545463832322223),(1843,117660629770304),(1844,468400752277372935),(1845,752158319288500311),(1846,17593863929873),(1847,138001461330070),(1848,238718270792957957),(1849,85772108046369),(1850,65287897906426778783719557),(1851,125355600846953),(1853,1144006672785547369),(1854,9371981942711529709673),(1855,126459139006569),(1856,70126220694607953212260484),(1857,1144040757646008425),(1858,1035926878462746676),(1859,8412372896833290051689),(1860,127558852305022),(1861,125355265302633),(1862,35735805788168),(1863,1324114368627269641),(1865,122105418783588687511167017),(1866,702645111062495319),(1867,727940178934488086356751859717),(1868,66498779238544706290983045),(1869,67405252188283597323616392),(1870,8560329707623531487365),(1871,31435797993665150559920133),(1872,104466155356310),(1873,127004935446615),(1874,32989308690452),(1875,64381941429492603098791988),(1876,292763115857379348),(1877,391850002898657289),(1878,6308945987),(1879,3837283092687386517525),(1880,14315123807345938309124),(1881,468418896635412488),(1882,7084360442062221770777),(1884,51683154124822),(1885,117268903681737398266511364),(1886,25388475337673277540712452),(1887,73751153519571914463911997),(1888,1116971880478351369),(1889,32038895664264827327799312),(1891,292763114783580168),(1892,8486367034859676237849),(1893,6641530511650326749316),(1894,15944596488200),(1895,117110136397977),(1896,2150158270771006118245676664365097),(1897,15944596504584),(1898,571992889958408224),(1900,468430992874004512),(1901,14831829021),(1902,139648446742561),(1903,105563585773601),(1904,12751101975),(1905,1335319),(1906,25388807397082652290990086),(1907,4665266200863350616088533407465538),(1908,97926828761958442332684358),(1909,17614380562365638145103251665299488834),(1910,15089733919008555704326),(1911,423386195876298761),(1912,56631157776409),(1913,1026926276277772352),(1914,1026906485068472348),(1915,1035911485299957784),(1916,62871780468320326447669384),(1917,9371617095063800545304),(1918,64381978300462753186365464),(1919,468412845562855429),(1920,554003234286264407),(1921,47830702170120),(1922,25388475337674377253666820),(1923,7822144653114787659792),(1924,9408843898519966613556),(1925,130857387475107),(1926,8449581680390569492628),(1928,8043739796121383903364),(1929,382835108136296470),(1930,427877702889340951),(1932,51133398310982),(1933,1031430429688012962),(1934,7859258839086304116829),(1935,1703893262381356327245135279620102),(1936,140200686035079),(1937,7896021699202881994838),(1938,963854443031330902),(1939,7895895594564756512854),(1940,7895967656007152246870),(1942,139648781967389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9c2bb85530b51 0x10d420d87050a4a 0x1ddc2f880c9082e 0x181c1a58d35045a) (w 0x134444088b51bce 0x10041fc85b50496 0x2b8445381f90386 0xc5448d82928ce3)) (q (w 0x19c410888b31bd2 0x10dc64b46719042 0x70c3038159068e 0x4ac3d582111bd2) (w 0x22bc11285b50ce2 0x92c0fc88210452 0x2b8445385290f9e 0x323c39a876a8453))) (q (q (w 0x10dc2d885af0c0f 0x16ba338cc29087a 0x17c43b384350afa 0x5640658d270e0a) (w 0xfe4200867102b6 0x30643ca8c291bce 0x22d445782250b6a 0x8960eb88a71102)) (q (w 0x10dc21a8cdd10e9 0x1ebc2518be2886b 0x1ad422184af0972 0x213c1bd832a8947) (w 0x894095814f1bda 0x1f3c43181f90496 0x13d41148ae10a52 0xcbc0c980a9037e)))) (q (q (q (w 0x359c1e946719122 0x3664325870b0612 0x213c073851306f6 0x55407185030d66) (w 0x10f42d8854f0ce2 0x22d432384a300e2 0x7e412582251102 0x218c0eb84350802)) (q (w 0x14a43e788a70452 0x6fc27a8ae1065e 0x224426881930152 0x8543d58dec886b) (w 0x171c21a85c88947 0x128c42785130d1a 0x7e41148863044a 0xcbc29487cf0496))) (q (q (w 0x6fc27a8ae1114e 0x2a644881930152 0x6fe151829d07a5 0x28ea112ce2d02e5) (w 0x3bbc0ac42299bd2 0xcbe09985830386 0xaac1144435913a 0x2a421a42298342)) (q (w 0x128e16e8b5e886b 0x1ce227ac61d16bd 0x682289c1930786 0x31a218c1990862) (w 0x12bc3d781b70122 0xaac2d38d010b56 0x39aa152c22b054a 0x1e841a688af1d06))))) (q (q (q (q (w 0x24d415282131bd2 0x1eba152c5831042 0x16ac5d284af1496 0xdc01e85a71a02) (w 0x22ba01ec583054a 0x4ac0b28a890e3e 0x8a453083d71236 0x15943f6811703ba)) (q (w 0x604410803d0a9e 0x3cb43f6403d8b06 0x3432112c877044a 0x24d40208d2f1e5a) (w 0x218c44e803d044a 0x1f3c0c988910152 0x2d8a01ec513086a 0x368c2d58373038e))) (q (q (w 0x96412a854f056e 0xa541548e7b0342 0x3c457282230fda 0x20e40fc88b50636) (w 0x233c56b87ec8083 0x2143bb8cdb01be 0x213c3598d010f5e 0x10603588630082)) (q (w 0x5ba06fc0791d79 0x10d43e78c310082 0x64c448803d0a26 0x5ba01ec0a9113a) (w 0x10d43e7803d006e 0x45c07887ec807b 0x2244054889d1df6 0x10621a87cf0326)))) (q (q (q (w 0x89621a89350f9d 0xc9c20f84cb1d79 0x30c446b850f0a16 0x7e407882250046) (w 0x2a444e812b086a 0x2cb428540f18326 0x18fc61889130aca 0x213c359812b113a)) (q (w 0x2244289886301e2 0xf6020803d0152 0x7743f68c3117d5 0x1f3c054803d036e) (w 0xf62898863086a 0x2aca020c467080d 0x99a054c6a90b72 0x45c3f640f185fe))) (q (q (w 0x8962b584fe8327 0x1b5a114c11709fd 0x1d9c24c86c10fd2 0x1dec2ae84b50962) (w 0xf5e50183d0854b 0x2cdc2ae82a50b61 0x16c220fc1d7054b 0x1cfa21ac55d0fee)) (q (w 0x18fe76a851397ba 0x19c6228845b0ae5 0x153c2b288ef09fd 0xb4c059471f89be) (w 0x50409e878e85a7 0x49e00781268e73 0x10a23bdc589109d 0x196460047e980e6)))))) (q (q (q (q (q (w 0x233e21084408fef 0x31aa0d3c1a71189 0x152c36748d7885e 0x16c21b3c3670d4e) (w 0x6ac600454b838e 0xedc75048f5959e 0x38618c80e09237 0x35428f85470d4d)) (q (w 0x36c35340d581a6 0x13fc2808543129e 0x16e435784d101aa 0x36e3288b8881ab) (w 0x3a746f1431988c6 0x1e3c0a285b90482 0x208c30482411d3a 0x2b9c74285b90c3a))) (q (q (w 0x35600880d48483 0x2a822a1cb5511ed 0x147a2a3c42f048e 0x32d421949219e12) (w 0x1fd45d545bb8b76 0x90422084170a46 0x1e6a494c08107ea 0x12ac169493597fe)) (q (w 0x1dc038870485a7 0x253e35784128957 0x26ee2a784af1b15 0x276e4c080690bf5) (w 0x16c241ac8351075 0x20ec257854f0392 0x26ee4dd884f0df2 0x28ee07183f709dd)))) (q (q (q (w 0x1624525c6f9109d 0x2ace0eb8b3e9543 0x147255ec5890b59 0x13fa572c52709a2) (w 0x26d2596c4fd129e 0x2c242ed4b2f83ae 0x2cd62c48d1a9613 0xd0e35283430a49)) (q (w 0x1a2c28e84170bd9 0x50c4834b3d8982 0x2f5e2288cfe9713 0x27f25f8c0a30905) (w 0x187c22e49fd87ee 0x2c3658686e888bb 0x12c43728491087d 0x13c21444918b0a))) (q (q (w 0x1b942cf843f088a 0x1d343b087810cbe 0x169a60bc4910ece 0x32062c28c3d8962) (w 0xd4c36b8e131801 0x321635f88c511b2 0x3402595c08d1655 0x2bfc2744c8f8b12)) (q (w 0x1be433940f781ee 0x3c7c60546738d06 0x324e03e8049107a 0x17e031805f0a49) (w 0x208a64bc42f0a41 0x3a14573861d198e 0x32d63828b14994b 0x248c2a14cc78b12))))) (q (q (q (q (w 0xf44664829912b6 0x150e2c481c3075e 0x1afc60085e70851 0xc34386802d0882) (w 0x56407480cb0ed2 0x1d843a7844f02b6 0x8f4230430d8ece 0xc3403580811046)) (q (w 0x23141d988f7052a 0x1240078849107a 0x16240e1855312b6 0x12c42a1883b0606) (w 0x16ac652883d1092 0x34043cd81c311a6 0x11862838b350b12 0x179e18b81450695))) (q (q (w 0x295c2af8b8b1081 0x93c0ef8de90fae 0xcc13280c70422 0x179c3c7808d19ea) (w 0x2b32019c54f0fea 0x57c6d6474f8236 0x36b20afc5290e72 0x17463547698236)) (q (w 0x152e25c854a959b 0x57c045854f0f36 0x254441d415f8e72 0x15dc2a0859d120e) (w 0x354418b8a5d0856 0x1ce6294854f0ab2 0xfd429084170881 0x1e3c085873909fa)))) (q (q (q (w 0x904035852909a2 0x32962948acc8e73 0x12e40e38cdd0a3d 0x329439c808b0f36) (w 0x3c4239cc52909a2 0xd461a8ca90a82 0x328402e878f0216 0x1aac0f4874f0a42)) (q (w 0x14a42688739109a 0x78449a415f82be 0x15f447b47399076 0x78418180c6926b) (w 0x1d4448087d6994b 0x1b5c1518737169e 0x1d3436085530db6 0x212441e86610f02))) (q (q (w 0x11940b881b71852 0x5c456b88ee82e3 0x16d446f82790582 0x1b84490824102be) (w 0x105c28f857709be 0x13440a185290a42 0x36ac56b87d682e3 0x211c2178d010f36)) (q (w 0x14840af87f502e2 0x1344294851f0aee 0x3b6c47741718286 0x1abc231850109f6) (w 0x328426f8171108a 0x14a428f85970aee 0x23ba0b8c14309a2 0x137c0ba81770e72))))))) (q (q (q (q (q (q (w 0x57e0a1852902be 0x35440af8963109d 0x2794426415f82e2 0x344427f417182be) (w 0x2362280c4df11de 0x5c437085010702 0x7a441d8ca10e3e 0x57c4268e250d56)) (q (w 0x57e26885290286 0x20ea0b8c1211d4d 0x140635a8e2512c6 0x20ec0af8b2f0f71) (w 0x13fc2a786b51c4a 0x339239cc4d10d56 0x5c47658c790ce2 0x140465c81e90e72))) (q (q (w 0x1406355815f09a2 0x32e40f480d307dd 0x3044280467195ca 0x28143eb45018d56) (w 0x1ee239cc54f0ada 0x153c2bb815f16b2 0x2406180882291bf 0x192c36c829f0b99)) (q (w 0x234c5c6855311ee 0xb0c0e183b10b56 0x211435f88c51802 0x13fc27e86af07ea) (w 0x212441e857711be 0x9040af87b909a2 0x305a14fc501109a 0x154c47b864b1706)))) (q (q (q (w 0xecc1d88b8d0b56 0x211435f88c511a6 0x13fc27e86af07ea 0x13442838849107a) (w 0x1624280884d0482 0x237e0af87b90386 0x1964490c5891801 0xc04316868312c7)) (q (w 0x208c3cd8d950c8e 0x90420789291816 0x1404426815f0f72 0x24a64dd854f07ea) (w 0xd440eb863f0b55 0xc04149883b1046 0x31c16382fb0606 0xe401f87fb017e))) (q (q (w 0x20f460584130f36 0x19241fa87f51092 0x211446c8d950546 0x9042a789bb1252) (w 0x213414f815f0f72 0x321205fc8df0a02 0x16245ac429f839a 0x2fc27e854f058f)) (q (w 0x1b9a05fc15f0f72 0x162439c4351897e 0x57c3dc80bf11be 0x16ac0eb829e817f) (w 0x5c225fc565053f 0x57c3dc80bf08c2 0x49a280c501109a 0x4ac4a24127802e))))) (q (q (q (q (w 0x73405f80e302aa 0x57c3dc85010fae 0x4b403b8cb48c7f 0x56c025863f0aee) (w 0x14043eb81cd02aa 0x57c3dc8849107a 0x9a205fc0bf01c6 0x1ee2280c627047e)) (q (w 0x3be231fc15f166a 0x1f5c11f8dd903be 0x1c1458a85250066 0x4b4035807705fa) (w 0x20ec411812b0096 0xb1c5b3815502b6 0x16240e184610a86 0x12d425c84b10f36))) (q (q (w 0x212441e863f095e 0x21340af87b909a2 0x2caa019c0bf0a4e 0x1e3c2b287d703be) (w 0x208c41d8301028a 0x12bc25885430f36 0xb1c4698575142a 0x16240e18461166a)) (q (w 0x18fe0958849107a 0x1ee239cc1d51985 0x149c426815f0c7e 0x2ac6da463f817e) (w 0x2cd40d7878f095e 0x1f5c035858908c2 0x20f459280cd0192 0x2f6c0ac807109be)))) (q (q (q (w 0x213439c879b0386 0x57c3dc80bf0a4e 0xebc0d840ab8066 0x2ac0ef883b0b12) (w 0x137c41e87d7164a 0x70c0ac807117b6 0x1ee401987390f36 0x39466340ab82be)) (q (w 0x2f6c0ac80710156 0x1ee4424883d0386 0x12fa055c03302be 0x16240af87b91092) (w 0x4c478f8b9681cb 0x2ac0a7814d01ca 0x137c41e80330c7e 0x9040af87b909a2))) (q (q (w 0xce05f8527109a 0xc32055ca6107c1 0x1e3a072c1590262 0x12ac06380c9013a) (w 0x1d9c07281df00d6 0x256c25f85530fae 0x20ec18184af058e 0x234c59a84b10a86)) (q (w 0x15d43cd883d1092 0x1ee428384610386 0x213412080330aee 0xce0af80bf0a4e) (w 0x2fe357840f1715 0x1ea072c0331495 0x2040c8882305e6 0x1fd40e9815b0f36)))))) (q (q (q (q (q (w 0x31ac031805d01c6 0x13ec0b88bab08ea 0x1aac2938c7b006a 0x153c78481d70fea) (w 0x20ec268815f0f72 0x213c2b287d701ca 0x6fc47b407b8066 0x208a0c8cb831832)) (q (w 0x212416a89c717c6 0xeac6e742f39076 0x75c38a8dbb07a6 0x31f428a84fa861b) (w 0x172c313847b0d2a 0x208c25782f3047e 0x12c43b1830d138e 0x20f423285770b5e))) (q (q (w 0x3c2438a88490aa6 0x213c0eb84d10a9e 0x39403d883b0066 0xf72179c15f0f72) (w 0x194424143dd8176 0x211c1ee884508c6 0x1e6c050830d05e6 0x16bc2ba84af0962)) (q (w 0x1ec42682410e2a 0x20f42b285530fae 0x165c2cc85771092 0x39441d81d708ca) (w 0x153c019884f1e12 0xd203dc15f0f72 0x13442938c7b0ce2 0x28403180c085e7)))) (q (q (q (w 0x1e6c1808525097a 0x74c411812b00d6 0x5c45b3815502b6 0x15943eb81d701c6) (w 0x20ec0af87b909a2 0x3020e9c07b01ca 0x17403189b31202 0x51c2924461882e)) (q (w 0x1e6c268846108f7 0x9040af87b91816 0x153c03d82f3109a 0x2fcc22044618fea) (w 0x3242a1c4ab02b2 0x21143b384610f1e 0x102c23e8475181e 0x74c5c583f50812))) (q (q (w 0x212441e81d70aa6 0x57c3dc824109a2 0x1ec179884d08ca 0x39441d87f50a9e) (w 0xa4c164860083a7 0x67c32a867b06c6 0xca4411419f8906 0x284240879b17c6)) (q (w 0xf441b682d5033e 0x198c05b83a51992 0x147c29284f70866 0x1144019884f09a2) (w 0x5c40e986950d26 0x1fd42a7807b05e6 0x20ec0af87b903ae 0xa0464d419f81ca))))) (q (q (q (q (w 0xc0406080b305a6 0x1e6c411806b0142 0x4ac39c8a1502b2 0x1144019884f033e) (w 0x1fd403d81d30d26 0x20ec0af87b903ae 0x38dc43a419f81ca 0x75c0cf84af097a)) (q (w 0x20ec0af87b909a2 0xbcc426824101ca 0x67e3fa854f00f6 0x30228fc5650fad) (w 0x204411830100be 0x12f42308f1f00d6 0x75c649879b0142 0x147c0c2819f0092))) (q (q (w 0x20f40e986af108a 0x90441d84d109be 0x153c03d82f3109a 0x57c3dc80e50fea) (w 0x1c541ee830c80bf 0x10bc42385b51852 0x20ec0eb8849107a 0x9040af87b901ca)) (q (w 0x153c03d82f3109a 0x11ec2a985610fea 0x3020cfc07b09a2 0x326c48e82d3172a) (w 0x1e3c04e80470422 0x1c41808b250192 0x5643cd882300d6 0x55439c8a1517b6)))) (q (q (q (w 0x6143fa883d0256 0x74e3dc883b03ae 0x274023821112e9 0x1c459280c90f1e) (w 0x5643cd882300d6 0x20f40aa8739142a 0x614019884f09be 0x1ee4072883b03ae)) (q (w 0x1d9a023c7f502be 0x118638283dd984a 0x20f4023812d0262 0x39441d81d71092) (w 0x105c5e3815f0f72 0x13e427b81d30a4a 0x213c26884df0d32 0x57c3dc80e50066))) (q (q (w 0x1ec179884d0482 0x154c2b087f50a9e 0xb4c6df4047833e 0xc0406084a50166) (w 0x26cc21f8823095e 0x64442341d3882e 0x212441e87150a02 0x208c18087b903ae)) (q (w 0x14940c8c12b142a 0x303c01c879b03a6 0x104c022803f1816 0x13440238b8b07ea) (w 0x75c02f8033109e 0x57c3dc80e51076 0x1ec179884d0482 0x15842de87f50a9e)))))))) (q (q (q (q (q (q (q (w 0x11e0cf81710aa6 0x1e6c24281d70321 0x208a0c8c7b91816 0x12944d980c11c8a) (w 0x12ec0c88525082e 0xfc60580390f36 0x32b41fa8413008a 0x1a4c36486cb1716)) (q (w 0xcc42784d1008e 0x1ee4072883b00be 0xbcc426824102be 0x16f43fa854f00f6) (w 0x67c0b885530ac2 0xe40e9879a808f 0x104c01f86931816 0x13f428e84ff07ea))) (q (q (w 0x13440cf8171008e 0x1ee402f8033109e 0xbcc426824102be 0x16f43fa854f00f6) (w 0x303c2a18766808f 0x2e2c3c783f50192 0x212441e8171017e 0x39441d81d709a2)) (q (w 0x2134120815f0f72 0x1fd42a7807b05e6 0x123421f41918d5e 0x30405e84af031e) (w 0x67e47c8c9a831f 0x67c04f82fb031d 0x32b4364854d02fe 0x105c216805d00c6)))) (q (q (q (w 0x324c3cd81470a4a 0x11c42286af0322 0x137c0eb85610aa6 0x394120883b09a2) (w 0xbcc426818500be 0x153c03d815f0f72 0x147c3fa8033109e 0x17e2558766808f)) (q (w 0x1bd203dc83d1ab5 0x320c27f417f8a2a 0x2dec6f38d14831f 0x11f420841918b6a) (w 0x3d4381403f807e 0x1bd434f834683a7 0xbce243863c85a7 0x10b609f813b0ee5))) (q (q (w 0xa9e1ae82a70589 0x8fc31489dd12d5 0x179477342c5842a 0x25fc1618dd488f7) (w 0x162c60388c5161a 0x12845f3448d8d7e 0x4c472045018bf6 0x56416e8515825a)) (q (w 0x14760e083cd07a6 0x1c2228fc12d1ab5 0x252a2a1c3ab074e 0xd7419c44db89b6) (w 0x374460435d861e 0x35e35880d706ba 0xd9448980d31181 0x16e406b86a706c2))))) (q (q (q (q (w 0x1f7a06bc6b1061e 0xa4a06ec8550702 0x1ac42dc8245188a 0x39221aec0d7003a) (w 0xcf22a6c35d061e 0x1ac410e85db0562 0xd742a68e270563 0xc3c2dc801d01ae)) (q (w 0x8840218aaa81af 0x137455b435d8d62 0x194c22d833d0526 0x8842ed85fb0086) (w 0x91c1f786b1001e 0x18042ff85f903e6 0x137606b830f0b72 0x10c158454d8cc6))) (q (q (w 0x1ac418785b9043a 0x16e41238e068563 0x2b1c3bb458b861e 0x196406b858b0f0a) (w 0x16e41ae854d09ba 0x1ac4622435d861e 0x118c4c6801a89bb 0xd3c1b286a709a6)) (q (w 0xc3c2fe85fb00ce 0x27a426e82930d62 0x19941ae8ce70b72 0x177c50783ec86cb) (w 0x162e33a85d88a9b 0x180c123854d049e 0x35c35885b906ca 0x15321b2c35d19ce)))) (q (q (q (w 0x17fc12383ef0442 0x35c35885b90c02 0xd761b2835d19ce 0xfbc2ec86750bfd) (w 0x35c2a68221049e 0x32421b2c6b10b72 0x19d4300454d8102 0x16e41b281f31b9a)) (q (w 0x172e217889886cb 0xfb420686650029 0xac414989bf0b16 0x180c2ff8e59048a) (w 0xd9406b86b1061e 0x162e2dc835d0b96 0x103400a89bf1cb5 0xac41f782210bbe))) (q (q (w 0xd9406b86b1061e 0x162c21585b90b96 0xe8c65e40d786ba 0xd9406b801303e2) (w 0x1ac42dc835d0b96 0x4ac28640d78c3e 0x37a44f789ce8563 0x4fc553435d8d62)) (q (w 0x10360a38aa686cb 0xc3c4dc89751581 0x17e623185d88b17 0x17ee420897b1085) (w 0x49a2fcc6af0bf1 0x1a946c984fb0ada 0x13142ab8de08bfb 0x125429c89528c53)))))) (q (q (q (q (q (w 0xf2c37486e7057a 0x1afc36e84711682 0x245a31ec37b11b2 0x44477e463f862a) (w 0xae423588f68ce3 0x1d441e983cd0dbe 0xd4c5a146e998de 0x358423888e28e07)) (q (w 0x14e435f88d90db2 0x231424a86bf0db6 0x26cc3f8479b959e 0x2b14313841707fa) (w 0x1f5e74486631e16 0xa3c3fdc6b30fe9 0x1fea44cccc91b32 0x2b12147c28f06f6))) (q (q (w 0x237e30b87fb8c22 0x1f5e37087d71021 0x1c4c21080e913ad 0x18cc227874d0f02) (w 0xff43f784990b6a 0x1ac4400833c91c7 0x38c07c84e70fea 0xfd40fb81f103ea)) (q (w 0x1fd43238d8c9003 0x7dc0f8898313ce 0x20341fa88010aba 0x205c46f87d711c6) (w 0x2cf20fbc6e10ffe 0x10d42748e01057a 0x75c2ae8c0f1626 0x7dc37985351b76)))) (q (q (q (w 0xe9435a84df0fae 0x237c0a588170ffe 0x226440241f78dc2 0x35c20fbc3a503ee) (w 0x20244bd8805051e 0x7de12687f903ee 0x16ac2d7855310a5 0x360452e47d791a6)) (q (w 0x20ea3ffcd35028a 0x3dc27748019966 0x1a1465786f481ef 0xa7436c480d8d7a) (w 0x1efa40bc37f0796 0x1efe6ff8d9508d6 0x2314429c2c31801 0x23e63598c6691c7))) (q (q (w 0x23f2480c1431e49 0x48c0b848fd8d66 0x19c608e867082e3 0x240a48bc1db13e9) (w 0xee41ae49038286 0x24a630b89b686bb 0x1c0a4a2c61513d9 0x18e458c47038c6e)) (q (w 0x26363588e0c9297 0xa324dbc4191865 0x36c42c5428d87fa 0x26ee0738e528b17) (w 0x3a5209bcead026d 0x2042ad49cf8b06 0x1476040851c8ab7 0x72a4ebc60b1bcd))))) (q (q (q (q (w 0x2d2c37441cb87ca 0x64630581908dd3 0x363c6d1864719bd 0x139e1bd83f509ce) (w 0x20a4eec3171961 0x7dc48e49e58c8e 0x196461141f78776 0x8ec34a8e3093db)) (q (w 0x18443f2423b90f2 0x23ac004869093eb 0x187406b88228013 0xfbc1f888be91d7) (w 0x1b0429c86da917f 0x29432a84828a73 0x120e14b85c6814b 0x17d600b81450be9))) (q (q (w 0x252a32acde9068d 0x169c53382c30916 0x236a502c8c51802 0x46419a48db870e) (w 0x2ade04f819c941f 0x73a560c10f1999 0xfec3b141cf891e 0x142c0f387870992)) (q (w 0x30021f2c3e5161a 0xa4a1fdc48b0912 0x51c1a7448b99e6 0x1a8c18a848a891f) (w 0xafc16185f28917 0x110c020844095cb 0x2c5630d8d7e8083 0x2a3258cc1331a39)))) (q (q (q (w 0x8fc3e84a8d8a9e 0x2c965298c388fa3 0x38ea595c54f0b51 0x2cbe18781190212) (w 0x2efa59ec5870ec5 0x1a5c1994b438d26 0x13142638d6896b3 0x1d9a5bdc4ef09d6)) (q (w 0x182c5c14b958b0e 0x2efe37c8856972f 0x1112479c23f11e5 0x12e41fe807f0c36) (w 0x5fe166817e97c7 0x20f4424807b1731 0x2f7c1e188350912 0x105c2a6802d0102))) (q (q (w 0x2d9c06584d10a4a 0x11c12085ab0aee 0x75c42688410256 0x3c245b48ca880f7) (w 0x1ec0f486ab0a4e 0x21042688033109e 0x321203dc12b03ae 0x32120f4c5ab037a)) (q (w 0x1b142d588d9030e 0x238a0c3c5810aa6 0x159447742418b02 0x1982166c5a715ee) (w 0x12d43b187871886 0x2b2416082cd05e6 0x22ec534868b0992 0x1074420883d1092))))))) (q (q (q (q (q (q (w 0x1b1654c87b8859b 0x1d342558eb30885 0x20d633087810f06 0x21021ebcb3707ad) (w 0x11125b4c55d008e 0x143a1fcc3f90fe6 0x1be441d47f38266 0x2f9e20584fc9733)) (q (w 0x23da5f9c965109d 0x28cc4274c078b0e 0x1ad4712883b0dee 0x12843ff4b6996d2) (w 0x34d43c78a5d1a92 0x3b5459b873a8fff 0x20ec37b8bf2981f 0x2da442186b51c4a))) (q (q (w 0x23141d28c5496d3 0x3046255815897e7 0x36ba535ca6b0b55 0x305e3bf844f0c9e) (w 0x30ce3b187871619 0x1afc6ca87030db5 0x31163578c4a8e07 0x1fca633c61d06ad)) (q (w 0x178a3f9c591039e 0x387411f862713da 0x37dc4a949ed847e 0x3c0c47183e50e06) (w 0x164c2c68a911846 0x1afc41e88490266 0x17941e1861d0102 0xf965b4884d1046)))) (q (q (q (w 0x3ad2509c09f1425 0x213c3f989ed07ca 0x12bc49e85c487cb 0x17164ac8c6505aa) (w 0x34a46a685190ffd 0x270c2e2883b05fe 0x178c2d9841715ce 0xcc42086011232)) (q (w 0x189c11f8b69109a 0x10bc6f545c58b7a 0x179c6a6878f028e 0x1fce313823f05fe) (w 0x17143ffc6591b95 0x122a2e2c7f31076 0x1ffc699448b8d32 0x1fcc41d85c5108a))) (q (q (w 0x171642783e51086 0x300447a81a902b1 0x19644118081159e 0x305a3f9c5c5109e) (w 0xffc106872d07f6 0x319c220829707ee 0x8b420b825504ae 0x20430f86010bfe)) (q (w 0x21142dc87f311d6 0xcc420883d1092 0x213442783e51086 0xffe5b485c51046) (w 0x10a402a85a302b1 0x1d9c3c38761161a 0x12644d984870ec6 0x1afc1fe808105b6))))) (q (q (q (q (w 0x179441e88490806 0xffc42180331082 0x213c1f285c51046 0x213c51a884080ab) (w 0x1e042c48b0c85b7 0x212424c8c810e9a 0x100c35f85e5107a 0x213c420855d108a)) (q (w 0xffe2ae85a687cb 0x194c17c87f70d05 0x1dec1ff84af0c3e 0xf942fd81430f42) (w 0x1fd442082db1076 0xb6e42780550f72 0x1e3c207821f1665 0xe94505834d048e))) (q (q (w 0x210c2c088c51146 0x1543dc815f109e 0x87e16d86af0b72 0x320446c897f1295) (w 0x254c1fa849087cb 0xf942a785610a06 0xc5c123878f0236 0x2b1c12086990d4a)) (q (w 0x23141d28349069a 0xa5410f8b8f030e 0x20f442487f50f42 0x210c2c0824b0bca) (w 0x213416d815f0d7e 0x1ee41e1884f16d2 0x10944a5421f80aa 0x1cec382850f158e)))) (q (q (q (w 0x142c1d883b30996 0x160441e8849118a 0x140c2a781e887cb 0x1604424850b0982) (w 0x57c42186af081e 0x1a2c2e343ff8236 0x142c32581fd084b 0xffc4228b8f07ca)) (q (w 0x87c0958aef0046 0x160412585e50786 0xb6c0af884f1086 0x2da442680550f72) (w 0x7f4521883a83fb 0xb6c0af88430d7e 0x7f602a87b9109e 0x160410fca7b14f1))) (q (q (w 0x19643138d2885b7 0x50c1a683a50dce 0x1ee435f82db1086 0x7f4411823f00aa) (w 0x8fc5758055909e 0xbd4313826683fb 0x2a2c40042db847e 0x1ac02c878f062e)) (q (w 0x2ba457787b90256 0x7f411f82db0422 0x1f4c37a421180aa 0xc5414988670cde) (w 0x24746f8869f0d46 0x8fc02a87f50422 0x2cec37a41fd83fa 0x9da108c69d0982)))))) (q (q (q (q (q (w 0x4dc1e982030802 0x12c43b18767138e 0x312438a88d30aa6 0x18642c181c9143e) (w 0x208c421883d1092 0x2e645b4884d03fa 0x35042ed42db80aa 0x140424d898f0ca6)) (q (w 0x187c4c089db048a 0x1fd42dc8b4500d2 0x21142fd86af00aa 0x1a602a866305b6) (w 0x20ec0eb807b1429 0x57c3dc84df01ca 0x1a7c1a4407b9046 0xb6e02a86630dea))) (q (q (w 0xb6c0a1841f0f71 0x20f442486f91076 0x1a403d88411046 0x20ea16dc05503fa) (w 0xb6c2bb86f91a2e 0x7f402a807b1082 0x1c543eb406980d2 0x7242c183d105ae)) (q (w 0x2124420807b1086 0x1ee4118295107a 0x1c5421a8c071a2d 0xf4416b81c91636) (w 0x72414a883d1092 0xeec41d807b1046 0x7f403483a503ee 0x1565b4884d00aa)))) (q (q (q (w 0x1a659b82d70e75 0x56c0ac813101d1 0x2c7422787670956 0xaf44ff86d680f7) (w 0x30641e8864f056e 0x1c5463788f70756 0x1574074c7630efa 0x3a1458d8435184a)) (q (w 0x211c41e88490392 0x7f65b4884d00aa 0x2c6c21a8c2500f5 0xb6e0898e7480f7) (w 0x210401989651085 0x1abc422403383fa 0x12c42cf847b059a 0x15842a78843107a))) (q (q (w 0x2134420815f0aa6 0x184450f8c4916d2 0x57c4218b69109a 0x15442387b91082) (w 0x113a019c03303fa 0x1ba42d8415f85e6 0xf962b28381059b 0x16ac02386c51085)) (q (w 0x12c42be80e887ff 0x210c02385b1096a 0xffc308883d1092 0x52c5b4884d03ae) (w 0x211c0fe88410066 0xcc0a586c500aa 0x17ca019c055108e 0xf44023c2b7057a))))) (q (q (q (q (w 0x3340d741fd95ca 0x2f6c21341af815e 0x169c23586d687ff 0x310c42744878ac2) (w 0x29a4095822d19da 0x1544238e851512 0xcc41d8b69109a 0x4cc59c83fe80ab)) (q (w 0xffe2c181c311ba 0x20ea02ac58300a9 0x5fa24dc0331542 0x33b42928ba10d3e) (w 0xeec0a18d4f120e 0x21240f48a4a82ff 0x210c07288410aba 0x126c019883b00aa))) (q (q (w 0x1560e1807a8067 0x9e013802f04b1 0xf9203dc6510d05 0x2bfc27640e583a2) (w 0x126e2528bd483d3 0x2302276c9730fc1 0x2a922e2cb851202 0x256c46985af0532)) (q (w 0x27446e58b551246 0x17ce1d781c907a2 0x272a2fdc9ef0065 0x1a5c2c5446d88da) (w 0x1a761b082928cdf 0x2c82362c09d0181 0x35c42c472d8b32 0x50464b477b8066)))) (q (q (q (w 0x1e3e43d80328f0f 0x13ba3dcc30f19f5 0xdcc5a647d395f2 0x1acc63f8a3e8fe7) (w 0xe1c2b289988feb 0x161c6f247f791b6 0x3e42ae8b17086a 0xc2c6cd47ff8386)) (q (w 0x11fe23f86569003 0x26a2411ca8f0065 0xfd466f483b81f2 0x1641a6483d8c8e) (w 0x30241f0484180b6 0x28140d186289087 0x23144bf85ab090e 0x365415186bf0b12))) (q (q (w 0x9ec01948458aba 0x211e3578b8a84f7 0xcaa0bec31702f9 0xe1404188498542) (w 0x61c2438a04909b 0x1afc46c838906ea 0x86c50741878aca 0x231417b88d88437)) (q (w 0x1f7a1bac30305ef 0x307a427c55d0aca 0x158437148678ad2 0x1d9607a87648dc7) (w 0x21ee76a8d9d1745 0x1f42451c0e31cbd 0x27a433c8e430916 0xf2245c5b90c42))))))))) (q (q (q (q (q (q (q (q (w 0x330446dc5db04c2 0x18842dc80d70066 0x136c00f48eb8d52 0x544df853089b7) (w 0xa4c26d83ed081e 0x1aa447586530ca2 0x16e4368866513d2 0xcc6e2814b0c42)) (q (w 0x34941a744db81ae 0x136c1238a5100ce 0x35c01981d706f6 0xf435f86dc89b7) (w 0x136c62780a90c8e 0xcc6e285b91982 0x194c46d40a981ae 0x330405483150526))) (q (q (w 0x1aa431085b913d2 0x2a606b80331b8a 0x2a4402852719cd 0x35c01986211b8a) (w 0x14b413087ce8153 0x24443e044db8066 0x26aa26dc4db0ccb 0x188436886751c42)) (q (w 0x35c019837b0b72 0x23ae130889c91b7 0x330405488db09b5 0x188454080d70b72) (w 0xc5c26c8c748153 0x18842dc85cb049e 0x236e563885689b7 0xa1422a86cf09b6)))) (q (q (q (w 0x176c64380450822 0x196435486751356 0x330443186210da2 0x136e37d80d70b72) (w 0x236a245c48b0c5d 0x188436886590a4e 0x2a0c2dc8cc110c6 0x16e4368848b09b6)) (q (w 0x2a637d80a90c42 0xc8c245c6890db9 0xdfc3a044db86f6 0x122e24583248c43) (w 0x18be42c839b10a9 0x236e51e854f15e5 0x2a1a49ec3bf150d 0xb5c3eb49598772))) (q (q (w 0x72438a83d305ba 0x76c0b949998b06 0x12ac4db87669357 0xca4d9c0e7029e) (w 0x186c46d49b78052 0x34c71d49bf86f6 0x19e415389191226 0x34e6f68db7061e)) (q (w 0x2212317c62f0f75 0x18bc41249c3952a 0x272e100828c8c5f 0x186c4d084f311e1) (w 0x203c63c44f38102 0x285c4ca88569343 0x265637d80810c4a 0xa435d85070a61))))) (q (q (q (q (w 0x265431780330d5a 0x52c37d86250152 0x3a8c42b462f8496 0x18bc4128625142e) (w 0x1a5435d49958df6 0x189470f85311c06 0x19e46a683ee93d3 0x189436888790b96)) (q (w 0x38f448c46d18bce 0x33e469a85191d02 0x1b4434a86a30d76 0x264c4ca89e90bce) (w 0x1fe4312862f104a 0x240a317c14b0df6 0xcfe5128143067e 0x2c444888add10ae))) (q (q (w 0x2a442c862f0f76 0xcfa317c6fb0c4a 0x28d4317433f8c4a 0x21e66e289b68da3) (w 0x1aec20683f30fa1 0x1894356830f058a 0xca3e8c23f0bce 0x3274279491984c2)) (q (w 0x8040ad80e701ea 0x13ce04081d70c36 0x18bc05480291231 0xa450b882a8053) (w 0x1992014c6d10c4a 0x1b443128029142e 0x20b427989b68053 0x179401488930f86)))) (q (q (q (w 0x28e2014c62f0152 0x3a040888c5b0476 0x270c069826d00b2 0x36dc6f687d11012) (w 0xcc356830f058a 0x8fc37d86250152 0x34e368862f04c2 0x34c0148b111221)) (q (w 0x259431740298da2 0x2a9c5fb40298052 0x2c2a069c30f0b16 0x20e211dc7df023e) (w 0x371443c80330fa2 0x1bdc01488630152 0x2502162c5070df6 0xcc6e288910c4a))) (q (q (w 0xa443186251462 0x2272279c6fb0dee 0xcfc488862f9a32 0x218c27987cf1622) (w 0x13ce37d86f70052 0xdec368cd6b0e21 0x244456e889c8fa3 0x2a44538b11067e)) (q (w 0x2c1a19fc6f70052 0x3714019858b01c6 0x31dc0718b249233 0x130c019830f1232) (w 0x2a46e28879058a 0x218c12584f30d6e 0xa419f87cf0df6 0x2e9c44e40a98dee)))))) (q (q (q (q (q (w 0x13cc05488910a4e 0xa4431833f0f9e 0x24a054c6fb0dee 0x3724180805914a6) (w 0xf4293826719e2 0x13cc3128e891122 0x2a441c823f067e 0x2c5a049c6f70052)) (q (w 0x75c04982c51862 0xa4431833f0f9e 0x65a014c6fb0dee 0x14e41f240938a8a) (w 0x14b45ac84fe8153 0x15e475c42c58d56 0x134429384fa867f 0x26845e644f38d56))) (q (q (w 0x544078be68a8b 0x1ade3fa80328c4b 0xca3fac9bd0fb1 0x134c112480f9606) (w 0x134e1b68cc4844b 0x20aa48cc55d17e9 0x32ac199494187fa 0x2092199c5b7024a)) (q (w 0xe043f045b79b3e 0x1dc508499590ae 0x56407384aa9343 0x27b639e8eb093d3) (w 0x27be1c28df90db1 0x27de3cc89f71c8d 0x1b3a1cac3950065 0xe4c19b436186c2)))) (q (q (q (w 0x2a5c0194a05843a 0x4f43a7876e941f 0x45c43b8179186e 0x335a3a7c4d103ba) (w 0xca3b7c1df0606 0x147c4ce4a119e3a 0x113c3b3870d147b 0xc5c4834a438b0e)) (q (w 0x28b62bb8a2c9497 0x20e24d3c9a70065 0x3d40ab4a518df2 0x211446c4a8180ee) (w 0x18a447b48458aba 0xa8c1d981a307f6 0x1b6c2d585a7090e 0x157435f8d95118a))) (q (q (w 0x39da314c58912b6 0x25a541c81308ba 0x3692547c0c517a6 0x2a5652887d50b12) (w 0x1c0405e805d15e1 0x2a3a54bc49b013e 0x2cd2547c49b15e2 0x2a3c02e80c5095e)) (q (w 0x27dc1818a9503be 0x294420b814b0936 0x34ac5db8d94951f 0x15ec35f855d0f7e) (w 0xb1c5284a958b0a 0x12c42cf8c329543 0x1afc2a98b35154b 0x2a3c2f28aa11bfe))))) (q (q (q (q (w 0x105c419882714a2 0x17ce2c485f2951f 0x147c0aa81b5035d 0x6be03b80710956) (w 0x1c41398a430065 0x10fc2218bc707ea 0x37fc2a7859f1dd2 0xb428f41b589be)) (q (w 0x6bc220815b02b2 0xc3438c8757036a 0x75c227873d0ece 0x30942a981af9bfe) (w 0x2d40eb8833104e 0x105c547882513ee 0x6d42b287d4836b 0x6d402a882a836b))) (q (q (w 0x20b20dac833104e 0x6d620b81b511ba 0x35c4d78ad10181 0x5c405986b316ba) (w 0x367c1bd82b50066 0x1ba447b82d506da 0x10bc3a88c6f061a 0x15f4416882b0856)) (q (w 0x12c425a874900aa 0x6d42d885ab095e 0x52c419882713ee 0x2a3c41281d7082e) (w 0x16c425a80e882e3 0x20c41f287d5035e 0x30944fb80b502e2 0x105c46e882d03ae)))) (q (q (q (w 0x209c41980551056 0x5c62be8a8f104a 0x20940eb81b50b55 0xca0b8c171151e) (w 0x4f461741238246 0x7840b98179186e 0x1bdc50e8838836b 0x1421f2c6fb104a)) (q (w 0x15944cd40518afe 0x45608a8032885f 0x31da374c37b1335 0x16ea260c5250982) (w 0xca2ddc45b0b2e 0x175461c43138626 0x13f435286bb8d76 0x14b4162833311c2))) (q (q (w 0x2d62162c0330d56 0x1a9427e83330d76 0x1aee01986ab09fe 0x1c660aa89b302b1) (w 0xae47548e610649 0x16aa470c3cd07a6 0x1a3c4f749af8aa6 0x223644688f69367)) (q (w 0x1f7a18cc6af0631 0xa5c6c849f7837a 0xddc0df83d30dba 0xa5e1cc8032837f) (w 0xca107c20f0065 0xcec0194337866e 0xdde46080328677 0xca19cc3390065))))))) (q (q (q (q (q (q (w 0x47401943938726 0xcf619e8032823b 0xca19ac3350065 0x47c01943999186) (w 0x4a618d8128823f 0xca086c10d0065 0x44401941098212 0x46608c80328223)) (q (w 0xca092c1250065 0x1acc01946ad8d5a 0x1ac635880328d67 0xca10ac2150065) (w 0xc44019430f861e 0xe461c880328623 0xca10bc2170065 0x884019421d843a))) (q (q (w 0x88e18d82228443 0xe72115c31b0455 0x24bc019439d8636 0x230e4ea80329183) (w 0xca497cad30065 0x27c401949c5938a 0x25ae4b5803293ab 0xca4f8ca310065)) (q (w 0x2a7c0194a1d9586 0x26e64dc80329463 0xca51cca390065 0x2aec0194a4394ca) (w 0x2a3e557803294cb 0xca53aca750065 0x2a6c0194a9f9556 0x2a7654e80329537)))) (q (q (q (w 0xca441c8830065 0x2d74019427384e6 0x2a9e5a480329543 0xca489c9130065) (w 0x1ef401947b38f66 0x2aae5fb80328f7b 0xca557cc570065 0x332c0194abb9912)) (q (w 0x2b4663480329587 0xca0f6c1ed0065 0x1c3c0194ad399f6 0x25f64be80328e1f) (w 0xca48ac9150065 0x1f7401941ef83de 0x2b7664a80328fbb 0xca0c0c1810065))) (q (q (w 0x2ea40194ae79646 0x2bae62c803295d3 0xca577cb850065 0x217c0194af99af6) (w 0x2396472803290bf 0xca57fce110065 0x33bc0194b039c2a 0x2c2e6ef8032960f)) (q (w 0xca586cded0065 0x376c0194b11994e 0x125e24b80329643 0xca591cdb10065) (w 0x26340194b259c5e 0x2cce6208032931b 0xca59dcebf0065 0x3b3c0194b499c1e))))) (q (q (q (q (w 0x23e647c8032969b 0x10c25aac31b1d95 0x374401944318636 0x1d4e3a9803296b3) (w 0xca47ec8fd0065 0x35c0194b5d9e42 0xd761ae803281af 0xca2fec31b0bf9)) (q (w 0x3c6c019458b8b16 0x137626e803296d3 0x49a338c6710065 0x249401941278636) (w 0x24965a180328637 0xca56fcadf0065 0x17140194b2f965e 0x1ee63dc80328b8b))) (q (q (w 0xca5a1cf230065 0x19bc01940d381a6 0x86e10d80328cdf 0xca11dc23b0065) (w 0xccc01949199232 0xce50280328667 0x133e26780cf1d75 0x281644780291111)) (q (w 0x110a5c2c36d183d 0xcaa5c7c3fb039e 0x236444e4b9983f6 0x2ea607a8e709747) (w 0x1b2e36583110d4d 0xe4618883910679 0x18825dbca9d0bbd 0x11dc435462186e2)))) (q (q (q (w 0x2fe25e6c54108ef 0xa742414bd38d7e 0x2f565ff87de8907 0xe14128829d0105) (w 0x234c3b3429d83f6 0x53607a814d0e0a 0x29b25f3c0d7136d 0x1ac44894a6d861e)) (q (w 0x6e60dc815297eb 0xe545fbc7eb1c0a 0x4ac52187cd0102 0x17141a388370486) (w 0xd745b48aeb06ee 0x25ec40e80d70d62 0xe544074a43861e 0x15740e181531c0a))) (q (q (w 0x186c040814b07fa 0xe645fb4153914a 0x6e43f54aeb8296 0x83c19a80e3021a) (w 0x2bac43f814509e2 0x2c0c1878b931a6a 0x37a41f041b9903a 0xcd40ef8aeb841e)) (q (w 0xbf440e80e31c0a 0x37a4107833496d3 0x77c43f83e1021a 0x2e4e17e881d0732) (w 0x2da45c98db90fd5 0x34d458181b91d82 0x226c40e8153106e 0x52c521830f12f6)))))) (q (q (q (q (q (w 0x21f403b843a82a7 0x43443f41b987fa 0x6e476687eb0732 0xcd430685b501c6) (w 0x34d4586820f115a 0x4c452188a5106e 0x226c4598393025a 0x54c095830f12f6)) (q (w 0x25ec52189b682a7 0x25e445c415382a6 0x6e61878143120e 0x1fac42f854f101d) (w 0x2a3c2fd83fd0372 0x92c3e68143103a 0x226c52188a50c36 0x2c420dcc15312f6))) (q (q (w 0x34d4107887f0212 0x17ec10d81b9106e 0x1f340a18a8f1166 0x25ec44d881d02a6) (w 0x25cc3f54153861e 0x22e42c481731946 0x50c43f8317120e 0x2cc23b87008373)) (q (w 0x12a4380421b8502 0x86c2158525093a 0x2540be809f0342 0x21fc26c814302d6) (w 0x5f4651816e82fb 0x22e44bc87eb072e 0x179c12481b9120e 0x21fc18b88b30502)))) (q (q (q (w 0xc5c45982f90286 0x1eb20bec14310fe 0x5bc04881b99a02 0x5f44bc87eb1946) (w 0xc5c48388b90b12 0x16a20bec14310fe 0x1eb43f584b90abe 0x5f40db81e103ba)) (q (w 0xc5c48388b90b12 0x2af20bec14310fe 0x16a210dc55f0972 0x86c45c817f0aee) (w 0x7843d684b9036e 0x5fe0ee87eb0abe 0x5fe0bf83db1211 0x33b43d6821b1171))) (q (q (w 0x4a40b7805b010a 0x5c26f8185037a 0x60c595819a8437 0x1eb429284b9038e) (w 0x5c0b5808500ba 0x2f340ce419b8b12 0x1a8403185250306 0xbac04f80bd018e)) (q (w 0xe5c0cd8c8f0f5a 0x246c322834d1bd2 0x5f406c80170286 0xbac598419b903a) (w 0x13c468082850f5a 0x66c030805b0486 0x86c3f5881d0b12 0x2f0c0a1817d02fe))))) (q (q (q (q (w 0x15744da8bc282fb 0x5fe62687ad038e 0x5fc3f58bd11785 0x1eb20bec17d0286) (w 0x5f40db81e10d72 0x25c20bec97b1136 0x9dc146417f83f6 0x2414385419b87fa)) (q (w 0x3d4073887b0c2a 0x193a0cec08102b6 0x1b6c36e821b88e2 0x25543a0877f06f6) (w 0x75c0ce81fb1daa 0x1abc489419d8d7e 0x15945d14277823a 0xe543f0836d0df2))) (q (q (w 0x1d8a13bc85704ee 0x16c42d584b50afa 0xbae51a8884850b 0xe6644d86f711d5) (w 0x240447d442b90ae 0x10ee18781191686 0x10ec56f89010b15 0x1bec44d842b0d5a)) (q (w 0x30c453d442b9136 0x11de57789008877 0x3312278c6f71135 0x1574374837b09ce) (w 0x221464c86ba89cf 0x153c2b2855d11de 0x28cc44d842b0296 0xe66278889d0732)))) (q (q (q (w 0xb5416f80bd0f49 0x226c1cc893a85bf 0x33a41d285c48733 0xdb4489427784ee) (w 0x47435882770857 0x2fd408a899484ef 0x1f82278c36d0786 0x6dc0dd816f022a)) (q (w 0xf341d283768377 0x1f7479484f10376 0x4fc5a189148b53 0x34222d4c2170b52) (w 0x7643d2811503b6 0x13c42d4882d08ee 0x17161cc86b504ee 0xce44dc835f0e1d))) (q (q (w 0x2147938b4314de 0xc3c1e186b11012 0x11dc06b81d90f4a 0x171427885a9105a) (w 0xd340dd8d2483b3 0x26416f41bb80c2 0x7442af83d3031a 0x5bc0718b430376)) (q (w 0x20b423b888503b2 0x1f8413b84f10b52 0x23a41e640998b8a 0x11dc1878099036e) (w 0x11dc1a4409989e2 0x215c404830f06ba 0x80410d40998132 0x63613a89d91ade)))))))) (q (q (q (q (q (q (w 0x1f542d5857f0151 0x10ba054c82d0b6e 0x26f445c41bb870e 0x86e0e3879083b3) (w 0x218a13bc0671431 0xb7e1d28de91aea 0xe9448e8d750079 0x10be1bd848a86bf)) (q (w 0x2a21ffc58d07fd 0x20943ea81d1104e 0x1d32054c1850aca 0x16040c344778aa6) (w 0x2a0c18c8d7c830f 0x254a245c8131cee 0x209c419841d0b1a 0x1afc2438241158e))) (q (q (w 0x13c646e81cf0b02 0x294441281d700a1 0x13c386455f89e2 0x143c5ed81590b53) (w 0x234c2a9844f0266 0x209c4198b390b56 0x13c4528882503ae 0x87419e44f18abe)) (q (w 0x13c62c184f08abf 0x20cc4ba85f31071 0x47435989b9104e 0x13c43db830f0fe2) (w 0x2544546850a8b8b 0x2bbc41788030b06 0x2a1c2e2812b15da 0xf0c05487d50f7a)))) (q (q (q (w 0xc3c4dc835f03f2 0x1edc3dc811d0d66 0x137c3f8850709e2 0x1afc49c87d486bf) (w 0xd7c4128a5104f6 0x1edc1878b3306da 0x12cc170435f89e2 0xae43a184b391ee)) (q (w 0x234c4d787150a86 0x31240df8991079a 0x160c1bd81c90b8b 0xc0c12280aa8c8b) (w 0x1e64621883114f2 0x7745488d01074a 0x160c322882514a2 0x209c3f888330faa))) (q (q (w 0x13c61af84f10f6e 0x13c405489bd14a1 0x16b2054c50706be 0x82c2bb86490966) (w 0x150c39487431aa2 0x33841e983ab1406 0x2a441688271066 0x342c07d81d10aca)) (q (w 0x15941bd81bb1b46 0x1a2436087f70f6e 0x15946c78b4f0db6 0xd7e528882506f6) (w 0x20bc73b80bb0fad 0x165c6be8ca90d5e 0xae45d085770b32 0x72438a83d3079a))))) (q (q (q (q (w 0x209c4198529022e 0x12ce054882d09a2 0x1b7436d8c250ed5 0x1d040eb87d706f6) (w 0x64410544f18572 0x2dc07a80e71062 0x1a2435e8a29064a 0x1cec2bb872909e2)) (q (w 0x20e441388330fae 0xdec1e982b9074a 0x20940eb81bf1b32 0x1c54412419194a2) (w 0x12cc3db81d70322 0x20941bd835f0faa 0x286a0c8c83914a2 0xd7e22787410766))) (q (q (w 0x209c35f8b8d0ac2 0x174a259c8330aa6 0x12cc42680f501ce 0x1b6c2b085530ece) (w 0x1afc5c68833104e 0x20cc1af44b38322 0xe1435f8b8d104e 0x13c62bd89ae86bf)) (q (w 0x12cc278898706bd 0x214c491435f8322 0x1df45da870917ba 0x1b543278c810ef2) (w 0xd7e0e1835e8967 0x644278c58912b5 0x16fa1afc35f0b5b 0x133e1918207099e)))) (q (q (q (w 0x1a3418f8e770b91 0x13f41fa84df099e 0x153c27f86af105e 0x14a43ea811709a2) (w 0xc7e054882d0f6e 0x299c161849112a5 0x2e842bb8c01118a 0x192c18f832b0b82)) (q (w 0x1afc41388330106 0xfd42a985610b5a 0x13fc357882f09fa 0x1f5408b84d10a9e) (w 0x1edc2948191137a 0xc7e054882d06be 0xdec41281dd168d 0x13442a7831f06da))) (q (q (w 0x45c054882d0a52 0x26f43ea835f0f6e 0x774698431f8322 0xc7c36d837b104a) (w 0xd7c3db8529022e 0x1f5435f80a9105a 0x34a0c8c191137a 0x1acc2688a6d0286)) (q (w 0x2a441681850a52 0x15046a840d38322 0x7bc069831f96ea 0x6443598529023a) (w 0x34e054882d09a2 0x6d43cc838d18c5 0x47438f80d30e9e 0x2a441684d10a52)))))) (q (q (q (q (q (w 0x3692069c1910d66 0x6d652886e118c2 0x1f521afc56d1805 0x1edc0c881b504f6) (w 0x122c60541b581a6 0x2a4416827307ea 0x35c4098170899f 0x3c0a384130a4a)) (q (w 0xa5c48e80b68b5b 0x93c05f8aa117fa 0x24ac5ac85ad08be 0x116c22a86c90b2e) (w 0x1edc35984d10fe2 0x2a441682730246 0x1acc022833a88ab 0x20b4139830f0246))) (q (q (w 0x122c416445b8152 0x2eac292448b8152 0x9cc26887f108b6 0x122c0b880a9105a) (w 0xd54214445b8f6e 0x56415b82bd0262 0x10e405d87610e82 0xc343b3844f105e)) (q (w 0x16bc2318553035e 0x15dc2cc85ab11a6 0x122c38a8c2508b6 0x2a4416827308aa) (w 0x17cc41c81d70322 0x34c3db81b5104a 0x6be05a8833104e 0x5c425680b10f79)))) (q (q (q (w 0x122c2cc84bb0cd2 0x6bc2b6856b1afa 0xc3c054882d0fe2 0x20942f988390322) (w 0x209c06987b7036a 0x115426740a99066 0x2a43cc84b91ae6 0x17cc41c81d70322)) (q (w 0x34c3db81b5104a 0x304a054c833104e 0x1b042d880e50912 0x16dc058c5650db6) (w 0x20940eb80a90faa 0x209c06987b7036a 0x2a41f288368153 0x209c41986288153))) (q (q (w 0x12ca069c0a91056 0x365424383530546 0x1afc4628d2b0aba 0x294468b882482e3) (w 0x646054882b01a6 0x2a441584e701ad 0x162452841af904a 0x5ba0d7c191035e)) (q (w 0x6ba042c0850282 0xecc56741af8c3e 0x6bc41881b58cba 0xfdc25a843e84e7) (w 0x1c2c4ae8bce861b 0x131c0c4802502a2 0x12d45d88435088a 0xa8c5bd8bb507ee))))) (q (q (q (w 0x34ac54a8d950842 0x18442bd85850aba 0xebc40b41518d7e 0x20dc13981508313) (w 0x20ac413883307ca 0x20c40c885bd0152 0x16542274151835e 0xadc4ff42738b1e)) (q (w 0x27f45da435396a2 0x27846d185390542 0x209c419837b1b1e 0x2a4415855d0b7a) (w 0x3a60e480e88853 0x157441388330afa 0x2a44158a51104a 0x10840128bce88ab))) (q (w 0x111427784c71566 0x27f425a830d01ca 0x11542ae844907ee 0xf9441b86110852) (w 0x6bc4188191104e 0x20ac0a88a51104a 0x3960c885870152 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150098844208105591415719610859524),(2,548888),(4,2474706541639984282934696663859250),(5,991299),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(19,468412297619251205),(20,2040039),(24,999917878961684551),(25,9003042538399747907636),(26,1121517267924459668),(30,139649050722388),(31,14228693133),(32,97926828761958441661038596),(33,73753035317191154599231637),(35,468430990793383983),(40,5839118368),(42,58279821066265),(47,262470492037476332790977019913),(52,17613995112394178078243426199903928345),(61,8781695140107338227888),(65,8523710524),(66,7932820611758059298951),(73,547233577959696003626582573196),(76,1031441972680376372),(77,207993875794555024665588318212),(82,8117504253867792375965),(84,14295564328),(85,58337681351883070110957725),(86,9371594577067006001160),(88,297273313561149469),(91,1148555359436914878),(92,8781713156154913759408),(93,57181383041069),(95,8449599695888791535749),(97,515045322516465976012119834758),(104,14647097636781151133702),(105,11275329576),(106,571997517233665424539738456211),(107,15504023604),(108,972895727750684807),(109,1099005318041018564),(110,954868684588482621),(111,207986319122720702196965515270),(112,7748474768760792842387),(114,15369306152),(116,2150192940648482885388703977979969),(118,50583239565331),(120,1044941227764793508),(123,262471096758649569837196713990),(126,9371648620261259255829),(132,84122639949876),(134,86321663205428),(136,117107988783156),(138,86321931657268),(140,84122639835188),(142,117108257234996),(143,86321663090740),(145,117108525670452),(146,117107988668468),(147,702645114753835061),(148,7822122130718134927413),(155,218259367059460),(156,184665178854596613),(166,144295343829038384193987801877995967365126),(169,1116998818513723444),(175,8275485593014081778220100504617026),(180,1012666085185398941849200246788),(184,4685950431264617701442),(190,9150454339408713392181),(191,4021858611570007154696),(192,959372834844647476),(193,122608030015634),(195,38387305874357558482206749),(196,69827176177709),(198,1639361395613409321),(199,604181237950603191449312477208),(201,9371905340287721914396),(205,468429892288487460),(206,2576128494085620145624335778127897),(207,9408965499556988289186),(211,69823149383703),(216,423372451980943379),(217,83015879622681),(218,8523669551),(220,136349106503774),(221,3557007380),(223,35737685041184),(226,2150158271677700482956648545353745),(229,16617114724943864843084474491370414088),(231,8523472967),(233,14499438108649850052614),(236,1144050652847448093),(243,38387158331941711203450884),(244,262468980880201815603684622340),(245,5704802357),(246,689132665597231156),(247,990910129816936500),(251,140200551743609),(254,3837386676580475330592),(260,10773132750418941878276),(261,10773348923201055662084),(262,10773348927599370608644),(263,95119098552372),(264,9408911450314413629510),(266,92919806599220),(267,125905424130100),(269,83572547657752),(270,125905692565556),(271,1040422781911285847),(272,125905155432500),(273,774711505958502453),(274,9002997515050206601364),(275,1026915284316102788),(276,73752592536779443454320793),(277,1026915284114505781),(281,1324083581899038726),(282,1324114368627269638),(285,7822090597270244720668),(288,8523538479),(292,1035923583082487942),(294,12886237208),(295,108312969494662),(303,6107603004),(304,8523358261),(313,15053115179580162408514),(315,109414159106183),(316,544992186539229222),(317,117110941655092),(318,876630),(319,1436706559140151340),(321,1098995419952996404),(322,14942340131848007991328),(323,2150165698411241641351949769031684),(326,468429892758446116),(327,117108927635517),(328,46733606690845),(329,102266259734690),(331,103915459944500),(334,4685941398223551012902),(335,4685950427965948330009),(338,32039670463553516039569433),(339,105016045478050),(344,83021383000134),(349,544992186538844167),(354,75263749797762188203687988),(355,8523579417),(358,27808614616386797918715936),(361,1148548761762906278),(364,468396903785209861),(365,65287897924442826694860933),(367,9371909864779614011456),(373,963886877013360705),(374,106115355779234),(375,10133774361),(377,468430991934496847),(379,7121235933955757949020),(386,69827176489039),(391,1466420),(392,12550823988),(393,12013690932),(396,8523427206229543993549),(397,1031441424602669108),(399,4949455178078299040048485089091732),(404,35738288988177),(406,4482939943200919493154118489407621),(407,712729),(408,69824827367449),(409,9003002018649833775156),(410,103365100077108),(411,1098981675118133300),(412,1098981675118002228),(413,1098976176620339252),(414,9002857882567748780084),(415,6107619350),(416,77078245444430635421286422),(417,999917328065257639),(424,38387896273771601955930159),(425,4685968447862754123823),(426,544996034964398118),(427,468418346409599001),(428,454910295635566617),(430,1031430430359044148),(431,64382863906313925882445969),(432,139654822838461),(434,127005539639431),(435,9372044992012438880411),(436,7674552683927042113669),(442,7121163868115382812764),(443,12751913012),(446,292758717542432797),(449,238715522013962260),(453,4464607518428148318249),(454,10470162465),(456,9002853371271070253108),(457,106115557072948),(458,106115556941876),(460,117658012811350),(461,454910295165706265),(462,105565801119797),(464,67076987822125),(465,1099005867796832419),(484,614061785242566088755213836320),(487,30830043577577798159613956),(490,139652338778144),(491,2150145887743429896153079233118233),(492,88859885123832280323784710),(494,14610298737421590216736),(495,972895727750684808),(497,80273342496835),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(508,57181383270408),(509,8523489359),(511,477438191189196825),(513,6778691661),(514,17614380564832752441413005195878645764),(515,11953940565911115702276),(518,127008022872199),(520,116561924366468),(521,125358017388676),(522,125358554259588),(527,3911092585882997563417),(530,486445941139333156),(531,262474421489161483201370275844),(533,134150351200308),(534,954847243776589908),(535,59377990410260),(536,544751652071309446774061629493),(537,126457663250566),(538,5704884256),(541,139652339589247),(551,15053020595190753755202),(553,923326993851793540),(555,3837314625581896466439),(556,932334193106534532),(558,127008962699471),(559,986377388634980484),(560,262470491963644301807697575940),(561,1031444175731146949),(566,8187912261),(571,14499618274628734648386),(573,311992023466418580665611681858),(575,130307430523052),(577,468429893160804397),(579,8188051533),(582,314468810276252043934337310764),(583,968378385436033159),(584,572024229865316420),(585,38387453479846891496267846),(587,77076068417866174941003828),(588,6778740821),(589,15436669071),(591,7637744768020833730696),(593,3837215526049129201689),(597,1787965337627672585),(601,2576135922632550267653503620431916),(603,5167644689),(607,4685950427963263787033),(608,8191322751508643749908),(617,12684271684),(619,1148538315932745878),(621,59377990410276),(622,1044961022799355956),(625,17046528094),(627,1044961013336121397),(630,963856088473190485),(632,1040443),(633,1121517267924459716),(634,544961945942655001),(638,990910679573102740),(640,9408965495159814340742),(642,50583374045204),(644,73753072152125359902728340),(646,67625804152854),(648,382843355278901268),(649,314468810017930061361778638892),(650,262463238002884740209696759812),(654,32038969482772366670110724),(655,1787965337627713540),(668,6376087612),(669,12818325564),(670,14757823148216879308818),(673,1751958533525987372),(674,604183655912936430039433715860),(675,127008962699399),(677,753681),(678,544974042382540825),(680,7248248891),(682,50033617797149),(684,1035946126090641542),(685,31435871780660139377500169),(687,73752924452052736723288116),(689,5167644701),(695,1035941177349095574),(696,14832795804),(698,6308438033),(709,1098983872262209588),(710,6107619353),(724,15089756444153048276996),(733,1148544363515281623),(735,4021845122763840700453),(737,4021845122213212553269),(738,2150168177011034556032968567357472),(741,1044962122311327879),(747,2150158270771006118227532507660292),(750,1062977070777794724),(753,1071984270166614182),(755,14429765779),(761,69826102444097),(762,8486502191235264528531),(763,7969862725840342794376),(764,71335183677961896652873934),(765,869298643609600052),(766,4949442797770842810075053661675573),(771,148380394030805228115620728096892842737670),(784,1842030526073380910),(786,65894427121817113412665477),(788,69826102599746),(791,1144031961552691265),(793,468430992672677956),(794,4362584117),(797,66527634972742),(798,4685932398172464201781),(799,105015374389413),(800,5839167513),(801,50583239294981),(810,869292596161462434),(811,130307430383788),(815,1648378493358686254),(816,1648386740299874350),(818,136903425425432),(821,631416522428763731119649030182),(822,9408915964910768808070),(823,950365084558983220),(824,959348643239198744),(825,584377824726676274136057512110),(846,1130507421997170850),(854,16712114228),(856,16443547700),(857,16443416628),(859,65289927318511755197464628),(866,62870636581019528467644549),(869,9408938480159858057268),(870,8120721449),(871,139654822838458),(872,454900949786730537),(878,67077457584181),(881,38387490413870733156892716),(884,50581897388052),(885,69826371108911),(887,16846110911),(888,12885778485),(895,1751936540138848260),(897,38386789261939053112442908),(898,1787965337157812228),(899,75264192591709437846044764),(900,1751958533056086060),(901,1823994134176776196),(902,1842008532686258180),(904,454896551270432809),(905,906210194384796718875747663942),(906,4362559520),(907,3318031),(908,2150158273491089212371993492660246),(910,3252501),(912,3318037),(913,10219973647879052558402),(915,3219749),(916,3252517),(918,9408956492909435781240),(920,3252519),(922,3350823),(923,1769972931565568044),(924,1677901841),(925,1783483730447679532),(926,14352044320389790793794),(927,1819512527466643500),(928,1842030525603495980),(931,13429779179796848803884),(932,6174728217),(933,3350833),(934,14499618272979467206722),(936,6174548027),(937,8117526774614708133940),(938,2150158270771006118241827769647143),(940,3252549),(941,3318085),(943,6979977283),(944,3252551),(945,14942340130748496445506),(946,2150158270771006118239077379776518),(947,14610298737421724516418),(948,8117540287059971874949),(950,80273342496875),(951,7674768878700193783944),(952,1026900988382969956),(953,954843394345042004),(954,864771401797632064),(955,1143994578694602878),(957,1040437073750261812),(962,963850593599782998),(963,8523368657784918974599),(965,1035908187637710950),(966,684627416702812184),(967,9408969986661927780404),(969,85771571413020),(970,544994935452770340),(971,657604719426961424),(973,38387305941911552959955004),(975,16644571263),(976,1040437628338716822),(981,1144032512986611838),(985,1026939476591665204),(988,117108995465268),(990,7859114711802325475380),(991,69825968316486),(997,69825901322327),(1000,454900950122274857),(1001,110016271425549869557055508),(1003,32040002504942994856443936),(1012,98531217821735768159494153),(1015,57181383336013),(1017,6174498869),(1018,864776898885451829),(1019,3557007385),(1021,734156016614973540),(1022,864775251229179968),(1023,58279820959769),(1024,549493036447866899),(1027,463926291520200745),(1029,32947139744644019507281964),(1030,77077212210552893074104390),(1031,56823350899569048402034740),(1033,126455112474729),(1034,4464575992129231691817),(1035,67074571878445),(1036,7969952814325228617760),(1037,468429890140667909),(1039,55531511930965),(1041,103363288014900),(1044,69218973125751846554730556),(1050,171520758116787438012234715197076230316050),(1053,414377898519330841),(1054,1044961014946766885),(1055,3837377668281373466665),(1056,12751806599),(1057,869298093987987583),(1058,8523522114),(1059,8449599695888791928980),(1060,490925348289355796),(1061,134154512785531),(1062,69822545502228),(1063,14228357213),(1071,68916889154713392757547060),(1075,46733270949908),(1077,1117012568181407864),(1079,544758907138869153593524551812),(1081,1116976830361927800),(1082,549710364953614057675222622216),(1083,7969952812676565639318),(1084,8412102653913115992089),(1087,1116972980930379896),(1089,1031417233333706804),(1094,2190762707686417882119096800493612),(1100,959356335190163481),(1104,262470492037476332790977060868),(1105,81917978681369),(1109,7969952790685863182469),(1113,106114818867350),(1115,468400752277233669),(1117,56631157776466),(1118,382835107532316694),(1119,65289927088808932613865604),(1120,7969862720892540354612),(1121,134153036398644),(1122,8523595838),(1123,51682885672982),(1124,59379802611780),(1125,69825297276990),(1126,137455329755299),(1127,468430990658830343),(1128,463909249089871880),(1129,6308864032),(1130,66498963579883003948712076),(1131,1040450275608535175),(1132,8523579452),(1133,65289853040595266313822249),(1135,89618654371945),(1136,17614096554156082120668584334258864148),(1137,8523595823),(1138,11141300276),(1139,2150158273189152981948456065581074),(1140,11946606655),(1142,69823350931481),(1143,689132662241525788),(1144,2109623158496576760461501847879684),(1145,1044962120096358536),(1146,8523726871),(1147,262470492037476332793191841836),(1148,117108927528988),(1150,117110606028852),(1151,604183656060523895077528502404),(1152,84122774044758),(1153,1121523864994103449),(1154,3837386660635610390535),(1157,12751913107),(1158,125358352932996),(1159,105007722922016),(1160,136903425990740),(1161,134153036267572),(1163,8117414155484079988869),(1164,468429892288544820),(1166,140200551743650),(1167,1044941227764777096),(1168,1040494),(1169,8523571262),(1170,137999716352052),(1171,122105418783588138090831904),(1172,544991085953859592),(1174,3837386691973906481161),(1175,136901815468084),(1176,270233571774595084),(1177,1335446),(1178,262472003194750851079660224556),(1179,8187715613),(1181,136903559659584),(1182,140203236147375),(1183,136903425769556),(1184,954855486757838888),(1185,136903425425472),(1186,463918594938707993),(1187,7969714102104837128325),(1188,7822068051783042080809),(1189,4095636594410358423596),(1190,3837377660034230853670),(1191,1103499020385951876),(1193,274854729019115366590001463342),(1194,69823350923296),(1195,69824827506758),(1196,127006546477231),(1199,2150190453584585897409895756611588),(1200,9002970490152766119957),(1201,1958015),(1202,8523538497),(1203,6174416941),(1204,10939588632),(1205,136900204724276),(1206,55531511914578),(1207,69824827531334),(1210,1148515773058400406),(1211,8523579421),(1212,8523522077),(1213,712789),(1214,125905423990836),(1215,69825297096763),(1216,140203236565190),(1217,414377899324776473),(1218,69825162911797),(1219,630816),(1220,6308495377),(1221,1026926273861558336),(1222,77078171616901607065583668),(1223,1148555905367113890),(1224,35737685065760),(1225,1040437078246555688),(1226,963875883843239997),(1227,5838807065),(1228,3911101593082252460073),(1229,50581561843732),(1230,238708374114582547),(1231,83015275585544),(1232,29139205824517),(1233,454892702174330905),(1234,495453140528382039),(1235,1098981675117879348),(1236,414377898519330836),(1237,7969700589106730533009),(1238,55531511914516),(1239,6308978720),(1240,2751668244),(1241,67075779764269),(1242,8523579424),(1243,1026867997530464281),(1244,1098976177224319028),(1245,29139474259987),(1246,8523259933),(1247,7969952762092855926825),(1248,125358554259621),(1249,1121521665903853652),(1250,7084401000295847854108),(1251,14905446628855839596585),(1252,140200551743552),(1253,3837377681477190721577),(1254,56630687506451),(1255,85772108267607),(1256,69823350931488),(1257,139654687866944),(1258,851275997957562420),(1259,36573806527539157284364295),(1260,3959857188),(1261,1148544913942167758),(1262,986374640124461203),(1263,136902083592256),(1264,6174695484),(1265,207994783005536658841307095046),(1266,15905841212),(1267,59379802611732),(1268,119988322805678049364983829),(1269,50583239688252),(1270,2150183033198864486649485104529412),(1271,67073766473773),(1272,136904768684084),(1273,9187509969790390550692),(1274,1035913684323213340),(1275,116558702215201),(1276,105563585519641),(1277,91267988701235),(1279,554003234286264358),(1280,81915763957782),(1281,1783483730917580844),(1282,116556286443604),(1283,83019436843078),(1284,4464575992130506661895),(1285,1126034062429560979),(1286,69825163092000),(1287,7969952809927987896372),(1288,7859258839083149664308),(1289,7674624745370176069774),(1290,22542136057878),(1291,136904768676053),(1293,1040446),(1294,140200685781044),(1295,6174728257),(1296,604181237950603217833564741682),(1297,136904768659609),(1298,1121530463204860057),(1299,32039855025575894637199399),(1300,35737685082148),(1301,864776894657568821),(1302,14966030365),(1303,50582702825532),(1304,968391031027605556),(1305,8523579457),(1306,8523522113),(1307,1121530462063993001),(1308,73751559406502079957729332),(1309,81919790981197),(1310,119988322805678049364959236),(1311,9002984003701568995476),(1312,35737349365785),(1314,9150287691928849522753),(1315,50581091942429),(1316,14362632344),(1317,140200685781139),(1318,4058752127208035762198),(1319,139650863194285),(1320,106114147401768),(1321,117657945956485),(1322,66497856833787026402869393),(1323,16443228326),(1324,5839003677),(1325,292763116058705949),(1326,118761685827731),(1327,1117010915222388856),(1328,869298643609600157),(1329,13356122247),(1330,1148512473852330036),(1331,314470321470415540720478142508),(1332,468430992404308006),(1333,7933045790086401679392),(1336,3837377660034163744793),(1337,968391028141875336),(1338,73752444791660927054290996),(1339,14429741209),(1341,12818833502),(1342,801697365299544151),(1343,972865490711134341),(1344,29138736037893),(1346,9150287688079283757138),(1348,56631157776406),(1349,140200686010534),(1351,11745280052),(1352,8523538494),(1353,56630687973398),(1355,69520577224711166858862737),(1356,6912925721),(1357,124807187562548),(1358,124805576818740),(1359,1031422181135917108),(1361,57179168382993),(1362,2576168109073645551091334983024706),(1363,564567156693471044645457993780),(1364,1144019871287713966),(1365,959348643239198748),(1366,16040476847),(1367,12751790132),(1368,75263676010808986532610201),(1370,69825968529495),(1371,66497856833787026402918545),(1372,869299194304921745),(1373,1031427680103465012),(1375,56631627538470),(1376,9003002018649833971859),(1377,968358592548855860),(1378,89618654216292),(1379,8523726935),(1380,495453140528414807),(1381,486445941273698389),(1382,972895731307323527),(1383,8523726910),(1384,1031422181739896884),(1385,959364588171894836),(1386,69825901289497),(1387,770077),(1388,238713322386694149),(1389,1144039658134085701),(1390,1121513416210751540),(1392,1144039658134380649),(1393,1026937271394050132),(1394,468430990793498671),(1395,544991086423744564),(1396,7859209280796557885492),(1397,477901681171693786685643161652),(1399,125904350126132),(1400,126457864577158),(1401,454914143926263849),(1402,22541934731284),(1403,4949452701289053749914950640992326),(1404,66527232172084),(1405,13429680096205456506924),(1406,486445941139406884),(1407,1144048455838236724),(1408,454914145603788825),(1410,60480052568151),(1411,8449478078354129362996),(1412,4949492321115697447272464794386473),(1413,5608481308422950846488),(1415,6174760992),(1416,7121226928957875716148),(1417,6107603012),(1418,454892702644117512),(1419,6308929568),(1420,56630687997977),(1421,6107602976),(1422,46731391868947),(1423,14831829024),(1424,125906699231284),(1425,134151358545972),(1426,6420205617060791918644),(1427,707149264137011284),(1428,54432000286740),(1430,66498890031626630177390724),(1431,896305396557455412),(1433,959370086669557812),(1434,8523481113),(1435,14647097636780345917465),(1437,73751042726479547096080436),(1438,14942340133498080821314),(1439,5704908832),(1440,876604),(1442,140203236565158),(1444,64986994585562434018975796),(1445,876636),(1446,117108928356404),(1447,6174498845),(1448,69827176046639),(1449,1121523865933766809),(1450,5756068781163868618805),(1451,14832099388),(1452,1126034062429536308),(1453,81915763957768),(1454,140200685658164),(1455,468400752277356569),(1456,20251647521559262446026768),(1457,32038895664264827462058000),(1458,35737148137504),(1459,22542136057876),(1461,1044961020786016365),(1462,1026879545892315177),(1463,136904567349401),(1464,468422194566078471),(1465,136904567349461),(1467,468430992672219143),(1468,9371914347487110922366),(1469,3911124121526621863942),(1470,604180029024783576819063898120),(1471,486445391383175204),(1472,468430992672809039),(1473,486445941273698372),(1474,103910023536660),(1475,2150158270771006118244577152737324),(1476,1148536115432931481),(1477,9003002018100078477460),(1479,69825968332808),(1480,1148548762098712766),(1482,14610298740171308892226),(1483,544994935452770372),(1484,270245117720600596),(1485,972875386315767943),(1486,139652204585044),(1487,1148548761762906235),(1488,999917878962176153),(1490,1144020420103487504),(1491,47833118220313),(1492,238718270792998917),(1494,106113342095388),(1495,104465550336023),(1497,8523087901),(1498,269902968788186869195566759980),(1499,73753035317174658703458356),(1500,74961592143371466978656376),(1501,999917329072046230),(1502,752158315127275528),(1503,140202094542912),(1504,21103644601263457654040081686669410348),(1505,136352394887288),(1506,113261375807631),(1507,468429891281559557),(1508,62870636594536924620898437),(1509,105016044560416),(1511,15717068780756244143063044),(1512,1040413),(1513,38387195144353520189653036),(1514,116558702215185),(1515,17047478477),(1516,56631157776435),(1517,17593863946245),(1518,14942434715137905098818),(1519,57179772289032),(1520,55531914207237),(1521,55531041792017),(1522,427876601364160520),(1523,1040378796412575769),(1524,69824692879389),(1525,6308495389),(1526,134153036390452),(1527,116557896908881),(1528,71334740861516989099909253),(1529,6567612904024904024151),(1533,7010438345135252815959),(1534,15436906723),(1535,237585),(1536,8523726942),(1537,66498484090639526938181777),(1538,999917878961578119),(1540,1564799),(1541,57179168251921),(1542,43985767292960),(1543,21103644578973282912289126157457293337),(1544,14647012049694654382098),(1545,6308765725),(1546,35737148137497),(1547,1010191112280821755587106193452),(1548,3837386693622905561120),(1549,57181383442509),(1550,972895727280791687),(1551,50583239622676),(1552,69521204589670402033369222),(1554,647200),(1555,8486475169637499846790),(1556,468430992672677920),(1557,468430992672694351),(1558,6174670927),(1560,17047404639),(1562,1121514519011033236),(1563,972865490711117959),(1565,62870636653085369849487496),(1566,6308986959),(1567,6174728272),(1569,69827109380183),(1570,1062976521022120100),(1571,6493974569610265034833),(1572,5839126593),(1573,1099008066954502308),(1574,5903665252851260727429),(1576,972895731307823254),(1577,91816133959767),(1578,855781792648306775),(1582,2150168177918503742550628370685956),(1583,468429893161099300),(1587,544979540074897433),(1589,972895731307823239),(1590,6107619360),(1591,50581897322528),(1592,696387),(1593,47833118089224),(1595,5704925204),(1596,9003002018649834406021),(1597,9187469459386929922181),(1598,1148545463832068262),(1600,8523579471),(1601,977398225181523992),(1605,8523538499),(1606,5839020054),(1607,1040401),(1613,9408965508355497230498),(1615,119859586490514),(1616,972895731106570390),(1618,7674714813513627435144),(1620,9002984002601856114836),(1627,4362584112),(1629,8560050449808729710601),(1631,972895731106242695),(1634,5704810556),(1636,35738289143833),(1639,6979870728),(1640,8523374642),(1641,981897982155882520),(1642,9187469458837173674137),(1644,7563957791726800871560),(1649,29140413947945),(1650,9187514498681872752846),(1651,127558852722851),(1652,4362584124),(1653,97867676172351),(1654,140200685912214),(1659,67076383744045),(1664,770065),(1665,1121514519010779269),(1666,69824827506713),(1667,1148545463832297670),(1668,74961296977421648721526932),(1669,50581092057133),(1671,1338760365869130634451910846971913),(1672,139652943814862),(1673,69823350874141),(1675,6308929601),(1679,14026522656),(1681,35738154827801),(1682,105007723020320),(1684,1071984270166507670),(1685,8187977788),(1688,972895727750684820),(1690,118209446748295),(1691,4362584093),(1692,869287647754985608),(1693,468418346275381273),(1694,8523210791),(1697,2028404386586195586886435954900998),(1698,32038674249289998237229062),(1699,262470492037476332790507159556),(1700,122060287959187),(1701,59379735519302),(1703,118211661512857),(1704,122060220833945),(1706,8707908163811694452869),(1708,69824827506767),(1710,11990775497364351410180),(1711,14610298740171107565634),(1713,7248248883),(1714,5704687645),(1716,32039855016569794759639046),(1718,1035947774888738918),(1719,7248240693),(1723,57180980633668),(1724,131406002446473),(1729,118209446723737),(1730,972865490711109768),(1731,88859885128367218314510359),(1732,382835107062530056),(1735,59379802447925),(1737,972894631259168916),(1738,8523710556),(1739,1044962118284075095),(1740,35738289086489),(1742,14905446628856040955950),(1744,5903665252851260653701),(1745,50581561843748),(1747,14905541226988472623148),(1748,15053020596840021196866),(1753,468430992873914404),(1757,35738289045529),(1758,83020040822866),(1760,35738289135648),(1761,2150190453584401461496005454520324),(1762,46733606690841),(1763,56631157776469),(1766,1062977070777933987),(1769,2150158270771006118245676999983148),(1772,126457663250599),(1774,118478567708927282362253318),(1780,106115691282594),(1785,15235268774),(1786,10847153946333620658216),(1789,572024227247915055),(1791,57180846399558),(1796,118207835963539),(1797,97866602242142),(1803,69824827531296),(1804,572004987136647193),(1805,5839167520),(1809,428359293447726618612752400430),(1812,6174547985),(1813,7121298999746992775313),(1817,1010191112391524742975302721602),(1818,144297005627753966553838862871627854839831),(1820,1144050652847726657),(1821,896314193254432900),(1823,9150566957442246238328),(1827,57179302404104),(1829,46731190542358),(1830,127556302217379),(1831,1035933475532513344),(1832,9039904516195933970589),(1834,1144050652847546428),(1835,2576168108166656024956687278940204),(1838,391835709717291015),(1841,5792966772361092276360),(1842,1148545463832322223),(1843,117660629770304),(1844,468400752277372935),(1846,17593863929873),(1847,138001461330070),(1849,85772108046369),(1851,125355600846953),(1854,9371981942711529709673),(1855,126459139006569),(1857,1144040757646008425),(1859,8412372896833290051689),(1860,127558852305022),(1861,125355265302633),(1862,35735805788168),(1863,1324114368627269641),(1865,122105418783588687511167017),(1867,727940178934488086356751859717),(1868,66498779238544706290983045),(1869,67405252188283597323616392),(1871,31435797993665150559920133),(1874,32989308690452),(1876,292763115857379348),(1877,391850002898657289),(1879,3837283092687386517525),(1886,25388475337673277540712452),(1889,32038895664264827327799312),(1891,292763114783580168),(1892,8486367034859676237849),(1896,2150158270771006118245676664365097),(1897,15944596504584),(1898,571992889958408224),(1900,468430992874004512),(1902,139648446742561),(1903,105563585773601),(1904,12751101975),(1905,1335319),(1906,25388807397082652290990086),(1908,97926828761958442332684358),(1909,17614380562365638145103251665299488834),(1910,15089733919008555704326),(1912,56631157776409),(1913,1026926276277772352),(1914,1026906485068472348),(1915,1035911485299957784),(1917,9371617095063800545304),(1919,468412845562855429),(1920,554003234286264407),(1921,47830702170120),(1922,25388475337674377253666820),(1923,7822144653114787659792),(1926,8449581680390569492628),(1929,382835108136296470),(1930,427877702889340951),(1932,51133398310982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b3a0a8c04916f5 0x51429241918cba 0x1a2468541af89b2 0xfc23c8092861b) (w 0x161c07440938ae2 0x3445bd40e98afa 0x363c2e18cc487cb 0xcf2214c55d06f6)) (q (w 0x35dc61e444981c6 0xac10487250e7a 0x100c277828d06fe 0x2c4c2ae8429198a) (w 0x209437b88371cee 0x209c41986e114a2 0x20ac072882f1282 0x34c41c40a98152))) (q (q (w 0x1b5427740a98152 0x39630e8e6881a7 0x35b2104ca891135 0xcd222ac86b0052) (w 0x15c494445b842a 0x1644249404d809a 0x1f3a02bc3fb0cb6 0x18a2245c3bb1812)) (q (w 0x66c41f4493800a 0x12b600285f28337 0x131e24587bb0f92 0x2a2267c6170f89) (w 0xdb454d45719642 0xa1661282848b0b 0x163e3eb8c251269 0x34d42cac97b0f85)))) (q (q (q (w 0x125c3de8b0b0f82 0xc3c3d883bf0f6a 0xa142b0858e892f 0x7241e889c705ae) (w 0x33a424b83710152 0xe943e480051a6e 0x247414a848b0f76 0x18d426387cf0f6a)) (q (w 0xa1624587bb074a 0x16a224bc60d1595 0x131e222843f004a 0x10fc012804f179d) (w 0x15744f34025888a 0x18043368602809f 0x24e04981a08b53 0x21122d6cbbf1139))) (q (q (w 0x17060a585b7800a 0x474359842b11b1 0xf0c2d685c1110a 0x159442f87e08857) (w 0x22140c080990a9e 0x10ac1e185ad0b82 0x30142a085728857 0x4740a0817510ee)) (q (w 0x7bc51884790a52 0x150613780a888f3 0x2a22b9c3950669 0x85c05445c385fe) (w 0x1ebc5ff87ec8b93 0x2d3c15a8b628ba7 0x2c1c19c87ed0bf6 0x2be44b388a70d62))))) (q (q (q (q (w 0x22d441083130aba 0x18d61e187771122 0x15ca322c9691021 0xc4c19d4573822a) (w 0x286c31a464f8212 0x187458881f904a6 0x4240b588be84a7 0x2ccc04a80b504a6)) (q (w 0x8b41d283931046 0xddc6f483b90776 0x29dc187814311ca 0x239204ac06b0152) (w 0x10ac04a814100b6 0x5ae2588b7a812b 0x23ba129c3750f45 0x45408e884f145a))) (q (q (w 0x26b42588bb486eb 0x11ac15184eb098a 0x169c00289e70c6e 0x18d60718c1f0aee) (w 0x1ddc336c1431439 0xdd2350c1090232 0x474427814b0c6a 0x2cbc2604375822a)) (q (w 0x13060a0801901c6 0x52c00288450d41 0x3bea260c42b0982 0x23bc0a586f912ee) (w 0x130408a811d109e 0x286c448437586ea 0x50c1bb83bb074a 0x1344460831e8983)))) (q (q (q (w 0x130435981ef0a52 0x7845f785b083df 0x21142e9431f836e 0x50c0b781dd03c2) (w 0x2541ba81ef0df2 0x256215814b000a 0x7be45389790fc5 0x1ada1bacde906ed)) (q (w 0x11e608e852908f2 0x152a31ac66d0855 0x19b63b987970aba 0x2784453896d1121) (w 0x18b442786a191b2 0x116c48f857306da 0x116e0c08119042a 0x17bc5a7838914cd))) (q (q (w 0x229c44f84c507ee 0x13ac2778b290fc6 0x144c17b43f795ce 0xe241aa86490cba) (w 0x222418f8d95169e 0xfdc44887df110e 0x213c5a5814b000a 0x1a841b6833501c6)) (q (w 0x994313862d045a 0x213c31a82ff123e 0x7ba18fc0950302 0x7be42784c115ce) (w 0x10ac0c0831f042e 0x39fa18fc0950c6a 0x1824137821711e6 0x85e04a82ff063e)))))) (q (q (q (q (q (w 0x1dc4137cae70ee5 0x270409e81411692 0x7742b98abb02de 0x116c10b8115072a) (w 0x10ac04a81810c6a 0x2b8456d80ac827b 0x19b2056c9b51122 0x6dc0b380ad1106)) (q (w 0x23c044806b0302 0x6040f740ad8122 0x1dca0b3c1091106 0x6820f7c777108a) (w 0x1a0c23f86570902 0xa4c16885b1095e 0x5ec1f0820f04c6 0x220c0b383950ae6))) (q (q (w 0x7bc00e81091586 0x60417f814b000a 0x4f4056808f0112 0x59e31a842b012a) (w 0x741ca8aeb0ae5 0x140b381ef071a 0x2240c082ff0296 0x4f40568091011e)) (q (w 0x2242056c0950c6a 0x15741ca81dd1086 0x60417f80ad109e 0x2a3a04ac635012a) (w 0x20742fd80ad8286 0x11e40a9888e827b 0x1bec04a842b027a 0x38ec3378524812b)))) (q (q (q (w 0x5c0a5824d061e 0x1dca09ec141001e 0x1a7c19c415392f6 0x1acc57f41678d26) (w 0x141c2978165042f 0x7ba0b2c0950df2 0x283c61b81730276 0x1be40a5800502ca)) (q (w 0x244a0b2c335006e 0x5940bc852f0d66 0x59604a85070df6 0x2ccc4bd8bd50f45) (w 0x5940f081dd061e 0x1be44484165812a 0x153c162884e82f3 0x16441fd8af683df))) (q (q (w 0xb16332888e84c7 0x213c1b688d902f1 0x2544bd8165072a 0x4ac556834082f3) (w 0x1b6c01e86bd143a 0xb4618788d913c2 0x2ad417fc6f90079 0x204c16885650fca)) (q (w 0x137c1ca836d012a 0xe4c6f487b90302 0x5e45a685fb12b2 0x1faa168c30f02ca) (w 0x28720f7c56503de 0x1a1c35f88b91b7a 0x7bc1b686db012a 0xe540bc818105a2))))) (q (q (q (q (w 0x256437d88ad02ca 0x5940bc8b4d0bf6 0x7b20b2c2d1061e 0x22420bcc16516ba) (w 0x141e18179030e 0x47444588ef0296 0x14120bcc09502ca 0x47408a80e3109e)) (q (w 0x25604a817902ca 0xd92044c0890151 0x18c40544165861e 0xe1c2b286de82f3) (w 0x50465f85f68303 0x29cc0a58645117e 0x7be53b88be8283 0x29cc0f787870281))) (q (q (w 0x9ae13580a88283 0xaca168c14314c9 0x3a3c12c431f85f2 0x219a1a0c201129a) (w 0xac78240f381e6 0x4ec0a9890086ab 0x19242368b9682a7 0xe2620c826286cb)) (q (w 0x3be5b380ef0a39 0x26da1fbc9650f09 0x32ec220442b900e 0x105c3cb854d0152) (w 0xfd41f986031816 0x116e1f681f3049e 0x29c43e882a316c5 0x20fc27a85cd13b2)))) (q (q (q (w 0x2a44db8c0b0402 0xfd43b6845b0c4e 0x11e61f68e8b0ee2 0x24940e6806b16b5) (w 0x1acc46688f91a72 0x840ef80c288ff 0xa24127847f0fee 0x114423e84d107da)) (q (w 0x14e44d740c38602 0xb843a2874d0513 0x75c60c828f07a6 0x11fc061877488ff) (w 0x10541f683e30eda 0x2e0c3248db30542 0x104c2da8633121a 0x1e2c1fa8c0b0f2e))) (q (q (w 0x1e2c21580a90ee2 0xfb41fa8e8b08f2 0x28da061c7850ee2 0x10ac05442a18d56) (w 0x1e2c3b883f50542 0x30c40e84150052 0x2a2061c3ed0f0a 0x189c72642a18542)) (q (w 0x7ba215c645049a 0x30c3da81ef8a52 0x30e20a83ed0f0a 0x104c551835f0f2d) (w 0x77426f8b2706da 0x186441f83870042 0xfd43b8842b0152 0x105437d887f169a))))))) (q (q (q (q (q (q (w 0x10561f6824d0f6a 0x30c2838a4907d9 0x3172061c4150296 0x4cc2c1858d17b6) (w 0x3c43ba44158386 0x18740548083051e 0x3734323824f03e6 0x11e630480c307da)) (q (w 0x2a423fc67d13e5 0x2074014878b0c2a 0xfb40f98dcd08f2 0x11e612780c30c12) (w 0x1dcc2ae86bf0e0d 0x12061f9824f0186 0x176c27780f90d61 0x2a42158d950c8e))) (q (q (w 0x1574240887f0c3a 0xfb41fa84790ee6 0xfcc12780c30c12 0x30c2de87fa88f3) (w 0x2082240c3ed08f2 0x207423c84c18dee 0x11fa23cc3ed0902 0x1aa42ed83ed03e6)) (q (w 0x93c1f980c30c56 0x1fe40ce84c088ff 0x16f41f1876d0df6 0xfb4014878b0c8a) (w 0xa0c23f80a90186 0xfb406186a90df6 0x18ac35483a30822 0x11220cec0c307da)))) (q (q (q (w 0x157466284ef06da 0x3e462586448747 0x23241d184ef0c8e 0x24a1d1c1f50aba) (w 0x843da81dd007e 0xe1c07180f90eea 0x3314277836d06f6 0x1dcc2ae83a30d62)) (q (w 0xfb4061824f07ea 0x2406784c68747 0x154c552831d089e 0x191c6ca80830ac2) (w 0x2b1462286bf0922 0x1ed44b48645169a 0x187c22d40098b7a 0x67443f80c308f2))) (q (q (w 0x12ac467870c8823 0x1d9c19e80e701ea 0x15842a9836d089e 0x1afc1828d950106) (w 0x1be43ba444981c6 0xe8c1f6828f08b7 0x16945bb815888ff 0x1d9c263870d0956)) (q (w 0x18cc2b08553089e 0x11fc36c86850dbe 0x112441080e701ea 0x24208878b0c8e) (w 0x11e406183a30d5e 0xf8c1fa824f03ea 0x2a2224c3ed0eda 0x348c4e3848192fa))))) (q (q (q (q (w 0x18cc1ca87630ff2 0x15842a986850042 0x1b7c2a886d90aca 0x191c224833d06da) (w 0x1e2c07186af03ea 0x11e41d180090822 0xfd412783ed0186 0x2262224c76d07c6)) (q (w 0xe5409587f919d6 0x15942d28021142a 0xfb41d181f303ea 0x212c36d44c18152) (w 0x93c19e836d0982 0x30c1f686af03ea 0x1d1a0fac3a309a2 0x113c2a986c119ee))) (q (q (w 0x39c07a870d0efe 0x106c21084b503ea 0x25142a68d3b0f0a 0x11246e6862d0152) (w 0x38c00484110f16 0x93c1fa83e30eda 0x16f40ce887f0746 0x2623c83ed0186)) (q (w 0x11ac3168d3b0151 0x365432384b31b9a 0xe1423f83730eee 0x16f41f1876d1336) (w 0x11e406183ed0746 0x16945b3419d87ea 0x169422244499a76 0xc04134806b02b6)))) (q (q (q (w 0x67422480a90c5a 0x302c3cb81f3049e 0xfd423c80c307da 0x9a62b288f8833b) (w 0x1fe4323828f0dbd 0x7cc31680f10bb6 0x2aac0fa40f18d5e 0x34ec5b38785039a)) (q (w 0x9a407880a9128a 0xfcc208878b033a 0xe8c23c824f07ea 0x1fa2078c0c307da) (w 0x111421f82410ec2 0x154c55288f70ece 0x191c6ca8d6f0ac2 0x2a435f884d0922))) (q (q (w 0x10ac5a68ac5188a 0x3c43da89690c8a 0xfd41f1876d0012 0xe8c2de8479049e) (w 0x8ea004c0c307da 0xa467240c39556 0x676359828281e3 0x31320fac1db05b5)) (q (w 0x484312423b83b6 0xa0e228831884d3 0xcca019c6b10065 0x12f43b7428f8d66) (w 0xc6630d8a7085b7 0x17d2199c30f0ca9 0x18dc40543a389b2 0x10463588bb687db)))))) (q (q (q (q (q (w 0x2d22215c37b1675 0x1a642fe44458012 0x114631c89528893 0xcb223cc6371769) (w 0xaf41a9432d813a 0x11fe3fb84be86a7 0x37ea259c60b0e25 0x108c02b44bf8d7e)) (q (w 0xfe630b83f880af 0x1232211c5b513ad 0x24cc4ba444d889a 0x26e434e8166891b) (w 0x2a20b3c69f0d26 0xbd405442f185e2 0x83e10780a885eb 0x2a2172c2e50151))) (q (q (w 0x18b405442fd85fa 0x131e31180a88983 0x2a227ac6270151 0x96c05443018602) (w 0xba617480a884b7 0x2a2173c2e70151 0x23c05440918122 0x23604680a8811f)) (q (w 0x2a2043c0870151 0x8dc0544215842a 0x8e611c80a8846f 0x2a211fc23f0151) (w 0x86405442138426 0x97612e80a88433 0x2a211ec23d0151 0x994054426784ce)))) (q (q (q (w 0x2a613680a884cb 0x89a124c24b0491 0x92c11142278496 0x25e12580968447) (w 0x20d2125c9c905bd 0xbbc290426d8c72 0xfc41f788bf0f1a 0xbbe480853485bf)) (q (w 0x1672282c35d06ed 0x1dd422c845f0df2 0xbbc29285771a2e 0xb7c28383f107de) (w 0xb7e260862b0ee6 0x1414010812b1da5 0x15643c6808104f6 0xbbe26082df0c3e))) (q (q (w 0x14945c58577163d 0x5645b3812b01c6 0x2417787750392 0x20435783f107de) (w 0xb7c2ac878d0982 0x2b6428e42ef8c3e 0xe140bf80828a27 0x15462a98b0e8a3b)) (q (w 0x2f7c612851f0ece 0xbbc0e18ad902b2 0x1db42ac878d0102 0x187c260860907c6) (w 0x17242ef42df85be 0x3a42d542ef8d62 0x26043c585b1096a 0xf8c3b68a330eee))))) (q (q (q (q (w 0x15ce22281c907de 0x137412a822d0665 0xfcc35885df03f2 0x1e3404082df0012) (w 0x15ce2b98775012a 0x1d52156c2ad0445 0x20ec2b385570836 0xd5c4ec8b5f04aa)) (q (w 0x17e425781f90ee6 0xbe432986730bba 0xf8c3b68281052a 0x2042f2845908be) (w 0x23d21abc3f30012 0x159c2ab8d8914ce 0x20c3b98d6f070a 0x1ddc35786471b2a))) (q (q (w 0x88c37c85df0bba 0x15cc1f1808106ae 0x88e1f9800905be 0x1dcc3148b890eed) (w 0xf8c3b686990d5e 0x1762111c2230f1a 0x1dd2156c5df055a 0x1abc3b9822309ce)) (q (w 0x2416f8573055a 0x258c3bb422387e6 0x88c3c589810bfe 0x88e16f83ef07e6) (w 0x1e2c1abc23f0c05 0xb7c1f783f30aaf 0x16362c486e48ae7 0x16461f1876d0c51)))) (q (q (q (w 0x20c6ca83850dc5 0x16443b985f90c8e 0x116422f83e30762 0xfcc00482df05de) (w 0x286c49082230ae6 0x16462e180a88ae7 0x14a43b98d1708b5 0x4b425545a58aee)) (q (w 0x140c071815b02aa 0x234c2a785530ece 0x14d43578c250b56 0x21fa2e6c1c30d6a) (w 0xf8c3b685cd0dee 0x1dca2e6c78d0012 0x55445e80e31e1a 0xfc42e685210256))) (q (q (w 0x2416f82ef07de 0x14863c681c307e6 0x1dd433a8b9f0db9 0x191c32981f70df2) (w 0x14843b985770bf2 0x1db42b987770ffe 0xb7c177845908be 0x15ce3c683f30012)) (q (w 0x3c409588bd0ee5 0x11641f883ef0a4a 0x15dc290859c81e3 0x70c2b9887f01e2) (w 0xbbc22c845f0f1a 0x14861f9800905be 0x1ddc0a185a50a49 0x22fc29487730c52)))))))) (q (q (q (q (q (q (q (w 0xfc41f783e30eda 0x88e11185208ae7 0x88c30e86110aad 0x148616f83ef07e6) (w 0xbbc07886f70b39 0x1e3411181c30c2a 0x114c22c845f08aa 0x2416f887f07e6)) (q (w 0x3c616f887f16a6 0x1482111c1c70b55 0xd42078c0f10ae6 0x8f43ba42df8cba) (w 0x13f40b1834886a3 0x28a46d183070a9e 0xdec0db83cd074a 0x2afc260877082c7))) (q (q (w 0x14a40b687850a82 0x1d043608e328a43 0x1b6c36f82790c92 0x1e142a787710ea2) (w 0x148445f84fd1052 0xb5415c816303f2 0x6dc4c883cd037e 0x1db4116814b000a)) (q (w 0x1e2c1bd800903e6 0x177a0b1c23d047e 0x99a290c4c10d5e 0x7c40f9864509ea) (w 0x37a405541f38296 0x167429240ab83ba 0x25ec3c2890105a2 0x8ac18787bd0ee6)))) (q (q (q (w 0x116422f83ef07e2 0x317a2abc23703e2 0x1dcc2da81f90c22 0x169655f87848ae7) (w 0x1dc42b9887f1206 0x97411681f107de 0x6822b9c23f0f16 0x21fc6d1854f02c6)) (q (w 0xdec2b98a23022e 0x155c154820f0556 0x368a0b1c25d03f2 0x58c1bd80210aca) (w 0xbfa0b1c20f03f2 0x137c29487851886 0xaa445f85a48553 0x7c43b881630eea))) (q (q (w 0x28c42d24163845a 0x1dc400481630456 0x8fc3c54163845a 0xbfa154c21302c6) (w 0x2ac01083870106 0xbbc32384db0eea 0x8dc3c581630bf2 0x7e41f982a9047e)) (q (w 0x96c26f845908be 0x2ae00481f104ba 0x240558ab110fd 0x7c422f845307e2) (w 0x245088a0c8157 0x3a320b1c1f107e2 0x140c3b380e30956 0x2b1c2a785610cb6))))) (q (q (q (q (w 0x31b40b189bb141a 0x1bdc3ba877703ae 0xf8c50b87850df6 0xfc40fc80090eda) (w 0x114c22c845f08aa 0x21fc0bc86ab03e2 0x25414f8cd282c7 0x96e3bb86fd0b02)) (q (w 0x284437c8a1f0ee9 0x96c00481f107e2 0x116422f84530eda 0x240f883f11422) (w 0x1ddc2c4829e84b7 0x31bc2c7425d8eda 0x16c415a84b50ea2 0x1dd436581d70526))) (q (q (w 0x26dc107825d0df2 0x1e140788a3119a6 0xf8c3598a1104b6 0xfc41f980090eda) (w 0x7c422c845f08a6 0xc8c369880084b7 0x1e1455f8dc312be 0x1e544ec864b0ab2)) (q (w 0x1db41f1820117c2 0x116a12ec5b50bca 0x166c16942a986f6 0xaa437c87750a76) (w 0x2c1455f8659045a 0x116422f85590f0a 0x159475e42d38bca 0x1dd450f878485ff)))) (q (q (q (w 0x284404a84539462 0xb4e1f8800905a6 0x7dc36c82b10699 0x17e405582130c8e) (w 0xfcc00484c10a42 0x368c4b0832a8563 0x7e433d85e088ab 0x107415882ad08aa)) (q (w 0x1dc42ac86af0f0a 0xfcc00482d30552 0x116422f83f10bca 0x1dc2154c14b12d2) (w 0x2428186af04ba 0x45c0a5896907e2 0x96403f879684bb 0xe941f082d50606))) (q (q (w 0x80416f88f71246 0x1db41f185b506ca 0x1fe35f8613060a 0x1dc40788ab50f09) (w 0xdcc3ba81dd00fe 0x1b6c67b836d06f6 0x26f4010825d0a9e 0x1afc0a589690c26)) (q (w 0x65a03fc2a90eee 0x1b7c1b683e1193e 0x45c0ee85030a9e 0x24405381810042) (w 0x136c3ba85c30152 0x191c32883f108be 0x7c40fc80ab0426 0x1abc26085210bb2)))))) (q (q (q (q (q (w 0x1e2a053c3f30012 0xfbc1f982d31a0e 0x17fc32c858c8157 0x65e35f83ef07e6) (w 0x1ddc62185590f09 0x29c3b8878b05a6 0x2ac0cb877684bb 0x29c3b8825d09ea)) (q (w 0x9342e181f2814f 0x29e05380ab8296 0xbfa0cbc1ef0f09 0x1a3c185802d08ae) (w 0x1c4441f8af30656 0x7be26f814b0402 0x191c6c78961085d 0x1abc22a81f90bc2))) (q (q (w 0xdec1f881ef0ee2 0xfcc0048775049a 0x65c053861d0296 0x153c3448a2083e7) (w 0x178432386df0db2 0x976357845503f2 0xab430f807f0f15 0x29c1f980090d5e)) (q (w 0x1fe03f80a68553 0x1142158c6f90eed 0xb4e57e86491902 0x252c36a84251ab1) (w 0x904563844d05a6 0x27641c2807f0562 0x18743b683e303de 0x1dc410081f3032e)))) (q (q (q (w 0x2cca03fc0a70552 0x153c22940a7861e 0x25412683f10ea6 0x1fe004807f0296) (w 0x9ba0cbc4c105dd 0xfcc0cb877100fe 0x1fc3b9855d0012 0x404391802483df)) (q (w 0x331410180cf0702 0xa3424c89ad12da 0x96201855d07fa 0x1dcc3b683e30c32) (w 0x1dd40f7814b00fe 0x25ec3c240cf812a 0x33c3b880f10203 0x1dcc0a58095049a))) (q (q (w 0x2dac6ca40cf80fe 0x25a43228ac50c3e 0x25ec3c280f103e2 0x1dcc0a580090aba) (w 0x66a0f7c77100fe 0x80430c877307fa 0x66e03f81ef019e 0xa3466283211359)) (q (w 0x185c0f7c3fd0aba 0x3c4101c77103e7 0x1fc3b98101049b 0x1fe0cd80ab019e) (w 0x25bc067c6f70eed 0x14b43c28773083a 0x21fc014878b0a56 0x22fc1fb419b80fe))))) (q (q (q (q (w 0x66c0a580290c8a 0x1fc43f86fb0eea 0x1fe03f887f019e 0x33e03f839b0f19) (w 0x1fc3c68ee31e25 0x33e067877101e2 0x13a0cdc9e50bb9 0x7c42ee864701f2)) (q (w 0x33c260800901e2 0x17fa067c07f0f1a 0xfcc3318e8907de 0x34c1ac426f8eee) (w 0x34e07c83fd092e 0x1e32101c0cf0405 0xa43c5807f01a6 0x80c43f80cf0ee2))) (q (q (w 0x33c1508772819f 0x3a3437d877481a7 0x30d407180d30102 0x1dcc03f878d0012) (w 0x14c20240d3819e 0x268c18c8b1513b2 0x1e2a101c0810402 0xc8430f825512be)) (q (w 0x974156838506e6 0x39c10187710d5e 0xf8c0408b67142a 0x13441f980090eda) (w 0x33c3b9861d15b2 0x1fc3c680d310fe 0x1db41f188a08407 0x110a12ec07f0f1a)))) (q (q (q (w 0xa2412e84b1181a 0x56c0ac8bdf0642 0x1e34069887f0c2e 0xf72146c20700fe) (w 0x39c19084ab0512 0x1fc3c6876d07c6 0xb4e2be825c8553 0xb4c2d5855304b9)) (q (w 0xb4e03f878d02aa 0xa3410382a9184a 0x1a3436a85c6840f 0xf72146c3270656) (w 0xa3407388750956 0x16c42d785530aee 0x1dcc268876d07c6 0x185c4c38207019e))) (q (q (w 0x34c43f807f0f1a 0x12ac12e81588553 0x1d9c12ec0f501ce 0x1db41f18553051a) (w 0x1e3430b8987040e 0x12c4069887f00fe 0x9743c642078552 0x1db41f1876700fe)) (q (w 0x97440d82d284bb 0x12c410385ab0afa 0x21fc30b89870552 0x7c4078420781a6) (w 0x80c10387710a42 0x33c3b983f30012 0x95405d8ec2819f 0x70c06740bb84b2))))))) (q (q (q (q (q (q (w 0x9ba067c07f0f1a 0x1d243c641f189ea 0x80e067878500fe 0x81e20a81c31849) (w 0x1db41f182030ac2 0x33c3c2807f0f1a 0x97624382068407 0x207c3b8862b13e1)) (q (w 0x141c101807f0a62 0x58a137c55d09be 0xd1c145892f0492 0x1a9c37786cf06c2) (w 0x1bdc0ce83f108be 0x9bc3b9830f0df6 0xa403f878d07e6 0x58e101887f0d5a))) (q (q (w 0x1dd43bb84451465 0x1e1410186fb0dee 0xb320b1c87f02c6 0x6762d884890a72) (w 0xdb41c080c30671 0x80c18787730d66 0xfcc5ac86bd0db6 0x134410186b3088a)) (q (w 0xb1c158426f8ee6 0x80c222807f0f1a 0x2462137c26f0eea 0x1dc4743828b87fa) (w 0x80c1f98009032e 0x2e12146c26f02c6 0x2c8c5f682a981c6 0xa344db86b101e2)))) (q (q (q (w 0x1e3410184450a0e 0x404078c26f00fe 0x9be30b81628203 0xfcc1ab8ce707dd) (w 0x1e22146c4f501e2 0x11ec25984c902d2 0x2ad40b4c9cd083a 0x2f1c2ad84431856)) (q (w 0x16d41f1841d1836 0x1e34137828d0f16 0x58c078878500fe 0x2874639877484df) (w 0x3c43c282030292 0x1e34040807f0f1a 0x1ddc3b8826f00fe 0x38c0958afe851b))) (q (q (w 0x1dcc3598b6702b2 0x20437082030202 0xac603f878d04de 0x29242fd825b066d) (w 0xac40e4877512b2 0x3c40b186b500fe 0xc3c08087730d66 0x2f846a3425b8406)) (q (w 0x28244e680570f96 0xfe412d878b0b6a 0x1db41f1828d0102 0x3c43c2807f0f1a) (w 0x96e3b8826f02c6 0x39745b389e302b1 0x72e04081c90396 0x1dd413d8f030041))))) (q (q (q (q (w 0x251422184670396 0xf8c06b878b083a 0x1dcc30e80810b7a 0x80c12d81970202) (w 0x1fc3c6800907e6 0x260b180f10f0a 0xdc010c5e701e1 0x860478020806f)) (q (w 0x22078c36d0565 0x1bec42d4197847a 0x13944d441cb8052 0x96e100881509c2) (w 0x9be17a82e90525 0x52c6418429111d 0xac6778889a851b 0x134420581210a05))) (q (q (w 0xbbe11f8a8a85a7 0x2217fc0831139 0x36140bb8319827e 0xa4c0bd800886b3) (w 0x87a123c245048e 0x224004421f847e 0x1e474b436186b2 0xd9639881370002)) (q (w 0x2764192802b0415 0x1c9c39b83730612 0x364083800887bb 0x77406ccd3114fe) (w 0x32fc61343e38286 0xfbe0a1834d1a9e 0xd321f8c3af0c79 0x15ba1f9c23d028e)))) (q (q (q (w 0xfde2688c511942 0x100e09f813b0011 0x13f2070c17b01c1 0xfda0bdc56d0812) (w 0x2e6c0b143f78286 0x22aa202c6a509aa 0xc042a04409811e 0x4fc11e8cec8817)) (q (w 0x10966108c50882b 0x502207c40f147d 0x506268800f183a 0x9ba222c94f09f9) (w 0x11366c180a9062a 0x240c229c4a11bb1 0x11560148ba11b06 0x116608c82150669))) (q (q (w 0x4743dc84050a11 0x58a202c9f10d5a 0x25aa22dce3b18d6 0x109222fc1251a06) (w 0x8fc010442589a2 0xd2416482488913 0xb2618b81450bce 0x2a224bcaef0809)) (q (w 0x12661a6834b0c7e 0xc541a682370525 0x37d226ac975123a 0x1efc22787350b26) (w 0x86400444e18f96 0x140e048816e89cb 0x2a611f84f50151 0x3a92284c6191299)))))) (q (q (q (q (q (w 0x4ec525452186e6 0x22ec0d58f148a63 0x11c41f645399526 0x155e34286d88a77) (w 0x99a24cc49904d5 0x6422b7c347054e 0x8142e34191875a 0x8dc19942058c96)) (q (w 0x148a199c3930bf6 0xe4e2198bbb0a6a 0x16c149820f0a81 0x83c13342398472) (w 0x29742298d48875b 0x5b401080090867 0x17720b6c089011e 0x9e2229c4c10b92))) (q (q (w 0x18cc07b804d0842 0x262c42c85b50fde 0x5a2026c61110ba 0x306c5e3844305e6) (w 0x16d4308841d0ab6 0x118c328845281ef 0x8e611c826682d3 0x7c00d80150011)) (q (w 0x13245d48c5c802b 0x99200dc8bb0d1e 0x23c101401f9082 0x148e18b84538112) (w 0x156e09d81090b15 0xd861878a7506c1 0x162c4728119032d 0x85419d41198ab6)))) (q (q (q (w 0x8f40438264832f 0x222402a87c6810f 0x51c472457390e2 0x24461d458d847a) (w 0x171e73388548b4b 0x15742e6c19d0b55 0x17660a5800506f6 0x15c41078b250fc5)) (q (w 0xa2c05582d1015a 0x2440ed83588157 0x2ac3d2852f132a 0xdb41c084591c52) (w 0x17642ae85ab033a 0x25ec0a580050d6a 0x5741b040ab8392 0x120408c855b02c2))) (q (q (w 0x1824273415d8d62 0x2ac73f815d02c3 0xcd41fa84d28157 0x67626085c90822) (w 0x25ec13e80e90ae5 0x31c42ae85ab086a 0x38c04940e98392 0xfc66284ef06da)) (q (w 0x3a2049c55d07ea 0x58473f40ab8156 0xae41ad83ec81d3 0xf4c0c5829b08e6) (w 0x13c4fa8931079a 0xdb411b80e313aa 0xc3c2b8856f0902 0x172430b86090392))))) (q (q (q (q (w 0x1b8446f855d1cfe 0x163a055c0ab01d2 0x3a61e682b90e2a 0x21944458991130e) (w 0x50c26a829506f6 0x29aa0b0c1c9100a 0x1a5c5928279109e 0x221c08c820f045a)) (q (w 0xb4405681c911ca 0x466402815d0286 0x8e42a0808f0011 0x454592839105d2) (w 0x1724358864f0982 0x213c06e85cc8317 0x58408c40dd90ca 0x223208cc0ab1112))) (q (q (w 0x31b423d816188f2 0x6fc4c3805103fa 0x222c0e48611083a 0x160c53e423990ca) (w 0x8e40ae830f110e 0x22243708119110a 0xc472341198156 0x1ce403e85770256)) (q (w 0x3b641ee40318aea 0xae417087450e9a 0x36644c881bf0512 0xf4a0aec1d706f6) (w 0x163c1bf82398906 0x1c5444385b51832 0x222c2c680c30902 0x574308898710ca)))) (q (q (q (w 0x261c06e81850062 0x1ad429a88651116 0x184408c87c103ae 0x3ba2018c0ab1112) (w 0x1d644d282cd0b3e 0x113c3b3826d0c42 0x7f44c38c6d08f6 0x221420e89cd00a2)) (q (w 0x4643e081d70062 0x222c43288890c22 0x1352018c6e10156 0x1fe40a185410426) (w 0x12e43ce83010122 0x2164260855d0b62 0xaca055c61103de 0x177401f8093073a))) (q (q (w 0x130417a86530426 0x1fe40a184d4807f 0x5762588c2c8233 0x2ac0db803f0231) (w 0x18442e381ef10b2 0xfe018885510b6 0x38c021858510cd 0x1ac40c5819d0fb2)) (q (w 0x2be442c84c10b92 0xc442a87f9007e 0x13c41e84ee807f 0x10e2ae80f91076) (w 0x15742b882a90339 0x1eec02684c10086 0x215442d855d007e 0x9fc1da40318062))))))))) (q (q (q (q (q (q (q (q (w 0x10e0618334807f 0x3682026c2c11a89 0x2ae0a180cf08a6 0x2ca42588b810b4d) (w 0xc637c80308187 0x33e29083ed085d 0xfb4394820b09b5 0x3d40df87151406)) (q (w 0x1d1417084b7019e 0x348c1e682b907ba 0x33e1bd81d7037e 0x21543ef81d101b9) (w 0xf341798b8681bb 0x6fc4c889af0e2a 0x160c0e48c4911a6 0x4661bd88651116))) (q (q (w 0x312450f846907fd 0x9fe1c080f2833b 0x7400980190201 0xa2e2b082cc8203) (w 0x99214dc1d10aa9 0x38aa154c345054e 0x35943d842b385fa 0xc947708154859b)) (q (w 0x70c46983fe85d3 0xd163e0888b0b06 0x2162080c1011009 0x122424c435983de) (w 0x16e42e5823f0286 0x178c6c1435b898e 0x146c1a74361847e 0x31f430085e31722)))) (q (q (q (w 0x8fc1b082850723 0x371401884f50cc6 0xc44c98b4486c3 0xe740f98858873b) (w 0x9bc05441f386c2 0xd1c09d83bd08a6 0x13d411f85e31a52 0x37142ca83618cc6)) (q (w 0x171c0f980310202 0x1a8c1ab41f383e6 0x19c2d4439d85de 0x8fc1dd834d073a) (w 0x7ca033c2ef0d46 0xfd446441f38df2 0x1ac42ed85df0c8e 0x230a177c5b90b92))) (q (q (w 0x7c434a82150ade 0x8fc2f3858d0c02 0x1b8433184f5061e 0x7c60f980310202) (w 0x224a177c4c705dd 0x15741778a1f15f2 0x7c60f8803103e6 0x7c406b8af910b1)) (q (w 0x7c637c81f30062 0x1c5461282891ba5 0xdec0df89871b32 0x4041b087c103ae) (w 0x1be442a88651116 0xeb20f8c1f10062 0xd1c1de891d04de 0x7ce27a830f047e))))) (q (q (q (q (w 0x7c6080803103e2 0xa261e88e930799 0xf5a177c23101c9 0x76c601439d8392) (w 0xdcc3618d2a875b 0x50c4878348876b 0x4f21dec30f0392 0x6f412487d9022a)) (q (w 0x254056814311ca 0x1ac414b855e87af 0xffe45b8642852f 0x163a037c06f0e09) (w 0x121c2134411930e 0x143c01186870996 0x4ac216833f0a16 0x30943b1433f9116))) (q (q (w 0x1442213cb1b086a 0x9e0ff80ff004e 0x2cf2216c61d03e1 0x31c421a8d170aa2) (w 0x7241e9837f0e7e 0xe9c1d58a1f04fa 0xdfc1ce442f8aba 0xe7637c885a86ff)) (q (w 0x11bc0fd815d08f1 0x331412f86df1b46 0x3946b4425f8aba 0x31dc27784c502ba) (w 0xfc15f82510642 0x1412f838506e6 0x11a62ae80ed0ffe 0x276415f8385007d)))) (q (q (q (w 0x11a4100894d15e6 0x7c4370861d0aba 0x2e5201fc50704fa 0x2cdc58b84350aa2) (w 0xdda234cc710386 0x1be43dd846f8286 0x141c13e81f108d2 0xfe1d2803f08e7)) (q (w 0x253412c82bf1d1d 0x10bc01f42598402 0x231c0d28b16807f 0x10bc01f8bbf0b06) (w 0x157457d8cc4807f 0x15743e9804e857f 0x10be01f8cb6809f 0x13ac277868b1259))) (q (q (w 0x94412b866b0642 0x3b401383b512be 0x9f40f884730aba 0x2c22241c85112f6) (w 0x1b5c30f8b450c8e 0x11cc2ae81f106b2 0x2dc5c886930d7a 0x10bc241885b0cc6)) (q (w 0x10f427744838df2 0x94412b825f0642 0x9c1da895f0a12 0x392262c55d01da) (w 0x305c5a2870d045a 0x7bc1ff815d06b2 0x3b42d384c510b6 0x7c4428855d08e6)))))) (q (q (q (q (q (w 0x15dc217897b04fa 0x165c2cc801508ca 0x13141ce43ff8906 0xffa241c1f103d6) (w 0x194c07843ff8df2 0xbec42c825f03f2 0x1e742848251013e 0x9c1da81c712be)) (q (w 0x31c442d84830b62 0x35943ec855d01da 0xc845bd402783e2 0x97c116825101ca) (w 0xd640f7815d168a 0x9f4080891d004e 0x7c4638855d12f6 0x3960398d68804f))) (q (q (w 0x5aa013c3bb004d 0x12409e85b101c6 0x25ec13e83d70492 0x2462078c14311ca) (w 0x3c406b88591316 0x7c41df8469050a 0x3c62ae897b04fa 0x32dc37980270df2)) (q (w 0x2efa013c3ff007e 0x25ec01f8027196e 0x15741c28da2804f 0x11cc01fc1f103f6) (w 0x9c217897b177e 0xeec37980f0827b 0x9c01f813d01e3 0x9e4bd842f177e)))) (q (q (q (w 0xfe36d82a30dad 0x1dea09ec6f90f75 0x10b4013416b8df2 0x92604a87c4804f) (w 0x7ac0e484270511 0x16c42588c1684bf 0x1de415f83c7086a 0x15743a887090e82)) (q (w 0xb5c16e828998e2 0x25ec13e802703e2 0x1b412a42a38b7a 0xc84068839d12be) (w 0x1de402782bf01fe 0x7ac39d870916c6 0x1fcc013896701da 0xe72027c55d03e2))) (q (q (w 0x1b62ae86db13fe 0x13a4190843704a9 0x17bc023868b18ee 0xe7415e82b70aba) (w 0x13c15b82bd00da 0x7c44bd827d004e 0xa8c2de8473008f 0xa8c2de804701e2)) (q (w 0xa242148024809f 0x25ec13e887918e2 0x7c4036c2dd05ae 0x1a42027c04f004e) (w 0xc741ce85b504b6 0x2bf46d189a90da6 0x15740f880470402 0x3460788472808f))))) (q (q (q (q (w 0x92023c04f008e 0xa242de842910f2 0x2efc43482d705ba 0x7c44bd827d008e) (w 0x960f8861d004e 0xb7414485bd00d9 0x11e4bd827d05ae 0x1a4c36480db0029)) (q (w 0x54257807a809f 0x1b62bb85970b4e 0x13c00a86530171 0x399405b86c9131e) (w 0x187c22e806d0202 0xb5401286630aba 0x15f4072404f804e 0x12bc2d38443087e))) (q (q (w 0x2474329868302ba 0xb5408080ed009e 0x2efc13e855d0cc6 0x25ec0f88027008e) (w 0x944c084170c3e 0x11c01285bd02d6 0x2162012c1f1004e 0x11c0f7804f8df2)) (q (w 0x34401281f1004e 0x9c0f88047177e 0x92442c402592f6 0x76c4ea8a54804f) (w 0x11e05682d1022a 0x960f8861d0049 0x1042036c0e3052d 0xe9c1e981bf0572)))) (q (q (q (w 0xdec03dc1c919d2 0x94432888b08de 0x34638a84108173 0x32dc14a82d70392) (w 0x40405c83a5123a 0x7c401288651116 0x280c03781588173 0x6fc17480e70a2a)) (q (w 0x222c1bd8ad91b32 0x1f040eb81f110ca 0x1d428a406f804a 0x123a06dc15b02aa) (w 0x3241288009045a 0xcf4082820d0442 0x1ac41e9836d116e 0x32607185bd061e))) (q (q (w 0x23dc1f685571851 0x394223828a81cb 0x1c9406d80c9078a 0x26dc2de85430e36) (w 0x75c2a883a70a0e 0x614432888b0756 0x75c5b283c301ba 0x147a064c1f1004a)) (q (w 0x1d60ad815500ea 0x3340d68587015d 0x2be082851f0362 0x2bc16c8baf17b5) (w 0x38c19e81f9120a 0x141c4db86b100ea 0x1cec38b8721061e 0x370416b89c706da))))))) (q (q (q (q (q (q (w 0x3241e883291992 0x614432888b00de 0x75c5b283c301ba 0x1be0f880250f82) (w 0xc3c39d806d00e9 0x36646e082d7136e 0x1bc1d2891d196e 0x2e43e081d716ca)) (q (w 0x2194445810101ba 0x9428388890786 0x464444406d83e2 0x1be012806d110a) (w 0x1d61bb8583067d 0x1bc03a819d0f81 0x2214444888b074a 0x342203ac02500da))) (q (q (w 0x4540ed8583067e 0xd1401288850d6a 0x1d419487a300de 0x221444483c301ba) (w 0x1b601281f100da 0x1584037c3a70b1d 0xb5c05b86bd0db6 0x6fc1e683d3074a)) (q (w 0x1b41bd88651116 0x1d60e4802503e2 0xef414a82d701a1 0x2f9c0e487c105a2) (w 0x222c080888500ea 0x940f8806d10ca 0xca478381a0815f 0x2dc64d83a50556)))) (q (q (q (w 0x24f459289d502ce 0x153c10387c1022a 0x4042c18a1f11a6 0x7c433188651116) (w 0x1d40e4830f004a 0x9403680dd015e 0x222c03d40758786 0x2be012837b10ca)) (q (w 0x1f041de80471291 0x94080888517ce 0x54c684404783e2 0x7143d181db122e) (w 0x59408a893d13aa 0x1ad438a82070f82 0xc3c432888b0202 0x9402385070392))) (q (q (w 0x234c2a7855316ca 0x2bc0e485ab0b5e 0xf0c06e80750aee 0x1874012806d03e2) (w 0x261c450404783e2 0x70c2a88a15184a 0x1d60e18ad900db 0x2152057c48511ed)) (q (w 0x9601280470df2 0x105c21c899f1775 0x1f603e8d0e808f 0xfda05cc75b1dd1) (w 0x367400140c98a52 0x4c409680770e16 0xe754815502b6 0x1492058c3810161))))) (q (q (q (q (w 0x3bfa032cdd900ca 0x56c43a809b008e 0x9426884df02b2 0x4c00c80088137) (w 0x8642a04013803a 0x760e880b08033 0x992058c4ab0881 0x12aa066c2d500d6)) (q (w 0x149443a812b133a 0x2fa023c417008e 0x16cc2f640d18242 0x12e43af806e81b7) (w 0xf743a282e1096e 0xae4283827d0b7a 0x6fc1bd83d3079a 0x6fc07483d281bb))) (q (q (w 0x3a64c380e586f6 0x21b413c87151a89 0x3b61f3800710e2 0x3b4283827d01d1) (w 0xf3415c81bf01ba 0x9f40e4837b07a6 0x11e46b740dd8a0e 0x1a344f740e984ea)) (q (w 0x3c640685ed01db 0x8cc2f789ff01d9 0xa540fb80f10842 0x1cc437084110cc2) (w 0x30943a687810ece 0x11a076c551130e 0x36a023c02509a2 0x326c35380db8cb2)))) (q (q (q (w 0x4c149898f062a 0x1a0c06d85da81e3 0x3c417a86530426 0xad40238ee9095e) (w 0x1d9c3ac80e901da 0x134426f8c250aa2 0x1abc2de850704fa 0x36e4c384c1004a)) (q (w 0x36c02384b3009d 0x1d343c087670dc2 0x261c283827d184a 0x2142023c1c30aa2) (w 0x4f41ce80470df2 0x11e0128d5101ba 0x39c28a807d02b1 0xae400181bf01ea))) (q (q (w 0xe1bd8991079a 0x1d9c28f89e902a9 0x70c2a88e9f184a 0x366442888591836) (w 0x16cc5c883a5050a 0x1be411f8b450c02 0x3544023866309ea 0x11e283827d004a)) (q (w 0x19a418a8dd9069d 0x13e0098c9b033e 0x13c7378237131d 0x33c727404f8026) (w 0x354430b86f91dee 0x11c283827d004a 0x33e1d28d9880fb 0x180477984cf1722)))))) (q (q (q (q (q (w 0x198c37c823f168a 0x3544023860900fa 0x2ba42924047804a 0x4c35984d10b16) (w 0x24092819680fb 0xc3c2c6807d028a 0x9402386f90d66 0x1f6357840e808f)) (q (w 0x1c541e989871da1 0xdec0e48c250aa2 0x141c13e87bb01b7 0x141c13e80750d9a) (w 0x946a880470d9a 0x743d840dd8df2 0x26a076c0050f76 0x70c03680010272))) (q (q (w 0x9f4023861d0102 0xf441d586208137 0x113c3b189c707a6 0x261c2a88715184a) (w 0x1eec07fc1c901e3 0x14023850704fa 0x40637c80251aa2 0x11c36685070135)) (q (w 0x3ba023c0dd0202 0x45c1d6409b8702 0x1fe08d807e81bb 0x8a2077c463108d) (w 0xd2c14286990a52 0x542b684d107e6 0x9402385990b2e 0x392080c147047a)))) (q (q (q (w 0xd842ac41198392 0x4643dd41398026 0x9408081198272 0x16642cb801508ca) (w 0x14283827d008e 0x3945f587d88203 0x14a404483de8273 0x9409c80ed036e)) (q (w 0x165c00a84650aee 0x141c13e80470b32 0x9408c8101000a 0x16642cb801508ca) (w 0x14283827d008e 0x6fc1d58b608113 0x39467483d30e2a 0x4c40a640e586f6))) (q (q (w 0x70c0ad815901ce 0x1dc51e84aa8203 0x39442887670202 0x70c2ba8c250aa2) (w 0x15dc044801508ca 0x9f402385990b2e 0x70400140898a0e 0x22637c80888007)) (q (w 0x1344294811d1951 0x1bb45ac40e58d66 0x13440b481f317fa 0x11c2cc8597002a) (w 0x4c01280890d66 0x48c1ca835e8113 0x216208cc7910f62 0x374077836d11b6))))) (q (q (q (q (w 0x3c409c879d022e 0x153c2d784b908ca 0x187437885770b56 0x16642cb80150112) (w 0x3760128529008e 0x1eea098c37b124d 0x1de40c6813101ba 0x1194378873d0ec6)) (q (w 0x142cc8597002a 0x16ac2a985af0962 0x1be402385770112 0xa045e28a1281bb) (w 0x15b408b843111aa 0x1e743ec84bd0142 0x5468081bd0392 0x1eea050c577036e))) (q (q (w 0x37437c80a10392 0x9402385990b2e 0x1407887ba8143 0x77c55340dd8f92) (w 0xe5468080ef0f22 0x153c2b287b10246 0x15dc26880dd0b56 0x5405080e50112)) (q (w 0x9402385990b2e 0x6f408c87ba81bb 0x3740db81c9038e 0x5401280a101ca) (w 0x28602385990b2e 0x1b34283827d00e9 0x26da06ec0890142 0x374071854f01de)))) (q (q (q (w 0x2840e18b670b56 0x16642bb80250a0e 0x11e04480470b2e 0x3b7a044c37b1455) (w 0x8fc63e40a18392 0x41c089877681bb 0x110c20b81ae81cb 0x7a2089c06b08a6)) (q (w 0x4662d784b1087a 0x1134098c5e708a5 0x5ba09cc4f5047e 0x1d9c1f2804901ca) (w 0x2de409ec8b50afa 0x76c18080c7013a 0x12c42cf87af0122 0x11c59f84af0972))) (q (q (w 0x22443e78b17086a 0x5ba0a6c005008e 0x16240a641538286 0x1134260822a82cb) (w 0x41c1268351010e 0xc040ed809102a6 0x59458b41678026 0x5a644585f282cb)) (q (w 0x50c159819502dd 0x5a442a88c5074a 0x2440ed8301018e 0x16bc25784b90f46) (w 0x5340b287c10b12 0x22d402a414d800a 0x4620b2c1eb008e 0x1c40b2858909c6)))))))) (q (q (q (q (q (q (w 0x3e421a815b00ee 0x5345ce8119808e 0x17cc4484165808e 0x5a6432888b008e) (w 0x1044255830b13dd 0x154c16187670202 0x13c435f8c01118a 0x16ac46988651116)) (q (w 0x22440b285af0962 0x406023814d0232 0x11c08ccd650fd9 0x53658b81010b12) (w 0x1f7c02389bd1121 0x4f2080c101029a 0x50c08981531476 0x392089c577008e))) (q (q (w 0x44a09ec0e302a2 0x44e02387cf000a 0x44a09ec8b50279 0x6dc2d085a302ba) (w 0x5bc04e8b788227 0x1ebc09e8091194a 0x169c25784b90962 0x44c0e488630aba)) (q (w 0x44e0db80470f9e 0xfcc1a483170155 0x5360e481008157 0x1e74527823b02cd) (w 0x11c0e381430156 0x170c17b4151836e 0x44c0db858902a2 0x5460a681010aba)))) (q (q (q (w 0x1eec24582b30435 0x5941b688d882cb 0x5340a8855d02cb 0x4040e181010226) (w 0xe942d088c48227 0x1e8c25785a4829b 0xbc42c481c70b4e 0x5340e488551bd2)) (q (w 0x4c0db81430156 0x44c44881010f82 0x44e08081c3008e 0x16240a6c0471db9) (w 0x23a20a8c1010226 0x13ac09488cb062e 0x54c06380e30076 0xbf416681430122))) (q (q (w 0x12bc0db838d0142 0x5340a8884f0b4e 0x4040e181010226 0xee080811313ee) (w 0x3a0c3e7835b15c1 0x9f42f94101808e 0x40400285070227 0xd6c72741298076)) (q (w 0x3024055414d9de6 0xec0a1814d03ba 0x54601b82668157 0xfcc2e1823f0152) (w 0x1eec0a9c48b1dee 0x40430481290156 0x9f43ff40ab8076 0x1ffc05541298a0e))))) (q (q (q (q (w 0x1ec2055c50704fa 0xa4477a89f506b6 0x5343dd41679b8a 0x5ae5e889f4829b) (w 0x5ac11f81310151 0x4040a681530b86 0xec05581670c12 0x7741f040ab8252)) (q (w 0x170c0a885908203 0x8fc2e5816910aa 0x2b8c30888890b72 0xee01d86090156) (w 0xe9c4e38d9d07a5 0x97c0e484270756 0x1dda055c50704fa 0x30c09e41298592))) (q (q (w 0x8ec094808501c6 0x50c457854b0f5e 0x30e2ae804703ba 0x5bc2f3806b1779) (w 0x172c0fc80e50eee 0x187c3298d550bba 0x229c06187a10b72 0x50c0ee81ef0126)) (q (w 0xec36680ab10c6 0x1f3a049c013008e 0x1b34023809300aa 0x156283827d0076) (w 0x196c20d86850715 0x1bac47b4093860a 0x162402a40ab94ce 0x1b342ae89cb02e2)))) (q (q (q (w 0x154283827d0076 0x30e36685f280ab 0x15408c86cd1089 0xfb202ac0470076) (w 0xea072cce30e22 0x154448888b0186 0x96477440c3808e 0x73c0498d0105c6)) (q (w 0x2f7439787450962 0x1cfc39b88f70eb6 0x222c1d98521109a 0x4662a985611436) (w 0x8ec04283170405 0x1e8c0a181dd0692 0x162403a8d010f82 0x101c24840859116))) (q (q (w 0x1df40ff84790eb6 0xdcc0c689d90e22 0x1afc13a83091ade 0x212094c5530ac2) (w 0x215401d86cd074a 0x38c02380551122 0x1b3406181191436 0x15402388910076)) (q (w 0x30e13880aa810b 0x1eb208cc0130271 0x1b140f241319312 0x1092059c00f0166) (w 0x31aa093cb55024e 0x320c3e6855914c6 0x1f3209cc507111e 0x1a6409c801306c2)))))) (q (q (q (w 0x141c3e68117031e 0x4e644784d10fd6 0x2cc16582cf069d 0xc0425e808d0182) (w 0x4405188d503ca 0xa4c68f80a48147 0x8dc11e800901c2 0x13dc05180cf069e)) (q (w 0x13441e1869909f2 0x1cb42bb81d70296 0x4c28b85990b2e 0xc9407384608147) (w 0x8f41a783071342 0x1bcc48581630092 0x75c1bd887d1162 0x1cb428b80a305a6))) (w 0x147 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,3911007016939516395545),(2,548888),(4,9798992004),(5,991299),(6,1805979735667294212),(9,163),(10,14631420108),(12,8560320671282050932776),(13,17614360265098335838291605338993270809),(14,4429717533),(15,7010555472814518886440),(16,7932847633355085234216),(18,17114497145),(19,1026875694917255192),(20,2040039),(24,1148544363044741160),(25,1031430429486719028),(26,1121517267924459668),(27,968365190423847046),(29,968390476237807656),(30,139649050722388),(31,8188035117),(32,97926828761958441661038596),(33,6936714435726596800540),(35,17114521721),(38,33551602465282556351012870),(39,631418941461422470894135197736),(40,5839118368),(42,7933054781343543238709),(43,69825901289551),(47,262470492037476332790977019913),(50,69521425950599287017889927),(51,9408884439713377165352),(52,17613995112394178078243426199903928345),(54,477417847136657412),(55,262466260354336282576077291552),(58,477417847942094873),(61,477417848747556917),(62,8449581681490282053765),(63,959350843269857414),(65,8523710524),(66,64987584930905239921074229),(67,792723704102576168),(68,105563585749045),(70,79723788017704),(71,84121834528808),(72,84122371432488),(73,572023680042393641),(74,12953264180),(75,684622468900487209),(76,1031441972680376372),(77,32038969482761920705699865),(80,12886179873),(81,1563331047687240811926575400091361556567207096593085169689),(83,117110606078004),(84,127005405282344),(85,21103644623547587729727411729937678380),(86,118209245290548),(87,512539216119123464608542998572),(88,119989724834808638916993042),(91,1148555359436914878),(92,122407576609154683120484422),(93,2150192940042986813777729930002440),(95,8449599695888791535749),(97,21103644623547587729727411729937678383),(100,1035946126090944665),(102,747687701385641993),(104,8449599695888791609477),(105,9187446902900583858229),(106,571997517233665424539738456211),(107,15504023604),(108,7969961801733878522006),(109,477417848747499561),(110,1148545463832068136),(111,207986319122720702196965515270),(112,7748474770410060284051),(114,269893900368656104646276137001),(116,30226466255621553893367861),(118,105563586494488),(119,69219120722232883017269396),(120,477417848747401248),(121,46733270949913),(123,38085627893852949510111257),(126,9371648620261259255829),(127,58278545989673),(128,7121298999746992775321),(132,84122639949876),(134,86321663205428),(136,117107988783156),(137,69824760266817),(138,86321931657268),(140,1040449721690660904),(142,117108257234996),(143,86321663090740),(145,117108525670452),(146,117107988668468),(147,4665489063924477301693457380704309),(148,314468205481269306549439209513),(152,1116971880478916640),(155,218259367059460),(156,42374172947984500539042505437244260376),(160,7969961830873352577159),(174,753743),(175,8275485593014081778220100504617026),(176,2150183033198643116707903508430892),(177,80273342496888),(178,388759116202642123301964750872),(182,8486470636347233214504),(188,16712015912),(189,8449581680390233628820),(190,9150454339408713392181),(191,4021858611570007154696),(192,7248191517),(193,122608030015634),(195,38387305874357558482206749),(196,69827176177709),(197,8449338455220539523112),(198,1639361395613409321),(200,69825901109295),(201,9371905340287721914396),(205,8560320682279046209596),(207,9408965499556988289186),(211,69823149383703),(217,83015879622681),(218,8523669551),(220,136349106503774),(221,3557007380),(223,35737685041184),(229,16710942784),(231,8523472967),(233,14499438108649850052614),(236,1144050652847448093),(243,38387158331941711203450884),(246,689132665597231156),(249,1148544909444546600),(250,7969700589106730508421),(254,3837386676580475330592),(258,468429893160837165),(260,9150548896857805537302),(261,10773348923201055662084),(263,95118829191208),(264,9408911450314413629510),(266,90718635196456),(267,1144031413408006196),(268,125905155432488),(270,125905692565556),(271,1040401339219894312),(273,6308986897),(274,9002997515050206601364),(275,1026915284114505769),(282,1324114368627269638),(283,11745419304),(284,31435797993671749508898848),(286,11208286248),(287,15503515688),(288,8523538479),(291,69821812514896399675121796),(293,963875335161790528),(295,108312969494662),(297,524944913231327754837862023184),(302,4501482987228517384217),(304,8523358261),(305,4949452701289053853503239628644422),(306,792724804889280552),(307,1044931881714614312),(308,8043753310768690602117),(309,1044926384022028328),(310,20937592538597162213959809439333818386),(311,102266460979240),(313,15053115179580162408514),(315,109414159106183),(317,117110941655092),(318,876630),(319,46733606494233),(321,1040457422635442381),(322,12819038232),(323,2150165698411241641351949769031684),(326,614083849356506884024209776693),(327,990910679572586548),(329,102266259734690),(333,50033618067485),(334,4685941398223551012902),(335,4685950427965948330009),(336,136903627808808),(338,32039670463553516039569433),(339,105016045478050),(340,57733181494537814767894568),(342,604184865318429929678664278057),(344,9150548896857805537305),(349,544992186538844167),(351,1639365245648994348),(354,116556286296088),(355,8523579417),(356,1035946121661300777),(360,9408807846080628858932),(361,73752592532275843491405957),(364,468396903785209861),(365,923344037020311688),(367,4686022491058282971183),(370,106114751782952),(371,97318524297256),(373,963886877013360705),(374,106115355779234),(375,544992182982221831),(377,468430991934496847),(378,11879686184),(379,7121235933955757949020),(382,106114751537192),(383,1144031960344739900),(386,69827176489039),(390,67626139557933),(391,1466420),(392,12550823988),(393,12013690932),(396,84122774159492),(397,1031441424602669108),(399,8707732500884695056524),(406,547233879785268492816664821893),(407,712729),(408,69824827367449),(409,869298642803392552),(410,103365100077108),(411,1098981675118133300),(412,1098981675118002228),(413,1098976176620339252),(415,64078713823362076272943188),(416,727940178934704265738620092457),(417,999917328065257639),(425,572014334193311791),(426,25388807397082652425232390),(427,1044962122311188520),(430,1031430430359044148),(432,9408879898176503849000),(434,119989724978938122053525545),(435,9372044992012438880411),(436,7674552683927042113669),(442,869289296955359284),(443,12751913012),(446,292758717542432797),(447,262468980437430414392342945817),(449,238715522013962260),(452,604181237950323956726469681231),(456,77077802695573817207013542),(457,614087780911499213434336231558),(458,106115556941876),(460,117658012811350),(461,454910295165706265),(462,140203168415808),(464,67076987822125),(465,1035949974515990675),(484,614061785242566088755213836320),(487,30830043577577798159613956),(490,139652338778144),(492,88859885123832280323784710),(495,972895727750684808),(497,972895729965310105),(502,4021840609816753848364),(503,1035946675980976281),(504,572013232198787125),(505,118210251776040),(508,66527232106504),(509,8523489359),(513,10268893316),(514,75263602223801350780551220),(515,11953940565911115702276),(516,7969952790685863157800),(517,1044925283235332136),(518,127008022872199),(520,3911007013090755969056),(521,125358017388676),(522,1148524018120319016),(527,3911092585882997563417),(529,4464575992126815543303),(530,8486475169637701173382),(531,1824016128906117152),(532,55531041988661),(533,9002812832822210338877),(537,1035946675980787859),(538,5704884256),(541,139652339589247),(546,74054823991683100345270404),(548,534854479835226631924347887669),(551,15053020595190753755202),(552,33551455035463848864268334),(553,689131016530862120),(554,75264192533156598463742105),(555,3837314625581896466439),(556,846760851511083048),(557,534855084593203270278743883896),(558,127008962699471),(559,1121514519010517044),(566,8187912261),(567,118210251923508),(571,14499618274628734648386),(572,32946918338680239438708780),(573,311992023466418580665611681858),(575,572015433100795929),(576,125904013918248),(579,8188051533),(580,8523364120095532040232),(581,106115691118616),(582,140199679328406),(583,968378385436033159),(584,572024229865316420),(585,69826102599704),(587,75264081852691052869124148),(588,1044926383082504232),(589,15436669071),(591,7637744768020833730696),(593,3837215526049129201689),(597,1787965337627672585),(598,69826102435864),(607,69823350931503),(608,15638241320),(618,1148512473852330024),(619,1148538315932745878),(622,1044961022799355956),(624,2576128494387962375575175470530600),(625,17046528094),(626,1031415034176127016),(627,1044961013336121397),(630,963856088473190485),(632,1040443),(633,1121517267924459716),(634,15638257704),(638,990910679573102740),(640,9408965495159814340742),(641,5903647236803349585960),(642,1031430428412788788),(644,4464566958540355608614),(646,67625804152854),(649,262463238002871234359690788889),(654,4685941398223551012872),(656,3959857172),(657,806228455133192232),(664,140200685805715),(668,463918595878428732),(669,4021840619162602684460),(670,14757823148216879308818),(672,1044931881580167208),(674,604183655912936430039433715860),(675,127008962699399),(678,544974042382540825),(680,745504),(684,1035946126090641542),(685,1098983872463527988),(689,5167644701),(696,125906698272808),(698,6308438033),(709,1098983872262209588),(710,118206560108584),(712,1044941227563221032),(726,117656200593472),(731,8523522072),(733,1148544363515281623),(735,4021845122763840700453),(736,10268696661),(737,12953460776),(738,2150168177011034556032968567357472),(739,117661972824128),(740,125905154768936),(741,1044962122311327879),(745,139648446890110),(747,2150158270771006118227532507660292),(753,1071984270166614182),(755,14429765779),(761,69826102444097),(765,869298643609600052),(771,148380394030805228115620728096892842737670),(784,1842030526073380910),(788,69826102599746),(791,1144031961552691265),(797,66527634972742),(800,5839167513),(807,1098968479300739124),(815,1648378493358686254),(816,1648386740299874350),(818,136903425425432),(824,959348643239198744),(854,16712114228),(856,16443547700),(857,16443416628),(870,8120721449),(872,454900949786730537),(878,67077457584181),(881,38387490413870733156892716),(884,50581897388052),(888,12885778485),(895,1751936540138848260),(897,38386789261939053112442908),(898,1787965337157812228),(900,1751958533056086060),(901,1823994134176776196),(902,1842008532686258180),(904,454896551270432809),(906,4362559520),(908,2150158273491089212371993492660246),(910,3252501),(918,9408956492909435781240),(920,3252519),(922,3350823),(923,1769972931565568044),(925,1783483730447679532),(927,1819512527466643500),(928,1842030525603495980),(933,3350833),(936,6174548027),(940,3252549),(941,3318085),(945,14942340130748496445506),(946,2150158270771006118239077379776518),(947,14610298737421724516418),(948,8117540287059971874949),(963,8523368657784918974599),(966,684627416702812184),(967,9408969986661927780404),(969,85771571413020),(973,38387305941911552959955004),(975,16644571263),(976,1040437628338716822),(981,1144032512986611838),(985,1026939476591665204),(988,117108995465268),(990,7859114711802325475380),(991,69825968316486),(997,69825901322327),(1003,32040002504942994856443936),(1017,6174498869),(1018,864776898885451829),(1022,864775251229179968),(1027,463926291520200745),(1031,56823350899569048402034740),(1035,67074571878445),(1036,7969952814325228617760),(1055,3837377668281373466665),(1056,12751806599),(1058,8523522114),(1059,8449599695888791928980),(1060,490925348289355796),(1062,69822545502228),(1063,14228357213),(1077,1117012568181407864),(1079,544758907138869153593524551812),(1081,1116976830361927800),(1087,1116972980930379896),(1105,81917978681369),(1113,106114818867350),(1117,56631157776466),(1121,134153036398644),(1122,8523595838),(1128,463909249089871880),(1129,6308864032),(1131,1040450275608535175),(1132,8523579452),(1133,65289853040595266313822249),(1136,17614096554156082120668584334258864148),(1137,8523595823),(1138,11141300276),(1139,2150158273189152981948456065581074),(1142,69823350931481),(1144,2109623158496576760461501847879684),(1146,8523726871),(1147,262470492037476332793191841836),(1150,117110606028852),(1151,604183656060523895077528502404),(1152,84122774044758),(1154,3837386660635610390535),(1160,136903425990740),(1164,468429892288544820),(1166,140200551743650),(1179,8187715613),(1181,136903559659584),(1182,140203236147375),(1183,136903425769556),(1185,136903425425472),(1186,463918594938707993),(1187,7969714102104837128325),(1189,4095636594410358423596),(1194,69823350923296),(1195,69824827506758),(1196,127006546477231),(1199,2150190453584585897409895756611588),(1202,8523538497),(1205,136900204724276),(1207,69824827531334),(1213,712789),(1215,69825297096763),(1216,140203236565190),(1217,414377899324776473),(1218,69825162911797),(1219,630816),(1220,6308495377),(1222,77078171616901607065583668),(1223,1148555905367113890),(1227,5838807065),(1228,3911101593082252460073),(1229,50581561843732),(1233,454892702174330905),(1234,495453140528382039),(1235,1098981675117879348),(1237,7969700589106730533009),(1238,55531511914516),(1239,6308978720),(1240,2751668244),(1241,67075779764269),(1242,8523579424),(1243,1026867997530464281),(1244,1098976177224319028),(1246,8523259933),(1247,7969952762092855926825),(1249,1121521665903853652),(1250,7084401000295847854108),(1252,140200551743552),(1254,56630687506451),(1255,85772108267607),(1256,69823350931488),(1257,139654687866944),(1258,851275997957562420),(1260,3959857188),(1261,1148544913942167758),(1262,986374640124461203),(1263,136902083592256),(1264,6174695484),(1269,50583239688252),(1270,2150183033198864486649485104529412),(1271,67073766473773),(1274,1035913684323213340),(1276,105563585519641),(1277,91267988701235),(1279,554003234286264358),(1280,81915763957782),(1282,116556286443604),(1283,83019436843078),(1285,1126034062429560979),(1289,7674624745370176069774),(1290,22542136057878),(1291,136904768676053),(1293,1040446),(1294,140200685781044),(1295,6174728257),(1297,136904768659609),(1298,1121530463204860057),(1299,32039855025575894637199399),(1300,35737685082148),(1303,50582702825532),(1305,8523579457),(1306,8523522113),(1308,73751559406502079957729332),(1312,35737349365785),(1314,9150287691928849522753),(1315,50581091942429),(1318,4058752127208035762198),(1321,117657945956485),(1323,16443228326),(1324,5839003677),(1325,292763116058705949),(1327,1117010915222388856),(1328,869298643609600157),(1329,13356122247),(1332,468430992404308006),(1338,73752444791660927054290996),(1341,12818833502),(1344,29138736037893),(1346,9150287688079283757138),(1348,56631157776406),(1352,8523538494),(1353,56630687973398),(1355,69520577224711166858862737),(1356,6912925721),(1358,124805576818740),(1359,1031422181135917108),(1364,1144019871287713966),(1367,12751790132),(1371,66497856833787026402918545),(1372,869299194304921745),(1375,56631627538470),(1376,9003002018649833971859),(1377,968358592548855860),(1379,8523726935),(1380,495453140528414807),(1382,972895731307323527),(1384,1031422181739896884),(1385,959364588171894836),(1386,69825901289497),(1387,770077),(1389,1144039658134085701),(1390,1121513416210751540),(1394,468430990793498671),(1399,125904350126132),(1400,126457864577158),(1401,454914143926263849),(1402,22541934731284),(1404,66527232172084),(1407,1144048455838236724),(1408,454914145603788825),(1413,5608481308422950846488),(1419,6308929568),(1420,56630687997977),(1422,46731391868947),(1423,14831829024),(1430,66498890031626630177390724),(1434,8523481113),(1435,14647097636780345917465),(1440,876604),(1442,140203236565158),(1448,69827176046639),(1451,14832099388),(1454,140200685658164),(1455,468400752277356569),(1457,32038895664264827462058000),(1458,35737148137504),(1459,22542136057876),(1462,1026879545892315177),(1463,136904567349401),(1464,468422194566078471),(1465,136904567349461),(1470,604180029024783576819063898120),(1471,486445391383175204),(1477,9003002018100078477460),(1479,69825968332808),(1484,270245117720600596),(1485,972875386315767943),(1490,1144020420103487504),(1491,47833118220313),(1494,106113342095388),(1497,8523087901),(1500,74961592143371466978656376),(1501,999917329072046230),(1503,140202094542912),(1504,21103644601263457654040081686669410348),(1505,136352394887288),(1508,62870636594536924620898437),(1509,105016044560416),(1512,1040413),(1513,38387195144353520189653036),(1515,17047478477),(1516,56631157776435),(1518,14942434715137905098818),(1520,55531914207237),(1521,55531041792017),(1522,427876601364160520),(1524,69824692879389),(1528,71334740861516989099909253),(1529,6567612904024904024151),(1533,7010438345135252815959),(1534,15436906723),(1536,8523726942),(1543,21103644578973282912289126157457293337),(1544,14647012049694654382098),(1545,6308765725),(1546,35737148137497),(1548,3837386693622905561120),(1550,972895727280791687),(1554,647200),(1560,17047404639),(1567,6174728272),(1569,69827109380183),(1570,1062976521022120100),(1571,6493974569610265034833),(1576,972895731307823254),(1577,91816133959767),(1578,855781792648306775),(1587,544979540074897433),(1589,972895731307823239),(1590,6107619360),(1592,696387),(1596,9003002018649834406021),(1597,9187469459386929922181),(1601,977398225181523992),(1605,8523538499),(1606,5839020054),(1607,1040401),(1613,9408965508355497230498),(1616,972895731106570390),(1618,7674714813513627435144),(1639,6979870728),(1640,8523374642),(1641,981897982155882520),(1642,9187469458837173674137),(1644,7563957791726800871560),(1649,29140413947945),(1659,67076383744045),(1664,770065),(1666,69824827506713),(1672,139652943814862),(1673,69823350874141),(1681,35738154827801),(1682,105007723020320),(1693,468418346275381273),(1694,8523210791),(1697,2028404386586195586886435954900998),(1698,32038674249289998237229062),(1701,59379735519302),(1704,122060220833945),(1708,69824827506767),(1710,11990775497364351410180),(1711,14610298740171107565634),(1713,7248248883),(1714,5704687645),(1719,7248240693),(1724,131406002446473),(1731,88859885128367218314510359),(1737,972894631259168916),(1738,8523710556),(1739,1044962118284075095),(1740,35738289086489),(1745,50581561843748),(1747,14905541226988472623148),(1748,15053020596840021196866),(1757,35738289045529),(1760,35738289135648),(1761,2150190453584401461496005454520324),(1762,46733606690841),(1763,56631157776469),(1774,118478567708927282362253318),(1780,106115691282594),(1785,15235268774),(1791,57180846399558),(1796,118207835963539),(1797,97866602242142),(1803,69824827531296),(1804,572004987136647193),(1805,5839167520),(1809,428359293447726618612752400430),(1812,6174547985),(1818,144297005627753966553838862871627854839831),(1820,1144050652847726657),(1821,896314193254432900),(1823,9150566957442246238328),(1827,57179302404104),(1829,46731190542358),(1831,1035933475532513344),(1832,9039904516195933970589),(1834,1144050652847546428),(1835,2576168108166656024956687278940204),(1841,5792966772361092276360),(1846,17593863929873),(1849,85772108046369),(1854,9371981942711529709673),(1855,126459139006569),(1857,1144040757646008425),(1862,35735805788168),(1868,66498779238544706290983045),(1869,67405252188283597323616392),(1877,391850002898657289),(1879,3837283092687386517525),(1886,25388475337673277540712452),(1891,292763114783580168),(1892,8486367034859676237849),(1898,571992889958408224),(1906,25388807397082652290990086),(1908,97926828761958442332684358),(1909,17614380562365638145103251665299488834),(1910,15089733919008555704326),(1915,1035911485299957784),(1920,554003234286264407),(1921,47830702170120),(1932,51133398310982)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749861 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x67c14a8c2511ed 0x22c45f8886b1ca2 0x296009869310fa 0x297c0b18065069d) (w 0x19d433b83a3014a 0xeac1d386f50cd2 0x1a6427b8d99074a 0x28c0eb84d10d26)) (q (w 0x223c2b287eb0272 0x153c2b085530aba 0x13c2428e2280cb 0x992052cbbb0726) (w 0x1a9c37a83430cf2 0x814057886a8167 0x29428c80b30d92 0xe402285b50c1a))) (q (q (w 0xb4c5c588a517fa 0x22c40078121017e 0x11645684d110fa 0x2eec027829500dd) (w 0xeac1d3804514be 0x28c0328d99074a 0x154c2b0887d1162 0x75c0a587eb111e)) (q (w 0x153c2ae85650272 0x11d40608130808b 0xc54224826f08fa 0x109424d8acd04ee) (w 0x16641348a5f18a2 0x16ec0a585770e5a 0x19a437a404f8026 0x2ee463c82690d26)))) (q (q (q (w 0x36642dd83a5009e 0x223c26887eb008a 0x159445c813903ae 0xe42022c54f0aba) (w 0x13d46cc83a5047e 0x22e409c80450cc6 0x9842b2855d0a9e 0x114150893e808b)) (q (w 0x1ba022c2610aba 0x13e6cc83ab03ae 0xdec02782dd1a45 0x19643e88b1009f) (w 0x1be22e828310d5 0x1abc1fa86d11149 0x320c08b84ff09fa 0xdec28380650f9a))) (q (q (w 0x19644787eb09a2 0x13a051c8a30069 0x194051888b10ca 0x1142ae85650ac2) (w 0x45c3e3404f8a9e 0x64c3e740a38fca 0xb1401a86f704c2 0x15942b08065009e)) (q (w 0x116022854f0aba 0x49a027c38311ed 0x1344293803518f6 0x5c16440358052) (w 0x1a6422a40178052 0x1962958a250d2e 0x50c06c40a582f2 0xa8404088d0815f))))) (q (q (q (q (w 0x31ac3dd885b082e 0x13cc1fa80290df6 0x1aac01a8ac101a6 0xd6268854f18f6) (w 0x250a059c1d51cd9 0xd62ae8045006a 0x1bec05fc55d10a9 0xd602280350a4e)) (q (w 0x2e62067c55d0f81 0x157444840d3870a 0x106c210876481b3 0x4c40ef8bc8824f) (w 0x4e6007849b15e2 0x31c11b867f0b21 0x3a6404e808d14c2 0x23600985c303be))) (q (q (w 0x234063c5750f59 0x4c40ef80bc827b 0x1741328de90556 0x149411e83f300c6) (w 0x134409e8a5f0012 0x2f600985c30386 0x31c1cb81df156d 0xfcc6f483b70306)) (q (w 0x4c05e813d0012 0x51418b8e0a817b 0x153c2c4888f017a 0x15943f5804510c2) (w 0xc0c62340bd8aba 0x17409885af03be 0x1e8409c405d80c6 0x6cc00983970a4a)))) (q (q (q (w 0x1eb40ef83031d32 0x114430854f0aea 0x157444781c309a2 0x312031c5650fd6) (w 0x43c4ee82db1c7e 0x25c0ef8303095e 0x17409885af02c6 0x21840318a5f0a4a)) (q (w 0x13442b287eb008a 0x2f42c4855d111e 0x17601a87cd0386 0xc142278eed02b5) (w 0x18e04081c30d7e 0x12403185471159 0x1a0a062c87d1162 0x173c2e884a7093a))) (q (q (w 0x211c1b382ed01de 0xc5c70480e113ba 0x297c0628163021e 0x1b8426886af01a2) (w 0x60c0cc40c58026 0x77c74c809d071e 0x4606381210022 0x56c07a80e711e1)) (q (w 0x21f4458804900c6 0x186c04082010386 0x31e2548e9a80c7 0x25c08789dd0b3a) (w 0x77c181806302c6 0x297c37085750f5a 0x31445280110f9a 0x114430854f00ba)))))) (q (q (q (q (q (w 0x15943f585530ac2 0x2f42c4855d111e 0x21845e180350f9a 0x2182008c035008a) (w 0x320c1f140358df2 0x15742b2888f0fd6 0x2184008814b0a0e 0x15943ec405d808a)) (q (w 0x18e02e86fb008a 0x153c0318cd5017d 0x114008805d0df6 0x15b42b580148023) (w 0xdcc1c2873a808b 0x70c00889b480bb 0x1f3437c88b900c7 0x2f600886e8812f))) (q (q (w 0x36643b381ab1821 0x16ac4c3815d0aa2 0x4405e80e703ae 0x25c430887d1162) (w 0x2d8c12b40978f9a 0x3160098292817b 0x2752077c013131d 0x4c2fd410f8026)) (q (w 0x4c60098a608243 0x1ef209cc0131239 0x4c64d413d8026 0x5460098de8829b) (w 0x21ba0a9c0130f41 0x4c06a415d8026 0x59e009835c81ab 0x38ea0b4c013054d)))) (q (q (q (w 0x4c125416b8026 0x60e009837482e3 0xb420c7c0130a09 0x4c0c541938026) (w 0x65600983608317 0xaa20cbc01308b5 0x4c12341998026 0x67e0098332833b)) (q (w 0x7ca0d5c01309a9 0x194c18f40138026 0x6be46c88b8835b 0x114a06ac0d502c5) (w 0x46c03e41638216 0x320c3c3806f01aa 0x1be26885070296 0x223a03ecd65111d))) (q (q (w 0x1be40ec40d582fa 0x1faa08dc8610fd6 0x9da0d8c11b1a26 0x6ec0718d930de6) (w 0x31440d888b90e5a 0x141c64185591aa2 0x25c0a187eb0296 0x25a0d8c7eb00fa)) (q (w 0x6ee0d881198232 0x440378af31149 0x6ec0d887eb06f2 0x1fac03e811b012e) (w 0x5cc083845280fb 0x14a406a410782ee 0x25c1f1809710c2 0x28ca06ac86100fa))))) (q (q (q (q (w 0x46e06a88b90022 0x336426b849f10d5 0x2440ed8a97013e 0x6ac17a8e290f5a) (w 0x35403e80110286 0xafa08dc0970236 0xdec3be8da303f6 0x46c14681c9084e)) (q (w 0x442838529111e 0x35404b88b110fa 0x76c71487ac8237 0x1f404b8011015e) (w 0x46403ec11b01aa 0x1bc4df88a4815f 0x35403e80970a52 0x139c447406f815e))) (q (q (w 0x223c21488a50c3e 0x1be06a807d00de 0x1f6117835304ad 0x218a04bc0ef0299) (w 0x218a057c8911306 0x1bec3dd86fb058e 0x1bc37b801100de 0xf0c13080ae81ab)) (q (w 0x1f3a08ccb73015f 0x46608c811b9466 0x2be08d82a1015d 0x1fb42a281b31941) (w 0x2045b38ec701c6 0x134429386ab00c6 0x4403780af0232 0x229a0a6c0d503ae)))) (q (q (q (w 0x53403188910736 0x1bc06a80af0232 0x26143e740638022 0x1bdc00880d500c6) (w 0x344447f406380de 0x3544650800f17ae 0xa426886ab0ab2 0x1f62057c1430a56)) (q (w 0x1e7456b80e31356 0x2bc4888be3135a 0x16240a18b6f10b2 0x1bec2958863014a) (w 0x2be5b780ae814b 0x26aa06ac2610149 0x38c07e87af0286 0x35444886e91c52))) (q (q (w 0x1bdc29580a5015e 0x46008806f00c6 0x113c2558eed1d19 0x75c636857f1abe) (w 0x13d46f9835680c7 0x178c4ac406f847e 0x2960988667048a 0x160c3e682b11159)) (q (w 0x22e2057c0111136 0x13d411f80671b2e 0x4444d80af10c2 0x1f340e18133142a) (w 0x1402033c0111136 0x18042f182770d36 0x1c642b08a1e815f 0x21f40998583135e))))))) (q (q (q (q (q (q (w 0x75c008889b1162 0x22b2033c7cd00ce 0x160c68040d58412 0x4662ae81ae81fb) (w 0x68433f80a501a9 0x21cc04e832d194a 0x77408b830302de 0x3f43f5888f0f5a)) (q (w 0x160c03381d90232 0x27637c80111136 0x6820a6c61514d1 0x54c1cb809f16ae) (w 0x45c045887301aa 0x1fac44787ad03ba 0x22e40ec811901fa 0x4444d858300ce))) (q (q (w 0x22e430809d0df2 0x45c0b780910371 0x4ac5e887eb03ba 0x19c0be888f0b06) (w 0x21845e180111136 0x18545fd409d8116 0xf8206ac58114f6 0xbe41cb811994f6)) (q (w 0x77406a88ad02a6 0x22e42c085650fd6 0x22c095809d10c2 0x1b6c008889b00ce) (w 0x218437c88b90d7e 0x27c0a883e08117 0x6840dc809d8606 0x153c2ae888f022e)))) (q (q (q (w 0x88a06ac1dd0b02 0xc0c08c41538b02 0x77406a81530f5a 0x22e42c083870fd6) (w 0x22c1b6886100ce 0x218437c80111136 0xd2c29184988117 0x1fa06ac4f5047e)) (q (w 0x3954045407f8216 0x22a085c08b06f6 0x466008889b14b2 0x3f600880fd1135) (w 0x76c0488a0702dd 0x10742c180fd0f5a 0x226c0858195115a 0x4643f581170022))) (q (q (w 0xdec4cc406780ce 0x22c458887d00ce 0x223a033c0111136 0x4444d80671c36) (w 0x1f0a033c08b0392 0x4449d408b8732 0x227207ec26100ce 0x4407e810b8dee)) (q (w 0xa476440fd80ce 0x1bec07e886300ce 0x18a08cc0670dee 0x1442274063930e) (w 0x259407e41539dda 0x44618417d8232 0x107428780670dee 0x1bdc014817d115e))))) (q (q (q (q (w 0x18a0d7c0fd00ce 0x102c3d7406383ae 0xf474680b300d6 0x16ac2b081531b8a) (w 0x6bc097813500c6 0x220445a81d718da 0x5e408c86f702fa 0x52031c0fd00ce)) (q (w 0x2e9c08c40b3897a 0x17c2031c0fd00c6 0x288c3dd40fd8582 0x5e403189430df6) (w 0x288c3e7411980ce 0x19c0bc8261025f 0x19c33280630232 0x2f844af411980c6))) (q (q (w 0x18c544808a82a7 0x1bec3dd417d8022 0x6c60318067035f 0x6dc0ed89890f39) (w 0x45c0be812b02e6 0x1bec2968bd10fb2 0x19c0e585810362 0x274c00880630116)) (q (w 0x9840bec0671286 0x6ce2cf8eea8363 0x4bc31588db114d 0x2244296861506f6) (w 0x5f40d887cf115e 0x18c03380290232 0x11ea08cc0670dee 0x274a097c5790afe)))) (q (q (q (w 0x22c03386f712de 0x107408c801100c6 0x18c04580670396 0x4642ae8a1f0022) (w 0x4600880630116 0x1f0202fc12d00bd 0xd1a031c01100aa 0x3aac6674067846e)) (q (w 0x4666ae80408117 0x462096cd630649 0x6940d34119829e 0x224402a889c829f) (w 0x10320bec011004a 0x99c01b85cb0d46 0x8fc27a85c30b22 0x22bc0238894806f))) (q (q (w 0x69e54081e6834b 0x154c1fd82c308a1 0x2cd42438c01118a 0x6c635f8589058e) (w 0x20a0dcc8e70b7d 0x21420ddc3850c96 0x21c4434803704c2 0x34f412b41bd8362)) (q (w 0x6c20e2c6bf16a2 0x6c60de80110d9a 0x69e0998593034d 0x69a0dec639158d) (w 0x69e0d88d0507d2 0x6c6431804710ad 0x6c437c80371139 0x22d403a41c78022)))))) (q (q (q (q (q (w 0x71c2d680471102 0x440d381a50022 0x225c4348002834b 0x220445a8002838f) (w 0x44001c1c7008e 0x1bc40e08512838f 0xf0c1bd81c70d9a 0x6960d38011034a)) (q (w 0x692057c0af01b9 0x261c05540dd865e 0xc140e185890aa2 0x148413e80ab8d7e) (w 0x35120d2c0dd109a 0x1c1f585f105be 0x148442681a507ce 0x9f435f80110c22))) (q (q (w 0x11b475741a581ba 0x3a20d3c4b5130e 0x35bc3f985530372 0x2c2074c30913b2) (w 0x154c093876713da 0x3e418281bb19ee 0x1afc0d380e701ea 0x3a405580110c22)) (q (w 0x39c07c830504fa 0x4430886bf034e 0x8b42c489fa8157 0xf9c1f58cd10be2) (w 0x4430881a50156 0x309402f40ab81ba 0x15444c3815502b6 0x11c45a88810386)))) (q (q (q (w 0x175a02fc5ad0022 0x70c2a88987184a 0x22d402f80f501ce 0x2ac2d680471102) (w 0x108c020405f8022 0x1d6c38584ab0842 0x108402040b18e76 0x1cfa074c75b0e16)) (q (w 0x22d2058c6110162 0x2202093c897008e 0xa0aac869008e 0xe008805f0156) (w 0x1bfc3ad80710081 0x13202fc7250e56 0x2b242f88a9300a6 0x82c193868d0d1e))) (q (q (w 0x4420e863b0c22 0x2b2402685f080a7 0xcac19383850d1a 0x403b8441005e) (w 0x148420e863b0c22 0x2124096402f8022 0xbc02f8053070a 0x25ec20e852101ee)) (q (w 0x2b5400889cd0c22 0x125407e826c805f 0x2a4c526868b0992 0x273420e86111512) (w 0x74c6ee404d8022 0x3d402681350232 0x25ec20e8ad5005e 0x1982017c0110c22))))) (q (q (q (q (w 0x1cd46a28789109a 0x17c46c385210582 0xfac646808b1592 0x18ec017844b000e) (w 0x3743088003083a 0x1e4d880038022 0x20403e84f10161 0x4430886cd04fa)) (q (w 0x14e4af80bc805f 0x17a4372853d0d21 0x1d1417182570bd6 0x3e421081d3001a) (w 0x9f402986c70612 0x20407a80e700fa 0x3600886110d9a 0x1bfc3a582e305dd))) (q (q (w 0x1c4402087570eba 0x3463385a312fe 0xbc0ea80530612 0x1f407380f501f2) (w 0x1844366827d0102 0x268c074400d8022 0x1b34308895f0e7e 0x3d407c80810022)) (q (w 0x6a45f2402f81ce 0x1042f586e70dca 0x3bb4191875d0d12 0x241412a8b7f0532) (w 0x340fd817f16be 0x20436680f501f2 0x23b2006c0110c22 0x7ec251404186de)))) (q (q (q (w 0x9f40068041005e 0x204008861100fa 0x49c3668074801b 0x3740038011001a) (w 0x160400d40078006 0xbcc366894508ce 0x107431d861118ce 0x4cc026400d8022)) (q (w 0x1c00886cd001a 0x1eea001c0dd0006 0xc3e187c7006e 0x3600283f0800f) (w 0xc00880470f9e 0x1e00187c3000e 0xd1c0378d790bc5 0x13d411f848b0152))) (q (q (w 0x1f1c28387bb0b86 0x1c4b280070006 0x8fc14280ae8037 0x6c3e7866309ea) (w 0xc3e380070a0e 0x10443718164800f 0x286c2c483b31802 0x144de87b109e2)) (q (w 0xc02387cf0f92 0xc3e18011000e 0x23dc2d089548037 0x1afc18285531782) (w 0x236436e8471005f 0x64435f837b006f 0x1c3e480050036 0x443e180470f9e)))))))) (q (q (q (q (q (q (q (w 0xc5c459401b8006 0x16d41024041828a 0x150401c819a809b 0x1343e284c10432) (w 0x122c1f980410012 0x18443dd85c3070a 0x1f0c02387cf000e 0x6c14a80030022)) (q (w 0xe435f81888073 0x1f0c02387cf0036 0x138200dc0110006 0x10743e4800500ae) (w 0x4400386110036 0x1be43e740398006 0xe600187bb0072 0x1efc46c8191005d))) (q (q (w 0xdec0088611083a 0x27846ff81b2805f 0x25ec20e8a891526 0x2f62026c0110c22) (w 0x266c19280538366 0x44308897b083a 0x350c0298da280bf 0x18444bd841d06aa)) (q (w 0x13402f80cb0022 0x12c5be4053800a 0x5433480530422 0x17c071817b044a) (w 0x1abc0088611083a 0x10fa00ac005009a 0x12e25a8561145e 0xa143e080150f89)))) (q (q (q (w 0x3b43e4802f0f9e 0x14cc002801d0786 0xdec02585070d6a 0x1074001897b0072) (w 0x4400386110036 0x28a47728324802b 0x2a2434784cb0576 0x12c00a812f1176)) (q (w 0xbc1bd841d003a 0x44308897b0072 0x143e480070036 0x26cc4ab40078006) (w 0x7240df40158d7e 0x252a003c039000e 0xecc60083f50922 0x13c450d8589055a))) (q (q (w 0x187c357804501a2 0x18c35f845d0b72 0x18743e389bd0f62 0x4402387cf000e) (w 0x714384401b8006 0x3af408180730e36 0xcac41f830b005a 0x187410089d90646)) (q (w 0x34f4284401d8022 0xbe35f801116a2 0x16241a08d0116c5 0x276401787370e5e) (w 0x1f2400d87c50402 0x1c30e80470f9e 0x14ea00dc0110006 0x236425f801d0752))))) (q (q (q (q (w 0x6c1bd879b0dba 0x1403189bd09be 0x1afc003861d0f92 0xc00880470f9e) (w 0x187409487f28037 0x54c284402f8022 0x14fc1f6868b099a 0x2d8c3b186e31b2a)) (q (w 0x1cfc60084870346 0x286c2c484111a02 0x14049802f036a 0x1afc00d80070f92) (w 0x443e180470f9e 0x187403184df0006 0xc3e18011000e 0xdec0c880368073))) (q (q (w 0x6c3e480050072 0x1f0c02387cf0d7e 0x300200dc0030022 0x9cc14382350cb6) (w 0x1c2c386864d0e66 0x1e41858cf70db2 0xa7435f838500e6 0x9c4069851d19c6)) (q (w 0x1f0c02387cf0036 0x187400187c9000a 0x143a00dc011000e 0x1f5c4a581cf029e) (w 0x9042c08ac7005e 0x1cea01bc97b000a 0x164c1d983b106ca 0x6c00187c91522)))) (q (q (q (w 0xe600880070c3a 0xc2c0398079079d 0x27bc138851d053a 0x1be43e786bf0072) (w 0x1c30e80050f76 0x36a01cc0030022 0x1c01c87c9000a 0xbc39f40398006)) (q (w 0x1efc3b1897b0482 0x4430e87cb00ae 0x352c0af404d883a 0x10744bd83ed1dd2) (w 0x30fa029c7410eba 0x1402984b50ac2 0x29a202bc0110c3a 0x15940d983550462))) (q (q (w 0x14843f989d90ac2 0x4430e897b000a 0xbcc05c405f883a 0x3c640c684790efa) (w 0x25ec3f98d6f1bfe 0x18e20e80110c3a 0x13620e80150099 0x1be16b8ae50795)) (q (w 0x1e2436d86611e01 0x14c3a084471bfe 0x1074008861d00c6 0x10046e14053809a) (w 0x14c4038abf0e22 0x338c347853880a7 0x1eec1bd806f00a6 0x107402687cf0df2)))))) (q (q (q (q (q (w 0x1c30e801b0072 0x4400180050f92 0x1e0e08c0e8007 0x1b9200dc8690be5) (w 0xe632e822f13fe 0x18e3f680470fc1 0x36a2037c0251121 0xc3467b40718ac2)) (q (w 0x1de0a2800880eb 0x36001814b0019 0x41c480808f128d 0x114c135407d8006) (w 0x65406a803d0276 0x22e27a8003047e 0xc0b9816302ed 0x2be0a584ac8157))) (q (q (w 0x2e613e80b18006 0x2f60a1848902e9 0x2f2045c4df0115 0x2f629488d700fe) (w 0x52c00285f30115 0x3461e186f10006 0x34e0e485830b89 0x36e04882fd0a81)) (q (w 0x7740f085830f25 0x160410f40dd8006 0x215a045c08b01cf 0x23c48040bd817a) (w 0x2f427a80d50b22 0x8fc00180d10116 0x3600688568117 0x94448862f10c5)))) (q (q (q (w 0x39c05ec0110116 0x3605e85e5001a 0x94448897b1139 0x2f607380110116) (w 0x346001814b0925 0x13b400181dd00f9 0x2f44428c310a5e 0x22c01286b5001a)) (q (w 0x44045803b0022 0x244723879c801b 0x16b203ec00300d6 0x398c3ce408b8786) (w 0x160c5448d010256 0x3442d8003022e 0x2a4c3428e34817b 0x12c4f086db1176))) (q (q (w 0x2f43ec80890aca 0x52c42e800500fa 0x3442d841d0006 0x1f6008800d1c9e) (w 0x52c00288a900f5 0x2f61bd800d0006 0x52c00286f101a5 0x1f603e837b0006)) (q (w 0x340409585030f5d 0xc08b8c311512 0x229a069c00d115e 0x278426088bb025e) (w 0x15941c380db0096 0x52c00287ed0ba6 0x34457841d0006 0x12c0ee80d28097))))) (q (q (q (q (w 0x1f426f86f9007a 0x64004404b8006 0x170c20a853108a6 0x12c3048e7f1d06) (w 0xc03e800d0022 0x52c002807a8033 0xdec00c88970006 0x64045801910ae)) (q (w 0x3405e885a8033 0x12c62180108097 0x295c131404b8032 0x4c422882370832) (w 0xbdc1f0854f0aa6 0x37405187e50b86 0xe9416189bd090e 0x52c0028a911802))) (q (q (w 0x342c086bf0006 0xd3411b813080f7 0x34043d3407d8202 0x1604001800d0122) (w 0x4ec09f84e48117 0x774045816f0a82 0x170c5e889f50146 0x52c03d86091cfe)) (q (w 0x310c0088003001a 0x12e00c804b0022 0x12c00c88970161 0x24042a7808c80f7) (w 0xe9417e807d05ee 0x30c46808a1b0f4a 0x1b844de87e103ba 0xc03d88570032)))) (q (q (q (w 0x25ec44840198096 0x4400680190062 0x22a406888888097 0x6413085c680f7) (w 0x3403d408b8096 0x1f7a03dc04b0032 0xe944de833f00fa 0x16042e180191522)) (q (w 0x22c03d804b0006 0x170444e404b92f6 0x44018807b8006 0x340258019110a) (w 0xb9c2ea80868033 0x45c1e0841303c6 0x1a6418a8bd709f6 0x298c688815d0932))) (q (q (w 0x1024650816d047a 0x15640648d5118a2 0xec29484d10156 0x50c0088047001a) (w 0xf02018c0190006 0x179c0708349046e 0xf7a025c31709b2 0xc00683ef07b6)) (q (w 0x82018c0310032 0xc460e84530866 0x3600c8003001a 0x3400185290075) (w 0x892006c0110032 0x2e200cc117088a 0x234c02740218a0e 0x2cb405087d901c6))))))) (q (q (q (q (q (q (w 0x344427885370032 0x52c0028bd70b3a 0x24c2bb800d0006 0x109442d800f0072) (w 0x34283827d008e 0x50c2688ca10022 0x840018d510aee 0x1e740fa87f4801f)) (q (w 0x2f5c6888d01165a 0x235c03f85770006 0x35446508021001e 0xc0a1804709a2) (w 0x17cc42a400f8022 0x52c002800f00aa 0x44283827d0006 0x52c00280f0801f))) (q (q (w 0x72413e8003001a 0x3c0d885070033 0x5f2007c0110a0e 0x2154283827d015e) (w 0xc007852900aa 0x44006861d0022 0x2cb43b48174801f 0x32845eb8d1100fe)) (q (w 0x14a42688d510282 0x21412940218286 0x16243ef8d0103ba 0x5f402a86bf126e) (w 0x4402385070042 0x3430e8003001e 0x115c75e400f8022 0xcac347830b0802)))) (q (q (q (w 0x52c1008711107e 0x289a010c00d0006 0x5414e8cf70aa6 0x52c002804d006e) (w 0x90435f800d0006 0x338c3478d58802b 0xd943c1873b0cbe 0xc0a58005009a)) (q (w 0x23141d88c0111c6 0x338c02b4031801a 0x534160805f0d1e 0x3c64785ac806f) (w 0xc2c03980de8073 0xfb4072884d0a3a 0xecc1f0836d05fe 0x162450d8487074a))) (q (q (w 0x2efc35f87e103ba 0x1400685ad005e 0x1e9418180030296 0x3c00c88570072) (w 0x1e92017c4df0b7a 0xdb468083a51572 0x6ec00e85891436 0x52c26f802f1126)) (q (w 0x215c0ee85ad112e 0x3c00c87e10006 0x1ec442401d801a 0x3c00c8bbf003a) (w 0x744de85ac803b 0x25a00cc019001e 0x91425084a51426 0x276c5a289810976))))) (q (q (q (q (w 0x144cc401d8cc6 0xf0c378837b0296 0xbe001800d0032 0x1e7401886f90f5d) (w 0x642c18d010f52 0x160424380148063 0xc200ac0190d7e 0x6b40a84031805e)) (q (w 0x338a01cc3e1013a 0x1402988bb0d1e 0x3400c80030296 0x22bc30f80a48077) (w 0xdb409882b50076 0x218c01e8ba50072 0x76c05a801912f6 0x269201cc0150006))) (q (q (w 0x52c54488bb006e 0xde00c800d0006 0x3c01c801d0739 0x16f401b800303b6) (w 0x217437c84e2803b 0x640188583003a 0x8bc55f401d805e 0x68424f8044806f)) (q (w 0x181201cc09f05f6 0x31c1b48681033a 0x166c25d84a90942 0xc541b580b70a92) (w 0xe7433180c501de 0x4dc02e82b5006e 0x841b681db0b06 0x3400c817112f6)))) (q (q (q (w 0x1e401c800f0006 0x27641b680bb00d6 0x54100802110c6 0x2db408b897b10b2) (w 0x76c05a800d0032 0xbc001801d0062 0x1ac01c8150801f 0x27641b680bb07c2)) (q (w 0x1be445382010042 0x45c017897b0606 0x2d4006801916da 0x3c00a800303b6) (w 0x3400e8b6d0062 0x1f6400a8bac801f 0x3e017800f0fce 0x1c34388840716e1))) (q (q (w 0x1d6407d80eb0612 0x113c3b388e111ee 0x158c1be805105ae 0xde40e886f114b6) (w 0x52c00283c30536 0xc007800d12f6 0x8bc2f8401d8032 0x216c010c41d00ae)) (q (w 0x1d4378814b188a 0x1a140c086470fe6 0x216452381f9126e 0x224001856515e6) (w 0x64006800f030a 0x52c010401d803a 0xe00680190006 0x1be44538c45115d)))))) (q (q (q (q (q (w 0x60432389bd003a 0x1a140018a4703f2 0x2bcc03a87f3126e 0x3c1c38b410aca) (w 0x544484003801a 0x25ec001888b004a 0x3430e80110032 0x50c10b40038022)) (q (w 0xc2968496801b 0xc6c0888008801f 0xc187858d0902 0x56001827a8023) (w 0x6600180990f85 0x13040c584dd073d 0x114200ec3110006 0x862a785530712))) (q (q (w 0x121c3d887030246 0x2a440c38241158e 0xc3e486bf0b02 0x2a7400e8334805f) (w 0x44419d401d95a6 0x34ea018c0030626 0xfc23c846b08da 0xde30e86bf1b2a)) (q (w 0xa141a6823d0ce1 0x7201cc0030902 0xc2e4811d012a 0x125430386d8803b) (w 0x2934286868b13c2 0x2a2420e8a930092 0x1f1c77b836d0ce2 0x35c2b884810256)))) (q (q (q (w 0x64002801d0072 0x32008c0030022 0x1e32006c003023a 0xa141bb8145028e) (w 0x11c187831b001a 0x8200ec0030032 0x160462188d9090e 0x187435f8ac70482)) (q (w 0xc053836d023a 0x12342ad83188043 0x2bbc10e8021007a 0x137c35880950f72) (w 0x582010c003061e 0x261c5b281fd18da 0x1eec66981c9090a 0x9ec091817b044a))) (q (q (w 0x1f2430e86b10b7a 0x4401087c7083a 0xe600180d7000a 0xe43d88565139d) (w 0x4400280210a66 0x1532008c01d0a0e 0x1b416c802d0bd6 0x28545b3861d11ea)) (q (w 0xa7c2bd8036803b 0xc30e8081171e 0x9ac0b488408043 0x56a01bc23d04ce) (w 0xe60e48a41019a 0x2401dc4c1006d 0xc3c18d86b10062 0xfe00185c90ae2))))) (q (q (q (q (w 0x15341ec85eb11e9 0x4016802b05b2 0x32c38e8731020a 0x3b544aa81590e76) (w 0x9f40e48b6716ca 0x72000c0030102 0x137c000885b0386 0x9ec0c2827d01ae)) (q (w 0x76001803f0d9a 0x6c4366827d01fd 0x4401f801d04f6 0x4031401d8006) (w 0x1b3413e81c90136 0xc6c0a380088057 0x1f6401981830082 0xb6001830f0fc2))) (q (q (w 0x84095818f0361 0x16f42b281cd142a 0xac01680030d9a 0xfc26f827d003a) (w 0x14ec041401d8022 0xcbc00e402191b2 0x4601f861d0022 0x226c04a8e3910c1)) (q (w 0x1f3408e898d001a 0x21fa00ec0030022 0x15c4018831b0076 0x4418786b10b92) (w 0x30c310402b8006 0x15842a9807106e2 0xb62c48a3313a2 0x38c18d8a5f0b15)))) (q (q (q (w 0x20418786b102b6 0xf0c00e889b0056 0xfe00180110392 0xcc459831b14bd) (w 0xc3c44d803f10c2 0xaa01fc0030022 0x11601f801d174e 0x218413d8f030fd5)) (q (w 0xac040803f008a 0x46001801d0022 0x18841e68c151b4d 0x261c32e8763089e) (w 0x75c563830518da 0xc14016401d8d7e 0x1f1c3e7802b8d7e 0x3c01480050f92))) (q (q (w 0x72400886f70d6a 0xc401b8008807f 0xc6c35885c90ae2 0xb2022c003061e) (w 0xc1413e88690392 0x265c44e88950d7e 0x18ac50b8045007e 0xb600880290dee)) (q (w 0xb442b8997035d 0x18ac37d8a17008a 0x3e00886b5001e 0xc3e1809510ad) (w 0x15941ca80428023 0xcda016c003109e 0xc19d403f8006 0x11600183768087))))))))) (q (q (q (q (q (q (q (w 0xcd2024c0030671 0xc091404d8006 0x1460018108809f 0x492029c0030221) (w 0xc35640558006 0x17600186b280af 0xc3a02fc0030d61 0xc10e406d8006)) (q (w 0x1ce00188c280e3 0x43a03ac0031389 0xc4b540798006 0x1f6001812080f7) (w 0x26e203fc0031439 0xc51c40838006 0x21e0018a74810b 0x203a044c003153d))) (q (q (w 0xc3c7408b8006 0x24600187b2811b 0x4f2049c003136d 0xc55740978006) (w 0x26e00189a68133 0x2b4204ec0031585 0xc56e409f8006 0x2960018aee8147)) (q (w 0x2392055c00315f1 0xc57f40af8006 0x2d60018b0a8163 0x23f205bc0031319) (w 0xc5ae40b98006 0x2f600181668177 0xa7a061c0030b15 0xc33840c78006)))) (q (q (q (w 0x32e00180d68193 0x432066c0030f71 0xc0f640d18006 0x356001891881a7) (w 0x452019c0030065 0xc08e40d78006 0x376001828e81b7 0x47a06fc0030729)) (q (w 0xc2e440e18006 0x256001809481cb 0x852073c003031d 0xc0c940e98006) (w 0x3b6001820e81d7 0x2b2077c0030809 0xc32740ad8006 0x3d6001857081e3))) (q (q (w 0x29a07bc0030901 0xc22c40a78006 0x3ee001855a81f3 0x67a07ec0030b19) (w 0xc22f41018006 0x9e00180268207 0x11ba009c0030025 0x38400440038006)) (q (w 0x205c38a800681c3 0x1e35f83af0382 0x2272037c06f111d 0x1f3a082c89b004a) (w 0x2182083c7cd004a 0xec06941098362 0x3d4072800f0f82 0x3c4004403b81ee))))) (q (q (q (q (w 0x34e072805f014a 0xdb400788d9020d 0x3c607e80d301ea 0x15a407886f70235) (w 0x3dc07e80d3016a 0x25ec00c40b58076 0x150201dc03b016a 0xb540ad806b0982)) (q (w 0x3d41b680e507a6 0xec0e480f701c6 0x27c06880088077 0x99a05ac0f700da) (w 0x3c62e1807d046e 0x39400788550982 0x1f6207bc03b01ea 0x34c05a87bb01e6))) (q (q (w 0x3d41b680fd0202 0x41a079c0f70076 0x443e387cd1886 0x218a086c0cb001e) (w 0x27e4012810f9c2e 0x3dc007810d10c2 0x215c01b80b501a6 0x3d426080f101e6)) (q (w 0x43a086c03b01ca 0x4343dd89f90dee 0x34c05a80f110ae 0x3d407284c1006e) (w 0xde07980f70076 0x17c001842b1a49 0x201dc1c900da 0x16f45b280210702)))) (q (q (q (w 0x184c4aa8ed50a0e 0x72403780cb1112 0x223c01d87c1006e 0xac4484001801e) (w 0x141c13e81c90dee 0x4065888910ca 0x35c0614001801e 0x10d45ee8b168043)) (q (w 0x255476a873f18e2 0x141c13e81c916ca 0x18a015c0370002 0xe9406b83cd0702) (w 0x29448080030186 0xac0e483c300be 0xa94083403b8a0e 0x9f400081550076))) (q (q (w 0x3c01b81c90a0e 0x35c522402b8056 0x17c05288730186 0xee01580010786) (w 0x21f40e48dc117a5 0xb7401580cb115a 0x2d60008567006e 0xdc439d8b37006d)) (q (w 0xb5c16e80b511b2 0x4283827d0392 0xdc01d87cd10fa 0xebc0e483d10056) (w 0x30425d80b28077 0xe040b482af0792 0x18402d87eb00e6 0x2406b807109ae)))))) (q (q (q (q (q (w 0x2dc075816b015e 0x294439800301f6 0xf0c01b806d00be 0xac01d88b90392) (w 0x1d4416e80688077 0x72401b805b8aba 0x21f4000850704fa 0xec3e68dbb0056)) (q (w 0x72402d403b8056 0xdc43e850704fa 0xec1d280030f9a 0xf4a02dc0010056) (w 0xc3e6805b06fe 0x72401b803b074a 0x21f4000850704fa 0x28d43e7402b8056))) (q (q (w 0xac00086f716de 0x107c51a88808077 0xac283827d0dee 0x601b803b0002) (w 0xae00089650031 0x3c01dc97b00dd 0xac58b806e80b7 0x642c181c9001e)) (q (w 0x2c5c332402b8002 0x72400785830056 0x1a00cc0010032 0x1e01b801904fa) (w 0x1a015c3311109 0x400c802b10d2 0x412003c965001e 0x40078007174e)))) (q (q (q (w 0x24fa015c0370032 0x190400c4061801e 0x1c03080010216 0x2543e040018056) (w 0x4007800790aa 0x62015c5b70033 0x254083401992f6 0x64000800f0212)) (q (w 0x38c57a40198056 0x2404f80890fbe 0xcc0208045028e 0x3c42a8885017a) (w 0x64000803700da 0x2407180888057 0x204095814702ae 0x1b4019804101ce))) (q (q (w 0x21a43144045806e 0x114428862880c3 0x6413e800100c2 0x265c01b402b8056) (w 0x116320888e806f 0xae01580370031 0x27c5e18e4b00c5 0x39c09581470012)) (q (w 0x41408480330082 0x1bc00c800100da 0xac02d800f0056 0x2fc16387ba8033) (w 0x400c800f16de 0x644ef800110ae 0x1ff4010402b8002 0x385c3dd80a1014a))))) (q (q (q (q (w 0x2154015805f0c82 0x644ef8001001e 0x600c86fb0002 0x17405c809b0011) (w 0x2e0058112801f 0x6602980550011 0x17402a80e90085 0x2402980c28043)) (q (w 0x24c07e802114be 0x223c02e800d0f9a 0x4370806d0016 0x30a005c27d0036) (w 0x840048053028a 0x6e02e806d01fa 0x6c015c0930f75 0x2c42a8857001a))) (q (q (w 0x22a005c0010dc2 0x3b4062400d86da 0x14404e804d06c6 0x2a019c0f90012) (w 0x21444224037946a 0xca005c00b006e 0x3a402640379552 0x3f4080800e80a3)) (q (w 0x2543e0800f80da 0x2402a805080a7 0x3a4020800880a3 0x31a020c0fd01da) (w 0x162407e8041005a 0x2c029800f1116 0x14605c8050805b 0x1f0400a8bd10f61)))) (q (q (q (w 0xb400580950126 0x344070402d8002 0x3f4020804d00a7 0x213c163404181be) (w 0xb42db84df0082 0x24c2db40418016 0xb601680410002 0x225c3708c3108fd)) (q (w 0x543f083c30022 0x221405588928023 0x4016800b0022 0x162458b888e8023) (w 0x2543e6800f0386 0x443e6889b0126 0x2e000800b012a 0x1da007c0cf1465))) (q (q (w 0x14c03d80b101d2 0x1b84005805701fa 0x8dc21d83468023 0xbac03686e1012e) (w 0x28ca008c01110ae 0x2c043ec402d909e 0xb442c88550f76 0x5e450b8065109e)) (q (w 0x10600080110016 0x1561a5823d0031 0xe643f08e731765 0x1ad4008804110ae) (w 0x344f540118016 0x4437d800a801b 0x10608181968023 0x24429386b500da))))))) (q (q (q (q (q (q (w 0x16e000800b0a4e 0x1b8406b81430161 0x18651a866480bf 0x17e005805700bd) (w 0x17c0088093001d 0x17c015800100b6 0x352007c0010022 0x216442a805f87fa)) (q (w 0x40328609005a 0x1f045f487b0805b 0xac00080931ce6 0x2c008800f005a) (w 0x2c37d800100b6 0x1b400b8040801f 0x1f0a00bc6b50a4e 0x4435a83990126))) (q (q (w 0x2e000800b001e 0x2fca007c64110a9 0x29ec1a3401180da 0x1b42c08097046e) (w 0x460987e28057 0x304c5f987e4805b 0x1604015806d005a 0x4442d402b8052)) (q (w 0x2c2c0802b10b2 0xae3cf80010052 0x19940308dc70395 0x3864443402d8b02) (w 0x1e402440418002 0x2641a38053046e 0x15c3ef8a1b074a 0x304c0eb8e1700da)))) (q (q (q (w 0x3c005802d0b02 0x1e7c015800b005a 0xae0418226801f 0x2c40418a53044d) (w 0x2e6c1278818805b 0x24403681c9019a 0x126000852d01b6 0x1243e280110f8d)) (q (w 0x1e7c014800b0b02 0x2c7c06e40118002 0x15c03d8083044e 0x72024c00100da) (w 0x304c3ed87e50fce 0xb4051401d8b02 0x52c036801d009e 0x2c28386e10022))) (q (q (w 0x1e7c02b8029001e 0x6dc04340118002 0x36c03680ef0092 0x15c35a85810a5a) (w 0x7454c87ba803b 0x3c005801110b6 0x184007c79f0052 0x154c72b40118f3e)) (q (w 0x385c4328a050b56 0x75c02088d30742 0x1afc35a800b0b02 0x46007879f0022) (w 0x4442a8dc710b5 0x16043cf8029001e 0x185c017400f8016 0x143e680271886))))) (q (q (q (q (w 0x402e80950786 0x322c0de825c8023 0x3c00886bf0b02 0x25ec3e040118016) (w 0x1904443401d812a 0x87c444402d8002 0x310c2c0802d0156 0x1e041fc8476805b)) (q (w 0x222c161865f018e 0x25ec6008b8f110e 0x187404086cd118a 0x42c08c43005a) (w 0x2c008801d008a 0x2e00786fb001e 0x2c2007c0990031 0x46036805d00aa))) (q (q (w 0xf4403582d50151 0xd2c09581c902b2 0x1b411f8347074a 0xb60258008803b) (w 0x3f400180ad006d 0x2543ec402f812a 0xac02140378f62 0x2543e6402b8002)) (q (w 0x3a40cc404190c2 0x29c00a87ba808b 0x142003c007006e 0x11c3e740498202) (w 0x6aa025c00b0f86 0x84041889d1202 0x1b402e801b01b6 0xbc082401b8016)))) (q (q (q (w 0xf0c025801b004a 0x234505401b8016 0x25c064802f8012 0x1f3c1a38237047a) (w 0x1b4010805d050a 0x100c061404b8016 0x174010804b01b6 0x6c01d804b80da)) (q (w 0x42f28bfd0786 0xefc033401b8016 0x64017403b80da 0x1fb411e8038805f) (w 0x10c071804f0032 0x17426f806d007a 0x17401740398016 0x4ac5008084805f))) (q (q (w 0xbc11e834b068e 0x8401c803b012e 0x17945fe83c300ba 0x400d81c900da) (w 0x14c3d5802c8073 0x8e2016c00b01fa 0x1c14026873b06da 0x1c54016802301d2)) (q (w 0x9fc0318053163a 0x227407e84231832 0x229c73e85b512f6 0x1bc01288b51102) (w 0x17941e1801b0072 0x6e000800b0392 0x4e4076819900e5 0x8f41a5834700b2)))))) (q (q (q (q (q (w 0x1740108097005e 0xca011c03b00da 0x7243e680031796 0x6c45c803b01fa) (w 0x297c0d540038016 0x2c45c80ed01d2 0x14c03c804c805b 0xc58088a4805f)) (q (w 0xb401787eb0ad2 0x1bc01d810501fa 0x2ff400d88b90046 0x400583c30bca) (w 0x21cc62980ae8007 0x2a12016c001114a 0x1f3401680f900f2 0xc261803b114a))) (q (q (w 0x6c45c802300de 0x2c1e185e517fa 0x8c0378b190002 0x17945fe801b1172) (w 0x400580030786 0x22bc02580248007 0x6e000800b17fa 0x100c047804501f1)) (q (w 0x8fc1a58347050a 0x9200dc06d0036 0x2c5fe88af0046 0xc00d801d0002) (w 0x1640cc401b8786 0x174018803f0012 0x4c456401d80da 0x2c001801b1172)))) (q (q (q (w 0x1ec00e800e8007 0x224401e80110042 0x1bdc005800300da 0x2b6c06a400f8006) (w 0x22bc306800f0023 0x2c45380030052 0xe00186f70002 0x8f417283b9003d)) (q (w 0x1cc018800900fa 0x1bc01e805d0042 0x2c036800310c6 0x229c05588b88013) (w 0x26000800b0012 0xd2c4e480ed0039 0x84001823f068e 0x2ec024400f80da))) (q (q (w 0x1bc0078bfd0046 0x3e00580010012 0x3c26f80250069 0x277c004c0030012) (w 0x22001c00b0006 0x24a001c0030df6 0x2c06687cf174e 0xf52004c0010006)) (q (w 0x15941dc8243091e 0x1fb403e8019039a 0x218c00a80730086 0x1b406687cf0012) (w 0x26005805d007a 0x1742158b4101fd 0x3fa007c00300da 0xc002800f0f92))))) (q (q (q (q (w 0x141978092800b 0xe72002c0030002 0x1d41df893d18aa 0x1b40c28015000e) (w 0xda003c001004e 0x16b42c1800715ae 0x2c0028009008e 0x1c37b8040800f)) (q (w 0x16b2003c009000a 0x3e0058047065e 0x1be443080170005 0x2ec04881488027) (w 0x4c430853300fe 0x2a6442d40158002 0x6401540178052 0x5c03f80bb14a6))) (q (q (w 0xc036814b00ba 0x3c00985ad002a 0x2400280070296 0x141c04940058016) (w 0x1403786651386 0x1600580030002 0x1864008400789be 0x2c00288b9114e)) (q (w 0x17a004c0010006 0x1401288a50c36 0x2400080070006 0x36456d800c8013) (w 0x229c01488af0c1e 0x400280030016 0x22000c009000e 0x10dee)))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h48 h58 h59 h62 h64 h91 h92 h100 h120 h123 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749861 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3992,(R u1 Z3 1),(R u1 Z3 1)⟩,Z898,(R u36 Z1728 36),(R Z2642 u123 123)⟩,⟨⟨(R u36 Z161 36),Z4101,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1060 85),(R u101 Z1941 101),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z480,(R u120 Z1227 120),Z2167,Z3318⟩,⟨(R (R Z668 u69 69) u79 79),(R u62 Z1516 62),(R u48 Z2388 48),Z3820⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4016,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z929,(R u36 Z1775 36),Z2675⟩,⟨⟨Z288,Z4142,Z288,Z288⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R u121 Z2942 121)⟩,⟨Z503,Z1305,(R Z2220 u123 123),Z3418⟩,⟨Z723,(R Z1551 u126 126),(R u48 Z2439 48),Z3905⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,Z972,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z402,(R u21 Z1142 21),Z2064,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z547,(R u91 Z1378 91),(R u101 Z2304 101),Z3525⟩,⟨(R u15 Z783 15),(R Z1603 u79 79),Z2554,Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1022,(R u101 Z1901 101),(R Z2830 u56 56)⟩,⟨Z455,(R Z1205 u56 56),Z2122,Z3211⟩,⟨Z595,(R u85 Z1482 85),(R u62 (R u48 Z2343 48) 62),Z3645⟩,⟨Z820,(R Z1653 u92 92),Z2592,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3998,(R u1 Z15 1),(R u1 Z15 1)⟩,Z904,Z1755,Z2647⟩,⟨⟨Z175,Z4117,Z175,Z175⟩,(R u85 Z1065 85),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨Z488,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z683,(R u62 Z1520 62),(R u48 (R u15 Z2392 15) 48),Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4021,(R u1 Z40 1),(R u1 Z40 1)⟩,Z933,Z1791,Z2682⟩,⟨⟨(R Z298 u69 69),Z4148,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1107 85),(R u101 Z1999 101),(R u121 Z2974 121)⟩,⟨Z510,(R (R Z1313 u58 58) u154 154),Z2253,Z3491⟩,⟨(R u15 Z734 15),Z1557,(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3912⟩⟩,⟨⟨⟨Z88,Z4044,Z88,Z88⟩,Z985,(R u37 Z1875 37),(R u62 Z2770 62)⟩,⟨Z406,(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z3143 121)⟩,⟨(R Z560 u79 79),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u101 Z2317 101),Z3548⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R Z1627 u28 28) u160 160),(R (R Z2565 u58 58) u178 178),Z3934⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4083,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u37 Z1907 37),(R u120 Z2840 120)⟩,⟨Z463,(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z604,(R u85 Z1493 85),(R u62 Z2348 62),Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),Z2610,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,Z921,(R Z1760 u100 100),(R u36 Z2655 36)⟩,⟨⟨Z184,Z4123,Z184,Z184⟩,(R u85 Z1073 85),(R u37 Z1970 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z495,(R u121 Z1268 121),Z2198,Z3352⟩,⟨Z708,Z1532,Z2399,Z3895⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4027,(R Z61 u130 130),(R Z61 u130 130)⟩,Z946,(R Z1813 u100 100),(R u120 Z2691 120)⟩,⟨⟨Z336,Z4156,Z336,Z336⟩,(R u85 Z1111 85),(R u48 (R u36 Z2016 36) 48),(R u121 Z2981 121)⟩,⟨(R u15 Z517 15),Z1331,(R (R Z2271 u100 100) u112 112),Z3501⟩,⟨(R (R u15 Z747 15) u143 143),(R u15 Z1569 15),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3918⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4065,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1011 u28 28) u148 148),(R u101 Z1889 101),(R u120 Z2791 120)⟩,⟨(R u1 Z421 1),(R u85 Z1170 85),(R u121 Z2093 121),(R u62 Z3166 62)⟩,⟨Z576,Z1447,(R u48 Z2330 48),Z3598⟩,⟨(R u48 Z793 48),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2573,Z3941⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4089,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1044 21),(R u37 Z1913 37),Z2851⟩,⟨Z471,Z1219,Z2152,(R u128 Z3246 128)⟩,⟨Z613,(R u62 Z1504 62),(R (R Z2378 u112 112) u126 126),Z3701⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u59 59) u179 179),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4008,(R u65 Z26 65),(R u65 Z26 65)⟩,Z925,(R u36 Z1770 36),Z2662⟩,⟨⟨Z247,Z4128,Z247,Z247⟩,(R u21 Z1078 21),(R Z1983 u167 167),(R u121 Z2934 121)⟩,⟨Z499,(R u121 Z1280 121),Z2205,Z3390⟩,⟨Z719,Z1543,Z2425,Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4033,(R u65 Z65 65),(R u65 Z65 65)⟩,Z968,(R u36 Z1825 36),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z372,Z4166,Z372,Z372⟩,(R u21 Z1131 21),(R u48 (R u36 Z2029 36) 48),(R u128 Z3095 128)⟩,⟨(R u15 Z530 15),(R Z1337 u92 92),(R u37 Z2278 37),Z3519⟩,⟨(R u15 Z778 15),(R u91 Z1584 91),(R u121 Z2516 121),Z3923⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4071,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1015 u28 28) u148 148),(R u101 Z1894 101),Z2806⟩,⟨(R u65 Z443 65),Z1188,(R u121 Z2106 121),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u21 Z1458 21),(R u62 Z2339 62),Z3635⟩,⟨(R u48 Z797 48),(R u128 Z1641 128),Z2588,Z3946⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4093,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u21 Z1049 21),(R u101 Z1936 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨Z475,(R u120 Z1223 120),Z2159,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R Z617 u92 92),Z1512,(R u48 Z2383 48),Z3810⟩,⟨Z883,(R u36 Z1724 36),Z2630,Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3995,(R u1 Z6 1),(R u1 Z6 1)⟩,Z899,Z1729,(R Z2644 u123 123)⟩,⟨⟨Z162,Z4102,Z162,Z162⟩,(R u85 Z1061 85),Z1957,(R u120 Z2908 120)⟩,⟨Z481,(R u120 Z1228 120),Z2168,Z3319⟩,⟨(R (R Z670 u69 69) u79 79),Z1517,(R u48 (R u15 Z2389 15) 48),Z3821⟩⟩,⟨⟨⟨Z35,Z4017,Z35,Z35⟩,Z930,Z1782,Z2677⟩,⟨⟨Z291,Z4143,Z291,Z291⟩,(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2943 121)⟩,⟨Z504,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2221 u123 123),Z3420⟩,⟨(R u15 Z727 15),(R Z1552 u126 126),(R u48 Z2444 48),Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u91 Z979 91),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z403,(R u21 Z1144 21),(R u57 Z2067 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u91 Z548 91),(R u91 Z1381 91),(R u101 Z2310 101),Z3545⟩,⟨(R u48 (R u15 Z784 15) 48),Z1606,Z2560,Z3930⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4078,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1031,(R u101 (R Z1904 u69 69) 101),(R u120 Z2837 120)⟩,⟨Z459,(R Z1206 u56 56),Z2124,Z3231⟩,⟨Z598,(R u85 Z1487 85),(R u48 Z2344 48),Z3661⟩,⟨(R (R Z827 u79 79) u112 112),Z1659,Z2593,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4001,(R u1 Z16 1),(R u1 Z16 1)⟩,Z906,Z1756,Z2649⟩,⟨⟨Z178,Z4118,Z178,Z178⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨Z489,(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z694 u142 142),Z1521,Z2394,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4023,(R u1 Z43 1),(R u1 Z43 1)⟩,Z934,Z1808,(R u120 Z2684 120)⟩,⟨⟨Z300,Z4149,Z300,Z300⟩,(R u85 Z1108 85),(R u101 Z2000 101),(R u121 Z2975 121)⟩,⟨Z512,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2259,Z3495⟩,⟨(R u15 Z743 15),(R u15 Z1561 15),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4045,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,(R u37 Z1878 37),(R u62 Z2771 62)⟩,⟨(R u1 Z408 1),(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z3144 121)⟩,⟨Z565,(R (R (R u91 Z1391 91) u92 92) u123 123),(R u101 Z2322 101),Z3551⟩,⟨Z789,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3935⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R Z1039 u92 92),(R u37 Z1908 37),(R u120 Z2841 120)⟩,⟨Z465,Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z606,Z1496,Z2362,Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),Z2613,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4005,(R u65 Z22 65),(R u65 Z22 65)⟩,Z922,(R Z1761 u100 100),Z2656⟩,⟨⟨(R Z189 u100 100),Z4125,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u121 Z2931 121)⟩,⟨Z496,(R u121 Z1271 121),Z2200,Z3357⟩,⟨Z713,Z1537,(R u15 Z2401 15),Z3896⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4028,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z957 u27 27),(R Z1814 u100 100),(R Z2697 u100 100)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4157,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1128,(R u48 Z2020 48),(R u121 Z2982 121)⟩,⟨(R u15 Z519 15),Z1334,(R (R Z2274 u100 100) u112 112),Z3505⟩,⟨(R (R u15 Z748 15) u143 143),(R u15 Z1573 15),Z2488,Z3920⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4066,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1012 u148 148),(R u101 Z1890 101),(R u120 Z2792 120)⟩,⟨(R u65 Z434 65),(R u85 Z1171 85),(R u121 Z2096 121),(R u62 Z3167 62)⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1449 21),(R u62 (R u48 Z2332 48) 62),Z3610⟩,⟨Z794,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2577,Z3942⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4090,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1045 21),(R u37 Z1915 37),Z2858⟩,⟨Z472,Z1220,Z2154,(R u128 Z3247 128)⟩,⟨(R Z614 u92 92),(R u62 Z1507 62),(R (R Z2379 u112 112) u126 126),Z3703⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u59 59) u179 179),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,Z926,(R u36 Z1771 36),(R u36 Z2663 36)⟩,⟨⟨(R Z272 u5 5),Z4130,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1079 21),(R u101 Z1985 101),(R u121 Z2939 121)⟩,⟨Z500,Z1288,Z2214,Z3412⟩,⟨Z720,(R Z1548 u126 126),(R (R Z2430 u79 79) u112 112),Z3901⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4035,(R u65 Z66 65),(R u65 Z66 65)⟩,Z969,(R u36 Z1830 36),(R u37 (R u21 Z2719 21) 37)⟩,⟨(R Z375 u136 136),(R u21 Z1132 21),(R u120 Z2047 120),(R (R Z3102 u92 92) u123 123)⟩,⟨(R u91 Z541 91),(R Z1338 u92 92),(R u37 Z2281 37),Z3521⟩,⟨(R u15 Z780 15),(R u91 Z1586 91),Z2537,Z3925⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1016,(R u101 Z1895 101),Z2823⟩,⟨(R u65 Z446 65),Z1190,(R u121 Z2109 121),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u21 Z1461 21),(R u48 Z2340 48),Z3639⟩,⟨Z814,(R u128 Z1642 128),Z2589,Z3947⟩⟩,⟨⟨⟨Z158,Z4094,Z158,Z158⟩,(R u21 Z1050 21),(R u101 Z1937 101),(R u128 (R u120 Z2896 120) 128)⟩,⟨Z476,(R u120 Z1224 120),Z2164,(R u128 (R u120 Z3308 120) 128)⟩,⟨Z650,(R u62 Z1513 62),(R u48 Z2385 48),Z3813⟩,⟨Z894,(R u36 Z1725 36),Z2636,Z3989⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3996,(R u1 Z7 1),(R u1 Z7 1)⟩,Z901,Z1732,(R Z2645 u123 123)⟩,⟨⟨Z172,Z4114,Z172,Z172⟩,(R u85 Z1062 85),Z1958,(R u57 Z2923 57)⟩,⟨Z484,Z1229,Z2169,Z3321⟩,⟨Z671,(R u62 Z1518 62),(R u48 Z2390 48),Z3823⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4019,(R u1 Z37 1),(R u1 Z37 1)⟩,Z931,Z1783,(R u120 Z2678 120)⟩,⟨⟨Z293,Z4145,Z293,Z293⟩,(R u85 Z1103 85),(R u101 Z1997 101),(R u121 Z2944 121)⟩,⟨Z505,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2222 u123 123),Z3488⟩,⟨(R u15 Z730 15),Z1553,(R u48 Z2450 48),Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4042,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z980 91),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z404,(R u85 Z1157 85),(R u57 Z2070 57),(R u57 Z3117 57)⟩,⟨(R u91 Z554 91),(R u91 Z1384 91),(R u101 Z2311 101),Z3546⟩,⟨(R u15 Z785 15),Z1608,(R (R Z2562 u58 58) u178 178),Z3932⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4081,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1036 u92 92),Z1905,(R u120 Z2838 120)⟩,⟨Z460,Z1213,Z2126,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z600,(R u85 Z1488 85),(R u62 (R u48 Z2345 48) 62),Z3663⟩,⟨(R (R Z828 u79 79) u112 112),(R u37 (R u1 Z1666 1) 37),Z2594,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,Z1757,(R u36 Z2650 36)⟩,⟨⟨Z179,Z4119,Z179,Z179⟩,(R u85 Z1068 85),(R u37 Z1962 37),(R u57 Z2927 57)⟩,⟨Z491,(R Z1256 u27 27),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z697 u142 142),Z1527,(R u15 Z2395 15),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4024,(R u1 Z44 1),(R u1 Z44 1)⟩,Z936,Z1809,(R u120 Z2686 120)⟩,⟨⟨(R u15 Z309 15),Z4151,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1109 85),Z2009,(R u121 Z2976 121)⟩,⟨(R u15 Z513 15),Z1319,Z2265,Z3496⟩,⟨(R (R u15 Z745 15) u143 143),Z1562,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4047,(R u1 Z91 1),(R u1 Z91 1)⟩,Z995,(R u37 Z1879 37),(R u62 Z2773 62)⟩,⟨(R u1 Z411 1),(R u85 Z1168 85),(R u57 Z2083 57),(R u121 Z3150 121)⟩,⟨Z566,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2325,Z3557⟩,⟨(R u48 Z790 48),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3937⟩⟩,⟨⟨⟨Z147,Z4087,Z147,Z147⟩,(R Z1040 u92 92),(R u37 Z1910 37),Z2849⟩,⟨Z469,(R u120 Z1217 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 Z3240 128)⟩,⟨Z609,Z1500,Z2373,Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u59 59) u179 179),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R Z1762 u100 100),(R u36 Z2657 36)⟩,⟨⟨(R Z190 u100 100),Z4126,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1076,(R u37 Z1972 37),(R u121 Z2932 121)⟩,⟨Z497,(R u121 (R u91 Z1274 91) 121),Z2201,Z3376⟩,⟨Z714,Z1538,(R u15 Z2402 15),Z3898⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4029,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z962 u27 27),(R u36 Z1819 36),Z2700⟩,⟨⟨Z353,Z4160,Z353,Z353⟩,Z1129,(R u48 (R u36 Z2022 36) 48),Z3052⟩,⟨Z521,(R Z1335 u92 92),(R (R Z2275 u100 100) u112 112),Z3506⟩,⟨(R (R u15 Z749 15) u143 143),(R Z1575 u27 27),(R u57 Z2490 57),Z3921⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4068,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1013 u28 28) u148 148),(R u101 Z1891 101),(R u120 Z2795 120)⟩,⟨(R u65 Z440 65),Z1182,(R u121 Z2100 121),(R u62 Z3178 62)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1452 21),(R u48 Z2333 48),Z3613⟩,⟨(R u48 Z795 48),Z1635,Z2583,Z3943⟩⟩,⟨⟨⟨Z155,Z4091,Z155,Z155⟩,(R u21 Z1046 21),(R u101 Z1932 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨Z473,(R u120 Z1221 120),Z2155,(R Z3263 u123 123)⟩,⟨(R Z615 u92 92),(R u62 Z1510 62),(R (R Z2381 u112 112) u126 126),Z3756⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R (R Z2620 u59 59) u179 179),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,Z927,(R u36 Z1773 36),(R u36 Z2667 36)⟩,⟨⟨Z284,Z4132,Z284,Z284⟩,(R u21 Z1080 21),(R u101 Z1986 101),(R u121 Z2940 121)⟩,⟨Z501,Z1294,(R Z2217 u123 123),Z3415⟩,⟨Z721,(R Z1549 u126 126),(R (R Z2432 u79 79) u112 112),Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z970 91),(R u36 Z1831 36),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z400,(R u21 Z1133 21),(R u120 Z2053 120),Z3105⟩,⟨Z542,Z1339,(R u37 Z2287 37),Z3522⟩,⟨(R u48 (R u15 Z781 15) 48),(R u91 Z1592 91),Z2541,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4073,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1019,(R u101 Z1896 101),Z2824⟩,⟨(R u65 Z447 65),Z1193,Z2112,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z592,(R u85 Z1475 85),(R u62 (R u48 Z2341 48) 62),Z3641⟩,⟨Z815,(R u128 Z1648 128),Z2590,Z3948⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4097,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u21 Z1052 21),(R u101 Z1938 101),(R u128 (R u120 Z2900 120) 128)⟩,⟨Z478,Z1225,Z2165,(R u128 (R (R Z3313 u112 112) u126 126) 128)⟩,⟨Z651,Z1514,(R u48 (R u15 Z2386 15) 48),Z3816⟩,⟨Z896,(R u36 Z1726 36),Z2639,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3997,(R u1 Z11 1),(R u1 Z11 1)⟩,Z903,Z1737,(R Z2646 u123 123)⟩,⟨⟨Z173,Z4116,Z173,Z173⟩,(R u85 Z1064 85),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨Z486,Z1235,Z2170,Z3322⟩,⟨Z674,(R u62 Z1519 62),(R u48 (R u15 Z2391 15) 48),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4020,(R u1 Z39 1),(R u1 Z39 1)⟩,Z932,Z1785,(R u120 Z2680 120)⟩,⟨⟨(R Z296 u69 69),Z4147,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1104 85),(R u101 Z1998 101),(R (R u121 Z2945 121) u123 123)⟩,⟨Z506,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2252,Z3489⟩,⟨(R u15 Z731 15),(R u15 Z1556 15),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3911⟩⟩,⟨⟨⟨Z87,Z4043,Z87,Z87⟩,(R u91 Z982 91),(R u37 Z1873 37),Z2753⟩,⟨Z405,(R u85 Z1158 85),(R u57 Z2074 57),(R u57 Z3118 57)⟩,⟨(R u91 Z558 91),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u101 Z2316 101),Z3547⟩,⟨(R u48 (R u15 Z786 15) 48),Z1620,(R (R Z2563 u58 58) u178 178),Z3933⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4082,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1037 u92 92),(R u37 Z1906 37),(R u120 Z2839 120)⟩,⟨Z462,Z1214,Z2135,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z602,(R u85 Z1490 85),(R u62 Z2346 62),Z3665⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),Z2606,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,Z1758,Z2651⟩,⟨⟨Z181,Z4121,Z181,Z181⟩,(R u85 Z1069 85),(R u37 Z1969 37),(R u57 Z2928 57)⟩,⟨Z492,(R u121 (R u91 Z1265 91) 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨Z698,Z1529,(R u15 Z2398 15),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,Z943,Z1811,Z2688⟩,⟨⟨(R Z323 u5 5),Z4153,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1110 85),Z2011,(R u121 Z2980 121)⟩,⟨Z516,Z1322,(R (R Z2270 u100 100) u112 112),Z3500⟩,⟨(R (R u15 Z746 15) u143 143),(R u15 Z1563 15),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3917⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4049,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1001,(R u37 (R Z1888 u5 5) 37),(R Z2776 u56 56)⟩,⟨(R u1 Z415 1),(R u85 Z1169 85),Z2086,(R Z3155 u126 126)⟩,⟨Z567,(R (R u91 Z1393 91) u123 123),Z2329,Z3559⟩,⟨(R u48 Z792 48),(R (R Z1630 u64 64) u160 160),Z2570,Z3939⟩⟩,⟨⟨⟨Z149,Z4088,Z149,Z149⟩,(R Z1041 u92 92),(R u37 Z1911 37),Z2850⟩,⟨Z470,(R u120 Z1218 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 Z3241 128)⟩,⟨(R Z612 u92 92),Z1501,(R (R Z2376 u112 112) u126 126),Z3697⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u59 59) u179 179),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4007,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,Z1765,(R u36 Z2661 36)⟩,⟨⟨(R Z191 u100 100),Z4127,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1077 21),(R u37 Z1974 37),(R u121 Z2933 121)⟩,⟨Z498,(R u121 (R u91 Z1277 91) 121),Z2203,Z3388⟩,⟨Z718,Z1540,Z2420,Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z967 91),(R u36 Z1822 36),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z369,Z4161,Z369,Z369⟩,(R u21 Z1130 21),(R u48 Z2026 48),(R u128 Z3090 128)⟩,⟨(R u15 Z525 15),(R Z1336 u92 92),Z2276,Z3517⟩,⟨Z777,(R u91 Z1580 91),Z2511,Z3922⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4069,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1014 u28 28) u148 148),(R u101 Z1892 101),(R Z2804 u126 126)⟩,⟨(R u65 Z441 65),Z1187,(R u121 Z2102 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1455 21),(R u62 Z2335 62),Z3632⟩,⟨(R u48 Z796 48),(R u128 Z1636 128),Z2586,Z3944⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4092,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u21 Z1048 21),(R u101 Z1933 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨Z474,Z1222,Z2157,(R u128 (R u120 Z3295 120) 128)⟩,⟨(R Z616 u92 92),Z1511,Z2382,Z3773⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1723 36),Z2627,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,Z928,(R u36 Z1774 36),(R u120 Z2674 120)⟩,⟨⟨Z287,Z4141,Z287,Z287⟩,(R u21 Z1081 21),(R u101 Z1988 101),(R u121 Z2941 121)⟩,⟨Z502,Z1296,(R Z2219 u123 123),Z3417⟩,⟨Z722,(R Z1550 u126 126),(R u48 Z2437 48),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z971 91),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z401,(R u21 Z1140 21),(R (R Z2059 u100 100) u112 112),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u91 Z546 91),(R Z1340 u92 92),(R Z2299 u173 173),Z3524⟩,⟨(R u15 Z782 15),(R u91 Z1597 91),Z2548,Z3927⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4074,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,(R u101 Z1898 101),(R Z2829 u56 56)⟩,⟨(R u65 Z449 65),Z1199,Z2117,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z593,(R u85 Z1481 85),(R u48 Z2342 48),Z3644⟩,⟨Z817,(R u128 Z1652 128),Z2591,Z3950⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4098,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1939 101),(R u128 (R u120 Z2902 120) 128)⟩,⟨Z479,(R u120 Z1226 120),Z2166,Z3317⟩,⟨Z654,(R u62 Z1515 62),(R u48 Z2387 48),Z3817⟩,⟨Z897,(R u36 Z1727 36),(R Z2641 u123 123),Z3991⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
