import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12885426211) (lf 286725) (lf 286725)) (lf 11611185293) (lf 14966989007) (lf 9445818464107210014928)) (node (node (lf 9731940485) (lf 15033172035) (lf 9731940485) (lf 9731940485)) (lf 11363464594523139899412) (lf 122060220809414) (lf 17248952513)) (node (lf 1261025489527685140) (lf 139100906021045) (lf 123160269340878) (lf 3547567)) (node (lf 99517145063557) (lf 56630687883271) (lf 1908965) (lf 3408241))) (node (node (node (lf 4630585349) (lf 876579) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 15101206735) (lf 1859763)) (node (node (lf 14161207443) (lf 126458065109076) (lf 14161207443) (lf 14161207443)) (lf 104465954128038) (lf 1810525) (lf 3547567)) (node (lf 990895282853200020) (lf 532543) (lf 1013431976714698912) (lf 3359055)) (node (lf 15503532199) (lf 15637995657) (lf 68727060930661) (lf 3416479))) (node (node (node (lf 2617434119) (lf 126455112319016) (lf 2617434119) (lf 2617434119)) (lf 62126769446929) (lf 5839167571) (lf 16980598971)) (node (node (lf 117110136283283) (lf 131956428636256) (lf 117110136283283) (lf 117110136283283)) (lf 101716973658265) (lf 16980353243) (lf 3522847)) (node (lf 53328528744465) (lf 141300197744817) (lf 128108474179749) (lf 3178845)) (node (lf 128104984289445) (lf 1794253) (lf 139104127590573) (lf 98965710602256))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 3959857203) (lf 1531270608053633044) (lf 1153060609606779068)) (node (lf 47830433718279) (lf 16845856923) (lf 53332690001999) (lf 3227955)) (node (lf 1351843) (lf 1613893) (lf 1071984270166999238) (lf 3506533)) (node (lf 1925293) (lf 15906513101) (lf 1080995317913796814) (lf 105563317338136)))) (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 1433647) (lf 13893165199) (lf 9445818463007429755056)) (node (node (lf 113809185431687) (lf 15435874371) (lf 113809185431687) (lf 113809185431687)) (lf 103916265447573) (lf 1794139) (lf 3162371)) (node (lf 101715631349911) (lf 12953559213) (lf 53332689952801) (lf 3342661)) (node (lf 125906229436549) (lf 15503843527) (lf 16175145129) (lf 3506545))) (node (node (node (lf 10000343173) (lf 16107044899) (lf 10000343173) (lf 10000343173)) (lf 26941189333009) (lf 123709085573265) (lf 2097384)) (node (node (lf 29138736029715) (lf 138552693194836) (lf 29138736029715) (lf 29138736029715)) (lf 104465551376534) (lf 53332555767885) (lf 3211529)) (node (lf 6375530511) (lf 12953575599) (lf 1859683) (lf 3375445)) (node (lf 1384489) (lf 1044949476048404616) (lf 68727060930605) (lf 3539325))) (node (node (node (lf 9597689991) (lf 138549740404776) (lf 9597689991) (lf 9597689991)) (lf 132504104607919) (lf 5839151123) (lf 68726792364093)) (node (node (lf 99516071190661) (lf 15772450916) (lf 99516071190661) (lf 99516071190661)) (lf 12953526441) (lf 139103322218701) (lf 3309863)) (node (lf 12953329817) (lf 9445602264933595545760) (lf 1062977070777794724) (lf 3318163)) (node (lf 8560081976655523119240) (lf 1925327) (lf 9298226494919463764140) (lf 117657408552976))) (node (node (node (lf 10268778631) (lf 117660629778496) (lf 10268778631) (lf 10268778631)) (lf 1482931) (lf 117112082825364) (lf 8255299647)) (node (lf 10268893319) (lf 68723839311931) (lf 6510338127) (lf 3473717)) (node (lf 1351717) (lf 11953940561512599404548) (lf 1071983720075411622) (lf 3424615)) (node (lf 1532067) (lf 15906480269) (lf 62129856946257) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 14362001443) (lf 1204359) (lf 1204359)) (lf 4228243495) (lf 62128917192783) (lf 811091)) (node (node (lf 7674638256168252833928) (lf 1925315) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 828761849185206420) (lf 6241869851) (lf 3252619)) (node (lf 828746454143238280) (lf 16980091061) (lf 12986944728738600452128) (lf 3293511)) (node (lf 1368103) (lf 15503777927) (lf 909419) (lf 3424627))) (node (node (node (lf 11074183301) (lf 98967321215016) (lf 11074183301) (lf 11074183301)) (lf 35737416605737) (lf 132506252353741) (lf 17181769912)) (node (node (lf 46730922074117) (lf 14362173526) (lf 46730922074117) (lf 46730922074117)) (lf 12953526441) (lf 12839492374438441861204) (lf 3408153)) (node (lf 10551960982613844475918) (lf 35738356260897) (lf 1876069) (lf 3490133)) (node (lf 10920688686960707141640) (lf 647245) (lf 110016824881924623630434348) (lf 3441023))) (node (node (node (lf 10134610055) (lf 116560312827956) (lf 10134610055) (lf 10134610055)) (lf 132504104607917) (lf 14698602707) (lf 14020088513050138345532)) (node (node (lf 14295408773) (lf 15772467302) (lf 14295408773) (lf 14295408773)) (lf 4228358203) (lf 14832804045) (lf 3457321)) (node (lf 15101075617) (lf 565315) (lf 1612349146651181126) (lf 3473761)) (node (lf 385069) (lf 5436448837) (lf 62129856897071) (lf 9664552976))) (node (node (node (lf 92919001325701) (lf 12885778496) (lf 92919001325701) (lf 92919001325701)) (lf 1466515) (lf 52232641372183) (lf 210014908956734)) (node (lf 14429642887) (lf 68723839311917) (lf 778331) (lf 3326269)) (node (lf 55528894308389) (lf 15369674949) (lf 128108608659625) (lf 3178861)) (node (lf 4094042157) (lf 6376005711) (lf 1657386792662171728) (lf 10201423896)))) (node (node (node (node (lf 1597587) (lf 15301640227) (lf 1597587) (lf 1597587)) (lf 7449468943) (lf 53331750395921) (lf 2056419)) (node (node (lf 12013707411) (lf 16913031292) (lf 12013707411) (lf 12013707411)) (lf 12819308711) (lf 14967070931) (lf 3350935)) (node (lf 119859250946194) (lf 4362592315) (lf 141302345490641) (lf 3244363)) (node (lf 10846892702916925472774) (lf 14027382981) (lf 1958123) (lf 3187075))) (node (node (node (lf 1543577607) (lf 116559507521576) (lf 1543577607) (lf 1543577607)) (lf 62126769446957) (lf 16174948497) (lf 8389615675)) (node (node (lf 99516071190675) (lf 125359358771296) (lf 99516071190675) (lf 99516071190675)) (lf 1515689) (lf 139103322218715) (lf 3522841)) (node (lf 4362346513) (lf 1441187619047604256) (lf 1603340847750594596) (lf 3424599)) (node (lf 1333091880732508168) (lf 745539) (lf 132507057823917) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 126455917625396) (lf 13356032135) (lf 13356032135)) (lf 7084346957107568115856) (lf 1744981) (lf 141304224768189)) (node (node (lf 1677910035) (lf 16108052592) (lf 1677910035) (lf 1677910035)) (lf 12685107355) (lf 1826911) (lf 3195179)) (node (lf 303139) (lf 1614019) (lf 1612349146650951718) (lf 3375461)) (node (lf 10994736881380318609442) (lf 7315497029) (lf 7449927727) (lf 10200834072))) (node (node (node (lf 10268844169) (lf 14227767363) (lf 10268844169) (lf 10268844169)) (lf 33538661720085) (lf 1540282755446259734) (lf 17249050817)) (node (lf 13745439023113) (lf 11658900734477227950124) (lf 123710025195735) (lf 3440961)) (node (lf 55528894275589) (lf 125908377182341) (lf 15638257833) (lf 3211631)) (node (lf 7315365933) (lf 7449731143) (lf 1657386792527724592) (lf 11274616867))))) (node (node (node (node (node (lf 286727) (lf 12886237248) (lf 286727) (lf 286727)) (lf 15906218149) (lf 16040730831) (lf 9445818464107210014896)) (node (node (lf 11611021453) (lf 15033983072) (lf 11611021453) (lf 11611021453)) (lf 1387141674136010772) (lf 122060220809366) (lf 17248821441)) (node (lf 1261021641035644936) (lf 16980091067) (lf 122610177982670) (lf 3178821)) (node (lf 125906229469349) (lf 12027664488512300269574) (lf 15638241449) (lf 3441009))) (node (node (node (lf 2483200005) (lf 1925155) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 16174948559) (lf 1728691)) (node (node (lf 14161240211) (lf 14227955796) (lf 14161240211) (lf 14161240211)) (lf 104465954128022) (lf 53332555817045) (lf 3358983)) (node (lf 990895282450497676) (lf 516155) (lf 1153045214564941984) (lf 3178833)) (node (lf 15503581351) (lf 15638077637) (lf 62129722662989) (lf 3441021))) (node (node (node (lf 4764917767) (lf 11275165736) (lf 4764917767) (lf 4764917767)) (lf 106114751783081) (lf 6107603027) (lf 16846119099)) (node (node (lf 10268876933) (lf 138553498501216) (lf 10268876933) (lf 10268876933)) (lf 12416622761) (lf 123709890928845) (lf 3227941)) (node (lf 53330676293657) (lf 141300197728417) (lf 1062977070778040516) (lf 3277149)) (node (lf 101716168319113) (lf 1925325) (lf 139104127393965) (lf 105562780467216))) (node (node (node (lf 9739988966106397196292) (lf 12885450816) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 3557187603) (lf 1531274456545656852) (lf 1139548160517701820)) (node (lf 5838659591) (lf 9224227824150620029082) (lf 6510338135) (lf 3375413)) (node (lf 1368227) (lf 55531042086981) (lf 1071984270166999206) (lf 3539301)) (node (lf 1433763) (lf 14832738501) (lf 1080995317913600174) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 3288719399) (lf 16040845519) (lf 1007715)) (node (node (lf 97317584773257) (lf 15436636262) (lf 97317584773257) (lf 97317584773257)) (lf 101716973625493) (lf 6376104027) (lf 3187075)) (node (lf 6789122479188201341064) (lf 16980123837) (lf 53332555735073) (lf 3162439)) (node (lf 6641602578041397330052) (lf 13893165191) (lf 1908905) (lf 3539313))) (node (node (node (lf 11074084997) (lf 16107462768) (lf 11074084997) (lf 11074084997)) (lf 62125695688745) (lf 15101206733) (lf 17181769912)) (node (node (lf 46730922074131) (lf 123159664394326) (lf 46730922074131) (lf 46730922074131)) (lf 12953526453) (lf 68725987057749) (lf 3227913)) (node (lf 6375858199) (lf 105565935583406) (lf 6913040483) (lf 3391829)) (node (lf 26940786663461) (lf 127556637982856) (lf 68726792429645) (lf 3359103))) (node (node (node (lf 10134560903) (lf 105565196386356) (lf 10134560903) (lf 10134560903)) (lf 132503030849681) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 117108257235077) (lf 131956697071716) (lf 117108257235077) (lf 117108257235077)) (lf 12953526425) (lf 15101305037) (lf 3375401)) (node (lf 15100813465) (lf 9445602264933327044768) (lf 1892455) (lf 3375457)) (node (lf 8560118005452542083208) (lf 1794243) (lf 1957999) (lf 123154966773776))) (node (node (node (lf 11342520455) (lf 123158187999296) (lf 11342520455) (lf 11342520455)) (lf 12550840499) (lf 990909030104334484) (lf 7449862207)) (node (lf 118207768879239) (lf 68723570860085) (lf 794719) (lf 3506485)) (node (lf 29140078370853) (lf 14295867589) (lf 132506789404901) (lf 3457383)) (node (lf 1053944579064430754) (lf 8707854109071898083468) (lf 62129856946225) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 14362632278) (lf 1335431) (lf 1335431)) (lf 7449468967) (lf 53331750412305) (lf 811059)) (node (node (lf 1543675923) (lf 16107044931) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 14967087323) (lf 3260675)) (node (lf 828750302635278472) (lf 16980091053) (lf 1585320401457250336) (lf 3342663)) (node (lf 25841275035655) (lf 127008023109831) (lf 876643) (lf 3506547))) (node (node (node (lf 13221666949) (lf 105564391079976) (lf 13221666949) (lf 13221666949)) (lf 26941055115281) (lf 123709085556881) (lf 2056315)) (node (node (lf 46732801155093) (lf 15772336214) (lf 46732801155093) (lf 46732801155093)) (lf 12953526425) (lf 12839492374438441861196) (lf 3424537)) (node (lf 1318945) (lf 11806208975238779502624) (lf 55531981545509) (lf 3539285)) (node (lf 1333091880732508196) (lf 630851) (lf 110016824868412175078228012) (lf 3473791))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 106114751733905) (lf 14430134419) (lf 1711436585126035516)) (node (node (lf 14295670933) (lf 131956831289446) (lf 14295670933) (lf 14295670933)) (lf 4094124059) (lf 16980353237) (lf 3506473)) (node (lf 106113677861009) (lf 581699) (lf 1612349146651181094) (lf 3490145)) (node (lf 368675) (lf 6241787981) (lf 7584211023) (lf 15771762704))) (node (node (node (lf 10268778629) (lf 15772155968) (lf 10268778629) (lf 10268778629)) (lf 1482805) (lf 1540282755446358086) (lf 210014103650366)) (node (lf 963853893275631750) (lf 68723570810925) (lf 6376054863) (lf 3350935)) (node (lf 55528088969221) (lf 14295801989) (lf 16175145191) (lf 3309933)) (node (lf 7315267629) (lf 7449747535) (lf 1657386792662171696) (lf 15771828248)))) (node (node (node (node (lf 873787397950718084) (lf 15302156388) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819243183) (lf 62128917192721) (lf 2056403)) (node (node (lf 14161191059) (lf 117661971955796) (lf 14161191059) (lf 14161191059)) (lf 12416508055) (lf 16846151899) (lf 3416479)) (node (lf 12684894357) (lf 4362592315) (lf 123710025113761) (lf 3260747)) (node (lf 10847144907794593103878) (lf 15637995717) (lf 1925347) (lf 3219847))) (node (node (node (lf 2617319431) (lf 117659019165736) (lf 2617319431) (lf 2617319431)) (lf 35737416572945) (lf 132506252353681) (lf 1007707)) (node (node (lf 117108257235091) (lf 126458870415456) (lf 117108257235091) (lf 117108257235091)) (lf 1515673) (lf 15101305051) (lf 3277083)) (node (lf 6509830161) (lf 1441187618913386528) (lf 1603336999258325028) (lf 3473751)) (node (lf 1333091880732491784) (lf 12175328519692063703106) (lf 139104396091597) (lf 9663963152))) (node (node (node (lf 1122313) (lf 12080472116) (lf 1122313) (lf 1122313)) (lf 8855301943827497320616) (lf 51132995510293) (lf 141304224653533)) (node (node (lf 47830433718291) (lf 16912449643) (lf 47830433718291) (lf 47830433718291)) (lf 16845873339) (lf 53332690034775) (lf 3244331)) (node (lf 319523) (lf 1630403) (lf 128108608413863) (lf 3391845)) (node (lf 1433773) (lf 7315628109) (lf 110620845065368920025317422) (lf 10939990040))) (node (node (node (lf 11342585993) (lf 14228676692) (lf 11342585993) (lf 11342585993)) (lf 1387141674136125476) (lf 122609976631495) (lf 141304224686305)) (node (lf 18143619768329) (lf 106115557187765) (lf 123710025162959) (lf 3473729)) (node (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 15638257833) (lf 3285391)) (node (lf 11879686309) (lf 7449862223) (lf 141303419363565) (lf 11275624488))))) (node (node (node (node (node (lf 286739) (lf 548899) (lf 286739) (lf 286739)) (lf 15906349229) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 13758505101) (lf 15301640259) (lf 13758505101) (lf 13758505101)) (lf 101716973740197) (lf 118211594469526) (lf 141303419248833)) (node (lf 1261025489527685128) (lf 106115557138605) (lf 1843297) (lf 3227973)) (node (lf 125905424130181) (lf 12027736546106338197510) (lf 15638241449) (lf 3457393))) (node (node (node (lf 4630683653) (lf 1335403) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 14027448465) (lf 137454121795762)) (node (node (lf 7748434236364146507923) (lf 15772319828) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167016493206) (lf 68725987057755) (lf 3383707)) (node (lf 990895282853150860) (lf 516143) (lf 1153045214564843680) (lf 3293521)) (node (lf 15503515783) (lf 127557309087940) (lf 62129722662957) (lf 3473789))) (node (node (node (lf 4765048839) (lf 15771959336) (lf 4765048839) (lf 4765048839)) (lf 97318524493969) (lf 5704933395) (lf 1135045110511911098)) (node (node (lf 12147957909) (lf 126459138850916) (lf 12147957909) (lf 12147957909)) (lf 12416622745) (lf 139103322218709) (lf 3211559)) (node (lf 53330676293649) (lf 141300197695665) (lf 1062977070778040484) (lf 3293533)) (node (lf 6789194545579406164104) (lf 1695939) (lf 8855504637150434525356) (lf 13087408144))) (node (node (node (lf 9740061023700435124228) (lf 13087801408) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3959840787) (lf 120960574963908) (lf 1153060608667254972)) (node (lf 10268893331) (lf 1548349) (lf 6510338135) (lf 3391797)) (node (lf 1466531) (lf 55531042021381) (lf 1044962122311188646) (lf 3359079)) (node (lf 1532079) (lf 15906480325) (lf 1076488969238724782) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 14227767331) (lf 1335429) (lf 1335429)) (lf 4228259887) (lf 16040714383) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 846777897163571364) (lf 6241869907) (lf 3195139)) (node (lf 720660063086346376) (lf 12685058221) (lf 1585320401457348688) (lf 3211591)) (node (lf 8412490009117514285188) (lf 15503909063) (lf 1925227) (lf 3359091))) (node (node (node (lf 13221568645) (lf 16912449571) (lf 13221568645) (lf 13221568645)) (lf 35737416622097) (lf 16174948557) (lf 2097336)) (node (node (lf 46732801122323) (lf 125358687682646) (lf 46732801122323) (lf 46732801122323)) (lf 12416622745) (lf 68725987057741) (lf 3326217)) (node (lf 10551960982613844508694) (lf 1581121) (lf 15504023779) (lf 3424597)) (node (lf 22542605918217) (lf 127557309087880) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 11208302727) (lf 12080144436) (lf 11208302727) (lf 11208302727)) (lf 106114751766697) (lf 14698586323) (lf 1711436586065690684)) (node (node (lf 117110136316053) (lf 138553766936676) (lf 117110136316053) (lf 117110136316053)) (lf 12416524441) (lf 16980386013) (lf 3408169)) (node (lf 12953329809) (lf 9445602263833815416992) (lf 61029808365639) (lf 3408225)) (node (lf 8560118009301034123400) (lf 1925339) (lf 7584211047) (lf 125353990062096))) (node (node (node (lf 84122371432581) (lf 125357211287616) (lf 84122371432581) (lf 84122371432581)) (lf 12148170899) (lf 120960574849172) (lf 210014909087838)) (node (lf 14429659287) (lf 35738221977645) (lf 6376087639) (lf 3522869)) (node (lf 55528357437477) (lf 15369609413) (lf 15638257893) (lf 3506535)) (node (lf 1417261) (lf 1695823) (lf 62129856716849) (lf 125354526933016)))) (node (node (node (node (lf 1597575) (lf 15033172003) (lf 1597575) (lf 1597575)) (lf 4228243471) (lf 62127843434513) (lf 679987)) (node (node (lf 5570224147) (lf 16107724912) (lf 5570224147) (lf 5570224147)) (lf 846777897163456660) (lf 16846135515) (lf 3293443)) (node (lf 828750302635262088) (lf 9298023808194401697964) (lf 1585320401323032608) (lf 3162443)) (node (lf 56628003282983) (lf 127008023044231) (lf 1007723) (lf 3252619))) (node (node (node (lf 13221798021) (lf 11274838056) (lf 13221798021) (lf 13221798021)) (lf 62125695672361) (lf 16175079633) (lf 1024123)) (node (node (lf 46732801122309) (lf 131955757547606) (lf 46732801122309) (lf 46732801122309)) (lf 1581241) (lf 12839492372788973043788) (lf 3473689)) (node (lf 4362346521) (lf 1441187619047702576) (lf 59930162274341) (lf 3359063)) (node (lf 10920688686960707141640) (lf 745549) (lf 139104396091621) (lf 3506559))) (node (node (node (lf 11208417415) (lf 123157382692916) (lf 11208417415) (lf 11208417415)) (lf 132504104607913) (lf 14698569875) (lf 141304224768237)) (node (node (lf 117110136283269) (lf 138553901154406) (lf 117110136283269) (lf 117110136283269)) (lf 4228341811) (lf 16980353229) (lf 3522857)) (node (lf 123708011454617) (lf 680003) (lf 13208364209366475784230) (lf 3514795)) (node (lf 876591) (lf 7315529805) (lf 7584210991) (lf 131951059927056))) (node (node (node (lf 11342520453) (lf 131954281152576) (lf 11342520453) (lf 11342520453)) (lf 33538661834789) (lf 1540282755446358038) (lf 17249050865)) (node (lf 1253401) (lf 11658630518499585720364) (lf 778327) (lf 3375425)) (node (lf 29140078338053) (lf 15369543813) (lf 16175145191) (lf 3342701)) (node (lf 4094009381) (lf 5436465167) (lf 13577312605488510795824) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 15435874339) (lf 1409359877) (lf 1409359877)) (lf 16040468655) (lf 12396644407632502292496) (lf 2056371)) (node (node (lf 10403111059) (lf 123159530176596) (lf 10403111059) (lf 10403111059)) (lf 12819259559) (lf 14698569883) (lf 3449251)) (node (lf 14832378005) (lf 4362592303) (lf 141302345490593) (lf 3293515)) (node (lf 11745435815) (lf 13356277897) (lf 2056427) (lf 3375485))) (node (node (node (lf 4764803079) (lf 123156577386536) (lf 4764803079) (lf 4764803079)) (lf 62126769446953) (lf 8855446076609906966672) (lf 1007675)) (node (node (lf 12147925139) (lf 15033262176) (lf 12147925139) (lf 12147925139)) (lf 106115288703129) (lf 139103053766869) (lf 3326235)) (node (lf 6510092321) (lf 141300197744829) (lf 1603340847750348836) (lf 3490135)) (node (lf 101716168335525) (lf 1695949) (lf 139104396091565) (lf 10939924496))) (node (node (node (lf 22541666164743) (lf 15772057652) (lf 22541666164743) (lf 22541666164743)) (lf 8855301943827497320592) (lf 1531274456545771588) (lf 1153060609606910172)) (node (node (lf 1677910023) (lf 16913358972) (lf 1677910023) (lf 1677910023)) (lf 16845889723) (lf 6510338139) (lf 3309867)) (node (lf 417827) (lf 1728707) (lf 127008828350631) (lf 3424613)) (node (lf 1417379) (lf 14027432133) (lf 132507192058063) (lf 92369177608216))) (node (node (node (lf 11342651529) (lf 14362001475) (lf 11342651529) (lf 11342651529)) (lf 1387141674136125460) (lf 122609976631447) (lf 141304224555201)) (node (lf 18143619751945) (lf 12953559227) (lf 123160269373654) (lf 3506497)) (node (lf 99517413531813) (lf 1630279) (lf 16175145189) (lf 3342703)) (node (lf 15906250925) (lf 100949364644900102929432590) (lf 141303419363537) (lf 12080021539))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906218125) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 13758472325) (lf 15302418532) (lf 13758472325) (lf 13758472325)) (lf 103916265447589) (lf 122060220711062) (lf 1157563658807279808)) (node (lf 1261025489527668744) (lf 12953559221) (lf 53332690051153) (lf 3293509)) (node (lf 125906229502117) (lf 14430101703) (lf 1974505) (lf 3482023))) (node (node (node (lf 4630814725) (lf 1925283) (lf 4630814725) (lf 4630814725)) (lf 35737416622121) (lf 132506252353743) (lf 17248886969)) (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 104465954029718) (lf 68725718605909) (lf 3178761)) (node (lf 4228046863) (lf 12953575611) (lf 1153045214430625952) (lf 3342673)) (node (lf 8486285992611741450374) (lf 114362498449544) (lf 68727060930637) (lf 3506557))) (node (node (node (lf 79187223900077411688054791) (lf 131952670539816) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 106114751783057) (lf 6107619411) (lf 2072701)) (node (node (lf 14295441557) (lf 15301697636) (lf 14295441557) (lf 14295441557)) (lf 106115288604825) (lf 15101305045) (lf 3227943)) (node (lf 10805780625) (lf 7121298999747529801888) (lf 1044961022799544484) (lf 3342685)) (node (lf 8560118009301034123428) (lf 1794255) (lf 9298240007368015970476) (lf 116557896908816))) (node (node (node (lf 9731907719) (lf 116561118134336) (lf 9731907719) (lf 9731907719)) (lf 11289668610479358230546) (lf 120960574963860) (lf 8255299679)) (node (lf 118207768879251) (lf 35738222026805) (lf 6510338127) (lf 3424565)) (node (lf 1859747) (lf 11953868503918561476612) (lf 1071984270166769830) (lf 3408231)) (node (lf 1925295) (lf 15906611405) (lf 1974385) (lf 116558433779736)))) (node (node (node (node (lf 1597573) (lf 14228414548) (lf 1597573) (lf 1597573)) (lf 7449485359) (lf 1712209) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 1597547) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846777897163571348) (lf 8255152219) (lf 3227907)) (node (lf 828750302635278484) (lf 139100905971885) (lf 1585320401457348640) (lf 3227975)) (node (lf 8412526037914533249156) (lf 14430036103) (lf 893035) (lf 3391859))) (node (node (node (lf 11074117765) (lf 16912769148) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 14027432081) (lf 1900728)) (node (node (lf 29138736029701) (lf 126458199326806) (lf 29138736029701) (lf 29138736029701)) (lf 1515701) (lf 68725718556749) (lf 3375385)) (node (lf 10551960982613844508686) (lf 35738356260913) (lf 8634112179769926238370) (lf 3473749)) (node (lf 26940786663433) (lf 127557309071496) (lf 110016382146554406048989228) (lf 3408255))) (node (node (node (lf 13355786375) (lf 13087703092) (lf 13355786375) (lf 13355786375)) (lf 106114751766673) (lf 14295916691) (lf 1711436586065559612)) (node (node (lf 12147925125) (lf 15435915366) (lf 12147925125) (lf 12147925125)) (lf 1531963) (lf 139103053717709) (lf 3424553)) (node (lf 15100813457) (lf 1597507) (lf 56631493189671) (lf 3440993)) (node (lf 8560118009301034107016) (lf 1053962173398220994) (lf 62129856897103) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 126456722931776) (lf 9731907717) (lf 9731907717)) (lf 1532083) (lf 1761367) (lf 210014909087806)) (node (lf 14429642899) (lf 68723839311925) (lf 6376087639) (lf 3178813)) (node (lf 29139809902597) (lf 13758931077) (lf 15638257893) (lf 3539303)) (node (lf 3288703013) (lf 5436465223) (lf 62129722499121) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 15033720928) (lf 1335443) (lf 1335443)) (lf 7449600047) (lf 62128917192781) (lf 1666398938913718322)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 12416606375) (lf 14832853147) (lf 3326211)) (node (lf 1270064576834265106) (lf 1564735) (lf 141302345490653) (lf 3195211)) (node (lf 56627600613383) (lf 8486466157489704943750) (lf 1941739) (lf 3449251))) (node (node (node (lf 1105927) (lf 13087604776) (lf 1105927) (lf 1105927)) (lf 35737416605713) (lf 15101206673) (lf 8389615707)) (node (node (lf 10268876947) (lf 138552827412566) (lf 10268876947) (lf 10268876947)) (lf 12416524441) (lf 12839492374438441812044) (lf 3490073)) (node (lf 6509830169) (lf 1441187619047702560) (lf 1603340847750594628) (lf 3408215)) (node (lf 1333088032240467976) (lf 745551) (lf 132507057823949) (lf 3539327))) (node (node (node (lf 13355901063) (lf 125356405981236) (lf 13355901063) (lf 13355901063)) (lf 132504104607889) (lf 8043744303020015894674) (lf 141304224768221)) (node (node (lf 1237015) (lf 16107044971) (lf 1237015) (lf 1237015)) (lf 12819341499) (lf 9298167940976811344076) (lf 3162411)) (node (lf 1335331) (lf 811075) (lf 1612345298024710182) (lf 3539297)) (node (lf 483363) (lf 6241755205) (lf 7449927759) (lf 138548129792016))) (node (node (node (lf 92919001391241) (lf 138551351017536) (lf 92919001391241) (lf 92919001391241)) (lf 33538661834773) (lf 1540278906820018198) (lf 17249050849)) (node (lf 18143619768341) (lf 11658900736126696767532) (lf 778319) (lf 3408193)) (node (lf 55528894341157) (lf 125908377247941) (lf 1908967) (lf 3162479)) (node (lf 7315234853) (lf 6375989319) (lf 1657386792661942320) (lf 138548666662936)))) (node (node (node (node (lf 2483101701) (lf 15436374118) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 12396716465226540220432) (lf 1859795)) (node (node (lf 12013723795) (lf 125358553464916) (lf 12013723795) (lf 12013723795)) (lf 12819161239) (lf 9224371956933029675162) (lf 3514795)) (node (lf 14832607393) (lf 4362592303) (lf 1153045214564942032) (lf 3342667)) (node (lf 11342766215) (lf 15638077639) (lf 1941613) (lf 3391869))) (node (node (node (lf 1543626759) (lf 125355600674856) (lf 1543626759) (lf 1543626759)) (lf 62125695639569) (lf 1728595) (lf 16980599003)) (node (node (lf 14295408787) (lf 15772418144) (lf 14295408787) (lf 14295408787)) (lf 12953526453) (lf 14832853205) (lf 3359007)) (node (lf 35736342700049) (lf 106115691389105) (lf 130307766132933) (lf 3539287)) (node (lf 128104447402149) (lf 1679555) (lf 139104127590605) (lf 92368640737296))) (node (node (node (lf 22541666164741) (lf 131953475846196) (lf 22541666164741) (lf 22541666164741)) (lf 1466419) (lf 1531274456545771540) (lf 1153060609606910140)) (node (node (lf 5838675991) (lf 138554572243056) (lf 5838675991) (lf 5838675991)) (lf 12550824091) (lf 6510338139) (lf 3326251)) (node (lf 811043) (lf 1859779) (lf 131407143297191) (lf 3457381)) (node (lf 1532077) (lf 14832771277) (lf 132507192058031) (lf 98966247473176))) (node (node (node (lf 6198790635083801870468) (lf 14362894422) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1387137825643986964) (lf 118211661586583) (lf 17248952545)) (node (lf 10330320810210796666888) (lf 12685107381) (lf 123160269373646) (lf 3522881)) (node (lf 125905692598437) (lf 56630687948871) (lf 16175145189) (lf 3375473)) (node (lf 12684992677) (lf 14027448519) (lf 141303419347153) (lf 12080930868))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23861bf84e108e5 0x1d3a471c4d30cc5 0x239e35988e58f2e 0x2cc25581010a1e) (w 0x23ae13482a291d3 0x11d2476c6350ce1 0x183433848ef8882 0x23ce3d0875a91e3)) (q (w 0x1cd423c48f58f02 0x41447bc6af0d4a 0x11e247dc4e511f3 0x2cc13e48fd89ca) (w 0xc1c15e828e91ff 0x240e3d687349203 0x1d34482c7a10f3d 0x2426287864b120f))) (q (q (w 0x1a485c5ab095a 0x158a486c05d00be 0x1734337490f8c42 0x244e48186ae9223) (w 0x185423a491588ea 0xcc05f801a922f 0x119a48cc46508ce 0x247632e891b8c36)) (q (w 0x1eaa48fc44108bd 0x248e3ce89218f5a 0x18d427a864f0ce2 0x13ec1c38486924b) (w 0x24a61b98468924f 0x24143c0492b81aa 0x24be2f8864b125b 0x20ca47ec0df11f9)))) (q (q (q (w 0x1eac3394931859a 0x1ebc33949338d4a 0x19e433b886a926b 0x230c3418876926f) (w 0x14ac2a84939926e 0x24f606684669277 0x24fe19989330de9 0x250639a87ad0e51)) (q (w 0x24c24a1c7a10ded 0x1e6c38b49318596 0x251e3d6874a928b 0x252e28989498f56) (w 0x1e36352878d0c2d 0x1bd435287ab0ce1 0x253e3cb86e6929b 0x25463b587870e75))) (q (q (w 0x19b24a9c58b0c61 0x1caa4aac6a50f56 0x25663a689578f42 0x1f824adc5810fd9) (w 0x24c649887dd0562 0x11cc4a3c9470e69 0x24ce499874a92bb 0x15924afc6a50dc5)) (q (w 0x1d543a94961871a 0x144c4b1c6fd0ea7 0x259e4a186e492cb 0x25a634d86e504fd) (w 0x19b24b5c38d0909 0x1e5c396496d8c6a 0x1a7c375827e92df 0x183433649718e62))))) (q (q (q (q (w 0x25d63cc86ee92e7 0x19c24bbc69f0f69 0xdac23249799296 0xb14166883092f7) (w 0x25fe37b833a92fb 0x1bd24c0c38f090d 0x1bd419c49838f5a 0x19bc4c2c7ab0d4a)) (q (w 0x26263d6879c930f 0x262e37c894f0505 0x161c318498d8666 0x2646062810a931f) (w 0x144a4c9c36b08d9 0x167c33149958e9a 0x183c33649978942 0x266e3d6877e9333))) (q (q (w 0x162c317499d8eca 0x26862da8664933f 0x1c724d1c37110ad 0x7641dd86dd0e92) (w 0x269e0cf82a4934b 0x1b7a4d4c26d051d 0x11ca36fc1d90d32 0x184c29d49ab91e2)) (q (w 0x26be1888660935b 0x144a4d8c64103d5 0x259419c49b389c6 0x2142093c129024e) (w 0x19ca094c0c5018e 0x134c23349658b9a 0x12fc26883ce936b 0xeac1ee83ac936f)))) (q (q (q (w 0x26ee0fd81ea9373 0x19924dec7a10dc9 0x1baa4dfc4d50b76 0x11824e0c7310eaa) (w 0x1e1c39749c392e2 0x14ec23089c58ebe 0x134405f846c938f 0xc4414749c986d6)) (q (w 0x260c3d549cb84d2 0x273e4c28672939b 0x1cc24e8c9670675 0x12ac3fb49d38eaa) (w 0x275e311848493ab 0x27660b081630395 0x26024edc59f0cc9 0x1eb43b2498189f2))) (q (q (w 0x19c24efc75913bb 0x188c15249e18c76 0x2796307867093c7 0x11824f3c4c1079d) (w 0x1b740ec49e98c2a 0x266e4cd87aa8dbb 0x27b633989eb8bee 0x26ba4f7c99b0cdd)) (q (w 0x101c2f249f1899a 0x27d61f2860093e7 0x1b94338860f04fd 0x27de352869b0f56) (w 0xce44fcc6f50dee 0x1a943b2855093f7 0x27fe29585cd13fb 0x11d2500c9851221)))))) (q (q (q (q (q (w 0x1a9439a87ab11e2 0x58c0b282a49407 0x253e4a787a2940b 0x1e8a48cc9b71231) (w 0x253c32749b78f2e 0x2744141494f8506 0x1892503c171047a 0x3442364a09892a)) (q (w 0x6c268836b1417 0x2464226844f079e 0x264e2688992941b 0xcea507c6350c9d) (w 0x44a508c2250266 0x12843274a1380f2 0x79424d8644942b 0x151444f4a1783ce))) (q (q (w 0xaec15787de9433 0x250e4a1879e9437 0x1e843664a1d866e 0x452510c6e5143f) (w 0x1e5c37c4a238186 0xdc42a34a258d9e 0x28a622683ce944f 0x6a515c6430c49)) (q (w 0x1344227846d01a2 0x138c23949199232 0x28be3528735145b 0xd6c506c3891419) (w 0x1fcc518c05902c6 0x28d609e850e9467 0x25143bc4a3789c6 0xc7c3bcc5db0776)))) (q (q (q (w 0x28e63cb8738928b 0x28f62398a3b8f62 0x4f451fc3210671 0x290e19088f09483) (w 0x1a3a522c2b50fc1 0x1c36d8a478f2a 0x151c10185c69493 0xc3c0f54a4b8a86)) (q (w 0x11cc30a827e949b 0x1a9434d87350dca 0x5c40d986cb0d9a 0x29463cb86ce949f) (w 0xc045264a538f06 0x1c5238718949b 0x1b3c0d84a478776 0x193a52ac74f0d3a))) (q (q (w 0xde45254907920e 0x29663ca871894af 0x1ca252dc2690521 0x13ac2894a2f945e) (w 0xc0c18981ea94bb 0xc4e26a89e68607 0x19c24f3c1710a75 0x13ac4bc4a5f9292)) (q (w 0x1a5a4bcc321027a 0x9b405246978d32 0x117430885368d33 0x1d6e34d872b0eb6) (w 0xa3c06780bd0035 0x1f7c50d826914c3 0x1892531c2e505de 0xcb43434a6584de))))) (q (q (q (q (w 0x29a63a9850c94cf 0x1d342874a6b8f6a 0x1a1a536c4eb0d36 0x17a43364a6f8a0a) (w 0x1e743d8850d0c96 0x1ce4352869d0e96 0x18d425584730e6a 0x110433c87f709c6)) (q (w 0x29ce3aa873c94e3 0x29ba53ac06f075d 0xe343f487f514e2 0x29be1be8a330fce) (w 0x26a253bca370fd1 0x2f44e549a9817a 0xc5c319867094f3 0x25c04d82a30c4a))) (q (q (w 0x28c0904a7b84e2 0xce431981330c4a 0x29ec090c3210ce2 0x293c3f64a7b84e2) (w 0xd8432a8543149f 0x29c04d84610c4a 0x9c453d8a1b0242 0x1a9439486f50322)) (q (w 0x1ce434e87b10e6a 0x1fcc181844108e6 0x293a090c23d02c6 0x29c01980310a8e) (w 0x29ee0b881b2949f 0xf3c091849d0c49 0x150c2df802f0caa 0x29ec3f683750a8e)))) (q (q (q (w 0xd6c50d8297149e 0x19563f9819106fa 0x18ba527c0cf1395 0x8f4090801b0caa) (w 0x6840d187dd0606 0x1b2c3a58a770942 0x138c23987350d4a 0x1fd453887e114de)) (q (w 0x156c02c816306b6 0x11041c487f30aba 0x28cc3f3838d0fd2 0xcc4476412186fa) (w 0x1e743d8850f0c9e 0x1ce4352869d0e96 0x12ac32ac4730e6a 0x1f843fb84e30c6a))) (q (q (w 0x110409086810cea 0x1f9c1be838d0fd2 0x110432a41219466 0x192a32ac4ab0c6a) (w 0x18fc3124a338c6a 0xf3c2e181ea94df 0x1994330863f0c82 0x68c189c3130606)) (q (w 0x29c62ad86288b87 0x5c429e41218242 0x29f6193834894ef 0x29fe2878963066d) (w 0xcda4aec95d0a1d 0x2a0e13e8a8192ce 0x1802483c9070a1d 0x143a542c60703fa))))))) (q (q (q (q (q (q (w 0x2a142e44a87928e 0x250c3264a858c02 0x2a2e177833b1513 0x23ea546c5a90c99) (w 0xcea47dc13701be 0x2862547c607044a 0x1b9413d816902e2 0xcec2cf86f70d36)) (q (w 0x1ae250cc2ef1516 0x2a4608386b98d42 0x2a4e11e85a11515 0x144a54ac38d1135) (w 0x25bc3d14a978836 0xd8432584631533 0x2a6e2a285470b3e 0x1cc4327860d08bd))) (q (q (w 0x1bac34e869f0f46 0x1a3c003469f8dce 0x1cb422f46e78d22 0x9f43d186150d3a) (w 0x18c2396c69f0c9e 0x28bc22f4731856a 0x287c3954a9d8882 0x2a7e30a845e943f)) (q (w 0x2a86372872b04fe 0x412551c4eb0a1d 0x29b43cf4aa580c2 0x28ae2288a2a94db) (w 0x2a9e05982ef0e59 0x1812554c6df0ef9 0x192a555c40f0b3e 0x29b43254aad87b2)))) (q (q (q (w 0x2abe134828c94db 0x2172367c8e50d9d 0x1a8436a48e584d2 0x2ac618b866e8dab) (w 0x762350c6a10dd9 0xabc52d4a499492 0x2ace0598aa094b7 0x118c0b483610a8d)) (q (w 0x2ace059872b1566 0x1a7e307869f04f9 0x2a9e55382ef0166 0x76255ac8331062) (w 0x2a6422f4ab78db6 0x182c29b4a998c96 0x2aee38c83ba9573 0x7aa17dc2fb03d5))) (q (q (w 0x194a17fc30d05fe 0x1834327430d9286 0x1a6c395879f08ba 0x1e163c387848e57) (w 0x14542fc8abd8ea2 0x26bc30e8292957f 0x2b0e02d81069583 0x2b1637287a10d61)) (q (w 0x1b32563c23d14f5 0xc41474ac991e6 0x2b360ff828e9597 0x2aba567c0b304fd) (w 0x1be419c4ad1855e 0x297609b8a5c95a7 0x118256ac2af11d5 0x255c3584ad786c2))))) (q (q (q (q (w 0x1a56dc46115b3 0x298256ec68b0d12 0x68c13482af05fe 0x58c02c88dd14c3) (w 0x1e1c3684adf86b6 0x28b2570c6b50da3 0x37c0804ae386fa 0x2b8c39a86a50d5e)) (q (w 0x110415a88770286 0x22dc56f88610166 0x21da56fc121071a 0x25dc3364ae3856a) (w 0x183c51683f30e7a 0x5c42708acf0a26 0x1c0c38c83690776 0x1a24347868b0d22))) (q (q (w 0x17402f80db000e 0x1d2c083810108c2 0x110435786e30e52 0x128c25481430166) (w 0x2b962208a2c92ef 0x2b7e2ad8adf0c5d 0x12ac573c0b31539 0x1956271865495d3)) (q (w 0x2b3a575c0d708f1 0x2b640804aed8d42 0x25d43bb4ad988be 0xfcc2f485db05ea) (w 0x7e4168858f042e 0x193c32588ed0cda 0x1d2c3ce87b10a1a 0x1cd439c86a50d3a)))) (q (q (q (w 0x18d42718655145a 0x1104255854b06fa 0x5640ae8ace85eb 0xdf457482f48eef) (w 0x25d615a862e85eb 0x2a9c4348ae98ab6 0x4841c682f50956 0x58c1ad8a6095df)) (q (w 0x2bbc42988b300b2 0x4841c68adf05ea 0x29860b18a6085eb 0x5a40b8854710d9) (w 0x1a3c48688fa95bf 0x174c1dd87190d22 0x2b3c30782630cda 0x2cc230836115be))) (q (q (w 0x12a42518a611096 0x15742ad805906b6 0x21cc43888631002 0x1a9439486e309c6) (w 0x1ce434e87b10e6a 0x20cc1be8441145a 0x2b9c42547398342 0x21cc43a873914c2)) (q (w 0x1641be835b10d2 0x19d433c8121071a 0x5c4456473985ea 0x23ee0598ab31542) (w 0x40419c812b0a1d 0x1a6c35886f70e9a 0x68441d823d11f6 0x2cc0a1855d0ab6)))))) (q (q (q (q (q (w 0xdf454e8675116a 0x2b1c46b412b8166 0x1c0c1b486cb12ee 0x1ddc00386890d16) (w 0x40406d80e10dc6 0x41c01084a906a2 0x1ca423081430d5e 0xeea47dc4410166)) (q (w 0x19420d841311ae 0x1a44353871911f6 0x1c344868f0d16 0x36c070802106a2) (w 0x41c3bb84610a26 0x1b8c394874b0202 0x28b439a86a50d5e 0x6441be844109c6))) (q (q (w 0x12a405981430cea 0x28fa344c12b0946 0x23ee11e868b8dea 0x1be44bbc7970d65) (w 0xce4550c10114c3 0x402559c32101b2 0x1d3c34e86b3024e 0x174c20883fd0a26)) (q (w 0x1a4438c83bb09ce 0x1c84559890d0d1e 0x22c405988fb0d4a 0x8f40a1887d1022) (w 0x1be451f412786fa 0x49c08386b30d3a 0x22d40d0883b047a 0x4ac25484a30d12)))) (q (q (q (w 0x49e0a186750166 0x68435288fb1061 0x217c2208a2d0e6a 0x4ae0a1837d10a6) (w 0xabc53c8a4f0035 0x4ac02c816306b6 0xbd433a8739024e 0x2572093c121071a)) (q (w 0x1104250812b89c6 0x165c2ce88b30cba 0xdf41ad81a30626 0xbd4093838902c6) (w 0xc4e0908143071a 0x170a1fec2b510d1 0xd6c15a816310e6 0xe24189855b0c56))) (q (q (w 0x2aa2093c2f5024e 0x19c410b85db0636 0x2b1413f42f58cda 0x260c39a4313820e) (w 0x1a261be88fc8b87 0x1a2439a86a50d15 0x20e411e838d1136 0x50c33a88a70342)) (q (w 0x49c538867910ce 0x128423346898242 0x22cc506468b814e 0x1c6602c816306b6) (w 0x18fc32b897b079d 0x103c1d746578c4a 0x11b43a580290a26 0x1cd4250836b0d4a))))) (q (q (q (q (w 0x28b409583cf0036 0x195c21f844d089e 0xd6c41988450286 0xf0c48c472186fa) (w 0x23ee51486568e73 0x23642a18ac71191 0x23ec2cb887310ba 0x1b2c33a86790e72)) (q (w 0x217456388d88e73 0xdc447d88c910e6 0x19e4365873906d6 0x167432b47398cea) (w 0x1cd4516843f0c4a 0x1c6439087390d4a 0x18bc14b838d0712 0x58c1be835b0342))) (q (q (w 0x15742ad80590322 0x29c434484eb0cf2 0xabc31746578242 0x195c38cc55b0d13) (w 0x1c861bc85468caf 0x29c428289750d0d 0x1ce62f3855b0cae 0x1acc47dc0af020d)) (q (w 0x1a3c34e8007121a 0x1b6c28986910e9e 0x8c417a81d907e6 0x19b418d831f1432) (w 0x21e4406854b11da 0x1a0443381431146 0x2aaa347c8a70c6a 0xcec289864d044a)))) (q (q (q (w 0x1a4637a874b0f3a 0x185422480e10d1d 0x1cd43d5847308f2 0x18d427186910d4a) (w 0x1a04433814305de 0x68441c8739114e 0x15742af855b06fa 0x29c438c88510242)) (q (w 0x2a5432b81271152 0x183c3274127824e 0x1b943cf827d0caf 0x251c289468f8d36) (w 0x28c4093469188f2 0x1a7657488730d37 0x20ea352c37908d9 0x9c431246b389c6))) (q (q (w 0x2a443ab46db889e 0x282a372c50f014e 0x10fc1b9812b0942 0x22cc36d86250036) (w 0x1a740a1869b0b3a 0x15741ad837d02c6 0xa5c1c680590242 0x486093855b0c5e)) (q (w 0x482093c2bb0c5d 0x4862ad862f0576 0x192a2aec7ad0d95 0x1284325469b8b42) (w 0xb8416f86248d3b 0x16a4179864c85bf 0x1c6611d833a85c3 0x286a39cc2c50c5d)))))))) (q (q (q (q (q (q (q (w 0x1e9c34d474f81ea 0xbee18282fa8f3f 0x7aa486c0a108ad 0x17ca17ec2fd0612) (w 0x8ac184c66d1336 0xabc31549198baa 0x151c1f285449307 0x28361b0846c9417)) (q (w 0xcea50cc6d50365 0x1eb43ac4a299542 0x29c609983369463 0x2a4627a83210ce1) (w 0x9fc54ac6130a71 0x1e5c376875d1553 0x1bb63d487a30e02 0x14f4309845b04fd))) (q (q (w 0x1b8c3ac864b0a72 0x2aae2d081710f3a 0x632559c2cb0c5d 0xa341a680cf03f6) (w 0x2b9e0a88307051e 0x18924f7c9ef0be5 0xf342cd8891121a 0x4c07948918b3a)) (q (w 0x1734336490d802e 0x28c651887aa95d3 0x1ec24f5c9eb0cd9 0x77c1954aef8f2e) (w 0x14b42b24af183b6 0x240794af38ada 0x1a0c3164af58016 0x26de4db875c95ef)))) (q (q (q (w 0x9a4565cacb15a1 0x114427c848095f3 0x2bf6229848495f7 0x182c3254aff81de) (w 0x1cd2581c5371603 0x250422f47358aba 0x1d543b6494191de 0x1d9239ec73d0ab2)) (q (w 0x16842a9864d1312 0x63414649898a56 0xa92582c1df04d6 0x178a583c05700b2) (w 0x17644d24b09880e 0x26742a84b0b8bae 0x14b42b14b0d8be6 0x2c462bb862e961f))) (q (q (w 0x1da42f987970f05 0x2c4e10f81a68f07 0x2c5631189e30546 0x1e0e2d087830aa5) (w 0x2c4a58bc04d0225 0x121415282a3160e 0x17344c44b1381da 0x17343c149898c6a)) (q (w 0xac14847838a56 0x17ca58cc0c9022a 0x17342a84b1b91ea 0xd3419482fc963b) (w 0xbf453e4b1f8696 0x2c7c128824903d6 0x9462e685f28493 0x1cf62e6873d08e5))))) (q (q (q (q (w 0x149a53ec60b0aa1 0x1d72590c4c90856 0x26dc29c475d8f2e 0x19462d6816d0ca2) (w 0x14da591c58711b1 0x257c3d549c5938a 0x257e57787688f57 0x1daa4f5c63513d5)) (q (w 0x3b4502476b8f0e 0x148a577cb13140b 0x1d92589c4f90976 0x161c453455d8aba) (w 0x288e0398a228ecb 0x22da592c5a10c99 0x35c1524b2789ea 0x1e1c3af4b298322))) (q (q (w 0x44c014810e8ebf 0x2cae2b6862e8f0f 0x7aa596c4cd0cc1 0xd8429d4b2f864e) (w 0x2cce03f83ac9663 0x237259ac5b50cbd 0x17344504b378cbe 0x17342a94b39914e)) (q (w 0x26ee10d89ba9677 0x17e259ec04f0ac9 0x149a59fc64b125a 0x1a5c0034b4187c2) (w 0x2cfe31a8b3e8d2f 0x2d0e17283170691 0xa425a2c2d70655 0x8841504b478312)))) (q (q (q (w 0x23ac10f82a49693 0x173449f4b4b84d2 0x2d365a581ea927f 0x2d125a7c52b0aa5) (w 0xeb25a2c8eb1696 0x2b341484b518722 0x24fe11e893e959b 0x2d4e0c88317054d)) (q (w 0x2d5611e823b0fa9 0x1bfa5abc5a11511 0xc5c15046ff8e02 0x2a4451d847496b3) (w 0xa3a5adc63509ea 0x1fd25aec269168a 0x6325afc7b9047e 0x2d86148846906e2))) (q (q (w 0x2d8e3eb823f11bd 0x2d963e3823f114d 0x19ca5b3c0550541 0x1e5c3b44b6992be) (w 0x2dae26284668ed3 0x2db62db836d0a85 0x25025b7c52d0ac1 0xb423449418882)) (q (w 0x1f0c11f887496e3 0x1b0638086c096e7 0x2a42380c53f0cb9 0x29643824b758c6a) (w 0x261252cc3690776 0x23b24c2cb750642 0x8040c64b7789ea 0x19125bcc161005e)))))) (q (q (q (q (q (w 0x16642f246458b3a 0x17862cc85e08bcb 0x14ba1cbc35b072d 0xd7422b452f86be) (w 0xdee1ac837a88af 0x178a0d3c163034d 0x165c2e245e38b32 0x171e2cb85c68b8b)) (q (w 0x6322e4c5970b91 0x5840c5418d82c2 0x63e0b0818e8317 0x26ea4f9c59913e5) (w 0x166458449bb82c2 0x2dee33f898e9613 0x16ca480c0c51201 0x163c2d845b38b1e))) (q (q (w 0x16be2c785ae8b63 0x66a0ccc15b0331 0x574133419b82b6 0xda61a8836884cf) (w 0xe121c1c3530705 0xd441b3438586a6 0x176e2c885da86cf 0x2be20bdc15902f5)) (q (w 0xafc57b4af9855e 0x2dfe15c899e96fb 0x2c2a582c1e91609 0x1f945314b0b8b22) (w 0x1a5634a800694c7 0x1a346c68d000d 0x1a8c02340078d26 0x1a4e36b81d8808f)))) (q (q (q (w 0x99a0ecc6d903b1 0x1c541dd42678dc2 0x1b5e38b83ba8d47 0xeea36cc71b0775) (w 0x1c7c1dd46e18e3a 0x1c563c786168777 0x185a38bc7910c2d 0x1eb435f46178f26)) (q (w 0x11e3d680468d7f 0x1c5a38ac7a10e29 0x1d5435b47178f2e 0x1c2e3cc870a8d6f) (w 0x1a8a349c7990d25 0x1e6c34646a38f32 0x7663cd81d88d1b 0x1aaa36bc79b0dad))) (q (q (w 0x1e5436146ab8f2a 0x1b1e3ca86c68d87 0x1c3a382c7950e09 0x1e54133470f8f2a) (w 0x1e3bd800684cf 0x1c1a36cc77b0db1 0x1d2438847078e92 0x1c6e3a487248e23)) (q (w 0x1a5238ec7490e89 0x1d2437046958e92 0x1af637986bc8dc3 0x1bc2356c6f30d59) (w 0xf1400d46f18de6 0xd761ae801a878b 0x6a1acc3590035 0x223c00d46f3900e))))) (q (q (q (q (w 0xd3e1a7801a8e3f 0x6a1adc35b0035 0xefc00d435f86be 0xf2e1e5801a877f) (w 0x6a392c8370035 0x21ec00d4745910e 0x1d56432801a8e93 0x6a3bdc8990035)) (q (w 0x21fc00d478f912a 0x1e4e445801a8f23 0x6a3cac7e50035 0x213c00d47979106) (w 0x6e3e2801a8f33 0xf3a00cc019079d 0x3c1e7479b9016 0x5600a83ce801f))) (q (q (w 0x14ba1e7c8270f35 0x55c379452f82ce 0x1c7e412871e8de7 0xd7a1a7c809069d) (w 0x1fec392435f82ce 0x1d1640d87448e4b 0x1d523a4c80f0e91 0x20bc3bd47559006)) (q (w 0x1e3e415878e8ef7 0x1e4a3c8c8130f21 0x1f6c3ca4793903e 0x1e5e40b87968f2b) (w 0x6a3ccc7ff0f31 0x1f6c531401b8f7a 0x1e860b88aa88f37 0x1eb607480e50ea9)))) (q (q (q (w 0x1ef60b889ad04f5 0x1f1613182611491 0xa44566802b0319 0x26f447987bc8fcb) (w 0x1bdc47985388f7b 0x1684549833b0c16 0x3941ac480782e2 0x1a3c37b480b81d2)) (q (w 0x1d7454a827a904f 0x19343d487a30d42 0x159241bc1710b42 0x814330484f8342) (w 0xf9430d88658b8a 0x131448e846708da 0x217c2e6885890f7 0x9a40c0829090ff))) (q (q (w 0x2196432865c8303 0x1c92441c44f06b1 0x1e62443c0e901ca 0x158a445c0e901ca) (w 0x294c2fc488f8342 0x8fc030841b0376 0x22663af8538912b 0x9ec30589ad8dd2)) (q (w 0x294e2d08171106e 0xd24123824f165d 0xbbc4034a63869a 0x183c5294807847a) (w 0xb9419d4837906e 0x9ac018828c94a7 0x1c0c1b34a93960a 0x14e429b86a302e6))))))) (q (q (q (q (q (q (w 0x18dc25584ad0822 0x2c9432985f90c16 0x1bec47989050f0a 0x8f42d0833b0dee) (w 0xa545bc8124952b 0x24145808538852b 0x110c5234aa991e6 0x80c2e24443888a)) (q (w 0x2c160a18a949603 0x22dc582830710d1 0xb94458887d0622 0x255c4f4827c965f) (w 0x7f44d849e9937a 0x1cb24d8c6650cc2 0x65c524469f8d3e 0x80c0c6472d832a))) (q (q (w 0x1874146828f0062 0x6ca524c6650cc2 0x2a4c1474b798322 0x91c0f5426b84d6) (w 0x13744f0424f849e 0x104420b83ba93c3 0x2e062d185f09527 0x17e25c1c61b0909)) (q (w 0x143a4cbc515132e 0x19ac28944df89be 0x1bbc17c466b8bee 0x8f419d4b858d26) (w 0x163c2c885f2970f 0x56c0ac81b29713 0x2e3635c878a9717 0x19ae3ab878b0cd5)))) (q (q (q (w 0x2e3e37087730b65 0x27845c8c9490a1d 0x4025c9c4a309ba 0x137a5cac0ab01b2) (w 0x2ca408044df8946 0x12844ed4b298366 0x2e661558aae972f 0x255c49088f108bd)) (q (w 0x2e6e287874d0e96 0x2ca25cec1fb0319 0x2abc1478169014e 0x1d0425a4b298556) (w 0x9a45944b9f8d46 0x2e862e68b4e9653 0x2e8e26980d308cd 0x25ea5d2c38b074d))) (q (q (w 0x3542334ba7899e 0x2eae2958b1c9753 0x3c00a80190ea9 0x2040378090975b) (w 0x3c2128090975f 0xa8a5d8c08100de 0x105c28a4bb38556 0x17406e8104976b)) (q (w 0x57c29c8818976f 0x168429b4bb982b2 0xd5c44288971777 0x12ac28a4bbd86a2) (w 0x2f0631a8b24977f 0x2aa25e1c8a9113e 0x192a5e2c5a10956 0x18e43274bc78b2a))))) (q (q (q (q (w 0x28ce2d08a329793 0x2f2e106820f0cdd 0x2f361aa835108b9 0x1d4c5e7c1371545) (w 0x1a8c3b885b097a3 0x1a8c3914bd38b1e 0xe342404bd5883e 0x2f660f985b097af)) (q (w 0x941b386970e11 0xaac1474bdb86a2 0x14e25efc26917bb 0x99c55b4be18b26) (w 0x3bc3bd426785aa 0x163c5e342d581e2 0x2f8e2958714978f 0x2f225f2c1f10ca5))) (q (q (w 0xf445814bc985d2 0x10c2ab4b038b56 0x83c1058b4e97cf 0x17c0588106841f) (w 0x118c1b1844297d3 0x1aba5e6cbcd08be 0xfec2a84047808e 0x1045f34beb87ee)) (q (w 0x2f9e29585368083 0x2fb61db83b5083d 0x2fbe1eb83db0a79 0x1b9c3a180ab0969) (w 0x1dd25f8cabb0db2 0x2f662c78bd90dbe 0x2fce2ca85910cd9 0x2fd618d863d0ce1)))) (q (q (q (w 0x4b25fbc3db0a6d 0xe342b04bf9822e 0x2ff6172833697f7 0x139c28983f30cd9) (w 0x2f862c78be097ff 0x1932600c31b066d 0x9a45d94ab99572 0x300e01a83589767)) (q (w 0x117a600c2e91801 0x1d1204ac0ab012a 0x30160078019002a 0x6ea5f2c1f317c9) (w 0x25aa603c17300be 0x1adc0804c098896 0x41c57081ba9817 0x303e3058bfe981b))) (q (q (w 0x2eb2601c1611805 0xc1c5ef4bad90e6 0x304e31e866e9823 0xd6a60ac1910551) (w 0x1bfc51f4c178032 0x1b843b985ae9833 0x176e3be85da9837 0x1b723bec70f1575)) (q (w 0x158a60ec2270462 0x1e4260fc5df0346 0x22cc00c800f002a 0xc1c0698bde9843) (w 0x309637f8c009847 0x309e19c8a250371 0x9b40608acd16c1 0x3c4242426d9256)))))) (q (q (q (q (q (w 0x1bfc19b4b61871e 0x30ae4a683369853 0xcda5facbf51349 0x41a616c9770df2) (w 0x1ae45f44a6194c2 0x30c63208662985f 0x2f5a619c321139d 0x172c3364bd78896)) (q (w 0x30de1be8486986b 0xeb261cc3bd09fd 0x9aa61dc575071a 0x283a61ec64505b6) (w 0x2e444764a1d943a 0x30fe1f8850e9723 0x78c0f4832b0541 0x6345574c4182c6))) (q (q (w 0x632621ca4f0622 0x31161578aaf15f2 0x2edc5ca8be90dcd 0x311e31a8906976f) (w 0x2b545a28af11889 0x2a265448336968b 0x312627384dd0dc1 0x312e27384dd1575)) (q (w 0x119a372c4a10dc9 0x258c2874c4d8896 0x2b865708104989f 0x12ac2874c518372) (w 0x5940b0828c98a7 0x315e473851298ab 0x316625585a10eb5 0x305e1c3838f182d)))) (q (q (q (w 0x236400c80150f1d 0x24ae225892a98b7 0xcea186c30d0675 0xe342434c5d9286) (w 0x318603383ac98bf 0x26e64dc837b0755 0xd6c0b28a6f079d 0x25dc5694a6f86be)) (q (w 0x318e188829295a7 0x319603384390759 0xe92297c59b0a5d 0xe92633c3ad005a) (w 0x13ac4e74c6986f6 0x3042344c6b8642 0x13fc57c83c48183 0x1204312849b0cb2))) (q (q (w 0x31b657f826916c2 0x117a637ca4f06b9 0x31b2638c50f12b2 0x15dc2978aff18de) (w 0x18bc2c385050d0e 0x2d1407882691882 0x196457c4c6d8352 0x3bc23f835b0c4a)) (q (w 0x31045a280f118da 0x9a42bb852f0352 0x18bc2c385050d0e 0x3041ad447f855e) (w 0x24ac225838f0736 0x280631a8a008cb3 0x310611e85cd18d5 0x11fc636c2af0c59))))) (q (q (q (q (w 0x31be24a864488ff 0xe6c32c846503d2 0x7a41e246598896 0x120424d84ff0c8a) (w 0x2d84312865915fe 0x1966495844b04d2 0x14e45a781ab0be5 0x1da4639c7851257)) (q (w 0x1ebc3d887b311e6 0x14ac31a84eb0cda 0x196263ac5a10b9a 0x2ada32cc52f0a0a) (w 0x2edc476820f0646 0x1b544ee89211652 0x1d2c17281f90d72 0x143c48389090eae))) (q (q (w 0x237c255863509d6 0x235c41488a711a6 0x121a191c8cb1126 0xd72594c38f01e2) (w 0x31d44544c7788a6 0xb944834c799142 0x1dec62a84eb0956 0xc1c57c4c7b86b6)) (q (w 0x18cc0778c7b18fb 0x19e431284810906 0x2ca413482bf0c5a 0x315419e82a098f7) (w 0x1dba63fc26902c6 0x31f41ae4c818d72 0x19e463c8c7b08a6 0x18b463f862f0aee)))) (q (q (q (w 0x19b263ccb29057e 0x17344a4c50f1292 0x13ac2558c7b8c6a 0x31f644f88cd118a) (w 0x126c17d826b0c89 0xe9a50bc59d142e 0xd740268c8386f6 0xef420082fb15f2)) (q (w 0x13fc5a582a50792 0x114c228847d08f6 0x31f463c8a170c4a 0x1414134832318fe) (w 0x18b433c86810352 0xafc31785770a5e 0x15dc31686790cb2 0x4dc23f82bf0c5e))) (q (q (w 0x34c17f828e8647 0x161c343862c88f7 0xabc282847d8c5e 0xa8402a879088ff) (w 0x9a45a28af1012e 0x311457c828f055e 0x260c33a88b5165e 0xabc13488ad0352)) (q (w 0x22ba23fc32308fe 0x161c2bb88b51882 0x11fc19188690286 0x19662c3898288ff) (w 0x18ba50bc47f0d02 0x308c44d4b2f857e 0x17344954c418956 0x1e142bb88af0a56))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c3d289dd0eba 0x18d4597864b0f3a 0x22b450b88b50b42 0x24ae191847f1882) (w 0x22dc50bc6790c59 0xc8c23f82bf1256 0x24ae20185e288ff 0xce2597c0d30525)) (q (w 0x2fac289420f841e 0x3106022838297d7 0x16bc1b487070ee5 0x30fe61f85148ee7) (w 0x31e61f983ef0aa1 0x8dc19d4beb97d6 0x31fe274851298fb 0x118a642c19d0541))) (q (q (w 0x1932643c3650162 0xb743224c8985de 0x32361b8818c9917 0x161c647c6810c61) (w 0x106620c85109923 0x1eba649c4210a49 0x18d41844c958e2a 0x19dc3164c978b9a)) (q (w 0x326e20283969933 0x27be2d0863513dd 0x2dc64ec0690e49 0x288c443810f0226) (w 0x327e1c68afe910f 0x328603980c90229 0x11b2651c4d908e5 0x16d432e4ca5898a)))) (q (q (q (w 0x32a6076810e994f 0x11d259ec04d1679 0x32b63a58cab9206 0x32be152804d0221) (w 0x143a658c60d08e9 0x1dac5d54cad995a 0x157c0d34cb38e76 0x4522afc0590442)) (q (w 0x19d43164cb580da 0x3b44f18484996f 0x221c0a387be9973 0x32ee0278724910f) (w 0x18ba65ec06906b9 0x13ac4b24cbf8b02 0x2af428a4cc18642 0x26dc3294cc38bee))) (q (q (w 0x43c0258114998b 0x241c3068cac998f 0x32361b98c8c9993 0x332e56e870306d1) (w 0x33361488acd0319 0x2692041c0830121 0x19c41fc85d50c7a 0x240c49084730ce6)) (q (w 0x2dc0618724999f 0x1584090856299a3 0x26ce09e89b299a7 0x18aa66ac52d0a89) (w 0x14b42a14cd78afa 0x88c5a44cd98ada 0x336e22584849693 0x11b25bbc31716ed))))) (q (q (q (q (w 0x6945794c8d991a 0x9a45b38ad499bb 0x337e33a8cd696cf 0x25e43a5860d1955) (w 0x1540d34cab8a26 0x297e52f850e99c3 0x338e2b6852d19a5 0x1542672c5d30cd9)) (q (w 0xd32673c47912a2 0x2eea127c14d049e 0x25442ab4bbb8a56 0xa8406b819108f2) (w 0xe341d249518546 0x2ba44cd85f099d3 0x112c2324ceb8b9a 0x19041018b4c99db))) (q (q (w 0x2d3655786610cca 0x26ee55783271375 0x1822677c4c50cc9 0x257c3374cf1886a) (w 0x27164e2846099e7 0x336a67ac0cf168d 0x14ac29c4cf781e2 0xbc45f2833a99f3)) (q (w 0x33ee21a852497cb 0x1baa67ec52d0c49 0xbbc41b4c0b9816 0x3406341852299ff) (w 0x340e232803308cd 0x9f2682c5cb19c5 0x4ec54b4d079382 0x342e21a851e9a13)))) (q (q (q (w 0x3436068837308d9 0xd3a687c3890ac1 0x1e32688c019001e 0xd444f34d138c6a) (w 0x80c0c54d1586ae 0x346603e81109a2f 0xeaa68dc37108d1 0x319c6344d1d871a)) (q (w 0x347e166899e98d3 0x27c250cca190ec5 0x10a42924d218cee 0x349635087629a47) (w 0x349e24184050909 0x9f2694c2c5051d 0x18b2695c78d0dc6 0x15dc3144d2d8596))) (q (q (w 0x34c636681ba9a5f 0x34ce23383e308d1 0x345269ac7a9141d 0x5240874d3791e6) (w 0x8ec19c4d398596 0xb2c34186309a77 0x34fe4af85509a7b 0xd5c1a985cd15d2)) (q (w 0x15cc3144d418c6a 0x35162b686289a87 0x120a6a3c1350671 0x1d626a4c48100ae) (w 0x352e5de89ff93fe 0x35226a6c3e50b89 0x19fc3144d4f8896 0x354e2da85449aa3)))))) (q (q (q (q (q (w 0x17c26aac0550909 0x11826abc53711ea 0x35661a883550166 0x2c761ab83531639) (w 0x18a26adc2870a89 0x247648e8ca50a7e 0x28b2652c14b0229 0x2e9a6aec35506a6)) (q (w 0x50454b4d5f8896 0x358e06389b49ac3 0x108c1d74d658896 0x127424b84669acf) (w 0x2d065a08664892f 0xe9a6b4c42b0a41 0xcda6b5c42b06da 0xdc42364d6d826a))) (q (q (w 0x35c60a585269adf 0x260649389810029 0x34426b9c44f08cd 0x2602688c88d002a) (w 0x1a4075838f1ad6 0x35ae10385c69303 0x151a6bac44f1a35 0x341c2304d778a5a)) (q (w 0x13e427d8d109a0f 0x119430d865c9af3 0xe9a1eec3dd07c2 0xbc45464d7b80e6) (w 0x35f6265851e951b 0xd3a6bfc2050b8d 0x8f42fb4d818176 0x17d63c285f49b07)))) (q (q (q (w 0x25aa6c2c2ef04f5 0x252c3394d8788a6 0x36060658d809b13 0x11926c5c0c71899) (w 0xdc41d24d8d89a6 0x36461c483ac9b1f 0x30e26c9c37119d9 0xc5c1544d958782)) (q (w 0x366622884829b2f 0x4426bccd111af2 0x345c2a14d9b8186 0x367630f8d178a8e) (w 0x44a05dc0bb1ae9 0x367e0748d7580d2 0x43a657c0e9195d 0x16040934da18296))) (q (q (w 0x28b465988889b47 0xd541a9862f0aee 0x36966d18cb3910a 0x25426d3c5771111) (w 0x18d418b871504be 0x18b433a889711da 0x28b439b8a730f6a 0xd5c1aa835309c6)) (q (w 0x36a62b9862e92a3 0x369444989511112 0x124c27f4da58576 0xd3c1d08d9a9b57) (w 0x9c4317848500b2 0x3b415382a30c46 0xe9c20084fe9b37 0x11440348b29071e))))) (q (q (q (q (w 0x15dc68f8aef034e 0x1414317821f053a 0x369443e82bb1b36 0x224c4ff8d14853b) (w 0x347c2c38889106a 0x9a4317884d0aee 0x3b41a9829d054a 0x21f46d188850576)) (q (w 0x3145ae429d9b4a 0x1e9459282ef109a 0x218c31a8bbd0ebe 0x18b433f86831126) (w 0x225c6d1888501da 0xaec14e88811932 0x36964908b749b37 0x224c4318bbd0eb2))) (q (q (w 0x368c316867f0d06 0xa744408c99112e 0xa766cd887d0576 0x36026cdc0a71b41) (w 0x13142324d8180b2 0x36be06682909b5b 0xce01680330221 0x32e6026804f1971)) (q (w 0xaec57f839b0c5d 0x36c61b8829c8737 0xd4c0c885571b4d 0x97c6894da786ae) (w 0x1d644ee8da7054a 0xd5c1aa862f177a 0x20d2689cdb10c8e 0xadc431884d19fe)))) (q (q (q (w 0x221468982b3055a 0x161c31742b79b62 0xaec15b88931a27 0x101425e8d10856f) (w 0x120c24284671a66 0x344615b88970896 0x28b439d876b1b4d 0xaec317835506a6)) (q (w 0x12146c08d109b4f 0x22046d3887d0896 0xaec15b88971932 0x34444f18d629a23) (w 0xade15b88970576 0x202415b83731015 0x30e41bd42b7853a 0x2d84594858108a2))) (q (q (w 0xadc1cd834f0c5e 0xce14e80ed0066 0x1d844e98d9b08c1 0x224c6bc836d177a) (w 0xcc64c8b7b124e 0xa741a8835501da 0x2212019c2b710f2 0x224c65f83531a96)) (q (w 0x224a14ecc9916f6 0xcc43e8cb312a2 0x2222019c29d1102 0xce6d180331622) (w 0x66a14ec07d0225 0x8040c542b78d8e 0xce15d80328737 0xcda405cb1d1125))))))) (q (q (q (q (q (q (w 0x1bc1d3495185de 0x3c00c8748963b 0x1d225dec8a5002a 0x31da61cc0b90192) (w 0x31de2438483072a 0xe5a659c57d024d 0xe941d78407009e 0xf6c24583ba9a23)) (q (w 0x12ac31a89089a97 0x360601a818a9af3 0x18642a2854303fe 0x19d42da89a10cba) (w 0x369e15c89529b37 0xa42427c52d109d 0x9a41578db181a6 0x12ac31a89489b67))) (q (q (w 0x7ac1818c309b6b 0x2b405a86969863 0x36e6255872a9b6f 0x3c00a80190f29) (w 0x10ac00a4dbb8fe6 0x3c62d4dbd8842 0x134425f8c5b91b2 0xc401481c49b7f)) (q (w 0x1f163e2827c838b 0x42a6e0c2f30c9d 0x15c4427410b80f2 0x25ee261897a909f) (w 0x20026e1c3ef0709 0x36126e2c82d0cf2 0x23ba6c2c15902ba 0x1104271861714e6)))) (q (q (q (w 0x2a5a6e3c15f02ba 0x1fe409d823f14aa 0x1bcc03680710f76 0x16c0ac815b01ca) (w 0x3b440884e30096 0x20a40a4810f022a 0x1a0c1658681102a 0xbbc5408d8494ab)) (q (w 0xc8415d8b5d0ffa 0x1fe2540c801027a 0x90411e87bb00ee 0x1fe41908c269b93) (w 0x16c099815b00ee 0x309c36a866a80ef 0x1fe40ac815b0362 0x1dc3dd841b00fa))) (q (q (w 0x372402d810f0266 0x20a405382bb0222 0x2004540882d0cea 0x368203bc0a714aa) (w 0x29c03b88150576 0x4e403687ba80ef 0x39440886f3130a 0x26ca540c04b01da)) (q (w 0x1fe420d81b10d9e 0x1bcc03680710f76 0x16c0ac815b01ca 0x3b440840718096) (w 0x19d440a882900e2 0x1c6540882d0cee 0xac1778a5b0ff9 0x39437f86f3066e))))) (q (q (q (q (w 0x4f41908a910f6e 0x3b440886350096 0x19d433f882d102a 0x20040388dc91052) (w 0x28945c5407194aa 0x26ce11e86cf8672 0x20a41908d1f0ff2 0x36943714a818cea)) (q (w 0x2044540882d1b0a 0x1c408a813301da 0x369652a88010576 0x19dc40a813d1501) (w 0x34a2540ca551002 0x1edc13486ff17fa 0x3b4408832116ea 0x36943fe8a551002))) (q (q (w 0x4540998a81105a 0x1c46d287fd058a 0x20a2038c0a700ee 0x267c3fc40779312) (w 0x19c2191c8110646 0x371238bc7170f62 0x2e2c336823d0c6a 0x1dbc3b586d50f66)) (q (w 0x20743fc85cd169e 0x161c2bb858b1052 0xc8c271862f0c5a 0x32fc157881902b6) (w 0x18345484323855e 0x2a06481892108ea 0x2be414780970de5 0xa840ce8a4d17fb)))) (q (q (q (w 0x208c0ab8ad516ce 0x2fe26d2c2af04d2 0x1b6439f86bb0d82 0x23c44f083f308ea) (w 0x20140eb80050ce6 0xf4c6d283171042 0x2a043a5850f0a26 0x1aec08b4a8189c6)) (q (w 0xf4c1fa84910db2 0x75c00285130a1e 0x4c40968821100a 0x1edc3da86c10ea6) (w 0x602002c4eb027a 0x162c0e64181838a 0x1454041c58096 0x162c3158677102a))) (q (q (w 0x1f6409a8005855e 0x1bcc07780e51022 0x35c1578181038a 0x1bcc0648b468303) (w 0x75e13480e901ca 0x75c3ec81350d9d 0xabc66f8829047a 0x20040c087f91886)) (q (w 0xca45a5821f0436 0x60618b82af03b6 0x4d4195800504d5 0x1f6406b8317065a) (w 0x1bcc078881101d2 0xabc134828f012e 0x208c0c08a4d15f2 0x474524400582ae)))))) (q (q (q (q (q (w 0x19e44dd834d038a 0x1bcc14f80051002 0xabc134828f012e 0x208c0c08a4d15f2) (w 0x13345a6400582ae 0x1f6419188150cee 0x29341478005018a 0x9a40ab88230302)) (q (w 0x173440e4005855e 0x4d45838cdd18d6 0x34843ec86f3102a 0xa3c57c80c514f2) (w 0xc9c400823d05ba 0x60c3fc818703d6 0x208c0c08a4d051a 0x337c414826902ae))) (q (q (w 0x1bca002c2af000a 0x2b545b38097149e 0xabc4e582af000a 0x4762208b5a800b) (w 0x203437980f11022 0x1441680d3019e 0x4020c0c09701ae 0x7040e24183985a)) (q (w 0x1da0e0c055055e 0x154a03bc15b0cfe 0x32fc40c41c58aba 0xb94002882d00ee) (w 0x1de1578269051e 0xabc03b8b111039 0x20a203bc2af0c5a 0x161c40c87f9160a)))) (q (q (q (w 0x208440285810b16 0xb9403b88150c5e 0xabc1348181051e 0x200203bc005105a) (w 0x1545fe8077060e 0x20320c0c2af04d2 0x18d46e381d781a6 0x20543418ae684d7)) (q (w 0x1bcc078881104d6 0xa3c1468097030e 0xc9c17d81eb15f2 0x6a40c082a10652) (w 0xabc134882302ae 0x200406b8005105a 0x26ec0e6418180ee 0x2d9c02580550382))) (q (q (w 0xa3c14680970de6 0xabc134882315f2 0xbec1948c848383 0x20040c087f90382) (w 0x9a4411815700ee 0x55c17f4077855e 0x1dc1578b4b1046 0x161c4d988288303)) (q (w 0x4d431781bf0ff2 0x9a40c0828d054a 0x1dc56a82af062e 0x1d4c62981d6837f) (w 0x4dc2758bb90ec2 0x1a0c41488150b42 0x61c40c828f0d02 0x6fc400832703d6))))) (q (q (q (q (w 0x1dc5a5815715aa 0x9a40c0828d1046 0x31b4002882d055e 0x55e2c3882880ef) (w 0x2dd20c0c5a10a71 0x17342a9876b0f66 0x2ee20dfc15f02b6 0x8f42d08b8b1592)) (q (w 0x15e42b687f91032 0x1ecc5588ad48383 0x154c408876b01da 0x70440e85cd037e) (w 0x18b4400867f1052 0x57c0ad873916fa 0x18d403b87d9055e 0x2ba20dfc005105a))) (q (q (w 0x154c3b587b309d6 0x55c0af815b0b9a 0x2054002882d0c6a 0xabc317881d037e) (w 0x18b448086868383 0x6fc0e086890ae6 0xabc00280770fb2 0x26dc325400584d2)) (q (w 0x1de40c85a11772 0x269a0dfc0ed0909 0x10e41d741c181e2 0x9ae0d18b0e83af) (w 0x206214fc97308e9 0xebc1b083710a76 0x57c0ac8441101a 0x1b3e0a683468647)))) (q (q (q (w 0x2e2a411c061020d 0x17340ab4973847a 0x55e0af815b0aa6 0x346a4d3c6230521) (w 0x187c51349b38896 0x29264b987f89377 0x18b2526cb690aa5 0x13645744a81858a)) (q (w 0x18d42718ae89563 0x2ba4682881c9593 0x56c59d4ae78cda 0x138c3364b0582be) (w 0x12ac48f4b0f8c6a 0x9b6227826c923f 0x2cee40c85a11771 0x20645dc85a11051))) (q (q (w 0x2d362c18589168f 0x2da60028d850ff9 0x18bc2c38581168d 0x2da440082b511e6) (w 0x26f45b44b47937a 0x10e42c3832297f3 0x8f402d87bb1052 0x56c5c581b70476)) (q (w 0x1ba43af86cd02b2 0x1b8c0af815d0f1a 0x143fe8d850c6a 0x200415c87f9168e) (w 0xf841d74323856a 0x2ff61f085428f77 0x344a582cb051039 0xc8c3174c2d8646)))))))) (q (q (q (q (q (q (q (w 0xc8c2bb8b048647 0x2d1c3b38c2d1052 0x2d1e15d862c8647 0x276a616c2b90c5d) (w 0x81c2e249db85ca 0x12a45da420787d2 0x310e271850c976b 0x20b4642c2b5142d)) (q (w 0x25cc4144d058646 0x1ddc5a387d892e7 0x8f45c586cd137a 0x1fe431485871052) (w 0x1ff468288011b4e 0x1c43ec4d05800a 0x5640ae877704fe 0x2e2a690c0050ffa))) (q (q (w 0x34846d2c6e90da2 0x2a4a6e2c829047a 0x2a5c28980650d5a 0x1adc3a9863b020e) (w 0x9fc37186eb0f1a 0x5743ec80b30286 0x57c0ac80030002 0x1ff42208821100a)) (q (w 0x37142718829000a 0x19dc40a86791002 0x3414191882d0cea 0x20046e287f91a3e) (w 0x20b468286790cea 0xaec64c40018646 0x341633b86288007 0x19826e2c323105a)))) (q (q (q (w 0x19e43984dc789a6 0x372e191882d1b93 0x134c471861b08d5 0xd842cf82e5014e) (w 0x14ec29c827b04fe 0x1ff40af815902ba 0x23cc3ab86a1000a 0x8f40d8446b8e9a)) (q (w 0x9fc23a87f901f2 0x2484573860d185a 0x1d2c36a86a11206 0x5640ae815b0eae) (w 0x372c40080050ffa 0x18a427186751052 0x371440a8323105a 0x373e0538a0c9b9b))) (q (q (w 0x26f4479827f0a76 0x143c2508ac70d9a 0x5640ae815b08d6 0x11ae00287fd02be) (w 0x18ec3348b8f0be5 0x2b9c19c841107a6 0x1bec3c585130a1e 0x1b4436a8dcd1242)) (q (w 0x11ac5c588190d96 0x50c61687f9047a 0x2034410880503a6 0x20a46e588010002) (w 0x20b431484e30cea 0x74e6e288150646 0x74e0e981270fb1 0x55c13f86a10edd))))) (q (q (q (q (w 0x5640ae8579103a 0x55e0e980050ffa 0x2e2c334c9690d99 0x1c40ab87f9047a) (w 0x285c31688291002 0x5640ae82bb196e 0xc8c41680050ffa 0x55e2c081d280e3)) (q (w 0x138c2c3846b1051 0x20340e981571032 0x50c191882d0002 0x19a2038c0710fb2) (w 0x20a443d8ac7014e 0x20640ac815d02b6 0x19dc2c380050ffa 0x20b40ab8071102a))) (q (q (w 0x74c000880d0646 0x1c62c581d28003 0x40abcc851001 0xc8c41680710ff2) (w 0x1c620085268003 0x28b20e9c3d30969 0xc8e5ff83ef0c1a 0x11ae1ed83d30bf1)) (q (w 0x1712334c40f0a25 0x270422f480583fa 0x33c450885269043 0x28462c3862892d3) (w 0x1a8417784ab1a69 0x19fc690882d102a 0x143fe8a110cea 0x2fc5b086f295cf)))) (q (q (q (w 0x283c2508c4d1a06 0xbbc6c286a10f52 0x20342258675105a 0x1ff4000881115ce) (w 0x30b2379ca11000a 0x323c4004ae78b12 0x1bcc40082b50de6 0x18d403b46f38b0e)) (q (w 0x1284269882d0b02 0x1bcc41480a708ce 0x9fc00088110896 0x5640ae862900ef) (w 0x28fa5c7c0050ffa 0x2e3c33b88150286 0x8f45c586d10df6 0x2da441686f31052))) (q (q (w 0x18ba40ac2b51002 0x5640ae881500ee 0x55a03bc0050ffa 0x55e3798829047a) (w 0xdc41d5838d1609 0x55c4168b3b0b02 0x56c5c581b700b6 0x2044379882902b2)) (q (w 0x1b4437189dd0002 0x1de03b86e90ebe 0x1dc0abcc2d0ff1 0x20b41b08d8c82bb) (w 0x1d9c4798b4d0a76 0x206440e85cd0aa6 0x1fe40ae85830af2 0x57c0ac815b00ee)))))) (q (q (q (q (q (w 0x204422586f31052 0xb2c50b40778002 0x46b2881082bb 0x20b240ac0770fb2) (w 0x292240cc81516d2 0x2064374875f169a 0x1bcc4148bf90d9a 0x295240ac815105a)) (q (w 0x20544008d2d018e 0x20b240ac0770fb2 0x20442258b691ac6 0x1fe411e8da50002) (w 0x18bc55982cd1002 0x20a403b87d9102a 0x1bcc4b940018de6 0x1a7a03bc6e90da2))) (q (q (w 0x1dc0ab48118956 0x1de03b87f90b16 0x1dc40082c9133d 0x1dc4ba880082af) (w 0x20742f5855280ef 0x6cc2c085771772 0x20a40af815902b6 0x1b4437189dd0de6)) (q (w 0x55c3fc86e90ebe 0x3484406407780ee 0x1f620abc0770002 0x143fe87770576) (w 0x18b403b8001101a 0x39c6c3400182ae 0x182420185e4800b 0x13245a040778c06)))) (q (q (q (w 0x5662258b6a82af 0x2ba20adc2b3021d 0xcc3f1415f92be 0xfa61f48d6a8067) (w 0x120a301c2af16cd 0x356401946f38896 0x1f660668c388eef 0x352a1eec3df07b9)) (q (w 0x5c13647e38b1e 0x1fe609e8c6a84db 0x2d123fec4e31955 0xf1c2804801855e) (w 0x15f46cd44fd89fa 0x20361e98b028a03 0xeea40ac09715f9 0x279a40cc4a30952))) (q (q (w 0x246c4d7481d8a56 0x9fa414c4d301a6 0x1740db482d82f2 0x4665491b832e) (w 0x27064e0828292e7 0x197c25082e508be 0x13044d749e78cba 0x19d432c4a3f8c7e)) (q (w 0x29561f286649493 0x14ea559c4370a4d 0x23ba57ec27f1a4a 0x1b72489c1011226) (w 0x98433686950baa 0x14d413f860f04c6 0x3012581c0010b4a 0xec0cc4b059192))))) (q (q (q (q (w 0x4140498bda9677 0x11d2049c001020e 0x5442934b4181b6 0x1a163428435098e) (w 0x11cc06d837f148d 0xcea523c00111de 0x129c22e4b4596ae 0x434b89730776)) (q (w 0x12bc556845c969b 0x32d25abc90512ae 0x2e40874b678192 0x331467c4b6981ce) (w 0x3c00c801a9717 0x148a5c7c7d3002a 0x1834672407180e2 0x2fe647987a09773))) (q (q (w 0x31f2602c94b15d1 0x1642434c39827e 0x13c2434c6b80aa 0x16944d24c7d8096) (w 0x429d853907b2 0x32ae1c68afa991f 0x320a58ec3731639 0x19b2641c00900ce)) (q (w 0x11d2662c63b09da 0xe12277c0df09de 0x13cc4d24ccb8e26 0xcd2672c00109da) (w 0x23fa690c7a90dfe 0x10a40074d2d84c2 0x4d40824d358866 0xf4c2874d4b81be)))) (q (q (q (w 0x19d43144d598a26 0xbd600082f49acb 0x1cb2585c0011615 0x456e472d8002) (w 0x1e000800695bb 0x110a346c0010d19 0x434b44438002 0x1b9e00086e68d2f)) (q (w 0x1b7234ac0010d29 0x436f46dd8002 0x2ade0008ab68dbf 0x762349c0010d25) (w 0x45e641d98002 0x2fd60008bf4979b 0x99a4d2c0011349 0x460e42678002))) (q (q (w 0x2e160008b84983b 0x2fc25dbc001176d 0x45ed4bf18002 0x2f660008bd897b7) (w 0x1f12667c001199d 0x46db47c58002 0x35ae1908d6c8003 0x30b26b6c0bf0e49)) (q (w 0x19d44534d858b06 0x175c4694d879152 0x4f45414d9b8ba6 0x369619084eb13ca) (w 0x36de0e986d90e85 0x45c096803f025d 0x1d040e980ad0002 0xfcc1dd86a30d7a))))))) (q (q (q (q (q (q (w 0x164428785131ab2 0x1bf43a986f50d7e 0xfe34a86dc8003 0x74e5ea82371349) (w 0x21f443c84a11899 0x1d4c6ae87770a1e 0x1bf4000890312ae 0x29c19b86f50dee)) (q (w 0x2784338863d1b4a 0xc84339813d11da 0x15e4616400189d6 0x15e615d8b10846f) (w 0x14b40d085710ac5 0x369614d85668d7b 0x20ea6e2cc09071a 0x2c426e5c8ad02e2))) (q (q (w 0x2e826e2c5771b8a 0x30a43db4ba18322 0x4f419080011853 0xbc08c81228003) (w 0x293208cc00b0062 0x1a9a091c52b0b9a 0x19603286a795ba 0x66655b86c70331)) (q (w 0x373626d84a318e1 0x1e5a6e8c4e30ce5 0x22fc00c800f002a 0x375634b83ba9ba7) (w 0x375e22980ef0905 0x9fa52ac3e314a9 0xf7c1d34dd982e2 0xdac6998d030052)))) (q (q (q (w 0x377630e865c9bb7 0x244a6efc2ad1695 0x378e09a8de181be 0x379627084db1575) (w 0x379e1f383e10a41 0xe9a51ac4ab1469 0xdcc2368de98052 0x37b606f84749bd7)) (q (w 0x15dc6694def89ea 0x37ce2bb86309be3 0x223a6fac4cd0cc9 0x6ea447c59b0b32) (w 0x1c3c1c24df782e2 0x25c08a4df99576 0xcfc3164dfb8226 0x18d4488433f8682))) (q (q (w 0x150a6ffc9211bfb 0x38062cd859706e2 0x197a701c5cd13dd 0x2c2a702c5970b3a) (w 0x381e33788ed09e2 0x150a704c5810c55 0x6441504e0b8afe 0x13ac4f54e0d84d2)) (q (w 0x384635c81029c1f 0xd161a28cbf1191 0x26922accc370ab1 0xad43164c378b52) (w 0xd1415a8e089c27 0x29a43c443459192 0x38560548bda94d3 0xa0a70bc0ed0225))))) (q (q (q (q (w 0x19e47024e1982e2 0x168464888d89c37 0x38761728e1b11ba 0x33861508ce10545) (w 0x14e470e827b04be 0x79c36689bd11e6 0xad4295854b067e 0x38761a2884502e2)) (q (w 0x374c2d084eb192d 0x236433c868311ba 0x1843e982570c5a 0x64415380ed1b76) (w 0x5c470e81bb0366 0x21141a2833f044a 0xf0c1e483cd1842 0x286429c4257856a))) (q (q (w 0x23643c188dc9433 0x383431686810cf2 0x1e0c12b885c8f07 0xad41a2833f044a) (w 0x16842718c9684af 0x1a0434188d91ba6 0xcfe1e683c90786 0x1e0e50b862d11ba)) (q (w 0x1e0a50bc30b1c35 0xad41a28257044a 0x2372158c2b104af 0xac44a94345942e) (w 0x106c70742b184ae 0xf245c786831ba6 0x23642e683c3079a 0x95c12a8253044a)))) (q (q (q (w 0xa0a12ac2b1068a 0x15dc3984257804e 0xd1612a88d10563 0x6440b888e50541) (w 0xd121e1c1b90376 0x15dc66988bf0d06 0x954468859b0b32 0xd1634b8cca84ab)) (q (w 0xf26154837d15d5 0x17ca1e6c8e311b9 0x36042a147318b42 0x165c0f087838a8a) (w 0x15458b48e58b36 0x15d42bd825a95d7 0x15ee12a81e703c2 0x22fc33f843b0c01))) (q (q (w 0x166c2cb859919a6 0x2e3e1908334962f 0x78412c8b1704b5 0xd6a58bc25503ce) (w 0x51c08680c3016e 0x2c5e2bd8b169997 0x351a6c0c44b1b59 0x278c2414d478642)) (q (w 0x240c49089aa93c7 0x2c5c2bd888e9357 0xb9417783cc8af7 0x1b7a1e6c5970b3a) (w 0xcd2447c2e705da 0x17343fc4b1792ce 0x383e03c83ac9c1b 0x386e13082630e59)))))) (q (q (q (q (q (w 0x294413d8c070366 0x1bdc37c85ad137a 0xbbc0b8833b1516 0x237446481430c6a) (w 0x19fc33a88e5117e 0x21cc112888d0b1a 0x96c422857b11a2 0x21740f3825503c2)) (q (w 0x38762558aa68af7 0xabc3f9857b0c51 0x15ee616862f0576 0xce2353c6a700c5) (w 0x129c3254e1f8286 0x179c5914e218c6e 0x79c12a81e104b6 0x79e2bd858b0af6))) (q (q (w 0x167417282ef166d 0x1cb40d942558b2e 0x15ee02c8d5484b7 0x269259bc31b0669) (w 0x9e419d4d558ba2 0x166c2cb85449c47 0x29ec2ae8b4e9c4b 0x38a6266865c9c4f)) (q (w 0x33e2523c365148d 0x1bdc39688f30b4a 0x389c05480af0636 0x5c4503893f0676) (w 0x211446483cd047a 0xabc15c8e0110ba 0x1734446858d09c6 0x166c2cc8cd311a2)))) (q (q (q (w 0x1fcc0a1867511b2 0x22fc4ba8873024e 0x24fe31786290cee 0xa144228e2508fd) (w 0x1fcc33b88bf0586 0x22cc2258625024e 0x18bc2cd859d127e 0xf3400042858c52)) (q (w 0xa1442e897510e6 0xa163148677117e 0x25243ab860f15d9 0x168c55f43cd8a1e) (w 0xf3426e8c491526 0x198c36e86df0942 0xb9417382ed032a 0x23245038e2702e2))) (q (q (w 0x211447280b3047a 0x229415782b910ba 0x1fcc0a1862f050a 0x334c46885cd024e) (w 0x19dc33a88bf11b2 0x165c2c685990b3a 0x21cc314888d0b36 0xbbc000428592ea)) (q (w 0x2374344885d079b 0x16364ba828510e6 0x232434482b911c9 0x20dc15c88448b33) (w 0x21cc344885d05de 0xa1446e862f12ea 0x163445f867f11b2 0xa1631785990c52))))) (q (q (q (q (w 0x2c8c142458d8aee 0x162c0d588448b33 0x23cc3b48cf90aa6 0x154a2cdc7af0f62) (w 0x23cc3b48cf90356 0xcfc2cd8b0e8357 0x17342d0852b050a 0x31ca19fc68111b2)) (q (w 0x1e8c3d289dd0eba 0x22922cdc52b0f3a 0x192c25084ab1b16 0x22cc2c588450b36) (w 0x168431a8285067e 0x234434088d90b9a 0x229618b8dfc911b 0x1f4c0a68921068e))) (q (q (w 0xb9467c88950eb2 0x166c42e8b2502e2 0xcfc2c5884508fe 0x16842e6888d0fe6) (w 0x18b434088d90c6a 0xa140f3858d11a2 0x79e50b88dd0a62 0x22fa19fc58b1089)) (q (w 0x22920f3c1e715ee 0x37fc3ac43479242 0x4dc602458d99f2 0x160446447d389d6) (w 0x79e14281e7111b 0x120c24380591629 0xcbc488489593c6 0x1dfc3d98b250be6)))) (q (q (q (w 0x1d9c4ee876b120a 0x229631a85cd0b42 0x19ca46cc0c708d1 0x24fe49088e58642) (w 0xa124bac5130e96 0x311442e433f867e 0x21cc0f082e505de 0x285e19f81a903ce)) (q (w 0x198a576cc4f0675 0x1d2c28784a114a6 0x165c2ce893f0dea 0x14142f3862d0d0e) (w 0x15dc46885cd027a 0xa1419f8599047a 0x24fe27581e710e6 0x269208cc1190319))) (q (q (w 0x3112529c5a50b46 0x201c5a2885d05ca 0x201e64c88dd0c6a 0x22fc2cb859d1c51) (w 0x8f40f088068b2f 0x22fc0f388730b32 0x232419f81a9127e 0x16761908a0083c3)) (q (w 0x782403ca610675 0xf0a0f0c2850b02 0x1bfc36a8335062e 0x8f450b8b250f52) (w 0xcfc0f388730b32 0x4d40f043c39192 0x2ba20f0c1e710e6 0x3344484a3d947a)))))))))) (q (q (q (q (w 0x4cc08a811304d2 0x20dc5a2805b10ba 0x166411e8a170786 0x232419f81e710e6) (w 0x1fcc64c88dd0c6a 0x11bc49f88bf03c2 0x1fcc07688008787 0x232467f885d03c2)) (q (w 0x21cc19f85990352 0x23741e188b303ce 0x160449f88bf1932 0x5c413d41e1850a) (w 0xcfe15a81e083cf 0x38521e1c2b903c1 0x217450387bd0166 0x17cc02285a3055e))) (q (q (w 0x14ac2e68bab0aa6 0x27743c2857711a2 0xcec37a86f70df6 0x381417287f30286) (w 0x8f414281e10c4e 0xcfc43983c3108a 0x78431385970b32 0x165e142888d050a)) (q (w 0x232467f82af10b9 0x237414281e10ada 0x21cc1e188450b2e 0xcd23f9c599067e) (w 0xc84400cdfd139a 0xabc42e8255111b 0x211411e87f311a2 0x21cc2cb88dd0786)))) (w 0x7843138599067e 0x7860f082bb050a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53330676514869),(1,16980385945),(2,127008022667411),(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(25,548888),(31,262463237744553761983627837444),(32,1612345298024325127),(35,84929621543246900267909127),(50,19948751844240868136501252),(56,1153045214430617760),(59,77380144848956866029813934),(65,7674638263316085088392),(73,693271812246240726328182636550),(74,12544200348019135275027),(93,125908376821907),(96,959382182505652371),(133,6789122479188201341073),(140,564567156877839405092045127845),(142,562997787881906198),(144,127006949040225),(145,4169428086951623770150),(147,1900697),(148,84122639433780),(149,3579082729299630407712),(171,9445872500153832145056),(172,1139534415213011092),(173,869282699281612948),(174,16980123801),(175,1616859344019447902),(189,10773348923201055662084),(192,13134644792563807830052),(193,19647332235236435579551764),(197,810742502202318980),(198,1026915284316102788),(199,1026919682362613892),(204,32038674249289998237229062),(205,1324114368627269638),(211,1035923583082487942),(213,8539926918379562255679575762018345),(223,118211594469529),(224,968375086901174407),(226,1337629569381580838),(233,152464114477142015958780054190553332850734),(235,1085495066699636872),(236,1769972931565568044),(240,235),(243,11363649245956354228265),(259,131957302001805),(263,886461785994385625646570528800),(283,1892521),(292,77380144839928223211208864),(295,633896029395852148003835232401),(296,1657386792527913008),(299,11363505130768278126597),(301,402911936794586905668454704529741002719236),(307,32038858743756181790359570),(309,1071984270167023791),(310,959367887847751827),(330,564567155771016743521914978452),(334,828755250907390102),(335,14094852763866106617878),(344,17181761729),(347,1787985130246430726),(362,1135025313731870844),(367,124258908332187),(368,14020088513050473570349),(378,7748182559818357853107012967604268),(381,8633945525140149616802),(382,1053948428361777314),(383,1053946228801650850),(385,1139539361270186146),(388,4501514521223411515440),(390,37782916774043986845630496),(393,16020111946448387969286152),(401,945892588104166460805685567520),(418,30830486412040401280090116),(419,1860091657854001255),(423,80273342496835),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(435,1459212463857246212),(436,1459221259950268420),(445,1026937276964839556),(449,1468220762757849094),(450,1468229558850871302),(459,1035945575865442438),(461,810740302977540228),(477,15053020595190753755202),(479,923326993851793540),(482,932334193106534532),(484,103370500236973927715029079),(485,986377388634980484),(486,68725986828341),(487,119860593524899),(494,1153060607123661005),(500,138554573168781),(510,117660160016448),(524,106389051217826614702506001),(545,262468981064678267941168398340),(555,981902380739747986),(565,1657386791521067056),(573,70730019589193056174588066),(574,138553499058360),(575,8412530502476195242009),(587,120410818699412),(623,1585320401255964704),(631,1540281106178916377),(638,15034212566),(640,9335137994716076212392),(663,15436906723),(684,108207052178234428816678950),(686,2941225),(687,131404995559591),(700,1892505),(701,118211594215559),(710,37783101313563211451580452),(717,115154353777909426801123369),(718,4612194981814492069920),(727,13429734148748914294828),(728,13429788193594314162220),(729,13429788191944442740780),(737,2810177),(738,1080994217999302828),(739,1135039063399170220),(740,1135037413527748780),(749,15053047628335000698926),(752,131957436235982),(753,131957436039342),(754,131407076245678),(762,15680241429891399680048),(769,12752167047),(779,1927607717301207090),(802,138555311210682),(808,309521885785527021148983107625),(810,4612122915425703477313),(811,1711436584052031539),(812,17181843637),(820,1585381974309847072),(821,130568157919433757775233056),(834,132506252386497),(836,1900725),(837,117112081981461),(838,1769950938648330244),(839,15385147558008749203476),(840,29319919505397767626555414),(841,1751958533056086060),(842,1823994134176776196),(843,1842008532686258180),(844,7748447747163028619411),(845,14020088513050473963612),(846,1711489362825265260),(847,4612100396326377136148),(848,3547445),(849,14352044320389790793794),(850,1031445275242299525),(851,19948161548430509430849540),(853,3252489),(854,3350793),(857,963862685744357416),(859,3514649),(860,3547417),(862,130857387729065),(863,3383583),(864,3547423),(865,3252517),(867,3252519),(871,7121298999747529801873),(872,3481897),(874,3547433),(875,14499618272979467206722),(876,14794766178158820032578),(877,137454121820307),(878,1819512527466643500),(879,1842030525603495980),(880,14942340130748496445506),(882,66798649100343070398029832),(883,1787965337157812228),(886,14056905428455328612372),(888,3350845),(889,122060220833942),(895,3547457),(896,77380587633865579531305157),(898,3252549),(899,3318085),(901,3187015),(903,3252551),(904,3318087),(906,1878068121400131634),(907,4501446958431162843186),(908,11806208974137992675345),(909,3318097),(910,3318109),(911,80273342496875),(912,8560320698775009263749),(914,756685010740740136),(917,15385147558010427047996),(918,2150190453584585897409895756611588),(920,13577366650333441073200),(922,2810153),(924,15570739353),(926,34155954856778657585217574),(930,1026900988382969956),(932,954843394345042004),(935,12416393268),(937,3514721),(938,864771401797632064),(941,15385071001765033975876),(942,3449189),(943,3481957),(946,128107332632660),(948,3449191),(949,3481959),(953,33853944789819434383802372),(955,186922681524277),(956,2271904730338006202848682145497134),(957,1134987379439861884),(958,12064648055249806393410),(961,71335183677961894102401192),(962,3481969),(963,828750302635278469),(966,1860053722890649650),(967,1080944183911415920),(968,963850593599782998),(969,1035908187637710950),(970,684627416702812184),(971,1008886589873487968),(972,810728206269186100),(973,5608413749481610649624),(975,15790975944126590918748),(976,107605761626495690282967060),(981,3137845),(982,864775251229179968),(989,1067480668794552456),(990,15385039458423552778281),(994,51177427936563469212387987540404125700),(1001,4501514517374382506009),(1004,815235655193903188),(1009,15053034108739421585474),(1010,68915560935102388437680265),(1020,60479649620016),(1022,3579060207452061696022),(1024,37783101291024319976538160),(1026,1080994217999302833),(1027,19647258394216945212882952),(1029,196828688343107),(1030,14021128846212858519629),(1032,4612122914324513988628),(1034,118210788761747),(1036,123314344747336099095494722),(1038,13134545706772720951337),(1040,1391662868097286164),(1041,10330361346455935025169),(1043,11843372695856515293204),(1044,140754468642997),(1046,11363649242107861958661),(1051,4612194980714644938793),(1063,127008962560169),(1074,77380587633869427754893516),(1085,77380587588826834210037908),(1087,1080990366486618164),(1089,7859263343234412232836),(1091,828754700680888336),(1093,810732055700734004),(1094,4612194981814492168240),(1095,15089914069593136472110),(1098,69521425950584990816551062),(1100,1914089222039158820),(1106,13245325257006199382081),(1132,117112082825369),(1136,12618036870511105556559),(1137,1139548160517644476),(1138,210014103650369),(1139,2892057),(1140,309514329740841444447195701270),(1141,104465954152598),(1142,210015110283326),(1143,1540282755446382614),(1144,210013029818430),(1145,3416421),(1146,3023205),(1147,1265563178176659478),(1148,28412966809682178847457288),(1149,10330415389651463372805),(1150,1540284404713701401),(1151,11363577188362316300313),(1152,106115020243097),(1153,3383639),(1154,3416445),(1155,37783433305411993916112928),(1156,37783433354953239219109920),(1157,37783433323428041827393568),(1158,117658684162199),(1159,1071984270166614182),(1160,1720442135448969278),(1161,28412966877236173258014740),(1162,1265563178176757782),(1163,1540282755446104086),(1164,4501514520122959978537),(1165,10920936384940078211079),(1166,77380587539285588705976468),(1167,12544348973408069525524),(1168,3383679),(1169,3137917),(1170,563000536795168828),(1171,123709488226454),(1172,117112082432133),(1173,131957436063918),(1174,3121521),(1175,37783433377478385121067088),(1176,101709120864280),(1177,194071185047614),(1178,228705801322558),(1179,141304223498304),(1180,141295566454848),(1181,1612349146651205702),(1182,990909030104211609),(1184,3468402264857574031380),(1185,3121473),(1186,18611443550928946813736404135912677439),(1187,2892119),(1188,4501501003276764282912),(1189,1724931989905735712),(1190,176479804309566),(1191,37783433282875301464145940),(1192,11806479192865823432736),(1193,17181376681),(1194,227057339318366),(1195,3416405),(1196,2892117),(1197,128103306002456),(1198,29319919527919614859722784),(1199,3137895),(1200,1044962122311327910),(1201,2892097),(1202,1720437186975481918),(1203,2629941),(1204,53174312725013603862994049607857086524),(1205,127008023134358),(1206,210015110414430),(1207,3449173),(1208,1535756613347213332),(1209,30225949706249592599789572),(1210,4058720597062372040736),(1211,3449113),(1212,67076719509569),(1213,123709354033357),(1214,101715093651496),(1215,1873533183140954144),(1216,8634107674520225783943),(1217,17181769909),(1218,562997786539589664),(1219,4501500985682430394400),(1220,4612194981816908087334),(1221,1445688469291827220),(1222,160950945671151468505186172948),(1223,17181843640),(1224,6789217058628868161672),(1225,14295867540),(1226,1873550777608962080),(1227,61151627840759840220177419432091844640),(1228,210014103650355),(1229,3137905),(1230,3023207),(1231,1507497),(1232,9445872508951536042172),(1233,959375034605666356),(1234,262470492037476332793191841836),(1235,950360688592978068),(1236,103366442524819),(1237,1860038328989564990),(1238,1391671665264181284),(1239,1153060609606779061),(1240,633901773306272447823716139170),(1241,125908511531156),(1242,139102516822164),(1243,3121509),(1244,8560316187477793636484),(1245,1044961021927252132),(1246,3416373),(1247,1153060609002676412),(1248,1535760461839237140),(1249,25692699239112873404039188),(1250,32644723813297375276466196),(1251,30528992889958886600376340),(1252,14295867539),(1253,139100570427540),(1254,3137857),(1255,4058707070319363227680),(1256,1391648023012311072),(1257,3514709),(1258,9297843613625530097688),(1259,118210789007510),(1260,1044936279962443912),(1261,1153060607592603709),(1262,3383655),(1263,2941285),(1264,210013231210558),(1265,999917327125627030),(1266,210013029646387),(1267,5192923331761277002917761473871892),(1268,15384967400829514850324),(1269,4612194985664729186352),(1270,4169459608299785142320),(1271,4612194985665198800944),(1272,1153060609606820021),(1273,131407076188334),(1274,77380144857964063808397509),(1275,126045754128802428943106068),(1276,11843233067774922489876),(1277,232752374717855211716054614036),(1278,1860047126156558406),(1279,1607847196291276870),(1280,37783101291024319976439840),(1281,1860038328989499414),(1282,118209849352345),(1283,279804976653788186213557207060),(1284,1017935026519163058),(1285,1044961022799618212),(1286,120960574455877),(1287,208915598639164),(1288,2097393),(1289,828750302635278481),(1290,1711489362825265212),(1292,32644723813277031559643172),(1293,12415565848),(1294,4612100385331395133472),(1295,2793769),(1296,2531625),(1297,101165808427141),(1298,2629929),(1299,1044961022799683748),(1300,19647258394216945212899348),(1301,1017933926738911410),(1302,1540284404713799750),(1303,1535780805086429254),(1304,3137893),(1305,1711436585461653596),(1306,12987070831177568526401),(1307,1585320401323089985),(1308,3449175),(1309,3137879),(1310,36876406926329292692013126),(1311,140754468692149),(1312,175928370536496),(1313,210013029818433),(1314,101715026640920),(1315,255924466300163609241788862052647153520837195420868614),(1316,16980517045),(1317,623994323983129723818510745796),(1318,4058747620860099018790),(1319,139100570427525),(1320,3449129),(1321,2292182188181463838263381710028846),(1322,1153060606586691772),(1323,5111761502069798697521240633606277),(1324,262473514794756239832709087236),(1325,12148048020),(1326,193520556703769),(1327,4501442454832206561312),(1328,1445673074249859080),(1329,633896029395852146902847193233),(1330,137454121795771),(1331,1157563658807279681),(1332,1661881595122647120),(1333,1724931989905834064),(1334,4612235516962065317920),(1335,626461136084909589234153734276),(1336,1441240395807178812),(1337,3514711),(1338,1044949475913769093),(1339,13134568224770857803817),(1340,139100570427539),(1341,10920927384338698674214),(1342,1612356293946564678),(1343,29319919527907518889558048),(1344,17181352089),(1345,19647332235247982129446932),(1346,5192920853161189796119410466488524),(1347,1544788004811014176),(1348,37783433354935644885319712),(1349,37783433354935644281241632),(1350,14020088513050473668653),(1351,6491004971315210977273829407555616),(1352,210014908899393),(1353,123314603042287727034376258),(1354,20771479608898340437291402634765606944),(1355,12987016787982039646225),(1356,37783433354950489835978772),(1357,4706086072895540145821421006397460),(1358,3579082729299831734292),(1359,1531274456545517588),(1360,1445673074249875476),(1361,193520556802080),(1362,10330361346455935041553),(1363,4612100396326712680473),(1364,15385147566807594008612),(1365,1020100375804530819952653279273),(1366,14020088513049064480837),(1367,103366442524836),(1368,1720497661390233703),(1369,1153045214430232721),(1370,475423382946137693177195593753),(1371,1783483730447679532),(1372,114861087508179586625601596),(1373,14610298737421724516418),(1374,3023201),(1375,34156139337732942207516704),(1376,77380587498732848476881044),(1377,1261083214357930004),(1378,2531609),(1379,89464680070542517336350758),(1380,14093875484396838723671),(1381,846777897163571333),(1382,828761849185280148),(1383,11363577184513824161817),(1384,12617949348),(1385,1265547233580154912),(1386,12752167062),(1387,1531332180906229780),(1388,27808430166941764950343700),(1389,1265558230038773780),(1390,1751936540138848260),(1391,574472489769213077312093102117),(1392,1337586683192983560),(1393,138550881255488),(1394,1540284404713824326),(1395,1974441),(1396,1720442135448969310),(1397,828754151395762311),(1398,29319919527907518755242016),(1399,69521167673649961417113753),(1400,12886466733),(1401,127008962560166),(1402,117657945956485),(1403,15101075640),(1404,12617949317),(1405,123709756727494),(1406,30528992813381748808515604),(1407,14430027923),(1408,1080994217999302821),(1409,34896786059861623617969037133244302518922451664900),(1410,1026940575633997924),(1411,109413756452999),(1412,131957435981998),(1413,33551491928950896100589612),(1414,34156213174254881468891184),(1415,1720443784515035223),(1416,1892536),(1417,1153045214363574432),(1419,1391648023146627120),(1420,6789217068524942598277),(1421,1607847196761096240),(1422,959381083127947397),(1423,77379886400858658216100000),(1424,1153060607928934560),(1426,14020088513050473963580),(1427,138552827412575),(1428,14899929223),(1429,15504023736),(1430,1153060609606820028),(1431,959370086871089316),(1432,1603389776018030628),(1433,574467049676703749769207529604),(1434,9445872513900143747260),(1435,1441187618913476656),(1436,1080990368634101844),(1437,1324083581899038729),(1438,1044962122310688903),(1439,4612194984565083340848),(1440,12617996332616565071891),(1441,9445602261633180622909),(1443,2097305),(1444,131403989008559),(1445,101167217893526),(1446,3791296842547965798877896812522907600360095748),(1447,1612349146651205670),(1448,1044962121102721159),(1449,101165136601127),(1450,1080943079768596521),(1451,15385147574503101579341),(1452,101167016493119),(1453,562997787680579606),(1454,864792295672823956),(1455,8855121781692070961176),(1456,14430126215),(1457,9298239956233342033961),(1458,8855391997672062066729),(1459,6789217058628868120709),(1460,7932928713543084351635),(1461,1139534415078768788),(1462,1085495068914893005),(1463,1071984270167023814),(1464,959382179284066437),(1465,8855301925678172479529),(1466,210015110225985),(1467,210019539722327),(1468,1333157302144147492),(1469,16175079608),(1470,15101075637),(1471,169),(1472,13577312605488041033805),(1473,138003139313814),(1474,37480611392548597437677612),(1475,11806425149670160670752),(1476,202317723689008),(1477,37782916823603376103587876),(1478,3023129),(1479,175926223011888),(1480,4612122919274463871008),(1481,436899197338763296),(1482,1261054627055607827),(1483,1153060605445120093),(1484,106115490029732),(1485,29319919527918514005606420),(1486,1026918033095172228),(1487,307041169708493863709275947074),(1488,1612380483403702373),(1489,139102516822197),(1490,936862535100989575),(1491,139102516822221),(1492,990909030104211589),(1493,1612350795918647366),(1494,981897982156210240),(1495,936845490254913669),(1496,70730204146703035830247557),(1497,106115624247446),(1498,12987016787981436035104),(1499,119996218156275477900427289),(1500,1720437186371412047),(1501,13134644792563942072388),(1502,981901280825409620),(1503,12987070831176964505632),(1504,1711436585461653564),(1505,114857251049340192068108348),(1506,126035128889805808591347748),(1507,208915598762076),(1508,1711436584052072507),(1509,210014908588079),(1510,6896281739058667973788143892611076),(1511,193520556802073),(1512,235851754471449),(1513,307042983687519092713074475052),(1514,277330608654923736974124138512),(1515,127008492937429),(1516,307042983687456031321362907180),(1517,3099395315889445421062),(1518,869298094323679380),(1519,106115490029716),(1520,195720251220004),(1521,15385134053259932745778),(1522,114859759342597481028755488),(1523,1603340847884836932),(1524,10330559509787811454981),(1525,108211847827261846859669536),(1526,1513271053555212304),(1527,1603336998922854436),(1528,168797668150216573936684183442075429158916),(1529,25636462686),(1530,63472786966907651102848931733105393708),(1531,13134536697925876686916),(1532,126041880375618785197236244),(1533,1071984270166999255),(1534,8560320698774741164228),(1535,14094897806459651350560),(1536,1441220604597854240),(1537,108312969494662),(1538,36876406926330942429200416),(1539,10920927381589449711621),(1540,127008023158934),(1541,1391629878721429524),(1542,14508622630536774728974344),(1543,14094897793815267631136),(1544,12953493652),(1545,210014103388219),(1546,104465551245351),(1547,70730204196258027511496836),(1548,238048629882912),(1549,2271899778577775274351287710793772),(1550,14905446628855839596585),(1551,1085495069049110703),(1552,981902380337037398),(1553,14295769269),(1554,1950127362490720288),(1555,19647332181198188725927944),(1556,1724914395572043808),(1557,4501428928088392564768),(1558,1900713),(1559,15975263196342934249477),(1560,76473266007791356970631330),(1561,495447640419729440),(1562,210022760923230),(1563,20771479616327491572077834781940203566),(1564,11806208974138261053457),(1565,1085494518219407496),(1566,76171587928187214358814888),(1567,1585320401323024416),(1568,1468220762757849127),(1569,1585320401323090000),(1571,4612122919274463854624),(1572,14942340134597927993410),(1573,14610298741271156064322),(1574,120960709206164),(1576,14508622639543973983731720),(1577,12987070831177568526368),(1578,103366442524835),(1579,1265564827913945120),(1580,126035128889805808591347780),(1581,1080983771162443888),(1582,1715907196182986784),(1583,127008492937366),(1584,1044949476047986823),(1585,1139510223473770644),(1586,1085495066833854599),(1587,127557309087877),(1588,8560316187478465282246),(1589,122060220457095),(1590,2097333),(1591,138555311235258),(1592,29319919527918515347783700),(1594,4612194981816908390441),(1595,8523395679379461947524),(1596,1612345298024800335),(1597,37783101291041914310328352),(1598,122060220211335),(1599,1585320400517718048),(1600,2941209),(1601,68916594074382001775976583),(1602,2072769),(1603,12544240884268098854917),(1604,14020088513050138124341),(1605,138555311210687),(1606,8117526753722108256404),(1607,484580867991042345405566264820243863289892),(1608,16174817464),(1609,1153045214564835488),(1610,1724945734069534770),(1611,4612194984565821653040),(1612,16980385976),(1613,1035950524204638342),(1614,6198795139782940852264),(1615,15503909011),(1616,828761847977156741),(1617,1540353673946349638),(1618,1013411081496985736),(1619,9445872513900143747292),(1620,968375085693083796),(1621,127008694296791),(1622,29319919527919614859411478),(1623,828760198239912071),(1624,1540298698834763798),(1625,16175112345),(1626,6789122479188067098757),(1627,16980517048),(1628,968375085223190663),(1629,7342560826347343609896),(1630,7785255666367503343748),(1631,1876152),(1632,1720437186975506497),(1633,34156213124709237045723168),(1634,210014103625815),(1635,828750302635262087),(1636,309514329740872988338164072470),(1637,60150036960040899428024454),(1638,68915560935102388437680260),(1639,562165247648998981496703378317034425663532),(1640,756688860038086696),(1641,1071984270166999137),(1642,1062977070912282788),(1643,140753663467704),(1644,129757876101316),(1645,118211795796118),(1646,127008962560135),(1647,139104396026040),(1648,8486358059002610696360),(1649,130857387728993),(1650,262472003526792244406432153644),(1651,33249260510085932839911446),(1652,1044962121573073092),(1653,4501514520123564343376),(1654,120960709206212),(1655,9445872506202488479932),(1656,9445818463007429894320),(1657,197370525368382),(1658,1031425481885761669),(1659,118211795796103),(1660,1603340847884836900),(1661,1153054010859307168),(1662,1126026915805282482),(1663,4612194980714980483113),(1664,1013431976714576032),(1665,120960574963845),(1666,16980443361),(1667,25692699239116721896177684),(1668,1585329197751713809),(1669,1153054010859307228),(1670,14765695109),(1671,1071984270166999247),(1672,8818588628804915822788),(1673,1974456),(1674,1603336997177827369),(1675,70126147164355531113824388),(1676,828755250437603476),(1677,125908377288852),(1678,1044962121572974728),(1679,1384601),(1680,1715907196317302832),(1681,9445746397715132317841),(1682,2924853),(1683,118211594543254),(1684,846776247694598292),(1685,36875853429412795251048468),(1686,11363577188362718978073),(1687,2097383),(1688,1873523836016951304),(1689,117112082899092),(1690,8634089656273022886021),(1691,1878056574447427625),(1692,106113140965524),(1693,11806208975237504303121),(1694,127558449897625),(1695,1724939137335443526),(1696,563012082741264451),(1697,17181843687),(1698,17181761765),(1699,175926222913561),(1700,122060220809351),(1701,1261055728781828104),(1702,1080994217999245484),(1703,122060220833927),(1704,16175136993),(1705,9335137996365948010660),(1706,18777597050402363529304283675741339692),(1707,34156213174253781957345348),(1708,1585320401457225760),(1709,71335183677961894706487477),(1710,188022998622275),(1711,139102651064525),(1712,12987016787982039588881),(1713,139102516822169),(1714,16980517096),(1715,1085495067438252168),(1716,1013431976714674336),(1717,175926223011865),(1718,7859069662060277170216),(1719,125908847075476),(1720,1153045214430625945),(1721,120960574455955),(1722,828750302635278471),(1723,1044962122512498852),(1724,4612172460519766794272),(1725,936857587298803845),(1726,1153045214564843725),(1727,1135039063399170237),(1728,1139534415213011140),(1729,13577312605486631624745),(1730,1876137),(1731,1157541660789178452),(1732,4058720597062372016160),(1733,120960709206169),(1734,139102516822212),(1735,1044961021927227590),(1736,1044962121103302792),(1737,125908847091925),(1738,15034212557),(1739,97867676172351),(1740,122060489285782),(1741,131956831281231),(1742,70126147096801536703266948),(1743,101165808427143),(1744,1013411081497002132),(1745,1876121),(1746,8781695141206178603159),(1747,2097321),(1748,16175128760),(1749,123160269398222),(1750,1139534415078768836),(1751,7859141737249454194841),(1752,959367887847833764),(1753,14295670948),(1754,4612181467719021535264),(1755,2515281262251981731508037960171586),(1756,15385147560759206117436),(1757,981897982155882520),(1758,1053966022494265479),(1759,1080985420899663984),(1760,14020088513049064284205),(1761,1468229559052197894),(1762,130857387614421),(1763,1153060609606721724),(1764,16980443329),(1765,8412679160296561352741),(1766,29319808824936074953621524),(1767,120960573808661),(1768,1720435537305329726),(1769,1008926177124515936),(1770,262470492037476332790507159556),(1771,14899929235),(1772,11363649242107862130708),(1773,959382183109771397),(1774,1153060608667254963),(1775,99517547618454),(1776,3468379745756368805908),(1777,3468379745758583398420),(1778,119687567288493311217205314),(1779,1067476821644779680),(1780,936857587298771077),(1781,990909029970133125),(1782,1540282755446358041),(1783,188022327492633),(1784,130857387704417),(1785,17181761720),(1786,1153060608667295932),(1787,10920927384338698674184),(1788,262474119257666047147430658054),(1789,828750302635253896),(1790,1720443784716410942),(1791,1860055373164896318),(1793,4612194981816908103728),(1795,7748189990480797316851808493584428),(1796,17181745336),(1797,1085497267938148548),(1798,508963389251788848),(1799,1044949476048052369),(1800,1950072384023330824),(1801,2097345),(1803,968375085693083784),(1804,11363649245956354154516),(1805,2150190453584401461496005454520324),(1806,4612122914324849532953),(1807,11806353092076257017881),(1808,1711436585126027349),(1809,96716463884617087231197205),(1811,33249260523574189116170278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60629581710301 0x9ea12acb0b0cd9 0x175c336428584c2 0xbbc6b5433f89ce) (w 0x165e34987708787 0x16660b983650a75 0x2aea3f9c31b1825 0x174c2fb4845976e)) (q (w 0x10dc290485d87e2 0x211626f884490e7 0x224631b848b0c95 0x143c28984a51525) (w 0x36c07086969167 0x232602f86e6917f 0x2ba2468c4111349 0x2a4c28948dd8c6a))) (q (q (w 0x25460a18950927f 0x1b6636c87430965 0xc6c36e474387ae 0x29f44884a17863e) (w 0x2c8e2208b56962b 0x154a352c0d10d49 0x17345748b458c16 0x1a4c37782f6988b)) (q (w 0x84410b855285ef 0x305612f8c148ddf 0xe9a627c0cb0221 0x51469d4c73881e) (w 0x381605a86e69c03 0x385602e80e10205 0xe1401e80450371 0x389634a8a168373)))) (q (q (q (w 0x22fc34b838108ed 0xd8c5fb845c9c53 0x38ae247878c97ef 0x13cc23983f912d9) (w 0x38be1db84b29c5b 0x66a718c5ad0c99 0x38ce0db81bb0416 0x206271ac0610375)) (q (w 0x1140db4e37917e 0x38ee319866c9c73 0x18e43264e3d8cc6 0x7d60fa81ba8c73) (w 0x21c271fc02112e5 0x163c2ca8e419912 0xbb40bb82829c87 0x391e19889e49c8b))) (q (q (w 0xe92718c2f11c61 0x1dea724c575086a 0xc1c14a4e4b80d2 0x1e3214ac2bd018a) (w 0x123c66283850a9a 0x272a15ec921076e 0x18e21c2c0c5055a 0x6544d243b785d2)) (q (w 0x52414a448f86fe 0x31145a98964852b 0x39360d2856496a7 0xc9c194816303d5) (w 0x393e0f082a3054a 0x8e00e80230375 0x17c2728c2ad0fed 0x2ada729c3ef07f2))))) (q (q (q (q (w 0xbb41414e558452 0x7e42d84e5782d6 0x16c60b887a10506 0x19c272cc5d50ce5) (w 0x144a168c63d05a2 0x8ac55b4e5b87de 0xf6c2d94e5d846a 0x8ce1198e549cbf)) (q (w 0x96a72ac4cd1171 0x6da12dc2ed05ce 0x2adc119820b0d4e 0xa12119c0330dce) (w 0xc7455b428585d6 0xec471743198632 0x1cb411981b28763 0xf5c4b942338066))) (q (q (w 0x192a717c45f08c2 0xf471c4e618c1e 0x17e271cc0e308ee 0x11ac36c4e6387b2) (w 0xbe017839a88d7 0xe6e42e848b08d5 0x11ae5498e630775 0xa82731c2750f19)) (q (w 0x8ca732c16502c6 0x122c2594e6784c2 0x3a43bd448b97de 0x39ae30c85429cd3) (w 0x150a736c3850fd5 0x17040c54e6f8ad6 0x39be2968e6e8b83 0x295a0f5c1e103d5)))) (q (q (q (w 0x7841814a5783c2 0xbfe0f082fe8607 0xbea525c1e11495 0x78417e42fb83c2) (w 0x2a160f08a8485fb 0x3a58fc1e1163d 0x784531400f83c2 0x26c60f089b094c7)) (q (w 0x6200ac1e10029 0x7845d8401983c2 0x11ee0f0847a9763 0x305a124c1e10491) (w 0x7844c04c1783c2 0x93e0f0824e9303 0x30c26dec1e11b79 0x78469a4c3183c2))) (q (q (w 0x34d6007879883c3 0x1dea738c23d0bf1 0x36f40078e738032 0x1e4a73ac42b0842) (w 0x39de0078019002a 0x34d600c80151a69 0x1c9273cc7850be5 0x197273dc00f0032)) (q (w 0xbbc3294e7d87c2 0x39fe01e84768ca7 0x35da740c60f04f5 0x5473945718ae2) (w 0xbb436e4d77801e 0x2cc42a4e7385ce 0x3a043274e838fd6 0x3a16295853a9d03)))))) (q (q (q (q (q (w 0x3a1e3fa80b310bd 0x215c744c0b30fd9 0x14f62d0853c9d17 0x24360b1890d0549) (w 0x31ca746c8730f7d 0x31ce083851300b6 0x51c289841b0f85 0xe144184e8f8266)) (q (w 0x2f406787949d23 0x3a560138e2e9d27 0x7aa73dc0151cf5 0xd946ea4327864e) (w 0x22fc1f783ba9d2f 0x2c428984df1ab2 0x3a661a984e301ee 0xc9a74dc9cb10ed))) (q (q (w 0x2c434b43278652 0x175433743298156 0x2ba431d86d89d3b 0x2c2435e4e9f86fe) (w 0x2f2c19a4ea1909e 0x3a8e2ea85f29797 0x3a9605680b5007d 0x25ca735c5b51cd5)) (q (w 0x9fc1eb80270a66 0x2c242b1453388c2 0x3aa655e85f69d4f 0x3a407280030ef5) (w 0x3ab607086949d57 0x1d4c4778e9908e5 0x2d7274cc44114e6 0x393e1348acd1c9e)))) (q (q (q (w 0x3fa5adc0df16b5 0x251c54b40ff9676 0x19dc596494791de 0x24b64968b24965b) (w 0x2cee272813d1959 0x1b62757c43b0a4d 0x4dc6564eb186c6 0x29f62e68a7c9d67)) (q (w 0x1e7275ac67f0c61 0x1b9c6f24eb79bfe 0x140e281851e9bcb 0x19741de83c107c2) (w 0x1bfc3c54eb990ca 0x3846708873e9d77 0x304a75ec1ef0be5 0xdfc3484c95992a))) (q (q (w 0x2b6275fc4e10822 0xf6c4e24ad98956 0x169c61b49c586c6 0x12ec2658018986f) (w 0x3ace2728eb29d83 0x52c5118dfb0f31 0x2b4e56981049d87 0x1f145e5c31f1795)) (q (w 0x1a841418e4502f2 0x27a437b87af0e66 0x8bc7514ec588c2 0xebc1ff83969d8f) (w 0x398c3944ec98756 0x339a731c461138e 0x2d6a673c4f306fe 0x8944f54b5b8882))))) (q (q (q (q (w 0x3b36583835a9d97 0x1d52767c2ed1615 0x2692768c10f016e 0x129c4d24ed38ba6) (w 0x160c3174ed5895e 0x165e2cb85ae9daf 0x18d458785e91531 0x1d3428684ab0882)) (q (w 0x117c39489571242 0x16be27184ab0882 0x1432403c241100d 0xcda4acc45f12b2) (w 0x132c6dd4ed994c2 0x328e1be8ca29db7 0xcca76ec1350201 0x138c4a04333862e))) (q (q (w 0x3b862728de29dbf 0x71a4a9c2c912a5 0x251a771c16102c6 0x4cc0a687d701be) (w 0x3b9609b8912928f 0x37561c0837f1ba9 0xa9a773c95f12c9 0x68435e8ea10446)) (q (w 0xfd410c8bf49dd3 0x1b043da81310ce6 0x23bc1e9873f14e6 0x138c22087fd1676) (w 0x4c6190813d1726 0x11821fac41b0bed 0x9fc7178eeb804e 0x5ea776c9bd12ae)))) (q (q (q (w 0x5ee13e827f05da 0x255c2308eb108bd 0x3a5e1b18e969d63 0xcc436f8dcd127d) (w 0x3b12777c44105da 0x398e309860f1cc6 0x3b1a762c2631d2e 0x1b9c1dd8ab70b46)) (q (w 0xb9c350882d0d2e 0x1184683873305da 0x39fc0814d079d2e 0x39fe07086b10e6e) (w 0x1d0e230874308bd 0x118422f83651c6d 0x8bc2fc4e978882 0x3ac43c08d069de3))) (q (q (w 0x285c38b4d079d8a 0x1a5422f8e450a66 0x11ca299c46106ca 0x14cc3718903057a) (w 0x117c1b288bf0e26 0x36c059844108c2 0x19c215ec63b01c2 0x2484722882d1c4a)) (q (w 0xaf439987290d42 0x18ec07080db0166 0x27b409f841c857b 0x285c11785d5139e) (w 0x38dc28745338dba 0x255c350874d105a 0x50c0598e970e66 0x3ac672d8ae48e2f))))))) (q (q (q (q (q (q (w 0xb9c29a8ef10db9 0x9f456784610d2a 0x255c3c28e45105a 0x1d5c3a687510d42) (w 0x110438b84110a26 0x38406d81430166 0x38406d8e3e8a6b 0x417681308e2f)) (q (w 0x1bd435f812e8263 0xc844b24117822e 0x1afe27a8de2825f 0x174c208894b0cd9) (w 0x373429a860f1d8a 0x138c48980e10882 0xa0a29ac0b30286 0x26f44ab89e91d2a))) (q (q (w 0x259619d86f71297 0x9047548145152d 0xc45d4a978836 0x3a5606f8edc9bc7) (w 0x2af62f88abd0a25 0x26c261acc3519a5 0x11ca4d8c3490436 0x25c422f4edd94e6)) (q (w 0x3bc66f987ee92e3 0x2d4a4d8c9b1163d 0x2774490847501ae 0x18f42474ef39206) (w 0x32145a387e0891f 0x19e415d87e09deb 0x1eb47684ef79dea 0x1d2c7478d9f1446)))) (q (q (q (w 0x1104588886f1de6 0x19e43f0867510ea 0x3bdc77a893709c6 0x2a960a08aa49d1f) (w 0x2cc768c0df1dc9 0x1ed471d86609dcb 0x23bc4a08a730942 0x3a3c2718ee49c77)) (q (w 0x26f447985b09dcb 0x3bde0a088229deb 0x271a768c4e31da1 0x38444774ef98c26) (w 0x6ec3638e5c9c23 0x1d7c3d04e339c66 0x3bee399872f0d42 0x1a84479859f0f41))) (q (q (w 0x128439f87370cca 0x3bf6220894108ea 0x1e8277fcefb08bd 0x23cc3da84611606) (w 0x17c02e86a112ae 0x384439f873714e6 0x3c06059844108ea 0xb9439f86a10505)) (q (w 0x3bf60b88efd11de 0x1cb2781c0b309ea 0x1e342d28b4f04c2 0x14ac3948efb13ba) (w 0xa0c4ed87a09e0b 0x20cc06f8f0293b7 0x3b9449b8b7f1d1e 0x2acc3e14f03990a))))) (q (q (q (q (w 0x244c25080610266 0x18a2783c9411c22 0x3c0c4368f098b02 0x3b966428ee5126e) (w 0x3c0e22084a11d65 0x199432082030231 0x28fc18889af1582 0x46605385311e06)) (q (w 0x46443685811305 0x3b944258b7f1d1e 0xabc1474119990a 0x29c43589f10c3a) (w 0x3214772884b0622 0x37c443741198232 0x26bc2e585cd0c32 0x250418884a11c76))) (q (q (w 0x26be524887509c6 0x26bc43584f51e0d 0x2dfc4198e8f0232 0x37c6428ee51096) (w 0x10445f841199d1e 0x144c5da84df00ba 0x2c42208105195a 0x240c3a5873f0d72)) (q (w 0x3a6a4d7c4e311de 0x3b4432380a7055e 0x3214772884b1d1e 0x198208cc119126e) (w 0x7fc0c549378c7e 0x28fe524884a93e3 0x208605a88211059 0x2692524ce531bf1)))) (q (q (q (w 0x3be44104ac18baa 0xa52410c0b506ca 0x17042a342958942 0x6242a345c18a86) (w 0x1f44ec418986ea 0x15c2163c7db058e 0x14320c2c375030a 0x20c19345718e9a)) (q (w 0x248462240838682 0x2e5c3d0434193ba 0x26f44ab88f308be 0x2e5e753856493b3) (w 0xa0a5f8c031031d 0x16f40f54ac5958a 0x190460f86650b7b 0x3a5a622c6610c32))) (q (q (w 0x28b45f987771cb6 0x240c49089d30ea6 0xa0c48986e30dd6 0x138c22081710166) (w 0x38ee35f81189be3 0x4626f8c1431be1 0x86408b4e538002 0x1b7435d87f91482)) (q (w 0x38c34a8007183a 0x4c417682e71726 0x138c1908001027a 0x2003c0ad016a) (w 0x19d4697411785ca 0x8662ee8d0e8263 0x1aee059814318e1 0x1d7c71487750b61)))))) (q (q (q (q (q (w 0x1ccc39782630d42 0xd8c1b2845f12e2 0x11040b8852b138e 0x161c6b245b18166) (w 0x167c3af8cf89727 0x5c414189e70dd2 0xaa418b898c93cf 0x122c77e80d701f6)) (q (w 0x30740dd81b30322 0x38a45f086950e8e 0x39fc13182610b62 0x34ac48186d10ebe) (w 0x1ba44de835106ca 0x271c30e86330dc6 0x5c429589e70506 0x46417286470882))) (q (q (w 0x27344f2448b8166 0x12a439b8a46931b 0x27644e38dcd01c2 0x2cc0a189130d76) (w 0x14ac0b881190882 0x343e5e98cf8948f 0x25c437484a30ebe 0xb9c119826304fe)) (q (w 0x271c1b1836505da 0x394c72dc52b02e2 0x1cdc3b3804111c2 0x11044ec8efd0d9a) (w 0x464523852b0c8e 0x307450c4a4789c6 0xb9c13186950e5a 0x1a841418e57159e)))) (q (q (q (w 0x19942cf8cf90ec6 0xd9432385b10942 0x1cdc71c852b138e 0x4644ec86cd02e2) (w 0x307471345b18882 0x36c585872d0d2a 0x373417682e701c2 0x138c0a18df11226)) (q (w 0x5c44e3836306ca 0x2f4a729c52b0882 0x23cc3d0845f0946 0x396c36689bd12ae) (w 0x191c51688e10086 0x11040b889c706c6 0x396e08c82ed0a56 0x1dc4020826315b9))) (q (q (w 0x1a8477a876b04fe 0x5c439f87370e76 0x51403140418a56 0x10472d80008e77) (w 0x271c1b183650c8e 0x394c295844102e2 0x339c5e940418232 0x395c3d082e71616)) (q (w 0x128c35088f30506 0x23bc4a0873f0e6e 0x11044e383630082 0x14ac0b881190c8e) (w 0x7ec2a2404189c6 0x130433147a18f06 0xc6c5854bd38c7e 0x3352729c6710cda))))) (q (q (q (q (w 0x110477f4cd58ad6 0x138c7238c709cb7 0x110422f87291242 0x6ec01d86a69c8f) (w 0x1cfc0a286d5158e 0x5c401984730256 0x11d2747c23d09c6 0x1140218a7b0e6a)) (q (w 0xcc11e8e8f068a 0x391c4b8473589c6 0x117c39986a10506 0x33142474e478882) (w 0x173420b8ae90682 0x391c0b888cb118a 0x138c1a98bf30a1a 0x1d343948921153a))) (q (q (w 0x1ccc3508e5712ae 0x123e08c844108be 0x173430782631e09 0x22ec0b8882112e2) (w 0x230445c8881117a 0x123e220845f091e 0x155e53d855d0aad 0x1fd22aecb470fdd)) (q (w 0x8f47064a9d968e 0x2cc2ae8a9d1d1f 0x3a5c5a38e829d2f 0x34bc2478e978232) (w 0x38ba247cb930942 0x1ebc35c895717d2 0x18cc61a4e9b8f6e 0x291c4694c358c32)))) (q (q (q (w 0x2922523c8d71126 0x38e45168b8915d2 0x1cdc3c087af0eee 0x8f44ec8efb0d9a) (w 0x138c25484a3148e 0x291e0b881190882 0x2764524c7810be5 0x230445d823d0b9a)) (q (w 0x167c3198e5b148e 0x46422086650cc2 0x17dc6cd8a52948f 0x142c18d831f1ce2) (w 0x2a7411e8a07066a 0x138c2518df117e6 0x1ba43c286e31242 0x117c3bb89bd0dee))) (q (q (w 0x5c414186eb13a6 0xe6c74f450b8882 0x22f445d823d1756 0x11841b1850b1182) (w 0x1e144e9877708be 0x1ba437589dd1242 0x291c17282830dc6 0x464323844102e2)) (q (w 0x167c31983088a17 0x2312184c6650cc2 0x142c46588b91d1e 0x123c08c8b931a5e) (w 0x174c53485f6891f 0x138c11e87350822 0x123c6978e968a17 0x1c6c20e448f9726)))))))) (q (q (q (q (q (q (q (w 0xf4c03085d30d92 0x6ec2f9819b08be 0x3bec7518e71158e 0x167c36687811cfe) (w 0x8f4220866513b2 0x3bf239ac1710232 0x6ec22f80fb0736 0x1bac368878513a6)) (q (w 0xb9450382830dd2 0x8f432384410e6a 0x16c239ac1710232 0x224c4698a9d0916) (w 0x222439a448b91ae 0x167c52445b1919e 0x375239ac66513b2 0x98c5d58cc517c2))) (q (q (w 0x34ac4ee89210ebe 0xa0c31986e30dd2 0xd8c39a82e513ce 0x17344e3835106ca) (w 0x8f40b884410a56 0x18fc73b47358232 0x52c75c8b2100e2 0x1cd42d889d98fde)) (q (w 0x1334282846f0916 0x1afc00187ec8917 0x4645c98d2f0916 0x13344ec448b891e) (w 0x1cd658d8cf88b63 0x285c31982611929 0x167c2d2865d0e5a 0x65c34a87350b1e)))) (q (q (q (w 0x8f429585cd1c4e 0x27660198171153a 0x16c44ec80031d15 0x110423784cd1a5e) (w 0x2b405a81191726 0x122e247848b0166 0x14d4247cb470fb9 0x46441f88351086)) (q (w 0xc3ee45b1908e 0x16c441e81190d7e 0x16c4059848e8b63 0x2f82245cb930916) (w 0x234a247cbf31462 0x232c46b88930082 0x1bd2020c7f50af2 0x290419082ed199e))) (q (q (w 0x12a425184e30002 0x5c4723848f0b63 0x8f401984e30882 0x276608c8e3b0082) (w 0x279e2bc8e0d1189 0x10411e89d90fda 0x2c0a020c1191c76 0x1ca473186a11242)) (q (w 0x396c4b888210e66 0x20860b8844108be 0x2766030813f1819 0x1c9c3a383b10a65) (w 0x36c07088bf0d2a 0x301c50f84608a67 0x1a847224a1f86ca 0x11cc130873f0a66))))) (q (q (q (q (w 0x341c1a283b5057a 0x22fc41087470762 0x191c78080e101b6 0x8f450f88bd1102) (w 0xaf622081191182 0x25c44ab8e7f1d89 0x13b4279844108be 0x1e044798bee8a67)) (q (w 0x13b4299839b0db2 0xe6e08c864709e6 0x10742d28a1713d9 0x1d1c4e287350762) (w 0x173441086950e4e 0x38406d88bf0a56 0x287c1cd8f01057a 0x2204323844113b2))) (q (q (w 0x5c408c823d117a 0x1a5473942bd9182 0x9fc1318e668737 0x33921d8c6cb0dc6) (w 0xec44908ef30fe6 0xd8c0cb81950b4a 0x271c713873506ca 0xaec45d852b0b9a)) (q (w 0x5c415e87eb0af2 0x22e444088bd047a 0x46422080411182 0x1062458b930cee) (w 0x46446b80071181 0xaf605980330cee 0xec636687371c71 0x123c11e84410b61)))) (q (q (q (w 0x2cc01984e302e2 0x14cc706850a8a67 0x2cc05680b50882 0x39cc59b450b847a) (w 0x6542d282330d2a 0x1cd437a86cb032e 0x22ec2e68ef31c4e 0xcc22085790576)) (q (w 0x22f408c823d02e2 0x142c74184f50cee 0x2cc33b8119057a 0x279a119c0ad016a) (w 0x232c45c8e8b047a 0x4645c980410466 0x14d2020c48b0cee 0x20fc42388351086))) (q (q (w 0x221a119c119107a 0xaec42085cd152e 0x211c11987dd0af2 0x46441e846f0d66) (w 0x2e4c24586770082 0xd444f486f68083 0x38406d89650676 0x1972119c4411452)) (q (w 0x1dda15ec5bf09aa 0x122e2208353145e 0x172c2e68ce30fdd 0x14ce6d187dc8a17) (w 0x8f419c8be91c49 0x384229ac6b90dfe 0x2e3a2d8c0e100ba 0xe0439e45bf8dee)))))) (q (q (q (q (q (w 0x3c2402046d9832e 0xcc46b80068e4f 0x142c3fc40078166 0x8f4059850b9b46) (w 0x14cc08c80070232 0x1afc3fa40078166 0x303239ec1191b46 0x1184717871702de)) (q (w 0x3a6c5f985350e66 0x8cc25480db05da 0x50c35d85b11226 0x8f424584e30882) (w 0x1d4472f85f48a6b 0x373463887711526 0xcc434986df1dde 0x138c3238441063e))) (q (q (w 0x46417382ed0916 0x14d411e850a8b63 0x142e08c85310e7a 0x14d667185cb0ff1) (w 0x1ca4083871708c1 0x17d648984410d5e 0x333c4f282ed1505 0x3b4c2d847179242)) (q (w 0xc6c24582ed065e 0x24fa2d8c119063e 0x8e43a6873d8dbe 0xc7c2d882331296) (w 0x36c2fa87170636 0x373448984a901c2 0x46422081430d76 0x211c299848b09c6)))) (q (q (q (w 0x8ce298850b1086 0x8cc6d18e3b0fd5 0x1e00382338cee 0x8cc0038da31d05) (w 0x2e4c02087270cee 0x10602e8104800f 0xcec34a81f5142d 0x1b4c07080f90672)) (q (w 0x2ac05889af0dfa 0x8f432381431d32 0x1fe20fac4e30232 0x8f4697823390fe) (w 0x39e2245c11910be 0xcec50b86fb0b4a 0x1afc3ef450b939e 0x16c642a80030232))) (q (q (w 0xc2417281350a15 0x2c426688570d2a 0x216c3ef8f090156 0xc418823d109a) (w 0x216408c84410db2 0x16c427a88311a5e 0x122c42a8d2f10fe 0x1c4188b9310be)) (q (w 0x122e50d8b108613 0x8f471d82338466 0x19dc42a885f0232 0x142c0fa82328a17) (w 0x46411e884d10b6 0xc2433b885510be 0x1e5c980071062 0x7d632e83e110c9))))) (q (q (q (q (w 0x1d0a119c23d0ff1 0x33144d24309998a 0x2fcc4cd8b888a17 0x17d647a8e708b63) (w 0xc6235dc22f1ce5 0x355215bc31d056e 0xec15b431d8b9e 0xce456381bb05da)) (q (w 0x9e412d42b78676 0x9e658b828284b7 0x115a35fc98d1505 0x9f2051c0a3093a) (w 0x1bdc49089bd13ca 0xb8a24ec3350dea 0x28e1378a650146 0x862171c67f19f5))) (q (q (w 0xd5422142198aea 0x7ce0f98bd88887 0x25ca277c44709dd 0xcc35346d986a2) (w 0xd161a983448d4f 0x243238bc3531c7d 0x13ac684472782ca 0x1d1e09e87fc8e87)) (q (w 0x37e23b8c35114b1 0x163c61b477786a6 0x20862c78a528ffb 0xc72443c3531ba9) (w 0x111c6e6431d8b22 0xbd65f982f491eb 0x323a235c35108d5 0x8c12d490d97c2)))) (q (q (q (w 0x96e2218b4c8047 0x3aca221c03d0e2d 0x2e24235471781be 0x24fe33b8d2e88d7) (w 0x1c4b2c2af1621 0x25ce770811892e3 0xe9a4c6c3850fdd 0x3a4c1b08067160e)) (q (w 0x272c23087b9081e 0x1ca43bf8a971b06 0x32dc3fa8ef30b9a 0x138c13482af0882) (w 0x25cc4c683850232 0x38ec64c8e6c8233 0x1c15789710232 0x4cc26c82e28233))) (q (q (w 0x38ec74887dc92e3 0x46600382730232 0x16f24b9c4291cf5 0xc0c33086650c82) (w 0x4665bf81188607 0xd322dec4f5025d 0xaa2402c65f100a 0x17341a2461d8c3a)) (q (w 0x285c19c498d8ba6 0x27160fc85f2935f 0x271e2158421001d 0x1b2a4f3c16f04fd) (w 0x27de0b886cd13ee 0x272a35fc6bf066d 0x2b4a50fc0a7055e 0x1a517c061027e))))))) (q (q (q (q (q (q (w 0xeaa003c119143e 0x273a08cc3750b02 0x170c4774a1f8baa 0x28c65a289108b87) (w 0x1b7a003cb7f000d 0x19ca523c239045e 0x18842e582a9062e 0xdf406b85650ace)) (q (w 0x240c4908a2d08ea 0x3a4c4e5462189c6 0x294e27983449397 0x37b252cc2231d41) (w 0x37c48a4a6589c6 0xc8435f4ad39d2a 0x19b45ff89449607 0x1edc6ac8bf311e2))) (q (q (w 0x25161aa860d0eae 0x276a189c1710625 0x276e0b889bd11e6 0x387a48ac9150201) (w 0x302c13f49f993f2 0xbd2583c26301b6 0x395c13f860f17fe 0x1ae44de89210eae)) (q (w 0xbd60b886b10d5e 0xbb460e8a1713f1 0x25fa58dc17105ce 0xa0c18d89bd183a) (w 0x17c34a8b1b0d7e 0x235c17a81071c2a 0x5c458384e31126 0x12d44ae42f58286)))) (q (q (q (w 0xd4c1aa83b30772 0x17402f871d0d2a 0x281c2478c0d1636 0x5c458382f5047a) (w 0x138c0a180070c8e 0x39cc4e88e5685eb 0x27e434a831f142e 0x1742718143160e)) (q (w 0x287c36e43b380be 0x36c48a43b9942e 0xb9c24e448f8892 0x5ac34a8a170772) (w 0x8f402e805f0766 0xece0a184e3091e 0x8f435b86fd1481 0xbb41dc449d9196))) (q (q (w 0xecc08344b585ce 0x221446388cb093a 0xbd60a1854b05ea 0x1acc00f832113f1) (w 0xf447b8100803f 0x7c34a403d81c2 0x210c41a8143096a 0x20b200fc8470d66)) (q (w 0x2b4c30a88f10f56 0x8bc1978e730d2a 0x211c4218835003e 0x11bc359803d091e) (w 0x5e43e2401f8286 0x142a0bcce450506 0xcec20885ed0472 0x1d4c37b8d590a26))))) (q (q (q (q (w 0x1b8c37589bd1242 0x1afc18d831f02f2 0x20d40a1803d003e 0x211c23786b31086) (w 0xf62468472803f 0x5e638886e11b86 0x11d224ec6bb0969 0x1b840bc848d01c2)) (q (w 0x127450b86be82f3 0x3564289841102f2 0x240c3ab8e450a1e 0x1ac435786b9137a) (w 0x1acc423801f020e 0xbd441a8843107e 0x7e0a1854b08de 0x29ea17ac9bd17f1))) (q (q (w 0x26aa25ac3390422 0x387c4e786f5131a 0xc84285c4e30286 0x217c11e805d00be) (w 0xee420881788d7f 0xb444cb850f1ab2 0x24843c28757186a 0x1ad435c816d1206)) (q (w 0x1afc0838c0d0d5e 0x213442d854b05ca 0x138c0a1848f047a 0xd1401e42d190be) (w 0x144c45f84111526 0x240c5288753180e 0x1bd437c86fd01c2 0xb4419d8a2915da)))) (q (q (q (w 0x213411e84e3091e 0x217c418885b10ae 0x4c40a1854b003e 0xf649f88c0803f) (w 0xeec37b85a305e9 0x285c27684f30672 0x220434a8697093a 0x281c176823d117a)) (q (w 0x303402e805f127e 0xb4611e8171160e 0x29221dcc93f1171 0x4d416846bf85ea) (w 0x1eae49f889c85a3 0xf601e82d10771 0x20f2168cd051171 0x341442a43b99a0a))) (q (q (w 0x4c400f83b9007a 0xec0cd401f8aee 0x9fc2f489988077 0x26f417a89210cd6) (w 0x5c436686cb0daa 0x2b1c01d81ba807b 0xc7c0ec86c5007a 0x281c17382ed13f6)) (q (w 0x36ea01ec23d02e2 0xebc5e9838906d6 0x1afc207859f075a 0x1b1401d43b993da) (w 0x2b1c1dc821303b2 0xb9c176833113ee 0x8f43f8854b05ca 0x2ee4486403b80b6)))))) (q (q (q (q (q (w 0x6443108611088e 0x2484368875f158e 0x1b8c374831b063e 0x8f40b8828304f2) (w 0x27dc0dd421389c6 0xf410983310076 0x1fc4019854b09c6 0x8f40b880070fce)) (q (w 0xec68287ea8077 0xf631f88648077 0x1fb43fa85770075 0x4c400f87df0fba) (w 0x196c0188c8c803f 0x18a42a185c10406 0x1cf201dc371144e 0x24843ab8e57198a))) (q (q (w 0x1ac435786b9137a 0x273c083831b063e 0x229c11e84e30766 0x4c401d88791146) (w 0x50c2b6852d000e 0x1eaa109cce30b96 0xcc62b6852d0076 0x84e00f80070426)) (q (w 0xece25e84cf1cf5 0x20e41dcc56d0075 0x7c29680070426 0x84c1dc88508427) (w 0x84e00f852d000e 0x14b410983b90fcd 0x219a00fc007003e 0x3aa428942139b92)))) (q (q (q (w 0xe241b58bac8773 0x2a4c1d683af0912 0x17c34b83b9081e 0x218c606805b00ba) (w 0x266413f448990e2 0x1d5c3a586a11242 0x19b431e86dc8b83 0xbd439b87af02f2)) (q (w 0x143c6ac84110bde 0x8ac11a85c10a26 0x21c4431854b0912 0x5e60b88b0709c6) (w 0x1b544fb85e90cd5 0x1b240cd8a7b1432 0x303402e805f0d2a 0x26520cdc5d502e2))) (q (q (w 0x66c2f585ed05ea 0x5e42e58cd30a52 0x218c2bb854b160e 0x29ba0bcc17109c6) (w 0x159436d8d030722 0x2eb40d1863f089a 0x19d4201842f1256 0x66e2bb86290cf2)) (q (w 0x8ae05f844f1369 0x19d443a813702f1 0x1c10986290cf2 0x19e4436884b0aee) (w 0x5e600f85770c52 0x191c0bc89391a5d 0x239c0804179803e 0x4dc27280df0a26))))) (q (q (q (q (w 0xad433c8df2846b 0x84a2e0c8330913 0x5e4296856d0076 0x5e600f80070b82) (w 0x1f8415a86791de1 0x7e00f854b02f2 0x1c840bcc03108d9 0xc8c28945c186f2)) (q (w 0xd161fc83448647 0x17ae50b8c1d0671 0x285c19b86bb0671 0x17be52984768bdb) (w 0x20604080d10249 0x196e54884f51961 0x7a248c4911525 0x8e450b401f846e))) (q (q (w 0x159c48783c88cd7 0x23c433683170b96 0x240c27186210c1a 0x296435e43c99242) (w 0xcdc335833a8c43 0x19ac0e88e728cd7 0x17b634a81d18bda 0x196e49089030cb5)) (q (w 0x1e6235dc26104f9 0x3a9c57946bd817e 0xa0c0f7833a8d8b 0x29c43d46c985da) (w 0x5400c83588e43 0xdde1bc8377079e 0x2bc07e805d0bd9 0x3ab4082473d8152)))) (q (q (q (w 0x1bd4357873d03a2 0x17b23e2c0a9015e 0x2a405780e101ee 0xd4c1aa84728bdb) (w 0x20b60a889b086ab 0x11e414f805d0689 0x3840204345820a 0xc2c33e882c8083)) (q (w 0x19dc6a2887a8cfb 0x239e71181ba905b 0x1ad435b86d10dfa 0x5c445c48f1820a) (w 0xb4247bc56d0376 0xb4647b83311bee 0x3e42f686f914a2 0x22f4440801f000e))) (q (q (w 0xb42198c83d047a 0x196c37a86cb0e7a 0x21ac41e823d0662 0x20b444088bd1182) (w 0x8dc00f80a7000e 0x8f447842d18262 0x1ae437e89450e7a 0x2bc0a183450d6e)) (q (w 0xd4c4908bf30152 0x138c23a844708f2 0x10fc4da43319206 0x240c27180a708ea) (w 0xf3c1ad434581be 0xdcc1b5844f089a 0xebc23383890722 0x103c32dc577075a))))))))) (q (q (q (q (q (q (q (q (w 0x143c289805b0942 0x1abc0538143020a 0x2cf432d473d8e96 0xdcc669835d0336) (w 0x119c236822b0c3e 0x134c55287c30aee 0x29c39e88031066 0x66e1a286af09c6)) (q (w 0x159459e816306b9 0xb41ce861f089e 0x15dc32d846708da 0x7c06f819a868b) (w 0x66e24482d1046e 0x6c2168c0070f55 0x1be450b8a5102d6 0x3e42f686950a16))) (q (q (w 0xf240c8833101c2 0xb440a187c50aee 0x2a4057854b047a 0x229c41c88a310f2) (w 0x133433e41b1800e 0x84e2bb82128663 0x240c4908a4314c9 0xb94547439d89c6)) (q (w 0x12841818c450bbe 0x1d2c289850f081e 0x138c0a1839d0dea 0x6c433a857305a2) (w 0x1c0cd880f0426 0x20b20cdc237003e 0x100c69a41b18262 0x187c226836b19a6)))) (q (q (q (w 0x26d42368577068a 0x214426981b110aa 0xd720d8c0a7000e 0x187c22783991c9a) (w 0x11b4233834506e6 0x6c400f42138aee 0xc6c60e419b8336 0xe6a0d8c33b066e)) (q (w 0x1b5447342d18422 0x111c23a439b8dfe 0x84a244c4ed073b 0x1c3f387db09a6) (w 0x7e0cd801f014e 0x84e11e82410f7d 0x142e3de8dcf0505 0xa0a2edc6df0bb5))) (q (q (w 0x29ea2efc1bb1442 0x79a2f6c1e7182a 0x1134232465b962e 0x9f239ec4bd0cfb) (w 0x1abc4de8903122e 0x11ca3d5c1010d62 0xc2c6e347c58c22 0x239e5628106905b)) (q (w 0x1192478c36114ed 0x349414148f78c36 0x2456210851e921f 0x268428086191ab5) (w 0x15f42da8ca719be 0x263630d8dac928b 0x1cf248ec4c51239 0x2632380c63f0e02))))) (q (q (q (q (w 0x131467786610a7e 0x26561e7835c8a7f 0x1a9430d82bd002a 0x13141bb8dad0456) (w 0x14fe29f8d04857b 0x149c43283a31319 0x34c21d1c4c51642 0x5c411f886580c2)) (q (w 0x89c19c498d93b6 0x18347794997863e 0x23dc330499995d2 0x268662a87fe91ef) (w 0x23ea4d5c05f117d 0xdfc49d49b580be 0x240c19145cf8b9e 0x2f6c6ec43239242))) (q (q (w 0x1ec451c8a2c93a3 0x138c2898bff07de 0x11d4021877693ef 0x109473d447388e6) (w 0xab45ae4777885e 0x27e62e68cc4855b 0x36424fdc3250ce5 0x2a434b4a19884a)) (q (w 0xdc41d44a1f815e 0x24844cc45858b0a 0x28860538e949333 0x28a61d7804f0749) (w 0x3a521c0a9091d 0x1a52524c423085a 0xe0423c4a51815e 0x11245a04a5381c2)))) (q (q (q (w 0x21ce0a7887294b3 0x276a532c23f1c69 0xa4a390c4c50e42 0x33e2537c6631602) (w 0xe0447c45f58bea 0x243247cc0e100ba 0xf94537490d8c7a 0x11b430d862311c6)) (q (w 0x134c06983111746 0x1ef63de897e91c7 0x11fa2e2ca550b89 0x32224bfc2af197e) (w 0x5c45f0875f0f4a 0x313a537c5950b1e 0xa8c138871f00e6 0x3c00c871e951f))) (q (q (w 0x362c4514ac5802a 0x216a569c4a10956 0x32e438f4b019c82 0x56c3c38113016e) (w 0x163c64488710296 0x210a58bc0ed0b2a 0x235c5c4823d0b16 0xc5c26c86729637)) (q (w 0x121a59bc2a713c6 0x244426c88cf0ab6 0xc842c885950ce6 0x2c6c3bf8921166e) (w 0x32dc093887111ae 0xaec076859102ba 0x22f40b88bc49637 0x231c45188d70ece)))))) (q (q (q (q (q (w 0x2a3c2c385550a3a 0x233c3c388431b46 0xdf42ad871f0b16 0x49c24184850af6) (w 0x216c31182710c5a 0x164c2c88ad50546 0x18b60c882bb01da 0x164c5268b11119d)) (q (w 0xc5c0c882bb0b22 0x2a3e58d88db0c5a 0x156c4678cf30aa9 0x1364243837d024e) (w 0x164c2c88595151e 0x18b418b819101da 0x22f22aacb1b11b6 0x24143258b1715a6))) (q (q (w 0x9a442d8b370f5e 0x2c6c46d8555054a 0x16442ca858f0576 0x564451455581da) (w 0x147a0acc0a70166 0x156e213867b099a 0x216c11e81590d7d 0x31b442188c710e2)) (q (w 0x19dc5bf8f09190a 0x235c3f885910b1e 0x156e45885550ab6 0xe1c6eb8c670e3d) (w 0x17745b7462d9652 0x2b4e2a888ce951f 0x216c3418a6f10e1 0xb942508af90a3e)))) (q (q (q (w 0x210c2cd864d0c96 0x162c46788c711ae 0x15dc2c0871f0b0e 0x163c59484210c5a) (w 0x18b66eb85910b2a 0x29be3d486ff1ad5 0x236a58bcc8905de 0x156e458855b0c5a)) (q (w 0x164c2c8838d15a5 0x18b63ce89dd06fa 0xb9457c82ef10b5 0xc8409a8a8895a7) (w 0x236c2ca858f15a6 0x2d063418e129637 0x2c0258dcb1b10e2 0x278c15782b50c5a))) (q (q (w 0x1c7c0788c6b090e 0x375c2ca858f1636 0x22c42aa87f111b6 0x12e42648ac48c5b) (w 0x114473e8ac48993 0xe7c24049e38c36 0x19dc28f862913c6 0x22c42ad862d0992)) (q (w 0x276c28088c6873f 0x19cc11e87af11ae 0x4d419089cf02b2 0xabc438884310b6) (w 0x164464c8e130572 0x21c20acc4c90cee 0x31b442d8b171c26 0x56446d85950b1e))))) (q (q (q (q (w 0x26a40e0871e8993 0xb94569885b04d2 0x241415c8d6b1912 0x1edc3d788430dfe) (w 0xc844e78673047a 0x1a0c46b8871026a 0x16442ca858f0cfe 0x1fc40ac88db0992)) (q (w 0x15541cf84d909f6 0x13ac5f941599162 0x2dfc42141c192be 0xe7e45e87f112fe) (w 0x24ea264cd3f17e5 0x32fc46385910382 0x7061c688cf06fa 0x5c449d89df17c1))) (q (q (w 0x8f458645018b22 0x1f4403781d68ab7 0x19d446d8a8b0476 0xdd42ad862911ae) (w 0x21c428088c70b02 0x70415c82b51086 0x164c2c885950b1e 0xe34467837d026e)) (q (w 0x375c26c84c88383 0xe3c46781c10e3e 0x164c2c8837d071a 0x241434e8d028383) (w 0x2fcc47487af1146 0x120438f80d709b2 0x16542c78b61090a 0x75e09b81c115fe)))) (q (q (q (w 0x228c05984ab1531 0x163c0eb843f0896 0x2b5c63941d78b2a 0x10fc22588a30166) (w 0x1ebc4ab87b70d72 0x402264c7b50ea6 0x10046f445018166 0xdcc39e800f08d2)) (q (w 0x35c28088a31abe 0x2d8424284810e3e 0x2fcc3db86b90992 0x4dc57f81d711b6) (w 0xe7c42d81c109d6 0x15543f88159117a 0x15dc2b041599162 0x75e27485108383))) (q (q (w 0x237a1cfc59f1911 0x1f12264c8c30cfe 0x2f0a1f8cc7907e2 0x13a63238b751246) (w 0x15560d98e1b04f5 0x18fc21a8f0903e9 0x18920fac4b90a3e 0x214a25cc16502ce)) (q (w 0x12022c9c851000e 0x13ec48a4595870e 0x1a764798be68c5b 0x8062a282010f05) (w 0x16523e2c9ad1bb1 0x319c1ae459589f6 0x16545948dd70fa3 0x23a627d8421070e))))))) (q (q (q (q (q (q (w 0x392248ac4fb1925 0x316c73b8359182e 0x25fe00a8019001e 0x26a661080071779) (w 0x151c4d6c61f0901 0xf3c1ac8d8093bf 0x7845de80150032 0x13ec69141e18866)) (q (w 0x2b1627c81f493c7 0x19ce27385d30ce5 0x2b4e07880ef06b1 0x76082801d0201) (w 0x40408380391799 0x6ac3d84039990e 0x23742e68c970f5e 0x1f020d5c5a10a56))) (q (q (w 0x130c2324ad780f2 0x8bc5ea44c386ee 0xd74240422d845a 0x1bdc6b54b0186b6) (w 0x1b7c3ba85b29637 0x1dd620b8b808b67 0xa3a5a2c67f18d9 0x2d3613982e50252)) (q (w 0x2d144538b2b09d1 0x22a45be8867169a 0x2dbe15d82690006 0x2f0c41c85a10b35) (w 0x2ce42c08d1f113e 0x229c39c8b6f1142 0xc4548b4d168a 0x2baa5a6c2bb04d2)))) (q (q (q (w 0xa943ec8c6b0a3a 0x2d3444d80ed16ba 0x9a415d8b7d18da 0x2d362f387648fb3) (w 0xd0c5a683850d0d 0x393c07287491632 0x9a415d8d29195e 0x4a439c8c6d0fb2)) (q (w 0x15b42a3434384e6 0x2d366d1889e8fb3 0x22a25b7c3cd10cd 0x1a041244b81879a) (w 0x32da5c4c2bb0292 0x2ee64548ba38576 0x2ee45b7880f1711 0x2d1a5b7c34310a2))) (q (q (w 0x2dbc44e4bb98cfe 0x51c3e34b6f9772 0x13d444a889a977b 0xcd244ac80f09b2) (w 0x6ac5a64bd385de 0x2dbc45088a71072 0xaec2bc8d1f112a 0x2f5611e8c32969b)) (q (w 0x321444e8867027a 0x22545a688a90006 0xaec68f88391672 0x22565b788a70af2) (w 0xaec43381491445 0x225407280e90e92 0x106c5de8a22969b 0x229c15d80d70e8e))))) (q (q (q (q (w 0x1d24076889b16de 0x2d3444a80e501d2 0x2f6618e85f0977b 0x20e45f0c23d1001) (w 0x228409385830642 0xbbc5b788a70af2 0x2ef444e80031152 0x13a41a18851169a)) (q (w 0x227400188a905de 0x3b444d8b4d177a 0x21445b788a7112a 0xbf41a443438686) (w 0x25c07944e982a2 0x22563408e1281e7 0x2c5a5b7c13f0e31 0x15225dec6350b42))) (q (q (w 0x9f40b4860f073e 0x15921cfc2ef0506 0x204c1c6816302ce 0x2fe633f8d4297df) (w 0x3992605c57d1a2d 0x7a40f182bb0656 0x15b4362432b8fb6 0x30562da8cd48d8b)) (q (w 0x35a261ac4c708c9 0xfdc4d24c378996 0x313e0568e04988b 0x59c0b0857f144d) (w 0xcac2c582c698ab 0x31ce1658c90858f 0x20ac3a281ab105d 0x31cc6d18c850e4a)))) (q (q (q (w 0x281440984f5058e 0x4c006832b0566 0x2682163c7db002e 0x282a4d0c2e505de) (w 0x15142e3816702c2 0x5840b28db09417 0x323e6ff86f4991b 0x282a502c2b31409)) (q (w 0x282e0b3816103ba 0x2e5a597cb2f0ffd 0x58c163881f0aee 0x2f9a649c1e302ce) (w 0x12043c9837d13fe 0x5c322849b17ae 0x112c0f48013001a 0x1ffa0f4c82f0b42))) (q (q (w 0x59405380b318c6 0x1df41c149ff82c2 0x318e41288090efb 0x31062a98c410aa1) (w 0x282a384c70906cd 0x1ec12e4a0b8b02 0x22620e5c1cb1dc6 0x16843a2425d8c16)) (q (w 0x5c2f3882f1416 0x72a44cc013001a 0x78c0b1816103ba 0x50c11e8c0c8397) (w 0x15dc00f8bee992b 0x11941b081e89963 0x1d24250844b0972 0x13ac09b8d791212)))))) (q (q (q (q (q (w 0x282c44c87450c6a 0xad46428727105e 0x4c00680170bce 0x2b443ff41e981ea) (w 0x1c9e0b082e505de 0x1fec2c582b90395 0x20944048727152a 0x282c3a2882f0eaa)) (q (w 0x4c00680170bce 0x72403d801a8397 0x3400b82250482 0x7260b181610026) (w 0x7a43aa81430395 0x72e009800d002e 0x8f43fd858b0391 0x15dc3448cb08393))) (q (q (w 0x114631472781ea 0x17dc2a88553082e 0x24442e6860b1ba2 0x1c9c3c989e10ce6) (w 0x1bd449089dd0396 0x72470f86fb0f0a 0x4c00680170eaa 0x7a43aa832103d2)) (q (w 0x324c009800d002e 0x19e478441c98bce 0x1a0c4a941cb9416 0x1d641a38e6483d3) (w 0x20bc0f487250302 0x18c42bb87931932 0x72440b8683056a 0xd1e009800d002e)))) (q (q (q (w 0x205c1a38b7d0ffd 0x3400b87450392 0x131c23643478026 0x179c0e583468ce7) (w 0x58c2f38b968397 0x149a0b3c1e302ce 0x59a1a3ca550236 0x24b42f941678aee)) (q (w 0x1c9e2d085cd0c6a 0x8f43fd858b038d 0xabc4d08727044a 0x72c3aa816302c2) (w 0x3400b81670f26 0x304a0e3c82f0026 0x39940cc8921062e 0x8e4022879d0572))) (q (q (w 0x1c9c49d8b250416 0x22942e686351312 0xbbc0b38793104a 0x72c3aa8cff0ff6) (w 0x1e64009800d002e 0x3400b882f038e 0x282c40d41c78026 0x2cba0e3c5e7038e)) (q (w 0x5840b282e505de 0xaf408d80709013 0x1b34532801a857b 0x1e643908171029e) (w 0x1c943a281cb0656 0xe8c00b8013001a 0x19dc78485e71a0a 0xe8e0e48817038e))))) (q (q (q (q (w 0x131467785c511ed 0xa2415c83a28b8b 0x179c784887b0b8a 0x71c33b8c9903ba) (w 0x16fa144c1c9102e 0x27fc1728283137a 0xa2440781c70656 0x5c40e58755047a)) (q (w 0x5c00680130f32 0x1afc2cf8df48747 0x1d5411e83a30b9a 0x205c33b81670f26) (w 0x72c19589ff0392 0x1e640e38289101e 0x4c00680170e8a 0x59c15c87fa82cf))) (q (q (w 0x71c0e488171932 0x72440b86771e12 0x19dc6364167838e 0x72440b81c702ce) (w 0x90409f833a82cf 0x72609f8822838f 0x36ea0e5c5690f25 0xd6c1e58135037e)) (q (w 0x59c1ae83bf078a 0xe8e2d3864a8513 0x14142b4c4ff1601 0x16fe0b383c50796) (w 0x273c2e585cd0395 0x369c14d8725047a 0xa241af8c990cee 0x120426c84850642)))) (q (q (q (w 0x72e0b3835b06ba 0x273c3c985cb0381 0xd6c1af823d1402 0x2dfc39245c582ce) (w 0x72c3bd85c50e43 0x16fc6e9848109b2 0xf141ad83cb0642 0xa240b3835d077e)) (q (w 0x2ac05886948397 0x158411085e28513 0x17446445bf8aca 0x6dc13182611cba) (w 0x17160b88dd914f6 0x203e55d870f1881 0x2eb415a8af70ad1 0xf2c1df83c50396))) (q (q (w 0x2ddc1a441cb82ce 0x20dc3ac82e51242 0x16043c987450302 0x55469e86830aee) (w 0xefc1e281cb1842 0x2c121a4c1670796 0xd243aa8cff197e 0x59c1df83c50796)) (q (w 0x15a62c08a4a8693 0xb2c3aa8cff160a 0xf2c1af85e70692 0x59c1df83c506b2) (w 0x179c2b443498c8e 0x59c1df835906be 0x149c21b801a9037 0x117c36684a114ca)))))))) (q (q (q (q (q (q (q (w 0x110405982f51df6 0x5443418c350e92 0x16840b88cff175a 0xd243ca881b0e8a) (w 0x30841ae83590c8e 0xf2c1df83c50396 0x36b44d4434982ce 0xd741ac83490ef6)) (q (w 0xf2c1df83c50396 0x974397434982ce 0x17e212ec45f1532 0x1e400d841b047e) (w 0x36ec1658149022a 0x1e0412e80a70166 0x5c467f8bc5175a 0x15a425587450b42))) (q (q (w 0x1d244d484410ef6 0x30841ac835f0bce 0xf141a48dd30396 0x9760b383cb077e) (w 0x1a6c730860b0f89 0x1d142d081710dda 0xd7c2f386470ad2 0x128423480a7077e)) (q (w 0x59c1ac835d08ca 0x134c3bd434984ba 0xd6412e84650692 0x119212ec16706ba) (w 0xd260b3835d06b2 0xe941d5807b0879 0xd642f3858b0e5f 0x59c1df83c506b6)))) (q (q (q (w 0xd24263825d0e4a 0x71c09f8a608693 0x6c3aa80b305de 0x1f403d81e90f2a) (w 0x162c1d5872f00b6 0xd243a489a90ef6 0xd642f3825d0e4a 0xf141e581cb06b6)) (q (w 0x18920e3c167077e 0x15a41578269187a 0xd741ac835f0bce 0x1e640b383bf0796) (w 0x7a63238b7f038e 0x1dec4d480d308d1 0x72c1ae835903d2 0x59c1df83c50796))) (q (q (w 0x33820e3c1c70f32 0x35220e5c1e505ba 0x4e44c241e989f2 0xd2609a898484bb) (w 0x292a1dfc60d08ed 0x3a43c8472f97fa 0x2a4346481b81ca 0x14ac377820e9047)) (q (w 0x20964a18b86841f 0x22662bb838918d1 0x26f4482865703cd 0x195e0a2871883cf) (w 0x1c664de89051d01 0x232611d81390675 0x2c1a47bc52b17d5 0x21ea496c0a902e2))))) (q (q (q (q (w 0x2b840dd487b923a 0x254e2568514923b 0x1da4c4c393151d 0x1de0ed81fb0406) (w 0x268601a8541031d 0x11946818371031d 0x16045f8846c9353 0xd40bc49a19342)) (q (w 0x27fe1b88d9c82f3 0x5e40c789a91342 0x26863408cd6831f 0x91c17e49a9856a) (w 0x27fe4ff8d1a848f 0x2c92505c23d17a5 0x1a843d2827b0c1e 0x168467c87630ebe))) (q (q (w 0x2956225846884f7 0x29862b0840b0901 0x121e203840b090d 0x2a3e26884bf001d) (w 0x2bf2160c2c11a31 0x113c0604a958a56 0x11dc42e81b88183 0x99456e41b988ea)) (q (w 0x9961b387030d26 0x366223bc1711529 0x19fc28f485d89f2 0x14b43ec4427884e) (w 0x2a561c68e488fb3 0x119a570c4bf08cd 0x31c3394af7818e 0x2c0615d810e8ce7)))) (q (q (q (w 0x454233802d1105 0x52c2638673198e 0x3264417802d818e 0x220e09c8d3a8ce7) (w 0x363a582c0e70909 0x138c6234b258b02 0xe3400f8852965f 0x305c1c3800e96ef)) (q (w 0x15405087d0972f 0x16fc2438a610806 0xe34671852d15e6 0xef4201889880ab) (w 0x380a0e0c1c10b7e 0x1932201c7271686 0xd2c17283171d6e 0x16842018225069a))) (q (q (w 0x10a469a434d8c6a 0x30c08644038866 0x22661908a1c8fa3 0x3b0a50ec6830699) (w 0x298615d80730012 0x1e62579c4cb1a69 0x52c6d080b71b3e 0x298444580f51436)) (q (w 0x29862e98ed49117 0x1a1a5a1c0b71b41 0x2dfc4184bc582a6 0x217c43f823317a7) (w 0x36925f8c8611726 0x2f4a5fec7f90b96 0x12145fe8bd3847a 0xe3458881c10c3e)))))) (q (q (q (q (q (w 0x217c2988bf10aee 0x218422c85931726 0x21fc5e989ce97e3 0x2fc442b858100aa) (w 0x2e4c42f87ff0642 0x13ac43084590b26 0x2f4e642886080ab 0x2f4c425813d00a9)) (q (w 0x312c31d8ae880ab 0x1b5e386870f0dae 0x6441be89d70551 0x203a4ebc5530aa2) (w 0x2082407cbb517d6 0x2d3c60985f3032a 0x13dc4ee89210f0a 0x273c37a86fb09e2))) (q (q (w 0x8f409a83210672 0x20c45e9884b09e3 0x215c42c887f0b16 0x3c2469787df0c52) (w 0x15442a888b0cee 0x21844268b9310be 0x21545fe8c0880ab 0x24fc2bb8b7710a6)) (q (w 0x1544288861003e 0x2dde33b8f0880ab 0x3304278885510ae 0x248402a885910fe) (w 0x4d419083390dea 0x1f7c5c9885f047a 0x212c4188861109a 0x20c202ac2b50e9e)))) (q (q (q (w 0x32dc42f887f0466 0x2c4442a8bd31096 0x2dfc43080551932 0x2f4e11e89ec80ab) (w 0x2fc60b980b11819 0x148c29384f90805 0x12ec4f18af28807 0x1f04201c14f0806)) (q (w 0x25ec2ca8d3495e7 0x23a42df497b8896 0x304e1c685770a5a 0x3bc28c8c670f31) (w 0x18a44b5848101e2 0x25ec60981c10c3e 0x1ffc2bb8cab071a 0x3062609c5e712f7))) (q (q (w 0x4d42ce4c17826a 0x222c3ef8055047a 0x6aa60cc83110b2 0xe5467b4c3d89ea) (w 0x12ac2208c70988f 0x324e0d5883098c7 0x32444cf885910be 0x32fc42b80551622)) (q (w 0x32461b08a54933f 0x267e15a84eb133d 0x248436bc6d71881 0x110438b4cb193ba) (w 0xac634182b08e2f 0x267e4cf8b4110a9 0x91e58f824714c5 0x1892261c4c31a69))))) (q (q (q (q (w 0x2642418a638936 0x16dc7374099812e 0xf7c2108d34999f 0x25e266ac8550976) (w 0x267c4258cd5081e 0x12024bcc0550c6a 0x16e47374cd58896 0x338631a8b2299bf)) (q (w 0x15a2671c8e11349 0x33ce68d83710c3e 0xf1c1ff8cd509ad 0x248458a43df87be) (w 0x239226bc5cd13ba 0x943b848e589d6 0xdc45cb83a4804b 0xdf42a84b159abe))) (q (q (w 0x33ee21f86110902 0x14b42b782210ac9 0x8862f085e3071a 0x203a2f0c0731979) (w 0xdcc1d3480f89be 0xdbc04383ea997b 0xfae3238054810f 0x12122b5c56b1311)) (q (w 0x3bc1524989872a 0xe2c2c24d0784e2 0x12ac38b458580d6 0x34262258b608e2f) (w 0x1e02065c0cb16e1 0x26742f8469d8d3a 0x2676190884a8be3 0x11640948dab08cd)))) (q (q (q (w 0x3b4379888b1a4e 0x229449d4b718896 0x216443f88571a47 0x212c02a8d2f0b02) (w 0xdf4314885f133e 0x215a692ca1119aa 0x1542c08da71926 0x324c2bb88589927)) (q (w 0x349426c8a1110be 0x25ec3434c938c52 0x1543238c93133e 0x348c6c2885692f7) (w 0x112c2408c1906fa 0x267c343885f1096 0x21fc02a86471926 0x2eea692c97b10b2))) (q (q (w 0x1ebc42b836111e6 0x145c46e84c308ca 0x349426c84f909f6 0x217c343897b10b2) (w 0x154323899f0896 0x34435e44c39926 0x167c20586048d7b 0x25e42498be709fe)) (q (w 0x1af4234846706c2 0x1bfc4798d47044a 0xc8447687b70f5e 0x112c26c85871a12) (w 0x267c4258b710fbe 0x216464984c30cfe 0x2e5a302c05510ae 0x25ee2258d330ffe))))))) (q (q (q (q (w 0x18941b9809f0f31 0x11a4233897b092a 0x353c66a852f0896 0x353c35e86050de6) (w 0x342435e44958c0a 0xd6a3ccc9b30c0b 0x33546a786f3012e 0x12563cc849492f7)) (q (w 0xe4c3ccc4bf1a69 0x17746d2439399aa 0x124c69a8d27080a 0x181469984670726) (w 0x130c24a85730c5e 0x12845e743938896 0x1256377866e880b 0x130e27c84fb1a69))) (q (q (w 0x112c681897b1899 0x25ee11185e28c0b 0x1a762e6869d0be5 0x2dc61b98ad31811) (w 0x257e097895f1755 0x10741c1870b0e45 0x325c02283ef0482 0x22942a98d2319d6)) (q (w 0x168431a852b0b9a 0x285c1ed86e08707 0x19bc326864f09e6 0x24843d48cc512da) (w 0x1c2e31a86e30d42 0xfc2411c0af1045 0x138c19143f187de 0x2f9e01083668647)))) (q (q (q (w 0x302606c80dd1c49 0x324e06c80dd0dcd 0x2ace0a784c71565 0x118422f83d70db1) (w 0x18543088afc99d7 0xed42584afd88c2 0xe4472643b5896e 0x12de22a8a088963)) (q (w 0xa3c14c897b0ac5 0x1a62504c2690146 0x1a66134828f0536 0x68c13582230551) (w 0x645b68a088447 0x1594154840705ae 0x113c30d82690a5a 0x1154050809b08a6))) (w 0xb5c14c828e84d7 0x29984d2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53330676514869),(1,16980385945),(2,127008022667411),(3,16979255381),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,1261025489527685125),(15,1139537711398584407),(17,402911936794586907784554544737503779397650),(18,32040223973969267557703701),(22,1013427026496077977),(23,98967322140813),(25,548888),(28,56497869158021764166160151371535556628),(29,76473118411324070309560488),(30,77380587588826833874542796),(31,262463237744553761983627837444),(32,10330568516987066195975),(35,84929621543246900267909127),(42,12080611380),(50,19948751844240868136501252),(56,1153045214430617760),(59,9445818460808271995045),(64,8117526762517664243845),(65,636364051456608911067129716872),(67,1062970472298815621),(73,693271812246240726328182636550),(74,12544200348019135275027),(76,8338914727846705537171),(81,75566202618122521378521275),(93,125908376821907),(96,117111143178387),(101,959382179619610757),(121,963853893275656326),(127,5963721683799713758346546992300052),(133,6789122479188201341073),(139,103910358917173),(140,125907370049669),(142,562997787881906198),(144,127006949040225),(145,4169428086951623770150),(147,1900697),(148,84122639433780),(149,3579082729299630407712),(151,1720437186975481921),(152,16980517095),(171,9445872500153832145056),(172,876630),(173,869282699281612948),(174,16980123801),(175,1616859344019447902),(179,1335409),(188,120960574595205),(189,6247705145133200958469876819853316),(192,107599010140683813456879657),(193,19647332235236435579551764),(194,127008962322565),(196,1044961022799421573),(197,810742502202318980),(198,1026915284316102788),(199,990909028090839205),(204,32038674249289998237229062),(205,9335092931777203462169),(211,1035923583082487942),(213,4612194981816908365865),(216,122113314174702019414401056),(220,500952475217239648821273494983495706288150),(223,118211594469529),(224,72544109506584825130811590),(226,1337629569381580838),(227,80273342496881),(228,10330469437794794242065),(229,9261301455733176811688),(232,122113314206249757130006560),(233,152464114477142015958780054190553332850734),(235,12986944727638283509792),(236,1769972931565568044),(240,626465669999504546960073957460),(243,126035128835757662777286697),(244,1013430327111729287),(245,102266259734690),(249,37480832969660160073408558),(250,1153060607929073883),(256,71335183677961894102368397),(259,131957302001805),(263,108210667235642776568061984),(265,756683909819277361),(268,132506655146191),(272,1080995317578129614),(273,8560329707621182726294),(277,16980287635),(278,2150158271677774314969489882882095),(281,508967237542486057),(282,436896997979660308),(283,1892521),(291,9445602261633315635345),(292,9445818439364708155552),(295,77378373745327715944513681),(296,1657386792527913008),(298,7748182557097831983063236356816940),(299,11363505130768278126597),(301,462804790350093481308189430282135533568004),(302,562997786539589649),(306,17613974854744584433257135858130141188),(307,32038858743756181790359570),(309,4848070369274893289663877925355667),(310,959367887847751827),(316,19647332235247981995261972),(317,37783101291044111051563044),(322,1387177408666705956),(324,14942245541958624911366),(330,8412584591856715898973),(332,860290345313034388),(334,828755250907390102),(335,14094852763866106617878),(342,864790644526334100),(344,15503990977),(347,3568522144864829722236675130468442409221259296),(350,5192923325414011229632063920906389),(352,815244451555491988),(355,10939588632),(360,17613609744135224265723279428187897860),(362,1135025313731870844),(367,124258908332187),(368,14020088513050473570349),(369,132506252460192),(378,15385071001762416369684),(379,37480611406061045989883948),(381,869298644079460514),(382,106115557081250),(383,103915996954786),(385,9445872508950931685538),(388,4259905137543626758538535851585277142204170260),(390,37782916774043986845630496),(393,250079908047615781915729231880),(396,1783483730917580844),(398,279808000370424893023302664236),(401,15238595925285077114912),(403,106115691282594),(404,15089819494548301324294),(405,12886237208),(408,1139534413736378530),(409,11806776430441095626784),(415,1720442134777831503),(416,1860048775423967270),(417,14228332628),(418,1040452474497532052),(419,633901772974231065493939724437),(420,562997786539589657),(422,633883637574033570398586331237),(423,80273342496835),(426,188022797295683),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(435,1459212463857246212),(436,1459221259950268420),(443,1031444175731146949),(445,1026937276964839556),(449,2535581006038903828712371236995137),(450,16980025497),(457,118211795648564),(459,1035945575865442438),(461,1072075721021279122924192833544),(462,1540282755714834454),(463,7708078290577981584557795260669972),(465,14020088513050473889869),(472,15348082927576656674823),(473,9335047913926496157736),(474,1567320846489067604),(475,1711436585125814331),(476,34156213124710336557350944),(477,15053020595190753755202),(479,1540298698364862486),(481,1441220604597805081),(482,932334193106534532),(484,15238055567002373464151),(485,986377388634980484),(486,68725986828341),(487,119860593524899),(494,1153060607123661005),(495,76170591776987287626850511),(500,138554573168781),(501,16980017204),(504,13209409044479287631951),(506,13577312605487772336145),(510,117660160016448),(513,9445746393865029558324),(514,193528878342169),(524,106389051217826614702506001),(531,1085491220154384591),(545,3689691127350883926025),(555,981902380739747986),(565,1010270297401675909507230244912),(569,6936846558568276579038940627583052),(571,31133566403653505653219348),(573,7859141737249454276770),(574,138553499058360),(575,8412530502476195242009),(579,131406069620886),(580,188022595969046),(581,15502573592),(583,3468379716618840866835),(584,1010193228122421061514877747227),(586,115465624191453496815140911),(587,120410818699412),(590,1000289707808124493122297569312),(600,127558852821127),(602,6491103964199566741502001280262176),(603,1017935026518900883),(604,16778936483),(609,8302039254097393516596),(612,1157563651021733984),(619,1860048775423770686),(623,1585320401255964704),(628,77379554359468630516023458),(631,188022595969049),(632,279807698139019523464284676121),(638,15034212566),(640,10330559516384881221654),(641,77379554481081215631360206),(645,8458527442285725207711897794977828),(663,15436906723),(665,125905355997208),(666,1040457414514057264),(670,13134644792563807584292),(671,9445872502354197782716),(682,3434717672510510550702773716087641512719187972),(683,255046177085610725577148669990),(684,108207052178234428816678950),(685,279807698323495988993156718633),(686,140752924229656),(687,131404995559591),(692,9298240002969432588484),(693,1085494519158989007),(696,1873550777609060432),(700,1892505),(701,118211594215559),(706,8449568166842706763911),(710,37783101313563211451580452),(713,1139528367697461300),(714,123709488251087),(715,277331515939669825596911108140),(716,13134536697925339521029),(717,115154353777909426801123369),(718,4612194981814492069920),(727,4612194978517433884692),(728,62129588387888),(729,307042076882518952194490089516),(734,1720437186975424577),(735,8855482117502896029894),(736,8560320698775479427205),(737,1445707163271602198),(738,419277059774614987902954369941925930410004),(739,1135039063399170220),(740,1135037413527748780),(743,13208377720165559361615),(749,277332120402588641210264829996),(751,18135842865286575351300104),(752,950348592085876873),(753,131957436039342),(754,131407076245678),(757,1000352269719158941943463223328),(758,6247715075857482345512043612078121),(759,6936836652932083821189573002706948),(760,1616854396015837264),(762,279807093676109723846278717476),(769,12752167047),(770,999920077985456290),(779,1927607717301207090),(782,138001461330070),(784,1080990919531421865),(790,1153045214430683343),(796,1711436585125773371),(802,138555311210682),(808,309521885785527021148983107625),(809,14020088505352482988085),(810,4612122915425703477313),(811,11806353092076122742801),(812,17181843637),(813,250083535267882063511752671273),(820,1585381974309847072),(821,122113314206249757130063904),(825,1013427026496004220),(830,120960977641668),(834,132506252386497),(836,1900725),(837,117112081981461),(838,1769950938648330244),(839,15385147558008749203476),(840,29319919505397767626555414),(841,1751958533056086060),(842,1823994134176776196),(843,1842008532686258180),(844,63475542320783098574438547),(845,14020088513050473963612),(846,4169450606049742061616),(847,4612100396326377136148),(848,3547445),(849,14352044320389790793794),(850,125908847075461),(851,885524789128048197636),(853,3252489),(854,3350793),(857,963862685744357416),(859,3514649),(860,3547417),(861,1387141674538803220),(862,959365686676734004),(863,279807698323486957053413761044),(864,3547423),(865,3252517),(866,8855477612803756769446),(867,3252519),(868,96725429056282854917668884),(871,7121298999747529801873),(872,3481897),(874,3547433),(875,4259929636046356571905761915381018138847576130),(876,3689691126247949647876),(877,137454121820307),(878,1819512527466643500),(879,1842030525603495980),(880,14942340130748496445506),(882,66798649100343070398029832),(883,1787965337157812228),(886,14056905428455328612372),(887,1612345298024652847),(888,3350845),(889,122060220833942),(895,3547457),(896,77380587557302186238763221),(898,3252549),(899,3318085),(900,1837514832556367876),(901,6267574085787558647063809985314860),(903,3252551),(904,3318087),(906,1878068121400131634),(907,563003285574426649),(908,15385147558008749203492),(909,3318097),(910,3318109),(911,80273342496875),(912,80273342496808),(914,756685010740740136),(915,4612194981816908087344),(917,15385147558010427047996),(918,2150190453584585897409895756611588),(919,76171182117838041390915780),(920,13577366650333441073200),(922,34156213174254881670037540),(924,15570739353),(925,653661659592031801468912713732),(926,139102919499972),(929,193521630584849),(930,1026900988382969956),(931,436896997979987990),(932,954843394345042004),(935,12416393268),(937,3514721),(938,864771401797632064),(941,15385071001765033975876),(942,3449189),(943,3481957),(946,128107332632660),(948,3449191),(949,3481959),(952,32040223973969267557703684),(953,33853944789819434383802372),(954,13577312605488041173069),(955,981899629007347752),(956,2271904730338006202848682145497134),(957,1134987379439861884),(958,262470492332633250670230126598),(961,71335183677961894102401192),(962,3481969),(963,828750302635278469),(966,1860053722890649650),(967,1080944183911415920),(968,963850593599782998),(969,1035908187637710950),(970,684627416702812184),(971,1008886589873487968),(972,8154420260563641073716),(973,5608413749481610649624),(975,15790975944126590918748),(976,71335183677961894102442152),(981,232759023736076107084845989908),(982,864775251229179968),(989,1067480668794552456),(990,250084442072927238925756735520),(994,267425577478387965482737369108),(1000,720660063086248069),(1001,4501514517374382506009),(1004,127008962543780),(1009,15053034108739421585474),(1010,68915560935102388437680265),(1017,210014103412795),(1020,60479649620016),(1022,309519165997544756919495245870),(1024,37783101291024319976538160),(1026,42540427933789595410040237834620043424),(1027,279794096136818097629750763528),(1028,959356339216719933),(1029,196828688343107),(1030,14021128846212858519629),(1031,3992312526887182991684210175118659438808416288),(1032,4612122914324513988628),(1034,118210788761747),(1036,123314344747336099095494722),(1037,963854443031330902),(1038,13134545706772720951337),(1040,279807395833728110513388732462),(1041,14499438108649850052614),(1042,14056927926662725967904),(1043,11843372695856515293204),(1044,140754468642997),(1046,1153060609606721729),(1051,4612194980714644938793),(1058,479164097754709432659233210419005488365593),(1063,127008962560169),(1070,123709756727446),(1074,15347907264650865221649),(1081,123709958094993),(1085,9445872508401511735444),(1087,1080990366486618164),(1089,1441187619047546897),(1091,262474421489161483201370275844),(1093,123707138973748),(1094,4612194981814492168240),(1095,15089914069593136472110),(1096,1711436585126060123),(1098,1974465),(1100,563000535318757408),(1106,13245325257006199382081),(1113,8276094665860639745236720700375072),(1119,15089828501747556081668),(1124,1441187618913329169),(1128,18777495616067495222851165422361100332),(1132,117112082825369),(1134,1720443784716410974),(1136,12618036870511105556559),(1137,1139542662422634677),(1138,210014103674945),(1139,18135842811238431282331656),(1140,1044958823038181538),(1141,104465954152598),(1142,210015110283326),(1143,1540282755446382614),(1144,13134969048988199067689),(1145,3416421),(1146,3579078225700204052500),(1147,108211847827263496127111200),(1148,31133308234798268361678855),(1149,10330415389651463372805),(1150,1540284404713701401),(1151,11363577188362316300313),(1152,106115020243097),(1153,3383639),(1154,3416445),(1155,37783433305411993916112928),(1156,37783433354953239219109920),(1157,37783433323428041827393568),(1158,59153140828614983371089976507165425700),(1159,1607818055877165076),(1160,1720442135448969278),(1161,28412966877236173258014740),(1162,1153045214095073440),(1163,1540282755446104086),(1164,4501514520122959978537),(1165,10920936384940078211079),(1166,14508622630536774728990728),(1167,12544348973408069525524),(1168,3383679),(1169,3137917),(1170,563000536795168828),(1171,123709488226454),(1172,117112082432133),(1173,131957436063918),(1174,30528586917451534510006291),(1175,37783433377478385121067088),(1176,101709120864280),(1177,194071185047614),(1178,228705801322558),(1179,1153060607593504956),(1180,141295566454848),(1181,1612349146651205702),(1182,990909030104211609),(1183,16980435169),(1184,3468402264857574031380),(1185,3121473),(1186,9445872508951536042152),(1187,41874596770932528288563307745362223129),(1188,4501501003276764282912),(1189,69288037731723697135210547218877661190),(1190,176479804309566),(1191,37783433282875301464145940),(1192,96718677692073663508422681),(1193,12987070831176628936736),(1194,227057339318366),(1195,3416405),(1196,29319919527918515348176916),(1197,128103306002456),(1198,29319919527919614859722784),(1199,4169428086951623835713),(1200,1044962122311327910),(1201,2892097),(1202,1892533),(1203,2629941),(1204,53174312725013603862994049607857086524),(1205,127008023134358),(1206,210015110414430),(1207,3449173),(1208,132506251419681),(1209,68010121075103512023670824),(1210,4058720597062372040736),(1211,3449113),(1212,121510062096436),(1213,131957436039359),(1214,101715093651496),(1215,557138912068617926374031491174),(1216,1031448024155627655),(1217,17181769909),(1218,562997786539589664),(1219,4501500985682430394400),(1220,1040449725516660871),(1221,1445688469291827220),(1222,42540427859474804971991535024592814097),(1223,17181843640),(1224,6789217058628868161672),(1225,14295867540),(1226,65894242622850078675615876),(1227,1441187618040913952),(1228,15237839329344845758551),(1229,3137905),(1230,105565196378164),(1231,12953485364),(1232,132506520658104),(1233,959375034605666356),(1234,262470492037476332793191841836),(1235,950360688592978068),(1236,16175112385),(1237,123615875086324775648419849),(1238,124809469681862),(1239,122113314174702018609119264),(1240,633901772789642016570379354272),(1241,125908511531156),(1242,10330415394599735599109),(1243,3121509),(1244,8560316187477793636484),(1245,1044961021927252132),(1246,3416373),(1247,1153060609002676412),(1248,1535760461839237140),(1249,25692699239112873404039188),(1250,13577312605485356417069),(1251,123709689569413),(1252,14295867539),(1253,9334881263144473247768),(1254,3137857),(1255,4058707070319363227680),(1256,51177326569086128661915355073256505350),(1257,3514709),(1258,9297843613625530097688),(1259,108206793811227406198693986),(1260,19646815640836177815306257),(1261,1032519373351505834276999733268),(1262,3383655),(1263,70126147146351579172995236),(1264,210013231210558),(1265,9445746393866841620625),(1266,210013029646387),(1267,11363433067675876753413),(1268,15384967400829514850324),(1269,4612194985664729186352),(1270,4169459608299785142320),(1271,4612194985665198800944),(1272,851279296895164548),(1273,131407076188334),(1274,77380144857964063808397509),(1275,106389973568538350619058208),(1276,1720437186975457367),(1277,210014103650351),(1278,1860047126156558406),(1279,70126147105799939059515524),(1280,37783101291024319976439840),(1281,1860038328989499414),(1282,118210453332121),(1283,279804976653788186213557207060),(1285,96718677764131257546350633),(1286,120960574455877),(1287,208915598639164),(1288,2097393),(1289,828750302635278481),(1290,1711489362825265212),(1291,1819512527936544812),(1292,1044962121035686024),(1293,12415565848),(1294,557131355138339993354840629349),(1295,15089733919008555704326),(1296,1261089815119011865),(1297,101165808427141),(1298,2629929),(1299,1044961022799683748),(1300,127557309071495),(1301,1017933926738911410),(1302,1540284404713799750),(1303,19647332181198187853430801),(1304,115465624150921100168511526),(1305,1711436585461653596),(1306,12987070831177568526401),(1307,1585320401323089985),(1308,3449175),(1309,3137879),(1310,36876406926329292692013126),(1311,1139543209761308724),(1312,175928370536496),(1313,3468379728164182761491),(1314,101715026640920),(1315,15089945617330784911409),(1316,132505782591621),(1317,76171182117838041390874820),(1318,4058747620860099018790),(1319,139100570427525),(1320,122406174444903459155230726),(1321,12618036868861837647879),(1322,118211795779732),(1323,623994323909329235074650570885),(1324,1540282755445891091),(1325,12148048020),(1326,193520556703769),(1327,4501442454832206561312),(1328,20771479621279251839931340023090495532),(1329,1017936126030790834),(1330,10920981420936351916049),(1331,1157563658807279681),(1332,1661881595122647120),(1333,1724931989905834064),(1334,4612235516962065317920),(1335,209461327659033),(1336,1441240395807178812),(1337,3514711),(1338,1044949475913769093),(1339,13134568224770857803817),(1340,139100570427539),(1341,10920927384338698674214),(1342,1612356294147891270),(1343,29319919527907518889558048),(1344,17181352089),(1345,19647332235247982129446932),(1346,633901471333153050184327495884),(1347,1544788004811014176),(1348,37783433354935644885319712),(1349,37783433354935644281241632),(1350,14020088513050473668653),(1351,121510330744965),(1352,210014908899393),(1353,123314603042287727034376258),(1354,1085494518890553540),(1355,4169459609949992132625),(1356,37783433354950489835978772),(1357,4706086072895540145821421006397460),(1358,140753595400216),(1359,1531274456545517588),(1360,1445673074249875476),(1361,193520556802080),(1362,10330613552982870114321),(1363,4612100396326712680473),(1364,15385147566807594008612),(1365,1020100375804530819952653279273),(1366,14020088513049064480837),(1367,103366442524836),(1368,1720497661390233703),(1369,140752589594769),(1370,475423382946137693177195593753),(1371,1783483730447679532),(1372,114861087508179586625601596),(1373,14610298737421724516418),(1374,34156213174251582665654304),(1375,34156139337732942207516704),(1376,2292187139941215097370564656316460),(1377,1261083214357930004),(1378,1153060607929049303),(1379,89464680070542517336350758),(1380,14093875484396838723671),(1381,846777897163571333),(1382,828761849185280148),(1383,11363577184513824161817),(1384,12617949348),(1385,968382232652865668),(1386,12752167062),(1387,810732054760554512),(1388,309514329408786528776199782420),(1389,1265558230038773780),(1390,1751936540138848260),(1391,574472489769213077312093102117),(1392,120410819149972),(1393,138550881255488),(1394,1540284404713824326),(1395,1974441),(1396,1720442135448969310),(1397,828754151395762311),(1398,29319919527907518755242016),(1399,69521167673649961417113753),(1400,12886466733),(1401,9445746393865028796432),(1402,117657945956485),(1403,120960574963865),(1404,12617949317),(1405,123709756727494),(1406,102762421292389724458352660),(1407,14430027923),(1408,87971199107220),(1409,3468280652822080651284),(1410,968389381894381715),(1411,26296092093637178211598355),(1412,131957435981998),(1413,33551491928950896100589612),(1414,34156213174254881468891184),(1415,1720443784515035223),(1416,1892536),(1417,1153045214363574432),(1418,626467786025530756280627101858),(1419,4612235516959917514777),(1420,6789217068524942598277),(1421,228702781145113),(1422,959381083127947397),(1423,9445602261634255175840),(1424,1153060607928934560),(1425,15385147574503235821645),(1426,125908377272518),(1427,138552827412575),(1428,14899929223),(1429,15504023736),(1430,139104999973052),(1431,4612122918174616682528),(1432,1603389776018030628),(1433,574467049676703749769207529604),(1434,9445872513900143747260),(1435,14094280847400193146990),(1436,1080990368634101844),(1437,3579082729299630366742),(1438,1044962122310688903),(1439,4612194984565083340848),(1440,1843393),(1441,1013411081497002131),(1442,16175079605),(1443,2097305),(1444,131403989008559),(1445,101167217893526),(1446,116558500888640),(1447,1612349146651205670),(1448,1044962121102721159),(1449,115465624470698664615796830),(1450,1080943079768596521),(1451,15385147574503101579341),(1452,101167016493119),(1453,562997787881906201),(1454,864792295672823956),(1455,8855121781692070961176),(1456,14430126215),(1457,9298239956233342033961),(1458,8855391997672062066729),(1459,6789217058628868120709),(1460,7932928713543084351635),(1461,1139534415078768788),(1462,1085495068914893005),(1463,11806208974137992618001),(1464,1040449725718372514),(1465,8855301925678172479529),(1466,210015110225985),(1467,16980418785),(1468,1333157302144147492),(1469,16175079608),(1470,15101075637),(1471,169),(1472,9298113829602568183861),(1473,138003139313814),(1474,37480611392548597437677612),(1475,11806425149670160670752),(1476,132504104485017),(1477,37782916823603376103587876),(1478,3023129),(1479,175926223011888),(1480,4612122919274463871008),(1481,2072817),(1482,1261054627055607827),(1483,981902929958592674),(1484,106115490029732),(1485,29319919527918514005606420),(1486,1026918033095172228),(1487,307041169708493863709275947074),(1488,1612380483403702373),(1489,16980517017),(1490,936862535100989575),(1491,139102516822221),(1492,990909030104211589),(1493,1612350795918647366),(1494,981897982156210240),(1495,936845490254913669),(1496,8043699247229109936261),(1497,106115624247446),(1498,12987016787981436035104),(1499,119996218156275477900427289),(1500,16175079577),(1501,13134644792563942072388),(1502,4612194980714980483097),(1503,12987070831176964505632),(1504,1711436585461653564),(1505,114857251049340192068108348),(1506,77682782150240140765896849),(1507,208915598762076),(1508,1711436584052072507),(1509,14094753691269427855407),(1510,6896281739058667973788143892611076),(1511,193520556802073),(1512,235851754471449),(1513,34156213111191840087326761),(1514,4169459608298778337312),(1515,127008492937429),(1516,61146779985817524438604509915531132972),(1517,3099395315889445421062),(1518,869298094323679380),(1519,106115490029716),(1520,37783101291024319976538153),(1521,15385134053259932745778),(1522,114859759342597481028755488),(1523,1459212463857246217),(1524,10330559509787811454981),(1525,108211847827261846859669536),(1526,1513271053555212304),(1527,127558852304982),(1528,250089579380385722654288576517),(1529,25636462686),(1530,63472786966907651102848931733105393708),(1531,107606942186589563183054925),(1532,16175128801),(1533,1071984270166999255),(1534,574474001000243094527716892720),(1535,14094897806459651350560),(1536,1441220604597854240),(1537,108312969494662),(1538,36876406926330942429200416),(1539,10920927381589449711621),(1540,262463238002884740209696759812),(1541,72846230258488446756913284),(1542,14508622630536774728974344),(1543,14094897793815267631136),(1544,12953493652),(1545,8523409190179551715380),(1546,1139543212379906212),(1547,238048629882905),(1548,69521536473414646331088948),(1549,2271899778577775274351287710793772),(1550,14905446628855839596585),(1551,1085495069049110703),(1552,981902380337037398),(1553,14295769269),(1554,1950127362490720288),(1555,19647332181198188725927944),(1556,1724914395572043808),(1557,4501428928088392564768),(1558,1900713),(1559,15975263196342934249477),(1560,9335115471767049961634),(1561,495447640419729440),(1562,123709354033348),(1563,123709957972128),(1564,11806208974138261053457),(1565,1085494518219407496),(1566,4612194981816908308521),(1567,1585320401323024416),(1568,108210888628097960200814670),(1569,1585320401323090000),(1570,2150170653798176453410861072367660),(1571,127008023158919),(1572,14942340134597927993410),(1573,14610298741271156064322),(1574,120960709206164),(1575,14647097636781151133702),(1576,14508622639543973983731720),(1577,12987070831177568526368),(1578,132506520821923),(1579,1265564827913945120),(1580,126035128889805808591347780),(1581,1080983771162443888),(1582,1715907196182986784),(1583,127008492937366),(1584,1044949476047986823),(1585,37782510954693660795731988),(1586,1085495066833854599),(1587,127557309087877),(1588,8560316187478465282246),(1589,122060220457095),(1590,2097333),(1591,138555311235258),(1592,29319919527918515347783700),(1593,16174817433),(1594,4612194981816908390441),(1595,8523395679379461947524),(1596,1612345298024800335),(1597,37783101291041914310328352),(1598,122060220211335),(1599,1585320400517718048),(1600,2941209),(1601,68916594074382001775976583),(1602,2072769),(1603,12544240884268098854917),(1604,14020088513050138124341),(1605,138555311210687),(1606,117110337872035),(1607,1445724207446810686),(1608,118211795386437),(1609,1787965337627713540),(1610,279803767727882993844539785224),(1611,4612194984565821653040),(1612,16980385976),(1613,1035950524204638342),(1614,6198795139782940852264),(1615,15503909011),(1616,828761847977156741),(1617,1540353681462583378),(1618,1013411081496985736),(1619,9445872513900143747292),(1620,968375085693083796),(1621,127008694296791),(1622,29319919527919614859411478),(1623,828760198239912071),(1624,562165247730158334401667718816080211836994),(1625,16175112345),(1626,6789122479188067098757),(1627,16980517048),(1628,968375085223190663),(1629,7342560826347343609896),(1630,959381083127873669),(1631,1876152),(1632,1720437186975506497),(1633,34156213124709237045723168),(1634,210014103625815),(1635,828750302635262087),(1636,309514329740872988338164072470),(1637,60150036960040899428024454),(1638,68915560935102388437680260),(1639,1085494519158907076),(1640,756688860038086696),(1641,1071984270166999137),(1642,122060220833990),(1643,140753663467704),(1644,129757876101316),(1645,118211795796118),(1646,127008962560135),(1647,1085494519158833325),(1648,1878069769929400397),(1649,3813571725788089097428966604677465285943738412),(1650,262472003526792244406432153644),(1651,4058747620859629395990),(1652,1044962121573073092),(1653,841829452995864751357164568580),(1654,120960709206212),(1655,9445872506202488479932),(1656,9445818463007429894320),(1657,9298240002968560173204),(1658,1031425481885761669),(1659,118211795796103),(1660,1603340847884836900),(1661,13208868674098198011987),(1662,1126026915805282482),(1663,4612194980714980483113),(1664,1013431976714576032),(1665,120960574963845),(1666,16980443361),(1667,118209849376915),(1668,14430150791),(1669,1153054010859307228),(1670,14765695109),(1671,484582695801235959953653036336204828999716),(1672,8818588628804915822788),(1673,1974456),(1674,1603336997177827369),(1675,70126147164355531113824388),(1676,828755250437603476),(1677,125908377288852),(1678,1044962121572974728),(1679,1384601),(1680,1715907196317302832),(1683,118211594543254),(1686,11363577188362718978073),(1687,2097383),(1689,117112082899092),(1690,981897982156111924),(1691,1878056574447427625),(1692,106113140965524),(1695,1724939137335443526),(1696,563012082741264451),(1698,17181761765),(1699,175926222913561),(1700,122060220809351),(1701,1261055728781828104),(1702,1080994217999245484),(1704,16175136993),(1705,9335137996365948010660),(1707,34156213174253781957345348),(1708,1585320401457225760),(1710,188022998622275),(1711,139102651064525),(1712,12987016787982039588881),(1713,139102516822169),(1714,16980517096),(1715,1085495067438252168),(1717,175926223011865),(1718,7859069662060277170216),(1719,125908847075476),(1720,1153045214430625945),(1721,120960574455955),(1722,828750302635278471),(1723,1135026966690889852),(1725,936857587298803845),(1726,1153045214564843725),(1727,1135039063399170237),(1728,1139534415213011140),(1729,13577312605486631624745),(1730,1876137),(1731,1157541660789178452),(1732,4058720597062372016160),(1733,120960709206169),(1734,139102516822212),(1737,125908847091925),(1738,15034212557),(1739,97867676172351),(1740,122060489285782),(1741,131956831281231),(1742,70126147096801536703266948),(1743,101165808427143),(1745,1876121),(1747,2097321),(1748,16175128760),(1751,7859141737249454194841),(1753,14295670948),(1754,4612181467719021535264),(1755,2515281262251981731508037960171586),(1756,15385147560759206117436),(1758,123709689569415),(1759,1080985420899663984),(1760,14020088513049064284205),(1762,130857387614421),(1765,8412679160296561352741),(1767,120960573808661),(1768,1720435537305329726),(1769,1008926177124515936),(1771,14899929235),(1772,11363649242107862130708),(1773,959382183109771397),(1774,1153060608667254963),(1775,99517547618454),(1776,3468379745756368805908),(1777,1139537159830421600),(1778,2150175607069896720337864199553028),(1779,1067476821644779680),(1781,990909029970133125),(1783,188022327492633),(1786,1153060608667295932),(1787,10920927384338698674184),(1789,828750302635253896),(1790,1720443784716410942),(1792,11806353092076256960529),(1793,4612194981816908103728),(1795,7748189990480797316851808493584428),(1796,17181745336),(1797,1085497267938148548),(1798,508963389251788848),(1799,1044949476048052369),(1801,2097345),(1802,10330568516986596392967),(1803,968375085693083784),(1804,11363649245956354154516),(1805,2150190453584401461496005454520324),(1806,4612122914324849532953),(1807,11806353092076257017881),(1808,1711436585126027349),(1811,33249260523574189116170278),(1812,8296352310013454361379438493581316),(1813,15237452008780970213426),(1814,14094852772111974023247),(1816,14020088513049668362285),(1817,6003873049170070558240544252821510),(1818,10920688686960572833809),(1819,17614238568164834107961725334996574212),(1822,115461750888668854173417566),(1825,1711473419906539573),(1826,11363649248705133256724),(1829,9297848144166145523836),(1830,1044962122311188615),(1831,101167217688724),(1832,1135008823070654488),(1833,7748182557097831983063236356874284),(1834,1139536064882180192),(1835,11363487112520941248532),(1836,1720437186371239983),(1844,9297848146915528573052),(1845,9335183037310225391812),(1849,14905446628856040955950),(1850,1135030815786934396),(1851,1035947774888738918),(1852,1914091971422289968),(1853,981897982156013608),(1857,8264952076524132671509),(1858,1603338098971279396),(1859,8855247886883912065045),(1860,8412399899736201928725),(1862,68010268698575905854128144),(1863,508963389251788841),(1865,815235105438089240),(1866,1261055728781828116),(1868,1062184593820167800035664404501),(1870,1720442135448633391),(1874,2150145887743171664255145149112326),(1877,1013394038932406396),(1879,9445818456959310102673),(1880,871613154393576500822507380768),(1882,132506722246840),(1883,1715940185089040446),(1885,3023169),(1886,13577312605488510509093),(1887,34155954870289456265691158),(1888,123709890871443),(1891,1657386792527601711),(1892,8560325195776425787526),(1893,6530710414176392298576),(1894,7342632901535245418628),(1895,2251602508857063349096448023543861),(1898,2535563671855448907461402672087084),(1899,15369437353),(1900,19647332235236435579535368),(1901,8302030248547540205592),(1902,1932095923027591238),(1903,3579082729299831341076),(1907,1616854395545960510),(1908,8855477612800938156182),(1909,12544168821173281521669),(1910,69288037731723697135179020372218626054),(1915,10330613552982870097937),(1916,30528513261094473547677716),(1917,12581165902558564524052),(1924,2097381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf942e382190031 0xa1c16bc5470a8a 0x14b405188eb0602 0x114c227861b03be) (w 0x158a050c4550142 0x26c050829904d6 0x2db400c40a18a5a 0x15942b184071612)) (q (w 0x9a405086250c86 0xb5a051c1e50a5a 0x1a6404b88eb0516 0xb6c32182dd0146) (w 0x28431282df0c82 0x286134852d03be 0x151410280bd0525 0x14b40d181eb030e))) (q (q (w 0x28e050801704d2 0xa2c2a285b912f5 0x88c15482a503d6 0x28400b8269012e) (w 0x28c2b18565080e 0x81414940978a5a 0x2d220d1c1870a8a 0x25c0d181eb055e)) (q (w 0x5c05080a30ac6 0x12c204bc2690a5a 0x305441540a18a5a 0x28e417816102ce) (w 0x58c0d2818906b5 0x25c29685630ac2 0x8162fd89828347 0xf141ac85bf0a86)))) (q (q (q (w 0x25c29680a106b6 0x25e29681890346 0x59c41582050a89 0x14b40d1809702c2) (w 0x59c62a882a812f 0x68e0e3878e8143 0x20aa102c3951c99 0x15bc04b416782ce)) (q (w 0x88e35c8d4a812f 0x9ae32283c70bc5 0x68a145c4f5139d 0x1fa2149c0bd019e) (w 0x20ea14cc7e7000e 0x2dca154c839000e 0x4e43e542d796aa 0x113425f846485bb))) (q (q (w 0x334c30f846885bf 0x10e42fe807f0052 0xc062ba83a50756 0x25b21cac37119bd) (w 0x1182203c8ed042e 0x3b440d45659382 0x14fe33b853e8d33 0x21ea0f4c45103d1)) (q (w 0x114c582478f8cee 0x1c0625e87009037 0x16ca0f0c42903c1 0x9bc0e544298b1e) (w 0xf7e20083de8397 0x339a2c8c5910bb5 0x14b436245b38bae 0xf3e1e7897e8bb7))))) (q (q (q (q (w 0x28ba362c23b13b1 0x2a4583482b8476 0x25ee1e98db690f7 0x9920eac1d50459) (w 0x17c5f8422d86a2 0x74e0ea81d284cb 0x7563fb80b310c1 0x12c41ad809f0541)) (q (w 0x213c77481a10c42 0x9204fc1670a5a 0x9622e845f178e 0x30e20d0c36d199d) (w 0x2c8c012435185e2 0x18864fa8a84804b 0xf3a427c00f0345 0x2a542b58cab06da))) (q (q (w 0x6fa4bfc5e70a96 0x22ea4e0c35b06ba 0x227a4ecc8b9103a 0x35aa4fac8ad000e) (w 0x3aba504cb75139a 0x28e423a4a2f8cfe 0x2ba44a487b101ee 0xa8254ac4e30b9a)) (q (w 0x151a582c2ab064e 0x2582583c56f06ea 0x35ca4b0c52d0ade 0x15f46a84b23817e) (w 0x92615a82489693 0x278c29384331ced 0x22825b6c14f1626 0x2db445780071566)))) (q (q (q (w 0x7825b6c4cd0cee 0x53c26685271626 0x4e40538b0283c3 0x19845b5886f05ca) (w 0x136431f8499105a 0x133403885231cee 0x20a442c8b6d0f9e 0x22bc00388a10cee)) (q (w 0x7d42108e7680e3 0x19dc1ee80710a36 0x1c645780071142 0x369c3d789db1081) (w 0x14fc31988c51522 0x2164053811b165a 0x149c0a8886f1052 0x2284266867700e2))) (q (q (w 0x1e3a038c8af000e 0x1c45080711726 0xf741a34071915e 0x181462684fb1cee) (w 0x2b14266881f1b02 0x351a1a3c0710cee 0x147c12084d9129a 0x19dc2dd83e111a6)) (q (w 0x18b473b43dd8642 0x13640598b0287c3 0x149c28f87ef0266 0xb9433b84cd1ae2) (w 0xc4442c830b10de 0xf821a3c3471142 0x2b1426683470856 0x1fba1a3c0710cee)))))) (q (q (q (q (q (w 0x5440a5886f07ba 0x199431983e102ae 0x19dc5628347165a 0x1c45b687cf099a) (w 0x55e1908c2a80e3 0xa2a1a3c3d70745 0x50c39d428b8642 0xf762c38d508747)) (q (w 0x1bd21f0cb7f1091 0x2b4c242449989ae 0x16ee2c48d508a37 0x220a316c7870ef5) (w 0x18b22e1c7d70b86 0x170a316c2bb1b3e 0xc84061811500da 0x3b475588b7164e))) (q (q (w 0x14145a389390576 0x170e0a580d707c2 0x18b239dc0730fa1 0xaec15282710296) (w 0x4cc5a1862c8fa3 0x1bec15d823d0672 0x1f440c88ac70da2 0x24e46d188cd07c2)) (q (w 0xc842828b470992 0x170c5a385051272 0x173414588b68c5b 0x4cc28e88d518d6) (w 0x3243bd8aeb034a 0x9a45ae82a50172 0x24e4264823d0d06 0x170c1f08505168e)))) (q (q (q (w 0x14763168055058a 0x147445482bb0ce5 0x119c2268e748a3b 0x8f46a345c3868a) (w 0x21dc49c8e128c5b 0x1f461578b5c8ce7 0x237c28284c91421 0x20b677c89c29053)) (q (w 0x19cc28e8e950fed 0x1742f74a918a0a 0x185413189171c36 0x39142e28c070376) (w 0x26f448186d11bb2 0x2a4435886af0d6a 0x20a411e889711b6 0x19cc0b8851d0fee))) (q (q (w 0x1fdc06f83e10a0a 0x36722f7c8b70a3a 0xdc42638c351a1a 0x160413983e10352) (w 0xac3ec83969523 0xef421583af074a 0x1ad2563c0090b02 0x15240e4859f1cf2)) (q (w 0x1734037802b0fae 0x15a429688d51d92 0x8f42f38009158e 0xf8441485050ce6) (w 0x1fdc2f788cd0b02 0x248418445698a3a 0x1e043bf837f12ae 0x225c46d85f30ab6))))) (q (q (q (q (w 0xc262e68441047a 0xe942048067072d 0x10dc0a7808d075e 0x62c0fd86c50fae) (w 0x167c2a48169005e 0x14a429688d50612 0x9cc41483e10352 0x22dc2c085050ce6)) (q (w 0x2a44454851d0fee 0x345c2b485ef119a 0x9cc1f081a90ad2 0xbe2f788cd0b02) (w 0xd842308c170e65 0x1414339823d005e 0x22dc22083e11052 0x2a44454851d0fee))) (q (q (w 0x13c2017c5ef119a 0x235446681fb8b9a 0xabc3398b11197e 0x225c01780550613) (w 0x14743fb83e10a0a 0x225c184402f9052 0x14743fb83e10a0a 0x2a846a343099052)) (q (w 0x14a42cf855a8813 0x12646a3455b86fa 0x14743fb837d0642 0x126641483e1047a) (w 0x39d46bb836d0749 0x1604474849915f6 0x13c44664499905e 0x1fdc44b85cd0932)))) (q (q (q (w 0xbc1f088290a3a 0x319c28d83a48933 0x23a42df8e750c3e 0x20bc2bb838d1956) (w 0x19ca278c8290bce 0x13c446a85050932 0xd41d3402f805e 0xabc1348a5b0fca)) (q (w 0x37aa24ccc670b02 0x14740ea88a9098e 0xf840d48499005e 0x247224cc02f014e) (w 0x14743fb83e102d2 0x146e2638d0c89e3 0xbc28e81d51152 0x19cc09f84f08ad3))) (q (q (w 0x2d8c030856914b6 0x141424c84370fae 0x29c2f3851d0fee 0x126641483e1005e) (w 0xabc1348cbf1999 0x207460b876289e3 0x11b411e88cd06c2 0x22a426386731ade)) (q (w 0x1264278886103aa 0x1fdc0d4850501ae 0xf8401780a70a3a 0x3f419944999052) (w 0x1a840dd80230bda 0x20743b186ff0daa 0x8f4466836102e2 0x131c3398d6f08da))))))) (q (q (q (q (q (q (w 0x21840ea80a91152 0x1fdc282889711b6 0xf8401780a70a3a 0x2df43e840fd9052) (w 0xbc053849901fa 0x22a426385c28667 0x29c28e896503aa 0x2c8c3bd43e1805e)) (q (w 0x3f44548057098e 0xbc28e81d50ad2 0xc241f088d50666 0xd9456d88fa805f) (w 0x1d5c19140fd80be 0x3ac2184c6af0d72 0xcce271873f0eae 0x19456a8dd910c1))) (q (q (w 0xc5c230802119d6 0x1ed45ff8dd10c1e 0x104c3948ae514e6 0x144c19183ef07e6) (w 0x1a842718441112e 0x376442440658666 0x110c56a823710c2 0x19b418b860f08c2)) (q (w 0xfbc1fc88d51b12 0x240c4908ae511c2 0x1943a6874b12ae 0x138c22083330d42) (w 0x32405c877a80cb 0x2fa406d86d88173 0x25dc23085010082 0x110437b86f912ae)))) (q (q (q (w 0x2fa44438ae48193 0x2fa2199c6b10e6e 0x33ac17389a50612 0x26f44ab894b1cae) (w 0x38406489970666 0x23d4489848f0952 0x138c220814318e2 0x236c43081d50193)) (q (w 0x1fdc01788c3112e 0x22fc61787328667 0xc24032810687c3 0x244c07080d7091e) (w 0x19601788c309c6 0x11cc45f8c2f0e7d 0x244c25480650776 0x236c0a18c7111ea))) (q (q (w 0x230c2718441112e 0x49c3fb43ef805e 0x392a221c3ef0827 0x2cc6f0447380e6) (w 0x138c4a388768933 0x13c601788c311be 0xa4c30180670105 0x103c183824717be)) (q (w 0x1d2c15a882f0a26 0xbc46188ef1206 0x1d2c6b087d7026e 0x15406f88ef1206) (w 0xbc46188df09c6 0xbc09b88c28107 0x13c404180b31bc2 0xbc46184e310ee))))) (q (q (q (q (w 0x1dec05b8d388107 0x147615a878689e3 0x13c22b4c2b51b3d 0x1f5a278c5690a3a) (w 0x1d2c3a180c3196a 0x39473488ef1206 0x138c15a84f101ae 0x52401788c311be)) (q (w 0x20e43b80830fee 0x21dc041882f1711 0x1a04417824889e3 0x376427289168493) (w 0x1ac435789bd1206 0x233405980df0202 0x4cc3fb82b51342 0x21dc04184f10492))) (q (q (w 0x92601788c31092 0x1a04124865900a9 0x344a041c8770106 0x38da124c055055e) (w 0x32425480fd00ca 0x50c489844318e2 0x225c46d87f703aa 0x9cc01788c30882)) (q (w 0x161c42480830492 0x230c2718587024e 0x195c3534065805e 0xec40dd80c98046) (w 0x1d8c47986ff0daa 0x3a1405980b5015a 0x3f60b88441105a 0x32605980ad0191)))) (q (q (q (w 0x11ac35483a311e9 0x281a124c6970d1a 0x1b843568e730746 0x274c22f84a31032) (w 0x924131827f0dd6 0x6ec47081950192 0x1b3439b878114f6 0xd8c0b884410dee)) (q (w 0x32611e80fd06ca 0x386c251831d1c4d 0x26f46ec845f04c2 0x23cc67c85a512ae) (w 0x8c2aa424982e2 0x1b4c3a98a368047 0x924056845b0046 0x26f44798cf90b4a))) (q (q (w 0xd8c0b884410192 0x8e11e80fd06ca 0x8c0cb83810aad 0x15dc46a80238a56) (w 0x230c44b88db119a 0x19446f823d005e 0x152064c8490106 0x20c196868718da)) (q (w 0x32207ec02f00ca 0xcca064c0fd0b02 0x260c42485311b46 0x324041832d0d0e) (w 0x233207ec065005e 0x225c46d80fd0046 0x212446f823d1186 0xcb4343898310c2)))))) (q (q (q (q (q (w 0x32401780650106 0x1fdc0ea83ee8047 0x19419686871306 0x212404180c9005e) (w 0xaec31840238046 0xcb434380c90046 0x2dfc01780650106 0x1960728e688047)) (q (w 0x20e06586231631 0x33f2064c38d1c1d 0x35dc1378643089a 0x20bc60f821903d6) (w 0x32e0d083950a5a 0x19207ec0f51ca1 0x33408781150106 0x9b4239408381fa))) (q (q (w 0x394406681111a32 0x47c0bc40cd81ea 0x1941348acb1b5e 0x19604180cd0212) (w 0x8c45b80ed0581 0x20e06280651152 0xa92066c0eb1ae9 0x264402680fd84d2)) (q (w 0x22a401188b701d6 0x47e07a8e5100ca 0x47c05c8e511951 0x22a401188b701ea) (w 0xbc533406580ca 0x2e639c85871502 0xa542e68b631985 0x212405c887702a6)))) (q (q (q (w 0x230c03281330106 0x2c4446a8cbf005e 0x1ce42c388df058a 0x106c5e287d68107) (w 0x1942c388df0106 0x2a0439c802f1186 0x20e1c583ac80cb 0xa4417281691715)) (q (w 0x10205cc5a1051e 0xca445f805d008e 0xf8456c40478162 0x84410a804708be) (w 0x1b844d28c1d1c3e 0x138422081430776 0x138c629404789b6 0x50c4ab874d023f))) (q (q (w 0x2efc670874c8423 0x50c108845d07a2 0x214c2c980230882 0xa242f5421190a2) (w 0x1bfc35c8be50082 0x117c0a1884d10b6 0x21440118bc90882 0x47a10ac8530b26)) (q (w 0x8c0a182150eae 0x47e42888530b26 0x1d4c0208de518a5 0x47c3d487a70d72) (w 0x216c22f80ab0162 0x8c2208143109a 0x84442888530b26 0xeec19481008163))))) (q (q (q (q (w 0x11c27084db08e2 0x2f940208c531792 0x1bfc35c874d0f4e 0x2c4399895713a6) (w 0x21442c980230422 0x214c0a1884d10b6 0x4044d58106808f 0xbc42d6830c8163)) (q (w 0x2a4c4a9411f8462 0x22cc27084db0776 0x8561c988508423 0x1252124c4e3080d) (w 0xd22136c52b1616 0x18a433f885f047a 0x218414acb7f1062 0x214c44587df07d6))) (q (q (w 0xb064cf884b0726 0x24847188ce512d9 0xc7c18d890516ae 0x1cc44f787810efe) (w 0x18e2186c4410c6a 0xcce174831b1a42 0x172c2bb8b790ac5 0x216429c87310a52)) (q (w 0x1c9c36a875d0f0a 0xbc43d487a30f4a 0x18d42d08a8d02da 0x54e0a98a1282db) (w 0x222c1b1c3490fbd 0x8f4428839310a6 0x1a1c697439380aa 0xe4c32385e7072b)))) (q (q (q (w 0xe4e02a832d10b2 0xc321d1c39118c1 0x1364429891914c2 0x213442d85211826) (w 0x128411e80550b42 0x324c0c98c50861b 0xeec55d8ed50652 0x53c3e0841500c2)) (q (w 0x2154230830d0266 0x184417482f102e6 0x14f462c875b0c16 0x213442d85371572) (w 0x255c3ef840f047a 0x241440685a11c42 0x33a20b9c8f300aa 0x12ac02341938aee))) (q (q (w 0xd8c42943d188b2 0x8f40b983610326 0x26ba0b9c055081e 0x1c8c20e813f06a2) (w 0x129c25786e10d46 0x1bdc426885b0956 0x5cc3c0873107e6 0x15442c83930fbe)) (q (w 0x3841444351847a 0x25bc389845f0372 0x1e8c36f86dd0882 0xccc5198ec710a6) (w 0x213442d8c1302da 0xe4c11e80550b42 0x13644d641b990b2 0x11c6298cd3071a)))))))) (q (q (q (q (q (q (q (w 0xd440dc88550286 0x1d343c087310b96 0x1f7c0b986cd0e6e 0x15dc22c823d00aa) (w 0x1e7a023c8590726 0x117439b89d3077e 0xd8406b844118b2 0xebc665885306fa)) (q (w 0x2b5c1d180c9075a 0x2154255841b0f82 0x1ffc20780471116 0x21641c9857700aa) (w 0x12ac09e8abe808f 0x168411e888b10aa 0x50c5df40c980aa 0x168411e8b3e82e7))) (q (q (w 0x110471641b980aa 0x304c4cb88531daa 0x216c19d82e905e2 0xc32144c23d109a) (w 0x10dc31a816d0666 0xa24099813f0f82 0x1f7c0b988550372 0x240c49087530192)) (q (w 0x1e2c3bf87890dfe 0x8f41c980470bf2 0x11e42c80550b42 0x11e023899f1095) (w 0x288c6fd80570345 0x6542a940578226 0xd1c37040c98ba2 0x166c50b889107ee)))) (q (q (q (w 0x2eac43f8e030356 0x213442d863502da 0x11c2a585a10bce 0x1a74452823d00aa) (w 0x8f402380550b42 0x5b62558214808f 0x11e4cf80471095 0x5ce42f858110ae)) (q (w 0x215c42c856d0581 0x20c4023823d1402 0x1544cf884b16fe 0x6e64cf884b026a) (w 0x1f7c0dc8b5b10a1 0x1544cf884b1116 0x6e44cf899c8373 0x217c2c382948373))) (q (q (w 0x267c42580550372 0x249a0dcc88b0fbe 0x222c3ef882b01ae 0x212c19081b910a6) (w 0x34d42dd8831133e 0x147c20184bb0f82 0x6e4429867f0986 0x214c4418af2842b)) (q (w 0x25344cf884b0372 0x15431a84d90642 0x20c46be899f1096 0x10d433f82150b76) (w 0x267c60c884a842b 0x304c5bf821510be 0x6e4429821510be 0x4f42758a5e8373))))) (q (q (q (q (w 0x21540b68054842b 0xc8410a416d8372 0x6e442a82158c6a 0x1540b6899f1096) (w 0x5ce2c3817282db 0xffc217867d1a69 0xebc1d587c112f2 0xf44428805b00c2)) (q (w 0x1540b6899f1096 0xa260b981b910aa 0x63e232818f1375 0x187c6ce802b144d) (w 0xa5435e8468852b 0x25e459283af009e 0x6a40238857031e 0x267c42583d110a2))) (q (q (w 0x6e442a805502da 0x1a1c6d3404f82e6 0x13c4d188508583 0x212c02a83d1008e) (w 0x5b40dc8855133e 0x267c160404790be 0x20c40dc80550c8e 0x13e5738047808e)) (q (w 0xfe42c8826717c5 0xba418f80db0e9a 0x297c656850f12ba 0x50c4a4811f165e) (w 0x2fd208fc4e30c6a 0x24844cb8e311c5a 0x1d2c37f89051206 0xb0631a87570e9a)))) (q (q (q (w 0x2fd44d28c250f6d 0x8c462e8e30861b 0x27344cb434785e2 0x285c18688ed06a3) (w 0x129416089f70dc2 0x242c426885b023e 0x50c31a834709c6 0x267c42581b910aa)) (q (w 0x2734124411f80aa 0x1d4c19142c1932e 0x1e621b1c6f50dfa 0x41c05384671a66) (w 0x300455b86e700be 0xfb4184804106c6 0x111c22482c1061a 0x242c1a3811f087e))) (q (q (w 0x213442d863509c6 0x11c2f388530286 0x13c41883d110a2 0x21540b6899f1096) (w 0x63a08fc0550372 0x10fc1b88d1b0dca 0x138c4818143145a 0x47c42b857d10a6)) (q (w 0x20c41e88851008e 0x5b44cf884b009e 0xb060dc885500aa 0x2c941b88979031d) (w 0x215c2be82c106fa 0xf444288047023e 0x267c425804f1062 0x5b40dc885500aa)))))) (q (q (q (q (q (w 0x29c2508d6e808f 0x1abc3a581070a1e 0x215c2718143008e 0x20c41e88851023e) (w 0x1544cf884b009e 0x5b442981b910aa 0x11c1b88288808f 0xf44428811f10ae)) (q (w 0x212c02a804f1062 0x5b40dc8855133e 0x13e3438d44808f 0x5cc02381270fbd) (w 0x15468f883080ab 0x221a023c0470fbe 0xf54325401d803a 0x7202ac4ad0a1a))) (q (q (w 0x4dc47e80df14b2 0x12ac551401d89ca 0x5b62528778823f 0x2ab20b9c2fb008d) (w 0x3a7460d41b987ae 0x23b433783fb134a 0x255c2f485708513 0xb06255845f1532)) (q (w 0x2ba217dc9890345 0xc1c023430994fa 0x1e1c05b81a2860f 0x5246cf8c7302b6) (w 0x288c0d1430d8596 0x367c639830d01ca 0xe9a165c2cb0292 0x1d4c74283610cd2)))) (q (q (q (w 0x19c43d787b511e6 0x16409b84eb02d2 0xcf40d38b99009a 0x2ecc5a582a5062e) (w 0x2df44608c6d04d2 0x160446586350b16 0x15dc4698c8511be 0x16644a82bf0c5e)) (q (w 0x3b7c45a80f10525 0x29c06988a70956 0x230402c8c1101ae 0x22545be88df0fea) (w 0x22a202cc2cb190a 0x11a149c8b70046 0x321c5e6405980b2 0x101423242bf8956))) (q (q (w 0xd8421f82bf114e 0x14ac40e891b0f1a 0x235c58888d3067e 0x1b4437189210c6a) (w 0x1d4c4e986e90ebe 0x32fc46581710dd6 0x12ac22f42bf908e 0x237c15a82be861b)) (q (w 0x2d044608e130cf2 0xafe02c82cb0fea 0x269219ecbd10dd5 0x16b419e84a504da) (w 0xcfc40e8cf90372 0x232c0b88b1111a6 0x235c15f8261197e 0x19e446f86351126))))) (q (q (q (q (w 0x230470982b5108e 0x16416587f51682 0x1d7c371892113ba 0x9b635087a90dd2) (w 0x207448d81b917b5 0x234c67988cb02e2 0x2a44538b111326 0x6e646f80a70166)) (q (w 0xafe06880bf0345 0x1d7c3d481b904d9 0x18d437486a10da2 0xad4423867911be) (w 0x16416587f51c26 0x343459183ca84db 0xcf60e58c6f0c8a 0xe4e068837314a9))) (q (q (w 0x2d8419e86db0346 0x32fc29781670896 0x344494433d9622 0x50438d8bec877f) (w 0x1546e089a50dba 0x1e941248c430a1e 0x1d843af89210ea6 0xd841f6881d0eb2)) (q (w 0x119c23484a11b7e 0x138c31a889311ae 0x23cc1b0881c87a3 0x245c637873708ca) (w 0x97c31280df0396 0x234c1e880a71bb2 0x5c41428b110a5e 0x237c4238cbf1196)))) (q (q (q (w 0x22d427182cb0fea 0x17c11641cb867a 0x15412485ad0206 0x246c40e85390372) (w 0x241438a874b0f6a 0x29cc35c86d511e6 0x11d439f87371206 0x138c0e5843f01be)) (q (w 0x5c4295833d116a 0x18d446b8cbf1196 0xb2c3fa884711be 0x9b44538b1111a6) (w 0x230470982b50cf2 0x2f3a02ac0591682 0x185418689570e9a 0x2cc65f88cb1bb2))) (q (q (w 0xad413680550956 0x237c46087f5108e 0xb2c5a08e130cf2 0x204202acb7f00b2) (w 0xc460540598166 0x161c1b88d1b144e 0x40e376864a8063 0x250202ac89500a9)) (q (w 0x13ac5cd41b98166 0x255c3a6811e8397 0x10c01f411f923e 0x297c17982eb042e) (w 0x36d465680ad016a 0x47c0958635165e 0xfe255844109c6 0x138c656860d14bd))))))) (q (q (q (q (q (q (w 0x4ae1ec87728087 0x128432488f108d9 0x2da406681a2845b 0xe2c1d2426d9942) (w 0xe661f8038861b 0x183c3068dd91dd9 0x2e545db8abb17fe 0x37426f84eb1ab2)) (q (w 0x2bba1c5c1370202 0x68c138800508a6 0x3b4066829d0f0e 0xa761558046800b) (w 0x68a155c2ab01f9 0x149a1e8c0f101de 0x2cca1f0c5250926 0xe921f5c1a50abe))) (q (q (w 0x3c40778ad306b6 0x641ac83a487df 0xfbc42e8b97002a 0x21745cb43f391d2) (w 0x521fbc0ef15fe 0x7a607881e9124e 0x2fba1fdc4f91a15 0x308c02343ff8aea)) (q (w 0x7de0fb82828807 0x2e7a032c0650fed 0x248458744059ab2 0x107631a8b16882b) (w 0x10fe48f84150e51 0x34b2221c75314b9 0x39cc0d8444985ce 0x327c1ac41b1932e)))) (q (q (q (w 0x14b406584b10526 0x151401a80a30ada 0x334c6a285fb0a86 0x11a051c56d0a5a) (w 0x1f9a065c097079a 0x32c051445d8686 0x32e24d86448147 0x295c1bc83e719b1)) (q (w 0x68c2b6852d0b82 0x13a1bcc52d0db6 0x13e051832d0a0a 0x1d32051c5c70f05) (w 0x229a1f3c50f0e32 0x11863fa88df1c3a 0x14d2235c6b9176d 0xac68e82a9047a))) (q (q (w 0x13c2b68375160e 0x8cc15444718a5a 0x11c40d18c9f0b96 0x15b4258804f19a6) (w 0x61404f44718a5a 0x27e2b684710572 0x2584110829b090d 0x27c45a8185997e)) (q (w 0x14b46698097003e 0x27e6d1804f0ada 0x25c04f8d850075 0x4c4027856d0a5a) (w 0x114c67e403b809e 0x14b41028c0304e2 0xa6c242404f8ada 0x25841c68451013f))))) (q (q (q (q (w 0x2cc48f4221997e 0x219c226803088e3 0x2c3c3d7895708e2 0x21dc5d6822110d2) (w 0x368c09881a10fc2 0x11c4d485dd1b0a 0x14b466985cb012e 0xe52018c03b0ada)) (q (w 0x25c07a801f0a0a 0x88609387e08343 0x334a0d0c56d0342 0x684434852d030a) (w 0xc601d856d0062 0x2caa01dc2b5197d 0xc60188185856a 0x80c0c5802b1a39))) (q (q (w 0x15b43ec809719b2 0x11ce33b8ac48343 0x12560d0837507a1 0x130e2b6852d17f5) (w 0x13c0ed8b091705 0x15b429685450f06 0x4d461944f1812e 0x374c6cc84d90a1b)) (q (w 0x230443587eb047a 0x76c584451d907a 0x147433b80a30b7e 0x351424384f107ca) (w 0x68424a84c30b96 0x25c2b6852d024e 0x2320d0c031030a 0x2c1f5c3eb029e)))) (q (q (q (w 0x10341bc862508ae 0x9ac66e8297078e 0x2c242ed85e31256 0x28c0ed81df03fa) (w 0x2cac296867707d2 0x351404b856d024e 0x22ac00f86868017 0x2e1f2800a8147)) (q (w 0x178c495840d07d5 0x80401a81db0bb6 0x2c3d085450f06 0x49c6a2852d0146) (w 0x2e04b81850ada 0x15b429687bb1495 0x3364101818b0056 0x22aa0fec7d9012e))) (q (q (w 0x9e2100c01f0cee 0x167c190854502d2 0x126c29081331516 0x2cc22a84b719fa) (w 0xe6444d8c2106b6 0xdc41b683750712 0x20ec3f482ef047a 0x59c2968869116a)) (q (w 0x25c023856d024e 0x9ae017863503fa 0x1f743dc8b5f04b9 0x126212ec2ef1412) (w 0x9743f0886709ea 0x126c2908133029e 0x6425b845519fa 0xdd41c4839906b6)))))) (q (q (q (q (q (w 0x59c296837106da 0x28c017826b008e 0x158c2b081a5052e 0x2cac10081fd0016) (w 0x15b429681271a8a 0x230a005c185012e 0x1c45540a3805e 0xc40d0800a83fb)) (q (w 0x6861778a088017 0x13c56980cb18ed 0x16e42a18545006a 0x13e296856d03be) (w 0x16dc1378a2b1ba5 0x15ac027878303d6 0x14b42b68c1f012e 0x13e5fc88170262))) (q (q (w 0xbbc0278a091155 0x49c5fc87eb10d6 0x61400581310146 0xc404b80470ada) (w 0x24cc287400b9b0a 0x13e5ad88ac8063 0x8b204bca8708f1 0x23cc55482f5014e)) (q (w 0x2c8c0e340cb82e2 0x10cc29341319a1a 0x77e15d8a44830b 0x8dc67f85790fb9) (w 0x1eb45a142018916 0x2c42116ca230eaa 0x1fb2100c20103be 0x80600582010af2)))) (q (q (q (w 0x22b212ec4370745 0x4c41c88cf71412 0x13a135c2ef098e 0x2bfc0e3404f88de) (w 0x10dc1c683a318ce 0x13c456826f8aee 0x201a027c26b113e 0x1f3213cc13f00c2)) (q (w 0x2cc1778279009e 0x2ef441f826b113e 0x13c158886c809f 0x16c70a8e3284d7) (w 0x2cc57e8361075e 0x10dc137886902e2 0x15dc15888710f86 0xbd435886cd14ca))) (q (q (w 0x2cc2a581711df6 0x9e6158883284df 0x168402782eb04de 0x804005823704d6) (w 0x9bc41b827884df 0x2c11b826b009e 0x15dc12e426f8402 0x29943e18081038e)) (q (w 0x20dc17280cb0d9a 0x2c8c13581710b42 0x13c1378867098e 0x20600582370402) (w 0x23cc17a8dcf14ed 0x53c3e18a650d9a 0x13c43384c70102 0x9ac0b8826f0b42))))) (q (q (q (q (w 0xac400582370402 0x2045a088328103 0x80411b800b009e 0x13c4b28046809f) (w 0x276c3668df6809f 0x13c49f802e8103 0x148465183a4809f 0x1f54250814f086e)) (q (w 0x1adc4e981c908be 0x1b8c37583611206 0x1fd474382830aca 0x232c0b884410af2) (w 0x21d41778577114e 0x24fc01780470562 0x25ac63383ee8393 0x7041e7861f0856))) (q (q (w 0x22d41c68cab11d2 0x59c2a585770392 0x26f42854167908e 0x2dd443a41c982e2) (w 0x1ebc22588b51682 0x2d0443a82ef0392 0x131c57b4201898e 0x79a100c8470402)) (q (w 0xf0a12ec1c90942 0x2d0443a87f50dee 0x24fc01781670402 0x722100c8cb008e) (w 0x21d41778201098e 0x24fc01781671682 0x259442388cb008e 0x13e11b800b009e)))) (q (q (q (w 0x21d20b3c2e51411 0x79c3a6420180aa 0x139417784ab146a 0x9be1e882fa84d7) (w 0x112c269822b1a06 0x103c2e5897484f3 0xa6c63384d90ace 0x187c242826f0902)) (q (w 0x15dc1c68aff0382 0x11c230801f116a 0x21d415d87f50286 0x102c62d42b1856a) (w 0x2f5c6e28ddb0926 0xbee2258d03071a 0x112c17d83d112d5 0xde630f84b085f7))) (q (q (w 0x22d41c4c19b0729 0xad43fa82b105f6 0x23044b28b110576 0x1fda158c04f0016) (w 0x77c3f48cff003e 0xe2441d42fb8fda 0xaec02782370fba 0xd121ccc2af056a)) (q (w 0x143c28984a1081e 0x4c41bc8466868b 0xe2445b889b09a6 0x15dc15a82bb19fe) (w 0xabc02380b3014e 0x10434b821086f3 0x1be437e89770ea6 0x66c46682ef170e))))))))) (q (q (q (q (q (q (q (q (w 0xaec1bc88c7115a 0x11c05480af0286 0x66c44b4379855e 0x11c442887d19fe) (w 0xe8c20782348787 0x134450c8d76846b 0x16c11a8131097e 0x5c43628c950fae)) (q (w 0x66c2bb88cd0526 0x66e15782bb008e 0x25dc3a980b10421 0x231c5c386f90dfa) (w 0x11c0cd8cff05de 0xaec15783c30286 0x14ec1c583668337 0xbd46ec85a30c26))) (q (q (w 0x1bdc49089bd11e6 0xce211ac1590dea 0x40411a83679812 0x281c1768159047a) (w 0x8d664a805f0286 0x171419c826305a1 0x26f436886fd1bb2 0x8f435886b50d6e)) (q (w 0xb4602e805f140e 0x26f436886f70969 0x1a4c131827f0dd2 0xbb4173823d15ba) (w 0x1bfc1b34339940e 0xce438182350eae 0x17c02e82d10202 0xbb40ac823d192a)))) (q (q (q (w 0x372c4568143140e 0x2c1e183790336 0xaec158804f046e 0x66e1cc82af008e) (w 0x13c0cd838907f9 0xbec15782b50576 0xaec158800b0732 0xada0cdc2af008e)) (q (w 0x8f40b886f70d9a 0xade2698c4c846b 0xb462bb838d0381 0x15dc1c68bfd12d5) (w 0x1fdc13c82d10c3e 0x1fb40ef8cff047a 0xac411b800b0fba 0x66c15780470576))) (q (q (w 0x25ac06b840885f7 0x2c11e82d10c3e 0xbec0a182b10336 0x103c3ab8a5c8673) (w 0xf442808c670d72 0x15dc1c6896b01ae 0x20e4168861f0286 0x11c11b800b0672)) (q (w 0xce617d819b055e 0x4dc2078c570a01 0x9bc06b84d918ce 0xb4430f896b0902) (w 0x219c2bb838d15fe 0xabc02382b50016 0x10f2137c2fb0336 0xd7c03784011b2a))))) (q (q (q (q (w 0x34740c98aff0902 0x187c2bb838d16c2 0xd9c2948b3086cf 0x2cc44f817105a2) (w 0x20e444f823511e6 0x2c2a583390166 0xabc023804f046e 0xac40cd846f02b2)) (q (w 0x9e417d826f0286 0x13c1ca419b8336 0x11a0cdc2b50336 0x11fc023426f9396) (w 0xb9c18d865a85a3 0x33fc45b42fb84c2 0x1b40e3433990d2 0x2c0408a8cc701ca))) (q (q (w 0xe26063814706f3 0x2cc39482c10829 0x18d4271844108e2 0x66e0cd8b108583) (w 0x21ac1c5c1350fd5 0x2cc21cac2bb056a 0x8d4294836711e6 0x9e42bb838d0382)) (q (w 0x230c00f88ab072a 0x11c435817119fe 0x2c4415d82af056a 0x66c45c88bd107a) (w 0x152c11b804f0562 0x319c3cb401f8016 0x2dbc3e58c650872 0xbbc14189bd0dee)))) (q (q (q (w 0x2e4c1c680a315fe 0x13e0b885730166 0x13e02785790fd5 0x1fac0cdc25d1635) (w 0x18a426482ef024e 0x13c44e8d650bce 0x7c2b9800b1172 0x2cc4c58b6e809f)) (q (w 0x1fac0d084c88383 0x179c0938a111726 0x13c455801f0ae6 0x13c44a886a809f) (w 0x8dc41e404f803e 0x15cc344404f809e 0x13e00f804f008e 0x13e0278bf9003d))) (q (q (w 0x3224250859f12d1 0x1a8437b87a9141e 0xbbc31a8435137a 0x9e609a8b02846f) (w 0x3b6c29342b18166 0x242c0b6436787c2 0x2c3c12483230a1e 0x1e74490863509c6)) (q (w 0x21a20b6c7a70ea6 0x92670e80b3087e 0x27e0278121013d 0x265c5ff86df1031) (w 0x1bf43ab8e5708be 0x1ae44de89571242 0x98435886af0d6e 0xc4c083860f0c2a)))))) (q (q (q (q (q (w 0x64a083c1430166 0x2eb42fe875506de 0x114466982050432 0x1a0402785730c3e) (w 0xe3457f801f1a5e 0x18bc04f85668327 0x2d843aa8c670bfa 0x15cc1c68aff0326)) (q (w 0x27e00f8d2f0d02 0x19d443b871710cd 0x1a0404f8869009e 0x2a3a0c9c01f1a5e) (w 0xefc686861f0432 0x1f0c3578aa4840b 0x6941c88c650792 0x85c1fc85908433))) (q (q (w 0x10c04b8dc105d6 0x2c8c250864f1292 0x4dc0b682190eaa 0x20cc023820501be) (w 0x64c3178c2d055e 0x152c04f886909c6 0x218c02785730bce 0x18d4005886d10e2)) (q (w 0x34bc340867510ee 0x77c6d44097803e 0x13a04bc01f012e 0x2734476409f879a) (w 0xa4a0c9c95102db 0x27c04b4205879a 0x30ec21c87d6813f 0x2124083805b00c2)))) (q (q (q (w 0x27c46688970826 0x19d402785730016 0x11bc0ac801f1a5e 0x25c4b2804716fe) (w 0x19d402782051702 0x11c04b801f1a5e 0x2dc4180400b92ca 0x11bc1c68c4707fe)) (q (w 0xae40938d2f009e 0x27e00f85730c5e 0x13c083c3cd116d 0x11c04b8d2f0cea) (w 0x2c04f801f12ca 0xeb40538ac2813f 0x1abc3a585fd068a 0x6941c883c90ace))) (q (q (w 0x7c2b9800b1a5e 0x27c04b814309c6 0x28841a241a5809e 0x2c1e486af0e96) (w 0x50c271801f0ae6 0x816027809f012e 0x6405f84970149 0x1d5a052c44f0846)) (q (w 0xeb402d83450446 0x138c04b8143014a 0xdcc1b58359013e 0x49c0d282b90602) (w 0x58c317829b052e 0x13c10281211a5e 0x2fc005801f0ae6 0x484180837306b2))))) (q (q (q (q (w 0x34bc0d2820502c6 0x2c31782b9024e 0x2e027801f0ae6 0x2c04fc3cd0fed) (w 0x15cc4b28047024e 0x7c6978675009e 0x247c011400b812e 0x269c233401f800e)) (q (w 0x136c1ce404f858a 0x8ac06881c6812f 0x12ac10a40a5856e 0x58e4db8a328243) (w 0x22720d2c2851d49 0x168408141fd83fa 0x1134570420582e2 0x86659e8b50842f))) (q (q (w 0x11a111c0c71071 0x271c6334297818a 0xb1600789948537 0x2ea406a8179134d) (w 0x5e600a884e81ab 0xc062658ec10976 0x6120bcc01902f1 0x278c0bc4185829e)) (q (w 0xc8e0a781851626 0xb1217fc2ff008d 0x174c3fe42c5802a 0x130426a8178868b) (w 0xe461738a8286df 0xe5625e84cf02f1 0x8da1ccce1d1135 0x10ac0bc439d8cfe)))) (q (q (q (w 0xf0e271889c8747 0x2f02161c2c3008d 0xf2646e83c79246 0x325c022820b0331) (w 0x17e41e9831c8417 0x1724678431d8be6 0x2a144f9821d03b6 0x285a0edc43518d2)) (q (w 0x33e42f9871103de 0x1d743c28c411bfa 0x1e8c3d28c791242 0x14ac519892f0f3a) (w 0x18d42d085cd114a 0x7d633b81f483df 0x8761908c8f1ad5 0xbbc10e43cf9196))) (q (q (w 0x5e46de808287a7 0x1e7420b8cb08107 0x17342d0869b125e 0x28ca1f0c6350a56) (w 0x1b5a1f4c9051daa 0xf8425685070be2 0x18d429588dd067e 0x2a542d743e18b42)) (q (w 0xfae31a84ab0882 0x1cd21f0c5cd07c1 0xfbe11c85a502ee 0x1ce4764800913fd) (w 0x160400584690bc2 0x2ee06380bb06e2 0xfe623788390ff6 0x34320c2c4cb0309))))))) (q (q (q (q (q (q (w 0x13e473d440989a6 0x245429385230856 0x362424880308817 0x35ac09682d30dbe) (w 0x8bc11c86ff0d82 0x13ac66087f90f6e 0x10360a185cd0642 0x20cc06b8843106a)) (q (w 0x211c33b883d0cf2 0x212400588410cea 0x104c07687dc8827 0xb6e16d86448827) (w 0xf220ac37708c9 0x29ac46e403d8782 0x2d0409b883c887b 0x1b409d87be887f))) (q (q (w 0x2d0441e80c3022a 0x250441d406d8266 0x35c0e380a7019a 0x1e40a98dfb022a) (w 0x20f444a88470a12 0x10f20a9c1331682 0x4ec3df815309d6 0x10fc3ee893100da)) (q (w 0x211c0058841065a 0x2d0441e84ab112a 0x54e275894880db 0x2c42085cd0c6a) (w 0x20f42558895108e 0x452036c06d1682 0x24c43df80c700f2 0xcb409b813b0fba)))) (q (q (q (w 0x1b441c8b41107a 0x2eec41f443f8266 0x1ebc4c98cf311e6 0x11b441d8361161e) (w 0x21042e68647189a 0x54a22ac8470016 0x21042e6883d0942 0x2d0421f86350016)) (q (w 0x20ea0a9c895108e 0x1ae451c833d003a 0x12943db87b1056a 0x1f4c4a488dd082e) (w 0x115406387dd09d6 0x173431a843f02a6 0x2104421806d1072 0x2d0441e86470016))) (q (q (w 0x28ca036c895108e 0x203a0a9c3e11246 0x1abc35c89dd0eae 0x12f401e433d8b9a) (w 0x1b46428848807b 0x10fe306894887c3 0x14e222ac9c907ed 0x35b222bc5a51d7a)) (q (w 0x170465d446981a2 0x113c30f83a5075e 0x25ca238c37108ca 0x124c3bb447f842e) (w 0x273a240cd03163a 0x120409a83210426 0x20cc07683d10fba 0x335426c8cdb0896))))) (q (q (q (q (w 0x21042e685e707c2 0x11a240c37d0016 0x20cc17780d381a6 0x122e0058840890f) (w 0x109a248c8470b9a 0x854419442789f6 0x125642484ab07c2 0x20e21bcc2bb06f1)) (q (w 0x35c3e84497892a 0x834671449987c2 0x254419d861504c2 0x1bf413e86c9094a) (w 0x1adc4de868f1206 0x50c17786b10d5e 0x2cec06b8b5c8937 0x1a7a258c3e11066))) (q (q (w 0x12ac062804705de 0x29c1f088331092 0x13ac0b640c58446 0x121c4198d6b0642) (w 0x212424a883907c2 0x11a062c0c50fba 0x12b4347416d95aa 0x2122111c6b10936)) (q (w 0x12841f08833042a 0x12560628497189a 0x125e31785411999 0x35449e846d0c46) (w 0x13e023897d009e 0x11b406a8497134d 0x32ba06ac4670c46 0x1294483446d8576)))) (q (q (q (w 0x286c25844978c6e 0x11c22084ab0e2e 0x211c13480b88937 0xfe441f862f0b0e) (w 0x21044be804f0942 0x126c41c80470016 0x9a40b3828e809f 0x11c02787dd055e)) (q (w 0x20cc1e683e11066 0x31424a883b07c2 0x4e42ce404f9092 0x31657c80468173) (w 0x11a05cc0b91081 0xa34023416782fa 0xa36148804682fb 0x11a148c8eb008d))) (q (q (w 0xabc023428f851e 0xc161828046855f 0x11a067c0cf008d 0x9a402340bd817a) (w 0x61e0c3804684d3 0xc520c5c2730315 0xa1c023431584e6 0xc461888046850f)) (q (w 0x11a187c30f008d 0x2b4402343f9955e 0x12c61398ab48937 0x11a25aca4f008d) (w 0x2d2c02344bd959a 0x132658c80468987 0x11a267cbb3008d 0x2f7c02344db9732)))))) (q (q (q (q (q (w 0x11ee23d804689e3 0x11a280c603008d 0x33d4023450997ba 0x14761398d9c8a17) (w 0x11a29acdb3008d 0x377c023453796ce 0xe161c280468a83 0x3a0a2aace4f008d)) (q (w 0x2404023455784e6 0x158674980468abf 0x11a2b1c2731d0d 0x624023456594f2) (w 0x159e63680468313 0x11a2b4cb45008d 0x238c023456b991a 0x15c613989f08adb))) (q (q (w 0x752060c0c1008d 0x2c1402341d584e6 0x3f607e80468ae7 0xa520c7c273031d) (w 0x1a24023427384e6 0x1960328046852b 0x11a136c26d008d 0xaac02342ad855a)) (q (w 0x126624c80468557 0x2282023c0d5008d 0x2dc0ad40d58016 0x288c6cf86990f22) (w 0x1734620415582aa 0x5ac141415b8a56 0x55615981548aeb 0xace25f84d102f1)))) (q (q (q (w 0x6de2e681c5036d 0x7162be8e6b1669 0x279a1fec32d07f9 0x5544554577815e) (w 0x35400388ae8af3 0x164e4138b868b23 0x10521d1c4210745 0x5dc13d44158896)) (q (w 0x1d3c148417785e6 0xa4600b845484f7 0x146c22ac3dd0345 0xa46148844b16c2) (w 0x381a04ec09d093d 0x356455d451b8c6a 0x3de05780f70dce 0x382a011c0070045))) (q (q (w 0x22ba2d6c36d0b6e 0xeba2dbc00b1d1e 0x21a22dcc57f1492 0x37d445b45798af2) (w 0x32922ddc2e505de 0x16fe03980c30576 0xc19c8bb91169 0x2dfc19688ad1076)) (q (w 0x22d44528ba08b83 0x9a42b488b7054a 0x17043a780030d32 0x22b42df800b115e) (w 0xc5c75b8c888b83 0x64415282a704d2 0x173431a88a5169e 0xf1c6fe42a78b42))))) (q (q (q (q (w 0x14142e08578878f 0xbbc14b85548af3 0x1a6415d888d10d2 0x19fc45b88b5047a) (w 0x5544348b470cee 0x16fc00588af1076 0x22d20aac5791b0a 0x12ac0a945799712)) (q (w 0x13ac5ea88688b7f 0x22bc2e68d1f1076 0x22d40aa88ab0016 0x4f415d832d196e) (w 0x41c2e0c1551156 0x226a083c1551156 0x12842558129008e 0x1d3c68f81551156))) (q (q (w 0x5544558107042a 0x11c2e088b6808f 0x21a44098578808f 0xff465f4107808e) (w 0x15e602388690253 0x22ac2bc8c751159 0x347c083883b02aa 0x22da083c00b115e)) (q (w 0x11c434810702ba 0x41e0638d1a808f 0x347c22580a10175 0x5562128ba48177) (w 0x181a05dc0bb020d 0x346a083c5250116 0xdc403a802904e6 0x1ac6b380148053)))) (q (q (q (w 0x113428e835d0b5a 0x11943528b230c3e 0x1ae2bf83710142 0x14741ae84230b09) (w 0xdc4050844f058a 0x108c18640758afe 0x70c4c7415d802a 0x150c21c85ff00fe)) (q (w 0xd7c1d583a5144e 0x1d468d80bf06b6 0x12fc0ae80bb0142 0xdc42bf806b09a2) (w 0x1d401485b880eb 0x15fc1b8806b097e 0x5740c483c48053 0x346c10b861f058a))) (q (q (w 0x15fc05080d31326 0xa61b880290182 0x1ae0ae842d1451 0x1d61c78c7d0755) (w 0xa7a05fc06702a9 0x164a060c9031242 0xf44267415585de 0x6262718c7a82bb)) (q (w 0x2c60588041143d 0x84200ec4ef0039 0x173414f41c38162 0x846481892109c6) (w 0x2e7a10bc1010d5e 0x29cc6ac87b5198a 0x30423a8cad0e96 0x30675f84e30b9a)))))))) (q (q (q (q (q (q (w 0x9fa139c0df0819 0x9f20d6c1ad1c36 0x129428740f781ee 0xb1623482b6853f) (w 0x364c1b880bf0765 0x257c3fc883f0426 0x211c41e84810b9a 0x2c4208b930522)) (q (w 0x352426c83e11066 0x20f2162c44b058a 0xb1616284950522 0x1a8438587a905c1) (w 0xe8c28f430d8c6a 0x26120fac67703ea 0x7d442488730426 0x20ec1f08833108e))) (q (q (w 0x342a0fac133058a 0x11fa0fac1f50cfe 0xcdc10984870866 0x1edc37f83210516) (w 0x2124162883b16ea 0x3a321d5c3e11066 0x124442383ab0272 0x148429186770cfe)) (q (w 0x7d61f0883303ea 0xeae5ba83211851 0x9ca0fac4c703e9 0x2c42088351086) (w 0x2d1c3ee83e11066 0x7d441e82c51076 0xece5c9884684e7 0x7d441e804f04e6)))) (q (q (q (w 0x48c173819884e7 0xc8400083c5845e 0x15b42e683ef0ff2 0xf844198843107e) (w 0x211c09880370d66 0x2c42082730cea 0x20f402784d3058a 0x1474232427383ea)) (q (w 0x9cc2c08371052a 0x20f402784d30812 0x134c0c741f583ea 0x63e2c08371052a) (w 0xb1428284fd03e9 0x9e41c083c484e7 0xfbc4af83210516 0xe8c29381330b9a))) (q (q (w 0xabc01e80a70fba 0x19dc262878f0006 0x20fc139883d1932 0x2c4208843031e) (w 0xb1441d83e11066 0xecc2f381f509b2 0x1f740d08566831f 0x20ec1f08833168e)) (q (w 0x9ce0c78849058a 0x145c28c858108e1 0x63c027883d04e6 0x121c506428b83ea) (w 0x211c28b83c91776 0x12444b687af11e6 0x20f4139867f07c2 0x21240fa84d9009e))))) (q (q (q (q (w 0x63e0058841031e 0x63e0c7828b107d 0xa520fac21d0a65 0x7d4177821d8b02) (w 0x84c6a342739066 0x1b4139428b829e 0x9ce490812e80db 0x186c30e857b034d)) (q (w 0x167c19a82e50cc6 0x82418f8ec7045e 0x2b3c775817a858b 0x184c55b86c30166) (w 0x275c299817b8c22 0x8c41d85311086 0xece0b6818f1072 0x84c09983790fb9))) (q (q (w 0xcd419b8d2d014e 0x184c173831b04fa 0x5b416289d70766 0x1bfc41d85cd0a96) (w 0x1ebc4ab87b70d42 0x1ecc3c287b10ed2 0x21241f08833025e 0x1b40c788390046)) (q (w 0x1b1c07f8a4c858b 0x31455b817b0166 0x8bc09682e505a6 0xc846a381351ad6) (w 0x35c1e880ed0fba 0x20ec2e685e71086 0x1bfc0c788390046 0x1edc35086c10d72)))) (q (q (q (w 0x3fe09787af12ae 0x1544022c0450331 0x5ec10e412d949a 0x1ebc4ab87b70d42) (w 0x4bc3d88769025a 0x20e442185cd0a62 0x126a096c533031e 0x130c18881eb030e)) (q (w 0x368c3ee8449055e 0x63c41c87fb059e 0x20f470f853282f7 0xcd417286650cee) (w 0x4b4763822f0b3e 0x3fc162831702f6 0x1e143db86a10dfe 0xf84419812f0f66))) (q (q (w 0x1b6298806d1092 0x8e42f981f9171d 0x1edc37f85cd00da 0x20cc09787b30f0a) (w 0x19d44a2406d87c2 0x2d2424a883c81ff 0x13c5a4883c825b 0x1b6036884701fe)) (q (w 0x183c17288ff0621 0x20ca0bdc66d1c7a 0xc7c72c418787c2 0x1c941b683f68333) (w 0xe8c14d8219074a 0x14b43fd8cab12fe 0x122a0f5c38d0ade 0x13ac41e406d80da)))))) (q (q (q (w 0x7ae03681eb03f3 0x198429182e514e1 0x19bc42486330cee 0xf8441985cd1bfa) (w 0x1dfc490878b0dfe 0x8661f088330642 0x4b214dc22f0bed 0x104c24140ff81fe)) (q (w 0x3c2433b81f8825b 0xdd42b88286858b 0x15c2167c5430a8a 0x10ac1d782870056) (w 0xb3c6bf836d0a8e 0x1bfc14587dc859f 0x19346f387a90212 0xb94423859f1afe))) (q (q (w 0xe8a084c8490c6a 0xac16c83af093e 0xa1c2b881ff062a 0x2741af41ff8a92) (w 0x7fc1b683751cf6 0x16542418d490212 0x1a1c16786190c3e 0x3fc03684d9058a)) (w 0xf844198cbf0b02 0x9d9e12 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53330676514869),(1,16980385945),(2,1080982120418246809),(3,16979255381),(5,231),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,846835615589746799793427546137),(15,1531277205459083284),(17,8322211925),(18,4650222659586080175621638772194707298239266894),(20,16175112405),(22,1013427026496077977),(23,16913277052),(24,4058720597063177322528),(25,548888),(28,479174070493839378320782106385083955093524),(29,1876161),(30,9445872508401713111253),(31,309517049934625066598818816032),(32,10330568516987066195975),(33,3579082729298287919126),(34,32039153918680209994088487),(35,14362550358),(39,138549740183592),(42,1581168),(43,8855333472872239931528),(44,4612122914324513988633),(50,138546787024920),(53,1085495068176449671),(54,1031445272221958184),(56,139103657795686),(58,1044957173770649735),(59,9445818460808271995045),(64,5192923322689352590774260505673736),(65,72544109479557728331432071),(67,1062970472298815621),(73,693271812246240726328182636550),(74,12544200348019135275027),(75,1540284404982276118),(76,8338914727846705537171),(78,8449599695887181086760),(79,9297843613623650787352),(80,15369674915),(81,16912449632),(82,1139528917520007281),(88,1012719580152844824450391343129),(92,569503197567893701801565028369),(93,15369674905),(94,10000425012),(95,113812608000135),(96,168798831488416402769369662306957402570774),(98,12617556020),(100,13208377720165357707305),(101,1032506372676074090985997901865),(102,968375085693083783),(103,10000310324),(105,14295408692),(106,14227914836),(121,963853893275656326),(123,2157984204184902108055627590249609728241708569649328832518),(126,101166211055668),(127,8892362088803380559912),(129,309521886043794948979329105940),(131,5192893617573409751575610742939785),(133,6789122479188201341073),(139,103910358917173),(140,125907370049669),(142,562997787881906198),(143,4612122915425703165972),(144,68725986992193),(145,4169428086951623770150),(147,1900697),(148,125908444258390),(149,4132561619850535206916),(150,77681675232998031396667432),(151,1720437186975481921),(152,120960574341233),(169,2535581006945672002919285763260482),(170,309519165370242854677112946708),(171,549490835948273696),(172,876630),(173,108210888641608759284252750),(174,8855405535416093278260),(175,1616859344019447902),(177,1607853794032132188),(179,95119098552372),(182,12751913012),(185,869298643609600052),(187,4612194981816908029997),(188,131956026753228),(189,7748643116132403840877671530274841),(190,846777896962129972),(192,107599010140683813456879657),(193,19647332235236435579551764),(194,140752589529233),(195,11274813480),(196,37783101291041914176069664),(197,774711505958502453),(198,1026915284316102788),(199,14295564328),(201,37782510954681564624494617),(204,1720437186371264559),(205,527400239393970024122750935065),(208,562997786539630617),(209,131951194325124),(210,419248647384176214040378803629365930401798),(211,1035923583082487942),(213,4612194981816908365865),(214,419245490406791950403391823703690264518660),(216,122113314174702018944639008),(219,34155954874767764374192136),(220,28413151353713248545480726),(223,118211594469529),(224,210469453936931386624741416977),(225,3925312291963820732886496538083335138504343577),(226,9445872508951535845564),(227,80273342496881),(228,126038634221539773659914281),(229,3579082728198776291348),(232,122113314206249757130006560),(233,18611342099260499994968268333807779889),(234,9297843628468399939605),(235,12986944727638283509792),(236,1769972931565568044),(237,5192920853160968417173928217837772),(239,12415664152),(240,9445872500154502881364),(243,126035128835757662777286697),(244,123709488201863),(245,8523427207329189527592),(247,309519165886922851918522531905),(249,37480832969660160073408558),(250,567027317489322962143628722216),(251,11363685274753373151252),(252,123156577378344),(253,34155954888292308963631129),(254,1139533865390080096),(256,16107044928),(258,309521886228262389716424663060),(259,131957302001805),(261,170159960996672405284409139145213296836647),(263,108210667235642776568061984),(264,15237519568273341603862),(265,756683909819277361),(266,68725987049537),(267,279805582297411199889548951572),(268,913667759261309218778254204968),(270,1876020),(272,127556234248216),(273,3133424859191373293143475735843297000618663956),(277,16980287635),(278,68009161731797498180190272),(281,508967237542486057),(282,8437762201608271202782193664729120),(283,765124324423195948499841065013),(291,9445602261633315635345),(292,529896369865665727575628357657),(295,77378373745327715944513681),(296,1657386792527913008),(298,7748182557097831983063236356816940),(299,11363505130768278126597),(301,462804790350093481308189430282135533568004),(302,126038375570805974517588009),(306,30528513107957241534947333),(307,32038858743756181790359570),(308,1466420),(309,309515538777350548312283324457),(310,8855405530466277859380),(311,9334881247200346013720),(313,1860048775423967297),(316,3468280652822080593940),(317,104463873523764),(322,1387177408666705956),(324,4259612494375747470105333765986047986839797804),(325,96722367360696758942834713),(326,828760198978109492),(327,846777896961998900),(328,15101255893),(329,138552828133500),(330,1900596),(331,10268876852),(332,1139528367697231896),(333,13577312605486631624751),(334,12953526324),(335,12987070831177568575520),(339,55616122288507137643290689),(340,1139528367697362984),(341,106114013380660),(342,864775251162202164),(343,1515572),(344,3468370727563877064729),(345,131956228137166),(347,139102651064468),(350,5192923325414011229632063920906389),(351,131955690741894),(352,37783101264014818383667225),(353,12416524340),(355,10939588632),(357,1581209),(360,8412152194057900466201),(362,1135025313731870844),(363,1080969473349263401),(365,138555311210685),(366,1008885487811174433),(367,14698586308),(368,14020088513050473570349),(369,132506252460192),(378,15385071001762416369684),(379,37480611406061045989883948),(381,3726535069304258691113),(382,106115557081250),(383,103915527094324),(384,131956496638158),(385,9445872508950931685538),(386,106115557072948),(387,12953559092),(388,14094924823110016024646),(390,51343966918200530299349478621498015797),(391,139100905906228),(392,16980090932),(393,250079908047615781915729231880),(396,1783483730917580844),(398,61146779985817524549330004855967055916),(401,9445813953359683182737),(403,106115691282594),(404,15089819494548301324294),(405,12886237208),(408,1139534413736378530),(409,563009331411771440),(412,623986464415239727803475075113),(414,46691425526704804458858558907237285920),(415,1720442134777831503),(416,1860048775423967270),(417,14228332628),(418,309519166071417308204323258414),(419,37783433323410446352719904),(420,562997786539589657),(422,633883637574033570398586331237),(423,80273342496835),(424,1724914394565255200),(426,188022797295683),(428,887298196832829572),(429,896305396087570564),(430,950348591616016516),(431,124804368744580),(433,1445708812538994720),(435,77379554427031419408810008),(436,1459221259950268420),(439,139104328851662),(443,1031444175731146949),(445,1026937276964839556),(449,2535581006038903828712371236995137),(450,16979796020),(452,959367885968515185),(453,1008889885857685537),(456,19647332230744382502076436),(457,14430150789),(458,1139542661952872654),(459,1035945575865442438),(460,529902414494705247877689942041),(461,1072075721021279122924192833544),(462,93398411940832448747151413),(463,7708078290577981584557795260669972),(465,131956496613585),(469,562997786539687968),(472,15348082927576656674823),(474,1567320846489067604),(475,1711436585125814331),(476,34156213124710336557350944),(477,15053020595190753755202),(479,14295908485),(481,1008922871139590228),(483,4612194981816908103740),(484,4612194981816908365884),(485,986377388634980484),(486,68725986828341),(487,594280132240850509983488901145),(488,131955824976004),(489,4612194981814492110873),(494,1974497),(495,9298167940976609992911),(496,12953387048),(499,309514329740872973494287368224),(500,567611759503734255396903468784800263159852),(501,37783101291041913840508953),(503,34156213151735781605679149),(504,13209409044479287631951),(505,70125999540869944216666244),(506,13577312605487772336145),(507,1013428127349883027),(508,103366442385460),(509,9445818456959310586071),(510,117660697698390),(511,132506654629974),(513,14295769140),(514,479138177808791629520348145696749822427168),(515,210015110283311),(516,16980287621),(517,77379554481079563276517416),(522,8449599697538193727694),(524,106389051217826614702506001),(526,563009331411722265),(531,1085491220020125903),(532,37480722248663321169739820),(542,37783101291041914310328400),(543,4058720597063177494560),(545,235851754373145),(548,11363577191111498047513),(554,123704857116804),(555,111234309995293603084910637),(558,14227767320),(560,623994323171112632275012427829),(565,130880867070920388507861017),(566,97866803740807),(569,139103322202327),(571,31133566403653505653219348),(573,7859141735599918301236),(574,138553499058360),(580,188022595969046),(581,11275124776),(583,3468379716618840866835),(587,4612122919274396745760),(588,756686104748687383),(589,12617809972),(590,1000289707808124493122297569312),(600,475419754582110236312508629017),(602,139100570034228),(603,1017935026518900883),(604,16778936483),(606,828760199582089268),(609,101166815035444),(612,6789203547829985910836),(619,1860048775423770686),(621,106115489890356),(623,1585320401255964704),(628,77379554359468630516023458),(631,188022595969049),(632,106115489759284),(640,12751790132),(641,77379554481081215631360206),(644,869298094122106932),(645,1031425481684066356),(646,495447640419729433),(653,945823972746265076228533207084),(663,15436906723),(665,125905355997208),(666,14295531572),(667,6789122479187865673780),(670,13134644792563807584292),(671,1139536614907355324),(672,96217536315444),(682,101165137297460),(683,8264825944947502260245),(684,108207052178234428816678950),(685,586852192503846489082196140073),(686,140752924229656),(687,106114818711604),(688,684629065969598488),(689,8855121764102300934165),(690,139100570148916),(691,2097204),(692,16175079476),(693,117110337724468),(694,1139542662422634548),(697,7121244947754700259380),(698,11363464594522804396052),(699,11363433067675876794373),(701,118211594215559),(710,37783101313563211451580452),(712,1139537163924963430),(715,277331515939669825596911108140),(716,13134536697925339521029),(717,115154353777909426801123369),(718,4612194981814492069920),(727,4612194978517433884692),(728,62129588387888),(729,463924643528040470),(731,7895715423637666799657),(733,633896635039470614642577350709),(734,1720437186975424577),(735,2535581006945672002919285360599106),(743,13208377720165559361615),(751,18135842865286575351300104),(754,131407076245678),(762,279807093676109723846278717476),(770,999920077985456290),(779,1927607717301207090),(784,633901471333153050184327495877),(790,1441214007527940121),(802,138555311210682),(808,309521885785527021148983107625),(809,14020088505352482988085),(810,4612122915425703477313),(811,11806353092076122742801),(821,122113314206249757130063904),(834,132506252386497),(837,117112081981461),(839,15385147558008749203476),(840,29319919505397767626555414),(841,1751958533056086060),(842,1823994134176776196),(843,1842008532686258180),(848,3547445),(853,3252489),(859,3514649),(860,3547417),(861,1387141674538803220),(863,279807698323486957053413761044),(866,2398261396959851085841),(871,7121298999747529801873),(872,3481897),(874,3547433),(879,1842030525603495980),(880,14942340130748496445506),(886,14056905428455328612372),(887,1612345298024652847),(888,3350845),(889,122060220833942),(895,3547457),(896,9445872504553489522901),(898,3252549),(899,3318085),(900,1837514832556367876),(903,3252551),(907,563003285574426649),(910,3318109),(911,80273342496875),(912,80273342496808),(914,756685010740740136),(917,15385147558010427047996),(918,2150190453584585897409895756611588),(919,76171182117838041390915780),(920,13577366650333441073200),(922,34156213174254881670037540),(925,87971199107205),(926,139102919499972),(929,193521630584849),(930,1026900988382969956),(931,436896997979987990),(932,954843394345042004),(935,12416393268),(937,3514721),(938,864771401797632064),(942,3449189),(943,3481957),(946,128107332632660),(948,3449191),(949,3481959),(952,32040223973969267557703684),(954,13577312605488041173069),(955,981899629007347752),(957,1134987379439861884),(958,262470492332633250670230126598),(962,3481969),(963,828750302635278469),(966,1860053722890649650),(967,1139542662221308052),(968,963850593599782998),(969,1035908187637710950),(970,684627416702812184),(971,1008886589873487968),(973,5608413749481610649624),(981,232759023736076107084845989908),(989,1067480668794552456),(990,250084442072927238925756735520),(994,267425577478387965482737369108),(1001,4501514517374382506009),(1009,15053034108739421585474),(1017,210014103412795),(1020,60479649620016),(1022,309519165997544756919495245870),(1024,37783101291024319976538160),(1026,42540427933789595410040237834620043424),(1028,959356339216719933),(1029,196828688343107),(1031,3992312526887182991684210175118659438808416288),(1034,118210788761747),(1036,123314344747336099095494722),(1037,118210788794515),(1038,13134545706772720951337),(1040,279807395833728110513388732462),(1041,14499438108649850052614),(1042,14056927926662725967904),(1046,30528513261094473681895444),(1051,4612194980714644938793),(1058,479164097754709432659233210419005488365593),(1070,123709756727446),(1074,15347907264650865221649),(1081,123709958094993),(1085,3209972179399069605907),(1089,1441187619047546897),(1091,262474421489161483201370275844),(1095,15089914069593136472110),(1098,1974465),(1100,563000535318757408),(1106,13245325257006199382081),(1119,15089828501747556081668),(1124,1441187618913329169),(1128,18777495616067495222851165422361100332),(1132,117112082825369),(1134,1720443784716410974),(1138,210014103674945),(1139,18135842811238431282331656),(1142,210015110283326),(1143,1540282755446382614),(1145,3416421),(1147,108211847827263496127111200),(1148,31133308234798268361678855),(1153,3383639),(1154,3416445),(1155,37783433305411993916112928),(1156,37783433354953239219109920),(1157,37783433323428041827393568),(1158,59153140828614983371089976507165425700),(1159,1607818055877165076),(1160,1720442135448969278),(1163,1540282755446104086),(1165,10920936384940078211079),(1168,3383679),(1170,563000536795168828),(1171,123709488226454),(1174,30528586917451534510006291),(1176,101709120864280),(1178,228705801322558),(1179,1153060607593504956),(1180,141295566454848),(1181,1612349146651205702),(1185,3121473),(1188,4501501003276764282912),(1191,37783433282875301464145940),(1194,227057339318366),(1195,3416405),(1196,29319919527918515348176916),(1197,128103306002456),(1199,4169428086951623835713),(1201,2892097),(1203,2629941),(1206,210015110414430),(1207,3449173),(1208,132506251419681),(1211,3449113),(1213,307041169708493863709477290050),(1214,101715093651496),(1216,1031448024155627655),(1218,562997786539589664),(1219,4501500985682430394400),(1222,42540427859474804971991535024592814097),(1227,1441187618040913952),(1228,15237839329344845758551),(1229,3137905),(1234,262470492037476332793191841836),(1240,633901772789642016570379354272),(1241,125908511531156),(1242,10330415394599735599109),(1244,8560316187477793636484),(1246,3416373),(1247,1153060609002676412),(1248,7932829618957179732100),(1249,25692699239112873404039188),(1250,13577312605485356417069),(1252,14295867539),(1255,4058707070319363227680),(1256,51177326569086128661915355073256505350),(1257,3514709),(1258,9297843613625530097688),(1260,881482829618542753614930550825),(1261,1032519373351505834276999733268),(1262,3383655),(1263,70126147146351579172995236),(1264,210013231210558),(1265,9445746393866841620625),(1266,210013029646387),(1268,15384967400829514850324),(1269,4612194985664729186352),(1270,4169459608299785142320),(1274,1139536064413335652),(1276,1720437186975457367),(1277,210014103650351),(1278,1860047126156558406),(1281,1860038328989499414),(1282,118210453332121),(1283,279804976653788186213557207060),(1284,562997786539687961),(1285,96718677764131257546350633),(1287,208915598639164),(1288,2097393),(1290,1711489362825265212),(1291,1819512527936544812),(1293,12415565848),(1294,557131355138339993354840629349),(1295,15089733919008555704326),(1297,101165808427141),(1298,2629929),(1300,127557309071495),(1303,1085491220019675281),(1304,115465624150921100168511526),(1305,1711436585461653596),(1306,12987070831177568526401),(1308,3449175),(1309,3137879),(1310,36876406926329292692013126),(1311,1139543209761308724),(1312,175928370536496),(1313,3468379728164182761491),(1315,15089945617330784911409),(1320,122406174444903459155230726),(1321,12618036868861837647879),(1322,118211795779732),(1327,4501442454832206561312),(1328,20771479621279251839931340023090495532),(1329,1017936126030790834),(1330,10920981420936351916049),(1332,1661881595122647120),(1334,4612235516962065317920),(1335,209461327659033),(1337,3514711),(1338,1044949475913769093),(1343,29319919527907518889558048),(1348,37783433354935644885319712),(1350,14020088513050473668653),(1353,123314603042287727034376258),(1355,4169459609949992132625),(1356,37783433354950489835978772),(1357,4706086072895540145821421006397460),(1358,140753595400216),(1359,1531274456545517588),(1363,4612100396326712680473),(1365,1020100375804530819952653279273),(1368,1720497661390233703),(1369,140752589594769),(1371,1783483730447679532),(1373,14610298737421724516418),(1374,34156213174251582665654304),(1375,34156139337732942207516704),(1376,2292187139941215097370564656316460),(1380,14093875484396838723671),(1385,968382232652865668),(1390,1751936540138848260),(1391,574472489769213077312093102117),(1393,138550881255488),(1395,1974441),(1396,1720442135448969310),(1397,828754151395762311),(1398,29319919527907518755242016),(1400,12886466733),(1402,117657945956485),(1405,123709756727494),(1407,14430027923),(1413,33551491928950896100589612),(1414,34156213174254881468891184),(1415,1720443784515035223),(1417,1153045214363574432),(1418,626467786025530756280627101858),(1421,228702781145113),(1423,9445602261634255175840),(1424,1153060607928934560),(1425,14765695123),(1428,14899929223),(1430,139104999973052),(1431,4612122918174616682528),(1435,14094280847400193146990),(1436,1080990368634101844),(1440,1843393),(1441,1013411081497002131),(1444,16175112417),(1446,116558500888640),(1447,1612349146651205670),(1449,115465624470698664615796830),(1450,1080943079768596521),(1452,101167016493119),(1453,562997787881906201),(1456,14430126215),(1458,8855391997672062066729),(1464,1040449725718372514),(1467,16980418785),(1469,16175079608),(1471,169),(1473,138003139313814),(1474,37480611392548597437677612),(1475,11806425149670160670752),(1478,3023129),(1480,4612122919274463871008),(1481,2072817),(1483,981902929958592674),(1486,1026918033095172228),(1487,307041169708493863709275947074),(1489,16980517017),(1491,139102516822221),(1493,1612350795918647366),(1495,936845490254913669),(1496,8043699247229109936261),(1498,12987016787981436035104),(1499,119996218156275477900427289),(1501,13134644792563942072388),(1504,1711436585461653564),(1505,114857251049340192068108348),(1508,1711436584052072507),(1509,14094753691269427855407),(1511,193520556802073),(1513,34156213111191840087326761),(1516,61146779985817524438604509915531132972),(1517,3099395315889445421062),(1520,37783101291024319976538153),(1523,1459212463857246217),(1525,108211847827261846859669536),(1529,25636462686),(1531,107606942186589563183054925),(1536,1441220604597854240),(1537,108312969494662),(1538,36876406926330942429200416),(1542,14508622630536774728974344),(1543,14094897793815267631136),(1547,238048629882905),(1550,14905446628855839596585),(1555,19647332181198188725927944),(1557,4501428928088392564768),(1560,9335115471767049961634),(1561,495447640419729440),(1562,123709354033348),(1563,123709957972128),(1566,4612194981816908308521),(1568,108210888628097960200814670),(1570,2150170653798176453410861072367660),(1572,14942340134597927993410),(1573,14610298741271156064322),(1574,120960709206164),(1575,14647097636781151133702),(1577,12987070831177568526368),(1583,127008492937366),(1585,37782510954693660795731988),(1587,127557309087877),(1592,29319919527918515347783700),(1596,1612345298024800335),(1598,122060220211335),(1599,1585320400517718048),(1600,2941209),(1601,68916594074382001775976583),(1602,2072769),(1605,138555311210687),(1608,118211795386437),(1610,279803767727882993844539785224),(1611,4612194984565821653040),(1612,16980385976),(1613,1035950524204638342),(1614,6198795139782940852264),(1619,9445872513900143747292),(1622,29319919527919614859411478),(1625,16175112345),(1628,968375085223190663),(1630,959381083127873669),(1631,1876152),(1636,309514329740872988338164072470),(1640,756688860038086696),(1642,122060220833990),(1643,140753663467704),(1645,118211795796118),(1654,120960709206212),(1655,9445872506202488479932),(1657,9298240002968560173204),(1659,118211795796103),(1660,1603340847884836900),(1661,13208868674098198011987),(1663,4612194980714980483113),(1664,1013431976714576032),(1665,120960574963845),(1666,16980443361),(1667,118209849376915),(1668,14430150791),(1670,14765695109),(1671,484582695801235959953653036336204828999716),(1672,8818588628804915822788),(1673,1974456),(1674,1603336997177827369),(1683,118211594543254),(1689,117112082899092),(1691,1878056574447427625),(1695,1724939137335443526),(1696,563012082741264451),(1699,175926222913561),(1702,1080994217999245484),(1704,16175136993),(1705,9335137996365948010660),(1707,34156213174253781957345348),(1708,1585320401457225760),(1710,188022998622275),(1711,139102651064525),(1712,12987016787982039588881),(1713,139102516822169),(1717,175926223011865),(1720,1153045214430625945),(1725,936857587298803845),(1729,13577312605486631624745),(1731,1157541660789178452),(1732,4058720597062372016160),(1733,120960709206169),(1734,139102516822212),(1737,125908847091925),(1739,97867676172351),(1741,131956831281231),(1743,101165808427143),(1745,1876121),(1754,4612181467719021535264),(1756,15385147560759206117436),(1771,14899929235),(1772,11363649242107862130708),(1774,1153060608667254963),(1777,1139537159830421600),(1783,188022327492633),(1789,828750302635253896),(1790,1720443784716410942),(1792,11806353092076256960529),(1793,4612194981816908103728),(1796,17181745336),(1798,508963389251788848),(1801,2097345),(1803,968375085693083784),(1804,11363649245956354154516),(1805,2150190453584401461496005454520324),(1806,4612122914324849532953),(1808,1711436585126027349),(1811,33249260523574189116170278),(1812,8296352310013454361379438493581316),(1813,15237452008780970213426),(1818,10920688686960572833809),(1825,1711473419906539573),(1826,11363649248705133256724),(1833,7748182557097831983063236356874284),(1834,1139536064882180192),(1835,11363487112520941248532),(1853,981897982156013608),(1860,8412399899736201928725),(1863,508963389251788841),(1868,1062184593820167800035664404501),(1882,132506722246840),(1885,3023169),(1887,34155954870289456265691158),(1892,8560325195776425787526),(1893,6530710414176392298576),(1894,7342632901535245418628),(1895,2251602508857063349096448023543861),(1898,2535563671855448907461402672087084),(1899,15369437353),(1900,19647332235236435579535368),(1902,1932095923027591238),(1907,1616854395545960510),(1915,10330613552982870097937),(1917,12581165902558564524052),(1924,2097381)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42630f83d10905 0xf8441982ef03e9 0x4b408480c503eb 0x210403684d90c3e) (w 0x3c2407f884703d6 0x7d414a409d813a 0x210403684d9025a 0x3fc423858103d6)) (q (w 0x20c0fc41099e12 0x136403a8c7d06da 0x46401589de80eb 0x1eea041c3750b02) (w 0x20c2a38b970056 0x1d41ae83750a86 0x274084845308a2 0x13643fd80ff0b02))) (q (q (w 0x90405c407580da 0xb8c43988470f7e 0x20e1f088330016 0x1b403a84f51075) (w 0x1d608b883280db 0x50c25084eb0061 0x2e4c42385cd00da 0xc840058841009e)) (q (w 0x2ac467d40318a66 0x61a04ec5cd0c1a 0x29c24c40318062 0x283c17788ef08be) (w 0x1ec44ab89051472 0x1b42508ae90f5e 0x21041f088330882 0x20e401186350016)))) (q (q (q (w 0x241401240b9831e 0x96011844112ae 0x2a643ee80b30529 0x1fcc18f87fd1b46) (w 0x20d401287af1222 0x110403684a10a62 0x8c31a83e11066 0x13b400588410b9a)) (q (w 0x20e42c080b909e6 0x2d244234025831e 0x96018883d004a 0x1b426584bb1cf5) (w 0x1c9205cc031107a 0x132c28581e907ee 0xc441e806d0ff6 0xabc13480251076))) (q (q (w 0x21241f084b081ff 0x12840c78839099a 0x1f74018883d00da 0xdd46bd40ff81fe) (w 0x108449380e70e4a 0x132c25d80b9172e 0x9441d80ff1302 0x1fec0368031107a)) (q (w 0x39ec0768926804b 0x49a018c4cb0976 0x4343928aff0742 0x52c66880ed0e76) (w 0x33431389b880db 0x1b4004838f00d2 0x63c0a580310816 0x32744dc4009804a))))) (q (q (q (q (w 0xc6012818f1036 0x1982036c3e100e9 0x3340188b830c4e 0x3344061838f01d6) (w 0x94103806d024a 0x2441e804f1726 0x2eac1be81be8063 0x136457487b10ed2)) (q (w 0x199430d8633025a 0x191c012883f0cc6 0xc408b800b1082 0x2e4c42383e11066) (w 0xc6004883d009e 0x2e4c018897d04d9 0xc6004883d009e 0x2e4c42382131c19))) (q (q (w 0x20cc005804f1082 0xc4036c149028e 0x13a018c009107a 0x1b441e40759726) (w 0x320c392406d8012 0x89410987771762 0x13541c3881b1c1a 0x13c420836f0982)) (q (w 0x20f4012818f0016 0x211c03680310012 0x2441e8075030e 0x1d41ee883c8013) (w 0x27743a9880e8063 0x115c3f982f880db 0x1dfc3d986f10cd6 0x2cc5498c490dfe)))) (q (q (q (w 0x143c3b789dd0ed6 0x2ed440780390a2a 0x14ac19e85cd09be 0x269201cc8f312ae) (w 0x1374273877508ae 0x4bc3c2820f0fe6 0x1d4437f89dd1242 0x20d442187570e96)) (q (w 0x1734012883f0a56 0x141c14d89a480eb 0x234428940b989ce 0x115c3f980b90332) (w 0x27743b5877f0f66 0x137c5da880f0072 0x20d442188f300ea 0x20fc295818f1072))) (q (q (w 0x203a01cc5cd004a 0x173401c874d0ece 0x13c42086470a56 0x20fc41a88430016) (w 0xc4423846f004a 0x243ee818f1072 0x243ee8137030e 0x13641c1848a8073)) (q (w 0x211c2378025107e 0x210410c831c80eb 0x21cc10988350016 0x38841db84af00ea) (w 0x63c41c8a33151a 0xf844198039107a 0x211c012883f0b42 0x20a03ac6350062)))))) (q (q (q (q (q (w 0x2c42088dd09b2 0x1e7437f89210516 0x243ee80750f52 0xe441e8031108e) (w 0x1d642483e11066 0x1d425081ef0915 0x9441f88431092 0x20cc018884708de)) (q (w 0x1364139407587c2 0xe8c145851f0dea 0x19dc23988410816 0x211c00487dd0016) (w 0x133401883e11066 0x2601c883d00ea 0x2c33f858703b5 0xe61e081da8063))) (q (q (w 0xc6012818f0061 0xc41de84cb0a05 0x9421a85870072 0x63c33f800b0552) (w 0xba41f440318012 0x173c3d7822f0472 0x17344b68c970792 0xe601185a1114a)) (q (w 0x20cc018884709ea 0x210c00583e11082 0x20ec012883f106a 0x960c788390012) (w 0xaa4012804f1079 0x1c22004c18f0012 0x14e401085a30d2e 0x57c5d540218a76)))) (q (q (q (w 0x26d434a81b0804b 0x27744908a308063 0x644091404f8b9a 0x20e5bf800880eb) (w 0x1fac3fa84eb0356 0x2c34186810fde 0x32143fb87ed1c26 0x8bc02240b98076)) (q (w 0xd9a061c5530aa2 0x53c33f843b13c6 0x24942508a2e819b 0x1fac0a780cd0fd2) (w 0x39e2308874819b 0x3ae3e380070f91 0x23cc17a8bf703e5 0x98411f822912ae))) (q (q (w 0x303435886130c2a 0x5c40598ef70626 0x27d40a0806105a2 0x197a07fc89b0c8e) (w 0x15f433a85450c32 0x17c47341098b6a 0x246c018410d815e 0x45e37f86b90daa)) (q (w 0x270c5858b4f06d1 0x8c40d787070952 0x98c04a84450636 0xcdc19d81b109be) (w 0x239c02e810d0062 0x1d4c4e986e313ba 0x1adc08089bd0dee 0x1760a182830dd6))))) (q (q (q (q (w 0x2561fe86791c11 0x53412786411009 0x135404a80ff0f92 0x2e4c02387e909a6) (w 0x22ac18586790012 0x2561fe88130662 0x5343e4841b0fa5 0x25433089b10c66)) (q (w 0x204c18583311156 0x11c3f4800b115e 0xff433c8b93116a 0x3bdc5c685f6812b) (w 0x16dc00440ff8836 0x2544348b93116a 0x4b621f8c70824b 0x1afc097cf091159))) (q (q (w 0x52600588af0b9a 0x1fa40598a07025d 0x167c0a4412f808e 0x8f4059812f0b76) (w 0x2544348b93116a 0x19dc00480470fd2 0x2e1a097c1251156 0x14fc17282511d76)) (q (w 0x22d411e800b115e 0x2404a88691726 0x1afa0a4c1251156 0x22bc0a488ad0b9a) (w 0x21a445a823d0016 0x1e3c0538009012a 0x22ac5c9812f1136 0xaf44564149824a)))) (q (q (q (w 0x33bc32e8a070c7e 0x29c0a4859f0b76 0x4bc44d878f098a 0x2544348b93116a) (w 0x49445586770012 0x22ac33b8566825f 0x1fa409a812f024a 0x25604a8869008e)) (q (w 0x3ce28080f302d9 0x252092c4eb0245 0x73c004409596fe 0x526163881e825f) (w 0x220afc0ed0a81 0x9a42af41879dae 0x193c3458280831f 0x2dfc41b80088333))) (q (q (w 0x6fe50289c0835f 0xcec18d82310dbd 0x73e4cb888f066e 0xe2a0edc00b115d) (w 0x4cc08741e9827a 0x68a0f5c2970e9e 0x1d3c13485690992 0x4cc0f580e901ca)) (q (w 0x7be09e879683d7 0x14dc0fac13d05b9 0x7ac07480e503de 0x42a0f7c74f0266) (w 0x7ac0f781f5052e 0x1f2a085c1330e9e 0x1faa0f5c7b90286 0x7a20f7c13f028a))))))) (q (q (q (q (q (q (w 0x4d43ed41f98216 0x1fa408e802283ff 0x1174147856101e2 0x9a423d80d7026a) (w 0x47608581ff05fe 0xb945f080cd0fe9 0x1584137828f005e 0x2c3f7850504d2)) (q (w 0x2f4a066c0090642 0x103c21d87f50b9a 0x23a0ffc0090fde 0x1fa427a81ff0436) (w 0x1440258501023a 0xc8400580cd01e2 0x4cc08581f9026a 0x4e43dc404b96fe))) (q (q (w 0x4d4025810b00a3 0x42c09a80508097 0x23c66b8b9c80a3 0x6ca066c43b0cfe) (w 0x1fd411e804f0d96 0x126c0048169019a 0xbfc0268053033e 0xc5c06785610322)) (q (w 0x15543f782a50986 0x9a4195800b02da 0x7e40858133065a 0xabc09a80510096) (w 0x161c2f286208097 0xdec1de867f1726 0xd6423783ff03c6 0x2d240d184350522)))) (q (q (q (w 0x2841ac404d8346 0x14e34281a280a3 0x1343c888091411 0xd6402988030656) (w 0x20bc33d8a1080a7 0x14e1ac81a300a6 0xeb2066cb490345 0xe5c29382590116)) (q (w 0xf9402a8b7f0c12 0x10d42c383bd07c6 0x2c33f80cd06f6 0x71c0d1804d00a6) (w 0x1361ac81e303ba 0x161c0f185e50c01 0x14e1ac800b0346 0x14c33a81210ef5))) (q (q (w 0xd640e380551006 0x10b43a4804d0f2e 0xdec1f283bd0346 0x22e57381a280a7) (w 0xa0c1318a511839 0x50c40481990f7a 0x1e94401891b050a 0x1d7c44a86d50d42)) (q (w 0xb4440e81710ec6 0x1c7c0d1808b0012 0x1343cb8361069e 0x18cc00587930e8a) (w 0x1e44029844b0972 0x2e4c417405386b2 0x14e1ac81a300a6 0x14c3ed81bf0655))))) (q (q (q (q (w 0xcaa029c3590f22 0x22e1ac87db0596 0x1d8a066c1c700a9 0x5c440e892d022e) (w 0x2c2c38793052a 0x68c06688030286 0xd641b0834f0e3e 0x1343cb808b0e8a)) (q (w 0xa32029c08300a6 0x2a6c05380b3055e 0xd640b2800b0292 0x1e5c3a484ab0c6a) (w 0x14c6a9877b009a 0x1360d1835f1806 0x15f4026805100a5 0x68a026c0530346))) (q (q (w 0x1e5a028c77b1726 0x10d41d1405385a2 0x42e0f781ea8117 0x378a08ec6550045) (w 0x47c01141398016 0x5960c782ac823f 0x7120c7c4c710e5 0x314c01141998cea)) (q (w 0x5360a68246833f 0x33ca0d9cc630045 0x1c5c01141bf8052 0x7761348572838b) (w 0x8a0f1c2bb0711 0x163c2cb41eb8582 0x26604d809883df 0xd1204dc0a11629)))) (q (q (q (w 0x138c74c40a18baa 0xfe01f802283f3 0x41a0ffc6351795 0x32c12e41078876) (w 0x81e16680088197 0x1624004420f8c62 0x86612680088427 0x220b3c1670011)) (q (w 0x94c004421b8486 0x8be2c180088453 0x2211cc58b0011 0xb24004423f8572) (w 0x91612280088487 0x2203dc07b0011 0x674004407d80fa 0x5fe0bf8008833b))) (q (q (w 0x220dec1bd0011 0x73400442478586 0x69e0d481a68013 0x62a0c6c1a90319) (w 0x6a403f418b8352 0x6a6177822280ff 0x3020e6c58f0511 0x15fc0d140c18046)) (q (w 0x93604583a48447 0x93e78485ff0749 0x150c2a382030315 0xd7c12785428407) (w 0x1340d1835b0446 0x21b405d88668447 0x84c0de862e849f 0x84c75a41bd8346)))))) (q (q (q (q (q (w 0x8543aa4253840e 0x23643a484ab0596 0x2c0a4804d06ba 0x68c129879701ea) (w 0x69400f421580a2 0x25bc0ff84410762 0x1ebc3c886510d42 0x14ac3d487a30dee)) (q (w 0x283c0f389c102e2 0xd3c10182ef0e8a 0xb2c3aa835f0e3e 0x12ac3c98635042a) (w 0x1341ae88d90e92 0x1e5c07a800b0292 0x68c15d86310cfe 0x68c2c3829500a2))) (q (q (w 0x38741ce8796803f 0x71c02a85870eaa 0x7c3ca81a300a2 0x69602a87548293) (w 0x5c40a4828305de 0x1e540598051038e 0x15f41014149803e 0x68c0a4874503ff)) (q (w 0x6920a4c35f009a 0x1e5402881c71c3a 0x8fc31841a5803e 0x84c0d287970cfe) (w 0x1420a4c1a30292 0x6960a182ef1132 0x84c10ac23f0c5d 0x1a040d2875484a7)))) (q (q (q (w 0x33b425080510c52 0x112c0268c350f2e 0x7c3ca81490e92 0x6960d185870346) (w 0x1d5212cc19d05f9 0x104018426d819a 0x21ec12e86f70d62 0x1c840ff874502e2)) (q (w 0x1340d1871f069e 0x50c0d2879106be 0x9b4177801f0f2a 0x9b602884550f2e) (w 0x1e5c137c23f16f5 0x14406687551c3a 0x1e5413687490346 0x326c08340cd803e))) (q (q (w 0xebc68883a5020f 0x1e5c00d867f086a 0x161c3aa8e1d0d8a 0x7fc3a2817100aa) (w 0x1d24059800b019a 0x1440e381a504da 0x1e541af804d0346 0x41c03f401b803e)) (q (w 0x91c1d78d11074a 0x1342c38b7b086a 0x19fc005801b003e 0xa3a03fc46f0346) (w 0x47c59780a705ca 0x12ac00d8269055e 0x1543aa814300a2 0x1e5403f8797038e))))) (q (q (q (q (w 0x69c0de407f803e 0xb6c15081e50936 0xf2c3128c8b0c8a 0x9a4157856b06ba) (w 0x191c1af807f0e92 0x14600d800b00a2 0x88c2be81610a8d 0x1361af804d0346)) (q (w 0x68c1578b7b00a5 0x14400d801f0f2a 0x278200dc04d0e42 0x21ec4bd81170f6e) (w 0x233429581710b66 0xa5411f86870052 0x1d1c021862f0c52 0x236c44b88770642))) (q (q (w 0x11bc14980df0046 0x23540518137005e 0x237c02a85870016 0x10e02a8870803f) (w 0x80402a8b9310ed 0x185430887c4809b 0x1460b88efb08be 0x2c3f782cb10dd)) (q (w 0x1ed43b6830880a7 0x336255865280ff 0xda2083c41103ad 0x13ba0b0c5a70b42) (w 0x12404641bd9206 0x3a400d40498122 0x6a046cdfb0226 0x16840654091816e)))) (q (q (q (w 0x43c65c8090816f 0x2463c380ed0226 0x32e054826304fd 0x14bc1388a63172d) (w 0x2dc4241879719b6 0x205c1b9836b15a6 0x2272087c44b16c2 0x44e05380b31366)) (q (w 0x6a0e3cb29034d 0x75e311844f08da 0x18ba0f2c4d90355 0x1e320ffc2390486) (w 0x2764ee8921013a 0x2cdc26c81910ab1 0x17344ee892116a6 0xc8444187ca8447))) (q (q (w 0x3b3467b801a848f 0x13647738baa84db 0x9ce66d86f306fa 0x1aa140c61f0405) (w 0x34400d406b85be 0x69a068c2b70456 0x341c0d3c2a3043e 0x277a077c27101de)) (q (w 0x16042a385490ab6 0x8ae3438f08843f 0x39413881a70549 0x2c03480730f2e) (w 0x8e409340698576 0x22741be8cbc80e7 0x27b401c895f081e 0x1e5c2e684f50642)))))))) (q (q (q (q (q (q (q (w 0x22f444080e901ca 0x160445c800b1176 0x18bc2c388c1047a 0xe603982cb10d6) (w 0xa9c46180c703f9 0xb2c435800b1176 0x22e401c81111182 0x11bc31785870b02)) (q (w 0xe615d807300d2 0x1a607480e50035 0x1aea072c5cd0619 0x5bc2ef40e985d6) (w 0x1fcc396411180be 0xcd437a8921009e 0x69e2e6823d142e 0x1bdc0dd80fb0061))) (q (q (w 0x1bac4de86d10d6e 0x69c0b58e570dd2 0xc611e81110d2a 0x16041b8828108c9) (w 0x205404c8b9681f7 0x2d846af8c4d0036 0x2c29788170896 0x25b43778c448133)) (q (w 0x14ac585866f1276 0x138c52941118c6a 0x5cc0ce81dc82d7 0x32144334173860a) (w 0xd601a818a834f 0x6400a800f0035 0xc3c0b383f8801f 0xe44554015847e)))) (q (q (q (w 0xe652383ba8033 0x38aa0b3ce4311b5 0x2240bc41dd891a 0x126024808f010a) (w 0x2f62042cc850fed 0x22625284ad0c92 0xfd2047c41118fd 0x288c04641798482)) (q (w 0x2360a5807d040e 0x1b3a0fec1370fed 0x96400442418452 0x90c114807b0482) (w 0xd2c10d84e88483 0x356400e421b82a2 0x227445183c3026e 0x6600c87ea803b))) (q (q (w 0x52212cc431001d 0x1be03780671bae 0x23e5da808f1089 0x7ba0a4c0ed04f5) (w 0x3346dc8bc907b2 0x7be17789050956 0x5c40f3845b0505 0x22e447982ef13b2)) (q (w 0x34009801a83cf 0xfb4007400d802e 0x5e0bf812e8027 0x4be12f8d9713c9) (w 0x5fe58589fb1349 0x5ea12fc2610721 0x1d2c2cf86a11242 0x10442898abd0eae))))) (q (q (q (q (w 0x1dc20bdc5cd09ce 0x4c4d24027804e 0x24dc17282ed137e 0xc0c10482e505ce) (w 0x9a104c001001a 0x26f44f482831c8a 0x1edc6078bea804f 0x85213dc7570ede)) (q (w 0x8bc3154215845e 0x5c4487881c8503 0xa1e06387ee850b 0x89c3db846b156d) (w 0xb9c58587f911ca 0xa260a1800105da 0x20647228967039d 0x12a425185d71616))) (q (q (w 0x24615d80908517 0x234c2258b610149 0x366c56040a58016 0x43fc82ed05ce) (w 0x12a44698889119e 0x8f405280d50946 0xf3446a808311a6 0xf3446a8b930016)) (q (w 0x2d8415f428d8016 0xa6e250844b189a 0xa6c4538b390465 0x242119c0830016) (w 0x23dc40c409181da 0x27743a98133039e 0x1d643b080910dfe 0xcc22d881d0ec6)))) (q (q (q (w 0x73e46b80b30fea 0x1fd40e78da31195 0x26920e7c0b31d1e 0x6b40ca86a104f6) (w 0x5c41328c0d1c4e 0xbd449a41ad9616 0x30740f9832f1892 0xb9c58581ad044e)) (q (w 0x5c40a1805d05da 0xbec14587f880bb 0x244099814716aa 0x12a4251805d0fea) (w 0x3a3c46b8893039e 0x12a42518288835b 0x7ce46b8893039f 0x232c0f98da30fe9))) (q (q (w 0x20c1198e8f035a 0x22a20d6c28d079a 0x12840538c4d1726 0x354c01a854283e7) (w 0x4ba01acca70c32 0x3c42bd87591242 0xd840d28477103a 0x33b46818b2309b2)) (q (w 0x34454844b0c0a 0x6b40f984a11726 0x4be1468083079a 0x23320f9cd8b0685) (w 0x6b45c988a90052 0xd2097c12f079a 0xd633a857d0b6a 0x1fdc46d8897039d)))))) (q (q (q (q (q (w 0x185441641cf9726 0x822113c17108ee 0x19d407a803302b2 0x12a425184a108de) (w 0x32cc0e74209839e 0x1fe417d8ece8467 0x51c3eb823b0002 0x233407a80330122)) (q (w 0x128c0e782090466 0xa340d6812f0952 0x22ea097c083079a 0x7a4619407180e2) (w 0xa446c98098835b 0x227a04cc44b1a06 0x73e04c889d16ee 0x4fc5328a2503a1))) (q (q (w 0x1f9c33b81e10f8e 0x26445188a7113a 0x2660f981cf02e2 0x9ca09fc2911171) (w 0x17341f78a1707a2 0xa4409f88bd1182 0x1c42258d03042a 0x8fc64c41cf8016)) (q (w 0x2640e7889d03a3 0x191c1da871d1726 0x1faa04cc12f0942 0x73e26c82ef04f2) (w 0x2d240f0c2790fd9 0x82626c82ef039e 0x82414283dd1175 0x33b46268361014e)))) (q (q (q (w 0x34177800b0c0a 0x85633f83fa8413 0x6ec36886fb1a8d 0x6143e3823b00c2) (w 0x227c0b88215001e 0x1f9c5a484270cfe 0x9620c2c209113a 0x109c33f8d71042a)) (q (w 0x94a104cd8b113a 0x28a0c2c209030a 0xbbc0f041cf839e 0x9e43fa41e189b2) (w 0xf2413c87ee8413 0x136417781e10412 0x13ec27c837703c3 0x33b462680a7039e))) (q (q (w 0x34051800b0c0a 0x1f9c1e988a6839f 0x28c0c281cf01aa 0x4bc250809903e6) (w 0x9444cd8ae88133 0x1e2a0c2c59f0c66 0x13640d641cf982e 0x1c446085cd047a)) (q (w 0x73c6c141ad8016 0x87c01583af081e 0x375c594801b06ea 0x8f43f58581035a) (w 0x2c03888c10b9a 0x12ca0e7cb931172 0x37643a086e303ba 0xd940ca8e1b0d26))))) (q (q (q (q (w 0xbec1f78e2707ae 0x17340e7852b044e 0x22f400580710c8e 0x230411e85571102) (w 0x91a0e7c0831726 0x24411181470dea 0x1c40eec0ed0576 0x73c03988c10016)) (q (w 0x73e09780991726 0x1845bb80811195 0x2d543ea85630fea 0x256a040c6770646) (w 0x7ce2e68d050a1a 0x273a104c08b0a3d 0x4cc6ee83d11b2e 0x22c590859f010e))) (q (q (w 0x5c471387350322 0x136427d81f3001e 0x2d5423985cd0412 0x21e04086770646) (w 0x11cc043808b1ae1 0x326411f80878cee 0x12840388b93039e 0x73e04c800b025e)) (q (w 0x46005801101dd 0x26f44f482570d2d 0x1bdc06e80d90fc6 0x9e46b5818309ee) (w 0xbbc0f4841d0642 0x1fac2ab88810146 0x3660978099039e 0x1bdc65989bd03cd)))) (q (q (q (w 0xbbc0ee88c91182 0x51c3e5800b1176 0x28c06c80730122 0x36604c812f039e) (w 0x1364177863502ad 0x10c428f85270266 0x109c33f8215001e 0x1f52077c4a101bb)) (q (w 0x33fc3fa81c110e6 0x2f820abc2ef02e2 0x7063fa81838642 0x7020f3c2b10fdd) (w 0x2c26c81e70562 0xdd41cf41e785de 0x1bdc0d289bd120a 0x4d419d8dd71652))) (q (q (w 0x2cc439858116aa 0x79e0f382ef0382 0x1bd42d489210399 0x351c20e825f039b) (w 0x2cc11e81350642 0x79c44487ef11a6 0x79e31a800b0a62 0x2cc0f08157079d)) (q (w 0x234a0abc2ef0382 0x79c0ab88c519fe 0x129c25080ef0016 0x4bc0e780a3095e) (w 0x242077c0d90132 0x36407781578296 0x26f40fb851a81df 0x97c37a86f71242))))))) (q (q (q (q (q (q (w 0x4d4190841d1ad6 0xbbc44985630fea 0x1fb419083c683c3 0x78411f818707a6) (w 0x16840e641e185de 0xc8420e8d6b04be 0x1fbc46980b3026a 0x2c31a81e11112)) (q (w 0x385a06ec0dd05de 0x3740a5820700fa 0x129c25780d901de 0x128404c81cf0146) (w 0x8dc70c4099825e 0x2c8c5b081a481b3 0x37622584a11a06 0x26406e889510cd))) (q (q (w 0x21ac255887681bb 0x2e4c06e805501df 0x219a06ec5e70132 0x342406840ef81de) (w 0x1fc2a78c4081a3 0x1abc35b89dd0682 0x5ec55d870f176e 0x218c438846f026e)) (q (w 0x21bc04184d90b9a 0xb5c07f412f8016 0x1fa07fc8750f86 0x13ac1be840f0886) (w 0x3fc0378119075e 0x375c59481a506ea 0x21bc2e687e10166 0x20c2c088750016)))) (q (q (q (w 0x1be43a87e1025e 0x1c3c5db8c8102b5 0x11bc09b817b1576 0x128c43188710942) (w 0x21b404188750952 0x21bc3f084a100de 0x21ac25484a30016 0x3740688c8510ce)) (q (w 0x364c436406f8132 0x2ba43d788f31776 0x181467684d906c2 0x21d443780ef0c6a) (w 0x2c04c84a110ee 0x37414d40ff801a 0x237c25588a68233 0x235425588a0825f))) (q (q (w 0x1ae43a9808e82f7 0x1baa047c7b70f6a 0x183c13f86e300da 0x5c40fe808f15d2) (w 0x225c46680b30a56 0x11bc0ac85cd1152 0x12ac0d5889e80db 0x5ec275803b00da)) (q (w 0x27543f3406d8016 0x7361218186811f 0x904004831700e9 0x73e006807b0452) (w 0x16941a0804500fd 0x1d2c3a9863d064a 0x1166028d89157a 0x73c3eb841b0e86))))) (q (q (q (q (w 0x73446681fd0472 0x90c005817b0b9a 0x82a0e6c46f02b2 0x16840128b4f05d6) (w 0xb840c3889f1786 0x1ebc3d889050ed2 0x73431a84ab11ba 0x4bc005817b0b9a)) (q (w 0x13ac23781590486 0x1b6097808f00da 0x442097c2f30ae9 0x2aac17589dd1242) (w 0x32fc45c883702ee 0x22ec44088bd056a 0x12bc25386350016 0x227405188c103fe))) (q (q (w 0x1bc07f811900da 0x114289406d81ba 0x13ec20a40458b9a 0x1754530406f89f2) (w 0x2c7c10c832681bb 0x2d944f540ff801a 0x22a088c8a71672 0x1a0c0a885271626)) (q (w 0x263208cc06d0942 0x2ddc433886d0166 0x24e419187c30522 0x21d43f085050146) (w 0x1bc0d5886c830f 0x2c437860509b2 0x14a4586406f801a 0xac2a485470b3e)))) (q (q (q (w 0xdd463383af06fa 0x1dfc1be89fc8057 0x1cbc2fb8afb0a52 0xdd4015840f0116) (w 0x168435f41cd8b02 0x2ca40d281cd10da 0x173443982d71bae 0x2cc323800b10de)) (q (w 0x21d40c3806f10ce 0x2b7c13f41e18fc2 0xdf42a886130a52 0x1a843b48581049a) (w 0x1edc3d8886d06da 0x13e446e81ab001e 0x2cc0f084d909f6 0x17340c3806f10ce))) (q (q (w 0x4643f0886f10ea 0x1b400580990106 0x1b603683dd0942 0xaec111406f80e6) (w 0x17342fb877f01da 0x3d402982cb10ea 0x51c3e182d70836 0x2e8c04882cb10ea)) (q (w 0x21ac0378d8b01de 0x26403682cb0942 0x72a036c06d02ae 0x2cc0a1806f8642) (w 0x255c54f8dd88123 0x15dc0954099937a 0x117c231864b0c2a 0x2cc4de8957120a)))))) (q (q (q (q (q (w 0x2f3c31a874d0132 0x3be02c82f30166 0x466493885d001d 0x2e5a095c00d163d) (w 0x346184157801a 0x78600683268397 0x2b4a0f3c00d0605 0x340a641e9801a)) (q (w 0x7ce00683f2829b 0x86a016c00d0059 0x3412041f7801a 0x7fe006826c83fb) (w 0x253a006c00d02e5 0x29bc50741738c6a 0x8bc00b420785de 0x82640e8428802f))) (q (q (w 0x1d4c4f0841902fd 0x1bd437e85d71242 0x4f411d88830ff2 0x1a3a105c32109d6) (w 0x250c5054215814e 0x8661778321141e 0x4dc2e684eb0259 0x1fb446288cb0437)) (q (w 0x4dc096421f9d12 0x2cc10d412d89d6 0xbbc4128a0e845f 0x3fc0fb42338286) (w 0x90c07fc68302a2 0x8de10c886e83ef 0x227a10cc2190145 0x1fb211dc8a302a6)))) (q (q (q (w 0x2743ce424182a6 0x27631a852b1466 0x8be3fb822f1151 0x335211dc8790475) (w 0xe5404d81570802 0x2e9c1b88d930e7a 0x32fc3f6409b8896 0x2c6a121c1af047e)) (q (w 0xf7c51442478d1e 0x2282126c2b3057e 0x29c059853d1922 0x16843d181030eba) (w 0x18d446281711466 0x321415a88d5197e 0x40e005805310de 0x32fc2c0809b15c5))) (q (q (w 0x2334642886c84a7 0x9662258d8c84af 0x207430789550eb1 0x13ac12c836108ee) (w 0x69212cc2010b9a 0x2d8412fc011077e 0x112c12c8877056a 0x4a12cc25304ae)) (q (w 0x1c3466a815b0926 0x2eac405882306fa 0x1d6436a89dd1236 0x34cc1b0881d0ec6) (w 0x9640538a55189a 0x112c129825702e2 0x219a009c20108de 0x8ba096c5cd025a))))) (q (q (q (q (w 0x4b6081812d190a 0x4b405981a71151 0x4e10081030026 0xdc44d985810499) (w 0x4b632385051b26 0x81443682b504bd 0x8be2258b610c6a 0x55e13884b702ad)) (q (w 0xdcc0f481a319b6 0x29c52a8c4d1a66 0x4b42978b61045e 0x4b622582010016) (w 0x32fc78482b50d0d 0x87a0d1c6470a0a 0x68c11d80b3040a 0x40c005846f0c6a))) (q (q (w 0x4e009812d0402 0xad43fb8cbf0481 0x56401987e1190a 0x804081801308de) (w 0x40e5a0886e8027 0x61a096c00b1176 0x24e4709886b099a 0x8120c3c0130146)) (q (w 0x228446281a38166 0x22ec43782910076 0x10dc53a41e98016 0x16041ba81cd05ae) (w 0x136469f88dc839b 0x1734242848306fa 0xdb410185290c3e 0x21ac0e683d10232)))) (q (q (q (w 0x191c65f8581056a 0x295208cc2010b9a 0xa44117810f014e 0x8145a088b8821f) (w 0x8160a88a1c8407 0x80c059889d113e 0x21b2101c635056a 0x43c10188670346)) (q (w 0x18d410081e90232 0x602009c013030e 0xec04287ed02c6 0x80400987ef0fc2) (w 0x4e041800b00da 0x2c3f780911141 0x1604343809b1c1a 0x8f419685051e12))) (q (q (w 0x228405980988123 0x50c11a88d5014a 0x2c3f788c50466 0x244706846f02b2) (w 0x158c0374091847a 0x1604343809b114e 0x50c19685051e12 0x237a052c0910fea)) (q (w 0x172068c0d1079a 0x2641ec874d09be 0x191c2b18051044e 0x232c06880e7114e) (w 0x234c4498143014a 0x2c03680910fea 0xcb4237808302b2 0x33ec22f40518026))))))))) (q (q (q (q (q (q (q (q (w 0x1e043bf895713ba 0x694015840f1b06 0x17340d68b291bae 0x26c45d8113113a) (w 0x3c2411e800b0cee 0x2c11b402b8b02 0x30dc0f9405d865a 0x360c0e684d9081e)) (q (w 0x4cc02e85cd11ba 0x1bfc4908785170e 0x283c3d4879d0f4a 0xac051868705de) (w 0xae1968f090b02 0x4fc45d888103f5 0x21a02ec00b0522 0x1c445c889f1caa))) (q (q (w 0x31e46c140878016 0x17343b3878102b6 0x34540fd40918a56 0x764386809111e6) (w 0xbec1f78e27032a 0x17403885cd010e 0x8f423781590016 0x20c00980510056)) (q (w 0x20c036821900da 0x702015c01300a2 0x1fbc5bb87f705de 0x264048405d8016) (w 0x76455b870d189e 0xfbc7138195032e 0x1f9c02e87ed05f6 0x1fbc3f585cd0522)))) (q (q (q (w 0x1b411e802b0066 0x20c00981590016 0x91a015c05108de 0x23045bb80a305de) (w 0x229c266808080bb 0xbbc0b940818522 0x232c0b880810146 0xa44453856300ba)) (q (w 0x1b401587f51182 0x4e02880830026 0x168413b82750dd9 0x21b404e8a33035e) (w 0xfd2015c20100a6 0x5fa028c7c305ae 0x1dac31d863d0f66 0xe9c1be8bab004a))) (q (q (w 0x13ac0838511081e 0x1dd41b0805100f2 0x1d643bf881d08ae 0xc43582230e96) (w 0x8042e688710066 0x1409980ed0a56 0x14c6d1886d0576 0xe165807301ea)) (q (w 0x368c001802b10ed 0x60a001c2cb01ea 0x368c009402b85de 0x1f3c20d851080a3) (w 0x290437e81470ea6 0xaec002813309d6 0x8f467f88d50272 0xc00588d3118a))))) (q (q (q (q (w 0x88c37a405d80e6 0x172040c23d0676 0x21e00180731d1e 0xbbc0518c9903b9) (w 0xaec00281330102 0xc039808701da 0x1b4009805100ba 0x51c10587d48103)) (q (w 0x1400082ed05ce 0xc07a80330576 0x12000c8d700e6 0x446082bb0296) (w 0x1b4009805d0102 0x81c051400180a2 0x228470e88d48007 0x2c8c4e48156800b))) (q (q (w 0x2d841df801b15fe 0x2c014844b0a5e 0x4c07788668027 0x13402a806d0106) (w 0x21aa009c0010bce 0x179c02a801307ba 0x75403740138002 0x1361e681431152)) (q (w 0x2c8c13884b709fd 0xb5400d86f31a4e 0x112c5b08505077e 0x2c014852f079a) (w 0xc5c9804d1726 0x45c9806d0026 0x1f845c9809e8007 0x23b2009c5e700aa)))) (q (q (q (w 0x1fac190889912e2 0x193c3ce89210026 0x1f843fb863505de 0x1545c9806d0006) (w 0x49a001c0010bce 0x400180138b0e 0xf6c1eb8d568003 0xe0118b9f12f6)) (q (w 0x23743d88a391bdd 0xdfc2798a3c809b 0x110427a804c80a3 0x1fc3068edc809b) (w 0xdfc2798025804a 0x5d439b8e2880bb 0x98c4008a17004e 0x112413e82830072))) (q (q (w 0x110405982ef01ca 0x1dd2013c3bb0dc2 0x40201cc41714d2 0x28ec244406d8352) (w 0x245c2d589d080df 0x240c40e8cf914a6 0x1ac435789bd11e6 0x3a412a407382e2)) (q (w 0x29cc35087b5025e 0x37bc25784a70e7e 0x37c31a84f50372 0x1b2040c0b30882) (w 0x2f6c40e406d8286 0x1d5c3b1816b1ab2 0x2cc0b881170e7e 0x7ba043c1430152)))))) (q (q (q (q (q (w 0x1d34106823102e2 0x67c53f8aed07ce 0x24601182ef0956 0x2b74066870302c1) (w 0x2d407189050e56 0x6cc664874d015a 0xbbc255813d146a 0x5bc08640998046)) (q (w 0x1fc416588708137 0x1fdc1658876813b 0x1fb4165886c813f 0x1fdc05d88cc814b) (w 0x27e44868ae8819b 0x24843af85cf0192 0x14ac37186e913ba 0x3465a687e68193))) (q (q (w 0x38e3438239041d 0x1a5402f816f1929 0x123c0708031093a 0x70a018c4e3042e) (w 0x1bf44bb80e58ea6 0x212073cb870df2 0x11c3f440858596 0x21d416587f481d3)) (q (w 0x4063828be681df 0x22da083c2390c51 0x321446a4095812a 0x65417b410d8016) (w 0x376414181b704c2 0x32c48d8bdb0042 0x5c440e877508ae 0x1d643bf88cd0a56)))) (q (q (q (w 0x266465f86cb0dc6 0x8c2e684e315c6 0x321405188db112e 0x404a8083021a) (w 0x434642809e821b 0x1dd409b8092813f 0x1d643bf881d0042 0x14ac01b88630d5e)) (q (w 0x15dc443402182e2 0x2ba4001860f0072 0x27744908bab13f2 0x17406480cb0042) (w 0x218c01185cd09c6 0x2540b8852b10e2 0x4005886f10d6 0x102407d886d0262))) (q (q (w 0x27c43b84d30106 0x31c0eb8d628007 0x21dc20480030fc2 0x35840754003813e) (w 0xad44cc814d0e96 0x2c2c8867909c6 0x227443380d10043 0x25401180031152)) (q (w 0x3a001c2010002 0x17c64a400f884a 0x138c24e8695015e 0x5c443d82350392) (w 0x4c407d8037118a 0x2c44488cf0812 0x82201cc4d30286 0x1041288bdb05da))))) (q (q (q (q (w 0x105c18f831b170e 0x1abc3ac877f0152 0x85c1dc89cf0dea 0x8c2e684e30422) (w 0xe4020c143047a 0x2a4c3db89f880bf 0xc407c8a1f0736 0x50c2e683b901c2)) (q (w 0x1fa018c23d09c6 0xc41a98d5d14e6 0xc611e84e30b62 0x404a803900be) (w 0x235201cc0030106 0x404a800b0082 0x17e68680fa8083 0xe446a80310081))) (q (q (w 0x20c00080950016 0x1bc4fc40318006 0x389c39a81951042 0x17340b882fb00ba) (w 0x220411e805f1172 0x400588bb012a 0xc406f80a309a6 0xc0418001012a)) (q (w 0x358c20481d68063 0xe600587ef050e 0x20c01c8e8f0031 0xe601880010006) (w 0x31c2338d0d03ad 0x207408083188083 0x1b544798e010376 0x14443ab874d0dfe)))) (q (q (q (w 0x169402084a109ca 0x51420d85f50b46 0x25401181e30fae 0x235446d823d0002) (w 0x1fdc06681710016 0x20c01880190072 0x143a018c0030002 0x3043a58447080a)) (q (w 0x228c75f84e30422 0x22a4005859110f2 0x50c00080950046 0xc444e800301be) (w 0xe600080950046 0x22a402ec3430531 0xe400080950046 0x356468740318062))) (q (q (w 0x1d5c3b182ed012e 0x16cc08b87ab0e7e 0x14ac0b8808710f6 0x224c271805f1196) (w 0x134c00588d311ae 0x50c01188a711be 0x23040018001012a 0x25406f80830062)) (q (w 0x1043fa40038002 0x237c45384d30006 0x404a80230062 0x29940a887c28007) (w 0x276c04586cd0a4e 0x17c12b803d02e2 0x19dc26681d11566 0xc017878f014e))))))) (q (q (q (q (q (q (w 0x14fc38082bc8063 0x33ba01cc677099a 0x136408d8b2d030a 0xf4045851f0a4e) (w 0xc411e8d050072 0x2c2828071099a 0xbc0e8878f0cee 0x2d5471a40318006)) (q (w 0x276c55986cd0faa 0x21d401c88cb02e2 0x7440188c851a0a 0x19dc266878f014e) (w 0xba018c003005e 0x27d201ec00303a2 0x21e401e8f0903f6 0x8c01881a7114e))) (q (q (w 0x14140388001012a 0xc01786770016 0x276c3d785bc8063 0x1f8468280390fda) (w 0x21405380c70fea 0x1c4266878f03a2 0xbc33b800b0a0a 0xc017803100ba)) (q (w 0xe00080950046 0xbac3c085070111 0x20dc05b815302ee 0x21f40018129115a) (w 0x400588af1162 0x6ac09488ac8063 0x2c45780030062 0x50c0aa40318002)))) (q (q (q (w 0x128426881bf014e 0x21a419c88ad00be 0xc32380010062 0x20dc01d88c48063) (w 0x1d340e140398016 0x6f4050403d8d62 0x242428789490e96 0x138c444805f0942)) (q (w 0x2c437803905d6 0xf405b88c50c6a 0x4dc00588cf1112 0x2314250805e8073) (w 0x50c11e8cff15da 0x2c271803905de 0xf635b80e48073 0xe401e87b511b9))) (q (q (w 0xe42718d4109c6 0xc0418031026e 0x6ac01d88c6807b 0xe401e887109c6) (w 0xf600180830062 0x154402f86671429 0xd4c1ab888506aa 0x25dc3a98e430386)) (q (w 0x1bf448189dd120a 0x2e1c37a86f70df2 0xcb4177814319fe 0xc0188039007a) (w 0x8ac45c40318106 0xc4323886b19fe 0x22e201cc0030106 0x2c45d81ab0076))))) (q (q (q (q (w 0xc4455803909ea 0xc604180030002 0xe600084e31169 0x143c0df82150e99) (w 0x191c02f84a109a2 0x2c447b83ba807b 0x176358874d0ece 0x5c41f384ad04ba)) (q (w 0xe424b803d1196 0x230410082ef0286 0x234c44988d7116a 0x2c00080830062) (w 0x138c00c40318006 0xe6018800101d2 0x77c31781ab12b5 0x4ec55f403d80a6))) (q (q (w 0x1f0c16b84a10836 0x93c0f180410b42 0x138c22c803d0596 0x400c80e90106) (w 0x42a01ec0030062 0x29c15f8155017e 0x128415984d1037e 0x191c3f6837100be)) (q (w 0x258c288406f99fe 0x12840fa841b1192 0x2ec0f180410f9a 0xbbc67f803900de) (w 0x640018083007a 0x45201cc0010062 0x1f5403c81470576 0x38c12e86f70cae)))) (q (q (q (w 0xbbc06380bb1196 0xe407787f5065a 0x191c00080310032 0x2c08140318006) (w 0x41e988ae8073 0x1f0c0f2818e807b 0x6043b186d514ca 0xe45a0886d02e2)) (q (w 0x131c041805f0006 0xf4c46240398062 0x20c02f803919fe 0xc426380030016) (w 0x2d0402087e08073 0x1be01c8031098e 0x20c02f80410fd9 0xe403782ef035e))) (q (q (w 0xe601884c70006 0xb2020cb4110e9 0x6843fa802d8576 0x22d401880030082) (w 0x22aa018c0010072 0x1445d40398732 0x1062718098800b 0x22bc00184ab0435)) (q (w 0xc444d80b30016 0x17e00088ab0002 0x73c0f08017113d 0x1f1c114807b03fa) (w 0x2ba43da87531ac2 0x7200bc63509c6 0x1ec4357874b1472 0x17342718b0f1332)))))) (q (q (q (q (q (w 0x2c43382b51142 0x17c018800303d6 0x2c02688ba803b 0x17c00e889d00df) (w 0x96a00ec0310006 0xe044ab89051466 0x10f451e87af082e 0x14458780ad016a)) (q (w 0x18d42e685af09c6 0x27402984ab0882 0x4074803101a2 0x7400c80030066) (w 0x138c01c401d8002 0xc00e80310002 0x1a1c140889e80bf 0xcb402f86470792))) (q (q (w 0x191c002823f05de 0x7470e80310016 0x228c43c80e70006 0xe41778e1d0286) (w 0x40018031003a 0x18d4028802680bf 0x2a9c25384af0882 0x17c44088bd113a)) (q (w 0x2c0008039000a 0xc00e80310c8e 0x104018845c800b 0xcc000801901d2) (w 0x804002c01d000a 0x118419680e2803b 0xc32388c1003a 0x232a013c0050062)))) (q (q (q (w 0x11840138da304d6 0x22d446088a7003a 0xc3238001000a 0x760fb80058062) (w 0x136420784370221 0x1a0c0058d010a4e 0x6ac01d889e804f 0xc04210852509b2)) (q (w 0x544341801d004e 0xc00588a110ce 0x3fa00ec0050062 0x14000886907fa) (w 0x2c0fb886e804f 0x740138005009a 0x3b2c00440278006 0x173427a840f15d6))) (q (q (w 0x15c6fd83ad0036 0x1f840a58a2300fa 0x21a443780271262 0x2c000823903ee) (w 0x22b2013c0050006 0xff4341803b069a 0x4457886902a2 0x10600280030016)) (q (w 0x16840b882f510c9 0x53446282250f9e 0x1a0c15a803b0256 0x134005886f02a2) (w 0x9c00e80030166 0x14a00ec041000a 0x8b2013c1df040a 0x9c3f0814b1b3e))))) (q (q (q (q (w 0x740ef8cbf014a 0xa00ec0050006 0x7400588af07a6 0x9e00080470fd2) (w 0x684177808d0485 0xc00e8005004e 0x7401e8002804f 0x9c11e83490016)) (q (w 0x231201dc003003a 0x33fc00587ef1b46 0x74013803b0056 0x2040fb401d8006) (w 0x21d400588d31126 0x22d401888a70342 0xc002801d0002 0x6c0348b428007))) (q (q (w 0x52c15d8d9f1446 0x1400e80030fea 0x1a041fe862a8007 0xc109800110d2) (w 0x160008095079a 0x84c0028d511155 0x21a2002c0010006 0xc2f3800100aa)) (q (w 0x41e68094803b 0x66c4564027803a 0x25417786290afa 0x22ac33f8005003a) (w 0x4001889b004e 0x741378038800b 0x116400080950006 0x3644564027800a)))) (q (q (q (w 0xe433f85871e12 0x2cc013801d05de 0x404a800508b2 0x760d080058006) (w 0x1ed419d833f03a5 0x11e439f8a730dfe 0x2bc05488870d22 0x12b424b863500da)) (q (w 0x64c18d82ef165e 0xd8c0d8402789c6 0x2352015c3bb0d2a 0x1544378b930342) (w 0x1400185e70016 0x21ec03981048063 0xa7c02e403982e2 0xee3b088f30ea6))) (q (q (w 0x3b2402d80df0071 0xec29d836100d6 0x10c00580011216 0x5c42c3845910c6) (w 0xa4436852b0106 0x2e4c43b86350062 0x284433f886b09c6 0x1400185e700aa)) (q (w 0x284433f886b026e 0xe600185e700aa 0xaa01dcb930005 0x36c07084ad117e) (w 0x9c59784970136 0x9e271814305de 0x179c013803b003d 0x1401880830006)))))))) (q (q (q (q (q (w 0x34dc442401f8072 0xa66ae80290e6e 0x2e4c3d7890502cd 0x138c014801f17e6) (w 0x179c02a80050106 0x7401c401f8006 0x7600f803b0146 0xbac17986930e45)) (q (w 0x175c02c83d5083e 0x2a644ac81410bb2 0xfc25582490c6a 0x219c01184410166) (w 0x4021886f10c6 0x14271801d0016 0x7e00185e700aa 0x7b457684a10069))) (q (q (w 0x9c4548a17183a 0x2c45088a310f2 0x179c0a18091003a 0x1404184e30006) (w 0x3da014c01f0636 0x26f43a9860f0c76 0x1bf41b18c2b1406 0x6c401486f50dee)) (q (w 0x21e4451809b0d2a 0x24445088f91486 0x7400580030bce 0x20c271801f0286) (w 0x1dc0c54029800a 0xb940cc810906ea 0x22a46c387650052 0x22844518879004e)))) (q (q (q (w 0x50c048801d0016 0x20c27180030bce 0x79a014c005003e 0x12842cf86090496) (w 0x1f1c2878cf90872 0x45c36287570ec6 0xa44fa8171010e 0x9c4548d871486)) (q (w 0x2284451876510f2 0x138c00f81430122 0xc2f3800b0002 0x7e00e80050106) (w 0x219a003c007034d 0x15443788630102 0x20c00185e70016 0x400280070526))) (q (q (w 0x2d6c0114007803a 0x34140d08292804f 0x179c0008765113a 0x7c00e80050006) (w 0x1c0028027000e 0x145c987f6800b 0x1e00180130006 0x179c02a80130fc1)) (q (w 0x140018007079a 0x1c1ee8018800f 0x60018001000a 0x3a001c1f11389) (w 0x19c0244005885e 0x144a003cbaf0036 0x1a007c4e107e2 0x3c4d24005800a))))) (q (q (q (q (w 0x3e0008384800f 0x872009c0010805 0x1674457401d8002 0x7e000804b0016) (w 0x185a014c19116b1 0xbc42a6831f04ce 0x2e446da80ab03f2 0x138c08f8b2f023a)) (q (w 0x422081430c6a 0xc601180948057 0x5f201ac001060d 0x414740398002) (w 0xf6000829c8077 0x9a201fc00101a5 0x418840418002 0x126000849a8087))) (q (q (w 0x286a026c00102d9 0x425a40518002 0x16600080c480af 0x136a02dc0010979) (w 0x4278405d8002 0x19e0008b8480bf 0x1402034c00105a1 0x4284406b8002)) (q (w 0x1c6000853480db 0x1552039c001147d 0x42b240778002 0x1f6000856680f3) (w 0x3f203fc0010ad9 0x414a40818002 0x1960008064810b 0xaaa043c00102c9)))) (q (q (q (w 0x405e40898002 0x236000874e8117 0xa5a048c001055d 0x406740938002) (w 0x266000815c812f 0x12a04dc00101e5 0x40af404b8002 0x560008014813b)) (q (w 0x522006c0010019 0x25c00d40018002 0x1b6053806c812f 0x9442fb83d50ef9) (w 0x13c26b8785032e 0x1bd437d863b09ee 0xc846a38987139e 0x1fd204fc5cd047a))) (w 0x24c01d400f801e 0x50c3ab05ca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14429962393),(1,1657386792661786669),(2,8855419036867113402513),(3,267919560965798186947352193592849953868782248216854560),(4,8560118009300832550952),(5,231),(6,12953559080),(7,139104327958552),(8,118209849221161),(9,1745089),(10,16979959848),(11,2587175034548058911432493378672021879019339801),(12,123159664394264),(13,9798992004),(14,229),(15,7895769475629288267824),(16,626462345232040545869653270553),(17,8322211925),(18,4169428086951623974982),(19,47834460594201),(20,101167015649319),(21,2535563674878206241417686105464857),(22,15101239449),(23,16913277052),(24,14362312789),(25,548888),(26,1581245),(28,103366442500260),(29,103366442500244),(30,1581241),(31,1745045),(32,179),(33,2072765),(34,2292174759634533792804754858246176),(35,14362550358),(36,1540260),(37,532513),(38,1556630),(39,1860048775423705126),(40,1515544),(41,6845628440),(42,1581168),(43,16980050053),(44,1540229),(45,101167016550548),(46,12953551012),(47,12953550996),(50,16912449560),(51,4575269945379467411500),(52,1026874047126118425),(53,1556615),(54,106115490005013),(55,67704458093397201461616665),(56,1745060),(57,139104395722816),(58,6161721484008510701630),(59,12349259924),(60,16980050067),(61,9731907624),(62,256),(63,139104328909013),(64,12349390998),(65,40),(66,232),(67,10268885140),(68,12953370774),(69,1220755),(70,1515673),(71,9298113859840010592280),(72,185),(73,1253525),(74,14362312790),(75,10000416902),(76,1080982121022472324),(77,117660496101525),(78,14429839513),(79,2292174759633980250855009587298329),(80,55617155432282650940284960),(81,16912449632),(82,125351036977176),(92,12953255960),(97,487303127007551872439725161050508020252712),(106,14227914836),(110,2535581008456939921866618655162412),(116,14362001432),(131,2097192),(143,436896998315261972),(144,68725986992193),(145,4169428086951623770150),(146,4169428086951825096742),(150,6845890624),(172,876630),(188,13577312605487772475409),(189,9298194957618987671645),(196,37783101291041914176069664),(198,1026915284114505769),(206,11745419304),(213,4612194981816908365865),(226,53332153114649),(227,8486502191232848289833),(229,1139540462862188716),(237,14362132566),(255,7933059319582753439876),(256,16107044928),(258,68009198625266401461198949),(272,127556234248216),(284,1908776),(287,1515560),(290,97318524297256),(299,125352647884864),(328,15101255893),(329,138552828133500),(357,1581209),(363,1080969473349263401),(404,15089819494548301324294),(409,563009331411771440),(419,37783433323410446352719904),(424,1724914394565255200),(457,14430150789),(477,15053020595190753755202),(483,4612194981816908103740),(488,131955824976004),(494,1974497),(501,37783101291041913840508953),(515,210015110283311),(558,14227767320),(574,138553499058360),(686,140752924229656),(710,37783101313563211451580452),(716,13134536697925339521029),(717,115154353777909426801123369),(727,4612194978517433884692),(735,2535581006945672002919285360599106),(790,1441214007527940121),(853,3252489),(895,3547457),(920,13577366650333441073200),(922,34156213174254881670037540),(937,3514721),(948,3449191),(962,3481969),(973,5608413749481610649624),(1081,123709958094993),(1100,563000535318757408),(1106,13245325257006199382081),(1154,3416445),(1155,37783433305411993916112928),(1157,37783433323428041827393568),(1168,3383679),(1218,562997786539589664),(1219,4501500985682430394400),(1228,15237839329344845758551),(1255,4058707070319363227680),(1262,3383655),(1284,562997786539687961),(1288,2097393),(1305,1711436585461653596),(1308,3449175),(1327,4501442454832206561312),(1334,4612235516962065317920),(1348,37783433354935644885319712),(1355,4169459609949992132625),(1358,140753595400216),(1380,14093875484396838723671),(1400,12886466733),(1402,117657945956485),(1413,33551491928950896100589612),(1428,14899929223),(1436,1080990368634101844),(1440,1843393),(1447,1612349146651205670),(1475,11806425149670160670752),(1481,2072817),(1504,1711436585461653564),(1536,1441220604597854240),(1555,19647332181198188725927944),(1557,4501428928088392564768),(1566,4612194981816908308521),(1573,14610298741271156064322),(1583,127008492937366),(1602,2072769),(1612,16980385976),(1622,29319919527919614859411478),(1660,1603340847884836900),(1673,1974456),(1702,1080994217999245484),(1731,1157541660789178452),(1741,131956831281231),(1754,4612181467719021535264),(1790,1720443784716410942),(1793,4612194981816908103728),(1833,7748182557097831983063236356874284),(1898,2535563671855448907461402672087084),(1900,19647332235236435579535368)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696165 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x2a617281690091 0x622015c4ab0055 0x21a055c0230956 0x202043c0ed0126) (w 0x23404e8c5f038e 0x1e402b801a811b 0x29c06b807680f3 0xec0458096813b)) (q (w 0x241c18b82e500d6 0x22e020863514be 0x7fa03ec68700f9 0x11f204bc0410726) (w 0x1a400740ad8122 0x7404180ad1726 0x24c0768076801f 0x2b6090845c8127))) (q (q (w 0x3b62007c055001d 0x3b541dd82e90652 0x344a057c4af094e 0x2ce46080b18122) (w 0x1aac031400f801e 0x312c0da859902f2 0x48c36587590efe 0x1cd40c885a3009e)) (q (w 0x1ac0b48081062e 0x1e401c83d1006e 0x16fc032804300ae 0x10400880970fce) (w 0x1fbc11e852b0b9a 0x14404987e10fda 0x20c005803302b2 0x1a400e800f0bce)))) (q (q (q (w 0x1d2019c01d0106 0x234040831709b2 0x2e2000c0ed0002 0x36d412b40378596) (w 0x25c44f813709d6 0xdc01e832d0022 0x3c2e680830066 0x6440924039803a)) (q (w 0xf4404c8089062e 0xe401a85e700b2 0x29b201cc00f0066 0x4404b817b026e) (w 0x235446286350b42 0xf401b8c850072 0x3c041800b0066 0x2440004033803a))) (q (q (w 0x404f87ea8003 0x22e400780830096 0xcc45d88bd1102 0x1632000c01d0016) (w 0x2640b48037862e 0x2f04172805900ba 0x321405185a10b36 0x22ec2e6800110d6)) (q (w 0x3c2f380331172 0x600e80830016 0x20c02380690fd1 0x600e80011156) (w 0x882007c07f11bd 0xac44f4033815a 0xae00e88c7118a 0x12ac08f809d1959))))) (q (q (q (q (w 0x101a01cc4e30882 0x2c4007404386a2 0x1a1c54e400f803a 0x3c32380850b0e) (w 0x1dc57a818c801f 0x24401f807100b6 0x11bc00780f50082 0x3e00e80830002)) (q (w 0xc44538d871421 0x3c056804788de 0x3004003404f8002 0x1bfc51c87690ea6) (w 0x394c3db87b10f6a 0x21e406a808b094a 0x10c04880391146 0x50c015890b068e))) (q (q (w 0x18d4005800109c6 0x4023804f000f 0xca015c00f0106 0x219c43b8587038a) (w 0x3c015887500e6 0x1fa007c0550002 0x1fc03e402b8bce 0xce00e800f0bce)) (q (w 0x72c0ce82450011 0x143c1d484a11a9a 0xdf43e3874b00f6 0x9454b8999081e) (w 0x8e400a804b008a 0x219c14984e3047e 0x179c0058b391146 0x3c01880d5113e)))) (q (q (q (w 0x74019800108de 0x2e1c00180668013 0x1bd43bf831f0636 0x2440258999139e) (w 0x35459c8009047a 0x11bc01888671146 0x3c2f3800109c6 0x41a001c0330016)) (q (w 0x179c00186470d0e 0x12c4364009801e 0x7427181ab0156 0x56005845d0aba) (w 0x1c43681ab10dd 0x191c3438009002a 0x138c00580330006 0x7400785e70002))) (q (q (w 0x1f9a003c0130007 0x11bc01182930042 0xc165800f0002 0x2b240294009800e) (w 0x23c519879d1242 0x191c165832d014a 0xfac4624013803a 0x5a00ac01d113e)) (q (w 0x4c01e83eb0472 0x3c00180070012 0x29c02f40178002 0x5c06a85af001a) (w 0x3c00180070012 0xd4036400d8002 0x6ac06a85af0082 0x4c0058015001a)))))) (q (q (q (q (q (w 0x3c00180070012 0x230a001c00109c6 0xc46080031726 0x7400188c30056) (w 0x2600180b2800f 0x24845a780291bf9 0x22ec2e6800713ba 0x10400488b90016)) (q (w 0x3600e80030122 0x1d645e080a919f1 0x2c45d800d0f3a 0x22e400380090b42) (w 0x22003c01d0006 0x1c44e802300de 0x423780030032 0xe0488c988003))) (q (q (w 0x1e00e80b11195 0x3a404383dd0fe9 0x18405740098002 0x366c2ec8c27032e) (w 0xb5c3ea898700c2 0x2c46988d71126 0x1c09a8635068e 0xc0178291114e)) (q (w 0x2d0443a83210106 0x2c40008009116a 0x8945858986801b 0x13e4615800505d2) (w 0x34439814f09b2 0x224c25084a7095e 0x4409a8635068e 0xc84001802f0122)))) (q (q (q (w 0x2d0443a8291114e 0x22d4003800911a6 0x20c058800b0002 0x634578804c800b) (w 0xb9402c804907a2 0xc01780051132 0x2d0443a8009026a 0x2c404188b50002)) (q (w 0xfc01d4005803a 0x2003ca0905ca 0xc0004009805a 0x1fd40038004801b) (w 0x4006802f0012 0x80405880910082 0x28401140078162 0x1040028007114e))) (q (q (w 0x26058804b0122 0x140038027114d 0x80405880090fea 0x1e6c1e340058162) (w 0xa84152831701e2 0x17344528b4f0322 0xbc04387ed0fde 0x3a402080911932)) (q (w 0x7400280010016 0x4001802e800f 0x221404f88c48007 0x564041804b0016) (w 0x2600e8005000e 0x1e1451980dd0e61 0x1bec44488a1120a 0xc843168e030dee))))) (q (q (q (q (w 0x1411e85a10666 0x4404b8009068e 0x24402581590106 0x1c00580030c6a) (w 0x30a004c095000f 0x2a2470182e905e2 0x2d3c0c882a1062e 0x76c2e6852b114a)) (q (w 0x8fc00486350b42 0x1c45888ad000a 0x3600e804b0082 0x3411e801f0011) (w 0x21b2003c005000e 0x6a004c01d1682 0x2f0459482e500b2 0x17340d5859b09b2))) (q (q (w 0x14140488011025a 0x400380090b42 0x260018083000a 0x1445682050005) (w 0x1c434803d03b6 0x1e00e80090002 0x20c002823d1309 0x260258003000e)) (q (w 0xc0038c3d0149 0x7400280090106 0x65a08000801b 0xec0b480370135) (w 0x166c5e082e50092 0x11bc2e6800d01ea 0x20c0488041000e 0x24000886d0b42)))) (q (w 0x21bc00e8003000a 0x580090002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h60 h63 h64 h78 h91 h100 h108 h122 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3987,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1108 85),(R u101 Z1986 101),Z2906⟩,⟨⟨(R u78 Z284 78),Z4085,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1313 u58 58),(R (R Z2217 u108 108) u123 123),(R u124 Z3308 124)⟩,⟨(R (R Z588 u28 28) u44 44),Z1533,(R (R Z2433 u79 79) u127 127),Z3620⟩,⟨Z923,Z1785,(R u124 (R u100 Z2687 100) 124),Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4005,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1168 85),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z447 65),Z4117,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R u91 Z1389 91) u123 123),Z2329,Z3339⟩,⟨(R u78 Z720 78),(R u63 (R u15 Z1563 15) 63),(R Z2483 u108 108),Z3680⟩,⟨(R u91 Z971 91),(R u100 Z1854 100),Z2764,Z3875⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4027,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1202,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨⟨Z495,Z4137,Z495,Z495⟩,Z1434,(R u78 Z2365 78),Z3467⟩,⟨Z795,Z1641,Z2583,Z3742⟩,⟨Z1028,(R u101 Z1891 101),Z2797,Z3901⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,(R u57 Z1242 57),(R (R Z2141 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨Z521,(R u85 Z1493 85),Z2387,Z3557⟩,⟨(R u85 (R u65 Z862 65) 85),Z1712,(R Z2641 u123 123),Z3782⟩,⟨(R u85 Z1064 85),(R u101 Z1934 101),(R Z2853 u127 127),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1129,(R u101 Z1997 101),Z2911⟩,⟨⟨Z333,Z4089,Z333,Z333⟩,Z1326,Z2276,Z3317⟩,⟨Z597,(R u78 Z1540 78),Z2444,Z3641⟩,⟨Z929,(R u100 Z1797 100),(R u124 Z2691 124),Z3831⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4009,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1188,Z2046,(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z462,Z4122,Z462,Z462⟩,(R (R u91 Z1393 91) u123 123),Z2340,Z3352⟩,⟨(R u15 Z742 15),(R u91 Z1584 91),Z2488,Z3707⟩,⟨Z989,(R u100 Z1867 100),Z2768,Z3879⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4032,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1217,(R u57 Z2080 57),Z3178⟩,⟨⟨Z499,Z4143,Z499,Z499⟩,(R u124 Z1438 124),Z2369,Z3505⟩,⟨(R u78 Z815 78),Z1655,(R Z2593 u122 122),Z3756⟩,⟨Z1038,(R u101 Z1896 101),Z2804,Z3908⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4069,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2167 u108 108) u122 122),(R u63 Z3226 63)⟩,⟨(R u91 Z546 91),Z1504,(R u15 Z2391 15),Z3568⟩,⟨Z883,(R Z1735 u36 36),(R Z2646 u123 123),Z3787⟩,⟨(R u85 Z1069 85),(R u101 Z1941 101),Z2862,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1140 21),Z2019,(R u57 Z2926 57)⟩,⟨⟨Z405,Z4094,Z405,Z405⟩,(R Z1338 u122 122),(R u37 Z2285 37),Z3322⟩,⟨(R Z615 u108 108),(R u78 Z1545 78),(R Z2459 u64 64),Z3649⟩,⟨Z936,(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37),Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4017,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1193,Z2051,(R u124 (R (R Z3104 u108 108) u122 122) 124)⟩,⟨⟨Z474,Z4127,Z474,Z474⟩,(R u91 Z1425 91),(R Z2352 u14 14),Z3433⟩,⟨(R u15 Z749 15),Z1609,Z2541,Z3713⟩,⟨(R Z1010 u28 28),(R u37 Z1873 37),Z2777,Z3883⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1223,(R u121 Z2102 121),(R Z3183 u58 58)⟩,⟨⟨(R u78 Z503 78),Z4149,(R u78 Z503 78),(R u78 Z503 78)⟩,(R u21 Z1449 21),(R u78 Z2373 78),Z3512⟩,⟨(R u78 Z819 78),(R u37 (R u1 Z1666 1) 37),(R (R Z2615 u52 52) u59 59),Z3761⟩,⟨(R u21 Z1044 21),(R u37 Z1906 37),Z2813,Z3912⟩⟩,⟨⟨⟨Z181,Z4073,Z181,Z181⟩,(R u121 (R u91 Z1277 91) 121),Z2188,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u91 Z558 91),Z1515,(R u63 (R u15 Z2398 15) 63),Z3604⟩,⟨Z898,(R u100 Z1752 100),Z2677,Z3810⟩,⟨(R u21 Z1078 21),(R u37 Z1960 37),(R (R Z2880 u52 52) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4001,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1145 21),Z2026,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z440 65),Z4100,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u91 Z1372 91),(R u101 Z2313 101),Z3328⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1556 15),Z2469,Z3665⟩,⟨(R Z957 u27 27),(R u100 Z1845 100),(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4023,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1197,(R u100 Z2056 100),(R u57 Z3112 57)⟩,⟨⟨Z488,Z4133,Z488,Z488⟩,(R u124 (R u91 Z1429 91) 124),Z2358,Z3439⟩,⟨(R u15 Z785 15),(R (R Z1631 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3719⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1882 37),Z2792,Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4043,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1229,Z2117,Z3188⟩,⟨⟨(R u15 Z513 15),Z4155,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u85 Z1481 85),Z2382,Z3519⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R u65 Z1692 65) 101),(R (R Z2619 u52 52) u59 59),Z3775⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u63 Z2824 63),Z3920⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4081,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1305,(R (R Z2195 u44 44) u59 59),(R u124 Z3303 124)⟩,⟨Z567,(R Z1525 u14 14),Z2409,Z3616⟩,⟨Z903,Z1758,(R u124 Z2682 124),Z3820⟩,⟨(R u21 Z1085 21),(R u37 Z1970 37),(R (R Z2885 u52 52) u64 64),Z3981⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3988,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1109 85),(R u101 Z1987 101),Z2907⟩,⟨⟨(R u78 Z287 78),Z4086,(R u78 Z287 78),(R u78 Z287 78)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2219 u108 108) u123 123),(R u124 Z3309 124)⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1536 78),(R (R Z2434 u79 79) u127 127),Z3632⟩,⟨Z924,(R Z1787 u36 36),(R u124 Z2688 124),Z3828⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4006,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1170 85),(R u100 Z2043 100),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R u91 Z1390 91) u123 123),Z2330,Z3340⟩,⟨(R u78 Z722 78),(R u63 (R u15 Z1569 15) 63),(R Z2484 u108 108),Z3689⟩,⟨(R u91 Z980 91),(R u100 Z1856 100),Z2765,Z3876⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4028,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1213,(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨⟨(R u78 Z496 78),Z4139,(R u78 Z496 78),(R u78 Z496 78)⟩,(R u124 Z1435 124),Z2366,Z3491⟩,⟨Z796,Z1648,(R Z2588 u122 122),Z3746⟩,⟨Z1029,(R u101 Z1892 101),Z2799,Z3903⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4065,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u57 Z1245 57),(R (R Z2143 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨(R u15 Z530 15),Z1496,(R u63 Z2388 63),Z3563⟩,⟨(R u85 (R u65 Z868 65) 85),Z1729,(R Z2642 u123 123),Z3783⟩,⟨(R u85 Z1065 85),(R u101 Z1936 101),(R Z2856 u127 127),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1130 21),(R u101 Z1998 101),(R u57 Z2923 57)⟩,⟨⟨Z396,Z4090,Z396,Z396⟩,Z1328,(R u37 Z2278 37),Z3318⟩,⟨Z612,(R u78 Z1542 78),Z2450,Z3642⟩,⟨Z930,(R u100 Z1798 100),(R u124 (R u100 Z2693 100) 124),Z3832⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1189,(R u100 Z2048 100),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z463,Z4124,Z463,Z463⟩,(R u91 Z1421 91),Z2341,Z3353⟩,⟨(R u15 Z743 15),(R (R Z1603 u79 79) u127 127),(R u57 Z2490 57),Z3708⟩,⟨Z990,(R (R u100 Z1868 100) u108 108),Z2770,Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4035,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1218,(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z500,Z4144,Z500,Z500⟩,(R u124 Z1439 124),(R u78 Z2370 78),Z3508⟩,⟨(R u78 Z816 78),Z1657,Z2594,Z3758⟩,⟨Z1039,(R u101 Z1898 101),Z2806,Z3909⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4070,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1268 121),(R Z2168 u122 122),(R u63 Z3231 63)⟩,⟨Z547,Z1507,(R u63 (R u15 Z2392 15) 63),Z3569⟩,⟨Z894,(R u100 Z1749 100),Z2674,Z3789⟩,⟨(R u85 (R Z1075 u69 69) 85),Z1957,Z2863,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3998,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1142 21),Z2020,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),Z4095,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1339 u122 122),(R u101 Z2304 101),Z3323⟩,⟨(R Z616 u108 108),(R u78 Z1546 78),(R (R Z2460 u44 44) u64 64),Z3651⟩,⟨Z942,Z1808,(R u37 (R u21 Z2719 21) 37),Z3840⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4019,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1194,Z2052,Z3105⟩,⟨⟨Z475,Z4128,Z475,Z475⟩,(R u91 Z1426 91),(R Z2353 u14 14),Z3434⟩,⟨Z777,(R Z1627 u28 28),Z2551,Z3715⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1874 37),Z2778,Z3884⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1225,(R u121 Z2106 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u78 Z504 78),Z4150,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u21 Z1455 21),(R u78 Z2374 78),Z3514⟩,⟨Z820,(R u37 (R u1 Z1672 1) 37),(R (R Z2616 u52 52) u59 59),Z3762⟩,⟨(R u21 Z1045 21),(R u37 Z1907 37),(R u63 Z2814 63),Z3913⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4074,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1288,(R (R Z2191 u44 44) u59 59),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R Z560 u79 79),Z1518,(R u63 Z2399 63),Z3613⟩,⟨Z899,(R u100 Z1753 100),(R u124 Z2678 124),Z3816⟩,⟨(R u21 Z1080 21),(R u37 Z1961 37),(R (R Z2881 u52 52) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4002,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1157 85),Z2031,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z441 65),Z4114,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1375 91),(R u101 Z2316 101),Z3331⟩,⟨(R u78 Z709 78),(R u63 Z1557 63),Z2470,Z3666⟩,⟨(R Z962 u27 27),(R u100 Z1847 100),(R u101 (R u85 Z2745 85) 101),Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4024,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1199,Z2057,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z489,Z4134,Z489,Z489⟩,(R u124 (R u91 Z1430 91) 124),(R u78 Z2359 78),Z3446⟩,⟨(R u15 Z786 15),(R (R Z1632 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3721⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 (R Z1888 u5 5) 37),Z2793,Z3898⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1230,Z2135,Z3198⟩,⟨⟨Z516,Z4158,Z516,Z516⟩,(R u85 Z1482 85),Z2383,Z3521⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1698 65) 101),Z2630,Z3776⟩,⟨(R u85 Z1060 85),(R u37 Z1913 37),Z2829,Z3921⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4082,(R u100 Z186 100),(R u100 Z186 100)⟩,(R (R Z1310 u28 28) u58 58),Z2207,Z3304⟩,⟨Z570,Z1527,Z2413,Z3617⟩,⟨Z906,Z1763,(R u100 Z2683 100),Z3823⟩,⟨(R u85 Z1103 85),(R u37 Z1972 37),Z2887,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3989,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1111 85),(R u101 Z1995 101),Z2908⟩,⟨⟨(R u78 Z288 78),Z4087,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1316,(R (R Z2220 u108 108) u123 123),Z3310⟩,⟨(R (R Z590 u28 28) u44 44),Z1537,Z2435,Z3635⟩,⟨Z925,(R Z1788 u36 36),(R u100 Z2689 100),Z3829⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4007,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,(R u100 Z2044 100),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z455,Z4119,Z455,Z455⟩,(R (R u91 Z1391 91) u123 123),Z2332,Z3341⟩,⟨(R u78 Z723 78),(R u63 (R u15 Z1573 15) 63),(R Z2486 u108 108),Z3694⟩,⟨(R u91 Z982 91),(R (R u100 Z1865 100) u108 108),Z2766,Z3877⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4029,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1214,(R u57 Z2074 57),(R Z3155 u127 127)⟩,⟨⟨(R u78 Z497 78),Z4141,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u124 Z1436 124),Z2367,Z3500⟩,⟨Z797,Z1650,(R Z2589 u122 122),Z3747⟩,⟨Z1036,(R u101 Z1894 101),Z2802,Z3905⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4066,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u57 Z1254 57),(R (R Z2164 u108 108) u122 122),(R Z3210 u122 122)⟩,⟨(R u91 Z541 91),Z1500,(R u15 Z2389 15),Z3564⟩,⟨(R u85 (R u65 Z873 65) 85),Z1732,(R Z2644 u123 123),Z3784⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),(R Z2858 u127 127),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3995,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1131 21),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,(R Z1336 u122 122),(R u37 Z2281 37),Z3319⟩,⟨(R Z613 u108 108),(R u78 Z1543 78),(R (R Z2456 u44 44) u64 64),Z3644⟩,⟨Z932,(R u100 Z1799 100),Z2700,Z3833⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4013,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1190,(R u100 Z2049 100),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z469,Z4125,Z469,Z469⟩,(R u91 Z1423 91),Z2343,Z3359⟩,⟨(R u15 Z747 15),Z1606,(R u121 Z2516 121),Z3710⟩,⟨Z992,(R (R u100 Z1869 100) u108 108),Z2771,Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1219,(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z501,Z4146,Z501,Z501⟩,(R u124 Z1440 124),(R u78 Z2371 78),Z3509⟩,⟨(R u78 Z817 78),Z1658,Z2606,Z3759⟩,⟨Z1040,(R u101 Z1901 101),(R u63 Z2811 63),Z3910⟩⟩,⟨⟨⟨Z178,Z4071,Z178,Z178⟩,(R u121 Z1271 121),(R (R Z2169 u108 108) u122 122),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u91 Z548 91),Z1511,(R u63 Z2394 63),Z3570⟩,⟨Z896,(R u100 Z1750 100),(R u124 Z2675 124),Z3791⟩,⟨Z1076,Z1958,Z2869,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3999,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1143 21),Z2021,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z421 1),Z4096,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1340 u122 122),(R u101 Z2310 101),Z3325⟩,⟨(R Z617 u108 108),Z1548,(R (R Z2461 u44 44) u64 64),Z3661⟩,⟨Z943,Z1811,(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4020,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1195,(R u100 Z2054 100),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z479,Z4129,Z479,Z479⟩,(R u124 (R u91 Z1427 91) 124),(R Z2354 u14 14),Z3436⟩,⟨(R u15 Z783 15),(R (R Z1628 u28 28) u64 64),Z2560,Z3716⟩,⟨(R Z1012 u52 52),(R u37 Z1875 37),Z2790,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4041,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1226,(R u121 Z2109 121),Z3186⟩,⟨⟨Z505,Z4152,Z505,Z505⟩,(R u21 Z1458 21),(R u78 Z2375 78),Z3515⟩,⟨Z822,(R u37 (R u1 Z1677 1) 37),(R Z2617 u52 52),Z3763⟩,⟨(R u21 Z1052 21),(R u37 Z1908 37),(R u63 Z2815 63),Z3914⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4075,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1293,(R (R Z2193 u44 44) u59 59),(R u124 Z3301 124)⟩,⟨Z565,(R Z1521 u14 14),(R u63 (R u15 Z2401 15) 63),Z3614⟩,⟨Z900,(R u100 Z1754 100),(R u100 Z2679 100),Z3817⟩,⟨(R u21 Z1081 21),(R u37 Z1962 37),(R Z2883 u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4003,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1159 85),(R Z2033 u36 36),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z443 65),Z4115,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1378 91),(R u101 Z2320 101),Z3333⟩,⟨(R u78 Z710 78),(R u15 Z1561 15),Z2471,Z3668⟩,⟨(R u91 Z967 91),(R u100 Z1848 100),(R u101 (R u85 Z2746 85) 101),Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4025,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1200,Z2061,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u78 Z491 78),Z4135,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1432,Z2361,Z3449⟩,⟨(R u15 Z787 15),Z1636,(R (R Z2567 u52 52) u58 58),Z3722⟩,⟨Z1017,(R u101 Z1889 101),Z2794,Z3899⟩⟩,⟨⟨⟨Z149,Z4045,Z149,Z149⟩,Z1232,(R (R Z2138 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R u15 Z517 15),Z4159,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u85 Z1488 85),(R u63 Z2385 63),Z3524⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1703 65) 101),Z2636,Z3778⟩,⟨(R u85 Z1061 85),(R u101 Z1932 101),Z2838,Z3922⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4083,(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1311 u28 28) u58 58),Z2209,Z3306⟩,⟨Z576,(R u78 Z1529 78),(R (R Z2431 u79 79) u127 127),Z3618⟩,⟨Z920,Z1765,(R u124 Z2684 124),Z3825⟩,⟨(R u85 Z1106 85),Z1983,Z2893,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1112 85),(R u101 Z1996 101),Z2910⟩,⟨⟨(R u78 Z291 78),Z4088,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1325,(R (R Z2221 u108 108) u123 123),(R Z3314 u127 127)⟩,⟨(R (R Z591 u28 28) u44 44),(R u78 Z1538 78),Z2437,Z3639⟩,⟨Z927,(R u100 Z1796 100),(R u124 (R u100 Z2690 100) 124),Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4008,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1187,Z2045,(R u124 Z3096 124)⟩,⟨⟨Z459,Z4120,Z459,Z459⟩,(R (R u91 Z1392 91) u123 123),Z2335,Z3351⟩,⟨(R u15 Z741 15),(R u91 Z1580 91),(R Z2487 u108 108),Z3696⟩,⟨Z985,(R (R u100 Z1866 100) u108 108),Z2767,Z3878⟩⟩,⟨⟨⟨Z113,Z4030,Z113,Z113⟩,Z1216,(R u57 Z2076 57),Z3158⟩,⟨⟨(R u78 Z498 78),Z4142,(R u78 Z498 78),(R u78 Z498 78)⟩,Z1437,(R u78 Z2368 78),Z3501⟩,⟨(R u78 Z814 78),Z1653,(R Z2591 u122 122),Z3749⟩,⟨Z1037,(R u101 Z1895 101),Z2803,Z3907⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4068,(R u100 Z174 100),(R u100 Z174 100)⟩,(R Z1256 u27 27),(R (R Z2166 u108 108) u122 122),(R u63 Z3225 63)⟩,⟨Z542,Z1501,(R u63 Z2390 63),Z3566⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1734 u36 36),(R Z2645 u123 123),Z3786⟩,⟨(R u85 Z1068 85),(R u101 Z1939 101),Z2859,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3996,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1133 21),Z2011,(R u57 Z2925 57)⟩,⟨⟨Z404,Z4093,Z404,Z404⟩,(R Z1337 u122 122),(R u37 Z2284 37),Z3321⟩,⟨(R Z614 u108 108),Z1544,(R (R Z2458 u44 44) u64 64),Z3645⟩,⟨Z933,(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,(R u100 Z2050 100),(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124)⟩,⟨⟨Z473,Z4126,Z473,Z473⟩,(R u124 (R u91 Z1424 91) 124),Z2346,Z3432⟩,⟨(R u15 Z748 15),Z1608,Z2537,Z3712⟩,⟨Z995,(R (R u100 Z1870 100) u108 108),Z2776,Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4037,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1222,(R u121 Z2100 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u78 Z502 78),Z4148,(R u78 Z502 78),(R u78 Z502 78)⟩,Z1447,Z2372,Z3510⟩,⟨(R u78 Z818 78),Z1659,Z2610,Z3760⟩,⟨Z1041,(R u101 (R Z1904 u69 69) 101),Z2812,Z3911⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4072,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 (R u91 Z1274 91) 121),Z2170,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R u91 Z554 91),Z1513,(R u15 Z2395 15),Z3598⟩,⟨Z897,(R u100 Z1751 100),(R u100 Z2676 100),Z3792⟩,⟨(R u21 Z1077 21),(R u37 Z1959 37),Z2875,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4000,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1144 21),Z2025,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u91 Z1369 91),(R u101 Z2311 101),Z3327⟩,⟨(R (R Z643 u5 5) u14 14),Z1553,Z2464,Z3663⟩,⟨Z946,Z1817,(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨Z88,Z4021,Z88,Z88⟩,Z1196,(R u100 Z2055 100),(R u57 Z3111 57)⟩,⟨⟨(R u78 Z486 78),Z4131,(R u78 Z486 78),(R u78 Z486 78)⟩,(R u91 Z1428 91),(R Z2355 u14 14),Z3437⟩,⟨(R u15 Z784 15),(R (R Z1629 u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3718⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1879 37),Z2791,Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1228,Z2112,Z3187⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,(R u85 Z1475 85),Z2376,Z3517⟩,⟨Z830,(R u37 (R u1 Z1678 1) 37),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨(R u21 Z1053 21),(R u37 Z1910 37),(R u63 Z2823 63),Z3916⟩⟩,⟨⟨⟨Z184,Z4077,Z184,Z184⟩,Z1294,(R (R Z2194 u44 44) u59 59),(R u124 Z3302 124)⟩,⟨Z566,(R Z1524 u14 14),(R u63 (R u15 Z2402 15) 63),Z3615⟩,⟨Z901,Z1755,(R u124 (R u100 Z2681 100) 124),Z3818⟩,⟨(R u21 Z1083 21),(R u37 Z1969 37),(R (R Z2884 u52 52) u64 64),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4004,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1166 85),(R Z2034 u36 36),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z446 65),Z4116,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u91 Z1384 91),Z2325,Z3337⟩,⟨(R u78 Z713 78),(R u63 Z1562 63),(R Z2482 u108 108),Z3670⟩,⟨(R u91 Z970 91),(R u100 Z1850 100),Z2753,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1201,Z2064,(R u121 Z3137 121)⟩,⟨⟨(R u78 Z492 78),Z4136,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u124 Z1433 124),(R u78 Z2362 78),Z3460⟩,⟨Z794,Z1637,Z2579,Z3724⟩,⟨Z1019,(R u101 Z1890 101),Z2796,Z3900⟩⟩,⟨⟨⟨Z155,Z4046,Z155,Z155⟩,Z1235,(R (R Z2140 u44 44) u58 58),(R Z3206 u122 122)⟩,⟨⟨(R u15 Z519 15),Z4163,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u85 Z1490 85),(R u15 Z2386 15),Z3525⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1704 65) 101),Z2639,Z3780⟩,⟨(R u85 Z1062 85),(R u101 Z1933 101),Z2839,Z3923⟩⟩,⟨⟨⟨Z188,Z4084,Z188,Z188⟩,(R (R Z1312 u28 28) u58 58),Z2211,(R u124 Z3307 124)⟩,⟨(R Z587 u44 44),(R u78 Z1532 78),(R (R Z2432 u79 79) u127 127),Z3619⟩,⟨Z922,Z1782,(R u100 Z2685 100),Z3826⟩,⟨(R u85 Z1107 85),(R u101 Z1985 101),Z2899,Z3984⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
