import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2692196 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560312827956) (lf 57349) (lf 57349)) (lf 1925295) (lf 8781650092566125265038) (lf 8855504637150434525356)) (node (node (lf 11342585993) (lf 136354475212896) (lf 11342585993) (lf 11342585993)) (lf 1482805) (lf 51682885648454) (lf 16980582645)) (node (lf 5838725143) (lf 680003) (lf 6375989279) (lf 3350935)) (node (lf 811043) (lf 128106595147973) (lf 128108608413863) (lf 10939924496))) (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 15906218149) (lf 123709085573321) (lf 131407143362735)) (node (node (lf 113811198828687) (lf 16644923512) (lf 113811198828687) (lf 113811198828687)) (lf 16711590057) (lf 8255168603) (lf 16712114409)) (node (lf 1220745) (lf 97926090784102505085681668) (lf 53332622934096) (lf 3326245)) (node (lf 88255274414894044026257412) (lf 1679555) (lf 128108608430249) (lf 92369580261406))) (node (node (node (lf 7231862348606289805445) (lf 116561655005256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1450033) (lf 8855378520966094717072) (lf 141303419347153)) (node (lf 1204243) (lf 8389107771) (lf 8389369947) (lf 68727664771132)) (node (lf 6241624097) (lf 47834058006599) (lf 6913040483) (lf 3178821)) (node (lf 6912598055) (lf 3984911095072614285324) (lf 9150666052578913616040) (lf 12080930868))) (node (node (node (lf 13355901063) (lf 131955623329876) (lf 13355901063) (lf 13355901063)) (lf 132503030849681) (lf 51132995510293) (lf 2023669)) (node (lf 3556941829) (lf 138551150198964) (lf 139103053717709) (lf 901214)) (node (lf 270367) (lf 127007083520135) (lf 9003074085041039229124) (lf 3277139)) (node (lf 26391030841352) (lf 6375989319) (lf 62129722466349) (lf 11274838056)))) (node (node (node (node (lf 9518817198302440767492) (lf 126455917625396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288703013) (lf 62128917192783) (lf 7584211047)) (node (node (lf 9887797121270329483268) (lf 15772450916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 29140413874196) (lf 423386199232135190) (lf 16980549861)) (node (lf 14429642899) (lf 1728707) (lf 123710025162959) (lf 3211535)) (node (lf 1859747) (lf 1044949476249747652) (lf 9076843046387410583718) (lf 13087408144))) (node (node (node (lf 4630683653) (lf 15435874371) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 123709085573265) (lf 1974385)) (node (node (lf 44533509398543) (lf 138554572243056) (lf 44533509398543) (lf 44533509398543)) (lf 1531963) (lf 14832853147) (lf 1024123)) (node (lf 102815008776339) (lf 125908377215173) (lf 123710025212065) (lf 3326247)) (node (lf 125906229502117) (lf 1794255) (lf 136904835899593) (lf 109961766567966))) (node (node (node (lf 4764803079) (lf 126457259802696) (lf 4764803079) (lf 4764803079)) (lf 7583703087) (lf 6107603027) (lf 9445818464107210014896)) (node (lf 10134659219) (lf 4094074925) (lf 6510321741) (lf 141304224653501)) (node (lf 1302559) (lf 56629748359175) (lf 1876069) (lf 3227975)) (node (lf 127005338443943) (lf 14027432077) (lf 876643) (lf 13423108168))) (node (node (node (lf 40134925950983) (lf 125358687682646) (lf 40134925950983) (lf 40134925950983)) (lf 132503030800529) (lf 414377900465750036) (lf 2007219)) (node (lf 10182981059645083369476) (lf 12819316894) (lf 1826911) (lf 141303956250849)) (node (lf 6509830175) (lf 127008023044231) (lf 9003074083391570215076) (lf 3178861)) (node (lf 15637749897) (lf 7449731087) (lf 110016824881924623630630956) (lf 117659019165736)))) (node (node (node (node (lf 1597573) (lf 136351522422836) (lf 1597573) (lf 1597573)) (lf 7315234853) (lf 53331750395921) (lf 7584210991)) (node (node (lf 112161729912964) (lf 15435915366) (lf 112161729912964) (lf 112161729912964)) (lf 12148056213) (lf 1108007568553951382) (lf 16443547829)) (node (lf 118208171532435) (lf 55530505183301) (lf 122609976598687) (lf 3211543)) (node (lf 29139809902597) (lf 1044949476249731208) (lf 136904835916005) (lf 123154966773776))) (node (node (node (lf 11074084997) (lf 1597547) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 114912724066449) (lf 62129722499121)) (node (lf 88520417992841) (lf 12685107355) (lf 14698569883) (lf 1007675)) (node (lf 119857371898002) (lf 117111747289221) (lf 123709890896033) (lf 3260715)) (node (lf 8412526040113757855906) (lf 1053962173398220994) (lf 136905372803241) (lf 125354929586206))) (node (node (node (lf 9597689991) (lf 136352864600136) (lf 9597689991) (lf 9597689991)) (lf 7583703085) (lf 102157552558725185994768402) (lf 9445818463007429755056)) (node (lf 12013723795) (lf 8389107757) (lf 8389369941) (lf 9445872513900345000124)) (node (lf 88521357615255) (lf 98530627489893313900199942) (lf 59380406698020) (lf 3195211)) (node (lf 1035923583015338118) (lf 15906611405) (lf 1925347) (lf 15302156388))) (node (node (node (lf 9731907719) (lf 131955757547606) (lf 9731907719) (lf 9731907719)) (lf 434227) (lf 990909030104334484) (lf 2023603)) (node (lf 12147925125) (lf 491568) (lf 6510338135) (lf 3162371)) (node (lf 6509830161) (lf 1646665) (lf 61029808365607) (lf 3244399)) (node (lf 876591) (lf 16040730831) (lf 139104396091621) (lf 11275165736)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 62128917192721) (lf 110620845065368920025317422)) (node (node (lf 96217938927759) (lf 138553901154406) (lf 96217938927759) (lf 96217938927759)) (lf 409622) (lf 1794139) (lf 16577781975)) (node (lf 1237141) (lf 55530236715013) (lf 1843297) (lf 3178789)) (node (lf 55528894341157) (lf 745551) (lf 132506789404873) (lf 131951059927056))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (lf 11745419407) (lf 123709085524113) (lf 62129655382064)) (node (lf 7674638247921714299016) (lf 9224227824150620029082) (lf 53332555817045) (lf 2072701)) (node (lf 6241394715) (lf 8412634141899923931268) (lf 9445746397716005126304) (lf 3211569)) (node (lf 56628003282983) (lf 7315529805) (lf 9150666052579048063144) (lf 131951999451166))) (node (node (node (lf 10134610055) (lf 125358553464916) (lf 10134610055) (lf 10134610055)) (lf 7583703057) (lf 14698602707) (lf 811091)) (node (lf 1220629) (lf 8389107757) (lf 139103053766869) (lf 8255299679)) (node (lf 8191210140627843104910) (lf 127007486189767) (lf 130307497681093) (lf 3342667)) (node (lf 26940786663433) (lf 1695823) (lf 62129722662989) (lf 16107462768))) (node (node (node (lf 13490004103) (lf 126458870415456) (lf 13490004103) (lf 13490004103)) (lf 417811) (lf 1098999269653250196) (lf 1859795)) (node (lf 1237015) (lf 4026925088) (lf 6376087639) (lf 3252619)) (node (lf 15100813457) (lf 40136872591368) (lf 56631426072614) (lf 3252619)) (node (lf 1532077) (lf 13893165199) (lf 139104396091565) (lf 138549740404776))))) (node (node (node (node (node (lf 548869) (lf 117659824472116) (lf 548869) (lf 548869)) (lf 1532067) (lf 1712209) (lf 9298240007368015970476)) (node (node (lf 13490069641) (lf 138553498501216) (lf 13490069641) (lf 13490069641)) (lf 33538661720085) (lf 51682885648406) (lf 16712114405)) (node (lf 5838659591) (lf 811075) (lf 105784551419033653416149022) (lf 3211529)) (node (lf 1351843) (lf 128107132035271) (lf 9076870068535266394310) (lf 92368640737296))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 12684992653) (lf 132505178595529) (lf 1080995317913796814)) (node (node (lf 783713206245908614) (lf 16912449643) (lf 783713206245908614) (lf 783713206245908614)) (lf 2039989) (lf 4501428942933745877018) (lf 17249018089)) (node (lf 1319049) (lf 97926681079912863791333380) (lf 53332622934048) (lf 3211559)) (node (lf 125905692598437) (lf 1794253) (lf 136905372803301) (lf 98966650126366))) (node (node (node (lf 1105927) (lf 117661166649416) (lf 1105927) (lf 1105927)) (lf 3288719401) (lf 8855446076609906966672) (lf 141303419314353)) (node (lf 1543675923) (lf 4094124085) (lf 53332555767885) (lf 563017030879117372)) (node (lf 6241624085) (lf 56630151028807) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 6912532487) (lf 14027432133) (lf 1925227) (lf 548899))) (node (node (node (lf 13356032135) (lf 136353669906516) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 50583239802948) (lf 2056437)) (node (lf 5704425477) (lf 138551150198956) (lf 1008927827197329612) (lf 141304224751857)) (node (lf 6509830175) (lf 127008023109831) (lf 9003074085041039229092) (lf 3211615)) (node (lf 26391030824968) (lf 7449731143) (lf 68726792429645) (lf 13087604776)))) (node (node (node (node (lf 1106053) (lf 12080472116) (lf 1106053) (lf 1106053)) (lf 4094042157) (lf 53331750395977) (lf 62129856897103)) (node (node (lf 112709673787525) (lf 131956697071716) (lf 112709673787525) (lf 112709673787525)) (lf 32988905898004) (lf 122609976533143) (lf 16980549845)) (node (lf 10671546503) (lf 1859779) (lf 123710025162911) (lf 3277077)) (node (lf 1351717) (lf 936859236700815496) (lf 9076870068535266164902) (lf 109960827043856))) (node (node (node (lf 4630814725) (lf 15436636262) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 132505178595473) (lf 62129856946257)) (node (node (lf 26940249612297) (lf 138555109113976) (lf 26940249612297) (lf 26940249612297)) (lf 4094124083) (lf 14967070931) (lf 8389615707)) (node (lf 120407194820755) (lf 117111478853765) (lf 123710025113761) (lf 3162411)) (node (lf 125905692565637) (lf 1925327) (lf 136904835899561) (lf 116558836432926))) (node (node (node (lf 2617434119) (lf 13422649416) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 5704933395) (lf 8892402629997261095088)) (node (lf 10403094675) (lf 499765) (lf 8389402717) (lf 139104127525053)) (node (lf 18144022454295) (lf 56630687948871) (lf 59930162520101) (lf 3293511)) (node (lf 127004935774343) (lf 14832738501) (lf 1007723) (lf 14228414548))) (node (node (node (lf 40134925950981) (lf 126458199326806) (lf 40134925950981) (lf 40134925950981)) (lf 797232803100295312) (lf 50583239688212) (lf 2056439)) (node (lf 12147925139) (lf 12819218590) (lf 53332690034775) (lf 141304157634800)) (node (lf 270353) (lf 7896134315035445444742) (lf 9003074085041038983332) (lf 3309933)) (node (lf 8560081976655523119240) (lf 4058707078566841466894) (lf 110016382146554406048989228) (lf 123156577386536)))) (node (node (node (node (lf 1204359) (lf 138550545711156) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 62128917192777) (lf 7449927759)) (node (node (lf 9961593105863934074886) (lf 15772467302) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 103915996881045) (lf 1108003719927611542) (lf 16443416757)) (node (lf 118208171532423) (lf 42336097181701) (lf 1008928926708973774) (lf 3227927)) (node (lf 55528894308389) (lf 647245) (lf 128108608659657) (lf 125353990062096))) (node (node (node (lf 13221568645) (lf 1925315) (lf 13221568645) (lf 13221568645)) (lf 11879702695) (lf 132506252353741) (lf 62129789829200)) (node (lf 114908697059465) (lf 12819325083) (lf 16846119067) (lf 16980599003)) (node (lf 119859250970779) (lf 125907840311429) (lf 1153045214564942032) (lf 3309867)) (node (lf 8412526040113556504708) (lf 1679437) (lf 132506789159081) (lf 126454441230366))) (node (node (node (lf 10134560903) (lf 138551887888456) (lf 10134560903) (lf 10134560903)) (lf 3288670225) (lf 14430150867) (lf 1007715)) (node (lf 12013756563) (lf 1024061) (lf 8389369933) (lf 9445872513899808129212)) (node (lf 122606218043535) (lf 98531217785703672605851654) (lf 55531914428452) (lf 3244363)) (node (lf 1384489) (lf 14832738445) (lf 2056427) (lf 15436374118))) (node (node (node (lf 92918464454791) (lf 136353804124246) (lf 92918464454791) (lf 92918464454791)) (lf 3959857203) (lf 1098999269653364884) (lf 2056419)) (node (lf 14295408773) (lf 491552) (lf 53332690001951) (lf 3187075)) (node (lf 10805829777) (lf 44535120453701) (lf 61029808136231) (lf 3285391)) (node (lf 10994736881380318609442) (lf 14027448463) (lf 132507057823949) (lf 15771959336)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 101553310987325458780586000) (lf 132507192058063)) (node (node (lf 113810124972175) (lf 16107044971) (lf 113810124972175) (lf 113810124972175)) (lf 3355754518) (lf 6376104027) (lf 2039929)) (node (lf 1319063) (lf 55531042086981) (lf 53332690051153) (lf 3195173)) (node (lf 55528894275589) (lf 876635) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 16040452263) (lf 132505178546321) (lf 132507192107241)) (node (lf 7674638256168252850316) (lf 1548349) (lf 6510321755) (lf 68727732019293)) (node (lf 4093911061) (lf 8412670170696942895236) (lf 1153045214564843680) (lf 3244337)) (node (lf 2751782919) (lf 6241755205) (lf 8855486620552901755048) (lf 136350046027806))) (node (node (node (lf 11208351879) (lf 126458065109076) (lf 11208351879) (lf 11208351879)) (lf 91882494582086001678942224) (lf 14430134419) (lf 811059)) (node (lf 3556941843) (lf 139100906021045) (lf 123709890928845) (lf 8188182622)) (node (lf 8191210140627843072142) (lf 113812943986823) (lf 130307766132933) (lf 3178833)) (node (lf 26940786647049) (lf 5436465223) (lf 62129722662957) (lf 16644333688))) (node (node (node (lf 9731907717) (lf 15033262176) (lf 9731907717) (lf 9731907717)) (lf 12550840499) (lf 1761367) (lf 1859763)) (node (lf 2080563219) (lf 1597507) (lf 6376087583) (lf 3260675)) (node (lf 303139) (lf 43985364631560) (lf 60480052314150) (lf 3187075)) (node (lf 1925293) (lf 16040845519) (lf 132507057627309) (lf 12080144436))))) (node (node (node (node (node (lf 548871) (lf 123157382692916) (lf 548871) (lf 548871)) (lf 1925307) (lf 53331750412361) (lf 9298226494919463764140)) (node (node (lf 110512261177481) (lf 126459138850916) (lf 110512261177481) (lf 110512261177481)) (lf 32988906012708) (lf 47834259308566) (lf 16712114389)) (node (lf 10256777031044682629126) (lf 1614019) (lf 123710025195735) (lf 3326217)) (node (lf 1368227) (lf 114912455614601) (lf 9076870068535266394278) (lf 98965710602256))) (node (node (node (lf 4630585349) (lf 15301640259) (lf 4630585349) (lf 4630585349)) (lf 15906349229) (lf 114912858284177) (lf 1080995317913600174)) (node (node (lf 927837190414786694) (lf 16913358972) (lf 927837190414786694) (lf 927837190414786694)) (lf 2039977) (lf 14967087323) (lf 1153058410315284712)) (node (lf 87970997764232) (lf 117111747322053) (lf 53332622835744) (lf 3227943)) (node (lf 125906229469349) (lf 1925325) (lf 132506789388489) (lf 10603749406))) (node (node (node (lf 1543577607) (lf 123158724870216) (lf 1543577607) (lf 1543577607)) (lf 62125695688745) (lf 1728595) (lf 132506789224625)) (node (lf 5570207763) (lf 68723570860085) (lf 68725987057749) (lf 68726725247036)) (node (lf 6241624077) (lf 56630687899719) (lf 15504023779) (lf 3293509)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 893035) (lf 1335363))) (node (node (node (lf 7305658333200028598407) (lf 138552693194836) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833321) (lf 50583239802900) (lf 2007267)) (node (lf 5704687637) (lf 138551150149804) (lf 1135030266232520908) (lf 141304224751841)) (node (lf 2214846481) (lf 118211393151111) (lf 8707908163813707907236) (lf 3318163)) (node (lf 11879653541) (lf 5302181903) (lf 68726792429613) (lf 109962437656616)))) (node (node (node (node (lf 1204357) (lf 15772057652) (lf 1204357) (lf 1204357)) (lf 7315267629) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 112711552868493) (lf 136354743648356) (lf 112711552868493) (lf 112711552868493)) (lf 12685058213) (lf 1108007568553951430) (lf 16980549813)) (node (lf 14429708439) (lf 1613893) (lf 123710025097375) (lf 3293461)) (node (lf 29140078370853) (lf 1044945627757707400) (lf 9076870067985174806694) (lf 116557896908816))) (node (node (node (lf 9463472261) (lf 876611) (lf 9463472261) (lf 9463472261)) (lf 3288719375) (lf 123709085556937) (lf 62129856946225)) (node (lf 44532435656713) (lf 8254890043) (lf 16846151899) (lf 8389615675)) (node (lf 120409073868947) (lf 125907571875973) (lf 141302345490593) (lf 3195179)) (node (lf 125906229436549) (lf 1794243) (lf 128108474212521) (lf 117658348077086))) (node (node (node (lf 4764917767) (lf 15772221512) (lf 4764917767) (lf 4764917767)) (lf 62125695672361) (lf 6107619411) (lf 9445818464107209818288)) (node (lf 12013707411) (lf 8389107765) (lf 68725718556749) (lf 9445872513900345131228)) (node (lf 52229017165847) (lf 56630151012359) (lf 59930162274341) (lf 3342663)) (node (lf 127005338427527) (lf 15906480325) (lf 1941739) (lf 14362632278))) (node (node (node (lf 40134926016521) (lf 14362173526) (lf 40134926016521) (lf 40134926016521)) (lf 1080961229026328744) (lf 121510330671253) (lf 2023651)) (node (lf 14295408787) (lf 4094042145) (lf 6510338139) (lf 141304157634784)) (node (lf 6509830161) (lf 8486430125394151096454) (lf 1892455) (lf 3342701)) (node (lf 876589) (lf 14027448519) (lf 110016824881924623630434348) (lf 125355600674856)))) (node (node (node (node (lf 1335431) (lf 13422362691) (lf 1335431) (lf 1335431)) (lf 11879686309) (lf 53331750363153) (lf 7449927727)) (node (node (lf 87420906365063) (lf 131956831289446) (lf 87420906365063) (lf 87420906365063)) (lf 9002857884217955877012) (lf 1108007568553853078) (lf 16712130791)) (node (lf 963857191810515078) (lf 55531042054213) (lf 1008928926708908190) (lf 3277079)) (node (lf 55528088969221) (lf 630851) (lf 128108608659625) (lf 126453501706256))) (node (node (node (lf 10000375941) (lf 16107044931) (lf 10000375941) (lf 10000375941)) (lf 12819243183) (lf 123709085556881) (lf 62129789829168)) (node (lf 6493974569610265067656) (lf 12550824091) (lf 9224371956933029675162) (lf 16980598971)) (node (lf 119859250946194) (lf 125908377182341) (lf 1013431976714698912) (lf 3326251)) (node (lf 1368103) (lf 5436448837) (lf 136904835670185) (lf 10604077086))) (node (node (node (lf 11208302727) (lf 117661971955796) (lf 11208302727) (lf 11208302727)) (lf 7583703081) (lf 14698586323) (lf 1007699)) (node (lf 14161240211) (lf 68723570810925) (lf 123709890978005) (lf 9335178535360133824700)) (node (lf 8191075032088930599054) (lf 98531217821735768159698950) (lf 59380406452260) (lf 3260747)) (node (lf 26940786663461) (lf 15906480269) (lf 1941613) (lf 1335403))) (node (node (node (lf 110510650499207) (lf 138552827412566) (lf 110510650499207) (lf 110510650499207)) (lf 3557187603) (lf 1098995421161226388) (lf 2056403)) (node (lf 14295670933) (lf 4026925088) (lf 6510338127) (lf 3195139)) (node (lf 15100813471) (lf 43985364631620) (lf 60480052543558) (lf 3309935)) (node (lf 1433773) (lf 14966972615) (lf 132507057823917) (lf 131952670539816)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 101553901283135817486237712) (lf 132507192058031)) (node (node (lf 96217938911367) (lf 16108052592) (lf 96217938911367) (lf 96217938911367)) (lf 311318) (lf 6241869907) (lf 16712130793)) (node (lf 1237129) (lf 46734412128261) (lf 53332689952801) (lf 3227941)) (node (lf 88253503491431971867082756) (lf 12175328519692063703106) (lf 136904835915977) (lf 138548129792016))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 12819226767) (lf 132506252353681) (lf 132507192107217)) (node (lf 7674638256168252850312) (lf 4094124085) (lf 68725718605909) (lf 68727664902236)) (node (lf 6241394709) (lf 8412670172895966150788) (lf 1153045214430625952) (lf 3309873)) (node (lf 6912548903) (lf 7315497029) (lf 9150634525732254580904) (lf 138549069316126))) (node (node (node (lf 13355835527) (lf 14227955796) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 14698569875) (lf 679987)) (node (lf 5704425491) (lf 139100905971885) (lf 139103322218709) (lf 999534)) (node (lf 8191210140077751713934) (lf 127008023060679) (lf 128108474179749) (lf 3211601)) (node (lf 26391030841380) (lf 6376005711) (lf 68727060930637) (lf 16912769148))) (node (node (node (lf 11342520453) (lf 15772418144) (lf 11342520453) (lf 11342520453)) (lf 12148170899) (lf 52232641470487) (lf 1728691)) (node (lf 5838659603) (lf 565315) (lf 6376054863) (lf 3293443)) (node (lf 319523) (lf 43985364615176) (lf 495452590436827174) (lf 3219847)) (node (lf 1433763) (lf 14966972559) (lf 139104127590605) (lf 13087703092))))) (node (node (node (node (node (lf 548883) (lf 125356405981236) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 62127843434569) (lf 1957999)) (node (node (lf 13490266249) (lf 15301697636) (lf 13490266249) (lf 13490266249)) (lf 32988906012692) (lf 51682885550102) (lf 16712114357)) (node (lf 10671546515) (lf 1630403) (lf 123710025195679) (lf 3293453)) (node (lf 1466531) (lf 128107132035269) (lf 8781695141208057757862) (lf 9664225296))) (node (node (node (lf 2483200005) (lf 15302418532) (lf 2483200005) (lf 2483200005)) (lf 15906218125) (lf 132506252353743) (lf 1076488969238724782)) (node (node (lf 927837191354310790) (lf 136355548954736) (lf 927837191354310790) (lf 927837191354310790)) (lf 16644473000) (lf 16846135515) (lf 2056315)) (node (lf 1269787) (lf 125907840344261) (lf 53332488618016) (lf 3309863)) (node (lf 125905424130181) (lf 1695939) (lf 132506789388457) (lf 13087522846))) (node (node (node (lf 2617319431) (lf 125357748158536) (lf 2617319431) (lf 2617319431)) (lf 3288719377) (lf 5839167571) (lf 9445818464107210014928)) (node (lf 3422740499) (lf 8389107771) (lf 6510321749) (lf 141304224653533)) (node (lf 414348759649124364) (lf 47833655336967) (lf 8634112179769926238370) (lf 3211591)) (node (lf 96218610196615) (lf 15906513101) (lf 909419) (lf 1597603))) (node (node (node (lf 1122313) (lf 123159664394326) (lf 1122313) (lf 1122313)) (lf 132503030833297) (lf 46734747664404) (lf 2007251)) (node (lf 46732801122309) (lf 12819316910) (lf 1135028616763703500) (lf 141304224686305)) (node (lf 53328528793617) (lf 127007486173319) (lf 9003056068993060733092) (lf 3309923)) (node (lf 15637815465) (lf 7449862223) (lf 110016824881924623630630988) (lf 116559507521576)))) (node (node (node (node (lf 1335429) (lf 131953475846196) (lf 1335429) (lf 1335429)) (lf 4094009381) (lf 62128917192781) (lf 7584211023)) (node (node (lf 94567664820356) (lf 138553766936676) (lf 94567664820356) (lf 94567664820356)) (lf 12685058197) (lf 999917328870719638) (lf 16443547861)) (node (lf 14429642887) (lf 46734412161093) (lf 122610245099679) (lf 3162391)) (node (lf 55528357437477) (lf 1044949476249747592) (lf 132506789404901) (lf 117657408552976))) (node (node (node (lf 10000343173) (lf 1925187) (lf 10000343173) (lf 10000343173)) (lf 7449485359) (lf 132505178579145) (lf 62129856716849)) (node (lf 2951695242168969035784) (lf 549472143847866394) (lf 14967070875) (lf 1007707)) (node (lf 102265185853586) (lf 125908377247941) (lf 141302345474257) (lf 3244331)) (node (lf 6641602578041397330052) (lf 1925339) (lf 136905372803273) (lf 123155906297886))) (node (node (node (lf 4765048839) (lf 131954818023496) (lf 4765048839) (lf 4765048839)) (lf 3288702993) (lf 5839151123) (lf 9445818464106941382832)) (node (lf 10403111059) (lf 499757) (lf 6241820749) (lf 9445872513900345131196)) (node (lf 423355959239458830) (lf 56630687883271) (lf 59380406698052) (lf 3162443)) (node (lf 783718705347707014) (lf 13758931085) (lf 1958123) (lf 15033720928))) (node (node (node (lf 9740061023700435124228) (lf 15772336214) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1466419) (lf 1098999269653364932) (lf 2023635)) (node (lf 117110136283283) (lf 4026925088) (lf 53332690001999) (lf 141303889133792)) (node (lf 794657) (lf 8486466157489704943750) (lf 61029808365639) (lf 3211631)) (node (lf 483375) (lf 14966989007) (lf 110016824868412175078228012) (lf 126455112319016)))) (node (node (node (node (lf 1597575) (lf 13423370312) (lf 1597575) (lf 1597575)) (lf 12685025453) (lf 62127843385361) (lf 7449731119)) (node (node (lf 113809185431687) (lf 136354877866086) (lf 113809185431687) (lf 113809185431687)) (lf 409638) (lf 9076798001593970114710) (lf 16712130775)) (node (lf 10134659209) (lf 46734143692805) (lf 1004422578034032798) (lf 3326231)) (node (lf 29140078338053) (lf 647235) (lf 136905372803303) (lf 15771762704))) (node (node (node (lf 11074117765) (lf 16107724912) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 132506252353737) (lf 62129789599792)) (node (lf 7674566190327676371080) (lf 16845856923) (lf 1810525) (lf 16846119099)) (node (lf 4093911067) (lf 7822338331541218279556) (lf 1153045214564941984) (lf 3178801)) (node (lf 3154452519) (lf 6241787981) (lf 9150666052579048063176) (lf 15771877406))) (node (node (node (lf 13355786375) (lf 123159530176596) (lf 13355786375) (lf 13355786375)) (lf 62125695639569) (lf 14295916691) (lf 1007667)) (node (lf 7748434236364146507923) (lf 8389107765) (lf 139103322218715) (lf 9445872510601273245884)) (node (lf 8191210140627843104918) (lf 118211393167559) (lf 130307766132963) (lf 3293515)) (node (lf 22542605918217) (lf 8707854109071898083468) (lf 68727060930661) (lf 1925283))) (node (node (node (lf 11342520455) (lf 125359358771296) (lf 11342520455) (lf 11342520455)) (lf 483379) (lf 9003002017000365523092) (lf 2056371)) (node (lf 117110136283269) (lf 393248) (lf 6510338079) (lf 3227907)) (node (lf 123705863954577) (lf 360328107062231048) (lf 60480052543526) (lf 3342703)) (node (lf 1417379) (lf 16040714439) (lf 139104396091597) (lf 136350717116456)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 11611185293) (lf 101553901350691461298487312) (lf 132507191861423)) (node (node (lf 113810124955783) (lf 16643981419) (lf 113810124955783) (lf 113810124955783)) (lf 1482921) (lf 6376087635) (lf 17249018101)) (node (lf 1319061) (lf 55531042021381) (lf 53332555735073) (lf 3309861)) (node (lf 88255274378863047984037892) (lf 1695949) (lf 136904835915945) (lf 10940039198))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 16040452239) (lf 8855446076609906966728) (lf 132507057856721)) (node (lf 7674638256168252833928) (lf 499771) (lf 6241869909) (lf 68727664902204)) (node (lf 4093911053) (lf 1630279) (lf 1859683) (lf 3350935)) (node (lf 56627600613383) (lf 7315628109) (lf 9150666052579047833768) (lf 11275624488))) (node (node (node (lf 11208417415) (lf 15772319828) (lf 11208417415) (lf 11208417415)) (lf 132503030849705) (lf 1744981) (lf 67076786634802)) (node (lf 46732801122323) (lf 103916332548268) (lf 139103322218701) (lf 999518)) (node (lf 1318945) (lf 118210990497927) (lf 130307497435301) (lf 3293521)) (node (lf 22542538801160) (lf 7449747535) (lf 68727060930605) (lf 98967321215016))) (node (node (node (lf 13490004101) (lf 131956428636256) (lf 13490004101) (lf 13490004101)) (lf 837768498751226002) (lf 52232641372183) (lf 9224480056518695862450)) (node (lf 2080563207) (lf 581699) (lf 6376054815) (lf 3326211)) (node (lf 417827) (lf 114912455614661) (lf 131407277777095) (lf 86871082516496)) (node (lf 1532079) (lf 16040714383) (lf 139104127590573) (lf 109963242962996))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1202456c16105e5 0x13bc24048af868a 0x1aa436f48b18696 0x22d622384829167) (w 0x22de35e865508c5 0x1b4a45cc6550dbd 0x22ca369c6d70cc6 0x19942b546d789ee)) (q (w 0x6dc14b45658aca 0x1c64397819f03e6 0x1bc437b86f30df2 0x182436e456b8012) (w 0x17c401e83388de3 0x1acc366846f08e6 0x4ba379c4550d16 0x195c14c48bb8196))) (q (q (w 0xec245fc6df117b 0x120a460c50d0a0e 0x199c23848c38cba 0x19d4239447188f2) (w 0xa6223cc68b0d9a 0x231e08088c584e2 0x1b02464c44708c9 0x42c00e48cb8d52)) (q (w 0x40424248cd820e 0x1252468c447119f 0xd5c247c48f0cde 0xcac23a44958a12) (w 0x201a46ac0f711a7 0x235e40788130be2 0x218443285f110b1 0x236e33586cc91b3)))) (q (q (q (w 0x11ca46ec5410ae9 0x1df43a848df81ea 0x238e34086a491c3 0x1fda472c6850d49) (w 0x23a614f88e78546 0x1582475c6590aa5 0x16b42b048ed8be2 0x23c61ae849291df)) (q (w 0x1242479c6a90db5 0x195436d48f58a16 0xc9423748f78902 0x23ee223846691f3) (w 0x204247ec6a90db9 0x23a647487df054a 0x123a46fc69311bd 0x1c4408248ff86be))) (q (q (w 0x240e13882889203 0x14f2482c32508e1 0x3d43ef4907886e 0x1a0440949098fce) (w 0x3d443146878d0e 0x17c4369490b9022 0x1a043458862921b 0x1a343458800921f)) (q (w 0x203c07a88609223 0x1ccc3b287569227 0x23da48ac1f3073a 0x1cd21f2c3e507d2) (w 0x11ca1f4c1f30e02 0x22e4240473588a6 0x245e32d855291ef 0x24663f4829f1005))))) (q (q (q (q (w 0x1b82389c7790e25 0xf0c1c7491b8c12 0x1c0438b491d871a 0x1f6c41d801c8e2f) (w 0x247e2fb86d29077 0x24862eb86090c65 0x1b4a491c52d0da1 0x141447f49258baa)) (q (w 0x24a6285848e924f 0x191a495c6af0dbd 0x195c36f492d8be2 0x24c635984b4925f) (w 0x14ca499c4df0da1 0x1974233493589be 0x1cce39981f2926f 0xec249cc3f70c4d))) (q (q (w 0xfd449dc4a50796 0x1b8249ec53b0a7a 0x22e4241493f8c0e 0x1e7c3d3801c9283) (w 0x43408781090f4f 0x207c46687ac9287 0x1eaa4a1c9430f9a 0x233640d87cb119a)) (q (w 0x25161b183591085 0x724a3c271050d 0x4924a4c0f301da 0x95417b494b8106) (w 0x253e16682f2929b 0x9c44a8c2cd0509 0x255635486be92a7 0x11ca4abc33508e9)))) (q (q (q (w 0x12444a484751276 0xb34465493b88a6 0x256615188009293 0xa124adc271052d) (w 0xca42b3495d8326 0x1ade35b867e92bf 0xa1a4b0c4f10901 0x23843b749638cba)) (q (w 0x259e30c8965873a 0x11ba4b4c30d06e9 0x24bc14b496b896e 0xbda4b7c4f112db) (w 0x1de437b497182d2 0x25d6004872f12e7 0x15842b382210c05 0xb6c16e820692ef))) (q (q (w 0x244b9875292f3 0x9c41424973873a 0x25f63bc875292f7 0x2424bfc6530aa1) (w 0x131c29349818346 0x26162fe85609307 0x158a4c3c2bb05e9 0x196c14b49898bfa)) (q (w 0x26360b782f69317 0xb9a4c7c1930aa5 0x26460ad81550566 0x35a37fc7010dfd) (w 0x19642a7470184fa 0x1b024cac4631327 0x1aa4262899785a6 0x266e16982f09333)))))) (q (q (q (q (q (w 0x13c44cec16f0a45 0x268635386de933f 0x12024d1c19303b9 0x1aa435e49a5888e) (w 0x26a6359867e934f 0x26ae26380e508c9 0x15524d6c6950d49 0x86c32349af8326)) (q (w 0x191c30289b18c9e 0x26ce2ef86be8c0b 0x26d6327824105f1 0x118a4dbc62d0d7d) (w 0x1bdc00449b9862a 0xb5c36046f78df2 0x26ee34185608df3 0xa724dec31506f1))) (q (q (w 0x116435b49bf81f2 0x1ffc18a88068d6f 0x270e1de86bc9383 0x81a4e2c0d908d5) (w 0x104c1bd41c98392 0x25d64ba81f2938f 0xdd24e4c657050d 0x1cbc0f949cb8826)) (q (w 0x2736329854e8e5f 0x1b023a9c7530739 0x149a4e7c4630caa 0xc541ba49d18826) (w 0xa3410e81b093a7 0x275e12a89a293ab 0x9fa4ecc4c713a1 0x131c29049db81a6)))) (q (q (q (w 0x277e137829493bb 0x148a4f0c5ff0ac5 0x130c23149e3898e 0x279e223896093cb) (w 0x11ca4f4c4f10a45 0x159a4f5c0d9096e 0x197424249ed866a 0x27c62eb86bc93df)) (q (w 0x1b024f9c4e90921 0x121a4fac2870cae 0xcd423849f789e2 0x27ee27887e893f3) (w 0x1b0a4fec2d305e5 0x9544c646c38d52 0x204c371880f13ff 0x280634d82a311d2))) (q (q (w 0x200a4ecc16f13b1 0x1a92501c2a312de 0x1a1c2c086951402 0x280603d80b68b03) (w 0x9c4502c2cb12b9 0x28260da895a940f 0x20405e45818b02 0x2836371864e9417)) (q (w 0x2f405d807b0121 0x28460728286941f 0x58c2914a1385ae 0x285e2298490942b) (w 0x24ee18383631275 0x23861ce88e10ec5 0x120250cc25305f1 0x1b5c3d14a1b8caa))))) (q (q (q (q (w 0x2004342893b021a 0x614151880d1332 0x28242c080630d2a 0x28240da8a028b03) (w 0x9a450545818b02 0xb840fc82e49277 0xb9632c896085c3 0x14d24f8c9f1100d)) (q (w 0x114c23a4a038a16 0x282e0af82f29413 0x1b0250ec4ff0dbd 0x196c2a84a1f89a2) (w 0x2322511c2891443 0x289e0728a2589a2 0x28a632783c70c91 0x1b6a515c0990179))) (q (q (w 0x10dc2dc4a2d8c12 0x1622517c38b071a 0x28c634a85910a8a 0x1232519c5090919) (w 0x119a51ac4590a0a 0x1af251bc31511d6 0xcbc2374a398ca6 0x28f618685689477)) (q (w 0x245251fc3f70c49 0x232a520c6130c2a 0x19642bc4a4389a2 0x291e0de857a948b) (w 0x15d2524c4ff1165 0x182431a4a4b8c12 0x293e3298574949b 0x1b3a528c42d0a79)))) (q (q (q (w 0x13a429d4a538baa 0x203446087a294ab 0x142c29d48c18ffa 0x109c284853a94af) (w 0x296e2eb86be94b3 0x11c252ec0f308e5 0x105c1be4a5f896e 0x29142424a6180da)) (q (w 0x298e2f886ce948b 0x216a532c6cf1149 0x1212533c8610c12 0x15c2c44a69868a) (w 0x29b607a847494d7 0x1632537c4ff1169 0x114c5364a718d32 0xf1c29e4a738d26))) (q (q (w 0x1bfe37f800894eb 0x162253bc505091d 0x29e62a2858f0d32 0xdf253dc54514e1) (w 0x15042bb4a7d80da 0x2a061b0838e94ff 0x1e62177c25505dd 0x290a541c25504a6)) (q (w 0x15042bc4a8585a6 0x1b52544c345150f 0x16641c74a8b8d4e 0x13742394a8d886e) (w 0x2a462748536951f 0x11d2549c5450b05 0xd845464a958066 0x2a5e1698898951b))))))) (q (q (q (q (q (q (w 0xc8c1ce897d0e85 0x1b34339856892fb 0x214c18a888e9533 0x9fe0c3827e9537) (w 0x188a313c5cf0c4d 0xc1c1b746238b9e 0xdb6183836c86df 0xdaa2a3c30b0a8d)) (q (w 0xc1419e436b860e 0xcde1828336867b 0xcea19cc3050671 0x6140e7433b860a) (w 0x7460c281d0839f 0x1802312c5cf0c49 0x173430146018b9a 0x6be0c181ae8c07))) (q (q (w 0x6c20d9c1830365 0x173c49c41b18306 0x27560c189d49273 0x276a54ec69711c9) (w 0x173c51f49db856a 0x179e2e285e6947f 0x17b22f7c5c50bdd 0x17142f545ed8b8a)) (q (w 0x17a62e285e88bd7 0x11420e2c17d0389 0xbf419144518602 0xd4617f83508647) (w 0xd4a1aac2ff06a9 0x5ec0ce435385fe 0xc8617e8320833b 0x150a30cc5c70c31)))) (q (q (q (w 0x5ec0cf45438b92 0x6860bd81a0833f 0x257a4c4c6891311 0x1a244f0495f8d1e) (w 0x27b634789ec93c3 0xa72536c69314d9 0x1a2454c4a9f8202 0x24f6182893c9533)) (q (w 0xf92379c3ad0de5 0x171c52043e589fa 0x5ee0bd856a9483 0x222b5c6fd0011) (w 0x1bec00446f58dea 0x1bee39581f28013 0x7ca37ec72d03e5 0x1d3c1ce41f38e62))) (q (q (w 0x1cb63a8839c8e57 0xe72398c7550739 0x1d641ce474f8eae 0x11463b08450873b) (w 0x1c3a2a1c7670a85 0x1dec37d470f8ef6 0x1cae3bd872a8df7 0x1bd238dc77d0e35)) (q (w 0x1df437e46f58efa 0x1cb63be872c8dfb 0x1c9238ec7790e39 0x1de43a147258ef2) (w 0x1d263bc87488e87 0x7ca004c7730011 0x1dcc39841f38ee6 0x1c1e3b287068e63))))) (q (q (q (q (w 0x1d12386c7650e19 0x1d943a547458eca 0x1d463b2875e8e97 0x1d3a2b5c7650ad5) (w 0x1cfc390474f8eca 0x1ca639f87288e43 0x72382c73f0e09 0xe9c00e473f9066)) (q (w 0xc26184801c874f 0x72182c3050039 0xbec00e47559062 0xc1e183801c85f7) (w 0x72185c30b0039 0xeb400e43a18742 0x1d5e3f1801c875b 0x723acc8270039))) (q (q (w 0x206c00e475f902e 0x1d9641f801c8ec3 0x723b3c8370039 0x20ac00e4773903e) (w 0x1dee411801c8ef3 0x723bec7fd0039 0x6c1d8401d8f12 0x1e263e383b08037)) (q (w 0xec2008c0110761 0x1f5c3c44017802e 0x1cfe3eb873e8763 0x276a2a3c1890a8d) (w 0x1f543aa4789830e 0xbee3e282fa8eab 0x150a185c1890615 0x1efc3ab41818302)))) (q (q (q (w 0x1d5e3e887588a87 0x1d823acc7c90ebd 0x1f743b2475f8f96 0x1d963ec87668ec3) (w 0x1de23b3c7cd0ee5 0x1f3c3bd47738fa6 0x1dee3e0877c8ef3 0x1bca00ec7810039)) (q (w 0x64c51146f38746 0x1b142ea85688efb 0x11c423a84b70cf2 0x245c14247818d1e) (w 0x1e454647c78326 0x115c19583088fc7 0x1a2c26e847308e2 0x9d413989748ffb))) (q (q (w 0xa2c1438191102f 0x169419483909037 0x6c41d481f886e 0x208e4508011002e) (w 0x169421b832d0721 0x20ae16582f8904f 0xa62418ca210509 0x89436848338202)) (q (w 0xf3433a88378c02 0x11e4345847308e2 0x3cc2a1483f89ba 0x16cc1c748a181da) (w 0xb2c1794917886e 0x1ffc1a2880893b7 0x203c30488089443 0x2a3612c82f69447)))))) (q (q (q (q (q (w 0x14ca41bc8370d99 0x115c1824aa1884e 0x22b2551c47111be 0xb2c4564aa585a6) (w 0x2aa625b8522954f 0x2572555c30d08ed 0x1b72556ca5b0cae 0x8f405a4aaf8c0e)) (q (w 0x28e42a84ab1846a 0x112c22489729473 0x2ace209837c92e7 0xa1a55ac2210c01) (w 0x6fc4ba4937926e 0x6f42bb49758372 0x24aa55bc5410c12 0x17643194ab989da))) (q (q (w 0x2af633a84929577 0x29fa55fc62f0dc1 0x171c31a4ac1837a 0x1dac2f74ac38b8a) (w 0x9e414c4ac58e9e 0x2b2625c8462958f 0x12e4565c4ed0a45 0x2b3632e82988973)) (q (w 0x2ea567c6b50da1 0x12ec5654ad18136 0x2b4e1e780909597 0xf3414a803f0671) (w 0x2b5e27486de95ab 0x15e256cc4910d4e 0x2b762a08adb837a 0xe2a56fc4f70dc1)))) (q (q (q (w 0x3e445f4ae186b6 0x124c572c4e915c7 0x138447c4ae7891a 0x1444287882295d3) (w 0x2bb62a08a4a95d7 0xa6a577c657052d 0x103c2934af18376 0x44c47f4af3898e)) (q (w 0x172c35f88a295eb 0x1aa452d4af78b8a 0x2bee13b865e95f3 0x1b0257ec511091d) (w 0x235257fc2c70d5a 0x175c4d348d58d26 0x444089883a9603 0x2c1611786dc9607))) (q (q (w 0x2c1e18082fd08c5 0x1b72584c22f0dc1 0x17b2585c5cb0b8e 0xee4586c72b0ed2) (w 0x2c32587c5c5041a 0x2c461068b0d8b8a 0x2c4e1158aef1609 0x1d6a39bc6fb0e6d)) (q (w 0x107620e875b8e56 0x17b258ac1d5052d 0x62c4ef4b17841a 0x2c662e4855093bf) (w 0x2c6e35886190db9 0x1b1258ec65b0af1 0x1342bc4b1f8416 0x8bc1158a7e9643))))) (q (q (q (q (w 0x2c962a085509647 0x2c82593c3e70ae9 0xee458b4b218096 0x2cae2a0854e9653) (w 0x1552596c4050ea5 0x1b42597c3bb077e 0x2c42598c2950cee 0xfa43b64b11877e)) (q (w 0x1b6a58bc5c5162e 0x1b7a599c5cb0b8e 0xefc2a74b358d62 0x2cc63468b30966f) (w 0x160a59cc69310c9 0x15045904b3b86ba 0x14941ef86da967b 0x171458c4b3f89ea))) (q (q (w 0x179410586be9633 0x1aec2a5865e9683 0x1aee4e686be8a97 0x2d025a1c03f0609) (w 0x77a5a0c5e512fe 0x13dc2914b45804e 0x6c00b8756968f 0x83458f4b498022)) (q (w 0x2d2e1da8462963f 0x2ce25a6c45311e1 0x60c5a14b398d1a 0x2d3e07c848e9687) (w 0x3e45a8c4e9091d 0x2d560c5855496a7 0x26525abc67d0921 0x2d425acc3b50772)))) (q (q (q (w 0x17242a74b51867e 0x1ac436e4b5b8b8a 0x2d7e2e586dc96bb 0x2d8623a83cb09c9) (w 0x22da5b1c01b060d 0x17aa5b2c3b50772 0x84c5b3c74f0ed6 0x2dae3bb861896d3)) (q (w 0xbca5b6c7490ea5 0x92c3994b6f8582 0x5c3b34b718486 0x2dce437801b0022) (w 0x118a5bacb351229 0x2bac2474b778892 0x15042a94aeb9606 0x2de626588aa9607))) (q (q (w 0x16645bdc35d071d 0x11d41e5833896fb 0x340778b7f88e6 0x2e0e1d484e49703) (w 0x1ef25c2c6b50d9d 0xc341bc4b8789ee 0x2e2e00883389713 0x1d3a4cbc4cb132d)) (q (w 0x1d4a5c6c4f509da 0x2b225c7c4f509da 0xcfc24b4ac98892 0xda42494b9181f2) (w 0xd5c1af8b629727 0x6c00b876496c7 0x3bc1834b95913a 0x2e6622988d4972f)))))))) (q (q (q (q (q (q (q (w 0xe3a5cdc35d091d 0x26a41d8407580ea 0x2e761858307030e 0x16242c1823b039d) (w 0x151e2e88546973f 0x2e861c780330711 0x11d25d1c33d0711 0x14c1c54ba581de)) (q (w 0x2ea64df848e974f 0x18d2529c2bb14a5 0x2eae2a88a7f03aa 0xa525d6c45b0611) (w 0x18245d54baf88da 0xf842924bab8a82 0xbda5d8c40506ea 0xd0c5934b239646))) (q (q (w 0xc442f1854e964f 0x2ed658388189767 0xce25dbc7250389 0x13c1a84bb9879a) (w 0x1cde39b825a9777 0xa6a5dec1c1052d 0xf6c2ba4bbf8386 0xcfc1ba4bc187be)) (q (w 0xbf41ba88149787 0xb405d4bc585fe 0x70c2bc402d817a 0x8440ce434d869a) (w 0x2f2616686be978f 0x15fe2bf83f706d9 0x2fa5e5c16f13c5 0x108429d4bcd8122)))) (q (q (q (w 0x2925e8c50d179f 0x8f60ab8155047a 0x1084216801b0a0e 0xba40ff82ea97a7) (w 0xd41e9809085d3 0xd605b80bd0432 0x248a175c68508e9 0x1b9c36643d38a52)) (q (w 0x248e26e84708a53 0x1aea5eac5f10d99 0x12dc29b4bd78bae 0x2f6e158813497b3) (w 0x29aa5eec10d11e9 0x13dc3d04a6b80aa 0x2f5e1668bd697bf 0x25225f0c5d50a9d))) (q (q (w 0x104c2924be38996 0x2f9e03c830897cb 0x24525f4c4f71235 0x1b7c1f186110d62) (w 0x158a5f5c4810dc2 0x16125f6c5f50352 0x158a2c0c5830b02 0x114c2494bef8a8a)) (q (w 0x16442a2858097e3 0x183c36d4bf38d2a 0x2fde1088b0c97eb 0x183c1a083e507d5) (w 0xfae229846e87cb 0x5725fcc3150aa5 0xca4237415d826a 0x2ff626e86d297f7))))) (q (q (q (q (w 0x11aa5ffc4370ca1 0x2c7c17c4c01862a 0x10dc29d4b1f85a2 0x126c24f84649807) (w 0xc042688462893f 0x1aa441e4c0585fa 0x2ab61668aac980f 0x2972604c6a90cbd)) (q (w 0xa8c3fd4c0b8d0a 0x303e16988ca981b 0xde2608c4c5160d 0xbea609c2fd05fe) (w 0x2b6c3f04c158196 0x20d42cb85b11052 0xbf417f83750826 0xa8c16f4c178606))) (q (q (w 0x306e08f85369833 0x197a4dbc9b70db9 0x3076181830104e2 0x20f46068c1f8d52) (w 0x14da611c6e51843 0x309e3728c2582ea 0x2072614c4f11795 0x3cc60a4c2b92c2)) (q (w 0x119a616c473182b 0x394617c2fd0602 0x2064619c7fb1863 0x30de345868d186b) (w 0x206261cc0e511f5 0x10dc2994c3b980a 0xbf417f89ca987b 0x20644d587fa987f)))) (q (q (q (w 0x20f4180868b0d1a 0x20642638bb49883 0x12a42588c2d1887 0x5bc1794c419882) (w 0xbca623c2cb188b 0x312e36a8c498576 0x17542f8854f1049 0x1b42626c30305fa)) (q (w 0x12cc3738c4f9892 0xbf42a74c518952 0x3c414a4c538606 0xbec16581a70ff6) (w 0xa52096c2b5025a 0x1fec06580d3034a 0x2f1262ac2cb025e 0x315262bc4030872))) (q (q (w 0x1e1c62b853502ee 0x95412c87e1025a 0x209462482f705e6 0x12cc62585d518a6) (w 0x314441a84a9095e 0x4b641e8c411042 0x5ac3c38c570a69 0x31460af84a9095e)) (q (w 0x315625484b11859 0x31044108c510259 0x314a096c83d186e 0x307c0964c378bae) (w 0x1fec3498c3a983f 0x233a60fc12d183e 0x30ea467c30105fe 0x4b60968c1f18aa)))))) (q (q (q (q (q (w 0x160a60fc4cb181d 0x3a40a34c3b86b2 0x94c383870d0112 0xc41687c316e2) (w 0x2582386c395000e 0x1bf2620c30105fe 0x2a40498709057e 0x20b43e183970a4a)) (q (w 0x8b4179820b000a 0x5a417b8127029e 0x24e41087a509ee 0xaf408287130e5d) (w 0x1441687c3118a 0x114c61640a9800e 0x53e25b84c71032 0x118c386829f0fc1))) (q (q (w 0x49c17e8301029e 0x2a43fd868d103a 0xbcc17b820b1626 0xab457d40a9907a) (w 0x2a20a7c3030602 0xbcc0a7814905a6 0x3104410809302de 0x302441e40939042)) (q (w 0x1fec34582710153 0x114c60a88df08e6 0x1b32116c3030602 0x182441a86e7189a) (w 0x19ac34c88290aea 0x20f2156c30305fe 0x19841568397950a 0x1c260338378855b)))) (q (q (q (w 0xbfc09880cf024a 0xab45ee881505fa 0x1fea386c22d1032 0x12441e989db0d1a) (w 0xac415b80cf107a 0x57c0998131154a 0xab45ee87a50e1a 0x4c2386c22d1032)) (q (w 0x2a3441a4c2d82ea 0x19c201837698a3 0x43428581250a6a 0x1c3422d8c2d0262) (w 0x1c3640a82fd05fe 0x1c3462ac0d908cd 0x8b440c82fd0602 0x14d421680108e1b))) (q (q (w 0x3166086850b092a 0x316e28484210a69 0x20bc17d8c590261 0x31760b282f698b3) (w 0x1e1c28582530f4a 0x21c04185350fc2 0x33c00d8125085a 0x20bc62d8c590196)) (q (w 0x314c4124c598e1a 0xf4c36986890baa 0x1b9c62843d38a5a 0x10b441e83d30a66) (w 0xadc24a801b150a 0x4cc3c380cf0562 0x57c0bc8175185a 0x8b440c870d18b2))))) (q (q (q (q (w 0x233c3d2422d905e 0x2074296c17507a7 0xbfc242470d845a 0x23ec40c4c518602) (w 0x1fc09280d901e6 0x19c1bb4c5985fa 0xbfc47d80d9024a 0xcc092437785fa)) (q (w 0xddc40c8c1508e2 0x316440a85350806 0xbf417f870886ef 0x120427483768e13) (w 0x314407c830105fe 0x24c116881d0e1a 0x4f41794377825a 0x2ed462cc143182b))) (q (q (w 0x316e40c82fd11f6 0x19c04383791029 0x316c5518125054e 0x3e41bb82fb0196) (w 0xbf43e282ff18a2 0x1c34116881d0d36 0xbea116c12d0126 0x109c1bbc01b0022)) (q (w 0x317e41783c50e1b 0x20f2630c4b7160d 0x206426e8c63981e 0x8b4630c4b718c2) (w 0xf4c40e40938126 0x319634c8492845b 0x319e18182fd131d 0x31a640a806d1825)))) (q (q (q (w 0x1e02635c221035d 0x1a644784c6d8652 0xc0c17f8ada91e3 0x1c36219870c98df) (w 0x11d2638c55f08ed 0x119c40c4c738652 0x2e8e5d08ba298eb 0xc043fd82711811)) (q (w 0x1a2c5474c098606 0x19d45ed86d098ef 0x1a0437284dd1816 0xa943f04c7985f6) (w 0xa544ed87fa98f7 0x2d0e17d80f31686 0x114c25b89e91039 0xac45a182eb08e2))) (q (q (w 0x2084079813502de 0x27a617d868118f2 0x11a25a1c5fd0da9 0x31e617e830101ca) (w 0x31fe2638c7d981a 0xc0c18086a70cbd 0x27a463f88189903 0x320e09680931072)) (q (w 0x1fec1508a610fc1 0x10a441a878718f2 0x2f4429d881518be 0x5d425b850d05fa) (w 0xadc36884df0022 0x1b945ed81350262 0x27a440c8c831042 0x20e4340812d105e))))))) (q (q (q (q (q (q (w 0x4d2150c2fb0126 0xa8609682a1056a 0x124a15ac4290a75 0x124215bc49107ea) (w 0xadc00d49e98d2e 0x1a5c06780d5105e 0x23c44ec881498bf 0x206441088350a8e)) (q (w 0x1cd437286e30bfa 0x19fc06586d10daa 0x35434b868101a6 0x31f440c40d3819e) (w 0x317c06984b709c2 0x151e0b9894a81a7 0x28424cfc4b7133d 0x317e13889d98596))) (q (q (w 0x137440c82a31865 0x2082619c99f1042 0x11cc372881913ce 0x35417f8c330da2) (w 0x34c40e86810196 0x279e60e8c0c81a7 0x303640c84e10e69 0x34e06986a713cd)) (q (w 0x20824f3c59d1359 0x1a045478473133e 0x2062619c0d50196 0x9c415d8c331422) (w 0x2082508c2a30ff6 0x1a5c09988f518fe 0x6c60680cf01aa 0x1a5c248849307ea)))) (q (q (q (w 0x1a044178a11103a 0xac406780d50196 0x1a0454740d381a6 0x4b406982a08267) (w 0x11d2069c0931072 0x11ca096c4730796 0x187432542a196c2 0x2fe13480be91eb)) (q (w 0x1f8239cc73904b5 0x2d864148a1198de 0x34c0498c211071 0x197c13887fa8127) (w 0x303612982f681a7 0x2072386c82f0e19 0x22ca619c50b0902 0x1aa45164c7989d2))) (q (q (w 0x1a542cb86a498fb 0x320e2c889ac98ff 0x1242642c4db08e1 0x4c2643c48d00c2) (w 0x12bc0098c898a16 0x323663e88349917 0x323e04980130261 0x2082648c4c71371)) (q (w 0x2054647850b182e 0x43c2474c178b3a 0x24c1b48c17191f 0x12c42578c86982f) (w 0x305e34b8093182e 0x44c649c365091d 0x137c0988017192b 0x100c5e24c978026))))) (q (q (q (q (w 0x326e1528a109933 0x20d260bcc171052 0x114c6434c9d9496 0xfec3124c9f8d2e) (w 0x32862c48583039a 0x123c1f78459002d 0x1a5c1c7891d0926 0x1a9202ac05500be)) (q (w 0x124a651c6970dd2 0xda434b8679021e 0x199c6518ca0994b 0x162402f8493091e) (w 0x20f2653c69706d2 0x20643718c119822 0x124c33384530d4a 0x32842474ca98d2e))) (q (q (w 0x17c65388211952 0x20a41b48ca50b12 0x1a5c0498c171936 0x326e02f8492982f) (w 0x308e6208c231041 0x9c418183010151 0x1f844c788248153 0x1a04352859f0b22)) (q (w 0x2a434a830305fa 0x2062650c2a30ff6 0x1a943428681072e 0x20746118ca0872f) (w 0x1aa43784c23982e 0x1ba441e88351943 0xa342b14ca58dca 0xdc415285ba994f)))) (q (q (q (w 0x32a42d58a109953 0x12bc61345ab9052 0x1b441588135025e 0x4c2d586a50cd6) (w 0x13744148681194a 0x156c35245ab9042 0x284623c89230cde 0x32a62f885f70671)) (q (w 0x1fec4128c6718f5 0x32ac5ed890c9957 0x4c26e85ab0de6 0xa8c4108ca506e2) (w 0x10cc00b45ab9052 0x14dc29e84af07de 0x13a461387a497b7 0x208417f89a511a2))) (q (q (w 0x39446448d19032 0x206446884b7184f 0x16ae15187fb0b56 0x4c616810b02b5) (w 0x4d4286809f0566 0x206426d80170262 0x20bc25b84a9160e 0x3232098c8210026)) (q (w 0x5d429b8bdb09d2 0x29243d248d1905e 0x16ac41e813111a2 0x20744148821194a) (w 0xbfc304857c8263 0xe422bec1bd0606 0x1e40ba838f127a 0x16ae049882f086e)))))) (q (q (q (q (q (w 0x20d4468c57d18f5 0x2054652822d0b56 0x308c41488210262 0x1f82116c093182e) (w 0x16bc2da88350afa 0x20a40988815045a 0x4c60498c171846 0x25ba116c3290ac1)) (q (w 0xa943f0857d837a 0x308c4148c17103a 0x9a432741318262 0x305e27888b28b57) (w 0xa1c0c580d90f01 0xb2c1434781850a 0x31ce3478c729847 0x13a457a84f70f49))) (q (q (w 0x114c23984b70a46 0x2ba63458ae898f7 0x12cc09a4c8d88a6 0x131c58344b38d6a) (w 0x51c20a8088960f 0x31ec25b88150a4e 0x1fec07480f511be 0x1ccc38587070596)) (q (w 0x2c4c0a7820b03e6 0x20b43e182f705e6 0x49c1ca80070006 0x2064345881908a6) (w 0x1e0b7881d160e 0xbf41808c550249 0x3a661f88148113 0xd9409684a9002d)))) (q (q (q (w 0x123c07a869311be 0x22cc60e84e90ff6 0x114c087882f0d52 0x49c003883c824f) (w 0x1dc153400788f6 0x24c0038c42824f 0x51e620881c800f 0x53e25884a908e5)) (q (w 0x237a003c007028d 0x89409a82df0962 0x12cc36886cd0562 0xbda0a3c68b09ba) (w 0x89612c81f382d6 0x13a429a8c570f0e 0x12ce18082ff0902 0x12ca383c3610719))) (q (q (w 0x20d446787a502ea 0x24c00981470dce 0x51e003882109ba 0x2ed2259c68917a9) (w 0x51c62d470b827a 0x2f5633a86d0828f 0x321a62ac4af1911 0x2f6a62bc66b0cea)) (q (w 0x29d43694bdb8dce 0x325c5ed8c9c94eb 0xc0c41782ff185a 0x123c1b488290026) (w 0xb2c4a34bdb821e 0x1fec63dc0d918b7 0xab440c88df029e 0x12c42548c870cc2))))) (q (q (q (q (w 0x51c40e8c8b17b6 0x51e00388210126 0xab440c88df01a5 0xc0c1808c870d52) (w 0xab60b582f281a7 0xb4c375843d0f0e 0x1e940ba85370a6a 0x12a4257883d1492)) (q (w 0x12c441e80d3103a 0x123a069c4a9095e 0x4c087835f18aa 0x3156169894697b7) (w 0x322640c80f50ff6 0x207417e80d911f6 0x42c1e94c8b97b6 0x2f6c40e8c8b024a))) (q (q (w 0x4c41e8c2d00f2 0x1c410814701a6 0x20721e9c0930262 0x3e40878bdb98a2) (w 0x22406c8c889917 0x2266458709024a 0xf4c40a8013185a 0x20f4003882101a6)) (q (w 0x1e0498131028e 0x24e21683270715 0x25e45ff82370c8d 0x20f4373890d0be2) (w 0x20bc3e28437150a 0x1f840bc878718d2 0x114c467881c81a7 0xa7c069881911be)))) (q (q (q (w 0x1e1a069c1750f4a 0x22cc41e4131981a 0x14d429e84e90dce 0xf4e00b870c828f) (w 0x1c260a384371931 0x3d4386c32908e1 0x34e0698708985b 0x100c3c38179028d)) (q (w 0x20546098bc500da 0x163c2d38b608e13 0x4c2069c0d318d3 0x51c3f0815f02f2) (w 0x9f422d80d68263 0x5a644c10901d6 0x51a493c495124e 0x81a64bc4370a5a))) (q (q (w 0x99412f86fb0552 0x8c40ce864b0e32 0x15e42ea82110c0e 0x16cc2a9854f0aea) (w 0x2df44148c6f0fc2 0x1f1417f8c97103a 0xc41687c3105e 0x10dc140830305fa)) (q (w 0x4c40698825010e 0x2a943d24131886e 0x17b438cc1750553 0x1c861ca87210eda) (w 0x51c39087090339 0x153c5e282110806 0x34c41281310aa6 0xa0418182fd0006))))))))) (q (q (q (q (q (q (q (q (w 0x1c6441e40d38c52 0x34c25b8bb509ba 0x51e12082f68263 0x2e121bbc01706ed) (w 0x20bc1e947098be2 0x13545da43d3884e 0xf141e94719896e 0x12dc3738c6287a7)) (q (w 0x137463c883c8e43 0x1c8429d84b7176a 0x34c098871907a6 0x4c6417837681a7) (w 0x209a1bbc10f1925 0x24c49343d380fe 0x24e03c810f06be 0x1c662c985ad16c1))) (q (q (w 0x14b464580d90249 0x1e417e830108ce 0x1c864178093103a 0xca4098842115c1) (w 0x206461684d509b6 0x180a390c0790e42 0x1042b48827844e 0x19e422b8309035a)) (q (w 0xca407a84dd14da 0x249e3488c2d09b6 0x2df641387190ac9 0x10845c2c7190721) (w 0x19cc26b84b498c7 0x6b4020856716fa 0x116428282fb01e2 0x4c434880071912)))) (q (q (q (w 0x1c64069872118c6 0x3e453787a496fb 0x117425a80d70a0e 0x1acc17d80eb04fa) (w 0x159c4bb81ad09ae 0x2df440e836f0a8a 0x20bc0988719071a 0x20646318691000e)) (q (w 0x1f140698721124e 0x11742168b8488bb 0x49407c8c5088bb 0x3ac644881d0a5a) (w 0x1c22e832d05f6 0x115c639445d8e42 0x1e945e98534924f 0x233c25b84e901f2))) (q (q (w 0x2ed429689a518a2 0x322440e89271032 0x20c03f82fb01d6 0x20bc17f872108ba) (w 0x15142b3445d800e 0x269628685348e43 0x108446787a502ea 0x248c3fe8325002e)) (q (w 0x207461b883d09ba 0x20bc3e2845308aa 0x20f2467c825106a 0x20d44678a8f186e) (w 0x24c2467c693104a 0x3d44674a6f8a0a 0x2062467c0d308ba 0x2df606c88cf185e))))) (q (q (q (q (w 0x2f6a5c2c16105ed 0x9545c287a5021a 0x49414f80f90fc2 0x5e4546878697a7) (w 0x1c2c17c4c2f82be 0xa5440e82bb11f6 0xbec12b827d1912 0x1e403f87e10f0e)) (q (w 0x62c5e980870106 0x1c18182fd0aa6 0x30dc41e868d1032 0x20940698835185e) (w 0x11765be88cf08ba 0x5e429a8ae50249 0x100c20b80670f0e 0x2ed45e28379096e))) (q (q (w 0x20d440a82fd05fe 0x492385c45d01a6 0x31441bc80f900ce 0x2a3c229881d0a5a) (w 0x233e34982fd05fe 0x207417d852d0111 0x11c42298457066a 0x3e45ed452d91be)) (q (w 0x318429648fb821a 0x233c41e8c37104a 0x20d422e88150e16 0x3d463a40d381a6) (w 0xbf418080d301b2 0x11763448a6281a7 0x2062296c0d31869 0x13a4619470b9862)))) (q (q (q (w 0x8f2467c30105fe 0x49402883f30166 0x14d447d80b382aa 0x1e9406c8175119e) (w 0x1c16588ad050e 0x8f606987fb04e2 0x307411e84dd180d 0x34e06987fb0a5a)) (q (w 0xf1c23786750d99 0xe2a11ec68b0786 0x9c4509452d80fe 0x23ee0ba8516919f) (w 0x20a24d9c2d11365 0x18da509c59718de 0x18da531c259082e 0xbfc2404b7d84aa))) (q (q (w 0x31044104bb58602 0x116c4784bd381a6 0x2e7c02a858897b7 0x1562ce835d0d2e) (w 0x19e44788ae50919 0x20bc1ae82a500aa 0x1565e9881d0d2e 0x15602a88d11051)) (q (w 0x15406980e91041 0x16c450987e080ab 0x3082074c055106a 0x15602a88350dc6) (w 0x20a21cbc0e9072e 0x20841cb86950afa 0xe5e15287e101a6 0x1a9440c86811821)))))) (q (q (q (q (q (w 0xe5c40e8697153a 0x34c41080e900aa 0x20b43e1873680ab 0x20a434c8ae681d3) (w 0xd5c17f8aed072f 0x34c4108c3f102a 0x1e438c838c8e6f 0x31cc07980ed074e)) (q (w 0xd5c39b88250652 0x20843e28c3f102a 0xe2238cc45301a6 0xd5c21185a50652) (w 0x1f0e0c585648e6f 0x1fec06c890318d2 0x20b62298a7308ea 0x2082468c61f0c91))) (q (q (w 0x2672509c0d3188e 0xe9c645848f09d2 0x1f1450987fb1912 0x284e0698821000e) (w 0x1fec572c16f1055 0xbec3258c890482 0x284c1b283f707da 0x17c4416833518d2)) (q (w 0x12dc0698821000e 0x4c438c88350d16 0x26321b2c4e109b2 0x3134416c64b0482) (w 0x34c41083f707da 0x31bc1cb4a13906a 0x17b43b6870500de 0x154c5e28211082a)))) (q (q (q (w 0xc1b8854f1826 0xe5418182fd000a 0xbea1cbc0d31042 0x319c3fd8ba11912) (w 0xe3c03c80870fc2 0x284c1cb88150846 0x284e41a86b9000e 0x2b9e2d9859916c1)) (q (w 0x1bc5b0c1d30b79 0xe5c609841506c6 0x1c145738815178a 0x154c10885ed0eda) (w 0xd944128a130a9e 0xc2298719106a 0xe5418182fd000a 0x1ae402a80d31042))) (q (q (w 0xe27084d90262 0x2072002c359071d 0xe2a001c00317a6 0x43c247807907de) (w 0x43c08482fa80ab 0x2a600180a88263 0xbea1b2c0f312ad 0x31cc19a88150112)) (q (w 0x1c644845301ea 0x28543d2408994e6 0x34c4108125021a 0xce403c82fa872b) (w 0x4b404483950066 0x57c2298c8914e6 0xbfc2408523103a 0x34c41080070602))))) (q (q (q (q (w 0x4921cac69301ea 0x4c419c82fb00f2 0x1f840eb829c872f 0x3e414f85531826) (w 0x2e640198815024a 0xbf40448825072e 0x29cc0038c890606 0x3d43498453025a)) (q (w 0xaa60b982a88113 0x235409888ff05f5 0xaa43c38415102a 0x3224044815f0a4e) (w 0x34c410800708a6 0xbfc615839509d2 0x1e06988210602 0x20f425b80a90ff6))) (q (q (w 0xdb424640038006 0xc23188188113 0xe17e8301096e 0x2062054c1cf0b09) (w 0x20842658c05000e 0x20f4604883d01a6 0x4c62ea8c52800f 0x1cd2074c20901d1)) (q (w 0x26ac40c82a98d16 0xc0415d894701b2 0x207400380d31042 0x1c2a1cac00317a6) (w 0xc1ca86d50d16 0x4c400382711902 0x34c58388208263 0xe5e07a8734872b)))) (q (q (q (w 0x4c43fd868d1886 0xc0698821104a 0x4c65e9881d000e 0xe5c1cac3951031) (w 0x1a245e9881d0006 0x3a2382c0070262 0x5c4178822b03aa 0xaec1428c4b12b6)) (q (w 0x307464086d50d62 0x208438287fb04e2 0x17c4344800301a6 0x3a60038131106a) (w 0xe54382c32907d5 0x20840748c3f102a 0x4c4003868901a6 0xe0018bd3103a))) (q (q (w 0x11ba003c4590921 0x31ac2b040d38d1e 0x3a633386790ace 0x249a098c2cb0d89) (w 0x175431c439581da 0x1b9c486470b8daa 0x1e1e25285148e33 0x11ba3d2c0870721)) (q (w 0x145247fc4dd0d16 0x12dc36a49278746 0x4400d875e92af 0x1d7a509c85f002e) (w 0x2eb2573c0eb01e2 0x1a64247849106d2 0x161c34c836a960f 0x126c1ce4bad8b0a))))))) (q (q (q (q (q (q (w 0x1a645a64bc5877e 0x2f4e01f81ae969b 0x19cc2b189bb043a 0x1b8c2f8890d0d9a) (w 0x1af41dd83749377 0x1dfa602c5dd081a 0x1bfa603c17102d2 0x273a604c0df01ce)) (q (w 0x116453749cf898a 0xacc09a4a6f89ae 0x108421680169823 0x22740088b949827) (w 0x205e40b8286972b 0x552382c68f0e09 0x59c2924c119822 0x11844a34c1d882a))) (q (q (w 0x23e626d88f89843 0x1c740818af1033d 0x30ae399872f0ad6 0xb5414282110d89) (w 0xa6c02784848d8b 0x13c44a04c2f8206 0x30ce25b88ca9863 0x1dc261ac5d50aa1)) (q (w 0x5e405e4c378e92 0x1a645cf4c3f887a 0x1a3426e83969887 0x314e0d489e0989b) (w 0xa5a630c45318e5 0x1b520bec17f02fa 0x151459d417f8576 0x318e1de83749677)))) (q (q (q (w 0x149a633c3cd066d 0xfb45d64c69882a 0xfdc1b54c6b8b0e 0xaec4924c6f8b0a) (w 0x31d62788520924b 0x2a3a640c0870249 0x2a3e34584dd17aa 0x25825eac3ef0a79)) (q (w 0x2cfe59f83db0caa 0x1492644c3b70c71 0x13143604c8b8806 0x175c16689549927) (w 0x2f6e0848bda992f 0x194264cc03f066d 0x29d264ec5f70866 0x10f429d4a7589be))) (q (q (w 0x114c63b4ca582f2 0x32b62ea86469957 0x602657c06706f9 0xf5441341818606) (w 0x209e3188b288607 0x27a239ac6850e69 0x3d457349e988a6 0xe5e349839695cf)) (q (w 0x2fea2c0c6950b01 0xf1411e4b298d1e 0x1c263448708847b 0x1bca5e2c5c51789) (w 0x1a4c5c046f389b2 0x18c63188b0e9703 0x2b12551c0f51545 0x1a0c4dd4ac58b8a))))) (q (q (q (q (w 0x2c3e1048b409377 0xf925a0c39f1705 0x19b42c543e589fa 0x115c5c045878b0e) (w 0x2d661db8b588b17 0x2d924ddc5a31375 0x101c1f24b65899a 0x2e060c9890287cb)) (q (w 0x31c24c7c541131d 0x1b443698b310cea 0x31c60de895a9707 0xa6a658c4b708c9) (w 0xf343694cb3837a 0x32de201837a996b 0xa5a64cc3cb1931 0x262c2bb4cb98556))) (q (q (w 0xce265dc22f1317 0x1576096803f0aba 0x150465ec3450ae9 0x2d264448b48997f) (w 0x33062fc82dd0da5 0x2e5e23980f7172d 0x330e07e82790535 0x331626689c308c5)) (q (w 0x2502663c2090341 0x296a4a0c10109fe 0x8442f6497f92fe 0x332632c85530a9e) (w 0x5c008801b0039 0x2f5429b4ccb8f2e 0x8ac118863697ab 0x2fd632a8bf4999b)))) (q (q (q (w 0x18cc31b820d1589 0xa5c0258104999f 0x18c2474cd18532 0x15c2474cd380be) (w 0x176c48a405780a6 0x5f42a98551077a 0x1a641ae8a34877b 0x1abc27c86da99ab)) (q (w 0x33660bb815499af 0xd4a66dc8bd0db9 0x32c429a4cdd8e9a 0x13e427e89149963) (w 0x10a40084cdf82fa 0x17fc3664ce1886a 0xedc2914ce3906e 0x1b8c4714ce58a4a))) (q (q (w 0x5f452048e38d2e 0x206e0be881a9483 0x224bac17d12e9 0x5f437a400982fa) (w 0x25ce0be89728deb 0x1bda37fc17d0dfd 0x5f42b546f782fa 0x1cce0be87328ad7)) (q (w 0x1cba1f4c17d07d1 0x5f437d472f82fa 0x1bf60be86fc8df7 0x24525bac17d16e9) (w 0x5f45b8491582fa 0x2c5e0be8b1696e3 0x205a5f5c17d17d5 0x5f4604481782fa)))))) (q (q (q (q (q (w 0x5f60be8c2a9813 0x712615c0f90905 0x1e1a673c56b0e4e 0x2cea3c3c49307ea) (w 0x5a41794b3b8b26 0x186437b877099d3 0x1074127891499d7 0x214c20a879c849f)) (q (w 0x88410a864a99db 0x67c2b5871e99df 0x33ce27e86e099e3 0x1b8267ac4130c6d) (w 0x5c3bc4cf789e2 0x33e643e801b0022 0x32d267dc6ff0739 0x64c14443cb8796))) (q (q (w 0x7260c281c88513 0x32d606a84b10269 0x33f6583836d091d 0xa14143802719e1) (w 0x1b6c1ee863299e3 0xd042404cff8c1e 0x7fc16f4d0189fa 0x6641424d0383ea)) (q (w 0x72c1b485889a0b 0x8bc30c4d078d32 0xf441e385349a13 0x34361878cfa9a17) (w 0x343e19580f308e1 0xcac238802f0715 0x344e0da85849a23 0x1b3a116c5930459)))) (q (q (q (w 0x34562e685d30d16 0x2f0a68bc5651111 0x18c2c14bc3861a 0x17442e78d198b0a) (w 0x347634686ce9a37 0xa5a68fc5cd0ba6 0x34544524d218ae2 0x348e34086ce9a2b)) (q (w 0x1582692c10319f5 0x17442e683290d1e 0x17342e98d229a4f 0x22cc27d8a409a47) (w 0x5b42934d298dba 0x177e2ef89149a57 0xa72696c0ed0e7d 0x782697c0f9037a))) (q (q (w 0x6f44d14d31837a 0x34d626e885e9a67 0x2da693c5ad1a4d 0x1bfc66e4d378122) (w 0x34e60c9880c99bb 0x158269dc18b0ac5 0x7ec5e9c56317a6 0x251a69ec5d10b9a)) (q (w 0x3f42414d3f81b2 0x18402e815c8907 0x138c36a4d418026 0xc5444444e38d1a) (w 0x16642d0826c9a87 0xa526a2c20103f6 0x73a6a3c2f10576 0x9044cd4d1b9a36))))) (q (q (q (q (w 0x10f432386e7114a 0x9ac13685cf0b9a 0x26426a4c20103f6 0x345a6a5c06100ba) (w 0x345e2e6830d062a 0x16c4b8815d0f6d 0x73c289801300be 0x160c2c3869905ce)) (q (w 0xebc1d582050b9e 0x352443e82410ba2 0xebc6a0405b8402 0x576100820505ce) (w 0x353601e80cb060d 0x27dc07c81570a8e 0x10ec0b980830722 0x6d43db815d175a))) (q (q (w 0x11ec4b789710a26 0xebc1d587d70b9e 0x352443e82410ba2 0xcfc0fd826b04da) (w 0x80410282e700b6 0x1a641b480a882bb 0x8042e7815d10de 0x229202dc05b0ba2)) (q (w 0x347c45240a985a6 0x20ac15d82d3101a 0x32920aec24105f2 0x58443e87b70a16) (w 0x190c135815d02de 0x8040fd826d00b6 0xaec1668d1482bb 0x126c1ee8cfa8a27)))) (q (q (q (w 0x12141ba80c3076e 0xc5423384630902 0x25be41785c3088e 0x1bdc25f84cf0ea5) (w 0x345641785c313ef 0x3454563c0fd158d 0x111c4b784630682 0x34560358069062a)) (q (w 0x34540aec15d10dd 0x163c4448d45109a 0x8040fd826d00b6 0x3646a34d158fe6) (w 0x25cc330867108ce 0xf6c5ac858d101a 0x6ec0c581950326 0x78c1bc837d036a))) (q (q (w 0x170c2e78d1503c2 0x1fcc120882f0ba2 0x22246a2884d062a 0x7ec136805b0b1e) (w 0x25bc0ae4d158402 0xc541bc806900d6 0x222468a833f0fe6 0x8040fd826d0b1e)) (q (w 0x57602d8d45109a 0x9c40c985130509 0x25be12082f08a27 0x25bc15d8d1f0151) (w 0x57442f8513101a 0x16c321858f1112 0x8040fd87f304da 0x174c34586cc80b7)))))))) (q (q (q (q (q (q (q (w 0xa7c02d40a98b9a 0x57616582f080b7 0x16e02d880d0482 0x2972289c45311fd) (w 0x345626e868b08a6 0x2452696c0f31a59 0xee41098bc1177a 0x2d7432b86530d5e)) (q (w 0x18243788a4d0c6e 0x224c120882f0b86 0x5ac3cb4d4580b6 0xbdc6a2889d04d2) (w 0xa726a3c24105e2 0x84c2a84d4988fe 0x22e44574d4f841e 0x354e041838e9aa3))) (q (q (w 0x34e2044cc870111 0x159442f888914e6 0xde40c5830d1a2e 0x222268bc5cd03c6) (w 0x62c0eb8565150e 0x6f40ee4d398b9a 0x355602d88930482 0xcdc6abc68f0ac5)) (q (w 0x34e4543803d1112 0x4946aa818b03ae 0x17341d28d1700ce 0x16c44982410ba2) (w 0x31e4247403d909a 0x34bc0bc803d067e 0x303a01ec05b1126 0x34e629a8d17896e)))) (q (q (q (w 0x9b421e88b309d2 0x1aa450e87b702e6 0x21bc10081fb04d6 0x191c37388a5007a) (w 0x21f42e785cd087a 0x8040fd826b04da 0xa5a01ecd470fe6 0x1d3258ec1bd163a)) (q (w 0x11fc1f183510dfe 0x1b74022802304f2 0xa5c58e81dd053a 0x1aa40de88b31a62) (w 0x1b9c452803d06e2 0x1734135843d0c8e 0x8040fd826d0b9e 0x224c6a387f310fa))) (q (q (w 0xf6417824100b6 0x16c4498b1d0fe5 0xcfc6a94d559a8e 0x9b4135843b1aaa) (w 0x9b66a3820103f6 0x9e4480c6f51201 0xa5c034806b1aab 0x11ec0de8d31053a)) (q (w 0x9b44268971105e 0x351c02d88930fe6 0x2c7201ec241007a 0xf44378d59868a) (w 0x16c449826d109a 0x291201ecd470fe6 0x1af2136c34f0206 0x123a522c6ab097a))))) (q (q (q (q (w 0xcfc58e4d5b821a 0x357e274896c9abb 0x13a46b0c1bd12d9 0x1914134853b0fe6) (w 0x21f444e87970c86 0x25c46a2815f02ca 0xf412082f105ee 0x25b2321c05b1126)) (q (w 0x19160de8b1d16a2 0x1edc0f387f3021a 0x16c449803d0c86 0xaec1668a64807b) (w 0x25b20f3c5cd0ba6 0x190e0de8b1d1a92 0x16c4498d470fe6 0x326a01ec03d10de))) (q (q (w 0x183448a405b80c6 0x1a5468d858494cb 0x8140fd8c189937 0x2c9260cc8a51a46) (w 0x173c64d4d1b8326 0x224a64dc5d10402 0x30641528c9b1942 0x173c01e8649113a)) (q (w 0x34cc4444c198b9a 0x1fcc69e880d04aa 0x227434082a50546 0x21f42c088930dc6) (w 0x17442e78c190dca 0x1fcc638880c9937 0x160444982a50546 0x20322c0c5d10b9e)))) (q (q (q (w 0x1ba444e82a3192e 0x326c452858110fa 0xa9469e45819832 0xa8c2c088890d06) (w 0x30660c5828a8b03 0x2bb264dc39710bd 0x2043cb4d23868a 0x176c2ec89149a67)) (q (w 0x351620686389a7b 0x224a6a3c2bb05e1 0xa943f9859718e2 0x3526151880d0b02) (w 0x22746b1c25505e1 0x1fcc40681e71a92 0x1a8435182a50546 0xc5423341e78b02))) (q (q (w 0x1a8627b87b68b03 0x153a6a4c18b0ad1 0x1b6a5e3c553178e 0x2dda6b2c4f50c26) (w 0x1da26b3c315097a 0x15ac5b846fb8df6 0x63c12581e29ad3 0x1d6e3ad841e9ad7)) (q (w 0x35b60ca831f0aa5 0x2fd61ed8bf50901 0x1af26b7c62b11f9 0x183c31b4d7189a2) (w 0x10e429a4d7387ba 0x1cbc0dd86f69aeb 0x1aac24d86bc9aef 0x2034349867e9af3)))))) (q (q (q (q (q (w 0x1ab416286be9af7 0x2a626e80a8858b 0x35ea6bec6110e5d 0x3e414c826f04e2) (w 0x17442e98453142e 0x35fe10686329af7 0x24526c0c4c30a4d 0x1bf43914d838492)) (q (w 0x361e1f083749b0b 0x361a6b8c5d71ae1 0x36140e24d8787ba 0x293e52786f09b0b) (w 0x50436a88c91a69 0xbdc17882bb0276 0x1fca69ac5cd0ba6 0x362e12a8d89853e))) (q (q (w 0x34d6452868d1a6a 0x1e5a6c6c101117d 0x347c21e82bb055a 0x34d444e86e70c9a) (w 0x229401e85cd0b9e 0x2944a58cfc9a6b 0x4d46a5800d01d6 0x142c4c88157091e)) (q (w 0xeac3eb810d02ea 0x80410282e7075e 0x362c373889c82af 0x22b417b82bb1a3e) (w 0x21bc0ab87b702c2 0x1af20abc8a51a6a 0xb0466f85dd1912 0x26cc41785c305e2)))) (q (q (q (w 0x322635486dd0c22 0x32243168bd90d79 0x1b7435c86290dd6 0x2f6627481e70d52) (w 0x78408180230ded 0x8c414e8cc303ba 0x1cb43b786191a12 0x322641785c30ea6)) (q (w 0x162a661c4471989 0x1ec325873f0b1e 0x144052843d0106 0x8042e780f5024a) (w 0x264401e85cd0756 0x33aa028c1750402 0x9e40db81bb003e 0x42c14c829d0e7e))) (q (q (w 0x217c02880f9020e 0x190c4498c891986 0x1b741f384e9105e 0x2f6444e84f90d52) (w 0x22cc52487b702ea 0x139a028cd8902ae 0x224c29b86991af6 0xe943148ca10dd6)) (q (w 0x13a40f386b9075e 0x350c1bc40a59166 0x4942c280670b1e 0x3c442681cf10be) (w 0x2c1c1ae83691af6 0x74c58e88930d32 0x174410087d70b9e 0x22cc274848f067e))))) (q (q (q (q (w 0x14443780a5113a 0x1862052cd8902ae 0x1bdc3bb872f1366 0x170c69781bb0dfe) (w 0x9e413b86a9105e 0x3e414e82310532 0x43c084873f003e 0x22cc1f380a51b12)) (q (w 0x21bc0ab86a90dba 0x57c4fe405180a2 0x1460ab8051014b 0x57c0bc8a8d0f2d) (w 0x139e4ec885e82af 0x36412c8d330249 0xa6407c894705e2 0x14440682cb04e2))) (q (q (w 0x9540ae415782ae 0x20340ab87f302bb 0x2a4273415780a2 0x9c40ab889d0dce) (w 0x21f4028880d114a 0x55e01984708153 0xb344658c15128d 0x14440680a909cf)) (q (w 0xaec68e405190fa 0x174c45982f1114a 0x146412a86ef0b9a 0x13c431481e700a2) (w 0x5bc29240a980a2 0x32240b78ce48faf 0x1b8455c896107c6 0x14427886431172)))) (q (q (q (w 0x2a614f87f30152 0xa9a43ec16f00a1 0x15da0f3c0a903ce 0x65c1424bd98ca6) (w 0x1c8c37e86f50592 0x25841188573038a 0x3f408188b90dc2 0x170c13888bf12b6)) (q (w 0x1442788b35105e 0x30561ef8914832f 0x20340f381d3032d 0x13cc6c640a98152) (w 0x79e08186f6832f 0x322617881d512b5 0xbca136c1c304d9 0x7541424ceb90fa))) (q (q (w 0x347e178895b1a3b 0x1c5666880090e29 0xc5444e858f1111 0x161419f8379138e) (w 0x6f444986990b1a 0x1442e885cf036a 0x278a2e7c0a910de 0x14407a885f10fa)) (q (w 0x21f64f180508ba3 0x57c0b8894b0f2d 0x12dc64d479780a2 0x1443cb852310fa) (w 0x26322e8c80d0ba2 0x1fcc02885cf03b2 0x1a403589008b9f 0x21f40b482ed03c2))))))) (q (q (q (q (q (q (w 0x173c14e829704f2 0x1fcc6758051105e 0x12dc4ce45cf8152 0x173c42f83970f2f) (w 0x2a443785d1109a 0x1cba2e7c80d00a2 0x7c37b82f70416 0x9e40db81bb02d2)) (q (w 0xa743db873f04ee 0x43408781090532 0x20bc2e185cf01f2 0x14467580a910de) (w 0x170e406829f0fe6 0x170e2e182cb19d5 0x23aa2e7c31708d5 0x174c27145d1862a))) (q (q (w 0x14642e683af074a 0xe96406805108be 0x1441d28c1f1149 0x138e15d8c44874b) (w 0x30321d2c3a500a2 0x19744d545cd82e2 0x1441d285d393b2 0x1cfe6ae8892874b)) (q (w 0x1cfa417c05d02a9 0x114c24784910d32 0x21bc3f983a510be 0xe962e184e90152) (w 0x1a862e186a100a1 0x203239fc29f0749 0x174e028873f0ba6 0xe0414f81b303d5)))) (q (q (q (w 0x11d40438d270656 0x7ec696836d03a2 0x114c01e83ab0402 0xf41738d40807b) (w 0x198434c84f70f6e 0x217c229848f0922 0x81410083a50ba6 0x2a44378051075e)) (q (w 0x1a8201ec5c309d2 0x2a4437803d021a 0x1d3c0c78732807b 0x2a60a082f080a3) (w 0x4ec17841b385ee 0x7ee12a81d185ee 0x118a100c1030dfd 0x2d72102c31b166e))) (q (q (w 0x1cbc1d2c4fd1a12 0x2dc412a83a48757 0xebe2f286be874b 0x77a2e1c31b08c5) (w 0x1ab435f45d3809e 0x15c62b8865e8d43 0x6ec1ce830f19b9 0x190c66d829d0b8e)) (q (w 0x12141f08c5109f2 0x6f454f473f888e 0x77c66381e08f6f 0x20365b882f68fe7) (w 0x330c1ce484d966a 0x217e27c84fd0d52 0x21be16481990515 0x1d3c5b880a91099))))) (q (q (q (q (w 0xeba054cb350006 0x1b9c48343af85a2 0x2a41f18cf2909b 0x120423283bb097e) (w 0xe22054c44708ce 0x1d8243ec599086e 0x1694328488980f2 0x6840ee48938be2)) (q (w 0x227616086a08343 0x229618b834119f5 0x2a2475c2551585 0x6e448a40a99666) (w 0x17545aa434b8696 0x27da480c6d31662 0x845a249ab81c6 0x8401381e2938f))) (q (q (w 0x1b841f189aa93ef 0x120402680c30006 0x2a459988b5088e 0x172c2e4865e953f) (w 0x5d40bc877e9587 0x2cd45b881d09663 0xc3c1ce4b379666 0x30c2b58b36968b)) (q (w 0xc54f84630052 0x22d42238481009a 0xb2414540a98152 0x18443704a9f831a) (w 0x9c40c6817a966f 0x2d562ff856882f7 0x1920bdc19302f5 0x1d3c0c04c51812a)))) (q (q (q (w 0x6060c0865e9937 0x93612682450e5d 0xaba661cc3f0f09 0x2d14231414b8296) (w 0x331e32b86bc968b 0x2a6266ec27316e1 0x1b9c60cc2bb1832 0x2432675c5f10e32)) (q (w 0x229260cc5f11832 0x174a452c30f068e 0x1140ef45d38092 0x174e2e984850096) (w 0xb2c4ec8cdd05e1 0x33ac4514cdd8e9e 0x337443d88871136 0x119c25b830d0776))) (q (q (w 0xc22380e508ca 0x2a427e84f909e2 0xe7459785c299d7 0x174c07380df0dfe) (w 0x33ac0c98b811632 0xc22384f909fa 0xeec66e45c38152 0x23ac2328467093e)) (q (w 0x111c07282551ae6 0x170e2e180a90006 0x170a597c0fd0909 0x1a41bc45c3944e) (w 0x5ac17c4a27868e 0x2014373880e99bb 0x1b64304818099d7 0xc8c3a2871e8303)))))) (q (q (q (q (q (w 0x114025837b0fe6 0x41f083dd090a 0x1fcc02584848e8b 0x25f438f834700d2) (w 0x600087450e9e 0x26aa1a3c6730ac1 0x163c2b0474581ba 0x941d281e292fb)) (q (w 0xe743ba86ff0056 0x2c2c27e80010e9e 0xeec24f8643158e 0xc223846508ce) (w 0xe96010837c8003 0x6ec24280490fe5 0x127e38d86f50206 0x1bfa3f9c5ff035d))) (q (q (w 0x2b1c39f829d0376 0x34245af83aa8e7f 0x1bdc0e882430496 0x1dbc39f810303f6) (w 0xc2238029093e 0x7ee3218ac709fa 0x111c0fd8c5908c5 0x605485c30002)) (q (w 0x1a240fdc54512f9 0x201c40488d7101e 0x81e01e82068757 0x25da24fc03d1279) (w 0xf430245c3807a 0x24f601e89788c0b 0x5a008c03d0021 0xf400d4017807a)))) (q (q (q (w 0x25de01e8b8a8037 0x24a4bcc03d16c5 0xf46094093807a 0x26ae01e8ce092fb) (w 0x1d8201ec03d0391 0x1ab457d41c9820e 0x2d7e008877a95f7 0x119a5b1c2550c71)) (q (w 0x6c3b04b8b8e8a 0x10844be80111827 0x5c3b94ce1885a 0x300a693c0110036) (w 0x349439f4d2d8dce 0x4001831f0636 0x2b1c05484fd09f2 0x118c62c84668003))) (q (q (w 0x2c2c22380010153 0xc7e2d083888003 0x2d7a39fc33f0909 0xdea5afc01b002e) (w 0x6c2a14d25808a 0x30440ad4d2f8022 0xa1204fc10b013e 0x16543904c118cae)) (q (w 0x4400b8c128e43 0x34ce10482f09827 0x1cca69ac28519e2 0x1b026a0c2bd0592) (w 0x21c48b4d439822 0x5e421e80be922f 0x2ffe2d98bfe817f 0x1c8634881a50e41))))) (q (q (q (q (w 0x352e12f8265040d 0x35d63c18d750fc9 0x1926bdc5b30719 0x2e2a04ec1c7013a) (w 0x12fc2238341114a 0x22961648d04838f 0x18da5c5c0171a5d 0x92417b4d058c1a)) (q (w 0x362612c882a9a5f 0x2d126c5c18b1869 0x38c06e87450dfe 0x2d162ea85548e8b) (w 0x363618b80e308cd 0x201c46b85a70c91 0x71c2314d8f901e 0x1bd43a5831d06a6))) (q (q (w 0x71439187270e5a 0xa742b98231009e 0x71e223848519b6 0x2b1c27e84f90fc2) (w 0x38c51244858002 0x43f0885f0dfe 0x2a3469687f490bf 0x5d42a3878302d6)) (q (w 0x343618b8d0c944b 0x1d16686874508cd 0x217c3fc8a250fca 0x13e427487e1088e) (w 0x1e8427887eb09fa 0x1fd242fc00109fe 0x1fe40b586e7151a 0x34342688d750a6e)))) (q (q (q (w 0x3644648467096e 0x121407c810310be 0x1fac3d08175158e 0x13c427f84f909fa) (w 0x43f0844709d2 0x119c20683a4890b 0x1ddc18e83530c32 0x1ca439686f50e96)) (q (w 0x8c40e287230e4e 0x25b435783e30ae6 0x436f80fd0dc2 0x22d42238481009a) (w 0x43f08485063b 0x13e400081c6890b 0x71e563800309fa 0x1d12393c6110db9))) (q (q (w 0x1ca60818ac7088e 0x812242c29f0909 0x14345af47458a82 0x8943c247778a0e) (w 0x10dc21c880f10bf 0x5d464080d91962 0x201407c87290ffe 0x13c427c84fd038e)) (q (w 0x250418e87a309d2 0x111c24287fb0fbe 0x71e61c80018002 0xc7636e8d0905e1) (w 0x111e37384270a71 0x18d2242cb0505e1 0xb2c61047298c22 0x17c43448346916b)))))))))) (q (q (q (q (q (w 0x21a3c4b30b4e 0x461381c7116a 0x71e1db83748003 0x1622000cb0b0001) (w 0x28fc2c243b798de 0xc0e1818040916b 0x20ea0d1c1a313c1 0x1612464c1070216)) (q (w 0x10d441149e18c3a 0x10f429e4a258852 0x111a613c6e71843 0xee41ba4c398a1a) (w 0x32c637384b298df 0x34b62f885a70ac5 0x180a11ac23502b5 0x35d62b38563079a))) (q (q (w 0x14ca633cc670ac5 0xe8c1e3853d11f6 0x364641b86cd073e 0x16126c9c16b0f21) (w 0x1ca26cac6dd0c0e 0x7042bb4d97960a 0x17742ef4d998c1a 0x366e0bc87848bbf)) (q (w 0x20ba6cec6530779 0x8c430c482f80c2 0x81c01e89e09b3f 0x2d7a01ec6730d6a) (w 0x1ca24f0c4d709be 0x42c0e447298492 0xe441f6836e8393 0x181c2c34da1871a)))) (q (q (q (w 0x69c19685649b47 0x19b42b34da58b5a 0x183c48a4da78cc2 0x133425e89149b53) (w 0x36ae219853c897b 0x28b26d1c33f1b45 0x26c05e4dad8d5e 0x98c12e82069b5f)) (q (w 0x135c26f882284bb 0x36c6037837c84c7 0x1f626d9ca3f17e5 0x5ea696c1831a5a) (w 0x1674352417b8322 0xbf617e8d0c9b6b 0x1df2686c4a516bd 0x1a92492c28b124a))) (q (q (w 0x186c2c34db78b52 0x36ee10e81ae9b73 0x36726dec61b0c9d 0x1b8436f86110c1e) (w 0x1fcc2b34d9d966a 0x159a3f9c6890ac2 0x16226dfc32d035a 0x22d42c4405f80be)) (q (w 0x224e21b88929b83 0x6c00880170eb1 0x371625b8c189b87 0x26126dcc3591b71) (w 0x108c6de4985864e 0x28ae1308a2a9b7b 0x158a61dc61b1875 0x19b422e8bd3043a))))) (q (q (q (q (w 0x1b8c2f886890cd6 0x1b8c2d186a50b46 0x2f4c10a85629b8f 0x37260da8da2842b) (w 0x20126e5c1bd1511 0x163c5f74dcd8afa 0xf64114891497df 0x37461dc8ac49b9f)) (q (w 0x15ac6a081b712b5 0x1b341e388369ba7 0xc5e18b856a9bab 0x1dda6ebc25519e9) (w 0x1b9429e853b09be 0x182c532477782ea 0x299603481e08c17 0x2cea569c03915a5))) (q (q (w 0x16646dc4b3b8d32 0x320e3418c829b73 0x2fa64ec6e71939 0x1a0c6db40bf8102) (w 0x34b60c48d2c9b6f 0x224a6dfc6911b7d 0x166461d48938dce 0x25ce18089729877)) (q (w 0xeaa58bc20d162d 0x1a4c5cb43ab8d72 0x27e009809e972f 0x34f22efc5c50bbd) (w 0x171c3054d3d8b8a 0x32ee0e08cba8c17 0x2fd217fc2ff0695 0x2c641de434b87ba)))) (q (q (w 0x2fd63448d2c877b 0x279a04fc3a9013d 0x2a424f3c6810dca 0x5d45e84a9182be) (w 0x34b62be887697a3 0x3766206806b19f5 0x376e43f857d1129 0x246a6eec4291715)) (q (w 0x135c6c84ddf89fe 0xfcc3124de18d66 0x19404e838f0b0e 0x23b204ec3610396) (w 0x1e41c743f38b4a 0x11db 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,67),(2,8560329696078257004680),(3,1108007568822427798),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(22,7674638256168252850309),(26,66800826099900788803485832),(30,5132071149981424160061994871103650),(40,17614319690372888063741565640026431525),(42,7933032307332180639879),(43,122060220211335),(45,1108003719927357575),(47,74357498236005667501695111),(58,8560226109437932347527),(68,74357424408490929508958408),(73,1031448024156020871),(78,4868352778877511753253117848780935),(79,999912927468445831),(82,1319037),(84,5704925252),(89,67103094448298091678449812),(95,1085491216597000332),(105,1031445275242807492),(116,70126147096801536703266948),(147,136351522562183),(150,1098995421161300116),(152,68726725247029),(153,9335174021313602404500),(163,1450016),(165,36874451373274902995132439),(167,1098998719897100436),(171,990909025943101573),(174,7583735849),(189,262463237744585285533027155974),(190,144296340689158281091032394228289358675972),(191,9335178535360133824573),(192,122105677245192745599516722),(203,6510272543),(206,10773132750418941878276),(207,10773348923201055662084),(208,722987208006830026910370938884),(209,9335097462319832473769),(215,810742502202318980),(216,1026919682631073957),(217,761904),(226,10847144907794660253702),(227,418877101442646084),(228,1134994527406293116),(231,95668787273862),(232,393237),(243,14647106643978392584196),(249,393233),(253,9003096605238333579460),(256,15089828501747421822980),(258,454917444139106381),(259,102266259734690),(266,604186074354943536044875063464),(274,925713),(278,73753182900152593737752777),(282,67101913924231918769062030),(286,1153060607123661005),(294,14610330271413866733609),(295,152464114477142015958780081212700852887598),(302,837766848812695697),(305,9335169517714511872120),(310,6912925703),(319,102266662445202),(324,454892702778335252),(336,76171329655755785862004884),(340,1139531666433941652),(342,491537),(346,9445746397715132317841),(347,1108003719927685270),(354,68726724976693),(368,16912982196),(370,54432335847494),(372,1564830),(373,1121513419298078868),(375,62126433837088),(381,80273342496835),(382,262470492295739760873408970758),(383,17614360255194815450199064448174727207),(385,623994324093648022934819766405),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(395,122406875511274444941312006),(398,13503566162689427882044),(399,8523332621290513662121),(400,11953868503918762827780),(401,11953940561512800755716),(411,954875284611965060),(412,1026932878649892996),(413,1026937276696404100),(414,1026937276964839556),(419,77380587593330983257538729),(421,62128246104143),(422,56631426146311),(424,12027664488512367419398),(425,12027736546106405347334),(426,12027736550504854511622),(434,1099004217455689861),(437,963883583378350214),(438,1035941177416278150),(439,1035945575865442438),(443,122060220784775),(458,125908377215123),(459,120960709206197),(462,15053020595190753755202),(464,923326993851793540),(466,360328106927628293),(467,932334193106534532),(469,76471790025011701868167220),(470,986377388634980484),(471,68727664844845),(472,119860593524899),(475,609136625549358436973267959942),(478,2292162378722577750530310229311524),(485,1153060606586691772),(489,1085493419378811013),(498,62128246087753),(500,1842030525603495980),(501,1098999269787607236),(505,76473561187226685007274180),(526,2271892346101135253292025345753104),(547,76473450434700800018735264),(552,14757800630218742456338),(558,9445872513900143747260),(568,120960574849172),(572,9445872506202152935572),(577,51682885648403),(578,8187772975),(583,122060220711062),(586,1013428127551529110),(591,9445746390018014355616),(601,9445872513900143747292),(604,53332421550112),(606,2535563671855448907461402672087084),(625,1548385),(627,1024053),(649,1139534415213011140),(660,76473782561672966145056988),(662,936859236700815493),(673,756685010740740136),(675,905310946343420049),(677,37782953708079925550268453),(686,604185166959516967586600624276),(690,1062977070777794724),(693,1823994134176776196),(696,4501505510174120886311),(702,56631359103017),(703,1076488417469587590),(704,454910297112125460),(707,1071984270166769830),(709,1026937826452086931),(725,77380144857964063808102545),(737,623995533130310267332200071364),(742,6509895697),(743,414377899861377029),(744,454910297179234340),(745,391858250309730311),(751,309519165997544756919495245870),(755,13429788193594314358860),(756,13429788193594314358828),(757,13429734148748914294828),(758,13429788193594314162220),(759,13429788191944442740780),(768,1080994217999302828),(769,1135039063399170220),(770,633901471333153050184327495884),(773,279808000370424893023302664236),(780,13503521126143398363182),(785,131957436235982),(786,131957436039342),(787,131407076245678),(792,37480722203630075017445425),(801,6912925737),(802,118207567159337),(835,136905640345652),(848,68726724984891),(859,74357940935341591244529842),(861,563009333827764284),(865,68726725247036),(866,563000534513369133),(873,1153060608667254972),(875,8389402655),(888,8188207207),(889,9445872508950864896200),(890,1769950938648330244),(891,1787965337157812228),(892,68727664771125),(893,1643872141999194156),(894,1769972931565568044),(895,1842008532686258180),(896,7748447747163028619411),(898,1031445275377049801),(899,8560329692229227577479),(900,9445872508951535780027),(901,626473226745130336672335659056),(902,1031445275242733716),(903,3186967),(905,3252503),(906,25994340317128732167946244),(907,3350807),(908,9335137994716412084412),(909,3219749),(910,3252517),(912,1040457421158785193),(914,3252519),(915,8188207151),(916,7584186415),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,14794766178158820032578),(921,1819512527466643500),(922,1121517267924459668),(923,8892362086054467592393),(924,118478862613607843522478096),(927,109407246106646),(929,3252549),(930,463926292661289037),(932,3252551),(933,3318087),(935,14942340130748496445506),(936,3318097),(937,14610298737421724516418),(938,80273342496875),(939,1026900988382969956),(940,900800198816596040),(941,2271892347914856037619194541916176),(943,954843394345042004),(944,1134987379439861884),(946,1080944183911415920),(947,963850593599782998),(953,1035908187637710950),(955,76473745582598280105418804),(956,1008886589873487968),(957,810728206269186100),(958,486444288650321940),(960,69218862368687170989236274),(963,609134207402548785087855706262),(964,12081062043),(971,14831853662),(978,1044949476249731241),(979,711649014467035166),(987,56630687637535),(993,1062977070777794597),(995,454900949786730537),(1003,6510329936),(1009,1085494518890438791),(1017,626467786025566774630070681732),(1022,76472860084835697019748486),(1030,1819512527466602528),(1035,2150098844208105591415719610859524),(1037,2150098844208105591415721020260358),(1039,8892362091552025682056),(1041,1117012568181407864),(1043,1639378441399312433),(1045,3557163040),(1046,8892402629997261095009),(1047,8191250673024489439367),(1048,486444289120182308),(1049,5838880799),(1051,633901773896676373164203933900),(1053,1116972980930379896),(1055,77380587588826834210037908),(1062,9335137992517053128864),(1071,98965711102004),(1079,55528894341140),(1086,8892371098750475092164),(1092,9298064316948259307644),(1097,9335137994716411928752),(1102,8389492795),(1104,959359089606967336),(1106,55528894382125),(1110,491551),(1111,463922444504809545),(1112,463924093772251215),(1113,1024094),(1114,609139043437913678974176051366),(1115,563009333223923780),(1116,770131),(1117,102265185853589),(1118,1007638),(1119,770070),(1120,8302039248048467902494),(1121,51682885394454),(1122,434198),(1123,5838905375),(1124,1116980128896811128),(1125,8389361724),(1126,954846142989500446),(1127,8389304373),(1128,77380144848956864486310063),(1129,9002970490153102114949),(1130,959382182841196677),(1131,8744567407048492089396),(1132,8744711522236567945300),(1133,9445872512251077689564),(1134,60480052568134),(1135,120960574963893),(1136,12950091770787864870978),(1137,1139547611097530583),(1138,1153058410315186389),(1139,99517077585960),(1140,8053489704),(1141,7584178217),(1142,1044949476249747591),(1143,73753182891143743537709225),(1144,1040449725517078678),(1145,8389509214),(1146,72846488539946319787458735),(1147,6308945990),(1148,9003024534998502449353),(1149,8302039255747332260001),(1150,1024110),(1151,1139534415078768836),(1152,633901772789619494721535385668),(1153,3557064724),(1154,990909029768831124),(1155,9445818456959310438560),(1156,756686656652083240),(1157,1116974629257904180),(1158,9445872508951536042172),(1159,139104663568468),(1160,139104663273524),(1161,1080945831702069300),(1162,262470492037476332793191841836),(1163,1085491218744918185),(1164,117653515960360),(1165,7584145502),(1166,1044947826982305928),(1167,9445872508950931939516),(1168,563012082741321808),(1169,1139534415078654100),(1170,633901772789227611178028793876),(1171,1008928925903593630),(1172,1013428126947205270),(1173,770139),(1174,77380587593335931865440464),(1175,770099),(1176,9335052421375286984858),(1177,77380587633871626576699580),(1178,9445872500154973159629),(1179,382843355748802580),(1180,131407076188334),(1181,8892267485169968095374),(1182,1139514621721690274),(1183,1957982),(1184,712735),(1185,83021986971678),(1186,1040445326731427912),(1187,4026966036),(1188,8389361717),(1189,905311496099233937),(1190,7583637536),(1191,8389042208),(1192,68723033915428),(1193,8389042212),(1194,8389492796),(1195,9335178535360133562461),(1196,136903425425460),(1197,434214),(1198,454896551270432809),(1199,8560320698775009566884),(1200,53332153090118),(1201,45633759518740),(1202,13540387581146570522690),(1203,2271904730338006202848682145497134),(1204,108307264643142),(1205,1098995421161226333),(1206,770086),(1207,1450044),(1208,6509953055),(1209,32039670540121858879045636),(1210,2150190453584585897409895756611588),(1211,8412697195593711812805),(1212,65894390187793823386845316),(1213,4026966052),(1214,1013429776953188487),(1215,4612194984565687156772),(1216,8449527613002764886148),(1217,53332018855968),(1218,76473561146694288360972489),(1219,12683968544),(1220,9335097462319832735908),(1221,7382818854),(1222,794672),(1223,463926291520200745),(1224,8191138083033805144206),(1225,59380406575172),(1226,486444291267928132),(1227,8389607521),(1228,8389402709),(1229,1024048),(1230,6510329948),(1231,14831853655),(1232,2056286),(1233,454892702644117542),(1234,8302025739450421870751),(1235,8389492828),(1236,76473634987712128990462130),(1237,1013429776952729733),(1238,1153058410180968679),(1239,486444289657053225),(1240,9445818464106941382829),(1241,68727664943149),(1242,77380144857964063807209504),(1243,563017031214399537),(1244,454914145604223049),(1245,76473745654667421699965096),(1246,454910296508121096),(1247,1237030),(1248,8412616116498780954676),(1249,563017029805252677),(1250,81919790981188),(1251,22542538678277),(1252,67623992074260),(1253,508960089106333764),(1254,67627213692996),(1255,563003285440069692),(1256,508960090381426720),(1257,454910296977907782),(1258,125357010518181),(1259,508962286787174438),(1260,5704687666),(1261,434208),(1262,53332622876752),(1263,9002857884215941685285),(1264,9335065932723052249140),(1265,53332622876704),(1266,436895898602676292),(1267,1139547610426384585),(1268,1121518367436087446),(1269,1098995421160382485),(1270,8560320698775009263749),(1271,47833453846550),(1272,68915413108917429611495476),(1273,1108003719927218271),(1274,563000534983155732),(1275,26391030702085),(1276,1031445275242299525),(1277,963862685744357416),(1278,1024032),(1279,7584096297),(1280,7674566190327676371077),(1281,8302025743298779676831),(1282,55528894382121),(1283,6778429481),(1284,1098996520874180756),(1285,1318972),(1286,76473745654672370307825840),(1287,62871669684270893737582734),(1288,42540427931314924294277170498675302548),(1289,981901280825409620),(1290,53332622934047),(1291,1108007568553975958),(1292,32988100558865),(1293,67626274054214),(1294,8187994143),(1295,68727664713788),(1296,8486403092793753395252),(1297,1080990366486618164),(1298,9150598490336890331256),(1299,391853304319385607),(1300,9445818464106941358256),(1301,72845455265533977341075592),(1302,67077793439838),(1303,5030607103040759198264794079887496),(1304,1121523316177813670),(1305,9076811512392852299974),(1306,1108009218089869510),(1307,454910296507842580),(1308,563009333827960868),(1309,9003042553245503996109),(1310,9003074083391569952837),(1311,131957435981998),(1312,33551491928950896100589612),(1313,8389304380),(1314,68726725238869),(1315,60480052314153),(1316,8389320735),(1317,62129319985222),(1318,62129655570480),(1319,62129789788230),(1320,9445746396615486808224),(1321,9445872513900344090685),(1322,1153045213624926303),(1323,9445746393866908729503),(1324,9445818456958974943392),(1325,563017031214735420),(1326,1098999269653364869),(1327,117111142907997),(1328,508946894631018513),(1329,62129789542417),(1330,328789163828887559),(1331,1080990368634101844),(1332,463918595878494230),(1333,9076843046387410083975),(1334,117112082825397),(1335,1139534415481462938),(1336,8781690634858913120422),(1337,118211795779765),(1338,9445872500153832145056),(1339,1013430327111630998),(1340,8892371100950437871782),(1341,8781690636508180562086),(1342,360328106927792145),(1343,60480052568102),(1344,8560329696077853819015),(1345,131951059410985),(1346,1024085),(1347,56631627399206),(1348,463926292795432998),(1349,9335151509363249086587),(1350,7583563793),(1351,9445872500154369015956),(1352,1153045214429700129),(1353,9076870068535266418886),(1354,9002970490149545255045),(1355,138553900974141),(1356,77380587570812985120686244),(1357,9298185943824139460677),(1358,1153058409375523029),(1359,29140078370836),(1360,9445818456959444811983),(1361,8117526758669507674244),(1362,1024031),(1363,434207),(1364,121502545199136),(1365,9003002017000365129797),(1366,563012082606710825),(1367,1958010),(1368,7047444454062500708488),(1369,508960089106317320),(1370,1080994217999302821),(1371,62129320009769),(1372,794715),(1373,508967237811044429),(1374,1130538760830238870),(1375,62128715866161),(1376,60480052568105),(1377,7181320242),(1378,307042076661112988414421516332),(1379,712723),(1380,53332421550148),(1381,6510305312),(1382,679958),(1383,9445872510600199241915),(1384,62871780364728738858016908),(1385,13221855373),(1386,4949494795785780156669271110729876),(1387,1826938),(1388,1130538760830337174),(1389,56631426072617),(1390,56631627399209),(1391,7382769695),(1392,7674777890300112208007),(1393,1237086),(1394,6509994032),(1395,99515802632276),(1396,1139527817807634633),(1397,74961333834901890245099640),(1398,62129320009798),(1399,1007654),(1400,27490542338055),(1401,508960089911697440),(1402,999917328266420359),(1403,16912310332),(1404,68727060865084),(1405,68726054076475),(1406,968387732626989206),(1407,8389361723),(1408,68727060865116),(1409,56631627382820),(1410,8187682863),(1411,8523395679379461947524),(1412,6308634671),(1413,107),(1414,307042983687519092713074475052),(1415,68726255132717),(1416,307042983687532610109160570929),(1417,401455),(1418,27491079364645),(1419,37480832969660160073408558),(1420,7181475876),(1421,13503521121193985269806),(1422,6912786473),(1423,68725651120160),(1424,56631425687559),(1425,56631627210784),(1426,59380540940324),(1427,463924644064911433),(1428,1031445275242807497),(1429,59380540940356),(1430,980480551227314684194674253890),(1431,47834259308563),(1432,123705862897680),(1433,876638),(1434,770107),(1435,7584071727),(1436,134702322122836),(1437,1071983720276877513),(1438,56631627014151),(1439,436896998047211552),(1440,138553499295951),(1441,76473782561666368001384636),(1442,130298906443812),(1443,53332488224799),(1444,1026940575633997924),(1445,414377900465856589),(1446,1040449725718405270),(1447,122060220710935),(1448,118207567093831),(1449,118210788319255),(1450,76473561133181838197891236),(1451,1108007568553697430),(1452,55531042119757),(1453,7181475908),(1454,901179),(1455,981897982156111924),(1456,9150634525732254580777),(1457,62129655382057),(1458,68725181653069),(1459,2271899778577775274351287710793772),(1460,2271899778577775274351287710793789),(1461,15053047628335000698926),(1462,12064648055249806393410),(1463,8389091360),(1464,1819512527466668073),(1465,981902380337037398),(1466,262471701406026817888745537580),(1467,50583642480708),(1468,1135043453593067613),(1469,8560329699926614810760),(1470,62129789599785),(1471,73752887671172173986431108),(1472,55528894308372),(1473,5192923329947630627136762545610900),(1474,393247),(1475,1134993975838253151),(1476,108306794856456),(1477,981897982156013608),(1478,14942340134597927993410),(1479,14610298741271156064322),(1480,9076798001593969074199),(1481,9076838533990616055943),(1482,1080983771162443888),(1483,66498779337645340180627590),(1484,968391031363379333),(1485,1040453574143320214),(1486,42041825443638678169279933591151755396),(1487,74357498236005667501834374),(1488,1044949476249747589),(1489,70126110207823587592184006),(1490,9002970490152766840979),(1491,7674750867053080666247),(1492,122060220710950),(1493,508966138433806377),(1494,589329584920792348176835461254),(1495,604181540181999570305777287332),(1496,436892599463739424),(1497,563005485335814217),(1498,6308945987),(1499,14647174186978827886598),(1500,1067478469435760772),(1501,12027664488512367419431),(1502,6912622639),(1503,56628204453895),(1504,56631426162767),(1505,109414628065353),(1506,15053034108739421585474),(1507,88255311515560969450618884),(1508,68727664902197),(1509,6510329941),(1510,515044718053547161498277707908),(1511,9445746397715132653728),(1512,1153045213558153375),(1513,604186074354943536044875022504),(1514,1153045214430617760),(1515,563012082606833717),(1516,67627347927078),(1517,127008023060627),(1518,1108009217821393055),(1519,756691605327175720),(1520,130298906689604),(1521,8389402677),(1522,508960090515644448),(1523,7785431311700773118084),(1524,62129319976991),(1525,2292174756914044825259623993327660),(1526,73753367372096930460377261),(1527,9003096605238333579428),(1528,1108003720128938134),(1529,1121527164602982497),(1530,1139536611148849264),(1531,307042983687519092713074475045),(1532,454917444139032612),(1533,9003042553245503996105),(1534,9445872506202488479932),(1535,77380144848953015792959657),(1536,454914145604149268),(1537,9445818456959444656288),(1538,4612235519709502054470),(1539,86871083065377),(1540,15089819494550180372486),(1541,1121517267790217349),(1542,2751725585),(1543,1024092),(1544,67623992074276),(1545,1135026966690889852),(1546,2251609936497483573855380341899308),(1547,8389402711),(1548,633901773564567414845756317716),(1549,1153045214564941973),(1550,436900845800644625),(1551,1024097),(1552,9445818456959310102673),(1553,3557179412),(1554,1153045214564941983),(1555,9335137992517052792977),(1556,6510272597),(1557,83019436843090),(1558,1031445275242733749),(1559,47834259144711),(1560,6510272534),(1561,14832083004),(1562,130298906689572),(1563,3006791),(1564,76473450434699699634307231),(1565,9076883578784056991945),(1566,9445818456959444811977),(1567,8892344050210917433480),(1568,6510272579),(1569,70126220951342272520454278),(1570,794684),(1571,794677),(1572,1548320),(1573,9335178535360133824544),(1574,1139534415213011125),(1575,9445872513900344999968),(1576,59847953106111429574983815),(1577,9335097462319832539309),(1578,8389042196),(1579,138003609215111),(1580,761877),(1581,434196),(1582,3221479441),(1583,696373),(1584,1031442526463664276),(1585,490936345016475718),(1586,1040449725517054102),(1587,4949482416688578056022604863799428),(1588,436899746289025041),(1589,589329584920792349826102902918),(1590,69218862391226615509000252),(1591,490934695480574020),(1592,6912647209),(1593,1031441426750709908),(1594,53332488675408),(1595,1139534415078768788),(1596,1826941),(1597,1220661),(1598,68727060881502),(1599,1153058410181042407),(1600,905316444572663956),(1601,140754200355045),(1602,1013427027905642644),(1603,1108007568553951367),(1604,32988905938981),(1605,114905475432480),(1606,1139528917520589001),(1607,122060220711047),(1608,454916894383292489),(1609,563017030140862524),(1610,999917328669073543),(1611,68727060865077),(1612,995412079304810661),(1613,262474119626695511910847709250),(1614,9335137996365679403184),(1615,1121518367436087431),(1616,8389533799),(1617,9187577559523157352663),(1618,1153054010859307153),(1619,73753182904656193364926645),(1620,9335137999112780685444),(1621,1139534415213011092),(1622,9445818464106941382765),(1623,75321915809860),(1624,9335178533710396661980),(1625,56628204609558),(1626,14161494171),(1627,114903864623112),(1628,4094124070),(1629,6912614447),(1630,495452590436966473),(1631,495452590638293065),(1632,9445872508950931742893),(1633,596755107654527193536763691024),(1634,563017029335531597),(1635,68726725247027),(1636,110016824881920224040419396),(1637,981897982155816976),(1638,62127776063527),(1639,2515298598550835422096582739853378),(1640,1252047978764681234),(1641,122060220457095),(1642,1040455223679312073),(1643,7382720599),(1644,68010268423848631332905102),(1645,901142),(1646,4026925073),(1647,262472003526792244406432153644),(1648,9298172442926567202940),(1649,633901773896676373163666931885),(1650,53332622811168),(1651,252559716987521837668862312452),(1652,6510051359),(1653,9482765963555997745204),(1654,9298059812248247607377),(1655,8892402627796626940069),(1656,2028404386586195586886435954900998),(1657,7382687823),(1658,508967237542551600),(1659,7382769751),(1660,1008926177124515936),(1661,262470492037476332790507159556),(1662,549710364806472495737670254724),(1663,67077793480783),(1664,47834259382345),(1665,12685050031),(1666,508963388110798895),(1667,8560329705974398263431),(1668,13503521126143398363185),(1669,1067476821644779680),(1670,8228243265655498244148),(1671,120960574890117),(1672,8117526773515532419205),(1673,9076870068535266394151),(1674,1139534415213011077),(1675,1810557),(1676,9076870068535266394247),(1677,486445391383273513),(1678,2213848007116476194855),(1679,32988906012713),(1680,61029808365618),(1681,508963389520404553),(1682,360328107061862407),(1683,1035947774888738918),(1684,309521885859214903958233776159),(1685,53332488618001),(1686,8412724160559646957609),(1687,7583686688),(1688,56628070391816),(1689,4026900517),(1690,247607957346947703477079523334),(1691,515044717905919157466534314116),(1692,1013431975908999293),(1693,9003074085041039228965),(1694,279807395833728110513388732462),(1695,9999712309),(1696,1819512527668027438),(1697,563000534983155748),(1698,508966136688746544),(1699,1548336),(1700,9003074083391570214949),(1701,1085469776657326242),(1702,7342691439533838475398),(1703,55531914371117),(1704,56631157776457),(1705,1044949476249747601),(1706,25994340321632332130861060),(1707,8707908163813708046500),(1708,56630687899689),(1709,122060220711071),(1710,13355507753),(1711,1826854),(1712,6912983081),(1713,7583793193),(1714,67077122302031),(1715,563005484866117705),(1716,262463237744567271133242507268),(1717,55528357437448),(1718,454917444138770437),(1719,68727060930641),(1720,563017031214735445),(1721,62128782958640),(1722,623995533130310267332199809188),(1723,2150098843603384418182525842767876),(1724,68726725271643),(1725,8892235975917911220360),(1726,14610330274165867102252),(1727,508967236401504301),(1728,436895898468458528),(1729,2292174755704676234238832587186220),(1730,262474118076930293647676858374),(1731,52232104517700),(1732,62125964001297),(1733,130303201681506),(1734,46734747705349),(1735,5192886172401683367290121199845428),(1736,5192923331761572848961158962184406),(1737,123154966773793),(1738,9076843046387410321530),(1739,67077793480751),(1740,62129319985199),(1741,1013408883009814544),(1742,34156065568772146061656100),(1743,13503521126143398363175),(1744,70126184003803232857030790),(1745,1044962118283944007),(1746,1062975419631083653),(1747,1112516666678870180),(1748,2292187139941215088357867306467372),(1749,9445818456959310471328),(1750,62129319952475),(1751,62871780364728738858016904),(1752,653656521952603979257793789956),(1753,75264487748623468070289505),(1754,9445854497302812352713),(1755,1153058410315161801),(1756,1085494517682479270),(1757,851279296895164548),(1758,77380144830941916221218992),(1759,8560320698774204096645),(1760,74357793388417197140197542),(1761,981897982156275784),(1762,633901773564567401644704571412),(1763,76473745668184818255823016),(1764,1044962114592628775),(1765,463926292795433001),(1766,8264952049585493540905),(1767,512560070679870683213390626860),(1768,307042076661112990063823175724),(1769,262463237855265749974009298948),(1770,633901773896676373164203933905),(1771,508967237542551593),(1772,153825243944825769812522872142641324171270),(1773,8855473106447699206185),(1774,68010121075103512023670824),(1775,62129319895071),(1776,633901773675297423283908731094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692196,get4 s2692196 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692196 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4261bcc370c31 0xde26f1c42d0842 0x73a6ecc3751bb2 0x16646dc8dbd0466) (w 0x4926dcc00b0022 0x3944034de580f6 0x8d611a89909bcf 0x1b8263fc6e318fd)) (q (w 0x25846e4c96d1b92 0xf0c19b4de989e2 0x141c29b4deb86fe 0x10844d24ded89ae) (w 0x2fbc10e8bd2934b 0xd84183421d8a8a 0x24f456782069bdf 0x6c3d34acf8d1a))) (q (q (w 0x19cc33286d09be3 0x37d607c88c49be7 0x1f6c3af86e311c9 0x166400c800f002a) (w 0x24960c989249bef 0x205a6fccb370e65 0x205e437828b0336 0x20da437c6e511c9)) (q (w 0x10a429a4dfb8d66 0x13642708b8a9bfb 0x380601d84709bff 0x380e286809b02b5) (w 0x381626b84df1425 0x257e2a2859312bd 0x1a2c2fe832f0ad1 0x15140d389ec9c0f)))) (q (q (q (w 0xafc1678732834f 0xc4420683c093db 0x1abc25143c18bb2 0x14a2251c4f9089a) (w 0x38262fb8ae90cea 0x1c2a039c07318a1 0x28c2385c2bb05da 0x36d43f248b5916a)) (q (w 0x8f45af4db58d2a 0xecc48a4e0b97aa 0x13c445c8de89c1b 0xa6c02784869bd3) (w 0x26ac19c4e0f8206 0x38461e183ed0882 0x19ac33986a71b29 0x20c60c988309b2b))) (q (q (w 0xc12709c25303c5 0xcbc1d880170036 0xc2423b4e15866a 0x5c00889770036) (w 0x320c41f49778762 0xaec4da4e178dca 0x1a0463f8e16936b 0xb3c15f8df89c2f)) (q (w 0x115470a4df985e6 0xd6421284009c33 0x13845af4e1b8136 0xcc05b4e1d89b2) (w 0x9246734e1f8072 0xbc44ad810304aa 0x7540e24e21918a 0xb2c0e882851626))))) (q (q (q (q (w 0x9c400186f50e46 0x17846be41d592b6 0x93420686390c6e 0x113c241424d8ea6) (w 0x14945658b2c8907 0x368c4b04b2d99ca 0xa5c45c86e1036a 0x5bc17a4d7d89e2)) (q (w 0x27dc08180c31ba6 0xbd60018255118a 0x2b926bec2711af9 0x132448a4ae584aa) (w 0x22e43578bea9b47 0x2fae385840d0dbe 0x14d2711c6570e4d 0x26ac4bb8a0107fa))) (q (q (w 0x11c41988039066a 0x1e0a500c47308aa 0x2faa712c25504b2 0xbdc17886a70592) (w 0x192164c4ff143a 0x1961b3858d07fe 0x1ca0bfc17f05e1 0xf0c1ba8441067e)) (q (w 0xdc404f85350806 0x25405b43ff861a 0x2762d0809c89ff 0x49464081e9076d) (w 0x231c0c287a702ea 0x19e4337847b0612 0x1ee46c48b3083d3 0x2a9c1dbc17502be)))) (q (q (q (w 0x312a598c07d024a 0x49400b815f079a 0x7a40e5807700ca 0x248c26e868b1662) (w 0x115c33c86750cde 0xa9c63d8c7708aa 0xacc65a846e80cb 0x25466c815b07fe)) (q (w 0x7a427488f683d3 0x1ffc42f8073067e 0xa9c0e5880f013a 0x3b4079877b0242) (w 0x137434589410f46 0x1944a087a302ea 0xcc093877a80e7 0x25043d18175024a))) (q (q (w 0x1cc63b892308ae 0xfc400b406580ca 0x37d403240738786 0xbdc38582f0813b) (w 0x19d43c28259082e 0x343c52e8a010ffe 0x41c085877b01e6 0x1a2c4a087a302ea)) (q (w 0x19404e880f09ba 0x251c0708e2080cb 0x231407e82cb013b 0x231407e809c824f) (w 0xc2b68126813b 0x2b1c0bd41cb90fe 0x40c578417b9206 0x6020bdc27102f6)))))) (q (q (q (q (q (w 0x2b1c0dd847d0ad6 0x32e45ae8b350532 0x240c5c0819102f6 0x72c402417b84e2) (w 0x2a9c3d0406580ca 0x6460af89da8303 0xec4184830511fd 0x10cc00b80110036)) (q (w 0x241c29e8bd50de6 0x6440e5c6e709ba 0x21dc2ea883083d3 0x2aaa159c4b30d9a) (w 0x1a2c49287c701b2 0x217e1f48b6a87ff 0x251c142802703a9 0x2b1c08182cb04e2))) (q (q (w 0x15aa47bc56d118a 0x1e8a555c0db01c2 0x20140e581751282 0x23fa032c06511ee) (w 0x8f433a8af18672 0x47c2c8853d1b22 0x137437289e701e6 0x31fc34a8e1710de)) (q (w 0x5743f54b318d16 0x1a2c63f887f054a 0x11ec0328b31100a 0x2dae0b5878c80cb) (w 0x20020eac9f703a9 0x23de000806511ee 0x28f2555caab1a81 0x1a245f74a3d8baa)))) (q (q (q (w 0x5d455387aa97d7 0x33665028858996b 0x256c24181bb03a9 0x954599800302f6) (w 0x6ee138895c82f7 0x1a2c26c845508dd 0x4d609a815883ab 0x5662f8858f0439)) (q (w 0x121a10ec6590901 0x2ebc2b44d898202 0xec422a867e975f 0x193270bc1870312) (w 0x11ba710c5f9042e 0x1a2c3668c0b1772 0x38a62d786a49c4f 0x9c468d8a5312b9))) (q (q (w 0x19ac3378e2694a7 0xd1c3598e149c4f 0x19d415943478966 0x26ba159c68b07fe) (w 0x19d42ea8477061a 0xaec36886d3135f 0x1a2c49280d90566 0x196c61a85288567)) (q (w 0x1a2c1ff895d0cea 0x1b421ffc19309ba 0xffc15d8bfd135e 0x1374345892501b2) (w 0x249633a846e87ff 0x1a2c23b80d91831 0x111c1fd864c935f 0x28643cd4447884e))))) (q (q (q (q (w 0x30660e5817902be 0x1e4261ac1790395 0x94c3268e2b8856 0xaec60c4e2d8482) (w 0x30663fb80f5151e 0x38be0ca83190aa5 0x38c626c84e119f1 0x68c6a588d1040d)) (q (w 0x169c2f886730d6a 0x11e42fb897691a3 0x137407a86f30d16 0x1c9639287709c67) (w 0x13743458a5d15e1 0xd1e46883468ee3 0x18840e683670b19 0xd9e2108532839b))) (q (q (w 0x24344dd8673194d 0x18862d185f10966 0x23fa4ddc6750ee1 0x231c3d04af18cea) (w 0x372c3ef4ca79a36 0x346c3ff4ca7994e 0x1eca653cca70fca 0x17546538809118e)) (q (w 0x72c0ba811f08f2 0x329e3458c7f09ba 0x1ec271ac0b90f05 0x72c0ba8e37918e) (w 0x26ea71cc2a3100e 0x13743458dd5047a 0x38f6335886e9c77 0x38fe26e85a30966)))) (q (q (q (w 0x13743458a110265 0x1b442ad8af09423 0x156e26e868b17fa 0x38f2578c3b10611) (w 0x137434586d10ab6 0x38f66608ace8ab7 0x15aa720ca050fdd 0x9d40148b710ba6)) (q (w 0x1f1c145865d04e6 0x174e0c98b1912ba 0x1f9458cc9fb1aa1 0x390e63887eb08f6) (w 0x25841f1823110bd 0x256c59a88b90dc2 0x390c45284f11666 0x1d3c5b84e4384e2))) (q (q (w 0x18a47214e45880a 0xb2c2e982f09c87 0x174e72188210fd6 0x14946728acb1c89) (w 0x13c459a816f1056 0x221c41288470fda 0x283a2e9c5d310ee 0x39160fa8e4384c2)) (q (w 0x2cb44578231176d 0x40c45c86e112da 0x1fc44fd88bf02de 0x27b41794b2d88f6) (w 0x391e2648526976f 0x90c17b4e498816 0x20325dbcbb71c97 0x1014406cacb0e9e))))))) (q (q (q (q (q (q (w 0x202c726c52519ca 0x5bc3fd84f1166a 0xdcc1724e4f8fbe 0x2c5c10485550aa2) (w 0x8a448a89ed05f2 0x12dc3a78cc1159e 0x39242928523080a 0x27ec59a816f1596)) (q (w 0x1ae43f087bf0fe2 0x3932172c62908f6 0x2cd40b784f10006 0x393c17284f11666) (w 0x2cfc40642e58ba6 0x5bc67283738a4a 0x1f94660c4f1166a 0xb9617288151096))) (q (q (w 0x1bd437e806b1ad5 0x340411886190ede 0x40c45c86e112da 0x2cd46e588bf0906) (w 0x384e0368e129ad7 0x1fac43d88211ad5 0xa5c4ef81dc9ad7 0xbc415d89ed036e)) (q (w 0x18c40f149df96e2 0x654035855506fa 0x1d3c1888a270ad6 0x277c0f78b1a8623) (w 0x2b1c07a83110eea 0x13f443d88211b96 0x20140f7cd6b09f2 0x1ae417287eb108a)))) (q (q (q (w 0xb962e986290d16 0x2dc411489ed05f1 0x101425b874f1c7a 0x339429285231596) (w 0x201c278816f166a 0x1f4441288470fda 0x174c1728877110e 0x49422b8be685cb)) (q (w 0x283a188cd0f08e6 0x41c18245558136 0x343c18884710216 0xd4a318c0f50ba7) (w 0x15cc11883e3186e 0x1b84497829712c2 0x13c461881031172 0xb94314837106a7))) (q (q (w 0x28a43598cf88eeb 0x166430e86d11b7a 0xbdc43c82bb0482 0x201471e864305e6) (w 0x1f3c172868b0566 0x277e3ba88770fd6 0x904514c5991b79 0x38c432182f710f2)) (q (w 0x1dd43f582e513be 0x58431887ae93bf 0x1f3c34582b3100a 0x190c43c42b382be) (w 0x99c0488db90c63 0x26c04180b7017a 0x5ac0b087910f5e 0x13642708e310846))))) (q (q (q (q (w 0x21dc4ef815f0566 0xace17287750fd6 0x1a2c54c829308ed 0x904645864c8527) (w 0x1b6c303816f05f2 0xaec25986a70be2 0xacc4cf84f1121a 0x986130820685cb)) (q (w 0x26c0b980bd042e 0x100c033806d0f22 0x21141a2837506f2 0xc341948e150f5e) (w 0x56443c89af143a 0x1fac3e7868b0502 0x1ad4353867505ca 0x85e15984b30d66))) (q (q (w 0x385430f8e2d05e1 0x85c402893d0526 0x17c425986750d66 0xb943f587cf0566) (w 0x56431842178576 0x10ac72242938fd6 0xbe40af816b0f22 0x38b45c287af0142)) (q (w 0x38c4149893d0c3e 0x1a2c15d821709c2 0x1fac3e782b30be2 0x196c68e421785ca) (w 0x21141a28cbd0af6 0xfc443c86510b4a 0x90471686070c36 0x2abc326429385f2)))) (q (q (q (w 0x3914103826708ef 0x1e443d7842b0136 0xa4c0af816b02c2 0xa4e3e785f10596) (w 0x5ac3c8842b1c85 0x1ebc05082f702be 0x81c30f8e2d143a 0xa4c4028baf0352)) (q (w 0x19dc35384e11c62 0x1174384890d0ce6 0xb943e787eb042e 0x85e34582b30be2) (w 0x33946fc8acb0e9d 0xace041838a8527 0x22ba172c4451855 0x1b42318ca2d0caa))) (q (q (w 0x5a3bac68b124a 0x20d44064925839a 0x2cfc6728b351136 0x85c3fa84f10a4a) (w 0x1a2c5c1480d82de 0x14942048292906b 0x5bc2788b331882 0x6fc37f4293901a)) (q (w 0x2a7c0ee80db01c2 0xee41ce8ac5031a 0x18245268cd70c6e 0x6fe6b187ea831b) (w 0xa4c10b887f0576 0x267e0328878901b 0x5843c88ad10f5d 0x267a4efc15f02d6)))))) (q (q (q (q (q (w 0x9cc13a802912ea 0x25743e3828b0bb6 0xa0443d88211062 0x1702139c1931346) (w 0x19ac2c6858506b2 0xa4c03248318ce6 0x734526887892eb 0x3dc5678cf90ef2)) (q (w 0x17f433586b301de 0x37cc41a85d50bfe 0x1f3c34586d30da2 0x954165827281df) (w 0x85c14987eb10fe 0x3d41da890081ef 0x1b4435386df19be 0xafc3948b630d16))) (q (q (w 0x1b4c0df85d5059e 0x21fc406887b1042 0x3dc40282170fd6 0x277a0dfc29310ee) (w 0x2d8c10d82270806 0x86e43f85d50c02 0x181c0ee81b51061 0x1a9c14a86dd0316)) (q (w 0x3d410d86cf0cee 0x1a2c55b82f710f2 0x21dc3f5887f04aa 0x20140df84e11c62) (w 0x203434d887701ee 0x267a07bc293042e 0x21fc12a85d5149a 0x85c14982810fd6)))) (q (q (q (w 0x25d40c68878837f 0x6fc3698e3107b2 0x21ec41086b90502 0x85c43f8255101a) (w 0x3dc2a482930fd6 0xca41ac82b2831b 0x128c48a840d108a 0xafc0b581370f22)) (q (w 0x208417882f7059e 0x21e420183d910f6 0x9543948b63149a 0x41c0ad41bf8baa) (w 0xe9c3c88ab10142 0x5ac03387af09d2 0x287436f81cd02be 0x190c43c82f703c6))) (q (q (w 0x6b410380910f9e 0x1ad45d7818b0352 0x19ac33986770d4e 0x138471881bf0d9e) (w 0x63440280ef096e 0x95440687cf0d16 0xa4c3f5821710fe 0x2cb41a940a181ee)) (q (w 0x1a6c37786290fc2 0x391a077c5190142 0x19d446f40f7881e 0xb94188415b8daa) (w 0x120c100418d88e6 0x230c70741bf976a 0x120c5da86ff037e 0x2ccc59a8372837f))))) (q (q (q (q (w 0x226a100c16f19ca 0x2ed4100421791d6 0x86e04c8e448403 0x3be07784f10401) (w 0x806167824b05f1 0xca46168d0f0fe5 0x15942a285be84e7 0xc342ea818b0ad2)) (q (w 0x1b453e863903c6 0x2e2a149c37104ae 0x148a172c431084a 0x20aa188c4eb0976) (w 0x1cec0f681f104b6 0x120c0df86f7073a 0x149420a840519ca 0x148c25d82711c1e))) (q (q (w 0x6fc0708c5a837f 0x7b614f87a2837f 0x34040e287250c31 0x22e40818231115e) (w 0x74c45f896d0dc2 0x18a41a9862901de 0xbdc58489ec86a7 0x20221b9cb3305e6)) (q (w 0xa7c4074431853e 0x74c5f281bf0907 0x6fe1a9800301de 0x1f6442789130ba5) (w 0x17fe14f87fe89d7 0x17fc0c6829f0f81 0x34bc4f6418d8d16 0x202c30cc74f05e6)))) (q (q (q (w 0x13ac204818d01ea 0x636001868b0002 0x120c20c829f0f09 0xc440f6818d02e6) (w 0x12dc672852501de 0x6fc0cb89db0a46 0xe42077c16f06a6 0x63619480870b5a)) (q (w 0x2cba0dfc0fd03cd 0x1bc38186f5089e 0x9b41ba837b004a 0x26120f3c003068a) (w 0x104439c43118cf2 0x18621a9c24f0dfa 0x13c407740f781ee 0x10262088e4681df))) (q (q (w 0xe32275c4251b5d 0x21c1ca83291bde 0x19de4af8183034e 0xdbc00b831115d1) (w 0x6340ea838d07da 0xc46194868b010e 0x2012392c0110611 0x1ce643c87eb18e2)) (q (w 0x20244038dcb0ffd 0x3bc39c81e90fbe 0x1fac6ac884483d3 0x26d2406c0ef10f2) (w 0x109c30f8a8f02be 0x1b9c71980f50396 0x1b9c71e81e9101a 0x7a60f4880d09ba)))))))) (q (q (q (q (q (q (q (w 0x38da0c0c1810fbd 0x1e8a406c6e707fe 0x60440688090f6e 0x1374373890702ea) (w 0x1faa0c0c0ef0e72 0x1ce607788790c86 0x1154476835b0a2d 0x3d446f81750ffa)) (q (w 0x137461e8907086e 0x7a40c087390dce 0x48c1c741e988f6 0xcfc3e48437120e) (w 0x15040de85791b96 0x1f443e984dd0dce 0x3bc0f487cf0f7e 0x3d46248a8e83d3))) (q (q (w 0x241c3dbc6e702be 0x7a42de818109ba 0x60639c86e70d36 0x385421989af16bd) (w 0x90427484470a72 0xbcc0af82f10dbe 0x1a9c3738bfd0576 0x17c429486750d66)) (q (w 0x1ce40c084dd0d16 0x1374294867511be 0x1a2c0c085f10e72 0x7a62b589ec8303) (w 0x203626e868b1c11 0x1fb2418c0f5107d 0x2d7241ac7f515da 0x190c41a48af8c12)))) (q (q (q (w 0xbfa461c181068a 0x2bb42bb8cd716ba 0x18245d585db0bb2 0x213c42588470a82) (w 0xbfe0c088c30fca 0x182465e86530de1 0x23fa480c7f51187 0x175418685610cf2)) (q (w 0x244e3458b6306ea 0x3a24bac1790a69 0x190c480499f81e6 0xbe405681e29203) (w 0x1d7410982110836 0xee41a5872d158a 0x95466b8a4d16fa 0x2054427884b0c12))) (q (q (w 0xbfc2a489010fca 0x2b60c080ef0d72 0xbfe44282cb0f8d 0xc3449180d91701) (w 0x1b5217fc88505fe 0x19f417882bb15aa 0x3d446f89230cea 0x137434582ff1012)) (q (w 0x2b43f7889504aa 0x5ea17fc1810e72 0x244c462809d08fe 0x6ba04ec8291092) (w 0xf5c0468565006e 0x141c6938e150bfa 0x105c29a87950a1a 0xedc3d9809d0806))))) (q (q (q (q (w 0x16fc34588090592 0x224441484dd0d36 0x225442482ff04aa 0x1ce405681810fde) (w 0x5e42148d36811b 0x2a8c3ca809700e2 0xcd46298e1514c2 0x19e422a830d065e)) (q (w 0x23407a88df1246 0x1fbc26e869b0b7e 0x2b442488950fa6 0x23617f81810e72) (w 0xb2c40b8e23050d 0x5d42e980d91212 0x20d46ef834f0f42 0x1f8434580010fda))) (q (q (w 0x13743fa87f10f7e 0x60404680ef0fd6 0x1c3463d87de812f 0x1fac26e8097185a) (w 0x23b204bc08d01de 0x190c04b409d92fa 0x381c6dd86d4812f 0xe2c1ad80170bfa)) (q (w 0x30b43bd807912fa 0xca40ea868b1a1e 0x2ca422b86790cea 0xd6c69340ad89ba) (w 0x1154192897d11da 0x1f4c63b89230ffa 0x2e0407a880882f7 0x16e4442817b01b2)))) (q (q (q (w 0x6043f7808d0d36 0x5ee077809710f2 0x1c3406c8c5b0159 0x25c43c817b09ba) (w 0x197a046c0ef011a 0x32fc6a886d908fa 0x64409240978a82 0x3e404b8845010e)) (q (w 0x3bc4628c7b04e2 0x6065668a6882f7 0x5ec0eac29f1009 0x5ee077887701de) (w 0x232164c47f19b5 0x3cc5dc417b82f6 0xaec5fe8a8f0eea 0x57c37384dd05e6))) (q (q (w 0x13a46c442ff8396 0x245c61e81ed067e 0x72c0ba819105fe 0x246a0c8c4dd0dce) (w 0x25c4278aed08fe 0x320204bc2710532 0x25c46280f918f6 0x6441388833076e)) (q (w 0x2bb4164891a812f 0x25c14f880f1446 0x25e0bd808d0322 0x72c0ba89410f61) (w 0x194c23f85748323 0x336c36e86e103db 0x25c0c8888b0c12 0x944526409782f6)))))) (q (q (q (q (q (w 0x108c217801082f7 0x13741a38cb08323 0xc42164c62917ea 0xb2c69a42ff8b5a) (w 0x9c41368347958e 0x25c046854903a6 0x1b9c164434b8006 0x1bc40f6891a8593)) (q (w 0xd2c0ea41ed8c12 0x120a0eac0ef011a 0xd2c17f85ff1186 0x25c0ea82c908f6) (w 0x2a9c2184097811a 0x2340e581750f66 0x75604b80ef10f2 0x75444a8829024d))) (q (q (w 0x25c0468431012e 0x25e07788f7011b 0x49e3f581ef10ed 0x38c4041843b0009) (w 0x57c0b585d30f22 0x162cc87cf0d16 0x2f42e9809b1c61 0x1e4404181730876)) (q (w 0x1417b824104a6 0x1a2c35c8127108a 0x1bbc31487cf011a 0x25c07a869b0142) (w 0x3bc3f589410f5e 0x49e15f82f2800b 0x75636488f51279 0x1604b829f0009)))) (q (q (q (w 0x72a0f7ca6b0249 0xbfe00280970f6e 0xfd415d8a0b0a69 0x2e7c4bb82951c22) (w 0x3d40058331007e 0x115433c867d0cde 0xd2e34d85c111be 0x14d42748dc90901)) (q (w 0xf0c15d82f302be 0xd2c5dc83390daa 0x3d4491808d0d16 0x137446f84450cea) (w 0xbfc2e08005012e 0x30ec47d42ff8d36 0x137437381cb187a 0x2761b0809c8697))) (q (q (w 0x2a8c5cf83591c2d 0x19e433a866f013a 0x27668788df08aa 0xd3e36a8ab50529) (w 0xede3fe89251279 0xbe420dc15f0a69 0x385c2c6825507f6 0xedc0c287d90f7e)) (q (w 0xe041c3834f0576 0xbfc192834b013a 0x19d433e867908aa 0x3d446f89230cde) (w 0x1374046868b08f6 0x25a002c005012e 0x16002809d853e 0x245217fc2bb1415))))) (q (q (q (q (w 0x157c14a434b8946 0x32bc05a434f8daa 0x24f40ea80990806 0x94c3c8817302b6) (w 0x1fac3e7868b0482 0x6dc03581e88133 0x56e0ee81e305e2 0xc345698a270132)) (q (w 0x15843d78ac70316 0x17c44a08c530ac6 0x142a2868b0b1e 0x28443d8821011a) (w 0x1bbc07787eb012e 0x3bc42280a10d36 0x94c715864a8133 0xc34513815b0482))) (q (q (w 0x2fbc2b0818b158e 0x20842a2858f0c36 0x38c436386ef10f6 0x1434d868b0132) (w 0x21143f580a1011a 0x15a204cc09d01de 0x73449e40ef866a 0x358c3ec415b860a)) (q (w 0xd3c15d815b0f7e 0x115419a8e151962 0x19bc33a867d08ae 0x1a2c07a88df1246) (w 0x3ba0adc4dd0a8a 0x56c04b40ef835a 0x27404c8005011a 0x9cc36380a08133)))) (q (q (q (w 0x1a2c1948561015a 0x2342c986770a8a 0x25c1408099000a 0x225c68d8810800b) (w 0x2672046c7f7111a 0x34b204bc7eb13f6 0x281444240999a36 0x11ec13880970132)) (q (w 0x20142be87de8133 0x12dc04c809d9012 0x1404688e51c4e 0x1fdc2be8896811b) (w 0x28600280999102 0x2212056cdcb1a59 0x9c404b80ad12ba 0x1ffa04bc09d08f6))) (q (q (w 0x212442387e514a6 0x12dc15d8097015b 0x23943358e270d9e 0x1a2c04685d50142) (w 0x27ec31887f4811b 0x25e23d87eb0fde 0x15f46ed89d710ed 0x1ac6e940a1837a)) (q (w 0x40c07e894703c6 0x64c46282f504aa 0x21e44488885112a 0x2022050c0030142) (w 0x25e04b80a11b9a 0x21243f28c710ffd 0x23404c86e3012e 0x2c643f7408d800a))))))) (q (q (q (q (q (q (w 0x390204bc47b0fd6 0x2662be888504e2 0x26443c8dcb10ed 0x268204bc09d012e) (w 0x25c42280ad09e2 0x16f42dd86e30d16 0x13c4318408d811a 0x1fdc65387ec812f)) (q (w 0x223204cc6e7000a 0x38e204ec6e707fe 0x1404c809d194e 0xe7c28b40998dce) (w 0x14f433a81750ee2 0x38ec6f08d910a66 0x229a050c4dd0d16 0x1b9444680ad9a46))) (q (q (w 0x264002847b0142 0x329c2dd4099811a 0x56e3728e2710de 0x1404c8897110a) (w 0x211a04cc08d09ba 0x1404c885102b6 0x201a04cc08d09ba 0x137404c881102b6)) (q (w 0x220204cc005011a 0x1404c88e70afa 0x2620adc0990546 0x56c00288970546) (w 0x56c60c809882b7 0x2640ad8831000a 0x225a04cc0990546 0x1b9c428888d015a)))) (q (q (q (w 0x140ad80990dca 0x2b620987d68133 0x13c4292415b89e2 0x7563a78bb6839b) (w 0x734202840b1596 0x1fdc44f883902de 0x14440800510a2 0x165c34a88e4839b)) (q (w 0x7a60e686e30132 0x9ce503815b0ffd 0x9ce1398ae5100d 0x9cc4458a07101d) (w 0x36d405687f484e7 0x7340f4868b04e6 0x73415184f10132 0xa8c5038804815b))) (q (q (w 0x2b4139c7eb10ee 0x24ac6ce40ad839a 0x9ce13981cc85eb 0x203a1a7c6a31af9) (w 0xa8c04c834f02b6 0x73405681e904e6 0x1f9450387fe815b 0x73415180ad108e)) (q (w 0x26423d8b30815b 0x11ec050415b815a 0x27440840a1815a 0x56c00287f71832) (w 0x7ba04ec0a1015a 0x1e6c5008aa31192 0x57c0b0816b0f76 0x19bc07a87db0d16))))) (q (q (q (q (w 0x28626e88df0cf2 0x19bc0198a6b1545 0xbda0e6c8df0cf2 0x9542e080990142) (w 0x1fdc04e86e7114e 0x194056800502b6 0x19604c80ad0a32 0x66c37e82bd0509)) (q (w 0x22940e28ce70e46 0x256c56382990206 0x114c246409984e2 0x28616b8a5a813b) (w 0x2b62e485c70aed 0x12320f4c61b1525 0x258c23241ef8cce 0xaf61658ce884e7))) (q (q (w 0x203a1a7c02303b9 0x307c40286e91ac6 0xa9440987df05a6 0x6dc6bb43818546) (w 0x5760ae8380870f 0xede44186e91151 0xedc1438c591195 0xe0413882cb02ba)) (q (w 0xa142a28d3a82bb 0x2f2452d85d50fda 0x1fd465087ef0d52 0x5743fc87eb0dd2) (w 0xb2c351869f054a 0x14d20aec38104e2 0x11ba1dbc50709aa 0x37f21ffc471133e)))) (q (q (q (w 0x311c1c044318a1a 0x207c429448382ba 0x17264418865111e 0x8765e083dd0439) (w 0x73a0e0c1c114fd 0x17fe2c2858300c6 0x18c6330866d0b85 0x54406782b1025d)) (q (w 0x88445d80408d3f 0xe1418381f9044e 0x1234643860106fe 0x1b4436986610d12) (w 0x54606781510d3e 0xe8c1d486f30881 0x10dc5948dd483f3 0x115426b86b303f2))) (q (q (w 0xe164c386d083f3 0x30920fcc68b03f1 0x80c097460189ae 0xb7a0a8c0cf02a2) (w 0x338c1588567051a 0xdfc1c186d11baa 0x124424786610cda 0xe8c22c8a6f02a2)) (q (w 0x14cc21b86010d66 0xe120a8c4d70a6e 0x48c1c6437f8cc2 0x15142ab855906de) (w 0xea43668dd50cfe 0x20ac40145578d66 0x155a2acc0010d1a 0xb7c097827d0026)))))) (q (q (q (q (q (w 0xe8c3688ce30562 0xdfc2ac84b10d66 0x10dc0af84d70d66 0x12d4333838485bf) (w 0x544438825905be 0x180429b815f0d66 0x135c29984370002 0xb7c0a8878e85bf)) (q (w 0x426b85330872 0x123c009836c82a3 0xac6158869f025e 0xac436886610111) (w 0x31ac0da829c8113 0x37cc369863f0c7a 0x1c64380f90d3e 0x116453780890d32))) (q (q (w 0x14dc0bc84410c02 0x135c35983a90a66 0x313a044c1510746 0x1eb455388030d1a) (w 0x14dc0af86b30112 0x226000860109ae 0x22b20a8caa71221 0x54436882b18576)) (q (w 0x1acc0bc81f90f56 0x180426b85330a6e 0x62433f40898112 0x14140444151830e) (w 0x2004000880283f3 0xdfe000875e85bf 0xd5c2464385800a 0xd9e28483668963)))) (q (q (q (w 0x12c22abc3151655 0x51405744b18a12 0x5162848bce815f 0x349c182897910f9) (w 0x5c00d8011172a 0x2dcc0008a128ab3 0x18f633c858c8c03 0x123231fc699091a)) (q (w 0x5c1b6469f8cf2 0x95c31b46a387da 0x142415a42578c12 0x1b1e33088da856b) (w 0x2af20f7c66103dd 0x12ac28a46c98cd6 0x1b82255c48f0926 0x2b6239cc4f50c1e))) (q (q (w 0xf23aec66b0cea 0x92420e403d8b36 0xc242464247848e 0x32dc29a441d860e) (w 0x1b0417884b703b2 0x337c09c82ae83b3 0x6ec2a141399166 0x1dc645687a6855f)) (q (w 0x222149c4170525 0x1db42f747b78a0e 0x103c55d45ef87d2 0x1f5e16682f0881f) (w 0x2056000800510ad 0x36433c8d490515 0x12dc2ea870d17f6 0xca434786c10d7e))))) (q (q (q (q (w 0x6140c48588903f 0x20a63e6869906ba 0x20c6401800505bd 0x20ce0c4818514e1) (w 0x35d241acc710ee5 0x2ab43e886830b22 0x6240c181f70d72 0x31c42a148398fb2)) (q (w 0x21be3548aae9097 0x6143e988bb8b0a 0x1efa464c6970312 0x236e4ad81bd054a) (w 0x64151877b1192 0x1d5a464c015001e 0x1d942d185b1055e 0x5400780191942))) (q (q (w 0x20e42a142af859a 0xabc3e985970b3e 0xabe00a800f0032 0x232415782a30f81) (w 0xa8c503877a855f 0x5400782a50a86 0x36cc518459f8032 0x6441a81fd030a)) (q (w 0x20d22d8c015001e 0x16c43e786e51906 0xa8c3bd859f0fa2 0x5400782a50a86) (w 0x31fc41a459f8032 0x1dec15285430b3e 0xabc3ee86810546 0xabe00a800f0032)))) (q (q (q (w 0x5415188db0ef5 0x1f722cfc019001e 0x165c2c28df710de 0x6140c487db0d2a) (w 0x186c1b580010fa6 0x1a542cb85890b0a 0x6240c2859f0fa6 0x543ed82af0f9a)) (q (w 0x212c15287da86d7 0x3c00a82a30ef6 0x37022cfc7db0032 0x7f40c481850b3a) (w 0x164445a459d8d2a 0x43af859d02b6 0xa942a188390fba 0xdac2cf87d30d2a))) (q (q (w 0xabc3e682a30ef6 0x7f40c481850fb6 0x56e00a800f0032 0x38ba157c5f117d5) (w 0x2d7406183870ca6 0x231448188a5155e 0x1f140c9827112b6 0x1a642c286070faa)) (q (w 0x26f21b5c1850312 0xa5c3e58bf903ae 0x54432b865308a6 0xcfc2c28d95155e) (w 0x6240c286990b12 0x150c1b587c10d1a 0x7f451f82af0eae 0x1d9c34c85850b12))))))))) (q (q (q (q (q (q (q (q (w 0x60c0c28189070a 0x75e00a800f0032 0x546229868b02a1 0x1dec0a889d90f95) (w 0x36545578657053e 0x1a642c2875903ae 0x3c3ee83850ece 0x6140c480150032)) (q (w 0x62434c88ba82a3 0x75e3e98151030a 0x161c1d483f90269 0x13a43e78175175a) (w 0x23f44598de90c0e 0x541018189030a 0xb9c4a087a70032 0x7f40a881d70f9a))) (q (q (w 0x5400787d30406 0x126c24041358032 0xeec0e34151889a 0x1f645878d82838f) (w 0x1efc2ca859b0eae 0x54007801916e2 0x75e3ea87c50e9e 0xefc0eb82770271)) (q (w 0x13e41798b13041a 0x1b7c17886bf09fa 0x1f7416986a91196 0x1f543e287cd070a) (w 0x6400a800f0fa6 0x22b44a14139826a 0xb4c45984e90922 0x3c3af845308f6)))) (q (q (q (w 0x1dea0ebc0150032 0x4b41cb80d918b6 0x1f743458b9d09c2 0x3c3af845303ae) (w 0x1f420ebc0150032 0x100c6f589d30ad2 0x18e451e837486d7 0x150c3ec82550826)) (q (w 0x642ca858f0d12 0x6240c18015001e 0x392c1058b7487f3 0x147c28d82f305ee) (w 0x1dac2a18cc91372 0x2d643b2874f0b36 0xc541ba8413080a 0x6455c83f90eae))) (q (q (w 0x1f543e28015001e 0xdac29a43f98fba 0x199c1d884df1a16 0x142c5ee8175000e) (w 0x3c3ee83f90f9e 0xcfc34c81890306 0x127a1b5c45f06c6 0x163c2b486eb1bd6)) (q (w 0x127e0c48183001e 0x359c28fc8e10a05 0x3314685849f0eae 0x1c33384450762) (w 0x643e78bdd02ea 0x1a643ea87c5002a 0x250c3cf845f06c6 0x13a435c847b001e))))) (q (q (q (q (w 0x23f445983e7132e 0x1e7c4a1836b0d52 0xd8c0eb847b0d36 0x4e43e986991066) (w 0x540078759026a 0x38341d8436b8032 0x29bc0938b130416 0x4bc0b08b85115a)) (q (w 0x80c00c850109f6 0x5241b187d50f8a 0xdcc6c6856a825f 0x22fc02580fb02c2) (w 0x1f3c09788b912da 0x1f1455287dd07f2 0x20cc1b181d7067e 0x4d409c87d30d32))) (q (q (w 0x6400a800f0eb2 0x13a4370412f86d6 0x75e07c8cda8273 0x15fc09c836b891e) (w 0x540978607026a 0xe1447e87dc826b 0x4bc30381350f9a 0x4be00a800f0032)) (q (w 0x166431283fb06d5 0xe143b3882906ba 0x7f430388fd0fba 0x1f4c00a800f0032) (w 0xd744194135825e 0x34242f189648273 0x1d5c17886bf14b6 0xb4c27e84f912be)))) (q (q (q (w 0x60c00088b30ebe 0x1f4c47e87d50f8a 0x541c287dd0d52 0x4e43e6800f0032) (w 0x12dc36141398fa6 0x4d409c41fd88e2 0x16cc3b2412f825e 0x1d5c0c98a5b0f7e)) (q (w 0xa1c1458657103e 0x6406c80f50ef6 0x150a09ac015001e 0x1d942d981398c86) (w 0x4d4636875714b6 0x60c000875f05a6 0x541c287dd0d52 0x4e209ac00f0032))) (q (q (w 0x4e60078019002a 0x4e4043896f03d5 0x1f740c2818305a6 0x3c00c8015070a) (w 0x355a09ac12f026a 0x96a09cc1890306 0xbc40af816b03b2 0x13c45b7873d0f9e)) (q (w 0x2dd4520874f09d2 0x2a242f286150c26 0x4e43ab8cbf1a46 0x1afc0a883bf0baa) (w 0x1f543e286a91196 0x43af82d3068a 0x6400a83850fba 0x25543ee4139801e)))))) (q (q (q (q (q (w 0x3c00c8015070a 0x169c0de8542830b 0xdd409c862b0eca 0x6142ea8569061a) (w 0x1a3c0c4818305a6 0xd14000875f0fa2 0x1d641c287dd025e 0x54007815b026a)) (q (w 0x29429a41d98032 0x12dc28d84e90f9e 0x194c32c86c10902 0xc341ba84030aea) (w 0xb4c0c285d50ad2 0x1f4434781890306 0xe143ee80010ebe 0xd140078019002a))) (q (q (w 0x54428d875a86e7 0x150c360848100da 0x15e42d386530cb2 0xdcc31581d90eca) (w 0xdd41bc83b9043a 0x6142ea8569061a 0x6240c187d10d1e 0xb4c1a287d50f8a)) (q (w 0xe143ee80010ebe 0x4bc09a87590272 0x54007801902b6 0x290420d8b6e830b) (w 0x54428d85e50f9e 0x1f1436086bf096e 0x15045d98cbf05a6 0x541c287dd0806)))) (q (q (q (w 0x13a41a2800f0032 0x5442f28b748313 0x1aa436086bf0312 0xd143ea87c5043a) (w 0x8c42a08bb305a6 0xe143ee8cbf1512 0x5460078019002a 0x6642b586a10e65)) (q (w 0x944bd80db0a9a 0xa7c3bd881706ea 0x5441bd80470b7a 0x4e42b6869b0a92) (w 0x1f1416987d5068a 0x61465f8a890462 0x1f7409781350eb2 0x540078019070a))) (q (q (w 0x15340fe402582b6 0xd343984135861a 0x127406284510012 0x15043ea87c50a96) (w 0x2f041a183748013 0x1b043558915018b 0x66c595800915fe 0x251c0cc80d9026a)) (q (w 0x1f141698bb312f6 0x9c45de85410faa 0x6400a800f0ebe 0x316c06c8b7e8273) (w 0x114c09c87dd0d16 0x1d9c3af83710a92 0x4e600a8019001e 0x4ba004c0091195))))) (q (q (q (q (w 0x178c00441398272 0x25ec0cd81350d76 0x3c169875f04e2 0x251c06c80150032) (w 0x250c57e400985a6 0xec41ab82bd0f3e 0xaa463b84d90f9e 0x543b38c8d08a6)) (q (w 0xb2c69f800f0032 0x4e43e480090fba 0x64007875f025e 0x30cc2394009802a) (w 0x114c169894701b2 0x5400c800f0ebe 0x54662287ce8273 0x316c16580d918ee))) (q (q (w 0x1d7c22981390fba 0x1a3c00a8019001e 0x1d9c3af80090fa2 0x2600a800f0032) (w 0x138c3e784dd05c5 0x2b9c3498397052a 0x7dc3af80090f82 0x1d9c1018183030e)) (q (w 0x2600a800f0032 0x142c09ccd5d091d 0x540978771021a 0xaec0a8800f0032) (w 0x61c14a829f0a86 0x56c01287670306 0x6400a800f0f82 0x4bc08c864482a3)))) (q (q (q (w 0x6400a800f0ece 0x60c14f87be8307 0x26fc24941838f82 0x150c0de8a87067e) (w 0x199c3488757053e 0x1d9c0c181510cc2 0x9400a800f0032 0x5460ad812f0f82)) (q (w 0x147a0c1c5fd0ad1 0x39449b41858c26 0x212c09741878596 0x3e00c8015001e) (w 0x9c406f80e70e29 0x15ac0e1895a802b 0x663ea87c51a82 0x67c0e18b3d0535))) (q (q (w 0x1f14397871d0dee 0x1ac40a541898faa 0x70c10480150312 0x23144ad82f105e6) (w 0x25ec00781d30f8a 0x316c06f80e70032 0x240978271177a 0x260ad802502a2)) (q (w 0x1bda007cc81054d 0x112c23240198692 0x39e1f6836c804b 0x149a097c4db14a1) (w 0x177445b414b82c6 0x2eec2ba4151861e 0xf1429b415b8aee 0x67e26a85368313))))))) (q (q (q (q (q (q (w 0x26dc17841d98a0a 0x13541d841f78d52 0x2843ab41fd89b6 0x80e21c8a028143) (w 0x336a10ec10d1251 0xb8e304891b16a6 0x124a0a8c4cd02a1 0x24184830715c6)) (q (w 0x246c3b9434389d2 0xd0e27483430d32 0x1bc432b8b4f0531 0x1dcc1a18009060e) (w 0x241a1841d0d32 0xd363a4815a8687 0x10721b9c9210ead 0x1a4c23743f989d2))) (q (q (w 0xb5c4e4881e8837 0x11463af8c7301b2 0x1df451c80d914bd 0x11443ab85d70326) (w 0xc2418280010ebe 0xe841d3834316e6 0x170a228c009075a 0x180224ec5a90d06)) (q (w 0xe841d3849f8686 0xa22266c009075a 0x12743ab85d7198e 0xe8418586290d72) (w 0x11bc25b82eb01b2 0x2418283090d0a 0x16a43f94289899a 0x1d841388a051692)))) (q (q (q (w 0xa04182830b0512 0xeb41d083a703a6 0x11443b042898012 0x2dcc144883b070a) (w 0xeb41d083a70686 0xe9c1d68dc30012 0x182a144c0090742 0x18cc0cc86ab09a6)) (q (w 0x2c941628a5b0d86 0x16843b982d70bae 0x21c1c5838d0806 0x1d5c237868b0ec2) (w 0xc1c18282fb01a6 0xe9c1d68dc30612 0xa242a180090742 0xe34042844281a7))) (q (q (w 0xe1427241998712 0x18a40cc85b51076 0xd0c5b98307060a 0xe841d383ad1b86) (w 0x34c14485430012 0x100c2d6837281a7 0x1d84043838b071a 0xc1c18280d311fe)) (q (w 0xa242a18dc30612 0x241d683a1074e 0x1684043838c81a7 0xc1c18280d30ee6) (w 0xe841d383ad1b86 0x34e14485430012 0xeb41a1800116e5 0x66600483a1074e))))) (q (q (q (q (w 0x29b2069c0d30999 0x43af8309060a 0xd0c5b980d30ef6 0x241d683a1074e) (w 0xc14536860081a7 0xe9c1d683430612 0x1d82144c0090742 0x11bc47f84b71292)) (q (w 0x1dec0048309060a 0x6643af86850512 0x13c44b585208513 0x1d7c3428309060a) (w 0x104c1a18b730332 0xe841d3828919f2 0x34e0698009075a 0xb1c16c8d971229))) (q (q (w 0x66652d84d30982 0x1d84237868f0141 0xc24536877b070a 0x34c41d80010ebe) (w 0xe841d3834316e6 0x2860048305075a 0x1dec05084b70df1 0x1d7c184830514da)) (q (w 0x2dcc1c287610002 0xeb41d083a70686 0x1aa4069883b0012 0x34c41d83850ec2) (w 0xe9c1d0834316e6 0x27a050c009075a 0x321a04fc50d02ea 0x141464340d38a12)))) (q (q (q (w 0x35cc30788f28513 0x177c16c86be858b 0x3cc23a42c787d2 0x4241b2830a85b3) (w 0x19943368491190e 0x33fc0cc43438cf2 0x6662eb86a9134e 0xdce07580f10ecd)) (q (w 0xe1603b807d0ecd 0x20fa228c1711431 0x1744231449d9422 0x7a61b181e8899b) (w 0x38022a5c55d08e9 0xca4074455d807e 0x143c003457f98e6 0x167612a87d68b23))) (q (q (w 0x124c25283f51c29 0xfd634c8453160e 0x167e1fb83fb091d 0x28ca02fc05f173d) (w 0x2e922d8c69906c6 0x136c6d545b58d26 0x84c10682f88ba3 0x16d622b85b48bcb)) (q (w 0x3712305c2d319b9 0x1a862338465061a 0x14ca358c505000d 0x385237cc4270dd2) (w 0xd7443e471d8a1e 0xb6619582d88e63 0x303239ec5af11c5 0x2d94293475b82ca)))))) (q (q (q (q (q (w 0x2e34399476b898a 0x42424947719c96 0x1e7e2748cfc8efb 0x1f164bc83570021) (w 0x12941f783c516bd 0x1f3e1978c848f93 0x13743bb8ded1c15 0x23023e8c1750dca)) (q (w 0x1f5629b853d0866 0x204c3ebc16b13f9 0x109c21e89e10f0a 0x1f560a481750faa) (w 0x1ddc29d8c791025 0x2be23bbc1750faa 0x10a45af47d585a6 0x292440147d9886a))) (q (q (w 0x1ddc2d187a31946 0x328440447db8d06 0x205e2d1880f1906 0x204c16f8d470ab5) (w 0xa943ef881704aa 0x123a2adc5a3101e 0x14241bb853b01ce 0x1b3435386f0903f)) (q (w 0x204c4f08b5f0bfa 0x46c1f6848e8de3 0x20ce2848bd50a66 0x95440f815f05ed) (w 0x7e437889bf101e 0x203c40b88130ab6 0x1f7c0de85a30b52 0x320c4048683054a)))) (q (q (q (w 0x1f6c650880e8ab7 0x1e8a378cc831012 0xb7c40787d11bbe 0x200c37888131b8e) (w 0x20242ad86a50d2e 0x156e3418c83054a 0xe02378c69b11d1 0x156e2ad83818dca)) (q (w 0x1a1a1c0c3811359 0x201c2eb86bf05a6 0xe0434386a90ab6 0x1f6e3ad87848fa3) (w 0x4542458817994a 0x1ddc3ef87a3173e 0x1f4440782a50dd2 0x199434a800b001a))) (q (q (w 0x27cc40141158702 0x1ddc3d189411166 0x1a1c33386950dd2 0x203a08ac1150702) (w 0x29a08ac1150fa2 0x30fc32783fd047e 0x1e1421e8ca500f6 0x29e005824104a6)) (q (w 0x14f411fc11f0081 0x6c41e683d107aa 0x6c630289b10c8e 0xe0621e8c5d0f09) (w 0x6c41e881230a79 0x29c1c086050c8e 0xa9435c87770f46 0x1a6c4748ac10c0e))))) (q (q (q (q (w 0x156c40381151012 0x23a45608a230dd2 0x20242ad88070d36 0x137452e40a7822a) (w 0x1a94337869705be 0x29c40986870dca 0xb7c6878064814f 0x48c11f41159006)) (q (w 0xf341ea83c70a7a 0x48e36886cd13aa 0x48c3538ad70a65 0x45441981f916be) (w 0x204c372855b054a 0x1f643ed41b18d0e 0x1e8c34d88e90362 0x29c34e867517ba))) (q (q (w 0x20cc0fc8b5f0246 0x1a1c37282a5022a 0x125208ac8130ab6 0x2022091c1450236) (w 0x123c19f836315ba 0x1e120a2c5090236 0xad454181b183e6 0x278416f814514b2)) (q (w 0x1b94474811509ba 0x156c403869b1026 0x51625b8c0f022b 0x203c40086a91ae1) (w 0x45405385af1a1e 0x8fe0a2855b100e 0x156c08a87d5100d 0x40451084888703)))) (q (q (q (w 0x302c22284531006 0x1ddc3d1823f028a 0xe0440785970dd2 0x2a1440040a7814e) (w 0x205c08a84e9014e 0x1ddc3d182a50fbe 0x29e1c0880f0dd2 0x16bc4048a2115b9)) (q (w 0x1f7c2ad88070b2e 0x1f6429e4101854a 0x22cc409411582f2 0x204c26e82de828b) (w 0x51211fc47b18f2 0x8fc401850913c2 0x5e4610423f89d2 0x1b4c111808e8703))) (q (q (w 0xcec21985f707ae 0x7e4284873d16be 0xe04053855b05be 0x8fc63c88130dca) (w 0x19bc08086a48447 0x47c39a84731006 0x1b9411f82230396 0x40663c86871026)) (q (w 0x375411e86b316bd 0x127408f853d17aa 0x204c372823f0ab6 0x4060808c790d0e) (w 0x142c08a87db0f45 0x23a408082df03f2 0x8fc63c88130dca 0x46c24841018d36)))))))) (q (q (q (q (q (q (w 0xb7c6ea86970cea 0x14cc29b855b0d02 0x182c40941158202 0x5e43c28259022a) (w 0x45640781010a6e 0x201c4078b011025 0x88e08a84b70ab6 0x16ec3bd845b0b61)) (q (w 0x48c15283770d4a 0x1a044f082df0d2e 0x29c2ad81150446 0x306c24e40a78202) (w 0x266c409411589ba 0x1a6c4748255022a 0x29e053880f0202 0x1f7a08ac1090ef5))) (q (q (w 0x1e8c3c28165181a 0x29c1528777194a 0x43c08a40a78202 0x1a6c55b88e88203) (w 0x1b9428c815c822b 0x51c50640a7814e 0x1b4426c8b5f0846 0x181c0b782f30576)) (q (w 0x19ac3378ae91582 0x203c37185af1c52 0x2344028687022a 0x15242b680a7054a) (w 0x23a423d881305be 0x4343d1408d8d36 0x88e15287de8247 0x203a11fca230dc1)))) (q (q (q (w 0x204c16f873d129a 0x1cb45c78dac8677 0xcea1eac7470e92 0x1cba19dc7ff08be) (w 0xcec111434d869a 0x29c402422382de 0x38a2111c2230677 0x4344f444898dc6)) (q (w 0x13a427887a31006 0x203c511891b15be 0x122e40480a7100a 0x371c401808d100d) (w 0x204c404848b0e7a 0x88c40087ff0d0e 0x29c4c68804811b 0x204c63f880f04aa))) (q (q (w 0xa943ef808d0d0e 0x25c6e3880e811b 0x11ec16f80650d0e 0x25e04683711026) (w 0x25c404893f17e5 0x13c4046837100ca 0xa94409847b05be 0x13dc09189e8812f)) (q (w 0x44420e412389d2 0x302a111cb070226 0x114c0b781011552 0x107604b88030246) (w 0xe8c19c8dc7047d 0x14641b886870a2a 0x8fe04682a51026 0x122e3718c490795))))) (q (q (q (q (w 0x201c2458115101d 0x8fc2878b5f1c2a 0x3b43bd83691012 0x387439a846f14ba) (w 0x10744f48493056e 0x5bc34384530246 0x25c40186971026 0x48e45c89b8822b)) (q (w 0x8fe08a8bcb1001 0x1a1c6e389b9100d 0x45440084c71026 0x1244222808d054a) (w 0x13dc3d1810d0d2e 0x25c401823f09d2 0x203c5118dd6812f 0x23415287df012e))) (q (q (w 0x31fc4e8880e812f 0x45440084c7012e 0x234343881302de 0x27846d58b5e811b) (w 0x2d7a04bc1f914b2 0xcea08ac4270866 0x824592408d811a 0x202211fc5db149a)) (q (w 0xcee19f835d15da 0x38a220ec277070d 0x104c319448b8d0a 0xf561ea815a8ab7) (w 0x321c15b85f31a19 0x6bc3bd8da70aca 0xffc07980ed0202 0x16ee229868f08ea)))) (q (q (q (w 0x33424884ad0cfd 0x34433f40cd8192 0x11cc23a84a707ea 0x1a643478453019a) (w 0x1a640f440cd8a8a 0x7a62f981fa81a3 0x3321facd0f0201 0x7fc13f400d801a)) (q (w 0x12b42c6867f0c4a 0x114c02d8c8706d2 0xd943bd405b8d32 0x114c3e0800d00b6) (w 0x124a02dc5450d1e 0x1a643bd83690202 0x15a401d80ed03ff 0x3854096846f07a2))) (q (q (w 0x1a3c229805b16be 0xd94080403b8a8a 0x1a3c229803b056e 0x385423a403b8d32) (w 0x1a3c22980ed019a 0x341c0d3877b00b7 0x163c06885450f82 0x2e4c1d640cd8076)) (q (w 0xcd470a810100b6 0x16e34c84530f82 0x1a3c0fd85f50b75 0x344066805b0b1e) (w 0x1afa01dc03b0b1e 0x235c35485d505a6 0x202202dc6290a92 0x4043ef803b0272)))))) (q (q (q (w 0x312c40940cd866a 0x1e8c0b185230996 0x143c25684a5100a 0x16c06684e90a0a) (w 0x123a066ce150d1e 0x2f4c67783ef0d46 0xadc2cf866d0ac6 0x3341d4810100b6)) (q (w 0xcd401d868f08a6 0x192a02dc329065e 0x336347856303ca 0x3342ea89a711ad) (w 0x1dec0768473096e 0x15242cf837707da 0x16c22986290d1e 0xcd4080848f0686))) (q (q (w 0x90413481b0819b 0x1b5209cc55f03d6 0x1acc40281a789c6 0x6c634782c91c3a) (w 0x1bb461f87d70f09 0x1dc02e81e50c92 0x123c47e86070d36 0x33f440988b309d2)) (w 0x22cc27483430ac6 0x1a3c3e081b11026 0x16c19a81010652 0x1e59c2a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,67),(2,139102516093015),(3,1108007568822427798),(4,163),(6,69823915677937124003561619),(7,9150490383051824218260),(8,119860593524869),(10,25995041365473772357984262),(11,119860593524871),(12,119989687954832939647385604),(13,119860593524883),(14,657604719426961424),(18,50583239294995),(22,7674638256168252850309),(26,66800826099900788803485832),(29,8523427204580276338740),(30,626473529050466815860102471842),(40,17614319690372888063741565640026431525),(42,7933032307332180639879),(43,122060220211335),(45,4888635187877217220883090718916660),(47,74357498236005667501834391),(50,9335079439123485098071),(57,1076480171736342663),(58,8560226109437932347527),(68,1153060607929073883),(70,136901278269492),(73,1031448024156020871),(75,633901773564549397697394901044),(76,262474119663534943666920865832),(78,1108007568553976006),(79,123708950962311),(80,80273342496881),(82,1319037),(83,136904298627124),(84,5704925252),(86,7181492262),(87,28110477059837889536466952),(89,67103094448298091678449812),(95,1085491216597000332),(98,463924642991120452),(102,40047699459092279167517653504651329588),(104,8892375605650516533455),(105,9076811512392852299911),(115,1035942826683719814),(116,70126147096801536703266948),(119,73753182891143744342892677),(123,34156065550755547723612192),(128,968372886065676340),(138,8892344073304956895284),(145,454915245585637449),(147,483360),(150,1098995421161300116),(151,9445746392767196111008),(152,68726725247029),(153,9335174021313602404500),(154,64380760693730304969900069),(156,40047800878570052617534954157309493300),(162,138550545465396),(163,1450016),(165,53332488618015),(167,1098998719897100436),(168,563012081533165641),(171,990909025943101573),(172,626471413245770012427306827944),(173,98531513046213137300832328),(174,141304157642848),(189,62129655570477),(190,144296340689158281091032394228289358675972),(191,9335178535360133824560),(192,56630687899670),(193,76473561133181838802059428),(194,18445188631978360631351094354817597470),(195,5704810549),(196,9445746397715266904224),(198,1031441426616492201),(200,1085487370991116421),(203,6510272543),(204,563012082942648386),(206,10773132750418941878276),(207,9445746397715938058400),(208,722987208006830026910370938884),(209,9335097462319832473769),(211,9335178535360133824609),(215,810742502202318980),(216,42041724011789362159660781108756553780),(217,761904),(221,55529364168745),(223,1787976885251268612),(224,60480052568111),(226,10847144907794660253702),(227,51132458672198),(228,1134994527406293116),(229,1139543211977121952),(230,574474001812025959854908915849),(231,95668787273862),(232,393237),(234,32039854985043497655279648),(235,1237102),(236,9445746396066402181280),(242,328071418643746403369746071505724546949172),(243,3800421136337113251856),(244,9003096602489420095684),(246,62129319895063),(247,134705074331846),(249,393233),(251,8389533756),(252,1153060607929049303),(253,9003096605238333579460),(254,1013431426489106595),(255,69823399128551417539756084),(256,3020234784),(257,68010194889099754821902481),(258,454917444139106381),(259,102266259734690),(266,604186074354943536044875063464),(267,16107003945),(269,72845455396146612939251857),(270,123709488152735),(273,74357461301979073706451076),(274,925713),(278,73753182900152593737752777),(282,8191151593832687255694),(286,1153060607123661005),(287,62129320009773),(291,2150158271677774314972788484874287),(294,8032114009534794968867087099314217),(295,152464114477142015958780081212700852887598),(299,508963388110741521),(302,837766848812695697),(304,8892168410377017901201),(305,9335169517714511872120),(310,6912925703),(313,414377898989232148),(324,9076811514592211124359),(329,5030641768988784073043443253059601),(336,76171329655755785862004884),(340,1139531666433941652),(342,491537),(343,1139543212379906212),(344,1548319),(345,936859236700815505),(346,9445746393866841620625),(347,1108003719927685270),(350,6509994015),(354,68727060684848),(355,67959316887795806112162140191086559278),(364,1098995421161267333),(367,117661972725812),(368,16912982196),(369,118210788466791),(370,8043721778971679006760),(372,1564830),(373,1121513419298078868),(375,62126433837088),(378,4169441597750505914404),(381,80273342496835),(382,262470492295739760873408970758),(383,1548449),(385,623994324093648022934819766405),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(392,626467786062473783474191409321),(395,122406875511274444941312006),(398,13503566162689427882044),(399,8523332621290513662121),(400,11953868503918762827780),(401,11953940561512800755716),(411,954875284611965060),(412,1026932878649892996),(413,64987179291719238857564212),(414,1026937276964839556),(419,30226355521101270649995270),(421,17614137141258814962995468465370136602),(422,18279035132505850278052481566780014636),(423,216195324652363781),(424,12027664488512367419398),(425,10231693532856356373797317654455755193091497492520),(426,12027736550504854511622),(435,9445746396616157946057),(437,122060220711022),(438,1035941177416278150),(439,1035945575865442438),(441,963869836059918422),(443,122060220784775),(447,954843394345042007),(448,1153054010859290769),(450,963863238788849750),(451,262463237744544753136515039236),(458,125908377215123),(459,120960709206197),(462,15053020595190753755202),(464,923326993851793540),(466,360328106927628293),(467,932334193106534532),(469,76471790025011701868167220),(470,986377388634980484),(471,68727664844845),(472,119860593524899),(475,8302021238599640678559),(478,2292162378722577750530310229311524),(480,4169419074803425943564),(485,1153060606586691772),(489,1085493419378811013),(490,153825908883396691336129239442444383748162),(498,62128246087753),(500,1842030525603495980),(501,1098999269787607236),(505,76473561187226685007274180),(506,66498853138133533345374260),(508,74356870735914802328141919),(511,604184865318402917431044898984),(516,53331481591825),(519,508967237811183693),(525,990909030104334517),(526,262463237486290336104581316612),(536,8302025738897511932049),(547,5192923329041194539364670300881056),(552,53330340814865),(558,9445872513900143747260),(568,120960574849172),(571,9445818463005818880122),(572,9445872506202152935572),(577,17249042681),(578,8187772975),(580,9335174032860555124937),(581,9445854497302610878665),(583,122060220711062),(586,1013428127551529110),(590,77380587629365827926139028),(591,539805937797842748167938932849),(593,50583642497050),(597,74357203016031898994720918),(600,9076811512392852299977),(601,9445872513900143747292),(604,53332421550112),(606,2535563671855448907461402672087084),(614,3726656680789191196708),(625,1548385),(627,1024053),(629,62569327548896197049720968),(639,62870046294216368882516103),(649,1139534415213011140),(655,2150173131189928875084353894891550),(660,76473782561672966145056988),(662,936859236700815493),(673,756685010740740136),(675,905310946343420049),(677,73753072138612911082086548),(682,515045625780947561594479698065),(683,486445391383535689),(684,4564081967666118052877509807964262),(685,508967238280945737),(686,120960574595205),(690,1062977070777794724),(693,1823994134176776196),(696,4501505510174120886311),(702,56631359103017),(703,574473397090807682966138028164),(704,454910297112125460),(707,1071984270166769830),(709,1026937826452086931),(712,1108005919286091926),(718,68727060471849),(719,131406069620886),(725,77380144857964063808102545),(728,1040455223410835663),(730,117111143178387),(737,623995533130310267332200071364),(740,623994622598536329341751165000),(742,6509895697),(743,414377899861377029),(744,9445818456958840709280),(745,604181237950562666751932489876),(751,309519165997544756919495245870),(754,7315234848),(755,13429788193594314358860),(756,13429788193594314358828),(757,13429734148748914294828),(758,13429788193594314162220),(759,307042076882518952194490089516),(767,74357719601440902301991080),(768,981902380739707084),(769,1135039063399170220),(770,633901471333153050184327495884),(773,8389001233),(780,34156065519223753128034336),(784,633901773859782885566607753384),(785,131957436235982),(786,131957436039342),(787,131407076245678),(792,76171440408285519812329668),(798,9076870067984168173734),(799,8781690632659889864870),(801,6912925737),(802,118207567159337),(827,8560329707623531749545),(847,1108010317802823878),(848,633901773564567340621071032340),(849,8486484173537817460935),(856,1108009218089869462),(859,74357940935341591244529842),(861,563009333827764284),(865,68726725247036),(866,563000534513369133),(867,1153060609405583580),(868,138003139313814),(873,1153060608667254972),(875,8389402655),(888,16710533160),(889,9445872508950864896200),(890,1769950938648330244),(891,1787965337157812228),(892,9187564039927511089359),(893,1643872141999194156),(894,1769972931565568044),(895,1842008532686258180),(896,7748447747163028619411),(898,1031445275377049801),(899,8560329692229227577479),(900,9445872508951535780027),(901,626473226745130295438434869281),(902,1031445275242733716),(903,3186967),(905,3252503),(906,25994340317128732167946244),(907,3350807),(908,9335137994716412084412),(909,3219749),(910,69219231389185426411004063),(912,1040457421158785193),(914,65894242622850079749456006),(915,8188207151),(916,7584186415),(917,14352044320389790793794),(918,14499618272979467206722),(919,1783483730447679532),(920,8892371098751414640836),(921,1819512527466643500),(922,1121517267924459668),(923,8892362086054467592393),(924,7584096335),(926,1139547611097391305),(927,109407246106646),(929,3252549),(930,463926292661289037),(933,3318087),(935,14942340130748496445506),(936,3318097),(937,14610298737421724516418),(938,80273342496875),(939,1026900988382969956),(940,900800198816596040),(941,2751717393),(942,16846086294),(943,954843394345042004),(944,1134987379439861884),(946,1080944183911415920),(947,963850593599782998),(949,563003285440143392),(952,2150175607069490846927850014318624),(953,1035908187637710950),(954,9445872497405590012092),(956,1008886589873487968),(957,810728206269186100),(958,1108003719927611539),(960,69218862368687170989236274),(963,609134207402548785087855706262),(964,12081062043),(971,14831853662),(975,532376483951850966704941203551),(978,1044949476249731241),(979,711649014467035166),(987,1153060607929049247),(993,1062977070777794597),(994,8043748802220925706402),(995,454900949786730537),(996,1004424226965717044),(999,1031448024021835924),(1002,8389533797),(1004,8302016732799110881332),(1009,1085494518890438791),(1017,626467786025566774630070681732),(1022,76472860084835697019748486),(1030,9335137992516583399625),(1034,1139533859148005463),(1037,2150098844208105591415721020260358),(1041,1117012568181407864),(1043,1639378441399312433),(1044,1044962120633180246),(1045,3557163040),(1046,8892402629997261095009),(1047,8191250673024489439367),(1048,1139528365549494324),(1049,1153045214430683343),(1051,633901773896676373164203933900),(1053,1116972980930379896),(1062,9335137992517053128864),(1071,277332120402588641210264829996),(1079,1958013),(1092,9298064316948259307644),(1097,9335137994716411928752),(1102,8389492795),(1104,959359089606967336),(1106,55528894382125),(1110,491551),(1111,7584145467),(1112,463924093772251215),(1113,1024094),(1116,770131),(1118,1007638),(1119,770070),(1121,62129319895113),(1122,434198),(1123,5838905375),(1125,8389361724),(1126,954846142989500446),(1127,8389304373),(1128,633901773933556344464017268898),(1129,9002970490153102114949),(1130,959382182841196677),(1131,8744567407048492089396),(1132,8744711522236567945300),(1134,60480052568134),(1135,120960574963893),(1137,1139547611097530583),(1138,1153058410315186389),(1141,7584178217),(1143,73753182891143743537709225),(1144,1040449725517078678),(1145,8389509214),(1147,1139537711398125655),(1148,9003024534998502449353),(1150,1024110),(1153,3557064724),(1154,990909029768831124),(1155,9445818456959310438560),(1156,756686656652083240),(1157,1116974629257904180),(1158,9445872508951536042172),(1159,139104663568468),(1160,139104663273524),(1162,262470492037476332793191841836),(1163,1085491218744918185),(1164,117653515960360),(1165,7584145502),(1166,1044947826982305928),(1167,9445872508950931939516),(1169,1139534415078654100),(1171,1008928925903593630),(1174,77380587593335931865440464),(1175,770099),(1176,9335052421375286984858),(1177,77380587633871626576699580),(1178,9445872500154973159629),(1180,131407076188334),(1181,8892267485169968095374),(1182,1139514621721690274),(1184,712735),(1185,83021986971678),(1186,1040445326731427912),(1187,4026966036),(1188,8389361717),(1189,905311496099233937),(1190,7583637536),(1191,8389042208),(1192,68723033915428),(1193,8389042212),(1194,8389492796),(1195,9335178535360133562461),(1196,136903425425460),(1197,434214),(1198,454896551270432809),(1200,53332153090118),(1202,13540387581146570522690),(1203,2271904730338006202848682145497134),(1204,108307264643142),(1206,770086),(1207,1450044),(1208,6509953055),(1209,32039670540121858879045636),(1210,1013431976714698897),(1213,4026966052),(1214,1013429776953188487),(1215,4612194984565687156772),(1216,8449527613002764886148),(1217,53332018855968),(1218,76473561146694288360972489),(1219,12683968544),(1220,9335097462319832735908),(1221,7382818854),(1223,463926291520200745),(1224,8191138083033805144206),(1225,59380406575172),(1226,486444291267928132),(1227,8389607521),(1228,8389402709),(1229,1024048),(1232,2056286),(1234,8302025738900263403679),(1235,8389492828),(1236,76473634987712128990462130),(1237,1013429776952729733),(1241,68727664943149),(1244,454914145604223049),(1245,76473819383094721889534152),(1246,454910296508121096),(1248,8412616116498780954676),(1249,563017029805252677),(1250,81919790981188),(1251,22542538678277),(1253,508960089106333764),(1254,67627213692996),(1255,563003285440069692),(1260,5704687666),(1261,434208),(1262,53332622876752),(1264,9335065932723052249140),(1265,53332622876704),(1266,436895898602676292),(1267,1139547610426384585),(1268,1121518367436087446),(1269,1098995421160382485),(1270,222108462850094),(1271,47833453846550),(1272,68915413108917429611495476),(1273,1108003719927218271),(1274,563000534983155732),(1275,26391030702085),(1276,1031445275242299525),(1278,1024032),(1279,7584096297),(1280,4949465082807465297154735135137925),(1281,8302025743298779676831),(1282,55528894382121),(1283,6778429481),(1284,1098996520874180756),(1285,1318972),(1287,62871669684270893737582734),(1288,77380587629359780612186260),(1290,53332622934047),(1291,1108007568553975958),(1293,67626274054214),(1295,68727664713788),(1297,1080990366486618164),(1298,9150598490336890331256),(1300,9445818460256972906672),(1301,72845455265533977341075592),(1303,5030607103040759198264794079887496),(1306,1108009218089869510),(1307,454910296507842580),(1309,9003042553245503996109),(1312,33551491928950896100589612),(1313,8389304380),(1314,68726725238869),(1315,60480052314153),(1316,8389320735),(1317,62129319985222),(1318,62129655570480),(1319,62129789788230),(1322,1153045213624926303),(1323,9445746393866908729503),(1324,9445818456958974943392),(1326,1098999269653364869),(1328,508946894631018513),(1329,62129789542417),(1330,328789163828887559),(1331,1080990368634101844),(1333,9076843046387410083975),(1334,117112082825397),(1335,1139534415481462938),(1337,118211795779765),(1338,9445872500153832145056),(1339,1013430327111630998),(1340,8892371100950437871782),(1341,8781690636508180562086),(1344,8560329696077853819015),(1346,1024085),(1349,9335151509363249086587),(1350,7583563793),(1351,9445872500154369015956),(1352,1153045214429700129),(1354,9002970490149545255045),(1355,138553900974141),(1357,9298185943824139460677),(1358,1153058409375523029),(1359,29140078370836),(1360,9445818456959444811983),(1361,8117526758669507674244),(1362,1024031),(1363,434207),(1365,32038969464754120205443078),(1366,563012082606710825),(1369,508960089106317320),(1372,794715),(1375,62128715866161),(1377,7181320242),(1378,307042076661112988414421516332),(1379,712723),(1380,53332421550148),(1381,6510305312),(1387,1826938),(1389,56631426072617),(1390,56631627399209),(1391,7382769695),(1392,7674777890300112208007),(1394,62128916963369),(1395,99515802632276),(1396,1139527817807634633),(1397,74961333834901890245099640),(1398,62129320009798),(1399,1007654),(1400,65894242622850078675615876),(1401,508960089911697440),(1402,999917328266420359),(1403,16912310332),(1404,68727060865084),(1405,68726054076475),(1406,968387732626989206),(1408,68727060865116),(1409,56631627382820),(1410,8187682863),(1411,8523395679379461947524),(1412,6308634671),(1413,107),(1414,307042983687519092713074475052),(1416,307042983687532610109160570929),(1417,401455),(1418,27491079364645),(1419,37480832969660160073408558),(1422,6912786473),(1423,68725651120160),(1424,56631425687559),(1425,56631627210784),(1427,463924644064911433),(1428,1031445275242807497),(1429,59380540940356),(1434,770107),(1435,7584071727),(1436,134702322122836),(1437,1071983720276877513),(1440,138553499295951),(1441,76473782561666368001384636),(1442,130298906443812),(1443,53332488224799),(1444,1026940575633997924),(1445,414377900465856589),(1446,1040449725718405270),(1447,122060220710935),(1448,118207567093831),(1450,76473561133181838197891236),(1451,1108007568553697430),(1452,55531042119757),(1453,7181475908),(1454,901179),(1455,981897982156111924),(1456,9150634525732254580777),(1457,62129655382057),(1458,68725181653069),(1459,2271899778577775274351287710793772),(1460,2271899778577775274351287710793789),(1461,116557896908833),(1462,12064648055249806393410),(1463,8389091360),(1464,1819512527466668073),(1465,981902380337037398),(1466,262471701406026817888745537580),(1467,50583642480708),(1468,1135043453593067613),(1469,8560329699926614810760),(1470,62129789599785),(1471,73752887671172173986431108),(1474,393247),(1475,1134993975838253151),(1476,108306794856456),(1477,981897982156013608),(1478,14942340134597927993410),(1479,14610298741271156064322),(1480,9076798001593969074199),(1483,66498779337645340180627590),(1484,968391031363379333),(1485,1040453574143320214),(1487,74357498236005667501834374),(1488,1044949476249747589),(1489,70126110207823587592184006),(1491,7674750867053080666247),(1492,122060220710950),(1496,436892599463739424),(1499,222108462686240),(1500,1067478469435760772),(1501,12027664488512367419431),(1502,6912622639),(1503,56628204453895),(1505,109414628065353),(1506,15053034108739421585474),(1507,88255311515560969450618884),(1508,68727664902197),(1509,6510329941),(1510,515044718053547161498277707908),(1512,1153045213558153375),(1513,604186074354943536044875022504),(1514,1153045214430617760),(1515,563012082606833717),(1516,67627347927078),(1517,127008023060627),(1518,1108009217821393055),(1519,756691605327175720),(1520,130298906689604),(1521,8389402677),(1522,508960090515644448),(1523,7785431311700773118084),(1524,62129319976991),(1526,73753367372096930460377261),(1527,9003096605238333579428),(1528,1108003720128938134),(1531,307042983687519092713074475045),(1532,454917444139032612),(1534,9445872506202488479932),(1535,77380144848953015792959657),(1536,454914145604149268),(1537,9445818456959444656288),(1538,4612235519709502054470),(1539,86871083065377),(1540,15089819494550180372486),(1541,1121517267790217349),(1542,2751725585),(1543,1024092),(1544,67623992074276),(1545,1135026966690889852),(1546,2251609936497483573855380341899308),(1547,8389402711),(1550,436900845800644625),(1551,1024097),(1553,3557179412),(1554,1153045214564941983),(1555,9335137992517052792977),(1556,6510272597),(1558,1031445275242733749),(1559,47834259144711),(1560,6510272534),(1561,14832083004),(1562,1139543211977121937),(1564,76473450434699699634307231),(1565,9076883578784056991945),(1566,9445818456959444811977),(1567,8892344050210917433480),(1569,70126220951342272520454278),(1570,794684),(1571,794677),(1572,1548320),(1574,1139534415213011125),(1576,59847953106111429574983815),(1578,8389042196),(1579,138003609215111),(1580,761877),(1581,434196),(1582,3221479441),(1583,696373),(1584,1031442526463664276),(1585,490936345016475718),(1586,1040449725517054102),(1587,4949482416688578056022604863799428),(1588,436899746289025041),(1591,490934695480574020),(1592,6912647209),(1593,1031441426750709908),(1594,53332488675408),(1595,1139534415078768788),(1596,1826941),(1597,1220661),(1598,68727060881502),(1599,1139547611298930919),(1601,140754200355045),(1603,1108007568553951367),(1604,32988905938981),(1606,1139528917520589001),(1607,122060220711047),(1608,454916894383292489),(1609,563017030140862524),(1610,999917328669073543),(1611,68727060865077),(1612,995412079304810661),(1613,262474119626695511910847709250),(1614,9335137996365679403184),(1615,1121518367436087431),(1616,8389533799),(1617,9187577559523157352663),(1618,1153054010859307153),(1620,9335137999112780685444),(1621,1139534415213011092),(1622,9445818464106941382765),(1624,9335178533710396661980),(1625,56628204609558),(1626,1013426475196121141),(1628,4094124070),(1629,6912614447),(1631,495452590638293065),(1632,477434892654231593),(1633,596755107654527193536763691024),(1634,563017029335531597),(1637,981897982155816976),(1638,62127776063527),(1639,2515298598550835422096582739853378),(1640,1252047978764681234),(1641,122060220457095),(1642,1040455223679312073),(1644,8412670106915603628073),(1645,901142),(1647,262472003526792244406432153644),(1648,9298172442926567202940),(1650,53332622811168),(1651,252559716987521837668862312452),(1653,9482765963555997745204),(1654,9298059812248247607377),(1656,2028404386586195586886435954900998),(1657,7382687823),(1658,508967237542551600),(1659,7382769751),(1660,1008926177124515936),(1661,262470492037476332790507159556),(1662,549710364806472495737670254724),(1665,12685050031),(1666,508963388110798895),(1671,120960574890117),(1672,8117526773515532419205),(1673,9076870068535266394151),(1674,1139534415213011077),(1675,1810557),(1676,9076870068535266394247),(1677,486445391383273513),(1679,32988906012713),(1680,61029808365618),(1681,508963389520404553),(1682,360328107061862407),(1683,1035947774888738918),(1684,309521885859214903958233776159),(1685,53332488618001),(1688,56628070391816),(1689,4026900517),(1690,247607957346947703477079523334),(1692,1013431975908999293),(1694,279807395833728110513388732462),(1695,9999712309),(1697,563000534983155748),(1698,508966136688746544),(1699,1548336),(1701,1085469776657326242),(1702,7342691439533838475398),(1703,55531914371117),(1704,56631157776457),(1705,1044949476249747601),(1706,25994340321632332130861060),(1709,122060220711071),(1711,1826854),(1712,6912983081),(1713,7583793193),(1714,67077122302031),(1716,262463237744567271133242507268),(1718,454917444138770437),(1719,68727060930641),(1721,62128782958640),(1724,68726725271643),(1725,8892235975917911220360),(1727,508967236401504301),(1728,436895898468458528),(1730,262474118076930293647676858374),(1731,52232104517700),(1733,130303201681506),(1735,5192886172401683367290121199845428),(1737,123154966773793),(1740,62129319985199),(1741,1013408883009814544),(1743,13503521126143398363175),(1744,70126184003803232857030790),(1745,2150175606465544500002193808932908),(1746,1062975419631083653),(1748,2292187139941215088357867306467372),(1749,9445818456959310471328),(1752,653656521952603979257793789956),(1755,1153058410315161801),(1757,851279296895164548),(1759,8560320698774204096645),(1767,512560070679870683213390626860),(1768,307042076661112990063823175724),(1772,153825243944818340661019213899207897399302),(1774,68010121075103512023670824),(1777,1013429776953188485),(1778,720658413684662405),(1779,1026919677798555669),(1780,127558851764311),(1781,954878033323925636),(1782,9445872500154771439775),(1784,65894058146376852752597022),(1785,1153060608063275196),(1786,1237045),(1789,633901773675297423283573186764),(1791,9335047913926496157736),(1793,68009715161141307633746065),(1794,9335065932723455115348),(1798,507587455961990950708201242668),(1801,40134926172177),(1802,1031444175731146949),(1804,1031441426817859781),(1805,71939609662745419927773329),(1806,9335047913926496256052),(1807,7674732831760427630725),(1808,77380587593335930254500013),(1810,92368641335345),(1815,454917443333464069),(1816,9335061429123894853728),(1818,515036255277526834930159779856),(1821,633901773527669425848631042248),(1822,77380587593326032837787810),(1823,77380587629366377950486741),(1828,53331481927712),(1829,3154452512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692196 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33f466980770271 0x1f040f288d718f2 0x40419486290a92 0x20b202dc05b066a) (w 0xfbc40288b311ae 0x167c06684e90a12 0x18a42a4810100b6 0x356c3d1405b866a)) (q (w 0x1e8c12c8c5c819b 0x10a410e880f0f0a 0x20c42978531012e 0x100c0a5413987da) (w 0x1e8c09c8805096e 0x1f241f6848f021a 0x5bc29341399062 0x20140a5c4b70806))) (q (q (w 0xa6a09cc13913c2 0x79632e844b070e 0x27213fcaa50f45 0x345c40942c98d32) (w 0x149a09cc1390687 0x2540aa436582ce 0x4e4053881087a3 0x2720a5c14b100a)) (q (w 0xb4c0fb44ad8d2e 0x157e3048a4e8a5f 0x40424785bb867e 0x20da332c8310a0a) (w 0xea421f87050dde 0x199221fc6b30746 0x18a40a5843f1a2a 0x23448888111062)))) (q (q (q (w 0x10fe4008ca11026 0x33627484f70199 0x10fe404843f101d 0xaec36886410da9) (w 0x10fc45982f31026 0x143c40287a302c6 0x11bc1928b5f0a0a 0x1b2427483ef0cc2)) (q (w 0xfd4478848f0926 0x10fe229845f0296 0xe3c2d9891b101d 0xe3e4048087087e) (w 0x153c2a9862b17ed 0xf7c25b846f061a 0x58c292852319ca 0x201c3fd868b08a6))) (q (q (w 0x1bea21fc8131062 0x17b658685ed0c2e 0x17b439c86111a79 0x185e2a785530422) (w 0x148440085131009 0x20c41dd83b50636 0xc34409808d1022 0x144c2098804876b)) (q (w 0x204441888010642 0xc861868813011a 0xc844e0833b063d 0x8243ef86390806) (w 0x1cac48a8741031e 0x153c186802b076a 0x18443078a231a7a 0x202c3fd862905ea))))) (q (q (q (q (w 0x1abc32986e1166a 0x204440988310dbe 0x63e2a488b3011a 0x25b2104c5b30f49) (w 0x8243ef8d611b3e 0x100c1ef872d0ede 0x2774407880b0ff6 0x82636f86af0dc2)) (q (w 0x20245208d4f1a65 0x270410488050e62 0x1abc3298b350ff6 0x204c41886e10dbe) (w 0x1524459808d1022 0xbd6186818f101e 0x1b84289843f1009 0x20c436f86af0ca6))) (q (q (w 0x22cc409808d1022 0xc866b087de863f 0x191c39885b31012 0x201467585d5086e) (w 0x270417a82090aa2 0x194c186831f1002 0x20c437086070dbe 0x22cc04688111026)) (q (w 0x8260c7880f0a92 0x153c2a982110bd9 0x2cd440587fb0412 0x1b7c35786530dc2) (w 0x14a2104c18f1166 0xefc290880509ba 0x24442a785d50772 0x82410283b51002)))) (q (q (q (w 0x204c45c818f101e 0x22cc36f86530d4e 0x8261208b84831f 0x181c65881390c9a) (w 0x204436f86e10d4e 0x4e640985f1011a 0x20444188175012d 0x2efa17ac813011a)) (q (w 0x404478431f9642 0x143c2888b5e876b 0x19060b882f68bdb 0x20c44028ceb03f1) (w 0x199635c808d1022 0x20c4658849513c1 0x19fe35c808d1022 0x1ad433f86411009))) (q (q (w 0x9a46a581010f0a 0x204441887c11b4a 0x9042f886b9011a 0x124c19f8ada8cff) (w 0x1ae404688111062 0xf4c4b888048d0f 0x1a1c08681010f46 0x23440888310fbe)) (q (w 0x1cdc70e46878d72 0x23440888310e0a 0x1a1c404469d8d72 0x19b433c853f0a8a) (w 0x17c4344867f042a 0x201210ac2410b4a 0x19b610a889302de 0x8a432c8b4b049d)))))) (q (q (q (q (q (w 0x202430389390aea 0x100c19f835d0c96 0x278c29384f5019a 0x202c3fd84c7024e) (w 0x20c425c862906e2 0xbdc35c808d1022 0x85444988050cda 0x17c42d2869d1002)) (q (w 0x12e6303815a842b 0x19b63038b3b1445 0x151a33fc4f71429 0x19b44184687821a) (w 0x85435c808d1022 0x5e454687848d3b 0x8ec2c446a582be 0x1a641ae85450b26))) (q (q (w 0xe2a364c6230c4a 0x157c40446fb80f2 0x13a41b5833f06ba 0x854407869d0dc2) (w 0x1ae404688111062 0x20441b58830842b 0xcec27486b9011a 0x204410a88071062)) (q (w 0xcee37086b9011a 0x153c3ef831b00a1 0xef469e85a11002 0x194c3578587169a) (w 0x2cd436f81b501f2 0x202c3fd896d117e 0x183c3088607100e 0x20c419d8a2306ba)))) (q (q (q (w 0x23440882150c52 0x2e6c51140518d72 0x204431488310676 0x14427486b9011a) (w 0xa740da863e86d7 0x13a41b580f9077b 0x288c1ae860700a2 0x204441886290676)) (q (w 0x2f9a028c6b9011a 0x17b4247433b80fe 0x3b43bd436b821a 0x1a761cf89268b0f) (w 0x202c3fd84091719 0x2784299440982d6 0x203c4028ceb086e 0x10244f6473780a2))) (q (q (w 0x1cdc0b6880b05e6 0x202430a835709d2 0x234408883106ba 0x353449844098d72) (w 0x114c646846f0f8a 0xd7c3e088011222 0x1ae404688111062 0x201c20488dc8e83)) (q (w 0xd74404833f042a 0x1ae404688111062 0x12dc3a082a88813 0x1d064f185231002) (w 0x20c41ab873702da 0x1d2635c808d1022 0x2014400816d13c5 0x1d242f6850b191a))))) (q (q (q (q (w 0x23440888310812 0x2002204c7850d72 0x23440889e3087e 0x201c40485410d72) (w 0x59c28a88dd0932 0x20241ab833f0a32 0x1e1410a880706ba 0x20c427484090f46)) (q (w 0x145635c808d1022 0x17dc369cc490da5 0x14f43e2874982be 0x33ac332843713c2) (w 0x203c3e08515100a 0x2044418835700a2 0x1d0228ac6b9011a 0x145439b816709ee))) (q (q (w 0x234408883106ae 0x1e1420487a30d72 0x10ec2d985aa8813 0xcfc58e87de8a2b) (w 0x2044418835d1012 0x7aa2d5c6b9011a 0x9a4042864b1b16 0x181c0da85ab0b66)) (q (w 0x150419f88dd0af2 0x2044418835d1012 0x85440386b9011a 0x14440784090876) (w 0x17dc26f86d2810b 0x203c675809702be 0x2044418880500a2 0x1932204c6b9011a)))) (q (q (q (w 0x27b4120874b0972 0xbd225cc2f3170a 0x144675880f0d72 0x2c451742f5900a) (w 0x1e145958401061a 0x12e43ad85d50c76 0x150472582f50f46 0x16cc2cc87df1012)) (q (w 0x14241b384dd1746 0x202c2048b5f07b2 0x854403837108f6 0x57c21b8665010a) (w 0x1444078ceb012e 0x2344088831100a 0x3345e540518d72 0x20c46468801010a))) (q (q (w 0x1ae4046881100a2 0x3340c787a28163 0x21410a880706d6 0x234408883100a2) (w 0x273436f40518d72 0x35841c787de810b 0x1460588050831f 0x2fe42ab874517ed)) (q (w 0x85618789e48163 0x2772068c58f01a1 0x1fec58684f5080a 0x1ae402887ff0c52) (w 0x6740828cb285eb 0x1d3438f871106aa 0x12437f856b0dea 0xdf41ba802709ee))))))) (q (q (q (q (q (q (w 0x1974225846b0a42 0xe4c10284c316b2 0x2fe42a7821105ea 0x2b24418847b0ff6) (w 0x23440880510ffe 0xf8c1ba419d8d72 0x81627a84050db6 0x27040ce86591921)) (q (w 0x67602887ff100e 0x1e8c3c2807109fd 0x2b2c0af816302da 0x3142a98211161a) (w 0xf3c40485411656 0x7fc3bd83b30786 0x2974076830d0672 0x114c70e847308de))) (q (q (w 0x1fec0ce88011222 0x20c440380510ffe 0x1ae404688110c52 0x25c3a48b5e818b) (w 0x201467589e103f2 0x2344088831018a 0xd52062c6290d72 0x58e1ba837d0092)) (q (w 0x5b627a84050a41 0x52e29d814b0a6d 0x36642078b5d1229 0xbd63048541047e) (w 0x1f121aac36918c9 0x1df450b80d7095e 0x11c419287c107ea 0x114c23986690cc2)))) (q (q (q (w 0x123c274818e86cf 0xd7c1da810f1012 0x63e3ff84530016 0x2a521c7caa51025) (w 0xd0c23943b581e6 0xed43bd80ed18ee 0xfd622984910cc2 0x43468a838f0f45)) (q (w 0x55a1c7c3f50202 0x55a1fac101022e 0x31dc0a2415781e6 0x136c0ab877b01da) (w 0x13a4284850516be 0x20220abc453071e 0x1dc1aa87df0c8a 0x55e2298157021e))) (q (q (w 0x1e143ff841506c9 0x1ec03f87a3096e 0xd96080810d07ea 0x11d21c7c4b70cfd) (w 0xcfc3bd80ed1712 0xed4288836b00ae 0x1a2c70e84e10ffe 0x1e8c033845300a2)) (q (w 0xdae1c783438686 0xd9a1fac2530c15 0x1fc3bd80ed06d6 0xde20c7c7ff031e) (w 0x19841868493067e 0xdac1b3c47308e2 0x19c229877b01da 0x13a460e436b831e))))) (q (q (q (q (w 0x63c03880570f0a 0x124427485248813 0x1e14330841502ce 0x10241b5807b076a) (w 0x20120b3c453031e 0x59e0b3836b82ae 0xd0c090845306cd 0x59c0ab8805031e)) (q (w 0xd941b5415780ce 0x43413f415782ae 0x29741c7880482cf 0x59c409868b1a2a) (w 0x4343d1810108a6 0x20242d383208203 0x10fc237803b00b6 0x194c3708453071e))) (q (q (w 0x204c34586df0d5e 0x2ee4294403b9166 0x345426e85130272 0x1a2c01d880519d6) (w 0x1b7c40986a700a2 0x31201dc6291166 0x16e34584e11476 0x1e8c2f68511028a)) (q (w 0x51622984e90076 0xbc40b582411985 0x265c169880505e6 0x5d4272416780ba) (w 0x4940968473029e 0x19c433080ed01ae 0x3cc052812481af 0x1aa40b380d70ef6)))) (q (q (q (w 0x31a43c240d78d72 0x57c0b984b7100a 0x1ffc092847318ee 0x17c40d8414f80a2) (w 0xddc02d80c516be 0x53c07980ed0ef6 0x2c743ef80d71026 0x1984247833f02ae)) (q (w 0x51424886991012 0x1b4202dc10108a6 0x204c15d8ceb09ba 0x13dc4028aa5115a) (w 0x19ac02d87a30076 0x114c0a284910cc2 0x52a01dc6290202 0x307c402850b02ea))) (q (q (w 0x1a6c3758aa50f46 0x124202dc6b90076 0x25a423740d78d32 0x149c06684b7067e) (w 0x114c0b7841317ca 0x1ffc345803b101e 0x33602d881300a2 0x5162af8b511235)) (q (w 0x31dc07681ff1012 0x204c06688051a2a 0x114c01d880f00b6 0x307c402403b8202) (w 0x204402dc08d014e 0x324183403b8076 0x29e2568c9f13d2 0x12d2066c4db16bd)))))) (q (q (q (q (q (w 0x2d7a080c46f1a9a 0xbda0a5c5050a12 0xbd4667414f8416 0x288c2098ca10e72) (w 0x202440587fb101e 0x29c39a41579572 0x332053c4531816 0x18244c540cd89aa)) (q (w 0x15142ca81a282cf 0xe41e78336831f 0x68e4c985808073 0x22a20d8c2a50ff1) (w 0x1440c41ff8b92 0x1a445f6427f907a 0xc86050876485eb 0x60a1a1c4591351))) (q (q (w 0x1a440d680110666 0x6b419985688307 0xb7414a43338d22 0x1b5216ec6910352) (w 0x43f4436589c2 0x2d521b5c7e706cf 0x2e21c7c6910352 0x158205cc09b0852)) (q (w 0x21ca1e7c68f1c2a 0x2452204c8630002 0x103e45987291af2 0x259a20ac3151329) (w 0x8bc31683e70936 0x2bdc17886df0dba 0x1aa45e483bf0d72 0xe9a21fc2cd1196)))) (q (q (q (w 0x2e2a257c0ed01e6 0xe3225cc4d509b6 0xc1c18283210b32 0xc94217839089ff) (w 0x154e4a087aa885f 0x17c40fd8c99055d 0x49c72489148b57 0xc741df8964824f)) (q (w 0x126c35488cb0d7e 0x22cc1f386a90d82 0x17f40bf431d91fa 0x34f4042417f8d12) (w 0x9440bf89c1100e 0x183c35386af122a 0xecc37086df0c22 0x14240a58b3513c2))) (q (q (w 0x20043fd880b09d2 0xb4c18e40858076 0x269c1898c6e8297 0x290439981c70ad6) (w 0x83435f417f8c2a 0x2bea189c2d105e2 0x5fc23e82771a42 0x22cc563818109f2)) (q (w 0x9b41a280030b8e 0x17ac18c837482ff 0x171c3a783e507be 0x269c1dc8c628303) (w 0x349437b41c7838e 0x113c48a818107be 0x23cc2438481089a 0xfa43978cdf0eda))))) (q (q (q (q (w 0x136c41141818e66 0x1a0463f444d89aa 0x120626e8e04889f 0x2612243c4dd1c61) (w 0x5dc70145eb8d12 0x18b63728a108bdb 0x3ba31dc5ad0ced 0x116414440ef8d22)) (q (w 0x80e0bb82028513 0x1df224ec6e50939 0x1a04244464588b6 0xd9634583648913) (w 0x562332c00911a1 0x1a0c31041598d12 0x17be2e285ee8c43 0x88a01ec66b0079))) (q (q (w 0x171c42f42238d32 0x111e37384468cd3 0x1562188c63b0621 0xc5426643b18762) (w 0x15666878a00899b 0x91a1ffc68f07fd 0x520f8c24f03e2 0xc040f240158006)) (q (w 0x3de0b780f683cb 0x1f0a123c1d30525 0x11840988d430baa 0x14f2098c2cd061a) (w 0xc9c0f4424f8dd6 0x161411985fe83d3 0x109c20042938c96 0x118600883208603)))) (q (q (q (w 0x17fe5618c9b0cbd 0x1a4439081a518cd 0x8444bd463b8a8a 0xb1a16ac2d512aa) (w 0xec2163c39d0d52 0x1cc40688cd5064e 0x1b0233bc6290ada 0x2d2235fc6ab0936)) (q (w 0x3602369c433084e 0xaac14c47358816 0x1cde3738bfc8557 0x6b40d28deb0525) (w 0x2fbc2a286990b06 0x1d06348858f03f6 0x30323a2c5a31945 0xc4c1c3474982d6))) (q (q (w 0x1d2e13c82770cae 0x626285818914ad 0x1d96000800510b5 0x1dbe21485090a69) (w 0x315c246842d06d9 0x19d4335839f0a66 0xa643a5829c8eef 0x143f3474b8006)) (q (w 0xa8c046477b8ff2 0x67e283819e811b 0x328a3bec0d91845 0x25740d845af8b5e) (w 0x31c444c47a584e2 0x5743d2888f1906 0x204c0d885190596 0x47c29e47a58546)))))))) (q (q (q (q (q (q (q (w 0x59e0de81668f83 0x1f0e22a84d51651 0x3e40868c3110e9 0x3c407587608f93) (w 0x1f5e1c382968fa3 0x240a3edc07f1111 0x1d8240bc97b1556 0x125a038c07b00e2)) (q (w 0x116434c850f00be 0x207e1ae8d5288b3 0x20b608781090ec1 0x4a410d82e70bd9) (w 0x115c38087cf1826 0x10f4038858b076e 0x4a60ba81250a8e 0xb9e14f87490ff1))) (q (q (w 0x17b628686eb0a75 0x1c040958e150852 0x1c42c584570b6a 0x494173879d0a8e) (w 0x162e07a82a302ea 0x1e72094c0f50251 0xa7c3fc81290e92 0xc0432e873e8253)) (q (w 0x26c28682990c0e 0xedc26d8c1319b6 0xb9c3ce843d0ab2 0x3e40e4810d10ea) (w 0x5d434980f50252 0x91c2a6888e8253 0x105c31c81e314c2 0x3ba173c8a900da)))) (q (q (q (w 0xd642dc81ad0606 0x304c670838b0722 0x235426d84d50cf2 0xa7c3ee85d30656) (w 0x5d4151869301ea 0x4a42c5811d0392 0x304c4d585ec823b 0x1e742ac84db09aa)) (q (w 0x72408e885305ce 0x4a4454858b04aa 0x3d414f87f902ea 0x237a08ec2a30d26) (w 0x1ef2094c45509aa 0x47608e81c99282 0xb9e26d839710ea 0x2ea208ec11d1105))) (q (q (w 0xc0e0de8b1d067e 0x114c2d885091132 0xa7c3fc811d10ea 0x220c09482e71826) (w 0x12dc5c38522823b 0xb9e0cb8875072e 0xd6608e814902d2 0xd643de87c90239)) (q (w 0x1c0409582a08a9b 0x149a095c69308ae 0x5c41298451015e 0x4ac038879d19da) (w 0x1ef42a6812500ce 0x1fe428c80f506b2 0x1f6a057c29f023a 0x146407a81250256))))) (q (q (q (q (w 0x4743e480af023a 0x17344a5879c8257 0x65c43a8b99105a 0x1fe4057812b0f7a) (w 0x2be08e80f5053e 0x2bc0af82e70239 0x173408e412b8f7a 0x5cc3ce829f0ff2)) (q (w 0xbe2057c0af0256 0x4ae15d811d82be 0xa7414c8279070d 0x1fe44568201057e) (w 0x5c60b0883d1146 0x5c20cbcb871795 0x20b43de801f053e 0x443a80f9021a))) (q (q (w 0x22b2173c0af10ca 0x22643a7861513da 0x22e436e83550a02 0x20f44518655088a) (w 0x112422582fc86b3 0x88a228c46b08ca 0x220c3de88990a16 0x94c2e6875b1a62)) (q (w 0x22622a6c7dd00da 0x88c19f8559963a 0x162e3ee821d0a16 0x119c5db80fb062d) (w 0x14041ac8161117e 0x49406c858b0f7a 0x43c021883d1146 0x2c2a6879d00e2)))) (q (q (q (w 0x443a829f0ff2 0xe4c00980af10ca 0x29e454d43178732 0xf8c44c837506d2) (w 0x1b8445481b5037a 0x13d4202873912da 0x443a83171106 0x2194429829f0ff2)) (q (w 0x31443de4317815e 0x2264125836912e2 0x6dc0de8215122a 0x2cd44b688b9036a) (w 0x443a883d1146 0xf2404843599572 0x264405e80b503ea 0x13a45c38095046a))) (q (q (w 0x1c4087888306b2 0x2c429854d0f3a 0x443a829f0ff2 0xc5c00980af10ca) (w 0x12fc0b081d4846b 0x1ef406c8451099e 0xc5c11a858b024a 0x214c2a6879d00e2)) (q (w 0x4c3fc883d1146 0x21d408780430016 0x2bc432829f0002 0x23c434c863c83ab) (w 0x6d40de86071132 0x123c274896d0dc2 0x21d408781d506be 0x2bc43287f90002)))))) (q (q (q (q (q (w 0xd7431e41d5853e 0x181c44c88f10d32 0x25b437081b5037a 0xcfc1ae8558846b) (w 0xb9c11a84e9091e 0xa7c3fc800110ea 0xcca11ac0af10ca 0x105c44788a90be6)) (q (w 0x1ec1bd89bd0f3a 0x19e4609812500ce 0xd8c248800701e2 0x2c7444c8699160e) (w 0x21d43ee848f067e 0x219414f87f90002 0x105c3ce407b815e 0x163c06088a900e2))) (q (q (w 0xde41ef888f05fa 0x228c033837b137a 0x16142a2888e80e3 0x1a643038071137a) (w 0x1c6033800110ea 0xcfc2c686790925 0x226434c812500e2 0x12c0da81bd0c0e)) (q (w 0x22fc4b686e10d5e 0x21d403d84e90dbe 0x1fe40ea87d10002 0x214c0578865053e) (w 0x8040934071846a 0x2f2c0b784f51c96 0x1ef400f817080f7 0x1c407c810d105a)))) (q (q (q (w 0x219414f800110ea 0x65c4414071815e 0xbdc129879d02f2 0x219403887f902be) (w 0x278a093c29f015e 0xafc16784110ee2 0x131c12982f90a4e 0x5d40b988830f3a)) (q (w 0x1fe441e88a3024e 0x2bc432807102be 0x2d741a64071853e 0x16041df8972824f) (w 0x33420b8c31508d6 0x1124225839d0e2e 0x96430541978cba 0x204401d883083ab))) (q (q (w 0x1d61b080748403 0x6e630681b90aed 0x11c211ac9ef0531 0x99c13042e78662) (w 0x99e341874484c3 0x2b6a18bc3c70ac9 0x2ae403d43318cb6 0x1fec40580510ffe)) (q (w 0x4e4062407b9002 0x18a463c881319d6 0x31628484e90a32 0x15ea09cc4050a49) (w 0xb7a199c22b045e 0x65c4dc42df88f6 0x11aa1a6cb67032f 0x13143b5830f0276))))) (q (q (q (q (w 0xa6c5c8857886b3 0xa6e32e84450cb2 0x204a1ccc9991001 0x20141cc87df00f6) (w 0xa6014832280f7 0xc8e32e844b19a1 0xe6601d8c171005 0x8021cec07b100a)) (q (w 0xe74409420180b6 0x204a03dc07b0402 0x80640280510732 0x19b440342df85be) (w 0x14440986291602 0x90432087848733 0x16cc37686490a2a 0x269c2ea8399101e))) (q (q (w 0xb7c40188fd0c0e 0x204c1008801098a 0x201402d807b00a2 0x1fec405834c8403) (w 0x1b5c0b6880108f6 0x1b0401d89a70426 0x1ffc31483590d52 0x1aa436088010402)) (q (w 0x32e216fc8050076 0x1a642a285951a26 0x288c4f886110bbe 0x23f430382df101e) (w 0x1fec35486c1134e 0x8043ff816d00f6 0x158216fc8051572 0x1a642a285831786)))) (q (q (q (w 0x8521a6c6071446 0x333c1acc6dd0caa 0x1fec2a48689069a 0x204c55c803b1002) (w 0x65a1a6c80f0826 0x1fec40588070bb2 0x13dc0b6880108f6 0x1ffc40784130a42)) (q (w 0xd640ab41978076 0x65c1a685951446 0xec0b6880100f6 0xb7c40282010ffe) (w 0x67440941578baa 0x1da43878322832f 0x84c178419d8bd2 0x13dc0ce820d06b3))) (q (q (w 0x1524314847b1172 0x200416f8157032e 0x179a0cec8050076 0x67410a872b0ed2) (w 0x55c31481970a92 0x5b440087fb1016 0xec55c82010ffe 0xbf20abc2df100a)) (q (w 0xbf20cbc0c31642 0xa7414c81c304f2 0xeac2b0853f032e 0x235c18685a70d12) (w 0x26e42328463100e 0x204c400807b1016 0x844b941978c52 0x6761ba83790816))))))) (q (q (q (q (q (q (w 0xcfc2b98a791011 0x10540ce8807036a 0x1b7402582fd08a2 0x195422582970532) (w 0x200440581970cba 0x2ae410087ff02da 0x55c16f88050076 0xa5c1378342832f)) (q (w 0xd8c0da8b5f033b 0xd342c185850bfa 0x1a642a285950d12 0x10543038a23100e) (w 0x65c40784130c66 0x1ec16f881302ae 0x1ffc01d816d1002 0x200426388050402))) (q (q (w 0x204a03dc8050076 0x16c4088831182e 0x1ee402807b1006 0x19346c785d50829) (w 0x1ffc03d86e70c52 0x167a0abc81300a2 0x27840ab860703ae 0x22408a8533096e)) (q (w 0x2a9412088130dce 0xec400807b05ee 0x5d43d1815f018a 0x27f4409408980f6) (w 0x20440af80891062 0x161c092408980b6 0x14d45af81530116 0x25403d80cd076e)))) (q (q (q (w 0x287c400408b8136 0x2fc040893b0116 0x5ac3d18785087a 0x1aa416989fd02c2) (w 0x1b9c04b408b80f6 0x1ec02d88111062 0x25c0458812812f 0x22602d82a70112)) (q (w 0x22e3038cad134d 0x1ec07c8085091d 0x204c0288831101e 0x25e044805b1022) (w 0x21430383bd1445 0x20c4407807b19b6 0x22402d881100a2 0x203c2978813012e))) (q (q (w 0x14bc40740978112 0x366c29a40bf8112 0xd8c4f08403082e 0x2244078085012e) (w 0x204441880510ffe 0x1ec05f881300b6 0x224352880e818b 0x16542b040cd80f6)) (q (w 0x110412383c70fbe 0x1514344830d0f0a 0xcfc06283751382 0x200404280cd0a6a) (w 0x1ffc044880f0076 0x20c41b189e100a2 0x204c04b805b1022 0xd0a08ac07b017e))))) (q (q (q (q (w 0x4543ec8a6f0f12 0x1a242a280cd0a6a 0x21406283751382 0x1a641b1880113c2) (w 0x14441887ff0076 0x204403d80bf1026 0xcfc044880f00b6 0x194c36e403b812e)) (q (w 0xec4048a230aea 0xee0448097067e 0x24b2028cbcb10cd 0xe942b5405b8dce) (w 0x2454399846b16ca 0x2dbc17b8b05097a 0x3ec07f814d05fa 0x13ec28086a90626))) (q (q (w 0x331448a407b9166 0xa7432e82770462 0xc4c47e807b0532 0x22cc27d85010d52) (w 0x14941058c1480f7 0x2c2455c8b3519ca 0x5a417b82f315be 0x135c26f8b72810b)) (q (w 0x25e1dd89c28113 0x2fe0de8aef0db9 0x31614480d3002d 0x3362a2858f05e9) (w 0x34e002800110b1 0xa9a08ac6e71269 0xc820abc1250102 0x114c63b8d1501da)))) (q (q (q (w 0x5b626d82e682d3 0x10720cbc10f06a9 0x443241c384f2 0x443041d790ea) (w 0x1bec1904201800a 0x2412105cbdb06ba 0xb7e07a824789b6 0x22a2173c3dd0a4d)) (q (w 0x142420042f58402 0x141461e42fd86ae 0xd562cc8828869b 0xe66435800110b5) (w 0x21aa017c02f074d 0x2054433439d8eca 0x34e0698868874b 0x63c01e85ab0965))) (q (q (w 0x63e37281f8807b 0x220a1d5c6571791 0xeac14343b78f4a 0xeee46787e68757) (w 0x25fa1dec4351715 0xa8c01d43c98bae 0x6061a0818087bf 0xfaa200c16f1305)) (q (w 0x8ac04c43eb8d0a 0xa5c02580148823 0xc8200ac2710532 0x70c14e441d821e) (w 0x1eaa0e1c0030532 0x347a233c00100ca 0xa8c01d851584e2 0x149616982a50fd6)))))) (q (q (q (q (q (w 0x153615182cb0075 0x35122acc7490f21 0x183c6a789151a7a 0x1b8432986af0c22) (w 0x15d60018b350dbe 0x21fc12a854d05e1 0x14941db87eb089e 0x281c4454525854a)) (q (w 0x389417b454d8fea 0x14f22bbc15f02f2 0x1f9a2bcc4dd1c76 0x379c62d457b98be) (w 0x15ec66c8271140a 0x279c2a685770af2 0x9c4641844f0546 0x113e35c86e5011a))) (q (q (w 0x4400b801b093d 0x145224fc4df09ba 0x113c1db854d859a 0x1f9a2bbc2a50a4a) (w 0x165c37488e51486 0x1a5416685770fea 0xa94292844f076e 0x107620e8b068aef)) (q (w 0x320a2bbc57707bd 0xb3457c87ed02ba 0x16741db82a30076 0xedc2bb82a30076) (w 0x5761528525089e 0x113e24e811f0af1 0x107620e8109160d 0xf22292c10d15f9)))) (q (q (q (w 0xf262eb86bb026a 0xbc22bbca6b1501 0xb4c4e745798456 0x161e2e6878c8af7) (w 0xa8c01d8c4702b9 0x1f9418a87e682bb 0x165e6f18ba08b17 0x10b4210897d0e49)) (q (w 0xd84535838c8b3b 0x16d60088af086c3 0x2422dcc2d30ff1 0x24605e80b70432) (w 0x2de00d801708c1 0x167a05ec05f091d 0x2f202fc36300be 0x120471e40bd8d3e))) (q (q (w 0x38ba10cc61b0c3a 0x118614c81c30cb6 0x2da2dac0170b69 0xc122f4c4d909c2) (w 0x11bc52e84b50196 0x17b621680b68197 0x182e5948ae9106d 0x15fa14fc29f0075)) (q (w 0xcec1518da10016 0xca42d4815d05d6 0x7543fa42a3872a 0xbae21c84370f06) (w 0x36822bfc6971469 0x404239460d8656 0x40635984d90d16 0x1ae407c88c50119))))) (q (q (q (q (w 0x18f66058542811b 0x37ea320c82f06dd 0x1d4a1d1c4d90746 0x30bc37b8cf10bc6) (w 0x195435580db01c2 0x1b1436089470d86 0x286a2f1c27105ae 0xb5c2f186c107b6)) (q (w 0x19b61ab85248c93 0x123a341c3b31715 0xd5c02a46958222 0x165e66a859680ab) (w 0x311417b833313d9 0x324c5b489a68667 0x13b435484c5038e 0x146c36f469f89ea))) (q (q (w 0x21627b80848d4b 0x1dea355c7f10fc2 0x30445e446bb8002 0x179466f46c3859a) (w 0x1b161df816b16de 0x5ac2f2818116e9 0x232c1df86c5166a 0xec1668bc9090a)) (q (w 0x1e0c24c81290d52 0x10dc21e8b8b0fca 0x1fc43f085350866 0x5d40e587f90972) (w 0x72c3fc8c790fd6 0xffa0c0c7eb02ea 0x151411643bf8652 0x17542eb87ed0d1e)))) (q (q (q (w 0x1ae42dc82f2845b 0x2f7455287a087ff 0x31dc3fc84730cc2 0x16e4465448588a6) (w 0x1214362c4b70bcb 0x12162298c770ff2 0x121406c8c551211 0x1ae42dc448588be)) (q (w 0x2e2c26f8daa8df7 0x142437c470194b2 0x45621981148df3 0x1a3c2f88e1503f5) (w 0xb3426589f48e1f 0x1ce616689f48e4b 0x1fe41ffc16f07fd 0x2e2c3e28afc8e7f))) (q (q (w 0x37923a2c7bf0b22 0x14445c5475382e6 0x9f613e803a8ed7 0x18da0b6c0f302d9) (w 0x21723b8c611160a 0x25823bdc8a3000a 0x15ce67b88b90ae6 0xb1a3c2c6a90e4d)) (q (w 0x177c4d388eb09a6 0x1e1600183e50f0a 0x1e163c284f91165 0x1d2e63b874b10e9) (w 0x358c15d8295054d 0x72c26e88710aba 0x21d22aec0f303a6 0x19f42ae8789981e))))))))) (q (q (q (q (q (q (q (q (w 0x7c079874b0cce 0x126c1cd80f91286 0x13ec3d681750d36 0x248c3c4439b89f2) (w 0x157607981250066 0xe9c63b80d50165 0x137429a809f095e 0x20ac01d40b382ea)) (q (w 0x1e3c491816b01ea 0x2ca06ac4350786 0x3545b9839b0aba 0x14d43e6849b0932) (w 0x21c412a84e909ba 0x13ec3d681750396 0xb4c43a40b389f2 0x2cc27c88750d7e))) (q (q (w 0x3561698c128167 0xea1cdc10f1699 0xa5401d40f581ea 0x3ae075803a852b) (w 0xea078c0f10075 0xa4401d428f851e 0x1576346803a8523 0xea346c6930075)) (q (w 0x9ec01d46918d22 0xb6e16d803a84f7 0xea0d2c1a50075 0x6b401d41a98352) (w 0xa9e14082a6835b 0xb820d7c281035d 0xa3401d42e18502 0x1a4e536803a851b)))) (q (q (q (w 0xea35fca730075 0x2a8c01d474b927a 0x1e8e59c803a8f13 0xea3e4cc2d0075) (w 0x2b9c01d47d1989a 0x3a614080e88fb3 0xea1cbc3970075 0xa0468147db972e)) (q (w 0x1c86390803a8fbb 0x1fca3efc28117a5 0x36fc01d47f38502 0x56614081588ff7) (w 0xea3ffc28111ed 0x38f401d40ef81de 0x3e140800e9003 0xea0e6c1cd0075))) (q (q (w 0xa046dd441b8836 0x60e0c1803a9007 0xea31dc63b0075 0xe3c01d42dd85ba) (w 0x4a6094803a871f 0xea3a0c7410075 0x2bc01d407180e2 0xdce1b9803a815f)) (q (w 0xea0abc28102ad 0x33401d42df85be 0xee10c803a819b 0x216a10cc281077d) (w 0x2542140c86302ba 0x15842b286910316 0x20161f3851e877f 0x201e00b80111be1))))) (q (q (q (q (w 0x202600280010f55 0x14822f1c4cb0bc5 0x172c2f184ef0c92 0xb5c00184cb0d82) (w 0x15e62bc895a89df 0x172e3d580010f59 0x178e140800110d5 0x82a2f6c4210bd9)) (q (w 0x15aa105c35d0a5a 0x15a21c3c38714ca 0x11c433c80f31006 0x3cc4fc464988de) (w 0x344451a85ec9007 0x16be34285ae9017 0xec61d88629016d 0x10dc29a815f129d))) (q (q (w 0x325c44a480f8a0a 0x1f6c0808899101e 0x221422980c5146a 0x335428287d30e0a) (w 0x1f6e2808d3c8203 0x11cc065835f191d 0x1f4c08086610cd6 0x32e2298cd50a0a)) (q (w 0x16417e860719b5 0x11cc064877300b3 0xd5c07c8d110cc2 0x125421085b10962) (w 0x31e450b410188a6 0x323444c88c501f2 0x23e433083250836 0x32c1d842fd88a6)))) (q (q (q (w 0x40617e80cb8202 0x3241c580530641 0x1cc45a6835d1016 0x91c47c86610202) (w 0x114c065842d064a 0xd7c5d38bf080a7 0x3b400483068193 0x241d040cb9a1e)) (q (w 0x19840648d0f01da 0x10b4192845311f2 0x29dc00b40c9848e 0x28ba080c35f092a) (w 0x2fc448b85af022e 0x3140658321060a 0x3242b6870508a6 0x14c00480ed1a1e))) (q (q (w 0xc14087810080a7 0x24029866108de 0x3242298d0f01da 0x32e004830480a7) (w 0x198406284710656 0x324229805308e6 0x1c06784b4818b 0x12c4062801b0a0a)) (q (w 0x14c23986610cc6 0x34a2003c4530192 0x42424a40538d52 0x1c26d84d50036) (w 0xe2c02b802e818b 0x164190402f88da 0x7bc01784750656 0x1f1424a850901f2)))))) (q (q (q (q (q (w 0x114c00480b70bda 0x31400384db09aa 0xbc46983a680af 0x241ab81ef08a6) (w 0x314003850906ee 0x1afa017c057086e 0xc1435486c105ae 0x5c0fe80111826)) (q (w 0x135426d80c5005e 0x1e00384b709ba 0xbe26b84df0f89 0x23f445984c10309) (w 0x134c46540579196 0x1f9a02bc2d300ae 0xf7c43182a518e2 0xcc414b405990c6))) (q (q (w 0x3160de8841068a 0x1cdc68a8ca90a25 0x1b2459d40c9800e 0x40608d848e819f) (w 0x45e52c82630a79 0xc9c2f985a50ac1 0x7be25b8a90830b 0x7f60de895b07bd)) (q (w 0x21cc3f4815d10d6 0x2dfa123c873054a 0xa94439426388ae 0xb3409889ce85fb) (w 0x180a098c4c50e72 0x5843d643258d96 0xe7c2148090864f 0x13413c81048123)))) (q (q (q (w 0x6f458e8297053a 0xcc639786690e26 0x6ac2b482270081 0x1fa44a486ba8083) (w 0x226432d8a4a8357 0x62c6a1828503fe 0x144b086030ad2 0x7fe347845f0a92)) (q (w 0xb2c0ff8d6310e1 0x6ae25b81ab096e 0x12dc0ffc9491155 0x1ff45728880844f) (w 0x6ac3fb88a7044e 0xcfc2d2844506e2 0x19e4020870d073e 0xd6c25783070d1e))) (q (q (w 0xe2c1c885a90b26 0xe5419d818d0652 0xa520d5c00908a6 0x6ac0d680ef064a) (w 0x12bc183870d0082 0x19f4347839f06b6 0xe442d2838b0cf2 0xca41ca80090676)) (q (w 0x49405280ae8083 0x16d43e480f509c2 0x1041b7806108aa 0xe2c1c8859308a6) (w 0xe54004833b0652 0xe442d482a68083 0x104004833b0652 0x2202020c18d072a))))) (q (q (q (q (w 0x1392057c8ab0e4a 0xfb400841ab878a 0x1042ce81aa844f 0xa161ca84550012) (w 0xa1c40d865b0371 0x21ec16b81b9953e 0xb5e3f5887910fe 0xb5a122c2451a09)) (q (w 0x12ec6d143258e4a 0x6e412282c318ea 0x22644418a9f1162 0x228c43a88a90ff2) (w 0x16942c98043064a 0x1c3410c830901b2 0x111400182851a1e 0x1042ce840308a6))) (q (q (w 0x6e61ca84550012 0xe341e383ed0b69 0xca434785ad11de 0x2419d84550cf2) (w 0x89a10cc041072a 0x19e41c680e90bd6 0xf1c324836481d3 0x19d434785b50bd2)) (q (w 0x95c3c7422788aa 0x95c3cd424590e2 0x95e3fb88a7112e 0x141ce82450fd1) (w 0x10942298257048b 0x16a42d28593044e 0xcec19481b901d2 0x115400480410806)))) (q (q (q (w 0x95a074c219072a 0x140d541b98806 0x21ac0b38870844f 0x164c0dc82270fd2) (w 0x108c21283ed071a 0x3d41e282a30b6a 0x167410c80e90f92 0x1154229833b0082)) (q (w 0x1061ca83290012 0xf1422182451681 0x1c9443a40e98806 0x106469541b990ce) (w 0x86639288a90f3a 0x864113c2d71105 0x3a41c5835b0bd2 0x2da074c043096e))) (q (q (w 0x1f0c26d897d15c2 0xc8403c8b290652 0x1a3c02082d9072a 0x9162128ae08433) (w 0x148c27987250f79 0xd2142c15f02e6 0xf4201ac38b00ba 0x13cc39287bd0216)) (q (w 0x6ac29084a50952 0x89c14280350806 0x3a412285e90372 0x10c25b80d90006) (w 0x164c383403580f2 0x17a425281aa81d3 0xd7c02a848f0716 0xd40dcc079021e))))))) (q (q (q (q (q (q (w 0x7ac4c080b4806b 0x55417482b904ba 0x129c33d82e1023e 0x110c2e184a50952) (w 0x6ac030806300ba 0x6341c68b41078a 0x2401a85ad0622 0x1e40748c730d26)) (q (w 0xe5419082190372 0x104594868f05b2 0x328445540358652 0xc4415288a7112e) (w 0x6e403c80e90b5a 0xb641ca83210432 0xca40208b290d1e 0x2f8c455405d806a))) (q (q (w 0x18e6db80619102 0x3640318483015d 0xe0c1f685e90c62 0xca410c8c730d26) (w 0x10459483c5006a 0x2be2f480ae80c7 0x16a4057842504ad 0x1a4c2018063071a)) (q (w 0x1e40748c7301b2 0xe541908219006a 0x104594868f05b2 0x18202ec05d0652) (w 0xe2c2d4835b0bd2 0x86401a805d0722 0x1a4c1ca832100f2 0x2ca434782d90652)))) (q (q (q (w 0x1e418340358082 0x301a02ec3910712 0x186293815f0c82 0xd7c03087390b91) (w 0xe3425284a909b2 0x152403c801701d2 0x31cc06c845f06e2 0x2ca41e28403096e)) (q (w 0x169402e84230876 0x241ca868f05b2 0xca40208693006a 0x139404387f280c3) (w 0xc1c1d6830b071a 0x1741e2843700c2 0x2ca416c80350b4a 0x241ca80410d26))) (q (q (w 0xe9201ac3290d1e 0x11542da404189ba 0x25043dd405d88ae 0x18e24287f880c3) (w 0x12143fc82a70fa1 0x292435d40798d36 0x1e843628430815f 0x1fa435d8005015e)) (q (w 0xab2057c17900f2 0x1e43f480050b72 0x602057c0af0f06 0x22b43d080af0a32) (w 0x1e43f480050b72 0x13a463e87ee816b 0x1bac4aa8533045a 0x1bec25c80050d36))))) (q (q (q (q (w 0x1aec05780b50fea 0x1aec17580790fd2 0x33ea074c0790fd2 0xdd41be83410046) (w 0x1a3c02e846f061a 0x9d43c187ed086a 0x75426984c10bae 0x27d41d5828b050e)) (q (w 0x1bec45080f50086 0x12e43f087f101b2 0x1a3c3f640438806 0x174094847317ae) (w 0x11c418683c3016e 0x2bc3fa84b90086 0x3a43f286bb016a 0x93a021c0790fd2))) (q (q (w 0x2bc25c869b02f2 0x7543c180050086 0x1fd403c87e90d76 0x305c35d4043816a) (w 0x1daa02ec0430fd6 0xffc3f540798a1e 0x2143d040af8086 0xcfc19987ee816b)) (q (w 0xadc292874f0d32 0xe5c1868dff1762 0x2bc3fc84530d7e 0x4340b78acb1c92) (w 0x1f943f880850f42 0x1fa43f080430fd6 0x1fac0b789db00ba 0x19b46ff40e98086)))) (q (q (q (w 0x1fa407480af0ff2 0x1f843f880b500ba 0x1faa05ac0430fd6 0x2282021c0430d56) (w 0x10c3d0807915ea 0x3a457480b50552 0x1fa422980af0ff2 0x37fc31e404380ba)) (q (w 0x124c28881130222 0x1fdc34b8453095a 0x2bb43f7405d8086 0x268436640af82ba) (w 0x1fb405787f50dc6 0x37fc2378e15079a 0x13a4287851100f2 0x17419f84530d0a))) (q (q (w 0x124202ec0430fee 0x1a5c229805d011a 0xf7a02ec0430fee 0x1fdc02e87a1057a) (w 0x228409940798086 0x23602187f708a6 0x23604680790fd5 0x1c3fa8be90fd5)) (q (w 0x1e840ae87ef0912 0x10c3fb869700ba 0x1fbc48d87f480bb 0x23464384e902ba) (w 0x10c3fb84530d2e 0x1fac08f8700815f 0x168c3798b7f00f2 0x1a1405786e311c6)))))) (q (q (q (q (q (w 0x2c02187f708a6 0x1faa02ec05d011a 0x17602e873f00c6 0x1fdc0ae8ca10fdd) (w 0x1ba461240638086 0x14ea03cc0430fee 0x1e425c842702ea 0x1fdc03187f50dd2)) (q (w 0x137461240638086 0x1fdc03187a50dca 0x276c37840638086 0x1e602187f702be) (w 0x1fe402e8a490fd1 0x1fdc03c85370dca 0x1e603187a10086 0x1e426e8a490ff1))) (q (q (w 0x1743f480630f42 0x5bc4ed83de80c7 0x10c3fb80630fd6 0x57448d87ee80c7) (w 0x10c3fb806309d2 0xfbc1fd864680f3 0x168c2f886211bfe 0x1e43fa86e300c6)) (q (w 0x4ca046c0430fee 0x311c3f581cb023e 0x194244866f07be 0x1fa403c87f5011a) (w 0x10e02187f700ba 0x10c3fc8c7900c5 0x9441ac86348087 0x10c5e587e680bb)))) (q (q (q (w 0xaec505870080c7 0x1fac373871903f2 0x43fc87e900c6 0x1e602187e71166) (w 0x1d12046c91b0fea 0x1b9c29c40af821a 0xd8c341872c816b 0x714358858d0e46)) (q (w 0x1abc303860f036a 0x1b844b680f90096 0x1fac45f8b370dbe 0x15143f087f100c6) (w 0x1e43fa836b0d32 0x18e04687ef0086 0x19dc2f68577173d 0x1a642c9854519aa))) (q (q (w 0x4c5cf407986ba 0xc5c22140138d32 0xb941f881910062 0xc61968ba1071a) (w 0x150c1b080730aed 0x164c2a280130062 0x1e41ae8b3b0d32 0x151422c8bde8027)) (q (w 0x1e43f5835d0b26 0x1fe2009c0630026 0x1fd2018c60711fa 0x1d0418680739396) (w 0x1a444d385d50ac2 0xc42c1833f0262 0x4c3f286990a8a 0x10c3f387f9098a))))) (q (q (q (q (w 0x83467a85e68063 0xecc3958ac50ed2 0x15842b1803f066e 0x58a03cc5490baa) (w 0x1d1c186856d08f6 0xfc19b83b30e5a 0x1fd42f88561055e 0x1ae427680790ab6)) (q (w 0x1f9402187f10fc2 0xc434485450026 0x1b72046c06309ea 0x23428d84630caa) (w 0x1fd42f88561061a 0x13b427a80790ab6 0x1f9403187e10fe2 0x1a2435c80430fce))) (q (q (w 0x151400980310c0e 0x3943a0807280f3 0x158418684c708d6 0x15142c1833f0d12) (w 0x1f9434c803100f2 0x1ce02187e70026 0x2362fe819d1715 0x16141b181b500e6)) (q (w 0xc434480790b06 0x232018c6990a8a 0x2012039c6990a8a 0x1fe40e388fd148a) (w 0x18c3f087f100e6 0x4c3f285d508f6 0x1e60a480430fce 0x1e84039807b0ff1)))) (q (q (q (w 0x6d43f087f100f2 0x10c3f380130fca 0xd8c19f85850062 0x1ce34c85450b06) (w 0xde420b80671c69 0x8cc11c87f506ea 0x34643f281cf0526 0x37ac2c1833f0b0a)) (q (w 0x158c1868039007e 0x10c00980730ac2 0x1ce34c85450b06 0x1a4434488cf0ff1) (w 0x10c3f3807300f3 0x10c03c87e680e7 0x23602183ba80f3 0x1f7a074c1590e31))) (q (q (w 0x100c0fa86330baa 0x5e43b785350c4a 0x3a43fa8a630f06 0x18c274808d0ff2) (w 0x1fac00987e50a8a 0x1e403986070062 0x33f4358818280f3 0x17c1b48cdb01f2)) (q (w 0x1a642a287bf017a 0x4c03184e90c0e 0x1e403980310fd6 0x1fe443780728063) (w 0x18ac1bd40318062 0x26cc6c2840f008e 0x60c20e405f82a2 0xd8c02f87f90686)))))))) (q (q (q (q (q (q (w 0x9dc0da858d067e 0x181c1f3869104de 0x22f414c829d0e4e 0x1fc407c8cdb118a) (w 0x18c27487e10f7e 0x1fd434c85450ada 0x4c3f280310b1e 0x3da009c0430fce)) (q (w 0x1fc43f584ed09ea 0x17e3fa80630fc2 0x2c1c35883630305 0x13a43df805f091e) (w 0x163c34c854500c6 0x1fe462f80130062 0x7da009c0430fce 0x1fd400986b90b72))) (q (q (w 0x58a009c0310b1e 0xd2403740318e8e 0x2acc1ba80210156 0xc3c39a870308d6) (w 0x83466786fd0986 0x13d42ad8cf50bbe 0x1f843f8841309da 0x1fbc30480430fce)) (q (w 0x105c4ba878280bf 0x83431b806f8806 0x112c00c40738c12 0x118c1be83750042) (w 0x2f14187840d08d6 0x1cc39783e90bde 0x13a43f087f10bbe 0x245200cc0430fce)))) (q (q (q (w 0x64319840d02f6 0x1fac30487e10fe2 0x86274806e8033 0x64037c4a10db9) (w 0x1524031805f0c12 0x17ba00cc0130fde 0x18cc10685d5077e 0x35cc186865b0a7e)) (q (w 0xe4c6c38b27080e 0x18c2a485bf0032 0x1fbc304862906e2 0xa241b640198026) (w 0x157a039c6970afe 0xef203cc7ef07c2 0x5dc24c85350ede 0x11ec27487a10a06))) (q (q (w 0x3774299408d8fd6 0x1fe41d986e5031e 0x23427d85df122a 0x1e0c10686fd0ec6) (w 0x1fc453186370c66 0x2363f584e90fc2 0x2343c1840312e9 0x1fac00c807914c6)) (q (w 0x18c274854900be 0x6600987ef0c12 0x2f6202fc8af0fdd 0x104c03cc771199a) (w 0x1e2046c7ef0c12 0x843f540798c12 0x4c02f8019011a 0x17c00c807900c6))))) (q (q (q (q (w 0x351a00cc0130fde 0x1a242f886d50456 0x1b743fc86a717b2 0x185400c87f511fa) (w 0x69a010c0130fde 0xdd202fc6dd0d4e 0xbca046c30f0816 0x24540b780ab829e)) (q (w 0x43424b833f011a 0x1f9c27487e10fe2 0x1e8427a84ed0086 0x2f633a866b09ee) (w 0x9dc1918571052d 0x2345c78713017a 0x19d40868497067e 0x13a43f087f10cd6))) (q (q (w 0x10c3f387ef08f6 0x69c36c84f70f42 0x394139405f80be 0x8402f8062811b) (w 0x1fd42f886890026 0x197435040218032 0x1a8a02fc0e513b2 0x19d424685330eee)) (q (w 0x1b9c65886c70d66 0x13a42f880210fd6 0x643fa837100c6 0x13442f240198026) (w 0x2f602187e70043 0x6600c80e98ff2 0x11445b3813b0e69 0x1a7c4d383490426)))) (q (q (q (w 0x13b427a84c51926 0x1ae405e41118d52 0x19cc0c280ae817b 0x1f942f886d50cd6) (w 0x2f43fc86890032 0x19d42dd848c815f 0x44e3fa86d50cd6 0x157c3a38bbb17b1)) (q (w 0x5ec1ee86fd0dba 0x44c2ea86330e52 0x11ec27487f116ba 0x44e3fa86090576) (w 0x1bf4329874702b5 0x2f62099cb5d0dba 0x44a0a7cb050456 0x6403182bb015e))) (q (q (w 0x1fe434480130fde 0x4ca057c7a1017a 0x44e304847b0fe2 0x35cc3f582031c49) (w 0x1e843f2811309ea 0xf746bf8d728227 0x118c014846482a3 0x2e3c1ea87430cb2)) (q (w 0x280a014c6090a36 0x100c01487eb023a 0x1fc42f0820d0c6e 0x5443d0847b0fc2) (w 0x5ec02187e70c12 0xee40378ac48053 0x1e40a783dd149a 0x1f8430480290226)))))) (q (q (q (q (w 0x1be3738c3c8053 0x1fac200851d05e5 0x2bc01487f500de 0x1fbc03184e90a92) (w 0x1f9c00c87e50026 0xa605e87f90086 0x4cc03c8dd10e51 0x1bc3fa860900ba)) (q (w 0x13dc27d85010fd6 0x1fc405e87f90052 0x18c27485490fc2 0x1f9400987ef08f6) (w 0x10c3f383670032 0x5741d480728027 0x1f9c62f83de8033 0x345c00940298086))) (q (q (w 0x1b9c2af87f480bb 0x1e0c10e82b5067e 0xbcc0b0816b0f42 0x10c3f380010fd2) (w 0x1e82031cb8b0fde 0x1fa41b1821d115a 0x2e2c02187e70002 0x1743fc84df09ae)) (q (w 0x282c031406f8026 0x4c26f84d700de 0x1232031c05d0ff2 0x1934335867507ee) (w 0x9643fa845d0be2 0x5e43c182f70482 0x2e2c284815f0a62 0x1fa400984df09ae)))) (q (w 0x1be02187e70002 0x1fd43c18e2503e5 0x2e2c0378701056a 0x1fa400984df09ae) (w 0x1be02187e70002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,712789),(1,67),(2,139102516093015),(3,123709488275657),(4,163),(6,69823915677937124003561619),(7,9150490372056036835381),(8,119860593524869),(9,125908846706728),(10,387356300755058709),(11,119860593524871),(12,1121520016971981000),(13,119860593524883),(14,657604719426961424),(16,1134999473463402536),(18,50583239294995),(20,16711483432),(22,7674638256168252850309),(23,76472860120872193237770402),(24,118478493845378249523798084),(26,15369674953),(28,116561655931021),(29,5192923329041305246853456080830516),(30,42540427918934617280863643072231448738),(32,9335047914476721348704),(33,14295564328),(40,1008923970584100949),(41,37782732234546205333749791),(42,968387732828618887),(43,37782843036624332083707934),(44,116556286451796),(45,76473450493253093336817872),(46,125905356693544),(47,9445872508951534936117),(48,136350046027863),(49,1031448021000749096),(50,9335079439123485098071),(55,77380587539285586558124072),(56,16912449588),(58,8560329696077853892743),(61,4612163446722032844831),(66,58280626372639),(68,9335065932723589333078),(69,77380144830929266333835356),(70,50583239622709),(72,68009715026025071334457476),(73,1031448024156020871),(75,68727664648261),(76,262474119663534943666920865832),(78,1108007568553976006),(79,123708950962311),(80,80273342496881),(82,1319037),(83,9187478468785342161058),(84,5704925252),(85,368672),(86,7181492262),(88,168798665274064749386115536409833501171778),(89,68009973519119686224797737),(90,76473450434700800018743456),(91,131956026753228),(92,68009715098090362155139208),(95,7382818857),(98,7822320263809011974185),(100,9335137992516717682876),(101,108311694327940),(102,1085494519158644788),(103,8855477612803018834121),(104,1085494519158989007),(105,1139536064412590180),(106,1135026966690889789),(107,1040453574143393942),(115,1035942826683719814),(116,16912810024),(117,10000425012),(119,8707894651364685422644),(120,10000310324),(122,14295408692),(123,4169441595551214321730),(128,122060220711073),(136,20771459326489341359350878527159869506),(138,1139543211977195725),(139,5192923331156999191128259740041336),(145,454915245585637449),(147,2231327530823468051520078316159020),(148,123709756710964),(149,12684894256),(150,1098995421161300116),(151,9445746392767196111008),(152,8560320643241886785589),(154,64380760693730304969900069),(156,436900846203641888),(162,118207567241319),(163,1450016),(165,563011533186842690),(171,9150305718973622263861),(173,98531513046213137300832328),(174,2040039),(177,98531217821736868141146180),(179,7584145449),(180,9335133488917090312326),(182,123709353992325),(184,2211045120614873819911350741155844),(190,144296340689158281091032394228289358675972),(191,4612185974616713928748),(193,76473007717344430653481012),(195,5704810549),(196,9445746393866707402911),(199,1139547610023682263),(203,127008023134343),(204,563012082942648386),(207,9445746396066267529375),(208,722987208006830026910370938884),(209,3984951630217771253780),(210,125905424130100),(212,125905692565556),(214,125905155432500),(215,774711505958502453),(216,138555176222760),(217,761904),(221,55529364168745),(223,1787976885251268612),(224,60480052568111),(225,477405752508727300),(228,138549069316183),(229,1139543211977121952),(230,574474001812025959853633642548),(231,95668787273862),(232,393237),(235,138552828133500),(236,9445746396066402181280),(242,262468981064588178354757353476),(243,3800421136337113251856),(244,9003096602489420095689),(246,62129319895063),(247,1153045206041075745),(248,18611342099260499994968271632409772081),(251,8389533756),(252,1153060607929049303),(253,9003096605238333579460),(254,16710950953),(255,1135043453593026613),(256,1139542655241158743),(257,8302025743298309906577),(258,549492486155345988),(259,102266259734690),(260,1450015),(261,8855477605105967636676),(266,436895898602676297),(267,16107003945),(269,72845455396146612939251857),(270,123709488152735),(273,8523395679379462021252),(274,925713),(282,5839044630),(286,1153060607123661005),(287,62129320009773),(291,14362280022),(294,8032114009534794968867087099314217),(304,1085469776657268881),(305,73752887671166672938623108),(307,1121528813736173783),(310,6912925703),(317,12550823988),(318,12013690932),(319,558512880086581315),(320,116556286443604),(326,12684927028),(327,12684795956),(328,11074183220),(330,9002857882567748780084),(333,9076798001586788524070),(335,1384500),(336,76171329655755785862004884),(339,16644374581),(340,1139531666433941652),(341,4094124054),(343,1139543212379906212),(344,1548319),(345,936859236700815505),(346,9445746393866841620625),(347,1108003719927685270),(350,6509994015),(354,68727060684848),(355,2535581006945192283979031268245550),(356,1040453574143418566),(362,8389042221),(365,139100906020916),(366,9335083923479846879284),(367,1013427027905683508),(369,118210788466791),(371,436901396831920160),(375,62126433837088),(378,1080932088410931287),(381,80273342496835),(382,117659086553174),(383,1548449),(384,72846562295392469364818062),(385,122060219932713),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(393,8389607469),(398,4612190479866615316540),(399,56631425908743),(400,131951194325124),(403,117658348077089),(408,18611443550924110667645999363486195742),(412,1026932878649892996),(413,950370033166598281),(414,1026937276964839556),(419,30226355521101270649995270),(421,17614137141258814962995468465370136602),(422,77380144799410672321093833),(423,216195324652363781),(424,12027664488512367419398),(425,10231693532856356373797317654455755193091497492520),(426,1085494517279514710),(441,963852242866847796),(443,122060220784775),(447,954843394345042007),(448,1153054010859290769),(450,963863238788849750),(451,67294317402788548294547841876412743684),(455,9335083949869669654580),(459,120960709206068),(460,126458200227942),(461,1040449725718405255),(462,1139537163924217958),(464,923326993851793540),(465,77380587606847829990662357),(466,1139533865389334624),(467,932334193106534532),(470,986377388634980484),(471,68727664844845),(474,1098995421160743045),(475,138555176222816),(480,4169419074803425943564),(484,7858979576872180686908),(485,1153060606586691772),(487,71335183677961896652873934),(489,1085493419378811013),(495,2039860),(498,62128246087753),(501,1121517267924459716),(505,76473561187226685007274180),(506,8388943889),(508,74356870735914802328141919),(516,136353804877944),(520,2150187988283678258519415934222375),(522,486444291267928137),(525,990909030104334388),(526,8855477608954727776388),(535,8892375595753301155976),(543,68726322380853),(547,626470506366910834173971660960),(550,9150598491986426708088),(551,633901773859764864021004198088),(552,32039928803546089866297350),(558,9445872513900143747260),(560,3911164647323916902422),(563,76472970706735201910448158),(571,9445818463005818880122),(572,9445872506202152935572),(576,1139534415615606868),(577,17249042681),(579,1139532216055480416),(581,9445854497302610878665),(583,122060220711062),(586,1013428127551529110),(590,9335174029560744943764),(591,9335065932723857768561),(593,50583642497050),(597,74357203016031898994720918),(600,9076811512392852299977),(601,9445872513900143747292),(606,2535563671855448907461402672087084),(614,454914145604149284),(625,1548385),(627,1024053),(629,62569327548896197049720968),(631,563003285574164520),(639,69822882403525879189782660),(650,4026966057),(655,2150173131189928875084353894891550),(658,118211393142943),(660,76473782561672966145056988),(662,936859236700815493),(663,1024113),(673,756685010740740136),(675,905310946343420049),(677,73753072138612911082086548),(678,8389042217),(681,116558836457556),(682,515045625780947561594479698065),(683,486445391383535689),(684,123154966773801),(686,16980549684),(687,7584145478),(690,1062977070777794724),(693,1823994134176776196),(697,463924094242054183),(698,34156065568772144920764464),(699,74357498236005668173193351),(700,4026966063),(701,68725986992196),(702,56631359103017),(704,454910297112125460),(707,954842292349993001),(709,7822320299544079278120),(712,1108005919286091926),(715,70126220946838673094656133),(719,131406069620886),(725,626471413245770012429454573768),(732,138549739888680),(741,117661972545566),(742,6509895697),(743,414377899861377029),(744,9445818456958840709280),(745,604181237950562666751932489876),(751,309519165997544756919495245870),(753,1035945576267448422),(758,1080987620258488521),(767,2474706541639984282934696663859250),(768,981902380739707084),(770,633901471333153050184327495884),(773,5192923331761572848956760110285001),(774,574473699359210129509103747205),(779,168798499181412505082844711637523584532538),(780,34156065519223753128034336),(785,131957436235982),(787,131407076245678),(790,9335174023513430990996),(797,574474002144062851230515363892),(799,8781690632659889864870),(801,6912925737),(802,135254360244371),(818,77380587638373577205080233),(820,33854018585804027250196524),(822,118211393167519),(831,6510313503),(835,968384431474770065),(838,16443416628),(840,16443547700),(841,117112082825268),(842,999917328065093779),(846,123160269267102),(849,8486484173537817460935),(850,67076719616081),(856,1108009218089869462),(859,74357940935341591244529842),(863,118211795779636),(865,68726724927524),(868,8855513641600037798089),(873,8892357587952733921380),(875,8389402655),(890,1769950938648330244),(891,1787965337157812228),(892,9187564039927376830671),(895,1842008532686258180),(896,5192923329040788679467099902705704),(900,9445872508951535780027),(901,626473226745130295438434869281),(903,76473450461726245939486926),(906,25994340317128732167946244),(907,3350807),(908,9335137994716412084412),(909,3219749),(910,69219231389185426411004063),(912,1040457421158686772),(915,8188207151),(918,14499618272979467206722),(919,1783483730447679532),(921,1819512527466643500),(922,436895898267099168),(923,9335137998564702724284),(926,1139547611097391305),(928,596759038729724023150615363636),(932,335889),(933,1139514621251829812),(935,14942340130748496445506),(936,3318097),(937,716154814057291909),(938,80273342496875),(939,1026900988382969956),(940,900800198816596040),(941,2751717393),(942,16846086294),(943,954843394345042004),(944,1134987379439861884),(946,1139537157682937943),(947,963850593599782998),(953,1035908187637710950),(954,9445872497405590012092),(956,1008886589873487968),(957,558512881428783188),(958,9999654962),(960,69218862368687170989236274),(962,4612194973018936000553),(963,609134207402548785087855706262),(964,8117526748222268145716),(971,14831853662),(975,532376483951850966704941203551),(977,134698496589876),(978,138555177050236),(979,711649014467035166),(987,1153060607929049247),(992,1153045214430625941),(994,8043748802220925706402),(995,454900949786730537),(999,1031448024021835924),(1000,1139534415213010996),(1002,8389533797),(1003,262463237744571776383680921604),(1004,81922609545268),(1005,2292182186670085202809613120290847),(1006,12685008949),(1009,1085494518890438791),(1021,8560320698774203703348),(1023,1139537705760907317),(1024,77380587593326032367927348),(1025,125908847075461),(1026,2251609938311388875172779078991902),(1027,981897982155931678),(1028,1139497575264215070),(1030,9335137992516583399625),(1035,3911007010341976834054),(1039,8560329699926614810769),(1041,1117012568181407864),(1043,1639378441399312433),(1049,1153045214430683343),(1053,1116972980930379896),(1062,9335137992517053128864),(1097,9335137994716411928752),(1102,8389492795),(1106,55528894382125),(1110,491551),(1113,1024094),(1116,770131),(1119,770070),(1121,62129319895113),(1122,434198),(1123,5838905375),(1125,8389361724),(1126,954846142989500446),(1132,8744711522236567945300),(1137,1139547611097530583),(1138,1153058410315186389),(1144,1040449725517078678),(1145,8389509214),(1150,1024110),(1155,9445818456959310438560),(1157,1116974629257904180),(1158,9445872508951536042172),(1159,139104663568468),(1162,262470492037476332793191841836),(1164,117653515960360),(1165,7584145502),(1166,1044947826982305928),(1167,9445872508950931939516),(1169,1139534415078654100),(1175,770099),(1177,77380587633871626576699580),(1184,712735),(1185,83021986971678),(1186,1040445326731427912),(1187,4026966036),(1188,8389361717),(1190,7583637536),(1193,8389042212),(1194,8389492796),(1195,9335178535360133562461),(1196,136903425425460),(1197,434214),(1206,770086),(1207,1450044),(1208,6509953055),(1210,1013431976714698897),(1213,4026966052),(1219,12683968544),(1220,9335097462319832735908),(1223,463926291520200745),(1224,8191138083033805144206),(1226,486444291267928132),(1229,1024048),(1232,2056286),(1234,8302025738900263403679),(1235,8389492828),(1244,454914145604223049),(1245,76473819383094721889534152),(1246,454910296508121096),(1250,81919790981188),(1251,22542538678277),(1261,434208),(1265,53332622876704),(1269,1098995421160382485),(1270,222108462850094),(1273,1108003719927218271),(1275,26391030702085),(1278,1024032),(1279,7584096297),(1284,1098996520874180756),(1285,1318972),(1287,62871669684270893737582734),(1298,9150598490336890331256),(1300,9445818460256972906672),(1301,72845455265533977341075592),(1303,5030607103040759198264794079887496),(1307,454910296507842580),(1313,8389304380),(1315,60480052314153),(1316,8389320735),(1322,1153045213624926303),(1323,9445746393866908729503),(1324,9445818456958974943392),(1326,1098999269653364869),(1329,62129789542417),(1331,1080990368634101844),(1338,9445872500153832145056),(1341,8781690636508180562086),(1346,1024085),(1349,9335151509363249086587),(1350,7583563793),(1351,9445872500154369015956),(1355,138553900974141),(1358,1153058409375523029),(1360,9445818456959444811983),(1362,1024031),(1363,434207),(1366,563012082606710825),(1372,794715),(1375,62128715866161),(1379,712723),(1380,53332421550148),(1381,6510305312),(1387,1826938),(1390,56631627399209),(1397,74961333834901890245099640),(1398,62129320009798),(1399,1007654),(1401,508960089911697440),(1408,68727060865116),(1409,56631627382820),(1411,8523395679379461947524),(1413,107),(1414,307042983687519092713074475052),(1416,307042983687532610109160570929),(1417,401455),(1418,27491079364645),(1419,37480832969660160073408558),(1422,6912786473),(1423,68725651120160),(1424,56631425687559),(1425,56631627210784),(1429,59380540940356),(1434,770107),(1435,7584071727),(1437,1071983720276877513),(1441,76473782561666368001384636),(1442,130298906443812),(1443,53332488224799),(1444,1026940575633997924),(1447,122060220710935),(1451,1108007568553697430),(1452,55531042119757),(1453,7181475908),(1454,901179),(1456,9150634525732254580777),(1457,62129655382057),(1459,2271899778577775274351287710793772),(1461,116557896908833),(1462,12064648055249806393410),(1463,8389091360),(1464,1819512527466668073),(1465,981902380337037398),(1467,50583642480708),(1468,1135043453593067613),(1469,8560329699926614810760),(1470,62129789599785),(1471,73752887671172173986431108),(1474,393247),(1477,981897982156013608),(1478,14942340134597927993410),(1485,1040453574143320214),(1488,1044949476249747589),(1499,222108462686240),(1502,6912622639),(1507,88255311515560969450618884),(1509,6510329941),(1510,515044718053547161498277707908),(1512,1153045213558153375),(1514,1153045214430617760),(1517,127008023060627),(1520,130298906689604),(1521,8389402677),(1532,454917444139032612),(1535,77380144848953015792959657),(1536,454914145604149268),(1537,9445818456959444656288),(1538,4612235519709502054470),(1540,15089819494550180372486),(1547,8389402711),(1551,1024097),(1553,3557179412),(1555,9335137992517052792977),(1556,6510272597),(1561,14832083004),(1562,1139543211977121937),(1564,76473450434699699634307231),(1565,9076883578784056991945),(1567,8892344050210917433480),(1569,70126220951342272520454278),(1570,794684),(1571,794677),(1572,1548320),(1576,59847953106111429574983815),(1578,8389042196),(1580,761877),(1581,434196),(1583,696373),(1584,1031442526463664276),(1592,6912647209),(1595,1139534415078768788),(1596,1826941),(1597,1220661),(1604,32988905938981),(1606,1139528917520589001),(1609,563017030140862524),(1610,999917328669073543),(1614,9335137996365679403184),(1616,8389533799),(1618,1153054010859307153),(1621,1139534415213011092),(1626,1013426475196121141),(1628,4094124070),(1629,6912614447),(1631,495452590638293065),(1632,477434892654231593),(1634,563017029335531597),(1637,981897982155816976),(1642,1040455223679312073),(1645,901142),(1651,252559716987521837668862312452),(1657,7382687823),(1660,1008926177124515936),(1674,1139534415213011077),(1677,486445391383273513),(1681,508963389520404553),(1683,1035947774888738918),(1688,56628070391816),(1690,247607957346947703477079523334),(1692,1013431975908999293),(1694,279807395833728110513388732462),(1695,9999712309),(1704,56631157776457),(1706,25994340321632332130861060),(1711,1826854),(1713,7583793193),(1714,67077122302031),(1716,262463237744567271133242507268),(1718,454917444138770437),(1719,68727060930641),(1721,62128782958640),(1725,8892235975917911220360),(1731,52232104517700),(1737,123154966773793),(1748,2292187139941215088357867306467372),(1752,653656521952603979257793789956),(1767,512560070679870683213390626860),(1772,153825243944818340661019213899207897399302),(1780,127558851764311),(1782,9445872500154771439775),(1785,1153060608063275196),(1786,1237045),(1798,507587455961990950708201242668),(1801,40134926172177),(1802,1031444175731146949),(1804,1031441426817859781),(1805,71939609662745419927773329),(1807,7674732831760427630725),(1808,77380587593335930254500013),(1823,77380587629366377950486741),(1828,53331481927712),(1829,3154452512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692196 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc30381b514f5 0x3e41718cdb053a 0x1f9c00087e9091e 0x157c3f740738086) (w 0x1fd4039833f06c6 0x18c15d806f0dce 0x137c26b8b8b0a12 0x43f4805d0ff2)) (q (w 0x17600980430fce 0x12e4ad804b1189 0x1743f5816f0e69 0x18e02187e70fca) (w 0x1be17b8b1313d9 0x5bc5e58c45171a 0x1fac3f087f100c6 0x17602187e700ba))) (q (q (w 0xb3c15f8b1306a5 0x1fc462280f705ee 0x278c27a8acb0fc2 0x18e0b780430fce) (w 0x12dc0b780738a4e 0x1e602e83710026 0x1f9a057c9c50529 0x4a05ec0430002)) (q (w 0x3de2dc87f91866 0x4242a1832d0a59 0xbc5c58421092a 0x4c3df84df09ae) (w 0x1fa403c87eb0126 0x4e07b805d017a 0x1b6a018c72d0061 0x34f43578b770936)))) (q (q (q (w 0x2d7431986370492 0x2f1c06f86fe80bb 0x2fe42a7802302e2 0x1d342c1871b0a7e) (w 0x1fbc0b186990e8e 0xcfc02e86070c12 0x1fc41be83750092 0x11ec02187e70fc2)) (q (w 0x1b52024c0130fda 0x176353865317c2 0x130c10286a50061 0x155c2a784150ca6) (w 0x7e438040319592 0xdf41ed89bc80f3 0x1d744998b8a81ef 0x2f43f481f9092a))) (q (q (w 0x276c15d855d0236 0x1fa403c815f05e6 0x843fc4113817a 0x10c3f381130043) (w 0x316458b81a28227 0x12dc26788010452 0x1d74367411d8c52 0x47420a85d50236)) (q (w 0xbcc5c282bb057e 0x1e40af81750f42 0x2a143fc81870aba 0x1efc08987e50b16) (w 0x10c3f380130fda 0x2c3203cc0bd0fd2 0x13345648211183e 0x105429384050816))))) (q (q (q (q (w 0x1fb43f087e50b16 0x10c3f384c70026 0x131c039411382de 0x5bc02187e700e7) (w 0x1fac314811306e2 0x1b9c010407980f2 0x8603c80430fce 0x44c1b8816f00e5)) (q (w 0x1f9c01087eb0c52 0x104c03140218086 0x1f9c263816f0a4e 0x18e01087f50086) (w 0x2bb430483e1024d 0x150448d823f1646 0x2f400987ed0fe2 0x1f6a039c0210fea))) (q (q (w 0x265445c82bf0492 0xbcc5c2846316ee 0x87410587a1061a 0x1fbc66a835d0bda) (w 0x4c3f687e100e6 0xdc43fa80430fce 0x2f43f480630fd6 0xbc10140798042)) (q (w 0x5ac3d08783043a 0x1fa43df807902c2 0x1fe403187eb017a 0x1f8400987ed0332) (w 0x1e601087f50fe2 0x33540b580730fdd 0xdc421c85ed0f06 0x1fa401080630fd6)))) (q (q (q (w 0x2a343c14073817a 0x57c0bc80210fea 0x1fac03c84b70a6a 0x1b82039c07300c6) (w 0x1e840b080ab1b52 0x13a42858b35166e 0x1e425f84cf00e6 0x10c3f387e10fe2)) (q (w 0x843fa80bd0fd2 0x1b72039c0630fd6 0x118c20a86550c56 0x105c3c18975096e) (w 0xf6428480490806 0x842c585c10fea 0x4c3f680730fca 0x18c3f580430fce))) (q (q (w 0x1e601480bd0fd2 0x122055c4d7093d 0x1fa420b8a630c1e 0x1fb42c587f5017a) (w 0x1cc3f280130b82 0x44e01480210086 0x1241f18d870dc1 0x1fd405e87e906ea)) (q (w 0x1f94010858b0b82 0x10c00987ed00e6 0x2afc5c240138052 0x25d4274850b0f42) (w 0x44c3c180130806 0x1fac07480790156 0x1fd405e87e900c6 0x137c48f40138042)))))) (q (q (q (q (q (w 0x208c0ae8d268043 0x402c82808053 0x12628288228087 0x18e00183870e65) (w 0x229c3ff8d23112d 0x72a039c88d0a32 0x25043dd807982ea 0xa7c17e82a500e6)) (q (w 0x1cc152840880e7 0x21543be892280e7 0x7aa05ec30d062a 0x1b9c12083850b6e) (w 0x31dc23c82f108ae 0x36c2074c69b09ba 0xbcc1788165104e 0x1db437a8703002a))) (q (q (w 0x3a442a8c0901be 0x36414b8283036a 0x17540c5819b1846 0xc7c05e8b2b1606) (w 0x1ae4001856d0a82 0xa7c13881d306e2 0x26f200ac07301a6 0x1b5206fc047009e)) (q (w 0x3a615d8283168a 0xbc4115804b19cd 0x30c14c41138006 0x66c08940c384e2) (w 0x256c074897b0186 0x13743458c770cea 0x74c06c8c5f10aa 0x9c46118271017a)))) (q (q (q (w 0x5403980d3053e 0x96c31781e6802b 0xbc40df873b02d6 0xd1465f823505e6) (w 0x26205ec003177a 0x25ec0cd80bd0af2 0x1dec13888a50006 0x5416580010d72)) (q (w 0x74c14f807301a6 0x1b441e589ba802b 0x1ce34584dd0eea 0xdc412380650085) (w 0xc646ec4065802a 0x329205ec47f037e 0x8a44c840e98dce 0xf04230891501f2))) (q (q (w 0x4fc16782bf0946 0x9546b182f7026e 0x143404d80e910c2 0x1e340bc894108ce) (w 0x12dc240874907b2 0x1ae43bd83710006 0x2f2074c0010026 0xafc230824d0206)) (q (w 0x13e45638003059e 0x9546b183e50aea 0x4c06986b90ef6 0x2f60008065002a) (w 0x1d243c68179184d 0x34c07480bd0402 0x403280150026 0x79402689bc817b))))) (q (q (q (q (w 0x26e41c3856b03b6 0xafc0a18bb7099a 0x37400182cf0276 0x2d6420f40e981c6) (w 0x15ac034837d01ee 0x1332089c3150ea2 0x2dc409e8277162a 0xc1298113176e)) (q (w 0x146417880e301ba 0x4c069886d01d2 0x3a46b18065002a 0x21b400a80d30026) (w 0x76c07b40dd80ca 0x153c0d982551622 0x11ac32c844917f2 0x215418a80dd0b02))) (q (q (w 0x34c35c8003017a 0x2f603280150026 0x94c4388c350f1d 0x4ac03940dd84aa) (w 0x147a039c6e70396 0x5840a0813f0782 0x15d417b80b31ae6 0x374039887105e2)) (q (w 0xc05e800510da 0x4c06983710a32 0xe7200ac065002a 0x1b9c21e864d0076) (w 0x95410088d9018a 0x143e586b90482 0x484628403b8002 0xcfc14a87d90232)))) (q (q (q (w 0xa6411a82bb04de 0x7840c581b505e2 0x154c000803b03c6 0xdc4462816b0f1a) (w 0x400a86890a92 0x103448a4065800a 0xac1f284a306fa 0x4dc16782bf0ad6)) (q (w 0xbc443089ed0282 0x62c1ce81b7055e 0xc0f18d3103c2 0x1ae43bd8005002a) (w 0x19408180fd0002 0xec64488168057 0xc015824305da 0x1dec00a854906e2))) (q (q (w 0x19408180010d72 0xae000800516d6 0x163c1ce8345148d 0x10f432686510c0e) (w 0x80446c878d0dce 0x1ae4120825504a6 0x400280150a92 0xb3c0db81a08077)) (q (w 0x15ac3ff871f13da 0xac1ce806b00d2 0x2b1c17b82f1018a 0xdc428c80030076) (w 0x1dec00280150a92 0xa7a015c0010d72 0x19628c803b8ffe 0x1c6422e86650901))))))) (q (q (q (q (q (q (w 0x157c43040738dce 0xd1417882bb00e6 0xac0098065073a 0x2ce0028001002a) (w 0xcc3db80b90c01 0x18ec2e589890072 0x1ffc4a081a50e42 0xf443082590f1a)) (q (w 0x1a2428c85450b2a 0x90400080050f96 0xc1388d348067 0xcc1ce826d053e) (w 0x2b1c176854906e2 0x5401580130166 0x230c01d839c8067 0x146401986e710c2))) (q (q (w 0x40158013000a 0x1cc46188608067 0x1941ce82f30576 0x1401580130066) (w 0x1b02015c001002a 0x1954054403393d6 0x131c140403b8dba 0x1e34000878e807b)) (q (w 0x1ce34d824680cb 0x2432018c3150061 0x1b9c26e815f1892 0x2cac61d839c8153) (w 0x19ac359830d16e6 0x37cc36887750baa 0x20340af8c490e6e 0x21a400a8843120e)))) (q (q (q (w 0x2ce373868b09ba 0x2a605980a90395 0x2ce37389a10965 0x2cc044850d064d) (w 0x187c3a540b989d2 0xbe4120864d00be 0x17c43e68089084e 0x111a05ec2bb0dce)) (q (w 0x2ca062c5f1028e 0x2dcc21980b509d2 0x2f425986b3018a 0x2ce0e586e710aa) (w 0x2cc21980b90169 0x1eb40b2878e816b 0x2dcc2238c3904c2 0x12cc35986b5016a))) (q (q (w 0x2cc2f886e70f9a 0x86c046874a816b 0x5840b587ad0f1e 0x12dc26f8089084e) (w 0x2cc0e58855016a 0x23617f82bb0f9a 0x2ce00987490f1d 0x2ec4498039071d)) (q (w 0x86c04d8261040e 0x1f340ba805f0166 0x109c33984df0e12 0x117438c80890cca) (w 0x23439b88550dce 0x51c23b40398be2 0x109c01c87ad02c2 0x1c6422e80890d4e))))) (q (q (q (q (w 0xe637385f1011a 0x1e3c27481790a71 0x194c25b875b0dbe 0x166c2a784150026) (w 0x193432783150baa 0x824514861b1086 0xe443486e7084e 0x300c1fe8a0e80bf)) (q (w 0x4c3ad878f02f2 0x17e42ab88430b66 0x109c104839f0baa 0x21cc02f839d0dce) (w 0x23601c886900e6 0x16f43c781791805 0x1cc37381d30eb6 0x2c442140b38072))) (q (q (w 0x4a058c541103a 0x1abc0588bff0166 0x193423b83fb0caa 0xf6435c8629011a) (w 0xe7437384270412 0x21a4039887300be 0xc6c5b6408d8072 0x155c59586af02b6)) (q (w 0x194430385d50dba 0xe742a0808d0c9e 0x2074436820900be 0x21a403988730dce) (w 0x17e21383d90072 0xe4039c0151085 0x234505884c811b 0xb2c2ae86d08163)))) (q (q (q (w 0x145c35980b10576 0x224426853302ea 0x2c604684370dce 0x1eb402f80a910a9) (w 0x1b9c04680b117a2 0xf1c1c5405f848e 0x694009408d879a 0x13fc1aa83208163)) (q (w 0x424087883a8167 0x215c01a8844816b 0x1de03b80128173 0x2ca019c033128d) (w 0x35ea059c47b17b6 0x2ee1908305060e 0x33e205ec41112b5 0x19a2062c5110a1e))) (q (q (w 0x3a636e80dd87ce 0x1de207bc657125e 0x43b340fd82de 0x12dc6b789a68207) (w 0x4260af84030a72 0x16e21b85a500b5 0x1eaa010c6e70041 0x21c05d4113810a)) (q (w 0x4662cc8c428177 0x201c041875b0039 0x464182821d145e 0xeb41d3830b060e) (w 0xc8439e80130742 0x46e21d82b28233 0x4c08c85cd0ef1 0xc1c182811b003a)))))) (q (q (q (q (q (w 0x1a241f941198642 0x32c63d8a08823b 0x4a090c7610d16 0x208c01482a518e2) (w 0xe9c0908767000a 0x1d8400483a1075a 0x2418480cb0d26 0x180405d81188053)) (q (w 0xe9c1d083ad0052 0x32c3b0811d0012 0x4a05dc3210616 0x317c3af41198b66) (w 0x9fa093c0290243 0x43bd412b8002 0x4f621b85ec8267 0x178a09fc5111929))) (q (q (w 0x142c0624143873a 0x53e34583a2818b 0x10720a8c6890b55 0x18540e041558012) (w 0x56e2e28b6682b3 0x4a0b1c2a50025 0x169c009417184ca 0x5ee2d0801282ef)) (q (w 0x4a0c0c2690025 0x204009418584be 0x21e04380128103 0x4a03ec07d0025) (w 0x74c0e74013853e 0x6360e981ae830f 0xa9a0c8c1d304d5 0x2d6c30b419d83a6)))) (q (q (q (w 0x13a425b81228343 0x740bc8ca5184e 0x8743d380130eb6 0x180418383210dce) (w 0x241d083a7075a 0x49c014875f0eae 0x48e3b080bb0eb2 0x1b8432982150341)) (q (w 0xc5436f88b9166a 0x2c3407e87348343 0x1a643b98b030422 0xc40d08d8707f2) (w 0xc540918cf91592 0xbec3aa80bb0eb2 0xeb430080010142 0x1d5c00483a1074e))) (q (q (w 0x35a2018c0290ebe 0xa7414b80fb04ee 0x3f613b83308177 0x2fc14b896d07c2) (w 0x1ac03480bb163a 0x7740ef824b1976 0x28417d8755037a 0x62c08e87590002)) (q (w 0x7ec3b981770ad2 0x17c42b080290ebe 0x157418580cb0642 0xa601881270ec2) (w 0xa7445980f90f3d 0x1dcc0de83a70052 0x16940bb858f0063 0x44445940698642))))) (q (q (q (q (w 0xbec3aa821d19f2 0xe8418380290142 0xa205dc3a7075a 0x2ec3af86bf17c6) (w 0xc1c065821d19f2 0x15241d383ad0742 0x8ec0c340bb8f4e 0xc2c34c85890b06)) (q (w 0xa2088c069060e 0x198414d411d9166 0x17540ad8561198a 0x359427686bd0426) (w 0x1aa42a484c51926 0x49e09e83888247 0x6f463c81230239 0xa4050830b05f6))) (q (q (w 0x49c67c81110ee6 0xeb4065830700d2 0xd43af83a1074e 0x4443b980bb0eb2) (w 0x1a4405885668143 0xc2c06581310163 0x62c36140bb8052 0x1a3c1e785670baa)) (q (w 0xe9c1d680bb0ebe 0x32c03480b10052 0x8743bc40bb8616 0x1e9c18380a10176) (w 0x1ae406a89548143 0xe9c1d683a10052 0x32c34885610baa 0x63205dc0690616)))) (q (q (q (w 0x1b5c67c40d58442 0x15b41b880308223 0x159c06a85608063 0x181c1fc88f281ab) (w 0x198401887730b06 0x32c18580bb01aa 0xc603483070052 0x22cc2748b4f1189)) (q (w 0x32c03480b1060e 0xc601880290616 0xc43ac81270221 0xc1c01480cb0142) (w 0x1a41d383ad0742 0x1a627380288063 0x1a34004830908e9 0x1a603480cb01ea))) (q (q (w 0x332c08d807b0eb1 0xbec10e87a70eb6 0x1d7c06583210eaa 0xeb41d083070052) (w 0xdfc3b38009074e 0x15ea03dc01300d2 0x173400e40a1862a 0x1de405087590236)) (q (w 0x1d7c065832100f6 0x24183802900d2 0xc4081401d8026 0x1d7c004801d0eae) (w 0x76034812100d2 0xa7413b823101ed 0x1aa436e83af0532 0x11ec01583a48053)))))))) (q (q (q (q (q (q (q (w 0x1a634682948063 0x1ee44f815d1121 0x2860b88185040d 0x122058c00b0c19) (w 0x4400e40498a12 0x50a008c01b002e 0x137c26e8d270a12 0x129428c815d076e)) (q (w 0x87c01b818c802f 0x10cc2f9856907ae 0xde00288408037 0xfc42bb8ba10039) (w 0x2cec2c985450d92 0x7205dc35d0d32 0xf22065c10b020e 0x2ea06ac94701b2))) (q (q (w 0x40e43c80f797b6 0xc0a083c3350d7d 0x58a085c1bd1abe 0x4460ae887903fa) (w 0x27f208dcc7110f1 0x10bc302843b1b26 0x211405c80870232 0x1b74189860702fe)) (q (w 0x3284376887f0c86 0x220c00088570d52 0x444440847b074a 0xb4c0fb831c8173) (w 0x2e443d8821023b 0x220423d83a51106 0x2f469a40b98222 0x12c1788ac7177a)))) (q (q (q (w 0x4205ec2710a2a 0x34c2088c4df09ae 0x2a82036c06d04a6 0x8e405141218a12) (w 0x32941bb821d0c7e 0x28e28483630602 0x189c71081910c99 0x19345b080a08247)) (q (w 0x17c43a040a18c8e 0x17d40b88650824f 0x24c00e413182ee 0x6c098409387a6) (w 0xf5c07a8679011e 0x38543e785f308de 0x10cc0b683810d1e 0x23e21380108037))) (q (q (w 0x4c621985fb0c99 0x420adc5d10021 0x7640ad416d94b2 0x1f400e415b94b2) (w 0x2e4433407780ee 0x5c601c801480fb 0x158c186867b015d 0x1862057c6910aca)) (q (w 0xc2638bcb05ce 0x9ec35b417795e6 0x61e0868752830b 0x197a0c6c9f70b9d) (w 0x7820c8c2790896 0x10ec40f41a1869e 0x69626c80108347 0x4b2079c0f30039))))) (q (q (q (q (w 0x4b6346845301ea 0x19a2023c04706f1 0x31ec23941a7845e 0x6ae431890f08a6) (w 0x114c07681970039 0x12dc26381aa835f 0x6d65bc81ab82c6 0x6ac0da84cb0361)) (q (w 0x6c6288871c8357 0x29740d78c71112d 0x243c431845308e6 0x132c45581ab096e) (w 0x6c43d941b5898e 0xb2c3e38885057a 0x57405383eb061a 0x6ac25b803d0012))) (q (q (w 0x120c54e403d836a 0xf463881aa836b 0x1ba41a68018807b 0x6ae6fa81448033) (w 0x6e621484350021 0x81c31382610261 0x14a43ee81230d6a 0x442fb84330042)) (q (w 0x1b94340815d0df2 0x6d2091c009031e 0xbbc43f85a311c6 0x21dc0d887af02c2) (w 0xb2c0ae8879131e 0x29c1f58163061a 0x113a098c00910ae 0x63c1f580071c2a)))) (q (q (q (w 0xa020b0c6e51066 0x63e091816118e2 0x442198a0b0a79 0x6637c86e90032) (w 0x14242828e151109 0x225405383eb155a 0xb2c00c8c7110b6 0x4c40ae818f076e)) (q (w 0x12dc62f81630012 0x10cc0244019807a 0x29e37381170a6e 0x4540fc81210021) (w 0x189c05041218dce 0x6c29481af0d6a 0x243c0038cab1a2a 0x141428486e710c6))) (q (q (w 0x1242fb80a70a56 0x1f7462f80090242 0x6e09080490042 0x218a050caa70f75) (w 0x29e06c80e51956 0x5a40cb81ab112d 0x6c453886308a6 0x22040538c5a8037)) (q (w 0x1eea053c03d0032 0xf4440850b115a 0x1e6a072c0190596 0x57c0b58535087a) (w 0x220425b80e513fa 0x6405388ab007a 0x31e4052853681cb 0x29c45580e50dd6)))))) (q (q (q (q (q (w 0xf400c8881096e 0xf62c880108033 0x1d2a052c009040d 0x243e240a78012) (w 0x4c60048b0681cb 0x7320afc0090ba5 0x2411141698012 0x36004800c831f)) (q (w 0x1e220d5c0090675 0x2401741af8012 0xbe1ae85968013 0x218a00dc4dd0035) (w 0x38438a41b198be 0x6a06dc27101b6 0x6c400c81ff08be 0x28a00dcc471102))) (q (q (w 0x3ec37b40a38c36 0x58c00d40e181fe 0x574623811a81f7 0x46e26e816081ff) (w 0x87452b81890d45 0x46c4a487a482c3 0x46c62f885a8237 0x5d40b0411b82ba)) (q (w 0x3ec638811a82c3 0x3ec07f80190036 0x153444c40fb8036 0x1e5208dcc7101ff) (w 0x64c00b8e13194a 0x212443c88850246 0x168c37186b902ba 0xad4088401791c6)))) (q (q (q (w 0x31c400b412382f2 0x5c4a483b6802f 0x46a00bc163188e 0x58c00b873d02ba) (w 0x5e00c801b01f6 0x6604a80ed01e5 0x110200dc42b0aa9 0x14f45ea823d144a)) (q (w 0x6e452a409589ba 0x27f40b5879b1166 0x5d40cf80951156 0x311c4408aa70f76) (w 0x1ffc4618896812b 0x443180950dd6 0x5c43988a710a2 0x4bc4114095988e))) (q (q (w 0x3b60ba819f17a2 0x243c26e8d3f02bd 0xb2c22f80ed0dd6 0x220455387bb02ea) (w 0x443140ed988e 0x21cc04a80ed01e7 0x640ab4095802e 0x5d40c08081187e)) (q (w 0x26c22685348033 0x20461f801902a6 0x5ac3cd843d0302 0x5d403c88ab13fa) (w 0x2846238881012a 0x67400b887301e6 0x20626e84088033 0x2394335866f0c15))))) (q (q (q (q (w 0x311c03e40958d02 0x6e422040a1802e 0x37b429e8bd5047a 0x137424e87b3023e) (w 0x5c0ae8143154e 0x58c63880190dca 0x3b628c8019076e 0x64076854d02c5)) (q (w 0x4f43e040ed8142 0x127404a85a9029e 0x58c00c409589ba 0x256372809481e7) (w 0x3cc04a8c710285 0x14641db815d002e 0x153407680190142 0x1ba4472409581e6))) (q (q (w 0x28601a85a3108a 0x211c43b86e90915 0x98c00e40a18142 0x640ae80fe81db) (w 0x38fa07dc6b918e2 0xedc00a80ff8dd2 0x5c03e8019012a 0x46e62380f301f6)) (q (w 0x640ae81bb1109 0x175415d80a11a36 0x31dc23c8a8f0cde 0x137407f81cb023e) (w 0x1f404a86e9076e 0x2560798019002e 0x311c04a80fb01e5 0x16442d40958236)))) (q (q (q (w 0x400c815d012a 0x226200bc017048e 0x10cc0474019873a 0x2e3409c874e80b3) (w 0x23e0b78e491596 0x1c3a04ac17f11f9 0x13840d240a181a2 0x1e5459d879281e7)) (q (w 0x216a07dc78b0f1e 0x212400c888518c2 0x46e09e8b7a81ff 0x47e42180011081) (w 0x210a097c13310d9 0x1a5400e4037806e 0xcac0728511027e 0xaa423a84d901e6))) (q (q (w 0x12c2072c68b08a6 0x1a6406780bb08b6 0x1f402f88748177 0x4e6001843e819f) (w 0xc55380db1845 0x25ba06dc04b04e2 0x53e0108c9d0576 0x3354043817b0235)) (q (w 0x54e32a87268237 0x4cc04c82cb0179 0x140018139111e 0x75a04cc0db002e) (w 0x36c23d81390ffe 0x12c1a340998132 0x36c2a4800304e2 0x465a404b8132))))))) (q (q (q (q (q (q (w 0x315406c800e8133 0x29243d981750196 0x11ec00b80190d36 0x12c1cc81190162) (w 0x21c06d80b908f6 0x21c06a8894810f 0x11ec00c82cd0732 0x12c442801701b6)) (q (w 0x339c0278046810f 0x2f40cd81350186 0x31ec4bd894712b6 0xc44280871092) (w 0x6416683991122 0x5c06d847b0096 0x5ac58f817c808f 0x11cc01984b70d5a))) (q (q (w 0x1dc3ca80c108ae 0x5d4065812502ae 0x9c3d980d9066a 0x2f44638c550f02) (w 0x1524347827112a6 0xc34d82cd008e 0x12c1cc80191122 0x36c05c847b002e)) (q (w 0xce22980d6804f 0x11e2b68c47004d 0xf6086866d0079 0x3e40b581570f39) (w 0x9c434d829905e6 0x1f40ba82cb002e 0x31ec6a881c909e2 0x11c273801910a6)))) (q (q (q (w 0x3542025c017000a 0x5d4007404f89e2 0x231462380f900fa 0x231c3de869b18f6) (w 0x12c2738017000a 0x13c018404b81b6 0x5c0eb8019023e 0xb5404a8840809f)) (q (w 0x13c27780270002 0x25b2013c0470096 0x3a027c4f10ae6 0x1a6c46280f90efa) (w 0x13c1d2809904e2 0x139c0eb8019002e 0x9c0258017008e 0x3c62f8854801f))) (q (q (w 0x11ec06d400f8096 0x1a6c0ce400f801e 0x72007c00f002e 0x2ca00bc07f17b6) (w 0xcf200bc017005e 0x1a741fd80551676 0x43c1cd81310956 0x2e1ae86990016)) (q (w 0x39200bc7e3002d 0xd8c2924027991a 0x1ea401a87b0805f 0x12e0678870808f) (w 0x13e4918e1918ed 0xc0a02ac00f0025 0x13dc4b6407789d2 0x2c7419f8525008e))))) (q (q (q (q (w 0x3d422f80ff037a 0x3c038839701e6 0x23c4f68c44808f 0x5bc0238e4b1616) (w 0x28402a80478006 0x1c41cb84d90a92 0x42c43c407f801e 0x1f44050807f010f)) (q (w 0x1c41cb805509b2 0x191400e407f801e 0x25634c819706c6 0x11c43f816710f1) (w 0x1543e8854900fe 0x1c41cb80f3012a 0x11e0078453020e 0x25c203fc00f07bd))) (q (q (w 0x1e6c215864b0482 0xaec034875b0a96 0x266007816f05e6 0x1a42a581470c95) (w 0x39c622800f0576 0x2643dd8aeb027e 0x167c338845302de 0x17c403f80b5056e)) (q (w 0x4b401a80f50d22 0xe5c079809500aa 0x2660078453020e 0x5bc04c894d114d) (w 0x1fc02a87d11102 0x3c0388047001e 0x92c0d086f4808f 0x31c08283310e22)))) (q (q (q (w 0xa5c14e834904ee 0x184c0de8b1d0c2a 0x6a04cc003017e 0x5a40f180f30482) (w 0x5cc07a812500ce 0x62c1978943001e 0x33415781fb01de 0x26400c858f0a8a)) (q (w 0x2142e687ad0f1e 0x18a409780030d22 0x117c01b85f1019e 0x1c40028013006a) (w 0x21c200dc00f008e 0x286002806793fe 0x13c04f8b850f59 0x1f40208803035e))) (q (q (w 0x6c43882550142 0x1c407a80050026 0x2142009c00f008e 0x373a00dc00f07be) (w 0x132425d82cf057e 0x148c1798823014a 0x138c36a86b30d6a 0x7ec197816f0f2e)) (q (w 0x13c40018897019a 0x1a442be807b0be2 0x10603f800f00aa 0x10402a89ff114d) (w 0x106123800f07be 0x200c0d7809f00c1 0x1f426e862d009e 0x3c12380f50082)))))) (q (q (q (q (q (w 0x3c03880470026 0x10600781848027 0x182466d80f90289 0xc0428098808f) (w 0x3c16d8708809f 0x26660f801280f7 0x232c2748303152d 0x3852050c6b91166)) (q (w 0x65c00e800d012a 0x3c08386bf08a6 0x4c1cb84b70142 0x5e469c400d801e) (w 0x1b4438878f084e 0x47445984e91942 0x210c09487cf0022 0x4c006886d10ce))) (q (q (w 0xd407a80550006 0x4a006c00f0132 0x62c0344035982e 0x6dc14b81dd04de) (w 0xaec16081a70cd2 0x171c321831d0626 0x3c354800311fa 0x441ec862900db)) (q (w 0x4c07a87cf0252 0x177c31c4099801e 0xbdc17881090582 0x13a427c861104aa) (w 0x1bac45988fd00da 0xf6400186b90132 0x3d43e781290022 0x3c00980350172)))) (q (q (q (w 0x17fa006c055001a 0xb1c13b829908fa 0x4e27c86a90006 0x255423f82ab0f09) (w 0x22cc00985dd180a 0x18441f28ca10d52 0x3a4459401391fa 0xd63548e4b16de)) (q (w 0x2d8a04cc1671091 0xf7c00640a18bbe 0x255c057400d801e 0x5da058c00f0d22) (w 0x22ca059c84f02de 0x2c00e407780ee 0x7a45ed87fb007a 0x169434885450d32))) (q (q (w 0x307c038400b801e 0x4343d5401d801e 0x25b427484f7091e 0x216c0de8b1d067e) (w 0xa4414780b0816b 0x1e5408686870eba 0x2142e6810b0f66 0x3405a800f1616)) (q (w 0x146400585a50be2 0x2a2c36e40b18006 0x41438b874c816b 0x15bc13c8b2106a2) (w 0x2c7414b829d0c26 0x2c2c0de80bf009e 0x5bc0478bb6809f 0x18a402788490173))))) (q (q (q (q (w 0x2d205ecb0b010a 0x49c1578607051a 0x1a4405e80b582a2 0x2f6007800d0be2) (w 0x17c400686910169 0x2c405e40b5801e 0x2c602a801d0006 0x6f40568085009d)) (q (w 0x131404588fc817b 0x3c28c80710dda 0x9041d98bcc8117 0xbdc5c681a9035a) (w 0x131c0b78bb7015e 0x22c2f880a700a2 0x1694041843b1456 0x1eb42e6878f02e6))) (q (q (w 0x146402a886d010a 0x2c4001800d10aa 0x2e44214051801e 0x2c443680510117) (w 0x2252028c0550006 0x15407b810b13fe 0x14402a806700a2 0x29e05c884080cf)) (q (w 0x2ca057c00d042e 0x85c00180af0172 0x14402a80671572 0x190c6f4876480a3) (w 0x75c2be87650b1e 0x15423d800d182e 0x27fc100406780a2 0x11ec0068c1703ae)))) (q (q (q (w 0x19e028806700aa 0x340338c2910c5 0x344ac405180a2 0xf7c0284067801e) (w 0x190c02b4051801e 0x42c0b840af954a 0x1c402d88410062 0x15405f8607015e)) (q (w 0x14442b885d0006 0x47a057c00f001a 0x49c02d805f0056 0x1b9c03d80a50c3a) (w 0x3c066800d00e2 0x2bc42d814b00bf 0x218442b806710c6 0x144001800d10ba))) (q (q (w 0x2be007829480cf 0x3c2058c00f01d5 0x3c13e40b3801e 0x306007855c8173) (w 0x1a42061c00f0d19 0x3c48540c7801e 0x35e007891881ab 0x1e8a06cc00f0d7d)) (q (w 0x3c1cb40db801e 0x39e00787fa81cb 0x60a074c00f0835 0x3c16e40eb801e) (w 0x3c6007874081df 0xdca038c00f00e1 0x3c16f40f7801e 0x33600780cc81ff))))))))) (q (q (q (q (q (q (q (w 0x4a2082c00f0fa1 0x3c3ec4107801e 0x3d600780f4821f 0x4b2034c00f00d1) (w 0x3bc052400f801e 0x2c611b80b90162 0x1fc0bc843d022d 0x42c06740b98dce)) (q (w 0x15402880670002 0x16c0588092819f 0x42c438405b9126 0x19c0008055019e) (w 0x25c4e384688127 0x12f439780530dee 0x197413b804d0662 0xa5c14e83130322))) (q (q (w 0x2c7430a86130ade 0x2b400086a9017e 0x2a14049404d837a 0x8a4052405380ce) (w 0x227400886690082 0xf9c07885d50be6 0x23f445983130c0e 0x2c05a80710d52)) (q (w 0x151406680d10d32 0x31c43c887f00fa 0x2e0298051001a 0xaec3ca81230e31) (w 0x5843d988ad0eb6 0x7e403d805b00be 0x292020c0710dce 0x3406680f10c3a)))) (q (q (q (w 0x16c020889680b7 0x1b9c01c807b04ce 0x1c400085f100aa 0xb0416880dc8073) (w 0x10618e88b311fa 0xaec0ee818b015d 0x10418e8243036e 0x19c542803880b7)) (q (w 0x2d0a01cc00b00a6 0x141436f80110d4e 0x17e08880c709d2 0x7c03dc0e10385) (w 0x90c397805f02aa 0x2e1415d82cf057e 0x3ac0aa405f915a 0x1ee4086850b0d62))) (q (q (w 0x1a642a2889b00be 0xafc0d38cda80bf 0x22b45c280f9059e 0xd8c28487b9091e) (w 0x15402f83d9005e 0x2c00088710006 0xe4029889500ce 0x16c07c8b568017)) (q (w 0x7c05980550386 0x22cc18984e902aa 0x1a6400580710d52 0x226c44a800110e2) (w 0x31c03380530072 0x126c36f400b8006 0x42c08140398d5e 0x1440058629108a))))) (q (q (q (q (w 0x9432e87d680a7 0xb3c15f818d08ca 0x14c6b181b303a2 0x215c001805504aa) (w 0x144005887b001a 0x11144f988b880a7 0x144029807c80b7 0x216c53380be80a7)) (q (w 0x2c12a8b8480bf 0x80c07d406780aa 0x19b400486230e92 0x152408587b3043a) (w 0x154005847b0c52 0x19c029837100e2 0x11940a980628127 0x50404bc18d004a))) (q (q (w 0x2c2c15f82cf0276 0x17c04c8d6305ee 0x2c314800d04aa 0x22aa049c09300aa) (w 0x16440754099876e 0x434285802f031e 0x1ea2052c6990a8a 0x14c05d80a5170a)) (q (w 0x15400582550c52 0xafc1678096815b 0x25e6b181d10366 0x3405287ab0f6a) (w 0x2c12a80530126 0x24c056806700aa 0x183c5be406780e2 0x2bbc3934093880e)))) (q (q (q (w 0x14bc03340a5836e 0x1d408740678016 0x192056c4390a8e 0x1eac46680ad0e92) (w 0x15142c980e71282 0x2c029862900be 0x2104033885500aa 0x3dc2a3405f801a)) (q (w 0x1d24032843900ea 0x39c5c287ad1286 0x15144218593001a 0x1540b3886b04aa) (w 0x14c02f80010016 0x143470d405380ce 0x7440d9845080bf 0x9e4107806280eb))) (q (q (w 0xa5c0ee8cb900d6 0x95404b406b83c2 0x215443680550016 0x25e029800d00ce) (w 0xc442e801303ad 0x14400685490002 0x14c005805500ce 0x19c00680970812)) (q (w 0x75c0b381428027 0x19c02a801302ba 0x2a006c00d0016 0x61a005c00d0a5e) (w 0x152006c1550166 0x1b5c3d940138216 0x2d1c3d9403180ee 0x1460b780e5096e)))))) (q (q (q (q (q (w 0xd8c04e84e90a45 0x5bc25b80510d32 0x14600980e501e6 0x2c33f80290f61) (w 0x12942b6803301f2 0x14403882a10062 0x3d40728055096e 0x1eb2018c4530186)) (q (w 0xc018886d010a 0x21e400f80948063 0x15443d810b00f6 0xb3c15f8b130e5e) (w 0x1c424388ad170a 0x21ec22980e5154a 0xc01888670f5e 0x1462cc81a28063))) (q (q (w 0xc442e811310ad 0x312405740318006 0xadc01f867102de 0x43401380f30672) (w 0x3d407280d9001e 0x9e00584530186 0x5bc047806f1889 0x76013801c807f)) (q (w 0xd742cc80831239 0x161c0538699007a 0x524001804f10b6 0x7402a886110ba) (w 0xe4419580ca803b 0x20c2cc843b0a8e 0x17343c7808b01ea 0x52406b804f10d6)))) (q (q (q (w 0x7442a886d10e2 0x21e200ec0310006 0x154019833f163a 0x3c08680c5091e) (w 0x744338857001f 0x1e1c019401d8062 0x9e07284530d32 0x74018c9ff00a9)) (q (w 0x22fc27482c88067 0x9c24380f906c6 0x11c580887900e2 0x21dc072800f096e) (w 0xcc42b88670016 0xfc3d4400f803a 0x2f43bf87b300a2 0x2143dc80550b9a))) (q (q (w 0x7c200ec0031616 0x149c17b84f516b2 0x311401f82bf1796 0x9e55c84c702de) (w 0x13a44238b9b1109 0x2c01f8bcb004e 0xc05e8003021a 0x154007801d1616)) (q (w 0xce0288086803b 0x1ec0718195146d 0x2c4c12582bf0e5e 0xcc4228b85115a) (w 0xc02a875b0f22 0x1ebc43d887f10ee 0x201436e403f8016 0x31642c086551172))))) (q (q (q (q (w 0x156201cc4cf0072 0x2c540e840338066 0x118c23584cd0cba 0xcc42283150072) (w 0x21ec01f814900aa 0xc00e887710fe 0xc400ec00b001e 0x9545c287ae8063)) (q (w 0x66436780708067 0x1d7433381ab011a 0x2f6c1ae88f1007a 0x2c086869910ee) (w 0x1ac06f8074807b 0xcc01e88450126 0x59c6b188790576 0x21dc02a8255014a))) (q (q (w 0x3c0018b0b0062 0x2c00e86290dde 0x5bc0bb8026803b 0x2ae44368869103a) (w 0x2c00e8867001e 0xc6c2ec8994801f 0x3e03f800e803b 0x154433e818b00d1)) (q (w 0x1b5418685d501d2 0x3124353865300ba 0x13c43cb86df02de 0x406a888d01b6) (w 0x1c4005800f000a 0x217440c8cc0804f 0x3c02a8001004e 0x9c60b800e804f)))) (q (q (q (w 0xbd4453402780fe 0x2234069888e8063 0x9c03e40338016 0x21a2007c00f08f6) (w 0x82009c00b0026 0x1b4c013c53d05fe 0x28c0fc81111692 0x4c442800b0dce)) (q (w 0x2c434888b001e 0xca009c00b111e 0x4e009847b00fe 0x209428c8aa500ad) (w 0x2c0078013110e 0x5e2cc8016807b 0x221c412803d0295 0x22ca01ec00b0026))) (q (q (w 0x3d401fc06d09fa 0xf4000885900aa 0x56a009c00b0026 0x1b9c05480c905fe) (w 0xf40828870807b 0xa5c55280fc807b 0xf9c2e381bd02b2 0x1aa41d788b311fa)) (q (w 0x23f42e3814b0026 0x3c01e807100aa 0x53c008403d8006 0x1b9c0fc816c809f) (w 0x5e415d8a7500a3 0x14e3738795115a 0x28c00882b10041 0x1b9c0fc875b00a6))))))) (q (q (q (q (q (q (w 0x1ecc0ba8a5680a7 0x1eca00bc437002e 0x10cc013405782c2 0x15c05181110022) (w 0x1b9c0fc8053002e 0x5543298ad6802f 0x1cba00fc01f1ada 0xb3c15f824300f6)) (q (w 0x32013c8ad170a 0x7c01387b90a16 0x225443087490f32 0x4c007810b002e) (w 0xf400180551616 0x3c28c804b00e2 0x5d408a8050801b 0x1146aa40178a16))) (q (q (w 0x7840ee82970046 0xa412181b7029a 0x8e4598041006a 0x1aa41d7800300ee) (w 0x1540098b0b001a 0xc0268022804f 0x2c2c00686a9075e 0x9c42a801300aa)) (q (w 0x261c010400d807a 0xcfc08040218092 0x144051889715ba 0x1b9c09081150222) (w 0x594129802100fe 0x3c03f80b90f36 0x1fc45380170f76 0x4c007807100aa)))) (q (q (q (w 0x4941da8b7e8027 0x3540618453000e 0xb4c521800b10c6 0x2a943dd8175021a) (w 0x91c009800f00fe 0x1edc0274007801a 0x47c3d5859917a2 0x190c00a89410032)) (q (w 0x1b9c002800108f6 0x1c005800f00e2 0x4e01f8006801b 0x5e02a800d01ea) (w 0x217400386430239 0x340008003002e 0x1e6a006c00700aa 0x1e41c087bb0eb6))) (q (q (w 0x3c37380810812 0x2504003401788f6 0x1e6c04184ea8043 0x444cd83f50482) (w 0x3c0ba810701fe 0x1e6c04d802c8023 0x27c120825301da 0x13a429a844d1336)) (q (w 0x5d400880591166 0x3d408380210f76 0x5c038800f0186 0x2c006800700aa) (w 0x4454288628023 0x1c02a801700e2 0x152006c07f001a 0x218407a80310026))))) (q (q (q (q (w 0x1fc00680070002 0x2e1412a8054800f 0x59c003400d800e 0x4e00580728023) (w 0xc3407c805b08d1 0x744167820b0386 0x358c00f813d0366 0x18a408d8cd504aa)) (q (w 0x5e34c8007001e 0x118c307851f1171 0xe401d801d16ee 0x1ecc00b87a9062a) (w 0x1ed408287ab008e 0x3c28c87b10f5a 0x340388003000e 0xd7410e400d8016))) (q (q (w 0x80c1128794802f 0x3c10e80170012 0x3d40af4009800e 0x5e0ba80c109ba) (w 0x2dc357860f1c19 0x13a428386df0dc2 0x18a40078535134a 0x387c048401d800e)) (q (w 0x2244a2809b0716 0x1e3c0418439003a 0xbc43a482cf057e 0x24436886b014a) (w 0x5d402a82550022 0x340388003000e 0x18a004c00f06e2 0x2164423818d004a)))) (q (q (q (w 0x3004424401f8016 0x100c385402190b6 0x8401780ab0a6a 0x1d7416782bf003e) (w 0x6cc0e882f71616 0x142c06080a51ac6 0x954086810502ea 0x4c02a8011000e)) (q (w 0x340388009001e 0x232c0f782f28013 0x1bac169800f1166 0x2400386290d72) (w 0x2c00888848013 0x2603f8008801b 0x182400481ed19b5 0x17c2404011800e))) (q (q (w 0xb3c15f8065003a 0x18d420186070e92 0x64099812b16c6 0xac01b80050022) (w 0x1546b180a504aa 0x1c440481750002 0x11ec003800f1282 0x183c67940018012)) (q (w 0xd2a002c009000e 0x17640d982bf026e 0x358c17b80010bb6 0x1402a8255014a) (w 0x11ec01981330256 0x6003869b0012 0xbdc16081090141 0x184427484f91ac6)))))) (q (q (w 0x95447e88b3058a 0x1bac004800f00aa 0x435c80070c52 0x32000c0030d36) (w 0x2c000888d02ba 0x5c030400380aa 0x2423d80150036 0x16005800f0002)) (q (w 0x146400287d50131 0x1c00780030002 0x4004804300fe 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h12 h14 h27 h28 h32 h44 h52 h58 h59 h63 h64 h76 h92 h108 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have good : Claims4 f s2692196 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4039,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1068 85),Z2009,Z2802⟩,⟨⟨(R u76 Z184 76),Z4138,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1288,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2973 121)⟩,⟨(R u27 Z531 27),(R u37 (R u1 Z1677 1) 37),(R u63 Z2402 63),Z3328⟩,⟨(R u21 (R u1 Z849 1) 21),Z1847,Z2630,Z3899⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4085,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1109 85),Z2042,Z2851⟩,⟨⟨Z346,Z4157,Z346,Z346⟩,(R u92 Z1435 92),(R u37 Z2290 37),(R u92 Z3093 92)⟩,⟨(R u92 (R u76 Z605 76) 92),Z1734,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3496⟩,⟨Z908,(R u101 Z1890 101),Z2683,Z3963⟩⟩,⟨⟨⟨Z87,Z4103,Z87,Z87⟩,Z1182,Z2060,Z2899⟩,⟨Z406,(R u32 Z1504 32),(R u14 Z2339 14),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z687 14),Z1770,(R u57 Z2490 57),Z3632⟩,⟨(R u27 Z954 27),(R Z1931 u166 166),Z2699,Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4120,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1218,Z2135,(R u121 Z2930 121)⟩,⟨(R u14 Z476 14),(R (R Z1549 u78 78) u96 96),Z2372,(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R u32 (R u14 Z780 14) 32),Z1801,Z2588,Z3703⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1969 37),Z2769,Z4020⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4043,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1077 21),Z2019,(R u63 Z2811 63)⟩,⟨⟨(R Z270 u5 5),Z4143,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2196 u59 59) u171 171),(R u121 Z2977 121)⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1703 65) 101),Z2413,Z3384⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1865 u108 108),Z2644,Z3905⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4089,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,Z2046,Z2859⟩,⟨⟨Z363,Z4163,Z363,Z363⟩,Z1447,(R u101 Z2311 101),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z656,Z1752,Z2465,Z3506⟩,⟨Z927,(R u101 Z1895 101),Z2687,Z3969⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4107,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u32 Z1191 32),(R u57 Z2070 57),Z2907⟩,⟨(R u65 Z434 65),(R u32 Z1511 32),(R u14 Z2344 14),Z3199⟩,⟨Z724,Z1775,Z2541,Z3645⟩,⟨Z969,(R u101 Z1935 101),(R u37 (R u21 Z2719 21) 37),Z3994⟩⟩,⟨⟨⟨Z151,Z4125,Z151,Z151⟩,Z1227,(R (R Z2142 u58 58) u170 170),(R u121 Z2934 121)⟩,⟨(R Z483 u12 12),(R (R (R Z1602 u91 91) u96 96) u127 127),Z2382,Z3307⟩,⟨(R u32 Z787 32),Z1811,Z2592,Z3810⟩,⟨(R u92 Z1035 92),(R u37 Z1974 37),Z2775,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4047,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1083 21),Z2026,(R u63 Z2815 63)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4148,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u92 Z1328 92),(R Z2219 u108 108),(R u121 Z2981 121)⟩,⟨Z551,Z1724,Z2426,Z3424⟩,⟨Z897,(R Z1870 u108 108),Z2675,Z3909⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4093,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2050,Z2875⟩,⟨Z384,(R u85 Z1481 85),(R u101 Z2320 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨(R (R Z666 u69 69) u78 78),Z1756,Z2476,Z3522⟩,⟨Z931,(R u101 (R Z1904 u69 69) 101),Z2691,Z3973⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4111,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1197 32),Z2086,Z2911⟩,⟨(R u65 Z446 65),(R u32 Z1515 32),(R u14 Z2348 14),Z3207⟩,⟨Z751,Z1787,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3663⟩,⟨(R Z988 u91 91),(R u101 Z1939 101),(R u101 (R u85 Z2745 85) 101),Z4002⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4129,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u57 (R u27 Z1239 27) 57),(R Z2165 u108 108),(R u121 Z2938 121)⟩,⟨(R u76 Z499 76),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),(R u63 Z2388 63),Z3317⟩,⟨(R u32 Z797 32),Z1818,Z2607,Z3821⟩,⟨(R u21 Z1052 21),(R u101 Z1987 101),Z2790,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4081,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1105 85),Z2031,Z2829⟩,⟨⟨Z334,Z4152,Z334,Z334⟩,(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),Z2276,(R u121 Z3039 121)⟩,⟨(R u92 (R u76 Z594 76) 92),Z1728,Z2435,Z3488⟩,⟨Z901,(R u37 Z1879 37),Z2679,Z3914⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1167 85),Z2055,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z402,Z1496,Z2330,Z3158⟩,⟨(R u14 Z675 14),Z1761,Z2485,Z3546⟩,⟨Z943,(R u37 Z1908 37),Z2695,Z3977⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4116,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u32 Z1202 32),(R u121 Z2102 121),(R u57 Z2926 57)⟩,⟨Z459,(R u14 Z1520 14),Z2361,(R u63 Z3225 63)⟩,⟨Z774,Z1797,Z2573,Z3670⟩,⟨Z995,Z1958,Z2765,Z4010⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4134,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2169 u108 108),(R u121 Z2942 121)⟩,⟨Z512,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u63 Z2394 63),Z3322⟩,⟨(R u76 Z821 76),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3854⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),Z2794,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4040,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1069 85),Z2011,Z2803⟩,⟨⟨(R u76 Z185 76),Z4139,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2974 121)⟩,⟨(R u27 Z532 27),(R u37 (R u1 Z1678 1) 37),Z2404,Z3352⟩,⟨(R u85 (R u65 Z862 65) 85),Z1850,Z2641,Z3900⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4086,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1110 85),Z2043,(R Z2853 u127 127)⟩,⟨⟨(R Z347 u69 69),Z4158,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u92 (R u76 Z1436 76) 92),(R Z2299 u173 173),(R u92 Z3096 92)⟩,⟨(R u92 (R u76 Z608 76) 92),Z1735,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨Z922,(R u101 Z1891 101),Z2684,Z3964⟩⟩,⟨⟨⟨Z88,Z4104,Z88,Z88⟩,(R u32 Z1187 32),Z2061,Z2903⟩,⟨(R u1 Z408 1),(R u14 Z1506 14),Z2340,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u14 Z690 14),Z1771,Z2511,Z3635⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),Z2700,Z3989⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4121,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z2931 121)⟩,⟨(R u14 Z477 14),(R (R Z1550 u78 78) u96 96),(R Z2377 u78 78),Z3301⟩,⟨(R u14 Z781 14),Z1808,Z2589,Z3752⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1970 37),Z2770,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4044,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1078 21),Z2022,Z2812⟩,⟨⟨Z286,Z4144,Z286,Z286⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2214,(R u121 Z2978 121)⟩,⟨(R u76 Z543 76),(R u101 (R u65 Z1704 65) 101),Z2415,Z3417⟩,⟨Z883,(R Z1866 u108 108),Z2645,Z3906⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4090,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),Z2047,Z2862⟩,⟨⟨Z370,Z4165,Z370,Z370⟩,(R u21 Z1452 21),(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨Z657,Z1753,Z2470,Z3517⟩,⟨Z928,(R u101 Z1896 101),Z2688,Z3970⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4108,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1193 32),(R u57 Z2074 57),Z2908⟩,⟨(R u65 Z437 65),(R u32 (R u14 Z1512 14) 32),(R u14 Z2345 14),Z3204⟩,⟨Z725,Z1782,Z2548,Z3649⟩,⟨Z972,(R u101 Z1936 101),(R u37 (R u21 Z2720 21) 37),Z3996⟩⟩,⟨⟨⟨Z157,Z4126,Z157,Z157⟩,(R Z1229 u96 96),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨(R u76 Z488 76),(R (R (R Z1604 u91 91) u96 96) u127 127),Z2383,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u32 (R u14 Z791 14) 32),Z1813,Z2593,Z3816⟩,⟨Z1038,(R Z1983 u167 167),Z2776,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4048,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1085 21),Z2028,(R u63 Z2823 63)⟩,⟨⟨(R Z323 u5 5),Z4149,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1331,(R Z2220 u108 108),(R u121 Z2982 121)⟩,⟨Z556,Z1725,(R Z2429 u127 127),Z3425⟩,⟨Z898,(R u37 Z1873 37),Z2676,Z3910⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4094,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1156 85),Z2051,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z386,(R u85 Z1487 85),(R u101 Z2322 101),(R u121 Z3137 121)⟩,⟨(R (R Z668 u69 69) u78 78),Z1757,(R Z2482 u108 108),Z3524⟩,⟨Z934,Z1905,Z2692,Z3974⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4112,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u32 Z1199 32),(R u121 Z2093 121),(R u57 Z2923 57)⟩,⟨(R u65 Z449 65),(R u32 (R u14 Z1516 14) 32),(R u14 Z2349 14),Z3208⟩,⟨Z768,Z1788,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3665⟩,⟨Z989,(R u101 Z1940 101),(R u101 (R u85 Z2746 85) 101),Z4004⟩⟩,⟨⟨⟨Z173,Z4130,Z173,Z173⟩,(R u57 Z1242 57),(R Z2166 u108 108),(R u121 Z2939 121)⟩,⟨(R u76 Z500 76),(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2389,Z3318⟩,⟨(R u76 Z808 76),Z1819,Z2613,Z3823⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1988 101),Z2791,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1106 85),Z2033,Z2838⟩,⟨⟨Z335,Z4154,Z335,Z335⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3052⟩,⟨(R u92 (R u76 Z597 76) 92),Z1729,Z2437,Z3489⟩,⟨Z903,(R u37 Z1885 37),Z2680,Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1168 85),Z2056,Z2886⟩,⟨Z403,Z1500,(R u14 Z2333 14),Z3166⟩,⟨(R u14 Z683 14),Z1762,(R Z2486 u108 108),Z3547⟩,⟨(R u27 Z944 27),(R u37 Z1910 37),Z2696,Z3978⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4117,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1205,(R u121 Z2106 121),(R u57 Z2927 57)⟩,⟨(R u14 Z465 14),Z1533,Z2366,(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z775,Z1798,Z2579,Z3689⟩,⟨Z1001,(R u37 Z1959 37),Z2766,Z4012⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4135,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1268 121),Z2170,(R u121 Z2943 121)⟩,⟨(R u27 Z524 27),Z1659,(R u63 Z2398 63),Z3323⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3866⟩,⟨(R u85 Z1064 85),(R u101 Z1998 101),Z2795,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4041,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1073 85),Z2016,Z2804⟩,⟨⟨Z186,Z4141,Z186,Z186⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2975 121)⟩,⟨(R Z534 u12 12),(R u101 (R u65 Z1692 65) 101),Z2409,Z3359⟩,⟨(R u85 (R u65 Z868 65) 85),Z1851,Z2642,Z3901⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4087,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1111 85),Z2044,(R Z2856 u127 127)⟩,⟨⟨(R Z349 u69 69),Z4159,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 (R u76 Z1440 76) 92),(R u101 Z2304 101),(R Z3099 u108 108)⟩,⟨(R (R u76 Z613 76) u108 108),Z1749,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨Z924,(R u101 Z1892 101),Z2685,Z3967⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4105,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1189,Z2064,Z2904⟩,⟨(R u1 Z415 1),Z1507,Z2341,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z691 14),Z1773,(R u121 Z2516 121),Z3639⟩,⟨Z959,(R u101 Z1933 101),(R u37 (R u21 Z2710 21) 37),Z3991⟩⟩,⟨⟨⟨Z139,Z4122,Z139,Z139⟩,Z1221,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z2932 121)⟩,⟨(R u14 Z478 14),(R (R Z1552 u78 78) u96 96),(R Z2379 u78 78),Z3302⟩,⟨(R u32 Z785 32),Z1809,Z2590,Z3756⟩,⟨(R u92 Z1026 92),(R u37 Z1971 37),Z2771,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4045,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1080 21),Z2023,Z2813⟩,⟨⟨Z289,Z4145,Z289,Z289⟩,(R u92 Z1325 92),(R Z2217 u108 108),(R u121 Z2979 121)⟩,⟨(R u76 Z545 76),Z1712,Z2417,Z3418⟩,⟨Z894,(R Z1868 u108 108),Z2646,Z3907⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4091,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1132 21),Z2048,Z2863⟩,⟨Z371,(R u21 Z1456 21),(R u101 Z2316 101),(R u57 Z3112 57)⟩,⟨Z663,Z1754,Z2471,Z3519⟩,⟨Z929,(R u101 Z1898 101),Z2689,Z3971⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4109,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1195,(R u57 Z2076 57),Z2909⟩,⟨(R u65 Z440 65),(R u32 Z1513 32),Z2346,Z3205⟩,⟨Z731,Z1784,Z2560,Z3651⟩,⟨Z981,(R u101 Z1937 101),(R u101 (R u85 Z2736 85) 101),Z3998⟩⟩,⟨⟨⟨Z160,Z4127,Z160,Z160⟩,(R Z1230 u96 96),Z2161,(R u121 Z2936 121)⟩,⟨(R u76 Z489 76),(R u32 Z1620 32),(R u63 Z2385 63),(R (R Z3313 u96 96) u127 127)⟩,⟨(R u14 Z792 14),Z1814,Z2594,Z3817⟩,⟨(R u21 Z1048 21),(R u101 Z1985 101),Z2777,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4079,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1103 85),Z2029,(R u63 Z2824 63)⟩,⟨⟨Z331,Z4150,Z331,Z331⟩,Z1339,(R Z2221 u108 108),(R u121 Z3027 121)⟩,⟨(R Z564 u91 91),Z1726,(R Z2432 u127 127),Z3427⟩,⟨Z899,(R u37 Z1874 37),Z2677,Z3911⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4095,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1157 85),Z2052,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z400,(R u85 Z1490 85),Z2325,(R u121 Z3138 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1758,(R Z2483 u108 108),Z3525⟩,⟨Z936,(R u37 Z1906 37),Z2693,Z3975⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1200 32),(R u121 Z2096 121),(R u57 Z2924 57)⟩,⟨(R u65 Z450 65),Z1518,Z2356,Z3209⟩,⟨Z772,Z1791,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3666⟩,⟨Z990,(R u101 Z1941 101),Z2753,Z4007⟩⟩,⟨⟨⟨Z174,Z4131,Z174,Z174⟩,(R u57 Z1245 57),(R Z2167 u108 108),(R u121 Z2940 121)⟩,⟨(R u76 Z501 76),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R u63 Z2390 63),Z3319⟩,⟨(R u76 Z810 76),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3824⟩,⟨(R u85 Z1060 85),(R u101 Z1995 101),Z2792,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4083,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1107 85),Z2034,Z2839⟩,⟨⟨Z343,Z4155,Z343,Z343⟩,(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u37 Z2281 37),(R u92 Z3087 92)⟩,⟨(R u92 (R u76 Z599 76) 92),Z1730,Z2444,Z3491⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),Z2681,Z3916⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1169 85),Z2057,Z2888⟩,⟨Z404,(R u32 Z1501 32),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z684 14),Z1763,(R Z2487 u108 108),Z3550⟩,⟨(R u27 Z945 27),(R u37 Z1911 37),Z2697,Z3979⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4118,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨(R u14 Z466 14),Z1544,Z2367,(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z776,Z1799,Z2583,Z3690⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2767,Z4014⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4136,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1271 121),Z2183,(R u121 Z2944 121)⟩,⟨(R u27 Z528 27),(R u37 (R u1 Z1666 1) 37),(R u63 Z2399 63),Z3325⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2620 u59 59) u179 179),Z3868⟩,⟨(R u85 Z1065 85),(R u101 Z1999 101),Z2796,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4042,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2017,Z2806⟩,⟨⟨(R u76 Z187 76),Z4142,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2976 121)⟩,⟨(R u76 Z539 76),(R u101 (R u65 Z1698 65) 101),Z2412,Z3378⟩,⟨(R u85 (R u65 Z873 65) 85),Z1856,Z2643,Z3904⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4088,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1112 85),Z2045,(R Z2858 u127 127)⟩,⟨⟨(R Z352 u69 69),Z4162,(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),(R u101 Z2310 101),Z3105⟩,⟨Z618,Z1750,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3505⟩,⟨Z925,(R u101 Z1894 101),Z2686,Z3968⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4106,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u32 Z1190 32),(R u57 Z2067 57),Z2906⟩,⟨(R u1 Z420 1),(R u14 Z1510 14),(R u14 Z2342 14),Z3198⟩,⟨(R (R u14 Z693 14) u142 142),Z1774,Z2537,Z3644⟩,⟨Z968,(R u101 Z1934 101),(R u37 (R u21 Z2716 21) 37),Z3992⟩⟩,⟨⟨⟨Z141,Z4124,Z141,Z141⟩,Z1224,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2933 121)⟩,⟨Z479,(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z2380 u78 78),Z3304⟩,⟨Z786,Z1810,Z2591,Z3773⟩,⟨(R u92 Z1033 92),(R u37 Z1972 37),Z2774,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1081 21),Z2025,(R u63 Z2814 63)⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4146,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,(R u92 Z1326 92),(R Z2218 u108 108),(R u121 Z2980 121)⟩,⟨(R u76 Z547 76),Z1723,Z2421,Z3422⟩,⟨Z896,(R Z1869 u108 108),Z2674,Z3908⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4092,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1133 21),Z2049,Z2869⟩,⟨(R Z379 u136 136),(R (R Z1470 u31 31) u157 157),(R u101 Z2317 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨(R (R Z665 u69 69) u78 78),Z1755,Z2475,Z3521⟩,⟨Z930,(R u101 Z1901 101),Z2690,Z3972⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1196 32),(R u57 Z2080 57),Z2910⟩,⟨(R u65 Z443 65),(R u32 (R u14 Z1514 14) 32),(R u14 Z2347 14),Z3206⟩,⟨(R (R Z748 u31 31) u143 143),Z1785,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3661⟩,⟨(R Z983 u91 91),(R u101 Z1938 101),(R u101 (R u85 Z2742 85) 101),Z4000⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4128,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1235,(R Z2164 u108 108),(R u121 Z2937 121)⟩,⟨Z495,(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160),Z2387,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u32 (R u14 Z793 14) 32),Z1817,Z2606,Z3820⟩,⟨(R u21 Z1050 21),(R u101 Z1986 101),Z2778,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1104 85),Z2030,(R u63 Z2826 63)⟩,⟨⟨Z333,Z4151,Z333,Z333⟩,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2222,(R u121 Z3028 121)⟩,⟨(R u76 Z593 76),Z1727,(R Z2434 u127 127),Z3430⟩,⟨Z900,(R u37 Z1878 37),Z2678,Z3913⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4096,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),Z2054,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z401,(R u85 Z1493 85),Z2329,(R u121 Z3150 121)⟩,⟨(R u14 Z674 14),Z1760,(R Z2484 u108 108),Z3545⟩,⟨(R u27 Z941 27),(R u37 Z1907 37),Z2694,Z3976⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4115,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1201,(R u121 Z2100 121),(R u57 Z2925 57)⟩,⟨Z455,(R u14 Z1519 14),Z2358,Z3210⟩,⟨Z773,Z1796,Z2568,Z3668⟩,⟨Z992,Z1957,Z2764,Z4008⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4133,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 (R u27 Z1248 27) 57),Z2168,(R u121 Z2941 121)⟩,⟨Z505,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R u63 Z2392 63),Z3321⟩,⟨Z812,(R (R Z1840 u44 44) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3825⟩,⟨(R u85 Z1061 85),(R u101 Z1996 101),Z2793,Z4031⟩⟩⟩,⟨⟨⟨⟨Z35,Z4084,Z35,Z35⟩,(R u85 Z1108 85),Z2035,Z2842⟩,⟨⟨Z344,Z4156,Z344,Z344⟩,(R u92 (R u76 Z1434 76) 92),(R u37 Z2287 37),(R u92 Z3091 92)⟩,⟨(R u92 (R u76 Z603 76) 92),Z1732,Z2450,Z3495⟩,⟨Z906,(R u101 Z1889 101),Z2682,Z3962⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1171 85),Z2058,Z2897⟩,⟨Z405,(R u32 (R u14 Z1503 14) 32),(R u14 Z2336 14),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z685 14),Z1765,Z2488,Z3613⟩,⟨Z946,(R u37 Z1913 37),Z2698,Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4119,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1215,Z2117,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z469,(R (R Z1547 u78 78) u96 96),Z2369,(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨Z777,Z1800,Z2586,Z3694⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1961 37),Z2768,Z4017⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4137,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1282 u91 91),Z2188,(R u121 Z2945 121)⟩,⟨(R u27 Z529 27),(R u37 (R u1 Z1672 1) 37),(R u63 Z2401 63),Z3327⟩,⟨(R u21 (R u1 Z847 1) 21),Z1845,Z2626,Z3897⟩,⟨(R u85 Z1066 85),(R u101 Z2000 101),Z2797,Z4038⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
