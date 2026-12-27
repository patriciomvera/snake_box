import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623329876) (lf 57349) (lf 57349)) (lf 385069) (lf 119311307415701) (lf 2007219)) (node (lf 112161729912964) (lf 106114751733905) (lf 139103322218715) (lf 9445881521099734106334)) (node (lf 118207768879239) (lf 11732696719620923932718) (lf 55531981545509) (lf 3309873)) (node (lf 15100813457) (lf 15906611405) (lf 132507057823949) (lf 105562780467216))) (node (node (node (lf 9463472261) (lf 138553766936676) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 119311441748167) (lf 2007269)) (node (lf 7674638247921714299016) (lf 12684927125) (lf 69825364451415) (lf 1157564759124345056)) (node (lf 17593863929864) (lf 140750441808032) (lf 57731273252903) (lf 3162439)) (node (lf 15369347237) (lf 16040730831) (lf 69826572574799) (lf 123155503644696))) (node (node (lf 4764917767) (lf 16040468655) (lf 123159866671256) (lf 17114833147)) (node (lf 46730922074131) (lf 100617327796375) (lf 17114587355) (lf 3227913)) (node (lf 14698373275) (lf 56630687883271) (lf 9076870067985174806694) (lf 3342673)) (node (lf 96218610196615) (lf 132506252353743) (lf 140203773255855) (lf 139649252048936))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 68725987057755) (lf 141304224653501)) (node (lf 47830433718291) (lf 12953559227) (lf 141302345490649) (lf 3309861)) (node (lf 1318945) (lf 14631420108) (lf 128108541542568) (lf 3162479)) (node (lf 26940786647049) (lf 5839151123) (lf 9445818464107210014896) (lf 126456722931776)))) (node (node (node (node (lf 1106053) (lf 125358687682646) (lf 1106053) (lf 1106053)) (lf 1433773) (lf 9003002018649834406036) (lf 2023603)) (node (lf 13892722831) (lf 1466419) (lf 139103322218701) (lf 1153061708850118878)) (node (lf 118209782145171) (lf 35738289045536) (lf 486445941139456036) (lf 3326259)) (node (lf 123708011454609) (lf 1695823) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 10000375941) (lf 139653412798566) (lf 10000375941) (lf 10000375941)) (lf 15906349229) (lf 8191327264458147414166) (lf 17114783927)) (node (lf 1204243) (lf 134152365310100) (lf 12913288357382577635406) (lf 3162371)) (node (lf 119307817394325) (lf 55531042021381) (lf 495453140528414790) (lf 3293511)) (node (lf 1368103) (lf 16040845519) (lf 13503521126143398363182) (lf 138548666662936))) (node (node (lf 13355786375) (lf 1071953480082833550) (lf 8255152219) (lf 17114816699)) (node (lf 46730922074117) (lf 1107986125593821334) (lf 17114587343) (lf 3244303)) (node (lf 6241345557) (lf 118211393151111) (lf 57731273498665) (lf 3318163)) (node (lf 127004935774343) (lf 123709085556881) (lf 62129856946257) (lf 117659958689846))) (node (node (lf 92918464454791) (lf 91882494649641645491191824) (lf 8389369947) (lf 9445872513900345131196)) (node (lf 47832446984211) (lf 16980123837) (lf 9445746397716005191840) (lf 3227943)) (node (lf 4362346513) (lf 7315529805) (lf 68727060930661) (lf 3309935)) (node (lf 468400752277356552) (lf 14295916691) (lf 9445818463007429755056) (lf 1736788)))) (node (node (node (node (lf 1089541) (lf 139652339056726) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 1761367) (lf 1859795)) (node (lf 927837190414786694) (lf 1499315) (lf 1135030266232520908) (lf 141304359002305)) (node (lf 118209782145159) (lf 4362469408) (lf 130307497435301) (lf 3277119)) (node (lf 55528088969221) (lf 6375989319) (lf 1135039063399366828) (lf 138548129792016))) (node (node (lf 13221798021) (lf 4228259887) (lf 9076798001593970114710) (lf 2056315)) (node (lf 3422740499) (lf 34638307680295) (lf 123710025162959) (lf 3252619)) (node (lf 7969714099905612644488) (lf 117111747289221) (lf 128108608413863) (lf 3244363)) (node (lf 56628540153895) (lf 62128917192783) (lf 132507192058063) (lf 1376296))) (node (node (lf 13355901063) (lf 62125695688745) (lf 8255135771) (lf 68727732019293)) (node (lf 14295408787) (lf 4228341811) (lf 53332690051105) (lf 3277079)) (node (lf 50579682574348) (lf 126457663250566) (lf 7584161893) (lf 3228003)) (node (lf 127005875298439) (lf 1080978823360118928) (lf 508967238281003088) (lf 131953610063926))) (node (node (lf 92919001325701) (lf 106114751783057) (lf 68725987057741) (lf 9445872510601273245884)) (node (lf 10256777044238822162438) (lf 35738356244535) (lf 1859683) (lf 3162411)) (node (lf 53328528744465) (lf 7315628109) (lf 68727060930605) (lf 3187075)) (node (lf 128104984289445) (lf 51132995624981) (lf 811091) (lf 1884262)))) (node (node (node (node (lf 4630618117) (lf 138553498501216) (lf 4630618117) (lf 4630618117)) (lf 486415151055273996) (lf 51682885648406) (lf 16980549861)) (node (lf 2951695233922430500872) (lf 12282388627) (lf 69825498701915) (lf 141304224686305)) (node (lf 144128933447761928) (lf 106115489988768) (lf 9003056068993060733092) (lf 3195205)) (node (lf 125905692598437) (lf 7449731087) (lf 1957999) (lf 105563317338136))) (node (node (lf 2617319431) (lf 7449600047) (lf 123709622493337) (lf 8523833435)) (node (lf 14161207443) (lf 34088551858214) (lf 15101321423) (lf 3326211)) (node (lf 972865490711117960) (lf 125358017388676) (lf 9076870068535266394278) (lf 3178833)) (node (lf 10846928735012546469894) (lf 62128917192721) (lf 132507191861423) (lf 125355600674856))) (node (node (lf 13745036271623) (lf 62125695672361) (lf 16846119067) (lf 68727664902236)) (node (lf 14295408773) (lf 16845873339) (lf 53332622934048) (lf 3211553)) (node (lf 87971266216078) (lf 181425459019852) (lf 132506789404901) (lf 3195245)) (node (lf 1384489) (lf 5839167571) (lf 132507192107217) (lf 116561118134336))) (node (node (lf 756688309476966532) (lf 97318390276241) (lf 6241820749) (lf 69827176546398)) (node (lf 10268893319) (lf 69823350956079) (lf 15436906723) (lf 3309867)) (node (lf 10805780625) (lf 14027432077) (lf 13429734148748914294828) (lf 3342715)) (node (lf 8560081976655523119240) (lf 46734747664404) (lf 2023669) (lf 117661971955796))))) (node (node (node (node (node (lf 155653) (lf 138552693194836) (lf 155653) (lf 155653)) (lf 483373) (lf 121510330671253) (lf 2056439)) (node (lf 1216014783430647814) (lf 132504104607913) (lf 139103053766869) (lf 1153061709118619886)) (node (lf 118209782161559) (lf 11732696719070832541742) (lf 59930430971973) (lf 3326257)) (node (lf 15101075617) (lf 14832738445) (lf 132507057823917) (lf 1179664))) (node (node (node (lf 10000343173) (lf 139653278580836) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 135804653084887) (lf 2007253)) (node (lf 7674638256168252850316) (lf 103366039732372) (lf 69825364418639) (lf 1157564759124345024)) (node (lf 88520954929301) (lf 1153027620096835744) (lf 61029808365639) (lf 3211591)) (node (lf 125905692565637) (lf 14966972615) (lf 69826572574767) (lf 125354526933016))) (node (node (lf 4765048839) (lf 11745419407) (lf 1794139) (lf 16980599003)) (node (lf 5704425491) (lf 100617260679318) (lf 140202699579599) (lf 3326217)) (node (lf 119859250946194) (lf 1468220762757849094) (lf 1908841) (lf 3162451)) (node (lf 127005338443943) (lf 123709085573265) (lf 1080995317645164718) (lf 105565330604086))) (node (node (lf 9739988966106397196292) (lf 62125695639569) (lf 6510321755) (lf 141304224522429)) (node (lf 30238247673863) (lf 139101174472891) (lf 141302345441489) (lf 3326245)) (node (lf 2214797329) (lf 1679437) (lf 131957033582760) (lf 3211631)) (node (lf 468400752277372964) (lf 12470404365078758055954) (lf 8892402629997261095088) (lf 131954281152576)))) (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 1532077) (lf 9002984002601856041108) (lf 2056419)) (node (lf 11745222791) (lf 3959873587) (lf 139103053717709) (lf 1148555360443678942)) (node (lf 12282159239) (lf 4362584112) (lf 468429893160960036) (lf 3162431)) (node (lf 1008911880453030032) (lf 5436465223) (lf 139104127590605) (lf 125353990062096))) (node (node (node (lf 13221601413) (lf 138554572243056) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 9076798002144061571222) (lf 16577781975)) (node (lf 1543675923) (lf 1098981675118133396) (lf 123710025195735) (lf 3187075)) (node (lf 119307280490633) (lf 1459212463857246212) (lf 495453140528414758) (lf 3342663)) (node (lf 30239724216359) (lf 16040714383) (lf 13503584177088541343790) (lf 139648178307096))) (node (node (lf 11208351879) (lf 1450033) (lf 6376087635) (lf 16846119099)) (node (lf 5704425477) (lf 135252212498582) (lf 9371954918371161194702) (lf 3162391)) (node (lf 6241394709) (lf 127007486173319) (lf 7584161895) (lf 3342687)) (node (lf 100617059360903) (lf 132506252353681) (lf 62129856946225) (lf 123157516910646))) (node (node (lf 92919001325703) (lf 106114751783081) (lf 53332555767885) (lf 9445872513900345000124)) (node (lf 47832446984199) (lf 139101174472877) (lf 9445746397716005126304) (lf 3260711)) (node (lf 6509830161) (lf 6241755205) (lf 62129722662989) (lf 3342703)) (node (lf 97318121824421) (lf 14698602707) (lf 1007715) (lf 1753174)))) (node (node (node (node (lf 872488965) (lf 125359358771296) (lf 872488965) (lf 872488965)) (lf 3288703013) (lf 52232641470487) (lf 1859763)) (node (lf 1187857) (lf 1532083) (lf 1135030266232471756) (lf 141304358904033)) (node (lf 1253401) (lf 106115557105825) (lf 9003074085041039229124) (lf 3326271)) (node (lf 1315075283132653572) (lf 7449731143) (lf 1080994217999302828) (lf 139647641436176))) (node (node (lf 7231862348606289805445) (lf 7449485359) (lf 123709622509781) (lf 8523849851)) (node (lf 5570224147) (lf 34638307680279) (lf 140202833862871) (lf 3260675)) (node (lf 972865490711134356) (lf 125907840311429) (lf 131407143526599) (lf 3260747)) (node (lf 56627600613383) (lf 53331750412305) (lf 132507192058031) (lf 116559507521576))) (node (node (lf 13356032135) (lf 62126769446959) (lf 4501428942933745877018) (lf 68727664902236)) (node (lf 10268876933) (lf 8254906427) (lf 53332689952801) (lf 3293463)) (node (lf 10805797015) (lf 647245) (lf 62129454227497) (lf 3309923)) (node (lf 819750800968704134) (lf 1080987069898670224) (lf 508967238281003056) (lf 138550679928886))) (node (node (lf 92919001391241) (lf 132504104607919) (lf 6510321741) (lf 2089087)) (node (lf 10268893331) (lf 69823350956091) (lf 6913040483) (lf 3195179)) (node (lf 53330676293657) (lf 14027432133) (lf 62129722466349) (lf 3195259)) (node (lf 128104447385737) (lf 51132995510293) (lf 811059) (lf 1966192)))) (node (node (node (node (lf 2483200005) (lf 139653010145376) (lf 2483200005) (lf 2483200005)) (lf 11879686309) (lf 47834259308566) (lf 16980549845)) (node (lf 2951695242168969052172) (lf 12550824083) (lf 53332690001999) (lf 141304224686273)) (node (lf 17593863946260) (lf 140750441906352) (lf 9003074083391570215076) (lf 3227973)) (node (lf 11342749829) (lf 4058707078566841466894) (lf 69826572574823) (lf 1245208))) (node (node (lf 4764803079) (lf 7449468943) (lf 123159866687700) (lf 8523833403)) (node (lf 7748434236364146507923) (lf 34088551858198) (lf 17114603743) (lf 3350935)) (node (lf 1270064576834265106) (lf 125358554259588) (lf 8781695141208057757862) (lf 3211601)) (node (lf 10847144907794660253702) (lf 12396716473473078771788) (lf 140203773452495) (lf 126455112319016))) (node (node (lf 22541666164743) (lf 35737416605713) (lf 9224371956933029675162) (lf 8389492828)) (node (lf 954846693886673028) (lf 12550824091) (lf 436900847076114464) (lf 3178789)) (node (lf 122056529363086) (lf 1695949) (lf 128108608659625) (lf 3244397)) (node (lf 26940786663461) (lf 6107603027) (lf 132507192107185) (lf 117660629778496))) (node (node (lf 9887797121270329483268) (lf 132503030833321) (lf 8389369941) (lf 69827176546366)) (node (lf 12282175639) (lf 69823216705591) (lf 1876069) (lf 3326251)) (node (lf 12953329817) (lf 14832738501) (lf 13429788193594314162220) (lf 83572547584016)) (node (lf 1044928033423917192) (lf 50583239688212) (lf 2056437) (lf 123159530176596))))) (node (node (node (node (node (lf 155655) (lf 139652204838996) (lf 155655) (lf 155655)) (lf 483375) (lf 9003002018649834406084) (lf 2023651)) (node (lf 9731956871) (lf 132504104607889) (lf 123709890928845) (lf 1153061709118619870)) (node (lf 12282159251) (lf 1581121) (lf 59930162274341) (lf 3227955)) (node (lf 106113677861009) (lf 15906480269) (lf 139104396091597) (lf 116557896908816))) (node (node (node (lf 11074084997) (lf 131956831289446) (lf 11074084997) (lf 11074084997)) (lf 15906218149) (lf 122610110881943) (lf 17114783975)) (node (lf 7674638256168252850312) (lf 134153036513444) (lf 12913153249393756520526) (lf 1157564758318907584)) (node (lf 88520954929289) (lf 1613893) (lf 56631493189671) (lf 3227975)) (node (lf 15369281669) (lf 16040714439) (lf 69826438291535) (lf 126454038577176))) (node (node (lf 10134560903) (lf 16040452263) (lf 6376104027) (lf 16980598971)) (node (lf 1677893637) (lf 135252212596902) (lf 14967038159) (lf 3293453)) (node (lf 2214813717) (lf 1468229558850871302) (lf 62129454243941) (lf 3211615)) (node (lf 100616656707719) (lf 132505178595473) (lf 1144045712428351662) (lf 1490998))) (node (node (lf 9740061023700435124228) (lf 62126769446929) (lf 68725718605909) (lf 139104127525053)) (node (lf 47830433718279) (lf 16980091067) (lf 9445746397716005191888) (lf 3162407)) (node (lf 4362346521) (lf 5436448837) (lf 131957033566376) (lf 3244399)) (node (lf 468396903785332744) (lf 14430150867) (lf 9445818464107209818288) (lf 138551351017536)))) (node (node (node (node (lf 1204359) (lf 131955757547606) (lf 1204359) (lf 1204359)) (lf 1532079) (lf 9003002017000365523092) (lf 2056403)) (node (lf 13892706439) (lf 3691405331) (lf 1008927827197329612) (lf 141304359002353)) (node (lf 14429642887) (lf 4362584096) (lf 486445941139210276) (lf 3211583)) (node (lf 1351717) (lf 6376005711) (lf 139104127590573) (lf 126453501706256))) (node (node (node (lf 11074183301) (lf 139654083887216) (lf 11074183301) (lf 11074183301)) (lf 1433647) (lf 9076770979996205891734) (lf 16577781943)) (node (lf 3422724115) (lf 134153036398740) (lf 140202833862875) (lf 3195139)) (node (lf 119307817394313) (lf 1459221259950268420) (lf 468430992672604198) (lf 3162443)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 13503584176538181550126) (lf 100066832859176))) (node (node (lf 13355835527) (lf 35737416622121) (lf 8255168603) (lf 1144052860663316666)) (node (lf 10268876947) (lf 1107986125593821334) (lf 1843297) (lf 3211543)) (node (lf 6241296397) (lf 127008023044231) (lf 62129454243881) (lf 3162467)) (node (lf 127005875364007) (lf 1080987069898670284) (lf 62129856716849) (lf 125356540198966))) (node (node (lf 84122371432581) (lf 97318524493969) (lf 68725987057749) (lf 9445872513899808129212)) (node (lf 10256632912558071889926) (lf 16980091053) (lf 9445746397715736690848) (lf 3309863)) (node (lf 6510092321) (lf 7315497029) (lf 62129722662957) (lf 3252619)) (node (lf 92919941079177) (lf 14430134419) (lf 1007699) (lf 1835104)))) (node (node (node (node (lf 1409359877) (lf 126458870415456) (lf 1409359877) (lf 1409359877)) (lf 7315267629) (lf 52232641372183) (lf 1728691)) (node (lf 44532435656713) (lf 1466515) (lf 1826911) (lf 141304358904001)) (node (lf 18143619768341) (lf 141300197728433) (lf 9003074085041039229092) (lf 3350935)) (node (lf 1315106069726666756) (lf 5302181903) (lf 1135039063399170220) (lf 92369177608216))) (node (node (lf 1105927) (lf 4228243495) (lf 119311441764505) (lf 8389615707)) (node (lf 10134659219) (lf 30239992635415) (lf 15101321431) (lf 3293443)) (node (lf 972861642219094152) (lf 125908377182341) (lf 131407143297191) (lf 3293515)) (node (lf 56628540203047) (lf 62128917192781) (lf 140203907735759) (lf 117659019165736))) (node (node (lf 7305658333200028598407) (lf 35737416605737) (lf 14967087323) (lf 8389607532)) (node (lf 117108257235077) (lf 8254873627) (lf 53332622934096) (lf 3326231)) (node (lf 10805797007) (lf 745549) (lf 7047258153) (lf 3342691)) (node (lf 1035923583082487942) (lf 1080987069898653840) (lf 508967238012370992) (lf 139650191573046))) (node (node (lf 684626317392527492) (lf 132503030849681) (lf 8389402717) (lf 69827243532351)) (node (lf 100615582834835) (lf 35738356211759) (lf 194620404039779) (lf 3244331)) (node (lf 53330676293649) (lf 14832771277) (lf 68726792429645) (lf 3219847)) (node (lf 792726454291169416) (lf 50583239802948) (lf 679987) (lf 2064508)))) (node (node (node (node (lf 4630683653) (lf 126459138850916) (lf 4630683653) (lf 4630683653)) (lf 12685025453) (lf 51682885550102) (lf 2072821)) (node (lf 6493974569610265067656) (lf 12685041829) (lf 69825498701911) (lf 141304224555201)) (node (lf 13745371906056) (lf 140750441906336) (lf 9003074085041038983332) (lf 3293509)) (node (lf 15369314469) (lf 14027448519) (lf 62129856897103) (lf 116558433779736))) (node (node (lf 1543626759) (lf 11879702695) (lf 119311374647448) (lf 8255135803)) (node (lf 1220629) (lf 30239925518358) (lf 140202699612375) (lf 3178761)) (node (lf 12550627475) (lf 1630279) (lf 9076843046387410583718) (lf 3244369)) (node (lf 10847144912193109417990) (lf 12396644407632502292496) (lf 140203773452463) (lf 131952670539816))) (node (node (lf 13745036271621) (lf 62126769446957) (lf 1810525) (lf 141304224768221)) (node (lf 1237015) (lf 16845856923) (lf 53332622835744) (lf 3195173)) (node (lf 122056529330318) (lf 1794253) (lf 132506789404841) (lf 3309933)) (node (lf 22542605918217) (lf 5704933395) (lf 132507057660081) (lf 123158187999296))) (node (node (lf 95117487743109) (lf 106114751766673) (lf 8389369933) (lf 69827176415294)) (node (lf 14429659287) (lf 69823216672815) (lf 59930162520133) (lf 3178801)) (node (lf 15100813465) (lf 15906480325) (lf 13429788191944442740780) (lf 92368640737296)) (node (lf 1044931881915957384) (lf 117112149942421) (lf 2007267) (lf 125358553464916))))) (node (node (node (node (node (lf 141838207991812) (lf 123159664394326) (lf 141838207991812) (lf 141838207991812)) (lf 163831125229612) (lf 8117540287063797563540) (lf 2023635)) (node (lf 11745239183) (lf 8855234388183685070992) (lf 139103322218709) (lf 1153061709118554334)) (node (lf 14429642899) (lf 35738356162593) (lf 486445941139456068) (lf 3309875)) (node (lf 123708011454617) (lf 8707854109071898083468) (lf 139104396091565) (lf 117657408552976))) (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 12684992653) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 7674638256168252833928) (lf 134153036513428) (lf 12913288357932669026382) (lf 1157563658807279808)) (node (lf 119307280507017) (lf 55531042086981) (lf 61029808136231) (lf 3260743)) (node (lf 1026915284316102788) (lf 13893165199) (lf 69826438291503) (lf 131951596797976))) (node (node (lf 11208302727) (lf 16040452239) (lf 6241869907) (lf 17114816731)) (node (lf 5704458261) (lf 135252212596886) (lf 17114587351) (lf 3211535)) (node (lf 1812111373) (lf 127008023109831) (lf 7047274597) (lf 3277151)) (node (lf 127005875314855) (lf 132506252353741) (lf 1974385) (lf 116560447045686))) (node (node (lf 84122371432583) (lf 91882494582086001678942224) (lf 6241869909) (lf 9445872513900345131228)) (node (lf 47832447000599) (lf 12953559213) (lf 8302034753247350751392) (lf 3211559)) (node (lf 6509830169) (lf 6241787981) (lf 1941613) (lf 3285391)) (node (lf 468400752277372936) (lf 14698586323) (lf 9445818464106941382832) (lf 139650862661696)))) (node (node (node (node (lf 9798992004) (lf 138552827412566) (lf 9798992004) (lf 9798992004)) (lf 12483674284) (lf 9003002018649834291348) (lf 2056371)) (node (lf 13892968591) (lf 1378133375436873746) (lf 1135030266232520916) (lf 141304359002337)) (node (lf 14429905047) (lf 35738289045536) (lf 130307497681061) (lf 3244351)) (node (lf 55528357437477) (lf 7449747535) (lf 130307497500845) (lf 131951059927056))) (node (node (node (lf 13221666949) (lf 139654889193596) (lf 13221666949) (lf 13221666949)) (lf 3288719399) (lf 9076798002144061472918) (lf 16577650871)) (node (lf 5570207763) (lf 1499191) (lf 15101321435) (lf 3227907)) (node (lf 720660063086346376) (lf 125908377247941) (lf 495453140528185382) (lf 3195211)) (node (lf 30239321546759) (lf 1712209) (lf 140203907735783) (lf 105564391079976))) (node (node (lf 11208417415) (lf 26941189333009) (lf 6376087579) (lf 2072701)) (node (lf 117108257235091) (lf 1531963) (lf 53332690051153) (lf 3227927)) (node (lf 17593931038732) (lf 117661570228358) (lf 7047274537) (lf 3195235)) (node (lf 127005338427527) (lf 1008921229322190992) (lf 62129722499121) (lf 126456051843126))) (node (node (lf 92918464454789) (lf 132503030849705) (lf 6510321749) (lf 9335178535360133824700)) (node (lf 10256777027746147745798) (lf 1135012671898730668) (lf 9445746396616225063072) (lf 3326247)) (node (lf 35736342700049) (lf 5167947789) (lf 68727060930637) (lf 3162491)) (node (lf 97318121808009) (lf 1744981) (lf 1007667) (lf 1867876)))) (node (node (node (node (lf 4630585349) (lf 131956428636256) (lf 4630585349) (lf 4630585349)) (lf 7315234853) (lf 51682885648454) (lf 9224480056518695862450)) (node (lf 2951623176328392572936) (lf 12550856883) (lf 53332690034775) (lf 141304358772929)) (node (lf 13745439023113) (lf 141300197728417) (lf 8707908163813707907236) (lf 3178821)) (node (lf 11611218085) (lf 7449862223) (lf 1135037413527748780) (lf 100065759117336))) (node (node (lf 1543577607) (lf 7449468967) (lf 123709622509721) (lf 8389615675)) (node (lf 10403094675) (lf 34638307581975) (lf 140202833862863) (lf 3318163)) (node (lf 972865490711134344) (lf 116561924366468) (lf 9076870068535266394310) (lf 3342667)) (node (lf 56628540137479) (lf 53331750395921) (lf 140203907735727) (lf 123156577386536))) (node (node (lf 1122313) (lf 26941055115281) (lf 14832853147) (lf 8389607516)) (node (lf 14295441557) (lf 549473243359494170) (lf 436900847076114464) (lf 3277083)) (node (lf 14966595735) (lf 745551) (lf 7584161833) (lf 3178861)) (node (lf 1035927981531652230) (lf 1728595) (lf 508966138500743216) (lf 1572928))) (node (node (lf 756683911430455428) (lf 106114751766697) (lf 68725718556749) (lf 69826438225983)) (node (lf 118207768879251) (lf 69823350956087) (lf 15504023779) (lf 3260715)) (node (lf 10625756967207516176400) (lf 15906513101) (lf 68726792429613) (lf 3309947)) (node (lf 1044931881915957412) (lf 50583239802900) (lf 67076786634802) (lf 2080894)))) (node (node (node (node (lf 4630814725) (lf 131956697071716) (lf 4630814725) (lf 4630814725)) (lf 11879686285) (lf 122610110882003) (lf 16443547861)) (node (lf 7674566190327676371080) (lf 12013838485) (lf 69825498701903) (lf 141303419248833)) (node (lf 17593863946248) (lf 1153027620096835744) (lf 1892455) (lf 3342661)) (node (lf 125905424130181) (lf 14966989007) (lf 62129856897071) (lf 117657945423896))) (node (node (lf 2617434119) (lf 11879702671) (lf 123159866687640) (lf 13946306041455445753914)) (node (lf 1677893651) (lf 34088551759894) (lf 14967070935) (lf 3211529)) (node (lf 14698111123) (lf 56630687948871) (lf 9076870068535266164902) (lf 3293521)) (node (lf 100617059377319) (lf 12396716465226540220432) (lf 131407143362735) (lf 138549740404776))) (node (node (lf 22541666164741) (lf 35737416572945) (lf 53332555817045) (lf 141304224768189)) (node (lf 30238247673875) (lf 1126003273486450842) (lf 53332488618016) (lf 3227941)) (node (lf 122056126677134) (lf 1794255) (lf 132506789388457) (lf 3342701)) (node (lf 26940786663433) (lf 6107619411) (lf 9445818464107210014928) (lf 125357211287616))) (node (node (lf 94567664820356) (lf 132504104607917) (lf 123709890978005) (lf 69826371108926)) (node (lf 100615582834823) (lf 11732417495893935570990) (lf 59930162520101) (lf 3211569)) (node (lf 12953329809) (lf 13758931085) (lf 139104396091621) (lf 100065222246416)) (node (lf 1044931881915941000) (lf 121510599237781) (lf 2007251) (lf 126458065109076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20c619f849b082d 0x20ce3e7854b0fa1 0xb0e16186090595 0xa8e15186010559) (w 0x19f2156c291058d 0xf6420c42cb8c66 0x194c2f683f48c03 0x20de2f6867c906b)) (q (w 0x19b633885fb0cd9 0x19c631384c3084d 0x20e629685f30579 0x145e28b85fd0a39) (w 0x19ea28ec0e70235 0x65c2c9483b8b36 0xff41be82ab033a 0x183434043fd8c2a))) (q (q (w 0xbc19c483d8c0e 0x199c20284090afe 0x20fe1f3861b0c86 0x1062420c5ef0575) (w 0x17fc20348438bea 0x18342044407881e 0x199a207c61b0cce 0xfda422c61b0c82)) (q (w 0x189c215484787b2 0x195a425c0fd1093 0x3e4007484d8c66 0x181c217484f81e6) (w 0x1d9c37544298852 0x20640c187e4885f 0x21460bd81368dd7 0x19aa429c4f30a51)))) (q (q (q (w 0x102242ac6410d22 0x15fc422485781ae 0x1ef43e087bf0f72 0x1dd439748598f66) (w 0x20c1ac86c710b7 0x1904335485d8002 0xba430e885490bf 0x1904176866a90c3)) (q (w 0x10e43f448638d1e 0x10dc3f548658fda 0x21443ee48678fda 0xb1a428c13702fa) (w 0xb5409d48698c52 0x18bc163413b88a2 0x1146319867885ab 0x19e2435c4b50855))) (q (q (w 0x21be20b886d8bda 0xfea438c17b02b1 0x1904334487388de 0x215e311885690eb) (w 0x217a43bc2f70cf9 0x191416f48798d1e 0x21f62a3881290f7 0xa9a43fc197041d)) (q (w 0x9dc10748818c12 0x221614183229107 0x1fa2443c5670cdd 0x125426d488981ae) (w 0x222e2bf866c89b7 0x53a35bc6b70da5 0x1d2439a40138026 0x53e10383590df2))))) (q (q (q (q (w 0xbac369c5b7041d 0xa54153488d85c6 0xe64437488f81a2 0xa0c18d4399872a) (w 0x22462db85e090df 0x1874449c2e90cd5 0x225e0bd8320912b 0x1bee10386bb0df5)) (q (w 0xb0a44cc3e50811 0xf641fc489b838a 0x227e174831a913b 0x212a450c645041d) (w 0x1db4367484b898e 0x1b5635d86d48d9f 0xb0a451c2f7061d 0x11b43d448a5837e))) (q (q (w 0x22a625a8428914f 0x116a455c6390cf9 0x5ec09748ad8c86 0x22c624484e4915f) (w 0x81a459c6290591 0x166c33f46f98df2 0x13cc2cd8528916b 0x22e62fd8684916f)) (q (w 0x3a45dc62f0591 0x195a45ec0ff01ea 0xbdc15c48bf88ea 0x230e13283109183) (w 0x1d8a325c64b0c2d 0x16a4462c35910b6 0x23263208680918f 0x1bd4465c76d0d5d)))) (q (q (q (w 0x8942ca48cd800e 0x83a467c5130a32 0x1cc2468c2e505da 0x232e1ac80071196) (w 0x1cc2469c87f0551 0x17ac28448d58eda 0x236624e841691af 0x1ae246dc58b0a29)) (q (w 0xa5405d46b98d76 0xfd42f885068d77 0xfd4192851291bb 0x2386319865291bf) (w 0x17841ce858906c1 0x8842ef48e38bce 0x177c2cb88e58bce 0x239e324820e8b2f))) (q (q (w 0x1952474c0e70839 0x92c18848eb8ae2 0x1952477c5e711db 0x37408f48f18b96) (w 0x23d61dc84dc91e7 0x1a47bc3af09bd 0xc6a357c6b10d5e 0x15a43f946b1847a)) (q (w 0x18408f48f98fde 0x192e1f5864a91f7 0x194a47ec6fb0ed5 0xa4415248ff86da) (w 0x240e0e1820e9203 0x81a482c3290fdd 0x1bd410348cd919a 0x241e2f982b88deb)))))) (q (q (q (q (q (w 0x24261fb85ed0ca5 0xd62485c5eb0a0d 0xb8410747318e62 0x183c16c88d2921b) (w 0x243e2f6865691a7 0x88c153491187ea 0x244e1dc87828447 0x19f248ac58d0a29)) (q (w 0x1aa400349178bde 0x11bc1fb46a98d56 0x246623784d88d57 0x107248dc16709b1) (w 0x1304345491d81ba 0x248624a84d8923f 0x46a491c0e3023d 0x19043414925817a))) (q (q (w 0x24a60bf8786924f 0x8e42d482f311f9 0xaf2495c6790cfa 0x1462496c41b0bea) (w 0x15a4329492f866a 0x1ed424e87c09263 0xfa414c86169267 0x24de2378846926b)) (q (w 0x10aa49cc0bd07ed 0xb6c30b493b87ca 0x216c3a242db85ba 0x24f6254885b86b2) (w 0x1dfa49fc6490d15 0x3cc0a1494184ca 0xb9c486494382b6 0x25161f2840a921b)))) (q (q (q (w 0xc324a3c1650621 0x11ec32b494982c2 0x253623d88469297 0x253e2f383770bc1) (w 0x254620d85f10a51 0xc8418e82711219 0x2556174831c92a7 0x19a4307821b0549)) (q (w 0x21c05249578442 0x256e2cd867892b3 0xa1a4aec47b07ed 0xc8418e8241043a) (w 0x2586258842692bf 0x258e31784b30d09 0x1a124b2c0610f05 0x13cc29549678976))) (q (q (w 0x1c663ba871892d3 0x18cc4a5496b8e76 0xa4c0d382a492db 0x14c164420b8416) (w 0x169c0a7496f80a2 0x17c429649718b4a 0x4e401282a892e7 0x17ac294497581a6)) (q (w 0x25e61e084ec92ef 0x13b24bdc4b509d9 0x1952276c3c10962 0x15a4286497d8ad2) (w 0x4dc011813292ff 0x260e11e83209303 0x19ac4c2c60f054d 0xfd41fc845d017a))))) (q (q (q (q (w 0x26260e682c4930f 0x21324b9c9730835 0x18a4162498b88ba 0x263e219893a931b) (w 0x264601180250545 0x1fc24b1c69712c5 0x15fc33449938a9e 0x265e024853c932b)) (q (w 0x11424ccc0d70815 0xc544ac499b8b36 0x17f430982a492b3 0x17f430982a8933b) (w 0x188c1f28998933f 0x268e1c280809343 0x243235cc6b9000d 0x260c16249a584e6))) (q (q (w 0x155c2aa881e9307 0x26a60e882c8934f 0x26ae31081a50551 0x1a0c4d6c2450589) (w 0xab24d7c6290c82 0x18b44c449b18c06 0x26ce31682ac9313 0x2122111c2230551)) (q (w 0x6a416149b58966 0x26e62cd85d2936f 0x26ee161824302b9 0x14b24dec23d0585) (w 0x18c433749bf89e6 0x270e31482ac9383 0x26be14889af11a1 0x1e0a4e2c8e70d05)))) (q (q (q (w 0x10224e3c7f304c6 0x90447349c9890e 0xbac171820e9397 0x273e27b8536939b) (w 0x102a4dec9bd0641 0x16dc47349d1804e 0x1c6a4e9c6890d0a 0xcb446ac35911aa)) (q (w 0x275e2b4856f13ab 0x21a24ecc5570fe5 0x274a4edc29101f6 0x269418e49dd8c4a) (w 0x182c28d49a58642 0x1a124f0c66713bf 0x180c34449e391ce 0x10d44d046878d0e))) (q (q (w 0x218e30e88628d13 0x236a4d0c10b1135 0x186448a48db8c32 0x24be30f892e922b) (w 0x27824ccc6231331 0xbb44ab49e18c32 0x234e2fd88d292af 0xe624f2c17f0639)) (q (w 0x18744c343998946 0x1ad635a8006930f 0x1a356c6ad000d 0x1bc410340078d66) (w 0x1bc637982068d67 0xa3a103c6f7040d 0x1c1c14746f38e0a 0xa3e384828e8def))))))) (q (q (q (q (q (q (w 0xd62382c72d06b1 0x1ccc1ac47078e5e 0x1cb639a83588e13 0xf8a1acc73706b1) (w 0x1d4427a43e38e86 0x1cce3aa84f48e5f 0x13d239ac74f09e9 0x1d3427a47378ea6)) (q (w 0x1d0e3bc863e89eb 0x18fa3a6c7730c7d 0x1dbc31f474f8eee 0x1c2e3b8870a8c7f) (w 0x1b92365c7710d95 0x1dc439046e58ee2 0x1d463b887608e43 0x1c12359c7710d65))) (q (q (w 0x1dc41f147058ee2 0x13d63b884f487c7 0x1b7231fc7710c7d 0x1dd43ac46dd8eea) (w 0x1ab63ba86ac8ea7 0x1c1a378c7750de1 0x1dd439a47078eea 0x1d363ba874c8e6b)) (q (w 0x1b7a360c76d0d81 0x1db437446df8eda 0x1c6e3b6871a8dd3 0x1bca392c76d0e49) (w 0x1db439746f38eda 0x1c9e3b387268e5f 0x81a003c767000d 0x1d9c38442078ece)))) (q (q (q (w 0x1b163a486c48e13 0x1ca238ec7490e39 0x1d2439f47298e92 0x1ad63a486b48e7f) (w 0x1c4a396c7490e59 0x1c5437147138e2a 0x1bbe38a86ee8dc7 0x1c0a361c7150d85)) (q (w 0x1c5414747038e2a 0x1c5630e8956851f 0xff23a4c35d107d 0x159c28d43fd8bfe) (w 0x15543f747558cb6 0x88c01281a68eb3 0x18b429e47618552 0x16041e385de8ecf))) (q (q (w 0x166c4db89688edb 0x1dc6114866a8edf 0xdf430687738b26 0x103c30d8409080e) (w 0xbbc1534775890e 0x1dde30786490446 0x6743bcc2950551 0x8541b6814e907f)) (q (w 0xaa24abc5090a16 0x187414889e78336 0x208c2a8882c93d3 0x1f342a887d093d7) (w 0x27be2a887ee93db 0x20923bbc5fb0eed 0x3a4f8c5470aa2 0x1dcc33349f3838a))))) (q (q (q (q (w 0x27d61e084e48ee7 0x272a4fbc06103d1 0xc743428687043a 0x272e31384c70642) (w 0x10324fbc26313ed 0xb415249f9864a 0x82e105829313f7 0x194a4fec7170655)) (q (w 0x232a4ffc5090bd6 0x137a500c3dd07b6 0x8942c94a03876a 0x281e02d8a00940b) (w 0x19ac15283811409 0x281630186090cd2 0x19b433582211141 0x6b40d988cc9143))) (q (q (w 0x28263208684919b 0xa9c0168225034d 0x19b4335860f054a 0x6340d481e29417) (w 0x28361488901058a 0x82e149820b054d 0x283e13e8271041d 0x14aa508c0df0d5d)) (q (w 0x284e279859b0362 0x78c50ac18f0df1 0x285e17e82b705f6 0xd62455c4991155) (w 0xd6250cc3b1076a 0x13742eb849f0ad6 0x1ad450b88ab1432 0x17c02d80df0d72)))) (q (q (q (w 0x19e250dc1210236 0x15ac2e84a1d8c72 0x286424c8a1c943f 0x287c1ac4a1d8b9a) (w 0x137424f84990cee 0x287e17d86fb143a 0x286433d863b0df5 0x482510c8ab0b9a)) (q (w 0x77c3578a23818a 0xaec15c80e301be 0x1cb439886f90516 0x6c44b44a2588e6) (w 0x1c36880f0944f 0x47c15b81e69453 0x28b606f88ca9457 0x13642cc84950d01))) (q (q (w 0x19ac2b3845d0ba6 0x28be313864110ea 0x1372518c6310cd5 0xc42519c5d50cee) (w 0x41c05d4a3584c2 0x31c1fb4a3787da 0x37c35a8a169473 0x28ac08d805f00b6)) (q (w 0xfdc02f8a06942f 0x281e23780c70242 0x137a51dc3b50762 0x59c51d8a3d88de) (w 0x28363178a0c9477 0x28fe396875d0af9 0x1ae2520c0e30d71 0x291602f8a4380b6)))))) (q (q (q (q (q (w 0x1ae414580df0575 0x63c0d781ab0df6 0x291e0f481e70322 0x37c524c28d0575) (w 0x292c5228a469497 0xa4408782c6948b 0x13f42fb4a478c5e 0x293e0d586f4949b)) (q (w 0x1362528c45f07e9 0x295622f8a538932 0x282252bc1bd03c5 0x296e3138a59898e) (w 0x164a52ec6271411 0xaea52fc6690702 0x131c3454a618bea 0x63402b81e894c7))) (q (q (w 0x299e322866a94cb 0x280a534c0890145 0x1a4452d4a0388d6 0x294e2318a5294d7) (w 0x286c05f86b91432 0x69a50dc05b00be 0xdfc0404a6d8436 0x1fdc50d87ee86ff)) (q (w 0x28cc3fb4a1b9456 0x29143f74a1b9436 0x28ce3fb88ab1432 0x7a40d7805f0d71) (w 0x291451f821703c6 0x118c239839706b2 0x175c2ea84df09ba 0x193c50d8a4b1466)))) (q (q (q (w 0x14240c8832a9437 0x28343e24a338a0e 0x155c0b38a1b0c3a 0x28343488a2e941b) (w 0x28362ab81670c3a 0x46a50dc0310671 0x14b2517c0df017e 0x292e2798a458362)) (q (w 0x2834537c3110fad 0x19aa506c7eb02ce 0x3642044a718702 0x29d605f86b494e7) (w 0x2834174816714dd 0x29de2f782b8941b 0xfda53cc6911411 0x159c2e84a7b88ba))) (q (q (w 0x5fc523877e94fb 0x159c1cb85d094ff 0x28460718a109503 0x1f5a541c24b0631) (w 0x287c5124a8584c2 0x137c222825904a2 0x287e3f784dd093e 0x287451082fb0df5)) (q (w 0x287612c8251143e 0x287e22e88550fed 0x1fda510c61d09be 0x287c26c4a2594f2) (w 0x287e30e8a25092a 0x18ac4118a271051 0x28842e68a1f0c4e 0x98454187d6943f))))) (q (q (q (q (w 0x29fc5424a21941a 0x155c50e8a2584c6 0x289450f87d6943b 0x28762ab8261143a) (w 0x288450e89290fb5 0x2834130826302ce 0x287617487d69253 0x24a650682611252)) (q (w 0x28bc08f80c51481 0x15a42834a0d8242 0x2886319897c943f 0x28962b484750cb5) (w 0x24a451d88030ffa 0xc0410387109477 0x18d446a8a32840f 0x11d432948d58bd6))) (q (q (w 0x175c1d883b511aa 0x18d449e48d58ad2 0x137a520c84d0cae 0x59c23a865b0b9e) (w 0x17da53cc9290fea 0x13142144a858516 0x2a2631b8656950f 0x1fba545c6270d15)) (q (w 0xfbc53c87f511aa 0x23562ab89291476 0x24a611882330cf5 0x28ee11882330cfd) (w 0x1aa253cc69110e9 0x141408f81e5007e 0xfd403080c90182 0x1cfc1ed83bf07ee)))) (q (q (q (w 0x15ec3ab875d0e0a 0x137c26c8369071a 0x2a3e34d8a5c951b 0x792548c7070e75) (w 0x2a4e02d811f007e 0x1bfa548ca91077d 0xda4134857b0ea6 0x1d5c2bd4a95842a)) (q (w 0x8541b48a978e0a 0x2a3610a8a8c9533 0x13641c68327140d 0x59c54688dd09be) (w 0x17c0f24a0791aa 0x2a6e10a8a96951b 0x8c41178a771251 0x2a7634a831e94ef))) (q (q (w 0x17ac27985a90cf1 0x80c1098957153f 0x1c1c37f876304d2 0x2a8e35986fc9543) (w 0x742864aa584d2 0x1f4434d831e954f 0x2aae17d82b89553 0x17cc10981db154a)) (q (w 0x2a441b285070a1a 0x17cc0ed82b8955b 0x2ab2557c5070a1a 0x2aa4556ca77152a) (w 0x29fa558c3050496 0xc145238ab1155a 0x8542bd4aad85d2 0x2aae1458aaa9563)))))))) (q (q (q (q (q (q (q (w 0x7419586b90e3d 0x14340c888ca9567 0x2ac0718a971566 0x2ad614882a6952f) (w 0x232254bc499152d 0x18ac2d78ab78d1a 0x2ae63e887cf0faa 0x2aee08f81df0579)) (q (w 0x12a255ec01d0241 0x2aa2254c6ad0e8a 0x2ab2554c2e914fe 0x1f12556c499071a) (w 0xedc090811f152e 0x291c556806104ae 0x2a3c3e84a97871a 0x2a3c3fb4aad8faa))) (q (q (w 0x137c54b84950fe6 0xd1c1b04a8f89b2 0x13cc30b87f10c86 0xa44283843109e2) (w 0x43c1b183650c5e 0x2a443e28a9907ca 0xd6254bc61d0fd2 0x2afe54980f10daa)) (q (w 0x2a5a560c1cd11a1 0x12641c6849511aa 0xbdc1b28aae952f 0x2a5c3eb8a911532) (w 0x2a5e24c838d11aa 0x13e254cc25f0fad 0x232414886170b5e 0xf9432086270d1a)))) (q (q (q (w 0x1fcc3f487f70f8a 0x1a3452e4aaf8c3a 0xb4437986f49587 0x2b065608828958b) (w 0x1a12563c24511a1 0x2b0c3fb4ac98c4e 0x289c3f04acb8fe6 0x189c46485990b5e)) (q (w 0x2b363f187e70d1a 0x2a3c54c8a971595 0x136424a8a0711aa 0x19ea503c16709be) (w 0x274a547c63b0b52 0x2a5e34a831b05ce 0x3a54cc5f30a59 0x1fd2565c1110212))) (q (q (w 0x8bc15f4a07940e 0x8c415c4acf8462 0x2b4e27985f695a3 0xc9c46e4ad58b52) (w 0x1cf41df4ad78aea 0xe34520473d8d5e 0x2a760bf8a9c9483 0x194a56cca4109bd)) (q (w 0x2b6e2ba83651216 0x2b660b384df15b2 0x281a56ec96b077d 0x131c3f34a0795b2) (w 0x281e503891a95b3 0x14b255ccab90fa5 0x8bc4b44adf8082 0x38c55d4ae18466))))) (q (q (q (q (w 0x2a9437f828b0d5a 0x16bc4134ae384d2 0x2b9e17482aa95cb 0x482566cacd0fc9) (w 0x1422574c05f0192 0xc9c5004aeb89e6 0xa8a576c3f707f6 0xe5c2944aef921a)) (q (w 0x2af2579c39115e3 0x2ac35c4abd80be 0x7840c88121023e 0x18741748ab495eb) (w 0x2b7e01f8ade95ef 0x296e3f28a5b0fcd 0x7842f98a950a11 0x2be608f8abb159e))) (q (q (w 0x2ac2195c3650655 0xcac2868afb86d2 0x1abc35c875b0e3e 0x2bfe263882e95fb) (w 0x179a580c2d30601 0x6445534b038b5e 0x1aa457a8a8c954f 0xaaa546c7570ebe)) (q (w 0x2bbc3f2861d11a2 0xba44804aef8522 0x2f45774b058c3a 0x270c4174aef8242) (w 0x130c1b04b07960a 0x21d455684550702 0x1f5430e82e910aa 0x1f42556c7d30f86)))) (q (q (q (w 0x2c263e987c30d36 0x9a437f84730e0d 0x84c0f08aef045a 0xdc42864aef831a) (w 0x2fc3574b0b86d6 0xbfc33d4b0d8e62 0x24a413485a90406 0x17ac38887030ed2)) (q (w 0x142438483590e5a 0x2bbc5858a9b15d6 0x1c0e24f844509a2 0xf4577c14d012d) (w 0xf605581911452 0x2ac01e8b0b157d 0x1c0c030811f0242 0x13442678445093e))) (q (q (w 0x111c05783e2807b 0x43c16640af87e2 0xe3c56a43e38c5e 0x2bc33e8679158a) (w 0x1bf431d80ab0ea2 0x9a4552811f0242 0x2be51d821303c2 0x1d8c22f87190655)) (q (w 0x19e41c785a91542 0x142428685eb157a 0x28ec54a80af15d6 0xab2057c4dd06ce) (w 0x47c06e83f18c5e 0x6a416646fd80c2 0x59c37e80ae8e07 0x23545038b09007a)))))) (q (q (q (q (q (w 0x38c06f86ac8ea3 0x644134811f0dfe 0x2aea550c21303c2 0x14342f98abd145a) (w 0x2a4c5858a9b0a12 0x1b1c0418aee945b 0x48407180df0d5a 0x7840c88aa1023e)) (q (w 0x133c222849f145a 0xadc0f24abf89a2 0x1d941c785a8958b 0x17ac55e86af0cf2) (w 0x14242868a9301be 0x2a545508af915d6 0xfcc283476594ee 0x2bec54f8a339466))) (q (q (w 0x2bd4546871f0ed6 0x22aa54ac36703b6 0x2a540f28a2d056e 0x48407180df145b) (w 0x1d9403083b3023e 0x29dc55f816709ba 0x1d4650388d50ea2 0x1f0c1748a7f063d)) (q (w 0x29fe125803d0fa6 0x2a4a53bca77157d 0x2a9c1558a29031a 0x2f405585670c1e) (w 0x47c090866d0cd6 0x1f0c030861d05d2 0x29dc01e8a7f0fa6 0x1d94057403d88ba)))) (q (q (q (w 0x183c33540af89ba 0x187417487658556 0x1bf43e987c314ef 0x1bf60308121017a) (w 0x2a9c28683f315f9 0x1d5c36580f094ff 0x6345498a7f15f6 0x484055845d0dfa)) (q (w 0x28b2078c061023e 0x48405580f101c6 0x2bc03083b3023e 0x235401e8a3b09ba) (w 0xf60b38751140e 0x53a057c3711535 0x5cc18682f308e6 0x127c2228255049a))) (q (q (w 0x1d7a078c03d140e 0x1b2e55883b38df6 0xe3c51985eb0cf1 0x1bec38f8463029e) (w 0x48418682f30d96 0xd9c12a824d03c2 0x22aa37ec17309ba 0x2be36580af05e6)) (q (w 0x142457585eb1255 0x1b2c28440af815e 0x19fc33c82f30bd6 0x1bf41b380af071e) (w 0x281c46a80f109ba 0xf412a824d02e6 0x2be31d867c807b 0x1a443f140f185e6))))) (q (q (q (q (w 0x1a6c41646cb8d1a 0x24f2365c6cb0fce 0xfcc55946fd888a 0x1f9434a882e8ea3) (w 0x2ab2365c6cb1056 0x19aa495c6cb148e 0x1f9c30e8641135e 0x1b2c5568b070fca)) (q (w 0x28ce1b88506945b 0x23ce22e88f31459 0x1a1a3b2c61d0ec9 0x209c57f8a2d8b5e) (w 0x2b3253fc82b105e 0x16645134a9595b2 0x20bc57f8a7f0d0e 0x48405e8a9514ee))) (q (q (w 0x11740c681e111e6 0x188c40148f38d96 0x2a7e05f8750952b 0x17cc14687510a15) (w 0x2c2c5498abb0236 0x2ac43a8850c9543 0x2c2c54986af0eb6 0x3140908aa101be)) (q (w 0x80c57147518242 0x17cc15c82310602 0x2a343888ab10a12 0x17c03081df000e) (w 0x2c2c55080df0ea2 0x59c479892b1526 0x1d4646a8a07007a 0x1d6e2378aaf0fe9)))) (q (q (q (w 0x1f42479c4f315bd 0x298a495c7d50d1a 0xa441668ac1158e 0xa8c32f892b0c5e) (w 0x24ae1f2840c8cbf 0x298e3ea84c71571 0xb345608ac7124d 0x18bc53f82910eca)) (q (w 0x37451488f314c6 0x197c57f875a9543 0x2f406e8a2911e6 0x117446a8aa10156) (w 0x6440c6803d140e 0x47c09080ab017a 0x197e3a8817303c2 0x2a3237ecb0b0df9))) (q (q (w 0x2a7c2868ab1017e 0x2a4c08f811b03be 0x117c383475b9616 0x1d4c558850d0656) (w 0x2c2c1df873b0e32 0x2ac457581bc8e33 0x1ae4356875f0dce 0x2a360f281210156)) (q (w 0x1bf637e871909b9 0x1fd43fb868d0fe5 0x29fc52e87f68e33 0xe444df8719153f) (w 0x131c3fb4aa1892a 0x249c56382cc954f 0x18743fb86410cd6 0x18bc148871914fe))))))) (q (q (q (q (q (q (w 0x13741c589bf14c6 0x2a340ef86fd1542 0x3745858a9308ba 0x5cc12f824d0eb6) (w 0x1d5c37281bc8dfb 0x14342858ab109e6 0x1bf402f8abd03ca 0x235432f8a931616)) (q (w 0x9340b9803d140e 0x1a3452c403d8ea2 0xbc437a465f8c4e 0x38c37ec6af061a) (w 0x7840c8811f01be 0xc320f0c255049a 0x93437e471985e2 0x17c51146fd84aa))) (q (q (w 0x1d6c06f86fd1447 0x235401e81e11526 0xf63a88173140e 0x127c26e838f0cf1) (w 0x1bf6179830c83c3 0x1f523a8c90b0ca9 0xc4007475b898e 0x281c23a803c94b3)) (q (w 0x281e068800e807b 0x1fba491c05b1245 0x6c0f2403d807a 0x29fe02f86b494c7) (w 0x2ce06080b307ed 0x1a9a546c2150cb5 0x2a4e342868b0b5e 0x2a860c8805f03d1)))) (q (q (q (w 0x2a52556c03d0621 0xfc43e24a958c3a 0x1fd457b87d6955f 0x2abc06e89250f8a) (w 0x782557caad08ea 0x1fdc34d87311462 0x1fd417488550fe6 0xba43fa4a31952a)) (q (w 0x1f5c3578a309563 0x11d42318473145e 0x235455789231542 0x11bc556845d007a) (w 0x3742144a2f82ce 0x2ab624a84289463 0x1f12537c03d14dd 0x1432557c6ad01be))) (q (q (w 0x1a6c3f94ab9831a 0xd941b488dc9577 0x16c030873c91bb 0x31c1fb812107ba) (w 0x137c26c838d11ba 0x2ab239ec8d515d2 0x28bc39e4aad867a 0x20bc57f86848e7b)) (q (w 0xcac1b28adc957b 0x2b6c52084d8957f 0x13cc54f4a4189be 0x46c36580ad0bee) (w 0x2abc24c844b089a 0x1cec24a86ad0e0e 0x12a254fc38d077e 0xae408b80df142e))))) (q (q (q (q (w 0x14342f981dd057a 0x2a7c1aa83690a0e 0xe340308abf00b6 0xa1455444a99542) (w 0x12a43e987d10efe 0x12a65238061060a 0x2af2286c63b0cf5 0xc1436587f714ba)) (q (w 0x1dac54786f4942f 0x4840558a0d0d5e 0x6c40d58a17023e 0x182430787c51456) (w 0x2a8454a8a470556 0x2f40f3811f007e 0x7a40c7818d0242 0xe3424a84a91562))) (q (q (w 0x29bc26f84d91482 0xf6517803d11aa 0x21d2254c5b51191 0x235630e82ed0b0e) (w 0xf60b3873d0079 0x1cf630e868d10bd 0x217e396875d0af1 0x1fba506c76b0b51)) (q (w 0x195a01ec759007a 0xf43f54a178c6a 0x93412a86f8807b 0x28be17c830e9457) (w 0x29062d981cd0a71 0x274a46ac68d11a9 0x1a543148a9704fe 0x29be305868a94bb)))) (q (q (q (w 0x1904547c68d0d09 0x2a7e1f28430952b 0x19ba550c3db07e9 0x1a544e94aa98c8a) (w 0x9fc13989c4955f 0xe4c29649c58d2a 0x6c42798549144e 0x102c1bd8338957b)) (q (w 0x2c0688abf8812 0x2b3632286689583 0x2b561fa85030ca5 0x19a256ec38d09b1) (w 0x2b8e10788d10b0e 0x1cc2577c47509b1 0x294257ac49f0932 0x13141b04a5187b6))) (q (q (w 0x43c4344af9897e 0x2bf622e84d895f7 0x137a57fc17f12a5 0x9cc1074b07876e) (w 0x183c1544b0f84fe 0x37419e84309623 0x2c5623687d29627 0x1e0a58bc2b30bed)) (q (w 0x2bfc3c24b1995fe 0x14dc12281d28f0b 0x27ec1534b1b8a7a 0x10a406e82be93f7) (w 0x2c7e1f6800e963b 0x165a57dc29115f5 0x122c42245978b6a 0x16dc3414b218b0a)))))) (q (q (q (q (q (w 0x100e20182aa9647 0xc3a592c0c712b9 0x2b841874b27959e 0x9ec137820e9653) (w 0x2cb62f1893f1657 0x1372597c37d0671 0x16bc5964af395e6 0x2cc60218342965b)) (q (w 0x15e4196871d0eb9 0x15d419388348ebb 0x2b7656e84de8aeb 0xae20fcc1d703f1) (w 0xaf2599c2f5036a 0xe2c2944b35836e 0x2bce5798b37871e 0xc42596c55d1659))) (q (q (w 0x6fc1624b3984b6 0x2cf610b81929677 0x2cfe19480c907f5 0x17ac34585990a55) (w 0xd425a0c6570c62 0x11fc1b04b43874a 0x123a5a3c485168b 0x3b2247c49306ba)) (q (w 0x202249c0070da2 0x8605180a50042 0xc325a4c16d1231 0x3741614b4b85ee) (w 0xa41c18080969b 0xa604f80a5043e 0x249a040c69d12a9 0x1a64333421f8c52)))) (q (q (q (w 0x2d462438406969f 0xc825a9c57f0ccd 0xc741718b55961e 0x2d6631689a896af) (w 0x2d6e31285af1389 0x21ae21b80fd10d5 0x145a4cbc047132d 0x40c2154b5d8b02)) (q (w 0x1ee42a887bc96bf 0x2d8e348892696c3 0x4e25abc69b16ad 0x3e409b4b6580da) (w 0xa1a5b3c06702f2 0x5844904b698482 0x4cc022813896d7 0x2b563198ad496db))) (q (q (w 0xcb25b7c99f0a31 0x69a5b8c6a90e2e 0x2f442341a78446 0x90c31681d496e7) (w 0x2dde1c9834496eb 0x26e25bcc16109b1 0x18ec0a749b98a96 0x19fc33e83930b46)) (q (w 0x2440ae4b7b882e 0x2df631182a68123 0x2dfe2c181a10a29 0x21325c0c46d1099) (w 0x13dc28a4b8388ea 0x414085800e970b 0x2e261f2842c970f 0x7525c5c0d9140d))))) (q (q (q (q (w 0x92c2e94b8d809e 0x2e462d08678971f 0x239a1ccc3990735 0xe6e3438685135a) (w 0x5fc5c9ca0f0631 0x2e5e243866c972b 0x2e66230849709b1 0x19ea5cdca8d0621)) (q (w 0x112c1fb4b9d8c66 0x39c20d444b888a 0x2e8623d83f4973f 0x29625d1c4f70c2d) (w 0x296615182a7052a 0x31c4394ba5881a 0x23c6478867a974f 0x2d225d4c16d09b1))) (q (q (w 0x16dc3434bab893a 0x2ebe123815c975b 0x10e442b4bb18d0e 0x2ed61e584ea9767) (w 0x6941554bb78d32 0x2eee0ce82a29773 0x18945dec5af0d01 0x2f060b6830c977f)) (q (w 0x212e1f284351095 0x1a1a596c6251659 0x2f162da8bc3896e 0x10b241fc621107d) (w 0xa0c44b4bc78c56 0x4ca5e5c6951793 0x5ec09c4bcd82f6 0x2f46288840c979f)))) (q (q (q (w 0x1a1a5e9c4bb0d0d 0x2f5e2da8bd58992 0x186432082eb0cd1 0x186c4e442eb8b1a) (w 0x2f6e3208b2297b3 0x2f7621583a30859 0x2f7e0bc8073025d 0x102e204837b0815)) (q (w 0x21da338c3470ce1 0x12142034be18c66 0x109c028842a97c7 0x2f9e1be859297cb) (w 0x4345f4c3490851 0x2fb6086843097d7 0x14625f7c57f0a29 0x47a46dc8db066e))) (q (q (w 0x12745f04bf181ce 0x2fce03581fc97c3 0x10c25fac1a9057d 0x11745bc4bf78692) (w 0x2fee0b4830e97f3 0x2f925a9c61916a5 0x230a5fec6030c1a 0x5941864bff82d2)) (q (w 0x2e72601c2f71803 0x12ec2754c058b36 0x30260308120980f 0x2ea605c17d09dd) (w 0x3dc066829507da 0x30360b483108177 0x2fa2566c57f1599 0x8ac2ca4be98202))))))))) (q (q (q (q (q (q (q (q (w 0x304627b8518981f 0x224a456c4ab1159 0x18644ca48938d3a 0x304e17b830a932b) (w 0xe861cf83a10d0d 0xddc202860d0ccd 0x165260ac61b06e6 0xfac5f24c178452)) (q (w 0x306e13085d49833 0x17825edc68d17b5 0x5b41884c1d8b72 0x30860ec8560983f) (w 0xfd2611c351084d 0x37415e4c2588da 0x35c21a8898984f 0x30a61f5842a9133))) (q (q (w 0x12fe1f584bf0855 0x199a615c6991115 0x1864320857f0d1a 0x30be314868a985b) (w 0x30c6243861b0809 0xaa2619c1c70591 0x4d261ac0d70c46 0x24ea61bc027005e)) (q (w 0x1174337493b8c5e 0xa4431082a89873 0x67406682a89877 0x12dc2544c3d8c42) (w 0x30fe169830a8953 0x30ea620c2d30619 0xf042cb4c43833a 0xaf22cbc69306b6)))) (q (q (q (w 0x34c00748439086 0xd3458f4c45819a 0x2c7e31584290856 0x674623c2930549) (w 0x220e13588829893 0x312e0e1826f03f9 0x106a626c62d0589 0x189429b4c4f87b2)) (q (w 0x16bc312853e98a3 0xbec17e814e98a7 0x1a5c0c189ca98ab 0x315e23689109397) (w 0x1aee1f480d10d75 0x22b624083eb1159 0x7d262cc0fb0585 0x4ca62dc02d0046))) (q (q (w 0x163c28d4c5d8876 0x91c1d585c298bf 0xaf4021841a848f 0xe2c1a24c6181d6) (w 0x2f40bc812e98c7 0x319e396874e98cb 0x31a631180d913cd 0x46a577c16d15dd)) (q (w 0x31c4a64c6b82ca 0x31be24a841898db 0x30e41fa4c718d16 0x21b643684189873) (w 0x31ce30e84871131 0x19a263ac6150551 0xc7263bc4890b26 0x18944934c7982f6))))) (q (q (q (q (w 0x5d41884c7b8b5e 0x14cc218417584ca 0x125434345338c2e 0xdf419b4c7d8b32) (w 0x1a2c306843098ff 0x18cc24e86789903 0x321623a84de9907 0x3122643c17b0631)) (q (w 0x4ba644c62105c2 0x16642e84c8b80d6 0x323e1cf84ee991b 0x2362648c49d09b1) (w 0x324e0f0838b0bda 0x4e264ac1730621 0x151c4df4c9780e2 0x32660188336937f))) (q (q (w 0xf9430d84331391 0x326e31886849393 0xbaa607c385181d 0x1a3463d42eb8d22) (w 0x2266311889898f7 0x23ca64ec54712d1 0xa1454e48f38a8e 0x30561ba8c14953b)) (q (w 0x224a566c6191599 0x188c53948938c3a 0x312e2ae8c4a993f 0x1d22624c6211891) (w 0x153450947498906 0x15162a288b69427 0x2baa3bbc6410eed 0x188c56048b78a8e)))) (q (q (q (w 0x15d623b85749583 0x281244fc691113d 0x18a454a4a058bf2 0x282e30e8a0a952b) (w 0x2e92650c6951349 0x154450f4ba58c46 0x2b8e30e8ae2943f 0x14ca1cdc6290735)) (q (w 0x189454945338c56 0xf541ad83d29527 0x14ec302853e87a7 0x14ee14a8c3c87ab) (w 0x2b0229fc549144d 0x11dc56b4a2787d2 0x23761b388dc9583 0x207256bc36715b5))) (q (q (w 0x2c1256dc54f0aaa 0x11ac1ac4c3d832e 0x31453a4ca388be 0x1d943068bd094eb) (w 0x1ec25e8c66b0cda 0x43c3e14ca59326 0x32a634788c8994f 0x185a5dac6931769)) (q (w 0xdf43364cab89f2 0x32661bd8c98995b 0x32be1f080e10835 0x2822658c43d09d1) (w 0x241c2954cb38c52 0x32d61198231120f 0x1eda65bc06b001d 0x32e63e588150a7e)))))) (q (q (q (q (q (w 0x19b265dc0e70239 0xd822c3c58705da 0x20ba65ec4810912 0x32fe3d487d313b6) (w 0x105c070833f1195 0x1d142534cc18c02 0x11941fa4cc38e0e 0x331635c8b7106b2)) (q (w 0x331e074828d0579 0x23fe23b88ff07e9 0x2d92664c2130329 0x3340994b6581a6) (w 0x39c4214ccb81ee 0x188c0d38c34999b 0x61c09c41a781ae 0x220c1904ccf8872))) (q (q (w 0x334e5c187f499a3 0x1fda66ac16b09bd 0x13041b04cd799a6 0x335c34584c18992) (w 0x9140fa4cd785d2 0x336e486888319b3 0x1824019833119ad 0x31a41498cdb0c1e)) (q (w 0x56a66bc19b0546 0x115422b890d0486 0xac20683830922 0x334418a81f519ae) (w 0x31a414986150c46 0x5ec0cd82a305d2 0x56e06b80710fda 0x1fca22bc4910819)))) (q (q (q (w 0x3cc00749ef93de 0x336e0ad884e99af 0x14ec007806b115d 0x337666d815b01ae) (w 0xc4c0fa81c11219 0xa54007806b025e 0x56c06b86230552 0x336c06b88ae99bf)) (q (w 0x115e19c845699c3 0xba43fa88f90cb5 0x178c2658bae99c7 0xdd467184cb8d2a) (w 0xd6c190845d0702 0x338c23a87f4975f 0x10341be83730996 0xc8422b835b175e))) (q (q (w 0x3c1f486bb027e 0x338409681f300d6 0x337466f890d1106 0x188c17482e119b6) (w 0x4b621a815b01ae 0x321a09fc5bd0d15 0x4ba22bc12d04d6 0x115c10744cb81f2)) (q (w 0xa8c0cb82a70526 0x4b631180d7025a 0x25f222bc1c103e9 0x4b43f648d791ae) (w 0x56c5f9800e825b 0xc4c0f7813892fb 0x674513897c975f 0x25f606b812d175e))))) (q (q (q (q (w 0x1ac4418457041d 0xb9c1708295001e 0x35c31182a30552 0x7b45e7445782b6) (w 0x7b622b812d01ae 0xa54007817b16d9 0x56c06b8623054e 0x7cc5e7415b825a)) (q (w 0x115c0f6815b12fa 0x1fca096c0d7025a 0x323c274415b8772 0x189c259843083db) (w 0x115e2f68b9083e7 0x28fa4bec4331861 0x2e462e885d5042a 0x289a59cc16f1671))) (q (q (w 0x10a25d7c0d1107e 0x10a25e7c04f00a6 0x19e25f9c0450092 0x19ea618c6390942) (w 0x1cac1a248419082 0x1284251814e991f 0xf241e1836099b7 0xf263478cb28787)) (q (w 0x337626e836709b1 0x337e35a86ed0375 0x96e548825b029d 0xb24670c1bf041d) (w 0x338e301860f0c8a 0x194672c6a90d79 0x1bd437481b899cf 0x33a6251867e8dd3)))) (q (q (q (w 0x17dc576844918cd 0xc441788a2a98cf 0x21bc3ca4ceb861a 0xaf42f9852a99db) (w 0x32b2678c1b119df 0x22345b14cad86f6 0x7f401281f6911b 0x33d648183d499e7)) (q (w 0x33de0808bf30261 0x10a249dc1031275 0xc7a67ccb1f06a2 0x14f267dc2290442) (w 0x33f631581c9069a 0x33fe24d84970e61 0x26aa680c2330b51 0x18b46194d0381a6))) (q (q (w 0x188c06c840c9867 0x341e23683f69a0b 0xd3a684c49d0595 0x156429c4d0b8092) (w 0x296430a89989a1b 0x188c06b8b6d054e 0x343e05e895c94b3 0x344639887250689)) (q (w 0x27ea5f6c34d17d9 0xb22689c5f90c12 0x6c40f34d158206 0x346607588ca9a2f) (w 0x53a51ec16b1479 0x2e341634d1b8ae2 0x1840f34b8d858a 0x347e33b82be9a3b))))))) (q (q (q (q (q (q (w 0xf52690c6250d05 0x58c08f4d23867a 0x323e35c8c8e9a4b 0x1504166833d1239) (w 0x17d45cf491d8c5a 0x34a60738d27857a 0x1062695c6750bed 0x18945b14d2d81d2)) (q (w 0x69e14881a69a5f 0x1cc2698c38d1195 0x34ce357846708f2 0xae269ac16d061d) (w 0x29845cf4d37922e 0xf944be4a6181ce 0x186c1f28a7292fb 0xbd40a74d39890e))) (q (q (w 0x34f614882c49a77 0x26fc69fc415057d 0x350e07e812e9a83 0x23026a2c239029d) (w 0x1caa54cc1b11532 0x33940314d478d72 0xd04075897299cb 0x18d4232865292e7)) (q (w 0x352e07e84289a93 0xa926a6c165061d 0x34da6a7c5f90c12 0x34fc69b4d51892a) (w 0x34fe0d882f71532 0x53a6a9c05306a1 0x18cc32a4d558b3e 0x15b42b5814e9aaf)))) (q (q (q (w 0x3f44c08b1e9ab3 0x1341a84d5b82fa 0x35760b38c84809b 0x141a474c49d11d1) (w 0x7a26afc50b167a 0x142a6b0c18f04aa 0x26fa6b1c1910652 0xd626b2c1b30682)) (q (w 0xbcc2864d678946 0x15ac46e85d69ad3 0xe2c22b84169ad7 0x35be0d482c49adb) (w 0x1aba53fca7f0241 0xc2a6b8c6f5035e 0x39c3004d7384c2 0x18d422286529aeb))) (q (q (w 0x180408a88469aef 0x13742308a189af3 0x39435c4d7b89b2 0xda42be4d7d81c2) (w 0x175410a85d09aff 0x360e192889c9b03 0x246a6c2c1730619 0x5c35c491b88ea)) (q (w 0x46c09080e101ca 0x1b040b180649b0f 0xe469346c18e62 0x137a6c4c0e70076) (w 0x362e1da847388e6 0x17426c6cb3900c9 0xd9e2b7865306ce 0x363e317810f131d))))) (q (q (q (q (w 0x364617c82f30df1 0x25de2cd89771075 0x23fa6c9c8f3189d 0x52c1864d9587b2) (w 0x36661c983589b2f 0x14aa6cdc697112d 0x166c4ad8d9d8bd6 0x36860b684de9b3f)) (q (w 0x25ca583c471160d 0x8e42954da3836e 0x186428a4da5846a 0x36a61c985d49b4f) (w 0x1ab43918c63068a 0x180420b80e101ca 0x39408e4dab87b2 0x10c0f34dad80b6))) (q (q (w 0x1c1a6d7c3450076 0x105c6d7872308ce 0x1c0c0f14db187b2 0x35f46d7841a8e07) (w 0x36ce38383590e46 0x105c6d8838b1b51 0xe342ea4db187b2 0x112c6d98db5872e)) (q (w 0xfe41b582611b62 0x1efa6d8c3d907ee 0x5945744db3929a 0x23742b68cda9b6f) (w 0xbe433b85d50ba6 0x12ec1e44db985e6 0x36f600f81e89b77 0x1cac6d78c631b51)))) (q (q (q (w 0x180420b80410d72 0xe4420d4da987b2 0x351e6a38c629b7f 0x36a630080e91b51) (w 0x28226e0c0eb0d71 0xd0420d4dc38d1e 0x2a826e2cd7d0d72 0x1c7c1ac832d088a)) (q (w 0x79c01b8c4e9543 0xc2a6e3c1b30682 0xfd26e4c6f705a2 0x2bc2519c3271466) (w 0xd64578ccc1067e 0x594233811b1afa 0xfdc1b584f31aca 0x372e1ec83f90652))) (q (q (w 0x105c6e6c39308a1 0xd046c94dcf8946 0x37460b780649b27 0xf643578af10e61) (w 0x374e0b2812095e3 0x25941e5818109dd 0x11743fa8dd30d32 0x25343f683d907ee)) (q (w 0xfbc0898411087a 0x37546d887f29bab 0xf641fc83291b96 0x12ec5da4db1926e) (w 0x36c66d887b0976b 0x36442518d010a19 0x285a6eac6f51b97 0x237426f4dd788ca)))))) (q (q (q (q (q (w 0x36c60638db091bb 0x232a6ecc5770ca9 0x3444465c1b1198e 0x112c1b583291b12) (w 0xe441fb83f91976 0x39c30083d9173e 0xf6423383f69bb7 0x358c5198af1018e)) (q (w 0x39407083d909e6 0x26cc3ea4ddd8c02 0x1f9a6efc8551052 0x37863ee87c31b76) (w 0x18746f082e91bbd 0x378e16886f69bbf 0x36ac33586990fc5 0xbfc1168a3b11a2))) (q (q (w 0x36ae30e87dd0cfe 0x224c40a89b30f95 0x19e4318863b1b56 0x3746d8846f1bbe) (w 0x1ab438683f708ba 0xfe41948c8f0726 0x377430080e101ca 0x1f4a6d5c3d9082e)) (q (w 0x25346f2c8271366 0x180406e8dab1bcf 0x8bc0de4dab9bba 0x36aa6eec1e503d2) (w 0xb406d4dab818e 0x1f146f4caf7160a 0x1fd26f5c3ef0fae 0x2bc40548deb12ba)))) (q (q (q (w 0x36ac6d881130896 0x13cc5198d631aca 0x328a6f5c0c707b2 0x134424d811b1afa) (w 0x4726f6c3d907ee 0x35f435c8def80b6 0x37ce2518de09be3 0x1c8c20d80050689)) (q (w 0xd643838d7d1be2 0x106c06e8dde9be3 0x37b46fac3910946 0xdac22e844b1be2) (w 0xf641fc832907ee 0x106c06e8de69bef 0x37dc6f883d90722 0xfe4225836b0652))) (q (q (w 0x7926f3c3d907ee 0x31c6f34df18086 0x36ae6d88dab1bd6 0x36ae6d580c71bb5) (w 0x376e3db88930f7d 0x35f45788ca308ca 0xfdc1fc845d0652 0x180c07280e107b2)) (q (w 0xab431687bb09e6 0x28cc06387ad01ba 0x18b43dd84f3067e 0x180420b80dd055a) (w 0x1eb46d887af07b2 0x1a745054af19b56 0x1edc6d98de785d2 0xfe422e83291bda))))) (q (q (q (q (w 0x1ebc27d83d907ee 0x31c5788db11b56 0xca46c486c095e3 0x147465d844b06d6) (w 0x2e7c1c883f707f2 0x1b06073860107b2 0x2bc66d58af1018e 0x36ae0ca82030ded)) (q (w 0x3946d8c0e116e1 0x18c433c4db386d6 0x36dc6d94deb8cde 0x37de14888b29b6f) (w 0x1f5a6fcc6370ca9 0xf641fb83f91b6e 0x8040de4db78c02 0x3774664819503ce))) (q (q (w 0x80418183089bf7 0xc0e66481950406 0x36de57880c71b6d 0x92c6fec2e90631) (w 0x7c57481e902c2 0xfe43008db3002e 0x1f4a6ffc3d907ee 0x1bbc6ee4e018586)) (q (w 0x6a44a68e009c07 0x36cc00b801f03ca 0x3741fb83f91bfe 0x31c1ec860101ce) (w 0x1c126d9caf11b6e 0x166c5c84db79be6 0x2edc39c87e3077a 0x1e046f98de11b6e)))) (q (q (q (w 0x25740b187dd0fca 0x39c22e849502ca 0x36c457484d102c2 0xfe42258dad06d6) (w 0x36cc1ec83f715e2 0x1f0c6fb87e69b6f 0x1c1c25181651bef 0x3746db8ddd0dce)) (q (w 0x7940d48ae901ce 0xdac6d88017003e 0x36cc2258dad07ee 0x36de1ec83f915e2) (w 0x36dc4ae8dfd1c01 0x7a40b081a90496 0x5c00f8ae903ca 0x2bc406e80e71b62))) (q (q (w 0xfdc1fc836b1b5a 0x17c4ea4dad87b2 0x36b420d811d0722 0xfdc1fc844b06d6) (w 0x36b66d98af107b2 0x19ea6d8c36509bd 0x7946d9c63b0a4e 0x1b846648a2b060e)) (q (w 0x17dc33a830a9b6f 0x36dc0f38dc90a4a 0x36de1c886b5191e 0x372612a8d910619) (w 0x34fc15f81af191d 0xf6420d839105ee 0x3236646868a9bff 0x6c468b8cc903c9)))))))) (q (q (q (q (q (q (q (w 0x381635a8c8f0dc2 0x381e3e988610fa9 0x38260f28cc903cd 0x36b2705c2390601) (w 0x5c5b84dad818e 0x3840728dd31c1b 0xfe41b58af10c02 0x2752707c3d907ee)) (q (w 0x106c08e8391002e 0x384e00b81209c23 0xfe41fb8ded09a2 0x359c3e04ded87b2) (w 0x1efc00b8dbb1afa 0x1edc0b2895d0242 0x384407387ad1bda 0xdac5788e0f0896))) (q (q (w 0x36b41ec83f707f2 0x18042258e109acf 0xf641fb83f906d6 0x25743018dda9c1f) (w 0x39c3d682ad08de 0x359c3d78e0f01ba 0x2bc41ec83f708ba 0x149c15f4af19b5a)) (q (w 0x2bc60638af09acf 0x3c46d6ca2b0621 0x38562938ddc9bb7 0x1bda70bc33f029d) (w 0x36541ac4e198d6a 0x386e25084a30c66 0xd645c886ef1c29 0xd945b846ef83ca)))) (q (q (q (w 0x38760b984de9c2b 0x36626f6c0c71bd9 0x364433e867f0892 0xec6e84d998d6a) (w 0x35f420d811d0236 0x1c4c17f4dd18d86 0x364270fc23906b2 0x5a4031830b1ac2)) (q (w 0x1cb43618a2b1bb6 0x1fc2710c0f106b2 0x388e14882c70c5a 0x1f12712c18f03c5) (w 0xcfc67482f71c46 0x2bc43eb8e210726 0x105c020836b01ba 0x3886194860107b2))) (q (q (w 0x1c940588ad30689 0xe4c1ac87310d72 0x2b4e02084510c66 0xfe41fb84671c41) (w 0x16f44934e2187b2 0x36ec3fb49278c4a 0x76c4b44e238f8a 0x98454d85ab116e)) (q (w 0x814169830b1537 0x13cc6f085f718ce 0x3a40588345197e 0x1c1c35c87250ec6) (w 0xfdc1b583590e62 0xf641fc83290082 0x378634c882c98cf 0x18942d784bb1191))))) (q (q (q (q (w 0x389e34787f10fe6 0x190433385670ba2 0x38a630e87f70d1e 0xe4c1c5845d0fea) (w 0xfdc2338c67067e 0x105c57886011c42 0x3340074e2b87b2 0x2342717c1d11c5b)) (q (w 0x1a3439e8e319646 0x19043128c1b102e 0x1f7440d8819102a 0xe2c1c9833f1c56) (w 0x105c3008af118ce 0xfdc710846708ba 0x276c3e24c6787b2 0x319e4a68c669c43))) (q (q (w 0x32e2715cde70fe9 0x1dbe28f876f0b36 0x18b416489fb1c5d 0x2dea65cc291156a) (w 0x96437c835705f6 0x36a435a8c8f1476 0x205465c87cb01d2 0x206c34d88170ede)) (q (w 0x187417488611416 0x10406e8e2b1032 0x13ec30083d9082e 0x1dbe578879b0652) (w 0xdac22e8c67129a 0x2dee1ec83f907ee 0x30c41a285230bed 0x18a633c3570892)))) (q (q (q (w 0xcfc6ed8dfb02d2 0x1b8c3618c6713aa 0x1c7c38e86e50e42 0x2dc419680b10e2e) (w 0x36a620b804106d6 0xdac6d480e916e1 0x18043eb84170082 0x319c70b4da987b2)) (q (w 0x1b9c37a86f3037a 0x2ddc33f41bd8de2 0x1ca40de82f71a7e 0x1f5c07882551456) (w 0x7c0f481e5045e 0xdac6d48003002e 0x18041ec84170082 0xcfc23389d4837b))) (q (q (w 0x81452b46f386d6 0x97c0b4863f0606 0x1cdc1ab80630bee 0xf6437983451bf6) (w 0x2dc4074871d0162 0x1c84372870b0082 0x1c7c36186e30e2e 0x1f2a181c36b065a)) (q (w 0xc0c3eb463f93b6 0x1cc436780ec8607 0x149470187328d87 0x1adc0764a5783ca) (w 0x1b0c19f8ddd0dda 0x1cda35bc04108ce 0x11241a285f70e52 0x98471346c386ae)))))) (q (q (q (q (q (w 0x6c43f687f70fea 0x7a40f287d70d6e 0xc0c0018017003e 0xf6420b836b0c02) (w 0x6540f141bd837a 0x2dc400f81e48607 0x6f235bce0d0362 0xf641fb83f9129a)) (q (w 0x38220decaf116f6 0x1c7c2fb86e30a4a 0x275419680b10892 0x1496020836b16e2) (w 0xba448689bd0fa5 0x1a7c41549bd8646 0x26f60c389bd0d3a 0x205c174869b1115))) (q (q (w 0x26f64de88131032 0x7a437782630779 0x30c43828739137a 0x7a40f2824b0a4e) (w 0x117406e8525003e 0xcfc300804106d6 0x30c2292c3d9082e 0x2c422485f70a46)) (q (w 0x149400b8e0d13aa 0x105c020836b067e 0x37ea224c60107b2 0x1c5c38f86e50dc6) (w 0x15f42e84525865a 0x318c1c989bd04b2 0x1bb43a98729068a 0x7a46ee824b0dce)))) (q (q (q (w 0x117406e8525003e 0x2052292c04106d6 0x187417487cb1972 0x17dc3188de51126) (w 0xcb4058871709ea 0x112429280171c1a 0x1041b5845d01ba 0x112630083d9082e)) (q (w 0x1b0c688839319d1 0x7c0f282b7056a 0x3a435b8e0d16e2 0x105c224836b0082) (w 0x224a224c60107b2 0xb2440d882f0c06 0x149670382911386 0x1b8435bc71d0659))) (q (q (w 0x79400f8cc90d87 0x1bcc6ef46e583ce 0x6a43728017197e 0xdac22e80dd0a4a) (w 0x1a7419146e5860a 0x366c417432385d2 0x206a377c1870646 0x1bbc379c81910c2)) (q (w 0x2dc400f81e90496 0x112437280e91c1a 0x105c020836b08ba 0x6f44a6860107b2) (w 0xfdc1fc8af10f36 0x36620decb7b07b2 0x6b40a744498d72 0x389437a41ad867e))))) (q (q (q (q (w 0x34443b48a9a8dcb 0x1d3a39cc24d0e5a 0x76c2844753987e 0xa2c16b82b90bd6) (w 0xc2a4deca2b060e 0x15ec4de81e7056e 0xc076457b9ac2 0xdac65189d50daa)) (q (w 0x5c6de445f88be 0xe2c1c98a7c937b 0xfdc23781bc9537 0x26dc6cf41bd87b2) (w 0x1d942b38ab8936f 0x32c69947658cda 0x298e00a8a629573 0x2dde05580cb0925))) (q (q (w 0x105c5788b7b8082 0x7a261fc60107b2 0x105a65cc0150036 0x2dee30083d916f6) (w 0x32c35a814b19d5 0x63c19f873299d3 0x78c2fb8ab90dea 0xbd415982b70e9e)) (q (w 0x52c1ec830905e2 0x1abc35c847b08ce 0x10405580cb0d6a 0x1040558ce88613) (w 0x2dec30083d9082e 0x33a60de8af10fae 0x34ce1c583930ba1 0x19bc40b8a9b1571)))) (q (q (q (w 0x261c307869d0d36 0x2f430e82e9054e 0xf6420b83f308ba 0x105c020847b0fea) (w 0xf643008ce90156 0x1042494987837a 0x28ac1854a9b882e 0x323a6b0c0f105ee)) (q (w 0x35843eb4d998362 0x7405586b51536 0x105c020898707ea 0x2bc40de860107b2) (w 0x366e11c86f49ac3 0x2a6e30083d91535 0x1e5c3e581870101 0x2bc43cd4da995ee))) (q (q (w 0x93e12786f49b7b 0x31726edc1870645 0x37ee6ed8ddf82f6 0x150409781871029) (w 0x90411e80570362 0x283c14381e903c6 0x37ec1258b0f0436 0x63430486130526)) (q (w 0x36a46de82a3054e 0x10441f7861d05d2 0x3740de80bd15e2 0xf6420b833d0c02) (w 0x25b43d446139ac2 0x2a245468d9a9c07 0x20626cdc4510596 0x366c3fa4e0792da))))))) (q (q (q (q (q (q (w 0xf6420b80410d5e 0xadc1654d9b8c02 0x15c6cd87f503ce 0x180406e8187025e) (w 0x184c7018a9b1c0e 0x2ac1fa801d1ac2 0x2f457883d90c02 0x323a309c987037a)) (q (w 0x18e41ac4987803a 0x19fc33e83931537 0x366e2d985409ac3 0x7a4701c09b19c9) (w 0x2be17d80ae9c0f 0x152706c58d0a35 0x2bdc3cb4e17810a 0x378c1c9872c9c4b))) (q (q (w 0x245e2f789170cf2 0x2dc46318a13077d 0x13540b5838b06ca 0x2464395874107ea) (w 0x105c02086b908de 0x2dec30080ab07b2 0x9643b48d009427 0xe4c31d86fb0e5a)) (q (w 0x11ac33f867d1ac2 0x294451d82b70362 0x6c65c81e507ea 0x2dec5098015003a) (w 0x105c3008af1037a 0x3142309c61307b2 0x284e2ac85af09ee 0x1f344098dbb1045)))) (q (q (q (w 0x96412886f49477 0x11dc232873094a3 0x93e12b824e9ac3 0x93c1178ce503c9) (w 0x196212bc6af0dea 0x26bc15346598c6e 0x270c3e249af8522 0xb5e2f582d69c4f)) (q (w 0xc42701ce0303cd 0x2ac2494e2f84aa 0x30fe61f81bc9c67 0x78a31ec63d0bed) (w 0xdb432d4a4f949e 0x331471bc3f51c6b 0x277271cc6af1ac2 0x208c40f881d0976))) (q (q (w 0x38f6097879a9c77 0x2dc41b28e0302c2 0x2ae40d8805707ea 0x3746478e050106) (w 0x1b2405e83d9082e 0x180407580e90d5e 0x1bd4145863c8d93 0x224c3fa463d8b3e)) (q (w 0x11743eb86310de6 0x141427f83f50bee 0x13fe1ec8ce503d2 0x38fe0a6814b0135) (w 0x2f406e8af11c79 0x38f602b8601037a 0x14fa3b7c76f0fad 0x1ae43b58c8f0b56))))) (q (q (q (q (w 0xae416985f69c83 0xa2c0ed85011c87 0x391e65e87f49c8b 0x1e843ee8dfb1031) (w 0x37ec723876e9bf7 0x180406e81bd017a 0x1dbe1f7841115e2 0x14140d586590de9)) (q (w 0x19660f481e7031e 0x196402b88af0f35 0x1abc05e80dd0fae 0xfd430080eb01d2) (w 0x390232cc3d908f6 0x542723cc8f15c2 0x8041814e4982ee 0xdbc64786c90362))) (q (q (w 0xf6420b8b7106a6 0x3ac07486b50dc2 0x80c3a143038c02 0x1cdc15a81950bee) (w 0xe5419f8e031c0e 0x119c0a58ab90716 0x105c18183f5029a 0x1ad437086b907b2)) (q (w 0xc0e30080eb01d2 0x38141fa835316e1 0xc1412f8ce519d2 0x6f418180eb01d2) (w 0x30fc30083d9082e 0x1e6a364caf10c26 0x33a66fd87d70dde 0xfbc181824b0d92)))) (q (q (q (w 0x2bc405e80dd0822 0x30fc3098601037a 0x2dc41a98e388607 0xf64181847b07ea) (w 0x30fc30080eb01d2 0x17bc0a384528607 0x8e411d82b91c06 0x1ae43a08e410776)) (q (w 0x18f4647853f0362 0x78c0c78e3d02c2 0x14fc2798d171196 0x3ac3578c8f0362) (w 0x6f41f98af101d2 0x30fc30083d9082e 0x51e18183270c26 0xadc17a82f10dc9))) (q (q (w 0x9cc415423b8616 0xa8c44b82e9121a 0x22bc02b81e9031a 0x8ec36587d70f36) (w 0x51c1c583930baa 0xc0c35780bd01ba 0xf6420b8613037a 0x30fc30080e901d6)) (q (w 0xb5c283414795e2 0xad40c784ff0dea 0x380c70381ab056e 0x2ae41c583951c7e) (w 0x5340a4814b0612 0xc0c357814707ea 0xf6420b8613037a 0x30fc30080e901d6)))))) (q (q (q (q (q (w 0x391445b414795e2 0x2b8412c85cb0dea 0x1abc6478e470a7e 0xc340a2857a8293) (w 0x9845158ce505e2 0x1ae43af86b504be 0xc9c0a483890ede 0x105c30981bd0606)) (q (w 0x180407480eb07b2 0x51c1258af1187e 0x52c6758ce8828b 0x51c125814507ea) (w 0x2f406e841107de 0xf6430981bd0d6a 0x30fc30080e901d6 0x8ec32c414595e2))) (q (q (w 0x180407480eb0d5e 0x5362f78652828f 0x6ac11885050572 0x93c5158aa504ae) (w 0x2a240a38a8d14a2 0xc0c0a2847b07ea 0x3a457886af0d6a 0x18041ec81bd01d6)) (q (w 0x5160de80cb187e 0x74719414788de 0x5ac672423b8082 0xd4c1b28e0509ae) (w 0x74020823b16e2 0x180405583f5082e 0x6f40a28af107b2 0x52468b423b828e)))) (q (q (q (w 0x5ac1c58c6319ca 0x1cac5bd84d909aa 0x51c1fa83290d72 0x8ec0a2861315e2) (w 0x105c02081bd0156 0x1f420a2c60107b2 0x51e3208b531966 0x526347868d102d)) (q (w 0xec6f841bd828e 0xfc01b81e48477 0x20b211dc23b0836 0xade415881f028e) (w 0xb5e34c869b0fb9 0xc0e1b2836d0bad 0x206a184c8cd0a55 0x1a3c3ee43958d3a))) (q (q (w 0xe543f343bb8d22 0x32cc3e143958776 0x10546cc82bc8777 0x13dc2d78d0c88a7) (w 0x18a434244d78c4a 0x15ee0d8852e89ff 0x3b42538db30835 0x377438387450d9a)) (q (w 0x184e0f2872d0dda 0x25c2938b9104d1 0x134442e841b061a 0x814309845f099e) (w 0x7940f48ddd0406 0x5c00c86f71bc6 0x1c5c1968003003e 0x1cb438286ed0e02))))) (q (q (q (q (w 0xfdc1fc836b0896 0x10bc6ee401987b2 0x124c368801f002e 0x106c29480b101da) (w 0x17cc00c8391072e 0x36aa00cc3d907f2 0x411d86b70dc2 0xfe41b58019000a)) (q (w 0x1f7200cc3d907ee 0x25e40c87cb160a 0x660a28af10031 0x1f52102c36b1985) (w 0x51c15b8b531362 0x5246f0881a828f 0x37451d8c1b028e 0xe341cb841b197e))) (q (q (w 0x117424a82050722 0xade12f8c0c840b 0x28ac2938d910a19 0x7a40f2841b04aa) (w 0x7c00b80ed1bba 0x1b344ea86ed0006 0x814251872d0e0e 0xdac0a2844b15e2)) (q (w 0x8161ec83f707f2 0xdc01f86c31c11 0x10be00083910836 0x275222fc00113aa) (w 0xfe422583f706d6 0x5ec3d044cf87b2 0x17dc3188dfd1126 0x106c1258a570fae)))) (q (q (q (w 0x7c00b80ed03d2 0x1c1c36684cf0006 0xfdc22e836b08be 0xe1ec83f90896) (w 0xab4267c04b16e9 0x1bac07d815d1c02 0x125400187a90fa6 0xfdc1b5845f040a)) (q (w 0x51400c83f90896 0x1492001c3d915e2 0x37d46f9852f0352 0x128c20d8cbf01ba) (w 0x8140018391072e 0x112c22e836b08be 0x2bc41ec83f707f2 0x51a001c937028a))) (q (q (w 0x206c41680fb0d32 0x28ec0de87ab0faa 0x9840a583108033 0x6622e84950032) (w 0xa444d588bd1385 0x1ea441087d3105e 0x6f630e89ae828f 0x2f40a387c50292)) (q (w 0x18fc3d042058fee 0x1f3c6e38b708a4b 0x36ec06189670c4a 0x7432085250d1e) (w 0x30ec532812e8c27 0x1f5440d817d01f6 0xc0c309463d8f56 0x28ec10282610c7a)))))))))) (q (q (q (q (w 0x51c1ec801907ea 0x26bc3f34019817a 0xe5430e8da90f86 0x2f40a38019040b) (w 0x51e00e89d48033 0x7a2181c60b0a25 0x106c0318db71b92 0x1ad424986bd056e)) (q (w 0x30c0c6823b0d52 0xf6414880bd0552 0x18e3e2801d0c3a 0x8ec309c0c31571) (w 0x2f41ec82a9031a 0xf641fa82910c3a 0x6425180630f8a 0x2f46d487d68033))) (q (q (w 0x51457887f50032 0xd946d040198006 0x125c24d814700c7 0xfd231fc3f30c7b) (w 0xf6431f865988de 0x1e644ed87e68c7f 0xc7235ecaf70d6f 0x1b0e174817b0d22)) (q (w 0x1af43cb87c30faa 0x32fc24e80bd0c7e 0x2bc40018019093a 0x16f46544003828a) (w 0x18fe46880198c4a 0x8a471d8b53104a 0x1874320866b0cce 0x204c5a988168d7b)))) (q (q (w 0x1af632081490d7a 0x15fc364c5590a25 0x208c414882d09ee 0x36d2366c61d0d7a) (w 0xe5c2bd86cd04c2 0x1b4666184950722 0x28aa370c0e91491 0x7a412a82611b96)) (w 0x1da435c801f002e 0x128c22f872d06b2 0x1b4417b8d3f0dc2 0x6d1864a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,415985333737669000999305920553),(3,220453289377796),(9,144129483069267973),(12,9408979015306290380975),(16,62871669684270893737582734),(20,66800826099900788803485832),(30,1026874047126118425),(38,126457663250575),(49,436899746557763649),(64,139103321989280),(72,67102983830884593691656326),(75,8264880003536931782710),(87,69825297080375),(89,414377896640176147),(93,118207836004499),(120,69825297129531),(150,1008923427472744601),(157,155039394127890),(159,9408965512754148130991),(162,6198574434810541547561),(163,3689754181594427990037),(164,1157565308946219104),(166,68726725247027),(167,3320765255823988736044),(173,131947905556497),(186,62128917061649),(211,8412674664948774936708),(214,2089311044680134223620899460161575),(222,1153061709319430292),(240,572024229395554336),(246,9445746396616225054880),(249,9408852905719624155286),(252,4706088535477877643381044008779910),(258,76470018894377447229669400),(259,4648867771589467684908),(261,1099003666021965992),(271,1153061709319880887),(273,134152365383828),(285,3837314625581896466439),(291,131957436235919),(295,1783457341564592145),(299,17281140446292341691412265411371122692),(301,2271852729299684337512623165022254),(327,1842004137056034834),(337,12617810068),(342,16510279830),(347,4362412049),(353,12282282134),(357,69827377741886),(362,118209782366358),(363,1157564208629153856),(365,9076897086833086128283),(373,1148557008569901229),(385,9261364533069216522436),(388,2231322579063310783879495375011844),(401,1139534413736312992),(405,1459212464192790532),(428,224306412503116),(435,4612235519711716900941),(447,108313439215748),(458,1157564200911634496),(460,38387453479846891496267846),(461,9445881505702342967468),(464,140754602827983),(473,200664764760108),(477,77380661434346623453364278),(481,123709689569425),(484,1148557008301703351),(489,131956429430928),(490,1071984270166769830),(497,118209782366374),(504,14429905046),(510,72544293892951421138469033),(513,73752629416747994422067364),(515,990910679573102740),(517,9002984002601856114836),(519,77380587570808037050065044),(532,999917878962077846),(535,17281992421399176141212611169157980167),(548,21103401209868102256751613842127110148),(549,52232909922324),(552,69827377872990),(553,15786347212721500277244125434420969476),(555,572019281391935567),(559,17281992421400083020058273677016637447),(569,53331683287072),(583,138553499295956),(585,1992356458997280194564),(596,77380661434359820882550991),(607,1108005919353659542),(608,17114587340),(613,720660062952030343),(615,1112489724550111375),(619,1148550411634647206),(621,1004356049392238624),(630,77380144799408473029337248),(634,213861857525859),(639,1153061709118423223),(646,69826370846779),(651,1062977070777794724),(654,391843406298685460),(658,1148541056724680728),(665,5071206587893929989214439466221718),(669,125905424031891),(671,495452590638030889),(674,572019281996062790),(698,68726255427661),(701,4058752127206894788649),(707,1153060609002799277),(715,77078319244940828349309135),(768,51682885672982),(777,418881499824300038),(798,247617327813497462741231214613),(799,9408979015306290380989),(805,74357940935341591244529842),(812,53332018872388),(815,140204713058519),(822,1153060608667254972),(824,9408879927867479834831),(835,140754603065566),(836,118211795779737),(852,213856219611140),(853,53332018872340),(854,216055242866692),(855,218254266122244),(856,1153027620096827559),(857,213858904293420),(858,222652312633348),(859,864791742225317912),(860,224851335888900),(861,117108324352147),(862,5172640913694554484045131979456608),(864,30528587061574419704127508),(865,140204712665241),(866,3318029),(868,73753367390112428683182276),(869,1157494381789184064),(870,5131999341599467096097341085352032),(871,3252503),(872,189337172900584019550581599089270603235725628743802921),(873,1148550412171165868),(874,3350807),(878,3219749),(879,3252517),(880,47832917008403),(881,3350821),(884,17531416839961858464342022),(885,1134995625105686592),(887,8301904124664672665724),(888,216057927548972),(889,8265132243051229446240),(890,217707194990636),(891,1819486138919182354),(892,222105241501740),(893,224854020571180),(894,69823350923296),(897,609121814252370951897644081188),(898,213861052039244),(899,216060075294796),(900,220458121805900),(901,3187007),(905,3350847),(906,140754468348077),(908,35738087776288),(909,3252549),(910,3318085),(912,3187015),(914,3252551),(915,3285319),(916,3318087),(918,222657145061452),(919,218259904036963),(920,217709342736460),(921,224307217989731),(922,216060880781411),(923,222108194734179),(924,1405115744843434734821287180520268653494870022),(926,1148557009375428796),(927,3318097),(929,15053110685878018850874),(932,9445872508950864920789),(934,14499708363666732302394),(935,14905536733288342437946),(936,563009334029361220),(937,122106156919098101251711024),(938,73752924623199417563848796),(940,15301681193),(941,1004420926618452022),(942,33853944789819434383802372),(944,9003038026553112035465),(946,633901772789619476576640737348),(947,8560329705973257527462),(950,77380144857964065217847501),(952,77380587633871627382128813),(953,633901773896676373164203933900),(954,633901773527669425848832401556),(955,140204578439316),(956,134151425654931),(962,1153038065792090128),(1048,463924093772251215),(1049,1080990366620786742),(1050,563009333223923780),(1051,69825297276990),(1052,3837386676579804168214),(1053,572024230469492798),(1054,1153061708313116883),(1055,125905423990931),(1056,572017629976780822),(1057,423386197419933718),(1058,9445881522748330311893),(1059,50583374045204),(1060,9408839395470833500310),(1061,140202162692249),(1062,8523849820),(1063,10268893316),(1064,7969682573058013659200),(1065,495453140528439366),(1066,9408979022452780179644),(1067,990910679573217433),(1068,5192841602931646757680385245216808),(1069,192970331111500),(1071,33853944789827131569438764),(1072,140204712886465),(1073,1148557008301686957),(1074,119307280056404),(1075,119307280056406),(1076,140200014921878),(1077,1108009217821393049),(1078,572017632124526614),(1079,1153054008711545001),(1080,869279400746729614),(1081,53332018757652),(1082,9445881522748867313852),(1083,572024229194113079),(1084,9408979022453115945148),(1085,1139514072368562330),(1086,1026943867390058592),(1087,102266259710117),(1088,135806062133396),(1089,106115355779241),(1090,9445818439364976648352),(1091,9335178535359059820653),(1092,10268876884),(1093,9445872508951536042172),(1094,9408979023553701093565),(1095,134154714316947),(1096,77380661380311127191584943),(1097,1139548159779504321),(1098,1153060609606779073),(1099,140750441808025),(1100,120960709206169),(1101,100616656568455),(1102,47834460618772),(1103,140204712665264),(1104,77380587606836832189685934),(1105,571992890495336480),(1106,100617059377302),(1107,9297843613625530097688),(1108,1013428677844189334),(1109,69825498669118),(1110,1139534415481462938),(1112,77380587521269540660576461),(1113,1148518522240155798),(1114,572019281996005438),(1115,59380540940324),(1116,1153061708850176222),(1117,968374537145335958),(1118,100615582834820),(1119,8389607521),(1120,571992890495352870),(1121,62126769307665),(1122,201766424133708),(1123,33854018585810625662386222),(1124,9445881522749001547998),(1125,2089311044680208033113542966165508),(1127,623995533130310267332200071364),(1128,16980091054),(1129,1130507421997146260),(1130,140204713058477),(1131,4612194984565888819236),(1132,572010484829143110),(1133,626471412913719610253556088964),(1134,31435797989182994966487072),(1135,604186074354943536038968729682),(1136,69827377856604),(1137,633898146676441616215547707565),(1138,9445818464106941382829),(1139,140204578291884),(1140,4685909891719534927897),(1141,68727664943149),(1142,11878801440),(1143,77380144857964063807250464),(1144,4686036011753440526385),(1145,56631627014151),(1146,508960090515308561),(1147,114905475416096),(1148,131956697178221),(1149,184665178586136593),(1150,201764276387884),(1151,563017029335531597),(1152,134153036554404),(1153,1040433780048076967),(1154,125350030385157),(1155,4058752127206357917734),(1156,563009333223923732),(1157,554002134774620228),(1158,12953559214),(1159,8389361747),(1160,68725651447876),(1161,79172421296209),(1162,9335097462319832473764),(1163,314465183056003779485669679122),(1164,53332622876704),(1165,68725987065881),(1166,589329282504676333603024257111),(1167,1148555360443678939),(1168,122602056810528),(1169,247720521641435143),(1170,81915763957782),(1171,1153061709319823535),(1172,69827176046639),(1173,9003002018100078477460),(1174,391851654179504150),(1175,8560320698775009263749),(1176,563017031214735452),(1177,9371909852130196578344),(1178,75566940623001156706558099),(1179,53332153114644),(1180,81919790981202),(1181,8191327264458348617881),(1182,4649007398023202455628),(1183,1148553160883421371),(1184,6715263423303387627569),(1185,67103426606785558450725006),(1186,9002984003701568995476),(1187,4362469401),(1188,10805059646),(1189,8389607509),(1190,68725315903508),(1191,9445818464106941358256),(1192,4058752127208035762198),(1193,140750441676945),(1194,140754468479136),(1195,2109620692289712716710386317246500),(1196,636364051456599911014700556424),(1197,572024230469492830),(1198,68725181661204),(1199,77380107968958072855199888),(1200,74357239914028594649227462),(1201,9408965501208202059959),(1202,79167588868105),(1203,1153061709118619873),(1204,495453140528439334),(1205,2761029),(1206,8523849813),(1207,1107994922022486151),(1208,38387490413869084560539692),(1209,3837386685925653004295),(1210,9002983983357046759557),(1211,4685981958661636407358),(1212,77380144799411771631329440),(1213,9445746394417134698656),(1214,1139534415213011140),(1215,4612194982366663966756),(1216,972865490711134341),(1217,77380329122715877623849120),(1218,138005085388948),(1219,30830486412042050748956678),(1220,127005875388591),(1221,14832099453),(1222,140200014921894),(1223,9076811516241478590614),(1224,12617588869),(1225,15435898921),(1226,9445872513900143747260),(1227,9076843046387410083975),(1228,972894631594852505),(1229,572025879736934494),(1230,15235252388),(1231,15235055764),(1232,12282306695),(1233,130303671771268),(1234,140753663172768),(1235,131956697014313),(1236,9076838516396282527879),(1237,125906027970693),(1238,1108016912255041711),(1240,16845824150),(1241,15503646870),(1242,9408852906269715611798),(1243,55313890842610679671480414),(1244,572019282331623472),(1245,999899734335553686),(1246,468412297619251205),(1247,56631627399206),(1248,9335151509363249086587),(1249,17114259606),(1250,9408947495607329104049),(1251,131951059410985),(1252,1139534415213011092),(1253,140202833797313),(1254,139101174472878),(1255,9076870068535266418886),(1256,73752444949314401467441285),(1257,9445881518900375175340),(1258,3689754181594427990020),(1259,37783101318059662709923844),(1260,16106987561),(1261,17114259609),(1262,9445881516150925017260),(1263,9261364533069014925476),(1264,77380587570812985120686244),(1265,9445881518899099713708),(1266,140750441906321),(1267,1098976176955883653),(1268,1139511322381287557),(1269,1144046262049292393),(1270,1080989267109158966),(1271,16107995241),(1272,131956831232101),(1273,824251651749724292),(1274,77380144799411771899838671),(1275,4169432557562009690129),(1276,9003002017000365129797),(1277,134153036513413),(1278,1747442840008957956),(1279,4612172464368527310884),(1280,3136320334185749331972),(1281,508960089911697440),(1282,9445872512250809188540),(1283,117107988676740),(1284,1153061709319946462),(1285,9445872501804106219688),(1286,15053047628335000698926),(1287,106115355779217),(1288,1787959290313760772),(1289,1148550411634647238),(1290,14905424107008606674981),(1291,8389361755),(1292,1837530776884428881),(1293,125358017388709),(1294,16980090944),(1295,563012082607079492),(1296,69827377897573),(1297,22542136057861),(1298,68727060865121),(1299,125358822826131),(1300,3173083187703512612868),(1301,1819489987478298665),(1302,1153061708514517214),(1303,571992890025566240),(1304,999917878962077719),(1305,3837377684775725842509),(1306,62126769381408),(1307,968371786755506323),(1308,50583239802905),(1310,53332018855953),(1311,37480722248671019093557292),(1312,74357830281905344559374511),(1313,15089621313624238792708),(1314,3837386691973973729321),(1315,1761463),(1317,3837386693623241170985),(1318,4501496501875354673202),(1319,980479945325401194999694303268),(1320,1783487578738401321),(1321,69825498669088),(1322,572010485097603104),(1324,972894630118162585),(1325,9445701345220748083264),(1326,1148550411030372535),(1327,5192923331761572848961158693486764),(1328,391851654649405465),(1329,468396903785209861),(1331,9445872510600199241915),(1332,7674777876553801015436),(1333,140204712845505),(1334,1026918033095172228),(1335,1148553160883462366),(1336,77380587633871627382005948),(1337,9003002018649834406021),(1338,222652782518278),(1339,9445872497404247572628),(1340,9408979022453853921468),(1341,121501739794452),(1342,1067415241476603984),(1343,122405252013124181435760646),(1344,8744265654877200973903),(1345,106115489857585),(1346,549493036112371767),(1347,972895730905170070),(1348,8389361723),(1349,1148555359906676951),(1350,68725651152941),(1351,9408979025753060286686),(1352,4132476041012858945552),(1353,77078319285472674971369664),(1354,1148557009375445175),(1355,9408947495606255362224),(1356,38387232159441056772317225),(1357,1837538475210555468),(1358,1148550409084174481),(1359,9076798001594171441302),(1360,123314123377395616809844740),(1361,167679415926828),(1362,33852284393686771224117264),(1363,14967038078),(1364,9335151509363249086651),(1365,69822948237350),(1366,972895727079120967),(1367,9408947495606255362220),(1368,12953559164),(1369,3099395315889445421062),(1370,134153036554388),(1371,9408979023553701462238),(1372,3431477246560666009606),(1373,141304224292976),(1374,463926292258414633),(1375,73752887684684622807072900),(1376,563007134804648013),(1377,1148557009375445207),(1378,31434395847454167855718408),(1379,139104261480615),(1380,1153061709118423255),(1381,118209782145156),(1382,9445872508951535780027),(1383,30239858483222),(1384,247725470584791078),(1385,21104029984378296954341960026960355332),(1386,38388006931716396070641746),(1387,563007134804615245),(1388,1004420927289540672),(1389,126459138875433),(1390,53332488609824),(1391,468430992672219143),(1393,9445872513900143394990),(1394,9408974517205159870566),(1395,9335151485720930320532),(1396,382828510462550021),(1397,486445941273698340),(1398,30528771529027799841030148),(1399,68725987065921),(1400,756661917842055193),(1401,3837386691975785865248),(1402,1783495277937418316),(1403,139101174423700),(1404,14967038156),(1405,17114521783),(1406,121502545199136),(1407,17181450385),(1408,11732696752056584101934),(1409,77380661380308928101482672),(1410,139101174423716),(1411,563003284902903825),(1412,9482446177196128600118),(1413,468429892825489444),(1414,27203708975691972105781252),(1415,132504104681649),(1416,138005085192340),(1417,9076798001593969074199),(1418,9297978721614351212598),(1419,4501446951832817950743),(1420,17181450256),(1421,609136625549358428175966994566),(1422,67103352950434537419497510),(1423,8523395679932774531204),(1424,9445881522748665798861),(1425,9445881521099734130863),(1426,68725181661209),(1427,2398355982998862823446),(1428,31435871794158843363450912),(1429,132503634845865),(1430,77077913394052658443714729),(1431,130307430326404),(1432,1468220762757849127),(1433,463906499438460975),(1434,463901001544548359),(1435,468430992672694351),(1436,35737148006417),(1437,1107986125593895081),(1438,1315111017260556292),(1439,454914145603756037),(1440,631423777164367615754777624614),(1441,131407076188294),(1442,1013431426489106636),(1443,123709890928846),(1444,53332622876737),(1445,69823350890528),(1446,12282282007),(1447,76473782561672966145056988),(1448,9335065929974743072916),(1449,9445872513900143747292),(1450,1153054008711528608),(1451,139104395731104),(1452,1040432131183132807),(1453,1148550411634352305),(1454,8892375604549394137252),(1455,74357129233564152391721113),(1456,1080989266169634856),(1457,1148557009711120577),(1458,972865490711093381),(1459,118757524643975),(1460,8855513613009849483408),(1461,122606351818844),(1462,972865490711117959),(1463,9003056068991047205012),(1464,3689691126247949647876),(1465,81919790997589),(1467,3136189700106184990726),(1468,88517196365916),(1469,3468379745757845192725),(1470,117110606282900),(1471,9003096603039176081581),(1472,69827377766485),(1473,8523849825),(1474,9003074085041173471396),(1475,12282159236),(1476,9076770979996407218326),(1477,14295408774),(1478,9076834012796655354024),(1479,797199263834407016),(1481,869298094659076241),(1482,106115490070673),(1483,9445872506202488479932),(1484,563003285842878496),(1485,563000535318634528),(1486,69827377872958),(1487,391858252256043033),(1488,68725181661252),(1489,75566940623003906559590578),(1490,8117526774614171222150),(1491,53332018757657),(1492,53332622934081),(1493,572010484829167681),(1494,1153061708514443439),(1495,118761551372435),(1496,9445881505701805949078),(1497,1013430876733325465),(1498,9408924968811890999441),(1499,76473450434700800018350225),(1500,9003042535650968633477),(1501,125906699231380),(1502,77380661420849022000488670),(1503,9445881521099398504670),(1504,6510092350),(1505,1153061708313141455),(1506,1153061708514468047),(1507,8523368657784919343254),(1508,1153054008711389337),(1509,1148550409084018841),(1510,972883632652992660),(1511,999917878961823879),(1512,633901773675247879289155584148),(1513,140754603065569),(1514,140754603065551),(1515,140754603090127),(1516,9335065929974743187604),(1517,1148557009711145135),(1518,9076770979996205965462),(1519,761192459732680849),(1520,4686035998007800373303),(1521,8302007727800557535380),(1522,9076798002144061571207),(1523,1080994217999245484),(1524,8191327264457945718919),(1525,999917878962151559),(1526,9076838537839242788999),(1527,76473561187228334476247204),(1528,391843406298685448),(1529,999917878961578119),(1530,91813382119446),(1531,74357129229057803783684231),(1532,121506840191070),(1533,35738289045521),(1534,1130525566757953671),(1535,7583834129),(1536,4362584089),(1537,69823350890521),(1538,572025879736934462),(1539,9445881507354093682848),(1540,184665178586120209),(1541,9445746396616225063065),(1543,138554573168781),(1544,9003056070092773687460),(1545,69823350890544),(1546,9445872495206566863053),(1547,1135039063399170237),(1548,9076798003793396162695),(1549,4169459613797343305769),(1550,77380144848956864486310063),(1551,6510092336),(1552,128108541542441),(1553,609136020754362200886062203014),(1554,563003285440184388),(1555,83016819294246),(1556,9076798003793396162710),(1557,9335137994716412084412),(1558,1148557009375502556),(1559,1148555359906676919),(1560,69826371084375),(1561,1040432131183288470),(1562,117109935079577),(1563,972885831676248197),(1564,626473226745202394264494555204),(1565,125906363646100),(1566,1139516820879155369),(1568,67624327667744),(1569,125906363687060),(1570,10268876934),(1571,134153036587172),(1572,125906699378857),(1573,1085494515534733448),(1574,127005875388582),(1575,47834460635158),(1576,9408911461862038323398),(1577,9408924972660920205478),(1578,38386715538020300621275180),(1579,68725986992196),(1580,12282282137),(1581,792726454291046533),(1582,67707742059733873673289876),(1583,73752924623204367514050724),(1584,391858251249369095),(1585,1468229559052197894),(1586,689133216091668501),(1587,6612379995671306050116424070217734),(1588,117109935120517),(1589,35735805804564),(1590,68725315903513),(1591,122601385639958),(1592,77078245480485820719317014),(1593,1139534415213011097),(1594,134154579902612),(1595,42540427933790804778689814218281549996),(1596,140750441906329),(1597,140204713058535),(1598,140754602025055),(1599,130306356584580),(1600,77078097870495646521802902),(1601,572025879535558743),(1602,68725986951200),(1603,106115489988761),(1604,125907034923177),(1605,6235720156976914792583),(1606,631424986976067800034003714128),(1607,3763487110841554223108),(1608,572010485164728352),(1609,4685909891720273322016),(1610,53330676416537),(1611,7969754636150751002757),(1612,121510263562405),(1613,1153061708849987707),(1614,60480052568102),(1615,990910679573217413),(1616,140203907358880),(1617,1837521980522930254),(1618,15436415081),(1619,968379483134885942),(1620,9408979023553500029150),(1621,75566940623003356736667826),(1622,1153060606586691772),(1623,47833453633555),(1624,633893310382813301946463813784),(1625,1153061709319749815),(1626,3837386668333064380454),(1627,761192459464155268),(1628,468400752277233669),(1629,391843405828882440),(1630,139103322218702),(1631,1134976383651856408),(1632,17115717215089039464917264092310323204),(1633,4649011904371877331020),(1634,2535548814157015163209898149330948),(1635,47832447107091),(1636,1315106070062211076),(1637,972895727750684819),(1638,423386197419933721),(1639,8301994206003069091976),(1640,1153027619962560672),(1641,16912474209),(1642,53332488618001),(1643,84122774061188),(1644,8818336396986193051784),(1645,38386900045993434027507756),(1646,53332622811168),(1647,30829305680793252013326340),(1648,837770147548962983),(1649,9335183005420361162902),(1650,885524789128048197636),(1651,1475820599486753849348),(1653,1819489987276906528),(1654,77380144655277887561465880),(1655,4058752127205888016406),(1656,4058752127205888040982),(1657,1044931881915957381),(1658,71939646596761015184359593),(1659,67103352950413652806238343),(1660,67103352950438941372235908),(1661,1153051809688166560),(1662,8560329705974398263431),(1663,1783478785128718412),(1664,13503521126143398363185),(1665,125906028011653),(1666,990909030104334469),(1667,563003285440184340),(1668,572025878663061566),(1669,117661570228361),(1671,81922005573714),(1672,3763541157889266212870),(1673,16577429637),(1674,9076766458802244731033),(1675,3837386668332997222408),(1676,222855504085979446974875844612),(1677,309519165997544756920166334510),(1678,3837138962656239230993),(1679,4685972946511357853718),(1680,1153061709118554343),(1681,1071984270166507591),(1682,13745371881480),(1683,3210048751038498021398),(1684,391851654179504153),(1685,4685914399718014181426),(1686,423386199232012307),(1687,1148557009174192321),(1688,28715308994614063085436932),(1689,508966138500735047),(1690,53330676531248),(1691,572008833883758630),(1692,9335065929974877429893),(1693,222852783929048802568889098284),(1694,16510279846),(1695,38387232159450402621153321),(1696,31133566525269388095316006),(1697,968361891083747464),(1698,33551012259561783922475052),(1699,3763500621640436334596),(1700,68726725238869),(1701,999917878962077849),(1702,35738289045529),(1703,16577429668),(1704,1004372540053184550),(1705,126457663250599),(1706,279808000370424894123485380652),(1707,8523849836),(1708,34156176249234388490338350),(1709,8523409194030259167385),(1710,68725986951193),(1711,88255422209552704338198532),(1712,1783494178157273166),(1713,3837377684775725506565),(1714,463926292795170823),(1715,4095641094161963606038),(1716,69826370871355),(1717,4169432590550647283760),(1718,4685981953163004616783),(1719,135252212596775),(1720,143617668984422448746939432964),(1721,62126769553449),(1722,423386199433338905),(1723,68726725271643),(1724,3468402264857574121497),(1725,15053106176229332729888),(1726,1842020078028251140),(1727,13429788191944442781740),(1728,508967238012370989),(1729,108307734503444),(1730,53330676531225),(1731,15089828503397293301780),(1732,391843405828792327),(1733,62128917159968),(1734,653651987447636647234280407044),(1735,1013431976379195575),(1736,1819524072808636460),(1737,463926292795531271),(1738,563017029469773901),(1739,51131653275669),(1741,74357830277398994273820838),(1742,554003234286264358),(1743,4685981958661636603942),(1744,53332488618049),(1745,468430991934283783),(1746,468430992672546863),(1747,9335115478367811158180),(1748,9334921777395418972184),(1750,1819489987478233120),(1751,98531291680769657035685929),(1752,436899746557763616),(1754,508963938873499696),(1756,21103786602892809174683443593027772464),(1758,756688307261988949),(1759,427889798859579414),(1760,15089828495700107870212),(1761,1148557009711014110),(1762,123616465476733266517180420),(1766,572025878461669447),(1767,572025877991931983),(1768,1012661249297576467108089462788),(1769,35735805788168),(1770,4505289598187145591625305937544732784965566508),(1771,8389353557),(1772,68727664844845),(1773,1139534413736312985),(1775,67707742059752015615148180),(1777,1819488887698251794),(1778,1134989577791782966),(1779,9335079445721897246888),(1780,9335007370533189910674),(1781,626471413061253009550160543838),(1782,436901396496424985),(1783,184661330094096391),(1787,7084297404314439647286),(1788,8389492795),(1790,139101174366368),(1791,172880724286826282951558387770916390191108),(1792,1134998375629815862),(1796,88255422205017766615908356),(1797,11732696745459514335290),(1798,76473561133181838197891236),(1799,3689740674640413638676),(1800,16617276999079299553541270503644381204),(1801,310765968152494085),(1802,3689713644246086500356),(1803,7305658333200229924999),(1804,2140065534968940511236),(1805,15053115190025522962517),(1806,436899746759057433),(1807,274849892430330134443007098934),(1808,17114013750),(1809,139103321440310),(1810,9334921779597931888664),(1811,17113989174),(1812,626465670072890648455405158480),(1813,8412728728486946340988),(1814,84122639843460),(1815,35737148137504),(1816,77380661434362020241481917),(1817,1992356458997481521156),(1818,68725651382341),(1819,563000536661114957),(1824,171520924168810484483171334781911703797764),(1825,3615931166055800913958),(1828,713082480242538943676059615244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218443c863f0fc1 0x162c1e8463f8c3a 0xba4275866d13ca 0x1eac41187e702fa) (w 0x21843ee46e58c7e 0x1b342e386e51036 0xe241c883970af6 0x1b3624a83951986)) (q (w 0x1b961468d2b0dc1 0x199c3ef857f0fc5 0x106a380c61d112a 0x5c0f28345056a) (w 0x1b942fb86b9003e 0x1d0625183d90e6e 0x1ae400f801703c9 0x376c3f1476f998e))) (q (q (w 0x1c0416b87a7102e 0x7a412582590e03 0x1ae466d801f002e 0x1d0437286310c76) (w 0x1dbc0d581b10e6e 0x1cb438383590e46 0x1b3425183d908be 0xc9422e844b0da2)) (q (w 0xf641fb83f906d6 0x61c4aa46cd8fea 0xe543d5881b0fce 0x1d060c3831c8da3) (w 0x6bc42ec03b1c11 0x6bc42e841a915f 0x217636e86ad01d6 0x1c84466c1b10689)))) (q (q (q (w 0x1b8c38b88af0ede 0x1c861aa8aa1065a 0x166434349af803a 0x2dc2524c57b1477) (w 0x26bc20d80ab01d6 0x740a283d906aa 0x331c466841a935f 0x2174393800501d2)) (q (w 0x26bc25387450e8e 0x26be00e814507b2 0x10bc20d80ab16e1 0x26bc52bc3530722) (w 0xc36683d9003a 0x330a4d7caf1028a 0x2996222839108f2 0x129c3a280cb10b9))) (q (q (w 0x299420d80ab088a 0x2a8636683d907ea 0x15ec60d86bd0fed 0x2994550838d072e) (w 0xf644d783f508ba 0x2bc40a28003092a 0xbdc3708dfe8d7b 0x93412a8dd4935f)) (q (w 0x35cc35786b50616 0x21743b189af01d6 0xbdc37083d9003a 0x365c1fa4a659a7e) (w 0x1b341ec82f714ca 0x2a8639084a694cb 0xcb2570c85d0e8a 0x1d1438f84a706aa))))) (q (q (q (q (w 0x2ac075885d0d72 0x1af43fa4b758836 0x2bc40a2800314ca 0x29962dd83608d7b) (w 0x7406183d915c1 0x18945328ca895c3 0xf645708b7494cb 0x741ec8a57003a)) (q (w 0x1b2627b86c894af 0x2b3c12782131549 0x22bc6d7828b0dbe 0x1c8c4c38c610476) (w 0x2a9600e83d910ba 0x1cdc570c7290689 0xf6455280050dca 0x2942372c4150946))) (q (q (w 0x22bc6d7828b0dbe 0x261c5bac72318c2 0x2e4600e83d910ba 0x295c37284a30186) (w 0x21843eb46e58d9a 0x295c1fa845d0da2 0x2bc40a286cd0d7a 0xf640ec864f0006)) (q (w 0x3ac0558ab894af 0x128c57886cd0836 0xc1fa814514ae 0x30361ec81d90c9e) (w 0x1be439a863b1509 0x2b3c12c87230e52 0x30fe0008cb9068a 0x30fc42e8b75191d)))) (q (q (q (w 0x17dc158884096eb 0x1cd43b486310b52 0x2b3c39187290e02 0x32e41a281e50496) (w 0x79600080150036 0x1b7c56782130de9 0x8ec4578daf0516 0x2174647872318c2)) (q (w 0x295c2518b7503ca 0x10541ec83f508ba 0xc36686bd181a 0x76457881450c9e) (w 0xc57886cd0186 0x7960ec81450c9e 0x33940ef8aab049d 0x93c72441df8d5e))) (q (q (w 0xad42fb863b0276 0x1b5c35781df1c12 0xac635486db000e 0x6ac0ee82190df1) (w 0x17dc31d86750572 0x2b9c3eb41dd8d6a 0xa2415a81e3031a 0x2640bb42198c3a)) (q (w 0x79c0d5808302a2 0x8642fb81dd0276 0xd941b6836f0562 0x1ae41f980bd06b2) (w 0x7405580070dae 0x1ae436386d90e66 0x106c05580eb10ba 0xf640f2801d0dca)))))) (q (q (q (q (q (w 0x1af457880030d9a 0x295c25184a10c9e 0x15ea04cc1d9028a 0xa2422982b90cee) (w 0x6343eb82e90556 0x1af430e81df03c6 0x382452b84a3017a 0x331c4b986a90db6)) (q (w 0x1b3400e80990362 0x193c0018af1028a 0x184c1fa417783b2 0x2640d8897302ee) (w 0xf643668a570946 0x193c0018af1028a 0xa2c721409983b2 0x93c10c85f682ef))) (q (q (w 0x382467281770e86 0x1b6c35786b90c9e 0x9a40f441dd8d52 0x6540a8816b19ca) (w 0x17dc3a1813b0406 0x193c0ee81ab056a 0x1b6c00386d70d72 0x8cc2d640078d52)) (q (w 0xdbc00385d10bae 0xd6420d836506da 0x126c35c89870e66 0x51404c8497093a) (w 0x1d8c37f83f3017a 0x193c001801d10ba 0x1e1ec81d915e2 0x3ac20d8b911549)))) (q (q (q (w 0x193c00183d9000e 0x7640a280990936 0x4ee58085f6800f 0x1c8c39587350e26) (w 0x1b8420d81ab068a 0x1407480ad198e 0x193c00183d9000e 0x51404c849d0936)) (q (w 0x8e415c400783b2 0x15ec29685ab0be6 0x335467241958362 0x125c24d835906ca) (w 0x1dbc1f981450132 0x25cc35486db1c12 0x740d88af1198e 0x1c0ec864f0006))) (q (q (w 0x1aac04c83d90cb2 0xd62003c09907b2 0x7435c816d1b62 0x137c1838dae83bb) (w 0x117c20d82bf06ca 0x1c8c0ee80eb035e 0x193c00183d910ba 0x7640a284970936)) (q (w 0x741f98099000e 0x1cd43a685f683bf 0x794391834483cb 0x2b4370841b05e2) (w 0xf640ef800501d2 0x127424d864f0006 0x7640a28099092e 0x2641ec8659000e))))) (q (q (q (q (w 0x11ac3968cea83bf 0xf640ef83f709a2 0x125c24d864f0006 0x26400381d9028a) (w 0xfd470a84de83bf 0x796531846f02da 0xfe4235876f06b1 0x331c4b981e507ee)) (q (w 0x125c00381df0362 0x193c00180990936 0x1e0ec814507b2 0x6ac056813b0dc1) (w 0x1c4c00e876f0d72 0x33fc397845f0133 0x125c24e849b06b2 0xdb432d87f48277))) (q (q (w 0xf6409d83f3000e 0x51a09dc1d9028a 0x126c09d80031c6a 0xfcc0ec8145092e) (w 0x51a09dc3d90cb2 0x51421780031bae 0x17da0efc3d903b2 0xcb4056871709ea)) (q (w 0xf640a3844d198a 0x740ec8003028a 0x38cc6df41e583be 0x740a281df03ca) (w 0x77e1ec81d915e2 0xfc0f2c0371c11 0x8ec6648daf0836 0x8661a2841a807f)))) (q (q (q (w 0x1b74393803f1c66 0x238425387450e8e 0x77c1a9835506da 0xc0a28af107b2) (w 0x4ec00e83f303b2 0x93e07d89b283bf 0xf6400181df1741 0x1c8420d41df83b2)) (q (w 0x5141ec80eb08be 0x2dc2134cb7103b2 0xf640618269085e 0x740ef81d9028a) (w 0xc742de890c84d3 0x262158c6970d0e 0x1b7439a8727007e 0x129c3a287470e96))) (q (q (w 0x23843fa403f803a 0xd4c1aa836d007e 0x7640a283d904d2 0xfcc0ef813b000e) (w 0xc84120890c807f 0x26634b81870e82 0x1fd41ec803f1741 0x18dc542403f800e)) (q (w 0x126c71a89d48277 0x11b40ec8145092e 0x77e1ec8c25003a 0xc640c6824b03c5) (w 0x98c04d42418546 0x20c672882b02d6 0x38241b2836f1942 0x1b6c1fa8359045a))))))) (q (q (q (q (q (q (w 0x2ae435c890d0d8e 0x298c120885d0d52 0x6c40bd8cc712e6 0xc3d487e5105e) (w 0x126c24e849703be 0x764578814507b2 0x20e01f80bd000e 0x330a04dc6b70f85)) (q (w 0x7640a281df9bae 0x6cc0f2841a8483 0x79636e86ad0682 0x51425383550481) (w 0x30c06581e50e8a 0x1e820f2c3d903b2 0x106a120c17b0306 0xd4c1c8842f1c66))) (q (q (w 0x20c0f2803e84d3 0x32c23d83f504d2 0xf640ec8af1028a 0x18a44c18b8c83cb) (w 0x36540a342698522 0x79425084a30c66 0x5141ec847b07ea 0x26434341e583b2)) (q (w 0xad634f89a48133 0x2a2415c859f0601 0x14b41cb85f3032a 0x2a820cac1b10af6) (w 0x1c3404181950722 0x386c42e87630e8a 0x11ec1fa81450d72 0x331c4b981d914c6)))) (q (q (q (w 0xf640f2803f0362 0x2534003c0070fea 0x20e292881a807f 0xfc00186ab0d99) (w 0x764578814507b2 0x133c0ae4003800e 0xa4407d82c3058e 0xfe08582c2800f)) (q (w 0x196c1b6845f16e1 0x32c23d83f51bae 0x7640a283d90186 0x6561c88cc28217) (w 0x25320f2c2f50df1 0x117c0ee410b8216 0xfdc1fa83650186 0xf640b6846f09be))) (q (q (w 0x1af40a284970936 0xe00181d90216 0x1abc11d85050cb5 0x15a432d410b99fe) (w 0x8ec70c85f6860f 0x11346bb850509fa 0x37471387f686a7 0xd4c66183910836)) (q (w 0x30c0ec81450216 0xfd40018ac10196 0x2932085ca8907b2 0x18cc70d88e1051e) (w 0xf641fa8a890216 0x30c00181d9028a 0x1944526410b908e 0xd4e52e8796851f))))) (q (q (q (q (w 0x293a085c47b0215 0x15dc09d825784ae 0x95a1aac6af09fa 0xd544ff42578d5e) (w 0x11ec32d43558476 0x32c1aa850506df 0x764578895d0186 0x42c23d83d907ea)) (q (w 0x30c1fb410b8006 0xba4151435587b2 0x1abc11d809b031a 0x10be24e8cff197e) (w 0x8162178205197d 0x1ea43e980fb1bc9 0x93c3f044539b52 0x359422987990f86))) (q (q (w 0x128425187310d5e 0xc9c1aa842f040a 0x76457881450652 0xfdc05e810b0006) (w 0x8161ec83f507b2 0x1407488cb0431 0x36bc11886f881d3 0x106c14582bf031e)) (q (w 0x31840d7823b1aca 0x1c9407486af01d6 0x126c24b8cff0e5a 0x5dc7058d408433) (w 0xd56279853f0362 0x206441782b1104d 0xac41ca89548563 0xf641aa87d70482)))) (q (q (q (w 0xd5638782b1892a 0x8c4378870d0561 0xafc0c783911b5e 0x8ec6b2841b0516) (w 0x1abc0758c61035e 0x86406183550e4a 0xfdc1fa83270652 0x42c102800307b2)) (q (w 0xac60ec8af1028a 0xafc0c782fd19b5 0x31840d7823b0516 0x128c39886af01d6) (w 0xc9c06182b10942 0x8141fb83f50652 0xc0ec814507b2 0xac637987dc840b))) (q (q (w 0x29b21aace2b1031 0x379c04b8dfd005a 0x1f5c12083551b52 0x764578846f09f6) (w 0x81422e810b0006 0x10be2378204872b 0xac400184fb1c55 0x42c102845d085e)) (q (w 0x358c465445383b2 0x13cc55e8d651466 0x1f9a22fc00307b2 0xac422987e50c7e) (w 0x10bc22e810b092a 0x814222839508be 0xd52229c1d9028a 0x81422e810b09f6)))))) (q (q (q (q (q (w 0xd560ec842f0006 0x8ec144818d0549 0x3a4357442f98c2 0x10bc30983f90652) (w 0xf6423c87310e4a 0xc1ca8205088a 0x7640a284530946 0x1f5c1aa861d05d2)) (q (w 0x13cc3a985f681d3 0x106c05687391a22 0x8163968e3303ba 0xc321aacc410e9d) (w 0x5b41aa85f71bc6 0x814002823b0a02 0xfd419483270e5a 0xc57883d907ee))) (q (q (w 0x125c24e849b0216 0x11bc07481d9028a 0xca41938218840b 0xc0a283d907ea) (w 0x816237820503b2 0x7640858af1197d 0x2bc471180828433 0x20e10c81d9040a)) (q (w 0xadc09781790f11 0x1f2c14880fb0ec2 0x1aba10cc61d03b2 0xaa40c6823b0186) (w 0xca430e87c50522 0xfd419384a30e62 0x2f404187f50942 0x42c00183d907ee)))) (q (q (q (w 0x1fd21aac1d9028a 0x36e4185410b8216 0x2edc3d3839584c2 0x1e8415b877b0302) (w 0x814001849515e2 0x7640a2835508ba 0x10be08580e90106 0x5e4229c08502b9)) (q (w 0x3340698789001e 0x3ec10c82b7094f 0xe540a242198f96 0x1e0a1cac1d90006) (w 0x5f41ca87f3176e 0x12542178219056e 0x1174102800309f6 0x20c0ec814506aa))) (q (q (w 0x1e92041c10b01d2 0x1a1c31285990a7e 0x8663d5868f1412 0x51424a8af10f42) (w 0x42c04182050006 0x23544ee435583b2 0xe5c60d88170292 0x20541caccc3071a)) (q (w 0x20c0a2849508be 0x3a41fa83270216 0x206c0ec800307b2 0x339468b442f840a) (w 0x234444344cf9aca 0x1a2c2cc85bd0ba6 0x5a426788150c4a 0x190430e82610622))))) (q (q (q (q (w 0x390452444cf9036 0x234440a822d1aca 0x235439e84d193ba 0x206c26788170292) (w 0x78c35a8a14899f 0x95a27ac1b11aca 0x174c282856d0476 0x2054312868b0b32)) (q (w 0xc2c17a82f109ea 0x134443a423b84c2 0x8ec40b814911aa 0x30c267848d0702) (w 0x190421783570886 0x2bc41f7881b0c3a 0x20c1028145092a 0xfd419483f70216))) (q (q (w 0xc1ec81d901d2 0x20c22f8e288477 0xc9c661838d072e 0x81400183d907ea) (w 0x8ec08581d9028a 0xe2411d810b197a 0xf641fa83271986 0x7640a282050006)) (q (w 0x125451d853e84af 0x10be53287f086af 0x1a3c33384eb06ee 0x122421744cf8c82) (w 0x1a3c1ab817d099e 0x110c3fb861d092a 0x42c041814504ae 0x76411d83550006)))) (q (q (q (w 0x125423c83948477 0x95e40a881b088a 0xddc3b985d90d0d 0x1a3c333817d09d6) (w 0x1fdc1aac6410c3a 0x13ec10282570432 0x8ec22e844508be 0xc07480830216)) (q (w 0x7645788145092a 0xc9c68c89ae8217 0x128c25080030652 0x42c17b86e1028a) (w 0xe04181d901d2 0x5161fa8d9707f1 0x20c08582f70006 0xd62001c3d901d2))) (q (q (w 0xfd406083271b8a 0x20e1ec8b3f07ee 0x1a1c67685b71219 0x1ea418387a70d2a) (w 0xc6f687990f56 0x243418e40e9892a 0xe441cb88528217 0xf641fa83271986)) (q (w 0xc74135890c840b 0x1a5c11dc3210433 0x1eac3d0824104af 0x1a5440b43218f32) (w 0x28e419043578d2e 0x3a66de83d901d2 0x32c06183410d5d 0x2b041fb87310836)))))))) (q (q (q (q (q (q (q (w 0xc1c3de439587b2 0xc3df817b1942 0x15dc31b86fa885f 0x243432d8657045a) (w 0x3e4007819b0546 0xd640bd8c5d01e6 0x10441f78c25064e 0x20aa221c4cd07b2)) (q (w 0x110e22186cb1792 0x2f422183070fe9 0x3a421784970936 0x1a5c04c442f908e) (w 0x205a22fc7b70887 0x9041ab80991942 0x1a5c10c40998226 0x26418388190dde))) (q (q (w 0x10bc089824108be 0x26607484950006 0x1f5a074c6950fe5 0x117a04cc7f70132) (w 0x31c3d342198006 0x10be50189d486af 0x117e00e89d70cb5 0xf6461284970936)) (q (w 0x13463108b6e899f 0x1e8a27ac19d0abe 0x133c1ab84f5018e 0x36f41ec8c25064a) (w 0x31c3d44357817a 0xf641fb8357099f 0x31c19043578132 0x149606387a08a03)))) (q (q (q (w 0x1eaa280c5011b79 0xd5c280463b818e 0x117c3de4357908e 0x126c24b817b1942) (w 0xfdc1fa84950432 0x1f043df83d90006 0x3a10cc3570006 0x7d407c850180e2)) (q (w 0x1a5c18b824518ba 0x182430786850d16 0x2eec44182a9121a 0x14ec644819d0c42) (w 0xc5e24a8411103e 0xf641fa845f1041 0x183c2b38c8c88bf 0x267c154851b0c12))) (q (q (w 0x134c22f819d0c42 0xfd4192801d085e 0x12541ec849b092e 0xc943aa442f817a) (w 0x674310899f07ea 0x10bc409881908bf 0x125405e844307b2 0x10bc5e58316885f)) (q (w 0x86404c80bd07de 0x160c28b431786ae 0x1d521abc55f0332 0x10be0ce8621133e) (w 0xc5c417845f1045 0x86404c83d9017a 0x1a1204cc7d7108e 0x18a407d88690c1e))))) (q (q (q (q (w 0xc5e31489d28433 0xfdc221c0c70f35 0xa4c441445f87b2 0x187417482a7113e) (w 0xc7417188828c7f 0x1a44328c17b112e 0xc741718cd08ceb 0x21ba35ec6910d6f)) (q (w 0x117a363c2e90d22 0x3a366c0990d86 0xa8c14a80f90336 0xba45b982a718ba) (w 0x1f0420883ef0c3a 0x1b5e0bd84cd0006 0x31da368c1130da1 0x220c4508c890c8a))) (q (q (w 0xc8c442826b0e2a 0x1b42191c61d05d2 0x26422f86cd0dae 0x1b3606387988133) (w 0x2342368cb2313c5 0x182415386d7975a 0x187432088d50da2 0x164c5ed89e28da3)) (q (w 0x19ac30481970702 0x2eec15382a310ea 0x57236cc61d0c82 0x1f5a046c0f9011a) (w 0x2cb43e740998132 0x1f344ff80830ace 0x20e6de87d30f2e 0x1a2a36ec5f91101)))) (q (q (q (w 0x1b4e30782930da6 0xc3c35780eb159d 0x1be2372c2f50dc2 0x1bce3fa86ef9736) (w 0x1a2c2db820f059e 0x1a9c36982a70bf6 0x1cb437286dd060a 0x12541b284d319fe)) (q (w 0xfd424b849b099a 0x38743cd42cf87b2 0x1fc44b489d48da7 0x71c380c68b0b32) (w 0x2ad416285fb0352 0xd9416780830522 0x6340cb86d3075e 0x125415184f50dba))) (q (q (w 0xc9405e84970936 0x211c1ec83f5003a 0x13346de83050d4e 0xc3417886f28107) (w 0x211c00e82cf8dca 0xf641fa83650e5a 0x71c469870089eb 0xd9416281a9037e)) (q (w 0x13d43e286290522 0x1b4c1b284d319fe 0x125c24d84950106 0xf641fa801d017a) (w 0x1bba041cdbd108e 0x1b4e37284f59512 0x1f12377c7bf0f5a 0x276c167c01d059e)))))) (q (q (q (q (q (w 0xd942698cff0e5a 0xfd442384970936 0x2646d0808307b2 0xc44118830c8107) (w 0x5b437744f589ea 0x125c24d8cff0e5a 0x36f410c8063003a 0xf641fa84950006)) (q (w 0x18e0418099108e 0x47c35c803b0835 0xf640b980c11afa 0x1e5c0b686d28433) (w 0xd6439682190f52 0x7424b849b19fe 0x1e8a369c3d907ea 0xd9470e87a9085e))) (q (q (w 0x88a217c325064e 0xa44314839b1172 0x2f424a842f0da6 0x26442383d907ea) (w 0xfd2031c0630106 0x5b442383d9059e 0x125c24d8cff0e5a 0xf6471b40838132)) (q (w 0x20e04182cf8fea 0xd62031c06313b6 0x7470e821906ca 0x86642383d907ea) (w 0x30c1ca88f303b9 0x3ec4118c331052 0x18c3e087ab1886 0x2f40018291197e)))) (q (q (q (w 0x8641ec83f5108e 0xabc04c849b092e 0x31c3cb40638106 0x1e6a10cc8470107) (w 0x330c1c88219173e 0x195a10cc3d900c6 0x133c10c839b889a 0xc3d84219908e)) (q (w 0x4bc0398782885f 0x13d40b4842f02c2 0x37405580eb0d6a 0x7405e83910836) (w 0x77c42383d907ea 0x1fd403180990f8a 0x30420b4c2cf0432 0x21a441441df8ab6))) (q (q (w 0x30cc38f832d040a 0xe4420d80dd1afa 0xfd400e80631986 0x5a4148884707b2) (w 0xfd46de879b1c6a 0x276c3e0420587b2 0xb3e0b480030433 0xe543bb8bbd0fe1)) (q (w 0x10543f687f30d26 0x18c18284950722 0x26442380bd060e 0x1fc2031c1690c52) (w 0x30cc45981a9137e 0xa44031841b01ba 0x5a41ec8205059e 0x276c41140638fee))))) (q (q (q (q (w 0x2f41678c4300c6 0x18e1028169108e 0x18a0b4c105001d 0x1bd2031c7f50736) (w 0x63411685090ada 0xa2c15382a911a2 0x364c2fb86af0512 0x81630e83d909e6)) (q (w 0xb3e2af857f0a2d 0xc421cac68d0da1 0xa2c154818d12ae 0x77463082890be6) (w 0x18740b680c30dca 0x211c00e80bd00c6 0xc9c67f84970936 0x7761ec809907ea))) (q (q (w 0x117c0ee8e210fa9 0xf6431e83f483bb 0x7760ee8099108e 0x2f7c6da82650f11) (w 0x32f41aa439b902e 0xe6c3128a8e86ab 0x12543208355102a 0x1b4440b43558712)) (q (w 0x3741aa87f6899f 0xe441cb841b10a6 0x1fc21aac4fb07b2 0x259c3f98625040a) (w 0x1a3c368868f0c82 0x1fdc06180bd0fda 0x1f141aa8cc3089a 0x18c04c8495017a)))) (q (q (q (w 0xc9c194842f03ba 0xf641fa884708be 0xaa43048a088133 0x5720eec19d0c3a) (w 0x278c3128687048e 0x267c330851a840b 0x18740ce8bbb03ba 0x125421787f70fde)) (q (w 0xfdc1fa8325017a 0x26603183d90132 0x8640eec1bf18b1 0x211c05e82a711a2) (w 0x264148861d0006 0x4fa031c06308be 0x2ec410240998c4a 0x137c1dc877a827f))) (q (q (w 0x1a3436b873c840b 0xd5623780628433 0x654226c3d9173d 0x11ec23c87d30f52) (w 0x2a020cac063088a 0x330c33387d1071a 0x1f2c23c868f0432 0x18743208445092a)) (q (w 0x117e031845d032a 0x1a3c3d38a7d0ccd 0xe5c22687a10432 0x11e46618391071a) (w 0x111422e849508be 0x65430e864100c6 0x994253419586aa 0x313c06e8db50736))))))) (q (q (q (q (q (q (w 0x20641588219102e 0xe4424a80030f6e 0x19ac5d888d08563 0x1fd4320861d0d1e) (w 0xf641c8841b01ba 0x330c158817d092a 0x111422e847b08f2 0x6560ca835500c6)) (q (w 0x77e310819d03bd 0x6a40e3852f1029 0x330c1c88397058a 0x18c22284790c52) (w 0xc3db81950522 0x11ec03142b186aa 0x18c1e487f480c7 0x18e0ca84950562))) (q (q (w 0x226a0cac059023d 0x39c70742b181fe 0x268400743558d82 0x674480439b8f7e) (w 0x18c3fb43c98c42 0x1046bc849280c7 0xfd420b84d9003a 0xf6430088470156)) (q (w 0x1e6a226c06308de 0x18c226845f9aea 0x13640b08c5c889b 0x10441f78847017a) (w 0x129e30080dd099a 0x234459585b70bc9 0x199c334837505ca 0x18f630e86410b0a)))) (q (q (q (w 0x11bc03184a70899 0x7040458054889b 0x1b060318600894f 0x1f2c3e1818304ad) (w 0x113436080dd1386 0x35d419046c19b7a 0x11340318dbd0d82 0x12ec5d8810a8643)) (q (w 0x18040c3869701ba 0x42e00187b70f5e 0x211c05e825718b9 0x1f5c0bd841107de) (w 0x95a360c60101ba 0x11ec40c4257830e 0x1f5c22e886104ae 0x1134190810b0d82))) (q (q (w 0x270c3e5410b80c6 0x6f43d4425781ba 0x211c05e80c70106 0x1e5c6bc84f4837b) (w 0x7420b80410d6a 0x211c05583d907ea 0x37408589c30c02 0x1ea2190c0630c02)) (q (w 0xc840de80c70d1e 0x18c300884704ae 0x95c30041bd889a 0x6466087ce84af) (w 0xfe409088d1002e 0x31c0b2866b0976 0x1874347847908ce 0x11743cb87d30c82))))) (q (q (q (q (w 0x270c1ec84170082 0x95c30080dd08f6 0x42c2268063037a 0x2dda00cc06308be) (w 0x6f61ec83f70226 0xbd4185822f0571 0x2dc42bb86f5037a 0x196c32b836d0bde)) (q (w 0x2a2405580cb0d5e 0x105c02083f707ea 0x6f623d860107b2 0x205c267863d0981) (w 0x5843c488c30292 0xfdc05e8c5d17be 0x1edc40c860101ba 0xc1ec841107de))) (q (q (w 0x1b64176813e8293 0x1b4434784bb02fa 0x1fd4117c68f0976 0x3741fb80bd0f62) (w 0xc1ec81490c02 0x11340858019037a 0x86409f414980c6 0x1a3c43184bb02fa)) (q (w 0x1ac25342578f7e 0x34c06e800f11a2 0x187443c822f019a 0x105c19e82570fea) (w 0xf643f6860101ba 0x42c00c81bd0006 0x52422e8063089a 0x18e06e88688033)))) (q (q (q (w 0x1fda085c36d0659 0xa4461940198032 0xbd4129830e8293 0x1e6471287a8837b) (w 0x35f41c58358845f 0x32426e8a5519ba 0x1e9a08ac49d022a 0x1a6c3bd816111ea)) (q (w 0x70402a80690632 0x83c007831b0116 0xa540cb819b1106 0xba415382a30526) (w 0x1e645c087a90c3a 0x37421780bd022a 0x236419e849d0c02 0xf6435583d90032))) (q (q (w 0xc864b6801884af 0x202226c0b5001d 0x31c3d087a90482 0x60c3e5445f8d9a) (w 0x2bdc253c51d08cf 0x133e0b082410dd6 0x1ea4191c69d0645 0x2bdc40c44f58f42)) (q (w 0x4141cd45778f96 0x2043e98291058e 0x18f615186dd0336 0x4142fc89e70735) (w 0x6fc1488e01058a 0x18f4174890d0fa6 0x133c27a83550aee 0xb7c67044cf8006)))))) (q (q (q (q (q (w 0x2d405b8ce30586 0xfbc1488c3d1bd2 0x90437584a705d2 0x2dc43d44a782c2) (w 0xba40cd800f1106 0x25c4d082911bfa 0x1f4a04bc7cb1032 0x344c6b745778646)) (q (w 0x2a42cd80db193a 0x106c02c86b91a22 0xd640b18d7d0232 0x1e441fc8d6b0652) (w 0x20ac18c824b0502 0xfbc19182b51042 0x6425184a107b2 0x1661e4829109ea))) (q (q (w 0x380462d80b50735 0xb844868883037e 0x25c2bb832300b2 0x117c26784a70006) (w 0xd5421782570642 0xc26784a709ea 0x10bc12b832108be 0x6fc5c382c280b3)) (q (w 0x27a455a88d10233 0x1643eb439b8c3a 0x1a740c186b680b3 0x2f4063822e88bf) (w 0x35d412084f4845f 0x95c190822f09eb 0x1cda117c42f00b2 0xb4414785f70a46)))) (q (q (q (w 0xa3e31986791bf2 0xb462fb85231a21 0x105c33c83931c3d 0xacc168463d87b2) (w 0xe4c396828f0c7a 0xfe420b86790082 0x211c300847708ca 0x641ec86330596)) (q (w 0x3744db8de4851f 0xad4191882b0c02 0x133c25380970aee 0xa3c21782570032) (w 0xa3c27a8059045e 0x16412b842f045e 0x2dc16f820e812f 0x2684161800f037e))) (q (q (w 0x24044fd819719c6 0x2de1cd861d0522 0x2dc117c8a511a1 0xa3c3f2860101ba) (w 0x1e646ba87c3018e 0x16602c842f012e 0x1fd204bc84f18b9 0x66c04b80b78646)) (q (w 0x5ec20883ef0546 0x25e1908ab10642 0x214212bc94d017a 0x3c03580f90876) (w 0x6424e841107de 0x25e04b80d3019a 0x25c12b817b016d 0x132a04bc059085e))))) (q (q (q (q (w 0x25c3eb425780d6 0xace0bd8058812f 0x7be15181ef0631 0x2ac430080dd025e) (w 0x16404b82b30642 0x10ec09b42d1885e 0x10441f7860101ba 0x2de05b800f00d6)) (q (w 0xb7e0e0806b03e9 0x334069828f016d 0x10bc15982d1017a 0x1663eb809700b2) (w 0x25e0dd8ae10dd9 0xafc29382370086 0x128c1ec841b1082 0x10e001801905ee))) (q (q (w 0xe4c2938237012d 0xc17b867f1a6e 0x18041ec84170082 0xca46e840978032) (w 0x2de00183d907e6 0x2b437b41bb9c22 0x2a2447084fd0bee 0x18cc00e83f313aa)) (q (w 0xf645d080ad8e5a 0x36544a684a30942 0x2cf211bc0190c66 0x13cc28585070036) (w 0xd6200dc7a30f4a 0xfe4707836b016e 0x128c2508083108e 0x2de3cb83d90032)))) (q (q (q (w 0x31c147c39b0f51 0xdac0dd83588567 0x128c25083f9108e 0x10ba0ddc3d90032) (w 0x2dc14781bb0566 0x2de2178059046e 0x37440ddc1651c25 0x211c1fc836b06b2)) (q (w 0xf643cb808305a3 0x128c25080590006 0x1b8c00d43218032 0xc1ec8e1b015a) (w 0x18cc6ca84a30942 0x5246218c6d0032 0x10bc19080b701ba 0x31c168401b929a))) (q (q (w 0xf64190801b051e 0x128421780590006 0x1e6a00dc0190946 0x6c02c804301ce) (w 0x2d411783c88037 0x4419480db0f46 0x5946c340ad87de 0x211c1b583590f36)) (q (w 0x2f41fc84a30942 0x16400d801907b2 0x2de2d1867a8037 0x234206dc501025d) (w 0x1f1430e8ab503ba 0x6c11b81dd8fea 0x156c0fd4237885e 0xac400742d18392))))))))) (q (q (q (q (q (q (q (q (w 0x33406987c50563 0x6c21782370643 0x58412b80da846f 0xc9c3f7853b061a) (w 0x1ae41ac861307ea 0x3ac06e83d90196 0x58412b800e81b7 0xca43f7853b061a)) (q (w 0xdac1ac86b90022 0xf6406d884707f2 0x3ac17b86e1085e 0x6c11b80590086) (w 0x4600c84a10946 0xb443f989770fe1 0x1fd4482819d059e 0x11ec007806b064a))) (q (q (w 0xfe41b583590d72 0x2f406680d3108e 0x1b8420a80eb0022 0x6c11b82f70086) (w 0x1641ec84a10946 0x195a008c42f0032 0x18cc07686cf1ac2 0x18041ec84170082)) (q (w 0x44c5bd401b8032 0x310c3e240438022 0x2b4a075c7ef01b7 0x3ac19481dd08ca) (w 0xfe41b583d9082e 0x18041ec8043108e 0xc8421780190022 0x3246be4043885e)))) (q (q (q (w 0x365400d846506b2 0xfe405583f50c66 0xe4c00c860107b2 0x641ec841708a2) (w 0xfe405e82b28037 0x10c217808307b2 0x4400d83d907f2 0x3ae1f986568037)) (q (w 0x148c2fb80b1122d 0x3ac42384651a22 0x18cc2288d950726 0x18041ec84170082) (w 0x31c71940b18032 0xf6420b8041003a 0x3ae008801b0c02 0x209c30e822f1569))) (q (q (w 0x3b630080dd0292 0x3864660872b18cd 0xa3c07681bb1ba2 0x104078842f0006) (w 0x10c30083d9082e 0x211c1b580110162 0x6c00c805901d6 0x2b43d440ed8f8a)) (q (w 0x374a056c0171ba6 0x112424986bf1b1a 0xf6420b80410d5a 0x2b46e987968377) (w 0x5c021842f01da 0x3ac423836b0376 0x16400886010162 0xe00d80030032))))) (q (q (q (q (w 0x180400180e10f35 0x4404b80110086 0x3404185400380b2 0xf0427540118cf6) (w 0x1a643f240198d32 0x168c2e9401b8d3e 0x16634e87d68087 0x157c2bf86190605)) (q (w 0x2c3c18f409796a6 0x117449c863e815b 0x3ec0be81328163 0x145c607803281d7) (w 0x180408a84168067 0x66448a40ed87b2 0x6ee2d98538822b 0x13aa0eec4b90031))) (q (q (w 0x12ec3b9866706ee 0x1792117c6410d1e 0x199413782378b72 0x12545d6428f91a2) (w 0xb4634c8b528567 0xc0e2bf855f0a29 0x31244ce8915041d 0x7ec0ff823d11a2)) (q (w 0xc9e48589308643 0x1452194c071196d 0x33fa1b5c51918fe 0xddc605439b8d5e) (w 0xc821bbc7730cce 0xbc63f4321833a 0xaa41f9c5190a2a 0x21fa217c6050c12)))) (q (q (q (w 0x112615382a30526 0x124e24d833f0839 0x174a253c56f1a35 0xa3a265c5d7071e) (w 0xca4190428f8782 0x133e29d855f0653 0x123227ac6d70db1 0x4a418e44fd88aa)) (q (w 0x10a094c2e90c7e 0x16641ea404384a6 0x574123868a87ab 0x17e430285188a03) (w 0x15de4b7800e8a17 0x75a2d1c2f11a75 0x11940a745f7847a 0xecc2bc446588ee))) (q (q (w 0x11de1e08d0a8767 0xf52309c3c709dd 0xbc40f243d5867a 0xb44305830283cb) (w 0xf1c1b0463d8c32 0x2542360c3c10d6f 0xc72366c0e50682 0xea450446d18306)) (q (w 0x23ea369c6410d06 0x297c45046d782e2 0x283c138827d0c8a 0x5c460446d9863e) (w 0xb143588b8c8dc3 0x69465683368d63 0x1bae36887b68dcb 0x2d82376c61917dd)))))) (q (q (q (q (q (w 0x27643d846ef934e 0x7f644181fc8de7 0x1bde3e085571059 0x1c064e685bd1a5d) (w 0x2242387c5bd0a71 0x265417189cd161e 0x2b6c2ab88250afe 0x1fb2390c6410a86)) (q (w 0x58422e8c91030e 0x144a393c9551416 0x13dc2bf85150dca 0xfbc3cd87270c32) (w 0xc72372c0030a86 0x11bc393c49d16f2 0x1b4636888168e67 0x1ccc36885570dd5))) (q (q (w 0x1b9617480030dca 0x1e6a375c46f1921 0x7da372c6e50ca2 0x67408a88831206) (w 0x1fc2399c4f71912 0x31ec3fb46e58dca 0x1cd436186f68e6b 0x20a439087ba8d87)) (q (w 0x1e6c32886c30e43 0x351a361c0030dca 0x135405580cb0082 0xf641fb88d90c02) (w 0x205c372c46f093a 0x1a6c34886f70d3a 0x1b9637287b68e6f 0x1a7437285570e6d)))) (q (q (q (w 0xc34d86910dee 0x1ccc4f746e58d86 0x150c37286c30d36 0x1ec2361c7f10006) (w 0x152c55d879b0ca2 0x194636180030a9e 0x265422e860b11bd 0x1b0e30c857f1116)) (q (w 0x1b9614881c71899 0x1f1237bc5eb12b5 0x1cde05e8af71aea 0x39c44a89b10f89) (w 0xfdc300845d01ba 0x2b2300c73707b2 0x1d644ec8acd0306 0xc300849d0fda))) (q (q (w 0x20b43128a08815b 0x125405687210e6a 0x153c2ab81d90c02 0xd82056c2e90006) (w 0x21bc3d846018b0a 0x1b944f8881e8e43 0x1ef46ba87d10792 0x1c8605680030e42)) (q (w 0xfda233c0e708cd 0x1ccc4f6473788f2 0x207239cc5431066 0x1ec439c83c90dca) (w 0xc2a8854b0b8e 0x1c8605687211aea 0x150c4f587331051 0xa0c0c1831e8e67))))) (q (q (q (q (w 0x127405687b10fda 0x1c8424e86d10e42 0x1cf622f88128da3 0x1d0e07380c71c1d) (w 0x1ec439c83c90e79 0x1b442e385510e86 0x1c8424e80ad0006 0x1b1e36387f68da3)) (q (w 0x1cca058c0b110c1 0x1b1c058882d0a96 0x1b4400183d90f62 0x2b61748651015a) (w 0x383c58480dd1365 0x209424e80ed1aea 0x15542ab854f102e 0x35d458440b18006))) (q (q (w 0x1bbc40b86e5093a 0x193c27d855113e2 0x1a7434d80030ca2 0x14941aa40ed815a) (w 0xd560898d75093a 0x1b1e40f854b1039 0x1ec439c83c90dca 0x193c05880ed06aa)) (q (w 0x1a7434d80030ca2 0x1a443fb40b1815a 0x2c2056c0ad01db 0x2c3a056c0ad05d2) (w 0x240c38740b1959a 0x1f5a1aac625041e 0x8f42f040ad815a 0x19462a48aea8bc3)))) (q (q (q (w 0x1782368c5b90bbd 0x6a41ea45e1848a 0x1c3e2ac8b8487ab 0x5be030816f0241) (w 0x32ca390c4951965 0xda451f47338982 0x1cf602d811e8e73 0x35523a1c1cd0599)) (q (w 0x18b43a147458b3a 0x1d2e1a5853c8e8f 0x31a21bfc02b06fd 0x10d449d474d8522) (w 0x1d4e1488d028e9f 0x12a23aac4331a71 0x6045da44a98d1e 0xc0e30c83028ed3))) (q (q (w 0x345a3c8c62d1481 0x12d46ad47a98a9e 0x1d0634b8740903b 0x32d2217c5f9085d) (w 0x1a641474821836a 0x21461c68d6c851f 0x207242eca011989 0x5ec003481d886e)) (q (w 0x4a63488128800f 0x1e84431c4bb1411 0x1ce639c85d490f7 0xdde321848106ed) (w 0x21fe301860f0599 0x21d2440c4bb0431 0x15340f1488594e2 0x16b647e85ac910f))))))) (q (q (q (q (q (q (w 0x224630e82e50415 0x1e5244dc06d0261 0x362408f4795818e 0x11264688448913f) (w 0x1eea457c7590f61 0x1ee656d87b90a8e 0x22e63db854f1029 0x232e2a5854f0f79)) (q (w 0x19fa457c8af0005 0x30e21eacd3707aa 0xcda469c57f0c32 0x180c0dd48d586e6) (w 0x11742f08b5311bf 0xc9436183f511a2 0x15fc30c84f70a26 0x196632c87ec8d87))) (q (q (w 0xf6427b8513064a 0x15fc30c80030a86 0x144e0018ca5115e 0x329247dc2f71b2d) (w 0x22bc28986990d86 0x1bcc001854307b2 0x151c41445138006 0x21f440a46c39046)) (q (w 0x22be2a387f090fb 0x47c24d8d89191d 0x5cc6ba80e7173e 0x23f61ec80c10192) (w 0x2dc2224c61d0891 0xec47e83650a8e 0x39c5cf811f09be 0x7400180c102e6)))) (q (q (q (w 0x24161ec83f707ea 0x242e3d185470f49 0xebc26a849509e9 0x112413785b70bce) (w 0x21f423783f7017a 0xf6439a86c30d1a 0x13d628980030a86 0x2b427a8bab0fd9)) (q (w 0x22745ed863a89eb 0x133c30288d311a2 0xc0c30582cf064a 0x144c27a83d9033a) (w 0x22745d585248c77 0x67416783250c76 0x144c05684f5099e 0x2344533820e859f))) (q (q (w 0x22bc3f744cf8c3a 0x14960b2851c89eb 0x312c67a84770bcd 0x11de106826f0b66) (w 0x29ec2c3863b899e 0x1a642a183d90822 0x1cd60018513059e 0x2f4224820908ed)) (q (w 0x150c20884f50e6a 0xb3c34c85130006 0x2654147836088ef 0xc0c24084890c16) (w 0x1a6423b819d0c7a 0x1b1a147c513059e 0x17f433542cf93e2 0x27bc00143038c16))))) (q (q (q (q (w 0xa3c3f94477851e 0x17f62a587f08913 0x360c0ef44898912 0x122431ec51308ee) (w 0xf6432c46c78006 0x11dc28981df064a 0x3246e28ca28cb3 0x1e9c41889050182)) (q (w 0x1cd61ec8817104a 0x152c40a88fd0f49 0x236a39ac0030e6a 0x1cd4190899f00e2) (w 0x2f462186591066 0x150c05683ef0d8e 0x67430c828f0006 0x20a147c51308ee))) (q (q (w 0x18f2190c0bd1886 0x23ec1fa4659818e 0x77c19283d9015a 0x144c23b863d0642) (w 0x1a3c312887a815b 0x196405684cd0f56 0x14ec19440ad851e 0x144c0018543015a)) (q (w 0x2b6001848908ee 0x46a147c5fd0fe5 0x111c20b432181c2 0xca6394872d18c6) (w 0x11de241848b06c1 0x2152244c16b0ef5 0xb420345138e02 0xc7c13888a0805b)))) (q (q (q (w 0x17f6390882c8a77 0x186c32087711089 0x196664984dc8c7b 0x3512363c393191d) (w 0x21b41ef88370726 0x3c466e8419083a 0x7341074701893a 0x159c2e48dea8e43)) (q (w 0x1cd61268a2e8e53 0x1dc634c868d1035 0x12e4418c08902b9 0x20de05687e89067) (w 0x186c2c5832f0a35 0x121c30d853a90f7 0x9746c8487d8d3a 0x13dc0cf892e913b))) (q (q (w 0xc3444e8310915f 0x18943478862913b 0x16646918a6090c7 0x39c5fa80e71082) (w 0xe741e183d091a7 0xcbc1b043c386e6 0x21b402d86c691b7 0x1cf2363c11f083a)) (q (w 0xf7c548473d81ca 0x1b5c20c886d0726 0x27a47dc49d083a 0x23f619c802b004e) (w 0x241625083df0831 0x307a48ac3e11a59 0x9943be491784c2 0x21404f426584c2)))))) (q (q (q (q (q (w 0x7b43a486b6813f 0x1a6421c848709de 0x283249dc17d1273 0x13840ae494d8df6) (w 0x15c432813892bb 0x25ce30c870e92cf 0x27341b0848310a9 0x260e30d85b70b6a)) (q (w 0x2c844c184c10d0d 0x1e4c1e285e49307 0x261e0b3851c878b 0xc0c26786031b35) (w 0x26be17488950b0e 0x1c7c343832b09b5 0x368c29f876f0b32 0x6c445b81910a0e))) (q (q (w 0x281226dc4f30a8e 0x1e6a283c2e909f6 0x374073813f02f6 0x1ef446581b119de) (w 0x207c175820f1912 0x16642e088250a0e 0x1b4c3e886870c4a 0x122c1b087330992)) (q (w 0xbae4c188610906 0x146a283c0e70dad 0x21ba201c1a10806 0xbac3fb46d785d2) (w 0x1dbe5eb83608e67 0x101245bc43f0811 0x182c4ca4983965e 0x25c32188da93af)))) (q (q (q (w 0xdf4203409796a6 0x190430d88450ee6 0x27761d485e493b7 0x8da00cc3c10032) (w 0x8de17189cd161e 0x1fda171c4ad177d 0xa9a4f1c487185a 0x13245d649e781ae)) (q (w 0xd840c181dc93d3 0x1d920eec8950c86 0x1834174861b13f2 0x16140ee4765912a) (w 0x77624382e9172e 0x69c5a880311869 0x69e06b84390522 0x22063fb84871101))) (q (q (w 0x18542c28a1b0551 0x186c5ec840f16a2 0x31bc41e4585890e 0x46c05e88b707ae) (w 0x87c3e580e70822 0x18f426785b702ca 0x18f63ee87a10c36 0x46c05e89e90891)) (q (w 0x87c3e580e702ca 0x3074107483d8b6a 0x182c32281151656 0x103a4f4c55f0afe) (w 0x10e406b87490c02 0x31a419c4601890e 0x2ecc06b8b510c2a 0x25a3a4c4870872))))) (q (q (q (q (w 0x16645ea409793d2 0x10e406b89da93d3 0x30541b049db890e 0x10e40c384ef06ee) (w 0x7b21bbc4870c36 0x2f0a4f5c439030e 0xd2c2a049ed8b82 0xa920e7c5bf039e)) (q (w 0xba444a819d0c1e 0x121c4f583768697 0xa0c446831a86ef 0x161c26749eb8c52) (w 0x864241876e93e3 0x1cca3b7cb210982 0x46a399c7e70b8e 0x2fe44aa49f9818a))) (q (q (w 0x824aac0d70eca 0x260a104c20904ea 0x1d94336860d01b2 0x2bf4174861b112a) (w 0x25543cd843f02ce 0x10443d885550fae 0x1fb43b78733093a 0x294c3968dac84eb)) (q (w 0x1d960628d7c887f 0x337426e8c93087d 0x1274078816d112b 0x1dbc3d887f712ab) (w 0x9d63f787ed04ea 0x1b8210cc4c10431 0x76c64e47658eca 0x29fa4c1c65103b7)))) (q (q (q (w 0x1b1a502ca750642 0x140008d6501ca 0x60788dad140a 0xbcc33b81db12ad) (w 0x128c2798311061a 0x1cca000c0010942 0xba444540058ede 0x8dc1b041db8fae)) (q (w 0x179211bc48b0906 0x18c433c85990162 0x8de2bf8237132a 0x8605182270041) (w 0x182c3078403041d 0x8244688995159a 0xd840b587810112 0x13540b083af046e))) (q (q (w 0x1174241848b09b2 0x12742bf861b03b6 0x1792002c275000a 0x137418883af0496) (w 0x2784150840c83b7 0x97c1e242278c36 0x236c2dc83110496 0x21644f8816d044e)) (q (w 0x15fc27d85c70c9e 0x2d4c321860d185a 0x5b40ed42379116 0x18c42bf86790b32) (w 0x2b411b849d16a6 0x8de43a87f683b7 0x23421e2c49d1751 0x23dc2f244038b72)))))))) (q (q (q (q (q (q (w 0xd8420183110496 0x122c241845d0afe 0x186c0b6823703b6 0x76c22e83c50afe) (w 0x163f68275000a 0x76e4dc859b1305 0xc7a11bc5c10d0d 0x61429d427582c2)) (q (w 0x21d467d8592878b 0x164c110831a8807 0x27943c946c790ea 0x1b1e363882d0772) (w 0x1e4a201c1610805 0x584201816b0db2 0x117430d86c709be 0x1e6a201ca0b0916))) (q (q (w 0x29a43c046c782ce 0x13540b0816b075e 0x2fc43cc46d989b2 0x28c050817900ae) (w 0xebc1dc87810112 0x1824464473389be 0x174406b85990556 0x1ccc0b384d30f36)) (q (w 0xd8436c84950776 0x8ac22e84830442 0x159c1c08593044a 0x1f9c32088750cd6) (w 0x1bbc30d84030fc6 0x1e9c47a877a8777 0x1b84073877e8807 0x100e24e84030236)))) (q (q (q (w 0x22da269c17f0a75 0x2874505453b8c36 0x1b6422e87268db3 0x1f5c0028a1d0776) (w 0x28c0ab88b28777 0x87c6598087158e 0xe140f287ad0522 0x211423187730e5a)) (q (w 0x97413283b10c82 0x186c3de87c111a2 0x1fca0abc3af0496 0x55c10fc31104c2) (w 0xc3426c84dd19ba 0x55e00283bb0622 0x1dcc3d683630b45 0x1f0412e86411966))) (q (q (w 0x260c41242658f7a 0x1a1c49385670b32 0x207c41688d1108a 0x126c24b826504c2) (w 0xc441868157092a 0x5b400283bb0c36 0xbc43d641578776 0x9741da8cb3029e)) (q (w 0x99611887bd0f82 0x20b41b0823711a1 0x126c24b826504c2 0xc3426c84df092a) (w 0x120c245816d0622 0x141dd815708ba 0x1734618872c82af 0x1ef211bc311113a))))) (q (q (q (q (w 0x33746498237087e 0x5b424e80f109ba 0x55e00283bb02ae 0x1eb439681e50619) (w 0x137c6598497076a 0x8440b684c909b2 0x117423b85930712 0x190443a866b0702)) (q (w 0x236211bc7bd0c36 0x53c19483df0082 0x83c10887011b22 0x1eec3d6891d039a) (w 0x19e44ad88770b32 0x183c31886450cfa 0x324c33583030086 0x137466e845d0e52))) (q (q (w 0x24cc0b680f109b2 0x10443de82370f82 0x209211bc6ef0c36 0x1f4434284db0c4a) (w 0x117426c84950bfa 0x190443a866b0ace 0x186c056881f105a 0x5b411b8a35046e)) (q (w 0x3c444a823684cb 0x55c0b68265093a 0x1fca0abc0050776 0x2e3c18f4237800a) (w 0x1df4343817f0b32 0x137c26c83b9092a 0x92c4f485d284cb 0x1eec465826504ea)))) (q (q (q (w 0x117423b86d30c4a 0x1f0443a88550ace 0x99630d87bd0f5e 0x9d60d880dd19dd) (w 0x16642e9824b0635 0xc0e26c84950d0e 0xbae00282eb0fc5 0x117443a85670605)) (q (w 0x155c30d86410cd6 0x1450e826505d6 0x2ee442742658fae 0x1304504813f0c12) (w 0x5840b3879b01ae 0x21d42c6858b04ca 0x28740ab80050c36 0xb4c17f413f8fee))) (q (q (w 0x1e3a0abc8b512b6 0xf143c1415b82b6 0x134c3c642658c36 0x262420142d38c36) (w 0x2f418d8a0f1142 0x256c13282d30a76 0x183430786310c8a 0x136447a845d0cd6)) (q (w 0x186c20887b1046e 0x287409f849d000a 0x9960e88c4c827f 0x1b1a169c1b11b3d) (w 0x1f5c09f8a1d18f2 0x4fc51a87b0827f 0x4fe09f816d046e 0x1fb211bc61b17a1)))))) (q (q (q (q (w 0x347c666413f827e 0xc0e2cd8cf085d7 0x792194cb870e05 0x796188830d04ba) (w 0x4e06280130241 0x4fc1c2c69b0fad 0x1d945484389899a 0x1374649835911f6)) (q (w 0x12740b38a5319ba 0x1f5c24e80ec8777 0xf16033812e81db 0xeee36583bb0f4d) (w 0x3702201c05f1af9 0x2fc521443f922a 0x288c6be811b023e 0x59c6c5848b86b2))) (q (q (w 0x1e62269c7ab0983 0x1b2c26986910982 0x127424d84970c9e 0x167419f88528983) (w 0x136e34687f689a7 0x55a104c0870411 0x55e6cf88b5046a 0x8d633c82390b51)) (q (w 0x1c2438882d302ad 0x136423184dd0762 0x10640208d1082af 0xf145d2453b882e) (w 0x1e0c0c282e901ae 0x17346d7841d01ba 0x14ec2f683d70cf2 0x1fdc383872302ae)))) (q (w 0xee41d887d70d22 0x137422e84630fe6 0x1e6a076c0ed09b2 0xeec23183b10916) (w 0x3b432784d909ba 0x4fc1c480ed0982 0x76c7b1099a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,21103604058730495935831861704725364761),(1,6980034645),(2,77380587593328234008477783),(3,999905232430629017),(8,906210496653181138926179983422),(9,17593931079685),(12,5192923329041194539364670300881056),(13,1157557610485874752),(16,62871669742819887916654734),(20,66800826099900788803485832),(22,8117540287062857785477),(25,5111761501465224958596606862622853),(30,1026874047126118425),(31,12282282119),(33,4685981960860726730799),(38,126457663250575),(44,141304224555072),(49,140200014921751),(64,139103321989280),(65,819738700769837077),(70,999912927468396679),(72,67102983830884593691656326),(75,633901773933556344464890044585),(76,1148555359436914863),(77,864760401983094808),(79,7674566190327542120583),(86,16979255381),(87,69825297080375),(88,77380587593330981445533873),(89,414377896640176147),(91,572024230469156911),(93,118207836004499),(109,125905423990838),(116,141304358510704),(117,1013428675696337044),(118,5131977042959329972734516238221344),(120,69825297129531),(133,1459226209363206148),(138,9335097462319832473769),(140,100617059377284),(148,9408979007607561068697),(150,1008923427472744601),(157,563003834994483255),(159,9445872499604613038167),(162,382851052867166270),(163,3689754181594427990037),(164,127005875314838),(166,68726725247027),(167,3320765255823988736044),(173,1080943082923106385),(180,100615448477828),(183,292756517445337105),(186,62128917061649),(187,441397847418920998),(202,144128933447737351),(211,76472970819349933284720793),(214,2089311044680134223620899460161575),(221,74357830281905344559308966),(222,508942495712141344),(231,9076838540037728886919),(237,4685981960860659916841),(238,9445872508951267549377),(239,127008962543785),(240,572024229395554336),(242,1819516376227176480),(246,9445746396616225054880),(247,7121289982101303754889),(249,9408852905719624155286),(252,4706088535477877643381044008779910),(254,8560158547195238596744),(258,45944494316609227370790936),(259,4648867771589467684908),(260,8892267504412428337297),(261,1099003666021965992),(268,1148557009375428812),(271,131945757745184),(273,134152365383828),(275,5192923327529778987907505672716477),(279,631425893596726662734110490784),(282,906210496653181138927253831743),(283,77380587539282839456940180),(285,140750441750688),(288,106113677393944),(291,131957436235919),(295,15503646873),(299,761196308224704647),(301,2271852729299684337512623165022254),(306,127005875388551),(308,77380661330747888502112416),(314,5571412163400812650537),(327,16108011625),(337,12617810068),(342,16510279830),(344,824251650810200196),(345,1153061708514058335),(346,132506252222624),(347,4362412049),(353,12282282134),(357,69827377741886),(359,131956832239721),(360,9335178533710396661980),(361,38387564205356127059632169),(362,118209782366358),(363,1157564208629153856),(365,9076897086833086128283),(367,6494042136800291659911),(369,77380661420846272550281435),(373,38387490341792246518718486),(385,38387564205356124442271766),(387,68727060865116),(388,2231322579063310783879495375011844),(395,9445881516150320717996),(400,391830761445163027),(401,1139534413736255648),(403,37783101313563761207640132),(404,609121814252289887104351412260),(405,1459212464192790532),(421,77380587606841782139625641),(425,77077913330981368240717848),(426,77077581330138582339649705),(427,1085493417432424617),(428,224306412503116),(435,4612235519711716900941),(437,73753035317191154599231620),(439,8389492821),(443,633901773527669425848630911129),(447,13221855373),(450,141304224686144),(458,1148557009375445140),(460,38387453479846891496267846),(461,29319956398883712532529156),(464,140754602827983),(473,33853944789819433645621292),(481,8855450585157537947845),(484,125906699346089),(489,131956429430928),(490,70126220505419380433600567),(497,118209782366374),(504,14429905046),(505,73753035317191154599231637),(510,72544293892951421138469033),(513,15089828488003660734473),(515,990910679573102740),(517,9002984002601856114836),(519,77380587570808037050065044),(532,999917878962077846),(535,1112516666679001252),(543,15089860038491833032708),(545,10201243669),(548,139099899240596),(549,52232909922324),(550,83023128215684),(552,69827377872990),(553,999887088273989767),(555,572019281391935567),(559,139103321989289),(562,37782363340203724858834988),(563,58337386136381010359820311),(569,53331683287072),(571,139103053717710),(580,684626314707345432),(583,138553499295956),(585,463924093772226582),(595,37783101318059662709833774),(596,9408979023553701355727),(607,1108005919353659542),(613,508966138500735024),(615,1153060607593136300),(616,1044961020786016404),(617,4169432591651232735311),(619,1148550411634647206),(621,141304224686206),(630,77380144799408473029337248),(634,15436906601),(638,1008928926910283980),(639,1153061709118423223),(640,631424986976148929156377477270),(643,3579060193706555678737),(645,1112516666678870180),(646,69826370846779),(649,9408979022453518598337),(651,1062977070777794724),(654,391843406298685460),(658,391848905400328212),(665,5071206587893929989214439466221718),(671,495452590638030889),(674,572019281996062790),(698,68726255427661),(699,9076694401208206639236),(701,4058752127206894788649),(706,633901773564562913996251504788),(707,1153060609002799277),(715,77078319244940828349309135),(726,38085258954455229361668140),(752,9445818463007429484711),(763,1035927981732978822),(768,77380587593328783764603033),(777,77380144799410672119685280),(797,42540427911504256962039218507670192297),(798,348491518001453015310716002595282971525207),(799,1148557006153785492),(805,74357940935341591244529842),(808,486445391383175204),(812,4685909895568966672416),(815,140204713058519),(822,1153060608667254972),(824,9408879927867479834831),(826,1148557006153785497),(835,140754603065566),(836,118211795779737),(852,213856219611140),(853,53332018872340),(854,216055242866692),(855,218254266122244),(856,633899657538392572443447673000),(857,213858904293420),(858,222652312633348),(859,1085491219885859022),(860,224851335888900),(861,117108324352147),(862,1148557006153785504),(864,132506252427473),(865,1144040764491153513),(866,3318029),(867,10201341985),(868,9003096605238333579460),(869,1157494381789184064),(870,4058752127208035393543),(871,3252503),(872,77380144848956864553672879),(874,3350807),(875,1153060609002578089),(878,16577429652),(879,3252517),(880,436871705521192977),(881,3350821),(882,15503646889),(884,17531416839961858464342022),(885,572010484829167648),(886,9335137996365948010660),(887,131956697530473),(888,216057927548972),(889,16107503721),(890,217707194990636),(891,572019281996046430),(892,222105241501740),(893,224854020571180),(894,69823350923296),(898,213861052039244),(899,216060075294796),(901,3187007),(903,9003096605238333579428),(905,3350847),(906,140754468348077),(908,35738087776288),(909,3252549),(910,3318085),(912,1040433780786299047),(914,3252551),(918,222657145061452),(919,218259904036963),(920,217709342736460),(922,571992889958408224),(923,46734747738132),(924,20605326119331164377508251374140653612),(926,391835709717291015),(927,3318097),(928,1148541612991152281),(929,9076838516396282732694),(930,34156250045217882449068076),(931,1040432131183337622),(932,76472970819349934694015129),(933,74357498236005668105797767),(934,117110270664837),(935,999917329071923353),(936,563009334029361220),(937,125906363555973),(938,1139534415213011077),(940,15301681193),(941,1004420926618452022),(942,33853944789819434383802372),(944,9003038026553112035465),(947,8560329705973257527462),(948,1148550411231920273),(950,77380144857964065217847501),(951,1153061709319905493),(952,1157564208629399648),(954,633901773527669425848832401556),(955,140204578439316),(956,134151425654931),(962,1153038065792090128),(968,8892375605650314944687),(970,756688305986535445),(980,463901001410486280),(988,126459139391593),(1038,127008694263961),(1040,468430989786751023),(1048,999912927468372113),(1049,1013423726350483601),(1050,563009333223923780),(1051,16980279383),(1052,3837386676579804168214),(1053,572024230469492798),(1054,348491518001453015310236189038201998417945),(1055,125905423990931),(1056,572017629976780822),(1057,423386197419933718),(1059,50583374045204),(1060,9408839395470833500310),(1061,140202162692249),(1062,8523849820),(1063,10268893316),(1064,572019280922157135),(1065,495453140528439366),(1067,990910679573217433),(1069,192970331111500),(1070,309515236103133249538357248004),(1071,33853944789827131569438764),(1072,140204712886465),(1073,140204712976609),(1074,119307280056404),(1075,119307280056406),(1076,140200014921878),(1077,1108009217821393049),(1078,572017632124526614),(1079,1153054008711545001),(1080,869279400746729614),(1081,53332018757652),(1083,572024229194113079),(1084,9408979022453115945148),(1085,9335083949870810767524),(1086,76472860084831300718166161),(1087,138000991568022),(1088,1139543211977121918),(1089,106115355779241),(1090,77380661434362020106969276),(1091,4169428057811008667684),(1092,10268876884),(1093,9445872508951536042172),(1094,9408979023553701093565),(1095,134154714316947),(1096,139103523266728),(1097,1139548159779504321),(1099,140750441808025),(1100,120960709206169),(1101,65287897906426778783719557),(1103,3209981184398831304711),(1105,571992890495336480),(1106,100617059377302),(1107,9297843613625530097688),(1108,1013428677844189334),(1109,69825498669118),(1110,1139534415481462938),(1111,8560329707623531487365),(1112,77380587521269540660576461),(1114,572019281996005438),(1116,1035951070872674400),(1117,968374537145335958),(1118,100615582834820),(1119,8389607521),(1120,571992890495352870),(1121,62126769307665),(1122,201766424133708),(1123,33854018585810625662386222),(1124,9445881522749001547998),(1126,98530332310453589293457414),(1127,623995533130310267332200071364),(1128,16980091054),(1129,70126220505415531538866201),(1130,116562259910788),(1131,4612194984565888819236),(1133,1031444175731146949),(1134,31435797989182994966487072),(1135,75868987556423631027691686),(1136,69827377856604),(1137,633898146676441616215547707565),(1138,9445818464106941382829),(1139,140204578291884),(1140,4685909891719534927897),(1141,68727664943149),(1142,11878801440),(1143,77380144857964063807250464),(1144,4686036011753440526385),(1145,56631627014151),(1148,131956697178221),(1150,68916446482411162749247630),(1151,563017029335531597),(1152,134153036554404),(1153,1040433780048076967),(1154,69825095983126),(1155,4058752127206357917734),(1156,563009333223923732),(1157,1035953268822188056),(1158,12953559214),(1159,8389361747),(1160,68725651447876),(1161,79172421296209),(1163,62128917061673),(1164,53332622876704),(1165,68725987065881),(1167,1148555360443678939),(1168,122602056810528),(1169,247720521641435143),(1170,81915763957782),(1172,69827176046639),(1173,9003002018100078477460),(1174,391851654179504150),(1175,8560320698775009263749),(1176,563017031214735452),(1178,75566940623001156706558099),(1179,53332153114644),(1180,9335137992516583030937),(1181,1139543211977121945),(1182,4649007398023202455628),(1183,1148553160883421371),(1184,6715263423303387627569),(1185,67103426606785558450725006),(1186,9002984003701568995476),(1187,4362469401),(1188,10805059646),(1189,8389607509),(1190,33854018585804027250196524),(1191,9445818464106941358256),(1192,4058752127208035762198),(1193,140750441676945),(1194,572010484829003817),(1196,636364051456599911014700556424),(1197,572024230469492830),(1198,9482639883110618153102),(1199,77380107968958072855199888),(1200,74357239914028594649227462),(1201,9408965501208202059959),(1202,79167588868105),(1203,5903647235700347797513),(1204,495453140528439334),(1205,2761029),(1206,8523849813),(1207,1107994922022486151),(1208,38387490413869084560539692),(1209,9335137998565105508516),(1210,9002983983357046759557),(1211,4685981958661636407358),(1212,77380144799411771631329440),(1213,9445746394417134698656),(1214,1139534415213011140),(1215,4612194982366663966756),(1216,972865490711134341),(1218,138005085388948),(1219,436896996301938708),(1220,127005875388591),(1221,14832099453),(1222,140200014921894),(1223,9076811516241478590614),(1224,12617588869),(1225,15435898921),(1226,9445872513900143747260),(1227,9076843046387410083975),(1228,972894631594852505),(1229,572025879736934494),(1230,15235252388),(1231,15235055764),(1232,12282306695),(1233,130303671771268),(1234,140753663172768),(1235,131956697014313),(1236,9076838516396282527879),(1237,125906027970693),(1238,1108016912255041711),(1239,633901773564576422045146423462),(1240,16845824150),(1241,15503646870),(1242,9408852906269715611798),(1243,55313890842610679671480414),(1244,572019282331623472),(1245,999899734335553686),(1246,468412297619251205),(1247,56631627399206),(1248,9335151509363249086587),(1249,17114259606),(1250,9408947495607329104049),(1251,131951059410985),(1252,1139534415213011092),(1253,140202833797313),(1254,139101174472878),(1255,9076870068535266418886),(1256,73752444949314401467441285),(1257,9445881518900375175340),(1258,3689754181594427990020),(1259,9445872508951536099516),(1260,16106987561),(1261,633902378470248623925267964057),(1262,77380144848951916751347888),(1263,9261364533069014925476),(1265,9335137994716412027006),(1267,1098995419684683929),(1269,77380661434357068881911977),(1270,1153061707440578735),(1271,16107995241),(1272,1153060609002799278),(1273,824251651749724292),(1274,77380144799411771899838671),(1275,4169432557562009690129),(1276,17593863946245),(1277,134153036513413),(1278,1747442840008957956),(1279,4612172464368527310884),(1280,3136320334185749331972),(1281,508960089911697440),(1283,117107988676740),(1284,1153061709319946462),(1285,9445872501804106219688),(1287,106115355779217),(1288,1787959290313760772),(1289,1148550411634647238),(1291,8389361755),(1292,1837530776884428881),(1294,16980090944),(1295,563012082607079492),(1296,69827377897573),(1297,22542136057861),(1298,68727060865121),(1299,125358822826131),(1300,3173083187703512612868),(1301,1819489987478298665),(1302,1153061708514517214),(1304,999917878962077719),(1306,62126769381408),(1307,968371786755506323),(1310,53332018855953),(1311,37480722248671019093557292),(1314,3837386691973973729321),(1315,1761463),(1316,633902377325937933076073472041),(1317,3837386693623241170985),(1320,1783487578738401321),(1321,69825498669088),(1322,572010485097603104),(1324,972894630118162585),(1325,9445701345220748083264),(1326,1148550411030372535),(1328,391851654649405465),(1329,468396903785209861),(1333,140204712845505),(1334,1026918033095172228),(1335,1148553160883462366),(1337,9003002018649834406021),(1338,222652782518278),(1339,9445872497404247572628),(1340,9408979022453853921468),(1345,106115489857585),(1347,972895730905170070),(1348,8389361723),(1349,1148555359906676951),(1350,68725651152941),(1353,77078319285472674971369664),(1354,1148557009375445175),(1355,9408947495606255362224),(1356,38387232159441056772317225),(1357,1837538475210555468),(1358,1148550409084174481),(1359,9076798001594171441302),(1361,167679415926828),(1363,14967038078),(1364,9335151509363249086651),(1366,972895727079120967),(1367,9408947495606255362220),(1369,3099395315889445421062),(1370,134153036554388),(1371,9408979023553701462238),(1374,463926292258414633),(1375,73752887684684622807072900),(1377,1148557009375445207),(1378,31434395847454167855718408),(1380,1153061709118423255),(1381,118209782145156),(1382,9445872508951535780027),(1384,247725470584791078),(1386,38388006931716396070641746),(1387,563007134804615245),(1388,1004420927289540672),(1390,53332488609824),(1391,468430992672219143),(1393,9445872513900143394990),(1394,9408974517205159870566),(1396,382828510462550021),(1398,30528771529027799841030148),(1399,68725987065921),(1401,3837386691975785865248),(1402,1783495277937418316),(1403,139101174423700),(1404,14967038156),(1405,17114521783),(1407,17181450385),(1409,77380661380308928101482672),(1410,139101174423716),(1411,563003284902903825),(1413,468429892825489444),(1414,27203708975691972105781252),(1415,132504104681649),(1416,138005085192340),(1417,9076798001593969074199),(1418,9297978721614351212598),(1419,4501446951832817950743),(1420,17181450256),(1421,609136625549358428175966994566),(1422,67103352950434537419497510),(1423,8523395679932774531204),(1424,9445881522748665798861),(1426,68725181661209),(1427,2398355982998862823446),(1428,31435871794158843363450912),(1432,1468220762757849127),(1433,463906499438460975),(1434,463901001544548359),(1435,468430992672694351),(1436,35737148006417),(1437,1107986125593895081),(1439,454914145603756037),(1440,631423777164367615754777624614),(1441,131407076188294),(1442,1013431426489106636),(1443,123709890928846),(1444,53332622876737),(1445,69823350890528),(1446,12282282007),(1447,76473782561672966145056988),(1448,9335065929974743072916),(1449,9445872513900143747292),(1450,1153054008711528608),(1451,139104395731104),(1452,1040432131183132807),(1453,1148550411634352305),(1454,8892375604549394137252),(1455,74357129233564152391721113),(1457,1148557009711120577),(1458,972865490711093381),(1459,118757524643975),(1460,8855513613009849483408),(1461,122606351818844),(1462,972865490711117959),(1464,3689691126247949647876),(1470,117110606282900),(1471,9003096603039176081581),(1473,8523849825),(1475,12282159236),(1476,9076770979996407218326),(1477,14295408774),(1481,869298094659076241),(1482,106115490070673),(1483,9445872506202488479932),(1484,563003285842878496),(1485,563000535318634528),(1486,69827377872958),(1487,391858252256043033),(1488,68725181661252),(1489,75566940623003906559590578),(1490,8117526774614171222150),(1491,53332018757657),(1494,1153061708514443439),(1495,118761551372435),(1497,1013430876733325465),(1503,9445881521099398504670),(1504,6510092350),(1505,1153061708313141455),(1506,1153061708514468047),(1507,8523368657784919343254),(1509,1148550409084018841),(1510,972883632652992660),(1511,999917878961823879),(1513,140754603065569),(1515,140754603090127),(1516,9335065929974743187604),(1518,9076770979996205965462),(1519,761192459732680849),(1520,4686035998007800373303),(1521,8302007727800557535380),(1522,9076798002144061571207),(1523,1080994217999245484),(1524,8191327264457945718919),(1525,999917878962151559),(1526,9076838537839242788999),(1528,391843406298685448),(1529,999917878961578119),(1531,74357129229057803783684231),(1533,35738289045521),(1534,1130525566757953671),(1535,7583834129),(1536,4362584089),(1537,69823350890521),(1538,572025879736934462),(1539,9445881507354093682848),(1540,184665178586120209),(1545,69823350890544),(1547,1135039063399170237),(1548,9076798003793396162695),(1549,4169459613797343305769),(1551,6510092336),(1552,128108541542441),(1553,609136020754362200886062203014),(1554,563003285440184388),(1555,83016819294246),(1556,9076798003793396162710),(1557,9335137994716412084412),(1559,1148555359906676919),(1560,69826371084375),(1562,117109935079577),(1563,972885831676248197),(1565,125906363646100),(1569,125906363687060),(1570,10268876934),(1571,134153036587172),(1576,9408911461862038323398),(1577,9408924972660920205478),(1578,38386715538020300621275180),(1579,68725986992196),(1582,67707742059733873673289876),(1583,73752924623204367514050724),(1586,689133216091668501),(1589,35735805804564),(1592,77078245480485820719317014),(1593,1139534415213011097),(1594,134154579902612),(1597,140204713058535),(1598,140754602025055),(1600,77078097870495646521802902),(1601,572025879535558743),(1602,68725986951200),(1603,106115489988761),(1604,125907034923177),(1605,6235720156976914792583),(1610,53330676416537),(1611,7969754636150751002757),(1612,121510263562405),(1613,1153061708849987707),(1614,60480052568102),(1615,990910679573217413),(1616,140203907358880),(1618,15436415081),(1619,968379483134885942),(1620,9408979023553500029150),(1621,75566940623003356736667826),(1622,1153060606586691772),(1623,47833453633555),(1624,633893310382813301946463813784),(1625,1153061709319749815),(1627,761192459464155268),(1628,468400752277233669),(1629,391843405828882440),(1630,139103322218702),(1635,47832447107091),(1637,972895727750684819),(1638,423386197419933721),(1639,8301994206003069091976),(1641,16912474209),(1642,53332488618001),(1643,84122774061188),(1644,8818336396986193051784),(1645,38386900045993434027507756),(1646,53332622811168),(1647,30829305680793252013326340),(1650,885524789128048197636),(1651,1475820599486753849348),(1653,1819489987276906528),(1655,4058752127205888016406),(1656,4058752127205888040982),(1657,1044931881915957381),(1659,67103352950413652806238343),(1660,67103352950438941372235908),(1662,8560329705974398263431),(1663,1783478785128718412),(1666,990909030104334469),(1667,563003285440184340),(1668,572025878663061566),(1671,81922005573714),(1674,9076766458802244731033),(1678,3837138962656239230993),(1680,1153061709118554343),(1682,13745371881480),(1683,3210048751038498021398),(1684,391851654179504153),(1688,28715308994614063085436932),(1689,508966138500735047),(1690,53330676531248),(1691,572008833883758630),(1694,16510279846),(1695,38387232159450402621153321),(1697,968361891083747464),(1700,68726725238869),(1701,999917878962077849),(1702,35738289045529),(1703,16577429668),(1704,1004372540053184550),(1705,126457663250599),(1707,8523849836),(1708,34156176249234388490338350),(1710,68725986951193),(1711,88255422209552704338198532),(1713,3837377684775725506565),(1715,4095641094161963606038),(1716,69826370871355),(1720,143617668984422448746939432964),(1722,423386199433338905),(1725,15053106176229332729888),(1727,13429788191944442781740),(1728,508967238012370989),(1730,53330676531225),(1732,391843405828792327),(1733,62128917159968),(1735,1013431976379195575),(1736,1819524072808636460),(1738,563017029469773901),(1742,554003234286264358),(1743,4685981958661636603942),(1745,468430991934283783),(1746,468430992672546863),(1747,9335115478367811158180),(1761,1148557009711014110),(1766,572025878461669447),(1767,572025877991931983),(1771,8389353557),(1772,68727664844845),(1775,67707742059752015615148180),(1779,9335079445721897246888),(1783,184661330094096391),(1787,7084297404314439647286),(1788,8389492795),(1796,88255422205017766615908356),(1798,76473561133181838197891236),(1803,7305658333200229924999),(1809,139103321440310),(1814,84122639843460),(1815,35737148137504),(1816,77380661434362020241481917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x337424e8d8b0d95 0x133409f864f01da 0x3b41c286f281db 0x2e52076c4cd027e) (w 0x186c17489e70526 0x1f5c076816b0f06 0x55c36380ec82af 0x125c23184d881db)) (q (w 0x1fcc4aa84da82af 0x133409f87b1146a 0x3b6076816d01da 0x137426c84631431) (w 0xe262cd8c30870b 0xeee07684cd0259 0x11743fb8b210431 0x1f5a10cc4db09b2))) (q (q (w 0x122e1dd83c582da 0x8c412d42198432 0x3c45298311061a 0x137432c85c70fae) (w 0xf1410c83bb19ba 0xeec3eb42198776 0xeee39681e484b7 0x13740ab87f30762)) (q (w 0x55e10c825b19ba 0x1f143c180fb17bd 0x1fcc1dc888904b7 0x3b405684dd02ae) (w 0xac20abc48b0432 0x1f5a10cc0d5019e 0xf1607682b18cea 0xe5605688890729)))) (q (q (q (w 0xe543f98d8b0775 0x55c24b849b092a 0x1fdc1e2816d078a 0x96a1cac157093a) (w 0x1a343f9821902ea 0xe5415887c51966 0x1fdc0768157092a 0x2c320abc157093a)) (q (w 0x337420e838b08c6 0x11ca10cc4dd09b2 0x19410c8cff076e 0x2fc35786ad0d7e) (w 0x46c08f8d89002a 0x1e6c0b380e703b2 0x1b5a00ac15701da 0x2cec46840658d36))) (q (q (w 0x11220abc6290522 0xb0c45281c5140e 0x26840b442198e9a 0x281a0b4c74d0432) (w 0x543e242199342 0x96e19e852e802b 0x5600a816901d9 0x1072076c68d0edd)) (q (w 0x185a158c8430a42 0xd54172829307fa 0x1f5a1aac6410c4a 0x5416b800503ba) (w 0xe5600a87ec800b 0xf042dc816111dd 0xede34c86011272 0x1f3c0b280010f99))))) (q (q (q (q (w 0x1e6c44087b11806 0x8b43dc8395076e 0xe54243869913e2 0x34fc3b843b7800a) (w 0xede2b083b6878b 0x22e43e583c505ad 0x5440a813f0f6e 0x1a6450e8b96827f)) (q (w 0xb5e09f83b70afe 0x125400c86b709d5 0x58460988770496 0x18c434c82f7061a) (w 0x186c2bf8b4f0c86 0xedc4f187c5090e 0x1ad200cc2d7027e 0xbcc5158a750642))) (q (q (w 0x4fe0b2830d0622 0x2d442c28511081d 0x121c06b8439186a 0x643cd82910d32) (w 0x8b400042d7872a 0x1fc43f789f102ca 0x121c3d882d71102 0x32941ca8699000a)) (q (w 0x16e411e85e48003 0xf045c389f110fe 0x190c113833511b6 0x15fc61582d10c1a) (w 0x1a6424380190002 0x62443e4001872a 0x1ec43fb89b9138e 0x2e5c2b388610fe6)))) (q (q (q (w 0x41ca848705d2 0x60427540058fe2 0x16400287d68033 0x10e43ba4005872a) (w 0x9844a3405981ae 0x1e6c16bc7f3044f 0xe5400087b100b2 0x5f40f64321800a)) (q (w 0x2ecc5a883e711b6 0x7b624380d70872 0x7b41dbc9470f35 0xc843d887f304c2) (w 0x7b600283950002 0x14ac6188d690359 0x76c2b6856b0a8a 0x1fbc3fb84f30b36))) (q (q (w 0x437987b10fe6 0xe540f6868f000a 0xc4404a81e8835b 0x28fc39d8217077a) (w 0x306c1b488510e0e 0x166c1308c311372 0x13ec3d887f30fee 0x193c0f6868f035a)) (q (w 0xe5400086f3002a 0x276a000c7f1000a 0x1a741bb40058d1e 0xe5449d879a812b) (w 0x6b404a87d6835b 0xe5204ac79b072a 0x6b63eb800108be 0x1fda0edc4151081)))))) (q (q (q (q (q (w 0x76c45a41ed85ee 0x1fdc3f9859b0a8a 0x6b449d800503da 0x105429441db872a) (w 0x210433d867f0bd6 0x207c411859b05ee 0xe540ed893b000a 0x32da002c79b035a)) (q (w 0x3ac4c08137019e 0x10e43e2817d01f6 0x356412e89b8819f 0x25a461883410dd2) (w 0xbcc2cd854509a6 0x33c3cd41db85f2 0x161ca8001000a 0x14167893b1215))) (q (q (w 0x20f423b4005872a 0xc143b8881b0c7a 0x2102067c0150226 0x39c17b8a611ace) (w 0x7b40b487ca83db 0x2204067c0cf002a 0xc860d680050002 0x1f143a68119099d)) (q (w 0x7b424386990b0e 0x140d680cf0642 0x29d40f240cf8002 0x368c08cc16518d6) (w 0x27cc162432181ce 0x18a4148874d126a 0x190430d83210f96 0x5440b80151036)))) (q (q (q (w 0xc8619087f286ef 0x33c16781ad000a 0xff60ab87d0878b 0x8bc18881811281) (w 0x21e41fe815702ca 0x1f520abc4870c36 0xddc1e2815702d2 0x33c167800109f2)) (q (w 0x1fca0abc1ad000a 0x30040f681d903b6 0x76c0b487cc83b7 0x33c167815703da) (w 0x1600081ad000a 0x1a64243809705a1 0x1c1c2b989b8812f 0x6e437486e704ba))) (q (q (w 0x67463a8bb2819f 0x121c30d80ad1112 0x55e0008005072a 0x1e6a0b4c69d0695) (w 0x19dc20e415782ae 0x6e60738a6112a2 0x80412987390085 0x76e17c80ce8087)) (q (w 0x388c1ca80970641 0x864621422f872a 0x31aa10cc7d10e9a 0x3c40674321817a) (w 0xcfc20a80431b3e 0x76a021c59b1862 0x1bdc41d84a305e6 0x10c29785290bd6))))) (q (q (q (q (w 0x1b3461880db0642 0x8bc0f682190b36 0x25c27d81d90c9e 0x6b40008005072a) (w 0xe5404b828f02ae 0x63f88001000a 0x29d2002c89f0231 0x5946358ceb1246)) (q (w 0xbdc469404381ce 0x183444987d6819f 0x3c61ca84871766 0x1fda08cc93b0729) (w 0xe5408c80590d1e 0xe8c4a484e680b3 0xcc458d83610786 0x184430384390012))) (q (q (w 0xbdc2b28bb307ce 0x12541ea841682af 0xbdc186816109ce 0x1640ab833906e6) (w 0x35c5a881a70002 0x121c5d983d70872 0x4642b280f1072a 0x1661ca81a70f8a)) (q (w 0x1e6a078c8810729 0xbdc186811982ca 0x1e6a078c05901e2 0x1a640ee405980b2) (w 0x3c607887d7072a 0x1f144f882911311 0x121c000869901e2 0x32b420640f1872a)))) (q (q (q (w 0x19b4112860d0b26 0x1a741748a771126 0x1f5a0abc4870c36 0x69e1ca84871bce) (w 0x3c402c82d70f61 0x5f45b64059834e 0x289c5a88331001e 0x3c621c80d70e92)) (q (w 0x1d20d3c20d13e1 0x26bc0c48cf30092 0x1f5c191828303fa 0x1a642c381a71206) (w 0xe5424380010aba 0x69e04a811300b2 0x55c0b084671249 0x543eb86e50646))) (q (q (w 0x25402c83950002 0x157431d4015834e 0x104434c84870b0e 0x25602c83950002) (w 0x1641ca80f10f35 0x25604a87f281e3 0x1607381650009 0x2560788015012a)) (q (w 0x1f140abc62d1a79 0x69e17682e51206 0x2540d38ab50f89 0x25602c80010c36) (w 0x31ac06e81490f89 0x3c404a80bd0a4a 0x5600a80590002 0x16633785110555))))))) (q (q (q (q (q (q (w 0x146a04ac61b06a9 0x73c26740f1866a 0x162c2c6800f06c2 0x180c32180d101b2) (w 0xba444982370cda 0x5427b87d70d3a 0x5261ca84870002 0x16400781cf11a1)) (q (w 0xfa41f3833511b6 0x2d44303860d0c2a 0x186c21c80d71766 0x237a02cc48709ee) (w 0xb442ac857f0bc2 0x3c20d3c69909ee 0x69c16b40f1834a 0x228a0d3c7b111a2))) (q (q (w 0x21e43f987f704c2 0x186c0b281a71856 0x1643cd87b1090e 0x6340d28328835b) (w 0x3744d441cf8522 0x34406c8c6b001e 0x9840e782a3017a 0x69c61586f30fe6)) (q (w 0x6b43e2862d0522 0x52402c87b10f36 0xe5424380150002 0x236c0e4874a80b3) (w 0x181c1f483e7001e 0x22bc27b8bd916a2 0x52621c80d70ab6 0x5243cd80cf01b5)))) (q (q (q (w 0x1fdc24381690fae 0x186c0ce8515012a 0x156c08a8395012e 0x5427b805903be) (w 0x23b40fb40958002 0x34400781c902ca 0x5243cd87d7012a 0x156c457819d02d2)) (q (w 0x186c1ca848700b2 0x99a000c001002a 0xe942e140159546 0x21fc21882450a6a) (w 0x18a434286870c1a 0x14dc471820e80b3 0x182c32386490f22 0x1a542d78b5b1a42))) (q (q (w 0x25e06c89aa812b 0x109a06dc46d0cad 0x273a08ac3e50866 0xd4421841498b62) (w 0x69e0d58d7082d3 0x105a0d6c36d0af1 0x73e59b838d0be2 0x76e2b485530ba5)) (q (w 0x14e429b805303a5 0x77600087e883a7 0x230c40641ed815a 0x354c124820e83fb) (w 0xd7c61484290c56 0xf442ee85d90fd6 0xd7c0a0815302aa 0x13a40c081ed06ba))))) (q (q (q (q (w 0x199c335822909ca 0x1faa0a0c6430902 0x5060f68141115a 0x116c0a9842b0fd5) (w 0x7b40a085f90bfe 0x50624084e90c86 0x32c20a9c0370241 0x12b427f41ed8302)) (q (w 0x8961d285e48433 0x8be27b87210a81 0x50211bc39d06c1 0xd1c62841418956) (w 0xd0469442d18b76 0x12cc6e141b7836e 0xdc57642d78c4e 0xc8659f811b0242))) (q (q (w 0x19b433786410d49 0xca60c480a48647 0xce6509805309ad 0xd8446d84850809) (w 0x267c49743418c3e 0x159c32d434b834a 0x1cbc58b841886ab 0x8e425386f5088e)) (q (w 0xb2c4ad80af0b42 0xd762b8863308a2 0xa2c09d84130575 0x2dc602872f0df2) (w 0x111462a87310e5a 0xdc4319835d0946 0x5c50040b78ae2 0x4841fd83f7006e)))) (q (q (q (w 0xec296413b8236 0xaee479811f0072 0xd763e480ad0f8d 0xdce37d875f0af9) (w 0x129a1bbc297161d 0x11d454486570c6a 0x2b400087fa872b 0x1c8c0bb86f08747)) (q (w 0x78a0bbc3431402 0x63e0c78651042a 0x1d8c15e828b0de1 0xc0bb85ab15be) (w 0xf0e2bf897282ef 0x21021e2c85b0949 0x117432d43d185ee 0xf561928505080e))) (q (q (w 0x146a1fec16d1695 0x1a344ca44078b16 0x16941e2440d8c82 0x104e1c8814e881f) (w 0x189c1d383ab1901 0xf741fb43ab82ba 0x105e1ce8350882b 0x1432223c90f07ed)) (q (w 0xe3409d444985f6 0x14a222fc91909be 0x2422233c52b1662 0x12cc4c7447388da) (w 0x122e1ba84e88903 0x129623d80c7088d 0x111a260c47f09d1 0x23c460944cf88f6)))))) (q (q (q (q (q (w 0x301a269c63305ee 0x22a226dc6970306 0x1ad227fc43701fa 0x24c2290c0c10192) (w 0xb4a292c46d0c66 0x12ac5f242d38a9a 0x1aec1f482da8a6b 0x270c027898c8a77)) (q (w 0x35c5be45418522 0x13cc6d28b288aa7 0x159623884de8ac3 0xb20a4c3470291) (w 0x984443402d8062 0x41c086800e8063 0xe941d484288ad7 0x18ac1a389608753))) (q (q (w 0x121624286128adb 0x196a2b9c0bf1565 0xe341df45798ae2 0x1a821dfc4df09b2) (w 0x12ac614457d961e 0xfa406884088b0b 0xba460b45878c46 0x163625a8cf88b17)) (q (w 0x10b22c9c6931605 0xcbc5f1442d81ee 0x168e4af86828b3b 0x1c1c57a863912b5) (w 0x3a2d4c7230e4a 0x15ac58f45b1820e 0x13bc25586c08ad7 0xe9c02644e989d2)))) (q (q (q (w 0x13b42428b44809b 0x60c1d3c43309d2 0xddc18d44e98d3e 0x13b61318d1c86ef) (w 0xb6c30b84590c99 0x9cc4e680b089df 0x52631581488163 0x9ce46d85810d91)) (q (w 0x16e6087862f0861 0xd3a2e6c62f16bd 0x2efa19cca130672 0xbdc33d434f8d2a) (w 0x17762798a1e8bb3 0x2c22f0cadf1669 0x21c01040b18d36 0x2b22010c27102fe))) (q (q (w 0x51c1fb45e58d22 0xb04218414787ea 0x29d437c42c18c2a 0x130c3138ab68bfb) (w 0x15640a445b58b6a 0x8d611a867c8293 0x18060648a0107e9 0x178c2f486950b89)) (q (w 0x184e3138aae8b8b 0x2d2a31cc34d178d 0x424164463b82e6 0x274214cc62f0532) (w 0xcbc57c40d581aa 0x4f609e8a368c7b 0x28b2326c6470d09 0x4345fb46518d2a))))) (q (q (q (q (w 0x166c6ce867a8cb3 0x3a336c2f70ccf 0x8e05a8023008a 0xdaa0e7c38b039d) (w 0xdae31084f70342 0x26ca05cc0b91365 0x185c16c8ab5016a 0xa4427b862d0172)) (q (w 0x3441b540b98c42 0x68428a82290556 0xa4427b81cd041e 0x2e05c800b0c42) (w 0x2c14880b50591 0x8a4155400b8c5a 0x73631081a10a2a 0x73410781050e8d))) (q (q (w 0xa4427b80b90016 0x6941f989aa8017 0x74400740b98c42 0x18b405c85770a7a) (w 0x2e6005829109ee 0x73622e849503d9 0xb320f6c62116fd 0x24bc007405180a2)) (q (w 0x1d9a114c00f034a 0x13dc11481d100a2 0x18b405c800b0522 0x2c2ac87f28017) (w 0xd84199840680a3 0x55a05cc621034a 0x1faa0abc00b0a62 0xbb415541d18006)))) (q (q (q (w 0x83a114c6210342 0x88c148862d0e86 0x188406882910a76 0x8ba164c4f70c5a) (w 0xb84486822f935a 0xa443168ab50446 0xb22166c1570c42 0x68462f42c9820a)) (q (w 0xa44132436b8c42 0x9944d5800e84cb 0x3a1c5c2c90522 0xb241c580d904ca) (w 0xe2e00087ea8593 0x8ba203c0ff16b1 0x27ec170890d05ce 0x9944d980b5001e))) (q (q (w 0x1884148862d059a 0x101c00740b582ae 0xedc0abc2910ea6 0x424156422f84c2) (w 0x18b43f5822f04cb 0x2c2a1800300a2 0x9963168264845f 0x2c2ad8795099d)) (q (w 0x1ed413281570f7e 0x2c2a180030ab6 0x251c3ce422f845e 0xb243d9826102ae) (w 0xab4082800b0ab6 0x2e028862d045e 0x1f5a028c10f0fd5 0x142005c00b016a)))))))) (q (q (q (q (q (q (q (w 0x2b43cf4051906e 0xb2402840b58f3a 0x7443f4400b8016 0x2e00589b280a3) (w 0x41631081a11c19 0x172c1cb8445118d 0xc2c33e867b0466 0x2134319865506e2)) (q (w 0x8c41b4814e82af 0x2a24188830d0cb6 0xe4496422f9736 0x60c04040398076) (w 0x288c39e86ae8077 0x1b2464c83c28463 0x17bc46042338afe 0x441b888c484cb))) (q (q (w 0x1114319884d0caa 0xb2c1cb86330cae 0x187c5d14011973a 0xb3631384808593) (w 0x19521cbc60107f5 0x11421dbc30b042a 0x2f5a203c2cb0472 0x1a5c4f644818d2a)) (q (w 0x14ee311888e8a63 0x4f229ec4b51b1d 0x604419413d8536 0x95e0bd82568537) (w 0xd2a078c62101e1 0x191c10c434b81b2 0xb5608782d48433 0x10b21f5c3eb0a69)))) (q (q (q (w 0x1a444f5442d87da 0x25631480948a6b 0x15ea1d5c4c90755 0x15240c744c98a9e) (w 0x152617a8b26831f 0xaea181c54d0605 0xf645d042bb8a8e 0x172e12f8bfa8aef)) (q (w 0x178c29c823d03a5 0x1a4c32382e283a7 0x18066ca814685c7 0x14e20a3cad5028d) (w 0x189430588e7047a 0xb8c36088e48ceb 0x19f634985430b5e 0xf1c19b802703fd))) (q (q (w 0x160c1ab81990bd2 0x19f465284f504f6 0xc5a0ccc6930a86 0xc0cc86930976) (w 0x1a4c516435787de 0x12ec34986868b07 0x13d40ce8ca48bd3 0x19f600184bb0b06)) (q (w 0x9c2ed800903f1 0x19f42858515066e 0x150c4e985f90c0a 0x13d465283570d26) (w 0xfbc0cc84bb0b06 0x6662f485b70006 0x13ac272817d0879 0x66434983c70822))))) (q (q (q (q (w 0x145a0fcc3ef0976 0x16040fc837b033a 0x160c65284f50332 0x66600185430976) (w 0x1bcc4f781df051d 0x1fd20ccc0030332 0x66419280ad0aee 0x77e05687f48333)) (q (w 0xd620fcc00b0f89 0x8d63b582350942 0x36546eb847b028d 0x6643fb8dcf0c66) (w 0xf6405680030fea 0x66654d8234828f 0x8d631a84450cad 0x5a2109c2130a11))) (q (q (w 0x36317800d0212 0x5a63ec81470fb5 0x1e0a1abcad103c5 0x404007443d82d6) (w 0x139606982a28943 0x13ae31384b317c9 0x6940ce88d503a5 0x1b2438784f70c56)) (q (w 0x4720e9c6210ab2 0x25ea064c05f0192 0x163208ec4b50916 0x5f44c081370092) (w 0x122e07e84ff086e 0x142605680010ffd 0x202a285c44b0789 0xe446e645098a12)))) (q (q (q (w 0x52e0a5884c8aef 0xe3e1c7838d08a1 0x239a260c4af0981 0x6c433645838b7a) (w 0x6c441c454d8a9a 0x21b22edc54f0b1b 0x39c0dc849d0a4e 0x28e1c180a28373)) (q (w 0xe0e06a861512e9 0xe1201bc0370071 0xe635786b919fe 0xe161f3847f1765) (w 0x11fe54c833d1639 0x35c06a802518e9 0x17ec58840d58c46 0x19b62ff8c748bd3))) (q (q (w 0x10dc09b84b517e5 0x1a3e23788028cfb 0x10dc07b83ed1369 0x46c20181208d3b) (w 0xd6450c85648807 0x125e6bd849b092e 0x27f2203c49d080d 0x52c08f45658e0a)) (q (w 0x1a96238872c8297 0x16210cc6970431 0x19043534059821e 0x1aee24e8aee8d73) (w 0x11d4117c22f09bd 0x13541b486528d7f 0x2c4c296447188e2 0x17d41eb85f1057a)))))) (q (q (q (q (q (w 0x1b0617a86b287af 0x210a19cc4810671 0x178a0dcc2b10372 0x126425342b18b02) (w 0xec424d84d48903 0x1afe0b686be8bc7 0xeaa115c22b1345 0x153c23f43ab81fa)) (q (w 0x75a23fc2f70362 0x39c17541d7808e 0x1b1e7168c5c85d7 0x1b1a366c9591219) (w 0x10ec5b28b67109e 0x59c0b5879f0f0e 0x11bc1f784d902c2 0xe7c046416b900e))) (q (q (w 0x29404e8379079a 0x282a046c08500ce 0x22f4156409d9116 0x6ac1ab40a58ea6) (w 0xd5e25b89788357 0x19ea1bcc3910a51 0x99617b81b104ca 0x15921cfc0010fe9)) (q (w 0x15640f64529803a 0x9f418f41ed89ee 0x1894326427d85ce 0x193634c88b08acb) (w 0x83a303c6070559 0x94c42f42d985b2 0x2c3ef4253829e 0x18e608086388d8f)))) (q (q (q (w 0x188c09381250705 0xe0e1488c34824b 0x1d72369ca1115e9 0x95c66b46d786da) (w 0x95e151819b1bbe 0x34c21cdc0bf0735 0xf6c00b836501c6 0x46c26f812107ba)) (q (w 0x31c3558ba71232 0x137a00bc16708de 0x2b741904365871a 0x1bbc37282ce8643) (w 0xf6e26285b8859f 0x1ac218bc4b3062d 0x51c402437786ee 0x11416146ab9022))) (q (q (w 0x51c3ff46b1808e 0xa1419446d99016 0x1a7c0c189a4850b 0x1faa372c7f30653) (w 0x21343fb46e7948e 0x1bde5c187f68dd3 0x2d5c3fa87ed1942 0x1c0637287f302f6)) (q (w 0x59c26c849d0dcd 0xdda381c7ed0f36 0x18a463d888d0a6a 0xdde34d87030fee) (w 0x1a6c03282e90139 0x24aa04ec37708ba 0x248452e43778c3e 0x246c24e87ea8a6b))))) (q (q (q (q (w 0x11d429a87f7148e 0x1e6c04e87f502ce 0x1b943f987ed0e02 0x14d61d18806813b) (w 0xd82190c46f0641 0x12b42b247018666 0x15962018496895b 0xaaa381c56911ad)) (q (w 0xc9a382c29501a2 0x335c09943278ad2 0x1c462dd8bc28e13 0x2c7a250c4a1163d) (w 0x2a1a250c4a101ee 0xf54381472181fa 0x1c221eac5690ea2 0x1c260bc8b6716ca))) (q (q (w 0xf9c164829d0cdd 0x1f6a14ec6430906 0x23221f3c7d9015a 0xe5a321c5bb0986) (w 0x59c190439796e2 0x144e23b85128643 0x79a393c1a918a5 0xf6461247298b9e)) (q (w 0xc60d880308e5f 0x1012360c2f10d81 0x3f45e6440591b6 0x19361e3864c8e67) (w 0x136239cc1791135 0x17ec4ef446188c2 0x9ce30f82728e87 0x7a23a3ca210ff9)))) (q (q (q (w 0x37ba3a4c55704c6 0x7c562474b81c6 0x1a1a064c0c900be 0x1ae6312868b0d72) (w 0x185e32482930c2d 0x10cc1f2861f0809 0x86010890c8e9b 0x352a3aec627153d)) (q (w 0x38bc6c8475f898e 0x1cb60b6872d1782 0x2e741658469081d 0x11f4426440f909a) (w 0xbac677440f881e 0x11f447042eb8362 0xae42f98a448ecb 0x84e10a82128ecf))) (q (q (w 0x1a023b5c1851941 0x191e3138647097a 0x25f45ee858511b5 0xf2340c3e50866) (w 0x40c303476f8016 0x182415445cd8b9a 0x6c43b347738bf2 0x1dd61ce897a8ecf)) (q (w 0xaa23bdc0fd0861 0xfa455f477d8512 0x17a43b985a287d3 0x10414680ee8b47) (w 0x153c3b388c1057e 0x1bd44a686cf0362 0xee466a46cf85ee 0x1e3634a886e8f03))))))) (q (q (q (q (q (q (w 0xbae073854f05d5 0x145a3c8c60514dd 0x1b44468435586aa 0x21c05146638cc6) (w 0x5fc486802104e2 0x28e56583f08043 0x100a138c0bf0071 0x355a118c231017e)) (q (w 0x1a4c5e243f1894e 0x106407382fe8807 0x231c0cc83df0e26 0x1afc1c68aee8333) (w 0xbfe32b863509be 0xc2a1efc5a90685 0xf2c00c44a784ba 0x53c2328a168033))) (q (q (w 0x1a4c3b6836088cb 0x16a62ac85af05c6 0x18d60338101025d 0x1bc42f5872308cd) (w 0x572233c50d0cf6 0xf64300450d809a 0x66c151460183be 0xb445e86068d7f)) (q (w 0x336a016c3831766 0x266c1b38d6905f2 0x18cc475859b180a 0x1694251839885f3) (w 0x72c45d4367871e 0xf243d841cb8222 0x55e17b8156871f 0xbdc2ec85ed0289)))) (q (q (q (w 0x37c07186a8828b 0xe6658a87c681bf 0x20421e4c4750d1d 0x1f22303c805015a) (w 0x1a3e3e587c7028e 0x1aa61b0870116b9 0xd7e1ad835f0919 0x1cca059c45d0165)) (q (w 0x1242246c0d7086a 0x2e2422a86dd05d2 0x4d40c3804917e6 0x10d406b810116da) (w 0xdee44c868906f6 0x1ec2248c0d30e65 0x219c24841ff83fe 0xba415344918fd6))) (q (q (w 0x219c66546d18c3a 0x5ec3f58491001e 0x21841c08a788923 0x1be21c0c61d05d2) (w 0x30c35a8a890af2 0x6760ce87b08e03 0x4043f681870cf9 0x42a248c7eb0922)) (q (w 0x111c62b865b003a 0x123438d87e9060e 0x11d454487f314a2 0x1ec437b817b1942) (w 0x1ff2085c4910fd6 0x69c65c8191088e 0x195c32d8637042e 0x1234154862108ea))))) (q (q (q (q (w 0x63405480cd052a 0x131c04c85008153 0x17a448686f71942 0x5ec06989910ee6) (w 0x131c374419181fa 0x3f43b9866d0862 0x4ac3af86e8834f 0x1dc0248475034e)) (q (w 0x2a4007412b8322 0x6340c8812b00ce 0x1fac08581e903ce 0x2a63d880570922) (w 0x1604013848d066d 0x188427b870f0a32 0x1fcc2a187591326 0x3343bc410b8aae))) (q (q (w 0x42e08587b08257 0xa541f684ef0175 0x265c03b800f0ed6 0x264c31084f70c56) (w 0x1fcc08580250eb2 0x1fac05485430aae 0x1f12012c64f0f62 0x291c3e240a9813a)) (q (w 0x963f580250217 0x11d43f480bd088d 0x56a0c8c49101ae 0x5ec6a1415b9226) (w 0x1fac0128191034f 0x56c51e8782804b 0x943fa817b16ae 0x61422941918922)))) (q (q (q (w 0x33414a86d083cf 0xcde0d284e483d3 0x79c014837509f9 0xfbc26680fd010a) (w 0xcdc007863500ce 0x6440c281e905d2 0x1fac24880250fea 0xa94287866e8053)) (q (w 0x108c14982dd05b6 0x79c5078159083e 0x4dc30e808d010a 0xcdc007810100ce) (w 0x6145ab81e905d2 0x1fd424884cd0052 0xa60c887eb004a 0xba401488911725))) (q (q (w 0x943fa8191030a 0x19e4c881a68053 0x1fac014837b0fd1 0x3114033800e8053) (w 0x7a417487eb0052 0x30a2012c0250fea 0x48c1af836109fa 0x1af409488610702)) (q (w 0xa6313812d0c7e 0x243418a8cd90d15 0x325c35f85e9084a 0x404007819b00e2) (w 0x19e11d862701ee 0x10c42de85c106a1 0xd82042c6270d16 0x131c04284590756)))))) (q (q (q (q (q (w 0x243403f8591070e 0xfb426683d305ce 0xcec0f7800f0176 0x1c4039800f107e) (w 0x123c033812f00d6 0x19e266812d0052 0x189c30b853309f1 0x15203fc6490526)) (q (w 0x18442108cfd048e 0x1924313868b00fe 0xa4c15281eb03e2 0xd241a685c280ab) (w 0x1a2c02a85ff0862 0x9ac6448649098e 0x15631383191106 0x2434150831505bd))) (q (q (w 0x404035813700aa 0x19c06980cd001e 0x56c26f40558476 0x1fe0c2816100cf) (w 0xa43fa847500aa 0x942488bcb099a 0x11d437480298fd6 0x1943fa40558922)) (q (w 0x322a02ac02500aa 0xba435f800f0202 0x11bc3f4406583d2 0x2ee266812d010b) (w 0xa04046407f80fe 0x23421e8066811b 0x1fc03280d3001e 0x19605d84cd03d2)))) (q (q (q (w 0x1943fa80bb0dd1 0x1fac012802900aa 0x40c15640258922 0x15639781de8053) (w 0x321a032c43b16d9 0x95a033c2a314da 0x1fe0128411025a 0x1a84007800100c9)) (q (w 0x321c18e8293161e 0x5ec0338621054e 0x19603f80250822 0x19429d80f318b9) (w 0x196012841102f6 0x188c000820b0af9 0x321c09c831d0876 0x5ec03283371322))) (q (q (w 0x19603f80250822 0xc1a033c5fb1309 0x1fec3fe88010792 0x1fcc3c687b0811b) (w 0x328205dc0030aaa 0x2ec40080f382f6 0x3cc40f40bb804a 0x1fc37740bb8176)) (q (w 0x2ec2e3808d0006 0x1fd42a98741004a 0x2ee15386210da2 0x17b422e88f90ca5) (w 0xc0468c71174a 0x3e40078337134e 0x940a1887101ba 0x2d8c3fa82950c2a))))) (q (q (q (q (w 0x1ec403386dd123e 0x1fc10d8287047e 0xa8c5ca80f30e82 0x23664380bb0526) (w 0x321c5ca821b16d1 0xa4c151874100fe 0x1fe04680f30176 0x51c35587471001)) (q (w 0x194310808d8822 0x1b442a982a70fea 0x1fd205dc07f004a 0x1fc0128081011a) (w 0x10e452c408182f6 0x22c4ae8b6c811b 0x684007820f01f2 0xa4c18e8295066e))) (q (q (w 0x2040bd82a30176 0x1fc032817b011a 0xca403f80648103 0x51c3c240658102) (w 0x9438484390126 0x3545b6807680ff 0x1de0c38ccf0872 0x1dc040c1470fd1)) (q (w 0x2da03fc02500fe 0x22e6ab884d1442 0x51c3e388051002 0xba43fa802500ee) (w 0x1fc34f869700ca 0x57409386cc80ef 0x1c2404384e309c2 0x1dc032890d030e)))) (q (q (q (w 0x35465b407780fe 0x2046678439175e 0x8ea03bc077004a 0xe841e7407f82f6) (w 0x2c3c2db894f0bce 0x24342a186f30ed6 0xb84012807f0006 0xa03fc07700ca)) (q (w 0x2c3c44b408d8aae 0x1e02049c06505c2 0x259c3a440b788ea 0x178c1ca40bb8f12) (w 0x2ec06ac4750cb6 0xba43fa80250fe6 0x194486822d00ee 0xc4c2d1818d0f62))) (q (q (w 0xb844418a0f0126 0x1fe032807f112e 0x24e17480b70fe9 0x11d4049884d0f25) (w 0x1f2a049c2e90fea 0x94049881b0116 0x1dc03f82e90fea 0x1fca03fcaff00ca)) (q (w 0x1fc03282e116aa 0xba4669407f82f6 0x354074408b80ca 0x1fd403f890d045a) (w 0x1fe012806505d2 0x1fb403f808b0fed 0x35404e407780ee 0x9403b890d045a))))))))) (q (q (q (q (q (q (q (q (w 0x1fe03282e90fea 0x1a045c08d0139 0x1fc3f64007892a 0x1a5c11d826880ff) (w 0x3c0928cce8127 0x1fc03b80f501fe 0x2ee07d8076816f 0x229409785f90ec1)) (q (w 0x61c14880bb058e 0x1dc032807f121a 0x310c003895a8177 0x1fd431980770176) (w 0x4ca003c06505d2 0x1fc0c38439016e 0x20040038804816f 0x262404980b70ffe))) (q (q (w 0x61c0a3890d056a 0x19403b829100fe 0xbf41f84007804a 0xe2460284490946) (w 0x1962cd863312b6 0xa03bc54f0005 0x2224003407f8a96 0x77c6878006816f)) (q (w 0x1ec2003c02507b2 0x1c05b402580d6 0x1ae0fd87b0800f 0xd3a05bc15b09b9) (w 0x2ee26182d10c16 0x349a074c4c70ca1 0x14dc29c833d0352 0xcf439340f381ce)))) (q (q (q (w 0x16bc3c880f281eb 0x51c43340f38c4a 0x4dc44480f7899a 0x3ec0b086b1025e) (w 0x10e407b87e881f3 0x1fb407c8c4501d6 0x1fb2075c11902da 0xf945f2800f0eaa)) (q (w 0x3e6320888481ef 0x3fe3e4800106b9 0x1e6a081c23508c1 0x188c3824119800e) (w 0x49e2628bea8247 0xa12094c6090581 0xd6c139412d8796 0x5663128642825f))) (q (q (w 0x8ca0adc00706a5 0x19042f241858c32 0x361f6800c830f 0x77a0c8c693062d) (w 0x375c0ef41a78a4a 0x7a630e829c83cf 0xd9a0f5c6650cc5 0x85412941ef867e)) (q (w 0x7ee27982ba83e3 0x17ec11182d900cd 0x9dc3d840678c1e 0x85613c87b08417) (w 0x1ec210dc27b0f61 0x9ac3d84197832e 0x8ce14087b08447 0x1ec211ac2830f61))))) (q (q (q (q (w 0x156c3d8423b8abe 0x91e2ae87b0847f 0x1ec2129c26f0f61 0x1cc3d8425784da) (w 0x1c603887b080e7 0x1ec2037c06f0f61 0x66c3d8406980d2 0x6fe0df87b08337)) (q (w 0x1ec20e0c1c10f61 0x7243d841c38386 0x71e0e387b08393 0x1ec20cfc19f0f61) (w 0x7dc3d841c5838a 0x7d60fa87b083ef 0x158a0eac1d903a9 0x76403c426983b2))) (q (q (w 0x766063832080f3 0x532135c28b0d9d 0x67428c426d8ace 0x9ce11d826f8c42) (w 0x5213bc61f0a35 0x11d417f40159252 0x2bc1c9819884f3 0x101c64188e908e2)) (q (w 0x18cc24e8be11a12 0x6663178d14815f 0x1f410a806f014d 0x1f631182aa80df) (w 0x1ad2053c5bd0d71 0x83a10ac521082a 0xb0a10dc21b04a6 0x1343bd427b837e)))) (q (q (q (w 0x131c280815d0c1a 0xa0e0e3898c8503 0xa162c0832f0a2d 0xa1e34385830d09) (w 0xb0a14ec025001d 0x662150c1c50222 0x6343814199838e 0x15ec2cc8a8a856b)) (q (w 0x1a5411a88968577 0x13dc0cf892e8583 0xcd44a2419f847e 0xb6e286842885b3) (w 0xb7645a8aad12ed 0x11fa16fc3350d11 0xa8a170c1b11aa2 0xc4e06983078336))) (q (q (w 0x11602280491711 0x289c14a819d0551 0xe8c40c40498c46 0x7fc2fb806a862b) (w 0xb0c0df820e862f 0x30ea14bc869052e 0xe4420c431d833a 0x3ac51a43218836)) (q (w 0x11446d28412866f 0x13cc4b8867b10a6 0x3a440a433b8c66 0x3a640b881b0fba) (w 0x89219fca6b0a69 0x27742184225873a 0x27e449186ac8693 0x16ac18f876302c2)))))) (q (q (q (q (q (w 0xe4c11c828d138a 0x33c415e82bf0b32 0x8e60d885c70bb6 0x24341a7c1bf1a79) (w 0x190471880f886a7 0x110421440f98c3a 0x7fa1a8c3510eba 0x704023820f032e)) (q (w 0xd7619e8a44808f 0x7041ff804503e9 0xa4c007866b15c6 0xa8c15280d90c1e) (w 0x186c17481231a9e 0x8941a44045846a 0x91c0e181ba8693 0x187417486688377))) (q (q (w 0x186c0ac851286bf 0xd9e0d8890682b3 0x1f621bac4b113e9 0x275c376437b8076) (w 0x7ae11d819d03d6 0xe062bf800b03a5 0xe1e11d819d0a2d 0x189c25984eb1845)) (q (w 0x164c47286748727 0x6244a943958b5e 0x9f60c4827c8743 0x163c0d183330e85) (w 0x14c4033868a8347 0xe4c27583a51716 0x189c1f28433022a 0xe941c940678966)))) (q (q (q (w 0xf9421981150d0e 0x102c5a243338966 0xeae5c584090747 0xf2638884ad06c1) (w 0x7da1e5c1c100e9 0x25bc0f94047808e 0x30840d1800f0222 0x183c0c885890b8a)) (q (w 0x258c5d6800d0c1a 0xd841e386290966 0xc6a006c2190806 0x1dfa088c23506a6) (w 0x1e5c3e380831812 0x6460cb89008107 0xd420cdc19b0551 0x10a430a83a512de))) (q (q (w 0x18a4263842b185e 0x187417681908347 0x27ec22682a68323 0xb140df88d1038a) (w 0xa4430e8191052e 0x64635387c50c52 0x162028c28f00a1 0x1f140c88059898e)) (q (w 0x5e4280405180a2 0x5d43c18aa701fa 0x189c3f986730c82 0x5e614780030fd6) (w 0x646236816d05fd 0x1f5c3f481790fea 0x5c3cd41798fda 0x14602881790433))))) (q (q (q (q (w 0xdcc0a7839110a5 0x16642e88d8106e2 0x125417882f50d16 0x1443f4414f888a) (w 0x2ff45a1842680a3 0x189c34286870c1a 0x14602887ec82f3 0xa5e3fa846d05fd)) (q (w 0xc176c65f0fd5 0x315a14bc051052e 0x8ec0ce84d1064a 0x159c192838685eb) (w 0xa5e0b6829685ff 0xfea176c0ad05d9 0xbd405e847305fe 0x13d417687f508da))) (q (q (w 0xd82028c051052e 0x5b413c429781f2 0x1f5c02887e885db 0x1340f940518fda) (w 0x12cc280815d0c1a 0x178438041f38c4e 0x32c2f785eb1666 0xbd625287e48197)) (q (w 0x122c4c08be9001d 0x219c34e817d01fa 0xbfe3f584b3099a 0xb5c1b8c4a50fe9) (w 0x1fac17f879b06e7 0x1463f48051028e 0x1e6a17fc65f0fe9 0x1a4c50443cf894a)))) (q (q (q (w 0xa021e9c6270966 0x144313817b01fa 0x43c30781a282f7 0x5ec22087c505aa) (w 0xa0653587f48347 0x68c10cc2190fd9 0x144160817b82f6 0x110426381788347)) (q (w 0x1440bd86950346 0x5ee64d865682f3 0x1fa40bc89cb00a1 0x5e414781d082f3) (w 0x20604087ea8347 0x58402b8bf10f89 0x32840ff842f0222 0x150c27a879b033a))) (q (q (w 0x8d434a87eb0006 0x14400381790346 0x1a9c02c40518fd2 0x4460df88d080b3) (w 0x21a456582c513f6 0x5e630e86270522 0x133a0d1c0170f49 0x32e23d894b0196)) (q (w 0xdba0e8c4b30b99 0x5c3e942c18ad2 0x243c68343f19032 0xc941aa440788da) (w 0x104e23d83559222 0x1ea20cc25303fd 0x3254009815104ba 0x794362816d1b16))))))) (q (q (q (q (q (q (w 0x14c18b401382da 0x1fc403405380d6 0x51c3f5407b902a 0x546244820480ff) (w 0x1faa0f2c1671b15 0xb4435b420583be 0x12cc5df860b072a 0xd8212ec2e30d26)) (q (w 0x16bc34a86470176 0x1fd40bc87c48177 0x1f14148819885a3 0x6661688051079e) (w 0x14642b383251069 0x13dc0ce86210a2a 0x3e4323836085a3 0xaa207cc5b50d1a))) (q (q (w 0x6ec1f9820f0526 0x13dc0f6819d0c42 0x3f4632441b848e 0x280c1c683bb0896) (w 0x311c107441f89be 0x1cc20f442191a2 0x2143c1816d1692 0x1fb43eb87f302ea)) (q (w 0x1ce0cc82190332 0x11bc5a483650775 0x8fc16840859406 0x866028847b0333) (w 0x1fd2168c4a50f41 0x64431285af01f2 0x1fb402880730fae 0x196a0c8c20500e7)))) (q (q (q (w 0xc02a87ef0a06 0x11b40cc87eb08da 0x1fb40c8805100e6 0x646148828280e7) (w 0x6443e280170231 0xa8a039c05100e6 0x14641f9837d0b16 0x8fc0ce86210a2a)) (q (w 0x253c05d419189ee 0x8d434a85af048e 0x1ce03987ec8333 0xa0e25986251b85) (w 0x724034810d1c2d 0xa0c3fa4069869a 0xf3a0e4c05100e6 0x1cc02881c9103a))) (q (q (w 0x1cc43180508393 0xd3410c87f4869b 0x86416088088433 0x7241a687f5101a) (w 0xa5a0e4c073028e 0x106a10cc6930952 0x159c1b742978c4a 0xd8434983c70bbe)) (q (w 0x8643fa82970b2e 0x7242d7824705c6 0x1fa403980510c4a 0x21c12b824880a3) (w 0x305a039c5bd0386 0xcf415d408786fa 0x189c21584290c1a 0x86619f87dc8393))))) (q (q (q (q (w 0x25bc34583a906a1 0x2124214860d0c2a 0x90c0ea42498c4e 0x306c6bf85d28487) (w 0x36a12bc5990eae 0x58428040db8c6e 0x245c0284297946a 0x1b0412b8a8a8577)) (q (w 0x95e130830f1c5e 0x1f5c160c2bb0fd9 0x31c22f42e3800e 0x1e6c23781671b16) (w 0x866160821905c6 0x1e6c10c8a4707e1 0x1c3eb421985c6 0x1e5a15dc2bb0583))) (q (q (w 0x16c39442e395f6 0x24f442e8d490366 0x4ec57484fb0182 0x104433982e3007a) (w 0x136426f83b50762 0x1f3a0d9c46d0aae 0x1d120d9c1b315f6 0x24c464e818f0c6e)) (q (w 0x45c672430f93aa 0x15ec3d480ab0082 0x35242e485cf19e2 0x341c1fa8a63061e) (w 0x11b42ab81b107ae 0xe5a020c3b9076a 0x2ba449180c109f6 0x1043d2803d0276)))) (q (q (q (w 0x136426f838d076a 0x11b431384110366 0x1040b382e28083 0x2ae02882190576) (w 0x189c3d281b11681 0x2ac0b3846d0aae 0x86402882bb0082 0x28d43eb4041898e)) (q (w 0x1e6c02880070157 0x217449187c48367 0xed4574813b0182 0xf426f84fb0762) (w 0x14420881b30ede 0x106020821908da 0x102060c2bb0f35 0x1063f680c102ce))) (q (q (w 0x1dfa060c2d70fe9 0x4c415b800f00da 0x3f426780bd19ee 0x1443e180c102fa) (w 0x74434e80070966 0x722036c041086e 0x183414b413b81fa 0x3f42598627136a)) (q (w 0x4ec3f041b3886e 0x155c21b84b30366 0x183404c80908277 0x21ac07e8739068e) (w 0x128400480d309fe 0x12cc31380510276 0x10421b806d000e 0xfca004c04102fa)))))) (q (q (q (q (q (w 0x32c060406d933a 0xdcc2ab87a50f32 0x166413a81f28123 0x1a5c3f884b30d0e) (w 0x155c08580090122 0x192a048c0510082 0xa0c1b840998526 0x10400480910f36)) (q (w 0x240b080aa8013 0x24020818300a2 0x10dc0e840098fe6 0x24607e87388083) (w 0x144004808d0fd5 0xc8421f871e811b 0xd8c4ea832d0936 0xc9449b88cf003a))) (q (q (w 0x2c3e881e707ea 0x11b4412862109ee 0x150c2a78555134e 0x77c1ec80ad102e) (w 0x23440681470006 0x922004c0510012 0x243f4408d8882 0x45c36d8e088013)) (q (w 0x81a055ca6301be 0x2b615f82bd0516 0x32ea025c04b0485 0xef2060c05f1972) (w 0xcb41fc40cb95ae 0x45e60f87ec81bf 0x4ee365828114b5 0x19cc0ef81170fd6)))) (q (q (q (w 0xc4208bc0090b8e 0x204a0d9c7c501d6 0x153c2aa88150016 0x74604a87d68393) (w 0x7ce3e180070f2d 0x86605280070fbd 0x1a5452e8b6b1349 0x7443f042438012)) (q (w 0x150c2a787c5013a 0x5ee34a817a83a3 0x2433987c30eb6 0x6a45a042498c4e) (w 0x2b643b78df70fc2 0x924121809b194e 0x189c20880510ce6 0x242e3805103a2))) (q (q (w 0x74608b846d0366 0x1f1404e86c70fc1 0x1fac001854f0aaa 0x242e3805103a2) (w 0x196a0d9c7ed0366 0x6b62368c57035a 0x26fc0c78d6302ed 0x6c429f8abd09e6)) (q (w 0x196c65c86d682ef 0x746236844718ae 0x9d64de8cb907f5 0x18dc28281ab040d) (w 0x195c62b865b0bde 0x1ab20d5c1d108da 0x6bc180870d0186 0x111c32d821703c6))))) (q (q (q (q (w 0x804101846d04ea 0x7436b40c38356 0x11b42038c570cb6 0x6be06185550357) (w 0xcb438b870b0601 0x19cc62b865b06da 0x80c028855508da 0x7462b41d18402)) (q (w 0x30c0d781d1080e 0x14400485c70ce6 0x1fb408b8c1f0366 0x1f9413f800c803b) (w 0x2434980510fa6 0x240ad8798801b 0x45e37287d68187 0x189c34286311295))) (q (q (w 0x1a4c0a387eb0966 0xb5c3fa815b8012 0x740d7c1470fd6 0x74612e8992803b) (w 0x1fac2a1800900a2 0x189c25989d283c7 0x34d43f642018d26 0x19cc09d4203803a)) (q (w 0x1f5a09dc0090b8e 0x90c12442178406 0x4ec10b87ed08da 0x37464042178406) (w 0x1d9c15f8599067a 0xa0631381b106ce 0x1a1a141c01d0615 0xa5e561828115ca)))) (q (q (q (w 0x171c33986cb098e 0x1f8215dc0510012 0x5ee313800902f6 0x11b40bd86510fad) (w 0x171c339828101d2 0xa0c15d80510012 0x1fac263801d042e 0x2a4c0bd40e98006)) (q (w 0x193c00487eb0c26 0x1a1c2d7800c82f7 0x243498ac30402 0x1040f9400d8966) (w 0x17c418440418226 0x2a240638275082a 0x343f0847b164a 0x30c2cc82010422))) (q (q (w 0x1a4c34385af0082 0x2400187eb0966 0x36074828300a2 0x9f418f81610105) (w 0x3452e827f05ce 0x1a4c10080510082 0xc14187eb0966 0xa5a006c00901d2)) (q (w 0xc3f584b302b6 0x34004869300a2 0x1b1a006c01d01d2 0x23fc1d94041812a) (w 0x1c0d14083829a 0x1444c9800c812b 0x2ee2c080ba8187 0x3a62d781d30fae)))))))) (q (q (q (q (q (q (q (w 0xf40a6c0070f45 0x2420880e90fbe 0x3a602885550a86 0x6a4364826d0571) (w 0xc943ac84d70c42 0x1fac0ef805508da 0x1fb410180c301d2 0x7400481b3055e)) (q (w 0x78a00ec051001a 0x3600e800d028e 0x2200ec99300a1 0x1d5c0d6405585fe) (w 0x30e2368a890d66 0x30c31380a505a1 0x171c27d824d04aa 0x1f2c00680510012))) (q (q (w 0x93412a80550186 0x3400485c700a2 0x329c04640a589f6 0x92410c824315b2) (w 0x11b427d86270ce6 0x2363f680a50276 0x28ac39f816d077d 0x11b40618a890aea)) (q (w 0x29612a824d04be 0x1f2c313802905a1 0x171c0288055014a 0x26a02ac00d0012) (w 0x7cc23686730486 0xc028809b807a 0x23402a813b0fda 0x1444c980030fd6)))) (q (q (q (w 0x3e42db88d080ab 0x1faa046c627081a 0x30e001800905fe 0x242e380a50019) (w 0xa2c04140e980a2 0x81a041c5ef0bea 0x208404182b901b6 0x20e2368a8d0362)) (q (w 0x5da04ac0950fc1 0x25441080830aea 0x242e3867301d2 0x30c3f68051001a) (w 0x1fd200ec01d00aa 0x15600e800918f6 0x13541b083af0561 0x1f0a041c495097a))) (q (q (w 0x156402081d30176 0x1fac00e85af09f6 0x1440068055014a 0x26c00180090b8e) (w 0x242e38051014a 0x10602a8003001a 0x159c0bd86310ca5 0x5240f681d30106)) (q (w 0x16bc28f824b0ab2 0x1fac157846d003a 0x3402a8041014a 0xc00485c700a2) (w 0x1060a687de803b 0xf4041c1190fad 0x171c02880a5003a 0x154001800d0012))))) (q (q (q (q (w 0x2a340d5401d8fda 0x242e3805508da 0x144006801d0aaa 0x263f481af0fda) (w 0x53c26f400d9096 0x113c009401d89ba 0xec41dd846309b2 0x193c3138d8b003a)) (q (w 0x1fcc320817502e6 0x1fc43cd8d850027 0xa3c00686a70f8a 0x195200ec7d70fda) (w 0x4c186405183e2 0xa3c3e281730fe2 0x32140818a188027 0x1a1431888eb0df6))) (q (q (w 0x19cc553862705e2 0x36143f987f5037a 0x1f143cd81730026 0x1f5c3f6800d003a) (w 0x4c02c81790027 0x76006879a8027 0x9e40098ac30fe9 0x1563f6801d02e6)) (q (w 0xcd43c5818111f9 0x17745ff8107001e 0xc943f887d70fea 0x1fcc3118433128a) (w 0xe741d28ca91716 0x13ac08a835b009a 0x4c16684330726 0x4e00483e50c4e)))) (q (q (q (w 0x137c1d881031279 0x16648d84751b16 0x1fcc3f687f502ce 0x740098067030e) (w 0x4e00486730822 0x1284338847714e5 0x7630d83e5086a 0x7d2033c69102b1)) (q (w 0x743cd409580ae 0x1e8200ec0090026 0x1fd4004884b05da 0x244258799003a) (w 0x65c107401d8232 0x26e068813d0246 0x1be03781550141 0x1fcc3f681750f05))) (q (q (w 0xf34110845b00de 0xac0138be706c2 0x3c0cf8d050662 0x2fb446883230136) (w 0x4c1f28627014e 0x2423b86410c46 0xbb43fa40278fae 0x9c3eb87ed0057)) (q (w 0x9c2dd86b8804f 0x243418c40278026 0x1be119817f00e6 0x19c4898d5d0fe9) (w 0x1fb4009806f0012 0x763f98027003a 0x10cc275856d0755 0x4c00e862307ca)))))) (q (q (q (q (q (w 0x1543eb40138012 0x7411a8a96803b 0x1f5a00ec0130c4e 0x6643fa802785da) (w 0x1fb40098ac3003a 0x15606c819a803b 0xa841568109001e 0x972033c6230522)) (q (w 0x743498333048e 0x4e00486270026 0x95a00ec61f05b1 0x1e6c01e817309f6) (w 0x2b0c4ec87f31096 0x1f143fa87d70c82 0x1be00980090822 0x1f5c54a80eb043d))) (q (q (w 0x1be009806f0fea 0x1be03781870fe9 0x19cc02c4073804e 0x1c208879b0fe6) (w 0x1cc003879b02ce 0x2c4c524405980de 0x7b44c987f10472 0x1cc34a8aaf05ce)) (q (w 0x1f14006879b007a 0x189c339841100b2 0x36009800907ca 0x1e6c01e80970145) (w 0x1044006874f0522 0x363f680130012 0x4c2a181d113b1 0x16343f84059801a)))) (q (q (q (w 0x2e2c2048b470ada 0x13ac00987c50c46 0xb3406e843307ca 0x343138115067a) (w 0x2429e80590012 0x102a006c4c7001a 0x188c1f2843501ae 0x19dc54185d48027)) (q (w 0x1be00687f680b3 0xd82039c23f0a29 0x1a64326814106ea 0x20ac23688008137) (w 0x29e453879c814b 0x1d3205dc62b17d9 0x1e72061c4ab0962 0x12c45d40db88f6))) (q (q (w 0x12e02685b90c2a 0x10cc24380c30135 0x12fc23b840481d3 0x57207cc3e517ba) (w 0x9140fa41158096 0x45608781148277 0x2f7209ec01d001d 0x8da0a6c00f0202)) (q (w 0x5f427f897b023a 0x38e0718342823b 0x53e0fb81d703fd 0x1ce27b861f00e5) (w 0x165202ec05d0d69 0x7fc28a81558416 0x56e24e81b882b3 0x5765a9860b0dd9))))) (q (q (q (q (w 0x19e20bac3e9001d 0x4a20bbc5a1093e 0xb0c24a81a904b6 0x166c16a810f136e) (w 0x5e628488268253 0x200a0bdc03b0fb5 0x5ec407418786f6 0x65e34b8bd282f7)) (q (w 0x1a020ccc0bb001d 0x66e31787551596 0x68e414800d1015 0x6ae3e4800d0fa9) (w 0x203a097c12f06c1 0x1f6a0d6c82f001a 0x206a0d7c7e7001a 0x26a0d9c807001a))) (q (q (w 0x1f4a04dc433090e 0x12d408a41b981fe 0x54e0a9811a837b 0x1fea0bdc17b100d) (w 0x3440441d1830e 0x13dc6d341d79046 0x1bc3f541e3847e 0x2034006882c83e3)) (q (w 0x26e25a809a8403 0x772101c4c51061 0x2a43eb420b83be 0x85e0ef87e88423) (w 0x2430342198fd6 0x1f5c01d87ec843f 0x51c00081868443 0xde211bc53502f6)))) (q (q (q (w 0x1764233867f0bd6 0x38402e423985ee 0x17608d812102a6 0x1fba070c0e50329) (w 0x3963f487c50336 0x20120cac1dd0fd5 0x73c26e419b8012 0x13a43f441cf8936)) (q (w 0x45c3f641dd8fae 0x128c22b8dce8487 0x9261ca8bbe848b 0x92208ec1410239) (w 0x1a4c2d483c1096e 0x9265f087d68283 0xd82126c0090fed 0x5f4260848506ae))) (q (q (w 0x1f1212bc6930872 0x11e4285425b87fa 0xd1c390425d87ee 0x9d611087f484db) (w 0x1fd213cc38b0fe9 0x40154237846e 0x9fe24a847e84fb 0x1c82140c2f705c1)) (q (w 0x1f143f88a99067a 0x1fd444c8477086a 0x1f5c00687f71326 0x1243b9814c8507) (w 0xf9421a80d7033a 0x10b4007404985be 0x5363158639068e 0x53402480070505))))))) (q (q (q (q (q (w 0xb7c3fa889908ee 0xa20a6c43507ca 0x9e40a680298c5e 0x236c04c820e829b) (w 0x7b40a481bb04e6 0x266310862b09ee 0x56429d8997001d 0x67c137837d182e)) (q (w 0x18ac27b823f00e6 0x1120acc19d0c42 0x37416e40458d36 0x67e2cd82f707a2) (w 0xc720ddc14d0f35 0x1f5a139c2a11716 0x3a43f6863b008a 0x40f881bb033a))) (q (q (w 0xa3c0cf40458fea 0x7c431d87ec8507 0x67c3f8428b8002 0x30c07b862b051e) (w 0x2724243843301a2 0x40f8828b099a 0x70404a428b8fe6 0x41410781210446)) (q (w 0x3c08680f90802 0xa4c05e80d902ce 0x26741528d4f0546 0x1f5c11082e90246) (w 0x1fd431080450516 0x1f12022c1bb033a 0x1fd41c5804504e6 0x2565a6811a808b)))) (q (q (q (w 0x131432c85b10861 0x182c23b80f1044a 0xba41af888b0c06 0x18ec3eb869b0162) (w 0x3a42bf87f70fda 0x7c2058c00d07ca 0xb4a074c0010c76 0x662078c3030da6)) (q (w 0x3e61f283350c7a 0x23c2df83af0759 0x83c26f8347098a 0xa4c495845d08ee) (w 0x13141e6407d80fa 0x15c05d817f013e 0x484007822b0f06 0x1f405e80d90dc2))) (q (q (w 0x21ec07c8277020a 0x288c07887f109ee 0x1884091816703ca 0x7c417484cd07ca) (w 0x80c1b0407d8002 0x144407c81e9020e 0x16c2047c62b065e 0x27e26282030176)) (q (w 0xa7c16486451729 0x23c04f847706ee 0x288c07887f10c56 0x1e0c0bf816703ca) (w 0x1f40c681a513ee 0x1fcc0f887d705d2 0x27641f2800101d2 0x18ac07b407d8162))))) (q (q (q (q (w 0x67c06880c30fe2 0x8844e484870866 0x1f403787f30fda 0x1fd40dd80b113b2) (w 0x2840c5407d808a 0x1e40ea823d06fe 0x454025896f082e 0xf9419a863d0b72)) (q (w 0xa441f1810f0c5e 0xd2432e89348097 0x83411e84f10286 0x1340ea852d02be) (w 0x131432c83af067a 0x120c23b84df07b6 0x6a4025892b08ba 0xf94310822907c6))) (q (q (w 0x15fc4c982910c5e 0xffc093404b821e 0x34406c800f08ee 0x1344d8866e809b) (w 0x36400781cb11a2 0x3ac087804b01a2 0x171c2bf8211013a 0xa443f887ed0c42)) (q (w 0xfbc27d80e50f8a 0x11403e814d03f2 0x364051404b8fea 0x1fcc19b87d715ee) (w 0x1fd403e87c50096 0x72022c279008a 0x8ec0ae401d81b2 0x2b32025c19d0d32)))) (q (q (w 0x115460c404d85ca 0x1dcc0958361001e 0x12421a889905be 0x2e0c022404981ae) (w 0x674310804880f3 0x12420787a48093 0x11404c823b050a 0x12203ec7eb033a)) (q (w 0x134c3d340138026 0x1e6417b807900fa 0x12602287eb0026 0x53c0ff81890795) (w 0x1a7c1d3834b03ee 0x67404c823b046a 0x7d8026 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16980287575),(1,6980034645),(2,508954591011201049),(3,1581209),(4,2089172),(5,15504023735),(6,2089175),(8,4686036006255144214590),(9,1031442526463270952),(10,314473646348316744244521140240),(11,53332018651161),(12,9445818456959444811921),(13,1157557610485874752),(14,1031443076353794181),(16,995409879811727505),(17,10134659209),(18,84121834545192),(19,12885925985),(20,14429905049),(21,16912228417),(22,8302025743848871223449),(24,4169428067157797052452),(25,5111761501465224958596606862622853),(27,47832446869511),(28,279803768539697356875224891396),(29,16980385985),(30,1026874047126118425),(31,12282282119),(32,125351036977176),(33,391848905400459289),(34,15369674876),(35,8560127016499953066024),(36,567040920376720373647187181592),(37,9335137994716412084264),(38,1153060609002873019),(40,2535603288052510691402035623313457),(41,70126183936238790938525736),(42,1098995419013226536),(44,3914970567321262461349009656774719),(46,14942254530466181971985),(49,140200014921751),(50,4686036006804967317559),(51,1108003720128815144),(52,1040449721154461736),(53,1044926384022028328),(54,73753035317183456407224469),(55,1761406),(56,84121834528808),(57,8707903660213207859240),(59,56630687997993),(60,125908376608865),(61,8486511197878252994645),(62,596756318240729454221754548264),(63,15101247573),(64,15101247700),(65,524312),(66,34155733477834273908514848),(67,1135039063399112893),(69,869295339235614761),(70,1148557009375502551),(72,7969961797884983779461),(73,9408875429214178173088),(74,824249993421594644),(75,125908377026693),(76,8892371100950437994536),(77,1139543211977138389),(78,12953510000),(81,14429905028),(82,9298239993615932465245),(83,9298113859840010592280),(84,12952928310),(85,257521753346175979493557198869),(86,38083524748825525051768854),(87,314474553042879639991171342361),(89,995342248570970131),(90,1139528367697231896),(91,1080943081916448800),(92,9335083949871146320005),(93,1040453574143393927),(96,31435281291173554540453893),(100,257517220390960347236744241157),(101,831933489169016185569866792976),(103,70126220505415531740192793),(106,563012082338553902),(109,954846692275626008),(111,97926681120450758465191940),(112,391830761445138439),(113,98530627489892763070308375),(117,12281454625),(118,140204713058517),(121,631422266376505425373113540633),(122,9408924972660919164967),(127,139102583701558),(129,68725987041312),(133,1761334),(136,1139514621855850536),(139,15100411968),(140,1581080),(142,9445872500154570563737),(146,959350843404001413),(148,7932924180253488513127),(149,134151425695891),(150,8892344059556766269576),(151,8892371100950639321294),(157,8818336396985857277992),(158,69218973134768390584549510),(159,38386604798989819204124676),(160,9408924972660920459489),(162,4685968437415044980791),(163,15100207189),(164,1085494519158989007),(165,4686035958421019336712),(167,70126183859674299409661992),(168,5608458778882962325528),(169,17593863929863),(170,76171182140342293417566248),(171,572025878998425655),(172,623994323872435740879917424680),(173,38387195238940656766492694),(180,1013427578131185728),(181,1008923970584100949),(183,292756517445337105),(186,73752887684684618646208644),(187,572024230469443663),(188,126458199507046),(189,963838496421363776),(194,9335137995816192155860),(195,1013426472713093184),(199,463926289976598566),(200,8855477612802817400872),(202,16980295764),(203,140203706294465),(205,14228111444),(206,15369281576),(207,534855081420070523736198488119),(209,126452293746774),(211,4685981957011966451797),(213,100064014549046),(214,138546921832534),(215,105561572687936),(217,123153758814294),(219,463918594066161671),(220,117659959001142),(222,8486515702032334323753),(223,100617059360808),(224,96218475716648),(225,127005338427432),(226,100616522227752),(227,127005875298344),(228,1008906928892149801),(230,633893310087629333880734736477),(231,3837386691425358962720),(232,954831297166606400),(233,596759038729724023150615363766),(235,125352782102614),(236,55531847458841),(237,4612194985665198686249),(238,1085491219683508288),(239,8322211925),(240,572024229395554336),(241,9335115477818054836264),(242,62128917159961),(243,6107619413),(245,633901773564567415396318699560),(246,132506655170733),(247,572025879065714767),(248,1032278),(249,100059853537304),(250,792724804889280552),(251,1044931881714614312),(253,463926289104052231),(254,8855400972984204394513),(255,1044931881580167208),(256,131949851967574),(258,14362312789),(259,4648867771589467684908),(260,8892267504412428337297),(261,16979558487),(265,468429893160804397),(266,14942277077601376845828),(267,14228095063),(268,14363033724),(269,132503634845736),(271,139102583947390),(273,106114751782952),(275,62126769381401),(279,37782510945688110338940960),(280,15091224629177986842649),(281,106114751537192),(282,132504104607784),(283,117656066457664),(284,2576138397908276654106627203776556),(285,132506789388328),(287,128108608659496),(288,106113677393944),(289,7516979264),(290,572025879736803407),(291,132506789404712),(292,7084121750183130882103),(294,1736830),(295,15503646873),(297,132503030849576),(299,1148550411231862937),(301,100064081748033),(302,29017724939481407709364244),(306,4685968447310448222249),(308,131957033582633),(309,1416249785051858071799064684793700401908359192),(310,1040450275608486041),(311,1044961022799544360),(312,2292152471877200747525691607662596),(314,8322285632),(317,100617059221544),(318,117104498630721),(319,534855081420025482789572239401),(320,65289926931155452428738601),(321,4868347822584399107834746442883127),(322,8892375604549931081892),(323,9445881518899704086700),(327,16108011625),(332,118209782268051),(333,123708950888593),(334,689131016531509288),(336,118209782013992),(337,12617810068),(345,1153061708514058335),(346,743162665577021541),(347,4362412049),(352,1253440),(353,12282282134),(357,69827377741886),(359,131956697653353),(361,4685981958111276490793),(365,8486502191785355509910),(373,4685936913316292403225),(374,8389402689),(378,1135012664918409241),(380,38388006967746843095261249),(385,4685981958108659130390),(387,103364026212392),(393,103364361756712),(394,123153624596567),(395,70126183859667699789512744),(398,125906363514920),(400,47834259382294),(403,4612194982366664163396),(404,16175079617),(405,1459212464192790532),(411,100612897775657),(412,9408924972111030304961),(413,2576175536109455283082613892792364),(416,69219305189674169868632270),(421,127558718496901),(423,135252212572200),(425,1107991623890296872),(426,8560320664684242632789),(428,224306412503116),(430,7342272572329074024489),(437,1031448573240705197),(448,76473450493252543580922068),(449,117110270623897),(450,123709756711065),(451,1085497267937902632),(452,572019281995980887),(455,125906699345960),(460,9298113876332685008950),(461,240189082819655376915776192516),(463,14295203927),(464,140752589430929),(465,604182749403052672253066592404),(467,9445818456958974992544),(475,563017027993190445),(481,1139543212379906212),(482,3542202753600629358668),(484,1153061707843379404),(489,1148557009375469783),(490,65289853238766847614845029),(495,2576145825246059550562883025297414),(497,118209782366374),(499,1139528367697559616),(501,9076811514592278274183),(505,73753035317191154599231637),(510,69825498456119),(513,140203907621071),(515,68725986992148),(519,4686036001306939408446),(521,1044961018638213205),(522,50583239294995),(524,8892375574859828232232),(525,9076883578784258359336),(528,1139544857821675684),(535,1112516666679001252),(545,10201243669),(549,52232909922324),(552,69827377872990),(562,37782068160772248602787884),(576,2576175538829759720132764454305838),(581,123709488218265),(585,463924093772226582),(587,15053106176229332672544),(592,8523395679932774555780),(594,8389304345),(595,62126769553453),(607,1108005919353659542),(612,495452588557656105),(613,508966138500735024),(621,1148541614803255489),(630,4169432557562143907857),(634,15436906601),(639,123709488152729),(643,3579060193706555678737),(645,29017724939481407440912404),(654,391843406298685460),(656,1824004580007124998),(660,3320792278522472734741),(669,14295728275),(670,123709488275639),(671,495452590638030889),(672,17114259591),(674,572019281996062790),(676,292764215503224854),(678,4685981958109330333737),(688,3837386693622905561120),(690,309519165554809368008336810004),(693,1040453574210543748),(694,8523409190731657134287),(697,3099395315889713881094),(698,68726255427661),(699,69827377619015),(700,68727060791341),(706,9076811514592278274198),(707,120960776315027),(718,8449622214436684669076),(726,38085258954455229361668140),(728,118207634522244),(741,35738288988177),(756,16845668500),(766,2140029502324100734982),(768,36875927261441581319364686),(797,572010483352526873),(819,4685981958661636341798),(822,14161313940),(836,118211795779737),(839,963886880704430134),(850,14942425702990713929806),(852,72846340952475784269037701),(853,1144038014773264510),(854,216055242866692),(855,218254266122244),(856,12282044551),(858,222652312633348),(861,572025878663061569),(865,1144040764491153513),(874,3350807),(876,1035951623716372582),(879,3252517),(881,3350821),(883,1499222),(884,17046675548),(885,572010484829167648),(886,9335137996365948010660),(888,216057927548972),(890,217707194990636),(892,222105241501740),(894,69823350923296),(899,216060075294796),(903,9003096605238333579428),(906,140754468348077),(908,35738087776288),(910,3318085),(914,3252551),(918,38386973846481628467568681),(920,217709342736460),(922,571992889958408224),(923,46734747738132),(926,391835709717291015),(927,3318097),(933,247720521171632135),(936,563009334029361220),(937,125906363555973),(938,1139534415213011077),(946,69827377856589),(948,1148550411231920273),(952,1157564208629399648),(953,16577233044),(954,77379554463065167384600736),(955,140204578439316),(958,134151425654835),(980,463901001410486280),(1056,572017629976780822),(1059,50583374045204),(1062,8523849820),(1063,10268893316),(1067,990910679573217433),(1071,33853944789827131569438764),(1074,119307280056404),(1075,119307280056406),(1076,140200014921878),(1081,53332018757652),(1100,120960709206169),(1109,69825498669118),(1118,100615582834820),(1119,8389607521),(1120,571992890495352870),(1126,98530332310453589293457414),(1128,16980091054),(1134,31435797989182994966487072),(1136,69827377856604),(1141,68727664943149),(1154,69825095983126),(1158,12953559214),(1165,68725987065881),(1168,122602056810528),(1178,75566940623001156706558099),(1183,1148553160883421371),(1185,67103426606785558450725006),(1187,4362469401),(1188,10805059646),(1189,8389607509),(1202,79167588868105),(1205,2761029),(1206,8523849813),(1215,4612194982366663966756),(1216,972865490711134341),(1219,436896996301938708),(1221,14832099453),(1225,15435898921),(1228,972894631594852505),(1229,572025879736934494),(1230,15235252388),(1231,15235055764),(1240,16845824150),(1245,999899734335553686),(1248,9335151509363249086587),(1260,16106987561),(1271,16107995241),(1276,17593863946245),(1277,134153036513413),(1279,4612172464368527310884),(1296,69827377897573),(1297,22542136057861),(1298,68727060865121),(1300,3173083187703512612868),(1301,1819489987478298665),(1304,999917878962077719),(1306,62126769381408),(1315,1761463),(1317,3837386693623241170985),(1322,572010485097603104),(1328,391851654649405465),(1338,222652782518278),(1356,38387232159441056772317225),(1358,1148550409084174481),(1364,9335151509363249086651),(1375,73752887684684622807072900),(1387,563007134804615245),(1391,468430992672219143),(1396,382828510462550021),(1401,3837386691975785865248),(1407,17181450385),(1410,139101174423716),(1411,563003284902903825),(1413,468429892825489444),(1420,17181450256),(1436,35737148006417),(1443,123709890928846),(1462,972865490711117959),(1464,3689691126247949647876),(1473,8523849825),(1475,12282159236),(1477,14295408774),(1484,563003285842878496),(1486,69827377872958),(1487,391858252256043033),(1511,999917878961823879),(1520,4686035998007800373303),(1522,9076798002144061571207),(1529,999917878961578119),(1536,4362584089),(1537,69823350890521),(1538,572025879736934462),(1545,69823350890544),(1555,83016819294246),(1563,972885831676248197),(1570,10268876934),(1589,35735805804564),(1593,1139534415213011097),(1598,140754602025055),(1614,60480052568102),(1615,990910679573217413),(1616,140203907358880),(1621,75566940623003356736667826),(1623,47833453633555),(1629,391843405828882440),(1630,139103322218702),(1635,47832447107091),(1637,972895727750684819),(1638,423386197419933721),(1647,30829305680793252013326340),(1651,1475820599486753849348),(1656,4058752127205888040982),(1682,13745371881480),(1689,508966138500735047),(1691,572008833883758630),(1695,38387232159450402621153321),(1702,35738289045529),(1703,16577429668),(1707,8523849836),(1710,68725986951193),(1711,88255422209552704338198532),(1722,423386199433338905),(1732,391843405828792327),(1736,1819524072808636460),(1767,572025877991931983),(1772,68727664844845),(1788,8389492795),(1796,88255422205017766615908356),(1815,35737148137504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x4340838b8b0279 0x56412084b505b6 0x1e43d0843300fa 0x193c3f580130092) (w 0x112009c2af008a 0x4d2009c0130492 0x3c01281f5009e 0xa4c1778335043a)) (q (w 0x19b4154812b1332 0x188406b84390546 0x1260ce80450c9e 0x46400987ed0f36) (w 0x1144c588988027 0x34fc008404f8fd6 0x262c273408f85ee 0xd841e0817d0972))) (q (q (w 0x10e406b859d070a 0x984609409f808a 0x27c4ec808f0143 0x1f5c02280790fda) (w 0x4e3cd8013009e 0x13e25c84af025d 0x1462009c1190025 0x188411f8073010e)) (q (w 0x21e0ce80450c9e 0x353c0fa82231219 0x23e5f28bf3179e 0x12404fc0270fd9) (w 0x9a024c045000e 0x112058c045000e 0xcd401940c385da 0x15c0be8131109e)))) (q (q (q (w 0xc43d48269031a 0x10e406b864f0a3e 0x1c3eb87f304c2 0x250c14d4031808a) (w 0x24fc15b87830112 0x1fc431285bb02fa 0x1f5c25b82570062 0x16741b080070fee)) (q (w 0x1fb41c280d70872 0x1e6c02480130162 0x243411680d48027 0x544119817f0632) (w 0xc6006879f08ea 0x1d41d7817f0411 0x53c0ff81c11aba 0x11411a834b03ee))) (q (q (w 0x67411d82850226 0xcc31d87d68067 0x1fac0f887ed0132 0x1202024c7f3055e) (w 0x18cc3f68d5702ee 0x30144cd82fb05fa 0x5643eb4075808a 0x193c3f687f10c76)) (q (w 0x171c03a87eb008a 0xaa2024c1f10092 0x4a03ac29501a2 0x56c05740498092) (w 0x1143f6809981ce 0x34606187d68163 0x1fcc3fb83390065 0x2c420882af01a2))))) (q (q (q (q (w 0x1df2019c0130092 0x6a465d82bd017a 0x8d40ff81f700ae 0x39c0ce86210476) (w 0xce01987ec8163 0x47c05f8d890071 0x59c0f28987018a 0x4c024803981ce)) (q (w 0x7c2019c7ed0066 0x1f43eb40499806 0xabc3f980490fd6 0x339a03ec0130066) (w 0x362435a86f91672 0x27e438c8549017e 0x1f5c0b28c6b023e 0x1f43f980e70162))) (q (q (w 0x23c2d8407d8026 0x5640c184b505b6 0x10cc00e8c030fae 0x193c3f581f107ca) (w 0x23e2e38045033a 0x55418c4005800a 0x1cc043826f06fa 0x1943f884f7047e)) (q (w 0x67432787d70306 0x23c02280050b8e 0x1a0c111813a80cb 0xa8c2f48773121a) (w 0x147408f80bd00ae 0x1a5c1d0878302c6 0x1ce07387f70fae 0x1f4047800500ca)))) (q (q (q (w 0x160ce80130066 0xce0f8854d0fe1 0x2332024c0490025 0xf846638caf0642) (w 0x19607387250d5e 0x27e439e8e2f0dea 0x12203ec5490e32 0x10e00280130086)) (q (w 0x1fb2024c36910bd 0x18cc1f781dd117e 0x1fac0f880450fe6 0xb6c2f98c26810f) (w 0x166c25a81830a56 0x1fb421987f10362 0x21c2ab87d700f2 0xaf439180e2811f))) (q (q (w 0x15c42bb85f30de2 0xbf46ab852f0a56 0x6c4602859b05f6 0x21c04785571016) (w 0x3a043c1f1008a 0x2d1c1a0858707d6 0x1fb4219856d003a 0x21c1f2862b00f2)) (q (w 0x4c00280430fd6 0x52c65d401d83e2 0x2d1a043c0e700f3 0x259409680190112) (w 0x13c03c869f00ae 0x1f5c3f880af0fda 0xbac02280e70fe6 0x15e2b78764809f)))))) (q (q (q (q (q (w 0x16c02f80650e62 0x9140738905010e 0x10c0028045009e 0x3332027c013003a) (w 0x1fc40d88cf118fa 0x1f5c19c86951326 0x39c20887f30fee 0x4c00e8043000a)) (q (w 0xe400e405f809e 0x2b2032c05f0026 0xaf42cf85ef11d6 0x155c07381b119e2) (w 0xa1c197836a80f3 0x189434b84bb0792 0x13dc3f687d70fee 0x10c03280790fe2))) (q (q (w 0x13c0228013003a 0xe82002c00500be 0xe0c3cd40138d2e 0x215a00ec19d0f8a) (w 0x10e3cb81ab1316 0xf940228797086a 0xa43cd404f8fd6 0x13e00287eb009e)) (q (w 0x1ba202fc0050f89 0x22f4016845d10d2 0x19614880450ea6 0x1fdc6c886a5045d) (w 0x38bc0e78103061a 0x1fc44c980eb10d2 0x1c3eb8753117a 0x1e6c02282910016)))) (q (q (q (w 0x1402f87ed003a 0x21940324005809e 0x143cd84cd07de 0xe6c2b2400580be) (w 0x246c0f28a230e7a 0x1ac4035401d82ce 0x71401f404f838a 0x25c3108075001e)) (q (w 0x1faa01fc19d0522 0x1f5c17687ed0a7a 0x19602285c7013a 0x1fac3f8812903e1) (w 0x17c03287f30016 0x100c5a3876880cb 0x288c3c1813f0fee 0x30c39e87ed056e))) (q (q (w 0xfc07582270fe6 0x171c04e87d680eb 0x11400e803e810f 0x22603a80870fe6) (w 0xb0c3c481a909d9 0x1a8404b8b8715fe 0xfc148864f0fba 0x1d404387f3008a)) (q (w 0x1402f80650112 0x2e1c4dd408f8ce6 0x58c1de8059121a 0x25c39d81830462) (w 0x1c1c3988359092a 0x1f5c1c48c051336 0x91402b808f0fe2 0x22401f82910016))))) (q (q (q (q (w 0x11403a80870fe6 0x11602f8065000a 0x18c0b08965023d 0x1fb43fb80930026) (w 0x1d404480450fae 0x17c01f82910016 0xfc4c98065000a 0x1e72002c05f0016)) (q (w 0x11c00780cd10e6 0xb9405e802f04a6 0x26744cf832511a2 0x142bf86ed070e) (w 0x10c2017c23b033a 0xaa41f986111242 0x14c10d816d0526 0x1884012810103fe))) (q (q (w 0x674217841b08ea 0xc5a01fc0050476 0xfc022c00f00e2 0x1884095842f0836) (w 0xfe11d819d000a 0xfc3ce80a706a9 0x1fd411d819d000a 0x212017c7eb005e)) (q (w 0x704210403f82da 0x940ff806b0e2a 0x1ac0e188d0808f 0x3c02280710626) (w 0x1fca023c12b008e 0xbdc455803f807e 0x7c400287e90f8a 0x9fc165402f805e)))) (q (q (q (w 0x1b54395405385ee 0xa3456f834301de 0x230415f85a50a46 0xbdc0d882651532) (w 0x17e554820e80b3 0x1664c9805903e1 0x1fc42bf86210e1e 0x1962bf86210e1e)) (q (w 0x17a02cc0590fe1 0x6141c085b311a2 0x15fc03281a100b2 0x1f1400286210056) (w 0x1fa2017c7eb005e 0x22ac01f8059800a 0x1f140f8802f05ee 0x2342017c79b0582))) (q (q (w 0x1144ce80250832 0x4ac11d83c30dda 0x862012c19d0c42 0xfe208800517c2) (w 0x18cc0f38dcf0c01 0x6e407f839907b2 0x1427d803f0f8e 0x87c015403f8822)) (q (w 0xbc0028411007e 0x1f9c12481de8057 0x1400480070fb2 0xac0f9802f0f36) (w 0x137c24c80488057 0x162017c1e109b2 0xae3e2802b002e 0x14310806d0545))))))) (q (q (q (q (q (q (w 0x32f41e081ea807f 0x1e84022c6990096 0x1fd43f9802b004a 0x1fb421b8280804b) (w 0xac02c81df0fd6 0x10dc08e4049804a 0x1243ee801b0097 0x1fd401580070fd6)) (q (w 0x6e3cd805903be 0xec21b82810fc5 0x6c40b87a7101a 0x77c3fa802b004a) (w 0x12c40d401b80b2 0x1dc40ef87eb011a 0xf4c3d540258056 0x1401287a1016a))) (q (q (w 0x6c02c87f50056 0x1640ef801b0402 0x8ec0ce84128037 0x2132012c0590036) (w 0x17e3d5804981b6 0x13fa032c02b0fd9 0x11ec32b85eb06ba 0xedc135406b8a9e)) (q (w 0x9942d385a51182 0x1aac0b4863305ee 0x1b60d88009028e 0x1940358005000e) (w 0x1e6c02c801b004a 0x23444e0401b8fe6 0x6142cc85b30cf6 0x14310857f0702)))) (q (q (q (w 0x12e34c804a804b 0x16cc107406b8fea 0x1d600281ed03a6 0x13403a806b0f49) (w 0x77c2bf86990fd6 0xbdc008404d8fea 0x15ac0d286a880d7 0x10dc07e84b5097e)) (q (w 0x1d631581490ab2 0x6c032806b0099 0x1d40d1408580b2 0x1640a3801b010a) (w 0x1d43f0408580ca 0x194003801b010a 0x1aac4b6804c80eb 0x16403a80050012))) (q (q (w 0x17a03ac01b00ca 0x1d43d285590282 0x6c02c8005009a 0x198401f404d80ca) (w 0x6740f1823f008e 0x2e4250403f8c42 0x13dc07e84b50b0a 0x11e136862b086e)) (q (w 0x1940a3880d086e 0x6c41280590f4e 0x1ac3fa405f809a 0x1f8c0a3820100be) (w 0x19402687a7000e 0x6b200dc0590036 0x11400d84111806 0x300c00d404580ca))))) (q (q (q (q (w 0x14209819a809b 0x114026823b033a 0x17d412e87e8808b 0x34dc15f88c10156) (w 0x13ec132854f0b4a 0xbdc208802b000a 0x943fa405f8362 0x7c402f82f70fe2)) (q (w 0x12940cd40258822 0x6c0228025000a 0x14040401b809a 0x6c022c065004b) (w 0x1f5c01d87f48037 0x6c02fc065009b 0x18cc4a580588037 0x9420881f10036))) (q (q (w 0x203200dc7f300ca 0x6c3e24025828e 0x17c439b83c48037 0x1324295844b0722) (w 0x2ac2ab859b05a6 0x1ffa035c1b10606 0x19421b85c70506 0x61c01f80050036)) (q (w 0x1fd403280050f3a 0x1f5c433819e80eb 0x19401d84110f36 0x6c2e387f5051e) (w 0xaaa040c7f10056 0x70c46088d10512 0x5142cc85390352 0xfcc01f83250f32)))) (q (q (q (w 0x13dc315823f04de 0x67400286210102 0x1d403287f50076 0x5f43ba848a807f) (w 0x1c21b86a309fe 0x171c32780650ce6 0xfe01f879b0036 0x199c25381b50471)) (q (w 0x17c00d859b05ee 0x104400d85c7051e 0x17c252805880bf 0x1f5a02fc7f1007e) (w 0xfc02f81911806 0xfe00d85c7000a 0xfc00d84110065 0x209c01d87e08067))) (q (q (w 0x20401981d100d6 0xac00284fb0aae 0x19401f84110036 0x1e6c43380468067) (w 0xcc03284110056 0xbdc6a640338fea 0xfc019801b04c2 0x96412886f88067)) (q (w 0xac01982748077 0x6c050803e8067 0xb2c2d0850a808f 0x3245b8405f973a) (w 0x17a032c41507f6 0x1044015844300ae 0x1fa402387d7000e 0x17e00d8033000a)))))) (q (q (q (q (q (w 0x11ec02b874b00c9 0x1c3cd805f018e 0x1427d87e90fae 0xfc0198557008e) (w 0x7c400dc0450036 0x240a3881a8067 0x6c0cd802b0066 0x34c048401b800a)) (q (w 0xce00487aa8057 0x1f1201fc0090d55 0xac250401b8036 0x311411d804e8057) (w 0x67400288010f3a 0x1faa022c01b063a 0x6fc02281df07c6 0xe3c14887f511a2))) (q (q (w 0x6fc16240478036 0x1bb4468860500af 0x1440088030476 0x6c1c7819d0522) (w 0x15e02b88d080bf 0xa4408d80dd058d 0x6c075831d017a 0x1ae00d862f00cb)) (q (w 0x18140324075808e 0x20343fa823b0dda 0x11c02f81df00ea 0x4ac0074047833a) (w 0x6c0ce86210ea6 0x14426803280bf 0x11ec00d82a100be 0xca032c047008a)))) (q (q (q (w 0x150c375804f00be 0x140a380030fda 0xce3f5801b033a 0x6c075804500ca) (w 0x7bc37e8050808b 0x2134188847d08d2 0x3ac27d819b0c66 0x2c00287ff0ff2)) (q (w 0x114023806b0036 0x144252804480a3 0x6fc0fb4045808e 0x8ec023c235121a) (w 0x67400288010fb2 0x146022801b071e 0xa441a980570fc9 0x15e022801b071e))) (q (q (w 0x18bc3fa8b050fb5 0x67400d81df00ae 0x1e6202bc051008a 0xa841a9805f094a) (w 0x11400d838f0c5e 0x1e62032c05700a2 0x1f9a035c01b013a 0x1ac0b380090dd6)) (q (w 0x13c02f8051000a 0x11c3ee80650fb6 0x6c0ce838f0476 0x294423404f808a) (w 0x140278817101a 0x193c00d831d017a 0x13e032805100ae 0x1411d804702d1))))) (q (q (q (q (w 0x11400d838f033a 0x13c012804f00ca 0x6a012c05100ca 0x22f413d4045948e) (w 0x1e72023c01b0ea6 0x23440df8047012a 0x3ac18e80bd071e 0xbe2023c0050036)) (q (w 0x1143fc819b0a96 0x200c00d800b0ffe 0x11e0028025008e 0x13e02380450409) (w 0x2f4005840700f5 0x114028c01b063a 0x15e023804f004a 0x21343c381cd08a1))) (q (q (w 0x1a8c08981fd0b36 0xcc0a386d9007e 0x171c00580050012 0x6c0758305004a) (w 0x13c3278047008a 0x18bc1a7403380ae 0xfc46882f4807f 0xd4c02f87990fb2)) (q (w 0xe3c002862f0542 0xf9a01fc0330036 0x67400d8005160a 0xb0a022c03f0066) (w 0x88c0df81f50046 0x67400287d9121a 0xcc00d831d071e 0x1fd402880248047)))) (q (q (q (w 0x1fc011803f008a 0x6a011c023007e 0x2382012c023066e 0xa400d402f805e) (w 0xf7406f40338f36 0x148410a86b508d6 0x16c704403f8e3a 0x28ac37a803f0dbe)) (q (w 0x16401184fb04aa 0xbcc1f181a90622 0x16457487350522 0x8c2a7801b01d6) (w 0x6c075830c807f 0x1fc43f68033007e 0xce037801b0016 0x97c0de81810f05))) (q (q (w 0xc4400d80230016 0xce019801b01d6 0xbe319846d005d 0x6c00580771051) (w 0x24002819b0046 0xce01987ea8017 0xc717802f0391 0x8c00d80eb09f6)) (q (w 0x51c019805903be 0x14005803300b2 0x163eb80250066 0x162005c6e70035) (w 0x2c011801b0116 0x30dc55f4005800a 0x35c344843501fa 0x1e6400283e50c46)))))))) (q (q (q (q (q (q (q (w 0x2e12d87d90fb6 0x1f5c005863b0f89 0x27ec007400b8fda 0x15200dc6230a76) (w 0x291c00540238c46 0x18bc033400b8fd6 0xbe00287ee804b 0x2372019c25b0fd9)) (q (w 0xcc3eb403f88d6 0xff44034033948e 0xa9a022c0330fb6 0x6fc0e288d1188a) (w 0xbb43fa861d0586 0x11e3cf80fb0522 0xfc0b5849f0e59 0x295440480470aaa))) (q (q (w 0x764002880701d6 0x202440380450f92 0x1400580330fb6 0x8d434d831a8017) (w 0xc1c007403385d2 0x11629d803f9716 0x13cc2a28af307bd 0x1a424a80b6808f)) (q (w 0xd402387f10176 0x143f787f313de 0x14ec3f981e5007e 0x59c3fa82e90066) (w 0x1fa4005811907ca 0x462019c7ed1706 0xcc002800b007a 0x46400540338fda)))) (q (q (q (w 0x1fb40858033002e 0x82c3fa400b8fd6 0x1f5a019c00b002f 0xce00580330d76) (w 0x1f9201ac39f0015 0x2e0c01a403f8002 0xd410b800a806b 0x46404c80a8808f)) (q (w 0x13e019800b008e 0xc1402081a70f39 0x1ff2020c005000e 0x1fa2028c0051aea) (w 0x14624e8051034e 0x1ff43e682cf0005 0x171c0288a21000a 0xcc01a80470082))) (q (q (w 0x2e3f6800b009e 0x2a019c3210689 0x133420740358096 0x11e25287fc8083) (w 0x213a027c53d0015 0x146099813900e2 0xe9a02ac54f1a7d 0x15e34c87eb1292)) (q (w 0x15c4068c730f4d 0xbdc020800a80af 0xbdc02b87f50022 0x28c3cb40418016) (w 0x1fd43f58c730eaa 0xf94219804280af 0x262c01640438f92 0x10c027879f0872))))) (q (q (q (q (w 0xb6005804100ae 0x332c09b89810539 0x10621b817d01fa 0x13e3cd80438016) (w 0x172c3c784b50055 0x10dc140804b104a 0x13c3cd82f70016 0x1f42015c7eb0fea)) (q (w 0xac3cd80350052 0x1faa015c7f50fd6 0x14c00840358086 0x1f12021c02b05ee) (w 0x2c21b80430052 0x1b40084043806a 0xac182800b05ee 0xb402187f9006a))) (q (q (w 0x32742d284648023 0x93c161880b0352 0x1cd437e80fb0aea 0x1fe4008868f01d6) (w 0x133401a8dd90086 0x18cc016802f0016 0xb402440118056 0x1e6c16080110056)) (q (w 0x32aa015cc030023 0x42414c89b1038e 0xa844fd800f07da 0x1430e82910c5e) (w 0xd604d87c6805b 0xa44016811107c5 0xac3fa87c5005b 0x12629e87e88087)))) (q (q (q (w 0x6201ac7f5006a 0x54c3c18a290166 0x44c221816f0236 0x1f1407584b515d2) (w 0x10c3fa8699006a 0x6601580110016 0x129400580490f89 0x4600c802b0022)) (q (w 0x6600583290fad 0xb12008c7eb0022 0xa44015c62d038e 0x4600887f2806b) (w 0x15b45c583a3193d 0x188c25a80bb0ad6 0x142021c43307ca 0x1260be843901ae))) (q (q (w 0x11a4127833b0db1 0x1fa2025c84d08fa 0x1e6c00581470092 0x91c067404f8022) (w 0xafc530852702f2 0x6e407382f71082 0x38453a40518822 0xbcc6c8801500ba)) (q (w 0x37646008165128e 0x5601780110c66 0x1bfc53a805d04cd 0xbcc10986f10df2) (w 0xbc008830d0622 0x3ac2b081fb09e6 0xd40bc802f0a8e 0x54008841100a2)))))) (q (q (q (q (q (w 0x10442668236802b 0x13c00a801880a3 0x6600b8010802b 0x2db4099812502e9) (w 0x10e406b817d0272 0x55a027c0050c46 0x13c3cd405380aa 0x14c008404f8016)) (q (w 0x3ac37e804a80a7 0x13c3ce80530d1e 0x2c0a38411099a 0x155400c86331bb2) (w 0x66008802f002a 0x59439e8a23027d 0x4600880150032 0x1fcc00881170015))) (q (q (w 0x1fac02080a10023 0x563e2879b0016 0x1e6c00a80290fd5 0x663e28c03002b) (w 0x4451a802d0fe9 0x11a014c01901d6 0x445108005004a 0x28d40148019002a)) (q (w 0x1fac00c80eb0022 0x42005c00b009a 0x2c008c02f1442 0x112005c011002e) (w 0x2c0f8401186a6 0x9343fa8001002b 0x1243cd40178016 0x66c00b82ed0fda)))) (q (q (q (w 0xbc2a380150006 0x84c2fe40178016 0x251c63585610e32 0x6dc2a384f302ca) (w 0xbc00b87c501ce 0x1ddc49a4019802a 0x1fda007cb8b001e 0x188c00740258016)) (q (w 0x714162400f8c52 0x94314800f801e 0x147c27c83050046 0xa600280190522) (w 0x204401684a5105d 0x66c00486c30006 0x6428f80170052 0x3a001c0050016))) (q (q (w 0x3e31482910046 0x1fb43cd80490011 0x5400087f505da 0x107200bc0250012) (w 0x3cc24a8ccd01ea 0x2e7a00cc0e7048e 0x1c8c15e85f50066 0x2fc01b86ad19be)) (q (w 0x31ac08f854913f2 0x5400180e702ca 0x2200bc7c5002e 0x2c27c8829001e) (w 0xc182802b000a 0x357a001c0170522 0x27e439885290dbe 0x5c458384930a3a))))) (q (q (q (q (w 0x1f5a00bc4f301ce 0x5c3f840238006 0x2e6400c8b1909ea 0x58408c87ef0f8a) (w 0x8c34a8ca10fea 0x9400687eb0002 0x2c00287f30336 0x1451287de802f)) (q (w 0x66c00187db007e 0x2c012800d002e 0x1fd400380308033 0xe43e640078002) (w 0x7c0c94029800a 0xc9c2bc89ff0dc6 0x15a40b38475092e 0x1fd400380290aa2))) (q (q (w 0x9400c80150002 0x1e00580170336 0x1fb200bc0030486 0x1440bd4019800e) (w 0x2c2c01b8572803f 0x47c08d89ff12fe 0x1e0c0398163031a 0x15a42a8811901ce)) (q (w 0xc0098015005e 0x6400f87c50016 0x5c00380030046 0x1d42001c025001a) (w 0x150400840078ad2 0x18a401a84f9001e 0x14012819b0006 0xfbc00440038016)))) (q (q (q (w 0x2032001c0250006 0x1fd4006800101da 0x2c0cd4001804a 0x3c04f8000801f) (w 0x95c3f940018232 0x3c3cd80250002 0x39c0b9807c8003 0x460028003007a)) (q (w 0x2a7448682b31235 0x141c3eb87830d2a 0x2c00181f10022 0x1f1404e80268023) (w 0x340ca87f50022 0x1fb43f980250002 0x2d1c3b487828003 0x1fcc1218403056e))) (q (q (w 0xc0128001099a 0x52000c00b0336 0xa008c7ed04fa 0x440cd40158aae) (w 0xf543fa40118016 0x1e6c0ca80d70872 0x400a806f0fde 0x3c002800b0022)) (q (w 0x4601e81b2801f 0x5e0058003000a 0x3c00182270001 0x2c00281d6801f) (w 0x1cfc06585d08033 0x944131803b0b5a 0xc0058569002a 0x8e0078082803f))))))) (q (q (q (q (w 0x288c0f2873d04e1 0x418a8167130e 0x8c00b84110372 0x4401140278006) (w 0x4600180050016 0xba43fb85410035 0xa44008803f0fea 0x2c0cd800f004e)) (q (w 0x400e88128037 0xc0028023002e 0xc0308d24804f 0x81c6998a608053) (w 0x5412c8251003e 0x2c0008569001e 0x25ac195401f8006 0x175c0608ad7077a))) (q (q (w 0xa4003801f0996 0xe403c8df9000f 0x5400780270ad2 0x5c073801b0002) (w 0x9e00580030046 0x4013801d0f95 0xc01180170036 0x2e2c15a82a8802f)) (q (w 0x400e8022804f 0x1504013401d8006 0x5400e881b1026 0x6c0cd86230002) (w 0x1400880170522 0x3c13a40058016 0x2b2008c005099a 0x167c0c7833d1462)))) (q (q (q (w 0x20a40d8853f1496 0x204421984b50086 0x66c0078001002a 0xc0058019000a) (w 0x1e1c01084da802f 0x92c13183af063e 0x65c2cc81db0ba2 0x60c00b800d0d2e)) (q (w 0x6bc00c81ab0ad2 0x140078001002a 0x3600580030022 0x1a00bc00f0fad) (w 0x3c3ea80e700f2 0x8c6fc8005099a 0xbc2b4800d002a 0x2c00180110002))) (q (q (w 0x65c2cc81da800f 0x1c3e28079003e 0xbc2b48df9002e 0x8c00284cd001e) (w 0xc00680110002 0xa43c140018016 0x5c012801300c6 0x414880050046)) (w 0x24012400187de 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  intro h14 h15 h26 h28 h30 h36 h44 h58 h59 h60 h64 h79 h92 h95 h100 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u90 := (R (R (R Z4038 u26 26) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4120,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1044 21),Z2158,(R u121 Z2934 121)⟩,⟨(R (R Z298 u69 69) u78 78),Z1225,Z2358,Z3258⟩,⟨Z547,(R Z1577 u15 15),Z2551,Z3550⟩,⟨(R u79 Z812 79),(R u101 Z1939 101),Z2791,Z3903⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4146,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),Z2198,(R u121 (R u90 Z2981 90) 121)⟩,⟨Z402,(R u90 Z1331 90),Z2394,(R Z3311 u124 124)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R Z1657 u92 92) u95 95),Z2604,Z3642⟩,⟨(R u90 Z927 90),(R u101 Z1987 101),Z2814,Z3931⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1159 85),(R (R Z2275 u100 100) u124 124),(R u121 Z3132 121)⟩,⟨Z463,Z1381,(R u79 Z2424 79),Z3353⟩,⟨(R u79 Z660 79),Z1785,Z2646,Z3696⟩,⟨Z968,Z2045,Z2852,Z4033⟩⟩,⟨⟨Z158,Z1200,Z2332,Z3199⟩,⟨Z516,(R u90 Z1527 90),Z2467,Z3495⟩,⟨Z777,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2697 u100 100) u124 124),Z3818⟩,⟨Z1001,(R u57 Z2080 57),Z2907,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4125,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1060 85),Z2166,(R u121 Z2938 121)⟩,⟨(R u79 Z335 79),Z1235,Z2369,(R Z3262 u95 95)⟩,⟨Z554,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R Z2563 u58 58) u178 178),Z3561⟩,⟨Z823,Z1958,Z2795,Z3909⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4153,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1111 85),Z2218,(R u121 Z3038 121)⟩,⟨Z406,(R (R u90 Z1338 90) u92 92),(R Z2408 u15 15),Z3317⟩,⟨Z604,Z1732,(R (R Z2615 u59 59) u179 179),Z3649⟩,⟨Z936,(R u101 Z1998 101),(R Z2829 u53 53),Z3938⟩⟩,⟨⟨(R u65 Z118 65),(R Z1180 u95 95),(R u37 Z2284 37),(R u121 Z3144 121)⟩,⟨Z474,(R Z1391 u92 92),(R u79 Z2428 79),Z3385⟩,⟨(R u14 Z678 14),Z1809,Z2651,Z3756⟩,⟨Z972,Z2052,Z2862,Z4055⟩⟩,⟨⟨Z173,Z1206,(R u14 Z2339 14),Z3206⟩,⟨Z528,(R u90 Z1539 90),Z2484,Z3501⟩,⟨(R u14 Z791 14),(R u37 Z1908 37),Z2764,Z3824⟩,⟨(R (R Z1015 u28 28) u148 148),(R u121 Z2100 121),Z2911,(R (R Z4103 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,Z1076,Z2170,(R u121 Z2942 121)⟩,⟨(R Z349 u69 69),(R u121 (R u90 Z1265 90) 121),(R Z2379 u78 78),Z3294⟩,⟨Z558,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2586,Z3610⟩,⟨Z899,(R u37 Z1969 37),(R Z2801 u117 117),Z3916⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1131 21),Z2222,Z3105⟩,⟨(R u1 Z420 1),Z1352,Z2413,Z3322⟩,⟨Z613,Z1756,Z2630,Z3665⟩,⟨Z945,Z2019,Z2838,(R (R Z4022 u36 36) u100 100)⟩⟩,⟨⟨(R u65 Z129 65),Z1189,(R u37 Z2296 37),Z3166⟩,⟨(R u90 Z495 90),(R u21 Z1458 21),Z2439,Z3427⟩,⟨(R (R (R u14 Z695 14) u30 30) u142 142),(R (R Z1814 u97 97) u100 100),(R u60 Z2658 60),Z3769⟩,⟨Z982,(R Z2060 u100 100),(R (R Z2880 u64 64) u184 184),Z4061⟩⟩,⟨⟨Z181,Z1216,Z2343,Z3210⟩,⟨(R Z538 u15 15),Z1554,Z2488,Z3517⟩,⟨Z795,(R u37 Z1913 37),Z2768,Z3866⟩,⟨Z1028,Z2124,(R u57 Z2926 57),(R (R Z4107 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4139,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1102 u30 30) u150 150),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2977 121)⟩,⟨(R Z376 u136 136),(R u121 Z1277 121),Z2385,Z3304⟩,⟨(R (R Z587 u44 44) u140 140),(R (R Z1653 u92 92) u95 95),Z2591,Z3633⟩,⟨Z922,(R u37 Z1974 37),Z2806,Z3925⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1144 21),Z2262,(R u57 Z3117 57)⟩,⟨(R u65 Z447 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u79 Z2417 79),Z3327⟩,⟨(R Z617 u92 92),(R (R Z1761 u97 97) u100 100),Z2642,Z3689⟩,⟨(R Z957 u17 17),Z2031,Z2842,Z4026⟩⟩,⟨⟨Z146,Z1195,(R u101 Z2322 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u90 Z505 90),(R u85 Z1482 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3470⟩,⟨(R (R u79 Z771 79) u95 95),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2674,Z3811⟩,⟨Z989,(R u57 Z2067 57),Z2888,Z4068⟩⟩,⟨⟨(R Z191 u100 100),Z1220,(R u14 Z2347 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z543 79),Z1562,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3524⟩,⟨(R u79 Z808 79),(R u101 Z1935 101),(R Z2776 u53 53),Z3872⟩,⟨Z1038,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2930 121),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4122,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1046 21),Z2161,(R u121 Z2935 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1226,Z2361,(R Z3259 u95 95)⟩,⟨Z548,(R Z1579 u15 15),Z2553,Z3551⟩,⟨(R u79 Z813 79),(R u101 Z1940 101),Z2792,(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4147,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),Z2202,(R u121 (R u90 Z2982 90) 121)⟩,⟨Z403,(R (R u90 Z1335 90) u92 92),Z2399,(R Z3312 u124 124)⟩,⟨Z592,(R Z1658 u92 92),Z2606,Z3644⟩,⟨Z928,(R u101 Z1995 101),Z2815,Z3932⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1167 85),Z2276,(R u121 Z3137 121)⟩,⟨(R u14 Z466 14),(R (R Z1388 u92 92) u95 95),Z2425,Z3359⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1787 u33 33) u36 36),Z2647,Z3697⟩,⟨Z969,Z2046,(R Z2855 u117 117),Z4050⟩⟩,⟨⟨(R Z163 u36 36),Z1201,(R u14 Z2333 14),Z3200⟩,⟨Z520,Z1530,Z2478,Z3496⟩,⟨(R u14 Z788 14),Z1905,(R (R Z2698 u100 100) u124 124),Z3820⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2086 u33 33),Z2908,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1062 85),Z2167,(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),(R u57 Z1248 57),Z2372,(R Z3263 u95 95)⟩,⟨(R u79 Z555 79),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3606⟩,⟨(R Z829 u78 78),(R u37 Z1959 37),Z2796,Z3910⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4163,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),Z2219,(R u121 Z3039 121)⟩,⟨(R u1 Z408 1),(R u90 Z1339 90),Z2409,Z3318⟩,⟨Z606,(R (R Z1734 u33 33) u36 36),(R (R Z2616 u59 59) u179 179),Z3651⟩,⟨Z941,(R u101 Z2000 101),(R Z2830 u53 53),Z3939⟩⟩,⟨⟨(R u65 Z126 65),Z1182,(R u37 Z2287 37),(R u121 Z3150 121)⟩,⟨(R u14 Z477 14),(R (R Z1392 u92 92) u95 95),Z2429,Z3422⟩,⟨(R u14 Z684 14),Z1810,(R u60 Z2652 60),Z3757⟩,⟨Z979,Z2057,Z2863,Z4056⟩⟩,⟨⟨Z175,Z1213,Z2340,Z3207⟩,⟨Z532,Z1541,Z2485,Z3503⟩,⟨(R u14 Z792 14),(R u37 Z1910 37),Z2765,Z3825⟩,⟨Z1016,(R u121 Z2102 121),(R u57 Z2923 57),(R (R Z4104 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4133,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1077 21),Z2183,(R u121 Z2943 121)⟩,⟨Z353,(R u121 (R u90 Z1268 90) 121),(R Z2381 u78 78),Z3298⟩,⟨Z565,Z1646,Z2588,Z3612⟩,⟨(R (R Z904 u17 17) u26 26),(R u37 Z1970 37),(R Z2802 u117 117),Z3917⟩⟩,⟨⟨Z87,(R u21 Z1133 21),Z2250,(R u57 Z3106 57)⟩,⟨(R u1 Z421 1),Z1353,Z2414,Z3323⟩,⟨(R Z614 u92 92),Z1757,Z2632,Z3666⟩,⟨Z946,Z2020,Z2839,Z4023⟩⟩,⟨⟨(R u65 Z130 65),Z1191,(R Z2299 u173 173),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u90 Z499 90),(R u21 Z1462 21),Z2444,Z3428⟩,⟨(R u79 Z751 79),(R u37 Z1873 37),Z2660,Z3773⟩,⟨(R Z983 u81 81),(R Z2062 u100 100),(R (R Z2881 u64 64) u184 184),Z4063⟩⟩,⟨⟨Z184,Z1217,(R u14 Z2344 14),Z3211⟩,⟨(R u79 Z539 79),Z1557,(R u57 Z2490 57),Z3519⟩,⟨Z796,(R u101 Z1932 101),Z2769,Z3867⟩,⟨Z1031,Z2135,(R u57 Z2927 57),(R (R Z4110 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1103 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2978 121)⟩,⟨(R Z377 u136 136),(R u121 Z1280 121),Z2387,Z3305⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1654 u92 92) u95 95),Z2592,Z3635⟩,⟨(R u90 Z923 90),(R Z1983 u167 167),Z2811,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1145 21),(R (R Z2270 u100 100) u124 124),(R u57 Z3118 57)⟩,⟨Z455,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u79 Z2418 79),Z3328⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1762 u97 97) u100 100),Z2643,Z3690⟩,⟨(R Z959 u17 17),(R Z2032 u36 36),Z2849,Z4027⟩⟩,⟨⟨Z149,Z1196,Z2325,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z507 u78 78),(R u85 Z1490 85),(R (R Z2459 u64 64) u176 176),Z3488⟩,⟨(R (R u79 Z774 79) u95 95),(R u101 Z1889 101),Z2677,Z3813⟩,⟨Z990,(R u57 Z2070 57),Z2889,Z4069⟩⟩,⟨⟨(R Z270 u5 5),Z1221,(R u14 Z2348 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z544 79),Z1566,Z2541,Z3525⟩,⟨(R u79 Z809 79),(R u101 Z1936 101),(R Z2777 u53 53),Z3895⟩,⟨(R Z1039 u92 92),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z2931 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4123,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1050 21),Z2164,(R u121 Z2936 121)⟩,⟨(R u79 Z331 79),Z1228,Z2366,(R Z3260 u95 95)⟩,⟨(R u79 Z550 79),Z1606,Z2560,Z3557⟩,⟨Z820,(R u101 Z1941 101),Z2793,Z3907⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4150,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1109 85),Z2203,(R u121 Z3036 121)⟩,⟨Z404,(R (R u90 Z1336 90) u92 92),(R Z2404 u15 15),(R Z3315 u124 124)⟩,⟨Z596,Z1712,Z2610,Z3645⟩,⟨(R u90 Z929 90),(R u101 Z1996 101),Z2823,Z3933⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1168 85),(R u37 Z2278 37),(R u121 Z3138 121)⟩,⟨(R u14 Z470 14),(R (R Z1389 u92 92) u95 95),(R u79 Z2426 79),Z3378⟩,⟨(R u14 Z672 14),(R (R Z1788 u33 33) u36 36),Z2648,Z3752⟩,⟨Z970,Z2047,(R Z2858 u117 117),(R (R Z4053 u36 36) u100 100)⟩⟩,⟨⟨(R Z164 u36 36),Z1202,Z2335,Z3204⟩,⟨Z521,(R u90 Z1533 90),Z2482,Z3498⟩,⟨(R u14 Z789 14),(R u37 Z1906 37),(R (R Z2699 u100 100) u124 124),Z3821⟩,⟨(R (R Z1013 u28 28) u148 148),(R u121 Z2093 121),Z2909,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1066 85),Z2168,(R u121 Z2940 121)⟩,⟨(R u79 Z344 79),(R u57 Z1251 57),(R Z2377 u78 78),Z3292⟩,⟨(R u79 Z556 79),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3608⟩,⟨Z883,(R u37 Z1960 37),Z2797,Z3911⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4164,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1129,Z2220,(R u121 Z3040 121)⟩,⟨(R u1 Z414 1),(R (R u90 Z1340 90) u92 92),Z2411,Z3319⟩,⟨Z609,(R (R Z1735 u33 33) u36 36),(R (R Z2618 u59 59) u179 179),Z3661⟩,⟨Z943,Z2009,(R Z2832 u53 53),Z4018⟩⟩,⟨⟨(R u65 Z127 65),Z1187,(R u37 Z2290 37),(R Z3155 u117 117)⟩,⟨(R u90 Z488 90),(R Z1393 u95 95),Z2435,Z3424⟩,⟨(R u14 Z689 14),Z1811,Z2654,Z3765⟩,⟨Z980,(R Z2058 u100 100),Z2869,Z4057⟩⟩,⟨⟨Z178,Z1214,Z2341,Z3208⟩,⟨(R Z533 u15 15),(R u90 Z1544 90),Z2486,Z3505⟩,⟨(R u14 Z793 14),(R u37 Z1911 37),Z2766,Z3854⟩,⟨Z1018,(R u121 Z2106 121),(R u57 Z2924 57),(R (R Z4105 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4134,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1080 21),Z2188,(R u121 Z2944 121)⟩,⟨Z371,(R u121 (R u90 Z1271 90) 121),Z2382,Z3299⟩,⟨Z566,Z1647,Z2589,Z3613⟩,⟨(R (R Z908 u17 17) u26 26),(R u37 Z1971 37),(R Z2803 u117 117),Z3922⟩⟩,⟨⟨Z88,(R u21 Z1140 21),Z2253,(R u57 Z3111 57)⟩,⟨(R u65 Z434 65),Z1355,(R u79 Z2415 79),Z3325⟩,⟨(R Z615 u92 92),Z1758,Z2639,Z3668⟩,⟨Z954,Z2025,Z2840,Z4024⟩⟩,⟨⟨Z139,Z1193,(R u101 Z2304 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z500,(R u21 Z1467 21),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3430⟩,⟨(R u79 Z752 79),(R u37 Z1875 37),(R u60 Z2662 60),Z3774⟩,⟨(R Z985 u81 81),(R Z2063 u100 100),(R (R Z2884 u64 64) u184 184),Z4064⟩⟩,⟨⟨(R Z189 u100 100),Z1218,(R u14 Z2345 14),Z3227⟩,⟨Z541,Z1558,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3521⟩,⟨Z797,(R u101 Z1933 101),Z2770,Z3868⟩,⟨(R Z1036 u92 92),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2928 57),(R (R Z4112 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4141,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1104 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 (R u90 Z2979 90) 121)⟩,⟨Z400,(R u90 Z1319 90),Z2388,Z3306⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1655 u92 92) u95 95),Z2593,Z3639⟩,⟨(R u90 Z924 90),(R u101 Z1985 101),Z2812,Z3929⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1156 85),(R (R Z2273 u100 100) u124 124),(R u57 Z3124 57)⟩,⟨Z459,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2420,Z3351⟩,⟨(R u79 Z656 79),Z1765,Z2644,Z3691⟩,⟨(R Z962 u17 17),(R Z2033 u36 36),Z2850,Z4030⟩⟩,⟨⟨Z152,Z1197,Z2329,Z3187⟩,⟨Z512,(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3489⟩,⟨(R (R u79 Z775 79) u95 95),(R u101 Z1891 101),Z2680,Z3816⟩,⟨Z992,(R u57 Z2074 57),Z2901,Z4070⟩⟩,⟨⟨Z285,Z1222,(R u14 Z2349 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z545 79),Z1571,Z2547,Z3545⟩,⟨(R u79 Z810 79),(R u101 Z1937 101),(R Z2778 u53 53),Z3900⟩,⟨(R Z1040 u92 92),Z2152,(R u121 Z2932 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4124,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2165,(R u121 Z2937 121)⟩,⟨(R u79 Z334 79),Z1231,Z2367,(R Z3261 u95 95)⟩,⟨(R u79 Z551 79),Z1614,(R (R Z2562 u58 58) u178 178),Z3560⟩,⟨Z822,Z1957,Z2794,Z3908⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4152,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1110 85),Z2217,(R u121 Z3037 121)⟩,⟨Z405,(R (R u90 Z1337 90) u92 92),(R Z2406 u15 15),(R Z3316 u124 124)⟩,⟨Z600,Z1729,Z2613,Z3647⟩,⟨(R Z932 u81 81),(R u101 Z1997 101),Z2824,Z3936⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1171 85),(R u37 Z2281 37),(R u121 Z3143 121)⟩,⟨(R u14 Z472 14),(R (R Z1390 u92 92) u95 95),(R u79 Z2427 79),Z3384⟩,⟨(R u14 Z676 14),Z1808,(R u60 Z2649 60),Z3754⟩,⟨Z971,Z2051,Z2859,Z4054⟩⟩,⟨⟨Z172,Z1205,(R u14 Z2336 14),Z3205⟩,⟨Z522,(R u90 Z1537 90),Z2483,Z3500⟩,⟨(R u14 Z790 14),(R u37 Z1907 37),Z2753,Z3823⟩,⟨(R (R Z1014 u28 28) u148 148),(R u121 Z2096 121),Z2910,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4131,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2169,(R u121 Z2941 121)⟩,⟨(R u79 Z346 79),(R (R Z1256 u17 17) u26 26),(R Z2378 u78 78),Z3293⟩,⟨(R u79 Z557 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2574,Z3609⟩,⟨Z896,(R u37 Z1961 37),Z2798,Z3914⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4167,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1130 21),Z2221,(R u121 Z3041 121)⟩,⟨(R u1 Z415 1),Z1341,(R u79 Z2412 79),Z3321⟩,⟨(R Z612 u92 92),Z1755,(R (R Z2619 u59 59) u179 179),Z3663⟩,⟨Z944,Z2011,Z2837,Z4019⟩⟩,⟨⟨(R u65 Z128 65),Z1188,(R u37 Z2291 37),Z3158⟩,⟨Z489,Z1447,Z2437,Z3425⟩,⟨(R (R (R u14 Z692 14) u30 30) u142 142),(R (R Z1813 u97 97) u100 100),(R u60 Z2656 60),Z3767⟩,⟨Z981,(R Z2059 u100 100),Z2875,Z4058⟩⟩,⟨⟨Z179,Z1215,(R u14 Z2342 14),Z3209⟩,⟨(R Z534 u15 15),(R Z1550 u78 78),Z2487,Z3506⟩,⟨Z794,(R u37 Z1912 37),Z2767,Z3865⟩,⟨Z1027,Z2117,(R u57 Z2925 57),(R (R Z4106 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4137,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1083 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨(R Z375 u136 136),(R u121 Z1274 121),Z2383,Z3300⟩,⟨Z567,Z1648,Z2590,Z3632⟩,⟨(R u90 Z920 90),(R u37 Z1972 37),(R Z2804 u117 117),Z3924⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1142 21),Z2256,(R u57 Z3112 57)⟩,⟨(R u65 Z437 65),Z1358,Z2416,Z3326⟩,⟨(R Z616 u92 92),(R (R Z1760 u97 97) u100 100),Z2641,Z3670⟩,⟨Z956,Z2026,Z2841,Z4025⟩⟩,⟨⟨Z141,Z1194,(R u101 Z2311 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u90 Z501 90),(R (R Z1470 u30 30) u157 157),(R (R Z2457 u44 44) u176 176),Z3446⟩,⟨(R u79 Z757 79),(R u37 Z1879 37),(R u60 Z2665 60),Z3810⟩,⟨(R Z988 u81 81),Z2064,(R (R Z2885 u64 64) u184 184),(R (R Z4067 u36 36) u100 100)⟩⟩,⟨⟨(R Z190 u100 100),Z1219,Z2346,Z3231⟩,⟨Z542,Z1560,(R u121 Z2516 121),Z3522⟩,⟨(R Z802 u15 15),(R u101 Z1934 101),Z2771,Z3871⟩,⟨(R Z1037 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z4113 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4144,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1105 85),Z2197,(R u121 Z2980 121)⟩,⟨Z401,(R u90 Z1322 90),Z2390,Z3310⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1656 u95 95),Z2594,Z3641⟩,⟨Z925,(R u101 Z1986 101),Z2813,Z3930⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1158 85),(R (R Z2274 u100 100) u124 124),(R Z3129 u53 53)⟩,⟨(R u14 Z460 14),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2421 79),Z3352⟩,⟨(R u79 Z657 79),Z1782,Z2645,Z3694⟩,⟨Z967,(R Z2034 u36 36),Z2851,Z4032⟩⟩,⟨⟨Z155,Z1199,Z2330,Z3188⟩,⟨Z515,(R Z1496 u95 95),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3491⟩,⟨(R (R u79 Z776 79) u95 95),(R u101 Z1895 101),Z2686,Z3817⟩,⟨Z995,(R u57 Z2076 57),Z2906,Z4071⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z1223,Z2356,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z546,(R Z1574 u15 15),Z2548,Z3546⟩,⟨(R u79 Z811 79),(R u101 Z1938 101),Z2790,Z3902⟩,⟨(R Z1041 u92 92),Z2156,(R u121 Z2933 121),Z4117⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
