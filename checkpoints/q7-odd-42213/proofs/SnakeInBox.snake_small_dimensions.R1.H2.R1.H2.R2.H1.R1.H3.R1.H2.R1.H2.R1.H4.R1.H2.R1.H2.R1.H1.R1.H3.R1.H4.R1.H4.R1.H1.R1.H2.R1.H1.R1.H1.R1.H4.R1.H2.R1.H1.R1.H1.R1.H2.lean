import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2754684 : Store4 := (node (node (node (node (node (lf 57349) (lf 132504104607917) (lf 423386199232135190) (lf 8255135803)) (node (lf 7674638256168252850312) (lf 1126004372998078618) (lf 12913288357932669026382) (lf 3293467)) (node (lf 15100813457) (lf 55531042021381) (lf 531485236082262054) (lf 131951059927056)) (node (lf 8560118009301034107016) (lf 7449731087) (lf 140203773255855) (lf 138553901154406))) (node (node (lf 10000343173) (lf 12148170899) (lf 6376104027) (lf 140754468946140)) (node (lf 5704425491) (lf 1024045) (lf 17114587351) (lf 3309867)) (node (lf 99517145063557) (lf 12027736550504854511622) (lf 131957033582820) (lf 117659019165736)) (node (lf 11879686285) (lf 6510223437) (lf 9445818464107210014896) (lf 11879686285))) (node (node (lf 10134560903) (lf 34638307581975) (lf 6510321755) (lf 9445881521099734106302)) (node (lf 14429642899) (lf 12953575607) (lf 141302345441489) (lf 3342663)) (node (lf 56628540137479) (lf 647245) (lf 139104396091621) (lf 131953610063926)) (node (lf 11879702695) (lf 1728595) (lf 2023651) (lf 11879702695))) (node (node (lf 92918464454791) (lf 9076653868811560468630) (lf 139103053766869) (lf 1157563658807279808)) (node (lf 761889) (lf 141300197744801) (lf 59380406698052) (lf 3309933)) (node (lf 1384489) (lf 14832771277) (lf 69826572574799) (lf 123159664394326)) (node (lf 62125695672361) (lf 46734747664404) (lf 8523800631) (lf 62125695672361)))) (node (node (node (lf 1204357) (lf 132504104607889) (lf 119311441649815) (lf 16980598971)) (node (lf 3422724115) (lf 483381) (lf 15101321435) (lf 3260709)) (node (lf 29140078370853) (lf 125908377182341) (lf 128108608413863) (lf 1490998)) (node (lf 1433773) (lf 16040730831) (lf 62129856946257) (lf 139654889193596))) (node (node (lf 11074117765) (lf 1482805) (lf 4501428942933745877018) (lf 69827243663455)) (node (lf 5704687637) (lf 35738356211759) (lf 53332690051153) (lf 3277107)) (node (lf 125906229502117) (lf 127008023044231) (lf 1941613) (lf 100067638165556)) (node (lf 15906218125) (lf 6510223377) (lf 9445818463007429755056) (lf 15906218125))) (node (node (lf 11208351879) (lf 531454995955236886) (lf 53332555767885) (lf 9408965512754617893054)) (node (lf 14429905047) (lf 17114341567) (lf 9445746397716005126304) (lf 3293515)) (node (lf 100617059377319) (lf 1794255) (lf 139104396091565) (lf 117660629778496)) (node (lf 12819226791) (lf 6107619411) (lf 2056403) (lf 12819226791))) (node (node (lf 9731956871) (lf 106115288703145) (lf 139103053717709) (lf 3227907)) (node (lf 12819112087) (lf 1153027620231119008) (lf 130307766132933) (lf 3285391)) (node (lf 22542538801160) (lf 13758931085) (lf 13503521126143398363182) (lf 138552827412566)) (node (lf 62125695639569) (lf 121510599237781) (lf 17114783975) (lf 62125695639569)))) (node (node (node (lf 1409359877) (lf 3691421747) (lf 9076770979996205891734) (lf 1144052860663316666)) (node (lf 10403094675) (lf 532533) (lf 140202833862863) (lf 3227943)) (node (lf 55528088969221) (lf 5839118407) (lf 8781695141208057757862) (lf 1835104)) (node (lf 1417261) (lf 13893165199) (lf 62129789829168) (lf 1417261))) (node (node (lf 13221798021) (lf 101167217918116) (lf 14832853147) (lf 572024230805094462)) (node (lf 98966046916740) (lf 69823216672815) (lf 53332622835744) (lf 3309887)) (node (lf 1368103) (lf 5436399685) (lf 68727060930637) (lf 131953475846196)) (node (lf 4228259887) (lf 123709085573265) (lf 1007715) (lf 4228259887))) (node (node (lf 13356032135) (lf 101717107859607) (lf 6510321741) (lf 141304358904033)) (node (lf 119859250946194) (lf 12819292335) (lf 6913040483) (lf 3277151)) (node (lf 127005875314855) (lf 6241787981) (lf 130307497500845) (lf 131954281152576)) (node (lf 16040452239) (lf 14295916691) (lf 1126035161941164210) (lf 16040452239))) (node (node (lf 11745222791) (lf 1531963) (lf 53332690034775) (lf 3326211)) (node (lf 999903581619568790) (lf 1613893) (lf 1062977070778040484) (lf 3187075)) (node (lf 128105521160359) (lf 1695823) (lf 132507192058063) (lf 131956428636256)) (node (lf 106114751783081) (lf 990910679573217428) (lf 16577781943) (lf 106114751783081)))) (node (node (node (lf 4630683653) (lf 3691405331) (lf 14564376788) (lf 141304224768237)) (node (lf 14161240211) (lf 1024065) (lf 14967070935) (lf 3162411)) (node (lf 10773348923201055662084) (lf 5839052807) (lf 132506789404901) (lf 2064508)) (node (lf 368677) (lf 1712209) (lf 141303419363565) (lf 368677))) (node (node (lf 4764803079) (lf 101167217803412) (lf 9224371956933029675162) (lf 140204578824415)) (node (lf 47832446984199) (lf 106115691405495) (lf 141302345490649) (lf 3162439)) (node (lf 30239321546759) (lf 5369282628) (lf 68726792429613) (lf 117659958689846)) (node (lf 7449468967) (lf 132505178579089) (lf 811059) (lf 7449468967))) (node (node (lf 2751537159) (lf 9076653869361651925158) (lf 8389369941) (lf 141304224686273)) (node (lf 761883) (lf 1581121) (lf 1876069) (lf 3309923)) (node (lf 127005875298439) (lf 7315497029) (lf 1957999) (lf 123159530176596)) (node (lf 62125695688745) (lf 1744981) (lf 974935) (lf 62125695688745))) (node (node (lf 6493974569610265067656) (lf 12819325083) (lf 69825498701903) (lf 3211543)) (node (lf 4362346513) (lf 5704818693) (lf 1892455) (lf 1179664)) (node (lf 6789194545579406164104) (lf 6375989319) (lf 132507191861423) (lf 131956697071716)) (node (lf 132503030849681) (lf 1761367) (lf 8389615707) (lf 132503030849681))))) (node (node (node (node (lf 155655) (lf 132503030833297) (lf 531476438915366934) (lf 13946306041455445753914)) (node (lf 7674638256168252833928) (lf 4362559541) (lf 12913288357382577635406) (lf 3178789)) (node (lf 15101075617) (lf 11953940565911115702276) (lf 531481387455791142) (lf 139647641436176)) (node (lf 385069) (lf 4058707078566841466894) (lf 1080995317645164718) (lf 139653412798566))) (node (node (lf 11074084997) (lf 12550856883) (lf 8255152219) (lf 139105000063196)) (node (lf 46732801122323) (lf 1564735) (lf 17114587343) (lf 3326251)) (node (lf 125906229469349) (lf 127008023109831) (lf 128108541542568) (lf 123156577386536)) (node (lf 15906250925) (lf 7583965261) (lf 8892402629997261095088) (lf 15906250925))) (node (node (lf 11208302727) (lf 279253416822489110) (lf 68725718605909) (lf 9445881521099733975230)) (node (lf 118209782145171) (lf 140200686117047) (lf 141302345441441) (lf 3162443)) (node (lf 10846928735012546469894) (lf 181425459019852) (lf 132507057823949) (lf 138550679928886)) (node (lf 12819243183) (lf 5839167571) (lf 2023635) (lf 12819243183))) (node (node (lf 79174032212100) (lf 106115288719541) (lf 123709890928845) (lf 3162371)) (node (lf 761877) (lf 141300197695665) (lf 59380406698020) (lf 3342701)) (node (lf 26940786663461) (lf 15906513101) (lf 69826572574767) (lf 125358687682646)) (node (lf 62126769446957) (lf 50583239688212) (lf 7986798679) (lf 62126769446957)))) (node (node (node (lf 1204359) (lf 8855301943827497320616) (lf 9076798002144061571270) (lf 17114816731)) (node (lf 3422740499) (lf 8389091381) (lf 123710025162959) (lf 3309861)) (node (lf 55528357437477) (lf 116561924366468) (lf 131407143297191) (lf 1572928)) (node (lf 1532077) (lf 14027448463) (lf 62129856946225) (lf 1532077))) (node (node (lf 13221601413) (lf 3557072917) (lf 14967087323) (lf 69827243532351)) (node (lf 46732801122309) (lf 69823350956087) (lf 53332690051105) (lf 3309875)) (node (lf 125906229436549) (lf 117661570228358) (lf 68727060930661) (lf 105565196386356)) (node (lf 1062946280693858444) (lf 7583965201) (lf 1007735) (lf 1062946280693858444))) (node (node (lf 13355835527) (lf 531458844581478422) (lf 68725987057749) (lf 141304359002353)) (node (lf 118209782145159) (lf 12819325111) (lf 9445746397715736690848) (lf 3342667)) (node (lf 96218610196615) (lf 14631420108) (lf 132507057627309) (lf 123158187999296)) (node (lf 11745419407) (lf 5839151123) (lf 2056371) (lf 11745419407))) (node (node (lf 11745239183) (lf 101717040857256) (lf 1008927827197329612) (lf 3252619)) (node (lf 14966595735) (lf 1153027620231053472) (lf 130307766132901) (lf 3309935)) (node (lf 26391030841352) (lf 15906611405) (lf 13503584177088541343790) (lf 139652339056726)) (node (lf 62126769446929) (lf 119311307415701) (lf 17114783959) (lf 62126769446929)))) (node (node (node (lf 2483101701) (lf 3959857203) (lf 9076798002144061472918) (lf 2072701)) (node (lf 14161191059) (lf 8389140533) (lf 15101321423) (lf 3260711)) (node (lf 29140078338053) (lf 6912860231) (lf 9076843046387410583718) (lf 1867876)) (node (lf 3288703013) (lf 16040845519) (lf 508967238280806448) (lf 3288703013))) (node (node (lf 1105927) (lf 101167217918100) (lf 14967070931) (lf 572024230804963390)) (node (lf 116558232961156) (lf 11732417495893935570990) (lf 53332488618016) (lf 3326271)) (node (lf 30239724216359) (lf 4765294601) (lf 68727060930605) (lf 139650057355316)) (node (lf 7449485359) (lf 132505178595473) (lf 1007699) (lf 7449485359))) (node (node (lf 7305658333200028598407) (lf 100617327796375) (lf 8389402717) (lf 141304358904001)) (node (lf 2214813717) (lf 140200551833775) (lf 194620404039779) (lf 3318163)) (node (lf 127004935774343) (lf 7315529805) (lf 139104127393965) (lf 138551351017536)) (node (lf 1450033) (lf 14698602707) (lf 2023543) (lf 1450033))) (node (node (lf 113811198697607) (lf 516155) (lf 69825498701915) (lf 3350935)) (node (lf 999903581619568782) (lf 5704884293) (lf 1044961022799544484) (lf 3219847)) (node (lf 101716705222821) (lf 5436465223) (lf 132507192058031) (lf 138553498501216)) (node (lf 132503030849705) (lf 972894631594852500) (lf 16577650871) (lf 132503030849705)))) (node (node (node (lf 4630814725) (lf 11289668611578937106450) (lf 15034163414) (lf 139105067180253)) (node (lf 7748434236364146507923) (lf 434221) (lf 17114587355) (lf 3195179)) (node (lf 10773348927599370608644) (lf 6912794631) (lf 128108608659625) (lf 2080894)) (node (lf 7315234853) (lf 6510223439) (lf 132507192107217) (lf 7315234853))) (node (node (lf 2617434119) (lf 1499191) (lf 1810525) (lf 140204578824383)) (node (lf 1252030384766599174) (lf 12953575611) (lf 123709890961617) (lf 3211591)) (node (lf 56628540153895) (lf 4698177544) (lf 13429734148748914294828) (lf 123157516910646)) (node (lf 4228243471) (lf 132506252353681) (lf 679987) (lf 4228243471))) (node (node (lf 2751537157) (lf 9076653869361651925142) (lf 8389369933) (lf 141304224555201)) (node (lf 270357) (lf 4362592289) (lf 59930162520133) (lf 3342691)) (node (lf 819750800968704134) (lf 7315628109) (lf 69826572574823) (lf 126458065109076)) (node (lf 62126769446959) (lf 51132995510293) (lf 974903) (lf 62126769446959))) (node (node (lf 7674566190327676371080) (lf 16845889723) (lf 69825364451415) (lf 3227927)) (node (lf 6509830161) (lf 6778560517) (lf 56631493189671) (lf 92368640737296)) (node (lf 8560118009301034123428) (lf 7449731143) (lf 140203773452495) (lf 138553766936676)) (node (lf 106114751766697) (lf 52232641470487) (lf 8389615675) (lf 106114751766697))))) (node (node (node (node (lf 141838207991812) (lf 106114751733905) (lf 531472590289027094) (lf 17114833147)) (node (lf 1204243) (lf 532539) (lf 123710025195735) (lf 3195173)) (node (lf 123708011454609) (lf 125908377247941) (lf 531485236082032678) (lf 1376296)) (node (lf 483373) (lf 14027448519) (lf 1144046262788145326) (lf 138554572243056))) (node (node (lf 13221568645) (lf 12282388627) (lf 6376087635) (lf 140754468831452)) (node (lf 3556941829) (lf 35738356244535) (lf 9371954918371161194702) (lf 3178801)) (node (lf 125905424130181) (lf 118211393151111) (lf 131957033582760) (lf 131952670539816)) (node (lf 11611185293) (lf 62128917192781) (lf 9445818464107209818288) (lf 11611185293))) (node (node (lf 13355786375) (lf 531458844581576742) (lf 6241869909) (lf 9445881521099197104318)) (node (lf 12282159239) (lf 12953575599) (lf 9445746397716005191888) (lf 3195211)) (node (lf 10847144907794660253702) (lf 1695949) (lf 132507057823917) (lf 139650191573046)) (node (lf 11879702671) (lf 6107603027) (lf 2023603) (lf 11879702671))) (node (node (lf 92368171745412) (lf 101717107974313) (lf 139103322218709) (lf 3187075)) (node (lf 414348759649124364) (lf 869299194036617376) (lf 55531914428452) (lf 3211631)) (node (lf 22542605918217) (lf 14832738501) (lf 69826438291535) (lf 126458199326806)) (node (lf 35737416572945) (lf 117112149942421) (lf 7986798647) (lf 35737416572945)))) (node (node (node (lf 9798992004) (lf 8855234388183685070992) (lf 8191327264458147414166) (lf 17114816699)) (node (lf 3025491222364862709779) (lf 1024059) (lf 140202833862871) (lf 3326245)) (node (lf 29139809902597) (lf 125358017388676) (lf 9076870068535266394310) (lf 1736788)) (node (lf 1532079) (lf 14966972615) (lf 62129722499121) (lf 1532079))) (node (node (lf 11074183301) (lf 29140413874196) (lf 14832853203) (lf 69826438225983)) (node (lf 117110136283283) (lf 69823350956079) (lf 53332622934096) (lf 3211583)) (node (lf 810742502202318980) (lf 126457663250566) (lf 62129722662989) (lf 123157382692916)) (node (lf 1433647) (lf 62128917192721) (lf 974931) (lf 1433647))) (node (node (lf 11208417415) (lf 105015777091751) (lf 6510321749) (lf 141304359002337)) (node (lf 1270064576834265106) (lf 140200551866551) (lf 9445746396616225063072) (lf 3211615)) (node (lf 127005338443943) (lf 1679437) (lf 139104127590605) (lf 125357211287616)) (node (lf 16040452263) (lf 14430150867) (lf 1859763) (lf 16040452263))) (node (node (lf 13892722831) (lf 105565532897448) (lf 1135030266232520908) (lf 3260675)) (node (lf 855771900466610318) (lf 9445602264933327044768) (lf 130307497435301) (lf 3342703)) (node (lf 26391030824968) (lf 14832738445) (lf 13503584176538181550126) (lf 125359358771296)) (node (lf 91880723694654925561987088) (lf 121510330671253) (lf 17114783927) (lf 91880723694654925561987088)))) (node (node (node (lf 4630585349) (lf 3557187603) (lf 9076798001593970114710) (lf 8389501021)) (node (lf 10403111059) (lf 532525) (lf 17114603743) (lf 3309863)) (node (lf 55528894275589) (lf 5302181895) (lf 9076870068535266164902) (lf 1884262)) (node (lf 401453) (lf 16040714383) (lf 62129789599792) (lf 401453))) (node (node (lf 1543577607) (lf 828761849185206420) (lf 14698569883) (lf 572024230268092478)) (node (lf 1237015) (lf 11732696719620923932718) (lf 123710025212121) (lf 3350935)) (node (lf 25841275035655) (lf 5436399625) (lf 62129722466349) (lf 105565330604086)) (node (lf 4228243495) (lf 132506252353741) (lf 1007667) (lf 4228243495))) (node (node (lf 1122313) (lf 105015642742935) (lf 68725718556749) (lf 141304358772929)) (node (lf 270363) (lf 17114325175) (lf 15504023779) (lf 3162467)) (node (lf 127005875364007) (lf 5436448781) (lf 1080994217999302828) (lf 139650862661696)) (node (lf 35737416622121) (lf 14430134419) (lf 1040503) (lf 35737416622121))) (node (node (lf 927837190414786694) (lf 483379) (lf 53332690001999) (lf 3211529)) (node (lf 999903581619536014) (lf 6778626117) (lf 1062975421309026468) (lf 3277179)) (node (lf 101716168319113) (lf 6376005711) (lf 140203907735759) (lf 139653010145376)) (node (lf 106114751783057) (lf 990909030104334484) (lf 2056315) (lf 106114751783057)))) (node (node (node (lf 2508919334607006007301) (lf 12282405043) (lf 15034163412) (lf 1153060609606910172)) (node (lf 1220629) (lf 8389042221) (lf 140202699579599) (lf 3244331)) (node (lf 99517413531813) (lf 56630687948871) (lf 132506789404841) (lf 100066832859176)) (node (lf 892973) (lf 7583965263) (lf 132507057660081) (lf 892973))) (node (node (lf 4764917767) (lf 34638307680279) (lf 53332555817045) (lf 140203773386943)) (node (lf 1252047976952643590) (lf 140200686117051) (lf 141302345474265) (lf 3227975)) (node (lf 56627600613383) (lf 5369282568) (lf 13429788193594314162220) (lf 125356540198966)) (node (lf 7449600047) (lf 1080987069898670224) (lf 549504032302579762) (lf 7449600047))) (node (node (lf 2751602697) (lf 9076626847213796245654) (lf 123709890978005) (lf 141303419248833)) (node (lf 6241394709) (lf 35738289045536) (lf 59930162520101) (lf 3178861)) (node (lf 1035923583082487942) (lf 3984911095072614285324) (lf 62129856897103) (lf 138552693194836)) (node (lf 35737416605737) (lf 50583239802948) (lf 8523800679) (lf 35737416605737))) (node (node (lf 7674638247921714299016) (lf 12550824091) (lf 69825364418639) (lf 3277079)) (node (lf 6510092321) (lf 55531042086981) (lf 61029808136231) (lf 105562780467216)) (node (lf 8560081976655523119240) (lf 5302181903) (lf 140203773452463) (lf 139653278580836)) (node (lf 132503030833321) (lf 52232641372183) (lf 8523833435) (lf 132503030833321))))) (node (node (node (node (lf 1106053) (lf 132504104607913) (lf 531476438915268630) (lf 16980599003)) (node (lf 1543675923) (lf 8389140539) (lf 140202833862875) (lf 3227941)) (node (lf 1351717) (lf 125907840311429) (lf 131407277777063) (lf 1474612)) (node (lf 163831125229612) (lf 14966989007) (lf 1974385) (lf 139654083887216))) (node (node (lf 10000375941) (lf 837769598330101906) (lf 8255168603) (lf 2089087)) (node (lf 5704425477) (lf 69823350956091) (lf 1843297) (lf 3211569)) (node (lf 99517413499013) (lf 127007486173319) (lf 131957033566376) (lf 139649252048936)) (node (lf 15906218149) (lf 7584096337) (lf 9445818464106941382832) (lf 15906218149))) (node (node (lf 10134610055) (lf 531458844581576726) (lf 8389369947) (lf 9445881518900173848766)) (node (lf 14429642887) (lf 140200686117039) (lf 9445746397716005191840) (lf 3244363)) (node (lf 10847144912193109417990) (lf 1794253) (lf 139104396091597) (lf 116561118134336)) (node (lf 16040468655) (lf 5704933395) (lf 2056419) (lf 16040468655))) (node (node (lf 112161729912964) (lf 106115288719529) (lf 139103322218701) (lf 3195139)) (node (lf 10805797015) (lf 1153027620231119024) (lf 59380406452260) (lf 3244399)) (node (lf 26391030841380) (lf 15906480325) (lf 69826438291503) (lf 131955757547606)) (node (lf 62126769446953) (lf 121510599237829) (lf 7986667575) (lf 62126769446953)))) (node (node (node (lf 1089541) (lf 1466419) (lf 9076798002144061571222) (lf 16846119099)) (node (lf 10134659219) (lf 4362510381) (lf 15101321431) (lf 3211559)) (node (lf 55528894308389) (lf 1630279) (lf 9076870068535266394278) (lf 1753174)) (node (lf 12483674284) (lf 16040714439) (lf 62129789829200) (lf 12483674284))) (node (node (lf 13221666949) (lf 101716973625493) (lf 16846135515) (lf 572024230805094494)) (node (lf 117110136283269) (lf 69823216705591) (lf 53332622934048) (lf 3277119)) (node (lf 1026915284316102788) (lf 126458200121478) (lf 62129722662957) (lf 126455917625396)) (node (lf 3288719399) (lf 132506252353743) (lf 974899) (lf 3288719399))) (node (node (lf 13355901063) (lf 105015777091735) (lf 68725987057741) (lf 141304359002305)) (node (lf 14698111123) (lf 17114325179) (lf 1859683) (lf 3244383)) (node (lf 100616656707719) (lf 5436448837) (lf 139104127590573) (lf 126456722931776)) (node (lf 16040583343) (lf 14698586323) (lf 1728691) (lf 16040583343))) (node (node (lf 113811198713999) (lf 105565532881064) (lf 1826911) (lf 3293443)) (node (lf 999887088542466190) (lf 1153027619828400288) (lf 1062977070778040516) (lf 3252619)) (node (lf 101716168335525) (lf 15906480269) (lf 140203907735783) (lf 126458870415456)) (node (lf 91882494649641645491191824) (lf 990910679573217476) (lf 16577781975) (lf 91882494649641645491191824)))) (node (node (node (lf 2483200005) (lf 3959873587) (lf 123709622509781) (lf 68727664902236)) (node (lf 12013756563) (lf 8389140525) (lf 140202699612375) (lf 3326247)) (node (lf 10773132750418941878276) (lf 6912925767) (lf 9076870067985174806694) (lf 1966192)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 62129655382064) (lf 7315267629))) (node (node (lf 2617319431) (lf 99517749035156) (lf 16846119067) (lf 572022031244836926)) (node (lf 47832446984211) (lf 11732696719070832541742) (lf 123710025212065) (lf 3227973)) (node (lf 56628003282983) (lf 5436383241) (lf 68726792429645) (lf 116560447045686)) (node (lf 3154436111) (lf 123709085556881) (lf 811091) (lf 3154436111))) (node (node (lf 22541129293831) (lf 7010591510958326464662) (lf 6241820749) (lf 141304224686305)) (node (lf 221205) (lf 17114325167) (lf 15436906723) (lf 3228003)) (node (lf 127005338427527) (lf 6241755205) (lf 1135039063399170220) (lf 117661971955796)) (node (lf 26941189333009) (lf 981902380739747986) (lf 974951) (lf 26941189333009))) (node (node (lf 26940249612297) (lf 8254906427) (lf 69825498701911) (lf 3162391)) (node (lf 1318945) (lf 6778691653) (lf 1062977070777794724) (lf 3309947)) (node (lf 128105521160357) (lf 7449747535) (lf 140203907735727) (lf 126459138850916)) (node (lf 132504104607919) (lf 990910679573102740) (lf 8523849851) (lf 132504104607919)))) (node (node (node (lf 9463472261) (lf 12550840499) (lf 1794139) (lf 140754468946156)) (node (lf 3556941843) (lf 1024053) (lf 14967038159) (lf 3260715)) (node (lf 125905692598437) (lf 56630687883271) (lf 132506789388457) (lf 105564391079976)) (node (lf 11879686309) (lf 62128917192783) (lf 9445818464107210014928) (lf 11879686309))) (node (node (lf 4765048839) (lf 30239992635415) (lf 68725987057755) (lf 9445881521099734106334)) (node (lf 12282159251) (lf 106115691372719) (lf 123709890961569) (lf 3293511)) (node (lf 56628540203047) (lf 5369266184) (lf 13429788191944442740780) (lf 126456051843126)) (node (lf 4058562945784431820814) (lf 1080987069898653840) (lf 2056439) (lf 4058562945784431820814))) (node (node (lf 9740061023700435124228) (lf 9076653869361651826838) (lf 139103322218715) (lf 1157564758318907584)) (node (lf 270349) (lf 106115691389105) (lf 59930162274341) (lf 3244397)) (node (lf 1035927981531652230) (lf 14027432133) (lf 62129856897071) (lf 139652204838996)) (node (lf 26941055115281) (lf 50583239802900) (lf 8523800663) (lf 26941055115281))) (node (node (lf 7674638256168252850316) (lf 16845856923) (lf 12913153249393756520526) (lf 3326231)) (node (lf 12953329809) (lf 46734412128261) (lf 531485236082262086) (lf 117657408552976)) (node (lf 8560118009301034123400) (lf 7449862223) (lf 131407143362735) (lf 131956831289446)) (node (lf 106114751766673) (lf 531476438915366982) (lf 8523833403) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97a3c5c31707fd 0x96a12bc2570b8a 0x17dc319425f843a 0x1e3e1e184028f1b) (w 0x1e4630b85b307b9 0xaf615e82c7031d 0xb1e2d685b30c65 0x100620385ad0801)) (q (w 0x101e28185b90491 0x9123c9c3170801 0x4640c382b10266 0x199433586830d3a) (w 0x178400286630cd2 0x17142e6850e8f2b 0x1e662ad86308f2f 0x8dc091811d0aa9))) (q (q (w 0x1e6e2e783e506ce 0x1e762e185c90c7d 0xfc42a0802f0619 0xf3c303861d07de) (w 0x1e862da82468f3f 0x1e8e2d785bb0805 0x1e9630e85c907e1 0x18723d3c211048d)) (q (w 0xf0c1ef47a98c0a 0x8dc0ba82328f57 0x10342e184128f5b 0x104e3748692881b) (w 0x1a4e15d82c5031d 0x18823d7c4d109fd 0x1b123d8c6050c9e 0x181431047b38de6)))) (q (q (q (w 0x1c643d8871a8f6b 0x19343da47b78e16 0x1eee16b818e8f73 0x13923dec2d504ad) (w 0xb5412d47bf8b6e 0x99c38547c18bda 0x96a3e1c7090e0a 0x17dc31747c58be6)) (q (w 0x1f26108822c8f8f 0xffc3e5c5b30c5d 0x1c14134870a8f9b 0x1f462fb86308f9f) (w 0x18ca3e9c6050c3d 0x175431847d58556 0x1f6633c80bc8faf 0x1f223edc1fb031d))) (q (q (w 0x9123eec0130022 0xbba0dbc1bb036e 0x14a431141bb840e 0x150431247df8876) (w 0x1f8e2e5861e8fc3 0x1b223f2c5d50c65 0x61c1a186a10da6 0x2b411082328fcf)) (q (w 0xdf41c087cc8fd3 0xe0610382e686fb 0x396072843b0c41 0x1a8e0c386730d45) (w 0xf823e6c5ed04b5 0xb2407a47eb8786 0x1fbe2dc84e48fdb 0x19ea3f8c609031d))))) (q (q (q (q (w 0x19cc33f467b8dde 0x1fce0cf818e8cff 0x95a3fac5470c49 0xb340c747f78292) (w 0x1fe62958712859b 0x18923fdc2c104b5 0x17f431947fd8a52 0x170c2e7825c8fff)) (q (w 0x200630384388b87 0xf82401c4670989 0x1a840c348058b76 0x201e23287b88d43) (w 0x169a404c55b0c6d 0x156c27f480b840e 0x12543f6480d89a2 0x17cc12e47ed8206))) (q (q (w 0x17841558244901f 0x183e30785d09023 0x15a41a187b30dc9 0x205608381669027) (w 0x1be240bc6050c7d 0x1bbc334481980ba 0x2076002869d1037 0x13bc27981a70aad)) (q (w 0x1440d86c6903f 0x11dc1ff481b8686 0x3dc04048218bbe 0x209610882449047) (w 0x26a338c6730ce1 0x16dc27046738442 0x8ca414c3dd104f 0x88c2e8482b843a)))) (q (q (q (w 0x20be0878166905b 0x185a418c223031d 0x181c2e848338bee 0x20de05483de906b) (w 0x43c2724839889a 0x20f617b874c9077 0x20fe1e185e707fd 0x167a420c3a70965)) (q (w 0x63a421c5a70346 0xeb425848458c1a 0x212617b83dc908f 0x19a633586690009) (w 0x19ae0e481c105cd 0x212e11685bb07bd 0x21360e481c105d5 0x1bb2307c3d30c1d))) (q (q (w 0xbdc39e484f8d46 0x214e1ac861690a3 0x8c242ac09d07c5 0x5340c74857843a) (w 0x216e1d3833c90b3 0xce240ec81d030d 0x1a740c3485d874e 0x217e2dc82448d3b)) (q (w 0x21861ef85b30c2d 0xd0a431c5b109c1 0xbdc19c46c78d8e 0x25e04b822690cb) (w 0x18ca113c54f09e1 0x11241ee48678b6a 0x1994331800490d3 0x199622683de8cc7)))))) (q (q (q (q (q (w 0x1002435c44d095d 0x11bc257486d816a 0x21c6302864090df 0x90e12585af0485) (w 0x1012125c30909e5 0x14ac30b48738b76 0x21de16a864890eb 0x1c8639084770e4d)) (q (w 0x21e61e882250ba1 0x1f5243dc44d0f55 0xf3420747d58bc2 0x9fc13e85d090fb) (w 0xd0c3d986cc84ff 0x1d2241c4830f67 0xf341f940758396 0x8b42dc84e290ff))) (q (q (w 0x220e22c87aa9103 0xd8c2d048858152 0x16dc27f48878b4e 0x7fc15e4889880a) (w 0x8c2445c2e905de 0x68c30f85cb033e 0x223e2ad862e911b 0x102a448c45907bd)) (q (w 0xf5420848938916 0xf8244ac5f30186 0x190a44bc2f70f7e 0x22662f982c3091a) (w 0x13d244dc4950c85 0x1344280489d85e2 0x87c0978230913f 0x14412e48a18316)))) (q (q (q (w 0x41c11c48a3809e 0x229e1c78584914b 0x22a62b285670fcd 0x143a455c5b70a05) (w 0x16c427f48ad89aa 0xbbc1008692915f 0x123c26548b185d2 0xebc24584ca9167)) (q (w 0x22de1878516916b 0x14ac27348b98ab2 0x1741d5833e9177 0xbbc0ff8692917b) (w 0x172c11948bf85d2 0x10ec04e86211183 0x63a461c3dd07c2 0xbbc15c82bf0402))) (q (q (w 0xc5c28148c585d2 0x156427f48c789a2 0x232e45584049193 0x2ca466c5590c5d) (w 0x233e32d862108ca 0x1e32468c2b9031d 0xb0c12c48d38baa 0x105c43e48d58bda)) (q (w 0x84011823890fb 0x236604e88a491af 0xffa44cc6551131 0x56a455c3171156) (w 0x9560e48255009a 0x202246dc5410c3d 0xc5c20248098baa 0x1fce0e187f291bb))))) (q (q (q (q (w 0x1fca46fc0450a25 0xbbc1198239043e 0x1e3e2ec878e8fe7 0x8d2470c5cd0461) (w 0xd8c26648e38b9a 0x19c6338800491cb 0x165a473c05d067d 0x56412e48e98756)) (q (w 0x23b618b850491d7 0x8d2166c2d30599 0x72412e42d38256 0x18240c7821d04be) (w 0x17c412f48ef8b7e 0x4c4151825691e3 0x23d62ad859091e7 0x1c0247bc5590c91))) (q (q (w 0x140a380c1e703ca 0x17d431148f989a2 0x67c10548fb8a52 0x231e2f188c691fb) (w 0x23fe37c81e90e2d 0x240616185ed04bd 0x240e021804900f1 0xbb6081869305d9)) (q (w 0xfc2482c3ab0df1 0x2a4448490788ca 0x242626a850c9123 0x242e37e81e90ea1) (w 0x21123a1c2990e85 0x243632386430aee 0xbba487c2990f01 0x171c27a49118402)))) (q (q (q (w 0x63c16786429227 0x1fcc1744915908a 0x19142df86468fe7 0x191e17b877a8c8b) (w 0x1dee01481a5025d 0x25a03ac04900e9 0x98c480409784fa 0x24062f1878a84fb)) (q (w 0x22fa48bc5dd0f31 0x11f41be48bf81fe 0x23762f188dc86fb 0x12337c66f0009) (w 0x19b400246678cce 0x19b634c8186800b 0x61a34cc69b030d 0x1aa410d41878d3e))) (q (q (w 0x86e355821a8d37 0xd0a34fc6c30685 0x1b241a146a98d8a 0xd0e36583428d57) (w 0x134a361c6d709a5 0x1b6426946c58db6 0x134e36a84d28d93 0x180a365c6f50c05)) (q (w 0x1bc433b46038dee 0x1ae637886b88cef 0x1a7a336c6f10cd9 0x1bc4269469f8de2) (w 0x1a16379868489a7 0x1a62333c6f30ccd 0x1bcc35446998de6 0x1a1e37786868d53))))))) (q (q (q (q (q (q (w 0x1ada348c6ef0d21 0x1bbc35e46b78dde 0x1b0e37786c28d7b 0x12344c6e90d11) (w 0x1ba40c340058dd2 0x1a063698680830f 0x19ba35fc6d30d7d 0x1b4c355466f8da6)) (q (w 0x1ace35a86b28d57 0x1a5a346c6b50d19 0xd1c3cf46978d6a 0xdf62ef837c8d6b) (w 0x139a369c10f1101 0x17c428946d5821e 0x167a36cc1510daf 0x1f3236dc543076a))) (q (q (w 0xbc41f946e9859a 0xd643f346ef8782 0x1bc627184e5032e 0x10041e583190cd1) (w 0x156c39746f38806 0x48411a46f58e62 0x170c0a7800c8def 0x1e7e1d784c48b87)) (q (w 0x23423e6c2c905d1 0xbbc17481f503fe 0x234617883f49103 0x17d428b85590c61) (w 0xb411849198b8e 0x63c450821f1237 0xbbc174888d0386 0x16c430b48a18fe6)))) (q (q (q (w 0xf1440d491d89c6 0xe9c19f491f878e 0x248e1d284b29243 0x16dc11c810709c9) (w 0x24961f183dd013a 0x1fc2493c1a70aa9 0x1fc631286210346 0x24a609b813d1039)) (q (w 0x1642495c6050c85 0x69c097492d8ab2 0x172c1188233005a 0x59a497c6250c42) (w 0x7d40c749318262 0xa8c172493383fe 0x156c09d8500926b 0x11cc3ff493789a2))) (q (q (w 0xe7c1d283429273 0x24f62fe84289277 0x104249fc5cb0c45 0x4ec44f49418b92) (w 0x12cc3ef85969287 0x26a4a2c3a70fbf 0x12ca4a3c3d50182 0x14b440d4949889a)) (q (w 0x1b8429f494b8222 0x864123494d8d56 0x98c06487fa929f 0xf723fdc5f3043a) (w 0x11cc2574951887a 0x2556250892a92a7 0x17ac49549578bd6 0xb04164874492b3))))) (q (q (q (q (w 0x2576131885692b7 0x257e30f836b0aa9 0x13fa4b0c5bb048d 0x41c11b49638bae) (w 0x18824b3c09d12cb 0x112449149698c12 0x128416489589247 0x11044a9496b8c9e)) (q (w 0x67e0cf812e92a7 0x24da4b6c13b0a05 0xdac31049378bc2 0x23ee47d862e92df) (w 0x9224b8c5b50489 0x193c49549738272 0x25de294858e92eb 0xb924bcc2c905d5))) (q (q (w 0x98c12d497b84c6 0x25ee160897a92fb 0x1aba4bfc52b09c1 0x9cc4c0c2b5030e) (w 0x261610b85bc9307 0x18c24c3c5eb0c91 0x18da4c4c1b10366 0x1f4a4c5c1b10366)) (q (w 0x15642d2498d8c9e 0x874136498f8c62 0x14f24c8c239046e 0x26224c9c69f0dba) (w 0x25c60d881af12e2 0x1a924cac65312f1 0x7be0f786a58cda 0x9124cbc01909cd)))) (q (q (q (w 0x98c119499982c6 0x192c40b499b843a 0x267e16a892a933b 0xb9a4d0c64b12b1) (w 0x268e32982630586 0x324d2c5b90a05 0x90a4d3c0cb0186 0x9124d4c1b1035e)) (q (w 0xbf441449ab8362 0x3fc4ca49ad8a6e 0x26c62508754935f 0x1e024d9c03d0a05) (w 0x134427149b58ade 0x26ce01d89b2936f 0xb542f584a10c85 0x1d4c3aa87350c0a))) (q (q (w 0x26ee25087889373 0xad24dec2a30489 0x15bc2d349bf84ee 0x270e26884e09383) (w 0x9824cbc111132d 0x18824e2c5f30192 0x272611b89c78b96 0x1f924e5c6a30dc5)) (q (w 0x1d424e6c2a70bfe 0x1e1a4e7c64b0c9e 0x273e4e787550cb2 0x1e224e8c5b909c1) (w 0x273c3c287530ca6 0x273e1ad84e08f0b 0x26ca4e9c56f0c89 0xfd24eac5d709a2)))))) (q (q (q (q (q (w 0x175c47c49d7879a 0x17ac325895491f3 0x12c41bb862e92ab 0x8744be49d988f2) (w 0x276e018800c92fb 0x5a24eec61509cd 0x15bc33049df802e 0x275a4f0c6430c92)) (q (w 0x175c44f49e385e2 0x27962f9897c913f 0x18ca4f3c15904c1 0x11bc20649e98546) (w 0x27b608384e693d7 0x27be1a783531051 0x15a24f5c30f13d5 0x17fc31849f18dce))) (q (q (w 0x27d62ba881693e7 0xe5a4fbc5490fa5 0x1b41d985710646 0x192c3da49f9893e) (w 0xd3c1a9879093f7 0x1aac370853a93fb 0x2806376856893ff 0x1a82501c44b095d)) (q (w 0xb72502c1d503ba 0x5542874a07855a 0x176c4a14a098ae6 0x283632589f69417) (w 0xb0c4d182011219 0xada4d1c6530bda 0x107420742b78d5e 0x28462e38648941f)))) (q (q (q (w 0x27dc509c2cd0c85 0x105250ac6050c96 0x35c2144a17879a 0x10a61e283dc81af) (w 0x18d631b85ab0c69 0x243231bc6090c45 0xbaa50cc653057a 0x140a50dc20901fe)) (q (w 0x1794268894306f6 0xd9418649438276 0x2405683f107e6 0x287e1a4846c943b) (w 0x2452510c6090c3d 0x27dc4ac8817039e 0x63c2a4861e9447 0x11e423986aa944b))) (q (q (w 0x11e423986c6944f 0x25461e289509453 0x25b2515c5e10c61 0x3243e0496d8bca) (w 0x28b629585968f83 0x63a517c38f0c91 0x12c2518c20103ee 0x27dc15e4a338752)) (q (w 0x2d41878414946b 0x112c2958828946f 0x28ee056800c9473 0x8ca51ec5f90c2d) (w 0x4ec0b3491b9236 0x29061ea800c947f 0x1902521c21d0f81 0x7e4422818f059e))))) (q (q (q (q (w 0x11a43d441f98406 0x7e42d34a458a8e 0x1ec03588fc83f3 0xfb411b48fd8106) (w 0x291e1b3830c87db 0x1794154813f0489 0x292e0a082489493 0x2936040801f00fd)) (q (w 0xcb2527c4970815 0x11741a54a51871e 0xfbc52ac46314a7 0x1433e80ba94af) (w 0x296e05c814494b3 0x1fc040801f00cd 0x297607e886a803f 0x21c252fc0b504ad))) (q (q (w 0x14a44744a618bda 0x11941fb4a6383d6 0x299e2a0861c94cb 0x23aa534c2f71249) (w 0xbdc19d48eb8be2 0x237e02188de94d7 0x21c2536c52909c1 0x19644624a6f8c9e)) (q (w 0x29ce1d384b094e3 0x29d62ae831309fd 0x29de48882bd05d1 0xce2437c0f710dd) (w 0x17642014a79862e 0x29f62a7862294f7 0xdec2b185ff0fcd 0x29fe1ff86350c66)))) (q (q (q (w 0x13c2540c5ff0c65 0x12b2541c5450252 0x13542784a85874e 0x2a262ef878c950f) (w 0x2fc545c0c50019 0x2a3e1e68410951b 0x1642548c0af1475 0x15843174a9383a6)) (q (w 0xdf61be8382952b 0x223a1c1c5610622 0x24cc172488f8bba 0x11943124a9781fe) (w 0x2a6e08288809533 0xf8a413c82707c1 0x17dc3eb4a9d85ee 0x108421283de8faf))) (q (q (w 0x2a7e22c83dc884b 0x91a0ddc2690375 0x1742550c2110bb6 0xbc1f84aa389aa) (w 0x8844ed4aa587de 0x2a9e1fa82390466 0x1912554c0fd095d 0x74407a4aab8aee)) (q (w 0x2a43f54aad8c8a 0x2abe1dd84c88fd7 0x15bc31f4ab18cae 0x12443224ab38bd2) (w 0x8e255bc575156b 0xfd255cc12304d2 0x12543224abb89da 0x2afe2518644957b)))))))) (q (q (q (q (q (q (q (w 0x153c3e94ac18aea 0x2b161d884ca9587 0x1046207838d0821 0xfce1f8836507e5) (w 0x2b1e205804f081d 0x2b2606383250819 0x14340ab83930b09 0x31c20a4acb8a26)) (q (w 0x2b3e2a084f0959b 0x2b462a085470619 0x10523d0c5db0f41 0x10dc0684ad3864a) (w 0xe642564ad58c12 0x8cc0bb823695af 0x2b6e07c82dc95b3 0x2b762df85c9158d))) (q (q (w 0x1f5a472c8e50c49 0x81c2d44adf8ab6 0x28862a08a2095c3 0x2002571c4d509e5) (w 0x196c3104801890a 0xe1c1c4864495cb 0x2ba6563800c95cf 0x91a575c5c90c39)) (q (w 0x1652576c2110556 0x2b1a0f5c1eb0756 0x79c2ca4aef87a6 0x2bce33d80bc95e3) (w 0x1682511c64b1445 0x5842914af58af2 0x2be6196840a95ef 0x103a57dc44b07b9)))) (q (q (q (w 0x181444c4afd87a6 0x2c0616a826095ff 0x982581c6570fc1 0x17b443b4b058be6) (w 0x2c1e23283ee90ef 0x1ea6232864d0f51 0xffa584c15104b9 0x10ec3114b0b8bb2)) (q (w 0x2c3e10e8234961b 0x2c024fac49113e9 0x9941194b018bda 0x9940918b0e9623) (w 0x103c1948a409627 0x2072520c5ef081a 0x292412482a5010e 0x71c2c24a49848a))) (q (q (w 0x48c10f8230962b 0x1f6e0f887da962f 0x101258cc5f104b1 0x17a42864b1b8786) (w 0xd6c2108342963b 0x20b62f8882c963f 0x2c8615782b10fcd 0x50a096c0310259)) (q (w 0x2c8e27f85030372 0x265236cc4d50db1 0x40c3e649958206 0x2b433947cd8caa) (w 0xf4c4004b2587a2 0x29f40c7480188be 0x342593c2d10596 0xb345304b2984f2))))) (q (q (q (q (w 0x17ac1e98a4e94c3 0x2cae2a884f4949f 0x46236cc51b0db1 0x19bc34380b912e6) (w 0x160a596c6a10d3a 0x10120e8c1d1072a 0x2cbe05c8249007e 0x22b237bc0af0ded)) (q (w 0x1f2c20148ad82aa 0x119c2aa861e8f97 0x2cce09482269663 0x2cd62b785e910e1) (w 0x191259bc3590671 0xc2a59cc55908de 0x172420a4b3b86ce 0x18ba59fc649167b))) (q (q (w 0x2c5a5a0c5f708ee 0xe3c1954b1784d2 0x2d162ac858e9687 0x2d1e1b781a90aa9) (w 0x20821c3c3870999 0x13364ec83730b66 0x1f2a456c5f11159 0x2d42e684011172)) (q (w 0x11dc2f8825704b2 0x27660d185549173 0x20925a4c5db0491 0xc41854b4b8bb6) (w 0x239623388e4969b 0x241a5a7c3bb0995 0x1f225a8c3cd082e 0x2a43e44b53813a)))) (q (q (q (w 0x2d5e3278ac296ab 0x26ba59ac64b1669 0x118435a49af8412 0x26b622a89ac8d6b) (w 0x2852462c2631189 0x17844b84a158bda 0x29de3298a7692e3 0x2a6a51ac6531469)) (q (w 0x178c4444a9b8cb6 0x2c6e2ec8b1a9113 0x2462597c5e7165d 0xd1450f49198b7e) (w 0xe0e23e8382943f 0x27823e5c5df0f95 0x176445c49e18bd2 0xefc1a283bc9173))) (q (q (w 0x14442e08514877b 0x14462ee880c877f 0x2d0228ac3d11439 0xd444f7480d8bbe) (w 0x27f622a89fc93df 0x288a1c1c39d0705 0x43c3e44a1d8bd6 0x2d0608e895c9447)) (q (w 0x10f621e84490685 0x2aea41dc4d11075 0x188431289c90b92 0x2d6e064873496b3) (w 0x9cc04389b31039 0x9240b3822d0362 0x4ec2f28211104a 0x2d740ca816696bb)))))) (q (q (q (q (q (w 0x441164b5d8276 0x4ec0b4821116ba 0x8b25aec10f09a2 0x193440b4b5f822a) (w 0x2abe3288aae96c3 0x80e2a482030b51 0x17425b1c13b0491 0xd9c3124b6589ae)) (q (w 0x2d361b28b4c96cf 0x267a5b4c419098d 0x9d4122499f8bda 0x14025b6c27316d7) (w 0x6cc0d8885f90be 0x2dc618b84fe96df 0xf044684b7389a2 0x18142f685d096eb))) (q (q (w 0x2de62a4862496ef 0x50a5bdc5b707bd 0x1b342404b7d806e 0x10ec2594b7f8d52) (w 0x2dc10c82489703 0x115442983dc9707 0x2e1e0dc856c970b 0xc4441f83750679)) (q (w 0x2e2e0c9811a9713 0x12ca5c6c6830235 0x2e3e22983a901f6 0x2e462ea85db0e89) (w 0x1394270819b0a79 0xe1c2634b938b6e 0x2e5622584ac870f 0x2e5e2f5848d0829)))) (q (q (q (w 0x2e66160826704ad 0x2e6e0d781b90b29 0x2a562d985ad1529 0x25325cec417160d) (w 0x2e7e2c78595032e 0x2f2588c21d1621 0x2e8612382450076 0x138c1ac852f0fcd)) (q (w 0x11ec3174ba389ca 0x4040774ba58bfa 0x1e863d08630974f 0x2ea623d847d0fcd) (w 0x12ba5d5c64d133d 0x219a5d6c4b106a2 0xbd427045af8b5e 0x1a540a248678fce))) (q (q (w 0x1a440a14baf8cde 0xe9c2ca4bb18d3a 0x235c110800c9767 0x1f3c1c048d78462) (w 0xd2a1c0c2d90e0a 0x29bc5dac42b0726 0x26343d8836b1432 0x231a506ca0d146a)) (q (w 0x1c243878bb78276 0x1c5450685ed0bd6 0x193c51a8b350702 0x10ac1a543818e26) (w 0x17a4537892b0af6 0x26343d8836b0c9e 0x29bc5da892a941b 0x26343d8836b0c9e))))) (q (q (q (q (w 0xbac07b8840946b 0x29be38b8583038e 0x181432788db0701 0x117c53787108703) (w 0x29be1b5843b0696 0x2ed61ec84a708d5 0x2ee612485b90a01 0x259c1ef4bbb8276)) (q (w 0x1f3c0e9813b02ce 0x1c4408182e905d6 0x10ec16c83c3176a 0x2a4a4b3c5c506d6) (w 0x9225dac7170a52 0x141425785b907fa 0x1f3c07b813b0a02 0x1c445da82e705d6))) (q (q (w 0xd244b3870d08ca 0x193c16c855914de 0x1c242e9898d0876 0x1ec42f5870f0bda) (w 0x283438a8a350702 0x174e251834a8703 0x193c1c086450856 0xb244c687b106d6)) (q (w 0x17cc061840e8703 0xd945b3496787aa 0x1894303846a931b 0x43c1164a0d8c3e) (w 0x24164828716946b 0x29be2ea85d70f05 0x163a5b3c1a305d5 0x2ed62b0862f06ea)))) (q (q (q (w 0xbdc1f0822b09cd 0xade0c382b68457 0x144a5dec26510ad 0x11c43634bbf8652) (w 0x177c49c4bc188ea 0x2f160d985689787 0x95c37481491061 0x20c6179881a8293)) (q (w 0x220c1ee80a70142 0x2f1e18c83110786 0x1bda584c5f11611 0x4c445b46f784ca) (w 0x2f2622583de916f 0x2b325e5c5190a1d 0x4ec1224acd8652 0x2f3e09d816a979b))) (q (q (w 0x2f362eb82111799 0x2f4605b80b91035 0x12ca3ccc5f70f31 0x11bc5424bd381ee) (w 0x2f5e29987e697ab 0x3425ecc4210fcd 0x21b204ac0f3012a 0x145c436c261061e)) (q (w 0xbc1854bdb8be2 0x13c409684ee97bb 0x2f7e31585bc825b 0x1b1a5f0c0b70805) (w 0x2f8e334844508ae 0xb725f2c0fd14e5 0x16bc1224be781fa 0x2e761e68b9c97d3))))))) (q (q (q (q (q (q (w 0x2fae23283cd1549 0x156c48b85b116e1 0x8cc0b9823697db 0x2fbe1fe824282e7) (w 0x138a5f8c017022d 0x1f9a5f9c199033a 0x26944084bf5837a 0x1b024d2c5dd0276)) (q (w 0xa5c3f34bf78ce2 0x199c3ec4bf9850e 0xc7c05c88ca8fb3 0x2fee343869c9197) (w 0x110c30b4bfd822e 0x17141184bff8bf2 0x300e0518a589803 0x2fa252fc2a314bd))) (q (q (w 0xaac2ee89a517de 0x1441964bef8276 0x301e08789b6980b 0x1e62604c47714e5) (w 0x11dc25647998556 0x14b43f34c0b874e 0xf041ef4c0d8a5e 0x1e662ee8798981f)) (q (w 0x1032608c04b0659 0x112c5344c13882e 0x11e42b2862e982b 0x30662218428982f) (w 0xc042724c1b85ee 0xc7c47c4c1d8222 0x273c25948f9827a 0x27ca4e7c3a105ea)))) (q (q (q (w 0x8642de4c1f854e 0x308e22c86169843 0x19a2612c3a71291 0x185a613c69d0272) (w 0x1f9a614c5f90842 0x158c34e4c2b8746 0x30be0ca87e6985b 0x25fa618c04f0655)) (q (w 0x163a4bfc4d105ee 0x12ca619c595032e 0x114425944498892 0x163a61bc3a5186b) (w 0x30e6298861706a2 0x30ee1ba83790671 0x30f62f980c910f9 0x1a8261fc4531081))) (q (q (w 0x245a620c2ad054e 0x2e12457c55b115e 0xbe43384c438786 0x311e21d8c0a988b) (w 0x1402624c2c71201 0x156c4478c4b8b62 0x313e0de8594989b 0x232a628c0b90cd1)) (q (w 0x6f42804c538282 0x1433e4c55836a 0xbe41f14c579742 0x316e0ce859698b3) (w 0xf723dfc2f70f7d 0x2ac3344c5d8666 0x318607082dc98bf 0x318e1bf83750b29))))) (q (q (q (q (w 0x2ea2632c2951881 0x16542c889ef0a5e 0x319e15382ad0c5a 0x1c64634c4951755) (w 0x31b606d82dc98d7 0x31b2637c3790809 0x4e43334c7183ce 0x31d605c867098e7)) (q (w 0x2c6a63bc64d1255 0x4f418f816b006a 0x108e21185bc9637 0xf0c63cc2f707c1) (w 0x2abe24a8aae98f7 0x310423e8bc513e5 0x31f634e8bc58bb2 0x1d2c39a8c690ea9))) (q (q (w 0x5b40d7814698ff 0xb40594c8182d2 0x31fa641c99b12ba 0xfc0b44c8588fa) (w 0x322632d892e990f 0x86a5d2c5d91749 0x51a0c2c11b030a 0x2e2c08d816b0306)) (q (w 0x74c175421b9902 0x32361a784b29917 0x86a301c6030b79 0x199c337868f0d16) (w 0x32461798342991f 0x10141bc8c9388f6 0x192264ac3c30bb2 0x2e2c0b54b45968a)))) (q (q (q (w 0x319416e4c9782d2 0x1f9a64cca0518cb 0xd0a64dc7c706f6 0x11ec23e85f71886) (w 0x1fc442682609887 0x196c31082eb0b7e 0x234c0de8c9a993b 0xb5c4384c9b8f8e)) (q (w 0x1e1a64fc5e90afa 0x85c3504ca18cae 0x19c405b821a9947 0x11141a1868d0d2e) (w 0xd5c1888333062e 0x1a5c10d4ca5807a 0x329e26986c50d06 0x17641ff8ca50f1d))) (q (q (w 0x206a652c2f90786 0xf82654c2f90622 0x31ec1e183df194a 0x329632d82ee98f7) (w 0x32ae18e81370fcd 0x1c1c38c83810e35 0x31344798808995b 0x32c60ac8512995f)) (q (w 0xafe15c82bf031d 0x18944e4852913d9 0x2f8e0538be293db 0xf463d80870622) (w 0x17643c783c307fe 0x277e00889de9967 0xf404380a714b1 0x1e3c1e185d907fe)))))) (q (q (q (q (q (w 0x4400b816c996b 0xdcc1bd858e996f 0x32ce1148cb29973 0x17641ff803d14b1) (w 0x176462e83fe9977 0x17f46544cbd8786 0x8fc36282f30b7a 0xbdc5c581690276)) (q (w 0x19bc345867107ba 0xf0c2ec83ff007a 0x32a25c5ccbd0f1e 0xf465983dd010e) (w 0x31ec3c783c307fe 0x1ffc17985d90452 0x32f45c5816b0482 0xf7400c85d91976))) (q (q (w 0x31ec3c780871966 0x32ea5c5c3c30452 0x1c22659c78f0786 0x21243894cbb9336) (w 0x75e0eb869c997b 0x300a65fc2910e0d 0x32fc3854c038156 0xd0a661cb8b1983)) (q (w 0x18d4319837b0bfa 0x32a415787fe998b 0x1f2408781090f2a 0xffc01e8211016e) (w 0xf841ab878f0bb2 0x323a3ffc3c307be 0x1c1a647c01905ee 0x271c64e4b8b9716)))) (q (q (q (w 0x2d41608103138f 0x10ec3c787090cb6 0x1ffa64ec3c307be 0x32743ffc7c9021a) (w 0xabc5404c9d8152 0x84408487949503 0x332610482ea998f 0x32765c58c9d1985)) (q (w 0x331a661c54f09e9 0x32743884cc7821e 0x110c1458c9a993b 0xd5c2ec83ff0e32) (w 0x326e1e183df07c2 0x1a4464084451955 0x84c0d781950d3a 0x54116816902da))) (q (q (w 0x17641ff803d021a 0xf7c1f083570f1e 0x42464d42138786 0x84c6598215045a) (w 0xf0c1ff803d1806 0x14a109c5d90f1e 0x2a43ff4c9b80d2 0x84e64e8b8b0426)) (q (w 0x18ca3ffccbb0e0d 0x2e2a64ec5ff04e6 0x84e10983c31072 0x14642b784d51639) (w 0x1db4634877c9717 0xed41a54cab8e7a 0xd5c2228ca89967 0xffc01e83df07c2))))) (q (q (q (q (w 0x332e3c783c30bb2 0xc5c666c6ab0d91 0x1aac3014ccf8622 0x16f2301c311199e) (w 0xa243014cd18d92 0x8b40878891088a 0xf841ab8ccb042a 0xf0c2ec83ff07be)) (q (w 0x982109c21318f6 0x76434e4ccb8bda 0xd6c29f4cd383c2 0x115422186c699ab) (w 0x75e0ef81d699af 0x77e18b8333191d 0x84a647c08714b1 0x1b242114213996a))) (q (q (w 0xf8408783571952 0xf0c10887c907be 0x2922211c3170bb2 0x4343e44cb58276) (w 0x19bc2114cd98156 0x32441ee4cdb99b2 0x2dc0548cda9923 0x2f8c1ee4cdb8172)) (q (w 0x212266ec16d0666 0x1ec43b94cdf97c6 0x9dc2de4ce18eea 0x338e0cc811a84ef) (w 0x3376337868b19ba 0x16f430081950d39 0x32a464b8133047e 0x2f8c1ee833305e6)))) (q (q (q (w 0xc4418b86c919ba 0x17641ff8cdb18f6 0x19bc34586690786 0x84c3c780b9016e) (w 0xf0c2fc80d68c03 0x337a06bcbc708b2 0x185a2fcc3c30622 0x17e43004bc78b6a)) (q (w 0x336c63d80b9016e 0x1e3c1e185d907fe 0x336c63d80a70426 0x1764109878f07fe) (w 0x1e1431042138786 0x17b4166892a8bf3 0x299c30e87410a9e 0x192c3b846018c0a))) (q (q (w 0x1240ae4c7b8c9a 0x337601a833c99b7 0x32a617983191951 0x321a66fc39911cd) (w 0xd40b44c878072 0x321e64384050076 0x339632b86590e95 0x165a36fc6690dbd)) (q (w 0x339e49d834306b2 0x25d62f682c312e9 0x1c64674c7b50e35 0x196c3ba4ceb8876) (w 0x31fe63f864f19db 0x1e243a986550ee5 0xf0c1ef8ceb18fe 0x193c326874a98ff))))))))) (q (q (q (q (q (q (q (q (w 0x33ac676875499d7 0x20e40548c7e99d7 0xcf263fc2910786 0x40c5b44ced80b2) (w 0x11bc1fc83d90e22 0x1c425b4c70b08ee 0x10ec5b4870b0cb6 0x11dc14883c307be)) (q (w 0x1c640548c7f0426 0x23605b808c96d3 0x16f41bf85050d91 0x1b2c21183430266) (w 0x19bc3388cc7165a 0xa2406c808d000a 0x109459785d919b2 0xf7c1f083570422))) (q (q (w 0x163e481090786 0x12046c0b70809 0x165b482130152 0x2da4002810f16a9) (w 0x13542b78bca800b 0xb0c32140d98bd2 0x16419d44238bda 0x224400246cb8632)) (q (w 0x4ec28240058786 0x2374199821a9123 0x19c40458b2d880a 0xd0c345869505f2) (w 0xd5c21285d90d56 0x2d561e183df07c2 0x6c00a84131901 0x22c05d8a590cfa)))) (q (q (q (w 0xde41bf840509fe 0xf842dc85d916aa 0x1a2c0c240bb8786 0xde41ba8cec830b) (w 0x464381850d56 0x10941ab80bb0006 0xf0c2ec83df07c2 0x1d2c4ae872c8177)) (q (w 0x2ec10941858e76 0xd5c5bf40bb800a 0x1806300871a8827 0x180463d8ca10ee9) (w 0xdfc38c8cab15e2 0x10ec237841306ea 0x10ec58187168827 0x3192300c7130e22))) (q (q (w 0x334233ec1e501f2 0x5b2396c6290ab6 0xcdc4a68b558336 0x79c3968af10b22) (w 0x180438c4b698d56 0x2ec209847d16d2 0xd5c10984250bb2 0x104e1e183df07c2)) (q (w 0xde41ba8cdd0809 0x325c01d84048c03 0x1aac345831900b2 0x1c2a5b4c0010c02) (w 0x2c0c3a04bcb9906 0x1c1c5e5873d0e76 0x18c413982b29797 0x325c27f81370b62))))) (q (q (q (q (w 0x2e7c19b83310436 0x19c40428bcb0e5a 0x1ac434a868b07b2 0x1aa436684810d56) (w 0x17641ab8b690686 0xf8421283df0876 0xf0c1f082f90786 0x1405d84130e32)) (q (w 0x32b464240bb8426 0x104c05d847d0e32 0x2ee43d80050426 0x21c34586951659) (w 0x29640ef8404826f 0x1d020efc0190786 0x181463d899f11b6 0x86e38d87191956))) (q (q (w 0x17a439f8b1b03bd 0x28463682a31136 0x1814388864d18d2 0x86c0f3871b0bb2) (w 0x11bc1e180e307ba 0x1814211421b8e32 0x104e39987290e56 0x33ac2098cbb0e15)) (q (w 0x27423787190436 0x1aac09b81de8437 0xf0c00c82f316d2 0x104e2e384ee826f) (w 0x108e23d847d026d 0x2845f146b18bb2 0xf74395c6cb0e53 0x86c23e86b10786)))) (q (q (q (w 0x86e05d80050426 0x1ac62388475026d 0x1ac4396c44d07b9 0x2ec10d85d90786) (w 0x1ed205dc0050426 0x1464277421b98f6 0x1e1c26a85410d63 0x21ee10d877d0f06)) (q (w 0x224443d81e718c5 0x2dfc44dc37906fe 0x2cb61da84c89637 0x28124a7c0b7129d) (w 0x5b40ee81e7178a 0x1bac338801b002a 0x17645b486ab0686 0xaac5f7894f08fa))) (q (q (w 0x1bae17885d91636 0x1d2a58dc7b90e35 0x2f1658d87750f62 0x2f2e10c8bdf129d) (w 0x2f7e1e186c9188a 0x19c400d801502d1 0x4ec5ef4c459706 0x2da43558343188a)) (q (w 0x1bac5e2847d0786 0xd5c21d84250bb2 0x1c641e183df07c2 0x2f16008833e8dd7) (w 0x4e42028039192d 0x2f7e34286670172 0x165a632c0050e0d 0x25940b64c7f83ce)))))) (q (q (q (q (q (w 0x16f41078217140a 0x1764338866f0d8a 0xc640508019013a 0xff419983c311ba) (w 0x8f46384c81884e 0x86e362821b0b7a 0x15642dc89bd0c89 0x321609d88910a06)) (q (w 0x8fc502896502cd 0x1b142de820f042e 0x19c404e864d190a 0x259600c80870cde) (w 0x32d42cb819b02cd 0x31ec2dc833703ce 0x4ec6428503192e 0x205427a4c7b8032))) (q (q (w 0x85c11f854d140a 0x1dbc2de846b09aa 0x1db463d86c50436 0x84c23783d912ca) (w 0x14337867105e2 0x2e404386630d06 0x641e185d9080a 0x107c2138c810e36)) (q (w 0xbcc5bf421b8426 0xd2a10dc2130436 0x1c4440ac46708be 0xbc410d83711136) (w 0x1405d86eb0bb2 0x2dfa10dcc650426 0x2596210889b88ae 0x226e21083791135)))) (q (q (q (w 0x120436680a717bd 0x226c20280870842 0x1bac1e185d907ba 0x31941ba833898cb) (w 0xf0c10d83dd1136 0x86e10980050176 0x325412181390ce1 0x226e2ec82ab129e)) (q (w 0x31b40ea81dd18f9 0x2e463886690cde 0x645ef86e51136 0x1764155894f0786) (w 0x38c1ee489b97de 0x226e37583c31136 0x2ec44d821b0e31 0xd2a10dc213000a))) (q (q (w 0x1c542f48b610af6 0x1c6c388889b88ce 0x2d542c9487b90f6 0x2e1c34e887b19a6) (w 0x16f464b82170266 0x19a433186c50d06 0xc6419883330ce2 0x1b94240841f084e)) (q (w 0x11bc1e18bdf0d9a 0x237400c80a105e2 0x17e22c9c3c307fa 0x59a2fcc6051136) (w 0x1c442fc8cd319c6 0x109c2de8217047e 0x1b143418481083e 0x19c433486630d9a))))) (q (q (q (q (w 0x321404380b917be 0x11bc1e18593080a 0x164e38d8ceb0032 0x1ee22fcc4670695) (w 0xdc4388887b902a 0x1ac22c9c71b0b26 0xbcc35546b189aa 0xf0c6548bcb0d92)) (q (w 0x334a44dc47d08f6 0x226c2c94b558d0e 0xf7244dc5d90dd6 0x84c375859312ca) (w 0x86c1e180bb0bb2 0x164c61d80050c26 0x84c00286eb0436 0x164e30980bb0bb2))) (q (q (w 0xf742c9847d0e55 0x184c05d86eb0786 0x20c2395c213000a 0x101405c8019010e) (w 0x17641e1872b1136 0x86c00280bb0dd6 0x164c23e847b0c26 0x11f4649472b8426)) (q (w 0x17644658c450b26 0x2ec109872b0276 0x1ca41ee489b8c26 0x4ec465889b12cb) (w 0x1bac2c9847d0e56 0x1410985d90786 0x20c22c9c6130176 0x84c2c9847108ea)))) (q (q (q (w 0x32a4202472b8032 0x17641e1872b0172 0x164c23886130176 0x26fc2de472b8426) (w 0x333c13b86029137 0x2244a7840505e6 0x17641e1872b016e 0x11c423b86130176)) (q (w 0x91213bc2130b26 0x140c2b585b9037a 0x2242301c13b1122 0x9dc396472b862e) (w 0xf0c33285930786 0x32341a142778b26 0x164e00c867101fa 0x4cc044889b129d))) (q (q (w 0x1acc00c8c450ce2 0xd0c5e086c316d2 0x1ace238847708ea 0x1aca44dc0db0965) (w 0x84c2ec83c305e6 0xd3c44d46b3800a 0x17643598136937f 0x84c2388475000a)) (q (w 0x2f2e0cd811a8d67 0x1ace1e186b30e59 0x134c2de82750d35 0x30a45e586830d12) (w 0x6405d8137084e 0x143008c870006 0x134e2ec83c30426 0x10142de8333194d))))))) (q (q (q (q (q (q (w 0xf0c0ef80870112 0x109c00c80050bb2 0x1410985d9026e 0x323c637408989a6) (w 0x6410984d30112 0x325a044c3c30bb2 0x98c3844137806a 0x15b40ec859683bf)) (q (w 0x22454f44d38b1e 0x1012044c3c30176 0xf0c344c0b90632 0x19440fc469b8bb2) (w 0x17a42b785190776 0x1d543a786fd0ea2 0x67429d41f98e9a 0x40c5a7472d8c2e))) (q (q (w 0x134c5e58166969f 0x325c19b872d19a6 0x84c2138005047e 0xa8435044d3842e) (w 0xccc64b813317df 0x16f410b84d3080a 0x1b141a18683084e 0x198c33786e31886)) (q (w 0x84c34d86710cd2 0xf0c0028bdf0dca 0x19545a744278bb2 0x1c6c38b86f90832) (w 0x334a0fcc71103f2 0x1740fc8c63051a 0x11f430086691712 0xfe41ec80a1084e)))) (q (q (q (w 0x84c23785d90786 0x641ed80890d66 0x2a7c17982770e32 0x22613b87190786) (w 0x1cb20fcc5fb1309 0x1b744d9885b0b62 0x19c446e831700b2 0x2844df83430d3e)) (q (w 0x112c109847108ea 0x17641e18afb0032 0x41c0e98166884f 0x222269c23905ca) (w 0x19c46484427884e 0x2e0c46589df17c6 0x11c421380bb0276 0x84c2ec83c308ea))) (q (q (w 0x4dc20244278112 0x1a14333831f027a 0x1c244d18716826f 0xc7e109846f0e36) (w 0x134a2fdc1030e21 0x30a414685331252 0x2741098481063e 0x28405381370d9a)) (q (w 0x77c1e185d9000a 0x101209bc5fb12b6 0xc7e1bc8601191e 0x109c04481370e15) (w 0x176410980a7063e 0x108c00287070786 0x17641e1845907ba 0x231209bc0050426))))) (q (q (q (q (w 0x157c15a431f8cba 0x16e4301828d048a 0x4ec448850306fe 0x2f7c37286ad062e) (w 0x277c10986711886 0x4ec5c188cb000a 0xf0c2ec81370112 0x220c044c2770e32)) (q (w 0x9de22587aa826f 0x1baa15ac1d305c9 0xf0c09b80bb0cca 0x22604480050426) (w 0x22205dc0c504ad 0xaa435041378532 0x2845b485928847 0x12cc1ef83dd069e))) (q (q (w 0x17641e180fd089a 0x84c2388475000a 0x22604481370436 0x4de29588a51239) (w 0x86e1e188490111 0x86a213c9a30e11 0xf0c42444d388b2 0x42c1588ba88b27)) (q (w 0x4e464382170486 0x1d2a300c0b9165e 0xb40cf460399c2 0x322439d818512f6) (w 0x17ec0ef87191976 0x14226870b0e0e 0x134c04484d902c2 0x86a0c2c21b0876)))) (q (q (q (w 0x1ca41f0419f889a 0x142698cac8d37 0x1d4c3dc8754800b 0x10ec2698603000a) (w 0x1ca2002c21b033e 0xbdc04446018c02 0x86c2ec86008c07 0xf84109800508fa)) (q (w 0x2240c283c30c06 0x2bc2002c21b08ae 0x17b450941858ab6 0xde41ba88648c03) (w 0x224210845716fe 0x180e109819f0436 0xf0c32386cb0d35 0x86c269808909b2))) (q (q (w 0x134e301821308fa 0x1c5c0f38c6718c1 0x19f437c81011562 0x11bc38884570d56) (w 0x108421d819f0112 0x180c109847d0436 0x1b42002c4d3000a 0x38c1f04089830e)) (q (w 0x14382419f87ba 0x86e1088b2e8427 0x1974103891105d9 0x134e55c871285db) (w 0xf0c1ef809d0426 0x2a438346038b26 0x1c2c3d586030c8f 0x2c5c3048b308c07)))))) (q (q (q (q (q (w 0x7c444687db0fe2 0x1f6a0ddcca50376 0xae617782e90572 0xa0233ec2d71555) (w 0x5240c7822301ce 0x5264d98b2281cf 0x84a34fc2930e31 0xa6430146b384ca)) (q (w 0x146c57146cd8e32 0x13ee27d81448da3 0xa0e141828f0d41 0x2741098b131979) (w 0x1882147c3c30f56 0x17a45b0857b0bf2 0x21022fcc64d0c0a 0x1ca630186eb81fa))) (q (q (w 0x1cb628f854109ed 0x22361e18ca907b9 0x107c2fc88dd0e29 0x1b3423783fd111a) (w 0x223638883c30e36 0xd2c5b085811229 0x187c23385c50a9e 0x193430287b9046e)) (q (w 0x232e2a6834a914b 0x1b3c240841f1149 0x223420280b90cd2 0x6404e846f0bb2) (w 0x1ca4050871b0e22 0xf74178872d0e2e 0x84c2c987130246 0xf0c38483df0d9a)))) (q (q (q (w 0x2e436f853e883f 0x318c202858f03c6 0xd041bc837506fe 0x1cb438b80a1083e) (w 0xf7c1ee801905e2 0xf0c38487130246 0x1b3430986030bb2 0xa3e14785930426)) (q (w 0xb3c32281d101e9 0xd0648a818f0bd2 0x191220fc2d71559 0x191c1ef448185ae) (w 0x1912147c3c3051e 0x107c1a045938ab2 0x12cc1d686f88683 0x180e226828e883f))) (q (q (w 0x1b3614784590e31 0x193438b89770c39 0xdd41bf871113f6 0x108421d845716fe) (w 0x180c3668605051e 0x180e09186d0851f 0x63a366c68719ad 0x16f20f9c1f303fa)) (q (w 0x48c5de41fd89f6 0xb44165818e89f7 0x1b462688b228d9f 0x1c2a147c28f0e35) (w 0x7ec07346df995a 0x39e16182e703e2 0x29dc38b813709a5 0x9dc501809d01ee))))) (q (q (q (q (w 0x1c2c36f87cf0896 0x20e410980050e0e 0x9de1478a5d0786 0x300a24dc49b0ba5) (w 0x138a269c3ff007a 0x35c1ef45d3820e 0x11641e185d907fe 0xc5c38a40d7851e)) (q (w 0x12543dc845f0bf2 0x17641ff80d70e32 0x9dc14787110786 0xc44654869a81af) (w 0x165213bc4450786 0x35c38d428f8abe 0xc4610e8b0881af 0x1a6e15481db05b9))) (q (q (w 0x280a394c7ff0e15 0x1c5a396c47701b6 0x196437c80f7108e 0x52c029806105ca) (w 0x3434982e700e2 0x47409087db031e 0x8cc11c821f0442 0x1c2c3e7872d0e32)) (q (w 0x84c002809d0e0e 0xc3c23b878f016a 0x19941e180d71042 0xf6c45d40538786) (w 0x8e4389810710ea 0xbb438b809d1572 0x84c2fb87110bf6 0x220c38580d700a6)))) (q (q (q (w 0x143e740718e0e 0x1c603882ed8e0e 0x1c640ddc65b0375 0x14c03885fb0e22) (w 0x53c05d40538426 0x1c1c029870a80e3 0x18ac15881fc80a7 0x14a05dc2470492)) (q (w 0xa040c7405385da 0x196c08182b883fb 0x199642c850e85db 0xf72396c1fb0d25) (w 0x1aa433382ff04ee 0x6e401f81450d1e 0x10143d0824309fa 0x4419d42778786))) (q (q (w 0x20c23dcc2f907c2 0xe8c5e247db85f2 0x1bb417f856907c2 0x1a3c34b86a90cce) (w 0xdec27e81b9028a 0x2dc31a8be90bfa 0xf400282ab0faa 0x1e3c2ec83c307fe)) (q (w 0x2fc00642ff81ae 0x20c658887088ddb 0x1f6c1f048838426 0x1c544ea86d0911b) (w 0x1413b46d18e26 0xaac4a7847d08f6 0x259213bc5d901ae 0x11f423d83c30fb6)))))))) (q (q (q (q (q (q (q (w 0x2e42ec82ab129e 0x220c029827701ae 0x253c13b80b9111a 0x14c1e188830556) (w 0x35c23e847b0bb2 0x1c5436c87129107 0xc3c46e82f70db3 0x1c242ec83c3080a)) (q (w 0x2c2427d86d0911b 0x1acc44680b507fa 0x142ec8709043a 0x11f423d86ab0d2a) (w 0xf843d5835701ae 0x1f6a368c3c3013a 0xaac13b894f0172 0x220c04e83e10da2))) (q (q (w 0x84c2ec80530786 0x9de06b847d08f6 0x245a368c5630c61 0x1acc18847ab8b62) (w 0x84c18b87090e2a 0x17641e183ff016a 0x9dc17f82770f1e 0x1c2a029c70700a6)) (q (w 0x132213bc71905da 0x14a17fc657075e 0x221402946b38522 0x22162b185909107) (w 0x1acc38887c304ed 0x220c06b8477000a 0xf8213bc2130e12 0x17641e1878f09a6)))) (q (q (q (w 0x104a269c27700a6 0x104e533851f0a82 0x1ab634c86ad0565 0xffc18783170db1) (w 0x134c17b85d90786 0x84e109870904ee 0x2c7c2de822b0d89 0x2ec12386970c56)) (q (w 0x17641e183fd062e 0xce205dc47d0422 0x1f6c1a1822b86a2 0x10143dc80b70ce2) (w 0x86c00285d90176 0x11ec02982130786 0x3312002c0d708fa 0x19c4334869d0562))) (q (q (w 0x8b464e801b0332 0x2dc3f583db06ae 0x1764002883f0f1e 0x35c1e1821b0422) (w 0xf0c41b821300a6 0x28c4175400580a6 0x2ee453850e80a7 0x19ba06bc46f11ed)) (q (w 0x47c1134213801e 0x89e2b9850e823f 0x132213bc49305fd 0x195c533435186c6) (w 0xf6e1b2830a8787 0x134e1188529127d 0x13c2315c86310e9 0x143a34bc4f31676))))) (q (q (q (q (w 0x2212359c6310ab2 0xbc59d46d99312 0x63a3c7c4f309e2 0x8cc11c821f023a) (w 0x157c09f85008f73 0x20de2988bd68fd7 0x20fe2bd85e916c1 0x10ae1b5842b08d5)) (q (w 0x143a431c1db1109 0x15641df4883925a 0x229618b8510911b 0x23de07a81d10c91) (w 0x32488c3191035 0x110c3f348a39146 0x6d44c1492988aa 0x25ee4e5853a92cb))) (q (q (w 0x2f02168c2d104c1 0x50440e49858d22 0x2236187888c937f 0x19d24e5c3ad0b29) (w 0xa9421146858d0a 0x27560f887f08847 0x99c15c860501cd 0x1e2e2ef878a81cf)) (q (w 0x17e4501c45f0c41 0x1cb417445f98c0a 0x1fc2396c10305de 0x2d465741c38386) (w 0x239a509c5df0806 0x2d5c15e4a9f8752 0x19041c9892a857b 0x12fc49746418c0a)))) (q (q (q (w 0x257c3f84aab9142 0x24cc0fa81ff0c12 0x1a4c175495f85d6 0x220607f8880955b) (w 0x245255cc7fd0da5 0xb5e49582d71586 0x1a4a48ac5e316e1 0x24ae30f82e70a92)) (q (w 0x13c4018898d0615 0x13542a0851909de 0x2b8e2be850e9587 0x2c62215c42b0fa5) (w 0x8740a88b41057e 0x99c1764afb84d2 0x2c265a082be85db 0xf7a4eac9d505d5))) (q (q (w 0x28845184b1788ae 0x63c42c8ae2963f 0x151c2d44ae38bd2 0x2cbe2a4818e9647) (w 0x2232530c57714c1 0xb3c3dd488d8262 0x2cc640c833a8f77 0x171c3048a09031d)) (q (w 0x2a1e28c8a869677 0x267a438c58310e1 0x171c0964b4188de 0x1904438412d8c3a) (w 0xb460aa82d08c3b 0x216a438c54f0c49 0xe8c19c4b4f80b2 0x2da60ed828296af)))))) (q (q (q (q (q (w 0xb425b8c319191d 0x10d41eb42d18be2 0x20b414080998132 0x1640b542238446) (w 0x10d610e86f68503 0xc4237bc41717d5 0x19344fa431184ca 0x27d62f38b82905b)) (q (w 0x2aba5bfc5d50f8d 0x179c4a74aaf8202 0x2bb62f08aec929f 0x2872504c5f11411) (w 0x178c5b94a1d8942 0x22462f2889096e7 0x6ea5c1c5dd182d 0x179c34441bb84d2))) (q (q (w 0x1fae2f287ea8d13 0x22aa15cc2670571 0x17845f448ab8bc6 0x2f162f38c529713) (w 0x2dba5ebc5dd1899 0x196c5554b6f827e 0x39e32780e69557 0x29223d0c5d50f41)) (q (w 0x177c53f4a498bca 0x1cb632d872c94ff 0x17e25b7c5e516dd 0xb3c51245f98c9a) (w 0xb5e24a82d697bf 0x19c25f1c3850a19 0x16c40d4be980b6 0x1824597481b8746)))) (q (q (q (w 0xbba597c6210c4a 0x9824ecc61f13b2 0x16425f5c5bf0b96 0x206c19d4c03833a) (w 0x2f7c59a481b8672 0x2f7e3258605193e 0x15b24b7c96f0fa5 0xec4264456d909e)) (q (w 0x2e244468634909f 0xc2a446c4771042 0xaac4464c1786be 0x9841518634911b) (w 0x144c1df85cd0ab2 0x2084201830f016a 0x63a621c4770be2 0x171c310496992d2))) (q (q (w 0x51e01b8146989b 0x314e23084690695 0x1c6a632c2c30c81 0x319e237847712ea) (w 0x2204637c0fb0df1 0xbac0fa87f09103 0x1fc65a0878683eb 0x1c2a5a0c1f705d5)) (q (w 0x5540c74c718522 0x1c4c130854f18f7 0x14a431986d30546 0x18942e585f50c12) (w 0x31f62f887050c42 0x31f432c8a730e2d 0x12bc21d87b10e36 0x1c1c2ec8cc118ce))))) (q (q (q (q (w 0x1be41608cc89903 0x31f2642c0f701f6 0x1c5c63385d9188e 0x31946294c47990a) (w 0x311c38d8c7d8f62 0x311e002870d0be2 0x1c5c38d80e11815 0x320462386590c9e)) (q (w 0x1c246608707016a 0xb1c64e8bf49903 0xdcc3d8871b0f96 0x12bc5d684b10876) (w 0x2eca5fac4030792 0x145c175855903a6 0x311c128824f0e2e 0x13542f88881190a))) (q (q (w 0x1bcc34e488181ee 0x1f2c1638c9d037a 0x2fd4440864f0e36 0x424086810f0e26) (w 0x10043d1830f045a 0x33046338c810806 0x176438387050e12 0x281e0ea8a069103)) (q (w 0x2fd632b864b0ee9 0x2da66208b6905b9 0x311e249806d01e9 0xbba640c2a303e9) (w 0x13220e1c2e90386 0x145c1c683850bf6 0x63c1a581550afe 0x1b4c389854f0a9a)))) (q (q (q (w 0x188429486090c0e 0x1c143838a99189a 0x1c44232865b0be2 0x1c2466080050e1a) (w 0xe8c2c742ef9102 0x1354092824a9103 0xefc3cb886c990b 0xb1c31782a30ab2)) (q (w 0x17c423b8c430b66 0x313405d891890db 0x1a8205dc2a30c42 0xd72621c285052a) (w 0xd7629682f50746 0x24f623d83c91279 0x2e941a1852d1101 0xa2414d86a09103))) (q (q (w 0x2d7c17d87ee991b 0x2d45cc4115822a 0x2da40c182828fdf 0xa0e06282d08307) (w 0x2da655880f90df1 0xa8c28b85cd1631 0x1f2c163830f0ab2 0x2e662f884030802)) (q (w 0x544176871118ce 0x39c38d82670bb2 0x1c240a88cc10fde 0x2d7c5d740e785de) (w 0x153c01d81b90e26 0x2094123894f0c62 0x5844ea82a30d26 0x1884312826b0bea))))))) (q (q (q (q (q (q (w 0x8ec2f385fb0386 0x1ec438d87070422 0x13e4253865b08ca 0x330407380050e1a) (w 0x156408f866485df 0xfbc3178a4709d2 0x17242fa8609154a 0x18843128c4d0b7e)) (q (w 0x15c428e880a89d3 0x12b41a587170732 0x10ec23084691816 0x1c341fc841b09d2) (w 0x13a63888477000a 0x12b407b843b0385 0x22fc37c83a90962 0x8ec23b84e904d6))) (q (q (w 0x179c17787111982 0x190462940e781ce 0x17a40e1c2c90f62 0x1438680e70e36) (w 0x38453940e79982 0x1002332c4771816 0x179c05c8249007e 0x1c5c332871a8fdf)) (q (w 0x1c4407386590c9e 0x4b2073ccc105de 0x17d4359412d90e2 0xd2a177c5bf0b8e) (w 0xc14289850f071e 0x182430383f510b2 0x146c26a85bf0b92 0x17d44668bda8ccb)))) (q (q (q (w 0x27a42ef85c70b96 0x2ac2359c5f50bbe 0x2d45cc480b8202 0x2336182834a90e3) (w 0x14742ef815110d9 0xcf417a891090db 0x2dd419d4911867e 0x1bcc1bd89f093ab)) (q (w 0x27a62ef84010f96 0xb1a359c1550d65 0x27a43e58403037a 0x156443b47cb8bbe) (w 0xc644ea83fe93d3 0x1b1c33886f3006a 0x12241a5834d0686 0x253218cc46f0926))) (q (q (w 0x24440b683590336 0x23fc40c88bd11d2 0x1432379c7170df2 0x16fc2e3851702e2) (w 0x1bcc382872d0c42 0x184c1d88389070a 0x196c002870d08ca 0xf2420141718732)) (q (w 0x7d437948bd88f6 0x184c18c84c90732 0xe0c002870d08ca 0x196c08185df0e2e) (w 0x1bce17687050582 0xf241ff8b710805 0x29404f86f308f6 0x1bce2ef809d0476))))) (q (q (q (q (w 0xd8c30381710695 0x1c342328a990c42 0xc64264865b000a 0x40c002870d08ca) (w 0x19bc64641718cb6 0xf245d2821b0ac6 0x177c38b838302e2 0x1bcc04f80a50e12)) (q (w 0x39c04e8cbf0e16 0x5c6388871b0e0e 0x188210dc0f716d1 0xed41a583198c0e) (w 0x40c13b86570992 0x151c54c46f388ca 0x9dc37984890696 0x119465f870b0206))) (q (q (w 0x5c432b80050e1a 0x14d461641718e22 0x334c1d185970b2a 0x37460546f38d8e) (w 0x5c438b847714e6 0x2f8206ec0e70e36 0x1bbc41049118796 0x1f2c52c803d0d96)) (q (w 0x27427c80a5013e 0x8ec23b80050e1a 0x1c1425383f90836 0x161c38380e710da) (w 0x177c25384e88d97 0x1b5438944e98cb2 0x1e9417885290a82 0x24f436343f787ee)))) (q (q (q (w 0x12b406983a10736 0x1c141fb843b095e 0x19a4385865909d2 0xfe420d80a50522) (w 0x129c002870d013a 0x11dc2ef87ef1222 0x37436587090422 0x1c1c38d80e702e2)) (q (w 0xac4099882481a7 0x17a43278c7c81bb 0x1c3432781c281cf 0x33040b8c5e9000a) (w 0xc9c46641c381a6 0x181c17789190a4e 0x13a605c897287ef 0x2342365c2d1031d))) (q (q (w 0x1a8c50046ef813a 0x27c052866e8f4b 0xc361868b068f97 0x22723e5c7cb1919) (w 0x182436548218a52 0x1894310854f0b96 0x22762f68c648d97 0x260a4b9c0a516bd)) (q (w 0x3ac3fb49d58536 0xae44ba82670c3a 0x2d8a075c2c90bda 0x11843d8461d8422) (w 0x19124f8c5750696 0x291416489f10936 0x2806230834a93e3 0x2b041a584610c41)))))) (q (q (q (q (q (w 0x63a5b4c605148a 0x19f45b482cf13ee 0x22aa33eca450936 0x1bbc36a49f78276) (w 0x81c13482e68ddf 0x27c41c0873096d3 0x9a408e823096e3 0xfb61f684f496eb)) (q (w 0x24ac34985cb16e9 0x24ae103826916d2 0xfc25b4cb710e35 0xf3c2e84b718836) (w 0x2e6652383ee96eb 0x23325d7c5c711b5 0x104e53384130c0e 0x1b3a533c007148d))) (q (q (w 0xbc436a4bdb96f2 0x18942e4852907ea 0x2f8655c809d0c42 0x2aca616c3930b49) (w 0x11943104c65890e 0x9de2fd827698fb 0x151c31086070696 0x27b2647c4651532)) (q (w 0x234631085c911a2 0x27b623289fb0e35 0x1c6c3848a6112d1 0x31f2530c46516f2) (w 0x58c3784c918c0a 0x44417d84e48de3 0x2b061648ac09927 0x47c0f98af5031d)))) (q (q (q (w 0x147c2a085c70c12 0xc66232831883e7 0xd2c2a383b50b49 0x1c5218cc2070632) (w 0x15642b98af596e6 0x1c4c2328b2f0632 0x32562328b1a8633 0xc362328aa50619)) (q (w 0x2afa0f9c1f30825 0x301c3894abf8ab2 0x5c438a4c078e0a 0x32b43d48529180e) (w 0x3d20b8c6270c26 0xc9c28b4095812a 0x8c20abc57f02ae 0x9a431081230b96))) (q (q (w 0x222415185928f53 0x327604780b0980f 0x2c561758b150a1d 0x5b264fc2631911) (w 0x2c1a650c7011032 0x119446688cb15d6 0xbd45f989929197 0x1344087883b136e)) (q (w 0x20fe248883e95d7 0x1a82583c46f0801 0x27ea652c66f055e 0xb1a653c34b08c2) (w 0x22ac3c989010482 0xf242b28aea9157 0x11dc654c90116e6 0x1c142c386130e36))))) (q (q (q (q (w 0x8a406987149957 0x11ec5754cab9956 0x70c1b8876f1952 0x1c8c5f08c530eea) (w 0x19f42c386131956 0x34c3bb4aeb8452 0x2bae57587128eef 0x2da63aa858716d1)) (q (w 0x2e62397c0d30e5d 0x234431285c9015e 0x152400f4b998c42 0x15c4104806d0b4a) (w 0x3dc38a834b0df2 0x12b425783990752 0x11dc5cc843b08d2 0x1cbc20d870b0d6a))) (q (q (w 0x2da43828bb707f2 0x228235acaeb0cfa 0x10ec25780f703be 0x1c1c20d870b1732) (w 0x2da423b86b507f2 0x106e388867d15d6 0xb7235ac3a11869 0x1cbe62182a903aa)) (q (w 0x2bae4a986ab1931 0x27342588bad0736 0x310a5b4c0fd08ee 0x1aac5bc8969035a) (w 0x12c4257839b0876 0x1c8407e89530d6a 0x1c6a5ccc3f90e4e 0x106c5cc8b6996d2)))) (q (q (q (w 0x106e38987110cfa 0x1b9450589430ad5 0x26dc0b1889e8ad7 0x13362ec84cc9287) (w 0x2bae2588bad15d6 0x2e6638d85410fa5 0x18bc2ac8b1f0b49 0x11dc2a088db0bea)) (q (w 0x12b41cc85d90e16 0x2e6423b87e10876 0x1f4c38d4be18836 0x2e6423b8aa8986b) (w 0x106c5f087e10876 0xe9c2c7441b8e22 0x23d42ad89429553 0x1bd606986f49287))) (q (q (w 0x12062c0849b0901 0x20224dc0f712f1 0x1bbc55c458185be 0x14a42e486df0ddf) (w 0x1ec431286210efa 0xb245b349798c26 0x2e6607b87d30aaa 0x12b45cc83a70f0d)) (q (w 0x27c3384b99895e 0xd3c2db8343190e 0x1b4c36a84e3132e 0x11c423a85d9021e) (w 0x1b5613582e68da7 0x25d42aa81a30592 0x16024cbc46f0fa6 0x3fc0b6895f00aa)))))))))) (q (q (q (q (q (w 0x1c0c2c688bf00da 0x1ccc08783ad0da6 0x265c3be87870696 0x9ac4ec45818732) (w 0x163607b860512ea 0x257c4ad80db1445 0x1df439980fb0e06 0x160425980f70b1a)) (q (w 0x118421d8b9908de 0x1606382897908d2 0x160430982290dbd 0x223c3bb45818e16) (w 0x17d423b86270ef2 0x1bbc37a458d8c42 0x189429486270b1a 0x11dc2ec862f0b92))) (q (q (w 0x1be22c6c6210bea 0x11dc377c717108e 0x1bd407f81f48deb 0xd1425280f28deb) (w 0xbac0c78555038a 0x1bd406880f716ce 0x18cc1518b71015a 0x17d430486070b1a)) (q (w 0xfe431286210b92 0x11dc31387050bb2 0x1552252c41b0b02 0x29fc398458d96ce) (w 0x138c270810f069e 0xe9453f434f858e 0x15540c8834f0ef2 0x17d42d8861f0a52)))) (q (q (q (w 0x11dc3198939058e 0x1c542ad8716869f 0x187c2fa862f0386 0x3dc1a782a30b1a) (w 0x11dc2ec84af095a 0x1fc036834a869f 0x18cc2fa861f0352 0x257c15182df0d26)) (q (w 0x3dc1cc88a118de 0x11a41a784af095a 0x1764252843b08c2 0x106c2c084770e0a) (w 0x76c62141a98e16 0x1c74355842305ba 0x12cc4cf8471074a 0x64407e84a3095e))) (q (q (w 0x10ec629855506e2 0x18143e9862106d6 0x1c845f241db8e4a 0x76e1fc872503b6) (w 0x190c5db85e90efd 0x39404e8990869f 0x1f9c3408355019a 0x253c0ea82851886)) (q (w 0x1cc41a782a305ba 0x11c43f886d30e82 0x6440d3837108de 0x15541a584af0966) (w 0x14a41b5843b08c2 0x1e1c30287d30c42 0x3360ed82d90ef2 0x1104072c6ab1885))))) (q (q (w 0x18942948591037a 0x12c45d6843b073e 0x7560f382dd095e 0x16441d281bd01c9) (w 0x79c312852918fe 0x16442948c3481cb 0xe940f387e7037a 0x9cc14a847508e2)) (w 0x11c4072843b0966 0x79c16e81d508ea 0x33607e81db019a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(15,62871669684270893737582734),(41,9445818439365111005344),(56,855785096552456327),(58,113260906021007),(68,192968183365676),(70,4353823459647710224403),(74,8191336257911895883918),(75,100067639189659),(76,117661972979867),(93,23386858736341294033610822425920878059817255559286),(102,42540427909027167293309299811494322241),(105,1144053409076641879),(107,9408965512751395758175),(108,1148550411634647206),(110,4686004449718382747689),(115,9408979015305484837047),(117,633902378470248625022631862441),(138,55528894136325),(143,9335097462319832473769),(150,633901773380113489856956891304),(155,55617266090229096805867612),(163,10847144912193109417993),(164,727944410211952903635519995927),(171,9076838540037728886919),(184,631425893006363290132509163607),(185,815249400968585364),(193,14905541230836763238432),(194,4685981958110337048617),(195,220455974060076),(207,5704925252),(212,5192923325111742849687566240374848),(219,531454995955310607),(221,9335065917328211648672),(225,139103724535895),(232,131957436235919),(235,1783457341564592145),(237,42540427909027167293309283867904450600),(239,106115288703030),(245,62129789476881),(247,33852284393686771224117264),(249,633901773933556344464890044585),(250,77380587498735597859897489),(252,4612217497064990793783),(254,9224227818652189425818),(257,77380587593332631719485585),(265,222660030251014),(269,76473450434700800017571873),(273,619039843447665090482360770743),(275,74357830281905344559308966),(277,51132458647620),(289,34088551759894),(293,8560320698775009263749),(298,105014636109975),(299,855785096552431766),(303,9076653869361651949718),(315,76473450434699699634577504),(318,1148524020133961878),(319,1108009767241474203),(320,26391030841351),(321,1040432131183337607),(327,508963388110798895),(346,869299194036486193),(347,4648863265240792809516),(348,1153027619761234080),(350,1148557008569901247),(351,106115691372716),(355,69825297276990),(358,140200551833772),(360,1040432131183337622),(361,8449437547608159715461),(363,9445881522749001474273),(374,1139534413736370345),(375,75868655510490963856244798),(383,76473450434700800018735264),(390,76472970819351584565772492),(392,1040432131384615062),(396,42540427911503047814804624100461715543),(399,8892344059559316725920),(416,77380661375799826956157078),(417,224306412503116),(424,77379997225459182223335584),(430,508962289404715020),(446,38387453479846891496267846),(448,140204712665269),(449,69826572378191),(451,9445746396616225054880),(478,131956429430928),(479,1071984270166769830),(481,9335178533710396661980),(493,121510263562372),(502,584376917884796161217141293220),(505,972894631594926228),(507,2821385950992038087209507843619720973240942654),(512,51682885550102),(515,4353895510643671613462),(518,999917878962077846),(520,9076770979996205965462),(521,633901773564567414846898421929),(525,77380587593328234008477783),(527,648580475258634272),(529,1819489987813892140),(530,52232909922324),(531,9408924967160811790390),(532,50583642480708),(533,77380661434347725046653140),(538,959367338091946117),(542,1837521980522930254),(548,436895898468458528),(576,1153061706232594607),(577,4649007398023202455628),(589,1153061705292840993),(614,4685909891720273322016),(617,9335043394382272430189),(628,4353823444802960957447),(637,125906363785385),(648,572019281996062790),(650,1026939476591943827),(693,970583076095590595141503926313),(694,38085258954455229361668140),(713,1153061707239112815),(727,69825297104947),(737,63777626210742464689619076),(745,90716957876322),(764,1148557008704381150),(765,12953329760),(768,9445881521098123042988),(769,1040457421158785193),(775,9076816018191838306482),(782,4353895502397200211990),(789,4612194984565687418948),(794,69826371108926),(795,139104060407995),(800,9445881522749001294014),(802,1153061708313116862),(803,12080291861),(817,213856219611140),(818,5132071145447509560596275303620756),(819,216055242866692),(820,218254266122244),(821,1153027619828392103),(822,213858904293420),(823,222652312633348),(824,224851335888900),(825,7748447747163028619411),(827,3186967),(829,3252503),(830,1153061709319905493),(831,3350807),(834,2400521),(835,3252517),(836,47834259185671),(838,3350821),(840,3252519),(841,12953575596),(843,8560320698774942154884),(844,216057927548972),(845,508942495712141344),(846,217707194990636),(847,16911966261),(848,222105241501740),(849,224854020571180),(850,167679415926828),(852,216060075294796),(853,222657145061452),(854,2361467000100808409132),(856,1085497268072390852),(857,75868618400834982125486167),(858,6510190624),(859,3252549),(860,3187015),(862,3252551),(863,3318087),(865,218259904036963),(866,224307217989731),(867,217709342736460),(868,222108194734179),(869,77380587548294986983727254),(870,1319623416538112078),(871,12819292332),(872,4686022498755535159343),(874,77378373754332715907678376),(875,8560329705973257527462),(876,4686022498755535536175),(877,77380144857964065217847501),(879,69277554573364),(884,9408668240540568223894),(885,62128917282881),(886,100615448477828),(887,1080943081916448800),(888,2048766033420227541992927238889511),(889,119688342123799251673104425),(891,1139534415213011077),(896,1080943079768596521),(916,81368155865140),(917,4353927053985152688169),(918,1139534413736378537),(919,1819489987276906528),(929,138550679445558),(957,125355601207437),(962,1157494381789184064),(965,572013783833829458),(966,572025880072405054),(967,8560320698774942154901),(968,563009333223923780),(969,56631157776406),(970,21103522817663573781386730943262277636),(971,1071984270166614182),(972,4686036006804967137335),(973,72544293892951421138411689),(974,1153061708313116883),(975,77380144799411771899838671),(976,572017629976780822),(977,51682885394454),(978,33854018585804027250196524),(979,531458844581601302),(980,77380587539282838114705577),(981,572019281996046398),(982,815249400431542409),(983,531485236082286662),(984,140204712886465),(985,192970331111500),(986,140754603188444),(987,120954735788096),(988,828761848916811924),(989,17114325164),(990,1148519072331514006),(991,55531042136100),(992,1148536114828992690),(993,101709120978984),(994,7932955736791659724950),(995,572025880072536158),(996,30240126828564),(997,29140145315846),(998,140202833617080),(999,101716972797992),(1000,572025880072536126),(1001,140754603188460),(1002,572024229194113079),(1003,69827377872958),(1004,387322213545590788),(1005,3320796782121629925382),(1006,30240126607365),(1007,76473781971622239651889184),(1008,1153060609002873052),(1009,140754468831411),(1010,69827176415294),(1011,3320765255823988736044),(1012,117110337872019),(1013,508963389318815791),(1014,1148541612990840974),(1015,423386197420032007),(1017,9445602261634590703764),(1018,1153060609002799309),(1019,7010591510958125162646),(1020,125352715100269),(1021,118210453495989),(1022,140754468700269),(1023,106112804634676),(1024,1139534415481462938),(1025,77380587521269540660576461),(1026,46733808001044),(1027,140204712927445),(1028,572019281996005438),(1029,9335137992517187502225),(1030,572025879535558743),(1031,7932928714643804045462),(1032,571992890495352870),(1033,33854018585810625662386222),(1034,139103322218702),(1035,9445881522749001547998),(1036,9664012297),(1037,279801652587444636142385905670),(1038,2140029502323630850052),(1039,76171182117838041390874820),(1040,1031448570488528965),(1041,7674638247921714266145),(1042,531458844581601318),(1043,486444290798026772),(1044,486444291267928132),(1045,101167352160404),(1046,9408979023553701355727),(1047,454892702644117542),(1048,99517144924214),(1049,69827377856604),(1050,9335160511064878760114),(1051,37783101318059662709833774),(1052,53332018872373),(1053,463926291520200745),(1054,1026926273861558336),(1055,1148557008704381135),(1056,62128917282848),(1057,9445818464106941382829),(1058,140204578291884),(1060,55531511914578),(1061,414377898519330836),(1062,1153027619224346784),(1063,77379554490089513927573649),(1064,1026920776303419446),(1065,563017029805252677),(1066,81919790981188),(1067,101167352160420),(1068,1040433780048076967),(1069,62128917102600),(1070,62128917102660),(1071,4353927053983474966566),(1072,563009333223923732),(1073,572019282331312175),(1074,55531042111558),(1075,267425577478554614063253798956),(1076,436895898602676292),(1077,53332622876704),(1078,72846303851795110653861975),(1079,122606351818844),(1080,4685692235692474134388104879652951),(1081,531472589483565078),(1082,563017031214735452),(1083,1148555359906676919),(1084,9224480046622218576019),(1085,140204712927438),(1086,9076811516241478590614),(1087,972895731307806868),(1088,123315119582654135857242190),(1089,609136625549358410579149946928),(1090,572019282331172911),(1091,9445818464106941358256),(1092,495452589698629654),(1093,9445881489759491326097),(1094,574473998380409084108373237815),(1095,572024230469492830),(1096,495452588557656105),(1097,74357239914028594649227462),(1098,972895730301067411),(1099,55531041751060),(1100,9408965501208202059959),(1101,53332488618005),(1102,9445881522746383933623),(1103,60480052568102),(1104,633901773084789919550507647136),(1105,74356280539203979342659716),(1106,572019281996062807),(1107,1144046262788087982),(1108,38387490413869084560539692),(1109,572013783833829431),(1110,8781695141208258961583),(1111,4686004481607575584830),(1112,1153054008711512224),(1113,9445746394417134698656),(1114,77380144799408473029337248),(1115,9076870067985173766183),(1116,571985728915503451014106456151),(1117,563012082606833700),(1118,572022029969711126),(1119,140750441873553),(1120,138001058799764),(1121,77380587336599407157723204),(1122,9445818439364641202336),(1123,56631627538470),(1124,1076425189040603206),(1125,633901773121827541580049457358),(1126,1031444175731146949),(1127,76473782476078179106832516),(1128,77380587498746592372097125),(1129,69827377741886),(1130,9408708773487305965734),(1131,828761848245461126),(1132,101167216762901),(1133,1153060609606951141),(1134,56630687973398),(1135,9076843046387410083975),(1136,124806919266468),(1137,1022418282630906004),(1138,9445872500154570481824),(1139,43985028849681),(1140,62129655119889),(1141,8523224525002509566087),(1142,531485236082171942),(1143,76473819184913246393303190),(1144,8523251547150365401238),(1145,828762946816958503),(1146,572019282331623472),(1147,5172633493308612027649046307143830),(1148,463926292795170823),(1149,76472675230039758747836510),(1150,4868293345967381810634574317846664),(1151,131951059410985),(1152,56631157776466),(1153,6494006103054195196039),(1154,16107307089),(1155,9335065929974743187604),(1156,9076870068535266418886),(1157,8855301925678172479529),(1158,77380661402831873436532908),(1159,138553900974145),(1160,531476438915145747),(1161,1130533264211607716),(1162,60480052543575),(1163,572024230469492798),(1164,75868618468384028733915198),(1165,101167217918085),(1166,563009333827960868),(1167,3136320334185749331972),(1168,62128917086216),(1169,508960089911697440),(1170,6789217026189180969028),(1171,1080994217999302821),(1172,37782363340203724858834988),(1173,9445872508949119803561),(1174,131399223705648),(1175,77380587534779237883355304),(1176,91812442480676),(1177,106115355779217),(1178,869295894964731967),(1179,4685981958111746252841),(1180,572022030372397118),(1181,1837530776884428881),(1182,572007736318550042),(1183,139104060407987),(1184,9261373529272213880982),(1185,4685981960860659916841),(1186,9335178463332792664096),(1187,968371786755506323),(1188,53332018855968),(1189,2292182186669900681311935191465990),(1190,37480722248671019093557292),(1191,47832917008403),(1192,53332421550148),(1193,69825498669088),(1194,1148557009375387838),(1195,1153061709319692478),(1196,9445881522747390746814),(1197,106115690905654),(1198,106115154485412),(1200,531470389923471382),(1201,60480052543558),(1202,567488741648990247),(1203,999917878961954963),(1204,1153060607593136300),(1205,140204712845505),(1206,463924642386993193),(1207,1153061709319979213),(1208,69822679752751),(1209,55528894382085),(1210,1148557008100139191),(1211,130299712094288),(1213,33853944789819433645621292),(1214,9076667383459068944534),(1215,563012082741321813),(1216,4648867771589467684908),(1217,567488741649006636),(1218,1328615222764298316),(1219,9408965508355497582782),(1220,572024230804594735),(1221,572022030170726447),(1222,140754468577477),(1223,5192893616968061177324143782051902),(1224,864790645533081748),(1225,37480832969667857997201452),(1226,1148550411231699120),(1228,35665599322622171222974501),(1229,106115154485396),(1230,9408979023553701462238),(1231,1153061709319749815),(1232,9408979020803647135934),(1233,9408924967160811806901),(1234,4685936903971114770473),(1235,118209782145156),(1236,30239858483222),(1237,4353679326866038972454),(1238,68726255427661),(1239,140203907358865),(1240,1004420927289540672),(1241,531481387455406087),(1242,9408974517205159870566),(1243,59380540940324),(1244,77379185420048368298098742),(1245,1135029716073300092),(1246,860252403705200678),(1247,255033179546521786635035754500),(1248,77380661380308928101482672),(1249,59380540940356),(1250,968378385771675814),(1251,5192923324204900820964112535388310),(1252,9445872497403442266260),(1253,508967237542346769),(1254,69825297129531),(1255,454917444944371744),(1256,59380406452275),(1257,9445881516150925017278),(1258,567488741649063982),(1259,990910129817288852),(1261,108312969494662),(1262,563005485000196132),(1263,22542538678277),(1264,631425591586592153365460287678),(1265,990910129816895557),(1266,7932969250889076744342),(1267,74357461157846294518218887),(1268,1148555358832615535),(1269,972895727079120967),(1270,1139543211977121918),(1271,55531042119757),(1272,9445881522748665798849),(1273,572022031244574779),(1274,47832447107091),(1275,463922444504588329),(1276,1085494518219399313),(1277,140204713058524),(1278,68725181653069),(1279,33853944789827131569438764),(1280,1139532216055480524),(1281,1153060609606820059),(1282,1819489987478298665),(1283,571992889958408224),(1284,8892375605650314944687),(1285,495452590638030889),(1286,9445872506202421362892),(1287,74357203047562045128589462),(1288,9408947493957323702462),(1289,455617247499249268558897274962),(1290,1148557009375445175),(1291,9076798001594171441302),(1292,9408947495606255362220),(1293,1153054008711561361),(1294,140204713058519),(1295,138553499295951),(1296,1153060609002873019),(1298,9445872513900143394990),(1299,1824027674583752780),(1300,1783495277937418316),(1301,572024230267830327),(1302,563012082606932016),(1303,77078245480477032680317118),(1304,132504104681649),(1305,53332622442513),(1306,454892702778335252),(1307,9076798001593969074199),(1308,4612194980717128228932),(1309,959366236432547972),(1310,68726725247067),(1311,463901001410486308),(1312,8523395679932774531204),(1313,1148536114828992693),(1314,9445881522748665798861),(1315,130307430326404),(1316,2089249138005804045390101610545156),(1317,4353895502396998729735),(1318,7674638256168252850309),(1319,1148538315999994054),(1320,131407076188294),(1321,1013431426489106636),(1322,123709890928846),(1323,8302007727800893161668),(1324,243207025469734916),(1325,727939573918184966781059522583),(1326,53332622876737),(1327,828762947890700311),(1328,77380587593328783763947574),(1329,130299711725585),(1330,9335065929974743072916),(1331,130307430326407),(1332,828761844017234005),(1333,55531042029576),(1334,130298906689604),(1335,17047535735),(1336,9335137974922451017888),(1337,62128917299232),(1338,531486885349703759),(1339,1148550409084141728),(1340,56630687957060),(1341,51682885648406),(1342,1139548160047939757),(1343,2576145822525718206518734099038252),(1344,572022030170808375),(1345,8892375604550803300525),(1346,62128917299292),(1347,1085497268072390820),(1348,572025878461734974),(1349,100615448576132),(1350,12282159236),(1351,9076770979996407218326),(1352,117110136283270),(1353,97314363261036),(1354,572019281391935567),(1355,869299194170900625),(1356,1153060608667295957),(1357,9335065917328413089937),(1358,55531511914516),(1359,53330877685777),(1360,34088551882774),(1361,9224480049372071608498),(1362,990910679573217413),(1363,66498779337637093843304582),(1364,62129789829217),(1365,626466576952132673365574328488),(1366,1153027619291496608),(1367,1148550411231920273),(1368,76473450434700800018350225),(1369,9445881521099398504670),(1370,9445881514501254799550),(1371,9445881516150522241214),(1372,77380587498685011130130452),(1373,71637304411861567680061588),(1374,1153061708313141438),(1375,1153061706232479855),(1376,1153061708514320577),(1377,9445872508951670333652),(1378,77379554490087314904318097),(1379,9076798002144061571207),(1380,999917878962151559),(1381,5152341178370962201361577613508743),(1382,9076838537839242788999),(1383,9335137996365948010660),(1384,1139543212782297220),(1385,74357129229057803783684231),(1386,139105066508434),(1387,114905475432540),(1388,1049438230926401684),(1389,35738289045521),(1390,1130525566757953671),(1391,572025879736934462),(1392,77380144848956864553558185),(1393,77077581330138582339649705),(1394,1139548159779504321),(1395,1153061706366836926),(1396,74357129233564152391417988),(1397,314466089897991979344861667360),(1398,571992890495377430),(1399,9076798003793396162695),(1400,508967236401635369),(1401,1787976332609732614),(1402,126451219996759),(1403,128108541542441),(1404,609136020754362200886062203014),(1405,1040437629077069993),(1406,9076798003793396162710),(1407,9408979012007084171447),(1408,1148518522240155798),(1409,1139543212245655772),(1410,7932955736241568268438),(1411,122601385541654),(1412,869299743725363369),(1413,51682885648454),(1414,139105000063069),(1415,828762948898160788),(1416,100617462030484),(1417,1031424932129874068),(1418,2854841153175340658760492253549316736810270880),(1419,46734747738132),(1420,8523251547150365376678),(1421,139103322210430),(1422,9408911461862038323398),(1423,9445872508951535820977),(1424,38386715538020300621275180),(1425,77380587593332631719747760),(1426,959366236768223379),(1427,9335178527112722636983),(1428,119859586490514),(1429,8449626711987856973988),(1430,77380144799411771899748512),(1431,1153060609002799278),(1432,79169535377449),(1433,9335097462319832539309),(1434,1148557009375518910),(1435,59928753053766),(1436,1153061705090981983),(1437,626473529050466816413817823404),(1438,9261373532570748764310),(1439,631423777755100336306609701014),(1440,9445818439365110915232),(1441,131406002446470),(1442,631424986976067842365536960592),(1443,131957302001805),(1444,30239925518358),(1445,34088551882790),(1446,121510263562405),(1447,508960088904769543),(1448,1139534415213011092),(1449,81917307691044),(1450,1319616817119240233),(1451,62127574925380),(1452,77380587539282839456882836),(1453,968379483134885942),(1454,463926290647785513),(1455,454892702778163205),(1456,9408979023553500029150),(1457,4353895502396998885398),(1458,9224480048822248685746),(1459,9445800424966601416864),(1460,1143967637505056809),(1461,531458844850053158),(1462,64875145912358),(1463,56628540219439),(1465,60480052568151),(1466,9224480046622621474994),(1467,9408979012556504359090),(1468,1153060609002799277),(1469,54432000286740),(1470,10846928735012546469897),(1471,69827377872990),(1472,121502545084448),(1473,572024229798355023),(1474,563017029335531597),(1475,13503584176538181550119),(1476,572008833883758630),(1477,1148550411634647238),(1478,14315123789751604518916),(1479,8389402641),(1480,17047142519),(1481,110016824881920224040419396),(1482,563003286044188752),(1483,9408852905719624155286),(1485,62127776063527),(1486,1139534415213011140),(1487,307043285955912527111399260236),(1488,84024698282161779601981458),(1489,279804977871408416812245041188),(1490,69826371084375),(1491,8302034716959037333646),(1492,38386900045993434027507756),(1493,1148557008301703351),(1494,53332622811168),(1495,1153060609002873059),(1496,17531416839961858464342022),(1497,62129789739056),(1498,4686022498755535536207),(1499,463926292795285545),(1500,4353927053983005065238),(1501,4353927053983005089814),(1502,100617462030500),(1503,74357498236005668642668679),(1504,1783478785128718412),(1505,572010485097619518),(1506,56630687752199),(1507,68726725247027),(1508,563003285440184340),(1509,10773389486384832880644),(1510,463904850171043881),(1511,463901001410486280),(1512,27204041026120537960800260),(1513,88517196349520),(1514,122603130593372),(1515,572019281996005414),(1516,28715419661567709145317420),(1517,9445872508950931824823),(1518,116561924366485),(1519,140204713058535),(1521,74357719601440902302277839),(1523,53330676531248),(1524,1841994788790935558),(1525,1130507972356915350),(1526,4686004481607575724094),(1527,222109737893934),(1528,10773132750418941878293),(1529,6778798125),(1530,1157564208629399648),(1531,179771359150084),(1532,4612091385279905538094),(1533,161082346160172),(1534,17531343052985563626119172),(1535,68726725238869),(1536,135802035544228),(1537,62129789337645),(1538,126457663250599),(1539,633902377325933420680353144854),(1540,572019281593294880),(1541,572019281593335895),(1542,34156176249234388490338350),(1543,116004651442196),(1544,126457663250575),(1545,8302034750498370273430),(1546,6789217039383924580437),(1547,116562259910788),(1548,68725584339012),(1549,68726255476821),(1550,454917444138770437),(1551,572022031244599355),(1552,4501537032622733451283),(1553,68727664902229),(1554,62128917225504),(1555,143617668984422448746939432964),(1556,68726725271643),(1557,34155475182880996567924780),(1558,77380144848951916751347888),(1559,3320765255823988760622),(1560,117661570228375),(1561,62129789599789),(1563,62128917159968),(1564,563017031214809165),(1565,6375989316),(1566,1013431976379195575),(1567,68727060832288),(1568,1819524072808636460),(1569,27112513582),(1570,1012670618657163943867209531398),(1571,8301967182756507205777),(1572,572013783833829438),(1573,554007632735428646),(1574,140754468757724),(1575,508950742586228783),(1576,14647106637931078631428),(1577,139103053717710),(1578,531481387455733807),(1579,292179843464115450011937980420),(1580,50583239294981),(1581,62127776071725),(1582,414377900465774601),(1583,14647097629632178044934),(1584,51131653275696),(1585,62128782958640),(1586,77380661420846272550281435),(1587,9334921796636939903063),(1588,140204712927415),(1589,140202833535100),(1590,35738289045525),(1591,9664471073),(1592,1572917),(1593,14499388562457818710020),(1594,15089828495700107870212),(1595,9408979023552627589310),(1596,55531042127892),(1597,1040433780786299047),(1598,1153060609606820053),(1599,508966136890007593),(1600,77380587498735595846508607),(1601,954869236157030546),(1602,8560329707623531487365),(1604,626466576952146184164456439976),(1605,1153027620230922289),(1606,27112415278),(1607,77380587593328783764496480),(1608,1153061709319774421),(1609,55531914207237),(1610,139103322153086),(1611,88255274414892394825711620),(1613,7305658333200229924999),(1614,98966181159044),(1615,626466576952146184164389331112),(1616,1080943079768530980),(1617,1819484489450373164),(1618,314455812589494558115252715524),(1619,9408979020803043082444),(1622,106111328813108),(1624,74357498236005667501957255),(1625,1085491219885859022),(1627,26391030702085),(1628,62129655373895),(1630,125350500278354),(1631,1474625),(1633,9335083949869669654692),(1637,9408695262138332397718),(1638,3763586205431351590988),(1641,1783487578738401321),(1642,13429788191944442880044),(1644,382836208453361669),(1645,1035923583082487951),(1647,114903528841233),(1650,1157564208629153856),(1651,123314603001751481291939888),(1652,140754468700286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2754684,get4 s2754684 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2754684 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11dc4e68aeb03b5 0x106c0d480fd019a 0x39620d8716819b 0x3fc2ac8a9305d5) (w 0xeb423786fb0c8a 0x16420d4c4b3095e 0x6a424d81d3157e 0x1ec4294843b18a6)) (q (w 0x1c7c39382bd0fa6 0x74c36a41a98e4a 0xb2432285590b22 0x12bc237822903ab) (w 0x11bc30087170e16 0x2d8a0edc605095e 0xd04108877f016a 0x19043a085e90946))) (q (q (w 0x1d441a582bd113a 0x10ec5ea434181ee 0xd3c30081d4869f 0x18843e9854f0a52) (w 0xb3c57341d58c0a 0x82c0c7806d003e 0xd2c07d84810dfa 0x76c07b834103aa)) (q (w 0x106c0d485d90452 0x1f4c2a6854f0a52 0x1884230843b019a 0x1c6c30986df0c0a) (w 0x223c2d98a128353 0x223c2d9878a83ab 0x11dc53980e483b7 0x56458c42cf8352)))) (q (q (q (w 0xd3e3498c8a8683 0x1894294854f0b2e 0x3dc1d38c0b0876 0xeb609d8bd686ab) (w 0x33420d83550e2d 0x33638582cf0352 0x1814310843b0dd5 0x2ce425741a98e4e)) (q (w 0x1884294843b0b22 0xa8c38d86050fa6 0x6a407e81e705ba 0x30220d4c0e5019a) (w 0x33407281a901fa 0x4c08d40cd8e22 0x2f3c34e81670d0e 0x6a62ad8bba81cb))) (q (q (w 0xa1406a893d1855 0x196438542cf852a 0x2a121aac4a7019a 0xbec490448181c2) (w 0x1204539449b80b6 0x244463a44a58e2e 0x138c3d187ee89c7 0x138e2ec89110ce2)) (q (w 0xe961d284510959 0x11dc38d864f0e15 0x13342584451894a 0x3341aa8450894b) (w 0x192c5b44355894e 0xd5438284a7019a 0x13360f3894488a3 0x197c38b860501fa))))) (q (q (q (q (w 0xb6425380cd08a2 0x15a21aac70506aa 0x1492228c62f037a 0x41c27a84f709aa) (w 0x165c0b682f10a52 0x15a60f4805d11ce 0xc5c2db81490801 0x110425741499202)) (q (w 0xb1c53f440188e2 0x19644f845819786 0x12bc220893a8b1b 0x29408a46018962) (w 0x25344b888848d03 0x25cc3e48113191a 0x180435584e3014a 0x2eb4252821112a6))) (q (q (w 0x14bc59086328227 0x4c27284e70b62 0xd0c27182fb1242 0x17641c18c0b0882) (w 0x2d43c944e5874a 0x1a445c186c68c03 0x24040a485b30792 0x1aac34d8c428293)) (q (w 0x1b4e32c8ae08d23 0x1a8a2c0c1910b01 0x64453f46d583c6 0x1bd61518693058e) (w 0xe641c48b810825 0x196410386d30b42 0x29ea209c5410a3e 0x2dc62846d3816a)))) (q (q (q (w 0x91c0da89d4816f 0x1ad45e080b70492 0x1a0410884770bb2 0xce400a83028d03) (w 0x2e1c1244303867a 0x2e7c18183fd062e 0x2f0435486b70dca 0xe9c238847508ee)) (q (w 0x26145be46e58d6a 0x13442af833d139e 0xe9c18b8b73118e 0xc0c35b8bc08df7) (w 0x12cc19c83570607 0x199c1e5808c8d6f 0xcf400a805f0cea 0x5618b8bc50672))) (q (q (w 0x1a42046c5c70a2d 0x19f438b4675986e 0x1bf631386130f0a 0x8442ec86810dc9) (w 0x1bf4002861314e6 0x3ec00a87148d03 0x176437e83a70d02 0x8a40e1835502c2)) (q (w 0x1a0631386130dbe 0xe7c200c4010ce9 0x12bc21d89fb0e2e 0x19f2372c6810962) (w 0x100438b467d8c96 0x1a0437284750cfa 0x1c4a200c68101fa 0x1c5c271841312e6)))))) (q (q (q (q (q (w 0x184c4a981130686 0x11dc5d684a506aa 0x44e10884010e36 0xb92209c6591255) (w 0x1bbc07f82050dea 0x1f3c4a984130e2e 0x5845d681130e0e 0x1c6c23b870b06aa)) (q (w 0x22ac38a41138802 0x1c6c23b822901a6 0x160434944a58802 0xe9410282e50546) (w 0x1f3c209871718de 0xd540b084a50e0e 0x11dc385811301ee 0x1c5a089c4010e36))) (q (q (w 0x146c28e871309ca 0xffc27e8715111a 0xaac5c482c70c6a 0xd542ec871b08ee) (w 0x3aa089c1130802 0xd54073864f0b1a 0x75438b40e78e16 0x5265d6814881d7)) (q (w 0x176411480d30e2a 0x39c38d870b18ce 0x44c384835502c2 0x53c300825683ab) (w 0x10d40568715001a 0x1c1c3ff8afb1612 0x5843e1870b18ce 0xffe089870906aa)))) (q (q (q (w 0x3dc38a8a7101d5 0xffc11481d501a6 0x1c2c63380e70e36 0x1c241aa81610f86) (w 0x39e14880d38226 0x2ddc1e086d30b85 0x18141aa84d710f2 0x3ae08987090bda)) (q (w 0x4740a882cd1631 0x99427d8bbd01d6 0x1c2410e8355086a 0x17640a440eb8226) (w 0x53c51d87b88293 0x10d413282570fee 0x75403886ec83ab 0x522038c43504ca))) (q (q (w 0x1c6c089835502c2 0x526073870701d6 0x1c5c0a4886d0e29 0x1c6c089870906aa) (w 0x526073870701d6 0x1c54188815110e1 0x3ac38d814903b6 0x1764073870704ca)) (q (w 0x39e089870906aa 0xe9c18b86fb0d6d 0x58400281c30e2a 0x267c325871706aa) (w 0x1c6c089870908de 0xb5403880e708ee 0xd5407384770e36 0x34c07e81130e12))))) (q (q (q (q (w 0x39e187850481a7 0x1742075c1c30e29 0x17a4571821f0f36 0x323c38541138c0a) (w 0x5260698ce50836 0x75618b89a517e9 0x1c2438a8bb70e25 0x75467243558e0a)) (q (w 0x1dbc06687230e76 0x195c54c40cd81a6 0x3341aa854103ab 0x1e4c1e58a58819b) (w 0x34c38843ff9202 0x104e3378c428803 0x86c16e82850de1 0xffc237847b0c5a))) (q (q (w 0x231c0d685651926 0x2cbc26888f915ea 0x8ec38a871314c2 0x33432b814908ca) (w 0x119458187050802 0x40c38f40cd8802 0xe644bb812c8437 0x2294389412d8992)) (q (w 0x5c438d871707ff 0x22943da875482e3 0x11940b887510e9a 0x5c620080cd01d6) (w 0x156c23785fb0259 0x34c38b871b03b6 0x3ac385880708ca 0x1004066852502e2)))) (q (q (q (w 0x5c632d870a825b 0xd52096c401025a 0x1004232892f04c6 0x86c15180f286ab) (w 0x76c039863108de 0xd2c54889690ab6 0xbaa039c4650e4e 0x74c47f82a3020a)) (q (w 0x1edc2ad88f50c62 0x1c5c05680d100e6 0xd545ac854d0a9e 0x17d43d885d90c26) (w 0x2a6429486070c12 0x1004096846515ca 0x1322039c715019a 0x1cc385412d8202))) (q (q (w 0x33a2039c40102e2 0x11943898717114a 0x253210dc401019a 0x2bc45d28353033a) (w 0xd562ad838311ea 0x1c1438b81e7192a 0x33410d84d90c26 0x1c6a10dc0730802)) (q (w 0xffc200821b0c9a 0x1aa21ffc0cd0e2e 0x1a3c47a859506a6 0xaac5d8814303c6) (w 0xec48b82a7055a 0x22242828ba50b62 0x1c9c1c1855b122a 0x106e18b85d90e4a))))))) (q (q (q (q (q (q (w 0x1c6c38b81e706a9 0x136432686130836 0x1004066821b07fe 0x982039c71500e6) (w 0x9dc18c40cd818a 0x34c672846501a6 0x86e20080730e16 0x1c6c13bc55b15e9)) (q (w 0x1c5c385865b1922 0x86e200821b0e26 0x312431483fb0b79 0x237218cc4d116e6) (w 0x8fc18c435592c2 0x8fe15588c706aa 0x144440483fd0f41 0xff427f43198ab6))) (q (q (w 0x8fc4f643558b62 0x2c6a11fc7130bb2 0x1c6a1ffc4650556 0x1c5c1ff88070632) (w 0x86c2008713047e 0x32fc5ed8070847f 0x1cc384865708ca 0x1c611f84010436)) (q (w 0x1c5a10dcc950801 0x1c410d871304ee 0x11940f983c280e3 0x2224120850483e7) (w 0x9de67281f2847f 0x1c5c2ad8317047d 0x100413b821b0bb2 0x8fe069807300e2)))) (q (q (q (w 0x8fc3e1872d0e15 0x8fe039840102c2 0x9dc11f8bed0e2d 0x1cc06985d90802) (w 0x7ca11fc21b00e2 0xd5440441f38cae 0x156c1558aed122e 0x1aa429a88f484ef)) (q (w 0x50c5d8868f03c6 0xe0c44485050076 0x156c5d285d9062e 0x16c448b82ad054e) (w 0x1c5c2ad8277122a 0x176411f840103e6 0x86c038807302c2 0xaac3d589148287))) (q (q (w 0x196c3d4423f8ab6 0x1c5c11f8c9484ef 0x8fc27d8708847f 0x7cc38382770e16) (w 0x1cc0a1840108ca 0x11bc480407180e2 0x1c6038871480e7 0x145c1ca839301e5)) (q (w 0x91c06881310546 0x1734110821f0492 0x1c20a1c5c5041e 0x296c12341c38386) (w 0x249c11b423f9022 0x9b449742778c46 0x100432b84650476 0x5260a482d90386))))) (q (q (q (q (w 0xa9e200865714c1 0xc3c178880b1661 0x1acc28b83f508de 0x17c423285c70b92) (w 0x1c1431081550ae6 0x119432b8b2f00e2 0x52415387090802 0xc660ab834a854f)) (q (w 0x189462686070a8e 0x195c0068b2f0c42 0x2a3416843558be2 0x5241aa870885a3) (w 0x1c415380ad015e 0x52620081c308ca 0x17242aa898d07e9 0x27245728625034e))) (q (q (w 0x70c38584650cb6 0x2c520d3c1490802 0x55e4268157058a 0x954024849301dd) (w 0x2d9c2a980bb0696 0x342fd815712d2 0x196c62686250f62 0x1c6c57286070b7e)) (q (w 0x17643d88ae515aa 0x1004232807101a6 0x70c05780ad0a4e 0x2ee0a481a70e16) (w 0x32840b6805511f9 0x130c4c881070ef6 0x1c5c0f388d10982 0x70c23287050e26)))) (q (q (q (w 0x2ec16c81490802 0x16c088801c82af 0xd0c3348133188a 0x24f41ae86f30fce) (w 0xa1407080d501be 0xaac4a782dd052a 0x1f9a00ec1e70bb2 0x24f41ae852910c6)) (q (w 0x38406a80df0c46 0xb741778191050a 0x31413082a30d9e 0x1c242f8821d02b2) (w 0x79c1c18033003a 0x1c143898717001a 0x325400ec5270bb2 0x55c04e80ad015e))) (q (q (w 0x119403881490176 0x188a0abc4010386 0x17242e7827706ce 0x55c232890714ca) (w 0x69e20081c30292 0x69c04e80af0039 0x10042328071192a 0x2ec0e181570a2a)) (q (w 0x564066401d8292 0x1c2c2fd81ba8177 0x740e1840101a6 0x34e0c68b2e819b) (w 0x31f20a4c0c50621 0x89c4b441578cae 0x14740ab85bf0b8e 0x11945bc80d310b2)))))) (q (q (q (q (q (w 0x7420080710cae 0x1c4c23288d082af 0xd3407b8690834f 0x11bc23d834b01de) (w 0x1f54027804b064e 0x17d4303891915aa 0x2bc00681530c42 0x1c415581a7015a)) (q (w 0xe0c066801d08ca 0x70c20087170bb2 0x2a2a025c21b02ae 0xc4421a8b11015a) (w 0x70c038804b0e12 0xdbc041404b803a 0x9dc31187ad06c6 0x8fa0d3c2ef0f2e))) (q (q (w 0x174c11b423f8556 0x162c11f820f0b72 0x1a64351868f1102 0x1a6c16e8195050a) (w 0x1c4c0b0807109f2 0x55c38b85d90706 0x74066821b0556 0x27cc36a42558386)) (q (w 0x9de43188810b22 0x15640d3879702e5 0xbbc311852904ee 0x165c07082ce82e7) (w 0x84c34a41a790c6 0x91c11f800d0172 0x253c27c820f0442 0x14a44318a670556)))) (q (q (q (w 0x17642e783f5127e 0x70c200846500e2 0x33410d801d02c2 0x188c53186f88173) (w 0x2e456c82ef02e6 0xe0c389846500e2 0xaac0ab87170bb2 0x70c00e80cd0436)) (q (w 0x2e612a80f70802 0x1ee4107816f046d 0x2e4098814d1022 0x86c00e81c300e2) (w 0x162c4e840b9819a 0x1a3c44082fb047e 0x310c34c86a30cde 0x1a6c16e8285032a))) (q (q (w 0xe0c155894f0bb2 0x30342fa86d082df 0xa14294893d0c46 0x17640d380e101aa) (w 0xf3c18641738556 0x13041db83b10696 0x1a40b981d31046 0x5bc07c86f900c2)) (q (w 0x1c5c00683830066 0x2e405680af0e26 0x1004232807109f2 0x55c00e81610386) (w 0x12e066804b0436 0x12c00e88310385 0x1c240a4800c8173 0x12c05c80ad015e))))) (q (q (q (q (w 0x7600e81c300e2 0x172c2e78abb0c45 0x188c27682368097 0x4cc02d84128173) (w 0x2d62066c16702da 0x7420081c308ca 0x264402582328293 0x10040b881488097)) (q (w 0x63c18c800c8293 0x1824303854d0a9e 0x196c57286250b7e 0x52405680af0e16) (w 0x10040e1846509aa 0x13d20a4c071003a 0x186427a41578612 0x5be1518b2707ee))) (q (q (w 0x119411d826d0095 0x10040a482d90386 0x4ac0ab404b803a 0x1c7410e82d082af) (w 0x5ce141800c82e3 0x2a3443c89e70019 0x8740c786090596 0x135438e81710be2)) (q (w 0x5ca0b8c071003a 0x51c3478667010a 0x51e38484f9035a 0x188c29484eb1105) (w 0x4c40a3818f0c12 0x5b40b3805b00b2 0x1c240f385f1043a 0x2c0c03884d50e2e)))) (q (q (q (w 0x4ac0b8810708ca 0x51e0e1801d0252 0xb640e1804b1322 0x69a025c4010292) (w 0x33416e810709a6 0x1c5c01981e70706 0xaac4a78705001a 0x8ec1368b03192a)) (q (w 0x2bc056801d08ca 0x52416c81c30096 0x5bc13040cd8802 0x8740ac80c50d96) (w 0x1c240a3800d0be2 0x2bc05684d50bb2 0x12c0668b03192a 0x11940a480710386))) (q (q (w 0x5f2025c401003a 0x63c46f8797038e 0x88410f800d10b2 0x199405c40cd8b8a) (w 0x180c066840108ca 0x321408f81c30246 0x7426a804b0a36 0x2d5c5d440b980e2)) (q (w 0x5142d7824307fa 0xa1434c868f047e 0x1c6c1558863052a 0xcc0b085d90e2e) (w 0x1c2430182f109f2 0x2e4056800d09f6 0x47c64281f30226 0x48c27885290c06)))))))) (q (q (q (q (q (q (q (w 0x12c0e1851b09aa 0x524038801d0802 0x142c1c78582803b 0x17245f58415039a) (w 0xce2f686430c8a 0xb4a025c2f71471 0x105c2054071815e 0x15c448440b9879a)) (q (w 0x44e1e08414819b 0x309a08fc01302cd 0xd6429d41458266 0x5262958590828f) (w 0x143c286805102b5 0x5c600e870c82df 0x9820b9c6071405 0x196c0b941a780a2))) (q (q (w 0xae413188a08387 0x16fc04788ce838f 0x834335825904ae 0x4a415f82e7163e) (w 0x2574016821d0cb6 0xb61318a9b1336 0x1d5c0f9c9671905 0x32245558465096e)) (q (w 0x196c131802d038e 0x291c54c41c782e2 0x2432d870d173a 0x241a109c1710e1e) (w 0xf3420b86f70162 0x5c4109870d0e1e 0x259c57440b1838e 0x105c37b88cb0916)))) (q (q (q (w 0x70c38785f3079a 0x5c4058870d0cb6 0xbdc4e140b185da 0x84e1c785a4838f) (w 0x2c410dc0050e1d 0x98c55581f2847f 0x8fc17680b107b2 0x1c4c087884a83e7)) (q (w 0x7cc38386470e0a 0x8fc17680b10916 0x70c233834b0876 0x1c4c55c870683e7) (w 0x2c432d86470e0a 0x7ce17681f3193e 0x95626a8c7b0a2d 0x40c16080c9138d))) (q (q (w 0x1c1a13bc23f0cb6 0xa0e17681f3005a 0x1c52153c29b0231 0x6cc38b85011586) (w 0x323409a816b03b2 0xf1448f86ab00b2 0xf8c1ef82f30b6e 0x17541b8884b021a)) (q (w 0x196c38d87050696 0x119c323828307b2 0x7cc01682770876 0x8fc57f82ed0386) (w 0x17ac5b0402d8162 0x4361c2834a8163 0x2b120e1c2111691 0x16fc4a041f38916))))) (q (q (q (q (w 0xa641508982847f 0x11e42b0863484ef 0xae6204832e8507 0xb162bd83231639) (w 0xb3e2f5848d18ed 0x189431186050cbd 0xbb616087c485a3 0x62e0c5818d0419)) (q (w 0x1465c5805101b1 0xbbe09588e30495 0x26a186c43f0685 0x26e1ea82250186) (w 0xc4639c80050e6d 0x14fa18cc3ab0ad1 0x76a197c6a30dc6 0x11ec480435588ee))) (q (q (w 0x743ac43598792 0x65c0b3436f800a 0x2a1a1d5c10b136e 0xd5c11543b78a82) (w 0xf0e3d9847e8457 0x1e82058c48d0161 0x30ec24143f78556 0x100622c8a6887ff)) (q (w 0x315a209c54d09e9 0x106e10880a30156 0x2cfa21ac3790fcd 0x3d42f58391072a) (w 0x12960518c5e872b 0x17940a0831b0a09 0x12de1e383de8283 0x2222260c0fb1465)))) (q (q (q (w 0x134e2ad8adf14be 0x27ca26bc6a503d9 0x14c43c844e3855e 0x113442544e585e6) (w 0x13b621f8a3c89d7 0x21f227ec44b10c1 0x40c45944ff891a 0x14561b084c68a23)) (q (w 0x20ca29ac45d098d 0x1ff4270453f8a52 0xf8c270c5b70876 0xb04130456998f2) (w 0x13922c0c5f30192 0x7342c244e588aa 0xfba0e6c5130a1a 0x11b41f7458d882e))) (q (q (w 0xa8436c87e68b5f 0x111e22d8447051a 0x11c61d384710959 0xc8c2e884370695) (w 0x98c4c845c389aa 0x2c4c10e82d30256 0x2c941e8827e85a7 0x18063058b748ba7)) (q (w 0x180e2b0839d15e1 0x1c2c22284570d8e 0x18d615086a28c33 0x2352332c5b31091) (w 0x874131827d009a 0x20cc5da84468d03 0xf72223c52b0bee 0xc8c066468f8f7e)))))) (q (q (q (q (q (w 0x20c1c58078819b 0xe2e2a184ee80f3 0x1a5606080c70019 0x43234dc7eb106d) (w 0x131c265845d08c6 0x17bc1918892898f 0x1aa62428afc8d4b 0xfc2359c4991199)) (q (w 0x270235bc3d1015a 0x27f425946cb8ca2 0xee459146d38896 0x1a5634a8a408773) (w 0x134a36ac1e502d5 0x3042269c5050262 0x64c4db43918722 0x5120c9c52f11ea))) (q (q (w 0x199430b46d9842e 0x7860f085968ccb 0x1ac2066c5ef0199 0xcb2372c8cd0a86) (w 0x1052377ca4f15de 0x188a378c0c90be6 0x14419546f587ce 0xd8423646fb9716)) (q (w 0x1bf63298ab286c3 0x292a381c2ab1455 0x1664310471d9366 0x196458f471f8c46) (w 0x17ac15e86408e43 0x173c1298414857b 0x19062f5899c84a7 0x21a2391c575093a)))) (q (q (q (w 0x1464066472585e6 0x11462288632819b 0xce419f80390641 0x11e41cd84ac8643) (w 0x1cb62f58a188e4f 0x17cc11280c304b9 0x1cc662a8630844b 0x2f5a067c0cf128d)) (q (w 0x2d12399c80911e6 0xc244eb47418592 0x1dde32989d28eaf 0x2b4a3bcc64b1489) (w 0x73c2c2477b818e 0xac1b4830a8f17 0xbdc295882686d3 0xf241e5881a8f27))) (q (q (w 0xcac1c68a2e8797 0x8cc12886728f2f 0x4a434b4251843a 0x73c130467389aa) (w 0x17c40aa88ad0d2f 0x13545a186d68f37 0x8ca3d1c3d50016 0x88a126c21d049a)) (q (w 0xf541e885c909aa 0x9343d1850e8447 0x13542f880930446 0xe3c061832a8447) (w 0x2c36b850f04c2 0x87411185d104f6 0x1e3a126c5f109aa 0x2b404788f1045e))))) (q (q (q (q (w 0x9fc13d824d04a2 0x13542f882230ba2 0x2b43394223843a 0x5540c78129046e) (w 0x9361118009043a 0x18ec27885450f15 0x9742e8818f045e 0x23c049879b04c2)) (q (w 0x1b5c1c78223043a 0x17c426a824d0a1e 0x93609482368127 0x9340c780bf0f35) (w 0x24e10e82230126 0x88e095878f046d 0x2cec38f83db09dd 0xc9c3cd85850a82))) (q (q (w 0x56436b850f009e 0x1354599821d0be2 0x1d62128c093001a 0x976387880d000a) (w 0x9743b580050ebd 0x1354111825084bb 0x97438c8251843a 0x564111800c84bb)) (q (w 0x87426a85f10a1e 0x2640fe43278126 0x2ddc302857d059a 0x87426a8b3304a2) (w 0x4ac1854099864e 0xd1c2ab881f09e2 0x17c442285d107ae 0x264049821d09aa)))) (q (q (q (w 0x93204cc3270ade 0x87426a81290f1e 0x16642cd84c483fb 0x10b41a3830b09de) (w 0x9ec2e883d70866 0x229c130841904ba 0x17c40ac86d7009e 0x1564049821d09aa)) (q (w 0x63c049800d064e 0x135411181fd0132 0x30c436b4099843a 0x2640aa857f0f36) (w 0x266193821d09aa 0xf3c466838b0695 0x13c130827b0ba2 0x63c10e850b0656))) (q (q (w 0x26426a8a091506 0x320fec5710be2 0x9460ac82238256 0x94412ec24b0019) (w 0x7f4289825182b2 0x17c404c84d50126 0x34095825c83fb 0x1354128850e84bb)) (q (w 0x9462f880990126 0x4a412683e509e5 0x229c31d82cd0ba2 0x1b5c027879b04c2) (w 0x87426a825d02b2 0x9442f880990126 0x32c204cc25103fa 0x8da0fec5f10652))))))) (q (q (q (q (q (q (w 0x946006802f13b6 0x874128822309e5 0x135404c81fd0126 0x153416686108127) (w 0x2661a3827b0aa2 0x94627a81290d9d 0x1c5a04dc22f0135 0x20d212ec0930a32)) (q (w 0xc1c209432787a6 0x10a2195c12b0696 0x206c38d86690c32 0xe74382805b00b2) (w 0x214178833b0672 0x2c145bb854d04a2 0x30c1ea834b04c6 0xc9c195800d044a))) (q (q (w 0x146c10e84d50be2 0xca40498509061e 0x1c2a128c25d0646 0xcee38c825d8532) (w 0x8742f8825904c6 0xe2e12880930a12 0xf461c585510d9d 0xc1e095830709e9)) (q (w 0x89410e824f1601 0xf542e8827b0c22 0x17c41e88307001a 0x24c284821d09aa) (w 0xe2c12883470652 0x89448d88a2849f 0x24c284821d0be2 0x13d4017823684f7)))) (q (q (q (w 0xbe10e84d50256 0xf542e1809b09e9 0x17c4017800d0616 0x9ec194821d09aa) (w 0x308c38c402f849e 0xd2c1e985d10bea 0x17c4127802f0a52 0x944191821d09aa)) (q (w 0xb0458c402f8e1a 0x86a04dc21d04c6 0x1bb2017c70d005e 0x4a43678261009e) (w 0x1c62127c21d0256 0x9ee00e82518532 0x13d2183c70f005e 0xc1c385424f849e))) (q (q (w 0x26e04985090136 0x55c217836b0695 0x26412741578eae 0x2c9458285c3060a) (w 0x17440ab800d0186 0xca419183cd1522 0x17c4284802f0136 0xbe049821d09aa)) (q (w 0xfd423484a10c21 0x26621b83cd060a 0x10dc04c849f0695 0x30c59285d3082a) (w 0x8741e685d1005e 0x8da04cc5f109aa 0x18e43c5409b8256 0x105428b8b050726))))) (q (q (q (q (w 0x55e2f880cb02b2 0x26204dc0af0135 0x55c04d800d015a 0x13542f883cd0ba2) (w 0xbc0498519043a 0x9540aa86968133 0xbc10e85f1031e 0x8742e9824d0137)) (q (w 0x2fc26a85f1015a 0x55e1118236817f 0x2ea111c4690c45 0x8740ab80bb8be2) (w 0x4a45954157817e 0x161416680ba849f 0x93c367815684ab 0x9520abc4d5060a))) (q (q (w 0x26a0c6c21d031a 0x56428b818d018a 0x17c40ab80af001a 0x2fc01780930a32) (w 0x1354182824f068a 0xafc094895c818b 0x15ec300834a82af 0x1f5c15180ba831b)) (q (w 0x1c3c38d801d0e32 0x145c0c685590132 0x874062802f02b2 0xb4a04cc5f109aa) (w 0x2fc04c800d015e 0x98c0ab83408133 0x55c47840bb843a 0x246c00640bf84c6)))) (q (q (q (w 0x266c05d80bf011e 0x23aa047c21d04c6 0x146c38240bb8196 0x316047833a817f) (w 0x3240c6c21b0e19 0x263412742558132 0x12e4245809b0696 0x174420a841d0c12)) (q (w 0x63419383d5112a 0x314017809904aa 0x26e2f884d5043a 0x56428b878b04c1) (w 0x634193832b001a 0x1464017809904aa 0x135410e80c50126 0x330a131c09b0be2))) (q (q (w 0x12f431142bf8252 0x153c36742d38c3e 0x874283826105a6 0x10342f884150b92) (w 0x9540c682630916 0x24c0178099018a 0x5ac380890a860f 0xec403e43419032)) (q (w 0xd04382407d80da 0x82c013802100fa 0xb4c095854f046e 0x4c40aa8159001a) (w 0x10342e483070a2e 0x9540c6848b082a 0x146c0178099011e 0x87406280930a32)))))) (q (q (q (q (q (w 0x98c04d85f109aa 0x8fc23586208043 0xd14010865f083a 0x9540c6832704c6) (w 0x14640178099011e 0x135410e80c50126 0x18f413040218be2 0xcac00681590a2e)) (q (w 0x9540c68327093a 0x874062802f0132 0x8404d85f109aa 0xcac059824c804f) (w 0x1074167883f059a 0x26c0108027081a 0x31412a818d064e 0x17c410e802f0132))) (q (q (w 0x2334277402189aa 0xbe17b8828804f 0x25203ec10503e5 0x23e0c5820d038a) (w 0xeda049c5530c49 0x2562a086b1169a 0x26614286b50fcd 0x1a2204dc5b51021)) (q (w 0x17ac27f40b38b76 0x16c44648648818b 0xd4c59b41558bea 0x1f1a0acc22b1066) (w 0x2b020c5ca89037a 0x13c15c41c58ca6 0x82e2478c3c83e7 0x2442106c101188d)))) (q (q (q (w 0x2bc177423f8bce 0x98606482ec84ab 0x138a131c5e11501 0x196459742b98bc2) (w 0xbb62f384e885a7 0x2752177c4a30729 0x197445843078522 0xcae17b868e864f)) (q (w 0x2ee21a0c5dd115d 0x179438e43478bca 0x562f180148717 0xc620a1c3490285) (w 0x79456d431982c2 0x143c0e0816e8727 0x182c632416f8b46 0x70428743958ca2))) (q (q (w 0x7062f485c7108a 0xd0a1dbcccd0b79 0xe8422443d18c6a 0x24005806487a7) (w 0x2e4d581668013 0x6f42c483770f49 0x234c5bf84ad1152 0x9d4139824687af)) (q (w 0x150448988da84eb 0xa1c49443db8cb2 0x17ac2468ac687cb 0x48c60b816e8827) (w 0x2a1c26a85ef0256 0x22ca0b7c5190d62 0x1d6a20cc48f0a2a 0xf0a216c005003a))))) (q (q (q (q (w 0x10b43b2442f884a 0xde41bd8b7e885b 0xddc1ba8b7e8867 0x6d40de850486ef) (w 0x11262448534886f 0x101a235c57d1089 0x1f22203c5d70276 0xf1c3ed44a38f96)) (q (w 0x12e61f183df078a 0x26225ec21d101d 0x3f423c8a07052a 0x11343ae409994ba) (w 0x31e41ad891e89c7 0x2e821adc2f707c6 0xf1c1a18b210cfe 0x12ba274c5bb078a))) (q (q (w 0x11dc21f893d01aa 0x13fe164877681ab 0x35e25680d70b29 0x111a283c4a10c7d) (w 0x36c43044478baa 0x179c43982468a13 0xe6e1cd84b08a2b 0x14d62c188450c91)) (q (w 0x1b8c1a1853b17fd 0x26407e89528a8b 0xce06480328133 0x154620a850b0c91) (w 0x6aa2a9c6050cc1 0x10ec29f457d86d2 0x6bc0d985048a7f 0x6be2eb843705ba)))) (q (q (q (w 0x113c25683530c2d 0x14e32c80528a0b 0x140a2a2c6a30a89 0xf042db8249146e) (w 0xaa4336457f8b76 0x161629981e08b07 0xeaa0e2c1c50df5 0x1dc0f643ab8276)) (q (w 0x7b62a185a280ef 0x12b22a1c473106d 0x44a1cfc39f08ea 0x11d64328c79061e) (w 0x135a0afc04302bd 0x65e2c78595032e 0x148a005c1330015 0xbfc2d3838d0a2e))) (q (q (w 0x14c1a581cf075e 0x16fc30381f7109a 0x313459780d30a8e 0x119454c8ae50fc2) (w 0x2cd43b240d38376 0x7de1ab8852839f 0xaac09d809b1455 0x135428c8a82871b)) (q (w 0xd1e09d834689af 0x190a291c1ff05d5 0xbb22a3c5e90c16 0x195c40140b38166) (w 0xb1c54a8b2085db 0x166e1d38b948b33 0x1b622d3c8c10e0d 0x51c1f145c38432))))))))) (q (q (q (q (q (q (q (q (w 0x17460838b52828f 0x159c09f8b6f037d 0x6fa2e9c2b1036e 0x23432441bf92e2) (w 0x9240da89be811b 0x178e10885db0f4e 0x1bc22f3c3750965 0xa7c38c45f1893e)) (q (w 0x184646287068c03 0x1c1a30cc9a30e0d 0x303c20746358ff6 0x20cc28283d68c73) (w 0x17dc150828d01aa 0x24d446940d588a6 0xdbe1b7876087af 0x1992243c4870a8d))) (q (q (w 0x289c0c145478a56 0x31e41e3866e8c77 0x197e14b86a28c7b 0x1996191849f0829) (w 0x19ce2b88323077d 0x19fe11080ad046d 0x1a52315c52b0c55 0xec20d46898942)) (q (w 0x106e1088247048a 0x1a3e12385c30485 0x219a34bc57b1569 0x249438346d797e6) (w 0x181c23086228db3 0x1c7614c87488e03 0x22ea38fc5fd0785 0x1d6617b879311b2)))) (q (q (q (w 0x1e2e2bd849d102d 0x91c34785b91925 0x1a3c2998bc68f37 0x158441b47a3848e) (w 0x1eae62987b08f53 0x2c823d6c1030831 0xa942c147b185e6 0xfbe46683ee8b07)) (q (w 0x12e23d9c1290461 0x26a462747b594ea 0x1ee648d87068f6f 0xf8a3dfc7cf0e0d) (w 0x11e425647c589be 0xac41e847cf86ee 0x1f5c15c8c3908fa 0x1f4e2fb8ba516fe))) (q (q (w 0x1f562b1898b0b29 0x1960408a4d00c9 0x1ac2176c3b505d9 0x1bba3edc541119a) (w 0x1c1a377c349092e 0x26242ca42218442 0x19645bc47ef8ac6 0x7dc1d1833e8fe3)) (q (w 0xedc04584048fef 0xcdc33484370796 0x1bcc61c8149066a 0x158c4c486d10fde) (w 0x1642ea83830bee 0x116c1e8414980b6 0xe0c0a488371066 0x31fc29586c28293))))) (q (q (q (q (w 0x1abc04582b30b7a 0x1a740c3866f016e 0x100c19a85850d42 0x2c2c54481db0316) (w 0x17dc0a483c908f6 0x52602d80590baa 0x1c1a093c1270e0d 0x8c4383411d823a)) (q (w 0x76e11a8706830f 0x1c1a118c25f0e0d 0x8dc38342338466 0x8de11c8706846b) (w 0x1c1a056c0ad0e0d 0x8bc38340af815e 0x8e61348706845f 0x1c1a090c1210e0d))) (q (q (w 0x874383425f84ca 0x87e10f8706843b 0x1c1a091c1230e0d 0x4ac38341298252) (w 0x996114826e8257 0x1c1a134c22904d5 0x20ac383426b90ae 0x25e114809684df)) (q (w 0x1c1a13ec27d0e0d 0x238438342b39186 0x100e3f987068797 0x1c1a202c97d0e0d) (w 0x272438346af93ca 0x1fce52187068de7 0x1c1a3fdcaa70e0d 0x2a4438347ff961e)))) (q (q (q (w 0x203646b87069007 0x1c1a1c0c3810e0d 0x3054383480f9802 0x208e4778706903f) (w 0x1c1a09bc1370e0d 0x109c38341df83be 0x191e1148646884f 0x1c1a27dc4fb0e0d)) (q (w 0xc7c38341bb8376 0xfb61f68706863f 0x1c1a075c22901d5 0x95438341438286) (w 0x8a61148c9c84ab 0x1c1a35bc6b70e0d 0x1a0438347e98fd2 0x55e0ab87068d03))) (q (q (w 0x1c1a127c24f0e0d 0x1c4383424d849a 0xafe15f870680e3 0x1c1a010c0210e0d) (w 0x12f4383416f82de 0x10062008706897b 0x1c1a33fc67f0e0d 0x135c38340d381a6)) (q (w 0x1d663ac870689af 0x2d7a383c7b30e0d 0x8d23d9c301100a 0x2ca403f81a50442) (w 0x1b45d382df0d26 0xdfc1e1407f841a 0x17dc318878d034b 0xddc219833c900b)))))) (q (q (q (q (q (w 0x1d9c47486fe904f 0x20ae2c383188dff 0x20c60b588b70679 0x30a41398989185d) (w 0x1f1c3eb8bb50b22 0x20d62fb85d51872 0x196c47283870695 0x19242a98644870f)) (q (w 0xf341f745538bd2 0x16ac62543ef882e 0x21362f58a16908f 0x19ba32fc2870cbd) (w 0x2f2a429c1450502 0x215e295853317f6 0x20ca42cc5b71201 0x16e44b6445b88b6))) (q (q (w 0x6c5fe4861848a 0x14ac48e862b051a 0x18fc17086488c57 0x182c24b863e85c3) (w 0x2f7411a463f8bd6 0x236c1ed83650b96 0x2e721b2c6590fc2 0x7560ea86f715a2)) (q (w 0x1c44431c02d0e11 0x83440a48678e32 0xac4433870a90d3 0x1aa44664867855a) (w 0xf3420b8b9d0822 0x9241c587d88d53 0x2182436c5bb078e 0x2242430c13b0bca)))) (q (q (q (w 0x164e43082a30b26 0x21c617b89dd0655 0x2092439c6591161 0x6e62ed81b9037a) (w 0x2f243cc1d90b2a 0x90c01e88818432 0x19ec09d88611022 0x220e155869d0f4a)) (q (w 0xa3a193c103064d 0xf3c1a5428f83b2 0x69e02781a6879f 0x1aba2e0c5c11421) (w 0x11dc06a46af934e 0x22263288ab681ab 0x2dfa446c0390ce1 0x19b45138939037a))) (q (q (w 0x1c9c36e86e113fe 0x223e2ea86150a76 0x4b20f1c1e31805 0x674447412d8776) (w 0x112c419850504e6 0x2a82282c5f70f1a 0x1b6c1a5488f8546 0x14642b783950ca2)) (q (w 0x224e1ce858e8db7 0xb6411d87c304ad 0x227620e840c912b 0x211a450c3c71841) (w 0x156c2ee87ef1736 0xbcc1d083389147 0x22961c880f48743 0xee412803b0f4d))))) (q (q (q (q (w 0xf1c01c80ab17ed 0xe841f189210642 0xe61d382f30e4a 0x310a1d0c4a50971) (w 0x8d2252c2dd12e2 0x2ac3d9472590aa 0x16c453686228f67 0xdcc53546238bea)) (q (w 0xdc41a54373867e 0x10ec233845f0972 0xd2c237884e904b 0x17d4303854d0c66) (w 0x41432d86210c4a 0xd8c08684148c67 0x13242df85c90c0e 0xf7c21d86210c4a))) (q (q (w 0x90c12280b50b76 0x43601687090cb6 0xa0464b82af16a9 0x175409c8059021a) (w 0x18ca1b1c02d0e12 0x1be41b188251902 0x175432d87170632 0x1a4c02943638e26)) (q (w 0xd8c1b28a210252 0x1c4c247865b07b2 0xc6445f86f880a7 0x14c13488730e2e) (w 0x17ec17b82f90e26 0xb432d84a70e0a 0xd8e23387f480a7 0x1032319c01d0319)))) (q (q (q (w 0x13141f883850452 0x122c37b83cd082e 0x196c232801d0e1e 0xa8c2fd82e88453) (w 0x191c02983e085d3 0xc8c20a40538782 0x2f34412c7150bde 0xba43d380b500a6)) (q (w 0x1c342ed865b094e 0x1c14114818d0916 0x1c4a029c23b04d2 0x20fc15e871516ba) (w 0x196c38280530e36 0xd6a029c229031a 0x1ecc01d82e98c8e 0x1c4c15182f71386))) (q (q (w 0x20fc15e89590e2a 0x1c342ed83710cb6 0xd6e114818d0916 0x1ecc0e3838b05d1) (w 0x1f9a174c21109a2 0x425c844508ae 0xa6c33686830232 0x111632387c90512)) (q (w 0xdc410885d305d2 0xd6c38d805302c2 0xba62ed82290e1a 0x4c412288670889) (w 0x1c4c26a851b0a26 0xdc41088613094e 0x15a2222c1610bb6 0x1114289c2f70c8e))))))) (q (q (q (q (q (q (w 0xba438a85ef0646 0x196c029835b0e36 0x14e114818d0e1a 0xd2a114c65b06c5) (w 0x144c38942e982e6 0x196c11482e886b7 0x26341a5422980a6 0x14c32d8b9d02e6)) (q (w 0xd6a222c01d0e1e 0x196c23386250a9a 0x196c17484450e1a 0xd44312405380a6) (w 0xe245f142e988ce 0x124c4a184c9085a 0x149c1a587670ed6 0x153c049801d0ec6))) (q (q (w 0x2a642948c4d100e 0x105c0dd87050b7e 0x18843038103070e 0x24e32d805308ca) (w 0x7d40e9801d0dfd 0x105c049869305d6 0x181c54c8529070e 0x40c32d84650c42)) (q (w 0x14c32d810301a6 0x40c1c340938e1a 0xd2a069c65b02e6 0x5cc08181f5916a) (w 0xd4606984670cb6 0xc641adc2f70e25 0x1c5c37c8319867e 0x6ec1cc87051032)))) (q (q (q (w 0x24c02981030a22 0x5cc1a8834b00fa 0x1f632d80d308ce 0x1c5c37c89050631) (w 0x40c0dd40d39032 0x15641cb41bb80a6 0x7c037818e8633 0x15f415f401f868a)) (q (w 0x1824499801f0252 0x2e9a037c61f0b8e 0x194004804101a2 0x1b449980658102) (w 0x252c4c940818576 0xcfc1a983c7007a 0x2124535832b0852 0xf638982f71052))) (q (q (w 0x64401e879b0e25 0x184c04088190d26 0x12fc22f843b0e0a 0xdc403e84bb096a) (w 0xa8c04981bb0bb6 0x2d409d8824807b 0x16ec1e08247048a 0xd6c1f14081997a)) (q (w 0xd4642986a08577 0xd44389810b0655 0x1c6c65b82b1055e 0x32f404083c70576) (w 0xf416782eb03a6 0x176c0dd87050cb6 0x12d425f843b0126 0x24b41cb403d80fa))))) (q (q (q (q (w 0x1fc03784090a52 0x1c8438b808f00da 0x12d422f82a305d6 0x100c01e81bb0976) (w 0xf6403e84bf013a 0x206029865b0126 0x2d420483190f41 0xb7c047806d00fe)) (q (w 0x12ec25a845f0e42 0xaf438d81910376 0x12fc04e8403007a 0x2ab4029865b00fa) (w 0x196c03e84bf0102 0x4e4140407f8322 0x10ec03f84b90103 0x6ec382809306e2))) (q (q (w 0x12e409c810c80ff 0x1f425a84bf0876 0x176c0dd87050126 0x1f425f834e811f) (w 0x12e2086c1910cb6 0x7a001c0030142 0x1bc138854f1266 0x5b40b38819028a)) (q (w 0x1a0c0408662803f 0x196c03f801f0236 0x1f425d84bf07b2 0x1c14001803d09b2) (w 0x14c21d83710376 0x20c40c401f8126 0x4ac0b4806700aa 0x83c11a824d020e)))) (q (q (q (w 0x44c2de4067848a 0x17fc19185ef0d8a 0x5142e187150ce2 0x1c6c033813b0272) (w 0x1a3c05a84d9013a 0x43417582a3011e 0x12fc233801f03a6 0xaf403e84bb096a)) (q (w 0x1c14001865b007a 0x10ec1b885db0376 0x12e2001c09300a6 0x10ec0018001014e) (w 0x117c1a5809306e2 0x40c174400388ce 0x1884303834b091e 0xbfa00fc65b0006))) (q (q (w 0xec4069403d8206 0x196c00181030992 0x122c0dd87050126 0x7c245803d003e) (w 0xe049821b0006 0xbdc36c84e10565 0xdc01f8a6a803f 0xf6319870e806f)) (q (w 0xdf201fc69f0e15 0x14e1bb856508fa 0xcea033c0050e19 0x245a037c3f90c66) (w 0x1c3203ec55b108e 0xb0412e407f8b36 0x23e27d87048103 0xcfc19c80111119)))))) (q (q (q (q (q (w 0x24e42280d68023 0x23fc4e540d383fe 0x67a06bc7170df2 0x138a086c7030b66) (w 0x113439b411388a6 0xc01687388273 0x6060c0870482db 0x15120abc1570d5d)) (q (w 0xa345f7419f970a 0x1c120ddc0a10cde 0x8840ed41238246 0x176c3e784e883ff) (w 0xf4c24184ae849b 0x140c316885884e3 0xc5c26942b390c2 0x171c37e42bb8ab6))) (q (q (w 0x13fa15ec49d058a 0x17ac28342df8942 0x8040d542e98c0a 0xbfe43386d08357) (w 0x942197c353065d 0xd3e07e871118d2 0x1c421a9c06b19b5 0x1bc387435b81fa)) (q (w 0x4a444b871280df 0x8cc135809d020e 0x82c118870d0d9e 0x87403785f30192) (w 0x3d21bec35b05b2 0xd4e0648b0506a6 0x684594800900f5 0x123c036806501de)))) (q (q (q (w 0xcd440d40098762 0x11d41e283c7073a 0x41c11a809d18f2 0xbdc140816702d6) (w 0x123c405871703ce 0x8438988150e1a 0x2c1410683530262 0x97c38280f7043a)) (q (w 0x82c24780c90be6 0xd6c16c837d00de 0xd2a032c0f90df2 0x26233845f0012) (w 0xb1c17f8c630fcd 0xf7c17985b3078a 0x31b4070828507c6 0x24405871703ce))) (q (q (w 0xa8c36782cb0322 0x1c1407b861300ca 0x1c6c2ea80fd04be 0x3e437c848f0192) (w 0xd3c037820b0e1a 0x9441be835b05b2 0x19632b83628013 0xc42037c60512dd)) (q (w 0x12e203dc739003a 0x1c9201dc41b0076 0x127c56440f98896 0x3762f080dc8343) (w 0x1b92106c5c504a5 0x17a43c54253868a 0xc462f586ee8597 0xb5a0c5c5df0315))))) (q (q (q (q (w 0x158c3d442d78c9a 0x6a62ee81a8869f 0x15420aac5ab02a9 0xc7402943538bd2) (w 0xc762ee85d280a7 0x1c121b1c5ad0afd 0x47438241fb83f6 0x7c60f88704823b)) (q (w 0x1c12102c2050e09 0x147c3824207840e 0xe1e28e870486fb 0x1c12133c2670e09) (w 0x18438242398472 0x486090870480c3 0x1c1212fc25f0e09 0x52c382417782ee))) (q (q (w 0x5360a687048297 0x1c120a9c1530e09 0x494382415182a2 0x5d60ba8704824b) (w 0x1c120a7c14f0e09 0x5e4382417b82f6 0x5fe0bf870482f3 0x56a0bec17d0e09)) (q (w 0x5840ae415b82c2 0x4be0b0812e82bb 0x149a136c16104d9 0x584292438982c2) (w 0x9960b08264872f 0x263a0b0c16104d1 0x128442642698baa 0xf0609184f28763)))) (q (q (q (w 0x13ca201c20702fd 0x159c39844098ba2 0x7240ad442d8baa 0x11161be83c08393) (w 0x120a22fc1511129 0x116a233c4ed1066 0x894006445b8a6e 0x100a0bac02302ea)) (q (w 0x56c1c3440384ce 0x15bc2e3850d0a2e 0x8e417344759566 0x12d63f787e6893b) (w 0x17dc22784790952 0x134e1e6858c8977 0x224a270c06902b9 0x11ac32144e38aba))) (q (q (w 0x5c438c446b8c8a 0x53c065825682e3 0x16e44de898689f7 0x1794448896d0ab2) (w 0x49412545078276 0x21fa092c0bf09aa 0x2294206424b8612 0x20244f583408a1b)) (q (w 0x1040228a8e8a23 0x146e09187fe8a27 0x6600d80190f91 0x6e2c2856d0b1d) (w 0x8ae298822b0c2d 0x774502842316d5 0xab42b387d08847 0x1f1c62a8434855b)))))))) (q (q (q (q (q (q (q (w 0x134445486310f5e 0x1dba21ac5f70bba 0x1dc43ba874b05be 0x14764b5836e85bf) (w 0x14640668701004d 0x150426a87e1012a 0x84e1c282128a3f 0x7ba292cc2d0829)) (q (w 0x514417816900ae 0xa6c14484a3013e 0x25cc0878a350016 0xb2424e400b8422) (w 0x1dcc50e836e8a4f 0x1536148874a8a8b 0x13ae08780a909d5 0x153e196884d1139))) (q (q (w 0xba22a8c23b1371 0x99c27d42e98ade 0x26ec27f44fb8586 0x28344c683da89ff) (w 0x1df42a0884b020e 0xf64275844d0152 0xfa4289817887b7 0x343108a250296)) (q (w 0x61c05785cb043e 0x8e433f880f046e 0x84c2924187840e 0xe1c0a6822689d7) (w 0x89e16587aa829b 0x1e7a165c13b10bd 0xb439b45138916 0x2b3a292c7470006)))) (q (q (q (w 0xdf4091855d975e 0x1504010816e8ad3 0xdf409184f68afb 0x12342098af88aff) (w 0x210c0e0458d8bd6 0x222a2cdc56f0d96 0x41429145ab820a 0x131c2d382e08a47)) (q (w 0x1634209838f1006 0x17ac1e684170172 0xe3c2c642e1891a 0xf3420b80b90c8a) (w 0xfcc52944c7891a 0x16b640183f10b4f 0x170e34b84870695 0x71e3898529038d))) (q (q (w 0x156405a879d172d 0x164c1658243061e 0x18a2e8c48d0276 0x1cac38a40638296) (w 0x145c0268b968297 0x15bc3ce85e908ea 0x11d62468ab30b8e 0xd2c1da854b0b49)) (q (w 0x7d223ac4750646 0x40c0fac4190892 0x1ac2704419882e 0x7d620b81f48893) (w 0x9aa270c1390dd5 0x4840ed4517823a 0x128416a88f683b7 0x69c2a745d38bda))))) (q (q (q (q (w 0x21dc20685cf071e 0x17b425082d5081e 0x53c06584bc834f 0x97c28b40cb84be) (w 0x128416a8032829f 0x145e12f87f28067 0x1d422a7c19518b5 0x48c29045dd984a)) (q (w 0xb420bcc17902fe 0x120c1bf858f0a52 0x29cc25984210876 0x3f41d3800507a6) (w 0x148622586ea82ff 0x1c3438b835b1849 0x294420545ed8e16 0x190c32285c915ba))) (q (q (w 0x17b4388440b8bd6 0x14a4178857e8bdb 0x17fe037834a8aff 0x1c3c32587230622) (w 0xc46002841d0bda 0x15fc38946318d3e 0x120c60d8c1917fe 0x12bc1ba86d3000a)) (q (w 0x1c641ad844b0966 0x17b418886310c4e 0x2e82188c70b0e1a 0xc4438844af842e) (w 0x138c30a8b7a8623 0x71a2bfc5d714ea 0x1934302861f05ae 0x71e38a85eb0e32)))) (q (q (q (w 0xc440e3803d0e31 0x17241c88b96838f 0x17ac24688f701ea 0x1c2c14c81c685af) (w 0x205431241c78e1a 0xc4632887230a92 0xd2c0c782791001 0x1c8c03283110aee)) (q (w 0x1c62032c2cf0162 0x7c40494279943a 0x24e17281d303f6 0x69a188c96b0e31) (w 0x99c13080c90b96 0x69e20e81c70e12 0x1a6a2bbc311038d 0x13f45bd84250afe))) (q (q (w 0x6e40a0457f8896 0x106c2f187d91306 0xa2c2bf80a30156 0x176c14e871700fe) (w 0x3dc04940ab8e22 0x1c5c1d382c90966 0x1c4422582390bd6 0xfe416c86270156)) (q (w 0x71c2bb81a70e2a 0xb24250840a8127 0x71c0498653083a 0x2ae43187188127) (w 0x19540d3c0330e11 0x15de00187188837 0xa7c2bfc2390f99 0x71c049841b0aee)))))) (q (q (q (q (q (w 0x106c03286008837 0x195429345e38126 0x106c2f181c7040e 0x15644c340938126) (w 0x7ec0f88bb3108a 0x24820e3c2e503a6 0x1c3220dc0190fba 0x195401940938126)) (q (w 0x1c34049821a8bc7 0x1fac1c5881c8127 0x16dc14d82890032 0x113441c84b707c6) (w 0x8443a787510152 0x69e33081a68033 0x161c31387850aa1 0xce33080328aa3))) (q (q (w 0x13c417885cd0e49 0x17b629484f789ee 0x107a30ac29f0ee5 0x176c39f441f98de) (w 0xa243f346258bae 0x1d4c3c282e88c63 0x32ca174c5870c4e 0x2acc2e3859b058a)) (q (w 0xb161ca8651091a 0x12e38b804b0e25 0x18ce38c896b18e1 0xd2a32dc21b053e) (w 0x15bc329863f057a 0x48c3c78236857b 0x2c62330c4d5017e 0x87412f81510102)))) (q (q (q (w 0x14a417887908ce3 0x48c33fc4f109e6 0x18fc1a5469b89aa 0x1be391864b00de) (w 0x7ac08b868500bd 0x32e418a837b0a5e 0xdcc1ce801310ca 0x189c0bf405f85ee)) (q (w 0x1c4431386df0e2e 0x1a420bfc7190cb6 0x248c2268a5d0bce 0xc5605f869a83d7) (w 0x112c32d80930096 0x1c620bfc71102fe 0xa64037c56f00de 0x1d343df881e86e7))) (q (q (w 0x1bc1b9844b062a 0x5fe049817f0cb6 0x1c4218ac3230695 0x32b20bfc21b02fe) (w 0xdce32d817f0c4e 0x12c1bdc2390cc1 0x24c32d817f06e6 0xe1c44382bc8097)) (q (w 0xaf610386530ade 0x1d643b9864f003d 0x1dc411c837b0eda 0x196c0bf82bd0096) (w 0x17e200fc21b0126 0x31c64d404b891a 0x186194815300c2 0x24c00f804b0e31))))) (q (q (q (q (w 0x19c43a1873482ff 0x24c00f865b0096 0x2d41a9437382fe 0x4c412282490546) (w 0x5f410785cb0b9e 0x68c1858025046a 0x13cc3c783670aae 0x135405f812309e2)) (q (w 0x45a012c5db0126 0xa5c02f80170d9a 0x14ac3c988bb0f22 0x1c2c38b871305ee) (w 0x12c0bf8373004a 0x7c32d8093091a 0x24c41f887a802f 0x1c7438c4025803e))) (q (q (w 0x5e0028017004a 0x96328882d0bfd 0x1c6402fc0050e39 0xe1c1ca82c5004a) (w 0x7c04985e9002e 0x1c3432d801f0afe 0xc3c59e8642802f 0x18742c982a3016a)) (q (w 0x2d3a00fc5eb179a 0x3dc2ee40258636 0x25ac5ad87350ba6 0x1d3a049c6050522) (w 0x64049411792d6 0x25ac14880050e1e 0x1cd200cc0050e1e 0x112403a40338066)))) (q (q (q (w 0x174c17780f517d6 0x6430040758192 0x172418785068033 0x24e2f5840f081a) (w 0x1d2a051c0a3096d 0x5f614886150a3a 0xb5403a40198032 0x5fe2468baa80eb)) (q (w 0xa7c00c87090e32 0x24c26182d68347 0x187400f82a3016a 0x6424681a3179a) (w 0x62049c0170bae 0xa4c3c0417f82fe 0x1d3a0bfc09302fe 0x24c00c817f0bc6))) (q (q (w 0xa443e6874e82ff 0x5c049817f02c2 0x72c0ae40198032 0x6600c821a8127) (w 0x51443c83071695 0x260a0aec289074e 0x173c1a9417f8a9e 0xb543e081a38f7a)) (q (w 0x25ac39a826516b6 0xa4438c84a10c0a 0x69a0e5c0170032 0x16020d3c61305b2) (w 0x17242e786490a16 0x1c24064840d081e 0x256c25085e9083a 0x72c30981a70066))))))) (q (q (q (q (q (w 0x2eca019c0190c4e 0x26040dc81a783b2 0x28c0a28b4b0526 0x18cc225828b053a) (w 0x5c0198cd90c4e 0x1642019c71702fa 0x1c220bec1e70ffa 0x5f438588990006)) (q (w 0x20fc05888150ab2 0xcc00c864d0c0a 0x172c0d14019802e 0x1c62019c7c10192) (w 0x1c3c38b829f0032 0x133400b4019800a 0x189c36f835b0c0a 0x2c638c87110032))) (q (q (w 0x2c20bec44b1081 0x77c3f941a38a42 0x640d1870b0e12 0xd8c06d8bc88347) (w 0x68c2f587150276 0x1284058801702fa 0x5f60be80b08347 0x72e60c882117fd)) (q (w 0xdfc61d88210b1d 0x1a2409581cb0906 0xfe431384e5083a 0x640d184ad09aa) (w 0x14220d1c0b10896 0x112c0d187130a56 0x1c441d380b102fa 0x51402c81688163)))) (q (q (q (w 0x68e164846a82fb 0x8422c85470e25 0x5a0e5c7090e32 0x1c24058848d00ea) (w 0x1d402581ca80eb 0x1be200cc0190162 0xbac415860d1266 0x25fc15187130c86)) (q (w 0x17ac38a87190ba2 0x195400b85db091a 0xb3c15185d080eb 0x1c2c14c87190c9a) (w 0x1d20e5c5db0e2a 0x6400b81cb0006 0x87c30740198162 0x23a441587f880eb))) (q (q (w 0xb2429141cb83d2 0x1c2c32a81e98346 0x1c640e586f90532 0x12c00b848d0bd6) (w 0x94200cc0b10032 0xb74151804b859e 0x6407b870b03ce 0x2c408180170162)) (q (w 0x6610d87170032 0x1c32058ccb718b1 0x12404940198032 0x24e08f816a8093) (w 0xb7205bc241016e 0x1c62081c2930012 0x268403d411f839e 0x27ea03dc019142a))))) (q (q (w 0x1c64325807b0856 0x1cd203dc2a30032 0x73e002870f0aa2 0x1ea132c96b0c01) (w 0xa6403d42d7853e 0x1864437861085df 0x1c2c183c0190ca6 0xbbc16b83538e12)) (q (w 0x1ee388807b0896 0xccc258837f1121 0xb6c1f0843d066e 0x29243ec83c70146) (w 0xd40b381090d46 0x176c5e7861d0276 0x84466c82a9054a 0x213)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,139103321989175),(2,712789),(4,100609676443681),(5,35667444204202822021324841),(8,1842016232623218706),(10,3800421136335905292304),(11,17114497064),(12,17114726612),(13,20937876514619975096159613612529664041),(14,16980287575),(15,5192928275058178792515693755932713),(16,127008962437172),(18,508963389251592199),(19,71335183677961896652873934),(22,139103321989303),(23,59380406648917),(25,77077544396111991228793015),(27,55531041775623),(28,2292164854300498689402741293948981),(29,292181657738423710878695612469),(30,2072790),(31,16913006645),(36,126455045546025),(37,1148541614467563585),(40,1148550411634647175),(41,572025879065714767),(47,117660630098005),(48,1040449721154461736),(49,6457112606110146134056),(50,1148557009375469783),(51,1736791),(55,1148550411634532476),(56,8449568153646620778548),(57,122602459422802),(58,9076816018191838306356),(59,752686888506613150203798364169),(60,7637744768020833730696),(61,9408848400462339629110),(62,572019281995743270),(63,954831848063377502),(64,12819292285),(68,192968183365676),(70,631423777755140872551546732710),(71,125906362728488),(73,26391030841349),(74,9335137995816192155860),(75,100067571884085),(76,572010484694786089),(77,572024777003687974),(81,50583239565331),(85,123708011151414),(86,117107988783156),(87,117107988668468),(88,414377898183827461),(89,47832447131655),(91,119989097613977787367235607),(92,9076811516241478590662),(93,8523364137141049639047),(95,128108608659496),(98,1148541614467752086),(101,968374534258720808),(102,1085494519158989007),(103,986406527840714899),(105,2843679882733184148413008821803869408481378352),(106,69827377766487),(107,1080943082788888617),(108,1148550411634647206),(110,571987392802971689),(114,17115838830308826236480305405316374566),(115,896281204415586342),(117,139095066730549),(124,53803250067910460447424564),(129,824227455648120880),(132,17115778052413724904780343535989030953),(134,4685968437415044980791),(137,138552692973661),(138,55528894136325),(139,9408979014755862495296),(142,95118829191208),(143,77077913294950920075657302),(144,90718635196456),(145,125905154768936),(146,1040457422299242536),(147,95118829854772),(148,125905692565556),(149,125905155432500),(150,9445818456959444811921),(151,1026915284114505769),(155,55616048501530842670792756),(156,954863183070994486),(160,60480052191239),(161,4685749185468232741308970708664342),(162,17531453724441157293981700),(163,901254202544546668358113001492),(164,38388006967737494226149385),(165,8486033759141401911337),(166,9076883578784056729640),(167,100616924201000),(168,127005875298344),(169,127004801294376),(170,77078097798420454123036742),(171,8449577165794013380660),(172,69827377602630),(173,819750800901324841),(174,2555863413827469475577318659473412),(175,1035927981531652233),(176,101717039816745),(182,1139534415145738326),(183,4888650045273899197649841059971124),(184,8322211924),(185,140754468741339),(186,64986515060305552884154408),(187,128105521127464),(188,594280738880804917057249771560),(189,8560118009300832780328),(190,143617668910621958903030669316),(191,4649088457317460467758),(192,8560118009300698333224),(193,14905541230836763238432),(194,4685981958110337048617),(195,5192923329040419722055532677595176),(197,572025878461734959),(198,1753300),(201,572019281996062765),(203,279807697290302658488111005712),(207,20771662165439751099645084773223088172),(208,118761685901447),(209,77380661402826375878418604),(210,4095609582160590848076),(211,508967237542338601),(212,4685981958108659130390),(213,8892393599154546573452),(215,463909248888594464),(219,531454995955310607),(220,61026586763311),(221,4612068849685891170308),(223,38387453335714109019439118),(224,77078282337941882249027756),(225,30240126844950),(226,9408924972111030304961),(227,42373645592948758693744388710104571944),(228,860287595594170409),(229,68727060373521),(230,628947897750361596845895565510),(231,77077913195835441772232758),(232,131957436235919),(234,1139543211977138389),(235,1783457341564592145),(237,6789203541231573303336),(239,106115287662644),(240,508966136889843753),(241,62129789476909),(244,633902378211953672847218974865),(245,34155733477834273908514848),(246,72846562326921515114274992),(247,33852284393686771224117264),(248,106114751782952),(249,126458401448087),(250,9445818456958974992544),(251,68727664648261),(252,4612217497064990793783),(253,106114751766568),(254,8560329705974398378119),(255,828752501322965044),(257,77380587593332631719485585),(258,106114751537192),(259,132504104607784),(261,123709488275639),(262,8191322751510859112615),(265,9445818463005751959728),(269,1753173),(270,12282388532),(271,12550823988),(272,12013690932),(273,1139548160517644493),(274,968375087236694163),(275,77380661434351572800413889),(276,9335137992515239993397),(277,563017031214538822),(279,101715899752500),(280,9076653869361651695668),(281,101167016345652),(282,97867541938228),(283,101166076821556),(284,106115287646248),(287,51682885427219),(289,34088551759894),(293,8449581681490282053765),(294,21104029974474172029588672571012210732),(295,8449626711987856973876),(296,2064449),(297,8892371100950639321293),(298,8560320691626237272116),(299,855785096552431766),(302,1572989),(303,101717106917416),(304,968380035106267314),(305,69825297080375),(306,140202162528309),(307,106115288719400),(308,633898146602546530435076145214),(309,101167352021044),(310,105565532897321),(311,101167351889972),(312,311990209745647764845791658016),(314,64875145912342),(315,69277621674030),(316,140203907539068),(317,14294900801),(318,1148524020133707828),(319,1108009767241474203),(320,26391030841351),(321,572019281593229374),(327,508963388110790697),(339,10773348928148857987076),(342,4686036009553746206767),(345,2576158207064525409022975051898918),(346,869299194036486193),(347,4648863265240792809516),(348,69826370822199),(349,455617247499303320002038128727),(350,9408924972110090608680),(351,9335083949869669654580),(354,9408924972660920426711),(355,69825297276990),(357,4353927053983474966569),(358,140200551833772),(359,1148557008301646014),(360,9335133494965008302272),(361,1139543211641413806),(367,67707778565886061436469312),(368,5192928277476399803536072552939572),(372,77077913371525862199885888),(374,9335137992517187469517),(383,38387970114798789575049263),(385,247617327813474943094565208134),(387,77076843289215202644164660),(390,15053106167432971141196),(392,140202162528380),(394,1040451375120089287),(396,8191291231262276173935),(398,572013781216280623),(399,8892344059559316553780),(400,12027736550504988786756),(403,132506252222648),(405,55531511914532),(407,37480722248666069948809260),(413,2064576),(416,572019281995808830),(417,224306412503116),(419,495452587550908438),(423,38388006967750691788636218),(424,143617669058218433890434039812),(425,77076842856819608422629428),(426,572019281996030039),(428,69825901322327),(429,15032918049),(430,508962289404715020),(432,1135030266232520913),(433,74357129228998971589320742),(434,76473450452709699157786676),(436,14228693133),(439,139103255052384),(443,69827377635407),(445,8523427202929665671208),(446,132506789388328),(448,140204712665140),(449,69826572378191),(451,132506789404712),(452,131957033566249),(453,463924641380319239),(454,4685968447310448222249),(456,15436669071),(457,35738288988177),(458,1148550411634614491),(459,131957033582633),(461,53332622827552),(463,508960090381541455),(464,14647129172425581174790),(466,62128917299277),(469,463926290647719977),(470,4685981958111276490793),(472,1148536116775272598),(475,2474746156326073295823278390738994),(476,77380587593332631518183569),(478,131956429430928),(479,1071984270166769830),(480,8560320698773867495464),(481,3542202753600629358668),(485,124806919127092),(487,117112150016204),(488,4612091385279905480750),(489,53332018831392),(491,58337459990946486665846878),(493,348491351847953542195235373574021240496169),(498,37782363340203725328597036),(502,584376917884796161216939851828),(503,69219305198682468769243342),(505,972894631594926228),(507,572017630178107414),(511,4649007398023202439236),(512,828731057691598900),(513,72846340790326953545629736),(514,9076667383459068690484),(515,463909248217456662),(516,70126147164355529032523829),(517,77380661330763833635692734),(518,999917878962077846),(520,9076770979996205965462),(521,9408852906269715611783),(524,9445818456958974992577),(525,508960087898234885),(527,79172421296220),(529,122105861505443157737021478),(530,52232909922324),(531,9408924967160810750004),(532,50583642480708),(534,572024229798363183),(535,29017724939481407440912404),(537,69827377619015),(538,314474552710833739215743172652),(539,531481385576685615),(546,8892362092100639424552),(547,69827377897573),(552,906210496653208166023113195598),(557,69827377799245),(559,8523265061247782141992),(563,309517654397570906560058212428),(568,508960090381574231),(570,2854842513474000277851872620734457832185118893),(576,62128917299233),(577,4649007398023202455628),(579,9445881510652964200638),(589,508962289739964421),(590,9445602264932789157928),(593,247727119650816006),(594,14905541204448282861600),(599,84024698282161779870457874),(602,21103969179245189732667780920949293100),(603,50583239294995),(604,414377900196921350),(605,21104030026474000946001032036324163628),(606,7932928714642998607924),(608,6510329873),(611,633902378211949169247122006206),(617,1013430876867567812),(619,1085494519158644788),(624,7822239204513948377142),(625,62129655570511),(626,68727060734029),(628,2576158199508074935634890112557100),(629,42540285934638239735802494555430191254),(630,68726725288027),(635,71335183677927803335647284),(637,9408807857626910089256),(638,563009333559468052),(639,631425591254550755088939335804),(642,314474553264285606521898516565),(643,631424986090592553798444965929),(646,69521425955105634350530710),(648,65289927034751441219412030),(649,77380144799410672119767247),(650,391851654649405462),(651,1148536114760810536),(653,8449437548705657290792),(655,9445872508951670333655),(657,9445746381771072970897),(658,1139534415010627648),(659,9445881489758953570344),(666,5172623587974540044265836049186988),(671,130306959990909),(673,2576175538829759720132764454305838),(674,1148550411164024928),(678,123158187999285),(679,7583957037),(681,631421964366411451708906930366),(686,9445872508951737442468),(692,9445872508951534665768),(693,970583076095590595141503926313),(694,38085258954455229361668140),(699,123708011151415),(702,626470506440724837014913581108),(705,1751935993403334700),(706,563012081197359145),(710,77077507516135194125549774),(716,314470925601283958557255327788),(717,633902378396466153429483135184),(723,68010231787098102293971092),(725,9445881507352281546897),(726,68010047306144916779876404),(727,623989487689483388551901577412),(736,1148548762098712766),(737,9445881510652964077758),(744,5192928275964873157226666106740777),(758,70126146885084519554785332),(760,968389382498730167),(765,12953329760),(768,2064437),(769,572019280385155113),(782,4353895502397200211990),(785,1139531660259008580),(786,15436529783),(789,309519165702405844644403707944),(792,3320765255823653191724),(794,118210453495860),(795,139104060407995),(796,609133602681357503401523060756),(797,314470925711986937148620578848),(798,14942317609997687635972),(800,9408979020804720935127),(802,1153061708313116862),(803,5704687637),(815,224858517020718),(816,8523427202929061691432),(817,213856219611140),(818,9076838533990616522902),(819,216055242866692),(820,218254266122244),(821,1153027619828392103),(822,213858904293420),(823,222652312633348),(825,8892375605649576943782),(826,34155733477830425617817632),(827,3186967),(829,3252503),(830,140204713058517),(831,70126147164337935236169813),(832,1148524020133584948),(835,3252517),(838,3350821),(839,35665599322618872151064580),(841,12953575596),(842,1040453574210543748),(843,9445881510652964102334),(844,216057927548972),(846,217707194990636),(848,222105241501740),(849,224854020571180),(850,8523409190731657134287),(852,76473634920157584555679894),(853,222657145061452),(854,2361467000100808409132),(856,1085497268072390852),(857,8449613206687674122437),(858,6510190624),(859,990910679572701236),(860,3187015),(862,3252551),(863,3318087),(865,218259904036963),(866,224307217989731),(867,217709342736460),(868,222108194734179),(871,12819292332),(872,4686022498755535159343),(873,563003285440143392),(874,292756518317727752),(875,32644723813300123787018286),(876,6788856733270719103028),(877,9408924972111030395086),(879,69277554573364),(884,9408668240540568223894),(885,62128917282881),(886,100615448477828),(888,999917328870719671),(889,9445872497402301284404),(890,9335178530960812187845),(891,1139534415213011077),(893,9408924972111030304974),(896,139104060399829),(897,572024230267854903),(899,1031425481684394036),(911,38387933104204405648506956),(912,1139543212245393585),(913,1148557009375387855),(915,69825498677327),(916,81368155865140),(918,9408924967162288283820),(919,1819489987276906528),(921,55617339886213690410459230),(928,631424986976067844014804402256),(939,8449599695888791535749),(955,9408924972110560370878),(956,1148557009375371469),(957,9076798001593970188423),(962,1157494381789184064),(966,572025880072405054),(967,8560320698774942154901),(970,21103522817663573781386730943262277636),(971,77078245480472634096861318),(972,4686036006804967137335),(974,1153061708313116883),(977,2535593388461279037014535565393924),(978,33854018585804027250196524),(982,9445746394417134674113),(984,314463973945725730219746582572),(986,292188005226224540681268002822),(987,4169324483266855952406),(988,101167016222772),(989,17114325164),(991,101709120962600),(993,101709120978984),(994,4021845122214286106644),(995,572025880072536158),(996,30240126828564),(997,29140145315846),(1000,572025880072536126),(1001,4686036006805437079607),(1002,4686004481606971686959),(1003,69827377872958),(1004,387322213545590788),(1005,76473450461726245939486926),(1007,76473781971622239651889184),(1008,1153060609002873052),(1009,140754468831411),(1010,69827176415294),(1011,3320765255823988736044),(1012,117110337593396),(1014,1148541612990840974),(1016,1139543211641413805),(1018,1153060609002799309),(1019,563017031214538760),(1021,66498779337637091628597300),(1025,117107988676660),(1026,314474553264213543429564104766),(1028,572019281996005438),(1029,9335137992517187502225),(1030,828752500584661044),(1031,135802035404852),(1032,571992890495352870),(1033,33854018585810625662386222),(1034,139103322218702),(1035,9445881522749001547998),(1036,9664012297),(1041,76473819184913245789143092),(1043,69827377618952),(1044,486444291267928132),(1045,125901665017873),(1048,609138438938087785239549386760),(1049,69827377856604),(1050,572025879736991852),(1051,37783101318059662709833774),(1052,53332018872373),(1053,463926291520200745),(1054,1026926273861558336),(1057,9445818464106941382829),(1060,55531511914578),(1061,414377898519330836),(1064,1026920776303419446),(1065,1002748963274900479873495744516),(1067,309519165997400627436425879556),(1069,62128917102600),(1070,62128917102660),(1072,463909248687333417),(1075,572025328839942191),(1076,9335065932721978261649),(1077,53332622876704),(1078,2393579378500845701753099444862980),(1080,68726255427620),(1081,1139543209829400736),(1082,563017031214735452),(1084,4169324478868675223593),(1085,140204712927438),(1086,9076811516241478590614),(1088,10256777044790457065478),(1089,172882053839338143530159276793478911459369),(1090,572019282331172911),(1092,1148550411231813822),(1095,105007051874326),(1096,495452588557656105),(1099,55531041751060),(1101,53332488618005),(1103,60480052568102),(1104,4501537032622934777875),(1105,572019281995890735),(1116,571985728915503451014106456151),(1118,572022029969711126),(1119,140750441873553),(1126,1031444175731146949),(1129,69827377741886),(1130,9408708773487305965734),(1133,1153060609606951141),(1134,56630687973398),(1135,9076843046387410083975),(1142,531485236082171942),(1146,572019282331623472),(1149,76472675230039758747836510),(1153,6494006103054195196039),(1154,16107307089),(1158,77380661402831873436532908),(1159,138553900974145),(1161,1130533264211607716),(1163,572024230469492798),(1168,62128917086216),(1172,37782363340203724858834988),(1176,91812442480676),(1179,4685981958111746252841),(1180,572022030372397118),(1188,53332018855968),(1190,37480722248671019093557292),(1192,53332421550148),(1193,69825498669088),(1194,1148557009375387838),(1195,1153061709319692478),(1197,106115690905654),(1201,60480052543558),(1202,567488741648990247),(1206,463924642386993193),(1208,69822679752751),(1210,1148557008100139191),(1213,33853944789819433645621292),(1216,4648867771589467684908),(1217,567488741649006636),(1219,9408965508355497582782),(1220,572024230804594735),(1225,37480832969667857997201452),(1226,1148550411231699120),(1228,35665599322622171222974501),(1232,9408979020803647135934),(1234,4685936903971114770473),(1235,118209782145156),(1238,68726255427661),(1239,140203907358865),(1240,1004420927289540672),(1242,9408974517205159870566),(1243,59380540940324),(1250,968378385771675814),(1259,990910129817288852),(1261,108312969494662),(1263,22542538678277),(1264,631425591586592153365460287678),(1265,990910129816895557),(1268,1148555358832615535),(1271,55531042119757),(1274,47832447107091),(1275,463922444504588329),(1276,1085494518219399313),(1279,33853944789827131569438764),(1280,1139532216055480524),(1283,571992889958408224),(1285,495452590638030889),(1286,9445872506202421362892),(1287,74357203047562045128589462),(1293,1153054008711561361),(1295,138553499295951),(1296,1153060609002873019),(1298,9445872513900143394990),(1299,1824027674583752780),(1300,1783495277937418316),(1302,563012082606932016),(1304,132504104681649),(1307,9076798001593969074199),(1311,463901001410486308),(1322,123709890928846),(1323,8302007727800893161668),(1326,53332622876737),(1335,17047535735),(1336,9335137974922451017888),(1337,62128917299232),(1339,1148550409084141728),(1340,56630687957060),(1342,1139548160047939757),(1346,62128917299292),(1347,1085497268072390820),(1355,869299194170900625),(1358,55531511914516),(1359,53330877685777),(1360,34088551882774),(1361,9224480049372071608498),(1362,990910679573217413),(1364,62129789829217),(1367,1148550411231920273),(1368,76473450434700800018350225),(1369,9445881521099398504670),(1372,77380587498685011130130452),(1374,1153061708313141438),(1379,9076798002144061571207),(1381,5152341178370962201361577613508743),(1382,9076838537839242788999),(1383,9335137996365948010660),(1386,139105066508434),(1387,114905475432540),(1391,572025879736934462),(1400,508967236401635369),(1401,1787976332609732614),(1403,128108541542441),(1409,1139543212245655772),(1410,7932955736241568268438),(1411,122601385541654),(1414,139105000063069),(1419,46734747738132),(1424,38386715538020300621275180),(1428,119859586490514),(1430,77380144799411771899748512),(1439,631423777755100336306609701014),(1440,9445818439365110915232),(1443,131957302001805),(1445,34088551882790),(1448,1139534415213011092),(1456,9408979023553500029150),(1458,9224480048822248685746),(1462,64875145912358),(1463,56628540219439),(1469,54432000286740),(1471,69827377872990),(1473,572024229798355023),(1474,563017029335531597),(1477,1148550411634647238),(1478,14315123789751604518916),(1479,8389402641),(1480,17047142519),(1481,110016824881920224040419396),(1485,62127776063527),(1487,307043285955912527111399260236),(1488,84024698282161779601981458),(1489,279804977871408416812245041188),(1492,38386900045993434027507756),(1497,62129789739056),(1498,4686022498755535536207),(1499,463926292795285545),(1503,74357498236005668642668679),(1507,68726725247027),(1510,463904850171043881),(1511,463901001410486280),(1512,27204041026120537960800260),(1513,88517196349520),(1516,28715419661567709145317420),(1519,140204713058535),(1523,53330676531248),(1524,1841994788790935558),(1528,10773132750418941878293),(1532,4612091385279905538094),(1537,62129789337645),(1538,126457663250599),(1539,633902377325933420680353144854),(1545,8302034750498370273430),(1549,68726255476821),(1550,454917444138770437),(1551,572022031244599355),(1556,68726725271643),(1561,62129789599789),(1563,62128917159968),(1564,563017031214809165),(1567,68727060832288),(1568,1819524072808636460),(1569,27112513582),(1574,140754468757724),(1577,139103053717710),(1579,292179843464115450011937980420),(1582,414377900465774601),(1584,51131653275696),(1589,140202833535100),(1590,35738289045525),(1591,9664471073),(1592,1572917),(1593,14499388562457818710020),(1596,55531042127892),(1606,27112415278),(1617,1819484489450373164),(1618,314455812589494558115252715524),(1619,9408979020803043082444),(1622,106111328813108),(1628,62129655373895),(1637,9408695262138332397718),(1641,1783487578738401321),(1642,13429788191944442880044),(1644,382836208453361669),(1647,114903528841233),(1651,123314603001751481291939888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2754684 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb5e00c89550e31 0x160c5c642db8546 0xb6e14c82da85df 0xa9434c856b05dd) (w 0x4c08481990552 0x47c5e7813b02ce 0x642c38627000a 0xb6c03d80170546)) (q (w 0xc443a941098532 0x47e313878512ae 0x642c380050e1e 0x1f62154c1090546) (w 0x5ac0518cd9006a 0x28c14e81450386 0xd62258cd90516 0x51e225814709f9))) (q (q (w 0x1b8c0a380a110a5 0x59c08d868b0d1a 0x13f20a3c27312ca 0x922139c44b0f8a) (w 0x254216dc219010e 0xdd4233848309be 0x9cc06d886b0966 0x51c4d6896502ce)) (q (w 0xa8422580b1006a 0x642c3862707f2 0xaa4084807b002e 0x1c6201ac7110436) (w 0xd403dc2a3059e 0x42463587388213 0x2062084c035000a 0x14ec30b843b155e)))) (q (q (q (w 0x4c08d868d0dc6 0xadc0da816702d6 0x161c3138293050e 0xd342fa8109002e) (w 0x17ac321860b0696 0xa8c4448651091a 0x243a009c019006a 0xa1c15b81b5113e)) (q (w 0x15642b780130c26 0x1944313848d0c8a 0x4241518019006a 0x4c16c805e8027) (w 0xda40d540138212 0x1c2c300842680bf 0xb3c084c48d0032 0x4c002870f0546))) (q (q (w 0x12c3874013806a 0x7c383404b8546 0x8ec3a7874d04da 0x93c094805e803f) (w 0xb9c0b0854b15ee 0x8ec00f82010b52 0x172c2e380170bb6 0x152c1da86450ade)) (q (w 0x2224321860b0696 0x1c3c24685eb121a 0x7e00c8651000a 0x282c3a782011329) (w 0x15bc2ac890d002e 0x1c3c24685eb0c8a 0x7c00c8651000a 0x14009804b003f))))) (q (q (q (q (w 0x2432009c2a3006a 0x1c3c32885eb091a 0xd400280130322 0x22009c0190546) (w 0xb645f3873b0a9a 0x47a01ac01305ba 0x1c2a025c0190b0e 0xc1c384405f806a)) (q (w 0x17c388844b053e 0x2cfa02fc0350096 0x90c2ac830f016a 0x17ac09d82cb10c2) (w 0x47e14c82d68237 0x268408d89b50c89 0x161c31387850942 0x51e2ed80170032))) (q (q (w 0x2d2c14580a30289 0x41c07c41ab8896 0x5bc3a6883d10e2 0x172c2fa86170a52) (w 0x1c542b7877713c2 0xb7c22580b10356 0x642c386270236 0x184c2ed80170476)) (q (w 0x4c02f811f028e 0x4c5f3405f8942 0x256c0e7801881f3 0x17c01a811f8c4e) (w 0x256c16a8734806b 0x17c01a82990c4e 0x36402881c8806b 0x6414c8544828f)))) (q (q (q (w 0x45c3c040f981f2 0xba208bc017179a 0x45c2b7881709fe 0x161c31387850bd6) (w 0x156416541178032 0x32b438c874f0c82 0x642ed80170c4e 0x128400c811700de)) (q (w 0x21841b18c5c80df 0x45e2258bcf0276 0x283a0dac2c90e9d 0x7262f586530f3a) (w 0x2e841228c730cf1 0xf8c1ee80870b76 0x15bc0a381c9107a 0x1400c8117036a))) (q (q (w 0x112c058823b0bd6 0x5c2ed801300de 0xb244d84087816a 0x112c058868f010e) (w 0x17c009862700de 0x3e401a85db002e 0xd6002870f0e22 0x1c3c025c11f0095)) (q (w 0x21e14e805f800a 0x21c08bc44b06a5 0xd407c871100be 0x14037870e80bf) (w 0x21e0ce861680df 0x1c3c39689e10e29 0x128408fc6130032 0x91409d87bb0e1e)))))) (q (q (q (q (q (w 0x112c04385b50bea 0xd40c8801300de 0x176c00b800501f2 0x1c62009c71100be) (w 0xa64009801900ca 0x19408440358436 0x6402fc0050e1e 0x1c2a037c013006a)) (q (w 0x1bc00f82c9006a 0x25ea009c013006a 0x6201acbc7170a 0x3e614c806f84f2) (w 0x12c388829f022d 0x12e002870f01f2 0x2602037c06f0435 0xa2c0d581b10526))) (q (q (w 0xd207cc19519b2 0xd62da85bb042e 0x2dbc01a89830489 0x176c22581950276) (w 0x30744368848806b 0x1c5409d803509a2 0x161c313844b0532 0x5c2ed80130032)) (q (w 0x12c0378711000a 0x645ef8718806b 0xe640f6404b806a 0x11bc24b84ad0696) (w 0x45c14f804a8213 0x185a08bc04b0532 0x424294811f0bea 0x3340a384d702de)))) (q (q (q (w 0x15bc27c81d30a32 0x1c3c11d844b006a 0x12c08b862701f2 0x1400c80170026) (w 0x9140d881ee806b 0x2a7c0b185bb16da 0x112c17b832b1092 0x65414c80350e26)) (q (w 0x161c00b81170bb6 0x1c4402580130032 0x15bc1ca8474806b 0x1ba025c1890ca2) (w 0xd402f806f8532 0xa8c00f405f8032 0x1bc38786510ba2 0x5c01a80050032))) (q (q (w 0x6d400f40178bb6 0x17c01a806f002e 0xb0c025872c802f 0x1944246856f0c8a) (w 0x1c3c00981d30e16 0xd4002801900de 0x2af2009c70d002e 0x15bc32980178592)) (q (w 0x103c05a888e803f 0x4c1e685eb0816 0x14a42718674806b 0x12cc21d842105a2) (w 0x1c5c1ad83a714e6 0x12e12887090e2a 0x1c4202fcb6f1885 0x145a025c70b0096))))) (q (q (q (q (w 0x12e385804b0522 0x1be3bc8723194d 0x1c2c025801304a2 0x3014026841481f3) (w 0x87412f81da8213 0x2d8419d4117934e 0x105c2c680b9071e 0x4c1e685eb0096)) (q (w 0x3d208fc3110097 0xcb4027845317a6 0x5fa027c3a70722 0x2d40e18aa1027e) (w 0xb2402781898762 0x1c5c3888715074e 0xb6400986270e12 0x71a027c11f0096))) (q (q (w 0x3dc277891302ee 0x21d425985290e26 0x261c2e082f10c2e 0xe3c42e815508a6) (w 0xb241d385eb061e 0x1c4438a83a70312 0x47c02787090e2e 0x12c16c80130c4e)) (q (w 0x195401a8708809f 0x12c009804f082e 0xf3419686f0806b 0x4c01a804b09f6) (w 0x96c0f985ae809f 0x21744c382f10b96 0xf342f5830f071e 0x13c3788349068a)))) (q (q (q (w 0x99c16183cd0e22 0xd402589750e2e 0x1954263404f8026 0x4c01a82c3009e) (w 0x14d201ac04b0bd6 0x13e0fd81f10592 0xcb4602804502f1 0x4240208178808b)) (q (w 0x8da022c045082a 0x200c3f4800d0242 0xf342f5804f008a 0xc62022c2390026) (w 0x74c1028bb3077a 0x134023804102f2 0xf342f58325082a 0x1c4a020c2390026))) (q (q (w 0x287c3ab8453026e 0x10440187e9001a 0xe040098711008a 0xd465687170472) (w 0xb82020c6270096 0xd411c80410caa 0x217201ac0130096 0x106187880313c6)) (q (w 0x10e2022c64f044d 0x13545518027012e 0x14a42958713017e 0x13bc1f38694808f) (w 0x1c4c05f812509aa 0x1d04294852b008e 0x4c1d383cd0bd6 0x233420489d6808f))))))) (q (q (q (q (q (q (w 0x1dc19e404b817e 0xdfc65c86a714e6 0x163c0dc856d0d32 0xe9c2958a2d0516) (w 0x9c1b5804a809f 0xd2c0278713017e 0x11c2e3860b053a 0x1c6416c84f90c4e)) (q (w 0x1c5c0098035008a 0xa8c098808c808f 0x105405a8aa10386 0xf342f5857b0646) (w 0x31c438480470026 0x1c2a023c711006a 0x21ec01f404b8526 0xd41e684170d4a))) (q (q (w 0x131201fc013008e 0x170c2318a5706be 0x2a84151803f0caa 0xf3420b86a50e12) (w 0x11c06280b5006a 0x99c019403f8026 0xfc01a8c710586 0xbc421083fe8067)) (q (w 0x275c53984b3186e 0xe9c566880306b6 0x314c38887170e16 0xf342f5862707f2) (w 0x9440098033006a 0x47411a403f8e16 0x83c3bd87bb1006 0x105415180b5048e)))) (q (q (q (w 0xfc2bd83230aa6 0xf342f587090bb6 0xfe0098033006a 0x12cc07b82c9038d) (w 0x1c5c1d3823908a6 0x1c440198627195a 0x2bc08b403f807e 0x32c11284bd001a)) (q (w 0x16b2023c15104be 0xf3420b84130d4a 0x1de0a98bbe809f 0xcc023804f007d) (w 0x3e2019c013006a 0x1bc38c403584ca 0xaf412e8278807f 0x149a01ac0350066))) (q (q (w 0xcc07c82070ca6 0xaf419d4035806a 0x4c019806f006a 0x11e07484c6806b) (w 0x7d402383870589 0xcc01a8651018a 0x141a019c0130bd6 0x1c542f5861d146e)) (q (w 0xf3438c86050e12 0x12c01986250026 0xe9c43c817e806b 0x1c2438b8715179a) (w 0x1c4416c80330c4e 0x11438c4035806a 0xa7c01a801318e2 0xe9c4f48af0806b))))) (q (q (q (q (w 0xcc38c870b0c0a 0x25d438c4045806a 0x1c4438b8035008a 0xa7c009803f053e) (w 0x79c1ad87de806b 0x181438b86df074e 0xcc01a86270e32 0x97401fc013007e)) (q (w 0x2604164811a808b 0xb64313828f051a 0xe9c01985850bb6 0x20c0e980d2808f) (w 0x11b41b0805506da 0xc3c035843110b6 0x17ac20a80f501e2 0x2602027c2c9074e))) (q (q (w 0x3400787a30f6e 0x102007c0b50182 0x2b340078415009e 0x30fc07b8453051a) (w 0x1be42c280470e2a 0x1c5c2ed83a70396 0xf342f586270e12 0xcc01f86130026)) (q (w 0x3e01a804505b2 0xb2450d8b8f0df1 0x3c01f80450ca6 0x3c31a8044801f) (w 0x2a82007c711006a 0x31405a870900f6 0xd60258013001e 0x121c34b87ad0695)))) (q (q (q (w 0xa8c01a8655098e 0x105c2f587091542 0x4c00780c5016a 0x1c242038714806b) (w 0x1a9418780c5016a 0xfc422e83f30696 0x2e420980351006 0x4c1e684170bd6)) (q (w 0x4c1058033001e 0x29ca007c4a1001e 0xa443aa4033944e 0xfe226875e806b) (w 0x1c6a020c44d0e19 0xa9c4254045801e 0xe8400080a9153a 0x28a434589490952))) (q (q (w 0x11cc23c83d30d56 0x6386886b008a 0x1652023c3b30695 0x12e151862d056a) (w 0x32420e86470c71 0x1c242f9846f094e 0x1c5a027c0010956 0xe9c300870b14e2)) (q (w 0x1f0c384844d095a 0x13c00080f701fa 0x60708000809f 0xf8c1e2829b0f61) (w 0x1c9c05488390076 0x114000803b8bb6 0x6386804f07f2 0x1ed2027c3a70309)))))) (q (q (q (q (q (w 0x1e1c3c18b7b004a 0x1be537803f0152 0xf1414482f30969 0x20e41f187270b66) (w 0xe9c054844d0536 0x1f9a03dc06f14de 0xf1414482f3085a 0x1c9c1f18b7b0b66)) (q (w 0x1134054829b1072 0x4037807b0efe 0x23ec554406f801e 0xa2425a407b8baa) (w 0x1c9c2d983c50072 0xe9c226829b1072 0xfe4007871b0baa 0xe638b806f09f2))) (q (q (w 0x159418985b112c5 0x4f40b4406f9706 0x26240b5408380b2 0x1e243c283da811b) (w 0x129c01a829f0522 0x4d404640358b0e 0xbcc14480590fce 0x20e41f184b90b66)) (q (w 0x23623980a90536 0xa2431781bd0d59 0xa6c41c85b3058e 0xa442ea8727011a) (w 0x401c8035089a 0x5743c34039801e 0xec66c80350536 0x3c1fc844d0146)))) (q (q (q (w 0x69a01ac0010072 0x2fc27840398ac6 0x23624f86b28077 0xbb40b985130695) (w 0x74432240978cae 0x2a62f78acc8147 0x2e6242848b07dd 0x1c32062c31308fd)) (q (w 0x2e6c0df40d388b2 0x1052074c2b1036e 0xb0417340f98182 0xa7434e410984ce) (w 0xbcc4ff41178516 0xf7c1f18617078a 0x173c0248b048237 0x25a024c3910de2))) (q (q (w 0x25e20b84650172 0x315a024c04901e9 0x47e108809f014a 0x32024c0c90091) (w 0x133c4b641358496 0x5ec0af8180826f 0xee26a803a827b 0x1fc416986931681)) (q (w 0x13c40fd855682a7 0x1f2c11641558302 0x25340ec888482bb 0x125416480a282bf) (w 0xb32051c0b50fda 0x5ce44485751086 0xc820bbcc070a29 0x158c2b0811702e2))))) (q (q (q (q (w 0x14a417886b91552 0x13c427986830d0e 0xe9c2a781070232 0x1c5438984d5017e) (w 0x5e6071889a822f 0x1c6c1ec81170f92 0x1c4438b841b074e 0xce35a8032822f)) (q (w 0x37c542835d144d 0x3a206fc03301c2 0x3a62ed82110372 0x3a406fc0df1919) (w 0x1c4438d83a7022e 0xd438740e98e2e 0x3a4388870d000a 0x6e45b78bb281d3))) (q (q (w 0x5fe0ca8c02822f 0x84411680df0231 0x5e434e86870836 0x45c15c83a71866) (w 0x1c5c388871b0ab6 0x11e431740e981d2 0xd5c19041178ac2 0x46631d84790d7e)) (q (w 0x11bc09880e70419 0x984064873304ae 0x1c3a073c55b0582 0xb0422f88b90192) (w 0x1c6c38887c30e16 0x5e6074870902a2 0x60c25984770231 0x5e407e83a714e6)))) (q (q (q (w 0x1c6c38887170e2a 0x1f0c073870a8233 0x3f401940e78e12 0x30cc0738c1f0d42) (w 0xd542ad88a30e1e 0x1c6c1d385d50232 0xce07487170e22 0x29f44eb809115a9)) (q (w 0x18c2048c18f05e2 0x11cc01c854f186e 0x39e53983a708f2 0x2d2a01ac0350e19) (w 0x12c1908ce702c6 0x1c9c35f86a308e6 0x3234144870b150a 0x3ac01c829101c2))) (q (q (w 0x58407380f70e32 0xe9c384854f0f92 0x46624f877a81d3 0x3a607380db01d1) (w 0x9fc42e8c530121 0x3c4187832300d6 0xf342f7841501ea 0x11bc240406b89aa)) (q (w 0x1c4a035c0f700d6 0x1c2c160806b01be 0x1c5c01c829118de 0x1c6438d80c9006a) (w 0x39c07480330e22 0x1c6c38c80eb0e1e 0x1c5438b80330e22 0x3fc172406b853e)))))))) (q (q (q (q (q (q (q (w 0x5845e682a30123 0x74c027870b0e12 0x12c206fc55b1766 0x1242378a8501c2) (w 0x1c3c27c83a701fe 0x35c06f82c106aa 0x1ac027870b0ab6 0x1c5c01987110e36)) (q (w 0xc8400886c08067 0x1ae14f81708023 0x3c387801907b2 0x10fc23840198066) (w 0x35e0b687488067 0x202206fc15f0fcd 0xbfc1ce83a30e3e 0x39e2eb88a310ce))) (q (q (w 0x312074c5250eb9 0xaac38183410bfa 0x35c3b440c58ab6 0x5e32a801681af) (w 0x2aa078c0a90019 0x3d614f80ab8aee 0x1aa200ccc710032 0x57e2f986f7134e)) (q (w 0x80a0b1c00502e1 0x54c3498461008e 0x11e32c80ff1436 0xe1c10386590772) (w 0x1e0c007876482db 0x1ce4007874482e3 0x7f42e680ba82f3 0x99c201817b02ea)))) (q (q (q (w 0x2ee0a88387040e 0x11420bac2530695 0x10620c1c6e71452 0xdf42ae41858cba) (w 0x12624780488313 0x254c513839b0d55 0x5b4637419d8d6a 0x1c2c00c86a1033a)) (q (w 0x19cc1a5416d8e32 0x91423484610262 0x69e0d682b105a6 0x1c640d3828902d9) (w 0x17543848211070e 0x1c2c05d800f0e36 0x1c54387829f0032 0x5b407a871082db))) (q (q (w 0x8a430040f58e16 0x1c2407a80010e22 0x1c54387870b0176 0x3f40ce40018032) (w 0x3d6637819c8177 0x6148829b0001 0x600080eb0c01 0x127c03680b501dd)) (q (w 0xa8c1a58b29048e 0x54c175846908c2 0x19bc07b8c6f010a 0x3c38d8c8d033a) (w 0xe2c10880190cb2 0x62438984d1022a 0x81c2eb87c9020e 0xd400c87190cb2))))) (q (q (q (q (w 0x2ac000831d0e22 0x844007871b0e16 0xae43ca84a281d7 0x2942d085590282) (w 0x1c4c1be8541013e 0x84438d80010032 0x294652811e81df 0x1c3c007871b013e)) (q (w 0x3ac07784d10716 0x81c2eb8211063a 0x400c87190cb2 0x1c3c007871b0e16) (w 0x408487088003 0x1c2c10387190cb2 0xa6c148829f0032 0x1ae002806a8003))) (q (q (w 0xc1450040018002 0x3342a086b10fc2 0x642c3800a813f 0xd2a005c0010baa) (w 0xf3423484610be2 0x6b40ce8c8c814b 0x196455c82d301b6 0x118418a80a481d7)) (q (w 0x3c38d80eb08d2 0x401a809f0e26 0x2c38480190cb2 0x1c4401a809f0e26) (w 0x6438580ab0cb2 0x2e38c800f0e36 0x2a04fc0cd0fb5 0x2e38a829f0522)))) (q (q (q (w 0xabc45f80f50d41 0x8ec5e680dd02c2 0x2c000800f0e36 0x29600c86590e1e) (w 0x19641e682130be1 0x37462987e081bb 0x150439080a50e12 0x1c3c01a80190cb2)) (q (w 0x10b410a815c806b 0x264c36e85fd0cc6 0x26dc17a82fb0a7a 0x43c41d84d10106) (w 0x1c4403780350e26 0x1c6c00c85870156 0x1c3c0058001001e 0xa6c14f8c710e32))) (q (q (w 0xddc19c400180d6 0x5cc0a3400b8866 0x1bec28c83af0d2e 0x1cc32240198ca2) (w 0x23b428185590b6e 0x35c3b04035862e 0x1d9c007878680d7 0x1ce36789c480df)) (q (w 0x1ac002801d01d1 0x12ec419406b86de 0x1f443c68939069e 0x4c3af40a58baa) (w 0x376227830c81af 0xbfa074c59b1565 0x124407440eb8b66 0x3a632886db075e)))))) (q (q (q (q (q (w 0x1a840cb80fb0339 0x209a077c2b91866 0x24c33340f580b6 0x2f4441867903ba) (w 0x90c18d82170116 0x4ec4d285671022 0x24e155838d0aca 0x23340c7800100e9)) (q (w 0x135c066814d088a 0x1d600085ef09aa 0x3207dc1ff0019 0xd9c0aa87e911be) (w 0x2fc01d81250782 0x8e409185ef09aa 0x17c16e41098002 0x17e155835b0176))) (q (q (w 0x1c2c087c659030d 0x1d4388871500be 0x3c38d8123012e 0x17e000801d0e1e) (w 0xaac1fb80b50a21 0xd6c33a41158ab6 0x175438882831272 0x1c6c38582ab0e2e)) (q (w 0x47e00e870f001e 0x45456385ef0e29 0x119420b88030172 0xf34385811f16a2) (w 0x74387800f0e36 0x3ba05cc0010e2e 0x3be1d3855b1146 0x3bc38a80bf00ed)))) (q (q (q (w 0x8dc1e5880f1006 0xb6405582390e22 0x48c02f87170172 0x74387800f0e36) (w 0x146a02fc0010e32 0x1c2412f80cb1006 0x1c6400e870f00be 0x1c0404f405f8002)) (q (w 0x23407840778a82 0x2b1a04fc3cd0612 0x341e683eb011a 0x3c600080ad015e) (w 0x3462983e90341 0x45600080ad015e 0x2062057c0af02ad 0x4a40b486931436))) (q (q (w 0x1f8c2e383ed020e 0x1c2c32c87e111b6 0x1dc38a813b0126 0x1c6c00e85870a82) (w 0x1bd203bc001001e 0x103420a84ef0b7e 0x11bc1878529099e 0x22445548501016a)) (q (w 0x4ec2ad81a9075a 0x17541e68715072e 0x1dc38b800f0e36 0x27c04680f8823f) (w 0xf34178885d061e 0x9fc068408d8bde 0x1b407980c101a3 0x11bc07b84150d26))))) (q (q (q (q (w 0x314c54284b30646 0xe9c1e6843b08c2 0x1264068406d8bde 0x1a406380a901da) (w 0x2b440180ff0d26 0x23415f806d13ae 0x1be408f85ef09aa 0x1dc38b80b91056)) (q (w 0xb9a034c001079a 0xb0432c872103be 0x310a03bc0010e12 0x24046ca070176) (w 0x3c38d80770e16 0x1de00080690e12 0x13c38580af0e51 0x8438a80770e2e))) (q (q (w 0x17c38c80690e12 0x13e000800f0e36 0x57c04b80b90e11 0x1c6402787110156) (w 0x13e38c801d0e1e 0x188202fc001021d 0x17142df8235022a 0x17bc33240698002)) (q (w 0x25e14c804e80ef 0x13d2056c25d009d 0x203c11b83cb01e2 0x13c22988330a52) (w 0x41403140af8002 0x9540bd813d0302 0xdf4103865d03ea 0x411c812300ea)))) (q (q (q (w 0x304401813480c7 0x17ec247850d018e 0x42438a8adf0546 0x1c4420b80630e2e) (w 0x1c3c0568239015e 0x48c11d804f0c26 0x237c40640638002 0xf041b38155101e)) (q (w 0xee26a80bf0076 0x1c5c3e9855b0e2a 0x8e406a8711064e 0x184c0918063015a) (w 0x2182031c001009e 0x2bcc34e40758546 0x9142b3831b0116 0x17843eb88610486))) (q (q (w 0x7bc072408b8276 0x409d808b0562 0x3c411080ce815f 0x14643588027013e) (w 0x1c5426a85ef019a 0x21c1468529015e 0x1c442298b8f1066 0x161c38782d90bee)) (q (w 0x614000804f09b2 0x304c38840278e1e 0x2c841248473016a 0x14cc18784330b72) (w 0x224461c850108de 0x2b7c2ad83ad106a 0x2e62f085f70276 0x2a12052c28d0149))))))) (q (q (q (q (q (q (w 0x1a8c06e88330a86 0x45c2c280a5055e 0x17842fb83a70072 0x1adc04f40a5809e) (w 0x105c3528a5509a6 0x2e438a80a50e22 0x1c3c1e680270e2e 0xaca013c001009e)) (q (w 0x1c540a583170276 0x337c37c409f8bc2 0xfd409684c905e2 0x167a052c3cf14aa) (w 0x29205cc4c90a7e 0x2e2052ca55165a 0x29605283af0ae2 0x2e6249848902e9))) (q (q (w 0x13cc2ce83eb0995 0x29411782eb150e 0x17ec32e83270172 0x146434980d50e22) (w 0x13c04f84d509ae 0x1f4a04fc001004e 0xfec1db40a58ab6 0x17dc1e88217048e)) (q (w 0x52205cc47b0bc2 0x8ac3fb83fd04ea 0x2942fb88d30172 0x1f4c2b185e10706) (w 0x16f43618cd28173 0x22f4120823d02d6 0x5243fb83d10792 0x1f4c2b180b9055e)))) (q (q (q (w 0x27c38b80a50706 0x136403180ad004e 0x9e2f0804f0bee 0x604021880301f5) (w 0xdf4103825502f6 0xea031c0010246 0x18c091804f0c26 0x197c06e403b8002)) (q (w 0x6b42d185290c2e 0x1e5c0ad85f50382 0x17a42b78371070a 0x2e2c06c8051028e) (w 0x428c84d70df6 0x218421b827680a3 0x6a04fc5db062e 0x101a00dc59703b2))) (q (q (w 0x2e3c00a40a5862e 0xec38b8715074e 0x25c38587bf00c6 0x3c387804f0e22) (w 0x5600080270e36 0x28c18b8b0702ed 0x18c01d86550e2a 0x5404b870b0f7e)) (q (w 0x9c38d800f0e1e 0x14438540158002 0x8ec04f8715038a 0xee38d800f0e1e) (w 0x25b418185b103ed 0xe9c18b89f714f2 0x27d45f4816a80a3 0x14c40ec81330686))))) (q (q (q (q (w 0xe7c146801b106e 0xe9c019805108a6 0x1c44059803b0e2e 0x1c3c02783d909b2) (w 0x54013871b001e 0xc5c03a80348037 0x6432887150276 0x2dc34e40198e1e)) (q (w 0x1c2c0f382a5052e 0x21842ac855f002e 0x13e418b80a50296 0xce007870f0bb6) (w 0x90c12381331945 0x195424a81e88077 0x1c542f482990e16 0x1c5c41586f90066))) (q (q (w 0x3c00a801b0032 0x9c027871b0bb6 0x8141648090802b 0x16aa00cc453083e) (w 0x23c384401b8caa 0x77c12e40278002 0x8c2019c001009e 0xcc0388081134e)) (q (w 0x13c384821d0be6 0xce00a80010e1e 0x1bb2028c0150e11 0x1c6c03886e90d02) (w 0x1c2c06a81df0e0e 0x14410e87110532 0x40278033002a 0x56414387e680c7)))) (q (q (q (w 0xc5c0d7805306b2 0xa1c15b810280a7 0xd4328871703ce 0x14c38d8ccb0262) (w 0x8740048297035e 0x418b80810bb2 0x1c5c2fd831e806b 0x9f4029c71b0576)) (q (w 0x176401a870b03be 0x40108715094e 0x77c46a8052806b 0x16dc281813104ba) (w 0xc5c01a80b511ba 0x87403184a70e2a 0x9c02780510042 0x401985d9002a))) (q (q (w 0x458684f6802b 0x9e2a08acf0b8e 0x44c019c5ed1065 0x4c38d80270e32) (w 0xdf409180150e1a 0x3f40f540278002 0x4c38d82ab1272 0x1c2438687170bb6)) (q (w 0x1e1c01f86ea806b 0xce0008032809f 0x9e00a80270069 0xd63af80930eb5) (w 0x14607e80bb0e5d 0x13d2029c015007d 0x25441788331026e 0x2974259837504e2)))))) (q (q (q (q (q (w 0x14e2a0805301fa 0x232031c637031d 0x24c029407181fa 0x4c2a08a87006a) (w 0x5c2029c0150b0e 0x2a1c029807580a2 0xb6c25b40538a82 0xfc041805b0cde)) (q (w 0x28fc0b484230126 0x1d400980350276 0x15f42b98062806b 0x41c0948035012a) (w 0x161c128854100a6 0x400a80131722 0xfe0388178806b 0x1daa01ac027006a))) (q (q (w 0xd439c801300a2 0x9a01ac027002a 0x54009804f00a2 0x9e013803f006a) (w 0x6040bd80431019 0xdf4091870b040e 0x1b4a01ac0010f7e 0x11cc08d89ff01b6)) (q (w 0x14143938833010e 0x1c642fb870d0226 0x12b201fc01509b2 0x90c203862d066a) (w 0x199c33c80bd068e 0x5a425c805b05b6 0x10ec393813b0106 0x147c08387e10e2a)))) (q (q (q (w 0x1c3438583650cb2 0x4c38d8b91007e 0x1c2401a8587002a 0xb6c3ec40358002) (w 0x6a425c803f93be 0x9639380250276 0x461f180a10021 0x1c241bd80ef0e29)) (q (w 0xd438b80130e36 0x54013870b0e1e 0x5402040438002 0x20dc10b83b68083) (w 0x943938473049a 0x139403f88330b0a 0x136438c81130bee 0x543868039074e))) (q (q (w 0x228425780de809f 0x18b4364867b03c2 0x1aac36385290c52 0xbc417984f5173e) (w 0x135434a812b0022 0x2a1438a846f08e6 0x184c02080250e4e 0x10c20e83a7009e)) (q (w 0x1c6c01a870d0e2e 0x5426c80131722 0x9c3878709094e 0x5403340258002) (w 0x1c32012c025004f 0x195c2b44035802a 0x10600080250e22 0x8ca021c001024d))))) (q (q (q (q (w 0x411a404f8002 0x14e000823680a3 0x87a031c0010439 0x409540758002) (w 0x20e00087be80ff 0x9ba048c00104d5 0x41e540958002 0x27e00086d8812f)) (q (w 0x1bca050c0010809 0x43dc40a38002 0x2b600087fa814b 0x77a05bc0011045) (w 0x40a140b98002 0x33600087e8817b 0x82067c0011005 0x40b740218002))) (q (q (w 0x366000840081a3 0x18d206ec00109ad 0x431540df8002 0x3b6000885681cb) (w 0x48a078c0010781 0x411c40f38002 0x3ee000812081f3 0x97a004c0010011)) (q (w 0x408e41038002 0x23e000808e820b 0x53a084c0010939 0x45f8410f8002) (w 0x32e00080ca822b 0x3182000c0010cc1 0x10438b411b8556 0x24c38540418e32)))) (q (q (q (w 0x1401287110156 0x1c6a020c041006a 0x54388818d00ca 0x1bc0208719004a) (w 0x10601a80050082 0x159414b83e50065 0x4c38d87d70ace 0x1c6c07982ab002a)) (q (w 0x10400a837d0026 0x19ac09e4033806a 0x20c32e820702f6 0x3cc27c80330e16) (w 0xce012871106fa 0xa5c2dd8217033d 0x269440882ad0866 0x1962f285f70276))) (q (q (w 0x20140458443010d 0x9142dd8217170a 0x1be2f285f70276 0xbac02e81d302d5) (w 0x17ec0698087015e 0x197403782a3055e 0x1c6c2fb80650e16 0x5426c83f90026)) (q (w 0x1c4409d80350082 0xd410d8033004a 0x9438840338e2e 0x3442b9818e8083) (w 0x288438a801501ba 0x142a086570e1e 0xac44bd405d8e32 0xc2c2ac834d0fae))))))))) (q (q (q (q (q (q (q (w 0x14a403f86b101a2 0xa34419867f010e 0x1c6c38785f701a6 0x135428c80e9000a) (w 0x5426c805d0e2a 0x1c5c0208033006a 0x17f421087e4800b 0x17607c83268067)) (q (w 0x110c1e1881316fd 0x14384406588aa 0x16dc58b83c2800b 0x2244280842506f2) (w 0x1be2f0855b075a 0x1b742c78cd507b9 0x1f9c33683a305e6 0x16cc2fe8313027e))) (q (q (w 0x78c48b834100fa 0x1c2c2ad82b90556 0x1c64020800309b2 0x1f638a8035000a) (w 0x4c4408820f00a1 0x1c2c08685590a1e 0x2fc078878f05e2 0x5403e84d50bde)) (q (w 0x10438c800301e6 0x814482407d806a 0xa8c2fd82e50096 0x2dfc385808315be) (w 0x9438a855b0f32 0x12e002807d0b0e 0x2ed40c8856307c9 0xd9c2ab88351066)))) (q (q (q (w 0x13c438680830a52 0x135405f80f10002 0x1f430985f70096 0x17840028587002a) (w 0x3ac1a8400181e6 0x38405884b707be 0xb74142829501b6 0x178401280150e1a)) (q (w 0x400281e70556 0x4cc04d86d08097 0x1c2a03ec2ab0bc2 0x10438c80038006) (w 0x158421740418096 0xfa025c7d711a6 0x156c0d4806f0282 0xd42f087150276))) (q (q (w 0x400283f9004a 0x16242c58830807f 0x234c40285591852 0x1be2fb87f70fae) (w 0x1bc02c805b0375 0x13942fb86d10096 0x29c1f1404b8bc2 0x5f4337406f85f2)) (q (w 0x1b14450806f01da 0x185c15086a30d42 0x12c15782b108b2 0xfe42f084f90bee) (w 0xfc26a80350bde 0x104000802509b2 0x9c3874001800a 0x46c25c40018002))))) (q (q (q (q (w 0x6641a8400598da 0x59c5b6805b0432 0x962f0816b1022 0x1c6a002c2ab0009) (w 0x5400080358026 0xfe04780018e12 0x165447a817f065d 0x2426c8a07183e)) (q (w 0x40108a6f03ce 0x156c01f80150026 0xfc03887108083 0x5600a80348097) (w 0x17d4134404b8096 0x13ac2e48a2480b7 0x202c2d288150af2 0x74c0f286f90776))) (q (q (w 0x1042037c48f0cae 0x12440a85c9097e 0xb741518b0311b6 0x17cc00480c900de) (w 0x15040008021007e 0x1c5c38c86571442 0x10438a403f8096 0x5401f80010042)) (q (w 0x56013870f0532 0x9c38780df0e15 0x1292000c0150002 0x5615580fd0176) (w 0x86388870b0e12 0x9e06680a50019 0x40c06580cf0129 0xfc004808c807f)))) (q (q (q (w 0x1c4438780210e1a 0x2e4c1ee40218e16 0x27bc35586e110a2 0x254c52e84b308f2) (w 0x944309813901fa 0x841ec80150e7a 0x694381403f8002 0x38c63c85b3058e)) (q (w 0xce15584570066 0x4545d086770d05 0xcac2dd83c70336 0xbdc1ee83e31052) (w 0x1264d688048083 0x1db4025c0330081 0x122037c0010556 0x266463640499836))) (q (q (w 0xf741f1832b0b76 0xaac03782f70066 0x175401f876d0e76 0x138201fc0010042) (w 0x8401f83d9002a 0x9401b8004802b 0x1bc0f3807d0c06 0x175400a876d0e76)) (q (w 0x16000803f0042 0x1d34041883d013d 0x56000874b089a 0xcfc008816510d9) (w 0x44426e84e913de 0xcac42487270336 0x113400a883d005e 0x1d2c39a874d0baa)))))) (q (q (q (q (q (w 0x160008021000a 0x32412d810f0d9d 0x26408185f300c6 0x1ca002c0050042) (w 0x6440ee810b1262 0x14388401180c6 0x1f9a002c70f0e16 0xa0c49c81910faa)) (q (w 0xa8c34983a7074a 0x81443982e50e2e 0x98c26086f901fe 0x42200ac5d501f2) (w 0x1a4a010c2070cb2 0x8602f8021020a 0x33c00680fb00a5 0x2a438a4025819a))) (q (q (w 0x1c5c00a80ef08de 0x9406587090042 0xb641e680f90e32 0x14dc2398434802b) (w 0x18430b83d70e2a 0x1be401280ff040a 0x114c5c782a1051a 0x1c3438980150bee)) (q (w 0x1c44002800101f2 0x127c034877a802b 0x18842a48c53025e 0x196400383cd0c3e) (w 0x1fd41a540078002 0x16fc303811918a6 0x1e1e68659000e 0xb8c1df8b471205)))) (q (q (q (w 0x156407b8c6f0446 0x12c41a585c7189a 0x11bc24c8acb00f6 0x1dc054832918a6) (w 0x24dc1d387150bde 0x31c00387170712 0x438983cd0c4e 0x286c1d486f88043)) (q (w 0x152421d86930966 0x9632c861f0c42 0x1fc41fa8031025d 0x15c457b40318002) (w 0x12cc1cc85a90b4a 0xc421d8c530c36 0x172c30480511462 0x960008659004a))) (q (q (w 0x11a44fc8af7008d 0x3dc637815318a6 0x41e68659004a 0xfd41788320804b) (w 0x11e4514843b0d7a 0xe9c35a8a730966 0xb8c03c81cc8063 0xac02880a30b9a)) (q (w 0x199c042800d13b6 0x16418783210d76 0x248442e811700aa 0x189c1fa82f10c46) (w 0x1c4c24d80cf0baa 0x438a8717074e 0xb8c2e3861e8057 0x10c03c855500da))))) (q (q (q (q (w 0x3402880230052 0xc8c05a80c1017a 0xac629846900ee 0x17bc01880f718de) (w 0x1c5c1c489370e2a 0xf3401080cf004a 0x8600087130baa 0x158422081071745)) (q (w 0x1ec25684cf012e 0x11bc5658c5304c6 0x17bc054832900ee 0x24dc01c83a70e2a) (w 0x31c00387170712 0x438983cd0c4e 0x107c3498a96800f 0x10ec03a87170086))) (q (q (w 0x9c006802500a6 0x33400380cf015a 0x168a003c3cd0042 0x22c2ac862d15ae) (w 0x14a438a8af71416 0x42fb86170a72 0x1f1c15887a48043 0x2202011c5d50f1a)) (q (w 0x4cc4c482450502 0x289c3f38b210076 0x60c33d802308e6 0x1be4104802109f2) (w 0x14e429b8b8f0e4e 0x111c30b828d0e2e 0x1c38c85f708a6 0x400287130baa)))) (q (q (q (w 0x8606f8708800f 0x54002870d000e 0x113404f40078e22 0x3e4003871305ee) (w 0x563888001000a 0x7bc0eb80570cd1 0x5140b3816912e2 0x137c26d88a103f2)) (q (w 0x21c12683dd0602 0x17dc4d6883310ea 0x1c4c1ec87190226 0x9600085d505b2) (w 0xbf450685291051 0x264a014c3d9069a 0xcac39389510216 0x196401482f7005e))) (q (q (w 0x113401286130e2e 0x20a2012c0010e26 0x13a2014c2fd0a5a 0x20a42d9852f022e) (w 0x113401485d507ba 0x4389802505ee 0xeac03240218042 0x8438840259252)) (q (w 0x1c3c0038015000a 0x1400e8718800b 0x5600e8752800f 0x19c00280d5000d) (w 0x1c4a002c711000a 0x82c00240078002 0x1c5c0ea870e8043 0x1c32015c00504a2))))))) (q (q (q (q (q (q (w 0x175400284a70096 0xc6155802b000e 0x4044fc88151561 0x24c38a83930df2) (w 0xaac0188717091e 0xc6002870f0e32 0x13c083809d112d 0x40c031870d0122)) (q (w 0x187a01bc0070e12 0xe6002865700b6 0xe421d8529005d 0x74c37c83bb1016) (w 0xbe00282dd0726 0xe624788691015 0xe437c88190da9 0xbc15189c50262))) (q (q (w 0x18c00480c9091e 0xdc38b87090e1a 0x1438c870f0062 0xae14c802b000e) (w 0x21a017c05d0009 0xac41578b21004a 0xbdc0248c1b0016 0x116c2fd81f50e1a)) (q (w 0x175438784a7005e 0x17dc38b865d000e 0x14015870b0156 0x364013870c8017) (w 0x20412c80a1009a 0x1c2405c80630be6 0x1438580ab0016 0x2e015870f000e)))) (q (q (q (w 0x89405b815116c9 0x29400683d50186 0x17cc08180cb021e 0x2a92006c00100c6) (w 0x1a5435280cf0b4e 0x105c1e6848f0152 0x2c14c8162804b 0x9c02e870a804f)) (q (w 0x1ac38c402b800a 0xc60b1800a805f 0xde0058bb7000d 0x8fc01180f50cdd) (w 0xa3400586a11752 0x2f42011c00708b6 0x59c23e847b0222 0x4cc4c4818b0486))) (q (q (w 0x17dc05980230562 0x2c2ef845b006e 0xac38482a1000e 0x2e4193400b8062) (w 0x2c011c23b0e16 0x2e38b8027000a 0x9e085852f09cd 0x39c60f80890189)) (q (w 0x129c2ad88090326 0xae00582ab000a 0x9c2cc86030785 0xa41ee80410852) (w 0x9438682f70066 0xf4389802b0e2a 0x2c00284a70556 0x1c2400087190baa))))) (q (q (q (q (w 0xa1c14b8bd8804b 0x116c46985630ac2 0x1c4c2958833106a 0x2c01287090556) (w 0xa0431e40258002 0x21f4028870d013a 0x31040b381070222 0x271424780110262)) (q (w 0x79c16e82a30192 0x1c3c38985f3001a 0x24031800b000a 0x2fe2004c001004a) (w 0x1c3422185630ac2 0x116c0108833106a 0x1c6438787130a56 0x400580250012))) (q (q (w 0x1c6400180048013 0x1c24016870a8007 0x2400287190006 0x1c223800a8007) (w 0x2c22381630006 0x1143874003800e 0x1c6400e80058006 0x2614c8003006a)) (q (w 0x12005c0030e35 0x3e400c400d84f6 0x1c2a008c01d0e32 0x3fc37c40198012) (w 0x1c6438b8a77171e 0x1c3c00e801901f2 0x392010c00b001e 0x163c0d9819508a6)))) (q (q (q (w 0x1d3400a852b145a 0x841d380090e92 0x4005800f01ae 0x4400240158006) (w 0x35c010800b002a 0x17438840118006 0x5600880190e2e 0x24142c78559002d)) (q (w 0x14ac2c387110036 0x6401780f9000e 0x440058009001e 0xf640094007802a) (w 0x35a003c00b000e 0x19f412840098006 0x26bc37c40118016 0x7438c8b8f0e16))) (q (q (w 0x2c00787110e1e 0x1c5c00180d70022 0x2600680088023 0x1c5db801f0e29) (w 0x1c4c384870b000a 0x2401180010016 0x1b5a002c7170022 0xa3443a839f0b62)) (q (w 0xe9c51681d908a6 0x1c64295871109da 0x2c007870f003a 0x1c389800501ae) (w 0x1be2006c0010006 0x17a40e581a30a46 0x1c2c38a86550592 0x7438c8bb7092a)))))) (q (q (w 0x3c387800d01ae 0x2438980050016 0x60008003000e 0x72c05c801b0df1) (w 0x1c6400680010e16 0x2c007870f003a 0x1c06b8009000a 0xc01a83d90006)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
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
  intro h12 h14 h15 h28 h30 h36 h44 h52 h58 h60 h64 h76 h79 h100 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s2754684 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1223,(R (R Z2192 u44 44) u171 171),(R u57 Z3124 57)⟩,⟨Z404,(R Z1496 u94 94),(R Z2406 u15 15),Z3447⟩,⟨(R u79 Z812 79),Z1732,(R (R Z2616 u52 52) u179 179),Z3914⟩,⟨Z1041,(R u37 Z1974 37),Z2852,Z4152⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1271 121),(R u37 Z2278 37),(R (R Z3207 u94 94) u122 122)⟩,⟨(R u14 Z466 14),(R u30 (R u14 Z1520 14) 30),(R u79 Z2427 79),Z3524⟩,⟨Z923,(R Z1791 u33 33),(R (R Z2694 u100 100) u124 124),Z4024⟩,⟨(R u85 Z1105 85),(R u36 Z2022 36),Z2907,(R u85 Z1105 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1358,(R u14 Z2333 14),Z3259⟩,⟨(R u79 Z551 79),(R u79 Z1585 79),Z2478,Z3651⟩,⟨Z956,(R u37 Z1873 37),Z2790,Z4061⟩,⟨(R u85 Z1156 85),Z2064,(R u121 Z2936 121),(R u85 Z1156 85)⟩⟩,⟨⟨Z173,Z1393,Z2361,(R Z3316 u124 124)⟩,⟨(R u30 (R u14 Z687 14) 30),Z1642,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3816⟩,⟨Z989,(R u101 Z1933 101),Z2814,Z4124⟩,⟨Z1195,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3012 57),Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1228,Z2205,(R u121 Z3138 121)⟩,⟨(R u1 Z414 1),(R u30 (R u14 Z1506 14) 30),(R u79 Z2412 79),Z3493⟩,⟨Z894,Z1758,Z2630,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z2862,Z4167⟩⟩,⟨⟨(R u65 Z67 65),Z1288,(R Z2299 u173 173),Z3225⟩,⟨(R u14 Z478 14),Z1558,Z2437,Z3559⟩,⟨Z927,Z1811,Z2753,Z4034⟩,⟨(R u85 Z1112 85),(R u36 Z2029 36),Z2911,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1365 u28 28) u155 155),Z2340,Z3263⟩,⟨(R u79 Z557 79),(R u79 Z1589 79),Z2485,Z3668⟩,⟨Z967,(R u101 Z1895 101),Z2794,Z4069⟩,⟨(R u85 Z1166 85),(R u57 Z2076 57),(R u121 Z2940 121),(R u85 Z1166 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1431,Z2372,Z3321⟩,⟨(R u79 Z756 79),(R Z1655 u94 94),Z2579,Z3823⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R Z2829 u53 53),Z4131⟩,⟨Z1201,Z2156,(R u121 Z3036 121),Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1239 57),Z2220,(R Z3155 u117 117)⟩,⟨(R u65 Z437 65),(R u30 (R u14 Z1512 14) 30),Z2416,Z3501⟩,⟨Z899,(R u36 Z1770 36),Z2643,(R (R Z3931 u12 12) u76 76)⟩,⟨Z1076,(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z1076⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1336 u94 94) u122 122),(R u101 Z2311 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z506 u76 76) u78 78),Z1571,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨Z936,(R u36 Z1819 36),Z2767,Z4046⟩,⟨(R u21 Z1131 21),Z2046,(R u57 Z2923 57),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1375,(R u14 Z2344 14),Z3298⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1596 79),(R u57 Z2490 57),Z3754⟩,⟨Z971,(R u37 Z1907 37),Z2798,Z4075⟩,⟨(R u85 Z1171 85),(R u121 Z2100 121),(R (R u121 Z2945 121) u122 122),(R u85 Z1171 85)⟩⟩,⟨⟨(R u79 Z343 79),Z1447,Z2383,Z3327⟩,⟨(R u79 Z773 79),Z1712,(R Z2589 u122 122),Z3866⟩,⟨Z1024,Z1958,Z2838,Z4137⟩,⟨Z1213,(R Z2166 u122 122),(R u121 Z3040 121),Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 Z1251 57),(R (R (R Z2273 u76 76) u100 100) u124 124),Z3186⟩,⟨(R u65 Z450 65),(R u30 (R u14 Z1516 14) 30),(R u79 Z2421 79),Z3517⟩,⟨(R Z906 u17 17),(R u36 Z1774 36),Z2674,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2011,Z2887,(R u30 (R u21 Z1081 21) 30)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1340 u94 94) u122 122),Z2325,Z3251⟩,⟨Z532,Z1580,Z2467,Z3642⟩,⟨Z944,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2771,Z4055⟩,⟨(R u21 Z1142 21),Z2053,(R u57 Z2927 57),(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z151 36),Z1389,(R u14 Z2348 14),Z3305⟩,⟨(R u30 (R u14 Z681 14) 30),Z1606,Z2541,Z3773⟩,⟨Z982,(R u37 Z1911 37),Z2806,Z4115⟩,⟨Z1189,Z2117,(R u60 (R u57 Z3002 57) 60),Z1189⟩⟩,⟨⟨Z400,(R u85 Z1487 85),Z2390,Z3424⟩,⟨(R u14 Z791 14),(R u36 Z1727 36),Z2594,(R (R Z3895 u12 12) u76 76)⟩,⟨Z1036,(R u37 Z1969 37),Z2842,Z4144⟩,⟨Z1218,Z2170,(R u57 Z3111 57),Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1224,(R (R Z2193 u44 44) u171 171),(R Z3129 u53 53)⟩,⟨Z405,(R u30 Z1501 30),(R Z2408 u15 15),Z3488⟩,⟨(R u79 Z813 79),(R Z1737 u33 33),(R (R Z2618 u52 52) u179 179),Z3917⟩,⟨(R u21 Z1044 21),(R Z1983 u167 167),(R Z2855 u117 117),Z4153⟩⟩,⟨⟨(R u65 Z64 65),(R u121 Z1274 121),(R u37 Z2284 37),(R (R Z3209 u94 94) u122 122)⟩,⟨Z469,Z1553,(R u79 Z2428 79),Z3525⟩,⟨Z924,Z1808,(R (R Z2697 u100 100) u124 124),Z4025⟩,⟨(R u85 Z1106 85),(R u36 Z2023 36),Z2908,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1362 u28 28) u155 155),Z2335,Z3260⟩,⟨Z554,Z1586,Z2480,Z3661⟩,⟨(R Z957 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2791,Z4063⟩,⟨(R u85 Z1157 85),(R u57 Z2067 57),(R u121 Z2937 121),(R u85 Z1157 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1421,Z2366,Z3317⟩,⟨(R u30 (R u14 Z690 14) 30),Z1650,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3817⟩,⟨Z990,(R u101 Z1934 101),Z2815,Z4125⟩,⟨Z1197,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3013 57),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1230,Z2217,(R u121 Z3143 121)⟩,⟨(R u1 Z420 1),(R u30 Z1507 30),Z2413,Z3495⟩,⟨Z896,(R (R Z1760 u97 97) u100 100),Z2639,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),Z2863,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z68 65),(R u30 Z1305 30),(R u101 Z2304 101),Z3227⟩,⟨Z479,Z1560,Z2439,Z3560⟩,⟨Z929,(R (R Z1813 u97 97) u100 100),Z2764,Z4035⟩,⟨(R Z1128 u94 94),(R u36 Z2030 36),(R u57 Z2919 57),(R Z1128 u94 94)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1366 u28 28) u155 155),Z2341,Z3292⟩,⟨Z558,(R u79 Z1591 79),Z2486,Z3670⟩,⟨Z968,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2795,Z4070⟩,⟨(R u85 Z1167 85),(R u57 Z2080 57),(R u121 Z2941 121),(R u85 Z1167 85)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1444 u76 76) u124 124),(R Z2377 u78 78),Z3322⟩,⟨(R u79 Z757 79),(R Z1656 u94 94),Z2580,Z3824⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R Z2830 u53 53),Z4132⟩,⟨Z1202,Z2158,(R u121 Z3037 121),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1242 57),Z2221,Z3158⟩,⟨(R u65 Z441 65),(R u30 Z1513 30),(R u79 Z2417 79),Z3503⟩,⟨Z900,(R u36 Z1771 36),Z2644,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184),(R u21 Z1077 21)⟩⟩,⟨⟨Z88,(R (R Z1337 u94 94) u122 122),(R u101 Z2313 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z507 u76 76) u78 78),(R Z1574 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨Z941,(R u36 Z1822 36),Z2768,Z4049⟩,⟨(R u21 Z1133 21),Z2047,(R u57 Z2924 57),(R u21 Z1133 21)⟩⟩,⟨⟨Z139,Z1381,(R u14 Z2345 14),Z3299⟩,⟨(R u14 Z672 14),Z1597,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3756⟩,⟨Z972,(R u37 Z1908 37),Z2799,Z4077⟩,⟨Z1182,(R u121 Z2102 121),Z2999,Z1182⟩⟩,⟨⟨Z345,(R u30 (R u21 Z1449 21) 30),Z2385,Z3328⟩,⟨(R u79 Z774 79),(R u36 Z1723 36),(R Z2591 u122 122),Z3868⟩,⟨Z1026,(R u37 Z1959 37),Z2839,Z4139⟩,⟨Z1215,(R Z2167 u122 122),(R u121 Z3041 121),Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1256 u17 17),(R (R (R Z2274 u76 76) u100 100) u124 124),Z3192⟩,⟨Z455,(R u30 (R u14 Z1517 14) 30),(R u79 Z2424 79),Z3519⟩,⟨(R Z908 u17 17),(R u36 Z1775 36),Z2677,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u21 Z1083 21),(R u36 Z2016 36),Z2888,(R u21 Z1083 21)⟩⟩,⟨⟨(R u1 Z102 1),Z1341,Z2329,Z3252⟩,⟨(R (R Z533 u12 12) u15 15),(R u79 Z1582 79),Z2472,Z3644⟩,⟨Z945,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z2776 u53 53),Z4056⟩,⟨(R u21 Z1143 21),Z2057,(R u57 Z2928 57),(R u21 Z1143 21)⟩⟩,⟨⟨(R u36 Z157 36),Z1390,(R u14 Z2349 14),Z3306⟩,⟨(R u30 (R u14 Z683 14) 30),(R u30 Z1609 30),Z2547,Z3774⟩,⟨(R Z983 u81 81),(R u37 Z1913 37),Z2811,Z4117⟩,⟨Z1191,Z2135,(R u60 (R u57 Z3003 57) 60),Z1191⟩⟩,⟨⟨Z401,(R u85 Z1488 85),Z2394,Z3425⟩,⟨(R u14 Z792 14),(R u36 Z1728 36),Z2610,Z3900⟩,⟨Z1037,(R u37 Z1970 37),Z2849,Z4146⟩,⟨Z1219,Z2183,(R u57 Z3112 57),Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1225,(R (R Z2194 u44 44) u171 171),(R u121 Z3132 121)⟩,⟨Z406,(R u30 (R u14 Z1503 14) 30),Z2409,Z3489⟩,⟨Z823,Z1755,(R (R Z2619 u52 52) u179 179),(R (R Z3922 u12 12) u76 76)⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R Z2856 u117 117),Z4163⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1277 121),(R u37 Z2287 37),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u14 Z476 14),Z1554,Z2429,Z3545⟩,⟨Z925,Z1809,(R (R Z2698 u100 100) u124 124),Z4030⟩,⟨(R u85 Z1108 85),Z2025,Z2909,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1363 u28 28) u155 155),(R u14 Z2336 14),Z3261⟩,⟨(R u79 Z555 79),(R u79 Z1587 79),Z2482,Z3663⟩,⟨(R Z959 u17 17),(R u101 Z1889 101),Z2792,Z4064⟩,⟨(R u85 Z1158 85),(R u57 Z2070 57),(R u121 Z2938 121),(R u85 Z1158 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z1422,Z2367,Z3318⟩,⟨(R (R u14 Z693 14) u142 142),(R Z1653 u94 94),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3820⟩,⟨Z992,(R u101 Z1936 101),Z2823,Z4126⟩,⟨Z1199,Z2152,(R u57 Z3014 57),Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1231,Z2218,(R u121 Z3144 121)⟩,⟨(R Z429 u137 137),(R u30 (R u14 Z1510 14) 30),Z2414,Z3496⟩,⟨Z897,(R (R Z1761 u97 97) u100 100),Z2641,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),Z2875,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3231⟩,⟨Z495,Z1562,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨(R Z930 u81 81),(R (R Z1814 u97 97) u100 100),Z2765,Z4041⟩,⟨Z1129,Z2031,(R u57 Z2921 57),Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1372,(R u14 Z2342 14),Z3293⟩,⟨(R (R Z644 u5 5) u15 15),Z1592,Z2487,Z3752⟩,⟨Z969,Z1905,Z2796,Z4071⟩,⟨(R u85 Z1168 85),(R u121 Z2093 121),(R u121 Z2943 121),(R u85 Z1168 85)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1445 u76 76) u124 124),(R Z2379 u78 78),Z3323⟩,⟨(R u79 Z771 79),Z1657,Z2586,Z3825⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1940 101),(R Z2832 u53 53),Z4133⟩,⟨Z1203,Z2161,(R u121 Z3038 121),Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1245 57),Z2222,(R u30 Z3178 30)⟩,⟨(R u65 Z443 65),(R u30 (R u14 Z1514 14) 30),(R u79 Z2418 79),Z3505⟩,⟨Z903,(R u36 Z1772 36),Z2645,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u30 (R u21 Z1078 21) 30),(R u101 Z2000 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u30 (R u21 Z1078 21) 30)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1338 u122 122),(R u101 Z2320 101),(R (R Z3235 u64 64) u191 191)⟩,⟨Z512,(R Z1577 u15 15),Z2462,Z3613⟩,⟨Z942,(R u36 Z1825 36),Z2769,Z4050⟩,⟨(R u21 Z1140 21),Z2051,(R u57 Z2925 57),(R u21 Z1140 21)⟩⟩,⟨⟨Z141,Z1384,Z2346,Z3300⟩,⟨(R u30 (R u14 Z674 14) 30),(R u79 Z1598 79),(R u121 Z2516 121),Z3765⟩,⟨Z980,(R u37 Z1909 37),(R Z2802 u117 117),Z4078⟩,⟨Z1187,(R u121 Z2106 121),(R u60 (R u57 Z3000 57) 60),Z1187⟩⟩,⟨⟨(R Z349 u69 69),(R u30 (R u21 Z1452 21) 30),Z2387,Z3352⟩,⟨(R u79 Z775 79),(R u36 Z1724 36),(R Z2592 u122 122),Z3870⟩,⟨Z1029,(R u37 Z1960 37),Z2840,Z4140⟩,⟨Z1216,(R Z2168 u122 122),Z3105,Z1216⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),(R u121 Z1265 121),(R (R (R Z2275 u76 76) u100 100) u124 124),(R Z3205 u122 122)⟩,⟨Z459,(R u30 Z1518 30),Z2425,Z3521⟩,⟨Z920,Z1782,Z2680,Z4018⟩,⟨(R u30 (R u21 Z1085 21) 30),(R u36 Z2017 36),Z2901,(R u30 (R u21 Z1085 21) 30)⟩⟩,⟨⟨(R u1 Z103 1),Z1353,Z2330,Z3257⟩,⟨(R (R Z534 u12 12) u15 15),Z1583,Z2473,Z3645⟩,⟨Z946,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z2777 u53 53),Z4057⟩,⟨(R u21 Z1144 21),(R Z2062 u100 100),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1391,Z2356,Z3310⟩,⟨(R u14 Z684 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2548,Z3810⟩,⟨(R Z985 u81 81),(R Z1931 u166 166),Z2812,Z4122⟩,⟨Z1193,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3010 57),Z1193⟩⟩,⟨⟨Z402,(R u85 Z1490 85),Z2399,Z3427⟩,⟨(R u14 Z793 14),Z1729,Z2613,Z3903⟩,⟨Z1038,(R u37 Z1971 37),Z2850,Z4147⟩,⟨Z1221,Z2188,(R u57 Z3117 57),Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1226,(R (R Z2195 u44 44) u171 171),(R u121 Z3137 121)⟩,⟨(R u1 Z408 1),(R u30 Z1504 30),Z2411,Z3491⟩,⟨Z883,Z1757,Z2627,(R (R Z3923 u12 12) u76 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),Z2859,Z4164⟩⟩,⟨⟨(R u65 Z66 65),(R Z1282 u81 81),(R u37 Z2290 37),Z3211⟩,⟨(R u14 Z477 14),Z1557,Z2435,Z3546⟩,⟨Z926,Z1810,(R (R Z2699 u100 100) u124 124),Z4033⟩,⟨(R u85 Z1109 85),(R u36 Z2028 36),Z2910,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1364 u28 28) u155 155),(R u14 Z2339 14),Z3262⟩,⟨(R u79 Z556 79),Z1588,Z2484,Z3665⟩,⟨(R Z962 u17 17),(R u101 Z1891 101),Z2793,Z4068⟩,⟨(R u85 Z1159 85),(R u57 Z2074 57),(R u121 Z2939 121),(R u85 Z1159 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1425,Z2369,Z3319⟩,⟨(R u79 Z751 79),(R Z1654 u94 94),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3821⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2824,Z4129⟩,⟨Z1200,Z2154,(R u57 Z3015 57),Z1200⟩⟩⟩,⟨⟨⟨Z35,Z1235,Z2219,(R u121 Z3150 121)⟩,⟨(R u65 Z434 65),(R u30 Z1511 30),(R u79 Z2415 79),Z3500⟩,⟨Z898,Z1765,Z2642,(R (R Z3930 u12 12) u76 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z70 65),Z1328,(R u101 Z2310 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z505,Z1566,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨(R Z932 u81 81),(R (R Z1815 u97 97) u100 100),Z2766,Z4043⟩,⟨(R u21 Z1130 21),Z2045,(R u57 Z2922 57),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1373,Z2343,Z3294⟩,⟨(R u79 Z657 79),(R u79 Z1595 79),Z2488,Z3753⟩,⟨Z970,(R u37 Z1906 37),Z2797,Z4072⟩,⟨(R u85 Z1170 85),(R u121 Z2096 121),(R u121 Z2944 121),(R u85 Z1170 85)⟩⟩,⟨⟨Z336,(R (R Z1446 u76 76) u124 124),Z2382,Z3325⟩,⟨(R u79 Z772 79),(R Z1658 u94 94),(R Z2588 u122 122),Z3854⟩,⟨Z1017,(R u101 Z1941 101),Z2837,Z4134⟩,⟨Z1206,(R Z2164 u122 122),(R u121 Z3039 121),Z1206⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 Z1248 57),Z2250,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),(R u30 Z1515 30),Z2420,Z3506⟩,⟨(R Z904 u17 17),(R u36 Z1773 36),Z2646,(R (R Z3936 u12 12) u76 76)⟩,⟨(R u21 Z1080 21),Z2009,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u21 Z1080 21)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1339 u94 94) u122 122),(R u101 Z2322 101),(R (R Z3236 u64 64) u191 191)⟩,⟨Z528,(R Z1579 u15 15),Z2465,Z3635⟩,⟨Z943,(R u36 Z1831 36),Z2770,Z4054⟩,⟨(R u21 Z1141 21),Z2052,(R u57 Z2926 57),(R u21 Z1141 21)⟩⟩,⟨⟨Z147,Z1388,(R u14 Z2347 14),Z3304⟩,⟨(R u30 (R u14 Z677 14) 30),(R u79 Z1599 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3769⟩,⟨Z981,(R u37 Z1910 37),(R Z2803 u117 117),Z4114⟩,⟨Z1188,(R Z2112 u97 97),(R u60 (R u57 Z3001 57) 60),Z1188⟩⟩,⟨⟨Z370,(R u21 Z1462 21),Z2388,Z3422⟩,⟨Z777,(R u36 Z1726 36),(R Z2593 u122 122),Z3871⟩,⟨Z1030,(R u37 Z1961 37),Z2841,Z4141⟩,⟨Z1217,(R Z2169 u122 122),(R u57 Z3106 57),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z1268 121),Z2276,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u14 Z465 14),(R u30 (R u14 Z1519 14) 30),(R u79 Z2426 79),Z3522⟩,⟨Z922,Z1785,Z2686,Z4019⟩,⟨(R u85 Z1103 85),Z2019,Z2906,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1355,Z2332,Z3258⟩,⟨(R u79 Z550 79),Z1584,Z2474,Z3649⟩,⟨Z954,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z2778 u53 53),Z4058⟩,⟨(R Z1154 u151 151),(R Z2063 u100 100),(R u121 Z2935 121),(R Z1154 u151 151)⟩⟩,⟨⟨(R Z162 u12 12),Z1392,Z2358,(R Z3315 u124 124)⟩,⟨(R u30 (R u14 Z685 14) 30),Z1637,Z2560,Z3813⟩,⟨(R Z988 u81 81),(R u101 Z1932 101),Z2813,Z4123⟩,⟨Z1194,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3011 57),Z1194⟩⟩,⟨⟨Z403,(R u85 Z1493 85),(R Z2404 u15 15),Z3430⟩,⟨(R u79 Z811 79),Z1730,(R (R Z2615 u52 52) u179 179),Z3908⟩,⟨Z1040,(R u37 Z1972 37),Z2851,Z4150⟩,⟨Z1222,(R (R Z2191 u44 44) u171 171),(R u57 Z3118 57),Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
