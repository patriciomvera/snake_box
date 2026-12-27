import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771959336) (lf 57349) (lf 57349)) (lf 3020201997) (lf 8781650092566125265038) (lf 60480388137040)) (node (node (lf 11745239183) (lf 139653010145376) (lf 11745239183) (lf 11745239183)) (lf 522450545680990244) (lf 9076798001593970114710) (lf 2023639)) (node (lf 17593662603272) (lf 103916332548268) (lf 123710025162959) (lf 3293443)) (node (lf 95119098552453) (lf 14027382981) (lf 131407143297191) (lf 3318163))) (node (node (node (lf 873787397950718084) (lf 1597504) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288719399) (lf 1728595) (lf 811059)) (node (lf 1204243) (lf 12819308711) (lf 14832853147) (lf 68726792364093)) (node (lf 414348759649124364) (lf 35738356162593) (lf 53332689952801) (lf 3178789)) (node (lf 11745435815) (lf 745549) (lf 860201) (lf 9664200720))) (node (node (node (lf 13221798021) (lf 15301640259) (lf 13221798021) (lf 13221798021)) (lf 35737416622121) (lf 522468140014780436) (lf 1859763)) (node (lf 3556941843) (lf 4228358203) (lf 6510321741) (lf 9445872513899808129212)) (node (lf 532513) (lf 1613893) (lf 6913040483) (lf 3326251)) (node (lf 468396903785332744) (lf 7315529805) (lf 8389501029) (lf 1335360))) (node (node (node (lf 7305658333200028598407) (lf 14227955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318457409704) (lf 47834326425623) (lf 16980549813)) (node (lf 116558232961156) (lf 4094124085) (lf 1135030266232520908) (lf 9445881521099734106334)) (node (lf 1351843) (lf 56630687948871) (lf 9003074085041039229124) (lf 3211591)) (node (lf 876603) (lf 7449747535) (lf 7449927727) (lf 1335403)))) (node (node (node (node (lf 548871) (lf 12080144436) (lf 548871) (lf 548871)) (lf 11879686309) (lf 6510223437) (lf 974965)) (node (node (lf 927837190414786694) (lf 138553766936676) (lf 927837190414786694) (lf 927837190414786694)) (lf 99517816152213) (lf 15101272277) (lf 8389615675)) (node (lf 2147647496) (lf 69823350956079) (lf 15101321423) (lf 3178761)) (node (lf 125905424130181) (lf 15638143175) (lf 9076870068535266164902) (lf 3178861))) (node (node (node (lf 2483101701) (lf 15301640256) (lf 2483101701) (lf 2483101701)) (lf 7449468967) (lf 6107619411) (lf 2056437)) (node (lf 5570224147) (lf 12013854871) (lf 9224371956933029675162) (lf 563017030879117372)) (node (lf 414364153214566412) (lf 35738289143840) (lf 53332622835744) (lf 3309861)) (node (lf 15503532199) (lf 745539) (lf 15638241449) (lf 123154966773776))) (node (node (node (lf 2617319431) (lf 876611) (lf 2617319431) (lf 2617319431)) (lf 3288719377) (lf 134705007239381) (lf 1024117)) (node (lf 172037) (lf 8254906427) (lf 8389369941) (lf 69827243663423)) (node (lf 6510092321) (lf 11953940561512599404548) (lf 1876069) (lf 3277107)) (node (lf 128104447402149) (lf 7315628109) (lf 8389500973) (lf 1597603))) (node (node (node (lf 2751537157) (lf 123159664394326) (lf 2751537157) (lf 2751537157)) (lf 3557187603) (lf 531476438915366934) (lf 2023543)) (node (lf 1252047976952643590) (lf 4362575925) (lf 69825498701915) (lf 9445881518900173848766)) (node (lf 1351717) (lf 12027736546106338197510) (lf 9003074083391570215076) (lf 3162443)) (node (lf 1532077) (lf 7449862223) (lf 69826438291503) (lf 17046683683)))) (node (node (node (node (lf 1204357) (lf 123157382692916) (lf 1204357) (lf 1204357)) (lf 12684992677) (lf 12396644407632502292496) (lf 958515)) (node (node (lf 88520417992845) (lf 138553901154406) (lf 88520417992845) (lf 88520417992845)) (lf 103915996881045) (lf 6241869907) (lf 17114833147)) (node (lf 14698111123) (lf 17114325179) (lf 17114587355) (lf 3244301)) (node (lf 8412490009117514285188) (lf 1044953874766020804) (lf 7047274597) (lf 3252619))) (node (node (node (lf 4630814725) (lf 16912449600) (lf 4630814725) (lf 4630814725)) (lf 11879702671) (lf 14295916691) (lf 2056439)) (node (lf 14161191059) (lf 1107989974287270054) (lf 6510321755) (lf 141304224768189)) (node (lf 10403111055) (lf 565315) (lf 141302345441441) (lf 3260711)) (node (lf 15503515783) (lf 1794253) (lf 909419) (lf 15771762704))) (node (node (node (lf 4765048839) (lf 16912449603) (lf 4765048839) (lf 4765048839)) (lf 4362477613) (lf 9003002018649834406084) (lf 8389566565)) (node (lf 5704425477) (lf 16845889723) (lf 139103322218715) (lf 572024230805094462)) (node (lf 53330676293649) (lf 15369674949) (lf 57731139018789) (lf 3277119)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 110016824868412175078228012) (lf 14362632278))) (node (node (node (lf 11342520455) (lf 15772336214) (lf 11342520455) (lf 11342520455)) (lf 12148170899) (lf 122610110881943) (lf 8523800679)) (node (lf 1237127) (lf 8389140541) (lf 69825364451415) (lf 17249059040)) (node (lf 55528894308389) (lf 15503909063) (lf 56631493189671) (lf 3342667)) (node (lf 1532067) (lf 14966989007) (lf 1144045712696983758) (lf 11274838056)))) (node (node (node (node (lf 1335431) (lf 15772057652) (lf 1335431) (lf 1335431)) (lf 15906349229) (lf 15101206733) (lf 1007715)) (node (node (lf 7674638247921714299016) (lf 17046683755) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9002857885867424759956) (lf 6376087579) (lf 9372081034554964132026)) (node (lf 6241394709) (lf 2089151) (lf 17114587343) (lf 3293463)) (node (lf 56628003282983) (lf 1044953874766020744) (lf 7047274537) (lf 3342715))) (node (node (node (lf 10000375941) (lf 14362001475) (lf 10000375941) (lf 10000375941)) (lf 16040452263) (lf 8043744303020015894674) (lf 2056419)) (node (lf 14161240211) (lf 1107989973884518550) (lf 53332555767885) (lf 139104127525053)) (node (lf 999903581619536014) (lf 1614019) (lf 9445746397716005126304) (lf 3195179)) (node (lf 22542605918217) (lf 1053962173398220994) (lf 1958123) (lf 11275624488))) (node (node (node (lf 11208351879) (lf 117661971955796) (lf 11208351879) (lf 11208351879)) (lf 4362477585) (lf 9003002017000365523092) (lf 7852564533)) (node (lf 46732801122309) (lf 1548349) (lf 139103322218701) (lf 4686022498755334094910)) (node (lf 303139) (lf 125907840311429) (lf 4280113054993776934948) (lf 3178821)) (node (lf 385069) (lf 8707854109071898083468) (lf 1135037413930401964) (lf 15302156388))) (node (node (node (lf 11342585993) (lf 126458870415456) (lf 11342585993) (lf 11342585993)) (lf 1482805) (lf 8191327264458147414166) (lf 17114783959)) (node (lf 2214780949) (lf 8389107757) (lf 12913288357382577635406) (lf 3195139)) (node (lf 88253503491431971867082756) (lf 118211393151111) (lf 4353900032388126785574) (lf 3293521)) (node (lf 3288703013) (lf 16040714439) (lf 7449976913) (lf 123156577386536))))) (node (node (node (node (node (lf 155653) (lf 138549740404776) (lf 155653) (lf 155653)) (lf 7315234853) (lf 1712209) (lf 60480388137008)) (node (node (lf 13892722831) (lf 126459138850916) (lf 13892722831) (lf 13892722831)) (lf 522450545680990228) (lf 123709622509781) (lf 2056315)) (node (lf 2147663892) (lf 138551150198956) (lf 140202833862871) (lf 3318163)) (node (lf 125905692598437) (lf 14564253893) (lf 9076870068535266394310) (lf 3342687))) (node (node (node (lf 1089541) (lf 14227767360) (lf 1089541) (lf 1089541)) (lf 4228259887) (lf 5839167571) (lf 679987)) (node (lf 1543675923) (lf 12819308695) (lf 16846151899) (lf 563017031416119388)) (node (lf 414364153214615572) (lf 35738221944865) (lf 53332622934096) (lf 3195173)) (node (lf 96218610196615) (lf 647235) (lf 15638257893) (lf 13087408144))) (node (node (node (lf 7231862348606289805445) (lf 15302418532) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719401) (lf 522464291522641940) (lf 1728691)) (node (lf 5704425491) (lf 8254890043) (lf 8389402717) (lf 9335178535360133824700)) (node (lf 794657) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 468400752277372936) (lf 6241755205) (lf 7315693645) (lf 548899))) (node (node (node (lf 1122313) (lf 15772319828) (lf 1122313) (lf 1122313)) (lf 97318457409680) (lf 52232641372183) (lf 16443547861)) (node (lf 1237015) (lf 68723570860085) (lf 1135030266232471756) (lf 9445881521099734106302)) (node (lf 1368227) (lf 56630151012359) (lf 9003074085041039229092) (lf 3227975)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 8523735119) (lf 1925283)))) (node (node (node (node (lf 548883) (lf 13087703092) (lf 548883) (lf 548883)) (lf 12685025453) (lf 53331750395921) (lf 1007733)) (node (node (lf 26939175837705) (lf 139653278580836) (lf 26939175837705) (lf 26939175837705)) (lf 103916265447589) (lf 123159866687700) (lf 8523833435)) (node (lf 1269787) (lf 1432179870104240174) (lf 17114603743) (lf 3211529)) (node (lf 125906229502117) (lf 14564253833) (lf 9076870067985174806694) (lf 3309933))) (node (node (node (lf 4630585349) (lf 15435874368) (lf 4630585349) (lf 4630585349)) (lf 7449600047) (lf 5839151123) (lf 2007267)) (node (lf 10134659219) (lf 12819161239) (lf 1810525) (lf 563013732344234044)) (node (lf 10805797015) (lf 35738289045536) (lf 53332488618016) (lf 3326245)) (node (lf 127004935774343) (lf 12175328519692063703106) (lf 128108541542568) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 1925187) (lf 4764803079) (lf 4764803079)) (lf 35737416605737) (lf 121510599237781) (lf 958565)) (node (lf 434197) (lf 12819341499) (lf 8389369933) (lf 69827243532351)) (node (lf 4362346513) (lf 14295867589) (lf 59930162520133) (lf 3309875)) (node (lf 128105521160359) (lf 14027432133) (lf 7315497005) (lf 14227767331))) (node (node (node (lf 2751602697) (lf 125358687682646) (lf 2751602697) (lf 2751602697)) (lf 11289668610479358230546) (lf 531472590289027094) (lf 1040503)) (node (lf 1237139) (lf 68723839311925) (lf 53332690001999) (lf 9408965512754617893054)) (node (lf 29140078370853) (lf 14430101703) (lf 9003074085041038983332) (lf 3195211)) (node (lf 1433763) (lf 7449731087) (lf 140203773452495) (lf 17046986878)))) (node (node (node (node (lf 1335429) (lf 125356405981236) (lf 1335429) (lf 1335429)) (lf 11611185293) (lf 15101206735) (lf 1007735)) (node (node (lf 97317584773263) (lf 139653412798566) (lf 97317584773263) (lf 97317584773263)) (lf 134702322458773) (lf 8255152219) (lf 16980599003)) (node (lf 14698373275) (lf 17114325179) (lf 140202699579599) (lf 3293453)) (node (lf 8412526037914533249156) (lf 972891882010476680) (lf 57731273498665) (lf 3187075))) (node (node (node (lf 10000343173) (lf 17046683712) (lf 10000343173) (lf 10000343173)) (lf 16040468655) (lf 14698602707) (lf 2023651)) (node (lf 12013723795) (lf 1107989974287270038) (lf 68725718605909) (lf 141304224653533)) (node (lf 855771900466610318) (lf 581699) (lf 9445746397716005191888) (lf 3309863)) (node (lf 8486285992611741450374) (lf 1695939) (lf 876643) (lf 138548129792016))) (node (node (node (lf 10134560903) (lf 16913031292) (lf 10134560903) (lf 10134560903)) (lf 3288702993) (lf 8117540287063797563540) (lf 8389566549)) (node (lf 5704687637) (lf 12550824091) (lf 139103053766869) (lf 572024230804963390)) (node (lf 15100813457) (lf 14295801989) (lf 59930162274341) (lf 3309887)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 139104127590605) (lf 15033172003))) (node (node (node (lf 92918464454789) (lf 138552827412566) (lf 92918464454789) (lf 92918464454789)) (lf 1532083) (lf 122609976631447) (lf 8523800663)) (node (lf 14429642887) (lf 4094074925) (lf 69825364418639) (lf 17249042656)) (node (lf 55528088969221) (lf 14430036103) (lf 61029808136231) (lf 3178833)) (node (lf 1925307) (lf 16040730831) (lf 1076488969238724782) (lf 13087604776)))) (node (node (node (node (lf 1597575) (lf 138550545711156) (lf 1597575) (lf 1597575)) (lf 15906218125) (lf 14027432081) (lf 1007699)) (node (node (lf 7674638256168252850316) (lf 17047576702) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 9002839869819446395028) (lf 4501428942933745877018) (lf 2072701)) (node (lf 6241624097) (lf 17114325167) (lf 1843297) (lf 3326231)) (node (lf 56627600613383) (lf 1044953874766004360) (lf 860261) (lf 10939924496))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (lf 16040583343) (lf 1744981) (lf 2056403)) (node (lf 7748434236364146507923) (lf 12416622761) (lf 68725987057749) (lf 9445872513900345131228)) (node (lf 999903581216882830) (lf 1630403) (lf 9445746397715736690848) (lf 3244331)) (node (lf 26940786663433) (lf 1679437) (lf 1925347) (lf 12080021539))) (node (node (node (lf 11208417415) (lf 123159530176596) (lf 11208417415) (lf 11208417415)) (lf 91880723694654925561987088) (lf 9003002018649834291348) (lf 7852433461)) (node (lf 117110136283283) (lf 35738222026805) (lf 139103053717709) (lf 141304358887647)) (node (lf 319523) (lf 125908377182341) (lf 4280131071041755185188) (lf 3227973)) (node (lf 483373) (lf 1695823) (lf 1957999) (lf 15435874339))) (node (node (node (lf 9887797121270329483268) (lf 15033262176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661834789) (lf 9076798002144061571222) (lf 2089207)) (node (lf 1543675913) (lf 95509714830349899919687724) (lf 123710025195735) (lf 3227907)) (node (lf 88255274378863047984037892) (lf 127007486173319) (lf 4353927054535982366758) (lf 3342673)) (node (lf 4094042157) (lf 13893165199) (lf 7449976881) (lf 125355600674856))))) (node (node (node (node (node (lf 548869) (lf 139649252048936) (lf 548869) (lf 548869)) (lf 7315365933) (lf 6510223439) (lf 60480119504944)) (node (node (lf 11745222791) (lf 15301697636) (lf 11745222791) (lf 11745222791)) (lf 522446697188851732) (lf 14564384981) (lf 8523849851)) (node (lf 1476558856) (lf 1564735) (lf 15101321431) (lf 3326211)) (node (lf 99517145063557) (lf 15637995717) (lf 9076870068535266394278) (lf 3309923))) (node (node (node (lf 872488965) (lf 14362001472) (lf 872488965) (lf 872488965)) (lf 7449485359) (lf 6107603027) (lf 4501537042519412064306)) (node (lf 1812127763) (lf 12416508055) (lf 14967070875) (lf 563017031416119356)) (node (lf 414364153214615564) (lf 292768064666468384) (lf 436900847076114464) (lf 3227941)) (node (lf 127005338443943) (lf 745551) (lf 128108608659625) (lf 116557896908816))) (node (node (node (lf 1105927) (lf 15435874371) (lf 1105927) (lf 1105927)) (lf 35737416622097) (lf 522468140014665748) (lf 9224480056518695862450)) (node (lf 3556941843) (lf 4228341811) (lf 68725718556749) (lf 9445872510601273245884)) (node (lf 4362346513) (lf 55531042021381) (lf 15504023779) (lf 3211569)) (node (lf 468400752277356552) (lf 7315497029) (lf 7315693613) (lf 1597475))) (node (node (node (lf 1140924423) (lf 138552693194836) (lf 1140924423) (lf 1140924423)) (lf 1466419) (lf 531476438915366982) (lf 16443547829)) (node (lf 5838659603) (lf 8389107771) (lf 1826911) (lf 9445881521099733975230)) (node (lf 1466531) (lf 56630687883271) (lf 8707908163813707907236) (lf 3293511)) (node (lf 1433773) (lf 7449731143) (lf 8523735087) (lf 16912449571)))) (node (node (node (node (lf 9518817198302440767492) (lf 116560312827956) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879686285) (lf 5436448785) (lf 958563)) (node (node (lf 44531361882121) (lf 15435915366) (lf 44531361882121) (lf 44531361882121)) (lf 103916265447573) (lf 1794139) (lf 8523833403)) (node (lf 1270064576834265106) (lf 1432213954964701230) (lf 140202699612375) (lf 3326217)) (node (lf 125906229436549) (lf 15638143173) (lf 1908841) (lf 3342701))) (node (node (node (lf 2483200005) (lf 876608) (lf 2483200005) (lf 2483200005)) (lf 11879702695) (lf 14430150867) (lf 2007251)) (node (lf 10403094675) (lf 16577257623) (lf 53332555817045) (lf 141304224768237)) (node (lf 10805764239) (lf 35738154827808) (lf 141302345490593) (lf 3211559)) (node (lf 15503581351) (lf 1695949) (lf 1925227) (lf 126453501706256))) (node (node (node (lf 2617434119) (lf 1597547) (lf 2617434119) (lf 2617434119)) (lf 3288703017) (lf 121510330671253) (lf 958549)) (node (lf 696341) (lf 16845873339) (lf 105181121531399715726983244) (lf 69826438225983)) (node (lf 6509830161) (lf 15369609413) (lf 59930162520101) (lf 3326269)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 68726792429645) (lf 14228414548))) (node (node (node (lf 9740061023700435124228) (lf 126458199326806) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1482931) (lf 531476438915268630) (lf 974951)) (node (lf 14429642899) (lf 4362575917) (lf 69825498701911) (lf 141304359002337)) (node (lf 55528357437477) (lf 15503843527) (lf 1892455) (lf 3244363)) (node (lf 1532079) (lf 4058707078566841466894) (lf 140203773452463) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 126455917625396) (lf 1597573) (lf 1597573)) (lf 15906218149) (lf 14027448465) (lf 974931)) (node (node (lf 6493974569610265067656) (lf 16912449643) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 6936804533563976614036) (lf 6376087635) (lf 16980598971)) (node (lf 119859250946194) (lf 1564847) (lf 14967038159) (lf 3326221)) (node (lf 8412526040113556504708) (lf 1044949476048404616) (lf 860263) (lf 3219847))) (node (node (node (lf 11074084997) (lf 14227767363) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 14430134419) (lf 2023635)) (node (lf 14161207443) (lf 1107986675349635222) (lf 6241869909) (lf 141304224653501)) (node (lf 999903581619568790) (lf 680003) (lf 8302034753247350751392) (lf 3326247)) (node (lf 1384489) (lf 1794255) (lf 1007723) (lf 139647641436176))) (node (node (node (lf 11208302727) (lf 17046683715) (lf 11208302727) (lf 11208302727)) (lf 4362477609) (lf 9003002018649834406036) (lf 8389566517)) (node (lf 3556941829) (lf 16845856923) (lf 123709890928845) (lf 572024230268092478)) (node (lf 15033704592) (lf 15369543813) (lf 4280131071041755430980) (lf 3326271)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 139104127590573) (lf 15033720928))) (node (node (node (lf 9731907717) (lf 139652339056726) (lf 9731907717) (lf 9731907717)) (lf 1466515) (lf 122609976533143) (lf 7986798679)) (node (lf 1761431) (lf 68723570810925) (lf 12913153249393756520526) (lf 3162371)) (node (lf 55528894341157) (lf 15503777927) (lf 4353927054535982596166) (lf 3211601)) (node (lf 1053944579064430754) (lf 14027448463) (lf 1144045712696787118) (lf 116559507521576)))) (node (node (node (node (lf 1335443) (lf 139650057355316) (lf 1335443) (lf 1335443)) (lf 8707709976289488437388) (lf 123709085556881) (lf 1007667)) (node (node (lf 7674638256168252850312) (lf 139654889193596) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9002857884217955877012) (lf 14967087323) (lf 68727732019293)) (node (lf 6241624085) (lf 35738356260913) (lf 53332690051153) (lf 3244315)) (node (lf 10846892702916925472774) (lf 647245) (lf 7047258153) (lf 92368640737296))) (node (node (node (lf 11074183301) (lf 15033172035) (lf 11074183301) (lf 11074183301)) (lf 16040452239) (lf 51132995510293) (lf 2056371)) (node (lf 1220629) (lf 12416614568) (lf 6510321749) (lf 9445872513900345131196)) (node (lf 1318945) (lf 1728707) (lf 9445746396616225063072) (lf 3260715)) (node (lf 26940786647049) (lf 5436448837) (lf 2056427) (lf 12080930868))) (node (node (node (lf 13355901063) (lf 125358553464916) (lf 13355901063) (lf 13355901063)) (lf 97318524493969) (lf 1761367) (lf 16980549861)) (node (lf 117110136283269) (lf 4362575931) (lf 1008927827197329612) (lf 140204578824383)) (node (lf 417827) (lf 8412670172895966150788) (lf 130307766132933) (lf 3293509)) (node (lf 876589) (lf 5436465223) (lf 8523735143) (lf 15436374118))) (node (node (node (lf 112711552868493) (lf 15772418144) (lf 112711552868493) (lf 112711552868493)) (lf 33538661720085) (lf 9076770979996205891734) (lf 16577781975)) (node (lf 2214780937) (lf 139100906021045) (lf 140202833862875) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 127008023044231) (lf 4353927053985891008550) (lf 3342685)) (node (lf 7315267629) (lf 16040845519) (lf 7449747505) (lf 126455112319016))))) (node (node (node (node (node (lf 155655) (lf 12080119860) (lf 155655) (lf 155655)) (lf 7315234829) (lf 5436465169) (lf 59380607877168)) (node (node (lf 13892706439) (lf 15772450916) (lf 13892706439) (lf 13892706439)) (lf 522450545680875540) (lf 15101272279) (lf 8389615707)) (node (lf 2147663880) (lf 69823350956091) (lf 140202833862863) (lf 3350935)) (node (lf 125906229469349) (lf 15638077639) (lf 9076843046387410583718) (lf 3342691))) (node (node (node (lf 1409359877) (lf 15033172032) (lf 1409359877) (lf 1409359877)) (lf 4228243495) (lf 5704933395) (lf 2023669)) (node (lf 3422740499) (lf 12819259543) (lf 14698569883) (lf 563017031415988284)) (node (lf 414364152811913228) (lf 35738289143856) (lf 53332622934048) (lf 3260709)) (node (lf 11342766215) (lf 876623) (lf 15638257833) (lf 117657408552976))) (node (node (node (lf 1543577607) (lf 15436636262) (lf 1543577607) (lf 1543577607)) (lf 4362477615) (lf 117112149942421) (lf 2007157)) (node (lf 46732801122323) (lf 4228341787) (lf 6241820749) (lf 2089087)) (node (lf 6509830161) (lf 11953868503918561476612) (lf 8634112179769926238370) (lf 3227955)) (node (lf 101716168335525) (lf 5167947789) (lf 8389501005) (lf 1335363))) (node (node (node (lf 2751537159) (lf 139652204838996) (lf 2751537159) (lf 2751537159)) (lf 3959857203) (lf 423386199232135190) (lf 16443416757)) (node (lf 5838659591) (lf 35738221977645) (lf 53332690034775) (lf 9445881521099197104318)) (node (lf 1859747) (lf 12027664488512300269574) (lf 9003056068993060733092) (lf 3342663)) (node (lf 1417379) (lf 5302181903) (lf 69826438291535) (lf 16912769148)))) (node (node (node (node (lf 1106053) (lf 117659824472116) (lf 1106053) (lf 1106053)) (lf 15906250925) (lf 6510223377) (lf 958547)) (node (node (lf 44532435656713) (lf 15772467302) (lf 44532435656713) (lf 44532435656713)) (lf 101716973625493) (lf 6376104027) (lf 114248139091603012690067514)) (node (lf 12550627475) (lf 1564859) (lf 14967070935) (lf 3178765)) (node (lf 6641602578041397330052) (lf 15637979273) (lf 7047274597) (lf 3285391))) (node (node (node (lf 4630683653) (lf 1925184) (lf 4630683653) (lf 4630683653)) (lf 12819243183) (lf 14698586323) (lf 2007219)) (node (lf 12013707411) (lf 855785096216887446) (lf 68725987057755) (lf 141304224768221)) (node (lf 14966595735) (lf 1597507) (lf 123709890961617) (lf 3227943)) (node (lf 127005338427527) (lf 1679555) (lf 893035) (lf 9664552976))) (node (node (node (lf 4764917767) (lf 1925315) (lf 4764917767) (lf 4764917767)) (lf 35737416605713) (lf 134704470204565) (lf 958517)) (node (lf 3556941829) (lf 12819325083) (lf 123709890978005) (lf 572024230805094494)) (node (lf 6510092321) (lf 13758931077) (lf 55531981545509) (lf 3211583)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 68726792429613) (lf 14362001443))) (node (node (node (lf 9731907719) (lf 14362173526) (lf 9731907719) (lf 9731907719)) (lf 12550840499) (lf 119311441748167) (lf 974935)) (node (lf 14429642899) (lf 68723839311917) (lf 69825498701903) (lf 17249059068)) (node (lf 29139809902597) (lf 13893165191) (lf 61029808365639) (lf 3293515)) (node (lf 1925295) (lf 14027448519) (lf 131407143362735) (lf 11274813480)))) (node (node (node (node (lf 1204359) (lf 12080472116) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 123709085573265) (lf 974899)) (node (node (lf 7674566190327676371080) (lf 16913358972) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9002857885867424759972) (lf 8255168603) (lf 17114816699)) (node (lf 4093911061) (lf 17114325167) (lf 17114587351) (lf 3277079)) (node (lf 1368103) (lf 1044953874094915720) (lf 7047274537) (lf 3277179))) (node (node (node (lf 13221568645) (lf 14228676692) (lf 13221568645) (lf 13221568645)) (lf 11745419407) (lf 14698569875) (lf 2023603)) (node (lf 12013756563) (lf 1107989974287171734) (lf 8389369947) (lf 141304224522429)) (node (lf 999903581619568782) (lf 811075) (lf 9445746397716005191840) (lf 3162411)) (node (lf 26940786663461) (lf 1794243) (lf 1941739) (lf 11274616867))) (node (node (node (lf 13355786375) (lf 17047249022) (lf 13355786375) (lf 13355786375)) (lf 3288670225) (lf 9002984002601856041108) (lf 7852564565)) (node (lf 5704687637) (lf 9224227824150620029082) (lf 139103322218709) (lf 572022031244836926)) (node (lf 1335331) (lf 125908377247941) (lf 4280131071041755430948) (lf 3350935)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 1067481769849749676) (lf 15301640227))) (node (node (node (lf 11342520453) (lf 125359358771296) (lf 11342520453) (lf 11342520453)) (lf 12550824083) (lf 9076798002144061571270) (lf 17114783975)) (node (lf 14429642887) (lf 8389107765) (lf 12913288357932669026382) (lf 3187075)) (node (lf 55528894275589) (lf 127008023109831) (lf 4353927054535982596134) (lf 3244369)) (node (lf 1417261) (lf 14966972615) (lf 7449976937) (lf 117659019165736)))) (node (node (node (node (lf 1597587) (lf 548928) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 15101206673) (lf 811091)) (node (lf 7674638256168252833928) (lf 9002857885867424645268) (lf 16846135515) (lf 68727731888189)) (node (lf 270233571573268492) (lf 35738356260897) (lf 53332690051105) (lf 3293467)) (node (lf 10847144907794593103878) (lf 630851) (lf 7047258153) (lf 98965710602256))) (node (node (node (lf 13221666949) (lf 15033983072) (lf 13221666949) (lf 13221666949)) (lf 1450033) (lf 522468140014780484) (lf 1859795)) (node (lf 172051) (lf 1531963) (lf 68725987057741) (lf 9445872513900345000124)) (node (lf 270353) (lf 1859779) (lf 1859683) (lf 3309867)) (node (lf 468400752277372964) (lf 6241787981) (lf 1941613) (lf 524323))) (node (node (node (lf 13356032135) (lf 126458065109076) (lf 13356032135) (lf 13356032135)) (lf 97318390276241) (lf 52232641470535) (lf 16980549845)) (node (lf 98966046916740) (lf 68723839311931) (lf 1135030266232520916) (lf 140203773386943)) (node (lf 811043) (lf 1630279) (lf 130307497435301) (lf 3342661)) (node (lf 876591) (lf 6376005711) (lf 7449927759) (lf 1925155))) (node (node (node (lf 9731956871) (lf 138553498501216) (lf 9731956871) (lf 9731956871)) (lf 270245118056103956) (lf 9076798002144061472918) (lf 2023655)) (node (lf 2214764553) (lf 139100905971885) (lf 15101321435) (lf 3260675)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 131407277777063) (lf 3211615)) (node (lf 4094009381) (lf 16040714383) (lf 7315529777) (lf 11275165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1192347c5b50d1d 0xada44fc36109d6 0x40a157c2af0c6e 0x18bc14f42b781a6) (w 0x9b41594295852a 0x228634286d2853f 0x1b4a451c42308d1 0xe52452c6150c36)) (q (w 0x185423348a78b4e 0x18a4360446788da 0x34c141446d8d8a 0x19e428984768d83) (w 0x1594315856a8d8b 0x18dc32085848acb 0x22a62ee86d08ad7 0x22ae31a863b0dc1))) (q (q (w 0x22b628484ff0771 0x22be30b862308d1 0x114e22d862d08a5 0x197c35d863b08a9) (w 0x197c34886ba88b7 0x22ce21184409163 0x1a9a45ac67908f5 0x18d423f48b78d0a)) (q (w 0x14041b5847988f2 0x3741a9845688ff 0x22ee06582829173 0x22f6311860f05d2) (w 0x22fe13a82730229 0x15d2398c78f0e61 0x108c23248c18a82 0x23163ca876a9187)))) (q (q (q (w 0x1afa463c6910d7d 0x2326376869105fe 0xaba465c5950c09 0xc6415948cd8632) (w 0x16a441448cf8cf6 0x6a42c348d18fde 0x20ac469c3710cfa 0x161a46ac8250fde)) (q (w 0x169c41548d786e2 0x20ca46ac7ef11aa 0xdc423e48d9919e 0x237634286ce91b7) (w 0x1b3a46fc50508f5 0x238e23288e18c36 0x12f4222c64d0889 0x239e1a5845091cb))) (q (q (w 0x1af2474c6850da1 0x221c0fa48eb8d22 0x23b60b0817f030e 0x230a477c37308f1) (w 0x1bb446348c38cde 0x23c62c88876918f 0x114a479c66b0da1 0xc1419548f58696)) (q (w 0x12ac2df86c291ef 0x99c367830c91f3 0x184413f48fb8c3a 0x1c0c38c427f850e) (w 0x198432f880c850f 0x1c66012811e8e07 0x1dba47ec66b0da5 0x78c1d5873f0f02))))) (q (q (q (q (w 0x24060d382b491ff 0x240e06d82710531 0xf9e1f383eb11c5 0xaca1f5c3730041) (w 0xb6435f48e3860a 0x1c1c3a049058956 0x10b422a474183c6 0x242633d82b2920f)) (q (w 0x1562485c4230885 0x1c1c38d490d8c42 0x243e1b9847c8e37 0x6a42c4c67f0b11) (w 0x244e0d082ae9223 0x116248ac31103e9 0xfaa48bc29d0c86 0x190c23e43eb8676))) (q (q (w 0x246e2a085589233 0x242a48ec5bf08d9 0x141423c490b8c9a 0x248634586d2923f) (w 0x248e31a86430569 0xad2492c6930951 0x188c22149278cf6 0x1cfe39f81e29253)) (q (w 0x24ae32f84d7118d 0x752496c5dd0dad 0x1aea0eac5a70356 0x17742ba492f8c5e) (w 0xad2499c5411263 0xbdc35349358d02 0x170435549378986 0x24ee09e832c9273)))) (q (q (q (w 0x159a49ec2590659 0x188c141493f86a2 0x250e34886e09283 0x1cec4a2c7910df5) (w 0x8542ec4947801a 0x7d24a4c5610ace 0x1db24a5c2fd05fe 0x25161d5800d128a)) (q (w 0x253615988bf0275 0x1db24a7c63d0dd5 0x18642ab49518f22 0x19cc276846492a7) (w 0x255e2e9856092ab 0x256613b86950c89 0x2ea382c7070e09 0x187c2aa470784e2))) (q (q (w 0x8440fa495b887e 0xa7c14d8299061e 0x9cc322495d84da 0x25861a0856092bf) (w 0x5c40df4963887e 0x7d24b3c59d12cb 0x1a14351496984e6 0x25b6349864492d7)) (q (w 0x12f44b7c0d70881 0x1a5c0fa49718cb6 0x25d62e486a492e7 0x1bee37e86fb0019) (w 0x110237ec6530d4d 0x1bf24bbc2850c46 0x38c081497985d6 0x25f61e286a292f7)))))) (q (q (q (q (q (w 0x58c0d689690565 0x25fe136829692d3 0x7d24c0c2d10c89 0x251c0f141a5834a) (w 0x260e30e8282928f 0x1fb44bc82eb01a6 0x260a4c2c6530fde 0x34c329897905d6)) (q (w 0x260e329828292f3 0x1a8a39dc73b03c5 0x15524c3c4410c36 0x1db41d549898c32) (w 0x262e30d86a68edb 0x18c084498d887e 0x256621a8958931f 0xa624c8c9290509))) (q (q (w 0x34c14249938422 0x17542b149958cb6 0x26661a08442932f 0x10fa4cdc61d0da5) (w 0x1bd4006499d8972 0x12f422046f58dee 0x267e25e85268def 0x119a4d0c1430a4d)) (q (w 0x16f44b949a381c6 0x2696272852692e7 0x38c4d3c0bd0205 0x26ae34886e29353) (w 0x26b605e84ab08a9 0x159a4d7c0ad0229 0x170435149b186b6 0xc6437549b38ca2)))) (q (q (q (w 0x26de0678108936b 0xa0c4dcc61d0d4d 0x26f613282b29377 0x26fe3fb84ed1009) (w 0x270621882750c89 0x22ca4e1c1a90fdd 0x35c32d89c5897a 0x2726216847a938f)) (q (w 0xb4e16a82d30c89 0xb562e482f50d49 0x23161d588c50efd 0x8dc04444f989f2) (w 0x8de10883028113 0x1b3a49cc6511271 0x141429a49cb8bca 0x159c1e98562939b))) (q (q (w 0x27461a08452939f 0xe6a4e9c5bf0c05 0x5041964035806a 0x1bf24ebc2f113ab) (w 0x155a4ecc2f70992 0x277614289db8c42 0x195406b84c91165 0x278630f857493bf)) (q (w 0x177436749e388d6 0x279e264844093cb 0x27a621984fb08ed 0x3bc4f5c43508f9) (w 0x142c37249ed8d02 0x27c62a0857693df 0xad246cc0e311b1 0x17d24f9c05d00be))))) (q (q (q (q (w 0x17a447f49f587f2 0x15142c249f78bce 0xacc11a81b293f3 0x27c24fdc6431246) (w 0x17742bb49fd8bba 0x280630c857493ff 0x22b2501c4190a79 0x15a2456c80b1032)) (q (w 0x17043524a058522 0x176c1af858a940f 0x282e2e0855a9413 0xa6c14c82cb046d) (w 0x28360d682b0846f 0x22da507c42108d5 0x19ac4504a118c92 0x272624189c89427))) (q (q (w 0x110250ac3410ab1 0x285e26484230c92 0x2866324864d10c9 0x161a496c66b1259) (w 0x19344f34a1b80ae 0x287633788a293cf 0x161a50fc5dd11b9 0x1c140064a218cee)) (q (w 0x288e28184788e0b 0xa6a48ac3171229 0xac2512c665031a 0xc5c3718a278472) (w 0xad2514c67b0d22 0x8d6136829f046a 0x28ae318869503ea 0xe62516c67f053d)))) (q (q (q (w 0x264c14d4a2f86ea 0x28c628188b49327 0x28ce0cb8305055d 0x1baa51ac5dd0c05) (w 0x28e61828a378bb6 0x28ee26482f1116d 0xa7a51ec3050561 0x15042bc4a3f922a)) (q (w 0x290e10482609483 0x28fa4aec23512b9 0x20c2004a3f8cf6 0x9b4514894a948b) (w 0x5c00780e09453 0x292626b8454948f 0x2242525c2570f41 0x25443ad4a4d85e2))) (q (q (w 0x293e1a489518756 0x25cc0fa83130dc9 0x1b9c31886e88627 0xec10981908dcf) (w 0x22602c80888dd3 0x1a62374c1610dd1 0x16e42f846998b7a 0xdfe19d837e8be3)) (q (w 0x151a2f9c5b90be5 0xcf421c4547867e 0xd7619c835c8873 0x6ca23fc48708fd) (w 0x16e42fa41b382c6 0x175e2db85d68beb 0x6422ecc5b70bb1 0x5840c7419182c2))))))) (q (q (q (q (q (q (w 0x64e0b08192831f 0x27d20cac1610329 0x16bc2e849f58b72 0x6760ad819c8ba3) (w 0x9aa0cfc15b033d 0xcc41a4426b82ba 0xd9e19983668693 0x5e21b4c33306d1)) (q (w 0xcc41a3417982b2 0x150e2d98542868f 0x5f20bdc15902f5 0x1984464417d82b2) (w 0x75603881d49193 0x265a49fc663127d 0x198c4d849978cba 0x294633888a89363))) (q (q (w 0x25a244fc675113d 0x163c4fe49698cfe 0x27ee31a89fa93fb 0x15ea1f3c4f307cd) (w 0x16c44fb4a538cea 0x1c06380800c93ef 0x3237cc6f90019 0x1cdc0f1400d8dfe)) (q (w 0x1cde39c81e28dff 0x9aa0f1c73d03c5 0x1d2413547398e8e 0x9ae3a5826a8e7b) (w 0xeaa3a3c7690755 0x1dbc1d547498ed6 0xeae3b883aa8e97 0x150a3b4c7870a85)))) (q (q (q (w 0x1e5c34745438f0a 0x1a3e3cc868e8ed7 0x1d1a37fc7930dfd 0x1e5439147478f26) (w 0x1be63ca86f88e47 0x1d2239bc7950e6d 0x1e4439247498f2a 0x1cbe3c8872e8e4b)) (q (w 0x1d8a3adc7910eb5 0x1e4439c47638f22 0x1c9e3c787268e73 0x78a006c78f0019) (w 0x1e0438941e38f1e 0x1c7e3c0871e8e27 0x1d923aec7810eb9 0x1e043bc47658f02))) (q (q (w 0x1c063c087008edf 0x1d523a5c7810e95 0x1d5c39547558eae 0x1cd63ab87348e57) (w 0x1d32386c7570e19 0x1d5c38a474d8eae 0x1d5e42780208e2b 0x821d9c3b30041)) (q (w 0xce4010433d867a 0x1dc63e280208673 0x823bcc84d0041 0xcec010432f865e) (w 0xcfe19f80208677 0x821d7c3af0041 0x1fcc01043b7876e 0x1e1642180208f03))))) (q (q (q (q (w 0x823c3c8370041 0x214c010478f9042 0x1e4e42b80208f23 0x823cac83b0041) (w 0x20fc0104797908e 0x1f1640580208f33 0xee2010c7a30041 0x1f241dc401f803e)) (q (w 0x5600a83b88f47 0x1e8a00dc01b0771 0x1f8c3ab43b98fc6 0x151e0b385468eaf) (w 0x1de23b8c1570ee1 0x1f1c19747798fc2 0xcfe0b3833e865f 0x150a3b4c15f0ed1))) (q (q (w 0x1ee43c0454382be 0x1e163ec87848f03 0x1e3a3c3c7cd0f0d 0x1f9c3c8478f8f82) (w 0x1e4e3f587928f23 0x1e5a3cac7d10f29 0x1f543cc47978fba 0x1e8e3de87c48f33)) (q (w 0xaba010c79b0041 0x19c44fe479b92d2 0xf9e33983e68f8b 0xa123e4c61711f5) (w 0x5c44ee47f38c42 0x20862df85689017 0x12ac31f88378d56 0x20ee331845308ae)))) (q (q (q (w 0xa0241fc1710ab5 0xcf2421c171121a 0x1154229843106a6 0x251a423c65f09ae) (w 0x5bc426c26904ce 0x210a427c27f0506 0xba419648438cb2 0x215e32a8a0690a7)) (q (w 0x161a47dc651140d 0x25a60d4890d8cfe 0x175c4eec2190d7d 0x114c1e9863b13fb) (w 0x135c22d865f08aa 0x98e117826288b7 0x1a5c4c983030531 0x24544844a078c7a))) (q (q (w 0x1934325885c94ab 0x29662ee881494af 0xa6a52dc2590655 0x19841368a5d830a) (w 0x29862cd881294bf 0x2222531c59b1115 0x18a45034a658b36 0x299e2cd885c940f)) (q (w 0x22224fec9fd0d75 0x204a534c6490c96 0x27f2535c64b0c9e 0x22c4348845107a6) (w 0x1612536c4d70cbe 0x1ac0e24a6f8352 0x19641404a7184ae 0xd0422c4a7382e2)))))) (q (q (q (q (q (w 0x215c30e8a7294eb 0x162c2ed86d090af 0x27a53bc6390d06 0xb641964a798806) (w 0x29f601e829694f7 0x1a8a53fc759068d 0x2a0632885570c32 0x2a0e21384251289)) (q (w 0x14aa542c0cd0211 0x8542eb4a878812 0x2a2e0338a829513 0x260a546c9290505) (w 0x251a37ec6fd0c3a 0x1b924a3c1990336 0x176c30149838d22 0x23ac4d585bf151f))) (q (q (w 0x65c0df4a9190ce 0x27a54ac1691527 0x5a437481c500c6 0xdc424046e9836a) (w 0x24862748920952f 0x2a6620284090755 0x180254dc68b0d9d 0x13a454d4a9d8b86)) (q (w 0x1d0254dc5fd1532 0x17f454c86d10d1a 0x3240844a9f9242 0x3438b80e89543) (w 0x1643c380a10e2f 0x27c04e82b90072 0x18c034806701c6 0xa7405e81090206)))) (q (q (q (w 0x100c20787a50dd2 0x9540a788350f96 0x9b442c8681060a 0x14ac47c86068073) (w 0x1cdc3a7830c80b3 0x12844d746e98582 0x145c07a86c3026a 0x290c0f4820f053a)) (q (w 0xc14330821f04c2 0x191247cc69104da 0x14fc37582b908e6 0x155c119822d08e7) (w 0x7dc2e2816d04c2 0x16401c88f90dd2 0x1a0413686c70d22 0xcac378832d060a))) (q (q (w 0x146c411814f04aa 0x1f2c42e8661036a 0x216452b8a6710c2 0xe5401f80e08073) (w 0xae4240857f086a 0x3d414e83710dd6 0x5a4031885f0a2e 0x8ac0df81c313e2)) (q (w 0xc141368681044e 0x176c0cb8472845b 0x5b430181bf0aae 0xd72130c6810b8a) (w 0x15fc1ca803f07a2 0x1b0c37582b906e2 0x145c07a885f053a 0x19b40b480630b7e))))) (q (q (q (q (w 0x8b40df81c30c06 0x98437482270456 0x16419683050806 0x1b1c34882550656) (w 0x1bc4411868104da 0x198428d8039027a 0x299c43087cb10ba 0x14a201cc85914ae)) (q (w 0x126a116c6050d9a 0x2a64274868b0962 0x40c05280a9045a 0x1cec3a080bd0df6) (w 0x5b40b98067053a 0x65c0df81c302d2 0x198418480f50572 0x1a0443088350f96))) (q (q (w 0xcb4160830504da 0x2a4412a814f0656 0x53c12a832b060a 0x198401c88230d02) (w 0xe642c8a6710ba 0x50c116c2550659 0xe416c882304c3 0x16bc2d886028073)) (q (w 0x56c0ac81be88e7 0x23e607680ba8937 0x12f44d7c0cd0881 0x299e06684429487) (w 0x13438b4a918662 0x11040348a8a9547 0x2a9625e80cd0212 0x14aa553c4050812)))) (q (q (q (w 0x3340814aa9897a 0x1d2c3c585d09557 0x152e2a58624955b 0x10fa557c97b0569) (w 0x13a42934ab1895a 0x260a55ac4ad1567 0x12ac48e4ab78cf2 0x23aa55cc52b0c0e)) (q (w 0x210442a85550b7e 0x189255dc331066e 0xf542eb4abd8a9e 0x2b063368574957f) (w 0x2b0e2ed85170dd5 0x9b405e81690539 0xcdc42084430ab2 0x2a9c562c3350662))) (q (q (w 0x19843488059158f 0x12b42934ac98286 0x11cc24d8ac89597 0x2b262d0803914ae) (w 0x1bc40a18ac71571 0x295c24d84731592 0xe433085a10a36 0x2b2603181c4958f)) (q (w 0x26a566c6950d7d 0x12e45434acf8106 0x3cc076833e950f 0xdc41c9847d06a6) (w 0x121421686450a8e 0x2ace2588ab295a3 0x70c05f80c91545 0xd1a551c109020e)))))))) (q (q (q (q (q (q (q (w 0x192c2aa855702e6 0xbec184874095a7 0x1d3403d811f0582 0xbb419642fb8e2a) (w 0x76c0ec830b0e9b 0x2fc08180a505f6 0x2a8c03480670e0a 0x102420787550936)) (q (w 0x11cc0edcab31532 0x1a0c27286d285f7 0x9b407a8ad108f6 0xcac41784850d02) (w 0x1a6c13c866b05f6 0x18c201842d0cc2 0x6ca17dc49b1546 0x1ba41b88373043e))) (q (q (w 0xc14176847d0572 0x1a0413680f5090a 0xbec419832b065a 0x6d428d86f11572) (w 0x1684239849b0286 0x11ea56acac7085a 0x9b45684ad781ea 0x2b4256cc82f15a3)) (q (w 0xc1437585b90cf2 0x2a8c0318ad90656 0x19e402c84030a2e 0x50c3308ad50d22) (w 0x2a8e56385a10936 0x2b4606d80dd065d 0xcbc56ac0e3121d 0x2f406d80dd0206)))) (q (q (q (w 0x5a4340826d053a 0x21043258559090a 0x10b45518331066e 0x168456381430cc2) (w 0x1bc40ed8ab89547 0x1a6c13c851b10ea 0x2094195883908e6 0x76e2d081431546)) (q (w 0x1e5400d836f0725 0x136c269844b089a 0xa7436180db01ba 0x180c0b480630b7e) (w 0x89c11581bf0386 0x1ba2225c8710cc2 0x164201844b05da 0xcb40ed86c70d22))) (q (q (w 0x2a8c13688250656 0x16840a1849b08e6 0x1b120edcac70cc2 0x136c473444b86d6) (w 0x2a8e05f87008dd3 0x2a9455cc4050a55 0x1e3a552ca87097a 0x2b1e00a801b003e)) (q (w 0xbee412881f05f5 0xbec29484e515ad 0xe43408485085a 0x20a440f864b154a) (w 0xcb4412849b08e6 0x76c0a182d90b42 0x145c07a88b485f7 0x10b424282fb1066))))) (q (q (q (q (w 0x20943258aa50072 0x126c2398829103e 0x50c16c85a1065a 0x195c55241db83b6) (w 0x5400d879285f7 0x1a341854ad99136 0x20b45524adb8eaa 0x9543308ac50f7e)) (q (w 0x1f5a552ca570b42 0x2b160ac815f0aae 0x50c01c8aa503b5 0x2b7612a8824954b) (w 0x941e384051515 0x14ac0848441088a 0x20b425e80cd0252 0x2a9416c881f0f7e))) (q (q (w 0x95401c8a570286 0x32403d402583b6 0x11ea01cc123024a 0x1d02092c42d090a) (w 0x2a6c54f86cf0592 0x492545c5290bfa 0x2a2c2728a9b81ea 0x207c12682430cd6)) (q (w 0x1a0412a882d0f7e 0x3d428b81249517 0x2a2c4198a9f8d02 0x26a423d4a8b84aa) (w 0x14a425584e508aa 0x2b724d4c42d0a56 0x50c01281db1516 0x76e07b8792804b)))) (q (q (q (w 0x23ba545c64b0ab5 0x17042aa48ef81e6 0xcdc4208851154b 0x12ec2954add8662) (w 0x2b8634288fa95bf 0x1a1c16187411531 0x2b8e35586a30a56 0x2b8a553caa70a55)) (q (w 0x208c25d85c10286 0x20c441487bf105a 0x2b7412a8243049a 0x2b962d0802514d2) (w 0x29a456e82fb1111 0x2a9a17dc4730936 0x2b740a182fb0976 0x11cc24d802514d2))) (q (q (w 0x2b4a17dc5a115ca 0x2a9e30c868712a2 0x2a9c569c4c30d45 0x170430384050812) (w 0xbec432885d154f 0x11cc0128a6915ba 0x230217dc5a115ca 0xdc44488ae58cda)) (q (w 0x26b40814ae786be 0x11f427280e30a4e 0x26a42fe8ae708ee 0x22240a184850d02) (w 0x26b621686670b42 0x2b8c574c5b50d45 0x2bae242845495c7 0x2b140a184c315c5)))))) (q (q (q (q (q (w 0x16845348add0b82 0x2bb64d6824d0486 0x130c57185ff0a55 0x2bb43eb8ae38286) (w 0x2b74121824d135a 0xbec2d0802514d2 0x243e079890e935b 0x15042bc81b90aad)) (q (w 0x22442fc81070cda 0xd7c1b88ae701c6 0x2b9e340847708f6 0x3740818ad50f21) (w 0x12ac22a80bd01b6 0x26a457384e50a4e 0x222434084850286 0x26a6216866714d2))) (q (q (w 0x1a9a553c473154d 0x2b9e1728ad58d12 0x16ac03183530735 0x3dc1b881070f0a) (w 0x11ec23b80e301de 0x2bb6242842d0d02 0x2bb2577c6790dd5 0x149c29584e50806)) (q (w 0x26a45538143036a 0x2b7417d843b135a 0x130c2d0802514d2 0x168401282fb1352) (w 0x90c1268ae285f7 0x186c4d749a98f9e 0x26a455384bb0d46 0xbec43588730b82)))) (q (q (q (w 0x942d08a6915ba 0xbee33388b8804b 0x22e62f081990aed 0x26a611182250da1) (w 0x26b619a8331087d 0x2a9e11182250dad 0x1dca571c26d0539 0xdc423b4aed8e8e)) (q (w 0x1c143af4af18cfa 0x2bce198802f068e 0x155a57ac3191305 0x8e44a54af78b66) (w 0x2a6a57cc1630b72 0x2bee2728a9b8d02 0x2bf607b80ef0f21 0x1aaa574c5af15d1))) (q (q (w 0xb7c56a4aff83f6 0xef44c486a295ab 0x13c2bc45cd8b9a 0x89411089f09603) (w 0x1a406881089607 0x2c1e2a08556960b 0xd0c5414b098c96 0x2c2e4d68441088a)) (q (w 0xf8c586c3e90ae9 0x2c060268b00961f 0x2272588c3bd068d 0x15042aa4b138a2e) (w 0x2c5e18b89aa962b 0x2c663b680bf0df5 0xae258dc30b0da1 0x2c7e3408b1d81ea))))) (q (q (q (q (w 0x1afa575c42d15d5 0x1b3a590c29d0c7a 0x1b3a591c5b50b62 0x1a3447e4b258c32) (w 0x10f45794b27860e 0x2cae1e485549653 0x2192590c6611641 0xdc42c14b2d8cce)) (q (w 0x19b42a08b00965f 0x29063368a409663 0x2cce18282d90651 0x2a8259ac2dd0651) (w 0x16fc35d4aa180d2 0x14a41f086ce966f 0x16bc57b4b3989de 0x173c0fd86a495ef))) (q (q (w 0x2cf618383289677 0x1a922a6c54d0c49 0x10419c49899312 0x173c4a98b3a967f) (w 0x2cee06d87848b9f 0x2d0606180a90881 0x1e12542c0671509 0x2d0e00a801f0036)) (q (w 0x71257fc1fd15fd 0x236a5a2c17300d2 0x27c25a3c42d090a 0x19845964b498cda) (w 0x2d2e06e8790965b 0x2cfa5a6c3050da5 0x139423c4b3f82c2 0x20bc5634b4f81c6)))) (q (q (q (w 0x2d46178832c958f 0x256a5a9c64308f5 0x15524adc3bd0782 0x1b425aac5af0b66) (w 0xce422b4b578d1a 0x2d6e0cb82b896b3 0x149a5aec01f0675 0x10844d74b5f8976)) (q (w 0x2cf616f8b3c96c3 0x2d8e120824b0e7d 0x1e525b2c3090655 0x21c400f80150036) (w 0x2da63a8830c96cf 0x10fa5b5c681121d 0x184c36a4b6d884a 0x10b457846d58dae))) (q (q (w 0x4b404c46d7890a 0xdc41cc412d813e 0x2dbe00d8b3e95e3 0x1d2a5b8c4c30a4d) (w 0x1db25b9c4ef09d2 0x2ac25bac4ef09d2 0x7c56c4ab1884a 0x145c4334ad99136)) (q (w 0x2de607a88ce96ef 0x14aa5bdc4ab0a4d 0x58414b4b7d8816 0x18fc2c34b7f82ca) (w 0xdcc5ae4b818902 0x10b417d4b5d86d6 0x2e0e1a7839a85f7 0x11da5c2c6870d45))))))) (q (q (q (q (q (q (w 0x25b41dc4b878a2a 0x2e2619f833b02ca 0xe422a3c5bb0a8d 0xe425c5c399006e) (w 0x36c22b435d86ba 0x29f653e8298971b 0xdcc1c28b8d0675 0x17ca1c2c2fb085a)) (q (w 0x2adc4a18b8f8476 0x2e4621a833c956f 0x28325c9c26d16f1 0x113414e4a0d862a) (w 0x2e561f985f4889b 0x11da5cbc2bb0ff5 0xe162168485070a 0xcaa5ccc0cd13cd))) (q (q (w 0x26b441a4b9b9606 0x2c3e5878528973b 0x1e2a5cfc05106cd 0x7423c5c3490eba) (w 0xf742ba4ba180c6 0x2c3e5878ba387c2 0xcb25d2c2650c49 0x684158424f849e)) (q (w 0xd140688444974f 0x2eae17586a49753 0x137e27183b109bd 0x267a0c8c3510321) (w 0x38c15744e38292 0x287e3388a1e975b 0x23f25d7c67b1355 0x135c2294bb189ca)))) (q (q (q (w 0x262632889889767 0x15450d4bb58b82 0x2ede2cd87fa9437 0x17c11c85810365) (w 0x2eee20786069773 0x6425dec40f0a55 0x19bc234419186a6 0x1bd43ac8348977f)) (q (w 0x2f0e2ca8a349783 0x289a5e2c6731141 0x3c43c04a278476 0x10b423e4bc781d6) (w 0x2f2e33a88a29793 0x1e020c8c19108a5 0x6ca5e6c0dd01b6 0x65c1574bcf80b6))) (q (q (w 0x2f4e0a1899e97a3 0xfb25eac5e30d9d 0x19c44f243e787ce 0x27963288aa487db) (w 0x25ca552c42d08a1 0x245437386e5144e 0x25601d809497af 0x2f66244835108a1)) (q (w 0x241a0c8c4890321 0x135c23649078906 0x2f7607b8bc897b7 0x2f7e2a0858f0aad) (w 0x2f8625784e70a4d 0x2bfe1778aff0659 0x1102479c68511e5 0x2b725f1c48f092a))))) (q (q (q (q (w 0x110a5f2c8410b36 0xcc419a864d01a6 0x2fa63268a6697cf 0x18925f5c5450c89) (w 0xfc22a4bed8d0a 0x50c0814bef88a2 0x14aa5f9c0cd17e3 0x194c4d64bf58286)) (q (w 0x32c08149ad8976 0x40a5fcc14317ef 0x3344724bfb829e 0x2ff60a4852691cb) (w 0xa0a5ffc0d71215 0x78c3b54c0185d2 0x192c2cd85548ed7 0x14d2601c3370662))) (q (q (w 0x63414e4c0582a6 0x192c32788411012 0x30261b68582980f 0x1562605c6770bd6) (w 0xccc4aa4c0d8b3e 0x5241944c0f866a 0x304e33e8b2e9823 0x305619a833308d5)) (q (w 0x305e00f8015065d 0x115a600c0d71801 0x5c46064c1986a2 0x303632783370662) (w 0x63a60cc6631831 0x19f446d4c1b842a 0x157e2af845891b7 0xd7260ec50b0dcd)))) (q (q (q (w 0xbdc141435d9716 0x2fa441a4c1f8196 0x30861a8856497d3 0x11f2524c65f1491) (w 0x115a611c47b07ee 0x2b72612c45507a2 0x14ea56ec8410ca2 0x17423d4c2782a6)) (q (w 0xf4c2eb4c2988ee 0xde61bc84789857 0x30b620184e50a65 0x30be3708b8f0dc9) (w 0x1ba2618c3510ac1 0x10b424286e98cbe 0x30d606f8c189867 0x268261bc51511dd))) (q (q (w 0x6ac5104c398956 0x20d2510c3750a8a 0x9645a84c3b97ce 0x5041944b51828a) (w 0x23ba61fc2f1187b 0x17744794c418a0a 0x311603581089887 0x305a623c35108a5)) (q (w 0x159a60bc84b0036 0x142429a4c498a8a 0x249627d89249897 0xf3c228863b0d75) (w 0x25d2626c65f0796 0x142c613497585de 0x2b7656e8850984f 0xa02627c2550c09)))))) (q (q (q (q (q (w 0x5a42b24c5185d6 0x31560a4885298a7 0x155262bc1ab03a5 0x316619b83310b22) (w 0x11ea552c3511549 0x306c2b04c5b8866 0x306e316863f0ace 0xca262ec2e90d55)) (q (w 0x6a40e94c5f85d2 0x318e18c82b898c3 0x1e6a60ac66f1829 0x319642587c7122a) (w 0x24c619b83331261 0x26d2633c6810571 0x197c2284c698cf6 0x1bb44584c6b89ae))) (q (q (w 0x6a415a4c6d89ae 0x9b4332829a98df 0x31ce28186e098e3 0xcba63ac213031d) (w 0x62415c837504ea 0x319415e81c712d2 0x168c2b38561042a 0x1daa632c67b0a8a)) (q (w 0xb0c17582e7043e 0x9cc312828103ea 0xcd442587c704ca 0xea419b88490f86) (w 0xae40e382bc8ed7 0x5a410a876b1212 0x19ec13c85670ac2 0x65c2be41c790aa)))) (q (q (q (w 0x190437582b90bb6 0x19ec19b83330c72 0x15e415e8bd08afb 0x15f40e3858d0b52) (w 0xd4418c8c65108a 0x9e419b895510aa 0x11ac23284e501c6 0x198c41c8333066a)) (q (w 0x71c244883c838f 0x71e5f388350c9e 0x6040e8823f10a5 0xdd41c581f5065e) (w 0x9d42b585870bda 0xc6415c864104e6 0x20f40a7895510aa 0x19fc0d484890b4e))) (q (q (w 0x2f9c41a884b0f8e 0xccc19a846b01c6 0xca21c5cc0d0fe2 0xa0c31280f90592) (w 0x1cb439b82db04ce 0x15641148175033a 0x21142c88a410aea 0x71c4208c0d0716)) (q (w 0xcd4199864f08d6 0xcc400488490f86 0x318a004c839066e 0x24c442a41c78cf6) (w 0x15e40718197038e 0xcd4199859508d6 0x20241368839066e 0x334485438b8012))))) (q (q (q (q (w 0x12243b5c8350afb 0x20e41988c0f107a 0x20e4198876a8f87 0x301c4e0832e8ed7) (w 0x21044a586910a8a 0x1f1c324864b10a2 0x199c33f826d1096 0x43c16b4bd195a2)) (q (w 0xa2c0fa8973065e 0x168c49f818b031a 0x9b442587c70a8a 0x252c56e4c078632) (w 0x167c2ac816915c6 0x2b445e88c071082 0x6c43f8876b0cce 0x24240e382bb035a))) (q (q (w 0x38c3e188550632 0xcdc198884b0f8e 0x2114004880904da 0xcd4199846b0716) (w 0xaec14c40099072 0x2624280088717 0x1dae15d818718e1 0xcc419a800917d1)) (q (w 0x176c4a781c68013 0x1f0e2bc8575032e 0x25a2004c009103d 0x121461d494f8b4e) (w 0x2b46004866f1072 0xcbc2d3807703a5 0x245407b80ef02fe 0x9b415d82b1056a)))) (q (q (q (w 0x1f1c0d48ad11012 0x19bc41c86691096 0x19b4422866b10aa 0x2a542c34ad18012) (w 0x19742a285a3053a 0x2024428826d004a 0x2f9c4d682d9017a 0x20f40a7832d0886)) (q (w 0x12142438371106a 0x2b443f885a104aa 0x18243348331066a 0x19b4422866f1072) (w 0xca2004c81f0012 0x7c3c3460985d6 0x19a6431801b002a 0x11e423d837d1721))) (q (q (w 0x8cc2fa49ad8cfa 0x2b4633f82b0952b 0x160a5c8c42308d5 0x123c1d54bd18cee) (w 0x19f45a34be98792 0x257e33f895e968f 0x672603c041031d 0x318e2ba85790452)) (q (w 0x2912632c54512d1 0x36c3834a45882a 0x10cc4924c778862 0x1bb44f7492589a2) (w 0x6a4f7c63b0c6a 0x1b0a63cc4130832 0x18fc316863b140a 0x2ebe48a8bae940b))))))))) (q (q (q (q (q (q (q (q (w 0x1aec10c82cb03e9 0xcc0e64c7b8d7e 0x21341414c7d807a 0x2a963318aa4909b) (w 0x74249bc685126d 0x1ce039818104be 0x239a632c5a518c9 0x80c35548e789aa)) (q (w 0x8f41ff85f298ff 0xbd463f82809903 0x320e1ee836898ff 0x32163eb85c11589) (w 0x168c4ffc9ff0fb5 0x19ac2c6815f02b6 0x199c06e8a5c990f 0x240607b890094bb))) (q (q (w 0x264c0e489150561 0x9b43ef81570536 0x126a0e4c2bb0cf6 0x32262c6849b84aa) (w 0x32363db8c8b8f7e 0x2dc217dc48505f5 0x11740124b718292 0x1edc2d48c84991f)) (q (w 0x1efc324858d1912 0x56c2d389fe990b 0x27fe335858d02be 0x1fa24a8c9511621) (w 0x69c5574c8993fe 0x72405e80db0ee2 0x32143f286610cf6 0x322413682bb14ba)))) (q (q (q (w 0x2422557c7bf0292 0x15dc07185fb11ee 0x2f43ed81030cda 0x2b143f481c90b4e) (w 0x56c0a785a913fe 0x19842c6826d02be 0x1efc15d8c850fca 0x323455787cb0c9a)) (q (w 0x1fa43768a288393 0x55c0c38c87052e 0x1f94330826d0fbe 0xaec0e487d3190a) (w 0x1bb451488ea93ff 0x1f9433087df02ae 0x7260e487d3190a 0x19b42bb85dd0fd1))) (q (q (w 0x16fc2d387db0392 0x27fc3eb864b0aae 0x16340af815902b6 0x56e64587b70576) (w 0x26020e4c67f1419 0x5fc0c381f50a8e 0xa4e3ef81570526 0xa5c3308a3b0fc9)) (q (w 0xc4416587e90f7e 0xc4632682bb04da 0x19843f28c3f0f7d 0x5044c747db860a) (w 0x82c3df81d71303 0xc440fa87db052e 0x36c05887cb0526 0x2f40ad87df02ae))))) (q (q (q (q (w 0xad40d4829f046a 0x29f2149c2bb04da 0xc440fa820b0fb6 0x61401987cb03ae) (w 0x69c149877114ba 0x55c15a8235053e 0xaec0ad826d0fbe 0x61401981d28527)) (q (w 0x1f6e07887708623 0x504081498f8622 0x28362e08a8093ff 0xa4c07189ff0f7d) (w 0xab44c74293817a 0xa4c15d815b0156 0x8fc03181d6855b 0x56c0a0832d0212))) (q (q (w 0xa5c16c87bf017a 0xaec13682930c4e 0x28ee11781ce931f 0x2abe0d08315055d) (w 0xb5c0d380ad0ee1 0x2abc0fa830f055e 0x263c01e829102fe 0x55c1498631055a)) (q (w 0xa4e15d826d0fbe 0x1f2c3f2842317d9 0x57c0ae86670cc2 0x1f2c2448454855b) (w 0x130c26484210fa6 0x1a1445b86250956 0x55c0ae894b0fca 0xb64325815f0fbe)))) (q (q (q (w 0xabc07587da82bf 0x6140af81a1062a 0x9b415682990536 0x1dac3eb864b0576) (w 0x285a0afc66f0526 0x1f2c3f282ad819a 0x3c43b88a5d14be 0x57c3f488cf01d6)) (q (w 0x57e14982bb04da 0x8bc3b88185039d 0x68411a82b101de 0x1a0415d890102b6) (w 0x3d43e7415b84da 0x30fc3f247cb82be 0xc141498a5f0fa7 0x1a0415d87cb053e))) (q (q (w 0x1f4a3ebc15f0f9e 0xb3c0fa89930cc2 0x1f5c3b884350176 0x56c3e5829f060a) (w 0x57c3e786811202 0xaec13687df02ae 0x11a20abc7bf0526 0x56e33786eb09ca)) (q (w 0x126a0afc1ad13f1 0x1efc0ab87b70b42 0x139407a848082af 0xb3e32688b28527) (w 0x1a9224dc8e108d1 0x62c4cb477185e2 0x10b42428c188f6f 0x16fc16c86c28f7f)))))) (q (q (q (q (q (w 0x14ac303832d0956 0x1f2e12c840f02a2 0x148a3e7c545165d 0x139437347d38956) (w 0x18ec24047d78bb6 0x13b436747db8dd6 0x130c29547df8d0a 0x1fa609f81088fcb)) (q (w 0x22ce331835108b1 0x23860d583750b0d 0x175a48ec2d91239 0xa124c7c3d70436) (w 0x55c3dd815902ba 0x57605e89d082b3 0x2ff24c9c3f10a79 0x32c0ac49d189da))) (q (q (w 0x55e0ab87bb0c9e 0x2ce41ee861b12a9 0x57e33f815e82b3 0x29023ddc14f0659) (w 0x151446949f98b22 0x150e19b854291a7 0x31023b4c3370ed1 0x12145524a41890e)) (q (w 0x297e15d8a5e954b 0x2cc2562c5911691 0x198c5ec4b2f8b22 0x2d261e68c4c9663) (w 0x24025ecc68117b9 0x19c449849018d02 0x2f763258c589263 0x234a5f4c5af17d1)))) (q (q (q (w 0x122442348d38b4a 0x24ce2c78932908f 0x281a41fc659107d 0x16445844a078d22) (w 0x24de32a89369613 0x2a32536c6ed14d9 0x194c4c64a8d8cb6 0x2ab62d78aac931b)) (q (w 0x262a4adc65712b5 0x19e455b460f8c1e 0xe163338384956f 0x278a5f2ca6917c9) (w 0x166c4f249e38cea 0x2e463378b9093cb 0x29da405c6591015 0x164c48d4a778c62))) (q (q (w 0x173632885cc97db 0x2f5a2e7c1f90b9d 0x19cc24d4bd78cf6 0x24ce33889328937) (w 0x256a3efc6730fbd 0xefc2e6495b877e 0x173e32885ce8b9b 0xeaa4f5c0ab13d5)) (q (w 0x15625fec4ad0972 0x31062a081710cb2 0x2a8e0ab80c91545 0x11b4590863b0abd) (w 0x7c5b7455f8d7e 0x2dbe2c88c409643 0xa12620c64f0505 0x19c0e04c4d82ee))))) (q (q (q (q (w 0x55c5e04c598336 0x321637689429783 0x11b2643c5470c89 0x107c29e4c8987a6) (w 0x2bd633d8af49917 0x5d430e89cb1099 0x272e0ab827f0506 0x1b3c38085e50e7d)) (q (w 0xa1430e826904ce 0x32360ab85c50aa6 0x19125a1c8871685 0x324e3488c918cf6) (w 0x1fca64ac0490339 0x28c579460d8c1a 0x28e0ab8109020e 0x10a464bc0e508d1))) (q (q (w 0x1d643a386f509ce 0x25123acc157068e 0x2f2c23280e506c2 0x1dfc27b494582ae) (w 0x215444c84f78e92 0x19e421984808eff 0xeac259843e9797 0x32660ab87051782)) (q (w 0x326e262897d087d 0x162264ec1f902f9 0x17045ef4c9f8bda 0x254e4a988fa9943) (w 0x264c29b4ca38b82 0x19e428184809327 0x8841148604994b 0x186c30a8bd4994f)))) (q (q (q (w 0x32a62418c6a97ab 0x2ab2655c0d31015 0x32b6300860503fa 0x1c9437d806702f5) (w 0x9b41c54caf82ae 0x93e0a5824e8717 0x32c6029805708f1 0x27a633e837113d1)) (q (w 0x32ce34584f10d9d 0x23fa65ac76706d1 0x32de0ab84f109e6 0x52360c2670d81) (w 0x2bd220ec41d082e 0x18fc22c4cb98dda 0xefc2934cbb8c56 0x55c4fb4cbd8a52))) (q (q (w 0x213e0ab884e93ef 0x1bd24a3c157128d 0x55c00646f582ae 0x1be60ab86f8801b) (w 0x1c12541c1571505 0x55c37d470582ae 0x1c060ab87008df7 0x1d0239fc1570e7d)) (q (w 0x55c39d474182ae 0x1bfe0ab86fe8e77 0x78a39bc1570e6d 0x55c58541e382ae) (w 0x1c5e0ab87169617 0x2d8a47fc15711fd 0x55c5944b6382ae 0x2c660ab8b189653))))))) (q (q (q (q (q (q (w 0x2132579c15715e5 0x185c4cd415782ae 0x1f3e2d187ce8c2f 0x672426c7010e7d) (w 0x16124cdc7010e66 0x32fe2a281a90b4a 0x1a5415a81a103e9 0x1c22660c6310c7a)) (q (w 0x1ca2384c06d0dea 0x672661c17b0e02 0x1e62662c73b0e5e 0x21f400f80150036) (w 0x3326077847a998f 0x3222665c4350d02 0x5c41424c8987a2 0x24be31e892e999b))) (q (q (w 0x333e335866d1125 0x330a0d2c1630349 0x330e1408283005a 0x178c36783df0c01) (w 0x7940f6830099a3 0xa40fc815699a7 0x40c084827f01ce 0x78c5b44cd58c9e)) (q (w 0x335e15d897e96d3 0x19f40d5837d0b0d 0x13ac273876c99b3 0x132406b89ba99b7) (w 0x337648a86ea9377 0x31ba600c65b1801 0xcc1c94c6f8cfe 0x297266fc35308a6)))) (q (q (q (w 0x6a42c54a5d8576 0x338e33f8cbe99c3 0x225a672c4bb0881 0x16dc25584bb08da) (w 0x30c62d18c3099cf 0x33a62dd85b70cc6 0x221a675c4ed1789 0x2c43ab4ced99d2)) (q (w 0x16f453e82990c8a 0x1d8c1b44cef8b76 0x5345de4cf18eda 0x22a634288a8977b) (w 0x16dc1a886630ac1 0x3c43ab4cf38b76 0x2bb6576841099eb 0x307267bc67b0dc5))) (q (q (w 0x172447f4cf98b72 0x33f60608af299f7 0x2f3e1588bcf0565 0x21c267fc06b0385) (w 0x34061a0886317fe 0x1baa679c5a919e5 0x1a043224d038cf6 0x9b42dd85bd085a)) (q (w 0x41a683c6671a0b 0x1c1465a4d09827e 0xae41af89a2996b 0x342e33f858b1347) (w 0x29be2dc85bb14dd 0x10ac3124d0d8cfe 0x1474541843e9a1f 0x344642585ad09de))))) (q (q (q (q (w 0x16e42de84e51369 0xfc056833a9a27 0x345e0a4882e9a2b 0x16dc2de865f0d75) (w 0x221c47685629a33 0x16ec2db81f303de 0x7ce0a4832a83df 0x2062476c1410655)) (q (w 0x10b46544d1b85d2 0x197c2168bee9953 0x19fc6704d1d89ae 0x20ba68fc5bb0b72) (w 0x285422c4d218282 0x16f428186ea942b 0x142c3754d238b72 0x349e13682b09a4b))) (q (q (w 0x7be443866503dd 0x34a60ff82050aad 0x31ca695c2d919ad 0x31ce2dc85bd0cf2) (w 0xaba696c22b11fd 0x9a44a34d2f81ea 0x3d423c494784ce 0x34ce07182b89a63)) (q (w 0x1c9439d4d35860a 0x1a1c25986a29a6f 0x34ee16c89d49a73 0x30762dc83051839) (w 0x218a697c3051a5d 0x193c32688191a0a 0xc145d64d058c8e 0x34f633d86e0975b)))) (q (q (q (w 0x2a3269fc45f0c49 0x178447f4d4181a6 0x351634286a49a87 0x1d626a3c22711fd) (w 0x1c0439947598062 0x352e0b4827e9a93 0x23fa454c3051151 0x1f926a6c5c50b86)) (q (w 0x99c14047e58286 0x2db62598b6c9a9f 0x19b4597846318c5 0x34c13f4d518a82) (w 0x30c0824d5382e2 0xd142ac4d5581ca 0xd944fc4d5782e6 0x13cc1d549f98336))) (q (q (w 0x40c05386fa9ab3 0x2ad406989950eda 0x356e42585ad160a 0x2baa59ac3071669) (w 0xc1c5ab4aeb8cbe 0x273624389cc9abb 0x357e1ee8bd508c9 0x11c6b0cb410e2d)) (q (w 0x3345558109059e 0x135c431864d160a 0x16dc2de86c30956 0x198468d4d639096) (w 0x50419682d91ac6 0x358e400825510fa 0x9546b189d7112d 0xb044794d639002)))))) (q (q (q (q (q (w 0x3fc0e24d6591fe 0x21c41a081691216 0x168c60985610ac6 0x218c2dd85b70b72) (w 0x3345f14d6799d2 0x19f43e74d6991fe 0x1cdc3a7830a9ad7 0x35be03584109adb)) (q (w 0x33b644785c119d9 0x35c608480690e01 0x2a626b1cd63105d 0xc242958d738e82) (w 0xb641028ce7060e 0xcb4378832b156a 0x1b1c42585ad029e 0x3445274d758a36))) (q (q (w 0x186c345843f0882 0x102420285f90d9e 0x19ac42585ad0a46 0x17744474d778c9a) (w 0x89c0e14d679ace 0x946a988189af3 0x354e2a4899f09da 0x35ee0e28049037d)) (q (w 0x2ab452782031a22 0x267c2778aa90812 0x50c55a8b051aa6 0x19342d0884b0b5a) (w 0x4240338d5a9553 0x9440c80d302e2 0x50c4cf84ef09da 0x162688c5490b86)))) (q (q (q (w 0x2ab420486051ace 0x12ac6bb84e909de 0x3444443865d0d86 0x16f455482d9040a) (w 0x225c2d0884b0b6e 0x344612a882e9553 0x2aa64008d631552 0x149c25586f11a31)) (q (w 0x34660a1851b0d8e 0x2dbc4474d53912e 0x20643ad83470dae 0x2d142e1802516ea) (w 0x168442585ad0a92 0x13b443884e510c6 0x14ac2558aa49ab7 0x81405e81289acf))) (q (q (w 0x2ab42428c19040e 0x221c6b384090a3a 0x13a40a1884b1ab6 0x13b4438842d09de) (w 0x2aa468888631aa6 0x2062094c8011ac6 0x1f3c44380251956 0x2f4c27688710cfa)) (q (w 0x16842dc8a35111e 0x346443142079a22 0x21c23e7c897040e 0x2a6e27284ed1536) (w 0x4a410388630f9e 0x20ba094c8011ac6 0x17ec6b242079aea 0x13a427782070486))))) (q (q (q (q (w 0x16b425d8a111aee 0x171c2e485c11096 0x1a141f68cec840f 0x2b4c10388631536) (w 0x358c09486490d0a 0xc6469241299002 0x81e33d85b90b7a 0x16f469247cf9136)) (q (w 0x2a6e33d83050b72 0x226a554c6791a45 0xc146814a9b9536 0x4a444d85b90b7a) (w 0x123c3514ced89ca 0x12b46a34d198d0e 0x206443182e712ce 0x1974330865f110e))) (q (q (w 0x101416c82c10d86 0x14a41968cbd0956 0x16b42de814f0a4e 0x358c400884b0b6e) (w 0x1bcc67b4d25905e 0x4a444d85b90b7a 0x34941828d630a36 0x287407c82ce8253)) (q (w 0x3496457828499ef 0x149c29484af1531 0x39407387049a8f 0x356e0f9882e9aa7) (w 0x356c67681291ac6 0x4a64008d111ac6 0x200634482e30d49 0x1194447835f1a3d)))) (q (q (q (w 0x1a2c21483ed19db 0x3432688c66f0252 0x356e4478d1f8b4e 0x221a6b1c3c1146a) (w 0x223c2e1867f197e 0x8142ee85e311fe 0x16b42dc86070c0a 0x23fa6b2c1291096)) (q (w 0x35946af82ed1ac6 0x16b46888141065a 0xc2433781291096 0x34344474d63860e) (w 0x358c686c58d0b2a 0x1bb460e4d638252 0x21f46b1889b183b 0x22942ee8cec9ac7))) (q (q (w 0x1f3c33781290daa 0x225c417887d1ac6 0x35962ee8d5a9ac7 0x346a6b3c1290c0a) (w 0x1742697cd2f0576 0x177451a8ac50782 0x34bc0cb81a9111e 0xbb43a0878d1ace)) (q (w 0x4a42d68141065a 0x348c44d83070612 0x4a2697c3050d02 0x20bc6978d0d9a1a) (w 0x34bc476882e9a5f 0x358e43e8d6310e2 0x16f44e08cf5053d 0x33142bb4cf58b76)))))))) (q (q (q (q (q (q (q (w 0xfb424d861901ce 0xc1c6ad8d678bba 0x19bc09481b50b5a 0x307444d8d759a1a) (w 0x22946b38cec9aef 0x34340da85ad164e 0x35dc3e7866f0252 0x225c4178251048e)) (q (w 0xa7e15d829e99db 0x11c13489cb195d 0x424620827f0056 0x16b40698d410206) (w 0x2724431866b1096 0x3d4282829f1032 0x341434083070e76 0xc8418e8c1d1136))) (q (q (w 0x94409485ad060a 0x359436a49cb848e 0x1bb46394c1d8252 0x226c4e58c1c98e7) (w 0x7ec47f49cb98e6 0x21c44e5882e983b 0x225c43e8d6319da 0xc244ba8d749397)) (q (w 0x272c54d86490d0a 0x2f143e74a9b90fa 0x20bc4e5887d1536 0x4a41f68d5a9537) (w 0xc14691889b0d0a 0x2a6c438887d0d02 0x284c3e74a9b9396 0x1f3e54d89cb10fa)))) (q (q (q (w 0x4a44e5c5a714dd 0x2a6e61f882e94df 0x16342ca8c13111d 0x4a2657c5bb0b72) (w 0x2a642944ced9a3e 0x6744178735029e 0x126c2bb80e7044e 0x223c1f685dd0c32)) (q (w 0x212c2d68d1119da 0x1f3c6868129036a 0x7f43004d058cd6 0x1cd454c86051a23) (w 0x89c0288cc5033a 0x1a2c34685770aea 0x223c1f685dd0c32 0x3414438868114de))) (q (q (w 0x6d442585ad0cd6 0x1f3c6868d058252 0xe4c1a0890a9a3f 0x39c37d835f01a2) (w 0x122c3b6846501ca 0x10ec25684231146 0x1f3c28d884b0b5a 0x1443ac4d2390e2)) (q (w 0x15044f885550aea 0x19b442585ad1612 0x17fc67988870c96 0x1b0c16c832d0bfa) (w 0x21c469188630cbe 0x12ac65e85b70b7a 0x1e420284030a4e 0x14a4094840f0f62))))) (q (q (q (q (w 0x1d6633687cf029e 0x1b0c3d8c6611031 0x94419682d905ce 0x1d62691c5b70b7a) (w 0x20bc4e5888f0a2e 0x347c44d867b0dd6 0xc1409485b90b7a 0x1ec23acc8971a1a)) (q (w 0xb6447f86c305b6 0x91c25584ad080a 0x14a465e832904a2 0x16f40a781f30a4e) (w 0x1f3c42585b70b5a 0x1b0a3d8c759112e 0x218c25582d90cbe 0x53c3d885270652))) (q (q (w 0x225c3e785b70b7a 0x1f3a3acc82f0eb2 0x1bcc37147b19a0a 0x226c33d83051a0b) (w 0x1f3c28d85b90b7a 0x1ec63d887590d36 0x347e25d8cf716bd 0x25426adc1430f9d)) (q (w 0x14a465e8b0f095e 0x27940188d5b0a4e 0x221c2e0854117be 0x223c68f886319e6) (w 0x16b4438866f19da 0x1f3c32481291096 0x345c5af49518eb2 0x18260a7860899db)))) (q (q (q (w 0x341c40c8cf3905e 0x1ec44a88ced10c6 0x26823acc7cf0eb2 0x34343ac47b18986) (w 0x39c01587048eb3 0x3484081810901ca 0x16b427984f10756 0x1f3e1e187591096)) (q (w 0x1f3c44d86ed19f1 0x1f3e44b887d019a 0xbb416e8247196d 0x20bc0a083290656) (w 0xc143ac884b0b5a 0x16f43768d3c92a3 0x25443e74ced8b72 0x33448582cf0786))) (q (q (w 0x225c43e8ced1136 0x18023e7c75909ca 0x94465b83bf0792 0xc241838141065a) (w 0x1d6442585ad0d9a 0x33b444d8c3d12a3 0x1b0c16c875909ca 0x16f426b85b70cbe)) (q (w 0x225c3e78863105e 0x1144234cf990fa 0x2f406780c10df6 0x212c2d687e319aa) (w 0x16dc32f86c305b2 0x29223f1c5bd09ae 0x2940864d078912 0x341c05e81230206)))))) (q (q (q (q (q (w 0x9b452e8cf50c6a 0x1c7c3f188190576 0xcb4128873f0e76 0xc1418483071a42) (w 0x226c27881290b5a 0xb643ac84e519da 0x135c2db865f0d86 0x33e461e882f0b7a)) (q (w 0x197c36182d9105e 0x16f43e7886309ae 0x48e43e88970b6e 0x1cfa38fc13f00d9) (w 0xc40ab47cf848e 0x94440c8a8d04fe 0x34bc184829f063a 0x4a442585ad060a))) (q (q (w 0x3343268c731136 0x33ba3f1c681112e 0x198415d826d1202 0xca416c8d1b0d02) (w 0x11c07181290fc6 0x225c06681030212 0x48c4388d21105e 0x30a43ab47e390fa)) (q (w 0x10b468e86811996 0x21c43f188630906 0x225c3ac84e50246 0x19ec689412390fa) (w 0x290a3f1c4ed1136 0x198413686450842 0x1a0432685bb0b7a 0x24063ac87e310e2)))) (q (q (q (w 0xb6412386c10e7d 0x339c691860516e6 0x16b4255851d0972 0x53c32687591096) (w 0x290e28d86c70de2 0x25dc20480311505 0x290c2958441088a 0x212c2d684ef0bba)) (q (w 0x1a04537888f0c9a 0x11c3ac87e310e2 0x206406981030212 0x26d22d6c14f1202) (w 0x16b4438889b0d02 0x13942dc85bd0fc6 0x48c44b882f0eb2 0x212e260852a8b5b))) (q (q (w 0x1f8c3ac49018812 0x1d643f18870936b 0x1f8c57d87588fc7 0x48e09185ad10c6) (w 0x158440c8caf1a01 0x221c0f7865d19d2 0x16342ca859b111e 0x16ec2db88970246)) (q (w 0x107c29c41238252 0x21c415681228a73 0x221c0b48ca28b5b 0xe2c3b5829b05b2) (w 0x192409482bb04da 0xc14194476b8246 0xbc40d382af0fc7 0x36c081875701c6))))) (q (q (q (q (w 0x9b43b58a5d017a 0x199c09181290576 0x93e127806c8eaf 0x20644318d210ead) (w 0x18022d6c5ad105e 0xefe2e386a3077e 0x1d5e09189511421 0x1d5c3b5cd031135)) (q (w 0x16f41758329060a 0x21c43ac84e50b72 0x20bc69085ad0246 0x1d5e1828c428b5b) (w 0x31bc14f889b111e 0x9b434080f5040e 0x21f409181290576 0x3d44e442078b5a))) (q (q (w 0x81c4ec8818905f 0x20ba103c1230d0a 0x1d64272882f8d02 0x16b4103886310fa) (w 0x2aa41828a9a840f 0x21f42d682071136 0x22a444742078246 0x1a0407a8c6f053e)) (q (w 0x48c09482bb04da 0x1d6427688710cd6 0x26d4103429f840e 0x19e437986e08b5b) (w 0xa7c44d85ad10e2 0x1d6427285b90b7a 0x48c103851b0d36 0xc24183873e853f)))) (q (q (q (w 0x1dac49b81228b5b 0x13942dc85bd060a 0xa7c40c82070eb2 0x81c14f881919e6) (w 0x189c4b041238246 0x218c06989cb1216 0x20646578ce910e2 0x166c447888703de)) (q (w 0x16dc091858d0b2a 0x2942091c1290b76 0x326a094c5dd1402 0xf941d541ef8846) (w 0xa7e0cb857a840f 0x15da2dbc64f1375 0x17741f685b98c32 0x16f60a4852a8b77))) (q (q (w 0x2df2370c4e711fd 0x8ac3024759897e 0x89c11585768ed7 0x218e20183929033) (w 0x25c2438c2050c0d 0x181243ecc010c46 0x1d84641836907ca 0x119407280e70df2)) (q (w 0x1cfa443c4231146 0x412447c74b02da 0x70a44bc06701ce 0xda4025889b80a2) (w 0x24de5ad81be9153 0x1d846a988a908d5 0x18124a8c7490756 0x25444b0c3e907be))))))) (q (q (q (q (q (q (w 0x285c401495197c6 0x26ee0a08b04936b 0x16b24e4c14b14b5 0x276619689cb85da) (w 0x108c2328333110d 0xf0c19889511487 0x11cc21184410886 0x296e2858cb892a3)) (q (w 0x45e1958117064d 0x1b412c89611485 0x1c1437c83ab0e16 0x39c01584b5098e) (w 0x424220844301ca 0x1ffc0a080cd0206 0x108c337864d0fe2 0x29be37689829487))) (q (q (w 0x89c16081ff0e7d 0xcb40e181c50e02 0x3e407d80e70656 0x1c141b2846a9537) (w 0x2cac21f4aa99aa6 0x1cf43124afb8686 0x27c239ec5b503c2 0x2cae2d88af70372)) (q (w 0x2c364a283611619 0x354c006873d0756 0x50425a810301ca 0x9e4337854113f2) (w 0xd1422083c30662 0x2d6e32684230886 0x13cc23283e511b9 0x30a60a5806c96fb)))) (q (q (q (w 0x1bec39e8b0d0ed9 0x27fa586c423001a 0x2d6c4a84c7381ca 0x108c22183450cde) (w 0x4224a8c2550c9a 0xb143124b5b8282 0x328e0a9853c9937 0x27fa4e2c64d1389)) (q (w 0x39c5864caf81c6 0x50425a810301ca 0x110c1e183310cde 0x1504211864d0882) (w 0x108c221834519cf 0x254413c8a430c9a 0x1cf62d9873c92a3 0x20ca4a8c0cd12a1))) (q (q (w 0x16ac1ca4a438da6 0x33b625a844099d3 0x2c34066864d0846 0x19342a08d5715f6) (w 0x39413c84230cde 0x20ca677ca1d01ce 0x1b3a679c82714b6 0x2a9c4434cf58cde)) (q (w 0x1a3433786d50616 0x254425e8cf319ea 0xf9437c874f0882 0x19342218345196a) (w 0x33bc50e80e501ce 0x221e211866f08ca 0x221c553ca171061 0x8840cf488792a2))))) (q (q (q (q (w 0x221a677c1c1038a 0x107c6744887819a 0xd7c28f87a1104e 0x11ac081806300d6) (w 0xd0458680e51aaa 0x19bc220844317c6 0x221c4a8854904f2 0x2bec6ab89f90ada)) (q (w 0x33432684230a82 0x33a66a98bfc961b 0x110428f84eb0206 0x41267ac4230c9a) (w 0x33e66a9870500ce 0xda2680c4f319e5 0x33e43b0846b000e 0x340e1d587491aa6))) (q (q (w 0x19bc4168cf51a02 0x110422183c317c6 0x110c1a284230c9a 0x2a9e553864d0846) (w 0x2a9a683c0510381 0x25444438b0d019a 0x221e211864d1522 0x221e44389510fdd)) (q (w 0x2f024a8c66f1965 0xccc0738a9181ca 0x2c361e18465154f 0x7042d181970b0d) (w 0x1514586802b0062 0x11941af882b0cfe 0x1b3a659c8290846 0x32b2686c6c30d06)))) (q (q (q (w 0x4fc3a387730822 0x20b434d84bd096a 0x7042b98b0506c2 0x32cc5e0802b0062) (w 0x11041e180e701ca 0x110c33784650666 0x344e50e864d0846 0x20cc68988dd1061)) (q (w 0x7040cb8573038e 0x32cc5e0802b0062 0x39c07280e304da 0x19bc2328333143a) (w 0x193422084430786 0x26ec58645738846 0x9b40e349bb8846 0x1a92659c89d161b))) (q (q (w 0x26ec2b94d138d12 0x19bc32684410886 0x67a2b9ca1d0846 0x32740be81c303b2) (w 0x3342b949bb99de 0xcc45e04573910e 0x1d1a68bc0e5193b 0x32b268dc82d1a02)) (q (w 0x346c3b984110bba 0x4fc4188d0119e6 0x147c198814113ce 0x225c1e18d17160a) (w 0x1104443844317c6 0x1dce2b984230c9a 0x504586cb0d1065 0x1cc439e874909e6)))))) (q (q (q (q (q (w 0xcc43b98cef0e5a 0x65c58280e501c6 0x345c01580310382 0x2f8c44b84410786) (w 0x19bc13c88870ae6 0x1dce32684230886 0x1d6c3bb84110c01 0x293c1a485af0b62)) (q (w 0xf8c034806b0a3e 0x1dcc23581050206 0x110c5f183310786 0x108c337864d0882) (w 0x20ca2b9c573110e 0xef4295477395ea 0x15ce06685728eef 0x2d6c68dc02b1781))) (q (q (w 0x221c50e80e501ce 0x110422183c30fe2 0x347e2b984230c9a 0x4141f1802b149d) (w 0xac0844d2188d6 0x110467a851f1a47 0x33d632684230886 0x296c6a98d591009)) (q (w 0x279c08488030056 0x348467a87f90282 0x221c3378d1f17c6 0x110c1e187ff0fe2) (w 0x15cc211864d0882 0x228c5f18d20910f 0x108c22084430786 0x15cc44387ee9147)))) (q (q (q (w 0x221e12c86068ae7 0x20722b9c0cd0ae5 0x19ec4494d1f919e 0x1b62697c2b50cfe) (w 0x99430e82b3060a 0xf9441589950cfe 0xeac4a2817119e6 0xccc41688071062)) (q (w 0xeaa36cc42308ca 0x2cae1998cb51656 0x27665b189d90655 0x296c40e4d3d964e) (w 0x9fa6aac81b1022 0x35540b88d5985d2 0x42459583a71a7a 0x38c25a86d90282))) (q (q (w 0x39c38084410786 0x19bc232833319f2 0x108c2218a1d01ca 0x3945e08a170c9a) (w 0x11941998a1d01ce 0x110422183c30cde 0x9fa36cc4230c9a 0xc145214b2b8236)) (q (w 0x265415788cd0c3a 0x7140cb8255100e 0x1b6401580310382 0x108c337864d0886) (w 0x2a6a36cca1d01c6 0x34440b880704aa 0x39415e86d901a6 0x19bc2328333143a))))) (q (q (q (q (w 0x340a36cc5730846 0x201c6aa84f319ce 0xcc45f1866f102e 0x108c22184410786) (w 0x13cc46c4a438c9a 0x46c17483ab0206 0x16bc132826919f2 0x32ac0b8899504fe)) (q (w 0x110c1e1833117c6 0x290c211864d0882 0x205c68b8d209487 0x2a4254dc331112e) (w 0x110c1e18331112e 0x1892548c4230882 0x346c2da85b304d2 0x2a6c54881051146))) (q (q (w 0x2f8c44b866f1486 0x110422183c30662 0xaf450b84230c9a 0x9aa50bc5730db2) (w 0x33450b426b8e02 0x290e0a08806942f 0x2a4650b8573160a 0xaf446c882d196d)) (q (w 0x994133832303f6 0x884548899504fe 0xf0c01881c1038a 0x2c142208443020a) (w 0x285c00280d100d2 0x15cc211864d0db2 0xc8e32686f6800b 0x354c1d583dd0a51)))) (q (q (q (w 0x2714068881701f2 0x108c33784650666 0xd0c4ce46d9943a 0x3e43268acb0db2) (w 0x1b662118a1d138a 0x10fc29283bd1781 0x1b644dd836117fa 0x1be4380872d0e52)) (q (w 0x34407c80fb1aa6 0x3943268817138a 0x11941998a1d01ce 0x108c4b884230cde) (w 0x205c0668cf481f7 0x142b980fb1012 0x16211800512e2 0x3ee173817504fd))) (q (q (w 0x23f436a8493040d 0xbac62041758b5a 0x296c467880304ca 0x5d63808174840f) (w 0x34c1a280fb1aa6 0x149607380e50786 0x33b236cc3c3154d 0x108c00287ed01a6)) (q (w 0x180237bc64d0ae6 0xeac64183e5191a 0xf0c3ff86f7128a 0x39c33784650882) (w 0x110c1a28d530ece 0x193421187ed01a6 0x143f88573143a 0x201452d89b48def)))))))))) (q (w 0x1fe43f680d30dee 0x2caa37bc0050ae6 0x346c08486d90062 0x119407280e70dee) (w 0xf0c3f8866f143a 0x1fb406984410886 0x142b984230c9a 0xdb3)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,756661917842055209),(4,1777731),(6,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(18,1026920227353051177),(26,8560262142083107954821),(28,663563669154990303189846409232),(44,5132068673494926748087891515539488),(57,8560068465856640852101),(68,113260906021007),(74,53198824209243672341971077),(81,3099395315890183536646),(125,454899300049461268),(139,35738289045525),(145,235),(146,1108007568553975958),(148,4686004476659773259838),(150,7674638251220450508936),(171,19275956037725488262696618093675855876),(172,38387748641262869798314016),(173,631424986976139899957829845014),(174,990910679572062229),(175,1071984270167023791),(186,37269707993553474998644113508798271820652716539908),(188,10773132750418941878276),(189,10773348923201055662084),(190,10773348927599370608644),(199,810742502202318980),(200,68010194880076613185478804),(201,1026919682362613892),(202,1026919682631049348),(206,1324083581899038726),(207,1324114368627269638),(210,8634116660276118233255),(217,1035923583082487942),(227,140199679279254),(228,127005942497455),(234,1040432680804884615),(237,9371914346387263750270),(241,1806001728584532012),(247,4612235521359440683085),(249,53330676531248),(259,5172571577565640863087643920236564),(278,35738154770464),(282,1107986675551035542),(283,76171329507118304313360532),(295,653651988001061495690041016324),(304,53330676514857),(305,105015240130704),(309,19949416080169151068422148),(319,32988905898004),(323,3318039),(329,1108003719927611487),(330,846777897163456660),(335,6161744005855139651654),(342,8389320789),(343,104465954029718),(347,46732801212438),(359,50583374045204),(361,9076897086833086128283),(362,563017031415668781),(381,118211795656837),(392,70124486754712069675851909),(393,633902378211967181993612247202),(401,53332018872340),(407,80273342496835),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(419,1459212463857246212),(420,1459221259950268420),(430,70126110225840185393381574),(435,1468220762757849094),(436,1468229558850871302),(444,8191327264457945694343),(447,1035945575865442438),(450,74357535088955371967389858),(453,1098981675319500948),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(475,986377388634980484),(476,119860593524899),(479,4612235521360984342605),(499,38387453479846891496267846),(501,968383332164452484),(502,69827176489054),(526,8634089656273022886021),(540,981902380739747986),(546,50583239688212),(549,1148536666665402575),(550,604181540181999570305777287332),(553,990910679573102740),(557,77380587534781988810170516),(563,51682885550102),(566,1153060608667254972),(569,7181500464),(572,999917878962077846),(575,123709488226454),(589,572017632124526614),(623,138553499295956),(625,53332622876737),(635,311992929976338370547801489474),(636,311992929939422362203222278210),(658,11601851323299260587757382152198328815997503840279),(668,9445746397716004733073),(673,222108194734179),(675,15436906723),(677,302093037177446991626880196658),(678,302093037177446991626880040997),(687,5192923329947630627136762545610900),(690,1062977070777794724),(693,1071984270166614182),(697,815243898510827605),(702,5839167556),(708,1071984270166769830),(726,14905541226988472623148),(731,68725181481013),(732,4538430527368699109414),(733,4686004476659773456422),(734,53332488618049),(742,563007134804615245),(743,563007134804353069),(744,13429788191944442740780),(747,130307430383788),(748,138554371571884),(760,139654017630414),(761,131407076245678),(762,139654017433774),(772,563003284097843253),(774,54429382639636),(775,68725651431484),(779,69825297104947),(820,981901280825409620),(839,15053110685878018850874),(844,1144052860663316666),(864,522464290046173237),(866,9408812373322977894598),(874,69826371108926),(875,127008492937429),(876,6198574435910522953813),(880,17614238573116594006839822205619388460),(883,1153061708313116862),(884,1139529467276443853),(890,1751936540138848260),(892,1769950938648330244),(893,1787965337157812228),(894,4612100396326377136148),(895,1751958533056086060),(896,1823994134176776196),(897,139104663273524),(898,1842008532686258180),(899,7748447747163028619411),(900,19948751844240868136501252),(902,3350793),(905,3318029),(906,3350797),(907,3173137230899041058820),(908,2213753418328215461893),(909,3350807),(911,9740061033046283960324),(913,3219749),(914,3252517),(915,3285285),(917,3350821),(919,3252519),(920,3285287),(922,3350823),(923,1769972931565568044),(924,1787960941393371154),(925,1783483730447679532),(926,120896935915540699075215378),(927,1819512527466643500),(928,1842030525603495980),(931,14352044320389790793794),(932,14499618272979467206722),(933,14942340130748496445506),(934,35737349496864),(938,3350847),(939,105011884302439),(940,563003284902903825),(941,3252549),(942,3318085),(945,3252551),(946,3318087),(948,224307217989731),(949,468418345939894319),(950,14610298737421724516418),(951,3318097),(952,563017031416119361),(953,1153060607726960704),(955,436899746557763616),(956,80273342496875),(959,76771438557433324471173196),(960,756685010740740136),(962,1026900988382969956),(963,954843394345042004),(965,1643868844672458756),(967,80273342496832),(968,1134987379439861884),(969,1143994578694602878),(970,963850593599782998),(971,1035908187637710950),(972,1008886589873487968),(973,8634116662475946819734),(977,810728206269186100),(984,8389402718),(987,9335097462319832539309),(989,53330676514864),(991,125908511531156),(993,42374132388109498713428382061674905670),(994,69825901404198),(996,96113661366432238636785710),(997,76473782561597640269111313),(999,14905446628855839596588),(1001,121502545199184),(1003,1153061705090981983),(1005,631423777755100336306609701014),(1007,572025879535558743),(1009,105007723020320),(1010,8389402704),(1012,1342316552),(1017,522471986157617172),(1024,563013732343963701),(1029,3984965149811403989012),(1036,4353900032388126728239),(1040,9003042556542897651821),(1047,123709958054101),(1051,4949474988140540958171541778694204),(1053,4645206653715735568190285802274876),(1055,3984965149812410720297),(1057,3837377668281373466665),(1059,9335065928322052685958),(1061,53331683287072),(1062,262463237744553761983627837444),(1063,19275956037725488262696618095085256710),(1065,35737685065760),(1067,563005482785480745),(1073,972886384317628497),(1080,468418345805676589),(1086,53332018733109),(1091,486445939729899537),(1095,17614319690372888063741565640026431525),(1099,47831507435527),(1101,3837242549296160636935),(1103,463924093772251215),(1104,572025880072405054),(1105,2393611567360235278711868543385620),(1106,69825297276990),(1107,8523332619641111781512),(1108,98531291680769657035685929),(1109,1153061708313116883),(1110,1013432525396541492),(1111,51682885394454),(1112,9445881522748330311893),(1113,1031445275242807444),(1114,9408839395470833500310),(1115,572025879938170940),(1116,4353900032388126597161),(1117,63775701377074),(1118,5570568245),(1119,14631198875),(1120,4353927054535982620742),(1121,51682885673030),(1122,12950091770787864870978),(1123,9408979022453115945148),(1124,9408979012007419617453),(1125,60480052396080),(1126,140200081932438),(1127,140200082030742),(1128,128099816046632),(1129,127008962699433),(1130,1017869596650635304),(1131,9076843046387410722982),(1133,1040450275608510614),(1134,572025880072536158),(1135,9076811512942943682710),(1136,9076843046387410346119),(1137,1107986675349504063),(1138,6510256196),(1139,9003024536647971258573),(1140,572025880072536126),(1141,9445881522748867313852),(1142,4362584112),(1143,122060287959175),(1144,1026943867390058592),(1145,69827377872958),(1146,990910679573176468),(1147,105007722922016),(1148,7933045805483725848723),(1149,68727664844860),(1151,262470492037476332793191841836),(1152,6510190624),(1153,9002970478057333629075),(1154,9445872513900343959613),(1155,9003024538847128756372),(1156,1148522370933604502),(1157,47834460618772),(1158,1044962122311188646),(1159,1108004270019068039),(1160,1071984270166769833),(1161,855785096015585430),(1162,1148546560659128482),(1163,604181237950540163048856125588),(1164,9076770979995400429718),(1165,4280113056093489889316),(1166,1153060607592603709),(1167,1013428677844189334),(1168,572022030372397118),(1169,116010826121366),(1170,1139534415481462938),(1171,1148519071995969686),(1172,522464290582978580),(1173,1148557008301629628),(1174,69825901346878),(1175,1153060608667254963),(1176,69825968529475),(1177,69825901404230),(1178,968375086901149846),(1179,609123929872555277498699816996),(1180,68726255484988),(1181,88515048603696),(1182,35738154696721),(1183,1044961022799683748),(1184,522463190534496276),(1185,9445881522749001547998),(1186,1315888263552598458348155313837068493636288516),(1187,2150190453584401461496005454520324),(1188,623995532908949338447685451972),(1189,9335106447525834768546),(1190,74357129242557606006014094),(1191,127008761233577),(1192,69826371084375),(1193,37783211994028203464687652),(1194,572010484829143110),(1195,76473561146694288360972484),(1196,76473634987712128721838227),(1197,468429892288651341),(1198,609140252437308575974207701140),(1199,9224471042172615540923),(1200,57180980633648),(1201,4949492321115697447244426442874962),(1202,3837377660034230853670),(1203,454892702644117542),(1204,1044962122311188649),(1205,572025879938302044),(1206,76473634987712128990462130),(1207,522468140014780469),(1208,53332018872373),(1209,1148555905367113890),(1210,563017031415767085),(1211,4280059002999135305748),(1212,563000536660975669),(1213,10133700628),(1214,4612235521359776161861),(1215,1098981675520925860),(1216,9194446868),(1217,9445881522749001416894),(1218,6641584539998488272936),(1219,4612208495363965493268),(1220,4612172464368527114300),(1221,563013731270418492),(1222,563000536661000252),(1223,15906668685),(1224,4280027468455894876180),(1225,9445746396616225054880),(1226,46732801359908),(1227,9335097462319832473764),(1228,887272903971323924),(1229,19948973304261589440970756),(1231,53332622876704),(1232,6510329948),(1233,74356280566222827522080855),(1234,122602056810528),(1235,9999482902),(1236,572024230804594735),(1237,9445881522749001547966),(1238,69823657410009289765077124),(1239,63777849122898),(1240,8560320698775009263749),(1241,68727664844892),(1243,29139205685253),(1244,563013731270230067),(1246,1107989974287040563),(1247,9371909852130196578344),(1248,9224480056518695886995),(1249,127004800712744),(1250,53332153114644),(1251,53332153114677),(1252,4362584081),(1253,14905541226988472623165),(1254,1013430876867526816),(1255,9003056068993060806820),(1256,572010485164728385),(1257,130299510718512),(1258,4362567728),(1259,8389140528),(1260,122106193731489567393259552),(1261,4280131071041755045924),(1262,77380587633871627382128813),(1263,68725315903541),(1264,4353927054535982473286),(1265,4058752127208035762198),(1266,68726255534148),(1267,68725181661204),(1268,1040455223679320279),(1269,9076770979995400183955),(1270,118761685827731),(1271,1148557008301613246),(1272,4353927054535982620710),(1273,1107994922089595015),(1274,139654017376430),(1275,314470321470415540720478142508),(1276,463926292795170823),(1277,69521019982594984262156422),(1278,77380587633871626778149068),(1279,4362256404),(1280,4538430527368699109446),(1281,9445746396616225038496),(1282,626468994951359375908892221589),(1283,1148555906038276244),(1284,9076838540034976899143),(1285,4612208493165546078244),(1286,563007134804705316),(1287,950324398400258070),(1288,69827377725500),(1289,69827377741886),(1290,40545916528978668292919869428718125092),(1292,16913170549),(1293,9076843046387410083975),(1294,51682885672982),(1295,69827377815646),(1296,9408884439714383601799),(1297,9408852906269715513494),(1298,8449437547608159715461),(1299,1108016912322150575),(1300,633902378470221580884275273890),(1301,626473528607488225424522363030),(1302,1040435979876737174),(1303,8560329700476370092167),(1304,9408852906269715611798),(1305,101165136601127),(1306,572016533284118576),(1307,9408965512753543889007),(1308,9408965512753543241791),(1309,70124745022643199228035236),(1310,1107986675349635135),(1311,77077654905420954740211862),(1312,15101255815),(1313,12080021537),(1314,1071978770998018193),(1315,14228299911),(1316,9335065929974743187604),(1317,79169132568617),(1318,1135033556780195901),(1319,262473514794756239832709087236),(1320,69827176489022),(1321,4058752127208035762214),(1322,77077654905419305472770198),(1323,15302557813),(1324,1035926878865449012),(1325,17114833121),(1326,959366238378991749),(1327,1139510222869659781),(1328,125356406022196),(1329,139653278580841),(1330,138553766936681),(1331,63777379336260),(1332,16913301621),(1333,15302295669),(1334,77078356079878331516494034),(1335,9408979023552627589310),(1336,57177356402705),(1337,454896551270432809),(1338,9003002017000365129797),(1339,75868618468384028733915198),(1340,6493974569610130817105),(1341,103908211294240),(1342,9002857885867424759941),(1343,1747442840008957956),(1344,4612172464368527310884),(1345,262468981064678267941168398340),(1346,46731995906055),(1347,53332018831392),(1348,130307430383781),(1349,486445941139210276),(1350,382843355748802580),(1351,131398888128560),(1353,752158315597078564),(1354,139654017433777),(1355,9076838537839242789014),(1356,15053020599039849799746),(1358,495453140394049613),(1359,17114521813),(1360,2751725573),(1361,222655533981702),(1362,125908847091925),(1364,1012670619247540833864292384772),(1365,5704515606),(1366,307042076661112988414421516332),(1367,101166815191190),(1368,522470889196527684),(1369,69825498669088),(1370,572010485097603104),(1371,77380661434351023514378446),(1372,53332488609824),(1373,5192923329947593589485593462374467),(1374,302093037177410952383628197925),(1375,130307430523052),(1376,495453140528414790),(1377,9408965512753074126959),(1378,60480052568102),(1379,119860593524800),(1380,617050326775963684),(1382,9445872510600199241915),(1383,7674777876553801015436),(1384,1040435979876712614),(1385,563017031416119393),(1386,563013731270271035),(1387,1108007568621101266),(1388,1144034165945630846),(1389,15090008677071349866542),(1390,138553766772803),(1391,563003285440167968),(1392,69827377799228),(1393,1098981675319459988),(1394,495453140528439366),(1395,68727262117947),(1396,68727262240860),(1397,1139531666433941652),(1398,262472305868950137102397882384),(1399,9408965508355497582782),(1400,8560329700476840444040),(1401,3099395315889445421062),(1402,140754603188446),(1403,522476387627212836),(1404,1139542110049312935),(1405,35062686146509021792321613),(1406,1135025313731870844),(1407,4612208486566060204064),(1408,4353900032388126400519),(1409,4353900032388327940143),(1410,46731995906053),(1411,4280131071041889673252),(1412,59380540940324),(1413,2353021987840693798823959604543492),(1414,815242802086527040),(1415,35667149065323536439697440),(1416,1459212464192790532),(1417,1135029716073300092),(1418,4280131071041889673284),(1419,9445881522749001547951),(1420,262470492037476332790708486148),(1421,787368252881811658530735210542),(1422,1108003718585270438),(1423,118210252128422),(1424,8634058124478226407589),(1425,69826908086366),(1426,572022031244877918),(1427,69825297129531),(1428,3431436709216217350150),(1429,418863904819781652),(1430,134702322122836),(1431,56631627014151),(1432,1031448024491663570),(1433,105016044560416),(1434,69823350923296),(1435,9445872513900345000045),(1436,4686022498754461556768),(1437,68916630846242718391238756),(1438,572025876515348512),(1439,108312969494662),(1440,522468140014297107),(1441,1026940575633997924),(1442,468429889805295621),(1443,127008023158934),(1444,9445872495206566863053),(1445,76170185763930494244798588),(1446,860257356004376670),(1447,972895730300346391),(1448,8389140497),(1449,9076798002144061317270),(1450,522476387627212868),(1451,572022031244574779),(1452,4949442797771027124376360593703044),(1453,4362240008),(1454,70730204196258027511496836),(1455,563003286044188704),(1456,116006262112341),(1457,14905446628855839596585),(1458,571992890025566240),(1459,981902380337037398),(1460,4649056922773817245740),(1461,118761685926023),(1462,563013731203326020),(1463,463926291520200745),(1464,68725987065921),(1465,122408425186410819356295234),(1466,119688342092277903713206338),(1467,1004420928631717972),(1468,140202162454706),(1469,121502545199136),(1470,4686036009552672604239),(1471,1098981675520925859),(1472,609136625549340423124380074134),(1473,8560262142083711697029),(1474,563013732344234075),(1475,9076770979996205965510),(1476,42041825443638678169279933591151755396),(1477,1044953874766020741),(1478,73752444949314404689027219),(1479,131407076245695),(1480,47834460635158),(1481,140202162454709),(1482,139654017458350),(1483,1026922432013565992),(1484,8389304402),(1485,292185285143143903719556767776),(1486,116556017926211),(1487,1468220762757849127),(1488,8560081976655523119113),(1489,4353900032388126875727),(1490,6604483882421530148946),(1491,9076653869361316356265),(1492,55531511914501),(1493,4612235521360849805365),(1494,101166210342935),(1495,77380661434355422365843618),(1496,122604070322238),(1497,9335065929974743072916),(1498,563007134804508732),(1499,125355600715816),(1500,131404995559591),(1501,486445940870610961),(1502,6510313489),(1503,51682885648406),(1504,30225949706249592599789572),(1505,69826236964912),(1506,572025878461734974),(1507,92369111253032),(1508,9076770979996407218326),(1509,9408839397120100843670),(1510,7859128219301800099880),(1511,74357424264358696855126184),(1512,9408911461862038323398),(1513,6510329941),(1514,69825297277007),(1515,633902377769191260138602070178),(1516,972895731307823239),(1517,9445872506202488479932),(1518,59380540940355),(1519,522476937315917860),(1520,563003285842878496),(1521,522469789684899860),(1522,16913301571),(1523,5704802357),(1524,15053034108739421585474),(1525,75566940623003906559590578),(1526,4280108551392136077348),(1527,9003002018649834406021),(1528,6509740052),(1529,6510256150),(1530,6510313552),(1531,3557031958),(1532,6509994006),(1533,53330676203540),(1534,123314344747336099095494722),(1535,47834460618805),(1536,46733606690866),(1537,7248584771),(1538,8302034753247350751377),(1539,887308094182588581),(1540,9076870068535266394319),(1541,1148545463832297679),(1542,55529833930793),(1543,69825498636355),(1544,53330676531260),(1545,1071984270166999255),(1546,5839020054),(1547,119860593524803),(1548,1031443076219551892),(1549,70126147096801536703266948),(1550,2150158270771006118243477641109550),(1551,68727261798450),(1552,1062977070777933988),(1553,9076770979996205965462),(1554,9002984002601856114836),(1555,9445881507353825247377),(1556,79791502351457235413024772),(1557,130307430326444),(1558,9445746396616224137297),(1559,77380661420849021262217422),(1560,9003074084491283415253),(1561,139102651064525),(1562,69218973125759544209850500),(1563,118761685901447),(1564,14831853662),(1565,14227628085),(1566,4362584124),(1567,8389140542),(1568,32988906012692),(1569,69827377815614),(1570,22542136016913),(1571,1031445275444158612),(1572,9003056070092773687460),(1573,8302025743848535875744),(1574,4280099517803394138117),(1575,495453138984640553),(1576,4612208471721847963684),(1577,1062977070777794597),(1578,53330676457520),(1579,70126220762165797121491079),(1580,468430988847120391),(1581,9076798003793396162710),(1582,4612208495363965329461),(1583,35738289086496),(1584,8560329682881567031432),(1585,727944410248868925175312482310),(1586,127008962560169),(1587,968378385436033174),(1588,140204511707358),(1589,9335065929974743187652),(1590,1148557009039925461),(1591,1040432680939102358),(1592,1031425481885646996),(1593,47833118048275),(1594,810740302977540228),(1595,959366236768223379),(1596,1053966022494265479),(1597,5192923331761572821935160869372066),(1598,6789194545579406041221),(1599,4612208486565254938669),(1600,16040902799),(1601,1468229559052197894),(1602,9408979023553500029150),(1603,75566940623003356736667826),(1604,1153060606586691772),(1605,9445746396616224669841),(1606,11601985148189886352950625780153135587994177159172),(1607,1026938924687958057),(1608,9408965511654300860594),(1609,9408979022453182972082),(1610,1324083581899038729),(1611,531476438915366931),(1612,1393954483540714657378122416727341194811588612),(1613,36876591452319023630901307),(1614,3689691126247949647876),(1615,9408884439712303276198),(1616,563013732008763428),(1617,9445746396616225063057),(1618,9408852905719624155286),(1619,57179973738535),(1620,1139534415213011140),(1622,2515291169097210980392989583048770),(1623,10133970964),(1624,999917878961578119),(1625,9297974255951700541564),(1626,30830486412040401280090116),(1627,2576128491667288936085707345477676),(1628,140204712927454),(1629,1022438075987951764),(1630,53332622811168),(1631,1108016365720871081),(1632,626473528607488220476518711446),(1633,19275834343267866352692088810019897350),(1634,32038674249289998237229062),(1635,1008926177124515936),(1636,9076798002144061571219),(1637,122060287959187),(1638,4280099517803394310164),(1639,17047535735),(1640,4686022498755199959119),(1641,12685050031),(1642,2150150839503402592754188985565204),(1643,1098981675319500964),(1644,8560329705974398263431),(1645,119687567288493311217205314),(1646,631424986976139924156146090146),(1647,8117540287063663362181),(1648,9076870067985174806697),(1649,130857387729065),(1650,4612208489316181753876),(1652,2150175606465433851069546549665796),(1653,572025878663061566),(1655,88859885123832280323784710),(1656,262474119257666047147430658054),(1657,139096677417024),(1658,32040113316027771843526676),(1659,423388948346871841),(1661,2535571103424878000936832075251758),(1662,3099395315891592929286),(1663,468400752277372945),(1664,9334484899093902123072),(1666,77078319285480922248118462),(1667,3837242545447534395399),(1668,1476534280),(1669,589329282504707858800415850583),(1670,5132053815797784654234915712122974),(1671,36876591452319023966339091),(1672,495453138984509485),(1673,563013732343971899),(1674,7342691439533838475398),(1676,563013732344258651),(1677,30225949706249592599814150),(1678,9335065929974877429893),(1679,6789212564924643917876),(1681,37935298805765),(1682,35062317148552410517651476),(1683,1107989974287294630),(1684,4280113054993776877613),(1685,1098977826223456317),(1686,2251609936497372893390938420232236),(1687,6789203551128319410278),(1688,122060287959238),(1689,1107989973884518423),(1690,1107983376008601623),(1691,1319612968828518444),(1692,563013732344225877),(1693,12684107824),(1695,302093037177397448732779798578),(1696,46733808074805),(1697,2251609940426824538008949281472556),(1698,572025879938302012),(1699,123315045764145496331927584),(1700,1328598175166021636),(1701,90713736257556),(1702,269902968825080357342314709038),(1703,522450546083668004),(1704,727940178971597776978400575511),(1705,1842020080779714564),(1706,810717210481524788),(1707,35062686146509021791985669),(1708,35737684967444),(1710,572022031244599355),(1711,4686004471161141469263),(1712,287229897581282183179411701764),(1716,19275956109533567250093589241644040236),(1717,130857387729111),(1718,3910998008641085620268),(1719,101553310987325458780332041),(1720,122406174390864111850373126),(1721,262472608100405034161413668908),(1724,3837206520499544596488),(1725,468400752277356551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x414081804b1851 0x19bc3868d5308d6 0x201407182068def 0xeac1f184f308d6) (w 0x1fc433783450dee 0x110422183c30ffe 0x1b645f187f90846 0x1fb406987ef057a)) (q (w 0x2366002864d0ae6 0x354c0158141136d 0x81c40284f30756 0xaf446c88a301c6) (w 0x1ffc3f8866f0fde 0x108c22084430786 0x34c36c8be30ff2 0x19342b980050fda))) (q (q (w 0x40c025871e840f 0x1c346a9846b020a 0xf0c33784f30756 0x110c1a28be30882) (w 0x1b66326842301a6 0xac0188b2b136d 0x271c103471f9aa6 0x81e00285730fda)) (q (w 0x8ac1d587550615 0x19dc2f68b168ae7 0x23f60be81be91b3 0xd224cec2df1a25) (w 0x11ca4dac7290eba 0x1c140ba49bb84aa 0xd840cc88fe82eb 0x16ec519892c942f)))) (q (q (q (w 0x28ae0918a2a9467 0xaca548c1b10b0d 0x2a6e3188683169a 0xb6013802d0389) (w 0x2a9e2da85b30c49 0x2b2e1ee83e50c01 0x1b4a58bc07f00c1 0x222a595c68d0582)) (q (w 0xae25a6c87714b6 0x1f045d74c298cf6 0x1f0448a4cab8246 0x90c39d4ce78246) (w 0x339c6144ced849a 0x340e1718d4e99f3 0x2f023a6c24b0e99 0x345e22084430786))) (q (q (w 0xb0e24982c30d1d 0x352a249c61d0d45 0x1a4c56c468f85b2 0x341e0258d069a43) (w 0x11ac02680470381 0x2bd4440404d9a0e 0x31d601d8c749a0f 0x58c1584d3d8ad2)) (q (w 0x1bb44134d4f82ca 0xbcc13f4d5b9066 0x356c6834d6382d6 0x139427584f310fe) (w 0x272e4e5832a9a0f 0x32126b2c6390ac1 0x63a6b3c6770bda 0x9543034d758baa))))) (q (q (q (q (w 0x35f62d185869aef 0x1e6a0fac12303e9 0x48c4ae479b8246 0x2526091894892bb) (w 0x252a48ac1231229 0x48c189494b8246 0x28a60918a288627 0x295251fc123147d)) (q (w 0x48c00a4a558246 0x6e091801a802b 0x2d7200fc123003d 0x48c5eb4b5d8246) (w 0x31ee0918c7a97af 0x31e25d7c123175d 0x48c20e4c798246 0x2c860918b20883b))) (q (q (w 0x69266ec12319b9 0x48c66041a58246 0x330657488948247 0xaba6bfc0150f45) (w 0x6640df4d8181e2 0x152e34e854a9b07 0x1e4234ec61d0d49 0x104c63c8015003e)) (q (w 0x104c56c4d858832 0x6c3cb4d878832 0x126c4c015003e 0x2aa41d54005836a) (w 0x36362d383909b17 0x363e3268423135d 0x11aa6c8c31915a1 0x6c6bf4d9386be)))) (q (q (q (w 0xd0441b4d7f803e 0x5400f8780906f 0x19ec67386e49b2b 0x2c065808c629b2f) (w 0x41c382804b08d5 0x108c0a780c31aa6 0x18741404d998cde 0x367615d82069b37)) (q (w 0x1cfa6cfc5a51891 0x206a6d0c2db05ce 0x3ac3c24da381ae 0x369e06988109b4b) (w 0x5ea6cdcd9b0d4d 0x87c4a54da9936a 0x5940b0829a9b57 0x36be17388fe9b5b))) (q (q (w 0x363a6ccc0d11b31 0x294c43c4db1897a 0xfa415881970352 0x19ec27b831907c6) (w 0x363c24784c7107a 0x143fc8d9d04da 0x38c5c84a539b62 0x2e9e48a8ba69b67)) (q (w 0x50408180e3119d 0x9b40668a5b1062 0x294e52982ad1b3a 0x33d26dac48f09ed) (w 0x36d46c74cf59b32 0x36d61568d549b33 0x3352529ca531b62 0x5041748853048e)))))) (q (q (q (q (q (w 0xf0c41e84f71a0e 0x108c6d88da70886 0x9e46c7848f0c9a 0xc3266ac2ad14a6) (w 0x1c840bd4d078456 0x1a9437a85530406 0x310413f861d0062 0x34c07380e51a82)) (q (w 0x20c26d8c0050c9a 0x36e628d8db799e6 0x1ec122c24510a5 0x43408f820102ae) (w 0xc437d87110e3a 0xba40a086c104fe 0x11ac07380e51b72 0x2f9c22184f707c6))) (q (q (w 0x123c337864d0846 0x294c06b8cd50a36 0x13de6c784c70992 0x335a529ca5b1005) (w 0x7d266ac665030e 0x20ca187c315061e 0x33d45fe4dbb89ee 0x36ac66a4bfd89d6)) (q (w 0x35442bd888b033a 0x31bc37c88930e5a 0x38c07380e50056 0x40c08483e307d2) (w 0x3340a08d990886 0x108c1368d9d098e 0x14402866f0c9a 0x2ff4156889d0fd6)))) (q (q (q (w 0x363c27b88551b76 0x804045807a99eb 0x434182811f064a 0x6a4388871d0572) (w 0xac44986fb0cfe 0x99c084827f0aea 0x50417482650c42 0x38c07380e51802)) (q (w 0x36641f183e908d6 0x207406984430786 0x108c6dd8bfd19ea 0x363c247866f0c9a) (w 0x13dc42a8005100a 0x80667b8526821b 0x802192cd9d100d 0x25ba100c10d097a))) (q (q (w 0xc44a244f78c9a 0x14a403188628e23 0x9940e3471d8212 0x25be20787a090c7) (w 0x1c142a782c30c49 0x144428c8ac68587 0xa0c62682c28a9f 0x182161c443050a)) (q (w 0x11b2042c1a3010a 0x5a42ab41a38422 0x33d62e98ac697fb 0x33de071826d119d) (w 0x249e0b28163124d 0x33de0868cf71439 0x15dc64c861903dd 0x176c0118361158a))))) (q (q (q (q (w 0x6a437587a3102a 0x233418c8197034e 0x119431e82750a16 0x39c0728d551a3e) (w 0x204433d8a1d01c6 0x19342118cf71012 0x81c100810d0cde 0x7bc6ce8db483df)) (q (w 0x9d43d141ef8402 0x33de1758db09933 0xb0c68fc0311a2d 0x233c1328d51850a) (w 0x108c221883d0cde 0x9941614d998c9a 0x72c2d48c2910ee 0x52c3d442c3907a))) (q (q (w 0xe5c03180790212 0x366422183410586 0xd7c18c882719ee 0x38c07380e508ca) (w 0x122c6d384f7143a 0x1934211845d0876 0x7bc13c810d0cde 0x80400287f9107a)) (q (w 0x110c6a884408403 0x36e44ef81ee8587 0x34c0f742018402 0x1cfc122806c8917) (w 0x1be438080fb0e16 0x9fc08480311a36 0x3004174814104ce 0x110422183c301ca)))) (q (q (q (w 0x2f9c002864d0916 0x108c3378465009e 0x4340f78201143a 0x80600d8d9483df) (w 0x2512122c1ef1065 0x50425a81090056 0x33422184410786 0x36741368c6f1126)) (q (w 0x19bc3268423103a 0x7bc42a8005100a 0x43450e80e701c6 0x1c4413f448b848a) (w 0x39c42a82e9096a 0x13dc1e1810d143a 0x122c06984430cde 0x193412281ef0846))) (q (q (w 0x32d41ed85f48e23 0x222c2c48315068a 0x31940d485a70572 0x99438888930cfe) (w 0x34c67b84430586 0x394232835f0916 0x108c50e80e301ce 0x2014086866f0c9a)) (q (w 0x9140f78855000a 0x7be1368c6e821b 0x1e3a122c94f0f2d 0xc5415780f101d6) (w 0x297c1c5894b0342 0x362a245c6610f82 0x15042ac8343068a 0x28405581ef1056))))))) (q (q (q (q (q (q (w 0x29f4414816901c2 0x108c21d8cd519ae 0x13cc278866f0c9a 0xd0e40f826d021a) (w 0x23443998c951589 0xb3c263874b0202 0x2ac07083110bba 0x724157882b01c6)) (q (w 0x252c10f81a1062a 0x1421d813d0686 0x19843e084f309e2 0x43440f848b04da) (w 0xd0e0d38d808623 0x1e3c05580ad0269 0x29f40bf830f0686 0x1c4613687c119ae))) (q (q (w 0x40408f808d1195 0x4dc2ee813f0216 0x8fc12e82310f42 0x38c05580e118fa) (w 0x6840e482af1056 0xb6417f894b061e 0x9b424583110e22 0x3343e088310cc2)) (q (w 0x43427282070876 0x4061928807055a 0x152c312856f0a85 0x1b3c5958d13058a) (w 0xcc42b9410b8d0a 0x19bc23286cf07ca 0xf943a5810b0846 0x110c23286cf0662)))) (q (q (q (w 0x284c16784c50966 0x19bc32684230d0a 0xb5c0fa410b821a 0x1e3c0d080ad026f) (w 0xc3c0918343055e 0x1f0466b8a7d02fe 0x2b6245866104da 0xbfc4a5830f1225)) (q (w 0x1f0450e80e3015a 0xc94066810b1062 0x4064038101040e 0x42e07580f10f31) (w 0xcb2091c33f0489 0x504691423183f2 0xf0c1d586f7048b 0x33416784430662))) (q (q (w 0x193408080050846 0xc4608684f309e2 0xc3a192c5e50da1 0x152e66b854382fe) (w 0x15be4a5822f0399 0x31222a5c94b0a95 0x93c5ad4573830e 0x1be40ba870b05da)) (q (w 0x19bc232804f0666 0xb3c1e182450846 0x4041888a1d019a 0x3942be8005021a) (w 0x32fa080c311143a 0x5d633f8c6513ea 0xa02122cbff0201 0x26a4193424f8406))))) (q (q (q (q (w 0xc462f28602859f 0x193436c871f1145 0x10f408080050cde 0x13cc27883c30756) (w 0x363c1228331021a 0xc418f827e8afb 0x39468d8d170212 0xcc432684230a4a)) (q (w 0x185c02783c3087a 0x1194080810d1802 0x15f450e84230cde 0x32345658cb48a4b) (w 0x20ac6328829068a 0xcc4080810d01ca 0x1934232804f06be 0x1b6650e84230cde))) (q (q (w 0x42437bc13f0f41 0x2b6a388c06300f2 0x16ec1f683ab044e 0x43436c892d06c2) (w 0x9141e1843d0662 0x15f4211866f08ca 0x4361228525096a 0x1db2122c17b0509)) (q (w 0x14960ce843d8e5e 0x404086842309ed 0x7bc4464101840e 0x6743bc857701d6) (w 0x1cf413587310046 0x16cc2d881df03c2 0x43640b87ff1092 0x78607280c313fd)))) (q (q (q (w 0xd944428c651119 0x5e42358af706be 0x434393800101ce 0x4363ff81dd0e7a) (w 0xd0c08681e11059 0x108c31286d1060a 0x16c42da866f0c9a 0x367400287ff0b66)) (q (w 0x2232086c101102e 0x16c40cb81a90aee 0xc6415841dd8b66 0x143ff866f03ba) (w 0x9b408688990cf6 0x43608088171b3a 0xae42ba867f1119 0xc144ff80e308c6))) (q (q (w 0x21ec52d88990da2 0x34c0ee82650b62 0x18944168bab112a 0x143ff85b30846) (w 0x16bc2da810d0cde 0x71a0f0c1010c9a 0x9ae081820781c6 0x784276851f1132)) (q (w 0x1ffc27b81dd04ca 0x19bc312800501a6 0x4342d984230b6a 0x2262086c1010c9a) (w 0x287436780e3038e 0x189413281dd021a 0x16d4337864d0846 0x4043ff85b30b62)))))) (q (q (q (q (q (w 0x27d42c24005800a 0x43607387008203 0x24520f0c2910add 0x60c4cb429182fe) (w 0x13de2ee8a008307 0x336a28fc5a718ad 0x26a4188456f8df6 0x1b660fc86028afb)) (q (w 0x7d228fc0710a3d 0xa6414a826f02fe 0x1c7e3298ce484df 0x180a393c5c719f5) (w 0x35fa39ec60707c2 0xb3a468c4d109b2 0x91c18842cf8612 0xe6c1f7837e928b))) (q (q (w 0x3204375494f872e 0xd542b249df8272 0x2a32500c5a90312 0x18cc2b34a138062) (w 0x27cc19d4a1d8c4e 0x3ac078879093e7 0x131425988fe94bf 0x2b2e0a5893c8967)) (q (w 0x5d456dc3150571 0x13944574b5b8352 0x30064fa896897ff 0x110a624c6190da5) (w 0x196c1428d170062 0x28862d48a2098af 0x2d6a637cd3702f5 0xd146744b5b8cfe)))) (q (q (q (w 0x31f621184430882 0x23aa5ddc2591775 0x347c13f4c8d8baa 0x9fa64ac65b151a) (w 0x18dc05d4cbf8052 0x39c1b289e28177 0x33961288cc493c7 0x161a482c9050505)) (q (w 0x38c5194ce986da 0x260a519c67308d2 0x1b8e34886e307fa 0x33bc0e2872f19d9) (w 0x33ee11c82ae99ef 0x345e4fe8693158d 0x247613f891d1015 0xc4a68fc4150729))) (q (q (w 0x260c18d894b191a 0x15846ba85668627 0x6342b34c8d8cba 0x16845db4d3786aa) (w 0xd046a58566976f 0x16843fe4d4b9216 0x35d62d088049aa3 0x21da6c0c5a10f71)) (q (w 0x17b42c24d8b8b36 0x36562d087ec9b1f 0x36661aa81891b3d 0x22fa6cec1010b0d) (w 0x4ce09c813309fe 0xfb26d3c06b0fd1 0xccc4614dab8c32 0x36c62d080049187))))) (q (q (q (q (w 0x2f064858d231781 0x34ca691c5951105 0xcec11d88a304ea 0x5d46cc867f06ea) (w 0x19744e18c6519c6 0x166c2ca88291056 0x1f04416881f01a6 0x1fbc403864d0cde)) (q (w 0x34ce36380050b42 0x19dc0fa81a51b1d 0x255e1a689569b1f 0x9dc3228437158e) (w 0x1e3c0c18c0b1b1e 0x288433b85451b32 0x1654414882b0cba 0x34cc41986910b36))) (q (q (w 0x16343e085a10fde 0xd045334277800a 0x1fbc414882b0ae6 0x19842d0859b0b2a) (w 0x1634326842304ee 0x164c5834277800a 0x1b3c18389f6886f 0x4f43f145738da6)) (q (w 0x1ccc3b784108b27 0x1f8e2f989aa8edf 0x1e6a533c4ff0401 0x52c0844b07861e) (w 0x139457a4d3380d6 0x36e62028aac9b6b 0x2ab26ddc54510f1 0x19c0834dbd8782)))) (q (q (q (w 0x370607287009b7f 0x27f26e1c26711fd 0x1b8c3f143cf879e 0x371616583008fc7) (w 0x313a1e7c3cf0d75 0x6b456d4dc79b7a 0x17540d1899695b7 0x265e1238da08347)) (q (w 0xa026a1c5df1a85 0x19fc56d428182d6 0x2e4253843895b7 0x9cc4af82d70173) (w 0x257e24389e8894f 0x29724f4c50d1795 0x120c68e4a5d84da 0x7be15d81ee9797))) (q (q (w 0x2372594c3c31651 0x19244b54d1d8cd6 0x26ee2d089ba92d7 0x2a0a69bc6651a6d) (w 0x19646264a83866a 0x1b0632d86c0989b 0x2e0266ec67b19b9 0xccc65a4b818cfa)) (q (w 0x346e1998d1a996b 0xb526abc6571aad 0x13ac68042d58caa 0x282e3288a0a9a03) (w 0x31725d5c6551755 0x2dfc1374c5d8caa 0x25766d6895c84df 0x25da63fc65518fd)))))))) (q (q (q (q (q (q (q (w 0xcc452749778cb6 0x33c61998cf0949f 0x3532393c5af0e4d 0x19c42dd4d4d8b5e) (w 0x350e2d88d428b77 0x2a6a6d6c6490d4d 0x195c57d4a9b8c7a 0x2b615d80ac95f7)) (q (w 0x2c2a0f0c28d03c1 0x19d45544b0b8cae 0x285e1998a169553 0x15ca6afc3df1abd) (w 0x12c68d45738ce2 0x16de17b85b69a37 0x357a245c2bb0915 0x359c63d4d5f8ce6))) (q (q (w 0x142c1894d679306 0x372620f83988627 0x11126e5c1631295 0x36f43024dcd8236) (w 0x18c431e82b89b7b 0x16241fa85f49b9f 0x6ac03080850732 0x3594361406186ea)) (q (w 0x129a042c4ab0682 0x252c18781f50d2a 0x151456d87b707eb 0x35962d1826d0cc2) (w 0x526e8c2050c05 0x29126e9c4190826 0x25fa522c5190bd6 0x41a6eac94b02fe)))) (q (q (q (w 0x91c3a04dd78296 0x252c1374dd984a2 0x376e07181ee84df 0x108c48580850881) (w 0x21632680050b1a 0x26ba6eec5a10ff1 0xcec2c349af8956 0x359415280eb01e2)) (q (w 0x35442a28d370cfe 0x117415e8bb70b2a 0x146c0858d0876 0x35c1748d4a9acb) (w 0x258a6a5c0050b1a 0x258e32e84ab0d66 0x3562625c4131895 0xef464e45518aa2))) (q (q (w 0x18cc32082b29ab3 0x19746a582769bbf 0x16546a88bb70a8a 0x352e0028d95000a) (w 0x8ec1af8db30f35 0x19fc0d6815f0b0e 0x36ce2a280050b1a 0xfd26f0c3750675)) (q (w 0x360421d845d1b66 0x352c3db865d1aca 0x2edc2ca8d510a8a 0x224a1fac0050b1a) (w 0x20526a5c88b0b22 0x21e26d9c8130b22 0xc1436a48f191e2 0x162432085db0572))))) (q (q (q (q (w 0x11a41af80e30b0e 0x378e276867f12aa 0x39c07282d91929 0x108c06988a3010a) (w 0x2f9c32e85490c9a 0x3c43c940858cde 0x9be330826e9bcb 0x14a468d83dd18f9)) (q (w 0x12e408489551646 0x242c081852701ca 0x19343378423029e 0x7d2461c4ed1186) (w 0x2b36330894b159a 0x39c07288630585 0x2f9c337810301c6 0x7bc530864d0846))) (q (q (w 0x298c08180e30352 0x3340a780051186 0xb0e1fa82770d36 0x1afa431c59b1a45) (w 0x3252461c6390c56 0x228c07380e505d2 0x108c2218331110a 0x32d263ec66f0c9a)) (q (w 0x154463e4c9589e6 0x108c13b80050886 0x18c45345518c9a 0x1624082823b172a) (w 0x38c52d8b9106be 0xaec13681ef15a2 0x110c1a0855114c2 0x163432684230352)))) (q (q (q (w 0x218c1618d8b07ea 0x363a161c0cd000a 0x1f622a8c64104e6 0x8ec0ba4c7d8b36) (w 0x99418782b882eb 0x38c62b867f0352 0x39c07288790baa 0x21ec2ca80851146)) (q (w 0xcc44e288110faa 0xfd400284231216 0x193433782c30a92 0x165440a4085819a) (w 0x231c0ba82b8938b 0x9fc14282d904ca 0xd042558d9f02d2 0x1974211890b0882))) (q (q (w 0x38c0d4867f19c6 0xfd4632835f1722 0x214066864d0586 0x1b1c64c8b5a82eb) (w 0x5d46aa8d9906ea 0x31941af8b9101c6 0xb0c32e83f50d36 0x2f02042c0850a36)) (q (w 0x228c07380e50282 0xf0c5f382c30a92 0x1934211866f0882 0x165444682771216) (w 0x1404289c5000a 0x1404289c501ae 0x68451d82b0810b 0x59c35a86b9159a)))))) (q (q (q (q (q (w 0x19742b38565143a 0xbfc15d826d030e 0x108c4cc80d799aa 0xb0c1fa858d0c9a) (w 0x2160668005010a 0xa120bac1711239 0x394081427784d2 0x9fc0bb81568587)) (q (w 0x119207dc65901f6 0x1d943a58c830922 0x1244073846887eb 0x1014248c74b07ea) (w 0x67e024819e8d6b 0x1224646803d1765 0x15142d18351127e 0x228e20b85348d73))) (q (q (w 0x247626984db0401 0x2c5a4ccc34b158d 0x13b43b94a3b80de 0xf4229477389ca) (w 0x2f061ad89b1162f 0x320e19681bd04fd 0x1b8254dc4ed1535 0x2744293822b1576)) (q (w 0x1754255860314d6 0x1afc20484050b7e 0x18f431780590d7a 0x38c3cd82b303ee) (w 0x40c4dd83050582 0x95419682d903e6 0x320a370c67f0b42 0x36d44024c9985d2)))) (q (q (q (w 0x22c2691c9d10a4e 0x277632f869113ba 0x2a6c35f82190d75 0x348c25589dd100a) (w 0x197c08180e3160e 0xaf437087b90fea 0x149a370c66f010a 0x168c0d14d238ee6)) (q (w 0x5d44148b070a8a 0xaf42d0810301c6 0x2a620d1c8070f82 0xa1438281bd08e6) (w 0x119431183350852 0x6f62948405196a 0x68a239c7051531 0x1fbc3708d230956))) (q (q (w 0x11ca370c1430dc2 0x14ac03480e509ce 0x225c08481030a4e 0x21441a886108e7) (w 0xacc45f81349a47 0x40c29380e309ca 0x64c2bf8c8c826b 0x2b6400a8b210dd6)) (q (w 0x2440498083043a 0x377c1578155129a 0x38c33f851b026a 0x24629384e50206) (w 0xc644198c5f1039 0x2443cd4093860a 0x136c26984ed0126 0x1abc3598d230a4e))))) (q (q (q (q (w 0x38c15e84ab0d6e 0x2fa430140918206 0xcac0de822b09d6 0x320c6d082470b42) (w 0x348c38287010c9e 0x20d4430880d1046 0x3940848069112e 0x2142b6866f0206)) (q (w 0x1e8c4058784826b 0x5940b182b482ab 0x202c1748828837b 0xb74683421d9882) (w 0x954196832b0c06 0x1be43a7821d100e 0x1b1c0aa8bef0012 0x16fc2ea86f1176e))) (q (q (w 0x201a0aac65f0a36 0x1b0c16c8c41045a 0x190c13a81b102aa 0xacc15782650c7a) (w 0x1bc20aac65f0cfe 0x24458381550632 0x1a444b86e10a36 0x6f409a80e50212)) (q (w 0x19fc15e810301c6 0xa0c18289bc8123 0x40c07182e90652 0x2443f687ef0c9e) (w 0xa12048c67f057a 0x28ea09accf704ce 0x32d20aac1b106ea 0x50c048421d87ca)))) (q (q (q (w 0x22941f28d2c8123 0x11a4233849b0852 0x19bc2768b27197a 0x16fc2fc8d0c8d5f) (w 0x9061208b648d6f 0x320c52d8da110ce 0x218442d88230e02 0x107c65146e1906a)) (q (w 0x22043da84d70912 0x135c64c88268f6b 0x253612a832a917f 0x1afc31e82b3060a) (w 0x68c64182d90cfe 0x1a4370865f117e 0x39407182bd010a 0x3ea0d1c10901ce))) (q (q (w 0x1fec5db894505d2 0x1fc45ed85bf0baa 0x26f652d88050ffe 0x864194892f11c5) (w 0x2c1c26b89bd05b2 0x68c3fa87ef0ff2 0x38c0de80e7010a 0x356a0d1c67f057a)) (q (w 0x1f41ec492f9932 0x13fc56385bf0696 0x20a429a8c4b1016 0x1ae420f81530b42) (w 0x32643d08b070912 0x6f449786c70de2 0x1b8445f867f057a 0x38c0358069010a))))))) (q (q (q (q (q (q (w 0x68c08480e701ca 0xca44cb832a80fb 0x2edc2ac41a38b5a 0xa430686b90ff6) (w 0x20140d187010056 0x1fe45838a5303ee 0x1fc43ff87f50fde 0x1a6c327810900fa)) (q (w 0x39c0728091010a 0x19fc15e80e3037a 0x1c042d6894c80fb 0x2c1c0fb810900d2) (w 0x205c40488071aaa 0x39c0de807d0fda 0x24434d80e301ca 0x1f6081867f057a))) (q (q (w 0x208a0dec59f1015 0x5bc677460d8282 0x5c435c88288dc3 0x209c41685a1026a) (w 0x244327860d0282 0x3f4042856d112e 0x3f603e8a4300fa 0x183209ac4891915)) (q (w 0x1394692460d810a 0x107c414853502e2 0x1e8426b84890d72 0x193c3068141104e) (w 0x1ac03e813d0122 0x1ba2306c0fd020a 0x139445684690842 0x135c244841f0a6a)))) (q (q (q (w 0x183440688110f3e 0x24407e810500d6 0x1f409e80850cde 0x2440a087ee8123) (w 0x20c09c407d80fa 0x168c49f40838a12 0xd5c2b440918a8a 0x115207ec65f0ba6)) (q (w 0x10bc4e08bef01be 0x32d2306c65f0d26 0x2a540e848ad8096 0x24be11781f4917f) (w 0x16144b48adb13e9 0x19fc35f88c30c7a 0x2fbc6f0494d8352 0x1904321827512d2))) (q (q (w 0x26f65ca8584932f 0xa0c59c83091b5d 0x188c30d8429114a 0x13b46f18b27197a) (w 0x149a51dc66f0c9e 0x71c2728265120a 0x28ec433869115ea 0x193c0a7810301c6)) (q (w 0x2184406885b1046 0xca2482c085106a 0x290e0a089ff1a6a 0x2c1e174828304ca) (w 0xcb4084823f1741 0x193c4a08de29643 0x19bc40388271066 0x6a433f8b069283))))) (q (q (q (q (w 0x25ec4a64b658c9e 0x53c40e89d10956 0x14642888d7e9743 0x23ac57a86bf07aa) (w 0x16b25d0cba10d22 0xca42488c8384a2 0x14a465e8405065a 0x19bc2b684ed13a2)) (q (w 0x9cc1354491829e 0x35fc26d89dd03ea 0x2bd446c85190a22 0x2e8416c8491103a) (w 0x20243de8811029e 0x6a44828b65102e 0x2a643e988c291b3 0x176c2f287410b0a))) (q (q (w 0x10a414286cf03fe 0x378c59586230c36 0x19fc419894109da 0x193c413882d103e) (w 0x1b8a3e9c8070cde 0x24e56381430126 0x23ac35f83d509a6 0x19fc3e986c70d22)) (q (w 0x24a3e9c827120a 0x24e36384d309b6 0x33e437280e317fd 0x99404989dd122a) (w 0xb644a082830d22 0x1f04413864f0fa6 0x19fc48288d9100e 0xcd451d40938352)))) (q (q (q (w 0x19bc2768b231bc6 0x1cc1ba87a28fa7 0x60c53087cb0f3e 0x9cc13a89691b1e) (w 0x1ef434881a90c82 0x6244d848d99022 0x23640e349058a8a 0x2d94408814f12f6)) (q (w 0x1f404981a90de2 0x16242b589a28127 0x229436783050bb6 0x19fc2768de30c36) (w 0x97c4b7805891b3 0x20a40e8859b047e 0xa146c781690306 0x71c132864104e6))) (q (q (w 0x40c08480e300c6 0x236441986910f82 0x50c33781a90c9e 0x9940a1826a9283) (w 0x20cc4a082d90506 0x201c413864f11b2 0x1f40d4866f0126 0x40c10388668127)) (q (w 0x216c411814f0fa6 0x24c317865f0e06 0x24e03e81a9010a 0x25a40b483f9117d) (w 0x994320856b050a 0xf1465b42078352 0x185c19285590aae 0x9ae30e862104f6)))))) (q (q (q (q (q (w 0x1b0c04f86391379 0x19fc0e882150426 0x161204fc25f0352 0x1dc19d42139802) (w 0x9d410389691436 0x81e33f81650c82 0x97e19f833b12d1 0x175c20e83d7012d)) (q (w 0xb5c36181130262 0x2540e840978d2a 0x25c0fa825d0102 0x59c0f58212812b) (w 0x318204bc1a90cfe 0x97c151830f0302 0x7d2098c0f101d6 0x290c59082730422))) (q (q (w 0x253416c8cd30282 0x135c3de81a90cfe 0x54c04f41eb94b6 0xc1418789c90f3e) (w 0x6a433f82b915b6 0x45204fca5b0f7a 0x14b4298813b0c1a 0x27d418a823d0266)) (q (w 0x9cc13a856b12d2 0x135c0d4867f0c82 0xb6404f411594b6 0x42403181151486) (w 0x19fc65781eb0282 0x2d9440684d70352 0x40453b409f810a 0xa14133826a8203)))) (q (q (q (w 0x18e4080411584fe 0x83c38881d08203 0x208c26b81a90d86 0x39c0ab4133810a) (w 0x18740318325020a 0xb64105828303a2 0x5a40bb81010266 0xc3c2cd81f7022a)) (q (w 0xae456d8829060a 0x207c0d4867f16b6 0x296c3e08207105a 0x1e82080c64f0cde) (w 0x135c3e0813f012a 0x1cc37b4095827a 0x34044564095812a 0x188c13488af08d6))) (q (q (w 0x241404a82d90506 0x1e3c03180230262 0x3c40758103020a 0x33cc103810101c6) (w 0x146c0d4856d14b6 0x193c04288230f82 0x1f404f88070cde 0x2c1c41140938126)) (q (w 0x24c323865f0e06 0x1f40d4867f010a 0x2566d080fa8127 0x43204fc31f01f5) (w 0x313418f810301ca 0x1f3c19541018506 0x290c18282dd05da 0x27fc07181410572))))) (q (q (q (q (w 0xb74176873e821b 0xca4641832c822b 0x1f42d380928263 0x24e015855880fb) (w 0x19dc376850b1acd 0x7646d041338d22 0x18209dc1a30262 0x1862d380f100e2)) (q (w 0x2b420d1c2670505 0x176c182858b0c82 0x119c24d88a506be 0xe6a0f5c67f08d2) (w 0x8c413f4207883e 0x1964666421185ce 0x8c62448c468427 0x8f64b4838308b1))) (q (q (w 0x9762108d9312d1 0xee400d801f0671 0x4ea135c35b06ae 0x32f43398b230d6a) (w 0x274429484ed029e 0x1f216bc14f09da 0x184423431f8196 0x1862d380970912)) (q (w 0xd4c22c8cbb04b9 0x122435c845a812f 0x1b1c05e806084bb 0x974030c085101a) (w 0x214406807d017a 0x19c10e425d863e 0x87608384670936 0x205c248811d13a1)))) (q (q (q (w 0x974408807d1012 0x36fa12ec31f100e 0x16b4551835781ce 0x954196811705da) (w 0x205c0a080610fda 0x1b1c03e86f11012 0x18612e831f100e 0x45e09882551395)) (q (w 0xcb4194830716c5 0xd6e52d87ea84bb 0x274a099c4d70265 0x8f44cb441d8456) (w 0x169c0e386410c86 0xd7c507423d8352 0x3c404b87a28923 0x169c11e80e301d6))) (q (q (w 0x31a204bc66f0f7a 0x1394301823d8bb6 0x47436185270b7e 0x365412a832d05b2) (w 0x1a4405e80970fda 0x20440a1880700fa 0x20343de87030266 0xc7c030881d010a)) (q (w 0x17ac28c8c68812f 0x25c26984db1afe 0x20743488085101a 0x35fa030c061063e) (w 0x180a04bc4d309b6 0x11a208ec6cd1a9a 0x126e278831f8852 0x35da296c25518a9))))))))) (q (q (q (q (q (q (q (q (w 0x1aec29e85bf0806 0x183650484648a63 0x95412c81550f39 0x95412c879c8c2f) (w 0x229430686d48c5f 0xf2c1f9801a8c1b 0x5c44ed8a728797 0x210c05e8a748c8f)) (q (w 0x9fa0bac65f02ea 0x1ad60b8884302ba 0x114235cc0d51899 0x1bde32f84d3085e) (w 0x1c4619e80df16b1 0x1f3e210861f1429 0x262226c44d0ad1 0x10bc322409980c6))) (q (q (w 0x1f4e0b281670772 0xc6e348831b18f5 0x22c44fe83d308a5 0x20fa421c6910cbe) (w 0x18ec228483f8682 0x22b609e89a6914b 0x22fe26984db198d 0x33ca4a0c3430f1d)) (q (w 0xdec2c5494d8d8e 0xd1a0d7c5ef035e 0x104c299437b8ebe 0x1b9a4b4c4890bdf) (w 0x25be6698dc50be6 0x14ca4cbc0ab01bd 0x210a4d1c4890832 0x1a4432f86bf051a)))) (q (q (q (w 0x157431d8c6a9087 0x135c32f8bdb0d7e 0x31b42838cf48abb 0x26f61dc833c8a0f) (w 0x10023f1ccd30fc5 0x3240814087810e 0x2acc3a589d88803 0x276630f89549397)) (q (w 0x149a4edc1150659 0x6dc5624a099b6a 0x5620dbc64b086e 0x32f44e581598cde) (w 0xb0c6b844378a52 0x2d8c4ed49cb9546 0x876073821c93b7 0x272c003800113f2))) (q (q (w 0x20a2507cb2713b6 0x16fc5db82d90c8e 0x191e53587ef100e 0x67e0e2819f037d) (w 0x222c40281751039 0xfb403087fc9477 0x29d60308a589487 0x5d616c81751051)) (q (w 0x13b43678a4314ea 0x1aec31d86831476 0x19bc32f86471162 0x20aa323cbb705b2) (w 0x176c2f68603036e 0x20cc45885bf1956 0x29d641487c1159a 0x6de5e185dd036d))))) (q (q (q (q (w 0xa345df842108b1 0x9b456d81c901c6 0x29de0db882b09da 0x197c2df85d707a6) (w 0x29d441487c1159a 0x2c865db82ff0fde 0x14a42fc834b14ed 0x1b3c563814309da)) (q (w 0x2c8435d86830d26 0x1fbc5668a7509da 0x191c17f88290f82 0x191e5db866f0cbe) (w 0x201a521c4ed1485 0xb6451d8a4302ea 0x1a44341863b176e 0x5d632f83ad13fa))) (q (q (w 0xd0445489d90aa9 0x17f43b68a770ec6 0x32f42948ab30bf2 0x13b4325882d103e) (w 0x13b436783ed0286 0x1f043f78833159a 0x1a440ba82ff1052 0xeb41ed89fd0d06)) (q (w 0x2edc337865f0c8e 0x12ac3b989a082eb 0x314382417582ea 0x100c56787a08c8f) (w 0x149c291813d028e 0x134c1078ac71b6a 0xf542eb821b0956 0x20cc34888eb0d7e)))) (q (q (q (w 0x5cc58841478cbe 0x255430f85570aaa 0x1db43ad87631152 0x14a465e8ab30bfa) (w 0x50c32581b709da 0x16fc34186cf19a2 0x197c042846d0d7e 0x20a4416881f09da)) (q (w 0x51c2768c390cde 0x51e5db81750fde 0x150407d8cfd0aa9 0x1843fe88c106ca) (w 0x1ffc3f685ff0bfa 0x19bc04287f10ff6 0x29ac194832d0446 0x5d65db8529197a))) (q (q (w 0x1a44272867b0dc9 0xcb412a880502ea 0x71a0bac329060a 0x20457c809b025e) (w 0xf5c1368baf15ea 0x18bc34888b113fa 0x197c3dc88051296 0x95420182ff047e)) (q (w 0xb640ba832d0a52 0x2bd4402409b828e 0x26c097c4e504aa 0x52416c8147065a) (w 0x4bc293409b828e 0x12ac0a482d9065a 0x1d2a04dc1470136 0xcb409885fd12a2)))))) (q (q (q (q (q (w 0x14a465e8159025f 0x13b43378b23181e 0x51c16c809b0292 0x247428c8af48137) (w 0x197c0bac6910d7e 0x10a4027895487af 0x1abc2d688ff07ea 0x342c0d681f503ee)) (q (w 0xfb418285db0ffa 0x1a0c34a86d30d9e 0x1afc46189450c7a 0x32f425586b702b2) (w 0x1fc433785270a52 0xfd659387ff0f72 0xf5c40289bf0292 0xf5e5db865f08ba))) (q (q (w 0x8ac258874b0229 0x16fc348860310aa 0x12ac202846d0d7e 0x197c2938529197a) (w 0x954195832d1376 0x8ac3a589da8d5f 0x35dc30188550812 0x11b435f85bf0d22)) (q (w 0x1ade12a89bb0cbe 0x27fa3b9caf51039 0x18f414e80bd1aa6 0x5a40b985bf0d7a) (w 0x89c11581bf0c06 0x192c55d8a9911fe 0x14b43b982550cbe 0x139427584e70812)))) (q (q (q (w 0x8ac30147739376 0x26fe55688ff12ab 0x1a6c17687731082 0x13ac16082551376) (w 0x12ac295840909ce 0x1abc27584e70d6e 0x954196832b0582 0x1abe0a483d7176e)) (q (w 0x32f408b8ab30e95 0x303c21b83d6822f 0x13b4593866f1646 0x51c04d81490d5e) (w 0xccc19a84648137 0x174c2a78d96828f 0x20cc34889dd1162 0x282441943d78136))) (q (q (w 0xf5e0a183d70956 0x24b41f682c90615 0x153e3418b36886f 0x1abe1f6861b1465) (w 0x9e403082bd1056 0x168c46c46b78b42 0x1d5421b882b035a 0x2acc4a58a99043e)) (q (w 0x19bc29486b7100e 0x20b43e0881f09da 0x26c1eb87ef0286 0x2f403e87fc8d6f) (w 0x18ec34188b307da 0x9e429384ab0d7e 0x1afa03ec4ed0cbe 0x6a3b9c65f114a))))) (q (q (q (q (w 0x168c60448a5835e 0x1b3c563882b0bb6 0x18c4341869307da 0x11b435f88c30ba6) (w 0x197c0a185270956 0xf5c35b84ed0cde 0x19ec3f143d78136 0xb640308329060a)) (q (w 0x32ec07e82008d6f 0xa3414585110956 0x28a429386e31306 0x1adc19483050cf6) (w 0x36d43dc82d906a2 0x3f61eb809b100a 0x9442dd83071989 0x177419489e3048e))) (q (q (w 0x1fb416b832d0b2a 0x8b427687ff0fe2 0x2acc1288d7285af 0x87c1968b270a52) (w 0x3f427682d71296 0x8b43f887b90ffe 0xf5c0a482d907ae 0x197c0ba880481fb)) (q (w 0x180c3eb852682eb 0x23ac35f85bf0956 0x197c2af42d78d22 0x139c20489be8abf) (w 0x12ac293852b09d6 0x1f5e0f187508d6f 0x180c3f1c22b16d1 0xbb435b846d0b7e)))) (q (q (q (w 0xb044dd85490d36 0xc1416b822d10aa 0x52432f82550656 0x3f41eb809b02ea) (w 0x1514605891c82eb 0x16543488d510d7e 0x5d42c685a11aea 0x5d607e809b0cbe)) (q (w 0x524276865f07e9 0x2f340d7820085af 0x157c56686310d26 0x15143dc865f0d7e) (w 0x13b403e87ed16f6 0x1584048821512ae 0x5241a8865f0a8a 0xb5c2c685951aa2))) (q (q (w 0x14a4202811680fb 0x19bc2768b23181e 0x3f40ba807d0292 0x275203ec09b07ae) (w 0x95469d409b84aa 0xfb42a78bc281fb 0x3540cd870482eb 0x5ac6b181bf018a)) (q (w 0x18141e083ab155a 0x3162ee8bc312a2 0x21e206ac09b0ff1 0x354413419b80c2) (w 0x66a06ac07d05b2 0x2b3c3d440c5818a 0x1b8a16bc13d028a 0xb5c19583050cf6))))))) (q (q (q (q (q (q (w 0x209c12a8d770806 0x1fe42eb820f0436 0x23ac1ea85bf1bba 0x197c34886bf117e) (w 0x2eba10dc07d01aa 0x9543ea86030bb6 0x1fe410d88270baa 0x220447585bf1bba)) (q (w 0x86e03e80d50cbe 0x1e640d78bc310f1 0x36c06e8acd198e 0x17542e986310d26) (w 0x1afc461855f0b7e 0x6be3ea865f08da 0x283a16bc07d104d 0x180c0a0832b0d9a))) (q (q (w 0x20f423685bf128a 0x95410d80d510f6 0x21dc6ee87f905ae 0x13c408e43d780fa) (w 0xcb41958a0f05ba 0x22fc1ed81410482 0x21ec41e887707ae 0xb5c12a821b1bba)) (q (w 0x66a08ec07d0ff2 0x95410d85bf1786 0x1f413c87f905ae 0x22fc1ed80c48337) (w 0x1a6c13c819b08da 0x3546ee887b107a 0x1fe416b82550436 0x31608e854900fa)))) (q (q (q (w 0x272c00380010439 0x180c5e181150d9a 0x5041958241065a 0x95443d883d0b7e) (w 0xc3c0858936800f 0x11340b4818b031a 0x1af431886390c7a 0x31440881af000e)) (q (w 0x3546ee87d50cbe 0x1fe416b82550436 0x1d42003c11d00fa 0x89c21b819d0e62) (w 0x24cc562892d06ca 0x1074361407d8bba 0x7cc062c2d9022a 0x42206ac149065a))) (q (q (w 0x156a064c0c90e32 0x22ec06481791622 0x1cfc19482c5058e 0x91c12885ff022a) (w 0x1db4395875b01aa 0x12c42028a990e96 0x21465e85270a52 0x52432587ff0fe2)) (q (w 0x1d2c2048058823b 0x52419680d505b2 0x99407189088337 0x32c45d82bd13fe) (w 0xca4182864b04f2 0x1f3c23541af8292 0x41c05e8b190096 0x3246a9817913fe))))) (q (q (q (q (w 0xeac47f8725058e 0x13ac0a484c119b6 0xb1c01c417989ce 0x2a6447f87150073) (w 0x6bc0bc852b0812 0x192c3ff87f10652 0x139c27581490cde 0x149c255811c835f)) (q (w 0x4540d7411d8292 0x1f2c0cd824704a2 0x24043f884eb0e96 0x1a4408e84e70292) (w 0x197c28d80070de2 0x17ac3fe41af8ffe 0x8ac11389f118d2 0x1ffc19681f3022a))) (q (q (w 0xe4194421b8292 0x91c12888ff022a 0x6bc255891d0436 0x139c3a583ab0e2a) (w 0x240408e84e509d6 0x1bc45db86910f96 0x146c003865f0292 0x19bc3fd87ff0fe2)) (q (w 0x46413f411d8fde 0x6b464f41198236 0x86e0348d52835f 0x87620484c10a45) (w 0x40c08380671631 0x101454c8aa11aa6 0x50c29385290962 0x19bc0a3821d105a)))) (q (q (q (w 0xb5e03489b6843b 0x41c05f80670e09 0xeac5508d530206 0x207c41681431202) (w 0xfd627584e707af 0xd84460421d843a 0x564294441d8bbe 0x87610e811c82b3)) (q (w 0x312226cb231131 0x1014116832b0e96 0x14a425584b104aa 0x167c0a38cbd0a4e) (w 0x31633789bb0292 0x354c382842b08d5 0x5cc45480670983 0x8ac0df81c3158a))) (q (q (w 0xeac47f8763044e 0xcac27384eb19b6 0x19bc11682dd05da 0x5ce0a482550b3e) (w 0x136c42285eb182d 0x17e436188c109a6 0xccc6018c690b7e 0x8b416c805902e6)) (q (w 0x26ec0a4859f04aa 0x1a4406284e50cde 0x52437889010cbe 0x47410e851b000e) (w 0x5662768158818b 0x5ce25584b10335 0x5cc29384e7137d 0xbb416e8059080a)))))) (q (q (q (q (q (w 0x524116832b05b2 0x2104442865f0d36 0x146c00386f10d22 0x47410e80c504aa) (w 0xf242de40c5976e 0x2edc06284091aee 0x10da062c11d043a 0x4762dd892d044e)) (q (w 0x101429384b107ad 0x2aa465a419b8a52 0x40c08380bf00ce 0x8765508d5308d6) (w 0xe520cdc3f50335 0x2442d181691592 0x66c3f743d786a2 0x106c20a82008337))) (q (q (w 0x10de2d1856087eb 0x149a0cdc1430335 0x25522a7c4e70962 0xb743a0855f955a) (w 0x2a64202832b05da 0x32f42948255045a 0xbb42af81148c7b 0x119c0258b188abf)) (q (w 0x3246a989ff020e 0x45447f8c11058e 0x1d2c06a824704a2 0x24042a787ff1532) (w 0x149c255866f028e 0x18f2064c529080a 0x1a6c0a380c91376 0x32b2064c54f0cde)))) (q (q (q (w 0x1fc4348869b047a 0xe460840d59202 0x91c128811511fe 0x24043a3870f0e96) (w 0xcb42af81f28073 0x1d2c06a851d0072 0x240434d87f10ffe 0x35627286910f96)) (q (w 0x15d45dc83d71089 0x9b407185db038e 0xcdc404846b18d2 0x100c4df8333066a) (w 0xb6417682dd00b2 0x954116852d0656 0x139427580d51376 0x240437886910192))) (q (q (w 0x19bc32f869b0a9e 0x3142a4851b000e 0x1660cd81490336 0x32632282891165) (w 0x10c4217801b0679 0x302c69b86b30192 0x24403089570ac2 0xd4434885450cee)) (q (w 0x197c2ca86f11aa2 0x1634062851b000e 0x2a6202cc0591b02 0x31629485270962) (w 0x180206ac5dd12a1 0x191a0cdc5af0b62 0x12c458c4289819e 0x149c65e846707ba))))) (q (q (q (q (w 0x102c42542c78a52 0x1c2c03682c719b6 0x9c05f86fb0df2 0x15c45d28c28858f) (w 0xd441ca43d7832e 0x2e9c4a5440b8b52 0x19ec13682bb05fe 0x187c22f85748a5b)) (q (w 0x15c606787088abf 0x2efc08181070856 0x119c1b2866f028e 0xf5c6a185768c7b) (w 0x1874310826705e6 0x1c24014828504fe 0xbce06584b10212 0x39c07181b508c2))) (q (q (w 0x10f21ebc31901ca 0x10a42ba8b010b62 0x18f41eb84650c3e 0x149c65e8405081e) (w 0x19bc32781470a52 0xf5e4038059036a 0x17743a789510e91 0x101441984b1823a)) (q (w 0x51c2268529197a 0x18441583d70cde 0x191e45e846487af 0x19bc230831905e5) (w 0x1f2c3278059036a 0x39c071865f0d22 0x32f40a3864701ca 0x149c32f87cb0c7a)))) (q (q (q (w 0x1a443378059036a 0x12c16342f387ae 0x51c083810308ce 0x1cd40ce8ac4858f) (w 0x5cc06285fd048e 0x204c29484050a4e 0xb1c0738691028e 0x5ce33781b5102e)) (q (w 0x187c214843d1601 0x5cc205835f08ca 0x10143cf8079058e 0x1a4417988170f96) (w 0x51c02c81b50cbe 0x14a42018cbd0cde 0x5dc049417387ae 0x1d543e44093936e))) (q (q (w 0x17f41238c111882 0x214c17480cb018a 0x1134179c1470a52 0xc740ba440b8cde) (w 0x564097892d0de2 0x5cc226840b103a 0x19bc0a3851b0cbe 0x149c2558cbd0a52)) (q (w 0x19bc179412f87ae 0x4bc40a888d07ae 0x1fcc580412f80c2 0x4242318d530052) (w 0xeac39780cb0206 0x193c27384eb19b6 0x1a4463441738cde 0x5ce480817285e7)))))))) (q (q (q (q (q (q (w 0x5cc19983370ae9 0x6d417985db105a 0xbce33784e500b2 0x21541ebc89902e5) (w 0x6d440382f309da 0x4ba179c12f00b2 0x5ce02c81b502e6 0x9a408385710205)) (q (w 0x15d4553846306ca 0x5cc2d885b30abe 0x19bc32f86910f96 0xbcc0978059036a) (w 0x1640da83d70c9e 0x28da0b9c12f09da 0x19ec18c85750d22 0xcce199833710aa))) (q (q (w 0x45432581791821 0x944123874b195a 0x14ac46584ab1202 0x5e627384eb0cde) (w 0xbb42e885411031 0x7cc1968603022a 0x1d1c3c4874b0072 0x1f2c0bc851d0812)) (q (w 0xc6434886eb0bb6 0x5cc40e88170cf6 0x197c34d82f30666 0x139402c81b50cde) (w 0x4bc27384eb09da 0x91c6e18c4082e7 0xba4065890104a2 0xe442941798c0a)))) (q (q (q (w 0x176c3e581790a3a 0xc64348882b0dd6 0x205442288930cf6 0x13ac2738173111a) (w 0x18409784e509da 0x375451f40398cbe 0x19ec15d8235124e 0x6d433782c701c6)) (q (w 0x4be32f80590072 0x9b4158829112fd 0x774296867b0576 0x19bc32f812f0fc2) (w 0xb1a097c03900b2 0x1abc41941738cde 0xe402c82bb025e 0x244c6e582ae82f3))) (q (q (w 0xaec16c8c11060a 0x28ac37886be8523 0xa444bf8b7f02fe 0xb1e28d865f0576) (w 0x149c0b984ab01c6 0x19bc0978179089a 0x4be01c8059036a 0x122c18c80db1281)) (q (w 0x5e641982bb14ba 0x15540b48341122d 0x197c36185bf1612 0x24fa179c5410c96) (w 0xc146a743338b52 0x19ec16c852d1822 0x25ec52a43d78576 0x25fc5bf80bd02fe))))) (q (q (q (q (w 0xaec13683d70716 0x13b40bc865f07af 0x102e02c8039025e 0xd0a21ec0eb1bc9) (w 0x5fc1d98461861e 0xe2c4bf8ad901b6 0xb1c14884d309b6 0x1fac15d8a5d087a)) (q (w 0x4bc27681790816 0x4be01c80590cbe 0xb1e014802b0ab5 0x2b42205c1eb1065) (w 0x20ac4e1817f19ce 0xaec0da852d12fe 0x20aa2afc7c104da 0x38c2054571825e))) (q (q (w 0x157c2b881ef0352 0xaec097866f0cbe 0x1afa205c03900b2 0x7bc14888931536) (w 0x1bc4226817301c6 0x102c29384ab07ae 0x6d428d866f0cbe 0x16401c82bb025e)) (q (w 0x224c21e81ee82e7 0x5cc276817907ae 0xe402c865f14ba 0x20a201cc143025e) (w 0xcf2097c82b0b22 0x32c5834173802a 0xa461a18da482f3 0x6840d38b3b04dd)))) (q (q (q (w 0x20aa1ebca5d0576 0x38c5fc440b8b2a 0x1bd442486fe8abf 0x9a4073817b0e42) (w 0x84413f822304ce 0xcb419482830206 0x15c632782e90196 0x15c431eccbf0211)) (q (w 0x53c2b8c2e90196 0xd4406b89c50816 0x1640da88630b36 0x20a206bc0390b1a) (w 0x8bc4a5440b8b36 0x150c15d8cd7039e 0x18415d826d15a2 0xe42c6865f18fa))) (q (q (w 0xe602c80d70352 0x8be048818700c1 0xe602c80d70072 0x2d8c55182c30e01) (w 0x504194832d060e 0x5a431d8a1480b3 0x192c32f8ae305e6 0x1c0408a40d78a82)) (q (w 0xbce34d8a528587 0x664346824d0fad 0x16ec1f68175023a 0x14c416c893a823b) (w 0x150e12a8691118e 0x14f42988b491a41 0x14f626b865f1326 0x191e3fd89331009)))))) (q (q (q (q (w 0x71235bcd5d142d 0x80c208832d011e 0x1d245568775040a 0x2f0c62783c11abe) (w 0x23e2ee825512a2 0x197c4498d3b118d 0x104237ac25509ae 0x1d242d687751392)) (q (w 0x18142e285c30e96 0xd2c533470b8c06 0x54c1c885351896 0x2544385862f083e) (w 0x201432385dd06be 0x16ac3fd841d05e6 0x135c3ff87f10cde 0x165401c87f90912))) (q (q (w 0xc6c4f742f38fde 0x1a3c3f6431b8dda 0x18ec50285690d86 0x312a323c0bd0c7e) (w 0x2f0c100862f02a6 0x201432385bf0ba6 0x2cc411886f70636 0x12243f782f306a2)) (q (w 0x197c3fc87b909ae 0x188440c42f38072 0x2d5c1628d3e8637 0x170c50b84b10d1a) (w 0x24cc4f889510b8a 0x192c6ad85dd036e 0x191e337841d0a82 0x1cfc5518c730e01)))) (q (q (q (w 0xcac16e82ed1032 0x9545a28141065a 0x21dc2a089f90c8e 0x1c43d883d0cde) (w 0x1a362ca82f30072 0x80c3ba8d6f0389 0xf046af8aad0e92 0x17744a88bc30c0a)) (q (w 0x1c3e01c88268d1f 0x95438ac14110a5 0x5f462c89ca8e33 0x178408a873b0e4a) (w 0x1b0c2df86030e43 0xcb416c82dd05da 0x21ec41e81411542 0x1c6434882550a92))) (w 0x1c32f870f0de2 0x398c5950072 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(3,9445872499604613038167),(4,1777731),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(18,1026920227353051177),(22,468400752277233669),(26,8560262142083107954821),(28,139102515896407),(38,35667148993257142550298631),(44,2576128489248662484062457617760260),(48,139103724535895),(57,8560068465856640852101),(62,38387195256958905714475048),(65,8301967182756507205777),(66,16979255381),(67,8781650092566125265031),(68,113260906021007),(71,172884047579964346284202369905200823017513),(72,127008962683044),(73,35062686146509019644428293),(74,8194355953691415560143200380420102),(75,9335047913926496256052),(76,7674638247921714298889),(77,4362567721),(79,17614319630947836689455665590504161286),(81,3099395315890183536646),(86,9334899277544123711552),(92,117661972979867),(93,9113637413006729183379),(98,15053020599040118112288),(100,41543364945225077852526003675423219877),(106,69825901322327),(107,5131994387723394870063231929213029),(125,2150185501824687082370019671310342),(126,12684107817),(128,67294520296215574167010830365627924500),(133,123155436830816),(134,122110584380893811995844628),(138,1819512527936528430),(139,2576128492272010109317253591015456),(140,51130847756321),(142,348491185511860359846575282611592068857897),(145,7305671841799350550630),(146,1108007568553975958),(148,4686004476659773259838),(150,7674638251220450508936),(151,126459138875456),(152,14905541226988472598560),(153,77078356151939224693285026),(154,9445746396616023343249),(155,619027450555899340452879679642),(157,14905541226988472541216),(163,64877494984771),(170,127003660525703),(171,19275956037725488262696618093675855876),(172,572010484829118496),(173,631424986976139899957829845014),(174,990910679572062229),(175,1071984270167023791),(185,65894242622850079749456006),(186,633901773675207295757835812912),(188,1107976775583408181),(189,10773348923201055662084),(190,10773348927599370608644),(193,9335097462319832473769),(199,810742502202318980),(200,68010194880076613185478804),(201,1026919682362613892),(202,1026919682631049348),(205,7181500496),(206,1324083581899038726),(207,88859885123836129285840932),(209,522450546083667988),(210,1040433780048076967),(215,1148545463832068271),(217,1035923583082487942),(219,572016533216993321),(222,486444288650321940),(227,140199679279254),(228,127005942497455),(234,1040432680804884615),(237,9371914346387263750270),(238,761200154166255720),(240,5131922579947303091869184766943368),(241,1806001728584532012),(245,571983914862439014447174049814),(247,127005741097110),(249,53330676531248),(250,102266259734690),(256,981897982156013608),(259,8560302678877800636552),(264,292763115857379348),(265,454892702778335252),(269,15089828501748629823497),(270,1012670618657222503308426813472),(278,35738154770464),(279,9335092958719332655191),(280,1031448024491663508),(282,1107986675551035542),(283,76171329507118304313360532),(286,140204511576175),(288,571992889958408224),(290,5922750836580503042458089861316612),(295,4280135550448905371693),(302,122106193731489567527477280),(303,70126220694607953212260484),(304,53330676514857),(305,105015240130704),(309,1031444175731146949),(311,76471347307691621823561876),(315,522446696249196563),(319,32988905898004),(320,4279914870218672152617),(323,3318039),(324,1842008535035191302),(328,68915782309537122891104356),(329,1108003719927611487),(330,846777897163456660),(335,6161744005855139651654),(342,8389320789),(343,104465954029718),(347,46732801212438),(353,262463238002875734109483745284),(355,4280131071041754701829),(359,4686022498752313917487),(361,9076897086833086128283),(362,68727664451629),(363,29139809861637),(377,76473044552258288213483560),(381,118211795656837),(391,12819202210),(392,572016533283668015),(393,5192928284428498160184473542893730),(397,4353900032385777819695),(399,531476439183843350),(401,53332018872340),(402,572024230804701231),(407,80273342496835),(409,1031448573777354916),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(417,104465954054279),(419,1459212463857246212),(420,1459221259950268420),(427,47831507533831),(429,139103321743486),(430,70126110225840185393381574),(435,1468220762757849094),(436,1468229558850871302),(444,8191327264457945694343),(445,1837514832556367876),(447,1035945575865442438),(450,74357535088955371967389858),(453,1098981675319500948),(469,15053020595190753755202),(471,923326993851793540),(473,932334193106534532),(475,986377388634980484),(476,119860593524899),(479,4612235521360984342605),(485,1076480171736342663),(487,77380587633871626778149073),(491,626466576509248672814679212132),(499,38387453479846891496267846),(501,968383332164452484),(502,69827176489054),(506,981899629007347752),(512,2147663877),(517,15301681216),(526,4353900032388328251471),(539,9003074084491283415236),(540,981902380739747986),(542,139648111247486),(546,50583239688212),(549,1148536666665402575),(550,139645896450142),(553,990910679573102740),(557,77380587534781988810170516),(560,828756900778885255),(563,51682885550102),(566,1153060608667254972),(569,262472608174219032052875132948),(572,999917878962077846),(575,123709488226454),(581,1139510222869659712),(584,950368930701697046),(585,563013732344234035),(589,572022029969711126),(595,5071206585475893846513996392792251),(600,21103644626026188039006791281884545088),(601,2535563671855448907461402672087084),(608,123617018879048883485327364),(623,138553499295956),(625,53332622876737),(635,4686027002354558885958),(636,311992929939422362203222278210),(643,631425893043256783779164495936),(655,1040432680335081607),(658,2150158270771006118235230095859718),(662,9408978992213592973474),(664,348491185633614268213259946050186310590505),(668,9445746397716004733073),(670,348491351847913925696864625077246025539625),(673,42540468506037651764304587798218285097),(675,15436906723),(677,76473560962020311869759650),(678,302093037177446991626880040997),(679,53332421566496),(680,77077581330112742876848290),(686,633901773269419512416526049468),(687,10134233141),(690,1062977070777794724),(693,1071984270166614182),(695,2150175607069896720337864199553028),(696,3689740663647176556576),(697,2576168108166656024956687278940204),(702,4686022498755199959087),(708,1071984270166769830),(713,105014165512252),(726,14905541226988472623148),(731,8389304373),(732,4538430527368699109414),(733,572014334193680422),(734,53332488618049),(742,563007134804615245),(743,563007134804353069),(744,13429788191944442740780),(747,130307430383788),(748,138554371571884),(759,9445746397716005191887),(760,139654017630414),(761,131407076245678),(762,139654017433774),(772,563003284097843253),(774,4990044759106894469259077324824638),(775,68725651431484),(779,8523152449263643402289),(791,92368640942129),(798,270245116848013317),(803,349852312180284379053644633146714732625961),(820,981901280825409620),(838,626467181525754481313852481623),(839,172884047579964346284202369905200822878249),(844,1144052860663316666),(846,563013732343971891),(855,6788973833459308675159),(858,544758907138607916221928480809),(859,11601985140022611025475217706398609060122295869479),(860,55528894382085),(864,46733271195701),(866,9408812373322977894598),(874,69826371108926),(875,127008492937429),(876,495455339618344997),(880,727940178934488086356751859717),(881,9445881522749001294014),(883,1153061708313116862),(884,1139529467276443853),(890,626467181415024429442508791849),(891,1139531116745236676),(892,1769950938648330244),(893,1787965337157812228),(894,4612100396326377136148),(895,1751958533056086060),(896,1823994134176776196),(897,139104663273524),(898,1842008532686258180),(899,7748447747163028619411),(900,19948751844240868136501252),(901,172881721430971722076814277456395502100528),(902,3350793),(903,1139533865321947200),(904,604180029024648476529643274372),(905,3318029),(906,4362510384),(907,3173137230899041058820),(908,4362510377),(909,3350807),(910,65289300052602024003633172),(911,563003285440184340),(912,680507348262225143030279587483249787629468893162768695300),(913,3219749),(914,3252517),(915,37782953658532082238308398),(917,3350821),(919,3252519),(920,5132016673969828746595310880088105),(922,3350823),(923,1769972931565568044),(924,1787960941393371154),(925,1783483730447679532),(926,59380607868976),(927,1819512527466643500),(928,1842030525603495980),(931,14352044320389790793794),(932,14499618272979467206722),(933,14942340130748496445506),(934,35737148137504),(939,105011884302439),(940,563003284902903825),(941,3252549),(942,3318085),(945,3252551),(946,3318087),(948,224307217989731),(949,468418345939894319),(950,14610298737421724516418),(951,10884011393588319059984),(952,563017031416119361),(953,77380587498748243787415740),(955,436899746557763616),(956,80273342496875),(959,76771438557433324471173196),(960,756685010740740136),(962,1026900988382969956),(963,954843394345042004),(965,1643868844672458756),(967,80273342496832),(968,1134987379439861884),(969,1143994578694602878),(970,963850593599782998),(971,1035908187637710950),(972,1008886589873487968),(973,1040435979876663446),(977,810728206269186100),(984,8389402718),(986,77380624540853523803013136),(987,9335097462319832539309),(989,53330676514864),(991,125908511531156),(993,42374132388109498713428382061674905670),(994,69825901404198),(997,76473782561597640269111313),(1001,75566940622994009411387555),(1005,631423777755100336306609701014),(1007,572025879535558743),(1009,4649079464411789738028),(1010,8389402704),(1012,1342316552),(1024,563013732343963701),(1029,3984965149811403989012),(1036,4353900032388126728239),(1040,9003042556542897651821),(1047,123709958054101),(1051,4949474988139360190905489486815292),(1053,4645206653715735568190285802274876),(1055,7268503610982702424105),(1057,5192928284427833969304281311289525),(1059,9335065928322052685958),(1062,262463237744553761983627837444),(1063,19275956037725488262696618095085256710),(1065,35737685065760),(1067,563005482785480745),(1073,15436906601),(1080,468418345805676589),(1086,53332018733109),(1091,486445939729899537),(1095,17614319690372888063741565640026431525),(1099,47831507435527),(1101,3837242549296160636935),(1103,463924093772251215),(1104,572025880072405054),(1105,68010268698602297288294545),(1106,74357461319995124302078087),(1107,8523332619641111781512),(1109,1153061708313116883),(1110,10805747734),(1111,51682885394454),(1113,1031445275242807444),(1114,9408839395470833500310),(1115,572025879938170940),(1116,4353900032388126597161),(1118,5570568245),(1119,9335061429123894853728),(1120,4353927054535982620742),(1121,1153060608063275196),(1122,12950091770787864870978),(1123,9408979022453115945148),(1124,9408979012007419617453),(1125,60480052396080),(1126,140200081932438),(1127,140200082030742),(1128,9335065932723052249140),(1129,127008962699433),(1130,1017869596650635304),(1131,9076843046387410722982),(1133,1040450275608510614),(1134,572025880072536158),(1135,9076811512942943682710),(1136,9076843046387410346119),(1137,1107986675349504063),(1138,6510256196),(1139,9003024536647971258573),(1140,572025880072536126),(1141,9445881522748867313852),(1142,4362584112),(1143,122060287959175),(1144,1035953273654026336),(1145,69827377872958),(1146,990910679573176468),(1147,105007722922016),(1148,7933045805483725848723),(1149,68727664844860),(1150,5922721126019523290836145675747332),(1151,262470492037476332793191841836),(1152,6510190624),(1153,9002970478057333629075),(1154,8560329707623531487365),(1155,9003024538847128756372),(1156,1148522370933604502),(1157,47834460618772),(1158,1044962122311188646),(1159,1108004270019068039),(1160,1071984270166769833),(1161,855785096015585430),(1162,140200551743650),(1164,9076770979995400429718),(1165,4280113056093489889316),(1167,1013428677844189334),(1168,572022030372397118),(1169,116010826121366),(1170,1139534415481462938),(1171,140200081907862),(1172,522464290582978580),(1173,1148557008301629628),(1174,69825901346878),(1175,860289795288826018),(1176,69825968529475),(1177,69825901404230),(1178,968375086901149846),(1180,68726255484988),(1181,88515048603696),(1182,35738154696721),(1185,9445881522749001547998),(1186,572016533283807279),(1187,2150190453584401461496005454520324),(1188,76171329691790631067287748),(1189,1139514621721690274),(1190,140204711870528),(1191,70126184012817578937352326),(1192,69826371084375),(1193,37783211994028203464687652),(1195,9335151507164830122189),(1196,76473634987712128721838227),(1197,468429892288651341),(1198,9076897063741395484820),(1199,127008694296791),(1200,57180980633648),(1201,5213205735924504865742813250887762),(1202,3837377660034230853670),(1203,454892702644117542),(1204,9445746397716005167311),(1205,69827377856604),(1206,76473634987712128990462130),(1207,633902377621617319644291825836),(1208,53332018872373),(1209,1148555905367113890),(1210,563017031415767085),(1211,414377898519330836),(1212,563000536660975669),(1213,10133700628),(1214,4612235521359776161861),(1215,1098981675520925860),(1216,9194446868),(1217,9445881522749001416894),(1218,6641584539998488272936),(1219,4612208495363965493268),(1220,4612172464368527114300),(1221,563013731270418492),(1222,563000536661000252),(1223,15906668685),(1224,4280027468455894876180),(1226,46732801359908),(1227,98966181159044),(1228,981901830581166144),(1229,19948973304261589440970756),(1230,563013732344012859),(1231,53332622876704),(1232,6510329948),(1233,9445746397716005167309),(1234,122602056810528),(1235,9999482902),(1236,572024230804594735),(1237,9445881522749001547966),(1238,69823657410009289765077124),(1239,121503820193874),(1240,8560320698775009263749),(1241,68727664844892),(1242,1319609671501783044),(1244,563013731270230067),(1245,7181180969),(1246,65894242622850078675615876),(1248,9224480056518695886995),(1249,127004800712744),(1250,126455917649972),(1251,53332153114677),(1254,1013430876867526816),(1255,9003056068993060806820),(1256,572010485164728385),(1257,130299510718512),(1258,4362567728),(1259,8389140528),(1262,9445881522747256512685),(1263,631424986976103888759909777558),(1264,4353927054535982473286),(1265,495453140528324615),(1266,68726255534148),(1267,68725181661204),(1268,1148538315932745878),(1269,9076770979995400183955),(1270,118761685827731),(1272,4353927054535982620710),(1273,74356280539201229489848452),(1274,139654017376430),(1275,314470321470415540720478142508),(1276,463926292795170823),(1277,69521019982594984262156422),(1278,77380587633871626778149068),(1279,4362256404),(1280,129757741392005),(1281,9445746396616225038496),(1282,626468994951359375908892221589),(1283,1148555906038276244),(1285,563007134804508708),(1286,563007134804705316),(1288,69827377725500),(1289,3136216737647807332357),(1292,16913170549),(1293,9076843046387410083975),(1294,1112516666678870180),(1295,69827377815646),(1296,1148544913941799047),(1297,9408852906269715513494),(1298,8449437547608159715461),(1299,1108016912322150575),(1300,77380661434328480975593634),(1301,76473819184912146277613718),(1302,1040435979876737174),(1303,8560329700476370092167),(1304,9408852906269715611798),(1306,572016533284118576),(1308,9408965512753543241791),(1310,1107986675349635135),(1312,15101255815),(1314,1148544912465641617),(1315,14228299911),(1316,9335065929974743187604),(1317,79169132568617),(1318,1135033556780195901),(1319,32040223973969267557703684),(1320,69827176489022),(1322,9408668237791386419350),(1323,15302557813),(1324,1035926878865449012),(1325,17114833121),(1326,117110136447109),(1327,138548599619708),(1328,125356406022196),(1329,139653278580841),(1330,138553766936681),(1332,16913301621),(1333,15302295669),(1334,77078356079878331516494034),(1335,9408979023552627589310),(1336,57177356402705),(1337,454896551270432809),(1340,6493974569610130817105),(1341,103908211294240),(1342,9002857885867424759941),(1343,1747442840008957956),(1344,4612172464368527310884),(1345,32039670540121858879045636),(1346,46731995906055),(1347,53332018831392),(1348,130307430383781),(1349,486445941139210276),(1350,382843355748802580),(1351,131398888128560),(1352,9076843046387410583687),(1353,752158315597078564),(1354,139654017433777),(1355,9076838537839242789014),(1356,15053020599039849799746),(1358,495453140394049613),(1359,17114521813),(1360,2751725573),(1361,222655533981702),(1362,125908847091925),(1364,123616465476733269268643844),(1365,5704515606),(1366,307042076661112988414421516332),(1367,101166815191190),(1368,522470889196527684),(1369,69825498669088),(1370,572010485097603104),(1371,77380661434351023514378446),(1372,53332488609824),(1374,302093037177410952383628197925),(1375,130307430523052),(1376,495453140528414790),(1377,9408965512753074126959),(1378,60480052568102),(1379,119860593524800),(1381,4362567697),(1382,77380587498728999716487330),(1384,1040435979876712614),(1385,563017031416119393),(1386,563013731270271035),(1387,1108007568621101266),(1388,1144034165945630846),(1389,127005539819670),(1390,138553766772803),(1391,563003285440167968),(1392,69827377799228),(1393,1098981675319459988),(1394,495453140528439366),(1395,68727262117947),(1396,68727262240860),(1397,1139531666433941652),(1398,262472305868950137102397882384),(1399,9408965508355497582782),(1400,8560329700476840444040),(1401,3099395315889445421062),(1403,522476387627212836),(1405,3837377684775725842509),(1406,1135025313731870844),(1407,4612208486566060204064),(1409,4353900032388327940143),(1410,46731995906053),(1413,262473817100029646078455365636),(1414,815242802086527040),(1415,35667149065323536439697440),(1416,1459212464192790532),(1417,1135029716073300092),(1418,4280131071041889673284),(1419,8117540287062857785477),(1421,787368252881811658530735210542),(1422,1108003718585270438),(1423,118210252128422),(1425,69826908086366),(1426,572022031244877918),(1427,69825297129531),(1428,418872699906048006),(1429,572022030170824763),(1430,134702322122836),(1431,56631627014151),(1432,1031448024491663570),(1433,105016044560416),(1434,69823350923296),(1436,4686022498754461556768),(1438,572025876515348512),(1439,108312969494662),(1440,522468140014297107),(1441,1026940575633997924),(1442,468429889805295621),(1443,127008023158934),(1445,76170185763930494244798588),(1446,1139536058506838112),(1447,972895730300346391),(1448,8389140497),(1449,9076798002144061317270),(1450,522476387627212868),(1451,572022031244574779),(1453,9371986446864402948246),(1454,8043748802220791185540),(1455,563003286044188704),(1456,116006262112341),(1459,981902380337037398),(1460,4649056922773817245740),(1461,118761685926023),(1462,563013731203326020),(1463,463926291520200745),(1464,68725987065921),(1465,122408425186410819356295234),(1466,119688342092277903713206338),(1467,1004420928631717972),(1468,140202162454706),(1470,4686036009552672604239),(1472,70126220933327874010955926),(1473,8560262142083711697029),(1474,563013732344234075),(1475,9076770979996205965510),(1476,42041825443638678169279933591151755396),(1477,1044953874766020741),(1478,73752444949314404689027219),(1479,131407076245695),(1480,47834460635158),(1481,140202162454709),(1482,139654017458350),(1483,1026922432013565992),(1484,8389304402),(1485,292185285143143903719556767776),(1486,116556017926211),(1487,1468220762757849127),(1489,4353900032388126875727),(1492,55531511914501),(1493,563017030878896181),(1494,101166210342935),(1495,9445881522748464136354),(1496,122604070322238),(1497,9335065929974743072916),(1498,563007134804508732),(1499,15302197353),(1501,486445940870750225),(1502,6510313489),(1503,51682885648406),(1504,70126147164368727669645445),(1505,69826236964912),(1506,572025878461734974),(1507,92369111253032),(1508,9076770979996407218326),(1509,1139534415213011077),(1510,7859128219301800099880),(1511,74357424264358696855126184),(1512,9408911461862038323398),(1513,6510329941),(1514,69825297277007),(1515,77380661294714143345311906),(1516,972895731307823239),(1517,9445872506202488479932),(1518,59380540940355),(1519,522476937315917860),(1520,563003285842878496),(1521,522469789684899860),(1522,16913301571),(1523,5704802357),(1524,15053034108739421585474),(1525,75566940623003906559590578),(1526,4280108551392136077348),(1527,9003002018649834406021),(1528,6509740052),(1529,6510256150),(1530,6510313552),(1531,3557031958),(1532,6509994006),(1533,53330676203540),(1534,6087948021261535060066),(1537,7248584771),(1538,8302034753247350751377),(1539,887308094182588581),(1541,1148545463832297679),(1542,55529833930793),(1543,69825498636355),(1545,1071984270166999255),(1546,5839020054),(1548,1031443076219551892),(1549,70126147096801536703266948),(1550,2150158270771006118243477641109550),(1551,68727261798450),(1552,1062977070777933988),(1553,9076770979996205965462),(1554,9002984002601856114836),(1555,9445881507353825247377),(1556,1148522370530853014),(1557,130307430326444),(1558,9445746396616224137297),(1559,77380661420849021262217422),(1560,9003074084491283415253),(1561,139102651064525),(1562,69218973125759544209850500),(1563,118761685901447),(1564,14831853662),(1565,14227628085),(1566,4362584124),(1567,8389140542),(1568,32988906012692),(1569,69827377815614),(1570,22542136016913),(1572,572022030506639422),(1573,1013430876934627488),(1574,454892702778163205),(1575,495453138984640553),(1576,4612208471721847963684),(1577,1062977070777794597),(1579,2028451434957260068077355105665030),(1581,9076798003793396162710),(1582,563009333223759925),(1583,35738289086496),(1585,727944410248868925175312482310),(1586,127008962560169),(1587,968378385436033174),(1588,140204511707358),(1590,1148557009039925461),(1591,262473513614020486333089488900),(1592,1031425481885646996),(1594,98967322140813),(1595,959366236768223379),(1596,123709689569415),(1597,633901773896676362166604251298),(1598,15302156393),(1599,563000534513369133),(1600,16040902799),(1602,9408979023553500029150),(1603,75566940623003356736667826),(1604,1153060606586691772),(1607,1026938924687958057),(1608,9408965511654300860594),(1609,9408979022453182972082),(1610,314467601092159989074599395332),(1611,531476438915366931),(1613,36876591452319023630901307),(1614,3689691126247949647876),(1616,563013732008763428),(1618,9408852905719624155286),(1619,57179973738535),(1620,1139534415213011140),(1622,2515291169097210980392989583048770),(1624,999917878961578119),(1625,9297974255951700541564),(1627,2576128491667288936085707345477676),(1628,140204712927454),(1630,53332622811168),(1632,138546250604636),(1633,19275834343267866352692088810019897350),(1634,32038674249289998237229062),(1635,1008926177124515936),(1636,9076798002144061571219),(1637,122060287959187),(1639,17047535735),(1640,4686022498755199959119),(1641,12685050031),(1642,125906699329705),(1643,1098981675319500964),(1644,8560329705974398263431),(1645,119687567288493311217205314),(1646,9408965508355497230498),(1647,8117540287063663362181),(1648,9076870067985174806697),(1649,130857387729065),(1650,262462935513112370226204565510),(1651,140200551743552),(1652,9076843046387410657446),(1653,572025878663061566),(1654,1783483730447704105),(1656,32040297760945562395926534),(1661,1076464776895651990),(1663,468400752277372945),(1665,563013729055580196),(1666,77078319285480922248118462),(1668,1476534280),(1670,5132053815797784654234915712122974),(1671,36876591452319023966339091),(1672,495453138984509485),(1673,563013732343971899),(1674,7342691439533838475398),(1675,633901773675243375689058582592),(1676,563013732344258651),(1677,3689691127350883926025),(1678,69827377872990),(1679,8560221604188903317640),(1683,1107989974287294630),(1684,4280113054993776877613),(1685,1098977826223456317),(1687,6789203551128319410278),(1688,122060287959238),(1689,35736879530001),(1691,1044961022799421573),(1692,563013732344225877),(1693,12684107824),(1694,604186074244249544311061151885),(1696,46733808074805),(1697,33551491928950896100589612),(1698,572025879938302012),(1699,123315045764145496331927584),(1700,1328598175166021636),(1701,1144040764491153513),(1702,32946955232168386186657838),(1704,126455112343654),(1705,1842020080779714564),(1706,810717210481524788),(1707,3837377684775725506565),(1708,3689713644246086500356),(1709,1157564200911634496),(1710,572022031244599355),(1712,287229897581282183179411701764),(1713,29140078370836),(1714,1139512421825306709),(1716,19275956109533567250093589241644040236),(1717,130857387729111),(1718,3910998008641085620268),(1723,486445939729899561),(1724,3837206520499544596488),(1725,468400752277356551),(1726,9076838541688271585446),(1727,981897982156111924),(1729,3837386664484639416356),(1730,1135030815786934396),(1731,1144038015041675390),(1732,1035947774888738918),(1733,125359358812256),(1734,8523368653935823323305),(1735,631419546256495266526410383522),(1736,1148544910921973926),(1738,98967321649204),(1740,1099005318040723589),(1741,4612208486565724725284),(1742,76775866388575340004229286),(1744,14905446628856040955950),(1745,1135006070466060309),(1747,2751627281),(1748,30225949706237499448532996),(1749,69825901387870),(1750,68727664771132),(1752,5839167529),(1753,1035953270701236276),(1755,69277554835520),(1756,2515288692008095909553917974298668),(1757,1031449124270817376),(1758,20605265269624962039032705512294973484),(1760,14942254549157745311748),(1762,105016045502636),(1763,168798333088767689023755923556721563631657),(1764,8560302678877934854280),(1766,382843355815747604),(1767,138001461330070),(1768,495453137709432877),(1769,123709689569413),(1771,35735604437000),(1772,1842030526073356337),(1773,127005741096983),(1774,123156577460320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1744214821d0f19 0x313c30183c1155a 0x9540a0832d05da 0xcb416e82ed0e42) (w 0x9540a087151542 0x1cc445f83db104e 0x20f443d868d0a92 0x165401c866f0d36)) (q (w 0x31e41bf468d85e6 0x1bdc1cd83970826 0x2dbc0e2834100c6 0x1ada1bfc48902e2) (w 0x27c44a885c50b86 0x207452c8bc31266 0x1ade4dd82550cde 0x1812390c0391299))) (q (q (w 0x5d62ee8175185a 0x16bc08284630239 0x27c40ba81b70376 0x1c8441985dd1266) (w 0x135c179866f0cbe 0x122422d80bd0b2a 0x20a20ddc8290d1a 0x6ec40f882d0c8e)) (q (w 0x6ee17985950072 0x15e1cd80570721 0x14f43da813d1889 0x2f412a854302ea) (w 0x135c01c865f08b6 0x2064426445b8912 0xcac07282dd05da 0x2f40a089ff065a)))) (q (q (q (w 0x19bc42a8d3b01ae 0x254438540d78a82 0x1adc06b89310bba 0x27e420e8b4506fe) (w 0x135c01c866f08ba 0x16ac22d86ed1376 0x6ec12a868d0b2a 0x23c44540d785e6)) (q (w 0x116c37680d71082 0xe434d81bb1376 0x23e34682f30b2a 0x14cc272844d0239) (w 0x177433786010806 0x141c4b48ac681af 0x174c24483510dee 0x2cc431d865f0d76))) (q (q (w 0x35c419411d89ae 0x197c35d85bf023a 0x2cc431d84890b2a 0xd8425840d789ae) (w 0x139456384650776 0x107c0a985351896 0x20b434782570f42 0x1a6c06b8d5b103e)) (q (w 0x15242ca80390cde 0x108424483510dee 0x14c206bc4d71662 0x1dcc16c82551276) (w 0x12241a885950cbe 0x35c26b8b310c76 0x476179868d011e 0x1620ddc0f10571))))) (q (q (q (q (w 0x2a8412080e50586 0x24c434742c393fe 0xdbc284808686ff 0x180c00d80878bb6) (w 0x3742df85d30f26 0x361c38a881d140a 0x1bb44dd825506fe 0x1bdc21880d7023a)) (q (w 0x15241a88b310462 0x1a3426b8489011e 0xe434d859505e6 0xc1402a82b8811f) (w 0xdbc19580f10732 0xd2c63c801b0282 0x211c31a8643085e 0x12243ee8a491766))) (q (q (w 0x370408a40d79056 0x50402c89ff0482 0x2d1406b80bd112e 0x220c41582550dea) (w 0x21143fe8d510b56 0xe40478879111a 0x20ac38c87fc80b3 0x31e404340d7811e)) (q (w 0x174c19e86031b12 0x205450280dd0b7e 0x10c4415825501ae 0xd4459882310dee) (w 0x1f7426b848900b2 0x23c43c8d510ffa 0x9a437c40598072 0x1b2c0ce86250e5a)))) (q (q (q (w 0x4fc3d440879032 0x25a44d18d16811f 0x1c84419807d09ca 0x209c26b81b50cbe) (w 0x149206bc8290072 0x4763008ca70b86 0xd0c07881e10159 0xaec06d878f00e2)) (q (w 0x4f45fb88070916 0x474201853519be 0xd7c1b281970912 0x27c44a884e508c6) (w 0x356c2ee807d1266 0x20a426b841d01ae 0x209c3e0881f105a 0x6d401c866f10c6))) (q (q (w 0xeb44b7407d80b2 0x231c4ee850b13fa 0x135c32f86910dda 0x35e1288bc2815b) (w 0x25441b28cc51a9a 0x19bc499841d13e2 0x47618483070bba 0x78648980db04dd)) (q (w 0x29741a1810b0f32 0x317a179c7d50576 0xc542a5436f8282 0x1f5432f82f3062b) (w 0xbcc1b7881085e7 0x10ac072815a86ff 0x23041b2899a82b7 0xb2464d444d93e2)))))) (q (q (q (q (q (w 0x1d443b6830d0852 0x119a006c00d0df6 0x32164c0e706ca 0x14440ad8cc70776) (w 0x20f433786db0a32 0x220433d830510f6 0x10ae2158c9682b7 0x192c0ad823d0899)) (q (w 0x150440c8881107a 0x33c04f415b8cde 0x10ac0ad809f8126 0x206420e864b0592) (w 0x20f443d866f0a82 0x9a4060810082b7 0x40404f844c8203 0x23041b2819d0e66))) (q (q (w 0x8f62a0881913e2 0x26ac37584e502b5 0x192c33d823d0bb6 0x1a44337887b107a) (w 0x1e620adc3051102 0x29744e082b1034e 0x204433d82bb04da 0x6d432f830502b6)) (q (w 0xdfc01c88810d22 0x9e4056415b8072 0x2540ae8b14815b 0x150400687010b86) (w 0x3040808094801b 0x150440c8489001a 0x11aa006c899083a 0x19bc0738365117a)))) (q (q (q (w 0x25404f800c812b 0x135c32580ad1132 0x56c33785411032 0x1642a3807d10c6) (w 0x2f742df8c6c801b 0x14b46aa409590aa 0x135c32f88c70d36 0x1e4a04fc35b0072)) (q (w 0x29741a1843d03c2 0x3404f881d0576 0x56c04a830506b6 0x1f443180590a8e) (w 0x341b7807c801b 0x231c16c8c3c812b 0x1e4a04fc4d70cbe 0x36c0bf80ad88c2))) (q (q (w 0xca416c838b19ae 0x207415d8a5d0282 0x3404a809f0fd6 0x151c02c865f02b6) (w 0x2d32006c86300fa 0x21a006c00d0072 0x2c8c1b2817708be 0x47449989f115ee)) (q (w 0x1504325866f0bba 0x21e49881b506de 0xabc1a180eb0ef1 0x205c0ee82bb14ba) (w 0x6d43378305023a 0x2c0c67240959262 0x2d5c1b285b50e16 0x24cc528895113e2))))) (q (q (q (q (w 0x21c04a85dd083a 0x24c40da80390cde 0x2560a08570810f 0x164043809f836a) (w 0x406431807d001a 0xf5c18a8291055d 0x4044098b9714ba 0x218c00680870fb2)) (q (w 0x1640da865f00fa 0x1d242e58bc2801b 0x674662872d04a2 0x10c45e080de80fb) (w 0x16a459882310c7e 0xcca043c4d70912 0x4060c38b310c7e 0x1c3c04fc549013d))) (q (q (w 0x4741798810823b 0x9e4043411d8072 0x4044034087823a 0x3408e84d7010e) (w 0x93c5e1408780b2 0x25120adc25105ce 0x5760ec82471b7a 0x320eec30900f9)) (q (w 0x7860438059013e 0xe434d81011aa9 0x27fa11ec11d09ae 0x2c9c03e424f817a) (w 0x118c0ae85bb1646 0x17744a8866f06c2 0x13cc18381dc80fb 0x18642d98dab14a2)))) (q (q (q (w 0x93c03e857b0aea 0x17744f189510462 0x1a6c0f0823d1262 0x135c2a481b50cde) (w 0x21c02c800d023a 0x296c449400d8b2a 0x1f601c800d10f2 0x2fdc18480e701f5)) (q (w 0x5041b780cb05d2 0x1f4441888d108a 0x1e5a043c00d1056 0x335c06d817f08c2) (w 0xaec557894b04de 0x1f7432f80e314ba 0x11ac64a846881f7 0x211c52480450842))) (q (q (w 0x41c05e8027017e 0x3ec244814113fe 0x20ac03e8087102a 0x21e43ee80590cde) (w 0x162013c039001a 0x34013882b013e 0x1140808814808b 0x21e426b8059004e)) (q (w 0x452006c039001a 0x2a8c196832b044e 0xae4071814113fe 0x7140df8067032e) (w 0x1fe412a887b107a 0x71a013c31904da 0x37408587990362 0x9c0b48ae301b6))))))) (q (q (q (q (q (q (w 0x9540308d3b04da 0x3432f88810cee 0x9e01c870f0ff2 0x9c00386c70de1) (w 0x116030800c804f 0x11401c82f3004d 0x2382013c0391b16 0x16631f86350b4e)) (q (w 0x1f63618a890539 0x21e42388a51295 0x27e136828d0391 0x1ee432f81331009) (w 0x4060d8810c81f7 0x1f2085c3d30d85 0xd2c3e08087810e 0x18ec321863f085e))) (q (q (w 0x197c5248bb30c6a 0x1e82086c48909ae 0x1e3c07881551b4e 0x2f406d80dd0fde) (w 0x9c022800d021a 0x10bc1a58086823b 0x18d431d86430c7e 0x135c32f8a491766)) (q (w 0x6c40dd40878912 0x1ee407e807c82ab 0x21c31d86430696 0x135c32f8a491766) (w 0x27c4a5407d8912 0x1ed44638843124e 0x27fc07184d70cbe 0x4043c94087817a)))) (q (q (q (w 0x19fc13680870dda 0x424072806b0e02 0x225c0a089ff1542 0x3401c80fb1376) (w 0x9c05e80dd01b6 0xae430b88f6810f 0x50433f826d178e 0x27e06e8bcd0362)) (q (w 0x50405e88970585 0x1f4043809f1376 0x9c2448045001a 0x90439d407d823a) (w 0x18940a08b350e72 0x1dfc4a586c30d06 0x4cc56d85bf0406 0x38c2aa8559028e))) (q (q (w 0x2104136864b182a 0xcdc1cf83a90fe2 0xcd4424800b0662 0x47403e87c70746) (w 0x3401c866f0cbe 0x11413c802709ae 0x75414686c28017 0x180454a86930b7e)) (q (w 0x176c20184130796 0xe5c2c4839914da 0xdd40d5807100b2 0x43406d80dd0f1e) (w 0x3432f85a70912 0x2c022802709ae 0xaec33f8d2680fb 0x27e6ed89fe810f))))) (q (q (q (q (w 0x1f4a043c1a9010d 0xd2c423816319d2 0x18d431d863f00b2 0x169c32f8a491766) (w 0x2f404f40fb8912 0x114005807d01f6 0x98a005c027001a 0xdd4038817f1b92)) (q (w 0x21c12f851f03aa 0x36c06e8c7d0576 0x12240228bb701f6 0x34013800b0b1a) (w 0x9e0a081068017 0x286c66383751a3d 0x18d4218842f067a 0x1f433f80c880fb))) (q (q (w 0x1acc3568a710f52 0xe400387f91bba 0x255c117816902c2 0x168c32f83510ac2) (w 0x244022818d0a8a 0xe42003c00b001a 0x36c19e8c7906ea 0x12240c88b310dee)) (q (w 0x1140c6800709ae 0x5842b0822f0baa 0x151404883510b46 0x1e32f800d0016) (w 0x175a005c6ff0e85 0xfe42f9400d9912 0x120411c85810073 0x1b94373863b1b9e)))) (q (q (q (w 0x121c23b40458cf6 0x26ec3ff407d8a06 0x26ec4164087905a 0xdc42d38586813f) (w 0x2e0436f85888193 0x2214469808681f7 0x3632043c86f111a 0x66c2018371090e)) (q (w 0x192c5aa8341111a 0xdc403c88a681fb 0x66c201840f0f5e 0x2d541a080fd10f6) (w 0x192c437809f0ffe 0x21a07ec88d010e 0x2b02043c0fd0b36 0x37451240fd8b32))) (q (q (w 0x1cd404f819c8203 0x15dc02883670ece 0x77c1d385950aea 0x21c33685b30b62) (w 0x10b42418476810f 0x205c5d5882c813f 0x4761b88814821b 0x1192099c5091145)) (q (w 0x51e5d183df0c3e 0x180a0c8c4c31271 0x2ada0cdc5c10b3a 0x29ec35f419d8dda) (w 0x6ac42987028357 0x1c41187a504b2 0x6ae2688693010a 0x28740b0818d076d)))))) (q (q (q (q (q (w 0x11e41c0838718b6 0x24f43d341bb9482 0xf3c0dd81c9904a 0x14cc0a9813d0356) (w 0xc04095811105b2 0x1aec10c85370226 0x44634984d10d7e 0xb6408889250391)) (q (w 0x4f40d586930d7e 0x446268853702a6 0x1e9c40782e91279 0x12a4095847b104a) (w 0x444313862d0cc2 0x4f434981530356 0x11ea088c4d10a6e 0x1c41241138c4e))) (q (q (w 0x4220d5c8230257 0x3344ff41bb808e 0x7560a985388393 0x7760b281670c89) (w 0x203a0efc05f0571 0x1e1a0f0c80d010a 0x11da117c007010a 0x37c524423d86d6)) (q (w 0x93e21684831796 0x8f212fc5010bdd 0xcf211ec501090e 0x8f44778ccb1716) (w 0x1a04243841306d6 0x5c44bb42638a02 0x2d9c042866884df 0x11dc31f858a8523)))) (q (q (q (w 0x19e464242c38cfa 0xb9e27d81108593 0x203203ec67900f9 0x124a179c64d0c9e) (w 0x182c35543018c22 0x178c36a43158d52 0x12745ae433589de 0x2f4219bc9eb024a)) (q (w 0xce21adc5eb06ee 0x29ba1b2c0f701de 0x2c2a1b7c6790a06 0x2ea40818109008e) (w 0x1b0c34886f086ff 0xdc0e8438188da 0x114201bc1890ace 0xa021c3c26b09aa))) (q (q (w 0x2ec423d428185ea 0xe7e318863b0d06 0x43e63b810f0605 0xeaa1d1c1ff037d) (w 0x13b44e88cbd095e 0x1d3c18686851672 0x19bc0a787410e6e 0x11c0158a82874f)) (q (w 0x40c08484450882 0x12402585788753 0x23e2024cb2f020e 0x11da1ebc43504ea) (w 0x1e52226c33b067a 0x209222dc007120e 0x1e342e8445f800a 0x102454e44618e82))))) (q (q (q (q (w 0x1a24343872688db 0x214003885a8917 0x12c63248c508927 0x141e0b181670b0d) (w 0x1436289850d1afd 0x786407800703c1 0x772288c2eb064d 0x1a4428fc42d0cbe)) (q (w 0x14b646284f48a4b 0x66a164c5030591 0xbc4570453184aa 0x114c25583148a73) (w 0xee229ec3410aa6 0x19e429245438a2a 0x152e2e985688a4b 0x19e41fd83ff0fb5))) (q (q (w 0x109c22043fb8272 0x150e28785428ae3 0x11022d9c4d51405 0xf8c59245d58c1e) (w 0x5844e745d78aee 0x17be2b185d902ce 0xc140b181651639 0x5840f385ee8c17)) (q (w 0xbdc42b45ef82ce 0x2e005825a8c23 0xdac2a1868108ed 0x1e5421684851866) (w 0x6400e8013045e 0x147e340851e8a87 0x30cc2a183b90d26 0x74009822f0f2a)))) (q (q (q (w 0xf7c1d445438032 0x12f4480899f0a56 0x1f8430bc143019a 0x2e7c2ba46258c9a) (w 0x18943e646478aee 0x130c18a45438a86 0x150c0c887e68c4b 0x9415d87b88323)) (q (w 0xa7433387cd000a 0x1ef40c882d9052a 0x152405e816102ca 0x336c5df41918b36) (w 0x1d6c3e88d530cd3 0x114c1a384850ebe 0x12ac25f83410c3e 0x1f1c540855b0aae))) (q (q (w 0x4c3c386490fc2 0x19a22adc019003a 0xd1c3e8875b01ce 0x186c25f8b29090a) (w 0x262447d83150a7a 0x3043c3855b04fa 0x17040c880d3019e 0x1f9c3f087c70b36)) (q (w 0x6400e80130a86 0x12bc5c24191817a 0x108444f8aa90756 0x17641dd83d51166) (w 0x1f443cb85690b7e 0x1efc048866306a2 0x34c06780c10f0e 0x64009801d03ce)))))))) (q (q (q (q (q (q (q (w 0x1f843e3816702c2 0x14f605e87e70c92 0xd442b485bf0c49 0xa7416c87e702ce) (w 0x156e0b081650cca 0x1f3425d88371319 0x199414e82d90ab6 0x6443ec853d0f7a)) (q (w 0x59c0b08165017a 0x6462a187e70c92 0x186c1a088210d45 0x58425d8441088a) (w 0x8743e8453d82ce 0x1a1c55284051532 0x1a8c1ea852b0c36 0x16fc2ec84c30286))) (q (q (w 0x14f43c383510ad2 0x16a43cb87810cda 0x79c33285ef0b46 0x1f843e3816702c2) (w 0x4c2a187e70c92 0x8760c88019003a 0x310229ecc5d0f81 0x14f4569861d0d3e)) (q (w 0x198c1a885690b7e 0x1f9c324816702c2 0x8743d181910a86 0x14f600c801d0026) (w 0x25822adc649130d 0x1d6c3c0852319da 0xd242c685a9080a 0xd040188565149e)))) (q (q (q (w 0x25dc2208445084a 0xb8c32487e102c2 0x156c2e385bf0dfa 0x1e8c29e87cd0976) (w 0x4c0c887d9043a 0x150c3f38019003a 0x148e25d855a843b 0xb7c177822b074d)) (q (w 0x954116832b0336 0x1ef4012878f029e 0x1f843e38781037a 0x64410e85c10a92) (w 0x7400985430fce 0x1d5c3f543a78032 0xaec3cb8927055e 0x64009801d03de))) (q (q (w 0xc1430441ef82c6 0x1e540f78c670f46 0xb1c5dd870901ca 0x40c08480e3008e) (w 0x1f1c0b18165029e 0x8742cd85c10c92 0x4c2a187e70322 0xe9c0da8019003a)) (q (w 0x343b941918f82 0x1faa006c4d717b6 0x120c26b852502ea 0xcb416c829d01c2) (w 0x6443ea816102ca 0x50411787950cc2 0x6400e80130b2a 0x141420b853282eb))))) (q (q (q (q (w 0x32a400682e704d6 0xa74070848309ae 0x4c0b2801d03ce 0x73a10ec66102c2) (w 0x116c14681cd071e 0x58c0b084d71952 0x4c11787950cc2 0xa6a146c019003a)) (q (w 0xa34163c0e10576 0x95401087b9043a 0x5940ba823f04b2 0x19840c887d502c2) (w 0x7400c822f0f2a 0x182c19441758026 0x8bc3ca867d0282 0x87600c801d0026))) (q (q (w 0x157413583770b0d 0x120c654800d05ce 0x87416c829d01c2 0x79c0ba87dd0cfa) (w 0x59c0b1816102ca 0x1e5433081910faa 0x6400e8013045e 0x2a943ca400d8f82)) (q (w 0x6400e8013045e 0x59e0c887d509ae 0x25ec318860b073d 0x32a40b38c2b0d86) (w 0x2f4070848309ae 0x5840b281e7053a 0x1fac11787950cc2 0x343c781410dda)))) (q (q (q (w 0x7400c81910faa 0x147c3ca40e18026 0x6400e8013045e 0xcb412a87b9058e) (w 0x50407082d90d62 0x594330800d0f1e 0x4c00e801902c2 0x38606685d4801b)) (q (w 0x132416c81678c92 0x5d600687e70f9a 0x8762c685ef18f9 0x12ac47d8aa50fb1) (w 0x133c29b428d9b5a 0x1f9c341828c858f 0x1fac342828c85cf 0x5d43f382d90cf2))) (q (q (w 0xb9c0ee428d801a 0x5d4333842d051a 0xc0a0bac00d05b2 0x7760f381f1001a) (w 0x79e63e86650439 0x38c12a81ef0f71 0xbc44ff8141065a 0x5840b2829d017a)) (q (w 0x143c3866703ba 0x4c00681e70fce 0x7763e08019003a 0x33414e86670f0d) (w 0x4c0b2801d017a 0x2ed20b0c1610032 0x2a9422887850682 0x120c00c801d0026)))))) (q (q (q (q (q (w 0x59621681910faa 0x133c1dc86810479 0x1f5424188e702ca 0x79c333842d0322) (w 0x1e3c00687e705e2 0x7400c81dd0f2a 0x183c4f341658026 0x5840b287cd0992)) (q (w 0x1e540ba878f05e2 0x4c00687e703ba 0x71a006c019003a 0x19f4064416181ea) (w 0x58c33d817882cb 0x343d1864f0f1e 0x5d600c801d0026 0x54c25586ef0269))) (q (q (w 0x22dc56580210faa 0xbac0c881750fd6 0x193c11787e70f1e 0x74009800d0f46) (w 0x17dc68e41358032 0x1f340ea800509ca 0x22dc35284ab026a 0x5d43f586ef0d0a)) (q (w 0x1e3c1758acb0042 0x1e8c32781910faa 0x4c11787e7001a 0x5e209ac019003a) (w 0x193c3c781630d02 0x4d43ca800d0f46 0x3600c801d0026 0x1202009c41f1399)))) (q (q (q (w 0x2aac3c340198a2e 0x140c652809f01c6 0x504006833d0676 0x121423e41358cf2) (w 0x5d6006833d0676 0x5d42728b5f0f0d 0x50419e833b0902 0x4d466387910cf2)) (q (w 0x341db83af0766 0x64634d813581ea 0x4d413686611925 0x4d6006833f067a) (w 0x3433c84850899 0x79e15b878683bb 0x4d43d1814103ba 0x79e32f81e683bb))) (q (q (w 0x2f406984570f0d 0x77423881e70206 0x50419e833901c6 0x1e8c0c88791001a) (w 0xcf419d8019026a 0x338200cc679001a 0x24b436a87970bb6 0x1e04006833b067e)) (q (w 0xa4a09ac32b04aa 0x1a04006833d0676 0x2f0c56d87968323 0x1e8c102826d159a) (w 0x7dc128813b0262 0x101425588ff0e96 0x14a42938ab50f22 0x5d43c38b5f150e))))) (q (q (q (q (w 0x12042828cc70de2 0x4d4184830701ea 0xedc19787790322 0xcf41d783b30676) (w 0x643c98141001a 0x187c21f40198d02 0xea209ac3c50c8e 0x344380413b819a)) (q (w 0x8e42fa40c38186 0x2b1a0bac5870b06 0xecc1d783b70032 0x1a144d94191801a) (w 0x79e3b1864683bb 0x199c22841ef8eda 0x166c4a48b4283e3 0x19945a1421d8b1a))) (q (q (w 0x30d210ec59b043a 0x168400287870912 0xecc0c88b67067a 0xa3600683b7075e) (w 0x9e414686110f09 0xa4e20f8020851b 0xa34173c22f0f21 0xebc1d9819116ce)) (q (w 0x114a146c00d076e 0x6f2181c4e101be 0xc0c3c341bd8b82 0xce413c822f000a) (w 0xa340c88b670b42 0x341db83af0766 0x1cec45c87968607 0x1344a486fb0b46)))) (q (q (q (w 0x186c5a180cf0182 0x2a0463f82850c32 0x12ac22483010d46 0xce41978779067e) (w 0x200418180050f0e 0x8bc3c885a10cde 0xebc1d9819116ce 0xc06327800d076e)) (q (w 0x30430f804d15e5 0x6f454085570786 0xc0445987851416 0x1e1c1178791067a) (w 0x6445b3866f000a 0xecc1db864f0b42 0x22ca026c00d075e 0x5c4180cb4309c2))) (q (q (w 0x1e1c146822f067a 0xecc0c88b67000a 0x168400683b7075e 0x1342e083008607) (w 0x1e44146833d0606 0x2d9c0028787045e 0xecc1db85a10322 0x9e406f800d075e)) (q (w 0x16a41178948809b 0xc0619f8663051b 0x40c02480e50e11 0xc0e2a0866f0212) (w 0x94c1c7c4eb11fd 0x181c29484af0492 0x5342078bbd0eb2 0x12fc257838e829b))))))) (q (q (q (q (q (q (w 0x181c2958529044a 0x30418142538c02 0x12404980a30e12 0x229c3cb8541162a) (w 0xcec19c84030812 0x20040a6802100f2 0x1e442e0866f0cb2 0x6445b3859b045e)) (q (w 0xecc1db8779065e 0x1343c0800d075e 0x181c2e782528043 0x200419787790042) (w 0x8bc3c885c10b36 0xebc1d9819116ce 0x50c32c800d076e 0xecc1db8489198e))) (q (q (w 0x8621d800d075e 0x114c049c27901bd 0xce418087850042 0xecc1db819116ce) (w 0x1343c0800d075e 0x12ac17b83148147 0x197c3c287910b82 0x1c42051c0a30cc6)) (q (w 0x53600680a304f2 0x2d0a129c5a91291 0x28c0a68021051a 0x6445b38339067e) (w 0x341d783b3076e 0x48a010c04d0f02 0x1e0419d80050b2a 0x845b38787009a)))) (q (q (q (w 0xecc1d783b70322 0x5a46954021801a 0x1362e08a81062a 0x199c4a480a38f0a) (w 0x1e1c2448cc70986 0x843d1821d000a 0x8bc3c8833f0672 0xecc1db819116ce)) (q (w 0x28a091c00d075e 0x331c26181230b52 0x1e1c33387910912 0xce4117821d000a) (w 0xecc0c88b67067e 0x1e8c00683b7075e 0x94c5a140a38042 0x28c22884ab009a))) (q (q (w 0x1e4400287870cce 0xce419f822f043a 0xedc0c88b67067a 0x1e8c00683af0766) (w 0xa4c1c9404d8042 0x2b1a051c06300d6 0x138405181090282 0xce41db8457017a)) (q (w 0xcf41d783b30676 0x28e00287870f02 0xebc1db848909c1 0x134051869b001a) (w 0x2d9c00287870d36 0xedc1d783b30322 0x50c23940a3801a 0x2cc44598cc7017a))))) (q (q (q (q (w 0xcf419787790146 0x143c3804d0f02 0xecc1db819116ce 0x3242051c00d075e) (w 0x25ac341879304da 0x28c3c285c11366 0x1e8c006833d067e 0x122466340a38042)) (q (w 0x143c384510986 0xcf419c80a30956 0xecc1db819116ce 0x2d9c173800d075e) (w 0xebc1d983b70322 0x143c340a3801a 0x6445b380a30cce 0x341db83af0766))) (q (q (w 0x1e042d080210f46 0x18746d64021809a 0xbdc0658c41009b 0xbe42be88fe8147) (w 0x23ec26584b705ca 0x44637681108247 0x34720a6c41b0729 0x42a10ec9610bc6)) (q (w 0x42e315863907a2 0x1a144b58cd10245 0x20645cd41238b82 0x26e4539422f8a82) (w 0xa3625f852a84a7 0xd1a149c041162d 0x3b40ed42e78eb6 0xc0626a894883b7)))) (q (q (q (w 0x133c56c81db08fd 0xc0e242842d11ce 0x50c38e8b4f0205 0x136c17b889c865f) (w 0x2dac3c980ab066e 0x10b43f5827f0d02 0xcba19bc0bd090a 0x207406d879306e6)) (q (w 0x5a41818881066e 0x2a941a884850cc6 0x219c3df803d017a 0x12741fb826a8607) (w 0x19f421689ad08fa 0x13542678014866f 0x189c11e433f8526 0x10401e833f08ae))) (q (q (w 0xe3e216848303b6 0x20721cac2f71b35 0xe3c44080e317f2 0xe3c4408805191e) (w 0x11740128192871f 0x22721cfc303100a 0x115c255865f072a 0x10421681690526)) (q (w 0x323c40e8485007a 0x2014445864b073e 0x44a1cac8670606 0xf419f84570a02) (w 0xde2089c483085a 0x36c56c87930a02 0x7c422b84d5099e 0x10b408981930cce)))))) (q (q (q (q (q (w 0x2fb444941138906 0x5a428287eb135a 0x120c402888b0c96 0x220408980410682) (w 0x219c181838f072a 0x64e31388de8227 0x236c4498d4b1235 0x222c325842d02d2)) (q (w 0x121402081db0682 0x2e32020c8670606 0x283444e41f18cce 0xde622b84ab0cbe) (w 0x10b40b4803d0526 0x18ac4f58456807b 0xfc403881750f26 0x1b5c2d38d8d072e))) (q (q (w 0xa4e216867d06e2 0x22721bcc37908a5 0xcba1c7c64b1942 0x1bdc374888116ba) (w 0xde405e838f1952 0x1fac01e82931126 0x298c445842d02d2 0x219c18181130082)) (q (w 0x10617b827e807b 0xf643384850079 0x44e10281fd0659 0x102149c5451219) (w 0x10c40f840418196 0xbe42e4831483e3 0xcbe178889c8607 0xaec3f580db0159)))) (q (q (q (w 0xf8c247877e815b 0x53c07c88af08d6 0x1c2e0889c86f3 0xe3e01e887510ce) (w 0x23b4162822716d1 0x9540b48899037e 0x19244ba85a11066 0x21d44338007113a)) (q (w 0xb1630e8833007a 0x2da21bcc62306f1 0xe5619683290446 0x366c1e483790226) (w 0x2074175826704fe 0x222c1628805030e 0x19240b48899071e 0x19bc4338007113a))) (q (q (w 0x1dc4419803d10ea 0x1c44e86490c3a 0x20cc01e887510ce 0x20cc003832e858b) (w 0x2754433803d10ea 0x954402432f9066 0x1e4c087838a86f3 0x6141a180ad087a)) (q (w 0xc141bc82bb02fe 0xcbc0a082f10652 0xb14258881d0cce 0x1c44e81691066) (w 0xf6433803d10ea 0x9fa056c4fb18b5 0x1e7a087c1fb03f2 0xdac00a42c580f2))))) (q (q (q (q (w 0x25640d2432f96ba 0x19f40c180c90f46 0x19742a28d9919b2 0x16345308d95138a) (w 0xfc41e68d7e8193 0x1a2c1f641a5893a 0x1d843b1874916ea 0xd7c48c82b88687)) (q (w 0xde62bb8575032e 0x7be5438b0f03dd 0x11f20f3c1e70e75 0x30cc092850f065e) (w 0x37a1c5c0f5085a 0x3bc3d1438f801e 0x1e8a1d3c0f7073f 0x7e45ef43af9716))) (q (q (w 0x7e632585c51786 0xd7c1b889331029 0x95e12b8cfe876f 0x35fa1a1c3430c8d) (w 0x19121c3c663070e 0x2ac057847b0946 0xcdc0598644815f 0x2bc22a8457093e)) (q (w 0x151433e8663085a 0xdc40d283908167 0xd4455289c50dae 0xcde2428a610b1a) (w 0x2f62008c0110165 0x127436b40b386fa 0x4405987a317de 0x46331842d0f7a)))) (q (q (q (w 0x9ac22883d5086d 0x198c21680111afe 0xddc5c340118a8a 0x121433e842d0022) (w 0x2ce28688b48023 0x9ae07a86810901 0xdde40780051019 0x2fd20c4c1890665)) (q (w 0x40a199c4ab0806 0x3343cf80e3027e 0x135c20b8479101a 0x69419988110a5e) (w 0x20420d2c1e107de 0x6960d288d10666 0xab440743b989be 0xf1640681a51036))) (q (q (w 0xf46209895f1afd 0xf341dc89c5078a 0x198c2a28948878b 0xf342c68a6106a2) (w 0xf164e283c5034a 0xf346bf841309c1 0x2fd440843f1834a 0x12ac20183f1099e)) (q (w 0x203c1e883b887e3 0xf141f8880d000a 0x16f440343b9879a 0x15d468d810887e3) (w 0x1a8c4d985c71a86 0x111430d861f084e 0x2b9c181813f0882 0x1234267880d019a))))))))) (q (q (q (q (q (q (q (q (w 0x104c20f8d7f0f3e 0x12ac40483331022 0x69440d8649079a 0xee440a866d078a) (w 0xcce45586c4834b 0xcca1dcc4030b79 0x221a199c3f307de 0x107c409879f0b82)) (q (w 0x16540d284031662 0x59e2648166878b 0x5041d443cd85e2 0x35fa1f7c817019a) (w 0x7821fbc50f0a2a 0x14fc4b140c98192 0xbc52744178c3e 0x176c6b58a58886f))) (q (q (w 0x10fc21b8440887b 0x11262728d30886f 0x11360f080971549 0x32b430f851d086d) (w 0x1b3c21bca8703de 0x2ad40f786191672 0x1d2c08a813083df 0x168c0ba83db02ba)) (q (w 0x205433e83710a8a 0x1b1c3358ab503de 0x152422e88171012 0x53c0648a8705e6) (w 0x2044242880d100e 0x45634d81e1090e 0x10cc4f482a90c89 0x17ac4ab815d9afe)))) (q (q (q (w 0x35ac2a285a30b0e 0x78433c865d06e2 0x19740ae445b8d22 0x5760f086910cf2) (w 0xaa632182a90901 0xf6c238c4bd07dd 0x65c2bd835f02ba 0x20340a78a8705e6)) (q (w 0x3242438811090a 0x116c40a866d100e 0x20740f0865d12ae 0x3d40f0415d822a) (w 0xaf40c1891488e7 0x1204321892318ce 0x143433c87bd08e6 0x20740f0865d12ae))) (q (q (w 0x1fb20c1c15d022a 0x8fc12a8b89006e 0x16fc2548603016e 0x30bc2b08645082e) (w 0xe0c237832f0aea 0x60c1af836b06e6 0x1ef44ab850d02ba 0x1214179880d0cba)) (q (w 0x78433c88070192 0x116c40a866d0d22 0x9aa01bc115103a 0x14fc2ba835f0a2e) (w 0x19b406481e10c7e 0x45440e845b102a 0x11840b48d82816f 0xb042df81130ad2))))) (q (q (q (q (w 0x95411686030656 0xdc2d4838d0fda 0x207422d8815016e 0x19742a48817022a) (w 0x201c0a780c9150e 0x121c4088485101a 0x13e201bc69b03c2 0x177c23840b7895a)) (q (w 0xdc2ed8d6b102a 0x2034179814f150e 0x78424384851022 0x2a1c05b4037900e) (w 0x17f440685290a56 0xc14359832b154a 0x174c28686eb1286 0x19e422e88171012))) (q (q (w 0x1a4416488110bbe 0x35ac40a843d103a 0x2de40381e10bb6 0x12ac3758b330d85) (w 0x1a44294852b09ca 0x1bac25589a4822b 0xcac16c83050702 0x2dc08a85fd065a)) (q (w 0x204434886790cba 0x176c21e881d0592 0x20440a4880703c2 0x176c21e881d0592) (w 0x25a05bc80703c2 0x7842168aa50896 0x101421b4097806e 0x12340a4899f0a56)))) (q (q (q (w 0x78422e88171012 0xbcc40680b70a92 0x20543368807012e 0x12ac064869b08b6) (w 0x14ac20283ee822b 0x4546bf83bb0292 0x25c179880d0956 0xdc0f0844b100e)) (q (w 0x13946e286ea822b 0xf640a4899f042e 0x174c1a6841b0d86 0x1a440f086790cba) (w 0x5764038097101a 0x15d429f82a70c89 0x2cc375847706be 0xdc08a815d0a1a))) (q (q (w 0x1e7c0f08679016e 0x201c348865d0f96 0x32422d88150cda 0x1084066832282bb) (w 0x25c406815d0307 0x25c066880c82bb 0x12ac08a84210882 0x45604b82f3101a)) (q (w 0x1d46588ccb0041 0x1f2c3cf803703c2 0x32440386910cba 0x4f40898aac842f) (w 0x2743018409080a 0x1fb41198255189e 0xcbc2d485f3091a 0x20241c9839b06d6)))))) (q (q (q (q (q (w 0x2dc01b85490f7a 0x1a4432e87cb0f3e 0x57464080c9100e 0x784286821708b6) (w 0x10fc1a083b90d36 0x201c04b82f3101a 0x11dc1af8574813b 0x272089c4210c3e)) (q (w 0xdc2868113097a 0x20340f08679016e 0x116c40a866d012e 0x334c361409d8192) (w 0x2741d685d30be6 0x1a4432e815d022a 0x44c4d7409d88b6 0x1bb42818b8f04be))) (q (q (w 0x27440882c906de 0x78433c80b7006e 0x19b404b82f3101a 0x25e064845b102a) (w 0x15142d182390b0d 0x17c42fa867d06e2 0x186429083ec813b 0x15d40f783210c0a)) (q (w 0x205440682f30252 0xd7c1b58371089a 0x78422e88171012 0x2dc40385490192) (w 0x1a6c04b881d0cd6 0x13bc1e48cac822b 0xfc4294860109d2 0x11240f0415d9012)))) (q (q (q (w 0x1d2c16c813083df 0x12ac341868b0d7e 0x10140f785270d9e 0x4540a7815d0812) (w 0x205c40488110de2 0x201c32e85490192 0x207433580b7006e 0x11e208ac69b012e)) (q (w 0x1a0407a8379023a 0x1b3c18286190a0a 0x2d4c58e411d8daa 0xc140cb868101ea) (w 0xdc440a81290af6 0x4742728d3106be 0x25c40e866b022a 0x3240f08037016e))) (q (q (w 0x25e69881e0806f 0x13bc0a78a8708e1 0x121c2428811101a 0xdc53581e1012e) (w 0x204c0f083b709ca 0xedc0f040b7806e 0xaf208ac0371026 0x2c740ba811d8396)) (q (w 0x1454321863f0566 0xc14340809708fa 0x1b1c08a86d501ea 0x4c204bc1e1016e) (w 0x10143a0874b1a52 0x20440a785291532 0x203457d8097090e 0x204c40b8809168e))))) (q (q (q (q (w 0x186c30c8309164e 0x1b5407a86cf0d16 0xdc53580c90cd6 0xaf204bc1e1016e) (w 0x1441578cc5036a 0x2b142ba81f9032e 0x186407a8097102a 0x1b3c59383050612)) (q (w 0x3240f088170daa 0x2dc33580371026 0x304c08e858a812f 0xb6418288c30f36) (w 0x17f409881f70656 0x2ad43a588ff0956 0x53c54385270a52 0x205c40488110de2))) (q (q (w 0x19f42f185e50bb6 0x1b1c1b880b7164e 0x25c52c8b47101a 0x121c48f40b783c2) (w 0x25c52c8371016e 0x25e0f080f503c2 0x309a05bc0cd17f5 0x204424386ed083e)) (q (w 0x7840a7814b0f3e 0x17145618602822b 0x11c2098c81d0cf2 0x20243a080c512c2) (w 0x11c20aeca87102e 0x5741158605080a 0xb045a3880d150e 0xc141b788110262)))) (q (q (q (w 0x1a44239832d0656 0x204c5358097103a 0x7be0f080c9006e 0x31440684e50249) (w 0x19b4117874102ba 0x204409881ef102a 0xcb418282c106de 0x204c40b88090656)) (q (w 0x1a440f0867914d6 0xdc04b881d08e6 0x30cc05941318192 0x5760f0842d090a) (w 0x65c2fd8bfd03a1 0x19b42a085791182 0xe241af8371102a 0x32428680b30902))) (q (q (w 0x19e401b8a6b1026 0x11cc0f08097103a 0x9543f68079047e 0x11c2059c2590f3e) (w 0x204c3368541161e 0x11cc0ae880d14d6 0x32401b8097103a 0x322436d8c1283df)) (q (w 0x169c45384810216 0x672085c67906e2 0x7bc408819d8a06 0x106c0858815042f) (w 0x78405983ad0776 0x1e404b881d08e6 0x9643cf82550fda 0x85a059c2d90262))))))) (q (q (q (q (q (q (w 0x25c40e81e10ada 0xcf2085c3bb075a 0xdc402c88a7069e 0x1ef420d810b102a) (w 0x1e7c12a87ed00f2 0x2cc21a813104b2 0x169c1ad405983c2 0x204454381ef102a)) (q (w 0x10cc02c8d7f08fe 0x20340f080b30c7e 0x25c40e847302ba 0x16609882550fda) (w 0x2052059c1831021 0xd7c1b885db15ca 0x2cc28b84810dd6 0x164194830506de))) (q (q (w 0x19e401b88130192 0x574406869103c2 0x45404b881d08e6 0xde4038097103a) (w 0xe7a02cc4bd0275 0x10fa04bc47911de 0xad2059c0d11506 0x326340827501de)) (q (w 0x189c1fb80df1849 0x3c00b847d08f2 0x3cc216848506e6 0x42e01b881a81bf) (w 0x35fa08ac4e51871 0x454408850109aa 0x23d41fb4115893a 0x128405d4115822a)))) (q (q (q (w 0x25c1d3832f08f6 0x1ef406f83530f46 0xe9a04bc115085a 0x1154313847b06a6) (w 0x25e08a842d012e 0x115c05dc62715ad 0x25e08a842d012e 0x45404b80bb1849)) (q (w 0x1a0423d4097885a 0x23fc177830a8177 0x1b4c46e822b1656 0x37e3a587530d0a) (w 0x1a0423d84e50f61 0x4560858811085a 0x10b408a819311cd 0x205c4048122822b))) (q (q (w 0x93c40d8813066e 0xec421683ad070e 0x25c08a80ab0cd6 0x4c45f888108263) (w 0x25c05e811501c6 0x5e00b838e822b 0x40c071842d0175 0x25e0a18097017a)) (q (w 0x2ee2288d150951 0x25e08a83f7012d 0x20bc27d85011afd 0x25e04b8811022a) (w 0x25a08ac1fb0655 0x19246a24097890a 0x4ee261810a8263 0x1b9463d823b1285))))) (q (q (q (q (w 0x8ec2fa415d8d22 0xd4c1b28b468307 0x2c0c024884c8327 0x51a0f7c66d0a82) (w 0x82c497414787ba 0x34f41ec420b8596 0xd7c14f8b1c842f 0x3d423d84790c86)) (q (w 0x11041e18c9c8467 0x1c41a424f8886 0xdd4548425f90a2 0xf542ec429f8cfe) (w 0x36c2b0818b08b2 0x19941a880910862 0x151414f8d370f22 0x21cc5478c12854f))) (q (q (w 0x200c12a85a11216 0xa7466a8831017a 0x158c1a085bf0432 0x9b42a2818b0ace) (w 0x168c15388650cca 0x24540c18584854f 0x19fc25382990542 0xa94383430b84da)) (q (w 0xae2152c26d0532 0x19fc0d6815f0476 0xfe4165830a82bf 0x151433f890d0572) (w 0x7a400e866504da 0x2c421a84310c76 0xa8414c423b816a 0x1762150c26d0596)))) (q (q (q (w 0xb2e2b3856307a6 0x129c51682fd0516 0x18ec0f486650a8a 0xa2e05a84350862) (w 0xa2c150823b0b09 0x19942a2867f0162 0x19144b98d9c8477 0x19fc2a2826d0476)) (q (w 0x7a40f6801d0cca 0x28b414782ca8517 0xb4414582a50156 0x19141698695059a) (w 0x151433f81e90476 0x208a0f4c66504da 0x1a8c264823b85e2 0x191434186490d4a))) (q (q (w 0xa7406d80b1054e 0x1edc2b185bf0432 0x19fc0d681f50316 0x74332826d0a8a) (w 0x1b740c1428b83d2 0x2ac05882b90c8a 0x24341fc866504da 0x19fc2a2828b0b0a)) (q (w 0x158c10c829c8157 0x57a10cc6650316 0x2ac10c81f501d6 0x9b42a2801d03d2) (w 0x5d40d883b2803b 0x19fc69b89f30b0e 0x2ae00e826d0a8a 0x1e520f4c545053d)))))) (q (q (q (q (q (w 0x740f487871aca 0x15140558d370576 0xa2e69b833a8157 0x16142c181630362) (w 0x58e00e85450cfe 0x245405c894b026d 0x2ac64986910bda 0x199413685450f6e)) (q (w 0xa7c59f40ab82c6 0xec42ec89490ac6 0x19fc4b986450872 0x74332826d0a8a) (w 0xa7c19c40ab8156 0x62c10c8567007e 0x74332826d0a8a 0x12ac27281d48173))) (q (q (w 0xcec1d98174826f 0x742a2867f03d2 0x151469b80b90156 0x243402e828a8157) (w 0x151405581ad02be 0x2ae006801d04da 0x58e2b389b10671 0x160c0d8833b031a)) (q (w 0x7433285450b0a 0x5d633f80ab001a 0x19940b1818d0041 0x864223856682c7) (w 0x1b7448a86450316 0x1740af82b913ea 0x15140b181b1121a 0x3400e866504da)))) (q (q (q (w 0x2ae0ba867f0156 0x57e33f837d1521 0xa742b182fd0bb1 0xce401f8b3f06b2) (w 0x64201fc6650a8a 0x7d401f8567031a 0x161c28381ad0172 0x74332826d0cfe)) (q (w 0xdc42a280ab02be 0x10cc4b6401d8156 0x541ac854a807f 0x15a2055c665031a) (w 0x2e6332818d06b2 0x55200ec5a30039 0x2143fb41558cfe 0x954525415f8fea))) (q (q (w 0x5d6178822c82c7 0x35f20c5c5b71061 0x840d885450cfe 0x27d40f686988323) (w 0x133c26a82008363 0x88c1e088fe83ab 0x2b5419683290d56 0x279440d41e995fe)) (q (w 0x32c3f441ed9026 0x2a841ab86fa8433 0x18e434b8d8e8517 0xa863318bea851f) (w 0x1112152c6ed02b9 0x8ac46e40b38166 0x16546a842a7978a 0xb362d289048597))))) (q (q (q (q (w 0x20ba168c6671205 0x13f408842d38a0a 0xbf632e89568223 0x239a041c1530105) (w 0x1954400430b8912 0x4e0a980128643 0x34e2199c5130665 0x19d420e43378ca6)) (q (w 0xd6628c83fa8673 0xa021adc5af08c1 0x10641e842818caa 0x51e33a814686eb) (w 0xc4a094c6710251 0x30413b43138cc2 0x94e328825284ef 0x48a089c6150225))) (q (q (w 0x19cc0f541238b36 0x1262c8804883d7 0x7a206fcb2301bd 0x52408b41e995d2) (w 0x7be2c881ee822f 0x22421bcc5a11005 0xab41bc437d8b2a 0xdf21bcc005010a)) (q (w 0x140428a65003a 0x9940e38b5a870f 0x38c07380e518ae 0x31940d4835f08d6) (w 0x15241c3881b1b46 0x144288a6506fa 0xab433780850846 0x16bc086426586f2)))) (q (q (q (w 0xab60068914821b 0x1a9a1bcc0150041 0x21721c3c687091e 0x9944124389810a) (w 0x195460f438d9046 0x15142d188d6871f 0x1c42f439f8cfa 0x2f8c29643b1810a)) (q (w 0xec61d8886c8767 0xede1f183e51a39 0xee61f083df1a39 0xeee40180070fe9) (w 0xf26113822b0af5 0x14ea163c4ff058d 0x165c51a43338666 0x10bc2678b3087a3))) (q (q (w 0x5361a6814c87a7 0x9aa0b7c16f0e09 0x2e2a1ecc4330a1e 0x21fc243895f1b0a) (w 0xfbe66d80c487cb 0x24d21fbc6fb0e0a 0x12f443243f984da 0x79e6ae81e687f7)) (q (w 0x42220bc01d10d9 0xa3210dc1030436 0x13ac27383ab1532 0xbc40f4428d9a8e) (w 0x108e27682a6883b 0x2d443cf841f1809 0x1d1c53f44378912 0x8ac44785568873)))))))) (q (q (q (q (q (w 0x23ec19386190d0e 0x66c1f086511a26 0x17046bb85cd04aa 0x202440b82f10b3a) (w 0x19ac09143278216 0x111e0a78ade887b 0x201a224c67316f9 0xcdc5884327864e)) (q (w 0xef439f88ff0eba 0x2ce25980b28897 0x2e0a226ca27179d 0x17e4098445780ee) (w 0x13b433587df01be 0x14a459c84bf095e 0x13b4342866b1012 0x13b44d080611036))) (q (q (w 0xae206fc81d0286 0x30fc40344598ad6 0x48e091881288b7 0xeb4185833f1835) (w 0x2441a885a31292 0xc9c40986630a8a 0x1e8a185c4890fda 0xf4c14f81b11382)) (q (w 0x151467182cd18ca 0x48c2d3867f0cc6 0x2044132880d0616 0x205c030881b01be) (w 0x37e40e866b1012 0xcdc68e84bb0a59 0x17041df8cd103ba 0x204c53086850bb6)))) (q (q (q (w 0x234c2d3881b1222 0x202440b803706e2 0x25c179880d0cd6 0x48e40e80df101e) (w 0x70410480990f3d 0x5a463a8c0714e2 0x90c25940998fda 0x1a8c30181f70582)) (q (w 0xeb42df85d90262 0x6c6342869b07b6 0x36544a480990ac5 0x264316826a8133) (w 0x205c34d88f30362 0xbcc6ca87ed1012 0x42c1d68097101a 0x17d45ca83ff07fa))) (q (q (w 0x65c0d685810afe 0x203c09185db0a8a 0x203c1cf881d01be 0x204c6b5881301be) (w 0xeba04cc0df101e 0x37e243837513da 0x48c3f683270131 0x3ee1b880fa8133)) (q (w 0x26413a80eb038d 0x19040e341238352 0x2640d485a7053e 0x2cc40641ad81e2) (w 0x194115840d07c2 0x180c303834106a6 0x10c1958107133a 0x202440b8103017a))))) (q (q (q (q (w 0x52c01b881b0c92 0xc142ed84588087 0x10c071832b0c06 0x28044098a610b82) (w 0x8fc106820f0296 0x1dc03981d10f3e 0x48c0d687a30302 0x169c0d4867f03ee)) (q (w 0x10e40380371036 0x1394039c467101d 0x6bc66e835f06e2 0x2ce04c87bd0bda) (w 0x139423a835f00e5 0x38c1478cdd1222 0x6a42d385511852 0x2643de8043122a))) (q (q (w 0x1e7c01d812c80e7 0x8fc12c840303a2 0x204c2e086030c02 0x112a01dc377059a) (w 0x15542028251048e 0x170440886030c02 0xdc429f881301be 0x176c01d816511a6)) (q (w 0x2cc0fa82bf00e6 0x206c3248809102e 0x38c1478807006e 0x6a42d385511852) (w 0x2643de8043122a 0xee03b8023001e 0xd7c4078b911019 0x38c63288d3059a)))) (w 0x6a42d385511852 0x2643de8043122a 0x167 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,6980034645),(3,16980287575),(4,1777731),(5,262462633281657466569179332624),(6,163),(8,8523427204580276338740),(9,123709823836305),(10,119860593524869),(11,12080816263),(12,968354193227153473),(13,119860593524871),(14,15504023733),(15,119860593524883),(16,9798992004),(18,1026920227353051177),(19,4362256392),(22,468400752277233669),(26,8560262142083107954821),(27,16980017204),(28,131407076188334),(29,8523206502904398413876),(30,139649050722388),(31,76473634987712128990503090),(32,8389042212),(33,1040430481580302388),(34,9445881505704490549398),(36,4353895527688987475975),(38,68725651243059),(43,1044953874766004359),(44,35062759915463770825654304),(48,139103724535895),(57,1071983716988166196),(62,1148541614467727558),(65,1013423728363749521),(66,16979255381),(67,876630),(68,113260906021007),(71,123154966773793),(72,127008962683044),(73,81923415244853),(74,450407795855368232),(75,968391029953650740),(76,139653480349748),(77,4362567721),(78,1144045712361316558),(79,9076811516241478590662),(81,8389361717),(85,76473007717344430653874309),(86,9076811514592278274198),(87,4990076945549871644891738849583251),(89,8523427185335869677620),(91,53332018733078),(92,8707894651364148945029),(93,2787925302296982284059550938786404027631575174),(97,1824004582758588422),(98,15053020599040118112288),(100,118209849376915),(106,69825901322327),(107,572016533216698413),(111,574474001996502408340947648564),(112,563013731270434876),(125,77077581330132535361192086),(126,495452590436827177),(128,8449568153646822473861),(133,12080611380),(134,98964436107371),(135,29140346839060),(136,1148557008301678808),(137,609133602681357481412095959123),(138,292768064733552672),(139,314468810091798109047516307497),(140,51130847756321),(142,128105521250471),(146,1108007568553975958),(148,572014334193483838),(149,139102583955520),(151,126459138875456),(152,69827377856572),(153,8302025743848468381841),(154,3635182099913715528865123068074765212919119949),(155,1153045209396535389),(157,98962556821556),(163,468430991934496847),(166,8560320687229130383496),(170,127006345150599),(171,19275956037725488262696618093675855876),(172,572010484829118496),(173,38387674881296076217139245),(174,633902378470275654318923940002),(175,1139528367697362984),(176,140202162405542),(177,9664077865),(179,8389304380),(183,123615100264526885496700934),(185,65894242622850079749456006),(186,68723839148064),(188,1107976775583408181),(189,10773348923201055662084),(190,10773348927599370608644),(193,139654017433791),(196,1031448573777354885),(197,138544169877557),(199,810742502202318980),(200,1040457421292716164),(201,1040449725718372514),(202,1026919682631049348),(205,563010433339228201),(206,9408979014756534509774),(207,88859885123836129285840932),(209,522450546083667988),(210,121510062096436),(213,139102582898752),(217,1035923583082487942),(219,572016533216993321),(221,17593729712135),(222,563005482315620372),(227,140199679279254),(228,5704785942),(234,8302030245798761267240),(237,1144032512986611838),(239,9076694405056497369223),(240,139102583685172),(241,1806001728584532012),(243,1416257951662916387425514779783529018325057580),(244,20771540421461505156066319936027852832),(245,69822255232231323395088406),(246,9298185932827278213172),(247,17614360282423148789742580150055354372),(248,972894630655205523),(249,53330676531248),(250,102266259734690),(252,69825901404205),(256,981897982156013608),(259,8560302678877800636552),(261,105016045478050),(264,292763115857379348),(265,454892702778335252),(267,40546241087151246336802813209816236200),(268,3556909064),(269,15089828501748629897236),(270,572025879132758064),(278,35738154770464),(279,35667149065325183559393312),(280,1031448024491663508),(281,4990022473165680848023557338103911),(282,1107986675551035542),(283,76171329507118304313360532),(285,116556621840445),(286,1108009217821393103),(288,571992889958408224),(290,5922750836580503042458089861316612),(295,287232315396014388202356916228),(297,4612140932571314167849),(299,57177356419089),(302,122106193731489567527477280),(303,68175560081475),(304,53330676514857),(305,1044958823038181538),(306,712789),(309,122060220809414),(311,3726656680787848798228),(315,63775231475731),(319,32988905898004),(320,562979093835259945),(323,3318039),(324,1842008535035191302),(325,14647106643979600658450),(326,123315045764145495862165536),(327,77078282310919730769502370),(328,9335034403677772824780),(329,1044962122512515238),(330,846777897163456660),(336,75566940564456010818404530),(338,631425893670531651777989410978),(339,4686036009553142407215),(340,9076798001593164652711),(342,17114325164),(343,104465954029718),(347,46732801212438),(353,71939609662750368669941926),(354,810740850853576720),(355,9445746396066469290144),(356,1148557009174143191),(357,15436415081),(359,4686022498752313917487),(360,959370087072440467),(361,15101255893),(362,68727664451629),(363,29139809861637),(371,1787975236655292420),(381,118211795656837),(382,1139538264443338957),(384,5111771404985539376780334880956612),(385,8389361709),(391,12819202210),(392,572016533283668015),(393,633902378470275646072787738786),(394,68726725247036),(397,4353900032385777819695),(399,531476439183843350),(400,68726724976693),(401,53332018872340),(402,572024230804701231),(403,98962824921129),(407,981902929958592674),(409,633902377437149884406499500192),(410,69825498570814),(412,468430992874070095),(413,896305396087570564),(414,950348591616016516),(417,1416257951662916387425514779833073013145305154),(419,1459212463857246212),(420,1459221259950268420),(427,47831507533831),(428,9408807865323961450646),(429,37480722248663321169739820),(430,70126110225840185393381574),(434,968382232652865668),(435,1468220762757849094),(436,1468229558850871302),(439,1148557008301646014),(444,981897982155833478),(445,1837514832556367876),(446,138553901154409),(447,32040260876468462656159764),(448,9335151509363517784252),(450,74357535088955371967389858),(451,563013731471810620),(452,1139536064278200407),(453,9335160505567052210338),(454,14363033664),(455,8389042226),(458,38085074320371410448777248),(465,3837197513300155637798),(467,968372886065676340),(468,287234129043011769866664542228),(469,15053020595190753755202),(472,139103657705574),(473,19275956112012469938401830538656104468),(475,69827377619015),(476,69827377635407),(477,756672912958324776),(479,4612235521360984342605),(482,4564069586754678496892740147093556),(484,4353900032386247680047),(485,1076480171736342663),(486,8389304385),(487,77380587633871626778149073),(488,572016533216559145),(489,125909182669013),(491,118207835963539),(492,14698602694),(498,623991906020733451875566714976),(499,38387453479846891496267846),(501,968383332164452484),(502,69827176489054),(503,1010278759624158793230117781536),(504,810701265415307316),(506,981899629007347752),(507,2150175604651639207684296268627972),(508,968375087102476438),(509,1135023662652203101),(512,2147663877),(517,15301681216),(523,1031441974559555670),(526,2535588430354187641121376945315872),(529,4686036009553343733807),(533,64877494984723),(539,557140121178936493741070360628),(540,262470492258846274375257702404),(542,572025879267156034),(546,50583239688212),(547,563003285440168001),(548,572025877991931983),(550,74357756485899307659444392),(553,990910679573102740),(555,8560262142083711967365),(557,98964435615796),(559,117654724190272),(563,51682885550102),(566,495453140394188877),(572,999917878962077846),(575,123709488226454),(581,4612240021110173220910),(584,950368930701697046),(585,139103254085719),(589,572022029969711126),(608,123617018879048883485327364),(625,53332622876737),(635,4686027002354558885958),(648,562985691710398512),(657,563009333559468052),(662,262472306053458114634320543810),(664,563010433339367465),(668,69827377799233),(675,15436906723),(678,302093037177446991626880040997),(679,53332421566496),(680,77077581330112742876848290),(687,10134233141),(690,1062977070777794724),(695,2150175607069896720337864199553028),(696,522468140014272531),(697,2576168108166656024956687278940204),(708,1071984270166769830),(713,105014165512252),(726,14905541226988472623148),(729,9445746394417000456352),(731,8389304373),(732,4538430527368699109414),(733,572014334193680422),(744,13429788191944442740780),(747,314472437348917348592530284582),(761,131407076245678),(762,139654017433774),(774,4990044759106894469259077324824638),(779,63778788745301),(786,68726725287996),(791,92368640942129),(798,270245116848013317),(803,807172572984498698003656917070),(846,563013732343971891),(855,6788973833459308675159),(858,544758907138607916221928480809),(860,55528894382085),(864,46733271195701),(874,69826371108926),(875,127008492937429),(876,495455339618344997),(880,727940178934488086356751859717),(881,9445881522749001294014),(883,1153061708313116862),(891,1139531116745236676),(892,1769950938648330244),(893,1787965337157812228),(896,1823994134176776196),(897,139104663273524),(898,1842008532686258180),(902,3350793),(905,3318029),(907,3173137230899041058820),(909,3350807),(911,563003285440184340),(913,3219749),(914,3252517),(915,37782953658532082238308398),(917,3350821),(919,3252519),(923,1769972931565568044),(925,1783483730447679532),(926,59380607868976),(927,1819512527466643500),(928,1842030525603495980),(934,35737148137504),(941,3252549),(942,3318085),(946,3318087),(948,224307217989731),(949,468418345939894319),(950,14610298737421724516418),(951,10884011393588319059984),(955,436899746557763616),(960,756685010740740136),(965,1643868844672458756),(970,963850593599782998),(972,1008886589873487968),(977,810728206269186100),(984,8389402718),(989,53330676514864),(991,125908511531156),(993,42374132388109498713428382061674905670),(994,69825901404198),(1007,572025879535558743),(1009,4649079464411789738028),(1010,8389402704),(1012,1342316552),(1029,3984965149811403989012),(1036,4353900032388126728239),(1053,4645206653715735568190285802274876),(1055,7268503610982702424105),(1059,9335065928322052685958),(1063,19275956037725488262696618095085256710),(1067,563005482785480745),(1073,15436906601),(1080,468418345805676589),(1086,53332018733109),(1099,47831507435527),(1101,3837242549296160636935),(1104,572025880072405054),(1110,10805747734),(1114,9408839395470833500310),(1115,572025879938170940),(1116,4353900032388126597161),(1120,4353927054535982620742),(1124,9408979012007419617453),(1125,60480052396080),(1126,140200081932438),(1127,140200082030742),(1129,127008962699433),(1130,1017869596650635304),(1133,1040450275608510614),(1134,572025880072536158),(1137,1107986675349504063),(1138,6510256196),(1140,572025880072536126),(1141,9445881522748867313852),(1143,122060287959175),(1144,1035953273654026336),(1145,69827377872958),(1149,68727664844860),(1150,5922721126019523290836145675747332),(1151,262470492037476332793191841836),(1152,6510190624),(1156,1148522370933604502),(1159,1108004270019068039),(1162,140200551743650),(1168,572022030372397118),(1169,116010826121366),(1172,522464290582978580),(1173,1148557008301629628),(1174,69825901346878),(1176,69825968529475),(1177,69825901404230),(1180,68726255484988),(1181,88515048603696),(1182,35738154696721),(1186,572016533283807279),(1187,2150190453584401461496005454520324),(1189,1139514621721690274),(1191,70126184012817578937352326),(1193,37783211994028203464687652),(1197,468429892288651341),(1198,9076897063741395484820),(1199,127008694296791),(1200,57180980633648),(1202,3837377660034230853670),(1203,454892702644117542),(1205,69827377856604),(1208,53332018872373),(1210,563017031415767085),(1211,414377898519330836),(1212,563000536660975669),(1214,4612235521359776161861),(1215,1098981675520925860),(1216,9194446868),(1217,9445881522749001416894),(1218,6641584539998488272936),(1220,4612172464368527114300),(1221,563013731270418492),(1223,15906668685),(1224,4280027468455894876180),(1226,46732801359908),(1227,98966181159044),(1228,981901830581166144),(1231,53332622876704),(1235,9999482902),(1236,572024230804594735),(1242,1319609671501783044),(1245,7181180969),(1246,65894242622850078675615876),(1248,9224480056518695886995),(1249,127004800712744),(1250,126455917649972),(1251,53332153114677),(1254,1013430876867526816),(1257,130299510718512),(1259,8389140528),(1263,631424986976103888759909777558),(1264,4353927054535982473286),(1265,495453140528324615),(1266,68726255534148),(1267,68725181661204),(1270,118761685827731),(1272,4353927054535982620710),(1273,74356280539201229489848452),(1275,314470321470415540720478142508),(1277,69521019982594984262156422),(1279,4362256404),(1282,626468994951359375908892221589),(1283,1148555906038276244),(1285,563007134804508708),(1288,69827377725500),(1289,3136216737647807332357),(1292,16913170549),(1293,9076843046387410083975),(1294,1112516666678870180),(1295,69827377815646),(1296,1148544913941799047),(1297,9408852906269715513494),(1298,8449437547608159715461),(1300,77380661434328480975593634),(1301,76473819184912146277613718),(1303,8560329700476370092167),(1304,9408852906269715611798),(1308,9408965512753543241791),(1310,1107986675349635135),(1312,15101255815),(1314,1148544912465641617),(1315,14228299911),(1318,1135033556780195901),(1319,32040223973969267557703684),(1322,9408668237791386419350),(1323,15302557813),(1325,17114833121),(1327,138548599619708),(1328,125356406022196),(1329,139653278580841),(1330,138553766936681),(1332,16913301621),(1336,57177356402705),(1340,6493974569610130817105),(1342,9002857885867424759941),(1344,4612172464368527310884),(1346,46731995906055),(1347,53332018831392),(1349,486445941139210276),(1350,382843355748802580),(1353,752158315597078564),(1355,9076838537839242789014),(1356,15053020599039849799746),(1359,17114521813),(1360,2751725573),(1362,125908847091925),(1366,307042076661112988414421516332),(1368,522470889196527684),(1369,69825498669088),(1372,53332488609824),(1374,302093037177410952383628197925),(1375,130307430523052),(1379,119860593524800),(1381,4362567697),(1384,1040435979876712614),(1386,563013731270271035),(1390,138553766772803),(1392,69827377799228),(1395,68727262117947),(1397,1139531666433941652),(1398,262472305868950137102397882384),(1399,9408965508355497582782),(1400,8560329700476840444040),(1406,1135025313731870844),(1407,4612208486566060204064),(1410,46731995906053),(1414,815242802086527040),(1416,1459212464192790532),(1417,1135029716073300092),(1421,787368252881811658530735210542),(1423,118210252128422),(1425,69826908086366),(1427,69825297129531),(1430,134702322122836),(1432,1031448024491663570),(1438,572025876515348512),(1440,522468140014297107),(1442,468429889805295621),(1443,127008023158934),(1445,76170185763930494244798588),(1448,8389140497),(1451,572022031244574779),(1455,563003286044188704),(1456,116006262112341),(1459,981902380337037398),(1460,4649056922773817245740),(1461,118761685926023),(1462,563013731203326020),(1464,68725987065921),(1465,122408425186410819356295234),(1466,119688342092277903713206338),(1467,1004420928631717972),(1468,140202162454706),(1477,1044953874766020741),(1480,47834460635158),(1481,140202162454709),(1484,8389304402),(1486,116556017926211),(1487,1468220762757849127),(1489,4353900032388126875727),(1493,563017030878896181),(1494,101166210342935),(1495,9445881522748464136354),(1499,15302197353),(1502,6510313489),(1503,51682885648406),(1505,69826236964912),(1506,572025878461734974),(1508,9076770979996407218326),(1513,6510329941),(1514,69825297277007),(1515,77380661294714143345311906),(1520,563003285842878496),(1521,522469789684899860),(1522,16913301571),(1523,5704802357),(1524,15053034108739421585474),(1527,9003002018649834406021),(1528,6509740052),(1529,6510256150),(1531,3557031958),(1532,6509994006),(1537,7248584771),(1541,1148545463832297679),(1542,55529833930793),(1543,69825498636355),(1548,1031443076219551892),(1550,2150158270771006118243477641109550),(1552,1062977070777933988),(1553,9076770979996205965462),(1556,1148522370530853014),(1557,130307430326444),(1560,9003074084491283415253),(1561,139102651064525),(1563,118761685901447),(1565,14227628085),(1568,32988906012692),(1569,69827377815614),(1572,572022030506639422),(1574,454892702778163205),(1575,495453138984640553),(1577,1062977070777794597),(1581,9076798003793396162710),(1585,727944410248868925175312482310),(1586,127008962560169),(1587,968378385436033174),(1588,140204511707358),(1590,1148557009039925461),(1591,262473513614020486333089488900),(1592,1031425481885646996),(1596,123709689569415),(1603,75566940623003356736667826),(1619,57179973738535),(1625,9297974255951700541564),(1627,2576128491667288936085707345477676),(1628,140204712927454),(1630,53332622811168),(1632,138546250604636),(1633,19275834343267866352692088810019897350),(1634,32038674249289998237229062),(1635,1008926177124515936),(1636,9076798002144061571219),(1637,122060287959187),(1639,17047535735),(1640,4686022498755199959119),(1642,125906699329705),(1646,9408965508355497230498),(1651,140200551743552),(1653,572025878663061566),(1656,32040297760945562395926534),(1661,1076464776895651990),(1665,563013729055580196),(1666,77078319285480922248118462),(1668,1476534280),(1670,5132053815797784654234915712122974),(1671,36876591452319023966339091),(1672,495453138984509485),(1676,563013732344258651),(1678,69827377872990),(1684,4280113054993776877613),(1687,6789203551128319410278),(1688,122060287959238),(1689,35736879530001),(1696,46733808074805),(1697,33551491928950896100589612),(1700,1328598175166021636),(1701,1144040764491153513),(1702,32946955232168386186657838),(1705,1842020080779714564),(1707,3837377684775725506565),(1708,3689713644246086500356),(1710,572022031244599355),(1712,287229897581282183179411701764),(1713,29140078370836),(1716,19275956109533567250093589241644040236),(1717,130857387729111),(1718,3910998008641085620268),(1723,486445939729899561),(1724,3837206520499544596488),(1725,468400752277356551),(1727,981897982156111924),(1736,1148544910921973926),(1744,14905446628856040955950),(1748,30225949706237499448532996),(1752,5839167529),(1753,1035953270701236276),(1755,69277554835520),(1756,2515288692008095909553917974298668),(1757,1031449124270817376),(1763,168798333088767689023755923556721563631657),(1766,382843355815747604),(1767,138001461330070),(1768,495453137709432877),(1769,123709689569413),(1771,35735604437000),(1772,1842030526073356337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4405a82a11019 0x2884059835f0f46 0x38c147867f18ca 0x6a42d385511852) (w 0x2643de8043122a 0x96416281d08167 0xec3018195047e 0x2cc4098a610b82)) (q (w 0x169c0d480730bb6 0x10c40380371036 0x64530803a80e7 0x203c07b80ef11a6) (w 0x24542a88c2900e6 0x2643de85a70086 0x116a01dc8070352 0x10e0f18751061a))) (q (q (w 0x1fb4039c25513ad 0x78440d88070076 0x4419388128167 0xf646bf40118fda) (w 0x2ef43cf8075029a 0x204404c85451816 0xc9c40985a301be 0xdc4007803b0fda)) (q (w 0x168c06f88110976 0xdc440d83271026 0x3c01d87ed006e 0x3d402240b5901a) (w 0x12042c086ea808b 0x48e34886f281bf 0xec05980110169 0x120421a81908023)))) (q (q (q (w 0xc9c409851706e2 0xec3f680990cfe 0x460598011074e 0x42a01dc3050465) (w 0x116c40d4099879a 0x2dc2059c09703c2 0x78440d880f09da 0x2d604c880d012e)) (q (w 0xc240fe8cb70ae5 0x205c22d89d7060e 0x12dc26586851012 0x205417888b70262) (w 0x206c324880f0022 0x264406809703c2 0x202420e83f0812f 0xdc40d8649029e))) (q (q (w 0x2a7c40784e709d6 0x204404c880d103a 0x2dc440880970276 0x42e40880371036) (w 0x130c17881e90a55 0x2f8440484eb025b 0xdc40d8649029e 0x1c0c26b82a4806f)) (q (w 0x884112857a8277 0x52e33683c90656 0x50456a8aff0729 0x192440b84ab05e2) (w 0x42c272813b1036 0x203404b881d0cf6 0x31a20a6c7bd0132 0x176c1a084510c52))))) (q (q (q (q (w 0x36cc2a088c113ca 0x12240a68b311026 0x42c272813b1036 0x203404b881d0cf6) (w 0x205433687bd0132 0x22b4229414d8022 0x27941e283410a6a 0x122459888130a82)) (q (w 0xca4111848a82cb 0xc540a08809065a 0x59425582f10d4e 0xf8c04f880f08c6) (w 0x4440a814d06be 0x139409d881b0c92 0x25c40e867b0216 0x27e3de8099101a))) (q (q (w 0x42c04c82d31019 0x271433d87c28277 0x119407183190c3e 0x4440a866d08ce) (w 0xe4c05e8980829b 0x2cc41a88c19034a 0x2bfc02141658912 0x2f422984ab15aa)) (q (w 0x18c0a08109045e 0x271424488170726 0x5341af81651026 0x25c40e809f101e) (w 0x4ec0f0881b0c92 0x42c00888150cda 0x7b2021c099101a 0x10a0c8c8130a82)))) (q (q (q (w 0x5940c88341078a 0x264406814d06be 0x27c0858097103a 0x4ec0f0881b101e) (w 0x20742858011102a 0x10da021c10b012e 0x1e8c1a98393034a 0x11a4272843101e2)) (q (w 0x19b4235835f0912 0x203c0f0881b01c6 0x20540218421085a 0x25e0088099101a) (w 0x38c04b8063004d 0x1dc15e89fa804f 0xaf44914097801e 0x25c3d1807100aa))) (q (q (w 0x10c21880110f7a 0x25e0138099101a 0xe641c983510b55 0x18d43de82bd13e6) (w 0x25c24480110c86 0x10bc21887a318f2 0x27e04c880d0086 0xc1405983191039)) (q (w 0x1e8c04f81a70572 0x10c21886430c6a 0x27e04c880d004e 0xc1415c811d0565) (w 0x3c1a9894f08b6 0x18d42448097013e 0x78440d80110c86 0x2644068043085a)))))) (q (q (q (q (q (w 0xc64682400f804e 0x10b40f0863b0c6a 0x207404c880d0086 0x176c0078811016a) (w 0x6244098db313e2 0x19b40cb81a70f46 0x10c431f8011102a 0x9e04c880d0086)) (q (w 0x10840718037177d 0x2034021842d101e 0xde00788110132 0xdc05a81c71039) (w 0x3c40880430c86 0x2dc440d4027804e 0x2034021842d03c2 0xde00788110132))) (q (q (w 0xc6463482bd0899 0xdc27284ed103a 0x190c31d86350022 0x2034021842d101e) (w 0x9c00788110132 0xbc1a4400f900e 0x9e0a4812c8023 0xe1c29583df0259)) (q (w 0xde06687e8805f 0x180430281fd0015 0x10e5e988688017 0x25f204bc66d082d) (w 0x36c5a540998786 0x2ce0038388813f 0xe5a05ac24711fd 0x13dc1f6410b8326)))) (q (q (q (w 0x4ee503800e823b 0x1154229842f1331 0x21cc1328864829b 0x626255825282cb) (w 0x12ac350883f08a5 0x65605f856e8323 0xdfa0d2c3df0a55 0x130c02641ad9572)) (q (w 0x1ec2026c38f05ee 0x12141c541af89da 0x7061348d0e8363 0x15602f80550725) (w 0x17e07b80ef0041 0x21b20e8c2f70261 0x25da0eec66f0cda 0x99443341e181a6))) (q (q (w 0xd0462941e390ea 0x2b419741e98b7e 0x1a0424380ef13da 0x21b4132885e83db) (w 0x836101827e8413 0x21a2107c2f50262 0x3a408242538926 0x6c634081b084b3)) (q (w 0x21aa0d6c4bd0359 0x368412e40b38166 0x304661425d8482 0x18745d540c18506) (w 0x202c05e8190851f 0x1d020c8c1711502 0xa3c141429f85de 0x6260c486b4851f))))) (q (q (q (q (w 0x3a150c21b0519 0x19444a94025804a 0xe1c09642a58b82 0xafe273831e825b) (w 0xc5456a85c70169 0xf2c1cc40b584a2 0xa42162c3970b12 0x5400d801f0032)) (q (w 0x291200cc4d909ae 0x286c517429186da 0xbce6e98b8a859b 0x2b1a185c1830b11) (w 0x5ca186c4190826 0x5ce20c841318f2 0x200a00ac0151379 0x16c162431f85e2))) (q (q (w 0xc7c3f742c580a6 0xcde1788824864f 0x6e00f801b06f1 0x7e41180851049) (w 0x6b219fc5e30e4d 0x136c00d41ad8286 0x106400d436d89a6 0xdde21a8cc886eb)) (q (w 0xe6c1bcc43102e5 0xdfe1a883d31662 0xe1e20f8b510f39 0x134c32f80bb08a9) (w 0xb944fb40bb8d26 0xe2e53e800e8713 0xea21cac2650fe9 0x33447284bd0eee)))) (q (q (q (w 0xde429a43978ffe 0xde61e984891662 0xe7e2e286d90aad 0x30c21d3c64d072d) (w 0x17043fd86630a8a 0x1a6c19343af8b7e 0x9c6138800e878b 0xf2e2f289a90c09)) (q (w 0xb8c1338ae10181 0x30634282d50c9e 0xf8644a800710c1 0x2f0a1f8c5950d5d) (w 0x32c10843ff8406 0x5fc00742118282 0xa5e14b800e82ff 0x3a14dc29b001d))) (q (q (w 0xa7400742998532 0xa5614a800e853b 0x3a06dc0db001d 0x198400740dd81ba) (w 0x105e333800e881b 0x3a20ec665001d 0xaec0074185830a 0x9b6136800e8577)) (q (w 0x3a0c3c187001d 0x9e415e418d831a 0x63e13c818e857b 0x3a17fc2ff001d) (w 0x25fc007442f9192 0x112e13c8984886f 0x3a226c95d001d 0x252c0074237846e))))))) (q (q (q (q (q (q (w 0x1156514800e88a7 0x3a11ac235001d 0x2cb40074459944a 0x11865c9800e88b7) (w 0x3a1c2c385001d 0xbec0074469940a 0x11ae638800e85f7 0x3a237ca2b001d)) (q (w 0x2c3400744719966 0x11d666a800e88e7 0x182189c313001d 0x9e44cb406184f2) (w 0x7c60f8800e88fb 0x432168c2d1001d 0x2e4007410d84f2 0x2ae055800e8173))) (q (q (w 0x5a10bc279042d 0x404007401784f2 0x7600e800e8203 0x3a13cc3f9001d) (w 0x27c0074097812e 0xd144948c4c801f 0xac0148990813f 0x22841f4852c868b)) (q (w 0x9fa1fcc6850da2 0x1e52241c0d91426 0x15da245c0f101d6 0x26a460e448d8c3e) (w 0x33443018d190582 0xefc46e88f30262 0x127e34286490cd6 0x19dc37581230dcd)))) (q (q (q (w 0x674151847e8247 0x104c1ba44a186de 0x104e2438af086eb 0x16e2253c2eb1595) (w 0xb7c14f44a98c26 0xb0c15586ea853f 0x11dc31d84790bd6 0xa3a161c3710cfa)) (q (w 0xcc19d428f8caa 0x10c40b98391002e 0x2cc41a8837f0462 0x132c4b5401787a6) (w 0xcee22e81aa82e7 0xdfe43f82d310e5 0xb4c0d5443190ca 0x6c442d44ad9046))) (q (q (w 0x10c425687d510d2 0xcee19d88308863 0x72c22b44318862 0x190c63382b30366) (w 0xcf4186801506e2 0x332c62d847908f6 0x3d42438a4108fe 0x7c41385050d02)) (q (w 0x10c421d88310f82 0x56182821f0612 0x2b1a0e5c01d0049 0x34c2186c4d5099e) (w 0x10c62828371090e 0xc92199c5030665 0x13ac09644578cd6 0x1fdc3fc83270a4e))))) (q (q (q (q (w 0x135c129412d8c92 0x17602e81de895b 0x820efc0bf07ed 0xfde3df82fb01b6) (w 0x12be14580bf0435 0x3946a9828b07dd 0x27fa258c9011542 0xd5c48084b103be)) (q (w 0xd5c14441df9542 0x2784232421b8436 0x12c627585df06c2 0x12ce0dc89470509) (w 0x5243f8812d1005 0x200c26187f90fde 0xde43fd412d8a36 0x2b5434484ab11f6))) (q (q (w 0x18bc0a9832916d2 0x5041968251048e 0xbc432487b90ffe 0x200c28586c70fde) (w 0x9941dd437994b6 0x1a9c34380b48777 0x1ffc3f7832713ae 0x12ac32488030fe2)) (q (w 0xf6c00381530266 0x2d616987f70776 0x1fdc1dd8b510fdd 0x2d605a879d05a6) (w 0xebc2728a1f0ff9 0x201437781310a66 0xf140ea800706f2 0xb4c3fb83bb016a)))) (q (q (q (w 0x1fdc1dd87ef070e 0x4b205ac48905a6 0x2d43fc800708ba 0x9c1ef8b70825b) (w 0x130c35386870a56 0x1fbc0a78327004f 0x1a6c05a87f90fe2 0x1ee40d840b58c92)) (q (w 0x4b43fb80b51006 0x4b61ba8532816b 0x2c7c662815b04d9 0x89c30e830500a2) (w 0xfb436a811d032e 0x19342ca85bb164e 0x19c405a87f50ffe 0x144662411d8bba))) (q (q (w 0x1fdc08e87ee80a3 0x4ce05a87f504ca 0x1fbc05a84e30fe9 0x19e4281815c82b7) (w 0x1ee40af865d0dda 0xc9c0b3415d816a 0x57e40180b50fea 0x1fe4099880502ba)) (q (w 0x138c3fc413382b6 0x75613287f682b7 0x1fd2193c0b50fea 0x56e3f780b502b6) (w 0xe443c0834d03d9 0x121c1ba82f3059a 0x168c2a287b912be 0x56c0f6c3710cfa)))))) (q (q (q (q (q (w 0x4ce09987fd064e 0xe5a0adc37107b1 0x1fd432687f9029e 0x8041ed87ef016a) (w 0x7b42d1854505fa 0x112c00e415b82b6 0x1fe40ad88030976 0x56e05a87f503da)) (q (w 0x4a20f6c0bd0531 0xee2ee86710076 0x19c41e58ca70951 0x45419442fd8bba) (w 0x2d426487f4822b 0xd3618487ee864f 0x13941bcc6810465 0x2dcc3fc8487060a))) (q (q (w 0x310c160834d0e7e 0x1fc43ff85dd077e 0x25ac34286a7040a 0x19c405a87f50c9a) (w 0x56c3fe8133064e 0x11dc1af803a864f 0xe04318863b090e 0x2e7c254403b8d86)) (q (w 0x1cdc36881290ec2 0x35c18e83df0253 0x16fc5e18601128a 0x13943ff8d5d0076) (w 0x177416c867108ba 0x19c45ab81288077 0x26a411084a88253 0xec3f7434d8ce2)))) (q (q (q (w 0x19740ad87fd0266 0x4d201dc3271006 0x1d041ad876117d2 0x2dca09ac64d0e6e) (w 0x180424387f90812 0x16b409a86810466 0x4a418287ef1aba 0x117427287f10ffe)) (q (w 0x177433880b50fea 0x4c31787ee826b 0x4d427789610ff2 0xf7c6888960826b) (w 0x10fc00884408467 0x2dd41a1875b0c3e 0x177432686710a3a 0x273449d87ee8023))) (q (q (w 0x232c20180110ff2 0x1fc43ff85cb03fa 0x1fd42ee823308ba 0x35c3f741fd816a) (w 0x5436840d783fa 0xf045568011092e 0xbf41a683df1786 0x1ffc2ee80d7026a)) (q (w 0x2d43fa845d0fe2 0x4cc2a4803b0ce2 0xb2c193815b0ffa 0x28e4195401182b6) (w 0x18bc3fc81511196 0x100c1fa83750f3a 0x174c10b80aa8077 0x18fc1b5832f02be))))) (q (q (q (q (w 0x18b43dc803b06aa 0x19e43f7863b0866 0x56c3fe8011100a 0x1e72055c13309ca) (w 0x38c03180751bae 0xec05584790726 0x19e409984e506aa 0x10cc31d87ef100a)) (q (w 0xee0ad87fd0022 0x10d401d88ef0679 0xee09984e50f72 0x57c0ae80b70ff1) (w 0x2d43fa80e30fde 0x4cc272803b116a 0x692008c011100a 0x2d43fa83a7097a))) (q (q (w 0x1fe43f7814f0077 0x7540998011090e 0xe52008c0b50fea 0x3bc24040ab816a) (w 0x267a05bc681086a 0x2d43fa814f0076 0x11141de83a88077 0x4ce01d87ee81af)) (q (w 0x2d43fa831f01c1 0x11fc10040e18d36 0x200c07184d909a2 0x3343f780e113fe) (w 0x1fd432680110956 0x1fe405587f7016a 0x16ac1ae40118266 0xeb400880b50586)))) (q (q (q (w 0x445db40e186d6 0x27e06c809e8267 0x24cc2ee83e303cd 0x150408e81f9045e) (w 0x1fdc00887fb0ffe 0x36633581330156 0x38c21088db0ff9 0x5044ff844101b2)) (q (w 0x443fd8657019a 0x1fe424380b50fea 0x47605587f70076 0x1fec401831f1271) (w 0xfcc07040118022 0x14ca070c0ab0fee 0x44407083750032 0x140c00882c90dda))) (q (q (w 0x1fe4243811d100a 0x4605587f70076 0x140c37681110259 0x3643fe4019890e) (w 0xdd43ce895f028a 0x200c00c8805083e 0x12ac05a87f50992 0x1fdc01d87f90022)) (q (w 0x38c0e440e18156 0x3643fe837108f2 0x20142438535027a 0x1fd426488030032) (w 0x1fe400884ab016a 0x38405587f70076 0x1fe405587f70a0a 0xdea008c7ef0076)))))))) (q (q (q (q (q (q (q (w 0x155c01585c30e0a 0x2afc35f402b8ab2 0x1c0412e403b8d7a 0xc2465b40ab85ae) (w 0x310c50f83bf1aba 0x2d634289750bba 0xee42f384f307cd 0x38623a801081b3)) (q (w 0x21d2088c4c307f5 0x1f208ec867010a 0xed426e407d86e2 0xc036412d875a) (w 0x75c008413381d2 0x5160c38010826b 0x18920a8c5950009 0x74c008415b85ee))) (q (q (w 0x14542878cc682bb 0x30cc05d832e82bf 0xc9205dc373085a 0xf041ad4187802a) (w 0x8441118156834b 0x40c19680470652 0x32c174864f0212 0x12741ea8b668393)) (q (w 0x260c37186bd0d7e 0xcdc4398691081a 0x1f8c29841d385b2 0x23ac10a843683ab) (w 0x1bb41b782ad08aa 0x99412f41d7881a 0x7f613283e083cf 0x57a100c0f50915)))) (q (q (q (w 0x163c19c415f8a0a 0x8ce31b82a8842f 0x340a086c5b50219 0x12242d9425d8caa) (w 0xaa63298b6c84bf 0x108a153c673054d 0x165c45c42c38ce6 0xb2e37683128593)) (q (w 0x10e2057c0b1015d 0x196c04f40b18662 0xc4e33a84b0813f 0xcfa112c2250699) (w 0xbac147431f8bca 0x37e33b80de851f 0x362167c685059d 0x3441a240d986c2))) (q (q (w 0x5e244801681a3 0x622024c5410091 0x60400841898322 0x5fe0bf80108303) (w 0x420c8c5a50021 0x169c00843278b52 0x1e603c80108663 0x42038c0710021)) (q (w 0xaec0084185830a 0x6860d080108577 0x420d4c1a90021 0x69c008407780ee) (w 0x73e0e78010834f 0x6ca008c1cd0021 0x6d40c741b3836a 0x7360da85aa831f))))) (q (q (q (q (w 0x6b20dac1b50579 0x19c405a41ad819a 0x158410a818e816b 0x6a42c3418f8ace) (w 0x198c2b442158cfe 0xce61078d6c857b 0x15c2055c3570155 0xa4142433f8c9a)) (q (w 0x60a1a1c0cf020a 0x2dc15c83fd01f6 0x19042c4802115fa 0x59434083710b0e) (w 0x9ac28a8182816f 0x5720c1c165163e 0x3ec15682a30302 0xadc15d40fb80ee))) (q (q (w 0x3ec15c82b101c6 0x1624432814f0306 0xdc42c3863f0c82 0x20c41f281650d02) (w 0x2de0b28371016e 0x72207dc4170539 0x57606582e90c7a 0x214444a81818282)) (q (w 0x2a419188648307 0x11c0348717024a 0x32c0a181090206 0x1c02092c45d10a2) (w 0x11ea0e4c0c30ae2 0x23fa151c4810706 0x12fc277851d0796 0x1fc0d943238d0a)))) (q (q (q (w 0x117403083b080ff 0xc14320860c868b 0x7ac07182af056a 0x6220f5c67f0352) (w 0x2e2c01041898b82 0x151404e83f3059a 0xdc433e8d6b0b46 0x12c0278104813b)) (q (w 0xbec0f887988097 0x191422783d6809f 0x9d419784a3094a 0xa8c3cc8bc90a8e) (w 0xd4c1a583650326 0x10b45b586810faa 0xcc41b8810a820b 0xfdc082804e8217))) (q (q (w 0x21fa027c42d16d6 0x51423541058926 0x66c114896484eb 0xb8c0d1419b8486) (w 0x9740b783aa8347 0xa4a0b7c7270b8e 0x73a114c1a90322 0xda0e7c2b10416)) (q (w 0x20403f403780d6 0xb1c284801a80ff 0x14dc26783748103 0x10da12ec4890a76) (w 0x238c194429382fe 0x145c18c89de8547 0x3dc13c42c78cf6 0xa4a07bc2bb034e)))))) (q (q (q (q (q (w 0xa4e20682bb05fe 0xea166c45f1045 0xee22a829301c2 0x11628b83190089) (w 0x34348840d0075 0x37641d5403b8576 0xcbe15d846085f7 0xaa21a5c1fb10e1)) (q (w 0x7a422242a98692 0x12ec06981e10a46 0xd3652d816483d3 0xa721aac3630ae9) (w 0x59c418435d8c86 0xdbc2c9833286c3 0x25c2199c6ed033a 0x3440238717084e))) (q (q (w 0x4f415bc2b70212 0x3d43798691058e 0x117432780d3008a 0x4f40ae436397ce) (w 0x3d43798691058e 0x21c1b18827008a 0x2d821b1cbe708ba 0x67400c823d0956)) (q (w 0x154c6d440198cf2 0x9fc54684c50406 0xbac4bc828f0906 0x640c1819d81a6) (w 0x62a101c3630c9e 0xd8c101864f0032 0x62e37980448033 0x20d4430814f02b9)))) (q (q (q (w 0x80e00c885b1046 0x18846a183550e4d 0xa3c0ab84b70996 0x32c051838f0346) (w 0xca4196822304a2 0x332c01080230282 0x121c41a886111de 0x2194336864f0b2a)) (q (w 0x80c24385030666 0xba400c882310be 0x21a200cc0191046 0x67443f402390fa) (w 0x640abc87d04a6 0x8f62db81648407 0x80c0cec19d0699 0x7c11e42038032))) (q (q (w 0x57200cc0190406 0x2da20aec83510c2 0x80e0d182830636 0x64411814102b9) (w 0x7b20aec32f0033 0x38c0d0810308a6 0xa4c1568a550562 0xaec136867b081a)) (q (w 0x2f40bf829483db 0xbc1d48bd705b2 0x111c5af840509ca 0x7b40b286f30976) (w 0x9b415d8141150e 0x20e443787d10032 0x57400282cd10d2 0x2646a1402f8c9a))))) (q (q (q (q (w 0x10940898ae70606 0x2e6426484450c36 0x44e40f882b019a 0x59201dc6ed0075) (w 0x574166803b079a 0x4d2017c019005e 0xcb4084823f00c6 0x38413a82d9017a)) (q (w 0x1c7a09ac2bb028a 0x8220f6c4bb1316 0xbe017815d0b2a 0x3cc523835d0901) (w 0x5242a740f386e6 0x1a1c26580b084a3 0x23ec18a8031042e 0x165443089e5054a))) (q (q (w 0x2c642e85c10a82 0x82e155820b0021 0x116437d804910b9 0x100401080bd017e) (w 0x38c02d80eb17e2 0xaec18c88cf0562 0x9443b6867b04da 0x20d443089010626)) (q (w 0x165441181410cda 0x2c419381348093 0x216c01d88650476 0x208c00c81410092) (w 0xbc0ae885910be 0x21e40a888688033 0xee2db887e805f 0x5e2024c1431201)))) (q (q (q (w 0x19040b0405b8cee 0xdc419881a9042a 0x2fe0ab80b18032 0x7c20581e91061) (w 0x2c405f8827059a 0xcf200fc0190662 0x288c1798435058a 0x121c4af837100fa)) (q (w 0x64198819d00fb 0x1f41c6801f001a 0x640068331003e 0x1084066871e803f) (w 0x1c403b802080fb 0xaec0d48d9080e3 0x7c03bc01904da 0x6a4327805a803f))) (q (q (w 0x6600f88230032 0x180c300823f14f1 0x6600c8076803f 0x79418b8cfb19b9) (w 0x2bbc01c823280b7 0x145c02d82af1212 0x340da831901ea 0x8c01cc6910032)) (q (w 0x1140174023810a 0x8e01186f310fa 0x2092022c1cd0735 0xe601180850072) (w 0x16e07a86790249 0x4e46e7807f0111 0x1de07a82c706b2 0x145c00c85b700b5))))))) (q (q (q (q (q (q (w 0xe601c823d0072 0x209a02dc0c7067d 0x1da011c0390046 0x8e40d940398632) (w 0x17602e86eb1852 0x36dc0c185031971 0x16dc011851b0d8e 0x1fe52d823c80ef)) (q (w 0x37a011c0770046 0xc645bc88cd0c86 0x145c34881b501ea 0x8c43e883100ef) (w 0x1f413540858032 0x8c042851706e2 0x6403b802280fb 0x8a01dc07d0076))) (q (q (w 0x2092011c03b0862 0x36c4011886910fa 0x8e011807f0032 0x4b42f9821f1ad1) (w 0x176c30185bf0d86 0xb6416e830515de 0x8b43a6832b07be 0x138c4808b9d0a56)) (q (w 0x95432684bd0292 0x1a4400c85a11376 0x1c5a01dc023081a 0x16fc36184ab067e) (w 0x19c57785db0c06 0xcac08482d9060a 0x3344ff8aa1045a 0x117401d883d0282)))) (q (q (q (w 0x1a4400c85a104aa 0xee28b8023081a 0x2ab42e8878b1561 0x232c3018405040a) (w 0x2c4c37340778c9a 0x2a1c18280770bb6 0x1eec0f98b050a92 0x21443798025029e)) (q (w 0x95401d887f1122 0x168422e80230d8e 0x20b430b403b8032 0xec413803b0c9a) (w 0x8c0e580188077 0x2a5a03ec03b08ba 0x40c22080e30842 0x16fc36184ab019a))) (q (q (w 0x193409185db0c06 0x8b416c86910cf2 0x168412a832b060a 0xec00c85170282) (w 0x1f44138023081a 0x1f40e5887e80fb 0x6422e80230076 0x1f634d818a8077)) (q (w 0xe400c403b8076 0xec218803b0a06 0x288c31d805c8073 0x17628186791462) (w 0x17203fc4a103ad 0x33413689ff01c6 0x17612a832b060a 0x3402e807f1061))))) (q (q (q (q (w 0xec01c8487027a 0xde202ec0190046 0xc145b4866d0bc2 0xcac16f82ef149a) (w 0x21c2d08255045a 0x174089869b08ba 0x140c33c864d0d8e 0x16842438039027a)) (q (w 0xec21880190076 0x10c4b080588073 0x21bc12a8141150e 0x16843268db110d2) (w 0x36c4412403b8032 0xee00c80390076 0x19c0be81c90e51 0x180c0e181bf0d42))) (q (q (w 0x2da411582270a62 0x10e160825505de 0x10c0b286ed03a5 0x8b41958305160a) (w 0x20e42d0864d0d8e 0x50433d825510de 0x8c00c8db1104a 0x216a011c0390076)) (q (w 0xba400c802304c2 0x6fc0b480f28073 0x58410f82270366 0x72c3a68b7716d2) (w 0x8b419582d90582 0xe4136814108b6 0x11742d088610d8e 0x6412a885b0cf2)))) (q (q (q (w 0x8c411807d0046 0x296c03988648073 0x208c01180190072 0x86c14640398046) (w 0x21840a781de8077 0xe442d8859106a 0x8c41180230032 0x89c29888fc8073)) (q (w 0x1cac14f802d0456 0x1eec14682a105de 0x168412a81f3029e 0x2a6467884c0805b) (w 0xe2021c4050812 0x275c011886514b6 0x208a01cc0231046 0x8c00c803904aa))) (q (q (w 0x8e177809a8033 0x9a01cc3490885 0x42013c14905e2 0x21fa008c23f00c6) (w 0x2a7c00c405997f2 0x1f60c1883080bb 0x155203fc4bd1ac1 0x68c19c40859892)) (q (w 0x151c05740898c9e 0x308c6198aa50036 0x24e216847d0126 0xaca04dc1910ac5) (w 0x3418781f504e6 0x2c61248604815f 0x11445f781930125 0x197c216848515d6)))))) (q (q (q (q (q (w 0x1cea049c00d0d02 0x6a05fc2e305ea 0x2b6243847f015a 0x211a063c00d08a5) (w 0x341c240df801a 0x44e0068bae81e7 0xc3a091c00d08dd 0x341654125801a)) (q (w 0x4d60068262825b 0x5a09cc00d0361 0x341f54017801a 0x2ee00680ba8293) (w 0x42a0abc00d0415 0x340e7410b801a 0xd0403c8206801b 0x2f141538d6c82bb))) (q (q (w 0x198c04d416189e2 0x6442c2409b8a8a 0xfba0bec5450352 0x39c0728d530df6) (w 0x371c1e840e59202 0x60e12a85dd01aa 0x220200dc4150035 0xc520c5c867138e)) (q (w 0x213a0c8ca8104fa 0x7ec6e84193859e 0x5f633f817c833b 0x6c60658dcd1a81) (w 0x6ce1218d790649 0x4aa0dac3b11121 0x10c4415412b80ba 0x73e1f183b28397)))) (q (q (q (w 0x34744d489610a59 0x12dc1fc831f1ada 0x74405181a30b8e 0x1a14335864f0196) (w 0x74e2db886683a3 0x43e08783ff04fd 0x75e3608c6f04fd 0x1462ba80510aed)) (q (w 0x43e2ee819d021d 0x144412385fb00a1 0xa0c2e486210406 0x1cbc37086fa83bf) (w 0x7a6003889c83cb 0x310c10783c91ad9 0x20aa0fac64f0346 0x25441441fb812a))) (q (q (w 0x1a942df81fb0136 0x9fc30e816911f6 0x26e32782f70506 0x7ee327869d0505) (w 0x1874310818700a1 0x21b2101c5dd0cda 0x21ca103c89300ba 0x602105c89d00ba)) (q (w 0x20e40c0420f9876 0x16c43ef887a8437 0x8ce607883c8457 0x8e6419805d1049) (w 0x8ee434805d1101 0x8f616d82671881 0x8fe41c805d10a9 0x83617a820d03f5))))) (q (q (q (q (w 0x1e9c3d68d6b0f55 0x23fc3458b1a848f 0x1804301825b080e 0x1d3c3a2866b06b6) (w 0xa438b42498e6e 0x193c141827f04d2 0x3a41a14029808e 0x99c170828284a7)) (q (w 0x2dcc06242618c9e 0x12413087410e7e 0x962062c0cb0286 0x5dc04f86210056) (w 0x193c0018001189a 0x48405286fa8003 0x86409f806517ee 0xf1c1de860704b6))) (q (q (w 0x13d404280cb0786 0x19ac32788ff1a9a 0x1cdc3a287410f06 0xae06582610e76) (w 0x21606581bb17ed 0x27e327854d0509 0x27c310827b0ab1 0x96c03d8607024e)) (q (w 0x181a093c64f0822 0x22c0468269013e 0x4fc03281210df6 0x12641a381270432) (w 0x1b4c5f18495091e 0x401583a10d16 0x1d7c39d866b0c9e 0xa1c38987410ef6)))) (q (q (q (w 0x98439b87450e7e 0x32c1308d6d0196 0xae0dd81028003 0x1bec26680a50241) (w 0x1940458bf70886 0x180410c813f0aa6 0xf7c35c828504b6 0x1b5430e861b12c2)) (q (w 0xe74335864f0da2 0x1df43a28d6d074a 0x9843a087370e76 0x103c05840018002) (w 0x1c34626806c80cb 0xcd422b83ab0c3a 0x1c3438d813280db 0x1b411186051532))) (q (q (w 0x2fe45598109010a 0x179423680650286 0x8e2036c0cb00cb 0x10d4038408b818a) (w 0xdd428284770732 0xcc433e848712be 0x151446a408d86e2 0x209c045806d1052)) (q (w 0x20ac4128239011a 0x257c1ba841280db 0x5f443588770662 0x22c03c82468117) (w 0xc744e98d0c80f3 0x21aa045c6d505b2 0x94a046c88b00ba 0x60403640038006))))))))) (q (q (q (q (q (q (q (q (w 0x27e169885e80db 0xc46ac40b1836a 0x2144bb852b00b6 0x50c0d684bd11ca) (w 0x30cc0af412181a6 0x48443341278dae 0x2f42558aea8243 0x38c27281030a4e)) (q (w 0x1b2099cb470dae 0x42c41a406d810e 0xdc44f68be700e2 0x2642280091072) (w 0x24085c1811055 0x32c0a182b682ef 0x131c4da417d8c9e 0x2a402d817b0886))) (q (q (w 0x11c068871704ee 0x34c32781030212 0xdc4114840a8377 0x2403681770302) (w 0x604412806d810e 0x1b6036886f0012 0x60403683451061 0x1b603681fd03ce)) (q (w 0x2c7a0bbc2111055 0x8543208211824a 0x5dc19883710352 0x5e2036c06d03ee) (w 0x6a4412867f0c9e 0x1f403681b500c2 0x2d1c2af812680db 0x21c422810a824f)))) (q (q (q (w 0x84c556410b88ba 0x181438b840504d2 0xb5c12185e50622 0x31448080851566) (w 0x16840438bf90286 0x5de0438180810b 0x30ec22e80cb0109 0x6e20d801a82f3)) (q (w 0x49c0bc8431104d 0x4ce0a7813282f3 0x4cc10ac83d0301 0x83c22e808705a6) (w 0x21c036810b02f2 0x174419413388ba 0x117411f817682f3 0x3522099c13302f2))) (q (q (w 0x7140cf8d7b00d2 0x5ac0ec824d0b42 0x193c13b81271876 0x4cc036810b02d6) (w 0xb4c07180588217 0x21440be4059968e 0x49e22e805910ca 0x29c425580130f65)) (q (w 0x274444817104de 0x21fc24389ed0b42 0x34c1b8805d024e 0x1b4448805910ca) (w 0x18441240138216 0x20e40c08013036a 0x4c0da806110de 0x5e2d180168027))))) (q (q (q (q (w 0x2aa02cc0131061 0x19bc276814f0856 0x21440c0805880c3 0x392009c013112a) (w 0x1665fc814305ae 0x8940328db90621 0x2acc08780c505fa 0x165406581431202)) (q (w 0x308c1b64065810e 0x10b45fc809301c6 0x192036c681090a 0x48403680131876) (w 0x209402e806d010e 0x117413281aa80cb 0x212032c0650127 0x21d4042c0cb1ac6))) (q (q (w 0x1c095806d1072 0x30ec042409d80ca 0x19404e845d010b 0x30ec02c80848157) (w 0x2160fe808680b3 0x21400c80ab0241 0x16408e40ab813a 0x27400c80850156)) (q (w 0x1b4107405980ca 0x86a032c059010a 0x19402c820f000e 0x7f44374059810a) (w 0x1b6042818080cb 0x1bdc00d808f17ed 0x1c401083530726 0x23bc23c80e301da)))) (q (q (q (w 0x30cc242815f0176 0x73c36a401b85a6 0x27c44608cc5002a 0x131c0ff89f70376) (w 0x9dc02d8283096a 0x2fdc130871704d2 0x424068802b0cda 0x78200ac64f01a6)) (q (w 0xc624180310236 0x43c12483bd0015 0x2ab2005c0d30bba 0x18643458ba3077a) (w 0x8940c382fd0622 0x34c087866d0016 0x154c11083108017 0x265400589f10002))) (q (q (w 0x4fc2ee810f0406 0x117433680150362 0x6c41180d304c2 0x622e80870b2a) (w 0x208a005c0931049 0x2c00d800117ce 0x293c2eb857a8003 0x110c25a84c713ee)) (q (w 0x19b432780a900b6 0x1cfc2f48576802b 0x5412787010c3e 0x42401582d70966) (w 0x34c1308d6317ee 0x56336864f0b32 0x1d74094839d0691 0x61a00dc73f1ada)))))) (q (q (q (q (q (w 0x6c02dc1990952 0x540d880310bba 0x9846b1808508ba 0x2c09c882301a6) (w 0x5633680010b32 0x4644a381ef12cd 0x355c137821304ee 0x98400a81710a82)) (q (w 0x214069864f1ac6 0x166400581391046 0x17a402d40158002 0x5200dc5990cda) (w 0x8e400085991262 0x4a2000c00b08ba 0x2e2ee892d12c2 0x14463185e706cd))) (q (q (w 0x1cdc396873f0eca 0x1640368000802b 0xb4c41a40018026 0x2f9c41e80139072) (w 0x602c800103ce 0x122412e825f0101 0x6000807c8063 0x248418f832312d5)) (q (w 0x16633588e91142 0x202dc01910cd 0xc9c610406d809a 0x2417b802880e3) (w 0xa600081090206 0x1e443c809f10d9 0x14b410f83db0bea 0x12dc4798d1d0112)))) (q (q (q (w 0x4c450885f70b8e 0xbdc21e81d1027e 0x83436380090b6e 0xa403680010472) (w 0xc0bd40098196 0x1d9c14287230e36 0x20641b386210ec2 0x7d404483b70096)) (q (w 0x127c2e08c43041a 0x19b432789310bba 0x2406582390b2a 0x26c1c640038002) (w 0xc00080cb08ba 0x18841a182448013 0x1d040fa881908c6 0xeac06087250512))) (q (q (w 0xefc4f185c10eda 0x287c16a8931093e 0x165462180d50bba 0x19bc06c86850c9e) (w 0x170403888288053 0x1040fd81690b7e 0xa40a8805b05ee 0x400180090196)) (q (w 0x39c1b44003905a 0x13c4214849b08ca 0x2b8404a4009874a 0x32c04d402985d6) (w 0xa6014826500b6 0x43432789310169 0x8f40ef404b8b2a 0x434175864f051e))))) (q (q (q (q (w 0x12c06580718b2a 0x4001866f0052 0x154c16781d68053 0x21c1478a8d04fe) (w 0x19ac1758483041a 0x1e600981768097 0xc06580290096 0x21ec10a404b8002)) (q (w 0x12e001806d0096 0x129c4c4815d0f4d 0xb4c17585c10b36 0x198c180407d8912) (w 0x2342a2801706a2 0x434d833100fa 0x12c036823b0006 0x77403840178052))) (q (q (w 0x40018017040e 0x1b411d82d30196 0x74a001c0290096 0x12c00080030032) (w 0xcb409e80308007 0x1a6c17586ef04aa 0x8340e840178d8e 0x146c06580298b42)) (q (w 0x5c437843b0026 0x5e16980010006 0xa2025c5b700f1 0x12c28d801310c2) (w 0xc00b85b70196 0x13410a40138002 0x20f40e84017810e 0x8342d0804d010e)))) (q (q (q (w 0x35b402c4017802e 0xc06580168053 0x64a009c0130002 0x5e335864f05d6) (w 0x704380806903c9 0x1d0439d8c430ed2 0x168433580890e7e 0x225c00b864f0346)) (q (w 0x2bb2025c68505aa 0xf2c279806b077e 0x12c15381b30bca 0x225c0d1801702c2) (w 0xb542d0866b0c9e 0x62406580178d0a 0x12e244851b0b42 0x15142d18035031d))) (q (q (w 0x168449888450122 0xd441e9866306ea 0x12c2448c0d1082 0x6f400b4035821a) (w 0x13cc5ea8448802f 0x5e06580168097 0x9944308c3b0a36 0x40018013006a)) (q (w 0x8cc1158016806b 0x5bc2fd889a802f 0x3fc19082bf08ce 0x224014842b01f2) (w 0x1f7c276806119d6 0x19ac00b803b0586 0x1a1416a85a10456 0x4c01a82330096))))))) (q (q (q (q (q (q (w 0x8e2009c0030002 0xc009800100e6 0x33c1e182e6802f 0x6f450580bf0322) (w 0x215c0b8819b0b82 0x187416a40298b42 0x60441440358502 0xaf201dc69b17ca)) (q (w 0x12ac2df8b310c7e 0x10405181fb02d2 0x62401d83510196 0x99402d85a10912) (w 0x5c001800105ee 0x16fc15e403b8026 0x9fc0fd804182d2 0x4086803a80b3))) (q (q (w 0x16bc0ad887a8077 0x1b600c818a80c3 0x16431082c91b75 0x32c1c78897109e) (w 0x20f4327866f006a 0x1b443b82f706a2 0x1b421d8029009a 0xc00980170076)) (q (w 0xec00080610002 0x3d434080ac8003 0xfdc2428b6a8007 0x4e0008873085a) (w 0xc4c35781170575 0x13b400e81b506fa 0x4c22e889510a2 0x40452f40178002)))) (q (q (q (w 0xa6000826d119e 0x6fc52f819708e1 0xd60008169031a 0x40c084806901c9) (w 0xb6401a80fb017a 0xa415d822d04aa 0x227400e826d06fa 0x21440a78013002e)) (q (w 0xdfc009c001112a 0x40c0d38bac802f 0xb6405e800f0652 0x50415d80e104ea) (w 0x51c0c140298002 0xf442ee82050c0a 0x3c07d403b84aa 0x38c238803500aa))) (q (q (w 0xd6000835104da 0x18c60c84910725 0xd40818107017a 0x95411682d90076) (w 0xd441e9848906ea 0x5040da837d0052 0x5c22e866f003a 0x21442a4801310fe)) (q (w 0x287448740138002 0xd441fb8485064e 0x5e0008145085a 0x32009c0131061) (w 0x5141a88327143a 0x407082bb04da 0xca45d68102801b 0x2f40a080298342))))) (q (q (q (q (w 0x9d40d582d9018e 0x10ec00b82bb01c2 0xdb200bc0010026 0x2a941fb8485186e) (w 0xd6a01ac0010026 0x8b41e88409033a 0x9546ae8c4f0482 0x6ac2ee866b0282)) (q (w 0x10ec2a4801d036a 0x4c01a80170b42 0x104301403b8002 0x89c2f0853f037e) (w 0xd443a68b690592 0x95411681f30582 0x1c2d08097029e 0x740da81ab0002))) (q (q (w 0x4c00b843b0076 0xee000803500ca 0x2cc423485bf07a1 0x412a83510462) (w 0x18d409688748083 0x740da8b310082 0xec4348825095a 0x4c0038017006a)) (q (w 0x36c14d40138002 0x5ca00bc00104e2 0x69c00640358b8e 0xd5c0ca82a0801b) (w 0x50c3d880491542 0x275c00881088077 0x4600082bb0282 0x10600080f108e5)))) (q (q (q (w 0x107400b800d0041 0x51413682bb0202 0xb4c412400d8002 0x4a024c01300e6) (w 0x18cc079404d80e6 0x5a415e8565104a 0x23cc6b68227037e 0x25ac2df85f90bfe)) (q (w 0xc0c3248ae7010e 0x41a880130986 0x13943f2800d0472 0x3402680130f62) (w 0x1214169804e809b 0x124434404f8002 0x126006804d009e 0x13600980730019))) (q (q (w 0x130c660881f0075 0x4c324800d0d36 0x1344134059809a 0x12ba030c04900b2) (w 0xc43b683ab027a 0x1b1c41586ef01aa 0x20b440f80350d36 0x134025800d003a)) (q (w 0x403080490026 0x10602a80408063 0x63407d82d91075 0xdd4020802101ba) (w 0x209c24483d303e2 0x4c324826d06a2 0x13402c80310002 0x3600685a10092)))))) (q (q (q (q (q (w 0x4e03780750041 0xa6a018c001052d 0x414c40418002 0x136000829c8093) (w 0x36a02ac0010529 0x406e40598002 0x1b6000840c80c3 0x9b2037c001082d)) (q (w 0x417f40718002 0x1f6000842e80f3 0x1132040c001086d 0x411b40858002) (w 0x23600080c68113 0x4ea047c0010469 0x422d40918002 0x9600080248127))) (q (q (w 0x48a04ac0010715 0x416840978002 0x27600080b88137 0x9e200ec0010039) (w 0x4007409f8002 0x28e0008144801f 0xaea054c0010309 0x40bf40ab8002)) (q (w 0x2e600080e0815b 0xa4a05dc00104e9 0x407d40bf8002 0x31600080f68183) (w 0x2e62000c0010059 0x6443a402d891a 0x32e00c81e2818f 0x1c408180e30545)))) (q (q (q (w 0x2ec05e80b905b2 0x33e34081410156 0x232019c03302ad 0x2e416c80298052) (w 0x50405580bb017a 0x165450c80b481a3 0x216441a886100b6 0x219400e885f019e)) (q (w 0x59205ac00d01a2 0x2e416c800d0052 0x50405580bb017a 0x7b40174029819e) (w 0x2f405c82d9003a 0x194c06780ab0176 0x3472017c0b50052 0x177450887a7026e))) (q (q (w 0x82406586ef127a 0x74006801904ca 0x33c0a080b905b2 0xbc014869b016a) (w 0xac4019805e8053 0x2ac03881a1011e 0x2341b0402f8d02 0x28c0068823005e)) (q (w 0x2e416c80ab0176 0x34411402f8052 0x28e006838c8067 0x692014c02f0052) (w 0x357446583d1033a 0x5042a4822d0482 0x74667859704aa 0x1774014800d0032))))) (q (q (q (q (w 0x3442f805b005f 0x1cc01440b5803a 0xe205ac0b50173 0x72438084b9084e) (w 0x16b4542875d0186 0x2c1422e80870a92 0xe60a080b50052 0x19c034807f17e5)) (q (w 0x2740a440698052 0x11e466585d30c7e 0x1a04243800308f6 0x21e203fc50501ea) (w 0x6fc0ff807f0072 0xcac1828b1f032e 0xcb401788451122 0x74038864d0b42))) (q (q (w 0xa412a80b50282 0x65c1d18b688073 0x2a1c03b8b1f0bc2 0x81c04380710a92) (w 0x168422e823f003a 0x1de18282c10052 0x2c1403b807f0475 0x504105832d0656)) (q (w 0xa412a80b508ba 0xaa201cc0b90072 0x1d742e38727160a 0xc242d6849f043a) (w 0x1774017802305be 0x31c2cb832d0656 0x2164043883910da 0x50400e800d0a92)))) (q (q (q (w 0xbe01482550072 0xa40178db10169 0x422019c033005f 0x19340a180cd00d2) (w 0x209c017881f0066 0x1fc4184039805e 0xd7c07e4069805e 0x109404c826b13ee)) (q (w 0xbe422284210c3e 0x59c26489e705ca 0x19340348685019a 0x74415881f0066) (w 0x209401c85050052 0x3400c8833005e 0xbc051400d805e 0x82006c00d08ba))) (q (q (w 0x76037809b012a 0xa602c80610041 0x9405580c5010a 0xbe07a868100de) (w 0x9c4324033801a 0x2ac04780af017e 0xcc41a8a57004a 0xce006868101ea)) (q (w 0x1bc03080a90081 0x69c046801c8073 0x2fc09282af0342 0x21ca00ec0ab00e2) (w 0xe4100801d004e 0x21ac32580250156 0x1c401988591072 0x3bc042401d801a)))))))) (q (q (q (q (q (q (w 0x31401c802100b2 0x1a0403780710156 0x216c0278868804f 0xbc412401d803a) (w 0x3400e8823104e 0x14ac27780d6803b 0x15408880bd0a4e 0xca405680bf05b2)) (q (w 0x3d41598305024a 0x1c421d80250156 0x7432680870d02 0x52017c00d0282) (w 0x8bc08a854105ba 0xc1447888790652 0x11c04f82b30352 0x334081810901c6))) (q (q (w 0x21c34080710156 0x3443b81410cd6 0x5b45498210802b 0xce03881f70496) (w 0x109c0538abd0885 0x19c06186fb0206 0x11e32681c3037e 0x65c02386c90115)) (q (w 0x954195830518ce 0x12ac263807b023e 0x1c5c38981c9014a 0x1c4593873f0e76) (w 0x1d341208b05010e 0x40c071802b1a66 0x1b433581410c9a 0xfa41ef8c4e809f)))) (q (q (q (w 0x1c5c19f84c70766 0x40c015887f009e 0x168458280cd079a 0xbc43b883d002a) (w 0x7432680870282 0xe240164015801a 0x14ac418895b02ce 0x20ac09781f7017e)) (q (w 0xacc0cb89c3024a 0x2f4c27480f5013e 0x940558143097a 0x54414881f104e) (w 0x1a04038801d0cd6 0x6b44344015801a 0x7400a886b10de 0x2a402a4015801a))) (q (q (w 0x7604d802100c2 0x7c38080a10025 0xe7c2df898f0e7e 0x1b434186190d86) (w 0x7ac0da401f801a 0x69c046801c805b 0x5200ec0ab0342 0xa2c3b6402f835e)) (q (w 0x20c2027c14f197a 0x2cc4444059800e 0xfc40164061801a 0xb6055867308ba) (w 0x22033c01509da 0x1be4027876101aa 0xd5c5a2842b02b2 0x2c8c22e806110a2))))) (q (q (q (q (w 0x13b433985a104aa 0x1640a08067000e 0x45c0164009802a 0x218441a814102b2) (w 0x13b413280091046 0x52004c02f002a 0x10f200ac009020a 0x21dc00a887b107a)) (q (w 0x2172004c00d0012 0x6a46434015879a 0x10d407780c9012e 0x31405f80950042) (w 0x1b403886810156 0x684046402d801a 0x1c405f802d0422 0x37a027c831005f))) (q (q (w 0x99419d40678052 0x5b42e28a8a80d3 0x6a419880b680ef 0x7e46ae805080f7) (w 0x19ac2ee8541045e 0x14403d889080a3 0x9c017888914ca 0x340438141018a)) (q (w 0xdc41a78044805f 0xddc23c84190042 0x1a0424380031482 0x3407a80090a0a) (w 0x2c7c0cb81c300c6 0x168412a832b060a 0xe0a08071005e 0x6a41b8830b15a1)))) (q (q (q (w 0x1b1c2c68863026a 0x3405580710012 0x340138014805f 0x21c0178add087a) (w 0x5d400680030d36 0x122001c0030282 0x38c19482d9134e 0x6a456882b5060a)) (q (w 0x166c028886d0cfe 0x21bc435887300da 0x2ac0a080710006 0xcdc0984015801a) (w 0xc43580150b82 0x1d943234015801a 0x232c0fc83dd0b5a 0x21bc2ee854101fa))) (q (q (w 0x21ac335859d0656 0x50400a82550006 0x1b2400f402f801a 0x6e40a984ab008e) (w 0xac3d380e91682 0xdc0cf81030212 0x1cec143872d019a 0x21bc41c85ad0e6e)) (q (w 0x21641838b450482 0xbc436815500ce 0xcb416c832b060a 0x19ac0a0864b0b3a) (w 0x24038825510e6 0x3400a800310d6 0x1cf41de876e803f 0x1dc1a58a71033e)))))) (q (q (q (q (q (w 0xbc00f816d0b8a 0x2428d832d0482 0x542ce82550282 0x7e006800310d6) (w 0xc0a083370659 0xe00f801504aa 0x209200ac00d1051 0x2a00fc003009e)) (q (w 0x4c15c8163060a 0xe645c589ed00be 0x1c4004848706ea 0x1b401f80870d02) (w 0x1a04038859d1062 0x7e428d801b104a 0xd7c2b681cd0a8e 0xc00a87c5032e))) (q (q (w 0x150407e800d0012 0xc00a801f0bba 0xc00488250396 0x3400188288013) (w 0x1704601843c8007 0xe04380090006 0x3546ae8d4d036d 0x19cc1178051042e)) (q (w 0x1842cd81fd03ce 0xc22e81410bba 0x492004c00300d2 0xca416c8031015a) (w 0x1a45688141060a 0x99404980ab0352 0x117400481b500e2 0x2c4403b40098006)))) (q (q (q (w 0x1bec382873b0ebe 0x35dc30186cd0856 0x9040fe81e704ca 0xd5c5a2822d0582) (w 0x19cc0a082550656 0xc22e80610b36 0x10ac380400b8012 0x17142e185ad196e)) (q (w 0xb045a283570016 0x90412a822d0656 0x19cc0fe81e70282 0xc22e80610b36) (w 0x1a400140098012 0x12dc17d40098012 0xbc44eb8035116e 0x21044428b3d0096))) (q (q (w 0x50400486490006 0xe0048539001a 0x20a2005c82d0879 0x2a009c00d0006) (w 0x2400985c11806 0x2444e040038006 0xab415840098042 0x21d405f801d0cf6)) (q (w 0xc05580710416 0x2140d3800e8017 0x1bc0558071056a 0x297c001889d0cf6) (w 0xe4013800b000e 0x22005c0710156 0x69c00840098052 0xf402080bd0052))))) (q (q (q (w 0x1bc21d80ab00e2 0x1bc004400f8006 0x269c04440098cf6 0x69c15a82b101c6) (w 0x1a6c007867b0012 0x151c03780390016 0x50405580710ada 0x68451e400b801a)) (q (w 0xb416c808d0652 0x1a040a080ab00e2 0x3c1e6889c801f 0x646a5800510ea) (w 0xc2b6800b00b6 0x55c040400b801a 0xac402982ad015a 0xe400481a7056a))) (w 0x19ec055807100de 0x151c44980190013 0x7c00d0006 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,37782843009597785174974505),(1,127),(2,6980034645),(3,16980287575),(4,140202900889640),(5,6912745512),(6,229),(7,15435874344),(11,1098995419416133779),(12,2089172),(16,9798992004),(17,68723839180841),(18,125350835830825),(20,14295408774),(24,1098981675520901284),(25,7932568381586053373993),(28,959367887646138408),(29,4612163453320042135593),(30,139649050722388),(32,1098979476094877844),(33,19608263125814583988545114354630049796),(34,69521647316030670976909353),(38,1098981675118133396),(42,103366442385556),(43,1044953874766004359),(44,117106310570048),(45,14228111444),(46,2089175),(48,14362312804),(50,14362312811),(51,139103322153094),(55,2007253),(56,179),(57,8389140521),(60,16980091053),(62,1148557008301686957),(65,1013423728363749521),(70,16980091054),(84,11074052136),(85,1515560),(86,11611185192),(88,1035951617675673684),(96,959370086669648020),(99,117661972283478),(130,123153624596567),(137,1153061709319880876),(165,3837386676580475330592),(166,73752592536779443185811520),(170,127006345150599),(171,57733181584610906826932264),(212,15503515688),(227,140199679279254),(230,128108541542441),(234,2555893127110192573345255190265897),(237,1144032512986611838),(244,1144031411797196887),(261,138546921832534),(278,35738154770464),(279,35667149065325183559393312),(285,123153758814294),(296,53332421566529),(299,57177356419089),(328,140203236384913),(342,17114325164),(361,15101255893),(390,1013431426489106496),(427,47831507533831),(487,77380587633871626778149073),(572,999917878962077846),(675,15436906723),(934,35737148137504),(949,468418345939894319),(1173,1148557008301629628),(1245,7181180969),(1329,139653278580841),(1332,16913301621),(1384,1040435979876712614),(1390,138553766772803),(1442,468429889805295621),(1460,4649056922773817245740),(1522,16913301571),(1557,130307430326444),(1590,1148557009039925461),(1632,138546250604636),(1651,140200551743552),(1668,1476534280),(1684,4280113054993776877613),(1687,6789203551128319410278)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x2a405e82d900a9 0x21d40ed81030652 0xc07181410156 0x2f416c80c08023) (w 0x40c194805b007a 0x5045318011000a 0x34bc568830501c6 0x3c05580710352)) (q (w 0x4600680030016 0x1040ab80530051 0xab403780ad0062 0x34bc56880110032) (w 0x1c4005800f0352 0x55a005c0030156 0x5c018802100a6 0x3e055807100de))) (q (q (w 0x46001800b1065 0xad467380ad001d 0x19ec00581a915a2 0x2e05580710072) (w 0x16c00585470011 0x26001800d0022 0x44004843b0031 0x1bc186814c8013)) (q (w 0xa4026400b8912 0x462d08008801f 0x1f41e78c2b00ad 0x135c63680670d22) (w 0x34244806f0dda 0x226400081e88027 0x24001802510aa 0x560018881001a)))) (q (q (q (w 0x2400680250475 0x34a45b440178006 0xc1608541045e 0x10c3b58b688037) (w 0xd5c16082510e9a 0x18400d8b4515ba 0x26ec337800714d2 0x50411682550656)) (q (w 0x3400480030022 0x5c00a805d020a 0x8c0ea8876802b 0xcac16089bb0002) (w 0x5c0a0822d04aa 0x5400680030012 0x4400b800715ba 0x24ac1054001801a))) (q (q (w 0x44a003c00310ea 0x1e404681cd0bda 0x82c00386ed0026 0x3400482d310ea) (w 0x55400740078006 0x8bc0df80b102d2 0xb041768b69044e 0xcac196830505b2)) (q (w 0x4403280070cde 0x504038806f04aa 0x2400082d300c2 0x1cc00440018006) (w 0x6001805b0002 0x16c0008059002d 0x1ac68440078006 0x330401d400f8012))))) (q (q (q (w 0x1a6c5348be50986 0x4413800d0012 0x14d2003c017000e 0x54c20f8083061a) (w 0x71c0cb82570f42 0x16c24480710022 0x20cc18c80070a16 0x4600180090002)) (q (w 0x1d420f82910089 0x843d0800b06a6 0x3c4075800f0052 0x20cc244801101c6) (w 0x24000805b000e 0x10ec000c003001a 0x167c0028016800f 0x2400180011116))) (q (q (w 0x52c449400b801a 0x11e45b4835f06e2 0xb0407a85050066 0x121c12a822d0656) (w 0x504445859f1132 0x2c00680090006 0x20cc2cf8005018e 0x1c00080091116)) (w 0x1c00c800d0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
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
  intro h12 h14 h15 h28 h44 h56 h60 h64 h76 h79 h91 h96 h100 h120 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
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
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4029,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1082 21),Z2009,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z334 79),Z4140,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1310 u28 28) u154 154),Z2222,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R (R Z1547 u78 78) u96 96),Z2413,Z3325⟩,⟨Z921,(R u100 Z1845 100),Z2639,Z3756⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4066 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1130 21),Z2064,(R u57 Z2927 57)⟩,⟨Z406,(R u91 Z1372 91),(R u101 Z2311 101),Z3178⟩,⟨(R (R u14 Z693 14) u142 142),Z1614,Z2444,Z3488⟩,⟨(R u91 Z967 91),(R u37 Z1875 37),(R u60 (R u56 Z2665 56) 60),(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4087,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1187,(R (R Z2140 u44 44) u170 170),(R u121 Z2943 121)⟩,⟨(R u12 Z462 12),(R u21 Z1449 21),(R u14 Z2344 14),Z3208⟩,⟨(R u14 (R u12 Z789 12) 14),Z1712,(R u57 Z2490 57),Z3525⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1908 37),(R u56 Z2764 56),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z139,Z4118,Z139,Z139⟩,(R (R Z1230 u96 96) u120 120),Z2185,(R u121 Z2979 121)⟩,⟨(R (R Z507 u76 76) u78 78),(R u14 Z1506 14),(R Z2379 u78 78),Z3258⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2588,Z3644⟩,⟨(R u21 Z1057 21),(R u37 Z1961 37),(R u56 Z2813 56),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4036,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1103 85),(R u56 Z2025 56),(R u57 Z2914 57)⟩,⟨⟨(R Z349 u69 69),Z4146,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1322,(R u100 Z2260 100),(R u57 Z3112 57)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1562,(R u79 Z2417 79),Z3351⟩,⟨Z925,(R u100 Z1852 100),Z2645,Z3810⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4071 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1142 21),(R u57 Z2076 57),(R u121 Z2931 121)⟩,⟨(R u1 Z421 1),(R u91 Z1381 91),Z2325,(R (R Z3182 u64 64) u190 190)⟩,⟨(R (R u14 Z697 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨(R u91 Z971 91),(R u37 Z1882 37),(R u100 Z2689 100),Z3909⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4091,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1192 56),Z2155,(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u21 Z1462 21),(R u14 Z2348 14),Z3226⟩,⟨(R u14 Z793 14),(R Z1735 u36 36),Z2541,Z3559⟩,⟨Z1019,(R u37 Z1913 37),(R u56 Z2768 56),Z3992⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4124,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1245 57),(R (R Z2193 u44 44) u171 171),Z2999⟩,⟨(R (R Z538 u15 15) u27 27),(R u14 Z1512 14),Z2385,Z3262⟩,⟨Z883,(R Z1788 u36 36),Z2592,Z3661⟩,⟨(R u85 Z1062 85),(R u37 Z1972 37),Z2824,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4041,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1107 85),(R Z2033 u36 36),(R u57 Z2918 57)⟩,⟨⟨Z381,Z4152,Z381,Z381⟩,Z1331,(R u37 Z2281 37),(R u121 Z3132 121)⟩,⟨(R u79 Z657 79),(R u91 Z1592 91),(R u79 Z2424 79),Z3375⟩,⟨Z932,(R u100 Z1865 100),(R u60 Z2649 60),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4077 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1158 85),(R u121 Z2100 121),(R u121 Z2935 121)⟩,⟨(R u65 Z441 65),(R u91 Z1389 91),(R u14 Z2333 14),Z3188⟩,⟨(R u79 Z761 79),(R u37 (R u1 Z1666 1) 37),Z2480,Z3503⟩,⟨(R u91 Z982 91),(R u101 Z1891 101),(R u37 (R u21 Z2716 21) 37),Z3913⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u56 Z1197 56),Z2164,(R u57 Z2951 57)⟩,⟨(R u12 Z474 12),(R u85 Z1488 85),Z2358,(R (R Z3233 u64 64) u191 191)⟩,⟨Z797,(R u100 Z1752 100),Z2557,Z3610⟩,⟨Z1038,(R u101 Z1936 101),Z2778,Z3998⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4128,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u121 Z1271 121),Z2203,(R u57 Z3010 57)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u14 Z1516 14),Z2394,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨Z898,(R u100 Z1799 100),Z2610,Z3670⟩,⟨(R u85 Z1069 85),(R u101 Z1986 101),(R Z2853 u120 120),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4045,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1111 85),(R u100 Z2048 100),(R u57 Z2923 57)⟩,⟨⟨Z402,Z4160,Z402,Z402⟩,Z1337,(R u37 Z2291 37),Z3155⟩,⟨(R u14 Z684 14),(R u91 (R u79 Z1598 79) 91),(R u79 Z2428 79),Z3428⟩,⟨Z943,(R u100 Z1869 100),(R u60 Z2656 60),Z3872⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4083,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1168 85),Z2112,(R u121 Z2939 121)⟩,⟨(R u65 Z450 65),(R u91 Z1393 91),Z2340,Z3204⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1692 65) 101),Z2485,Z3519⟩,⟨Z992,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2742 85) 101),Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u56 Z1202 56),Z2168,(R u57 Z2955 57)⟩,⟨Z479,Z1500,Z2369,(R Z3237 u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,(R Z2565 u178 178),Z3632⟩,⟨(R u21 Z1044 21),Z1957,(R Z2803 u120 120),Z4002⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4134,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1288,Z2218,(R u121 Z3037 121)⟩,⟨(R u12 Z566 12),(R u14 Z1520 14),(R Z2408 u15 15),Z3319⟩,⟨Z904,Z1809,(R Z2618 u179 179),Z3694⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u56 Z2862 56),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4032,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1083 21),Z2011,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z335 79),Z4141,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1311 u28 28) u154 154),Z2250,Z3105⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1550 u78 78) u96 96),Z2414,Z3326⟩,⟨Z922,(R u100 Z1846 100),Z2641,Z3757⟩⟩,⟨⟨⟨Z35,(R Z4068 u96 96),Z35,Z35⟩,(R u21 Z1131 21),(R u57 Z2067 57),(R u57 Z2928 57)⟩,⟨(R u1 Z408 1),(R u91 Z1373 91),(R u101 Z2316 101),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R u14 Z694 14) u142 142),Z1620,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3489⟩,⟨Z968,(R u37 Z1878 37),(R u100 Z2676 100),Z3905⟩⟩,⟨⟨⟨Z87,Z4088,Z87,Z87⟩,(R u56 Z1189 56),(R (R Z2141 u44 44) u170 170),(R u121 Z2944 121)⟩,⟨(R u12 Z463 12),(R u21 Z1456 21),(R u14 Z2345 14),Z3209⟩,⟨(R u14 (R u12 Z790 12) 14),Z1729,Z2511,Z3545⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1910 37),(R u56 Z2765 56),Z3989⟩⟩,⟨⟨⟨Z141,Z4119,Z141,Z141⟩,(R (R Z1232 u96 96) u120 120),Z2188,(R u121 Z2980 121)⟩,⟨Z512,Z1507,(R Z2381 u78 78),Z3259⟩,⟨(R u85 (R u65 Z868 65) 85),Z1784,Z2589,Z3645⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u56 Z2814 56),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4037,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1104 85),Z2026,(R u57 Z2915 57)⟩,⟨⟨Z365,Z4147,Z365,Z365⟩,Z1325,(R (R Z2272 u76 76) u124 124),(R u57 Z3117 57)⟩,⟨Z618,(R (R Z1574 u15 15) u27 27),(R u79 Z2418 79),Z3352⟩,⟨Z927,(R u100 Z1853 100),Z2646,Z3816⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4072 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1144 21),(R u57 Z2080 57),(R u121 Z2932 121)⟩,⟨(R u65 Z434 65),(R u91 Z1384 91),Z2329,(R (R Z3184 u64 64) u190 190)⟩,⟨(R u79 Z751 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩,⟨Z972,(R u37 (R Z1888 u5 5) 37),(R (R Z2695 u120 120) u124 124),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4092,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1193,Z2156,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u85 Z1475 85),(R u14 Z2349 14),Z3227⟩,⟨(R u12 Z794 12),(R u100 Z1749 100),Z2547,Z3560⟩,⟨Z1024,(R u101 Z1932 101),(R u56 Z2769 56),Z3995⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4125,(R u12 Z158 12),(R u12 Z158 12)⟩,(R Z1256 u27 27),(R (R Z2194 u44 44) u171 171),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1513,Z2387,Z3263⟩,⟨Z894,(R u100 Z1796 100),Z2593,Z3663⟩,⟨(R u85 Z1065 85),(R u37 Z1974 37),Z2849,Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4042,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1108 85),(R u100 Z2042 100),(R u57 Z2919 57)⟩,⟨⟨Z387,Z4153,Z387,Z387⟩,Z1334,(R u37 Z2284 37),(R u121 Z3137 121)⟩,⟨(R u79 Z660 79),(R u79 Z1595 79),Z2425,Z3378⟩,⟨Z933,(R u100 Z1866 100),Z2651,Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4078 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1159 85),(R u121 Z2102 121),(R u121 Z2936 121)⟩,⟨(R u65 Z446 65),(R u91 Z1390 91),Z2335,Z3198⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1672 1) 37),Z2482,Z3505⟩,⟨Z985,(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),Z3916⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4100,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u56 Z1198 56),Z2165,(R u57 Z2952 57)⟩,⟨(R u12 Z475 12),(R u85 Z1490 85),Z2361,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u79 Z812 79),(R u100 Z1753 100),Z2560,Z3611⟩,⟨Z1039,(R u101 Z1937 101),Z2796,Z3999⟩⟩,⟨⟨⟨Z179,Z4131,Z179,Z179⟩,(R u121 (R u91 Z1274 91) 121),Z2209,(R u57 Z3011 57)⟩,⟨(R u79 Z556 79),(R u14 Z1517 14),Z2399,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨Z899,(R u100 Z1800 100),Z2613,Z3689⟩,⟨(R u85 Z1073 85),(R u101 Z1987 101),(R Z2855 u120 120),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4048,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1112 85),(R u100 Z2050 100),(R u57 Z2924 57)⟩,⟨⟨Z403,Z4161,Z403,Z403⟩,Z1338,(R Z2299 u173 173),Z3158⟩,⟨(R u14 Z687 14),(R u79 Z1599 79),Z2435,Z3430⟩,⟨Z946,(R u100 Z1870 100),(R u60 (R u56 Z2658 56) 60),Z3899⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1170 85),Z2117,(R u121 Z2940 121)⟩,⟨Z455,(R u91 Z1422 91),Z2341,Z3205⟩,⟨(R u79 Z776 79),(R u101 (R u65 Z1698 65) 101),Z2486,Z3521⟩,⟨Z995,Z1905,(R u101 (R u85 Z2745 85) 101),Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1203,Z2169,(R u57 Z2956 57)⟩,⟨Z495,Z1501,Z2372,Z3245⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R Z2567 u178 178),Z3635⟩,⟨(R u21 Z1046 21),Z1958,Z2806,Z4003⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4135,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1293,Z2219,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u12 Z567 12),Z1522,Z2409,Z3321⟩,⟨Z906,Z1810,(R Z2619 u179 179),Z3696⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),(R u56 Z2863 56),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4033,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1085 21),(R u56 Z2019 56),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z343 79),Z4142,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R Z1312 u28 28) u154 154),(R u100 Z2251 100),(R u57 Z3106 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1553,(R u79 Z2415 79),Z3327⟩,⟨Z923,(R u100 Z1847 100),Z2642,Z3773⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4069 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1133 21),(R u57 Z2070 57),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u1 Z417 1),(R u91 Z1375 91),(R u101 Z2317 101),(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R Z1627 u28 28) u160 160),(R (R Z2457 u44 44) u176 176),Z3491⟩,⟨Z969,(R u37 Z1879 37),Z2677,Z3907⟩⟩,⟨⟨⟨Z88,Z4089,Z88,Z88⟩,Z1190,(R (R Z2143 u44 44) u170 170),(R u121 Z2945 121)⟩,⟨(R u14 Z465 14),(R u21 Z1458 21),Z2346,Z3210⟩,⟨(R u14 Z791 14),Z1732,(R u121 Z2516 121),Z3546⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1911 37),(R u56 Z2766 56),Z3990⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4122,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1235,(R (R Z2191 u44 44) u171 171),(R u121 Z2981 121)⟩,⟨(R u12 Z516 12),(R u14 Z1510 14),Z2382,Z3260⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,Z2590,Z3649⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R u56 Z2815 56),Z4013⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4039,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1105 85),(R u56 Z2027 56),(R u57 Z2916 57)⟩,⟨⟨Z366,Z4148,Z366,Z366⟩,Z1326,Z2276,(R u57 Z3118 57)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1579 u15 15) u27 27),Z2420,Z3359⟩,⟨Z929,(R u100 Z1858 100),Z2647,Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4073 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1156 85),(R u121 Z2093 121),(R u121 Z2933 121)⟩,⟨(R u65 Z437 65),(R u91 Z1387 91),Z2330,Z3186⟩,⟨(R u79 Z755 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2471,Z3500⟩,⟨(R u91 Z980 91),(R u101 Z1889 101),Z2700,Z3911⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4093,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1195 56),Z2161,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u14 (R u12 Z472 12) 14),(R u85 Z1482 85),Z2350,Z3231⟩,⟨(R u12 Z795 12),(R u100 Z1750 100),Z2548,Z3604⟩,⟨Z1036,(R u101 Z1933 101),Z2770,Z3996⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4126,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2195 u44 44) u171 171),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u79 Z551 79),(R u14 Z1514 14),Z2388,Z3293⟩,⟨Z896,(R u100 Z1797 100),Z2594,Z3665⟩,⟨(R u85 Z1066 85),(R Z1983 u167 167),Z2850,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4043,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1109 85),(R u100 Z2044 100),(R u57 Z2921 57)⟩,⟨⟨Z400,Z4158,Z400,Z400⟩,Z1335,(R u37 Z2287 37),(R u121 Z3138 121)⟩,⟨(R (R Z669 u69 69) u78 78),(R u91 (R u79 Z1596 79) 91),(R u79 Z2426 79),Z3380⟩,⟨Z934,(R u100 Z1867 100),(R u60 (R u56 Z2652 56) 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4081,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1166 85),(R u121 Z2106 121),(R u121 Z2937 121)⟩,⟨(R u65 Z447 65),(R u91 Z1391 91),(R u14 Z2336 14),Z3199⟩,⟨(R u79 Z773 79),(R u37 (R u1 Z1677 1) 37),Z2483,Z3506⟩,⟨Z989,(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),Z3917⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4101,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u56 Z1200 56),Z2166,(R u57 Z2953 57)⟩,⟨(R u14 Z476 14),(R u85 Z1493 85),Z2366,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R u100 Z1754 100),(R Z2562 u178 178),Z3612⟩,⟨Z1040,(R u101 Z1939 101),Z2797,Z4000⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4132,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u121 (R u91 Z1277 91) 121),Z2214,(R u57 Z3013 57)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1518,(R Z2404 u15 15),Z3317⟩,⟨Z901,(R u100 Z1801 100),(R Z2615 u179 179),Z3690⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R Z2856 u120 120),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4049,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1128,Z2052,(R u57 Z2925 57)⟩,⟨⟨Z404,Z4167,Z404,Z404⟩,Z1339,(R u101 Z2304 101),Z3166⟩,⟨(R u14 Z690 14),Z1608,Z2437,Z3445⟩,⟨(R Z957 u27 27),(R u37 Z1873 37),(R u56 Z2660 56),Z3900⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4085,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1171 85),Z2135,(R u121 Z2941 121)⟩,⟨Z459,(R (R (R Z1446 u76 76) u96 96) u124 124),(R u14 Z2342 14),Z3206⟩,⟨Z777,(R u101 (R u65 Z1703 65) 101),Z2487,Z3522⟩,⟨Z1001,(R u37 Z1906 37),(R u101 (R u85 Z2746 85) 101),Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1214,Z2170,(R u121 Z2977 121)⟩,⟨Z505,(R u14 Z1503 14),(R Z2377 u78 78),Z3252⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,Z2579,Z3639⟩,⟨(R u21 Z1048 21),(R u37 Z1959 37),(R u56 Z2811 56),Z4004⟩⟩,⟨⟨⟨Z289,Z4136,Z289,Z289⟩,Z1305,Z2220,(R u121 Z3039 121)⟩,⟨(R u12 Z570 12),Z1533,Z2411,Z3322⟩,⟨Z908,Z1811,(R Z2620 u179 179),Z3749⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),(R u56 Z2869 56),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4035 u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1086 21),(R u56 Z2021 56),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R u79 Z344 79),Z4143,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1314 u28 28) u154 154),(R u100 Z2254 100),(R u57 Z3111 57)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1557,Z2416,Z3328⟩,⟨Z924,(R u100 Z1850 100),Z2644,Z3774⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4070 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1140 21),(R u57 Z2074 57),(R u121 Z2930 121)⟩,⟨(R u1 Z420 1),(R u91 Z1379 91),(R u101 Z2320 101),(R (R Z3181 u64 64) u190 190)⟩,⟨(R (R u14 Z696 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3493⟩,⟨(R u91 Z970 91),(R u37 Z1880 37),(R u100 Z2683 100),Z3908⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4090,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1191 56),Z2152,Z2946⟩,⟨Z469,(R u21 Z1461 21),(R u14 Z2347 14),Z3211⟩,⟨(R u14 Z792 14),(R Z1734 u36 36),Z2537,Z3557⟩,⟨Z1017,(R u37 Z1912 37),(R u56 Z2767 56),Z3991⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4123,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1242 57),(R (R Z2192 u44 44) u171 171),(R u121 Z2982 121)⟩,⟨(R u12 Z521 12),Z1511,Z2383,Z3261⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1787 u36 36),Z2591,Z3651⟩,⟨(R u85 Z1061 85),(R u37 Z1971 37),Z2823,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4040,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1106 85),(R u56 Z2031 56),(R u57 Z2917 57)⟩,⟨⟨Z371,Z4149,Z371,Z371⟩,Z1328,(R u37 Z2278 37),Z3129⟩,⟨(R u79 Z656 79),(R u91 (R u79 Z1591 79) 91),(R u79 Z2421 79),Z3372⟩,⟨Z930,(R u100 Z1860 100),(R u56 Z2648 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4074 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u121 Z2934 121)⟩,⟨(R u65 Z440 65),(R u91 Z1388 91),Z2332,Z3187⟩,⟨(R u79 Z757 79),Z1659,Z2472,Z3501⟩,⟨Z981,(R u101 Z1890 101),(R u37 (R u21 Z2710 21) 37),Z3912⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4094,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1196,Z2163,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u12 Z473 12),(R u85 Z1487 85),Z2356,(R (R Z3232 u64 64) u191 191)⟩,⟨(R u12 Z796 12),(R u100 Z1751 100),Z2551,Z3608⟩,⟨Z1037,(R u101 Z1934 101),Z2771,Z3997⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4127,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u121 Z1268 121),Z2198,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u91 Z554 91),Z1515,Z2390,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨Z897,(R u100 Z1798 100),Z2606,Z3668⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),Z2851,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4044,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1110 85),Z2046,(R u57 Z2922 57)⟩,⟨⟨Z401,Z4159,Z401,Z401⟩,Z1336,(R u37 Z2290 37),(R u121 Z3144 121)⟩,⟨(R u14 Z683 14),(R u91 Z1597 91),(R u79 Z2427 79),Z3427⟩,⟨Z936,(R u100 Z1868 100),(R u56 Z2654 56),Z3870⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4082,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1167 85),(R u121 Z2109 121),(R u121 Z2938 121)⟩,⟨(R u65 Z449 65),(R u91 Z1392 91),(R u14 Z2339 14),Z3200⟩,⟨(R u79 Z774 79),(R u37 (R u1 Z1678 1) 37),Z2484,Z3517⟩,⟨Z990,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3981⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u56 Z1201 56),Z2167,(R u57 Z2954 57)⟩,⟨(R u14 Z478 14),Z1496,Z2367,(R (R Z3236 u64 64) u191 191)⟩,⟨Z830,Z1755,(R Z2563 u178 178),Z3613⟩,⟨Z1041,(R u101 Z1941 101),(R Z2802 u120 120),Z4001⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4133,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u121 Z1280 121),Z2217,(R u121 Z3036 121)⟩,⟨(R u91 Z558 91),(R u14 Z1519 14),(R Z2406 u15 15),Z3318⟩,⟨Z903,Z1808,(R Z2616 u179 179),Z3691⟩,⟨Z1076,(R u101 Z1995 101),(R u56 Z2860 56),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4065 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,(R u100 Z2055 100),(R u57 Z2926 57)⟩,⟨Z405,Z1340,(R u101 Z2310 101),Z3168⟩,⟨(R (R u14 Z692 14) u142 142),Z1609,Z2439,Z3447⟩,⟨(R Z962 u27 27),(R u37 Z1874 37),(R u60 Z2662 60),Z3901⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4086,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1182,(R (R Z2138 u44 44) u170 170),(R u121 Z2942 121)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1447,Z2343,Z3207⟩,⟨(R u14 (R u12 Z788 12) 14),(R u101 (R u65 Z1704 65) 101),Z2488,Z3524⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1907 37),Z2753,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1220,Z2181,(R u121 Z2978 121)⟩,⟨(R (R Z506 u76 76) u78 78),Z1504,(R Z2378 u78 78),Z3257⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,Z2586,Z3641⟩,⟨(R u21 Z1052 21),(R u37 Z1960 37),(R u56 Z2812 56),Z4006⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4139,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1309 u28 28) u154 154),Z2221,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u12 Z576 12),Z1544,(R u79 Z2412 79),Z3323⟩,⟨Z920,Z1817,Z2627,Z3752⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R u56 Z2875 56),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
