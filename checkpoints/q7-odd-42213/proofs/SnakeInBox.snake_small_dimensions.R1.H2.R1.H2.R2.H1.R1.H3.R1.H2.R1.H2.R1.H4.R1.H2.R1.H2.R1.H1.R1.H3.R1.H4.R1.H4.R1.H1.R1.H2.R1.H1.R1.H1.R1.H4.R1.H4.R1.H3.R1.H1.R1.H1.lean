import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1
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
private def s2546377 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107989974220161174) (lf 200118431744044) (lf 57349)) (node (lf 5704687637) (lf 1613893) (lf 2056315) (lf 5704687637)) (node (lf 29140078370853) (lf 1843409) (lf 3227973) (lf 29140078370853)) (node (lf 11611185293) (lf 12913288357932669026382) (lf 1572928) (lf 11611185293))) (node (node (lf 11074117765) (lf 4362575931) (lf 1144045712428351662) (lf 11074117765)) (node (lf 12282159251) (lf 14430101703) (lf 9445881521099734106302) (lf 12282159251)) (node (lf 810742502202318980) (lf 46734747664404) (lf 3211615) (lf 810742502202318980)) (node (lf 16040452239) (lf 53332622934048) (lf 1867876) (lf 16040452239))) (node (node (lf 1122313) (lf 69823216672815) (lf 2056437) (lf 1122313)) (node (lf 10067542152) (lf 181425459019852) (lf 3318163) (lf 10067542152)) (node (lf 127005875314855) (lf 1108003719927611542) (lf 92368640737296) (lf 127005875314855)) (node (lf 3691421747) (lf 8707908163813707907236) (lf 3691421747) (lf 3691421747))) (node (node (lf 1543675923) (lf 1581121) (lf 1040503) (lf 1543675923)) (node (lf 999903581619568790) (lf 6375989319) (lf 3326245) (lf 999903581619568790)) (node (lf 385069) (lf 6241869909) (lf 123157382692916) (lf 385069)) (node (lf 846776247694688404) (lf 9076870068535266164902) (lf 846776247694688404) (lf 846776247694688404)))) (node (node (node (lf 1106053) (lf 4228358203) (lf 130307430383788) (lf 1106053)) (node (lf 117110136283283) (lf 1459221259950268420) (lf 17114816731) (lf 117110136283283)) (node (lf 55528894341157) (lf 5839167571) (lf 3211591) (lf 55528894341157)) (node (lf 4228259887) (lf 123710025162959) (lf 1736788) (lf 4228259887))) (node (node (lf 4764803079) (lf 4362575917) (lf 1153052362061512880) (lf 4764803079)) (node (lf 1761431) (lf 15503777927) (lf 17249067233) (lf 1761431)) (node (lf 56628003282983) (lf 990909030104334484) (lf 3178861) (lf 56628003282983)) (node (lf 26941055115281) (lf 9445746397716005126304) (lf 2080894) (lf 26941055115281))) (node (node (lf 11342520455) (lf 106115691372719) (lf 2023651) (lf 11342520455)) (node (lf 14698111123) (lf 5436448837) (lf 3326217) (lf 14698111123)) (node (lf 819750800968704134) (lf 6376104027) (lf 116557896908816) (lf 819750800968704134)) (node (lf 3691405331) (lf 61029808365639) (lf 3691405331) (lf 3691405331))) (node (node (lf 10134659219) (lf 292768064666468384) (lf 8523800679) (lf 10134659219)) (node (lf 6509830161) (lf 14027448519) (lf 3309863) (lf 6509830161)) (node (lf 1433773) (lf 123709890978005) (lf 116560447045686) (lf 1433773)) (node (lf 9002857884217955877012) (lf 7047274537) (lf 9002857884217955877012) (lf 9002857884217955877012)))) (node (node (node (lf 4630585349) (lf 8254873627) (lf 1648378493358686254) (lf 4630585349)) (node (lf 117110136283269) (lf 15369674949) (lf 69827243663423) (lf 117110136283269)) (node (lf 99517413531813) (lf 14698586323) (lf 3162443) (lf 99517413531813)) (node (lf 7449600047) (lf 14967070935) (lf 126458199326806) (lf 7449600047))) (node (node (lf 10134560903) (lf 103916332548268) (lf 974899) (lf 10134560903)) (node (lf 12282159251) (lf 114362498449544) (lf 141304291655872) (lf 12282159251)) (node (lf 56628540203047) (lf 1761367) (lf 3309935) (lf 56628540203047)) (node (lf 106114751783081) (lf 194620404039779) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 1122437) (lf 17114341567) (lf 2056371) (lf 1122437)) (node (lf 4093911061) (lf 5167947789) (lf 3277079) (lf 4093911061)) (node (lf 26940786663461) (lf 4501428942933745877018) (lf 100066832859176) (lf 26940786663461)) (node (lf 12148170899) (lf 4353927054535982596134) (lf 12148170899) (lf 12148170899))) (node (node (lf 14161207443) (lf 35738289045536) (lf 7986798647) (lf 14161207443)) (node (lf 1319057) (lf 53331750395921) (lf 3244331) (lf 1319057)) (node (lf 4094042157) (lf 1826911) (lf 126456051843126) (lf 4094042157)) (node (lf 34638307581975) (lf 128108608659625) (lf 34638307581975) (lf 34638307581975)))) (node (node (node (lf 4630814725) (lf 16845873339) (lf 16040911023) (lf 4630814725)) (node (lf 47832446984199) (lf 1630279) (lf 572024230804963390) (lf 47832446984199)) (node (lf 125906229469349) (lf 1744981) (lf 3293515) (lf 125906229469349)) (node (lf 12819226791) (lf 17114587343) (lf 126458870415456) (lf 12819226791))) (node (node (lf 13355835527) (lf 35738356211759) (lf 811059) (lf 13355835527)) (node (lf 118209782145159) (lf 127557309071496) (lf 3227907) (lf 118209782145159)) (node (lf 10847144912193109417990) (lf 531472590289027094) (lf 3187075) (lf 10847144912193109417990)) (node (lf 11879686313) (lf 486445941139456036) (lf 11879686313) (lf 11879686313))) (node (node (lf 1216014783430647814) (lf 12819292335) (lf 9224480056518695862450) (lf 1216014783430647814)) (node (lf 6241624085) (lf 14832738501) (lf 3211553) (lf 6241624085)) (node (lf 468400752277356552) (lf 9224371956933029675162) (lf 1376296) (lf 468400752277356552)) (node (lf 32988906012708) (lf 9076870068535266394310) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 5704425491) (lf 1153027620231151776) (lf 17114783927) (lf 5704425491)) (node (lf 12953329809) (lf 1712335) (lf 3309875) (lf 12953329809)) (node (lf 11879686309) (lf 69825498701911) (lf 117660629778496) (lf 11879686309)) (node (lf 531454995955236886) (lf 1908965) (lf 531454995955236886) (lf 531454995955236886))))) (node (node (node (node (lf 155653) (lf 1107986125593821334) (lf 15906676941) (lf 155653)) (node (lf 46732801122309) (lf 55531042086981) (lf 8523833435) (lf 46732801122309)) (node (lf 55528357437477) (lf 1712273) (lf 3293509) (lf 55528357437477)) (node (lf 15906218149) (lf 12913288357382577635406) (lf 139650862661696) (lf 15906218149))) (node (node (lf 11074183301) (lf 4094124085) (lf 1153052362330144976) (lf 11074183301)) (node (lf 14429642899) (lf 15503843527) (lf 9445881521099733975230) (lf 14429642899)) (node (lf 1026915284316102788) (lf 50583239688212) (lf 3318163) (lf 1026915284316102788)) (node (lf 1450033) (lf 53332622835744) (lf 139653278580836) (lf 1450033))) (node (node (lf 22541129293831) (lf 11732696719070832541742) (lf 2007267) (lf 22541129293831)) (node (lf 10738647176) (lf 1695949) (lf 3326211) (lf 10738647176)) (node (lf 127004935774343) (lf 1108007568553853078) (lf 98965710602256) (lf 127004935774343)) (node (lf 3959857203) (lf 9003056068993060733092) (lf 3959857203) (lf 3959857203))) (node (node (lf 3422724115) (lf 35738356260913) (lf 974951) (lf 3422724115)) (node (lf 999903581619536014) (lf 7449731143) (lf 3162407) (lf 999903581619536014)) (node (lf 483373) (lf 53332555767885) (lf 126455917625396) (lf 483373)) (node (lf 1098981675319574692) (lf 1908841) (lf 1098981675319574692) (lf 1098981675319574692)))) (node (node (node (lf 1204359) (lf 8254890043) (lf 1957999) (lf 1204359)) (node (lf 12147925125) (lf 14295867589) (lf 17114816699) (lf 12147925125)) (node (lf 55528894275589) (lf 6107603027) (lf 3227975) (lf 55528894275589)) (node (lf 7449485359) (lf 15101321431) (lf 139652204838996) (lf 7449485359))) (node (node (lf 2617434119) (lf 4094074925) (lf 1153051262549885104) (lf 2617434119)) (node (lf 12282159239) (lf 127008023044231) (lf 17249067201) (lf 12282159239)) (node (lf 30239321546759) (lf 1098999269653364884) (lf 3342701) (lf 30239321546759)) (node (lf 35737416605713) (lf 1153045214564843680) (lf 35737416605713) (lf 35737416605713))) (node (node (lf 1122439) (lf 12953575607) (lf 2023635) (lf 1122439)) (node (lf 2214813717) (lf 6241787981) (lf 3244303) (lf 2214813717)) (node (lf 1035923583082487942) (lf 8255152219) (lf 1179664) (lf 1035923583082487942)) (node (lf 11289668611578937106450) (lf 56631493189671) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 10403094675) (lf 35738289143856) (lf 8523800663) (lf 10403094675)) (node (lf 6510092321) (lf 16040714383) (lf 3326247) (lf 6510092321)) (node (lf 1532079) (lf 123709890928845) (lf 117659958689846) (lf 1532079)) (node (lf 1098981675319459988) (lf 7047258153) (lf 1098981675319459988) (lf 1098981675319459988)))) (node (node (node (lf 4630618117) (lf 4501284810151336230938) (lf 1648386740299874350) (lf 4630618117)) (node (lf 954862087049461892) (lf 14295801989) (lf 69827243532351) (lf 954862087049461892)) (node (lf 95119098552453) (lf 14295916691) (lf 3195211) (lf 95119098552453)) (node (lf 7449468943) (lf 17114587355) (lf 1753174) (lf 7449468943))) (node (node (lf 11208302727) (lf 1564735) (lf 1007715) (lf 11208302727)) (node (lf 14429642899) (lf 1044949476048404616) (lf 3162371) (lf 14429642899)) (node (lf 56628540137479) (lf 52232641372183) (lf 3342703) (lf 56628540137479)) (node (lf 11879702697) (lf 15504023779) (lf 11879702697) (lf 11879702697))) (node (node (lf 11342585993) (lf 12819325111) (lf 1859795) (lf 11342585993)) (node (lf 6241394709) (lf 14027432133) (lf 3293463) (lf 6241394709)) (node (lf 468400752277372964) (lf 14967087323) (lf 105564391079976) (lf 468400752277372964)) (node (lf 12550856883) (lf 4353900032388126785574) (lf 12550856883) (lf 12550856883))) (node (node (lf 7748434236364146507923) (lf 35738154827808) (lf 7986667575) (lf 7748434236364146507923)) (node (lf 1581217) (lf 1513262256791076940) (lf 3309867) (lf 1581217)) (node (lf 7315267629) (lf 53332690034775) (lf 1490998) (lf 7315267629)) (node (lf 279253416822489110) (lf 1908967) (lf 279253416822489110) (lf 279253416822489110)))) (node (node (node (lf 10000343173) (lf 16845889723) (lf 17114718383) (lf 10000343173)) (node (lf 1252030384766599174) (lf 56630687948871) (lf 572024230268092478) (lf 1252030384766599174)) (node (lf 125905424130181) (lf 51132995510293) (lf 3342667) (lf 125905424130181)) (node (lf 11745419407) (lf 1843297) (lf 1835104) (lf 11745419407))) (node (node (lf 11208417415) (lf 69823350956087) (lf 679987) (lf 11208417415)) (node (lf 87970997764232) (lf 647245) (lf 3252619) (lf 87970997764232)) (node (lf 100617059377319) (lf 1108007568553951430) (lf 3219847) (lf 100617059377319)) (node (lf 12953460909) (lf 468429893160960036) (lf 12953460909) (lf 12953460909))) (node (node (lf 927837190414786694) (lf 140200551833775) (lf 16443547861) (lf 927837190414786694)) (node (lf 270233571573268492) (lf 8707854109071898083468) (lf 3178789) (lf 270233571573268492)) (node (lf 1044928033423917192) (lf 1810525) (lf 139649252048936) (lf 1044928033423917192)) (node (lf 32988906012692) (lf 9076870068535266394278) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 46732801122323) (lf 9445602264933595480224) (lf 16577781975) (lf 46732801122323)) (node (lf 15100813457) (lf 15101206735) (lf 3162431) (lf 15100813457)) (node (lf 12685025453) (lf 69825498701903) (lf 123158187999296) (lf 12685025453)) (node (lf 531458844581478422) (lf 15638241449) (lf 531458844581478422) (lf 531458844581478422))))) (node (node (node (node (lf 155655) (lf 1107989974220062870) (lf 15906676909) (lf 155655)) (node (lf 12147925139) (lf 55531042021381) (lf 8523833403) (lf 12147925139)) (node (lf 29139809902597) (lf 15101206673) (lf 3342661) (lf 29139809902597)) (node (lf 15906349229) (lf 123710025195735) (lf 123159530176596) (lf 15906349229))) (node (node (lf 13221666949) (lf 35738221977645) (lf 1153052362330144944) (lf 13221666949)) (node (lf 1237127) (lf 15503909063) (lf 9445881518900173848766) (lf 1237127)) (node (lf 1368103) (lf 121510330671253) (lf 3309923) (lf 1368103)) (node (lf 35737416622121) (lf 53332488618016) (lf 1884262) (lf 35737416622121))) (node (node (lf 22541129293829) (lf 106115691405495) (lf 2007251) (lf 22541129293829)) (node (lf 10738630792) (lf 1794255) (lf 3350935) (lf 10738630792)) (node (lf 127005875364007) (lf 9076798001593970114710) (lf 100065222246416) (lf 127005875364007)) (node (lf 3557187603) (lf 9003074085041038983332) (lf 3557187603) (lf 3557187603))) (node (node (lf 3422740499) (lf 35738356162593) (lf 974935) (lf 3422740499)) (node (lf 1318945) (lf 5302181903) (lf 3211559) (lf 1318945)) (node (lf 483375) (lf 6510321749) (lf 1474612) (lf 483375)) (node (lf 1098981675319574676) (lf 7047274597) (lf 1098981675319574676) (lf 1098981675319574676)))) (node (node (node (lf 9798992004) (lf 4228341811) (lf 69826438291535) (lf 9798992004)) (node (lf 14295408773) (lf 15369609413) (lf 16846119099) (lf 14295408773)) (node (lf 10773348923201055662084) (lf 5839151123) (lf 3293511) (lf 10773348923201055662084)) (node (lf 4228243495) (lf 15101321423) (lf 123159664394326) (lf 4228243495))) (node (node (lf 4764917767) (lf 106115557187765) (lf 1007735) (lf 4764917767)) (node (lf 14429642887) (lf 1035945575865442438) (lf 141304358772929) (lf 14429642887)) (node (lf 56628540153895) (lf 1098995421161226388) (lf 3211631) (lf 56628540153895)) (node (lf 35737416572945) (lf 1859683) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 9731907717) (lf 140200686117047) (lf 2023603) (lf 9731907717)) (node (lf 1812111373) (lf 6241755205) (lf 3211543) (lf 1812111373)) (node (lf 1035927981531652230) (lf 6376087635) (lf 139647641436176) (lf 1035927981531652230)) (node (lf 12282405043) (lf 61029808136231) (lf 12282405043) (lf 12282405043))) (node (node (lf 14161191059) (lf 35738289143840) (lf 8523800631) (lf 14161191059)) (node (lf 53330676293649) (lf 1712209) (lf 3162411) (lf 53330676293649)) (node (lf 12483674284) (lf 123160135155916) (lf 123157516910646) (lf 12483674284)) (node (lf 1499191) (lf 15638257893) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2483200005) (lf 12819341499) (lf 17114718439) (lf 2483200005)) (node (lf 1237015) (lf 15369543813) (lf 572024230805094494) (lf 1237015)) (node (lf 125905692598437) (lf 14698602707) (lf 3244363) (lf 125905692598437)) (node (lf 11879702695) (lf 14967038159) (lf 139652339056726) (lf 11879702695))) (node (node (lf 13355786375) (lf 35738356244535) (lf 1007699) (lf 13355786375)) (node (lf 14429642887) (lf 127556637982856) (lf 3187075) (lf 14429642887)) (node (lf 10846928735012546469894) (lf 531476438915366982) (lf 3252619) (lf 10846928735012546469894)) (node (lf 12953460911) (lf 1876069) (lf 12953460911) (lf 12953460911))) (node (node (lf 1187977) (lf 140200551866551) (lf 1859763) (lf 1187977)) (node (lf 6241624097) (lf 14832771277) (lf 3326231) (lf 6241624097)) (node (lf 468396903785332744) (lf 14832853147) (lf 117659019165736) (lf 468396903785332744)) (node (lf 12282388627) (lf 4353927054535982366758) (lf 12282388627) (lf 12282388627))) (node (node (lf 1220629) (lf 869299194305052832) (lf 17114783975) (lf 1220629)) (node (lf 1843361) (lf 1513254010252525584) (lf 3178801) (lf 1843361)) (node (lf 4094009381) (lf 69825498701915) (lf 139650191573046) (lf 4094009381)) (node (lf 531458844581576742) (lf 15638257833) (lf 531458844581576742) (lf 531458844581576742)))) (node (node (node (lf 11074084997) (lf 1548349) (lf 140203773452495) (lf 11074084997)) (node (lf 1252047976952643590) (lf 56630687883271) (lf 572022031244836926) (lf 1252047976952643590)) (node (lf 125906229502117) (lf 50583239802948) (lf 3178833) (lf 125906229502117)) (node (lf 16040452263) (lf 53332622934096) (lf 139653010145376) (lf 16040452263))) (node (node (lf 13355901063) (lf 69823350956079) (lf 549504032302579762) (lf 13355901063)) (node (lf 87970997764232) (lf 745549) (lf 3260675) (lf 87970997764232)) (node (lf 127005338443943) (lf 999917328870719638) (lf 3309947) (lf 127005338443943)) (node (lf 12953460905) (lf 9003074085041039229124) (lf 12953460905) (lf 12953460905))) (node (node (lf 2951695242168969052172) (lf 17114325175) (lf 16443547829) (lf 2951695242168969052172)) (node (lf 855771900466610318) (lf 5436465223) (lf 3195173) (lf 855771900466610318)) (node (lf 1044931881915957384) (lf 53332555817045) (lf 100067638165556) (lf 1044931881915957384)) (node (lf 29140413874196) (lf 8781695141208057757862) (lf 29140413874196) (lf 29140413874196))) (node (node (lf 3556941829) (lf 1153027620231053472) (lf 16577781943) (lf 3556941829)) (node (lf 15101075617) (lf 15101206733) (lf 3350935) (lf 15101075617)) (node (lf 15906250925) (lf 69825364451415) (lf 125357211287616) (lf 15906250925)) (node (lf 855784546461073558) (lf 15638241449) (lf 855784546461073558) (lf 855784546461073558))))) (node (node (node (node (lf 141838207991812) (lf 9076653868811560468630) (lf 15906480301) (lf 141838207991812)) (node (lf 14295408787) (lf 1459212463857246212) (lf 1702429936633724986) (lf 14295408787)) (node (lf 55528894308389) (lf 1728595) (lf 3162439) (lf 55528894308389)) (node (lf 3288719399) (lf 15101321435) (lf 125358553464916) (lf 3288719399))) (node (node (lf 1543577607) (lf 4362575925) (lf 1071986469257216176) (lf 1543577607)) (node (lf 1499287) (lf 14430036103) (lf 9408965512754617893054) (lf 1499287)) (node (lf 30239724216359) (lf 1098999269653364932) (lf 3342691) (lf 30239724216359)) (node (lf 35737416605737) (lf 1013431976714698912) (lf 139653412798566) (lf 35737416605737))) (node (node (lf 1188959098322862084) (lf 140200686117051) (lf 2007219) (lf 1188959098322862084)) (node (lf 1270064576834265106) (lf 14631420108) (lf 3178761) (lf 1270064576834265106)) (node (lf 127005875298439) (lf 1794139) (lf 105562780467216) (lf 127005875298439)) (node (lf 3959873587) (lf 1892455) (lf 3959873587) (lf 3959873587))) (node (node (lf 3025491222364862709779) (lf 35738221944865) (lf 974903) (lf 3025491222364862709779)) (node (lf 4362346513) (lf 7449862223) (lf 3227943) (lf 4362346513)) (node (lf 163831125229612) (lf 6241820749) (lf 105565330604086) (lf 163831125229612)) (node (lf 1098977826827436180) (lf 57731273498665) (lf 1098977826827436180) (lf 1098977826827436180)))) (node (node (node (lf 1409359877) (lf 8254906427) (lf 69826438291503) (lf 1409359877)) (node (lf 14295670933) (lf 13758931077) (lf 2089087) (lf 14295670933)) (node (lf 10773348927599370608644) (lf 14430150867) (lf 3342663) (lf 10773348927599370608644)) (node (lf 7449468967) (lf 17114603743) (lf 125358687682646) (lf 7449468967))) (node (node (lf 4765048839) (lf 106115557138605) (lf 974931) (lf 4765048839)) (node (lf 14429905047) (lf 127557309087940) (lf 17248821441) (lf 14429905047)) (node (lf 56627600613383) (lf 1098999269653250196) (lf 3285391) (lf 56627600613383)) (node (lf 11215908654132681342992) (lf 6913040483) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 11342520453) (lf 140200686117039) (lf 2056419) (lf 11342520453)) (node (lf 6241624091) (lf 7315497029) (lf 3227927) (lf 6241624091)) (node (lf 1384489) (lf 8255135771) (lf 98967321215016) (lf 1384489)) (node (lf 12550840499) (lf 4353927054535982596166) (lf 12550840499) (lf 12550840499))) (node (node (lf 10403111059) (lf 292768064666468384) (lf 7986798679) (lf 10403111059)) (node (lf 1297089473536073744) (lf 53331750412305) (lf 3195179) (lf 1297089473536073744)) (node (lf 3288703013) (lf 121510666338508) (lf 125356540198966) (lf 3288703013)) (node (lf 30239992635415) (lf 15638257893) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 4630683653) (lf 12685107379) (lf 16040911055) (lf 4630683653)) (node (lf 47832446984211) (lf 1026937276964839556) (lf 572024230805094462) (lf 47832446984211)) (node (lf 99517145063557) (lf 14430134419) (lf 3260747) (lf 99517145063557)) (node (lf 12819243183) (lf 17114587351) (lf 125359358771296) (lf 12819243183))) (node (node (lf 11208351879) (lf 69823350956091) (lf 1007667) (lf 11208351879)) (node (lf 14429905047) (lf 127557309087880) (lf 3195139) (lf 14429905047)) (node (lf 10847144907794660253702) (lf 531476438915366934) (lf 3162491) (lf 10847144907794660253702)) (node (lf 106114751766697) (lf 55531981545509) (lf 106114751766697) (lf 106114751766697))) (node (node (lf 1384585) (lf 17114325179) (lf 1728691) (lf 1384585)) (node (lf 6241296397) (lf 15906513101) (lf 3277083) (lf 6241296397)) (node (lf 468400752277372936) (lf 14698569883) (lf 123156577386536) (lf 468400752277372936)) (node (lf 1482805) (lf 131407277777063) (lf 1482805) (lf 1482805))) (node (node (lf 3556941843) (lf 1153027620231151792) (lf 17114783959) (lf 3556941843)) (node (lf 15101075617) (lf 15101206735) (lf 3227955) (lf 15101075617)) (node (lf 7315365933) (lf 53332690001999) (lf 116561118134336) (lf 7315365933)) (node (lf 531458844581576726) (lf 15638257833) (lf 531458844581576726) (lf 531458844581576726)))) (node (node (node (lf 13221568645) (lf 35738222026805) (lf 140203773452463) (lf 13221568645)) (node (lf 1237139) (lf 1468229558850871302) (lf 9445881521099734106334) (lf 1237139)) (node (lf 125906229436549) (lf 50583239802900) (lf 3342673) (lf 125906229436549)) (node (lf 16040583343) (lf 436900847076114464) (lf 126459138850916) (lf 16040583343))) (node (node (lf 13356032135) (lf 69823216705591) (lf 2023669) (lf 13356032135)) (node (lf 10738647188) (lf 745551) (lf 3293443) (lf 10738647188)) (node (lf 100616656707719) (lf 1108007568553951382) (lf 3342715) (lf 100616656707719)) (node (lf 1466419) (lf 9003074085041039229092) (lf 1466419) (lf 1466419))) (node (node (lf 1204243) (lf 17114325167) (lf 16443416757) (lf 1204243)) (node (lf 999887088542466190) (lf 7449747535) (lf 3309861) (lf 999887088542466190)) (node (lf 1044931881915941000) (lf 6510321755) (lf 105565196386356) (lf 1044931881915941000)) (node (lf 32988905898004) (lf 9076843046387410583718) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 5704425477) (lf 1153027620096835744) (lf 16577650871) (lf 5704425477)) (node (lf 1351717) (lf 1712333) (lf 3178821) (lf 1351717)) (node (lf 12684992677) (lf 69825364418639) (lf 126456722931776) (lf 12684992677)) (node (lf 1107989974220161190) (lf 1908905) (lf 1107989974220161190) (lf 1107989974220161190))))))
set_option maxRecDepth 65536 in
private def p2546377 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7f60fe844d0409 0x7860f0844703d5 0xcda0f5c1cd0401 0x93c0b642058612) (w 0x10d424c4247848e 0x10e40fc424f885e 0x110c1e2442f87a6 0x49c0fa43c18782)) (q (w 0x13c408681670482 0x12e425a84bb09b6 0xf1623680070966 0xf6a0d0c1a100b5) (w 0x7da226c44d08aa 0xe1c16345ab886e 0xcbc22283288b5b 0xcbe0e081f68653))) (q (q (w 0xcfa2d7c309063d 0x322d8c0a908ee 0xd0a2d9c09f014a 0xa8419ec33d0896) (w 0xa4c19643438712 0x3dc2c0444b8122 0x30a2dbc59b0b6b 0x3cc06145b981ea)) (q (w 0xf3e1d783ce8b77 0x2f22dec53b0a25 0x16ec2bd45bf81ea 0x8022e0c0c301ea) (w 0xef22e1c47904ba 0x84406345c587fa 0xa941a040c7869e 0xd3e0e081dc8423)))) (q (q (q (w 0xc9a2e3c38b067d 0xa9c19e45c98516 0x17360db816c8b97 0x134a2e7c28b0651) (w 0x118424c44c18982 0x13cc291851889a7 0x9f22e8c1670582 0x8022e9c0f304a2)) (q (w 0xc2419045d588f2 0x176621c83ba8baf 0x133a2d8c3970b61 0xb4c15b44cf8a6a) (w 0x131426a42d3856a 0x176e0bc816c89ab 0x7f22eec1d50019 0x9540b645df8276))) (q (q (w 0x17861c5833c84ab 0x59a035c06b01b9 0xe3c1d540dd89e6 0x177410144f381ea) (w 0x17760a0847d0552 0x9f22f1c1b902bd 0x60c21245e5837a 0x5722f3c3ff02be)) (q (w 0x2f22f4c3ff037a 0x15406145eb80aa 0x11b411d81f48bdb 0x17c614883c28bdf) (w 0x12e22f9c43b03b5 0x1c27885f58a6a 0x1c2fa85148bef 0x7040ec45f58582))))) (q (q (q (q (w 0x17ee29a85148bf3 0x17f623583790669 0x7d22ffc0ed0749 0x180e23686018382) (w 0x54a261c4c50985 0x74c0b644c5820e 0xc2423583348c0b 0x180e11d860288d7)) (q (w 0xd94303c081063d 0xc2423983348c13 0xba420382c68c17 0x108a306c429084a) (w 0x108c204842902fa 0x108e245816c82fb 0x12e625d84b9000d 0x6660cc819504ed))) (q (q (w 0x9de0ee843b063d 0x109421482d70811 0x12ee30282008813 0x4f40b6460f828a) (w 0x17de2fb81668c23 0xb02278c4f102cd 0x8b40b645158a2a 0x5fe0bf81e48c27)) (q (w 0x1a30ac4370931 0xc7a259c4b50966 0xd941d044b586ca 0x11ae1bc846a8c2f) (w 0xe4e2448393094d 0x7ce0fd843103e5 0x129a0fdc1c103f1 0x95c253461984ba)))) (q (q (q (w 0x18761b285ae8c37 0x2040ed461f8102 0x188e187833e8c43 0xe0c16085bd0a41) (w 0x16f6245861a8707 0x31202dc19b00b5 0x6b4139461b80ae 0x184e11786128c4b)) (q (w 0xee2313c2e9074d 0xf42314c1dd0872 0x103c2e8462b875e 0xecc1ed440d881a) (w 0x31400e81e68c5b 0x6d413e462f8116 0x18ce17d83aa8c63 0x8040ca80ab0295))) (q (q (w 0xf5c0ff463583fe 0x2fa1ebc24d0942 0x7fa31bc0c30036 0x78231cc479049a) (w 0x176a00ec01b003a 0x11941024197832e 0x130e26180068bb7 0xf7a31dc3850679)) (q (w 0x18f61d983ed08f6 0x7aa12ac25b04a9 0x5fc0f3463f88fa 0x19060ca81fc82ff) (w 0x1282321c3af07a5 0xa4409146458846 0xada091c1e7065a 0x8c2323c30107e6)))))) (q (q (q (q (q (w 0x12820b5c16902d6 0xecc1ec423188a2 0x924320827c8c93 0x192e00f832c8c83) (w 0x191a326c24b03f9 0x106c211464f8552 0x140220dc4a50946 0x129614482c10bf6)) (q (w 0x14060e680a70b85 0x8be11781bb04fd 0x108c0b682570945 0x68617581a084af) (w 0x17c202dc03700b5 0x6e42f342eb88b6 0x17c623e860e8bcf 0x1a1ebc47907ad))) (q (q (w 0x12dc00344bf897e 0x1e25e8006896f 0x59a25ec4ed02cd 0x13dc0e5416789de) (w 0x72e27c81ca89db 0xb02277c5110581 0x145c16044f78a26 0x144628c82c089f3)) (q (w 0xec2160c51b0581 0x14941d845138a4e 0x145e29f84868763 0x121a28cc53d090d) (w 0x14e427d44878a6e 0x138e29c84e289f7 0x12f2283c5390a0d 0x14e427744bd8a72)))) (q (q (q (w 0x121e29c848689df 0x12da26ec53b09b9 0x14ec0b344b78a76 0x13de29d84f682cf) (w 0x142a273c53509cd 0x14d4276450b8a6a 0x1e297800689db 0x140a27cc52f09f1)) (q (w 0x148c28645038a46 0x12fe29184be8a1b 0x1382288c5230a21 0x13f427544e189fa) (w 0x132627e84c889d7 0x18a227ec5f103f9 0x17640ec451b820e 0x12c3274523820e))) (q (q (w 0xfe414882b88a4b 0x32297c3010a4f 0x9ca29ac0ab0142 0x11f41ef4537844e) (w 0x76a29dc1410a73 0x9542ea453d8382 0x175604083208a7f 0x176618083ff056d)) (q (w 0xeec0b982cf0ba1 0x105421242cf8772 0x2ac00643bb87ea 0x45e08b81e6884b) (w 0xf6c202813d0845 0x11d420a83bb0942 0x7620f3c3fb0766 0x4b431543bb820e))))) (q (q (q (q (w 0x17ee0e481f68be3 0xe82307c35d0639 0x54a314c35d06ea 0x8a4139464f8272) (w 0x194e09581f88ca3 0x172a32ac35b063d 0x92c13e40b5816a 0xe561ca833c8caf)) (q (w 0x1002225c45f0895 0x14a60b984ef0a52 0x6be0d784bd09e9 0x13be17a84ef0a39) (w 0x5c14384c30a09 0x13d60e681e4850f 0x7d228ec43907a5 0xb41e946598312))) (q (q (w 0x62c0c3862a8cb7 0x197e1d783b88cbb 0x134a32dc02b0cb5 0x16a2330c237090a) (w 0x196a331c5810956 0x118c3214665875e 0x199e110826c8c87 0x190a334c30f0421)) (q (w 0x121424b466b825a 0xcb416c836c8cdb 0xfcc20a83da85b3 0x6940d380dc8cdf) (w 0x19ce11e82708ce3 0x106620c814507b5 0x129a2f8c4670be1 0x5fc0914675889e)))) (q (q (q (w 0x112c22f81d10112 0xa9c05c83408113 0x4940aa40b988fe 0x5fe185831c8247) (w 0x74624e842d0935 0x6ec0da82470c89 0x3fc091449b8956 0x5ce0b983b88247)) (q (w 0x144220dc25f0835 0x183a1bac37b06ea 0x102c0e8449d8616 0x19161f3866a8c1f) (w 0x19ae0dd81b502d9 0x52233bc2a50679 0x6761ef83d9033a 0x7e15b801f055d))) (q (q (w 0xac214bc297055d 0x4c40fa46798062 0x7e2098c4710472 0x134404d467b8266) (w 0x3ac30b467d800e 0x1a0611d826c8cff 0x32319c38d0c65 0x22c06246838096)) (q (w 0x105424d468580a2 0x2a42e3449b88ea 0x1a1e057833e8b8f 0x9e2344c09f0019) (w 0x312345c22f048e 0xa22346c0bf0062 0x129a347c4b309fe 0x11f40a541a18342))))))) (q (q (q (q (q (q (w 0xb8c14f419b8336 0x1a4e24284988d23 0x7920d0c4510341 0x4741df469588be) (w 0xc3c1a04697880a 0x107c11886388d33 0xa441934231828a 0x1a6e18083aa8c73)) (q (w 0xd361a4834d063d 0x1a760e0846703ed 0x10f234fc3b308b1 0xde433f46a18382) (w 0x1a9604085d68d47 0x704353c22703b5 0x1aae15183d88d53 0x9b2356c475083a))) (q (q (w 0xc3c2d846af81d6 0x189e1c486268b63 0x1a9a279c4a909e5 0x1ace0e086b18102) (w 0x2fa35ac2910659 0x11ec1a046b781e6 0x1ad622d86b48683 0x174a35cc1830241)) (q (w 0x30235dc4ab037a 0x11ec10846bd80ae 0x7e00f82968423 0x2ea14bc0f10bd5) (w 0xcaa029c0f100a6 0x6b413842d985b2 0xcec01e833e8d7f 0x16ae23385aa8d83)))) (q (q (q (w 0xcaa361c2a705a5 0xe721abc35706aa 0x39c13846c585da 0x1b2615482b48d8f) (w 0x172a365c0750d51 0xca22e5c0ad0716 0x2f2366c08f0522 0xc4c35a46cf80ea)) (q (w 0xe361c683a68da3 0x7da369c23b04d5 0x84236ac1c10476 0x70431046d7862e) (w 0x1b6611982068c43 0xcfa36dc2ff0571 0xe4419f46dd862a 0x1ae41de433f862a))) (q (q (w 0x1ae622284530786 0xae236fc301074d 0x21c36846e18602 0x1b8e02580c28da3) (w 0x11e430c46e58156 0xf4e09283d28c33 0x76a373c1410405 0x6b429b46e9837e)) (q (w 0x188e23f86228dd7 0x9aa376c0570185 0x60409046ef841e 0x83e107826c8303) (w 0x73e08c81cf03c5 0x5720d8c1b10b99 0x7fa09ec13d0366 0xc2419c41e388fa))))) (q (q (q (q (w 0x173623a83d883ff 0xf82334c47b0cd1 0x1742378c41508ea 0x130a379c23f0482) (w 0xb1a37ac07b0106 0x1be617b86f785fa 0x16c37dc0a703f9 0x71400c867c80b7)) (q (w 0xc6c0ed81df0382 0x17261b585c88dfb 0x2640fc802f0671 0x1c0616e829e8dff) (w 0x24622f8091022d 0x18b208bc0b70405 0xa9431e462d828a 0x1c0e02080c28c7b))) (q (q (w 0xc4c044470581e6 0x12ac20a84088113 0x117411681ce8627 0x184c1238630839f) (w 0x2ea117c68b045e 0x2ea055c0ab0092 0x15c05d4247814e 0x18b623e862c8813)) (q (w 0x1b5a318c3e50c85 0x2041a746438146 0x18e622d86388d17 0x197a09ec3f50279) (w 0x12ac117465f87ca 0x8c623e8230845f 0x1bfa0ffc46503fd 0x11241f046d788e6)))) (q (q (q (w 0xf9c2f843dd87ba 0x8c612d823087c3 0x96e1f483eb0b3d 0xb022f8c107069d) (w 0x17da37fc35d06c6 0x62410480610cb6 0x7e40a981dd03b2 0x4b423881c10c02)) (q (w 0x54c0b881d888e3 0x11c609681c108e2 0x704238800f03b9 0xebc09683e702aa) (w 0x42c0ee43e7820e 0x15cc28085a88217 0x4fc0ad44718aca 0x24049465b8092))) (q (q (w 0x14841c0400b8016 0x7240fc470789ee 0x5bc0874709812e 0x112e22b844a8e17) (w 0x119c2ba40918122 0x107c253470d88c2 0x7d4015809c894f 0xd419e409d83ee)) (q (w 0xdf424a40358062 0x16ac24b470f8906 0x16ae287829e892f 0x174232ac655074d) (w 0xe82388c37d06fe 0x1852165c3a30596 0x4fc0ae44318862 0x6ac2e846158092)))))) (q (q (q (q (q (w 0x6ae1d182cb09de 0x60e0c18179084d 0x742165c4b3098d 0x8d433844c786fe) (w 0x772277c26d04e6 0x118c2d34713820e 0x2bc311471588c2 0x42608481d88c47)) (q (w 0x1c5e1bb83730a29 0x18120c5c18b0821 0x10460fe853f0276 0xca229fc47d0dcd) (w 0xa7a302c293011a 0x7d2373c5150a16 0x4b40ab4719825a 0x118c0e087188e37))) (q (q (w 0x1c7604c85f48e33 0x128238fc3f90779 0x130c2d544a188ea 0x1c86249843c8b57) (w 0x2fa19bc097066d 0xd9c28a4723813e 0x7d2392c4b906c2 0x29c2dc47278862)) (q (w 0x894084472980ae 0x1cae04a86ec8213 0xee2396c33303e5 0x17ba0bbc17502ee) (w 0x1476234812d0a3a 0x171e187847f0b8d 0x1b3a165c2cb008d 0x1ec33e45ef812a)))) (q (q (q (w 0x147439687268d9f 0x11a6096823b08d2 0x56228ec3790739 0x18c2396c103034e) (w 0x12e2397c12f053a 0x372398c4f10256 0x2fa11bc23d046e 0x34c136473381fa)) (q (w 0x1cde17182c08e6b 0xe8a2e9c4ad0ba5 0xf4239cc2ed01d6 0x3ac1d243d18866) (w 0x1cf604c84b88e77 0x76239fc08d0181 0x704135860102a2 0x27400384d08e83))) (q (q (w 0x27607686be800f 0x1346358843b0c11 0x12e201cc03901bd 0x3cc30d40df8106) (w 0xa401781568d7f 0x8a411b4743853e 0x344135474584e6 0xd240bf40d184e2)) (q (w 0x5fe28282c10512 0x8dc1bf818b0cd9 0x1d26278874788ca 0x1d2e09687090be9) (w 0x4e20e5c20d0395 0x8360aa8159030e 0x1c3a3a6c02f02a9 0x4941ef474f88ca))))) (q (q (q (q (w 0x58409c475187de 0x834385810f02ae 0x5d412182688ea7 0x1c2c087816302c2) (w 0x9a632685728487 0x16aa326c2c90749 0x8ec23481f30256 0xc24232833905c2)) (q (w 0x1c6c38581548eab 0x12fc2d584df025a 0x55438581568eaf 0x1d66008868e8e17) (w 0x8ec24b83cd03e5 0x12dc2d585210702 0x1d14138475b85c2 0x1d16330867104e3))) (q (q (w 0x1d76083822703bd 0x17423afc3cd03a1 0xd2c39b47618536 0x12fc11b84d303a2) (w 0x9ac396823689a7 0x1d1407380d5008e 0xb0428884c90ce2 0x1b9400640d58cc2)) (q (w 0x159c07a86850e6f 0x131a3b1c05f012e 0x159c23e81eb0466 0xcd414d857f05c6) (w 0x54a3b2c30908ca 0x90406e810302e6 0x131c219848503e2 0xb041718765092a)))) (q (q (q (w 0x15ec3b184bf0986 0x119419a802d012a 0x1cda0b9c2850612 0x54a39bc0f50c6e) (w 0x1cdc2b947658206 0x15b431f85988e6f 0x8ec33e805f0e6e 0xb8c14d84c70466)) (q (w 0xb3404a817301aa 0xc242328335005a 0xd842b282850bb6 0x17e1848321063e) (w 0x104c32f81510c55 0xc0415740d58a52 0xe3c36f417387e6 0x14a62d4838f81ea))) (q (q (w 0xc2402f831f06b6 0x214341405f8b36 0x1a1432fc0bf0186 0x2542cd86df81fa) (w 0x17e02f85650bb6 0x1c3c14f83c90879 0x11a387c2bf0696 0xa6c3a2875301ce)) (q (w 0x1384264870f094a 0x141428184e30a0e 0x1a3c144806509fe 0x119419a802d059a) (w 0x1cdc04b868e8e6f 0x157c3b1868e8e6f 0x1cda3a2c02d059a 0x119419a802d059a)))))))) (q (q (q (q (q (q (q (w 0x1d163a2857a8e6f 0x119419a85db0e6e 0x1d7c2bf47378612 0x7f4101823308fa) (w 0xf723afc125039a 0x4b42bf83ef0c1e 0x15f43af856703e2 0xcd414c80950abe)) (q (w 0x183e092830908ca 0x13b409c870f0ec1 0x4e60b384e509e2 0x8ec234869103a1) (w 0x69c338850d0272 0x5540c3860f0cc2 0xc008801902b2 0xcd401682cd0e6e))) (q (q (w 0x4e62ed830908ca 0xb3414d83610949 0x90c0b2864e82cf 0x10f40d680e7090e) (w 0x1d4c1d882bf008e 0x1941848167053e 0xb434780970a06 0x13fc28384e309f6)) (q (w 0xa2428284c909c2 0x26a023c745059a 0x26a0b2c515099e 0x83427481678982) (w 0xb41b081650536 0x10f428683b082cb 0x90e15f834b053e 0xafe1c781730b4d)))) (q (q (q (w 0x16742cc83ef0de1 0x59409682bf0b2e 0x4400c8155024a 0xd6c2ed80470006) (w 0xcd414c82cd0502 0x11e09c830908ca 0x55209cc10f02a5 0x1d64096868f0032)) (q (w 0xc7c023832082cb 0x1c2a023c05f0612 0x141421e84e10796 0x129414480650696) (w 0xafe01682cd0d1e 0x9fc30986410ae5 0x15942cd80fd095e 0x130600c81590346))) (q (q (w 0xa6c2ed8095057e 0xafe1848465066a 0xd2c21e83c90e9d 0x443ac84a500ca) (w 0xb4166829b057e 0x176c1848465066a 0x138c2708752857f 0x130414484ff0a0a)) (q (w 0x1c1401682cd012a 0x119419a8095057e 0x131a15fc5db0612 0x7bc12186e705c6) (w 0x1a3c00c815503e2 0x25c0b2875908ca 0xcd415f82cd005a 0x5962ed830908ca))))) (q (q (q (q (w 0x90e26f85030511 0x166c15fc5d30b51 0x1a3c00c81590346 0x59423880970eb2) (w 0x119419a802d059a 0xc8402385db0612 0x11e02f8309063e 0x174202fc4c309a5)) (q (w 0x13c20b2c29b0252 0x14c406a434b8eca 0x3560d285110dce 0xf2628c820b0ddd) (w 0x7d421981510771 0x99413381c70426 0x82c21e41518ce2 0x7bc1db80dd04d6))) (q (q (w 0x55c0ac812703e2 0x546396840102a2 0x129426a80030135 0x82e1ae82cd0dfe) (w 0xc2418f8365008d 0x84e03f8724808f 0xb4030807f0cf9 0x176c1848465066a)) (q (w 0x3c00a815884cb 0x744171821284cf 0xcd401680610476 0xee623285db0612) (w 0x18413381670ce1 0x13ba0b3c67d005a 0x1fc25f80d901a6 0xc2419a802d00c2)))) (q (q (q (w 0x160413284650bb6 0x1ccc2cd4433808e 0x1d42ed8433012a 0x19f2260c1d7008e) (w 0x131e2328335005a 0x198411d867101a1 0x176c18484c68993 0x131c2648580898f)) (q (w 0x130418e8017097e 0xb40eb804700c2 0x176c1848465066a 0x176c04a87328983) (w 0x11c03a84c10b36 0x8940ef44c183ae 0x98c21844c98202 0x640ee81df02b2))) (q (q (w 0x20c36742638022 0xb34131805e899f 0x59a02fc3210992 0x59e3308061005a) (w 0xc7417180170b55 0x8ec23483b903a2 0x11c2af806102ce 0x119419a802d0982)) (q (w 0x77a0b3c5db0612 0xb02131c10102e2 0x74424c82e30906 0x120e083868e8773) (w 0xcd40168097069e 0xc8416685db08ca 0xd3c0828309063e 0x138e02e82ca89a7)))))) (q (q (q (q (q (w 0x4041e244e582b2 0x2fa080c1070382 0x15840b380fd00ea 0x176c04a84c1008e) (w 0x714358858082cf 0x16021e2c105098e 0xf140ee81c500be 0x176c2328335005a)) (q (w 0x55a02fc309063e 0x7f40d181250e06 0x15cc2db824b04ea 0x7140ed821d04c2) (w 0x17e02f85db012a 0x139c106836102c9 0x5960c3826309e2 0x7740aa81590386))) (q (q (w 0xcd401681050022 0xc8416685db08ca 0x131a0c3c309063e 0xb4267818700be) (w 0x11942ed8309066a 0x17c04084d280bf 0xb2417a405f82ce 0xc741ce80e905ba)) (q (w 0x130c1b286170a3e 0xc242328335005a 0x62a0b3c5db00c2 0x74417185110a62) (w 0x12740f8812d06c6 0x541338155063a 0x9940b3800f002e 0xc2419a85db008e)))) (q (q (q (w 0x1262007c05f08ca 0x3a0b3c4850412 0x3e02f83090c12 0xfb420a83b30b99) (w 0xb34082848280bf 0x146c0bb8400830f 0xb34261852b0d1e 0xcd4016831f0642)) (q (w 0x77c2ed830908ca 0x5620c5c1dd0872 0x62c008815502ca 0xb340c381dd0386) (w 0xcd4016831f0642 0x5962ed830908ca 0xa6c24383b10879 0xa2425284ff0a06))) (q (q (w 0x76c08383610446 0x59400181c503ba 0xcd418f8321059a 0x3c023830908ca) (w 0x15ec0b9857e82cb 0x61e271815682e7 0x19f20c5c1a70ca1 0x9940b2426380c2)) (q (w 0xc84166868e82cb 0x4141a74267863e 0x17c413342758106 0x25c04082750612) (w 0x39405d42f58132 0xc7434782c9030e 0x164109812d0082 0xcd404a85ab0eae))))) (q (q (q (q (w 0x132c03a830908ca 0x176c04c80970972 0x25414b854a80b3 0xf1603a85db06c7) (w 0x17606b80d300b9 0x176c17a85ef008d 0xf82200c04102ca 0x130c29985ab0826)) (q (w 0x120e2d5865d0827 0x16409681610271 0x1a3c15d82d10b56 0x137c1848465066a) (w 0x176c04c8097097e 0x10f40b1851680b3 0x13941d881ef021e 0xb74172829b030e))) (q (q (w 0x35c1b080d30426 0x119419a8059063a 0x12fc26f84c30612 0x1662ed8099012e) (w 0x1d5c18e82bb0d1d 0x9840d682cb0866 0x11c02c8099012e 0xc24232833505ea)) (q (w 0x35e00781650bb6 0x43e2cd82bf0b01 0x11c02c81a301ae 0x59400785db05ea) (w 0x10dc066835080b3 0x6440c981f5030e 0x130c28f841305e6 0x3942d583e1025a)))) (q (q (q (w 0x16ac38d874b0802 0x11c18d80970132 0xc24232833505ea 0xa0c00781650bb6) (w 0x8d41a540cd80b2 0x35e06881f10472 0xa6c06b86b702e5 0xa6404a8281019a)) (q (w 0x11c02c84b900ea 0xc24232833505ea 0x5942ed80970132 0xb9402e83c4819b) (w 0x33418e821305ba 0x119419a82f5008e 0x176c04b80990612 0x32c0a8405d82ca))) (q (q (w 0xb2c11a822104da 0x14ac25f81ad0ce2 0xafc0b940cb8986 0x120c14d80cb0b36) (w 0x16414c82810506 0xcd400782f5008e 0x25c04c830908ca 0x1740d181650bb6)) (q (w 0x34c277810e80b3 0x68c02c831d01b2 0xbd402384bf00ba 0x25c04c8309001e) (w 0x11c03f81650bb6 0x1660b285db05ea 0xd9402c405d8c3e 0xb400b82628197))))))) (q (q (q (q (q (q (w 0xe7c07482ca819b 0x1a3c15d82c90eae 0xcd400b802d019a 0x11942ed8061063a) (w 0x17402380590612 0x120c38d40cd8196 0x3a416e87010596 0x143c13283a1073a)) (q (w 0x32c18e82850986 0x1840668059001e 0xcd4016805d008e 0x3e2ed830908ca) (w 0x11e1ad838f0b35 0xc7a02cc1c30ce1 0xc243048309008e 0x1d32023c0810b52))) (q (q (w 0x9c0aa405d8052 0x17602e83390056 0x89c358805904d5 0x13241668511046e) (w 0xc24040831f0642 0x11c007837f06fa 0x166c07e869a808f 0xc2430486630b02)) (q (w 0x16c071405986e2 0x92c053830505f6 0x166c2db84af0752 0xc7c1ad85810ae6) (w 0xc2402c83790102 0x11e007804706e2 0x55a010c0210301 0x25c03340598082)))) (q (q (q (w 0x9d4067826700cf 0xc7c0e081db0dae 0x32e02380810612 0x11c06581070d15) (w 0x11e412684a2808f 0x33609683d48197 0x34e0d680e704e1 0x19c41e682370cd9)) (q (w 0x5640aa8339034e 0x64008809b041a 0x133425284e90006 0x11c41bf851109ee) (w 0x3c1a68465008e 0xc2418f8321059a 0xac121870a8007 0x41708339004e))) (q (q (w 0x600084a5021f 0x9a40f580370335 0x16dc12580a701c6 0xdc42b285730b02) (w 0xc7c16680010006 0x3c0238321069a 0xe30e84650612 0x29c01bc0f5017d)) (q (w 0x5462b9859b0273 0xe001815780ea 0x3c001837908e1 0xfb41de4003808e) (w 0x58e04b85fa82c3 0x5640d387470ce1 0x14c426180190022 0x119400085110582))))) (q (q (q (q (w 0x1c840b1416586fe 0x7bc19c41738392 0x640088155053e 0xec40b9843d0986) (w 0x5520c0c37f0612 0x1c2426180190022 0x646294859a830f 0x5c40d480ef01b5)) (q (w 0x64008801302b2 0x31c0b284c30e22 0xec40c08173090a 0x135c0c38127025a) (w 0x13e416084d90a12 0x6441bf851109ee 0xd341ad82cd0002 0xc24232831f0642))) (q (q (w 0x4e014870a8023 0x4c19c40298256 0x137425b80990256 0x141c096829e8027) (w 0x138427f8029030e 0xa615e817f0512 0x119411d81630ea9 0x6940d38748818f)) (q (w 0x26425c84bf01a2 0x5c009852d018e 0x119411d81630612 0x36439a40d188d2) (w 0x8ec068831d01b3 0xe02068c0110612 0x119400985210052 0x1d4438440db8612)))) (q (q (q (w 0x119423a83b301b6 0x36e14c85a90b42 0xa7438480290eb5 0xccc06d85a5025a) (w 0xfb41e1402988ca 0x7bc338815301fe 0x144c1d9843d038e 0x15942d0845d0b4a)) (q (w 0xe0415e828881b7 0x4c26185210a0a 0xa419c80610132 0x5c068830908ca) (w 0x3c02380030022 0x36c240849e8027 0x12fc23a84a9082a 0x33403085a50986))) (q (q (w 0xb84173810f0672 0xa0400b80130576 0x441b8830908ca 0xc06885a90b36) (w 0x642009c00f008e 0x4c18e802986b6 0x11c001830901a2 0xecc0b04013801e)) (q (w 0x346286829e819b 0x130c075864d0581 0x3cc11740db802e 0x15942c085a901df) (w 0x43e0078379008e 0x2fa0acc29f0671 0x586342868d0d12 0x1d402385650b6e)))))) (q (q (q (q (q (w 0x12d40084165821e 0x11c00783090006 0x372001c165029e 0x406d40118472) (w 0xc7c18e82c900f2 0xc240758365074a 0xdcc1bb804708ca 0xc0a78013001e)) (q (w 0x25c3a581588003 0x62406e4003800a 0x71c0f981030e86 0x4ac02e872f0672) (w 0xc25c80990dae 0xdcc38b85110a16 0x32001c46506ee 0x1b7c04f80a50d0a))) (q (q (w 0x159408780f30b36 0x10f2009c581008e 0x35437383af0792 0x98c06d833900c6) (w 0x83a031c51108ca 0x199a06ac5190442 0x35421e84ed0396 0x1402e83b701d6)) (q (w 0xa0c38b851100c6 0xc2418f831d050a 0xddc000804708ca 0x4c007837306f2) (w 0xa0c001400586ca 0x3c184831d050a 0xe1b280050002 0xc7a002c04708e1)))) (q (q (q (w 0x11e001830902ae 0x34c2a580550b71 0x166c05383670a22 0x11c1a480030ae6) (w 0x4c002800f06fe 0xa0c0018706800b 0xb840008309063a 0x1be42794047801e)) (q (w 0x166c2d48047068e 0x6b406b40478006 0x25c04c83630972 0x1d414280470672) (w 0x1194184831f063a 0xa400280130002 0x1c7406340038006 0xdf400082850506))) (q (q (w 0x8ec0b1800f06fe 0x119400280130006 0xc7406c83208003 0x14001823b0002) (w 0x153a000c3090026 0x1b5a001c0010102 0x1aec00140058382 0xe2c085af01de)) (q (w 0x42ad80750c35 0xc2c180f30b5e 0x15c1ff86e08007 0x45420283be801f) (w 0x974208401387f6 0x170c22884a28053 0x11e23c80a704ba 0x170c02981a101c5))))) (q (q (q (q (w 0x11e405580a704ba 0x9e412281b080c7 0x26406d40ab84fe 0xacc14c833900c2) (w 0x15642b9805707fe 0x140414084650612 0xdcc1bb800105da 0x1cec184831d0b5e)) (q (w 0x13442b240618006 0xe2d4800300c2 0x186a030c0e50811 0x42ac80c781ea) (w 0x1564063859a81a7 0x16bc03a80030002 0x3561e581368007 0x176206bc0810ac9))) (q (q (w 0x15c2dc40d980ae 0x129a071c59d01b7 0xa077c47504be 0x186c2ac410386ca) (w 0x3402485b8821f 0xce404a855902af 0x214000846505c2 0x166c18480d30116)) (q (w 0xc1a483670e0e 0x42ac40d38206 0x5961a4870682b3 0x5b2069c0d30ac9) (w 0x166a0b8c1b30372 0x136c08641738206 0x5ac0db842282ff 0x93405580cb04fa)))) (q (q (q (w 0x1d437440ab895a 0x18e05380630b86 0x1602065c0f502e5 0x42ac85730156) (w 0x34c0b981d706e2 0x18c2b940ab8196 0x32c055822702b2 0x10f2031c0d306e2)) (q (w 0xedc08640ab81aa 0x12cc28b84db087a 0x33c11580670986 0x76c19080190446) (w 0x140e08081069e 0x119418480d300c6 0x18e00183490002 0x19e12c825302d9))) (q (q (w 0xc1b3810302c9 0xce404a80e28007 0x1194184800305c2 0x40c03180010ab6) (w 0x1d403083a08007 0x3a42a040618b5e 0x154c1d080f30bd6 0xd94184831f00ea)) (q (w 0xc00085db012a 0x176c04a806080c7 0x32e20583ce80c3 0xd94031800300c1) (w 0x3b4181854280c7 0xb426740cf8566 0x19fc03140d3866a 0x1af42ac40638006))))))))) (q (q (q (q (q (q (q (q (w 0x38e140800e81ab 0x40e18083ff0851 0x352086c4250ae5 0x55a06ac001012a) (w 0x156406a80850116 0x166c2ed8001012a 0x3562b2800300c6 0x14fa031c0630b35)) (q (w 0x20406a415783aa 0x5ce39585da82cb 0xc00085590b6a 0x89c37e406380c6) (w 0xc24190831f005a 0xc2ed8465066a 0x354031830902ca 0x18e122816c8007))) (q (q (w 0xfdc29f84550a75 0x124c12080aa81ab 0x57a055c1f703f2 0x4640e783fd0362) (w 0x12405285c082cb 0x2140018379001a 0x6060ac86bf0116 0xc1bc80c70af5)) (q (w 0x61e05286ec818f 0x31c042808b001a 0x5640c0857b01ea 0x31e2b2800306f2) (w 0x182031c24900c5 0x3cc087406186ca 0x124061410f8002 0x22c2ed8095001a)))) (q (q (q (w 0x564079810f010a 0x1842bd410f818e 0x43c063815901ea 0x1594063815902e6) (w 0x31e07a816080c3 0x400183790aae 0x56607a86e4821f 0x340b0c0a50dc5)) (q (w 0x3d408780850116 0x400183790aae 0x4dc06884e8821f 0xf340c7802f01a3) (w 0xc2419c849703e6 0x4001823b06fe 0x1a8c030402f88ca 0x63c06841378006))) (q (q (w 0x74439382e3079a 0xcd401680010476 0xc2ed84650612 0x22c0ac800c81a3) (w 0x3442a880c7010a 0x408781370aae 0xde40a840c780c2 0xfc40ad410f8006)) (q (w 0x36c2cd41378286 0x3d40c34151814e 0x22c0a8856d001a 0xc1bc810f010a) (w 0x25435e410f818e 0x25435e80c682b3 0x5ce0878061005e 0x56c2cc83ad07a5))))) (q (q (q (q (w 0x4641fe81370786 0x1242dc859708ba 0x130c1428281001a 0x16bc19082cd0582) (w 0x5cc03a80850116 0x58c04a83330132 0xdfc087823b005e 0x184184837906fa)) (q (w 0x43e06384650006 0x10340d5817704dd 0x4661d781d1081e 0x8f424881350c55) (w 0x1941d7843d0232 0xd74166809b0416 0x54406d856c80cb 0x31c35185db012a))) (q (q (w 0x3440018061021e 0x153a04dc061021e 0x15842ae80010e52 0x31e04d800306f2) (w 0x25400086bd0a9d 0x176c19080db80ea 0x43e04d80c70612 0x19206dc0db0bb5)) (q (w 0xb433083ff019e 0x1bfc26a84eb00ae 0xa6c14080d90ac2 0x25414c80d50ac6) (w 0xcd406d85af0bb6 0x153c2ae84650612 0x26c063810f0002 0x1952032c00300c2)))) (q (q (q (w 0x3d420480750602 0xde40178561012a 0x153c03280d106e2 0x418480610136) (w 0x186352802f8006 0x1ca400183790b35 0x194071856c80cb 0x1564001837900c2)) (q (w 0xa6406c40618002 0x1842328309066a 0x26e2ee80d480cb 0x19603283650b35) (w 0x119403080d30bb5 0xbc0328309063e 0xa7a030c0010ab2 0x124c286843d0796))) (q (q (w 0x2ac0fc81f709d2 0x17d2032c37f0666 0xc840ee82cd0032 0x19419c80970102) (w 0x4232837d06fe 0xc18480050382 0xee2000c061005e 0x130c25c84f10482)) (q (w 0x7740b3801902ea 0x175418d82cd0dfa 0x430585db012e 0xc2400281c108ca) (w 0x181c030802f0006 0xac2000c02f0612 0x32001c2fd051e 0xe2017c04f0092)))))) (q (q (q (q (q (w 0x106c12b4039807a 0x100c14683c080c3 0xae417482ac80cb 0x102c1ee40ab856a) (w 0x56c0ca814c818f 0x3cc32b40cf82be 0x34e17f842a81a3 0x31a06ac1330bed)) (q (w 0x8d400840c78532 0x36e08281008023 0x38e34285b30cbd 0x40614a811f0785) (w 0xf6a082c03b07bd 0x28427e410f883e 0x29c320411980c6 0x1844087413381e6))) (q (q (w 0x1aaa087c47502da 0x4940634135882e 0x4de05380c2818f 0xf0a0a8c0db03b1) (w 0x14414a80bd0046 0x1961fc806482c7 0x1b520b3c4730e11 0x1174080417388da)) (q (w 0x5d623e84188203 0x1c6a09ac3f30269 0x11b4393417787d2 0x60406381d08303) (w 0xe32063c3790bfa 0xb24347418185ee 0x112422a8200830f 0x168c1f285a68313)))) (q (q (q (w 0x64602b85e2831f 0x78c22a81d3021d 0x19ca087c14104aa 0xfbc1754193834a) (w 0x8ac06e41958766 0x93c063419b8446 0xc3419b40c786f2 0x90409386008343)) (q (w 0x89c11986ae834f 0x55e05081568353 0x1bea0d5c0990ca5 0x1f425f41b18282) (w 0xeea0cdc19b00ee 0x1f408541b78382 0x77c0e282868217 0x71e02b85e8838b))) (q (q (w 0x1620e4c2270acd 0x8fc0a840598346 0x5460e081ab0342 0x7640d5869301b5) (w 0x36e0e081a102a2 0x54612880f304f5 0x148a0a3c14703c5 0x68e08383bb038a)) (q (w 0x71630286b9064d 0x72e1b9835f0741 0x6c204bc0970e79 0x25c33d41b184ba) (w 0x8d400884f1097e 0xbe417f82c6812f 0x1c4c0cd83ba839f 0x756057821083a3))))) (q (q (q (q (w 0x5d41ec860d02d9 0x128422784890916 0x93425584150936 0x7ae028873e83c7) (w 0x874076c0ed0c49 0x7c620b864883df 0xc7a0f9c4450675 0x10840c141f58be6)) (q (w 0x5a60b482c305fe 0xe9a0c1c1270e61 0x16820fbc38706d2 0x82e2cd85890a5e) (w 0xf6c1ec803f0291 0x39e07386ea807f 0x5261c482a10675 0x8362aa83eb0b1d))) (q (q (w 0x1a6a0f9c43f03e5 0x7c207ec0fd0716 0xf5a0f8c47b0546 0x5ec0b68423042e) (w 0x934118827d04f2 0x83e0e9866a82f7 0x1a02109c0750b7d 0x1ec06f421781d6)) (q (w 0x8c61b2827681bf 0x1b0211bc0a90bc1 0xe14360423d8712 0x906046832c847f) (w 0x672121c08f0d29 0xecc29c4105820a 0x9361c286dc848b 0x372120c2930481)))) (q (q (q (w 0x34a0c9c19306ea 0x28c00640d3880e 0x100c06640a3815a 0x2dc23f834484a7) (w 0x95623f8686816f 0x33212bc2d506d9 0x2a414b40cd880a 0x97e028868284b3)) (q (w 0x842130c0750969 0xfb40f842638152 0x996155834083e3 0x272133c08d0c95) (w 0x3cc204409d8476 0x9ae05485ba84d3 0x9be221843f0cdd 0x48e12281230781))) (q (q (w 0x1a5a122c1810b59 0x9c61f7845d0766 0x514316819f040d 0x8540f2419f88fa) (w 0x1c431f41e5839a 0x1b622e806d03ca 0x86c27a80690c7d 0x11f403684590432)) (q (w 0x1b622e81cd0766 0x1b40a2827102d9 0x734034820280e3 0x7a2034c47d00e2) (w 0x117408e83bf030a 0x5b4058819e80e3 0xecc036806900e2 0x18c0a34069839a))))))) (q (q (q (q (q (q (w 0x4040348271001a 0xb6a031c3b3039a 0x23400640218042 0x74c0cb4069810e) (w 0x1c6043800c80db 0x23622d82910199 0x1b6a058c0f503ed 0x116c34f40cd8516)) (q (w 0x51612485de823b 0x8fa0a3c4730341 0x3cc09b4185862a 0x67e23981aa832f) (w 0x7120d0c47903c5 0x11bc04b41ab88b6 0x36e23680da812f 0x7162d283e50b41))) (q (q (w 0x175c0ff807502b1 0x36400782990502 0x100c010806482b3 0x73612283a68043) (w 0x78e14086a50ac9 0xd6c01080f50399 0xc240f180d7063e 0x1b1a010c1590602)) (q (w 0x3d439140d7835a 0x736292800d010a 0x7320f1c28d04a5 0x41f183b30202) (w 0x84c2eb40218042 0x3c1568281007a 0x3e198805701b2 0x156401ec3e90b49)))) (q (q (q (w 0xb140108001001e 0x604161836e81b3 0x36418c800f01ea 0x842d283e90ab2) (w 0xfac2ac400f8002 0x40ac80218b42 0x19640a9400f801e 0x177c009816c81b3)) (q (w 0x4e10081d30312 0x110424481e3058d 0x56607880c48203 0x112c12141818116) (w 0xe5c05486768313 0x6242c480010b26 0x54c2d4812d0b4a 0x276139821d013a))) (q (q (w 0x2720a9c0f50189 0x166c0c0854b035a 0x3fc2ac808b02a6 0x2762b2811f0042) (w 0x22c04e80e50189 0x5642a5409d8aca 0x2740f0821d01da 0x27604581d70ab2)) (q (w 0x13400e81ef0a95 0x4a00ec559013a 0x1a8c2cd4013888e 0x1592026c5a9001e) (w 0x57c0b280ff0d16 0xfa42ac81bd00ae 0x41f185a5038a 0x36c1168564813b))))) (q (q (q (q (w 0x9e413e821d0cd6 0x47e304856481b7 0x3cc2f280db0ab1 0x41f180c70466) (w 0x274007859b06f2 0x6f4068409d8ae6 0x18e031811e818f 0x156401083e90b4a)) (q (w 0x1342c0809d018e 0x16a400083e30612 0x18a026c00f0b36 0x12c42cd83e30612) (w 0xfa42d2800f009a 0x18e00080210ab2 0xc7428e807f030d 0x51c0168365096a))) (q (q (w 0x18c2b9846b040a 0x1194184855907d6 0x166c2d483790002 0x984134402d801e) (w 0x11941848205012a 0x12c401685a906f2 0xb6007859b009a 0x1d4007861d0b35)) (q (w 0x18540bc8028809b 0x7b4006810d0cb6 0x1a8409883b080c7 0x145c278831d0506) (w 0x12e425f86ff0582 0x20c37a821f044a 0x7041a785f900f6 0x3fc0888565000a)))) (q (q (q (w 0x16f40b6817102be 0x1194184837106e6 0x3c2cd848f07c6 0x4f4016841508ea) (w 0x160008057038a 0x1604007867f0b35 0x20e16484a480f7 0x12d418e85ff00fe)) (q (w 0x14e029854b06ca 0xdcc0268309012a 0x166c1bb8005076a 0x1fe2c0807b001e) (w 0xdcc026830900a5 0x1ec1bb8005076a 0x14e2c0800f0b36 0x13c08d805f019d))) (q (q (w 0xa6402985b3014a 0xddc002807f03fe 0x41f181ed00f6 0x3c2cd8581005a) (w 0x170c00981c4800b 0x11e405381b104ba 0x4e1f18190801f 0x45403181570389)) (q (w 0x4e1f180130226 0x4002800f0ae5 0x46c0af4005805a 0x7140178063037a) (w 0x4c014810f0142 0x5ac0cc400f87c6 0x594255803b029a 0x3c0e28057038e)))))) (q (q (q (q (q (w 0x12ac12881e6801f 0xb4002800f037a 0x179c18940138002 0x6f4255841500ae) (w 0x41f1800f0026 0x141348005005a 0x186401f4005809a 0xcd41b8810101de)) (q (w 0xecc02f86ad0532 0xfa42d28475082a 0xb400285590042 0xc24232800107c6) (w 0x3e0988096800b 0x162435e80910b65 0xfcc1564013800a 0x99c22b862e805b))) (q (q (w 0xee062802f8b66 0x1362fc819b069d 0xe441a280b70209 0x1ad2029c31508f6) (w 0xb1c00683110046 0xae415a82f90552 0xa440ca86d104be 0x142c4845b03c6)) (q (w 0x15641f485a50047 0x47202fc3e30042 0xb1c0e9848d0622 0x11f40ba813502da) (w 0x116c0f1808d0766 0xa3417f82b280c7 0x6740198053058e 0x7c431e82a500f7)))) (q (q (q (w 0x164c1f183b308f6 0xfa42d2802100be 0xbfc157407f8ab2 0xc540ea408d851a) (w 0x7c403f808d058e 0x169402f8593054a 0x15641f1802107d2 0x14e1d980528043)) (q (w 0x100c15980410245 0x14c163828d05fe 0x4d42c480050b26 0x842ac847d00c6) (w 0x11ec03d40538766 0x14c1d9863d03e2 0x8e011859280a7 0xa94011405380a6))) (q (q (w 0xbc05f402380a6 0x117c04780f502a6 0xec05f402f8b36 0x97a01dc45f011e) (w 0x23c06086bd0112 0x15cc009801c80a7 0x16cc05480a70b26 0x3cc2c0802f011e)) (q (w 0x1af2009c0530076 0x162400285930152 0xd94362401d8026 0x17641ff859b056e) (w 0xa9c19e837100ae 0x22c0518085001a 0x4c2c480050b26 0x1e4347401d803a))))) (q (q (q (q (w 0x12742178045004e 0x4b40bb8299069a 0xcf4238838308c6 0x8c1b881930b4a) (w 0xbc4177861707f2 0x9cc1d282210452 0x166c2a58365035a 0xed407a80a901e2)) (q (w 0x1564002859303ae 0x4c2c480e301ca 0x8600e85810042 0xa9423886450b49) (w 0xbc419e81930532 0x3b41d2820906e2 0xd9406b818b0c2e 0x164c05480f10a96))) (q (q (w 0x15640eb80e5000a 0x1604009858901c6 0x4e01085a1003a 0x38c00980f50b35) (w 0x13ca009c0e301e6 0x12bc07e401d8602 0x8e07c85ec8043 0x12f2013c37104a9)) (q (w 0x12ac2f2402f8472 0x8ac16f86f28077 0xb2429e824f092a 0x182419184350616) (w 0xd941ce84610102 0x14e09380d8808b 0xfa02fc22f0ac9 0x11d420a83b307da)))) (q (q (q (w 0x9f41078634807f 0x61411e82c680c7 0x1ee002858880f3 0x63406a407f8b26) (w 0x704233832f03f2 0x2261b585ce810b 0x1642045c0b30685 0x34a046c46508c6)) (q (w 0xb4001408f8376 0xb0c00480510dc2 0x16b2001c021051e 0x12bc07b83ab0c66) (w 0xe001802d8602 0xc6019803103f9 0x40c04780290841 0x6f41ff809b028a))) (q (q (w 0x52a014c2c3095e 0x7f400681bb0232 0x12bc372813304fa 0x14d407b824b0052) (w 0x682001c003005a 0x4c2b2402982f6 0x6e00d800c8027 0x4404c8015097d)) (q (w 0x59c0ec81db0212 0x11cc0e0860103f2 0x14c0cf81d08023 0xe52016c1070382) (w 0x11cc01640338152 0xbe11a802e805b 0xab2047c2930155 0xa8401940398072)))))))) (q (q (q (q (q (q (q (w 0x24614881aa8067 0x19a2030c39700c1 0x75c0494097815a 0x2660eb81208127) (w 0x2a04dc6cd0ac9 0x75c048400b83ae 0xfe01f85908123 0x16613e80590175)) (q (w 0x3204ec42d07a1 0x19e434c40a38b96 0x181403840a5854e 0xc3c2e4843f014a) (w 0x22604482fd0516 0xa9c1a1863b058d 0x1814043800d015a 0xa4c00640a58112))) (q (q (w 0xcac21f80790652 0x1e6044830f014a 0xe1436e806f06b1 0x11040a48079058e) (w 0x224052832b087e 0x22c163406f861e 0x1e6037836b06d2 0xc9415880350035)) (q (w 0xcb414980a28037 0xc0403c806f0036 0xc3c150838903e6 0x1bc1b4836b058e) (w 0xa34201871e8037 0x1be0968602806b 0x832017c02f02fd 0xfe2aa83e9007e)))) (q (q (q (w 0x1d40fd809500b1 0xfc2c8853d025a 0x9e40da849b043a 0x119c0f684ab04fa) (w 0x94401d855504a2 0x18a01fc0f300be 0xfc2b584790052 0x12ac07982510076)) (q (w 0x97c29340298af2 0x1be412b403b8da2 0x166188803b007f 0x16602c83f90121) (w 0xad416b82e9058d 0xa4422d83fd0b8a 0x1b4412f831108a6 0x26a02cc0590076))) (q (q (w 0xc4401d8059007e 0xfe1f786c88077 0xe202cc6830571 0xa9c10583a501ca) (w 0xfc15a835306aa 0xc641da804b058e 0x18e416a82ed06b6 0x9041fc805905f2)) (q (w 0xa4401d86d108b6 0x1b4401d8241001a 0x112433a403988b6 0x5bc2fc403b8732) (w 0x1804015832e807f 0x20411381f48057 0x17e152823680b3 0x1562031c0f302c1))))) (q (q (q (q (w 0xe42b740498092 0x2260ad855880f3 0x1b62045c6430019 0xffc2ac409188fe) (w 0x28e23681a68137 0xaa030c47700c1 0x6e42ac402b88ce 0x2ae0de8558814b)) (q (w 0x1562059c3f50ab1 0x15c2ac40b78366 0x13e027855880af 0x156205dc13b0ab1) (w 0x5042ac40c78286 0x34609f8558819f 0x262069c15d0ab1 0x2ac0694099829e))) (q (q (w 0x35602b82b48157 0x35e2be80390aed 0x7640d1843b00b9 0x36623f811680bb) (w 0x2de05280b702d9 0xada004c009011d 0x2fa047c0570136 0x3206dc0a1010e)) (q (w 0xf72018c1370062 0x1ca071c2a9018e 0x9041ab800d013e 0xf6c226845305b2) (w 0x1054071847504de 0x2660b4809880e7 0x36406981d3016d 0xa341fc86da813f)))) (q (q (q (w 0x80c03680d2816f 0x5c1a7406d83fa 0x1b404440178032 0x6ba00cc0d10092) (w 0x60c26281550086 0x8ac111804d00ee 0x6dc083871300a6 0x8c2021c1c10216)) (q (w 0x2aa026c1070102 0x14e024809b01a2 0x1b604d841501c5 0x9aa040c0390389) (w 0x6b40bb408980ae 0x124027800c8157 0x11e1cb80468093 0x182430b8307004d))) (q (q (w 0x13e14c80ca804f 0x22a065c0eb0395 0xa9405980d5052a 0xc2063c63d018e) (w 0x11c2b940318c6e 0x6ec0a840478cc6 0x188410e80610b02 0x14014848f0cc6)) (q (w 0xa62478046800b 0xa400984d10b35 0x1acc009402980fe 0x1401440478052) (w 0x162400e80470026 0x76083805c800b 0x332002c5b10009 0x10c2014c09b00ae)))))) (q (q (q (q (q (w 0x12ea023c1bf0122 0xcfc163405d80ce 0x19e043804880c3 0x70403b807d000d) (w 0x101c0528426800f 0x27c05d805d0842 0xcc054809b00ae 0x14404c405d88fe)) (q (w 0x1961fc80b700ca 0x31203ec227042d 0x64034408780d2 0x19c09b40198182) (w 0x122048c0f50272 0x1ac01840998142 0x29c12580bf00b6 0x7640cd81dc8063))) (q (q (w 0x1ae01c85a080b7 0x1aba04fc0390b3d 0x15d2050c077001e 0x164a052c56b000a) (w 0x15e205bc5a9000a 0x167205dc583000a 0x1b4a062c58d000a 0x12201fc225007e)) (q (w 0xe2c19d82b7062e 0xa94059847b0602 0x168c002858e8093 0x1ab420e803a819b) (w 0x167400d858a8077 0x27424a401b800a 0x1a9a04ec40f0252 0x8ec01581c1000e)))) (q (q (q (w 0x16940248592800f 0x1acc2c5402b8b36 0xa8c05882c68093 0x15c18086470052) (w 0x1ec01540b18b36 0x19c061402b8162 0xac2d24067817e 0x354149808a8057)) (q (w 0x1ee05982a5012e 0x33c05381a903f9 0x25e1e3802b0ae6 0x25c1e3807d0055) (w 0xec1c982c68163 0x1cc09286010466 0x2cc04b84670736 0x1a420a802908ea))) (q (q (w 0x16541e3802b00da 0x494039403b80f6 0x89c353801100ea 0x1ac05981c10736) (w 0x25c1e3802b0b52 0x21a008c0b10076 0x3cc02b802b80c6 0x4600885808077)) (q (w 0x42015c0f30055 0xee03f80118076 0x7c0e7831504c5 0xa94063805705a6) (w 0x46008803b0166 0x7e054803300c1 0x169201dc2a505a6 0x42c05040618022))))) (q (q (q (q (w 0x70408482270d4e 0x3c34e40638b02 0x14f404a810b00ee 0x166c07a8227017e) (w 0x1ac365810900c6 0xac0e080610b02 0x19a007c59300ae 0x166a030c1370132)) (q (w 0x1a406040678122 0x2429a801880db 0x16a423c809b00ae 0x6600780110ae6) (w 0x18c04a80370b35 0x1ac2c086cb02e6 0x15c2d2802b0ae6 0x1b2015c0190022))) (q (q (w 0x26c02980090a6a 0x23c027817c8013 0x12c4176809b0052 0x123c1cd83790746) (w 0x23404085a50032 0x39403580390022 0xac033802b00c2 0x6402b80088033)) (q (w 0x1c2004c0110056 0x7f40f580c101a2 0x89c1368233014e 0x15cc03080e500ae) (w 0x65c2bc4019801e 0x3c2b980570032 0x12fa004c07f0012 0x374042802f0cca)))) (q (q (q (w 0x1dc139823502de 0x70409880eb0d5e 0x17e429e80150b4e 0x1438a80bb044e) (w 0x2419880a50022 0x3e00483190036 0x1438a80070b01 0x24198800f0022)) (q (w 0x1c54003400f8ae6 0x241988011000a 0x2ea00ac5810ae6 0x542c580a50d66) (w 0x24198800f000a 0x63c01c8048801f 0x3c00a80a50176 0x2400283310022))) (q (q (w 0x3c0448008801f 0x7c17f805c801f 0x3c008800508fe 0x10c06b40098012) (w 0x3e00482270392 0x14f40ef810700f1 0x1d40048319001e 0x15a403e8576801f)) (q (w 0x159c00b80828023 0x18a41d2832306f6 0x1341b2861709a2 0x14386800f0022) (w 0x30403a80c301ca 0x1aa405d400f8012 0x1d4198800f014a 0x1512007c0a90182))))))) (q (q (q (q (q (w 0x2403e822701da 0x4600780550b02 0x29405d80ab0a99 0x3432180110b4e) (w 0x10402a80510096 0x240028331001e 0x13c406f85f0801f 0x19a410f85970b0a)) (q (w 0x4ac2cc87410c7a 0x1bc11d80a9024a 0x15ec01f86030146 0xcc4007856d018a) (w 0x3e00480050e1a 0x96411380ed0a95 0xc3c00480b900d2 0x11c02d4011801e))) (q (q (w 0x18c404e8125025e 0x19a406b857f020e 0xdc418c800908c2 0x11fc34c82990c46) (w 0x46008800f015e 0x134400486eb0a91 0x56057829701d6 0x243ae80650b0d)) (q (w 0x5403a800509a2 0x44007847f003e 0x9439c82b0802f 0x97c1b880150126) (w 0x5c32182a50cee 0x56008800f015e 0xa5c2a380e9004d 0x8440324017815e)))) (q (q (q (w 0x12d402683070afa 0x15dc00f801700ea 0x2bc23f8005002a 0x166c0088009001e) (w 0x3c19880b6801f 0x189c37b83a6801f 0x22008c38b046e 0x1c2b9401581ce)) (q (w 0x1622003c4610662 0x934008835b00b2 0x2a4003847f0b8e 0xcc405b800f01ea) (w 0x99404f40078b02 0x241f483eb061e 0x12c060800b015a 0xf4004400b815a))) (q (q (w 0x169c03e8570801f 0x22a008c0050b32 0x11ec01d401780a2 0x241f483e30022) (w 0x6400b80108033 0x2e005800907d2 0x1c005805f001d 0xf8c02586c28017)) (q (w 0x24032825a801f 0x5c15282d28023 0x1400f800f0022 0x2c003847f07c6) (w 0x84422280348017 0xecc23d80a9003e 0xfa4005857d0afe 0x1e004800707d6))))) (q (q (q (q (w 0x242d283e70b41 0x384064800c8017 0x11241c88163016a 0x8cc00f82c7087e) (w 0x2c38c806507f2 0x2a400280090b4a 0x15cc019800701e6 0x3340228586800b)) (q (w 0xcc400485f10b2e 0x1d433b83710cd2 0xfbc00380f3017a 0x190c054825f05a6) (w 0x2e23d801f054a 0x2c2b686090ad1 0x141088669060e 0x1600380210152))) (q (q (w 0xcc00280230061 0x1600380a901e6 0x242c9802d00d5 0x1403f80050ae6) (w 0x2e0028592800f 0x4dc37280510019 0xb3a006c0f301b6 0xeec15d84390386)) (q (w 0x1ac0d28107003a 0x32c11380eb0a6e 0x2c00484650002 0x1c0068580801f) (w 0x91a006c59b001e 0x152c03a80fb00aa 0x160403580150eba 0x3400380030012)))) (w 0x600580010b12 0x2400083eb00d5 0x4002807e8003 0x26))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2546377 : (runProg 5 (evenMask 217) (s2546377,get4 s2546377 0) p2546377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h62 h64 h76 h79 h92 h100 h108 h120 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2546377 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1390 u92 92),(R (R (R Z2777 u53 53) u56 56) u62 62),(R u1 Z3 1)⟩,⟨(R u14 Z478 14),Z1712,Z3105,(R u14 Z478 14)⟩,⟨Z894,(R u120 (R u100 Z2054 100) 120),Z3635,Z894⟩,⟨(R u85 Z1108 85),(R Z2406 u15 15),(R (R Z4077 u62 62) u126 126),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u14 Z1503 14),(R Z2858 u117 117),(R u65 Z67 65)⟩,⟨(R u76 Z541 76),(R u100 Z1796 100),Z3259,(R u76 Z541 76)⟩,⟨(R Z930 u81 81),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3752,(R Z930 u81 81)⟩,⟨(R u85 Z1171 85),(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z4146 u62 62) u126 126),(R u85 Z1171 85)⟩⟩,⟨⟨Z141,Z1571,(R u121 Z2931 121),Z141⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3326,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z971,(R Z2220 u108 108),Z3900,Z971⟩,⟨(R u57 Z1239 57),Z2590,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1606,(R u60 (R u57 Z3000 57) 60),(R u1 Z408 1)⟩,⟨(R u79 Z773 79),(R u37 Z1969 37),Z3496,(R u79 Z773 79)⟩,⟨(R u21 Z1044 21),(R u14 Z2336 14),Z4041,(R u21 Z1044 21)⟩,⟨(R Z1335 u92 92),Z2645,(R Z1335 u92 92),(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1449 21),(R (R Z2804 u117 117) u126 126),(R u65 Z19 65)⟩,⟨Z495,(R (R Z1735 u33 33) u36 36),(R u121 Z3143 121),Z495⟩,⟨Z901,(R u57 Z2067 57),Z3644,Z901⟩,⟨(R u21 Z1131 21),Z2413,(R (R Z4122 u62 62) u126 126),(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u14 Z1514 14),(R u120 Z2910 120),(R u1 Z92 1)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u100 Z1801 100),(R u120 Z3298 120),(R u79 (R u76 Z545 76) 79)⟩,⟨Z943,(R Z2165 u108 108),Z3810,Z943⟩,⟨Z1194,Z2485,(R (R Z4167 u62 62) u126 126),Z1194⟩⟩,⟨⟨(R u76 Z175 76),Z1584,(R u121 Z2936 121),(R u76 Z175 76)⟩,⟨(R u79 Z657 79),(R u37 Z1906 37),Z3359,(R u79 Z657 79)⟩,⟨(R Z983 u81 81),(R u37 Z2278 37),Z3907,(R Z983 u81 81)⟩,⟨(R u57 Z1251 57),Z2606,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1627 u28 28) u160 160),(R u57 Z3010 57),(R u65 Z434 65)⟩,⟨(R u14 Z792 14),(R u101 Z1985 101),Z3505,(R u14 Z792 14)⟩,⟨(R u85 Z1060 85),Z2356,Z4054,(R u85 Z1060 85)⟩,⟨Z1339,(R u60 Z2656 60),Z1339,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1467 21),(R (R Z2829 u53 53) u56 56),(R u1 Z39 1)⟩,⟨Z505,(R u100 Z1752 100),Z3226,Z505⟩,⟨Z920,(R u121 Z2096 121),Z3661,Z920⟩,⟨(R u21 Z1144 21),(R u79 Z2421 79),Z4126,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1551 u78 78) u126 126),(R u57 Z2922 57),(R u65 Z116 65)⟩,⟨(R u79 Z550 79),(R (R u100 Z1866 100) u108 108),(R (R Z3313 u124 124) u126 126),(R u79 Z550 79)⟩,⟨Z954,Z2170,Z3824,Z954⟩,⟨Z1213,(R (R (R Z2511 u17 17) u33 33) u53 53),Z1213,Z1213⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u79 Z1589 79),(R u121 Z2941 121),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u14 Z683 14),(R u37 Z1912 37),Z3427,(R u14 Z683 14)⟩,⟨Z990,(R Z2299 u173 173),Z4018,Z990⟩,⟨(R u121 Z1271 121),(R Z2616 u179 179),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3014 57),(R u65 Z447 65)⟩,⟨(R u79 (R u76 Z808 76) 79),Z2026,Z3521,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1078 21),Z2382,Z4058,(R u21 Z1078 21)⟩,⟨Z1358,Z2677,Z1358,Z1358⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1482 85),(R u120 Z2839 120),(R u1 Z45 1)⟩,⟨Z532,Z1765,(R (R Z3234 u64 64) u191 191),Z532⟩,⟨Z924,Z2117,Z3668,Z924⟩,⟨(R u85 Z1166 85),(R u79 Z2428 79),Z4134,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1558,(R u57 Z2927 57),(R u65 Z127 65)⟩,⟨Z558,(R (R u100 Z1870 100) u108 108),Z3321,Z558⟩,⟨(R Z962 u17 17),(R (R Z2194 u44 44) u171 171),Z3866,(R Z962 u17 17)⟩,⟨(R u120 Z1221 120),(R (R Z2563 u58 58) u178 178),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u79 Z1596 79),(R u121 Z2945 121),(R (R Z326 u5 5) u15 15)⟩,⟨(R u14 Z690 14),(R u101 Z1936 101),Z3470,(R u14 Z690 14)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2325,(R (R Z4032 u62 62) u126 126),(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2641,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u14 Z466 14),(R Z1655 u92 92),(R u121 Z3038 121),(R u14 Z466 14)⟩,⟨(R u76 Z820 76),(R u120 (R u100 Z2043 100) 120),Z3560,(R u76 Z820 76)⟩,⟨(R u85 Z1103 85),Z2388,Z4069,(R u85 Z1103 85)⟩,⟨(R (R Z1365 u28 28) u155 155),(R u120 (R u100 Z2685 100) 120),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1391 u92 92),(R u120 Z2791 120),(R u1 Z5 1)⟩,⟨Z479,Z1729,(R u57 Z3117 57),Z479⟩,⟨Z896,(R u120 (R u100 Z2056 100) 120),Z3639,Z896⟩,⟨(R u85 Z1109 85),(R Z2408 u15 15),Z4078,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u14 Z1506 14),(R u120 Z2906 120),(R u65 Z69 65)⟩,⟨(R u76 Z542 76),(R u100 Z1797 100),Z3260,(R u76 Z542 76)⟩,⟨(R Z932 u81 81),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3756,(R Z932 u81 81)⟩,⟨Z1182,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4147,Z1182⟩⟩,⟨⟨Z147,(R Z1579 u15 15),(R u121 Z2932 121),Z147⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u101 Z1889 101),Z3327,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z972,(R Z2221 u108 108),Z3901,Z972⟩,⟨(R u57 Z1242 57),Z2591,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z414 1),Z1608,(R u60 (R u57 Z3001 57) 60),(R u1 Z414 1)⟩,⟨(R u79 Z775 79),(R u37 Z1970 37),Z3498,(R u79 Z775 79)⟩,⟨(R u21 Z1046 21),Z2340,Z4043,(R u21 Z1046 21)⟩,⟨(R Z1336 u92 92),Z2647,(R Z1336 u92 92),(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1456 21),Z2806,(R u65 Z25 65)⟩,⟨(R u76 Z499 76),(R u100 Z1749 100),(R u121 Z3144 121),(R u76 Z499 76)⟩,⟨Z903,(R u57 Z2070 57),Z3645,Z903⟩,⟨(R u21 Z1133 21),(R u79 Z2415 79),Z4123,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z102 1),(R u14 Z1517 14),(R u120 Z2911 120),(R u1 Z102 1)⟩,⟨(R u76 Z546 76),Z1811,(R u120 Z3299 120),(R u76 Z546 76)⟩,⟨Z944,(R Z2166 u108 108),Z3817,Z944⟩,⟨Z1196,(R Z2486 u108 108),Z1196,Z1196⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u79 Z1585 79),(R u121 Z2937 121),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u14 Z672 14),(R u37 Z1907 37),Z3385,(R u14 Z672 14)⟩,⟨(R Z985 u81 81),(R u37 Z2284 37),(R (R Z3916 u62 62) u126 126),(R Z985 u81 81)⟩,⟨(R Z1256 u17 17),Z2610,(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3011 57),(R u65 Z437 65)⟩,⟨(R u14 Z793 14),(R u101 Z2000 101),Z3506,(R u14 Z793 14)⟩,⟨(R u85 Z1066 85),Z2366,Z4055,(R u85 Z1066 85)⟩,⟨(R Z1340 u92 92),(R u60 Z2662 60),(R Z1340 u92 92),(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1470 u157 157),(R (R Z2830 u53 53) u56 56),(R u1 Z42 1)⟩,⟨(R Z510 u78 78),(R u100 Z1753 100),Z3227,(R Z510 u78 78)⟩,⟨Z921,(R u121 Z2100 121),Z3663,Z921⟩,⟨(R u21 Z1145 21),(R u79 Z2424 79),(R (R Z4131 u62 62) u126 126),(R u21 Z1145 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1553,(R u57 Z2923 57),(R u65 Z117 65)⟩,⟨(R u79 Z551 79),(R u100 Z1867 100),Z3317,(R u79 Z551 79)⟩,⟨Z956,Z2188,Z3825,Z956⟩,⟨(R u120 Z1215 120),(R u121 Z2516 121),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u76 Z184 76),(R u79 Z1591 79),(R u121 Z2942 121),(R u76 Z184 76)⟩,⟨(R u14 Z684 14),(R u101 Z1932 101),Z3428,(R u14 Z684 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z2304 101),Z4019,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 Z1274 121),(R Z2618 u179 179),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z455,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3015 57),Z455⟩,⟨(R u79 (R u76 Z809 76) 79),(R (R Z2032 u36 36) u56 56),Z3524,(R u79 (R u76 Z809 76) 79)⟩,⟨(R u21 Z1080 21),Z2383,(R (R Z4063 u62 62) u126 126),(R u21 Z1080 21)⟩,⟨(R (R Z1362 u28 28) u155 155),(R u120 (R u100 Z2679 100) 120),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u85 Z1488 85),(R u120 Z2841 120),(R u65 Z63 65)⟩,⟨(R (R Z533 u12 12) u15 15),Z1782,(R (R Z3235 u64 64) u191 191),(R (R Z533 u12 12) u15 15)⟩,⟨Z925,Z2135,Z3670,Z925⟩,⟨(R u85 Z1167 85),Z2435,(R (R Z4139 u62 62) u126 126),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1560,(R u57 Z2928 57),(R u65 Z128 65)⟩,⟨(R (R u76 Z612 76) u92 92),(R u37 Z1873 37),Z3322,(R (R u76 Z612 76) u92 92)⟩,⟨Z967,(R Z2217 u108 108),Z3868,Z967⟩,⟨(R u120 Z1223 120),(R (R Z2565 u58 58) u178 178),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨(R Z349 u69 69),Z1597,(R u121 Z2980 121),(R Z349 u69 69)⟩,⟨(R (R u14 Z692 14) u142 142),Z1957,Z3488,(R (R u14 Z692 14) u142 142)⟩,⟨(R Z1039 u92 92),Z2329,Z4033,(R Z1039 u92 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2642,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z469,Z1656,(R u121 Z3039 121),Z469⟩,⟨(R u76 Z821 76),(R u120 Z2045 120),Z3606,(R u76 Z821 76)⟩,⟨(R u85 Z1104 85),Z2390,Z4070,(R u85 Z1104 85)⟩,⟨(R (R Z1366 u28 28) u155 155),(R u120 Z2686 120),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1392 u92 92),(R u120 Z2792 120),(R u1 Z9 1)⟩,⟨(R u76 Z488 76),Z1732,(R u57 Z3118 57),(R u76 Z488 76)⟩,⟨Z897,(R u120 Z2057 120),Z3641,Z897⟩,⟨(R u85 Z1111 85),Z2409,Z4115,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1511,(R u120 Z2907 120),(R u65 Z70 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u100 Z1799 100),Z3262,(R u79 (R u76 Z543 76) 79)⟩,⟨Z936,Z2161,Z3773,Z936⟩,⟨Z1187,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4152 u62 62) u126 126),Z1187⟩⟩,⟨⟨Z153,Z1580,(R u121 Z2933 121),Z153⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u101 Z1895 101),Z3328,(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z980,Z2222,Z3902,Z980⟩,⟨(R u57 Z1245 57),Z2593,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z420 1),Z1614,(R u60 (R u57 Z3002 57) 60),(R u1 Z420 1)⟩,⟨Z777,(R u37 Z1971 37),Z3500,Z777⟩,⟨(R u21 Z1050 21),(R u14 Z2342 14),(R (R Z4048 u62 62) u126 126),(R u21 Z1050 21)⟩,⟨(R Z1337 u92 92),(R u60 Z2649 60),(R Z1337 u92 92),(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1458 21),Z2823,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u76 Z500 76),(R u100 Z1750 100),(R u121 Z3150 121),(R u76 Z500 76)⟩,⟨(R Z906 u17 17),(R u57 Z2080 57),Z3649,(R Z906 u17 17)⟩,⟨(R u21 Z1140 21),(R u79 Z2417 79),Z4124,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z103 1),Z1527,(R u57 Z2919 57),(R u1 Z103 1)⟩,⟨(R u76 Z547 76),(R Z1817 u97 97),Z3300,(R u76 Z547 76)⟩,⟨Z945,(R Z2167 u108 108),Z3820,Z945⟩,⟨Z1199,Z2488,Z1199,Z1199⟩⟩,⟨⟨(R u76 Z178 76),Z1586,(R u121 Z2938 121),(R u76 Z178 76)⟩,⟨(R u14 Z676 14),(R u37 Z1910 37),Z3424,(R u14 Z676 14)⟩,⟨(R Z988 u81 81),(R u37 Z2287 37),Z3917,(R Z988 u81 81)⟩,⟨(R u121 Z1265 121),Z2613,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z3012 57),(R u65 Z441 65)⟩,⟨Z797,Z2011,Z3517,Z797⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2379 u78 78) u126 126),Z4056,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1341,(R u120 Z2674 120),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1475 85),(R u120 Z2837 120),(R u1 Z43 1)⟩,⟨Z512,(R u100 Z1754 100),(R (R Z3232 u64 64) u191 191),Z512⟩,⟨Z922,(R u121 Z2102 121),Z3665,Z922⟩,⟨(R u85 Z1156 85),(R u79 Z2426 79),Z4132,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z118 65),Z1554,(R u57 Z2924 57),(R u65 Z118 65)⟩,⟨(R u79 Z556 79),(R (R u100 Z1868 100) u108 108),Z3318,(R u79 Z556 79)⟩,⟨(R Z957 u17 17),(R (R Z2191 u44 44) u171 171),Z3854,(R Z957 u17 17)⟩,⟨(R u120 Z1217 120),Z2541,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1592,(R u121 Z2943 121),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u14 Z687 14),(R u101 Z1933 101),Z3430,(R u14 Z687 14)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2311 101),Z4024,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1277 121),(R Z2619 u179 179),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨Z459,(R Z1653 u92 92),(R u121 Z3036 121),Z459⟩,⟨(R u79 (R u76 Z810 76) 79),(R (R Z2034 u36 36) u56 56),Z3545,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u21 Z1081 21),Z2385,Z4064,(R u21 Z1081 21)⟩,⟨(R (R Z1363 u28 28) u155 155),(R u120 Z2680 120),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1500,Z2849,(R u65 Z64 65)⟩,⟨(R (R Z534 u12 12) u15 15),Z1785,(R (R Z3236 u64 64) u191 191),(R (R Z534 u12 12) u15 15)⟩,⟨Z927,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3689,Z927⟩,⟨(R u85 Z1168 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4140,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1562,(R (R (R u57 Z2929 57) u58 58) u185 185),(R u65 Z129 65)⟩,⟨(R (R u76 Z613 76) u108 108),(R u37 Z1875 37),Z3323,(R (R u76 Z613 76) u108 108)⟩,⟨Z969,(R Z2218 u108 108),Z3871,Z969⟩,⟨(R u120 Z1226 120),Z2588,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨(R Z377 u136 136),(R u79 Z1598 79),(R u121 Z2981 121),(R Z377 u136 136)⟩,⟨(R u79 Z771 79),(R u37 Z1959 37),Z3489,(R u79 Z771 79)⟩,⟨(R Z1040 u92 92),Z2330,Z4034,(R Z1040 u92 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2643,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u14 Z476 14),(R Z1657 u92 92),(R u121 Z3040 121),(R u14 Z476 14)⟩,⟨(R u76 Z822 76),(R u100 Z2048 100),Z3613,(R u76 Z822 76)⟩,⟨(R u85 Z1106 85),Z2394,Z4071,(R u85 Z1106 85)⟩,⟨(R Z1388 u92 92),(R u100 Z2689 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1393,(R u120 Z2795 120),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u76 Z489 76),(R (R Z1734 u33 33) u36 36),(R (R Z3129 u53 53) u62 62),(R u76 Z489 76)⟩,⟨Z898,Z2064,Z3642,Z898⟩,⟨(R u21 Z1130 21),(R u79 Z2412 79),Z4116,(R u21 Z1130 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u14 Z1512 14),(R u120 Z2908 120),(R u1 Z90 1)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u100 Z1800 100),Z3263,(R u79 (R u76 Z544 76) 79)⟩,⟨Z941,(R Z2164 u108 108),Z3774,Z941⟩,⟨Z1193,(R Z2483 u108 108),Z4153,Z1193⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1583,(R u121 Z2934 121),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3351,(R (R Z644 u5 5) u15 15)⟩,⟨Z982,Z2276,Z3903,Z982⟩,⟨(R u57 Z1248 57),Z2594,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R Z429 u137 137),Z1620,(R u60 (R u57 Z3003 57) 60),(R Z429 u137 137)⟩,⟨(R u14 Z791 14),(R u37 Z1972 37),Z3501,(R u14 Z791 14)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u14 Z2347 14),Z4050,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1338 u92 92),Z2651,(R Z1338 u92 92),(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1462 21),Z2824,(R u1 Z37 1)⟩,⟨(R u76 Z501 76),(R u100 Z1751 100),Z3211,(R u76 Z501 76)⟩,⟨(R Z908 u17 17),(R u121 Z2093 121),Z3651,(R Z908 u17 17)⟩,⟨(R u21 Z1142 21),(R u79 Z2418 79),Z4125,(R u21 Z1142 21)⟩⟩,⟨⟨(R u1 Z104 1),Z1537,(R u57 Z2921 57),(R u1 Z104 1)⟩,⟨(R u76 Z548 76),(R (R u100 Z1865 100) u108 108),(R u120 Z3310 120),(R u76 Z548 76)⟩,⟨Z946,(R Z2169 u108 108),Z3823,Z946⟩,⟨(R Z1206 u56 56),(R u57 Z2490 57),(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨(R u76 Z181 76),Z1588,(R u121 Z2939 121),(R u76 Z181 76)⟩,⟨(R u14 Z681 14),(R u37 Z1911 37),Z3425,(R u14 Z681 14)⟩,⟨Z989,(R u37 Z2296 37),Z4017,Z989⟩,⟨(R u121 Z1268 121),(R Z2615 u179 179),(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1630 u64 64) u160 160),(R u57 Z3013 57),(R u65 Z443 65)⟩,⟨(R (R Z802 u12 12) u15 15),Z2020,Z3519,(R (R Z802 u12 12) u15 15)⟩,⟨(R u21 Z1077 21),(R (R Z2380 u78 78) u126 126),Z4057,(R u21 Z1077 21)⟩,⟨Z1355,(R u100 Z2676 100),Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1478 85),(R u120 Z2838 120),(R u1 Z44 1)⟩,⟨Z528,(R Z1763 u97 97),(R (R Z3233 u64 64) u191 191),Z528⟩,⟨Z923,(R u121 Z2106 121),Z3666,Z923⟩,⟨(R u85 Z1157 85),(R u79 Z2427 79),Z4133,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1557,(R u57 Z2925 57),(R u65 Z126 65)⟩,⟨(R u79 Z557 79),(R (R u100 Z1869 100) u108 108),Z3319,(R u79 Z557 79)⟩,⟨(R Z959 u17 17),(R (R Z2193 u44 44) u171 171),Z3865,(R Z959 u17 17)⟩,⟨Z1219,Z2551,Z1219,Z1219⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u79 Z1595 79),(R u121 Z2944 121),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u14 Z689 14),(R u101 Z1934 101),Z3446,(R u14 Z689 14)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z2320 101),Z4025,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1288,Z2627,Z1288,Z1288⟩⟩,⟨⟨(R u14 Z465 14),(R Z1654 u92 92),(R u121 Z3037 121),(R u14 Z465 14)⟩,⟨(R u79 Z813 79),(R u100 Z2042 100),Z3557,(R u79 Z813 79)⟩,⟨(R u21 Z1085 21),Z2387,Z4068,(R u21 Z1085 21)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u100 Z2683 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1501,Z2850,(R u65 Z65 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1788 u33 33) u36 36),Z3258,(R u79 (R u76 Z539 76) 79)⟩,⟨Z929,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3696,Z929⟩,⟨(R u85 Z1170 85),(R (R Z2457 u44 44) u176 176),Z4141,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z130 65),Z1566,(R u121 Z2930 121),(R u65 Z130 65)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u37 Z1879 37),Z3325,(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z970,(R Z2219 u108 108),Z3872,Z970⟩,⟨Z1235,Z2589,Z1235,Z1235⟩⟩,⟨⟨Z406,(R u79 Z1599 79),(R u121 Z2982 121),Z406⟩,⟨(R u79 Z772 79),(R u37 Z1961 37),Z3495,(R u79 Z772 79)⟩,⟨(R Z1041 u92 92),(R u14 Z2333 14),Z4035,(R Z1041 u92 92)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2644,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u14 Z477 14),(R Z1658 u92 92),(R u121 Z3041 121),(R u14 Z477 14)⟩,⟨Z883,(R u120 (R u100 Z2049 100) 120),Z3632,Z883⟩,⟨(R u85 Z1107 85),Z2399,Z4072,(R u85 Z1107 85)⟩,⟨(R Z1389 u92 92),(R u120 (R u100 Z2692 100) 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2546377 ok2546377)
