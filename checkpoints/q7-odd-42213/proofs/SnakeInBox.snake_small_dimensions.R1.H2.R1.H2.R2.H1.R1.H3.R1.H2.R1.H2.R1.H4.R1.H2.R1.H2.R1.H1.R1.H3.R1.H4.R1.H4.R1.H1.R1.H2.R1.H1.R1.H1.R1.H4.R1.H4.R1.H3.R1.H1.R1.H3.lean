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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100065222246416) (lf 57349) (lf 57349)) (lf 468400752277356552) (lf 127008023109831) (lf 15638257893)) (node (node (lf 11342585993) (lf 105565330604086) (lf 11342585993) (lf 11342585993)) (lf 16040452239) (lf 16040714439) (lf 1007667)) (node (lf 1237127) (lf 531454995955236886) (lf 999917328870719638) (lf 2089087)) (node (lf 811043) (lf 140200551833775) (lf 1843297) (lf 3244331))) (node (node (node (lf 1597587) (lf 12215148598) (lf 1597587) (lf 1597587)) (lf 483373) (lf 647245) (lf 1958123)) (node (node (lf 927837190414786694) (lf 125357211287616) (lf 927837190414786694) (lf 927837190414786694)) (lf 12953460911) (lf 15101206733) (lf 2056371)) (node (lf 87970997764232) (lf 4501284810151336230938) (lf 16846151899) (lf 9408965512754617893054)) (node (lf 88255274414894044026257412) (lf 106115691421857) (lf 6913040483) (lf 3178821))) (node (node (node (lf 11074183301) (lf 15436374118) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 1925339) (lf 69826438291503)) (node (node (lf 10134659219) (lf 1925187) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 14430150867) (lf 8523800679)) (node (lf 6241394709) (lf 11658630518499585720364) (lf 123709890928845) (lf 3260675)) (node (lf 30239321546759) (lf 811075) (lf 134705543946405) (lf 3293521))) (node (node (node (lf 11208417415) (lf 126455112319016) (lf 11208417415) (lf 11208417415)) (lf 1433647) (lf 15906611405) (lf 16040730801)) (node (node (lf 12147925139) (lf 15772336214) (lf 12147925139) (lf 12147925139)) (lf 99517816152213) (lf 1098999269653364932) (lf 2089211)) (node (lf 6509830161) (lf 69823216672815) (lf 140202833862875) (lf 3244315)) (node (lf 127005875298439) (lf 15369543813) (lf 4353900032388126785574) (lf 3260783)))) (node (node (node (node (lf 155655) (lf 116557896908816) (lf 155655) (lf 155655)) (lf 128104984289447) (lf 14027382981) (lf 15638257833)) (node (node (lf 3020038157) (lf 117659958689846) (lf 3020038157) (lf 3020038157)) (lf 26941189333009) (lf 8781650092566125265038) (lf 549504032302579762)) (node (lf 14429642887) (lf 1107989974220161190) (lf 9076798001593970114710) (lf 69826438225983)) (node (lf 1859747) (lf 1581121) (lf 53332622934096) (lf 3178801))) (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 876603) (lf 745551) (lf 1639370194860736556)) (node (node (lf 2951695233922430500872) (lf 139650862661696) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11879686313) (lf 123709085556881) (lf 9224480056518695862450)) (node (lf 10738630792) (lf 16845873339) (lf 9224371956933029675162) (lf 17249067233)) (node (lf 99517145063557) (lf 106115557105825) (lf 1876069) (lf 3162439))) (node (node (node (lf 1105927) (lf 1925283) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 6241787981) (lf 16040911055)) (node (node (lf 14161207443) (lf 17047249022) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 14430134419) (lf 7986798647)) (node (lf 270233571573268492) (lf 106115557138605) (lf 1008927827197329612) (lf 3350935)) (node (lf 56628540137479) (lf 1859779) (lf 9003056068993060733092) (lf 3293535))) (node (node (node (lf 1122313) (lf 100067638165556) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 5436465223) (lf 17248690353)) (node (node (lf 14295408773) (lf 15033262176) (lf 14295408773) (lf 14295408773)) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 17114816699)) (node (lf 1319057) (lf 12953575611) (lf 15101321431) (lf 3195173)) (node (lf 8486322024707295297670) (lf 8412670172895966150788) (lf 131407143526567) (lf 3252619)))) (node (node (node (node (lf 9518817198302440767492) (lf 126453501706256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 14027366537) (lf 15638241449)) (node (node (lf 112161729912964) (lf 12214689846) (lf 112161729912964) (lf 112161729912964)) (lf 35737416605713) (lf 1513262256791076940) (lf 2007251)) (node (lf 118209782145171) (lf 9076653868811560468630) (lf 8255152219) (lf 572024230268092478)) (node (lf 29139809902597) (lf 35738221944865) (lf 53332622835744) (lf 3277107))) (node (node (node (lf 4630814725) (lf 14228414548) (lf 4630814725) (lf 4630814725)) (lf 1532077) (lf 12175328519692063703106) (lf 1941709)) (node (node (lf 7674638256168252850316) (lf 14362894422) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953460905) (lf 1712273) (lf 16443547861)) (node (lf 14698373275) (lf 1548349) (lf 6241869909) (lf 2105537)) (node (lf 125906229502117) (lf 1153027620231151776) (lf 59930162274341) (lf 3293511))) (node (node (node (lf 2617434119) (lf 100066832859176) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 5167947789) (lf 16040714415)) (node (node (lf 3556941843) (lf 126458065109076) (lf 3556941843) (lf 3556941843)) (lf 1482805) (lf 51132995510293) (lf 17114783927)) (node (lf 855771900466610318) (lf 864795044787683500) (lf 53332690001999) (lf 3211535)) (node (lf 100617059377319) (lf 55531042021381) (lf 61029942616135) (lf 3342691))) (node (node (node (lf 9731907719) (lf 116560312827956) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 7449731143) (lf 1153052362329948336)) (node (node (lf 1237015) (lf 15301697636) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 531476438915366982) (lf 17248788669)) (node (lf 15101075617) (lf 140200686117047) (lf 140202699612375) (lf 3162407)) (node (lf 57727112241189) (lf 12027664488512300269574) (lf 9076843046387410583718) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 11275624488) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 1044949476048404616) (lf 909419)) (node (node (lf 13892722831) (lf 13087801408) (lf 13892722831) (lf 13892722831)) (lf 106114751783081) (lf 14027448465) (lf 2023635)) (node (lf 118209782145159) (lf 4228341811) (lf 4501428942933745877018) (lf 9445881521099734106302)) (node (lf 55528357404677) (lf 292768064666468384) (lf 1153045214564941984) (lf 3211583))) (node (node (node (lf 13221568645) (lf 15033720928) (lf 13221568645) (lf 13221568645)) (lf 1532067) (lf 1695939) (lf 15906676909)) (node (node (lf 1543675923) (lf 15302418532) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 6107603027) (lf 1040503)) (node (lf 1812111373) (lf 35738221977645) (lf 6241820749) (lf 3187075)) (node (lf 8412526040113556504708) (lf 1597507) (lf 486444291670442020) (lf 3244363))) (node (node (node (lf 11208302727) (lf 116559507521576) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 15906513101) (lf 16040960233)) (node (node (lf 5704425477) (lf 123159664394326) (lf 5704425477) (lf 5704425477)) (lf 32988906012692) (lf 50583239688212) (lf 2056315)) (node (lf 999903581619536014) (lf 35738356211759) (lf 69825364418639) (lf 3227927)) (node (lf 127005875314855) (lf 15369609413) (lf 56631493189671) (lf 3309933))) (node (node (node (lf 9731907717) (lf 126455917625396) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 14966989007) (lf 974931)) (node (node (lf 1252047976952643590) (lf 15772467302) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 34638307581975) (lf 531476438915268630) (lf 1153058959936684220)) (node (lf 1335331) (lf 12819325111) (lf 14967038159) (lf 3309863)) (node (lf 216195324652584968) (lf 13893165191) (lf 7047274597) (lf 9663963152))))) (node (node (node (node (node (lf 155653) (lf 105562780467216) (lf 155653) (lf 155653)) (lf 97318121824421) (lf 118211393151111) (lf 15638257893)) (node (node (lf 1187977) (lf 12214362166) (lf 1187977) (lf 1187977)) (lf 8781505959783715618958) (lf 13893165199) (lf 811091)) (node (lf 1499287) (lf 531458844581478422) (lf 1108007568553951382) (lf 69827243663455)) (node (lf 1351843) (lf 17114325175) (lf 53332690051153) (lf 3260715))) (node (node (node (lf 873787397950718084) (lf 12885426211) (lf 873787397950718084) (lf 873787397950718084)) (lf 385059) (lf 745549) (lf 1925347)) (node (node (lf 1187857) (lf 126456722931776) (lf 1187857) (lf 1187857)) (lf 11879702673) (lf 1712333) (lf 1859795)) (node (lf 10738647188) (lf 12819341499) (lf 14967070875) (lf 2105599)) (node (lf 99517413531813) (lf 106115691323553) (lf 106993846205060452603936802) (lf 3227973))) (node (node (node (lf 13221666949) (lf 876579) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 1053962173398220994) (lf 13503516619794991923246)) (node (node (lf 10403094675) (lf 1597547) (lf 10403094675) (lf 10403094675)) (lf 3691405331) (lf 14698586323) (lf 8523800663)) (node (lf 6241624097) (lf 106115557187765) (lf 15101305045) (lf 3293443)) (node (lf 56628540153895) (lf 1614019) (lf 9003074085041039229124) (lf 3342673))) (node (node (node (lf 13355901063) (lf 11275165736) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 14832738445) (lf 15906513073)) (node (node (lf 14295408787) (lf 139652339056726) (lf 14295408787) (lf 14295408787)) (lf 103915996881045) (lf 990909030104334484) (lf 2056411)) (node (lf 6510092321) (lf 11732696719620923932718) (lf 15101321435) (lf 3277083)) (node (lf 6715398561535624495238) (lf 125908377247941) (lf 4353927054535982366758) (lf 3285391)))) (node (node (node (node (lf 286727) (lf 117657408552976) (lf 286727) (lf 286727)) (lf 97318121808009) (lf 15637995717) (lf 15638257833)) (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 35737416622097) (lf 1712209) (lf 2023669)) (node (lf 14429905047) (lf 1107989974220161174) (lf 1794139) (lf 572024230805094494)) (node (lf 1351717) (lf 35738356260913) (lf 436900847076114464) (lf 3211569))) (node (node (node (lf 4630618117) (lf 1335363) (lf 4630618117) (lf 4630618117)) (lf 10994736881380318609442) (lf 876623) (lf 1941733)) (node (node (lf 2951695242168969052172) (lf 14227767363) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 106114751766673) (lf 14027432081) (lf 2007269)) (node (lf 1269787) (lf 12819325083) (lf 1810525) (lf 17249067201)) (node (lf 125906229469349) (lf 141300197728433) (lf 59930162520101) (lf 3211591))) (node (node (node (lf 1543577607) (lf 17046683683) (lf 1543577607) (lf 1543577607)) (lf 7315365933) (lf 7315529805) (lf 16040911023)) (node (node (lf 14161240211) (lf 117661971955796) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 14698569875) (lf 7986667575)) (node (lf 414364153214615564) (lf 12953559221) (lf 1826911) (lf 3178761)) (node (lf 88858040197222780681601030) (lf 1613893) (lf 9003074083391570215076) (lf 3318163))) (node (node (node (lf 22541129293831) (lf 105565196386356) (lf 22541129293831) (lf 22541129293831)) (lf 7449468967) (lf 6376005711) (lf 1153052362330144976)) (node (node (lf 14295670933) (lf 15772418144) (lf 14295670933) (lf 14295670933)) (lf 1098977826827436180) (lf 1098999269653250196) (lf 16846119099)) (node (lf 1581217) (lf 140200686117051) (lf 140202833862863) (lf 3227941)) (node (lf 1384489) (lf 1630279) (lf 9076870068535266394310) (lf 3162491)))) (node (node (node (node (lf 1106053) (lf 15771762704) (lf 1106053) (lf 1106053)) (lf 1044931881915957412) (lf 15637979273) (lf 1908905)) (node (node (lf 1216014783430647814) (lf 15772074038) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 35737416572945) (lf 1513254010252525584) (lf 2007219)) (node (lf 12282159239) (lf 4228358203) (lf 6376087635) (lf 572022031244836926)) (node (lf 55528894308389) (lf 292768064666468384) (lf 53332488618016) (lf 3309875))) (node (node (node (lf 9463472261) (lf 14362001443) (lf 9463472261) (lf 9463472261)) (lf 1925293) (lf 1695949) (lf 1941677)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879653521) (lf 15101206673) (lf 16443547829)) (node (lf 119859250946194) (lf 35738222026805) (lf 53332555767885) (lf 17248821441)) (node (lf 125906229436549) (lf 9445602264933595480224) (lf 486445941139456068) (lf 3342663))) (node (node (node (lf 4764917767) (lf 105564391079976) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 7315628109) (lf 140203773452495)) (node (node (lf 5704425491) (lf 14227955796) (lf 5704425491) (lf 5704425491)) (lf 33538661834773) (lf 50583239802948) (lf 16577781975)) (node (lf 999887088542466190) (lf 1564735) (lf 69825498701911) (lf 3244303)) (node (lf 96218610196615) (lf 11953868503918561476612) (lf 57731273252903) (lf 3178861))) (node (node (node (lf 11342520455) (lf 117659824472116) (lf 11342520455) (lf 11342520455)) (lf 12819243183) (lf 5302181903) (lf 1153052362061512880)) (node (node (lf 47832446984211) (lf 15772450916) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680295) (lf 423386199232135190) (lf 15906611389)) (node (lf 12953329809) (lf 12953575599) (lf 14967070935) (lf 3211559)) (node (lf 26940786663433) (lf 12027736546106338197510) (lf 9076870068535266164902) (lf 3277179)))) (node (node (node (node (lf 1335431) (lf 12080021539) (lf 1335431) (lf 1335431)) (lf 1044931881915941000) (lf 127556637982856) (lf 876643)) (node (node (lf 11745222791) (lf 116561118134336) (lf 11745222791) (lf 11745222791)) (lf 97318524493969) (lf 15101206735) (lf 2023603)) (node (lf 10134659209) (lf 4228341787) (lf 14967087323) (lf 9445881521099733975230)) (node (lf 55528894275589) (lf 35738289045536) (lf 1153045214564843680) (lf 3244351))) (node (node (node (lf 10000375941) (lf 15301640227) (lf 10000375941) (lf 10000375941)) (lf 1925307) (lf 1794255) (lf 15906480301)) (node (node (lf 3422724115) (lf 15435874371) (lf 3422724115) (lf 3422724115)) (lf 3691421747) (lf 5704933395) (lf 974951)) (node (lf 6241345557) (lf 4362575925) (lf 123709890978005) (lf 3195139)) (node (lf 1368103) (lf 565315) (lf 486445941139210276) (lf 3293515))) (node (node (node (lf 13355786375) (lf 117659019165736) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 14832738501) (lf 16040960209)) (node (node (lf 5704687637) (lf 125358687682646) (lf 5704687637) (lf 5704687637)) (lf 29140413874196) (lf 117112149942421) (lf 8523833435)) (node (lf 999903581216882830) (lf 69823350956087) (lf 12913288357932669026382) (lf 3277079)) (node (lf 127004935774343) (lf 13758931077) (lf 61029808136231) (lf 3342701))) (node (node (node (lf 9731907717) (lf 12080472116) (lf 9731907717) (lf 9731907717)) (lf 16040452263) (lf 16040730831) (lf 974899)) (node (node (lf 1237139) (lf 139653412798566) (lf 1237139) (lf 1237139)) (lf 279253416822489110) (lf 118211661586583) (lf 1153058959399813308)) (node (lf 303139) (lf 140200551866551) (lf 17114587351) (lf 3326247)) (node (lf 468400752277372964) (lf 15503909063) (lf 57731273498665) (lf 10939924496))))) (node (node (node (node (node (lf 286725) (lf 9664225296) (lf 286725) (lf 286725)) (lf 92919941079177) (lf 127008023044231) (lf 128108608659625)) (node (node (lf 11342585993) (lf 13087719478) (lf 11342585993) (lf 11342585993)) (lf 1450033) (lf 16040845519) (lf 811059)) (node (lf 1761431) (lf 105015642742935) (lf 1108003719927611542) (lf 69827243663423)) (node (lf 1368227) (lf 17114325167) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 1409359877) (lf 12886237248) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 876621) (lf 2056427)) (node (node (lf 26940249612297) (lf 12885778496) (lf 26940249612297) (lf 26940249612297)) (lf 106114751766697) (lf 14027432081) (lf 1859763)) (node (lf 10067542152) (lf 12685107379) (lf 14698569883) (lf 17249067233)) (node (lf 95119098552453) (lf 141300197744817) (lf 15504023779) (lf 3293509))) (node (node (node (lf 13221798021) (lf 1925155) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 1679437) (lf 13503584176538449985582)) (node (node (lf 14161191059) (lf 1925315) (lf 14161191059) (lf 14161191059)) (lf 92484965266054652776169490) (lf 14295916691) (lf 8523800631)) (node (lf 6241296397) (lf 12953559227) (lf 15101305037) (lf 3318163)) (node (lf 56627600613383) (lf 1630403) (lf 9003074085041039229092) (lf 3211615))) (node (node (node (lf 13356032135) (lf 15771959336) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 8707854109071898083468) (lf 17248886961)) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (lf 846776247694688404) (lf 1098999269653364884) (lf 2056379)) (node (lf 53330676293649) (lf 11732696719070832541742) (lf 123710025162959) (lf 3211553)) (node (lf 8486322024707362447522) (lf 125907840311429) (lf 4353927053985891008550) (lf 3309935)))) (node (node (node (node (lf 548871) (lf 123154966773776) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 13356277897) (lf 1908965)) (node (node (lf 112709673787525) (lf 125356540198966) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605737) (lf 53331750412305) (lf 2056437)) (node (lf 12282159251) (lf 1107986125593821334) (lf 6376104027) (lf 572024230805094462)) (node (lf 29140078370853) (lf 35738356260897) (lf 53332622934048) (lf 3309873))) (node (node (node (lf 2483200005) (lf 1597603) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 745539) (lf 15906676941)) (node (node (lf 7674566190327676371080) (lf 14228676692) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460909) (lf 1843409) (lf 2007253)) (node (lf 1270064576834265106) (lf 16845889723) (lf 53332555817045) (lf 141304358772929)) (node (lf 125905424130181) (lf 869299194305052832) (lf 55531981545509) (lf 3227975))) (node (node (node (lf 2617319431) (lf 17046986878) (lf 2617319431) (lf 2617319431)) (lf 3984766962290204639244) (lf 6241755205) (lf 17114718415)) (node (node (lf 7748434236364146507923) (lf 123159530176596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 8043744303020015894674) (lf 17114783975)) (node (lf 12819112091) (lf 12953559213) (lf 53332690034775) (lf 3211529)) (node (lf 88859811084653856798556166) (lf 55531042086981) (lf 9003074085041038983332) (lf 3195235))) (node (node (node (lf 1188959098322862084) (lf 12080144436) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 7449600047) (lf 7449747535) (lf 1153052362330144944)) (node (node (lf 117110136283269) (lf 139653010145376) (lf 117110136283269) (lf 117110136283269)) (lf 9002857884217955877012) (lf 1761367) (lf 16846266557)) (node (lf 1843361) (lf 106115691372719) (lf 15101321423) (lf 3309861)) (node (lf 26940786663461) (lf 56630687948871) (lf 9076870068535266394278) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 139647641436176) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 127557309087940) (lf 1925227)) (node (node (lf 9731956871) (lf 139650191573046) (lf 9731956871) (lf 9731956871)) (lf 11215841098488869093392) (lf 15101206735) (lf 2056439)) (node (lf 14429642887) (lf 4094124083) (lf 8255168603) (lf 140203773386943)) (node (lf 55528088969221) (lf 35738289143856) (lf 1153045214564942032) (lf 3309885))) (node (node (node (lf 10000343173) (lf 14362632278) (lf 10000343173) (lf 10000343173)) (lf 1433763) (lf 1679555) (lf 15906480301)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460881) (lf 1728595) (lf 16443416757)) (node (lf 2214813717) (lf 4362575931) (lf 6510321749) (lf 17248821441)) (node (lf 6641602578041397330052) (lf 1153027620231053472) (lf 486445941139456036) (lf 3162443))) (node (node (node (lf 4765048839) (lf 11274838056) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 14027432133) (lf 140203773452463)) (node (node (lf 46732801122323) (lf 15772319828) (lf 46732801122323) (lf 46732801122323)) (lf 33538661720085) (lf 50583239802900) (lf 16577781943)) (node (lf 999903581619568790) (lf 35738356244535) (lf 69825498701903) (lf 3178773)) (node (lf 127005338443943) (lf 11953940561512599404548) (lf 61029808365639) (lf 3195245))) (node (node (node (lf 1122439) (lf 123157382692916) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 7449862223) (lf 1153051262549885104)) (node (node (lf 47832446984199) (lf 139653278580836) (lf 47832446984199) (lf 47832446984199)) (lf 34638307680279) (lf 531476438915366934) (lf 1153058959936815324)) (node (lf 15100813457) (lf 140200686117039) (lf 17114587355) (lf 3227943)) (node (lf 57727649128487) (lf 14430101703) (lf 9076870067985174806694) (lf 3309947)))) (node (node (node (node (lf 1597575) (lf 12080930868) (lf 1597575) (lf 1597575)) (lf 385069) (lf 127557309087880) (lf 1007723)) (node (node (lf 13892706439) (lf 117660629778496) (lf 13892706439) (lf 13892706439)) (lf 11879702697) (lf 123709085573265) (lf 2056419)) (node (lf 10805747849) (lf 8254906427) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 88253503491431971867082756) (lf 35738154827808) (lf 1153045214430625952) (lf 3326271))) (node (node (node (lf 11074117765) (lf 15302156388) (lf 11074117765) (lf 11074117765)) (lf 1053944579064430754) (lf 1925327) (lf 1957999)) (node (node (lf 3422740499) (lf 15436636262) (lf 3422740499) (lf 3422740499)) (lf 3959857203) (lf 6107619411) (lf 974935)) (node (lf 6241624091) (lf 4362575917) (lf 15101305051) (lf 3227907)) (node (lf 30239724216359) (lf 581699) (lf 128108474179749) (lf 3342667))) (node (node (node (lf 11208351879) (lf 123156577386536) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 15906480325) (lf 16040960177)) (node (node (lf 46732801122309) (lf 126458199326806) (lf 46732801122309) (lf 46732801122309)) (lf 270245118056103956) (lf 121510330671253) (lf 8523833403)) (node (lf 1318945) (lf 69823350956079) (lf 12913288357382577635406) (lf 3293463)) (node (lf 100617059360903) (lf 15369674949) (lf 4353927054535982596166) (lf 3211631))) (node (node (node (lf 11342520453) (lf 15772057652) (lf 11342520453) (lf 11342520453)) (lf 12819226767) (lf 14027448463) (lf 1007715)) (node (node (lf 12282159251) (lf 17046683755) (lf 12282159251) (lf 12282159251)) (lf 531458844581576742) (lf 122609976533143) (lf 1126034063100707004)) (node (lf 319523) (lf 17114325179) (lf 17114587343) (lf 3162411)) (node (lf 468396903785332744) (lf 14430036103) (lf 7047274537) (lf 92368640737296))))) (node (node (node (node (node (lf 548869) (lf 13087408144) (lf 548869) (lf 548869)) (lf 97318121824393) (lf 8486466157489704943750) (lf 1908967)) (node (node (lf 1384585) (lf 116560447045686) (lf 1384585) (lf 1384585)) (lf 35737416622121) (lf 16040714383) (lf 679987)) (node (lf 12282159239) (lf 855784546461073558) (lf 1108007568553853078) (lf 69827243532351)) (node (lf 1466531) (lf 9371810785588751548590) (lf 53332689952801) (lf 3326251))) (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 876591) (lf 647235) (lf 1941613)) (node (node (lf 2951623176328392572936) (lf 15772155968) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 97318390276241) (lf 15101206733) (lf 1728691)) (node (lf 10738647176) (lf 12685107355) (lf 16846119067) (lf 17249067201)) (node (lf 125905692598437) (lf 141300197744801) (lf 8634112179769926238370) (lf 3342661))) (node (node (node (lf 7231862348606289805445) (lf 1335403) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 5436448837) (lf 17114718439)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 12282405043) (lf 14698602707) (lf 7986798679)) (node (lf 6241624085) (lf 12685107381) (lf 14832804045) (lf 3326211)) (node (lf 56628540203047) (lf 1728707) (lf 8707908163813707907236) (lf 3277151))) (node (node (node (lf 7305658333200028598407) (lf 139649252048936) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 1695823) (lf 15638077617)) (node (node (lf 12147925125) (lf 126458870415456) (lf 12147925125) (lf 12147925125)) (lf 1098981675319574692) (lf 1098995421161226388) (lf 17114816731)) (node (lf 1297089473536073744) (lf 106115691405495) (lf 140202833862871) (lf 3178789)) (node (lf 8486285992611741450374) (lf 125908377182341) (lf 131407277777063) (lf 3342703)))) (node (node (node (node (lf 548883) (lf 125353990062096) (lf 548883) (lf 548883)) (lf 128104447385737) (lf 15637995657) (lf 15638241449)) (node (node (lf 112161729937549) (lf 126456051843126) (lf 112161729937549) (lf 112161729937549)) (lf 26941055115281) (lf 53331750395921) (lf 2007267)) (node (lf 14429642899) (lf 1107989974220062870) (lf 6241869907) (lf 572024230804963390)) (node (lf 55528357437477) (lf 35738356162593) (lf 436900847076114464) (lf 3227955))) (node (node (node (lf 4630683653) (lf 14227767331) (lf 4630683653) (lf 4630683653)) (lf 1417379) (lf 876635) (lf 15906676909)) (node (node (lf 7674638247921714299016) (lf 14362001475) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879686289) (lf 15101206673) (lf 2007221)) (node (lf 14698111123) (lf 9224227824150620029082) (lf 6510321755) (lf 2105569)) (node (lf 99517413499013) (lf 1153027620231151792) (lf 57731139018789) (lf 3260743))) (node (node (node (lf 4764803079) (lf 98967321215016) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 7315497029) (lf 17114718383)) (node (node (lf 1220629) (lf 125358553464916) (lf 1220629) (lf 1220629)) (lf 12282388627) (lf 1744981) (lf 17114783959)) (node (lf 12819030159) (lf 12685058221) (lf 69825498701915) (lf 3326217)) (node (lf 88859811120685952352403462) (lf 46734412128261) (lf 1892455) (lf 3309923))) (node (node (node (lf 9731907719) (lf 13087703092) (lf 9731907719) (lf 9731907719)) (lf 7449468943) (lf 6375989319) (lf 1071986469257216176)) (node (node (lf 954862087049461892) (lf 126459138850916) (lf 954862087049461892) (lf 954862087049461892)) (lf 1098981675319459988) (lf 52232641372183) (lf 17248919773)) (node (lf 12953329809) (lf 12953575607) (lf 17114603743) (lf 3326245)) (node (lf 22542605918217) (lf 56630687883271) (lf 8781695141208057757862) (lf 3195259)))) (node (node (node (node (lf 1597573) (lf 11274616867) (lf 1597573) (lf 1597573)) (lf 1044928033423917192) (lf 114362498449544) (lf 893035)) (node (node (lf 11745239183) (lf 12885450816) (lf 11745239183) (lf 11745239183)) (lf 11215908654132681342992) (lf 1712335) (lf 2023651)) (node (lf 14429905047) (lf 8254890043) (lf 8255135771) (lf 9445881521099734106334)) (node (lf 55528894341157) (lf 35738289143840) (lf 1013431976714698912) (lf 3162431))) (node (node (node (lf 11074084997) (lf 15033172003) (lf 11074084997) (lf 11074084997)) (lf 1925295) (lf 1925325) (lf 15906676941)) (node (node (lf 1204243) (lf 15301640259) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 5839167571) (lf 2023543)) (node (lf 4093911067) (lf 4094124085) (lf 6510321741) (lf 3162371)) (node (lf 8412490009117514285188) (lf 1153027620096835744) (lf 468429893160960036) (lf 3195211))) (node (node (node (lf 10134560903) (lf 13087604776) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 3556941829) (lf 139652204838996) (lf 3556941829) (lf 3556941829)) (lf 32988906012708) (lf 46734747664404) (lf 16577650871)) (node (lf 999903581619568782) (lf 69823350956091) (lf 69825364451415) (lf 3211543)) (node (lf 100616656707719) (lf 14295867589) (lf 61029808365607) (lf 3244397))) (node (node (node (lf 11342520455) (lf 125356405981236) (lf 11342520455) (lf 11342520455)) (lf 12819226791) (lf 14027448519) (lf 1007735)) (node (node (lf 1252030384766599174) (lf 15435915366) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 30239992635415) (lf 531472590289027094) (lf 1153058959936815292)) (node (lf 15101075617) (lf 17114341567) (lf 140202699579599) (lf 3260711)) (node (lf 57727649128485) (lf 15503843527) (lf 1908841) (lf 3342715)))) (node (node (node (node (lf 1335443) (lf 12214255651) (lf 1335443) (lf 1335443)) (lf 368675) (lf 127557309071496) (lf 1941739)) (node (node (lf 13892968591) (lf 123158187999296) (lf 13892968591) (lf 13892968591)) (lf 106114751783057) (lf 14027448465) (lf 2056403)) (node (lf 87970997764232) (lf 8254873627) (lf 14832853147) (lf 9445881518900173848766)) (node (lf 88255274378863047984037892) (lf 106115691421873) (lf 1859683) (lf 3350935))) (node (node (node (lf 13221601413) (lf 15435874339) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 1794243) (lf 69826438291535)) (node (node (lf 3025491222364862709779) (lf 876611) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3557187603) (lf 5839151123) (lf 974903)) (node (lf 4093911061) (lf 4094074925) (lf 14832853205) (lf 3252619)) (node (lf 56628003282983) (lf 680003) (lf 130307497435301) (lf 3178833))) (node (node (node (lf 13355835527) (lf 125355600674856) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 13758931085) (lf 16040927409)) (node (node (lf 10182981059645083369476) (lf 14362173526) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 32988905898004) (lf 134704470204565) (lf 13946306040904549089338)) (node (lf 4362346513) (lf 69823216705591) (lf 123710025195735) (lf 3326231)) (node (lf 127005875364007) (lf 14295801989) (lf 4353927054535982596134) (lf 3244399))) (node (node (node (lf 1122437) (lf 139650057355316) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 14966972615) (lf 1007699)) (node (node (lf 14429642899) (lf 17047576702) (lf 14429642899) (lf 14429642899)) (lf 531458844581576726) (lf 1108007568553951430) (lf 1153055660864929980)) (node (lf 417827) (lf 12819292335) (lf 9371954918371161194702) (lf 3195179)) (node (lf 468400752277372936) (lf 15503777927) (lf 7047258153) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13c236fc61d0dbd 0xc3a480c3ed0aa2 0xbba183c3070d36 0xc2a172c2e50d26) (w 0x12dc27a430f858e 0xdac1ba823c9207 0x19e433f870e86d7 0x241e3058418920b)) (q (w 0x13ce27c867909e5 0x13e637f868d0df5 0x171e2e3868f0b99 0x8ac1b081bd05f9) (w 0x1cfc3b38781033e 0x4439b873d0e72 0x1a942f645cd8d8a 0x1a7c38b46798d36))) (q (q (w 0x1a0417f46fb8d32 0x19ec34384f48dff 0x13ac34884e29213 0x1bd434f84e489c7) (w 0xaec17f44eb8d5a 0x1ab437086f49217 0x243e25b84d4921b 0x414488c6cf0a05)) (q (w 0x3ec08080229227 0x140434c8506922b 0x141e2b283f50a03 0x3b448bc3df09cd) (w 0xb3c16681329233 0x1dde3f187769237 0x233a48ec62b10ed 0x1a5437a491f8c56)))) (q (q (q (w 0x248e0b681269243 0xda61b483730479 0x1772492c16b024d 0x1c9c37c49278b42) (w 0x3ac27249298dc2 0x24b6315890c9257 0x24be44d88a91142 0x2164433892d10bd)) (q (w 0x24c63f887b6925b 0x404984310ea2 0x1b8437c4933800e 0xd2c3578928926b) (w 0x15bc3968598926f 0xd3c37c493982e2 0x8f249dc7250dc2 0x249444f493d870a))) (q (q (w 0xc1a49fc12702da 0xe0c18549418706 0x18ac2e149438da2 0x251e30885c2928b) (w 0xfec36981d90be1 0x145c18f812c9293 0x145e1fd8504863f 0x140a4a5c2bb05b5)) (q (w 0x19fc385494d8ad2 0x254629a84d8929f 0x1bda4a9c3d709c1 0x1ad449549558dc2) (w 0x6ac479823c9257 0x14024abc1830346 0xd6c387495987fa 0x2576392893492b7))))) (q (q (q (q (w 0x3da4afc5f911c9 0x1d5c07c49618eae 0x2596152823c92c7 0xeda4b3c3d709c5) (w 0x12b42ce49698562 0x2164075884e92d7 0x163e2a5858e92db 0x1d724b7c62b09f1)) (q (w 0x1ab443847458e8a 0x21fc07588d68ebb 0x1d76357875c92e3 0x1eea4b9c6b90e1d) (w 0x8ac21887850f96 0x25de327823c92eb 0x25e61a2834d0c42 0xeba4bdc1d70619))) (q (q (w 0xff4011497d8562 0x2606327866c92ff 0x1abc4c1c34b0df1 0x5ac1bb83b4930b) (w 0x8ac3a48786930f 0x262634885048f0f 0xc2a4c5c4c109c9 0x2414278498d8da2)) (q (w 0x26460eb8306931f 0xeba4c9c4b709ad 0x26561a581a306d6 0x16da4cbc2cf0615) (w 0x1b9411e49998d0a 0x244e2bd89129337 0x10723acc7e90eb1 0x1d7a4cec41b08aa)))) (q (q (q (w 0x93c11e475f8e92 0x26861ad839a933f 0xc1a4d1c2cf0045 0xdec11e49a583a2) (w 0x26a61b7830a934f 0x26ae43a817710d5 0x16da4bfc3c512fd 0x61410b49ad8b42)) (q (w 0x189c27c49af8306 0x26ce2af89589363 0x14024dac56f02b1 0x1b6c38749b78ad2) (w 0x26ee315866a9373 0x26f634c86a70619 0x14a24dfc5f91359 0x5ac08f49c18dc6))) (q (q (w 0x271630989ae9387 0x135a4e3c2a90431 0x1e1411549c98d0e 0x5b42b7859a8f0b) (w 0x182c0ed82189397 0x273e2408656939b 0x1b541ff89a30619 0x116c22149a383b2)) (q (w 0x166c2ce847f0a36 0x274e34986f493a3 0x19d24eac2b10769 0x13d24ebc6330552) (w 0x22c448a49d9920a 0xc3248ac105106a 0x61c41089db8dae 0x3f401149dd830a)))))) (q (q (q (q (q (w 0xac410c49df820e 0x277c44a49e18c26 0x147435449df9192 0x278e04181208a3b) (w 0xbf24f2c15d0739 0x17224f3c6c506b6 0x1bac35449e987ba 0x27ae34382d88dd7)) (q (w 0x1c5a4f6c18b03f5 0x1fa439e49ef8dc2 0x27ce008878113e3 0x27d61a3834f0479) (w 0x10c400889f10f71 0x27de350872093e3 0x1ee24fcc2bb05ad 0x154c27849fb8fd2))) (q (q (w 0x18dc2e149fd8d86 0x280615d82fc93ff 0xcac1c34a038d8a 0x1d1a502c15902a6) (w 0x1a0c2d947478e92 0x95c11e474989a6 0xc3c17582e906f2 0xb343544a07858e)) (q (w 0x134c1e585c29413 0x28360c981fa9417 0x280a507c2cd0479 0x1b8c3544a0386b6) (w 0x284e06d84d49423 0x62c16d4a158a6a 0x286636584f0942f 0x286250dc3310765)))) (q (q (q (w 0x18d42214a19896e 0xf14339866d08ee 0x19cc12a866a943b 0x2886374823c943f) (w 0x42511c48b0b25 0xeba39ec73f0e7a 0x135239fc27704e2 0x1baa512c2db0d0e)) (q (w 0x1e1c3f346eb898e 0x77c507830a944f 0x33c26c4a29830a 0x28b616382e69457) (w 0x28a4166832d0d51 0x28be0ef8185047a 0x8f2518c2c710f9 0xd4c3864a3383aa))) (q (q (w 0x27ce4f9822a946b 0x8aa51bc68105b1 0x1a1417e47818f02 0x1ee63dc84309473) (w 0xba21a1c3430479 0x18e42e24a3b84ae 0x28fe340870e947b 0x1cde39c87370021)) (q (w 0x135239cc36f0759 0x14d42c64a418a6a 0x291607884f29487 0x1c82510c6251441) (w 0x1c62523c6e70aea 0x19ec17d4a498dc2 0xd5c51342fb8606 0x1c2c387826d0c86))))) (q (q (q (q (w 0x292e15d83008607 0x1722526c0c30265 0xae41854a4f87ce 0x216c2a9886694a3) (w 0x131416786a894a7 0x295e1be872094ab 0x2b252cc535121d 0x36c52c4a5b80f2)) (q (w 0x297e078811e94bb 0x2ca4adc6c512b5 0x1b2c27b4a618102 0x29960b4812694c7) (w 0x36c16c4a678106 0x29ae260850294d3 0x157421889310f89 0x24c63748a568abb))) (q (q (w 0x4a252bc2790141 0x3c427b4a6d810e 0x29c6149839c94df 0x40c1c189f71285) (w 0xd0e1a4834293ef 0x1332530c2b314c1 0x15a42cb4a738192 0x29de1e584e294eb)) (q (w 0x16d253cc4c109cd 0x29f616d8a7b8d0a 0x29fe33984590cd9 0x188c4628a730d51) (w 0xd0a539c6250882 0x2a061da83b1053e 0x1bdc1d8863906d5 0xb9a541c6e10696)))) (q (q (q (w 0x95437b86a1049e 0x2a1e04b80b2950b 0x8f2544c4ad082d 0x159427f4a8b8caa) (w 0x131c2af84fe951b 0x4442648504951f 0x33c1744a918dae 0x2a562b7871a9527)) (q (w 0xb9a54bc5a10bbd 0x8c611882c9036e 0x2a6603180650619 0x2a6e31f864112e9) (w 0x17b254ec6830bc1 0x9dc0f34a9f8b4a 0x1a9c4de830b1543 0x2a9602c81269547))) (q (q (w 0xc341858a991541 0xed2550c10b0a0a 0x12842ce4aa78542 0x1bda555c5451553) (w 0xab41b44aad8c4e 0x166a557c3b1076e 0x42c4ee4ab18936 0x166a550caa11567)) (q (w 0x79a55ac49b0aca 0xc2c0c28271020e 0x179c1844ab78612 0x48a2f3c3710e32) (w 0xed255cc127006a 0xd241a1836904e2 0xedc15583689577 0x25c14142ab8762))))))) (q (q (q (q (q (q (w 0x2aec1b4829f0507 0xa7e15583490686 0xba255dc0f10615 0x14ac06786f90d42) (w 0x8f255ec4d309ae 0xedc1b3836d055a 0x77c1844abf8762 0x2a7654e84f69583)) (q (w 0xc22561c3cb082d 0x16da562c6d106e2 0xdc1724ac78796 0x1840f14ac9806a) (w 0x1bda182c277060a 0x9cc4cf4acb8c56 0x2b3602d85f0933f 0xba417782c9133d))) (q (q (w 0x1af448142ef876e 0x2b4607584e6959f 0xb9a569c3ab150d 0xbaa56ac68f0d4a) (w 0x2b4256bc68f0d4a 0x4256cc6b50982 0x1b342f647478e8e 0x2b762af850095b7)) (q (w 0xa841da827f0ce1 0x2b862b3850095bf 0x169430086d30be1 0x2b960f0830c95c7) (w 0xc224d3c381134d 0x1b841c0871904f6 0x9dc1864ae78da2 0x8f4574c2c7061e)))) (q (q (q (w 0xc3a575c6950dca 0x14ac4874aed8daa 0x2bc61ff841c95df 0x56251dca3b05d5) (w 0x2bce1bf830704f2 0xc3a57ac271060d 0x16842f04af7934e 0x2bee36c86fc95f3)) (q (w 0x2bda503cae9140d 0x1b441874af78da2 0x2642444afd86e2 0xb1c57389f495ff) (w 0x2c0e51087189603 0x2c1625686070839 0x2c1e0b883690769 0x1392559c2f11565))) (q (q (w 0xd1411e4b098a86 0x9d45244b0b869a 0x1a8438c4b0d9616 0x2c462d285ea961f) (w 0x2bd61b68af50769 0x2c12589c36f060d 0x193c5104b0587fe 0x1e8a58ac71f0e36)) (q (w 0x27ee1ea843113f6 0x2c5e16381031285 0x191c498893d1629 0xab41db49318d9a) (w 0x1a742e543498692 0x1c6a58cc6f5127b 0x2c6e510823d06fa 0xbbc350861f0ded))))) (q (q (q (q (w 0xbbe1a583b105d2 0x1c7638e86950e3d 0xf601e8259036d 0xc1238fc05d14ad) (w 0x60c01e4305830a 0x7960c281e4807b 0x101a32bc6210cad 0xf242d34407878a)) (q (w 0x13361e384cc8b4f 0x78a1f4c3c307d1 0x6140f441e3830a 0x79e0c281e683d3) (w 0x6d20dbc183036d 0x60c0dc41b58306 0x273e31089ce8373 0x18a24cfc183133d))) (q (q (w 0x5f40e546298c2e 0x73e0be81ce8397 0xb120e6c17d0399 0xeec1ea42c582fe) (w 0xfc61de83f087ab 0x6721f9c3bd07e5 0x1864322419d82f6 0xf4e1dd83d28c8b)) (q (w 0x168a321c6190c85 0x5ec0cf45a38c36 0x6860bd81a0833f 0x273249dc6af1275) (w 0x21344ef49cd80ee 0x27a635889e893bf 0x293a52bc6ab1479 0x1ad45684a4f8d62)))) (q (q (q (w 0x2406363890095a3 0x2a1258cc6ab1631 0xf0c4e84a85869e 0x28a636a8a2893a3) (w 0x8c250ec2331439 0x5bc15542318472 0x2a8e34c8aa28557 0x2c324d1c3c51345)) (q (w 0x1b442f343ab8756 0x2a6e30c8a9a8bcf 0x265214fc16f053d 0x1b5451749958306) (w 0x2a0e3558a82945f 0x2af2550c2f11541 0x5ec2e64abd8d5e 0x1d0e3a180108b9b))) (q (q (w 0x4239dc73b0021 0x1df411540118e82 0x1df63bf822a8e83 0xb12115c7830455) (w 0x1e44162477f8f1e 0xb163c982c48f07 0x10c23c7c7b50861 0x1eec21847918f6e)) (q (w 0x10c63de84308f27 0x168a3dac7d10b45 0x1f3c2d147b78f9a 0x1eee3f986de8b47) (w 0x1b7a3dec7f70dbd 0x1fd436f47cd8fde 0x1b7e3f586de8f9f 0x1dc23cbc7ed0f2d)))))) (q (q (q (q (q (w 0x1fb43d447718fda 0x1d063f687408f53 0x1b7a3c7c7ed0f1d 0x1fc43b446df8fda) (w 0x1f463f887d48ed3 0x1df239dc7f10e75 0x1fc43c8477d8fe2 0x1ede3f887b68f23)) (q (w 0x1daa3e6c7f10f99 0x1fa43ba476b8fd2 0x1e8e3f487a28eeb 0x1dfa3d6c7e90f59) (w 0x1f8c3f0477f8fd2 0x1ebe3f187ae8fab 0x8aa008c7e30021 0x1f2c3d2422b8fc6))) (q (q (w 0x1ec63e587b08f4b 0x1f223e0c7cb0f81 0x1f2c3a147c98f96 0x1e4e3e587928e87) (w 0x1dba3cec79f0f39 0x1e7c3bd476f8f3e 0x1d3e3cf874e8ef7 0x8a3cfc8c50045)) (q (w 0xf1c01144398872 0xf0e1e18022878f 0x8a3e5c8290045 0xee401147e19186) (w 0xf161e280228773 0x8a1e4c3c90045 0x10fc0114435886a 0x1f8e42b8022887f)))) (q (q (q (w 0x8a3f4c8b90045 0x226401147eb915a 0x1fbe46480228fdb 0x8a3f8c8b10045) (w 0x22f401147f3910a 0x1fde45a80228feb 0x8a414c86f0045 0x842214023900e)) (q (w 0x201e41684428043 0x110a00bc0170885 0x2124403401d803a 0x1e7e424879e8887) (w 0x1f2a2d3c1890b4d 0x211c3f047cb82f2 0xee641583b88fc3 0x1ed21e4c1890791))) (q (q (w 0x6042d147b58302 0x1ede0c087b68b47 0x1fa23f1c8190fc5 0x20c43f547e9907a) (w 0x1fb641287ec8fd7 0x1fc23f7c84d0fdd 0x20843f947f1906a 0x1fd642087f48fe7)) (q (w 0x20a23fbc8390fed 0x1fec0114807903a 0x1fee3578a848047 0xeaa414ca29060d) (w 0x1c9c54143ab873e 0x215e36b8aa0905b 0x16ea437c19314f9 0x266416b48858326))))) (q (q (q (q (w 0x1d458248998326 0xafc15e89f2915b 0x22c616f82d90322 0x22d630683dd083d) (w 0xbac51d8037036d 0x12b41f0841e9173 0x3f41e148bd8c1a 0xcec1ce48c3820e)) (q (w 0x76436a85f0918b 0x1b9415483509193 0x18ac27c86f50cea 0x1be24ccc60f0d56) (w 0x93c0dc4a2984be 0x76c30589cd042e 0x2a0e15d82d894fb 0x135a542c9a71319))) (q (q (w 0x3a43f14aa181b6 0x184c20e4b0581c6 0x113c4ba4b0d895a 0x16d42db8617048a) (w 0x2c7e323866c963b 0xf1420d4b218c12 0x2c8e07e81071186 0xb1c592c1a905d5)) (q (w 0x75c1e34b278d5e 0x13141e14b29937a 0x267a595c4e31256 0x86410b830906f6) (w 0x1b4432386090cf2 0xf2c2d9437b83b2 0x41c07e87e2965b 0x2cc60ec85ec965f)))) (q (q (q (w 0x64c16b4b338c8e 0xeac1ba83b4966b 0xdb41da43759616 0x2cde1e584e88757) (w 0xb9a1bac3750761 0x8c41648b398082 0x1fec139823d0463 0x2cee17783b70762)) (q (w 0x27c625d84b913e1 0xb6259ec18b0b6d 0x9544cd49c99392 0x27ca12ac4f90df2) (w 0x1c6a4cdc1bf038a 0x1abc59d4b3f8dc2 0x96c0db4b3b8696 0x1a8417382e90082))) (q (q (w 0x7ea5a0c4f90df2 0xba25a1c18b0376 0xeb2118c2c90462 0xfec2fa4b4586a6) (w 0x26e62a789b8968f 0x14125a4c6db0a31 0x70c54b4b4b8d3e 0x5f40bd81fa969b)) (q (w 0x2d4629a8592969f 0x26a25a9c2c305fd 0x26a636b82c7022e 0x134a5aac0cf09ad) (w 0x153c2c64b578a5a 0x7ea5adc52d16b3 0x15ec59f4b5d839e 0x2cfa5b0c6cf16bf)))))))) (q (q (q (q (q (q (q (w 0xddc44a4b638d9e 0x15ec3904b6586de 0x2da637286f896cf 0x2d8a5b5c0990161) (w 0x2db6393857b06ee 0x6da5acc52f16b1 0x117c0484b6f849e 0x2dc619e839c88bf)) (q (w 0x16845b9c1c30bc1 0x39407683b896eb 0x2de626e841e96ef 0x254a5bdc4610df1) (w 0x843f64b7d8a8e 0xbf25bfc017003a 0x7041804b818d02 0x5c00e87ee9707))) (q (q (w 0x1c9c59f4b8591fe 0x2e2629584d4970f 0x20ea5c5c3770765 0x2e360bd81810b6a) (w 0x139208ac11512b1 0xb043444b8f819e 0x2e4e2bc85009723 0x1c3248cc6b51231)) (q (w 0x134a5cac26504ce 0x25525cbc3bf0776 0x18643864b998e4e 0x1f4c3144b9b8c3a) (w 0x1e4c3ec4b9d8f1e 0x2e7630b8b9c973f 0x2e045ca4ba1848a 0x2e2a5c0c26504c6)))) (q (q (q (w 0x190c3854b8b8e56 0xa5c3a087889747 0x124c3c787be8f13 0x2e961af82fc8f7f) (w 0x2e9e36983fb09fd 0x2e925d4c2450c51 0x1d1c3d34ba58582 0x2eae1dd802f07a6)) (q (w 0xa0a5d6c2c705d1 0x1c8c4f7428386fe 0x2cfa5d8c647175f 0x186c2da4bb38706) (w 0x2ede3918b62976b 0x614310827b13e9 0x2eee34285e09773 0x2ef6132826305f5))) (q (q (w 0xbf25dfc3150d11 0x5ec0fe4bc184ca 0x1f042494bc382fa 0x2f1e303866e978b) (w 0x17825e4c16f1715 0x98c54b4bcb80a6 0xd2c1764bcd84ce 0x2f462d085b4979f)) (q (w 0x135426c83cd13e1 0x11d42ee4bd3972e 0xd2c5d64bd588de 0x1445e54bd78d5e) (w 0x1b3c2bd871a9797 0x22a444086e10706 0xf4e22383d297b3 0xd8a5edc35305f9))))) (q (q (q (q (w 0x191c3394bdd863a 0x2f862d085b297bf 0x2f8e357834b1459 0x2f9622684530b75) (w 0xc425f3c731112d 0x2fae36b8be9822e 0x2fb617686a10df1 0x185c5d487870fb5)) (q (w 0x187430c870a9753 0x2fc633e870a97df 0x2fce1ab86dd12e5 0x2fd6452893711f9) (w 0x2fde39187311151 0x16ca5fcc4d11755 0x1abc5f64bfb88a6 0x181c258866e97db))) (q (q (w 0x2ffe1fd85ea97fb 0x2f2a600c6470c0e 0x301635d8c038b42 0x2d7a57cc6bb15f1) (w 0xe5a5afc6cf0e46 0x11b43854c07866a 0x302e2aa85911813 0xf0a5dac6171769)) (q (w 0xb40fe4c0d808a 0x8400e87e8981f 0x111c2694c11802e 0x305632387209827) (w 0x2a5a60bc4c10a2d 0x1b5c1874c198d76 0x30360c18c0c9837 0x16ea5bfc8a716fd)))) (q (q (q (w 0x70c57c4c1d8316 0x111c2258748983f 0x308615a88008e93 0x2052611c2af0ce1) (w 0x186c2d94c25856a 0x1b743864c278c2e 0x30ae53588aa9853 0x2552616c64d13dd)) (q (w 0x30be357834f0c66 0x8f2611c63d1845 0xf0c2734c318462 0x24d639189349867) (w 0x6ec1884c358d5e 0x30e601083c4986f 0x1e12596cb2d09d1 0xe6a61dc287051a))) (q (q (w 0x77c2f64c3d86ba 0x1afc5a64c3f8c96 0x310e3918c2e9883 0x8400b801d0fe1) (w 0x1b043214c4591c2 0x1412623c70f0e22 0x312636b83fd0232 0x1c8c61789a70e35)) (q (w 0x1b746234c4b8dc2 0x1e444ba87dd06ae 0x313625c84d2988f 0x1c42618c9f51861) (w 0x256a33bc7130cee 0x2c0a388c2ff0d02 0x1cac15682a106d6 0x2d3423885e08e27)))))) (q (q (q (q (q (w 0x70c36485a10bf6 0x181c3238a7e92b7 0x2d3612285b49607 0x1cac32387131605) (w 0x2e9e2608ba69607 0x313e30383fb0839 0x2c6a628c6e50ded 0x30bc5b189ef04fe)) (q (w 0x315632585f298a7 0x8f44fa86330ded 0x316600e8c0c98af 0x316e2aa854f0f25) (w 0x2e125abc4b916ad 0x1c325c2c8ff0042 0x15ec46b4c5d8d8a 0x318631e867698bf))) (q (q (w 0x2dfa631c57b118d 0x2dca632c5730af2 0x14ac2c64c678d92 0x2a0413f834298d3) (w 0x5be0b782ab053e 0xa7e299848f0b25 0xaae15682a10479 0x2a060c3818305cd)) (q (w 0xeba635cc2f06d5 0xff461c4c6d8556 0x1b143884c3987ea 0x31be26089188e23) (w 0x1402638c3db083d 0x15e427f4c7387f6 0xfa420d4c7587ea 0x28442214c77933a)))) (q (q (q (w 0x31e61e483c5030e 0x78a388c35b0e21 0x31ee2f885eb04f6 0x169a63ec4b10839) (w 0xe420a45a78c46 0xfa420a4c7f883a 0x39607284e69903 0xbc427d89dd1545)) (q (w 0x277659c82e889f7 0x105a59cc1c303f5 0x3c417d4c8380ae 0x129420b4c858a02) (w 0x2ab2252c07b07b6 0x4642804aad8662 0x13241e34c8787fa 0x322e1f484169913))) (q (q (w 0x323631885471219 0x323e15180970161 0x324632783850e31 0xbb2560c37f1581) (w 0x13741764c938d4e 0x325e1f5841c992b 0xc02636c23118d9 0x22aa64cc17d02fe)) (q (w 0x2f542c84c9b972e 0x327602a83f097ab 0x1b241ac81c705f9 0x32860e48300993f) (w 0x328e23684690bb9 0x15c427f4bd597aa 0x676124819c994b 0x2cca600c6cf1801))))) (q (q (q (q (w 0x18f42ef4b338c12 0x32a61ee81b6994f 0x3da655c34b05d1 0x242656c0110eb6) (w 0xce05880b30066 0xe5a657c1631485 0x24405a4cb186b6 0x2ac62b68ab09967)) (q (w 0x5540a9827d0141 0xec2318090996b 0x94e05680b304a6 0x384231c0750fc5) (w 0x4a265bc123024e 0xbba65cc07f01ce 0x32ee39982ef8d5e 0x1bd265ec6d11491))) (q (q (w 0x2bbc37e4cbf8e5e 0x33062a584f095df 0x1bd2661c54309c5 0x1b441ba4cc58c56) (w 0xaac1d5437586e2 0x331e55f83451616 0x1c4a572c6d515c9 0x2532664c6cd0c8e)) (q (w 0x164566494d820a 0x332e3168674959b 0xc34666c0590249 0x334607f87e2999f) (w 0x2e62669c10b0a05 0x193c58583af0cba 0x7741834cd59492 0x3366393837499af)))) (q (q (q (w 0x331a66dc7271491 0x1e40944cc78e62 0x337e0ae8a4299bb 0x49a670c075078d) (w 0x338e03781690202 0x452672c0fb0fc5 0xdac1d84ce78a96 0x16f40db4ce98692)) (q (w 0x15c09445bd808a 0xf7c6544ceb8246 0x33b635e84f49953 0xf52677c0f1159d) (w 0x6da678c7370f42 0x33c4874cf39476 0x33de23883f299eb 0x1c3a67cc15d0b19))) (q (q (w 0x1ad41744cfb8dba 0x18bc0d885c499fb 0x33fe2d285c48c5f 0x240a680c4c10a09) (w 0x2c3c56249038d8e 0x79a587c1df0caa 0x13042704d0380c2 0x341e099815a9a0b)) (q (w 0x13e2684c3dd09c1 0x12b433a4d0b8a86 0x343e08c8d009a1b 0x1362688c4ad0b35) (w 0x144c26a43cf879e 0x5fc17e45138a1a 0xcac4cf4d1382fa 0x166268ac3b70762))))))) (q (q (q (q (q (q (w 0x1afc17f4d178e66 0x10c2724d198576 0xb2c6064d1b89c2 0xee268ec2e505d2) (w 0xaec3444d1f8186 0x348e1e083bf1a43 0x32ba692c1630b19 0x193c38e4d278aa6)) (q (w 0x1c7414081589a53 0x347e0748d1e9a57 0x1392696c9fd118d 0x28544558d2f9a3e) (w 0x34c628f8525077e 0x21b41a587310df1 0x34c628f85271a62 0x34ce1dd83bf09ad))) (q (q (w 0x22ac4368d3581b6 0x34c469bc6ad0d5e 0x34e606d89929a63 0x22cc68bc1771a2d) (w 0x34c6291851f1a62 0x21b269dc4ad0b29 0x1ab435788ab142a 0x14d464d4d3d877e)) (q (w 0x22da6a0c8ab1a7f 0xcec16c4d4387ba 0x21b46a3c2bb1a8b 0x1eea5bbc0cf16ee) (w 0xd541208d498456 0xb5c1ce835906b6 0x209c19d8163072e 0x352e15d842d117e)))) (q (q (q (w 0x35045bbcb7709c9 0x34f628f85251a7a 0x17e446389311175 0x20ac1cb85b306b6) (w 0x22dc1e083bb1182 0xcc412f86270c56 0x149c39786f90dea 0x34f4459851f0a46)) (q (w 0x353e25785969a9b 0x147c291815f100a 0x34f44598d4d02ba 0x34c444b88831a6e) (w 0x22ec3668c149a63 0x109c1de86450bca 0x139260ac8c70782 0x1ab437087210d32))) (q (q (w 0xefc1de8a6e9a6f 0x22419e814894df 0x1eec3aa822b01be 0xbd43448d4b0dbe) (w 0x209c1df83bd09ee 0xf040078007117e 0xd6c1ac86bf085a 0x289c60a400786aa)) (q (w 0x22fc41382910113 0xe7419e808881bf 0xef427b82f901be 0x1afc45f8827077e) (w 0xd541ad835906a6 0x37e3568b768113 0x2220a4c3f70bd5 0x2261ad88c70dc2))))) (q (q (q (q (w 0x32c010854701bd 0x1e409040df9182 0x56404c80df0772 0xd4c044880502d2) (w 0x1afc4558d1f14de 0xefc1de8cc102c6 0x133c69f40898d7e 0x562044c08901bf)) (q (w 0x17fc2db4755813e 0xb241658132944f 0xcc419d886d05d2 0x2dde3568d1f072e) (w 0x305636686470e2d 0x33061df83bd13f9 0x58c0448b771a81 0x2264418d31112e))) (q (q (w 0x352269ec163072d 0x2804199868904c6 0x14ac61a886d0576 0xefc3808b771936) (w 0x10b41e088bf104e 0xe6c1cb82430662 0x1d643c04b778d7e 0x209c68c833301f2)) (q (w 0x3526007800d117e 0x14d445584c11a5d 0x347c1744d2f8a56 0xbfc15c8d2f1936) (w 0x209c115875b01f2 0x22bc007800d117e 0x352443686af0662 0xe5c1cd82431702)))) (q (q (q (w 0xc5c5c8400d8d7e 0x341e083bf001f 0x244a006c6bf072e 0x2ddc4634b918982) (w 0x37c615400d801a 0x231c63186cf020a 0x22cc0b1800d06b6 0x22cc04488af112e)) (q (w 0x5a006cd311106 0x15a428385970942 0x12542cb4089820a 0xee2615c56516ef) (w 0x2ffa044c8c10112 0x128453a4d2f8da6 0x230461580890042 0xef427b408982da))) (q (q (w 0x264c4554c2b877e 0x1fc09080cf01d2 0x2a844364d498776 0x30ac0788d489a9b) (w 0x3404488af02da 0x352669888830d7e 0x156c34487c90f9d 0xe5c1ad835505ea)) (q (w 0x264c64d81470282 0xf041dd83bf084e 0x13c445586bf085a 0xee40618122884f) (w 0x1afc61580f11a92 0x340b68089115e 0x17b2044c8831a62 0x15ac38e442d8406)))))) (q (q (q (q (q (w 0x5c1dc47c98c9a 0x150c0444d318042 0x36c6a2400d801a 0x2e5a6a8c2bb1a93) (w 0x345cbc8ab0a56 0xf74273400d8112 0x354e0b581228113 0x1afc5374d55818e)) (q (w 0x5ac09188831aaf 0x35660068b971a3e 0x356445781051571 0x347c6aa83b902d6) (w 0x14125cbc00d172e 0x64c5134d598da6 0x222513c3c10776 0x96c0da40898d62))) (q (q (w 0x357629a88b29ab7 0x4926afc16b0251 0x35541dc4d61810e 0x347e68f84e307be) (w 0xee40b5807f0251 0x5dc69f88b29aab 0x31c6aa4d3f9156 0x13dc4574d558246)) (q (w 0xefc1de80f1020a 0x145e36985169ac7 0x2dce1e083bd16e5 0x2e5c68f8d3f1aa9) (w 0x347c4558b55001a 0x2e5c00683bb077e 0x2e5e68a82e4801b 0x22ea3aac56d0ea9)))) (q (q (q (w 0x15bc38e4d1595f2 0x355626b88aa9a3f 0x3596326857d0e39 0xbfa640cc7f1901) (w 0x1b144634d6786a6 0xefc36c86e10d12 0x1b846484d698782 0x140c23f85049ad7)) (q (w 0xefc1de8a629adb 0x35be0b489e294c7 0x35c60b48081023d 0x35ce272845b09cd) (w 0xe6a6bac78b0529 0x18c2814d778526 0x100c2804d7989fe 0x35ee31585c48807))) (q (q (w 0x170a6bec0610a09 0x33c16c4d7f87ba 0x1a9c37882e89b03 0x360e0758ad109c6) (w 0x231a003c0070735 0x16326c2ccc10e46 0x1304272852b19ce 0x361e2bc801c99cf)) (q (w 0x13045bec6ad16f9 0x1bfe35f86fe9b13 0x149e37285270265 0xcec43680eb19cd) (w 0x1ab4455835b072e 0x58c45780df1156 0x2d540904ce7918e 0x1d40b583bb077e))))) (q (q (q (q (w 0x148c6c34b558212 0x361e1fe8d890a02 0x4244608b551156 0x1afc6914b55912e) (w 0x362e1b483ac9a47 0x2d564578ce716a9 0x1402673c1091b0d 0x1c0408483fd18c6)) (q (w 0x346c288af16aa 0x125c20f4b559106 0x36161fe899c98c7 0x346a088c119cd) (w 0x151c04e801c99cf 0xddc37c81590a3e 0xcc419d88970d5a 0xaec69182d90db2))) (q (q (w 0x48406780eb10da 0x21b228fc1011182 0x8541cb81ab0676 0x17e40dd82f9116e) (w 0x22ec2ee85e50bee 0xa1414988550c8e 0x1c74402863d000e 0x5ac0a68169112e)) (q (w 0x4ac1e0851f02ba 0x231c03a8a631156 0x1afc278854b13fa 0x33e2003c3bf077a) (w 0x37c003412b8a56 0x220c0068ce7115e 0x15e408a400796aa 0xd44292892a829b)))) (q (q (q (w 0x1bd4193825f0266 0x1ab42a185270df2 0x57c1cd451f8712 0x64397851e96ab) (w 0x147e00388b3001a 0x148c0b88d5702b1 0x2c2c09983730136 0x225c39986f9064e)) (q (w 0x20ac2a186ad0a3e 0x1c45988831182 0x147e00680190a4e 0x2e5a662c6ab1989) (w 0x33c06d886d0696 0x230439981771a66 0xef42138a62972f 0x2e5c44b86bf077e))) (q (q (w 0x220c28f88b31156 0x1a7c37c4427800e 0x2e5e0678d468a3f 0x2566084856912b1) (w 0x22cc0068427115e 0x57c1cb4007800e 0x12841ec8416801b 0x339e0d582ea884f)) (q (w 0x19aa67cc0cf1325 0x1cbc2ce4d3384ea 0xf742714d87895a 0x5b46c34d8d81d6) (w 0x22ec5b988549b1f 0x2dce35f86070c26 0x38416584c90199 0x26cc00e4d9181fe))))))))) (q (q (q (q (q (q (q (q (w 0x21c20f49b38a0e 0x365637282aa9b27 0xe72698c01d1a61 0x18ac6284d9782be) (w 0x14ac2a18c9a98a3 0x23046984c9b9b1e 0x366613986709a63 0x22f2201c1090805)) (q (w 0x109c4d948bd80fe 0x109e03a810907fa 0x2224d9c0cf0241 0x16942e44d9b898a) (w 0x367e2b58d309b3b 0x2b2a4c1c7331305 0x15946984acb8d56 0xd6c1ca4da18abe))) (q (q (w 0x369669a88aa9b47 0x152c2788569115d 0x11e423d871c9b4f 0xefc1de8da69b53) (w 0x36ae03f84169b4f 0x36b636983fb0be5 0x36be15d835b05fd 0x5526d8c0e30771)) (q (w 0x132428b4db386a6 0x36de0748db09b6b 0x19ca6dcc0871171 0x11ec3364dbb892e) (w 0x1c8c6b54dbd8cea 0x36fe3918c529ad7 0x125c30683dd0829 0x62c2e34dc187ea)))) (q (q (q (w 0x37160b188c49b87 0x151c29f8dc11a61 0x26860b189a09b8f 0x21b463f8d910771) (w 0x1d40438855144e 0x1c1fa8497083a 0x2dce2fb8b729b93 0x220c6e388b71b92)) (q (w 0x371e2a3853f1a62 0x19aa5b9cb731105 0x2226e4c7230c9a 0x1a8c1fc80371b62) (w 0x170c2e38415083e 0xfdc20e4dcb87ba 0x215445d80871b9b 0x372a6e7c5ff0bf2))) (q (q (w 0x372e24b86ad0c56 0x27f43138dc9118d 0x372c45b8dcf0b66 0xefc1de8b73092e) (w 0x326c45983c10776 0x36c603a8db096e7 0x372604c82531add 0x34c46e38b73115d)) (q (w 0x10e25b9c5470a7e 0x1f41dc4dc780ea 0x36a43384dcb80e6 0x2dcc26988aa9b9f) (w 0x2dce1dd83bf0a56 0x5526e8c1e30bd9 0x352c44b837702d6 0x13c446380f10a96))))) (q (q (q (q (w 0xef469189fd14c6 0x220c35f8007077e 0x30d2531cc9b1166 0x34dc1408d2393ea) (w 0x2dcc460882b01d6 0x56c64d88b31a82 0xe146914007800e 0xef4278854b000e)) (q (w 0x1afc1df88c11056 0x298c4368b731106 0xef469688831aae 0x1e64d88b3077e) (w 0xf041dd85f90b65 0x313c331821a82b7 0x22ec0c585f7010e 0x56c2dc85b310aa))) (q (q (w 0x22bc1e083bb144e 0x29a20adc627000e 0x1ab44c542818576 0x33c50a88ab0cc7) (w 0x22cc1df83311506 0x2dcc00388af1936 0x1ab46d24a639106 0x35a45b98a630dfa)) (q (w 0x56e0ad88830576 0x37e64d80df1165 0x3504441c0eb1315 0x22dc0ad886d0d5e) (w 0x22bc5b98c9b1166 0x37c455415b800e 0x262e1ee8d0481bf 0x22bc0ad86ab01be)))) (q (q (q (w 0x106a003cb73000e 0x30e46988a911b8e 0x37e00388c11056 0x33c07189511155) (w 0xee445982cf019a 0x140c62485231b42 0x1b5c1dd80df098e 0x107a06fc0070216)) (q (w 0x37e06f815b8946 0xb3c264851710ad 0x37c04380750772 0x140a06fc0070216) (w 0x15cc2814a63898e 0x1c36b8a69898e 0x2dcc2518d3096e7 0x1fc20f841b08ee))) (q (q (w 0x37e06f80070216 0x170a5b9c0eb1aa9 0xdc1dc4c9b8d46 0x1a9416780590b92) (w 0x1c18583070d26 0x17246ad85c29a0b 0x34b634886a31a47 0x107a69bc4ad0b2d)) (q (w 0x37144594d4b895a 0x17f42f0854303da 0x62c2e485a51176 0x1ac41e083bd05be) (w 0x33c50b4d558676 0x1a4c35281250b92 0xe0c4a18d050572 0x27f407888c70da2)))))) (q (q (q (q (q (w 0x1c1df83bd09ee 0x285e06f88af0d7a 0x1c2a98b17118d 0xef450b886d09e2) (w 0x37c45786bd077e 0x1af45374a179166 0x341619d839694df 0x37c4578a6f1245)) (q (w 0x35542704d57942e 0x38c6e588551a5a 0x33c26b88ab0d62 0xb440b681231572) (w 0x22bc35e8a170776 0x37e6ab83bf01be 0xeec1df80cf16e5 0x2154149880496e7))) (q (q (w 0x6ac0ae8175073a 0xba417581230662 0x21b416386b316e6 0x37e50b800701be) (w 0x33c26b8db11155 0x225c0bb81231572 0x285c1dd83bf01be 0x1fc1dc40df9aae)) (q (w 0x355c06f805701fa 0x76410b40df800e 0x35560718d9a942f 0x41c6abc075024d) (w 0x333e0838cce9ab7 0x37a6b4c33b0729 0x1af427b40df8c1a 0xef4078810b115e)))) (q (q (q (w 0xd4c1ca4d9b877e 0x30ae35e8c2a9b43 0x230441589a71051 0x1cbc4b74db1800e) (w 0x371e36b83109b8b 0x1b8431587230de9 0x6ec2f04dd38d56 0x6ec0ec8d149bab)) (q (w 0x231c32389f69a2b 0x1c36a854b0aa6 0xefc1de88bb09e2 0x6ec4a049f78d7a) (w 0x13dc57c88c701e2 0x1c1df83bd13fa 0x22dc4fb85f90d7a 0x289c42a494181be))) (q (q (w 0x130435684e693ef 0x13826ebc941115e 0x16c34981270256 0x152c6eb8db71532) (w 0x1b5c26085030a0a 0x250445780070216 0x36de1b883069283 0x21524fbc08713ed)) (q (w 0x17e42ff88bb03b2 0x25046a04dd7800e 0x21542568d929283 0x22cc06f88b70bfe) (w 0x27dc45b4dd99282 0x13046d249f781be 0x37662fb8dd89bb7 0x25044598ddb1299))))) (q (q (q (q (w 0x13826edc0070dae 0x248a6eec5430d5a 0x29bc4a088b313ee 0xc324a0cddb115e) (w 0x1ad417549f783b2 0x1abc1754a6f81d6 0x2dcc2db818b1bb7 0x37c45b83c10776)) (q (w 0x1c4a0886d058e 0x103454840df9bb2 0x1b5c6678125181a 0x10c09249418216) (w 0xa4c46240398072 0x1c1de8d1496e7 0xd4c1428394999f 0x376636b8a6a9a2b))) (q (q (w 0x1c6c22e85611b3d 0x150c3708725121a 0x369e35c8da69b3f 0x5b42cb8411024d) (w 0x369e6d3854301be 0x97c4d386d11b3d 0x231c392895d121a 0x230441585431b4e)) (q (w 0x367e35680df000e 0x289c42a8ccf060d 0x37c00383dd116e 0x34c2667c0070706) (w 0x140c2b9857907ae 0x27f445786d70982 0xefc1de8ccf118e 0x367c45980df000e)))) (q (q (q (w 0x27f436b88ae999f 0x28ec57b88c7140e 0x333c43682c701d6 0x20ac1de8d9f1166) (w 0x1ab400383bf1182 0x367e0758bd6999f 0x215435289a30be1 0x17e42ff830d1176)) (q (w 0xf741ef88b71bae 0x17dc06f80071056 0x17e46a14da7999e 0x1c6d386d51176) (w 0x1c6cd8ccf01be 0xb3413f823c999f 0x7640d3830d060e 0x350e00388c11056))) (q (q (w 0x366e269852b0df9 0x194c12b8d310dce 0x22ac1dd83bf1b62 0xf642df85c1199e) (w 0x1a9c4a045c181be 0x27f406788af0a2e 0xeec1df83bd09ae 0x333c45580df000e)) (q (w 0x4922e0c5c1118e 0xfec20688af19f2 0x333c45580df0776 0x1b542e085eb0ca7) (w 0x20ac00388c30b4a 0xa4c44b45c181be 0x20c0bb81f9100a 0x33c092812300d2))))))) (q (q (q (q (q (q (w 0xee454888af1326 0x194c2f881bb03c2 0x1b5466788ab0776 0x37c41580071186) (w 0x16940c585c11166 0x225c0a3839683f3 0x48c0ae817709a6 0x22bc1a98993019e)) (q (w 0xee41678a910616 0xefc32985f103c2 0x1b5466788ab0776 0x20ac00388c30b4a) (w 0x330445745c181be 0x36c451788c70992 0x16944608a570d56 0x17c40f083b9000e))) (q (q (w 0x20ac46185a50ca6 0x170445981f901be 0x85a0fcc0070daa 0xc346a182cf1b96) (w 0x7e442a81d90bda 0x1b5406f882b1186 0x37c1f085a5000e 0xb1c35982ea83f3)) (q (w 0x51c14983928b83 0x35740ae8175100a 0xc1c69f8353112e 0x178406781bb0246) (w 0x17f46b184d709a6 0xf041dd83bf077a 0x1aec66788ab000e 0x20166678d408ca7)))) (q (q (q (w 0x1acc0d580e105d5 0x28be04381269283 0xee416789411a99 0x22ac00383bb077e) (w 0x22ec3298855199e 0xf8406f4cf983f2 0x34fe0ae81269a63 0x267c1b388970736)) (q (w 0x85c10c8353050a 0x33e40eb8073060e 0x194c42a8d311186 0x230441581f91176) (w 0x18440fcc0df000e 0x194c30188ba99f3 0x7e60fc8cf910aa 0xfec6a08ae11165))) (q (q (w 0x22bc46388bb0216 0x1c35e86b90d76 0x492329cd63199e 0x1d449148bb9b72) (w 0x1abc45d80e10772 0x201445986530072 0x1c16380df03f2 0x21b46678da48073)) (q (w 0x15ac61640398072 0x7e618e839481bf 0xe5a2f2c1bb0bc9 0x18344dd4653863a) (w 0x1702402c4ad0e5e 0x1ec20b49bb8356 0x30b6484830080f7 0x7400b80210fd5))))) (q (q (q (q (w 0x39c3f54ccf91aa 0x10146444cf981c2 0x322636985010a06 0xc041aa80b913e5) (w 0xb9a698c2fd193e 0x25926a0c1ab0592 0xa7410c42998532 0x1b54184496583aa)) (q (w 0x353625b84f69a87 0xfa602184dd07d1 0x10c26aec6cd0bd5 0x305a6b1c4530a1a) (w 0x1b545044c178da6 0x191c36685f29413 0xd7c1b089749b4b 0x36c602281b49b4f))) (q (q (w 0x36e610d8271042d 0x72a6e5c9f505c6 0x375e2ee85e104d6 0x1d1a24cc49915fd) (w 0x4ca57fc0d501ba 0x128400e4ddf8656 0x269c65e4de1892a 0x378e191823c997b)) (q (w 0x379637c86f504be 0x262a6f3c103060d 0x131c652498b8d62 0x377c0a94ca58d9e) (w 0xafc0188cac9bd3 0x134416c82df0576 0x254e2a08952995b 0x1dac07a8b83033d)))) (q (q (q (w 0x37ae3c287810e86 0x3d4180805509ed 0x37be23483f29bdb 0x27661ad855313b1) (w 0x1f3a6f8c169023d 0x26ec41d4df38f26 0x37d62fe85f9102e 0x2c926fbc10b0a09)) (q (w 0x25ea6fcc6b501da 0x184c40b497b8232 0x37f608b830c9bf7 0x1b431487d10e99) (w 0x20ec5c685b7089e 0x2d3c0fe82930c1a 0x5ec005800502fa 0x184c40b821f0302))) (q (q (w 0x26a4419421f8bee 0x2f5c0678535121e 0x281a10fc21f1046 0x14ac27481030d32) (w 0x2b6441985530b1a 0x208c51d81630b7a 0x20bc6cf80eb14de 0xb1c4228179043e)) (q (w 0x30c210fc6130d5e 0x2c045738c2f1596 0xb1c42281790e46 0x87c42586e10d5e) (w 0x329c338421f8c26 0x16d43038627107e 0x5ec0be860d1076 0x1d3635c85f70302)))))) (q (q (q (q (q (w 0x177c617863d1979 0x1d3441f884b0d76 0xa1425686070e5e 0x21140bc817d169e) (w 0x87c41b85f70302 0x39c593421f9bf6 0x1f4636a8ac08e9b 0x2b0608380fd0f95)) (q (w 0x86410b8379133d 0x1f2c0eb8073060e 0x87c42280e101ce 0x1a2c16388ba964f) (w 0x2c924ddcb271376 0x1a2c4dd8ac101ce 0x9446f149bb858e 0x6a403e82e50436))) (q (q (w 0x376a592c84502f2 0x1a440664b27858e 0x68c11e832b140e 0x5e459287cb164e) (w 0xc3c574821f108a 0xb1c081830d03ae 0x39c3e5432b9376 0x75c1958b2581c2)) (q (w 0xb1c4dd8103061a 0x26ee1b788228657 0x2c9e0e8837f060d 0xa4c31e82830ff1) (w 0x208c5a785df050a 0x205c0c0817d17ae 0x20fc6fa86b70656 0x16fc01e42838daa)))) (q (q (q (w 0x12c4057866f0832 0xa4c03483eb0ff2 0x5f45a781fd0bc2 0xf640b818102f6) (w 0x87c01e8bd71045 0x9e41388df50656 0x1a2c17586b704f6 0xa0c36a883f058e)) (q (w 0xf40818ae8807b 0x9e60ef8a9e807b 0x19a141c2c70fa1 0x7f42f0806907d6) (w 0x2b043e5830704fa 0x5ec0be80e101ce 0x17f435d803d0302 0xcac40b8283107e))) (q (q (w 0x9f40ee8b2484fb 0xfec571403d807a 0x9f62ff883b03bb 0x82141c7ad0fbd) (w 0x30341ec84c91422 0x192431585c50b86 0x9f41fd81e10bd6 0x20ec2d286d5108a)) (q (w 0x9f62fe883f0bfe 0x20bc37284b71b35 0x6c41e583dd047a 0x27d431585c50b86) (w 0x21140bc827d1066 0x87c359803d058e 0x20fc2ff883b0b4a 0x9f619588170bfa))))) (q (q (q (q (w 0x16fe25981750165 0x164c25c84470f7d 0x14d40b184d509b2 0xa4c3fc85bf106e) (w 0x177c238836f1046 0x20bc41f86bb0bc2 0x2c9407581e100ba 0x210c4138181019e)) (q (w 0x7f40348b4f050a 0x205c13e817b02fa 0xc3c163830d0656 0xcc435782e88b7f) (w 0x5740b98823072e 0x1fe414989ba8fbf 0xd4c2df811f0fbe 0x1a45a782c7061e))) (q (q (w 0x9f40bd817d03fa 0xeba2dfc32b102e 0xd0c1b787df8e62 0xa1401e884502f2) (w 0x9f41958817169e 0xa4c63e87f8807b 0x17841f5803d1046 0x16fc35b86d5107e)) (q (w 0x1a45a7821f0302 0x9f40bd817d03fa 0xf6081832b102e 0x300210fc94f09e9) (w 0xcb4565427d8b4a 0x49c11e80730462 0x2c943fd82730212 0x5dc17783b70762)))) (q (q (q (w 0x21140bc834b0e66 0x5f44f3432b8d5e 0xf440f85bf82fe 0x1c942b38c52904f) (w 0x5e4413884b0d9e 0xcae1958823108a 0x212a413c6d318f5 0x1a9c175484393ce)) (q (w 0x26ee0788922929f 0x32644dd80691785 0x17dc3098a11902e 0x207c19588330d96) (w 0x1b2c5084a9f807a 0xf440f832b1066 0x5b459281229423 0x26ee07889bb00e6))) (q (q (w 0xf440f86cb1931 0xcac4198a111376 0x27d45928d1c8657 0x21c4b288ad083e) (w 0x5e42fc883f095a 0xcac54f86af108a 0x2b540438dca9377 0x5e431585c515ae)) (q (w 0x20ec0d586af108a 0x26ee54f89bb1423 0x170c32589f51a39 0x22b4315866b164a) (w 0x20fc41d84ad0b4a 0x26ec40b85fd0bfe 0x21140bc8a9f0656 0x210c411432b8d5e)))))))) (q (q (q (q (q (q (q (w 0xcac39987251087 0xf440f817f02fa 0x26ee0d88a568657 0x292254fc16b0761) (w 0x1b2560c6470d9a 0x191414987e70e9e 0x17841f681fd169e 0x140be85fd0bbe)) (q (w 0x88c0c0817b0016 0x16440b287f8800b 0x2e32005c48b0962 0x2c33586270c56) (w 0x178431e84ef0c26 0x2e0c0817d0bbe 0x2c2fb85f91421 0x2d844198005102e))) (q (q (w 0xd4c425832b106e 0xf440f86bf0602 0x31b2002c17f02fa 0xd2c1d78acb0562) (w 0x2e357884502f2 0xd4c00580051045 0x1afc689884b0dc2 0x344a002c03d103e)) (q (w 0x20fc560818186a6 0x207c35f884b000a 0x36541d74005807a 0xd2c42281790016) (w 0xf440f86bf0302 0x2c2df88228017 0x1601e881f000a 0x2ffa005c3310df9)))) (q (q (q (w 0x1c8c42141818b4a 0x207c0bf817d0e62 0x1c72002c005007a 0x1a7c284403d8a96) (w 0x88e366871a82fb 0x72195c5fd0bbd 0x75462a45bf890a 0x5ac03481268ff3)) (q (w 0x28460b58d8a9087 0xd241a1836b154d 0x19346dd4aa799d2 0x5fc06d82da95c7) (w 0xcec16b4b2582f6 0x26c25c6c823169f 0x2c9440d49b18662 0x40c08f4b25800a))) (q (q (w 0x30be043811e97ff 0x206c0bd817f05b5 0x33c53b4c31800a 0x2a7c19d882294ef) (w 0x206c0bd82d70662 0x5fc6898353000a 0x1419d881a98a7 0x5b42b7859898ab)) (q (w 0x31f63278b0a98db 0x5fc62987311719 0x314e002881b02f6 0x1ab42a1851f1611) (w 0x212c0b583748a3f 0x51c09f858d0aa6 0x21140bc8c551046 0x5ec0bf82d705b6))))) (q (q (q (q (w 0x314c40f80051036 0xdd623c859c82f3 0x208c00e81771a2e 0x1f2c6ee833b08ba) (w 0x3a4071869f0dc6 0xcc428f8d0b0df2 0x1ab4002881b108a 0x5e441b82d70a86)) (q (w 0x2c94417817b02fe 0x2e320bcc0051036 0x206c0bd817f0e66 0x163228fc179000a) (w 0x4fc425859d8aa6 0xcec4118727028e 0x147c41b8c3105ae 0x206c0bd817f02f2))) (q (q (w 0x19fc4fe4179800a 0x9e228fcc0b08d2 0x122c2c842798daa 0x5e635e8178903f) (w 0x2522411c5f915f1 0x1fc20d482f8b4a 0x3fc6da483787c2 0x267426385be9097)) (q (w 0x42456685170a02 0x17ac41b884b0f96 0x211436985a507f6 0xc022dfc1791066) (w 0x41441947cb8d7e 0x16fc41d417982f2 0xd4c59f45bf8bfe 0x20de067894a9067)))) (q (q (q (w 0xb6c06781791ac1 0x1440d817b02fe 0x211606d894a9077 0x17dc2fe85bf107d) (w 0x4922dfc83b102e 0x33c5e1806902f2 0x5fc41d881705b6 0x16fc0bd80051036)) (q (w 0x5e61e085a2800b 0x1eda0bdc3c10f69 0x116c1f4417f8782 0xfa63918ac08783) (w 0x220a2d1c0eb19f1 0x17e460c45bf8d6a 0x1ede2fc8c048f6b 0x2cca40bc2b51791))) (q (q (w 0x1ac4684481b8d9a 0x20fe3558c509077 0x260a441c6d71a1d 0x1b5c4bd49498d5e) (w 0x2596304896492f7 0x35024c1c6171ac5 0x18243fc4ac18d66 0x20be302882e8ff3)) (q (w 0x24ba584c5f917a1 0x1c9c4ca492f97ee 0x29f60098a7c932b 0x312a592c0eb1655) (w 0x1b345814b2b8da2 0x2cce3628b809607 0x2a9a5a0c6af1681 0x1cac6354aa78e56)))))) (q (q (q (q (q (w 0x2c3e36a8b0e9703 0x35325c6c6b51b05 0x1b2c6f64bc38d7a 0x30163578c569793) (w 0x30b260cc5fb1359 0x1b0c10f4c2d8d96 0x30c63938cd4843f 0x17ca4ecc6c513b1)) (q (w 0x25022f7c5ef0d2e 0x17ec62045f38596 0x29f603b8a7c9283 0x1d22581c4371605) (w 0xe0458747498892 0x31063678dbe961f 0x312e20d804318ed 0x31462fe85ff11dd))) (q (q (w 0x314e40785f91021 0x10c262ac1931295 0x16da62bc52d0a66 0x3162635c5a10326) (w 0x17e46354c598042 0x2e45e589f298d7 0xb6c16b82650626 0xaec500830103f6)) (q (w 0x27ce00281c30d92 0x27cc0fd824305ad 0xb6a4f9c1c30576 0x1c15d89f3004a) (w 0x17ec4f9c1fd05e2 0x32660c985a10386 0xb6a653c17b0d11 0x146784cd58336)))) (q (q (q (w 0x33c639289ee99d3 0x33e631982af0ce9 0x13e2687c1c30601 0x1b445d9445d88ba) (w 0xc4c18a82fc9767 0x28e651c85de9a27 0x88a68ec26704ca 0x3042111c6e10e4e)) (q (w 0x1b443544c1191e6 0xd3c27c4d418dc2 0x15146084d4d8c66 0x379458a4d638a7a) (w 0x15844f7864f04be 0x257437a86311822 0x20f447980df1ac6 0x75c10b4d638dc2))) (q (q (w 0x3fc3f74d8380e6 0x17fc4334d8b8212 0x6400980ee9b2b 0x1e443e2855a9b3f) (w 0x36ee46388fd1b6b 0x36fe07982c30601 0x6826e5c2410341 0x39c66e4ddb8ece)) (q (w 0x3fc070812299bb 0x1ad46798a6e9bc7 0x5842c94cf381d6 0x37e435389189bdb) (w 0x1ae435f88949beb 0x270e07589c29bf7 0x37fe35e86bf1111 0x4a2700c6550e41))))) (q (q (q (q (w 0x8621d4c3a90416 0x3ac1d48e03810e 0x38161a582e48753 0x8146af4e0781d6) (w 0x33aa102ce0701d6 0xb2c27383c302d6 0x3ac35a82e90d4e 0x37d670381831bea)) (q (w 0x37d41d4820f1abd 0x8160758e07040a 0x18a2107c6211515 0x1a0c2db85b30492) (w 0x5c01080228753 0x1662545c813003a 0xddc54a437586ea 0xbf402880f8952b))) (q (q (w 0x16c2804df585fe 0xfec5474e0780ae 0xf7c03d4e098da6 0x4c0388c8a80f7) (w 0x1b6c2ab870a9917 0x383637f870c9c17 0x165a707c7b307e5 0x15644ba4b899712)) (q (w 0x5a708c0050aae 0x2eca709c4a9093a 0x11242c64e158e4a 0x1418144498b22) (w 0x2a6e0028a9a8607 0x266a458c0051161 0x1458e499b800a 0x1cde0028736963b)))) (q (q (q (w 0x1cea008c0050021 0x144f8473b800a 0x1d1e002874693e3 0x1d0a39ec0050e79) (w 0x143c24743800a 0x1e1e00287868f0b 0x1d023c0c0050f01 0x143be4741800a)) (q (w 0x8ae002822a8efb 0x311a5e9c00517a5 0x144ba4c47800a 0x30ee0028c3a92eb) (w 0x2fe23c4c0050f11 0x145d54bf9800a 0x2ea60028ba89757 0x369a698c0051a61))) (q (q (w 0x146564da7800a 0x2bfe0028afe995b 0x28fa002c0051bd5 0x75c10c467b8cf6) (w 0x65c54d4a3f80e6 0x1d0c3bc81cc9bd7 0x22342fc888e9c2f 0x60630181809c33)) (q (w 0x25d270dc7430f09 0x387e3df8e1d8522 0x842710c5910892 0x6ec1084e238102) (w 0x96c127866e9c4b 0x389e39b874a84b7 0x38a60cf87430ed9 0x38ae3c087750395))))))) (q (q (q (q (q (q (w 0x37ca716c5590ced 0x2f4e3448bd30a22 0x1fda6f9c5530ced 0x23ac0108017003a) (w 0x18c4251866a9c5f 0x38ce3a384309c63 0xe5c1ce83551875 0x38de309866c9c6b)) (q (w 0x132436b81110a05 0x38ee31586749c73 0x116c22e4e3d895a 0x13e4371854888bb) (w 0x64c16d4e3f8dee 0x31f663e8cda9c83 0x23ea4e9c6a113a5 0x28ca721c6b90d76))) (q (q (w 0x14940994a33830a 0x42c1854e458196 0x392635386991c8f 0x38a26ecc10b1bb1) (w 0x392e16b82d9005a 0xb5a4b0c73b12c1 0x15343dc4e4d832e 0x1b0c4dc4e4f8aa2)) (q (w 0x394e13386429ca3 0xc1c54281d1141d 0x27de36a89f6941f 0x39561ef80e909c5) (w 0xf7c2718035082d 0x39660ec85f49caf 0x396e697890f11c1 0x397631186210c16)))) (q (q (q (w 0x397443281931449 0x17fc15888649cbb 0x398629584f89cbf 0x187c31084ad0cd5) (w 0x189435586f69cc7 0xdc447f4e658c3e 0x398630f8e609ccf 0x397447986031cb5)) (q (w 0x188c31080db1cc2 0x35fa72dc39f074a 0x188c30f86b10c06 0x189435686f69aff) (w 0xe7c72d88d50c3e 0x35fc4794e5b874a 0x224a730ce5f1cbb 0x1b545984e6986de))) (q (q (w 0x39ae30085ec9663 0x188c310820d0859 0x17b403285ea885b 0x49a736c6230c42) (w 0x49a737c05b00c6 0x17d41048059060a 0x39b431186211cde 0x1aa4062879e860b)) (q (w 0x188c31289dd05d2 0x39c6357887c9cdf 0xe8c1828e6f1cb6 0xc1672d887d073e) (w 0x396e3dc87ad07e5 0xc14739c68b0ded 0xe7c1d2861f0c4a 0xe7c34986f6860b))))) (q (q (q (q (w 0xc1430f83a50c4a 0x1a2c34d89dc860b 0x189435786f69ceb 0x70c17e4e778c3e) (w 0xe7c1d28e769cf3 0x39f60e181fe9cf7 0x1aec73cc2bb1cf1 0x39a61a98e691cff)) (q (w 0x3c4083890b1125 0x39a44328073024e 0x23e435d83a306a6 0x39a673d887d060a) (w 0x28ba740c4b71425 0x23547408c4501fe 0x13e437b86ad0a56 0x110421e84370c4a))) (q (q (w 0xe7c1d283a30c3e 0x39a43cf8e7b10fa 0x49c0608128873f 0xdbc73c88929cd3) (w 0xd4c35d839f10ca 0x39ec43e830511f2 0x3f4083879e873f 0x2ae40788d669d07)) (q (w 0x21f415d839f0746 0xdbc44986c91cf6 0x38ca182c30511f2 0x1ac42e1439f81ea) (w 0x359e311861f07ba 0x10f4717816116a1 0x359c46a8441086e 0x1884335848b1cc6)))) (q (q (q (w 0x10f415a8a8b0c3e 0x398e30684370882 0x398a73dcb391125 0x18342e14e638e62) (w 0x3a1e18488929d0b 0x39a409381090f3d 0x398e73188f29d13 0x188c30f83dd0b95)) (q (w 0xd2c1734e8b8d62 0x7ec0c5819310fa 0xfac4114e8d850a 0x3a46071879e9d1f) (w 0x3a4e08981e70611 0x340e1848d030615 0x3a4e1638e93061d 0x39a465c81010f3d))) (q (q (w 0x39f4034816b024e 0x224c73182850bf6 0xd2c73a4e9590ca 0x39d40db8be29ceb) (w 0x8dc1198e951d26 0x398c2d485cf060a 0x7ec0dd8de69ceb 0x64c2fd8305050a)) (q (w 0x39d443e88651cc6 0x39d443e81931cf6 0x219473185fb050a 0x246c1854e638562) (w 0x39d636687189237 0x2d1a707c7471c1d 0xfac5224b478da6 0xd2c73b4a458622)))))) (q (q (q (q (q (w 0x23cc34585c49cef 0x6ec0c581930bda 0x187c31081ff0402 0x36c42e14e7b8c46) (w 0x187c1198db18b8a 0x154c2794e958c46 0x252c06781289d2f 0x1a4158886503de)) (q (w 0x5ac74a8c111d1a 0x19e434586d51126 0x188c73d82d10bda 0x188421b843d0882) (w 0x398c47c82b110ca 0x3f41854e7b850a 0xf84736879f03c6 0x17142e3868b0d26))) (q (q (w 0x7ec0c5819311e6 0x8dc1428e7b0376 0xac443283050c3e 0x39ee3118e6311f2) (w 0xfac0f18abb1785 0x1a4c2f685eb1cda 0x23cc46a8e950d16 0x238473d8e5f1cc2)) (q (w 0xc1411b82b11a5e 0x188c73188f905a2 0x35446a4abb8c42 0x398c30388f89cbf) (w 0x1c1c3444abb9576 0x39ee0678a829cc3 0x265e3cf8e83132d 0x336a741c0f309e9)))) (q (q (q (w 0x40c1874cdb8d9a 0x23e41828e8d8daa 0x3a6655d887d1cc6 0x3a6e07080e70f3d) (w 0x341a74ec3ff14da 0x3a7e00c806300be 0x3a8607080fb0245 0x64030805d1a0d)) (q (w 0x32e475083c49d47 0x4ca750c16b1092 0x2aec43e4ea581c2 0x152c74f4ea19d42) (w 0x8ec74c88931432 0x23841f583050882 0x398c47c8ea1080a 0x2aec4e1887c860b))) (q (q (w 0x2354750806300b6 0x1846664305860a 0x17d42f5820903c6 0x23e431182370c42) (w 0x3ac74c83051cc6 0x32aa182cabb10fa 0x1ad407583050d36 0x1bf2182cabb10fa)) (q (w 0x1ccc4e1c6af0a92 0x110421b86251cee 0x21f41828ccd8c3e 0x2aec43e834b1576) (w 0x2a960308aa4860b 0x2aee07f80e30249 0x19aa731c10b024d 0x188430f84b30e5e))))) (q (q (q (q (w 0x8cc18284b3856e 0x15fc7514e99846e 0x1b54369838703c6 0x18842f585ef1aba) (w 0x188c220843d0476 0x3a8618282371d32 0x8ec1c384411d3d 0x30c1e24ea3846e)) (q (w 0x5546b78ea78086 0x20c20f8e9701e2 0x15fc75184b102d2 0x110421e884909da) (w 0x8cc15b8e9911d6 0xe1c47f8ea107d6 0x3a5e18282370476 0x238436984051ba1))) (q (q (w 0x188c11b86211d2e 0x40c5324dd19d42 0xc1411982b70106 0xfa2532cdd1046e) (w 0x58c1cd8dd186a6 0xa1474c88eb14ca 0x33ca532c305114e 0x181c5324e97858e)) (q (w 0x14c429c87b894cb 0x58c4534e998e7a 0x255c2e24ea1860a 0x187c11d823711e6) (w 0x188459849578c46 0x58c1cd4b318c46 0x2cc44d088929d53 0x23ac142860711fe)))) (q (q (q (w 0x26865328305114e 0x3aa2755c67b05f9 0x1b343908ead86a6 0x188431288eb1342) (w 0x268618288a7050a 0x268431086cd19e1 0xb9452681549d5f 0xbec198815d01e2)) (q (w 0xe1c1ad8da30736 0x6ec1018eaf11fe 0xa14220823b046e 0xc1445382f114ca) (w 0xe6c0ae8e9c949b 0x17bc36688ff06b6 0x188c3108a4d0bda 0xc144538a65050a))) (q (q (w 0x229c1428d68949b 0x1b343904e9d860a 0x18941a9835b11fe 0x3a7443e4eaf8c42) (w 0xc144538eaf149a 0x33c475183c4949b 0x21f417280e701c2 0x188421685f50676)) (q (w 0xbc44d086231092 0x29341ca83310412 0x229c757828514ca 0xcec43e442d860a) (w 0x1a2c34d82e71343 0xe54198842d041a 0x3abc5328285149a 0x3772216c305114e)))))))))) (q (q (q (q (q (w 0x26f42814a4d8982 0x3ac619d89c89d47 0x10b444986071661 0xd6c4c7442d94ca) (w 0x29924c7c6cd11fe 0xd6c7554eb38c12 0x1b5472c4eb591fe 0x17ba72cc6230c42)) (q (w 0x3ad2759c6211d66 0x8242f58d5d0d6e 0x39644498eb30376 0xc1445386230c42) (w 0x1ade216854b14ca 0x49472cc0e91d21 0x30b450c80f111aa 0x81c47083eb0a96))) (q (q (w 0x10b41fd83ff0376 0x1adc3038b311126 0x263c2f64e9194ca 0x238444986cb1d22) (w 0xfac30383fb1662 0x2994216854b0d6e 0xc1445386230c42 0x1ade0818922885b)) (q (w 0xce4726498f810e 0xacc0af881294cb 0x229c142835b0736 0xacc4094b31860a) (w 0x229c1428b549c9b 0x379a726ce4d060a 0x2cc44498e4d06a6 0x3ac57788d49c9b)))) (q (q (q (w 0x187c31282e9019e 0x2b1c2744aef8662 0x40407d879e958f 0x3ac6fc820b023e) (w 0x1c8c38e4e9194de 0x1884567854b1d67 0x5741a98e9111aa 0x229c1428aef073a)) (q (w 0x1b3c470869b060a 0x3a463458e4d11fe 0x3a4475ac0f1145d 0xa14577839d02ba) (w 0x23fc36788e10d36 0x1a2c18288a71c9a 0x3ade57783949d23 0x238434d82851d22))) (q (q (w 0x1a2c72688ff0d9e 0x1eea748c305114e 0x12fc27a86890a2a 0x230418081c90e7a) (w 0x8ac3c085a10d76 0xbe4698422b8c2a 0x65c0cd822b01ea 0xe5416b82d906aa)) (q (w 0x1aec14288c10c2a 0x10b447c82bb193e 0xcec115c305114e 0x2d3a3ddc305114e) (w 0x1eec47985c50316 0x224c748887d0576 0x23fc36786d111c2 0x188c30f868b1c9a))))) (q (q (q (q (w 0x3a1a698c305114e 0x62c16b82b90576 0x3a1e35585c49c9b 0xcec1ca83531c9a) (w 0x34c414286230c3e 0x229a726c305114e 0x23fa748c3050676 0x224c75cc35b16ce)) (q (w 0xd4c31086251bce 0x34c41428e91072a 0x224a75dc305114e 0x229c1ad8ebd9bce) (w 0x3af275fc353060a 0xd4c75f8e910456 0x23cc75d88e11d3a 0x6a43cf422b9c9a))) (q (q (w 0x3a760b1839c9c9b 0x23ac18288a7050a 0x188431287210ade 0x229c1428da11a62) (w 0x34544534da1860a 0xb1c1844d15860a 0x23fc68a8da31126 0xc1445382851b42)) (q (w 0x3456115887d1a62 0x255e47986b312ad 0x208c6d0c4ef05f5 0x2a6426d841a9d77) (w 0x39bc354820b14e6 0xb1c5d68a2d061a 0x85a105c6230c4a 0x164447544db8316)))) (q (q (w 0x23fc390854b0ade 0x18941a9835b071a 0xb8410b4a738c42 0xbfc0ae80f1023e) (w 0xc1445382850736 0x82c4498aef0572 0x10b447c86bb0662 0x21f44708d151ce2)) (w 0x170cd310456 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,1491011),(5,1126034063100706877),(6,35738289143825),(7,4353872999243007352887),(8,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(25,62871669684270893737582734),(28,67),(30,1153061708312854623),(61,959381083127947397),(68,125908377288852),(111,1153061708850012367),(114,9002970490152766840979),(138,14899929223),(149,121506840191070),(164,9076870068535266394319),(166,14430101639),(173,127557107744904),(183,9445786914167115235473),(188,222108194734179),(189,224307217989731),(190,9261373532570748764310),(191,216060880781411),(192,1108016365720871127),(206,10773389459995748507652),(207,10773348923201055662084),(208,10773348927599370608644),(218,810742502202318980),(219,1026915284316102788),(220,1026919682631049348),(229,10846928735012546469894),(230,10847144907794660253702),(231,10847144912193109417990),(238,127008962699430),(241,819750800968704134),(242,1035927981531660455),(243,1035923583082487942),(244,1035927981531652230),(252,553978492321488944),(258,117110941851817),(261,334878395271015613702923295315980845392038),(263,9408915964908889538722),(271,572017632124526614),(273,1148544913472233662),(277,8671014647075161030709),(280,9003038032051945513128),(297,66800826099900788803485832),(298,633899053223178314908073050274),(301,1071984268623061157),(316,8781695141208258961583),(318,140203236565207),(320,46733271162933),(321,3006791),(332,8633945523490613698722),(335,436895898266763281),(341,1053948428160475298),(354,14905230450026009223186),(368,581901944057670071296327745598),(370,103366241058964),(375,9445602259984048193684),(381,34088551759894),(385,2576168112700570624422407651729452),(386,15772164273),(387,104465886920854),(391,1107989974220185750),(399,155039394127890),(405,4353927053985890770982),(417,8633945525140149616802),(420,1153027619627049120),(436,1053948428495978658),(437,9408893426020367302818),(442,1153045214430617760),(445,9408893446910551335048),(463,17614096576439607659654618920056406020),(468,13429698115552707969092),(469,9445602261084499468448),(476,80273342496835),(480,125359158239381),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(487,414377900129812485),(489,1459212464192790532),(490,1459221259950268420),(500,17114652862),(504,1468220762757849094),(505,1468229558850871302),(513,122060220784775),(515,1035945575865442438),(531,1053968221987332231),(534,15772475569),(536,15053020595190753755202),(538,923326993851793540),(540,932334193106534532),(543,986377388634980484),(545,119860593524899),(548,53332622811168),(558,140751247286460),(559,108313439215748),(561,756685010942066728),(588,1071978770998018193),(594,112713230590085),(601,581901944463565999310932115624),(614,981902380739747986),(621,1044928033423687717),(625,120960574849172),(629,1153051261744619668),(633,51682885550102),(636,140753327849660),(637,69521167678161807717236870),(640,122060220711062),(643,123709488226454),(649,52232909922324),(651,127008023134358),(654,74357940935342691024781490),(655,38387748641262869798314016),(659,16845594770),(686,311992929939422362203222278210),(711,1004356049392238624),(718,572010485164728352),(721,99515802632276),(723,15436906723),(734,1049447026616762533),(735,120960709206197),(736,1031424932129833108),(739,1062977070777794724),(742,1416241616446957777358985134688689933623803908),(754,6161744005855072501830),(755,633902378359536635932738773170),(759,1071984270166769830),(761,125906229469331),(788,200118431744044),(791,9003056068993060610221),(801,1648378493358686254),(802,1648386740299874350),(809,553978492321488928),(811,1144045712428351662),(817,120960709206164),(827,69826371108926),(828,1071984270166614182),(829,69825297104947),(859,15100993672),(879,1751969532534800442),(885,74357940935341591244529842),(893,1153061708313116883),(895,67624126308374),(904,572008834085085206),(905,77078097870502242115002530),(910,1153061708313116862),(911,113260906021007),(923,1751936540138848260),(924,869298094457880736),(925,1769950938648330244),(926,1787965337157812228),(927,1153027620096827559),(928,1751958533056086060),(929,1823994134176776196),(930,3318039),(931,1842008532686258180),(932,468429892288651341),(934,100617462030469),(935,3350793),(938,8301967182757513920662),(940,3252503),(942,16442359860),(943,3350807),(948,3219749),(949,3252517),(951,3350821),(952,3186983),(954,3252519),(955,3285287),(957,3350823),(958,1769972931565568044),(959,14646976032994075500562),(960,1783483730447679532),(961,14757656497436332810258),(962,1819512527466643500),(963,1842030525603495980),(964,32038895664264827462058000),(967,14352044320389790793794),(968,14499618272979467206722),(969,14942340130748496445506),(971,3187007),(974,3350847),(975,129202415255684),(977,3252549),(978,3318085),(980,3187015),(982,3252551),(983,3285319),(984,3318087),(986,60480052568102),(987,56631627014151),(988,14610298737421724516418),(989,71030922617270641420066869),(990,1837537925454839866),(991,32039854998555396720312336),(992,3318097),(996,1153061707440578750),(997,30239925518358),(998,1769983931044282426),(999,1819523526945357882),(1000,127005875388591),(1002,3285359),(1007,106115624304816),(1008,80273342496875),(1009,756685010740740136),(1012,1026900988382969956),(1013,954843394345042004),(1014,864771401797632064),(1015,1143994578694602878),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,1108012515215138985),(1021,140749636509869),(1026,15973785825),(1027,810728206269186100),(1035,140200686092433),(1037,1148544913740587177),(1039,114905475432480),(1041,56631627399206),(1043,574474002033395896488501248134),(1044,8634116662475879710870),(1046,77077655108089535645630624),(1047,1040457422433869993),(1049,1153061708849987647),(1051,81917307691044),(1053,125908847075538),(1055,140752857825467),(1057,12953239561),(1058,46732935602212),(1061,15503909011),(1067,8486470663287281696936),(1079,3984965149811403989012),(1089,968391031162069127),(1090,3984965149812410720297),(1100,3837377668281373466665),(1110,15503990919),(1112,2150098844208105591415721020260358),(1114,125908377272456),(1116,73752887527039391577047177),(1117,9003038028203050582164),(1118,15369773189),(1121,887309742778802308),(1122,35737685065760),(1124,8560329705973257527465),(1152,463924093772251215),(1153,463922444504834070),(1154,69825297276990),(1155,8523332619641111781512),(1156,51682885394454),(1157,531458844581601302),(1158,1153061708178882773),(1159,50583374045204),(1160,1148539965200285846),(1161,17114521810),(1162,10134519894),(1163,1098995421160833157),(1164,117112082702469),(1165,9076779973449752993942),(1166,130304208306228),(1167,130306355789908),(1168,1153057310669373660),(1169,15100723336),(1170,12953239688),(1171,4353927054535982620742),(1172,1148552060163596476),(1173,120960574963893),(1174,77379369779402712726274088),(1175,8117432152836601970752),(1176,77380661348783180349800610),(1177,32039854985043496312889349),(1178,140204108906684),(1179,140202498072757),(1180,140202833838273),(1181,1148541614803034285),(1182,9261364533069014925476),(1183,82472499675200),(1184,495452590638030889),(1185,140200014921878),(1186,1099005867797004484),(1187,9003074083391570215081),(1188,1126023616666280117),(1189,30240126828564),(1190,135255031472338),(1191,1098994319703179412),(1192,53332018757652),(1193,1099002018432434381),(1194,1153061708715884732),(1195,1058473467928977508),(1196,15101255815),(1197,463926292258414633),(1198,1148552060499361980),(1199,1026943867390058592),(1200,2435213424755130548228),(1201,1765458334472880134),(1202,127005338443912),(1203,120960574922900),(1204,1153027620096778400),(1205,140752589652128),(1206,756686656652083240),(1207,140752858087612),(1208,1143996227424780340),(1209,69827176415294),(1210,262470492037476332793191841836),(1211,9408915966558156980386),(1212,1148549309572554914),(1213,968374537145360519),(1214,1153027620231151785),(1215,968383332164452484),(1216,9445881513402212679855),(1217,15053034108739421585474),(1218,1153058958325850293),(1219,140754602696880),(1220,1108020212937572502),(1221,125908847091925),(1222,1148522370866495638),(1223,15100993705),(1224,855784545856962695),(1225,47834460618772),(1226,77077654945953351655039141),(1227,9076856534643418120324),(1228,77379702055028306273009833),(1229,2150190453584585897409895756611588),(1230,127557107761288),(1231,1053947328648847525),(1232,129204696391741),(1233,69822808711137822655037572),(1234,855784546259771542),(1235,9408893424920318804130),(1236,118210453495989),(1237,810736450055700532),(1238,468430992873914404),(1239,127554691555464),(1240,140752253198397),(1241,87970997665813),(1242,9408852891972372971662),(1243,123709488152726),(1244,572022030372397118),(1245,1044961022799421613),(1246,116010759012502),(1247,56631627382820),(1248,999920078253867162),(1249,619041354531170646873439961269),(1250,11342733448),(1251,1044930232648515720),(1252,382843355748802580),(1253,140754602959056),(1254,127005405552775),(1255,1144045712428294318),(1256,77379886544987041975279776),(1257,140753327849651),(1258,1153027620230996128),(1259,1153049061915730089),(1260,4685909891719199383574),(1261,968374537145335958),(1262,1098981675319574661),(1263,1143997327339405366),(1264,106114214838408),(1265,87970997764241),(1266,88515048603696),(1267,571992890495352870),(1268,1044961022799683748),(1269,45633759518740),(1270,743151116342337574),(1271,1153061708850118878),(1272,262468981064678267941168398340),(1273,2150192940648704088677855290245156),(1274,1053946228801650850),(1275,1040432131183288470),(1276,32989040255012),(1277,262473514794756239832709087236),(1278,572010484829143110),(1279,9003056068993060806852),(1280,531458844581601318),(1281,571992890495377446),(1282,628940642424331266672850813070),(1283,609140252437304072374580330644),(1284,75566866777478066511241399),(1285,604186074354943536038968729682),(1286,3837377660034230853670),(1287,631420149206578397316054794390),(1288,8633945524590058242210),(1289,50583239802933),(1290,53332018872373),(1291,8560329682331811217544),(1292,423386199433461815),(1293,9445602264932790042685),(1294,77380034150470326601253037),(1295,1153052362061512877),(1296,1148555905367113890),(1297,114905475416096),(1298,414377898519330836),(1299,55529833930793),(1300,9445858999802458243245),(1301,81919790981188),(1302,1098981675453816996),(1303,11342708886),(1304,129204898652212),(1305,8634116660276118233255),(1306,860257356004376686),(1307,67623992074260),(1308,35667370430758767011749926),(1309,1098977826827509908),(1310,9003056068993060544676),(1311,1044935730676441223),(1312,53332018872340),(1313,53332622876704),(1314,609126650398519927660924878935),(1315,1148553160883396798),(1316,1153061708850118846),(1317,531454996156563478),(1318,123709488275652),(1319,8560320698775009263749),(1320,1107989974219931699),(1321,9371909852130196578344),(1322,75566940623001156706558099),(1323,1044961022799356068),(1324,53332153114644),(1325,7674566190327676371077),(1326,53332153114677),(1327,87970863448087),(1328,936841641964216462),(1329,1108007568822427798),(1330,454899300049502253),(1331,1228945),(1332,135254628819094),(1333,1108007568553975958),(1334,11342708884),(1335,117110136520868),(1336,292766963879641105),(1337,74357608236338046279589943),(1338,1013430876867526816),(1339,120960573808661),(1340,1098996520874180756),(1341,486445941139071012),(1342,1040456870329131143),(1343,1153052362061488304),(1344,134153036538019),(1345,32989040254996),(1346,77077654900915705845399702),(1347,7674638264415596716168),(1348,123708347285640),(1349,981897982155816976),(1350,9076811512392852299974),(1351,1108009218089869510),(1352,118210789040275),(1353,1098981675319574549),(1354,9445881521099733999809),(1355,4353927054535982620710),(1356,1107994922022486151),(1357,314470321470415540720478142508),(1358,35667149065317487313469462),(1359,140750441922748),(1360,46734747664437),(1361,69521019978091384634785926),(1362,11208491143),(1363,9408893426019696132256),(1364,1153045214430601376),(1365,140752589529248),(1366,1153058959935774781),(1367,9445786914167584997536),(1368,140752589545632),(1369,14429905059),(1370,1153045214095073440),(1371,74357424264358147099336872),(1372,10738647173),(1373,118211795378312),(1374,9445579741980743319620),(1375,77379886400860857709117600),(1376,1031427681311695017),(1377,114362497957957),(1378,1148524020133937318),(1379,4949452701291341344343972727504932),(1380,103366240837765),(1381,140754267447484),(1382,9076843046387410083975),(1383,51682885672982),(1384,117112082825397),(1385,636364051456599911014700556424),(1386,124807187701924),(1387,124806717800596),(1388,118211795779765),(1389,9408911461862038323366),(1390,1013430327111630998),(1391,9445795929613512597664),(1392,1148541614467629206),(1393,1153061707910340784),(1394,1040432131183132807),(1395,1153061704621768879),(1396,1107986125795221654),(1397,75868729081302725938135190),(1398,1040435979809628310),(1399,9003069553400441659453),(1400,1044962121102721159),(1401,999899734335553686),(1402,9445602261084432236694),(1403,77077654900917355112841366),(1404,468430992873930790),(1405,1099008066215968891),(1406,1148524020133961878),(1407,15089819494550180372486),(1408,77380661348760087988445346),(1409,1148544912331382946),(1410,959359089606967336),(1411,77379886544978794094362786),(1412,59380540940324),(1413,1053948428361777314),(1414,123708347064456),(1415,9445881510650816422063),(1416,9076870068535266418886),(1417,106115154362518),(1418,77380661402821425928437922),(1419,17114259637),(1420,9445795941160196800676),(1421,633902378211967181993612247202),(1422,17282012711237326575327518455906025508),(1423,9445881513402213130416),(1424,9445881513402145570985),(1425,8560113498003617153156),(1426,8117526758669507674244),(1427,100617059377302),(1428,63777589254200074196631684),(1429,9408893441962749108386),(1430,4949452701291341344346171952111714),(1431,824251100920053800),(1432,1058443230553563191),(1433,69822679752751),(1434,454896551270432809),(1435,9003002017000365129797),(1436,3837386668332997222436),(1437,633896030687146748411787886752),(1438,743151119899574340),(1439,1153061708849987774),(1440,9445759907413227905192),(1441,752191854459879465),(1442,869298093987987519),(1443,1071983720075550886),(1444,4685896383670841393178),(1445,1130538760830238870),(1446,3837377684773309620260),(1447,35737685082148),(1448,53332018855968),(1449,531458844581347347),(1450,35738289045521),(1451,53332421550148),(1452,69825498669088),(1453,572010485097603104),(1454,5963285945831363328468749115490310),(1455,17114521790),(1456,140754602877118),(1457,1153061707239317694),(1458,106115690905654),(1459,9408965512754617835710),(1460,1153055659790926011),(1461,7674777876553801015436),(1462,17114521793),(1463,1026918033095172228),(1464,35737349496864),(1465,292763115588943889),(1466,35667149065325183895003177),(1467,1013431976714690720),(1468,8560284662830829052040),(1469,9445858999802458120380),(1470,14295908557),(1471,981897982156210240),(1472,9408893426020367376546),(1473,4353679326865501896711),(1474,1144034165945630846),(1475,1148553159809441982),(1476,68010268644528307246350356),(1477,1148524020469465248),(1478,141301539963061),(1479,1098999269653364757),(1480,17114521813),(1481,118211393142934),(1482,572024230804594735),(1483,81917978796085),(1484,1148552061237338300),(1485,69826908086334),(1486,4021795574921199894572),(1487,13466600604851732316226),(1488,4021795574921199894577),(1489,906210496653208160525018054702),(1490,572022027821965350),(1491,127008492937429),(1492,4021732513529488326700),(1493,3099395315889445421062),(1494,1098981675453816980),(1495,140204243271902),(1496,140204243214558),(1497,140754602934455),(1498,58830852235300),(1499,140202632470718),(1500,131404324577447),(1501,4353900032386247581734),(1502,30239858483222),(1503,4501537032622733500475),(1504,4353679326866038972454),(1505,47834460635158),(1506,1824002384541089808),(1507,1071986469190107312),(1508,391858251249369095),(1509,4353900032388126400519),(1510,4353900032388327940143),(1511,9002880402216092729492),(1512,486445941273698340),(1513,772466060362903636797883268888490312400651079656644067332),(1514,35667149065323536439697440),(1515,106115154485396),(1516,9445701345220747591734),(1517,860252403705200678),(1518,11732696752056584101934),(1519,9445881511203122577584),(1520,486445941273698372),(1521,106115154485412),(1522,468429892825489444),(1523,17247526976),(1524,9076766462650871070886),(1525,968378385771675814),(1526,9445723861023552995476),(1527,69826908086366),(1528,572022031244877918),(1529,69825297129531),(1530,990891432280416320),(1531,17248010304),(1532,3431436709216217350150),(1533,3837377684776262672452),(1534,1071986469189845137),(1535,100616052572296),(1536,140203236540631),(1537,4353900032388327727111),(1538,77380476881317701491212450),(1539,35738289135648),(1540,4686022498754260246607),(1541,4686022498754461556768),(1542,108312969494662),(1543,3837107435808439205893),(1544,1026940575633997924),(1545,414377900465856589),(1546,1153061709118496990),(1547,127008023158934),(1548,463926291520102436),(1549,968378385771700374),(1550,743153319124181060),(1551,3837386693623241170985),(1552,869294795519344656),(1553,9445795929612170174575),(1554,1144020420103487504),(1555,58830852235332),(1556,572022031244574779),(1557,5839020054),(1558,423386197419933718),(1559,92919471194260),(1560,77078097897523839879332002),(1561,604179122219522228625630871684),(1562,140202498031797),(1563,9076653868811560337447),(1564,70730204196258027511496836),(1565,14905446628855839596585),(1566,571992890025566240),(1567,9076843046387410460847),(1568,9408893441964896592034),(1569,17114243245),(1570,981902380337037398),(1571,21103644601263457654040081686669410348),(1572,118211594346631),(1573,8560316187477793742984),(1574,50583642480708),(1575,127008023117960),(1576,126459138875433),(1577,1035953268285317136),(1578,454893802491289620),(1579,123314344747336099095494722),(1580,8634058124478226407589),(1581,122408425186410819356295234),(1582,572024230267830327),(1583,1004420928631717972),(1584,131400163115070),(1585,127557241962632),(1586,1004420928095387712),(1587,3837386691973973729321),(1588,121502545199136),(1589,463926291520200745),(1590,140754602959068),(1591,118211795656837),(1592,1044949476517675141),(1593,127008492937366),(1594,135254360342735),(1595,8560316187477793636484),(1596,4990076940713688697035309785858180),(1597,609136625549358428175966994566),(1598,77078097852465303415922850),(1599,127557309087877),(1600,8560316187478465282246),(1601,936857587298787463),(1602,8191322751502737924134),(1603,122060220588167),(1604,8523395679379461947524),(1605,68916594074382001775976583),(1606,140754602860749),(1607,936844940499099788),(1608,1153061709118619823),(1609,9002961470857877422228),(1610,604181540181999570305777287332),(1611,127557308579911),(1612,3911173669917072728105),(1613,9003074085041039106244),(1614,1468220762757849127),(1615,463906499438460975),(1616,4353895502396998729735),(1617,4353900032388126875727),(1618,140202431144134),(1619,123314935137726998784917554),(1620,959375034069352613),(1621,1098984424098644116),(1622,230282539526695494737429979142),(1623,53332622876737),(1624,571992890830938144),(1625,515044718053547161498277707908),(1626,67102983767830900373586054),(1627,6678478047391253561384),(1628,12148015237),(1629,8301904127414055993492),(1630,77380661366799225509478562),(1631,1126034063100747996),(1632,69825498636355),(1633,123709353918612),(1634,140754267447516),(1635,1053948427959025824),(1636,9408893446911222489250),(1637,9445777926760882086064),(1638,1058462473618161845),(1639,981901280825409620),(1640,7932856639454627004456),(1641,1108007568553951415),(1642,454892702778163205),(1643,855784546259615879),(1644,9408893426019830349984),(1645,1148548762366910654),(1646,99516540919941),(1647,88517196365909),(1648,950348591616041092),(1649,1187975),(1650,756687759519809576),(1651,9003042531802678108308),(1652,30225949706249592599789572),(1653,10738630791),(1654,51682885648406),(1655,83019436843093),(1656,1148553160883445982),(1657,8412674663849934520452),(1658,81919790997589),(1659,1468234508263809030),(1660,1153049061915730065),(1661,572022030170832955),(1662,959370086871089300),(1663,9003074085041173471396),(1664,1108003720128938134),(1665,74357424264358147099312296),(1666,35738289086496),(1667,67103426624814250410000526),(1668,1099004217925476562),(1669,1153051262080164028),(1670,1153051262550024368),(1671,4353895502396998885398),(1672,140752589668512),(1673,531458295094239270),(1674,8671014647075161030716),(1675,123709958095041),(1676,34088551882774),(1677,1098999269653364869),(1678,35667149065299893718212646),(1679,1153061708313141438),(1680,4501537032622733451317),(1681,604184865318429929681886445700),(1682,53332622934081),(1683,572010484829167681),(1684,1153061707239112879),(1685,77380661294717441678770326),(1686,70126147096801536703266948),(1687,1071984270166999255),(1688,9113750045880179040422),(1689,9445795942808658780335),(1690,5704802357),(1691,123709958095008),(1692,47834460618805),(1693,140752589668572),(1694,53330676531260),(1695,10067443745),(1696,9408938480159858024626),(1697,1040435979809603750),(1698,35737685082132),(1699,35737819324436),(1700,46733606690866),(1701,127558449922184),(1702,140752253788333),(1703,1013431976714305681),(1704,46733606707253),(1705,12953239700),(1706,15369674899),(1707,10738647175),(1708,1040449725517054102),(1709,12282232967),(1710,9408911461862038323398),(1711,12953223304),(1712,11342626964),(1713,77380661402833523106914404),(1714,140754602811582),(1715,129208187396309),(1716,35738289086512),(1717,17114775727),(1718,1108003719927685270),(1719,10067542161),(1720,92918800089233),(1721,1098995421161300116),(1722,14462468055461750177808),(1723,292768063391268881),(1724,1108007568553951367),(1725,1099005867797004452),(1726,9076766473646993891463),(1727,129208120287445),(1728,81917643235378),(1729,1044935730206638215),(1730,1044953324808372359),(1731,15101296800),(1732,14430150861),(1733,1144032512986611838),(1734,125908847075509),(1735,1843420),(1736,118209647952019),(1737,127557309071529),(1738,1144006672785416293),(1739,35738154827793),(1740,9445804952206936891567),(1741,75566866799975165537697860),(1742,9003056070092773687460),(1743,116560313360519),(1744,3505273226209220026406),(1745,571992890830938160),(1746,1148545463832068262),(1747,2576128490155799620174094440783916),(1748,1153061706366836926),(1749,114362498449541),(1750,1071984270166909094),(1751,4686004455216075153430),(1752,604186074354943536044875022504),(1753,999887088542466111),(1754,311992929976338370547801489474),(1755,1148524020133838998),(1756,1044931332160127112),(1757,76771438557433324471173196),(1758,1153051262549876912),(1759,531472588476825619),(1760,125908511531215),(1761,1062977070777794597),(1762,125909182677180),(1763,7932955736241568268438),(1764,66800826311576018939420808),(1765,10773348927599706152964),(1766,1044962121103302792),(1767,77380661366800326631866544),(1768,17114652735),(1769,17114636508),(1770,6161744002556537618502),(1771,5963320608758734235036160794886150),(1772,122060220833975),(1773,14315123789751604518916),(1774,123709354033348),(1775,119859586490514),(1776,1053966022494265479),(1777,118209648001171),(1778,633900866980905686313934897314),(1779,12752183462),(1780,67103426629303556386209934),(1781,21103746035597721608254844369900052517),(1782,53332488618001),(1783,1468229559052197894),(1784,82473305383048),(1785,572017632325853246),(1786,84024698282161779601981458),(1787,1108003719927611575),(1788,959366238378991749),(1789,17047142519),(1790,1108003718115508390),(1791,14362787959),(1792,77078245480481981489201327),(1793,127555161366694),(1794,106115020128404),(1795,122060220211335),(1796,127008694296791),(1797,572022031244812375),(1798,4686004479955556556822),(1799,30830486412040401280090116),(1800,2576128491667288936085707345477676),(1801,8634089656273022886021),(1802,140202833854647),(1803,252559716987521837668862312452),(1804,1035953270835454006),(1805,262463237744553761983627837444),(1806,17614096554156082120668583234478915601),(1807,17614096561584327188230061121174118446),(1808,144295842370696156140246925981062556663840),(1809,792726454291169425),(1810,792726454156722215),(1811,1193490186344906756),(1812,247607956756593339174915981316),(1813,262460819745340580137078677510),(1814,572017631654699070),(1815,1008926177124515936),(1816,140753462165709),(1817,262470492037476332790507159556),(1818,122105418783588137889505312),(1819,1153052362329686185),(1820,122060220588179),(1821,1153049063325302960),(1822,1153049063325442224),(1823,77380255529416909032882364),(1824,454892702778335252),(1825,17047535735),(1826,14161494171),(1827,1108003718585311410),(1828,118211661512887),(1829,2028404386586195586886435954900998),(1830,8670784959095850025094),(1831,119687567288493311217205314),(1832,572010485097619518),(1833,1648378493358686257),(1834,14765695109),(1835,990909029970133125),(1836,129206911672454),(1837,262474119257666047147430658054),(1838,129208120156260),(1839,1058462464221552659),(1840,38387748645770867539173426),(1841,118209782218888),(1842,140753260814524),(1843,1058452028123439230),(1844,10738622600),(1845,9076870067985376362662),(1846,1108014716520554631),(1848,16443596852),(1849,1153058960138141884),(1850,9445881521099197178046),(1851,140753260519605),(1852,4353895506245625225257),(1853,81917643251765),(1854,3837386668332997222408),(1855,463904850171043881),(1856,50583374045237),(1857,4353854987594686193683),(1858,1099008066820260036),(1859,1062977070778040484),(1860,1058464120670584964),(1861,129207985938596),(1862,127006345191605),(1863,109408320004134),(1864,129204495032373),(1865,74357424264358147300638888),(1866,9003069581441411481768),(1867,8412674664949647474820),(1868,262471398990104467993576652804),(1869,129204764188806),(1870,53330676514864),(1871,8191336262859966857351),(1872,129204495327265),(1873,9076798001592157913238),(1874,981886985496125589),(1875,7342691439533838475398),(1876,53330676531248),(1877,4686004471159463534630),(1878,105009870544944),(1879,8671010168207565119543),(1880,382843356084346900),(1881,140203706269886),(1882,11342708759),(1883,604185770241690976864434634800),(1884,5071211539352003218245520426786871),(1885,31133566525269388095316006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152c1f584bd09e1 0x328c39084190f26 0x29cc3c288ff0916 0xb841a9835506b6) (w 0x16d41e5844f0496 0x188431284db0b6e 0x327c2d088c10c2a 0x82c4498aef0572)) (q (w 0x17e468a83311ce2 0x10b447c86bb12ae 0x229c698822b10fa 0x1e7a105c8e1060a) (w 0xb2c1058ac900ee 0x3454738833115de 0x1de115887d11c2 0x188431283531d71))) (q (q (w 0x91c12585b48417 0xe6c0828d3e85c3 0xc1445382850416 0x25ec726821689b7) (w 0xb1c1868111058e 0x21f469884db1126 0x37f226dc0770456 0x2044094721858e)) (q (w 0x224c105839b02be 0x21f403b84db0e42 0x229c1428d310456 0x1b3c47f4077860a) (w 0x23ca105c20b06b6 0xc1a115c5f91ace 0x6a410b44db822e 0x20c20e472180fa)))) (q (q (q (w 0xaf415f899a92f7 0x70c5dd89e694e7 0x1b5c4a64ac98d82 0x1d1c3d94aef8982) (w 0x12ca68ac3f11777 0x1dc47582370466 0x20c20c44b3860a 0x208c25f899a9a63)) (q (w 0x34fe460861513fa 0x3c408989d91125 0x1c6038809500ce 0x1cf454b86410f01) (w 0xfbc3cf80b71336 0x65469f83eb00e2 0x23cc2d085b7031e 0x230430a8d6707be))) (q (q (w 0x1b0411b8233056e 0x21942fe855317e6 0x12cc03b842d11f2 0x1c61e58305114e) (w 0x1c4089cd2711a9 0x1c618288a70966 0x8cc15b84b11a61 0x1c41828077046e)) (q (w 0xd4c683407191c2 0x27f400c8095120a 0x1c41f5840700c6 0x8ec470857f0aa6) (w 0x8cc15b8441087a 0x10b403b8701046e 0x18e2598581060a 0xd4c4628a311b8d))))) (q (q (q (q (w 0x229c14281630736 0x2b244498117060a 0x10b447c88650bfa 0xc1403b84b3114e) (w 0xfac4bd406380c6 0x8cc15b84b100c6 0x18e1828077046e 0xc1445382c71341)) (q (w 0x12ce39d896280e3 0x3aa24b1c1910401 0xc1445382850416 0x28c6713806c9343) (w 0x2a761f780f51539 0x26844708dbf1462 0x23e435d80a31182 0x19aa4d0c027085a))) (q (q (w 0x188430f84b10e46 0x1dc15b806311fe 0x18e18282370466 0x70c73e89a103f5) (w 0xa1436880779126 0x23e411b8233056e 0x268618281eb085a 0x268438c838300ed)) (q (w 0x189411981eb056e 0xc1414282370c42 0x18c2fb842d11f2 0x229c1428eac80ef) (w 0xcc474e49a1860a 0x1eec43e82e71a0f 0x1b3c36888e11126 0x268438c868b0d36)))) (q (q (q (w 0x1884312861111e6 0x21941068701050a 0xc14453806300ee 0x1e7a03bc0630cca) (w 0x83607080e71ab6 0x18a3ddc76b0f01 0x3c44d949a18cca 0x12dc56784d51367)) (q (w 0x18c33389ca9a63 0x1de03b88eb1342 0xd4c1ad84db1125 0x199e082850089b7) (w 0x268603b8b3111fd 0x18c2fb83eb1591 0x1dc47f842d11f2 0x2cc61828865114e))) (q (q (w 0x34fe345869b05cd 0x142415c869105cd 0xcc443e818b1a7e 0x368c4f38e7903f6) (w 0x18c2fb82851662 0x1dc47f835b0d82 0x21940e18305114e 0x2cc621688f91342)) (q (w 0x70c598854b1d55 0x23e436089a110ca 0x1dc47f835b085a 0x26860828305114e) (w 0x187c31283310ded 0xe540388dfc9663 0xc14453828509b6 0x224c36b807711fe)))))) (q (q (q (q (q (w 0xa1475b40719342 0x1c44708305114e 0xc1c18683530d16 0xd4c6b444db8206) (w 0x229c26d887d050a 0x136e0818311060a 0xc1a4d0c0d512c1 0x1a2c598839506a6)) (q (w 0xa14332810309b6 0x136e18288a700c6 0x3aaa69fc61300c5 0xd6c3608ac91b42) (w 0x18344794d678386 0x34fc6b388649ad3 0x18c2fb84db1126 0xc14453842d11f2))) (q (q (w 0x1c4470807711fe 0xb5c0c98d6889b7 0xb1c43e8b311a7f 0x21943328d671126) (w 0x10b447c80630bee 0x1dc47f8305114e 0x1a4c15c807111c2 0x18e031861309b6)) (q (w 0x1c602c820703cd 0x79c0f280651105 0x81e0328d7c80ef 0x187c10482030b89) (w 0x1ac426dc0630c46 0x31ac74b887c8ccb 0x105c1e583dd11e6 0xadc25881e500e2)))) (q (q (q (w 0x79c03280130466 0x21941828063046e 0x2c320f2c42d11f2 0x1c40dd882307d6) (w 0x10b447c8063046e 0x220e0f2866511e6 0x9b432287870fcd 0xe741cd831305c2)) (q (w 0xa1430a881302ca 0x1aec54b84710b42 0x229c44188eb1046 0x23cc104822b060a) (w 0x10b447c81e50cca 0x79415980630376 0x14342298b9c9107 0x16cc2c985910492))) (q (q (w 0x10741e5848b0b6e 0x1c446081650836 0xfac31f85a1046e 0x2a5c15988131046) (w 0x8ac35d8305114e 0x23cc03181bb0412 0x10b447c88830cca 0x2c34475424983ca)) (q (w 0x23cc41183eb0492 0x1c40dd81e50cca 0x10b447c823700c6 0xadc64581e683cb) (w 0x16a441183eb161a 0x23e418284370466 0x10b403180710376 0x92625681e5046e))))) (q (q (q (q (w 0x255c26b80db10f9 0x1942f081e70d06 0x352c20e83cb07d6 0x12b412488f30c1a) (w 0x8dc03180710376 0x235421688f90d76 0x1aac26d424983ca 0x17e443288f308a7)) (q (w 0x10b447c82490bfa 0x27b42e2424991d6 0x187c4ab86b310ca 0x18c0dd82850c46) (w 0x136c74a46658b52 0x136e30686650d56 0x136c2fe845310c9 0x2e72229c42d11f2))) (q (q (w 0x3a4474e44db9182 0xc144538249050a 0x8dc0388c4a8ccb 0x23cc41183eb03ca) (w 0x6ec21688f908a6 0x199443e82e50412 0xa1468380630406 0x1c618288a70492)) (q (w 0x315c32287090b19 0x9b418987870fce 0x63c750839d0736 0x1854038886503f6) (w 0x79446a82851182 0x208c35d8a9708e2 0xc1445382490bf2 0x10b447c845311e6)))) (q (q (q (w 0xb7a031c0630376 0x1bc74440718316 0x5cc6f18cdd0f3e 0x7962df88d480df) (w 0xb9435386f11255 0x2e341ef85bd19e6 0x26a4470420381d6 0x92602081b48413)) (q (w 0x16ca182c1bb0f69 0xbf20cec5b7033a 0x18fc385442d8582 0x1edc3a144538aaa) (w 0x16fe4cd85e08b7b 0x19960c7828d0401 0x1bc60ca83d10b6d 0x220e0e283ef1045))) (q (q (w 0x19c24abc357180d 0x1cec3c549a9895a 0x606369818093db 0x2cc63c081c10e79) (w 0x1c72645c6ab0df9 0xcc427c4cf386a6 0x18941c187189a0f 0x35a647f86d10c42)) (q (w 0x110421b86251385 0x33324e1c5810c3e 0x14dc2c94ccd8696 0x36863be87729afb) (w 0x732713c353072d 0xd5c3c24da19b42 0x1c7c0ac4e4d86ba 0x39c63db8bc29cdf))))))) (q (q (q (q (q (q (w 0x35c408f80730141 0x554752843d046e 0x8ec1c38441140a 0x1cbc4d44a05846e) (w 0x23ac031861f0c42 0x26a60a0839691d7 0x72a6b8c4710861 0x6ec2f14e898ef6)) (q (w 0x1c9425689ca9d23 0x392c12082d69d43 0x183410688ba9d4b 0x204a106c103058e) (w 0x122c258859102ca 0x80c0894eb791d6 0x8cc75b866f0c1a 0x154c031861f0c42))) (q (q (w 0x1642089c8ff11d6 0x19c4101c48b02c6 0x18c30f86210226 0x44e47588ff0aa6) (w 0x39da75cc1630891 0x44e08988a70e62 0x83473bceb70cdd 0x18c30f86210d5e)) (q (w 0x83647588ff0aa6 0x164424586130cdd 0x187c310820d02ba 0x23ac47f855300c6) (w 0x3874409420d8226 0x5a423884490736 0x281413589fd02ba 0x3aac48286771ca2)))) (q (q (q (w 0x224c388835b01e2 0x18541c48bf3041a 0x16042bf86bd1182 0x154c2768441087a) (w 0x83608988eb11fe 0x83445382051999 0xbc51841138226 0xb5c16f8201057e)) (q (w 0x23040b2838d071e 0xa345d4420d91d6 0xd74106833b073a 0x2c24227888317e6) (w 0x18344798c6b0326 0x3adc337860711f2 0x187c31080630aa6 0xce426d420d91d6))) (q (q (w 0x19ec728890105ae 0x2c24227820d120a 0x23e4479819318d6 0x3adc33786070c1a) (w 0x154c031861f0c42 0x58c475420d91d6 0x21f410688fe89b7 0x177a106c8650226)) (q (w 0x184c73b47118cfa 0x2406031861f0c42 0x23fc10688eb0aa6 0x79c36a891a841b) (w 0x5640aa830700ba 0x110411b836f0206 0x35fc72f491b82d6 0x64c0c688f3000a))))) (q (q (q (q (w 0x185454182d7005a 0x281615d86bd1182 0x23e400281c31b7d 0xb40c9818d199b) (w 0x185454182d7140a 0x281615d86bd1182 0xeca6bfc36106be 0xd4c6bf83310e62)) (q (w 0x44c43e88ff00c6 0x35fe10688a702d6 0x17ba70ec1411505 0x27f447c83eb0c0e) (w 0x28044828e790376 0x188448d88931afe 0x10f42c0857f0d7a 0x23fc2a984ed0882))) (q (q (w 0x229c089887d11d6 0xed26bfc865041a 0x5ac1b780630e62 0xd4c0788e6e9ca3) (w 0x19bc50083010962 0x21c4f086130376 0x18c30f843d0c42 0x394444982bb02d6)) (q (w 0x10f42c0857f0d7a 0x21f447584ed0882 0x8344538d7f0226 0x8363558e948227) (w 0x44c38087231ad1 0x15fe0b18592887b 0x19c437a848b0a56 0x188431286af0e46)))) (q (q (q (w 0x21f408980630c3e 0x3adc5e34d6991d6 0x2f1e031861f0c42 0x2ff26bfcd3d11d5) (w 0x2ff6031861f0c42 0x261a6b4cd69114d 0x35a4728c0630e56 0xd645024d698226)) (q (w 0x10f4449839506aa 0xd4c01e4a059ad2 0x397e74588f2807b 0x30b4737c0f50e79) (w 0xd543c04e779b7e 0xa1c0f68e771402 0xb5c5028191031a 0xaec35e88c10c2a))) (q (q (w 0xcec6b4843d1126 0x28166b48865114e 0x2e2c33683311a7d 0x187c310816b0e56) (w 0x35a443282bb00c6 0x2e2e089843d1126 0xd541ac8eaf1999 0x333635e88c10c2a)) (q (w 0x33341ca81ed1401 0xb5c0c88193031a 0x1c5a666c2bb0d7a 0x333419887231ce6) (w 0x2e2c4538a050a96 0x187c310862510ca 0x35a421e88930226 0x229a480c901140b)))))) (q (q (q (q (q (w 0x240608989011ca2 0x3aca5c5c1c91539 0x33362a5862106a6 0x3d407989ed0529) (w 0xbfc131824102ca 0x33341ca83971402 0x230416c82d7005a 0x224c15d81130d7a)) (q (w 0x28140f58d69087a 0xcec47588a71202 0x177a14acd69114e 0x1c7221ec26904da) (w 0x152c14a83770e56 0x44e31081131202 0x42c18783531afd 0xa5608988e10dae))) (q (q (w 0xb5c0fd82b9186d 0x33c03e81249203 0xb3c0eb82d90f3e 0x27b618583070572) (w 0x832502c0e90249 0x21f40c988f30c1a 0x8364538865052a 0x302c2c884491789)) (q (w 0x1a041c782931876 0x2fcc10682d71202 0x42c30a88ff0d72 0xd4c08988e10dae) (w 0x229c14a887d11d6 0x18843128b6710ca 0xd4c08988e10dae 0x238436b810b13da)))) (q (q (q (w 0xd4c14a887d0226 0x8364538d7f114e 0x44c470820b1afd 0x836453820d1126) (w 0xe5450081ed05ad 0x443ad42958576 0x2e401689019bea 0x346450082d700a2)) (q (w 0x14125b3c2bb1506 0x23cc2e585c50816 0x187c16b818b0326 0x1a4c08988e10c46) (w 0x306c185887d0572 0x238408586d71c92 0x23aa5e2c8650226 0x1cc43384c0b82c2))) (q (q (w 0x302c2c8848b1837 0x23ac031861f0c42 0x5cc1a583ac9817 0x5ce0318c0b1026) (w 0x23ac4f181611025 0x33360678c3782ba 0x18c30f86211835 0x23ac66685910916)) (q (w 0x5cc43e8a83020a 0x8341a98bc51126 0x204a0b9c11311c2 0x44c4708c0b00de) (w 0x33c0924c0b841a 0x1b5c4f64c1b85b2 0x44c47083530216 0x27b6605887d02e6))))) (q (q (q (q (w 0x842666c0cf1ac1 0xc043cf81bb00fa 0x18c078810901fe 0xb5c0c58ccd0d7e) (w 0x27b444982bb1506 0x21f40b9811311c2 0x3a3c47941739816 0x290a4f6c6110a0a)) (q (w 0x3ac46a8d3f82c2 0x23ac03788131aa6 0x23aa037c11311c2 0x2d1c47c4cdf99be) (w 0x280473c81bb168f 0x238431186210d7e 0xe9c7324d698226 0x64c47981230742))) (q (q (w 0x19ec16c82d7019e 0x224c5e2837111fe 0x21940b9820d1ad2 0x224a1d3cc0b10fa) (w 0x21941d3810b1ad2 0x21f40b9811311c2 0x399c18543a79816 0x86a5e2c2b90cf6)) (q (w 0x265c47c807d13da 0x39240dd81d703b2 0xdbc36b8063060e 0x2f1466682dd0316) (w 0x1afc5b342dd8dae 0x238446082dd1126 0x302c43e81730226 0x224a106c20d074e)))) (q (q (q (w 0x834078810b1a32 0x21f40b9811311c2 0x136c52141739816 0x83647580eb11aa) (w 0x18840dd81c3168d 0x290c47542dd8c46 0x5944f18812874f 0x792460c8eb02ba)) (q (w 0x23042c683a70a56 0x79643e820d11d6 0x2382106c52b1a49 0x2384082811303ca) (w 0xcec0b941e58226 0x1bc0f2c8a703ca 0x1be08988e1020a 0xcc40318cdf0e71))) (q (q (w 0x322a1d3c1e502e6 0x110421b86250a92 0xcc447585810c3e 0xb6c21bc19311e6) (w 0x21f426782bb019e 0x290a312c17300de 0xe9c4498625186e 0x6d472f43a791d6)) (q (w 0x8cc06780e918aa 0x27ca119c86510fa 0x23cc312c1930b42 0x224c16e82330112) (w 0x145c47c80771626 0x13040f28615046e 0x44c47083a711aa 0x414037887d10ca)))))))) (q (q (q (q (q (q (q (w 0x249203bc11311c2 0x1de0f28077010e 0xbfc1a98cdf0759 0x7940b9833100c6) (w 0x224c15d86bf01e2 0x44c47080770216 0x245a037c06f10fa 0x23542608e590d5a)) (q (w 0x42407f879f00de 0x1be08988e100ee 0x2ff46438aa30a05 0x1b5c037854b1092) (w 0xa4c409811311c2 0xc3c1a984db0736 0x219408988e10dae 0x1a142f088f880ef))) (q (q (w 0x140417e83eb07f6 0x152c08988e105ba 0x270a0b9c6bf00de 0x79643e88eb099e) (w 0x82c47583311a79 0x224c0f2811311c2 0x1de453887d00ee 0x28520f2c1651aed)) (q (w 0x1dc105cd490d0e 0x82203bc8eb114e 0xd2c3ef42098226 0xd4c0b9423380c6) (w 0x219410488930466 0x152c48d417380ee 0x252c21b82d88413 0x82444982bb01b6)))) (q (q (q (w 0x133c03b817310fa 0x229a03bc86500de 0x152c6ec88931592 0x23e41f5811311c2) (w 0x4820b9c06f11fe 0x5ac34584e7081a 0x140428186d302e6 0x2354260891110ca)) (q (w 0x44c470854b00ee 0x17c0a9420980de 0x8240718e590266 0x2444369817302d6) (w 0x235426085010a06 0x110411d886500ee 0x1bc2a5811311c2 0xf2c1fe841680bf))) (q (q (w 0x33c74d84d900e6 0x122c6b0811311c2 0x229c0b1805f0b26 0x21f203bc8eb0a6a) (w 0x23ac45380770416 0xd4c0dd8a0080ef 0x5ac517805e82e7 0x39646b0407780ee)) (q (w 0x3a7c49283868413 0x1404488820900e6 0x1dc46a84c11bb2 0x110411d823700be) (w 0x1bc2a5811311c2 0x17e08988e1020a 0x17c2fb86cd1cd9 0x164c245866e80df))))) (q (q (q (q (w 0x187c31081630a6a 0x23ac02f85f700c6 0x44e06e873c80ef 0x187c31087310cd9) (w 0x82602f85f700c6 0x229a119c18b1295 0x397203bc0770412 0x235411588f90bfe)) (q (w 0x82602f85f700ee 0x14ac2048e5909c5 0x23fc2c98d5d00de 0x122c409855302ca) (w 0x18843378bfd178e 0x23e403186230c3e 0x17dc03b88d50456 0x1be47088eb00be))) (q (q (w 0x273472c816b14d9 0x17dc11588f900c6 0x219403788a700be 0x34bc03b88d50412) (w 0x1dc46a822b11f2 0x1884311805f0bee 0x13c02a81fe80bf 0xcf4726406387e6)) (q (w 0x15bc70a406f873a 0xe6c09f839480ef 0x8ae5dd8dee8413 0x313211bc725167d) (w 0x1e9c21883d50a1a 0xc6418a83948477 0x2fec26942dd858a 0x1e0c3444387879a)))) (q (q (q (w 0x358a1d3c61d0452 0x239447a86af0da2 0x19142ef440d911a 0x11062888688886f) (w 0x13c226dc3ef1ce1 0xe0c1f446159bde 0x15647298c288c3f 0x1e04310c6bd1c9a)) (q (w 0x1e0e3a485928c47 0x38ca3cfc3cd09a5 0x70c4a08dbf0c32 0x23ec57688949027) (w 0x22a2424cb651252 0x219644f888100ee 0x1abc432834b1091 0xc6618c82c49093))) (q (q (w 0x7f41008263039d 0x224e2ac886490fb 0x156427b80f11091 0x1540fe48a788de) (w 0xd2c3998b409183 0x88e1bb822291ab 0xb12470c6bd1c15 0x1c2a475c1a10442)) (q (w 0x73a479c6fd0db2 0x372c0d081ff043a 0xd941c948f990fa 0x684110821d048e) (w 0xd2c39c43659b96 0x23fe1dd8ce88e73 0x1c3248bc4470b25 0x7f448dc6dd0bb6)))))) (q (q (q (q (q (w 0x1db46e58c3b071e 0x91c3838394932f 0xb742ec81a10d12 0x1db44cb81ff0402) (w 0xb7623787431c1e 0x30a41cb85d5177d 0xa3461d8e4d0dba 0x270e1ad870c932f)) (q (w 0x359c17d81c11c1d 0x13dc2378c2b06b6 0x7f24f6c4b70d7a 0x1db40e18e7d1b96) (w 0x22524f9c7431c1e 0x372c0ff4b47926e 0x9b41b14b6783fa 0x2eee0148ce886c7))) (q (q (w 0xc3436a86d111f5 0x1be037839a977f 0x2f1e5f98bc59876 0x21a443a807710fd) (w 0x2ff619d82de97f7 0x176c33b4c0b8326 0x30de01088069857 0xb12626c3ed12e9)) (q (w 0x7461b4c8b8e86 0x111c6744c37802e 0xce40cb82de999b 0x19dc2888d7099bf) (w 0x25ce3a18e4d12e6 0x1b41ca86651c99 0x30ec5e3815f0286 0xe421887930e9e)))) (q (q (q (w 0x356c3f64d2f97e6 0x3cc440816d1972 0xd4c7164d63816e 0x11c444086d5061e) (w 0x1af427883ed1146 0x2d340fd4d69896e 0xbe41b08785031e 0x1c2c716867d0dba)) (q (w 0x1d1c21884711ad2 0xe444f8d630e86 0x1af4278805301e2 0x7ea5a6c3d1096e) (w 0x2bb44734d69831e 0xd4c1ad8d8f1116 0x34bc23883ed1c5a 0x113429580f1169a))) (q (q (w 0x12dc35e84f100a6 0x21d25a6c3d1159e 0x14ac2988b4d1b1e 0x2d3625b84d709aa) (w 0x1b3432a83851491 0x2c240f68a969a5f 0xe546b8cba10c8a 0x2f4c1128335063a)) (q (w 0xfcc2d088650d12 0x1eb43ee80f3017a 0x10c43dc87910e8e 0x135422680390d7a) (w 0x12dc26b83d100a6 0x2ba44fa8b4097a7 0x225447d884d0daa 0x61457b4d7f80be))))) (q (q (q (q (w 0x2bde02f82c7177e 0x2efe30384ad0829 0x31b26bfc72f1afd 0x37664548c6d8e4a) (w 0x1b34323856f13dd 0x34de2b78d369c2b 0x1354728c52b1b1d 0x27d272ec4b71cb3)) (q (w 0x1b343918c351922 0x20e447688e70dc2 0x2b3c5e983ed1cba 0x14c429586bd09e2) (w 0x17c25b84d5169a 0x3976303841497a7 0xfb472fcbbf10f1 0x3cc5fd4e6587d6))) (q (q (w 0x21d473284310e8e 0x11341e5803917a6 0x2b3c35e84f100a6 0x135c5a6853107a2) (w 0x1e125a6c4b709aa 0x1a240c786410582 0x2f4e2d08b091282 0x16a41a587311681)) (q (w 0x21d44d58d869ccb 0x2d341c48e651ccf 0x2d3625b84d50a56 0x441d388131c1d) (w 0x10bc30d8689017a 0xf445a6861d0856 0x135426b844d0072 0x12dc35e84f100a6)))) (q (q (q (w 0x175434443a7959e 0x10a42888e0b07e6 0x23e40af806c969b 0x2d344fd83ed178e) (w 0x1dc43d4876f0e9e 0x2f43d087a70f4a 0x113401c8ce907aa 0x2f1e35e84f100a6)) (q (w 0x2f1e5e380f319d1 0x18ac705c60d0ce9 0x21ac6b18ce89ccb 0x2f1a6b1c053089a) (w 0x13c4029844d0072 0x358c44f4bc78d7a 0x2b3c01c8bc71ac7 0x2f1e25b86bd09e2))) (q (q (w 0xd4c36a8c2b1145 0x6ec1638307061a 0x180c63085ee9857 0x220417c81c31146) (w 0x3c443588a11856 0x12dc35e84f107d6 0x2d346264c2b8376 0x1dcc3c0877f039e)) (q (w 0x33dc33b41cf8efa 0x1ec40e7835b1ace 0x30ac5f9828d1876 0xc410081fd04c6) (w 0xe45e380030052 0x1af42788053089a 0x27ea0e7cacf096e 0x2d3622683ed0a62))))))) (q (q (q (q (q (q (w 0x1b7c1b2822516b9 0x1b4344829302be 0xfcc47c81790852 0x1e9405e84b7169a) (w 0xe40298ce901e6 0x1e843d487710f2e 0xf543d3874f0ede 0x2c5c4454365889a)) (q (w 0xe41b28d628f2f 0x2d766ec889e86cb 0x1c945e3c6e11989 0x313643f88771857) (w 0xe43dc875901ed 0x313662688748eb3 0x1de43a2c74501ed 0x14c43ac83ed10fa))) (q (q (w 0x1ec40bc475980a6 0x10a428883f30d12 0x31b45df88fa98c3 0x239c3018da499ef) (w 0x70c67b88e511da 0xc40fe81bb0eb2 0x2b3c1b280030052 0xfac22683cb0a56)) (q (w 0x73c25b86bd09e2 0xd960d081fa839f 0x70c674803103f9 0x73c26b47599776) (w 0x73e1d384b709aa 0x1a243b785d916cd 0xf5405e85110f4e 0x14c2268ce913f6)))) (q (q (q (w 0x1cd41a583b699ef 0x1cc44b74d6382ee 0x399c6b188e50696 0x399e0188201050a) (w 0xe24567852b19ee 0x12dc35e84f107da 0x1a242ea88e099ef 0x2eec4fd80bd0a22)) (q (w 0x11341f68cf70052 0x12dc35e84f100a6 0x1dbc47c4cf7959e 0xf543d087a70ee2) (w 0x113429583891cce 0x3c467b884300a6 0x2b3c25b86bd09e2 0x396c2388e2c8ee3))) (q (q (w 0x7f417c82f718c2 0x2eec35e8ce90062 0x113402980f30eb2 0x12dc35e84f10ee2) (w 0x1a544a44771959e 0xb1c57e830d11da 0x36dc4344843968e 0xf52421c84310fe)) (q (w 0x2bf63b688f98f4a 0x7fc0fe80311b96 0x2fec5a68848968f 0x210c0dd8b470052) (w 0x113429580f10072 0x24dc47648498712 0x24e443f4b479ac6 0xa145a388751273))))) (q (q (q (q (w 0x2eec67480310402 0xe43b8884901e6 0x13c4029844d0a56 0x73c56784b70d7a) (w 0xe9c25b84d509ae 0x2fbc61588fc839f 0x12dc35e84d50a56 0xec4372899e8ee3)) (q (w 0x1dc4478484985ce 0x73e1d381cf11d2 0x25d21d3c74712e5 0x1e023b8c3ed037e) (w 0x1f946b849739ad2 0x2d1e14387931cb6 0x7e63e7831703f1 0xbf433e81ed0b69))) (q (q (w 0xe3c1c882c10642 0xc5c3444b4d9876 0xbdc2d68785072a 0x7fc10081bd05f2) (w 0x19963328629169a 0x27ec3af800301ed 0x14b4226803918ae 0x135429a81ce969b)) (q (w 0x17c57541cf896e 0x31860f085f095d7 0x13e45f686271839 0x33de06c8e98983b) (w 0x227a6b4c52b1b0d 0x946074d719ca2 0xe406c8960981f 0x36de27880530172)))) (q (q (q (w 0x1af40e78acf096e 0x12dc35e8db69ca3 0xb41004db7959e 0x11c467b4e67804a) (w 0x2e401c835b0cee 0x2b3c25b84f100a6 0x3944736c6bd17de 0x30ea6b8c1cf1ae2)) (q (w 0x14c05c8e670e8a 0x14ac6ec474592c2 0x186c3444dd9913e 0x181c6d24e518c3a) (w 0x50447e8e349b4b 0x39c606c8743028e 0x34de0b6852b1a6d 0x1e040c783ed02f5))) (q (q (w 0x39440fd868919ee 0xd6417a82f90f9e 0x50425b839306aa 0x1cf43a38531028e) (w 0x14c05c80d90e86 0x34dc4748e348727 0x1d0c0a381411ce2 0x13c402980b901b2)) (q (w 0x1af401c8acf096e 0x73c6b88dd91b6e 0xd2c3988abc9a6f 0x73c69b84b709a2) (w 0x14c4b04abd85a2 0xe46b8c6bd09e2 0x39de6c7889e9ce3 0x822698c0691a61)))))) (q (q (q (q (q (w 0x2fbc5f9835b1876 0x10c436d8bd29cf3 0x7f41e685b11c1e 0x1db43a384d316ce) (w 0x70c7074bd38e86 0x2dfc2338bd31d17 0x5b42a2853d1a62 0x39e4452889f1cee)) (q (w 0xbc05c87431ce2 0x14c01c8abd09a6 0x73c56784b709e2 0x35c255ec6bd05a2) (w 0x2f4e01c8acf096e 0x5dc3998a8105dd 0x2f5c1a586af1116 0xa2614487809a63))) (q (q (w 0x47c0d780750fed 0x2a046b1816b1422 0xd2c17482cb05ca 0xaac0d7c05f0d5e) (w 0xd2c54082e90592 0xb440e780cf0d5e 0x17c55e8acf01e2 0x63419c82de9423)) (q (w 0x8041c5867a957b 0xa401882db05be 0xe9c15f8d489ae3 0x135c2268abd1ae2) (w 0xe406e89a09ce3 0x11346b883a69343 0x1d121d3c4d7157a 0x2fcc05c80530072)))) (q (q (q (w 0x35c60178e0e8e8b 0x39b433b84d308e2 0x2e43a2835b1ace 0xe40e7887b10d6) (w 0x1af427880531422 0xb7a3a2cacf096e 0x10c2736c18d0486 0x19dc38784710db6)) (q (w 0x39de01c89608db7 0xcc46a48dc51141 0xafc16d82d90326 0x12dc26a852b17a6) (w 0x3a3e0c98ce89cf3 0x13c402980f31296 0x135c2268acf0d7a 0x227a74ac4b709aa))) (q (q (w 0xe474a8e791ce2 0x2fbc56784f100a6 0x39c625b84d50d7a 0x227c45083311b89) (w 0x6441e883a705be 0x135c2958e710006 0x13c4029803909aa 0x1af45f78acf096e)) (q (w 0xe9c06d8744874f 0x3c409143a78e8a 0x39c656780cf0e8b 0x39e6256860d0829) (w 0x73c1c489ab1ce1 0x18a2508ca11074e 0x64c43782df0496 0x252c0c88e949ce3))))) (q (q (q (q (w 0x223441e8abe9d2b 0x1ccc0bb8dc500be 0xb640c98abf8662 0x14ac5e982bf05b6) (w 0xb7a5e9c4b709aa 0x2f4c0c883d1157e 0x12dc26a852b09ae 0x331a55fc0391d2a)) (q (w 0x2f4e02f888d107a 0x3a6602980dd12c1 0x80474dc0ab1461 0x3abe1af8cfa9d3f) (w 0x3ace15d818d0b99 0x28441d380db157d 0x20e40b58cc6957f 0x3a5475bc05f1116))) (q (q (w 0x64c7594e958072 0x2afc06d8e949d67 0x48a1d3c3a71422 0x14c43b84a11819e) (w 0x39b43c0877510fa 0x111c249477184c6 0x134c2c4816108d2 0x1d1c29a8a430f86)) (q (w 0x1af427880530072 0x2afe56780b9096e 0x11c43c987e51ca5 0xbe40e185330cee) (w 0x399c0fe84d316ae 0x2afc012802f005a 0x2b3c01c81cf1b6e 0x1af45f784b709e2)))) (q (q (q (w 0xc4c3874abf874e 0x285455f4e6d8dba 0x35721d3c3a7096e 0x2afe30086470b4a) (w 0x2234472807711e9 0xe40c88e8e9d2b 0xb843144e8f889a 0x1d1c3ed8ce910de)) (q (w 0x14c26a84d7089a 0x2b3c25b86bd09e2 0x3af616d868505be 0xa40fe87710401) (w 0x3a3c16d82bd1d7a 0x135426b844d0072 0x12dc35e84f100a6 0x5e43444771959e))) (q (q (w 0x1e941f686df1d1f 0xcdc1ea89fb0f42 0xb6c16c81930a62 0xe43b88003057e) (w 0x13c426a84d7089a 0x23c236fc4b70d7a 0x23a447e886f1856 0x135429586df0c2e)) (q (w 0x1b7e1d384b7039e 0x17c1b88825134d 0xa2614782888ee3 0xa3e315860d0b8d) (w 0xa241318a3103f9 0x1e9601c873d0f02 0x39e644f8e791141 0x3af644f8bbf1145))))))))) (q (q (q (q (q (q (q (q (w 0x397e1e58e5f10e9 0x7fa190c67d0641 0x21ec67b4e9b9d36 0x2dc61468b709d7f) (w 0x1b7a760c0b91ced 0xe474d46df9b6e 0x135c2268ce89d37 0xc5c3de4ec389aa)) (q (w 0x1bcc2e545118a22 0x6444a54ec58d56 0x31547614ec781ba 0x3a7a764cec7096e) (w 0x36c7644e9f8072 0x3b2607a80f30072 0x20f4477856f1261 0x2292765c05f11ea))) (q (q (w 0x3b36474887b1ac6 0x4b4518815f0295 0x33a4210842313e6 0x12dc35e839309a6) (w 0x3d4079873d0ec2 0x57408f412d8072 0x134c67484471d36 0x24c67b81c300d2)) (q (w 0x13c40788e0f13e6 0x1d4c06784b70d7a 0x2b3c07a80f30e7a 0x1b3454a47538072) (w 0x3b3e43a88790ec3 0x1bd443f868b1529 0x24dc43a4a959292 0x1b6454a8ed191da)))) (q (q (q (w 0x134c344852b1bb2 0x28c410085b10b56 0x189c01c84b70d7a 0x5140a080aa8b57) (w 0x3b244d981ce8157 0x16c603486df159e 0x1f9c70786451281 0xc7434449b38e8e)) (q (w 0x6bc43a431d85fa 0x2f344d941af913e 0x59c0a54a959c1e 0x1144123812c979b) (w 0x33a40fd8e510f02 0xbe417a835906aa 0x1af41c9820909a6 0x3d4079873d096e))) (q (q (w 0x8741b2412d8072 0x114470787530386 0x13c46748421084a 0x1d0c3b684b70d7a) (w 0x2b3c07a803901e6 0xd965fa887a85eb 0x68434482210f79 0x3a6c74f817905ee)) (q (w 0x33dc234847307da 0x514298814106ca 0x4b417a84d30a56 0x1d1c25b86bd09e2) (w 0xe407987430eda 0x33a2096cacf01ea 0x34dc4f984d30842 0xe41c482931462))))) (q (q (q (q (w 0x73c09680f501e6 0x12dc35e84f11d92 0xbd61d386df159e 0x344c17e831b0295) (w 0x28c405282890582 0x114470789f30386 0x1cf42688ce90842 0x1cb43b040a58072)) (q (w 0xfb443f88790dc2 0x134c6ec8cf71ac6 0xbd476681af014a 0x3c401c812d050a) (w 0x73c06780f501e6 0x12dc35e84f11d92 0x29636f83a7159e 0x3a6c34081390a31))) (q (q (w 0x1244136826f05fa 0x70c3a387c31366 0x57401c8e0f1282 0x383c73e88130b62) (w 0x134401c80f301ea 0x1af42788ec9039e 0xe9c36f8acf096e 0x25ca096c0a5079a)) (q (w 0x82417c835906aa 0x4e46a98ebc8273 0xf2c096842b07da 0x1cf406783eb01e2) (w 0x13c476481cf014a 0x3cc07a84b70d7a 0x4b601c86df159e 0x16ac3c083210b65)))) (q (q (q (w 0x6f417c82f7031e 0x2ac74d8e9f17ee 0xe4c67b846908e6 0x51c0a2813b0282) (w 0x1cf409684d3184e 0xe9c76481cf014a 0x3d425b86bd09e2 0xe436f8acf01e6)) (q (w 0xe5c09a86648157 0x30ec5188355066a 0x1d1c3ed87430526 0x358c72f412d8072) (w 0xfb409681af1d7a 0xf2c1e68a950856 0x29406783eb01e2 0x13c41d38ec9039e))) (q (q (w 0x3cc07a84b70d7a 0xa1401c86df159e 0x358c49c412d8156 0x50471a8dd9035e) (w 0x134c613852b028e 0x3c40558285025a 0x73c0528743019e 0x3d425b83a71d92)) (q (w 0xe436f8acf01e6 0x2b3c76481cf01b2 0x2eec4b140a58dbe 0x2f4c45040ab99d2) (w 0x4d62ba8442825b 0x21da09cca5d0149 0x29209dc87f1ba6 0xbc76041458a6a)))))) (q (q (q (q (q (w 0x58451841af80a6 0x108422389f30b16 0x14c0d7803919d2 0x2e426984f1005e) (w 0x29425b86bd159e 0x6be0a28139039e 0x37bc5188a951cf9 0x16342c4816108d2)) (q (w 0xf443a387b31b6e 0xe9c01c814509a6 0x73c05c81af014a 0x1af427880530272) (w 0x3a52052cacf096e 0x30ea09cc52b1ba6 0x4e426a4145857a 0x1c8c5d94139896e))) (q (q (w 0x2ac0a282da835f 0x27ec00180010322 0x12dc50a81388157 0xcc40388b188273) (w 0x18ac6e2872f039f 0x18ac0e7896e84df 0x15443c980aa839f 0x23f447a826f11da)) (q (w 0x14ac22683cb0272 0x12dc26a84d70a26 0xc8c4bb40ab8072 0x95c34b8b1513de) (w 0x183414785c30306 0x1b84565862b0d56 0x36c055413980be 0x2ecc44540ab814a)))) (q (q (q (w 0xbe602788c085eb 0x13dc028804b03f9 0x36c60542f985f2 0x5141ca40ab8156) (w 0x1e4c726833b1a92 0x23a413788f0828b 0x14ac1e5844d028a 0x36c26a84d7157a)) (q (w 0x155c2a98039096e 0x51605580a50ab2 0x1d1c2188be50f3d 0x2ed417c80dd01aa) (w 0x15640a281931816 0x12dc35e80ab0aae 0x2282055c0a50072 0x73c09688e502ee))) (q (q (w 0x28541e58bf7028b 0x12dc26a84d70a56 0x1cc444f426f81b6 0xf2c0a2831b8e5e) (w 0x36c26a84d70a56 0x51625b826f0aa6 0xafc738873d0fad 0x135c16d8be507a2)) (q (w 0xbe406d819309aa 0x29405581450326 0x2ae25b80390d7a 0x2e1a0a2c2f511d9) (w 0x23b2137c6d106e2 0x1c9444f42f58e66 0xbd445443218e4e 0x2ecc44042f58642))))) (q (q (q (q (w 0xe9e03481fe8727 0x3b0c05fc0f3017d 0xb645e48ec7027a 0x11ce25b84d50576) (w 0x329a248ce8b0601 0xc0417f81c30e0e 0x124627784908a33 0x39d2298c28f1141)) (q (w 0x36c239458b8c8e 0x2112239c0ab0072 0x2ae05584730326 0x1b342d286471cd5) (w 0x1b441b8871a88e7 0x16c60e185e28b57 0x3dc2ad891b09ed 0x1e443e287570d7a))) (q (q (w 0xe43c9877910fa 0x29c14b466583fa 0x160c2c28933072e 0x88411283150cca) (w 0xac16283190402 0xf5400180310052 0x1e4c3c7878d0f42 0x135c22685130072)) (q (w 0x21f2015c4b709aa 0x1d6c01880290eee 0x177405e80f712c2 0xac237847509ee) (w 0x135c34280390d7a 0x1db4475402b896e 0x2400082f911f2 0x135426b844d0056)))) (q (q (q (w 0x21d2015c4b70d7a 0x29e445889f17c6 0x292112c1070fed 0x2baa015c0ab0056) (w 0xd3c37a82c58206 0x211c6e2862b0e5e 0x160e47483158d5e 0x12dc26a852b0a6a)) (q (w 0x2cac47e46659122 0x21ec33288f08dbf 0x36d2015c02b0156 0x2bac44a4665889a) (w 0x2f1c6a68cc5109a 0x1c8c39788ec8ea7 0x3c474a87530eb7 0x199423784f717f6))) (q (q (w 0x199629580390d7a 0x1ba3b0c72f10e9 0x30a2037c29302be 0xa3461d85db1c9a) (w 0x21f410081fd09ee 0xc018802901ee 0x1e443ab89fb0ef2 0xe433285590f26)) (q (w 0x1af40158e510156 0x135c22680a50a26 0x2d9a332c4b709aa 0x13dc025805115fa) (w 0x27ec3b6c00108de 0x1a5418547778002 0x32fc1b7810313a6 0x247443587610d56))))))) (q (q (q (q (q (q (w 0x1e3643a887710d2 0x222c440834b1b89 0x11344fd479f911a 0x135435e80391ca2) (w 0x1f0e25b84d70a26 0x1e343cf816b0e71 0x13dc14283eb1cf2 0xc401480f70402)) (q (w 0x1d5c1e587c30006 0x394422687770f22 0x135429586bd0072 0x199425b84d70a26) (w 0x144c26a844d0eee 0x2ac0158e5109ae 0x1af425b8039014a 0x178c0dd88428f1b))) (q (q (w 0x2fec07888a71126 0x11bc23a855909ee 0x11343bb86650f1a 0x135426b85130a56) (w 0xe425b86bd1ca2 0x296401580ab014a 0x19962958c4c8057 0x23b4081872f0ea5)) (q (w 0x199474a8dd3112a 0x1b7c44846658a56 0x103236fc05f108e 0x2fec1e587230272) (w 0x5b43978d10881b 0x134c20688ed0ea7 0x10362a584b70cca 0x21a443586e10b55)))) (q (q (q (w 0x1d8468845ab90fe 0x199643a816d0a96 0xbc3c6c03913f5 0x17040c582f88f3f) (w 0x394447880bb1916 0x8a606780390452 0x8023e1c69d0b85 0x1b41f982dd132e)) (q (w 0x1d2c3d5806f09ee 0x1cdc39d874312c2 0xbac069818b05f2 0xb1c2ac80cf0072) (w 0x1abc35e84b70452 0x1a5c2e142dd805e 0x18ac081860d140e 0x34423a5c8e51072))) (q (q (w 0xb743ebc88b02da 0x5b409142dd8a96 0x33c3a587db8206 0x1d2e02f83cb0d5e) (w 0x1d2c421c72f1115 0x34c67b42dd85ba 0xbac0c582f90e97 0x1abc06784b7108b)) (q (w 0x134c01c86bd058e 0x3534162487d896e 0xb164728839198a 0xb1443e831511e1) (w 0x1f5c25b84d30a56 0xb1c42242c58a96 0x1abc0678039096e 0xc542c188f0862b))))) (q (q (q (q (w 0x134c29582c51086 0x156425b86bd05ba 0x48a162c665081a 0x21a44d582dd8206) (w 0x1f6c44f4315819e 0x33c18a8d311102 0xac05580a5058a 0x21fc0d78868858b)) (q (w 0x15fa18ac5530a96 0x8a4206c79f088e 0x13442a68551096e 0x22442064229805e) (w 0x15342a884d10452 0x103629a84d28453 0x1af418a84b70452 0x15fe58b88a88453))) (q (q (w 0x1c9c1d8458397ae 0x22545b2834b02d6 0xc5411485831102 0x16aa114c553019e) (w 0xc5643f886b0e4e 0x29401582290589 0x353c3ff402b8156 0x1564114c79300de)) (q (w 0x14ac2a5816d189a 0x1134289887b10ea 0xb1625b84d509ae 0xb142c1cd1710d5) (w 0x14ac2a5803910ea 0x33c2162c4b709aa 0x16ae4fa86cd0caa 0x1bd412f8cc51d95)))) (q (q (q (w 0x199635786e10df2 0x1c8c3328cc511c9 0x18042e146658dc2 0x23ec2d2862b0f3f) (w 0x16c4357866511ea 0x23a23ebc46f08ea 0x36ec6da88f11856 0x3cc5a947d78fae)) (q (w 0xa343108c3a908b 0x1d1c01880290402 0x1ddc3c984310fca 0x21145cd85590d7a) (w 0x1af43eb835b1ace 0x16ac45146218796 0x1abc49b895d104a 0x345c45445ab80be))) (q (q (w 0x24dc44f47d78b56 0x11d42d887d711da 0xe41b28db508de 0x398442247d78a96) (w 0x18ac450487d8586 0x224e35789850dea 0x7f41f982f709ed 0x1a243a380310052)) (q (w 0x156425b817910fa 0xc401481fc914f 0x224a014cdbf0e8e 0x229c36c88938636) (w 0x10c43d580290386 0x12dc3bb87930f22 0x358a453c5590072 0x1ccc1a589491092)))))) (q (q (q (q (q (w 0x23a445282b902da 0x18843eb88a71ca2 0x144c35e82c50d5e 0x135426b844d0a56) (w 0xb1602f8039096e 0x23b4454817705dd 0x2d9a310c2f5109a 0x21260e087d7809e)) (q (w 0xe411d8ce90ede 0xb14069802f10f6 0x70c17b8e8e914f 0x1d0c034876716ce) (w 0x3c407a811f0e6e 0x108c28a88a709ee 0x33c01c84b70d7a 0x21d40b680d3005e))) (q (q (w 0x1f5c27b4515858a 0x1da439d80f50382 0x1f1428a855a8ed3 0xb1401780d30ed2) (w 0x145635e84b70072 0x14f428a8467186d 0x17c43a8c4d0a8a 0x1fc31c81b48a2b)) (q (w 0x180c09485c30b92 0x14546b388790b4a 0x1aac16280cf0796 0x294015816d10ee) (w 0x17ba28ac0ab10ea 0x38340dd863d0c02 0xd6c1f584ef05f6 0x1d1427b47d78d7a)))) (q (q (q (w 0x31346b388790fae 0x5b428a84d30a56 0x12dc35e887510ee 0x2ac01582c5019e) (w 0x70c1f94515814a 0x212401487a90e8b 0x8ec1ea876f0f42 0x1af411dc423085e)) (q (w 0x1c72217c02f0072 0x178431e868517b6 0x33a23b7c1c30b62 0x10bc27b80b901ea) (w 0xe425b86bd0846 0x10be01780ab014a 0x3cc6df874509ed 0x1f1c3b487af0012))) (q (q (w 0x1af4217855b0f8a 0x2ac0528039096e 0x2e4674442f805e 0x1084237876d09ee) (w 0x1af4017842f0e8b 0xac1628039096e 0x36d2217c0a50156 0xd6421b476d8a72)) (q (w 0x70c18082fb0d0a 0x199429c8dba886f 0x156c3e387d5086e 0x14ac35e846f09de) (w 0x3643b444378a1a 0x2e4286855b0f8a 0xe4269843709ee 0x1ea616284b70d7a))))) (q (q (q (q (w 0x16c43328d8f11d9 0x14ac21b87a908ea 0x12dc35e842f09a6 0x145405280ab0056) (w 0xd6c42289ec885f 0x187438644378d7a 0xa1c1468e530c46 0x3d439e87430412)) (q (w 0xbc3b487dd086e 0x21142ac8039096e 0x14566b386bd06b6 0x134c311c1471351) (w 0xb1425b835b0a2a 0x1f1411d855a8a2b 0x108c1ea423b8ed2 0x1d1c3e287a70ab6))) (q (q (w 0x13dc05c80f50ed2 0xac28a842e8847 0x8ea217c0a50156 0x21fa11dc039096e) (w 0x34c11d45158c42 0xe425b8423005e 0xe425b8745005e 0x16943cf423b805e)) (q (w 0x21dc43c891d0d56 0xdae02f836a8847 0x274211ec05f0479 0x17c1b4455b80be) (w 0x188602f899486d3 0x281a332c05f1051 0x17c1a1474580be 0x1e7e02f882c8687)))) (q (q (q (w 0x24c23d4c05f155d 0x17c4cf47af80be 0x1f1e02f89a68f8b 0x2c2a3eac05f160d) (w 0x17c4fa47d780be 0x20b602f8b1a9053 0x2a12453c05f1601 0x17c1bd48c180be)) (q (w 0x5e02f801686f7 0x952475c05f1675 0x17c00e425580be 0x8602f8020803b) (w 0x310247cc05f1655 0x17c389491b80be 0x24c602f8c048e27 0x5ba499c05f1861))) (q (q (w 0x17c155416f80be 0x24e602f8aa68557 0x33224a4c05f1701 0x17c663495d80be) (w 0x258e02f8cd892c3 0x109a4b9c05f1871 0x17c6f2442780be 0x265602f8cbc92ef)) (q (w 0x378214cc05f0531 0x17c709499780be 0x269e02f8c58933f 0x31f24d4c05f1465) (w 0x17c50749d180be 0x22940b68cba80bf 0x1e224f6c84711d2 0x1dac5de82890482)))))))) (q (q (q (q (q (w 0xbe442480630582 0x1da43d58d711792 0xfca4f9c02f096e 0x21f40bc89f58f62) (w 0x108c4f689f30012 0xf2c0678039096e 0xb1411d84ef0ab2 0xe43b6487d8d7a)) (q (w 0x24dc767476d8a1a 0x145437082f516ba 0x8ec269852b019e 0x29405582c5085e) (w 0x12dc0f5802b0d7a 0x2a742378cf6940f 0x281c0e1876f1b7e 0x8ec269852b06ca))) (q (q (w 0x1af425b82f50a2a 0x33c217854b0072 0x294055802b058a 0xe475f423b83d6) (w 0x33da1b2c0f50172 0x2e407a836513da 0x10bc01c86bd09ee 0x156405582c5019e)) (q (w 0xac26980a50476 0x38321b2c4b703d6 0x1b64321868905e6 0x1ec4449817f0fca) (w 0xfcc0fe8bbd0f56 0x4012802d1cce 0x2ef41208780804b 0x212403182c10ed6)))) (q (q (q (w 0x383c3d58bc905f2 0xe435e80250ed2 0x134c295823b0ab2 0x27b41b284ef096e) (w 0xac16280cf085e 0x34c0f580a50156 0x29401580ab058a 0x160c43a402583d6)) (q (w 0x12dc269852b004a 0x29421780ab0a96 0x2e94144402583d6 0xe439e8a3103e6) (w 0xa241218bcc83e7 0x1a2436e831f0f4a 0x372c0f98b6705ee 0x1d9c00887630e7a))) (q (q (w 0x932121c0390e6e 0x24c3c28e9f027e 0x1c1c17e81bd03de 0xe43a186890dba) (w 0x62c5e7853083df 0x1abc15c82f703f6 0x52c0548166849b 0x17340de82470126)) (q (w 0x1b7418f820103fe 0x90c126868903de 0x10c4223844f08a2 0x13441e580cf13da) (w 0x2e400887630e8e 0x5ec2118039005e 0x1da43a387510eca 0x21f427b80b901ea))))) (q (q (q (q (w 0x12dc01283cb005e 0xac16280390d7a 0x15642ab842f0156 0x960f580a50476) (w 0x124417e87090b61 0x14c41a582ed0572 0x27b40f981fb0316 0x1564067842f0d5e)) (q (w 0x1d9c5b383cb0476 0x36fc01c8a9d0e6e 0xbc01281c30d7a 0xac05280ab058a) (w 0x1ccc688409383d6 0x24c43a886b1356 0x29421780ab0a96 0x27b443d409383d6))) (q (q (w 0x2a7404984d30e96 0x8ec2ac80250386 0x12dc162842f019e 0xe405580a50d7a) (w 0xc72012c1eb0056 0x93434440938582 0x28c404987bd0512 0x1d9c39e874716ce)) (q (w 0x802054c0390e6e 0x52c0b08a31052e 0xc7c11083170342 0x6f417b86890f7a) (w 0x443b187470152 0x114401c87370ece 0x35c40bd843109ee 0x15342a985510e8e)))) (q (q (q (w 0xf2c06780a5004a 0xbc3b4878b09a2 0x7ac01c80ab0056 0x13da008c6bd096e) (w 0x12dc00880f513e6 0xac01c80ab0d7a 0x7ac05280250aa2 0x22940b5879e8023)) (q (w 0x4442388f111fa 0x7ac05280250aa6 0x21fc11188788023 0x2f7434440a990d6) (w 0x1eac3d9817f0f3a 0x211427b81bd07e6 0x2407980bb1b7e 0x1af425b80a90022))) (q (q (w 0x1544015854b0156 0x7ac05280250aa6 0x111c6f68a308023 0x942a685510862) (w 0x2d9c01484d1014a 0x36fc54e87370ece 0x70c05580390d7a 0x52e0f5802b005e)) (q (w 0x2a740a584250eb1 0x1af400881c31b7e 0x10340f5802b0072 0x12dc5208025096e) (w 0x11804a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,10779756650938334606390874889960962898313741484036),(3,1491011),(5,1126034063100706877),(6,35738289143825),(7,4353872999243007352887),(8,3837373175128784371753),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,3837373180076721086505),(20,67959174866354879753200827082698178566),(21,50778721796989554121949225),(25,62871669684270893737582734),(28,67),(30,1153061708312076351),(47,77076031587433920668647574),(49,98531291680769657035685929),(55,14905541226988472442897),(56,90713736257556),(59,17114603703),(61,959381083127947397),(68,125908377288852),(73,4353872999242873102374),(82,6198574434810541547561),(83,8264879988141621428276),(84,8191165085936045785140),(85,6198574430962116370473),(95,26297162090371741957390355),(111,1153061708850012367),(114,9002970490152766840979),(137,119989023840511190087385094),(138,14899929223),(149,121506840191070),(150,1026908682682105910),(154,1148540514352070819),(156,1153061707709137092),(157,990890882524545076),(162,9445741894110068604982),(164,9076870068535266394319),(166,14430101639),(173,127557107744904),(183,1153027619626958993),(185,860279345967980597),(188,222108194734179),(190,9261373532570748764310),(191,216060880781411),(192,130857387729111),(206,722988418740655753939327975428),(207,10773348923201055662084),(215,17114579127),(218,810742502202318980),(219,1026915284316102788),(220,1026919682631049348),(229,10846928735012546469894),(230,10847144907794660253702),(231,9445764411013391097876),(238,127008962699430),(241,819750800968704134),(242,436884902143926289),(243,1035923583082487942),(244,1035927981531652230),(252,14905536732736371826736),(257,114905475432513),(258,117110941851817),(259,1108003719927357575),(260,35738289045525),(261,53332018733109),(262,121502545199169),(263,9408915964908889538722),(271,572017632124526614),(274,8264965586776614797408),(276,168385269409064984184742234307065639696247093966831657),(277,30830597092504843537399812),(280,9003038032051945513128),(281,90713400713236),(283,1148553160011006142),(286,102266259734690),(292,810742502202318997),(297,66800826099900788803485832),(298,77380255457339521436598434),(301,1071984268623061157),(311,140202632290487),(316,8781695141208258961583),(318,140203236565207),(320,46733271162933),(321,3006791),(327,15369535652),(330,35665710034617308832768041),(332,869296994543542434),(335,436895898266763281),(341,106115355779234),(366,12282232980),(368,468429893160902701),(370,103366241058964),(375,9445602259984048193684),(378,141295700672576),(380,35667148993257142550298631),(381,34088551759894),(385,2576168112700570624422407651729452),(386,91816603738213),(387,104465886920854),(391,1107989974220185750),(394,8191165085933495566388),(396,14905252968024146075666),(397,17247764544),(400,141304357716032),(405,4353927053985890770982),(417,869298644079460514),(420,1153027619627049120),(433,11732696745459514335290),(436,106115691282594),(437,1148524020670759074),(442,1153045214430617760),(445,1148544910854791304),(451,3837377684775725842509),(457,9445881505702946013238),(463,17614096576439607659654618920056406020),(467,617050326775963686),(468,13429698115552707969092),(469,9445602261084499468448),(476,80273342496835),(480,125359158239381),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(487,414377900129812485),(489,1459212464192790532),(490,1459221259950268420),(500,17114652862),(504,1468220762757849094),(505,1468229558850871302),(513,122060220784775),(515,1035945575865442438),(518,53332018872388),(529,882804489857040436),(531,125909182636167),(534,531458844850053158),(536,15053020595190753755202),(538,923326993851793540),(539,21103604038919223993110154757191942148),(540,932334193106534532),(542,4353900032388126728239),(543,986377388634980484),(544,4353873005292334759986),(545,119860593524899),(548,53332622811168),(553,4686022498754864357455),(558,140751247286460),(559,108313439215748),(561,756685010942066728),(569,140203236565158),(588,1071978770998018193),(594,112713230590085),(601,3173137230899041058820),(614,981902380739747986),(621,463926292795531271),(625,120960574849172),(629,1153051261744619668),(633,51682885550102),(636,140753327849660),(637,69521167678161807717236870),(640,122060220711062),(643,123709488226454),(648,1837537925454864445),(649,52232909922324),(651,127008023134358),(652,67793203943234449202328811394956599318),(654,74357940935342691024781490),(655,38387748641262869798314016),(659,16845594770),(685,9445746390018014355616),(686,311992929939422362203222278210),(703,864791745916813376),(709,1153061709118496958),(711,1004356049392238624),(718,572010485164728352),(721,99515802632276),(723,15436906723),(725,77077323035185854888591424),(728,35667370430758767548620841),(734,122407539720160235898421252),(735,1315888263718934519309604655732203339942871044),(736,1031424932129833108),(739,1062977070777794724),(754,6161744005855072501830),(755,633902378359536635932738773170),(759,1071984270166769830),(761,125906229469331),(778,807172572689305748030863581190),(783,17114652855),(784,9408708771837568688293),(785,51131653275669),(786,262474724200294771623815618598),(788,200118431744044),(791,9003056068993060610221),(801,1648378493358686254),(802,1648386740299874350),(809,553978492321488928),(811,1144045712428351662),(817,120960709206164),(818,1040435979809554582),(819,14899929286),(827,69826371108926),(828,1071984270166614182),(829,69825297104947),(859,15100993672),(877,8275537590727082831315641160974398),(879,999898631535157302),(885,74357940935341591244529842),(888,3837377684775725506565),(893,1153061708313116883),(895,67624126308374),(904,4538430527368699109414),(905,9408947493955041632418),(910,1153061708313116862),(911,113260906021007),(912,1044934630695026821),(923,1751936540138848260),(924,869295345544593568),(925,1769950938648330244),(926,1787965337157812228),(927,1153027620096827559),(928,1751958533056086060),(929,1823994134176776196),(930,74357940741665912989597844),(931,1842008532686258180),(932,468429892288651341),(933,32039965697034236815646726),(934,100617462030469),(935,3350793),(937,1843422),(938,8301967182757513920662),(940,17282053281004062463399841271317151750),(941,17248010336),(942,16442359860),(943,3350807),(944,141299324551220),(948,4382257062070446531857147118358209369043255300),(949,3252517),(950,38085074460002242699894862),(951,5192928275054600061115000326381609),(952,1148522920622260288),(954,3252519),(955,88307766529106026994795783247203660556241236153147399),(957,3350823),(958,1769972931565568044),(959,14646976032994075500562),(960,1783483730447679532),(961,31435797989182994966487072),(962,1819512527466643500),(963,1842030525603495980),(964,32038895664264827462058000),(966,32040223973969267557703684),(967,14352044320389790793794),(968,14499618272979467206722),(969,14942340130748496445506),(971,1148541062429278262),(977,3252549),(980,1153027620096721056),(982,3252551),(983,9445881510652762488994),(984,3318087),(986,60480052568102),(987,56631627014151),(988,14610298737421724516418),(989,1319612968828518444),(991,32039854998555396720312336),(992,3318097),(993,9261364533069216522436),(994,105015844151461),(995,1148522920622260386),(996,1153061707440578750),(997,30239925518358),(998,1769983931044282426),(999,1819523526945357882),(1000,127005875388591),(1002,9445746381770133438626),(1003,106115557081250),(1005,15100993684),(1007,106115624304816),(1008,80273342496875),(1009,756685010740740136),(1012,1026900988382969956),(1013,954843394345042004),(1014,864771401797632064),(1015,1143994578694602878),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,1108012515215138985),(1021,140749636509869),(1026,15973785825),(1027,810728206269186100),(1033,1315884179831807271071589527514254725945016324),(1035,140200686092433),(1037,1148544913740587177),(1039,114905475432480),(1041,56631627399206),(1043,574474002033395896488501248134),(1044,103915996954786),(1046,77380661402821424854696098),(1047,1040457422433869993),(1049,1153061708849987647),(1051,81917307691044),(1053,125908847075538),(1055,140752857825467),(1057,141299458768950),(1058,531472588946726931),(1061,15503909011),(1067,8486470663287281696936),(1074,864760404130660406),(1079,3984965149811403989012),(1089,463926292795170823),(1090,3984965149812410720297),(1100,3837377668281373466665),(1107,9445881487560401133730),(1110,15503990919),(1112,2150098844208105591415721020260358),(1114,125908377272456),(1116,73752887527039391577047177),(1117,9003038028203050582164),(1118,15369773189),(1120,9408663734191759048854),(1121,887309742778802308),(1122,35737685065760),(1124,8560329705973257527465),(1130,8412728728486946447528),(1136,69826371084375),(1141,77379665039928123897168032),(1145,604186073912036976261136760926),(1148,1148539963052564642),(1151,3689691126247949647876),(1152,2393537278867217863065048172249092),(1153,463922444504834070),(1154,69825297276990),(1155,8523332619641111781512),(1156,51682885394454),(1157,531458844581601302),(1158,1153061708178882773),(1159,50583374045204),(1160,1148539965200285846),(1161,17114521810),(1162,10134519894),(1163,436899746557763616),(1164,117112082702469),(1165,1148539965200048290),(1166,130304208306228),(1167,130306355789908),(1168,1153057310669373660),(1169,15100723336),(1170,12953239688),(1171,4353927054535982620742),(1172,1148552060163596476),(1173,120960574963893),(1174,77379369779402712726274088),(1175,8117432152836601970752),(1176,9445858967912862564514),(1177,9408947497253576622242),(1178,140204108906684),(1179,140202498072757),(1180,1148524019999588512),(1181,1148541614803034285),(1182,9261364533069014925476),(1183,82472499675200),(1184,495452590638030889),(1185,140200014921878),(1186,1099005867797004484),(1187,9003074083391570215081),(1188,1148524020670832802),(1189,30240126828564),(1190,135255031472338),(1191,1098994319703179412),(1192,53332018757652),(1193,1099002018432434381),(1194,1153061708715884732),(1195,69823350923296),(1196,15101255815),(1197,463926292258414633),(1198,1148544911525945506),(1199,1026943867390058592),(1200,106115154329760),(1201,1148524020133806240),(1202,127005338443912),(1203,120960574922900),(1204,1153027620096778400),(1205,140752589652128),(1206,756686656652083240),(1207,140752858087612),(1208,1143996227424780340),(1209,8043748802220791185540),(1210,262470492037476332793191841836),(1211,77380476926372390133678242),(1212,1148549309572554914),(1213,127557309087889),(1214,1153027620231151785),(1215,968383332164452484),(1216,9445881513402212679855),(1217,15053034108739421585474),(1218,1153058958325850293),(1219,140754602696880),(1220,1108020212937572502),(1221,125908847091925),(1222,1148522370866495638),(1223,15100993705),(1224,855784545856962695),(1225,47834460618772),(1226,9445881514498435940514),(1227,123709689569415),(1228,77379702055028306273009833),(1229,2150190453584585897409895756611588),(1230,127557107761288),(1231,1013429776952729733),(1232,3136189716049103593478),(1233,69822808711137822655037572),(1234,855784546259771542),(1235,981897982156251301),(1236,1040433780048076967),(1237,810736450055700532),(1238,468430992873914404),(1239,127554691555464),(1240,140752253198397),(1241,171519096013803526668150402454281982623748),(1242,9408852891972372971662),(1243,123709488152726),(1244,572022030372397118),(1245,1044961022799421613),(1246,116010759012502),(1247,56631627382820),(1248,999920078253867162),(1249,4686022498755333857335),(1250,11342733448),(1251,1044930232648515720),(1252,382843355748802580),(1253,140754602959056),(1254,127005405552775),(1255,1144045712428294318),(1256,9408947469215828779170),(1257,140753327849651),(1258,1153027620230996128),(1259,1153049061915730089),(1260,4685909891719199383574),(1261,968374537145335958),(1262,1098981675319574661),(1263,1143997327339405366),(1264,106114214838408),(1265,87970997764241),(1266,88515048603696),(1267,571992890495352870),(1268,1044961022799683748),(1269,45633759518740),(1270,815232903595950144),(1271,1153061708850118878),(1272,262468981064678267941168398340),(1274,1824013929413140486),(1275,1040432131183288470),(1276,32989040255012),(1277,262473514794756239832709087236),(1278,572010484829143110),(1279,9003056068993060806852),(1280,531458844581601318),(1281,571992890495377446),(1282,117108055801989),(1284,75566866777478066511241399),(1285,604186074354943536038968729682),(1286,3837377660034230853670),(1288,10738647061),(1289,50583239802933),(1290,53332018872373),(1291,8560329682331811217544),(1292,423386199433461815),(1293,9445602264932790042685),(1294,77380034150470326601253037),(1295,1153052362061512877),(1296,1148555905367113890),(1297,114905475416096),(1298,414377898519330836),(1299,55529833930793),(1300,9445858999802458243245),(1301,81919790981188),(1302,1098981675453816996),(1303,11342708886),(1306,860257356004376686),(1307,67623992074260),(1308,35667370430758767011749926),(1309,1098977826827509908),(1310,9003056068993060544676),(1311,1044935730676441223),(1312,53332018872340),(1313,53332622876704),(1314,609126650398519927660924878935),(1315,1148553160883396798),(1316,1153061708850118846),(1317,531454996156563478),(1318,123709488275652),(1319,8560320698775009263749),(1320,1107989974219931699),(1321,9371909852130196578344),(1322,75566940623001156706558099),(1323,1044961022799356068),(1324,53332153114644),(1325,7674566190327676371077),(1326,53332153114677),(1327,87970863448087),(1328,936841641964216462),(1329,1108007568822427798),(1330,454899300049502253),(1331,1228945),(1332,135254628819094),(1333,1108007568553975958),(1334,11342708884),(1335,117110136520868),(1336,292766963879641105),(1337,2150190453584401461496005454520324),(1338,1013430876867526816),(1339,120960573808661),(1340,1098996520874180756),(1341,486445941139071012),(1342,1040456870329131143),(1343,1153052362061488304),(1344,134153036538019),(1345,32989040254996),(1347,7674638264415596716168),(1348,123708347285640),(1349,981897982155816976),(1350,9076811512392852299974),(1351,1108009218089869510),(1352,118210789040275),(1353,1098981675319574549),(1355,4353927054535982620710),(1356,1107994922022486151),(1357,314470321470415540720478142508),(1358,35667149065317486306836487),(1359,140750441922748),(1360,46734747664437),(1361,69521019978091384634785926),(1362,11208491143),(1364,1153045214430601376),(1365,140752589529248),(1366,1153058959935774781),(1368,140752589545632),(1369,14429905059),(1370,1153045214095073440),(1371,74357424264358147099336872),(1372,10738647173),(1373,118211795378312),(1374,292763115857453076),(1375,140203236565190),(1376,1031427681311695017),(1377,114362497957957),(1378,1148524020133937318),(1379,4949452701291341344343972727504932),(1380,38387232159441056772317225),(1381,140754267447484),(1382,9076843046387410083975),(1383,51682885672982),(1384,117112082825397),(1385,636364051456599911014700556424),(1386,124807187701924),(1387,124806717800596),(1388,118211795779765),(1389,9408911461862038323366),(1390,1013430327111630998),(1391,9445795929613512597664),(1392,1148541614467629206),(1393,1153061707910340784),(1394,1040432131183132807),(1395,1153061704621768879),(1396,1107986125795221654),(1397,9261089783251350077590),(1398,1040435979809628310),(1399,123709488275639),(1400,1044962121102721159),(1401,999899734335553686),(1402,9445602261084432236694),(1403,77075773324009688204820582),(1404,468430992873930790),(1405,1099008066215968891),(1407,15089819494550180372486),(1409,1148544912331382946),(1410,959359089606967336),(1412,59380540940324),(1414,123708347064456),(1415,9445881510650816422063),(1416,9076870068535266418886),(1417,106115154362518),(1418,77380661402821425928437922),(1419,17114259637),(1420,9445795941160196800676),(1422,17282012711237326575327518455906025508),(1423,9445881513402213130416),(1424,9445881513402145570985),(1425,8560113498003617153156),(1426,8117526758669507674244),(1427,100617059377302),(1428,63777589254200074196631684),(1430,4949452701291341344346171952111714),(1431,824251100920053800),(1432,17613609726801645310645872814238875652),(1433,69822679752751),(1434,454896551270432809),(1435,9003002017000365129797),(1436,3837386668332997222436),(1438,743151119899574340),(1439,1153061708849987774),(1440,9445759907413227905192),(1441,752191854459879465),(1442,869298093987987519),(1443,94295173384147594238269061796537849614020264925143046),(1444,4685896383670841393178),(1445,1130538760830238870),(1446,17614299425298978765985462970919084038),(1447,35737685082148),(1448,53332018855968),(1450,35738289045521),(1451,53332421550148),(1452,69825498669088),(1453,572010485097603104),(1454,990897479594278976),(1455,17114521790),(1456,140754602877118),(1457,1153061707239317694),(1458,106115690905654),(1460,1153055659790926011),(1461,7674777876553801015436),(1462,17114521793),(1463,1026918033095172228),(1464,35737148137504),(1465,292763115588943889),(1466,35667149065325183895003177),(1467,1013431976714690720),(1468,8560284662830829052040),(1469,9445858999802458120380),(1470,14295908557),(1471,981897982156210240),(1473,4353679326865501896711),(1474,1144034165945630846),(1475,1148553159809441982),(1476,68010268644528307246350356),(1477,4353900032387388465159),(1478,141301539963061),(1479,1098999269653364757),(1480,17114521813),(1481,118211393142934),(1482,572024230804594735),(1483,81917978796085),(1484,1148552061237338300),(1486,4021795574921199894572),(1487,13466600604851732316226),(1488,4021795574921199894577),(1489,906210496653208160525018054702),(1491,127008492937429),(1492,4021732513529488326700),(1493,3099395315889445421062),(1494,1098981675453816980),(1495,140204243271902),(1496,140204243214558),(1497,140754602934455),(1498,58830852235300),(1499,140202632470718),(1500,131404324577447),(1502,30239858483222),(1503,127008694124740),(1504,4353679326866038972454),(1505,47834460635158),(1506,122106193731489567393259552),(1508,391858251249369095),(1509,4353900032388126400519),(1512,486445941273698340),(1514,35667149065323536439697440),(1516,9445701345220747591734),(1519,9445881511203122577584),(1520,486445941273698372),(1523,17247526976),(1524,9076766462650871070886),(1525,968378385771675814),(1526,9445723861023552995476),(1527,69826908086366),(1528,572022031244877918),(1529,69825297129531),(1531,17248010304),(1532,3431436709216217350150),(1533,810717208602132532),(1534,35737684967444),(1535,100616052572296),(1536,140203236540631),(1537,4353900032388327727111),(1539,35738289135648),(1540,4686022498754260246607),(1541,454899300049428500),(1542,108312969494662),(1543,468396903785209861),(1544,1026940575633997924),(1545,414377900465856589),(1546,1153061709118496990),(1547,127008023158934),(1548,463926291520102436),(1549,675614714923229234),(1550,633891797970984509971146514500),(1551,3837386693623241170985),(1552,869294795519344656),(1553,9445795929612170174575),(1554,1144020420103487504),(1555,58830852235332),(1558,423386197419933718),(1559,92919471194260),(1561,604179122219522228625630871684),(1562,140202498031797),(1565,14905446628855839596585),(1566,571992890025566240),(1567,9076843046387410460847),(1569,17114243245),(1570,981902380337037398),(1571,21103644601263457654040081686669410348),(1572,118211594346631),(1573,8560316187477793742984),(1575,127008023117960),(1576,126459138875433),(1577,1035953268285317136),(1578,454893802491289620),(1579,123314344747336099095494722),(1581,122408425186410819356295234),(1582,572024230267830327),(1583,1004420928631717972),(1584,74357498236005667501957255),(1585,127557241962632),(1586,1004420928095387712),(1587,3837386691973973729321),(1588,121502545199136),(1589,463926291520200745),(1590,17114603740),(1591,118211795656837),(1592,1044949476517675141),(1593,127008492937366),(1594,135254360342735),(1595,8560316187477793636484),(1596,4990076940713688697035309785858180),(1597,609136625549358428175966994566),(1599,127557309087877),(1600,8560316187478465282246),(1601,936857587298787463),(1602,8191322751502737924134),(1603,122060220588167),(1604,8523395679379461947524),(1606,140754602860749),(1607,936844940499099788),(1608,1153061709118619823),(1609,9002961470857877422228),(1610,604181540181999570305777287332),(1611,127557308579911),(1612,3911173669917072728105),(1613,9003074085041039106244),(1614,1468220762757849127),(1615,463906499438460975),(1616,4353895502396998729735),(1617,4353900032388126875727),(1618,140202431144134),(1620,959375034069352613),(1621,1098984424098644116),(1622,230282539526695494737429979142),(1623,53332622876737),(1624,571992890830938144),(1625,515044718053547161498277707908),(1626,67102983767830900373586054),(1627,6678478047391253561384),(1628,12148015237),(1631,1126034063100747996),(1632,69825498636355),(1633,123709353918612),(1634,140754267447516),(1637,9445777926760882086064),(1638,30226134173690329695305732),(1639,981901280825409620),(1640,7932856639454627004456),(1641,1108007568553951415),(1642,454892702778163205),(1643,855784546259615879),(1645,1148548762366910654),(1646,99516540919941),(1647,454899300049461268),(1648,950348591616041092),(1649,1187975),(1650,756687759519809576),(1651,9003042531802678108308),(1652,30225949706249592599789572),(1653,10738630791),(1654,51682885648406),(1655,83019436843093),(1656,1148553160883445982),(1657,1153061708313116735),(1658,81919790997589),(1660,1153049061915730065),(1661,572022030170832955),(1662,959370086871089300),(1663,9003074085041173471396),(1664,1108003720128938134),(1665,74357424264358147099312296),(1666,35738289086496),(1667,140753327849533),(1668,1099004217925476562),(1669,1153051262080164028),(1670,1153051262550024368),(1671,4353895502396998885398),(1672,140752589668512),(1674,25994783133581884581265412),(1675,123709958095041),(1676,34088551882774),(1677,1098999269653364869),(1678,35667149065299893718212646),(1679,1153061708313141438),(1680,4501537032622733451317),(1681,604184865318429929681886445700),(1682,53332622934081),(1683,572010484829167681),(1684,1153061707239112879),(1685,77380661294717441678770326),(1686,70126147096801536703266948),(1687,140754603008175),(1688,869294243817717814),(1689,9445795942808658780335),(1690,5704802357),(1692,47834460618805),(1693,140752589668572),(1694,53330676531260),(1695,53332622876689),(1696,9408938480159858024626),(1697,1040435979809603750),(1698,35737685082132),(1699,35737819324436),(1700,46733606690866),(1701,127558449922184),(1702,140752253788333),(1704,46733606707253),(1706,15369674899),(1707,10738647175),(1708,1040449725517054102),(1709,12282232967),(1710,9408911461862038323398),(1711,12953223304),(1712,11342626964),(1714,140754602811582),(1715,38387232159450402621153321),(1716,15100805213),(1717,17114775727),(1718,1108003719927685270),(1719,10067542161),(1721,1098995421161300116),(1722,14462468055461750177808),(1723,292768063391268881),(1724,1108007568553951367),(1725,1099005867797004452),(1726,53331683287072),(1727,42207613812700226822530504338493456438),(1728,81917643235378),(1729,1044935730206638215),(1730,1044953324808372359),(1731,15101296800),(1732,14430150861),(1733,1144032512986611838),(1734,125908847075509),(1735,1843420),(1736,118209647952019),(1737,127557309071529),(1738,1144006672785416293),(1739,35738154827793),(1740,9445804952206936891567),(1741,75566866799975165537697860),(1742,9003056070092773687460),(1743,116560313360519),(1744,262474118076930293647676858374),(1745,571992890830938160),(1746,140203236311206),(1747,2576128490155799620174094440783916),(1748,1153061706366836926),(1749,114362498449541),(1750,1071984270166909094),(1751,4686004455216075153430),(1752,604186074354943536044875022504),(1753,999887088542466111),(1754,311992929976338370547801489474),(1756,1044931332160127112),(1758,1153051262549876912),(1759,531472588476825619),(1760,125908511531215),(1761,1062977070777794597),(1763,7932955736241568268438),(1764,66800826311576018939420808),(1766,1044962121103302792),(1767,77380661366800326631866544),(1768,17114652735),(1769,17114636508),(1770,6161744002556537618502),(1771,5963320608758734235036160794886150),(1773,14315123789751604518916),(1774,123709354033348),(1775,119859586490514),(1777,118209648001171),(1779,12752183462),(1780,67103426629303556386209934),(1781,21103746035597721608254844369900052517),(1782,53332488618001),(1783,1468229559052197894),(1784,82473305383048),(1785,572017632325853246),(1786,84024698282161779601981458),(1787,1108003719927611575),(1788,959366238378991749),(1789,17047142519),(1790,1108003718115508390),(1791,14362787959),(1792,77078245480481981489201327),(1793,127555161366694),(1794,106115020128404),(1795,122060220211335),(1796,127008694296791),(1797,1153051262348558512),(1798,4686004479955556556822),(1799,30830486412040401280090116),(1800,2576128491667288936085707345477676),(1802,140754603008225),(1803,252559716987521837668862312452),(1804,1035953270835454006),(1805,262463237744553761983627837444),(1806,418867754385711137),(1807,17614096561584327188230061121174118446),(1808,144295842370696156140246925981062556663840),(1809,792726454291169425),(1810,792726454156722215),(1811,105007723020320),(1812,247607956756593339174915981316),(1813,262460819745340580137078677510),(1814,572017631654699070),(1815,1008926177124515936),(1816,140753462165709),(1817,262470492037476332790507159556),(1818,122105418783588137889505312),(1819,1153052362329686185),(1820,122060220588179),(1821,1153049063325302960),(1822,1153049063325442224),(1823,77380255529416909032882364),(1824,454892702778335252),(1825,17047535735),(1826,14161494171),(1827,1108003718585311410),(1828,118211661512887),(1829,2028404386586195586886435954900998),(1830,14905541226988472623148),(1831,119687567288493311217205314),(1834,14765695109),(1835,990909029970133125),(1836,123700763050004),(1837,262474119257666047147430658054),(1838,127007553274052),(1841,118209782218888),(1842,140752857989296),(1843,468400752277233669),(1844,10738622600),(1846,572022030170824763),(1847,119989097627488584571437060),(1848,110016086962603933848379412),(1849,1153058960138141884),(1850,9445881521099197178046),(1851,243207025469734916),(1853,81917643251765),(1854,3837386668332997222408),(1855,463904850171043881),(1856,50583374045237),(1857,4353854987594686193683),(1858,1099008066820260036),(1859,1062977070778040484),(1860,15089679871965743341574),(1862,127006345191605),(1864,6161744005855139651654),(1865,74357424264358147300638888),(1866,1026889990984695862),(1867,8412674664949647474820),(1868,210471267547026247648842784786),(1870,53330676514864),(1872,2089185),(1873,9076798001592157913238),(1874,2028404386586195586889184733970438),(1875,7342691439533838475398),(1876,53330676531248),(1877,4686004471159463534630),(1878,105009870544944),(1879,572022030170808375),(1880,382843356084346900),(1881,172881056005563541084963187352185109266436),(1882,11342708759),(1883,123158255108150),(1884,53332622811201),(1885,31133566525269388095316006),(1888,243207025671061508),(1889,247613700556306142509884555268),(1890,8449626720783950127268),(1891,382836208453361669),(1896,8265132243051229216820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d1c0b189170861 0x18a0a5c02f0072 0xbec2238593071e 0x3d40e0877709ee) (w 0x12dc3b487ab0296 0xac01c80ab0d7a 0x7ac052854d0aa2 0xbc26880250022)) (q (w 0x5fc3e6868882cf 0x5ec3d583f282f7 0x2ec42284f706aa 0x12dc0b3800901e6) (w 0x154c2a8802b0d7a 0x7ac05280250a9a 0x1b345d841678022 0x1a220bdc8fd11ee))) (q (q (w 0x30ec3e7839b05e6 0x59c206400f801e 0x942a9817b096e 0x59e0f580a50a96) (w 0x5e471a800f0051 0x14cc62b87930eee 0x59c26a84d70b0a 0x2ac35e84b702f6)) (q (w 0x1544015854b0072 0x7ac052854d0aa6 0x164a007c0250022 0x14d40b184d3199a) (w 0x1d620b3c039181e 0x59c26a84d70a66 0x3c0e18dbf153a 0x12dc01580250022)))) (q (q (q (w 0x3e0f580390d7a 0x13da008c0fd0449 0x1b543a2402587e6 0xa140fd402b8206) (w 0x15fc44041678316 0x5fe3948d1082f3 0x68643a879711d9 0x1e120f7c017100d)) (q (w 0x2b143f941f386b2 0x5fe0bf889483ff 0x88625b80d309a9 0xbe40bc818b1c09) (w 0x154c727873d062a 0x21920bcc54b0072 0x1af40bc8bfb1a62 0x34c416e88688447))) (q (q (w 0x1abc015422582d6 0x21ac41288811146 0x1ee439e8883044a 0x5e411185570ab2) (w 0x1af41e883cd0442 0x7ac01c80ab014a 0x12dc26a80cf001e 0x92015c4b709a6)) (q (w 0x9600480f31026 0x63c03182650f09 0x220c27b82c105f6 0x3d45e481c105f2) (w 0x1e4c3d680250e7a 0x1af42a8854d1c9e 0x24c1b18eba82f3 0x1af42d089410386))))) (q (q (q (q (w 0x88e54088ea8443 0xbd4112c34b0d5e 0x2dfa054c0a902d6 0x14f42a2816d1562) (w 0x2a45ae889f05ea 0x152c0f584b70442 0x8863cd80a98b52 0x9943be87990151)) (q (w 0xbec0c7846f00c6 0xbe444184f70582 0x1cf407a8bc90382 0x34c35e82210f5a) (w 0xf3401c83d102f2 0x3c25b84d509a6 0x7ac05280ab0056 0x63c1b08e1080c7))) (q (q (w 0x70417c82c105f6 0x1ee439e80f51792 0x34c03185570ab2 0x135426983d1079a) (w 0x29435e84b70056 0xae00781eb0072 0x2dba031ced1113d 0x222c05387390082)) (q (w 0x29e0b58d3111aa 0x29c054cd1710e9 0x88607087ec814f 0x5b46ad8cb90246) (w 0x21ac440889f0206 0x2ac29a85a9014e 0x3c0f580a50a96 0xaa053c02b0a56)))) (q (q (q (w 0x152c68b423b8a6a 0x14ac11d8063014a 0x90e0f580ab0056 0x220c1c386f11025) (w 0x1af425b85a112b6 0x22a2126c00f0072 0x18c121886b0b56 0x8ec295854b0156)) (q (w 0xac28680a7049a 0xb9a031c1eb014a 0x2f2417c82b90316 0xf44012873c8487) (w 0x1eb4121874b09ae 0x1af425b85390f72 0x29c015850d0072 0x2940318559001e))) (q (q (w 0x2a4357834b03d6 0xac295854b0156 0x960f580a50476 0x227c0b68d690055) (w 0xe72012c23b004a 0x7e4344400b8016 0x2ec5a38e5b0b42 0x1af4760814b09ee)) (q (w 0x194a015c0390f26 0x301a031c7cf066a 0x18c344877f0632 0x2417c85ad02c6) (w 0xf3472787930056 0x12dc26a84d307a2 0x3c01c80ab0d7a 0x2942a685530aa2)))))) (q (q (q (q (q (w 0x2629a802503d6 0x134c1e883cd02f1 0x3c01c80a5096e 0x2629a800903d6) (w 0x22ea015c7251a75 0x2254031c2c70206 0x5c01087f2814f 0x272c55889970153)) (q (w 0x60c45340bb82da 0x2ec16382e905d6 0x1c94015853d0a8a 0x2ac35781a1014e) (w 0x242d480a50a96 0x12dc0f584d5019e 0x240558bfb001e 0x5a440640a783d6))) (q (q (w 0x40c45c806f023e 0x1abc0f5888b058e 0x12bc421859a8177 0x152c0b6806f1002) (w 0x134c1e685590f26 0x9405380390aae 0x294004800f096e 0x34c39e417983d6)) (q (w 0xb1c175818b05f2 0x1af435780bb02f2 0x1e4c3dc83d10b52 0x155c26983cd0ab2) (w 0x135406780a70072 0x2400784b7004a 0x1ffa0bcc1eb014a 0x21a40818d6f00de)))) (q (q (q (w 0x155c2ac879302f2 0x134c06783cd014e 0x2ac05284b709aa 0x7ac012800f0072) (w 0x152c0b6817e814f 0x35fc49d8af682f3 0x11d427b892701e2 0x16a40f586bd08de)) (q (w 0x12dc0d081790eda 0x24053852b001e 0x2fec0f580ab014a 0x5e60f580090156) (w 0x20a411e86330df9 0x54c1bf83790a4e 0x1fdc0b4809502b2 0x1bc07080e7101a))) (q (q (w 0x40c29c87930176 0x1abc295888b1072 0xb1c45c8bfe80df 0xe46c7806e8177) (w 0x2400785a90a96 0x1564053850d0a56 0x940bc81eb014a 0x5b429c822880df)) (q (w 0x5e42ac806f10ea 0x2ac053852b0a1a 0x94052854b0072 0x1eba037c00903d6) (w 0x239c053c7231886 0x1bc052854b049a 0x7ac05588751072 0x1dba0bcc00911da))))) (q (q (q (q (w 0x239c13088831366 0x30d40bfc7af1052 0xe435e87231886 0x25520fcc8ed1072) (w 0x11843918c4302fe 0x142c06981f90a92 0x23b435781790852 0x1af4267883910ea)) (q (w 0x2942a580390156 0xf4426a806f0012 0x3c25b81eb09a6 0x8400e87f482f3) (w 0x152c3a9417f802e 0x5e60bc81eb014a 0x70c31e8cf31d75 0x1c942cc41f99282))) (q (q (w 0x20e42a580a68453 0x1d4c43a88e711da 0x5e4286824d0012 0x2ac052854b00de) (w 0xe7c21b400983d6 0x3c01c83d1079a 0x211405285590aae 0x7ac012800906b6)) (q (w 0x135a053c6bd00de 0xd6c05384d30c46 0x12dc012806f0012 0x5ec4a086de8013) (w 0x186400780a50a96 0x240f580ab10f6 0x2ec4e18890804b 0x16a426a80cf13da)))) (q (q (q (w 0x5b435786190c3a 0x23a40b68d6911d2 0x2443d80250aa6 0x7ac05280ab001e) (w 0x213a004c6bd096e 0xaec5e4400f81b6 0x1be06d886a804b 0x1f52052c02515fd)) (q (w 0x29e39a82b10692 0x2ae04386131a95 0x5e6010801d03dd 0xec41db82a506d5) (w 0x8ee06d887e82f7 0x5400d818503fd 0x17a0ffc01f030e 0x90e081805f8706))) (q (q (w 0xba431082c90531 0x1abc1a58a8105ca 0x5ec1a28298849b 0x20740b5817b930e) (w 0x25244be42898e4e 0x5c01087e2852f 0xed216ec997058b 0x1c9c0bd42f38532)) (q (w 0x2a04393829682f7 0x3a14bc6af0696 0x5ac26a80cf05de 0x1c9c00484b71032) (w 0x93667a824c801f 0x3c1268e810511 0x4040d487ee801f 0xba461782e50596))))))) (q (q (q (q (q (q (w 0x219c357834b19ea 0x8ec126c16b0012 0xd2c4b442f5921e 0xec41b38298862b) (w 0xa641d54317876e 0xc5e18b83450fae 0x20b2007c00f05e9 0xe1469442f59922)) (q (w 0xba418ec8290633 0x1b8462182f50d36 0x20945fb82f58d5e 0x243c067806f1152) (w 0xc7e1c2823c80df 0x3e007854b00dd 0x68c037cd6b1059 0x1abc17482e50d36))) (q (q (w 0x2746f481588693 0x12dc05243638202 0x1cf407a8bbc814b 0x1af41ac88450736) (w 0xe3e14887be86cb 0x30ba1cfcbcb1bad 0x5b453643ab82ba 0x10be2ec81cc8853)) (q (w 0x2c3221bcb1710cd 0x18ac2e34451810e 0x90458e44758c1e 0xb044ba82e1073a) (w 0xd940a58bc90d0a 0x24428816301a6 0x15342a8890f005e 0x3c26983cd1c9e)))) (q (q (q (w 0x223a248c039096e 0x12be1f583ef120e 0x26bc28ac72305e9 0x13dc3db888f0c16) (w 0x164c0a5848b095e 0x33c043816301a6 0x12dc48784d30796 0x2c741ce44af8d7a)) (q (w 0xba417583310316 0x2f2415c86850582 0x58c06983650296 0x243c01780cf0d5e) (w 0xf34727854d0aa2 0xe425b800f09a6 0xd94257889486cb 0x15342a8854b0922))) (q (q (w 0x111c4fd4365801e 0xe4248c1630b26 0x134c017854d0aa2 0xd94007890f096e) (w 0x272c55882dc86cb 0xb7629e854502da 0x219c42e87250056 0x12be1b2854b0012)) (q (w 0x23b4293c0871245 0x61c0c182ea8a63 0x160e21488ec8aff 0x1abc067857f0a29) (w 0x1abc2bf82f48b57 0x33c2d585828b9b 0x243c25783650a96 0x12be1c28d2a86cb))))) (q (q (q (q (w 0x10dc0e8837f1bcd 0x33c174857f1052 0xb1c3578009121e 0x1c8c09c436586ca) (w 0x1b341c28e008273 0x160e1058868886f 0x13dc43c83eb120d 0x21c07a84db0916)) (q (w 0x34c427814b0b26 0xf3421880a502c6 0xf2c00380090d7a 0x12dc1b284d509a6) (w 0x296007854d0aa2 0x160c052820b10ed 0x1242052c00f06ca 0x153405285a9005e))) (q (q (w 0x135426980070aa2 0x7ba007c4b7001e 0x2aac29e80fb0202 0x5b45588599185e) (w 0x152c42788750e4a 0x1354067800901b6 0x3e00784b706ca 0x8ea052c63d0e39)) (q (w 0xd9425b84d5001e 0x3c2a581ae801f 0x3c509887e801f 0x30d2007c4b706ca) (w 0x3a069c723063a 0x20e4069414b8a6a 0x206406941ef8a96 0x152c01581ee863b)))) (q (q (q (w 0x7be0a5800f0a56 0x21d21b2c0f11785 0x7be0f7800f0a6a 0xaa248c50d1b69) (w 0x7bc007852b0a96 0x1436083899083df 0x160e14e82a90479 0x258a2d5c613042a)) (q (w 0x1c8c0a2462183fe 0x194e0a5854b028b 0x1b7644f816b02f5 0x20e432982bb1a92) (w 0x7bc004814b10ba 0x194e3b3819e83df 0x8a236fc16d03dd 0x3c0f7852b0a96))) (q (q (w 0x10bc34441ef8dbe 0xdfc1bc823c8453 0x52c4638490885f 0x3e0f7800f0a72) (w 0x11bc27b80f10a61 0x219c35e84b7001e 0x3e0a581ef0012 0x101c23f84810e2d)) (q (w 0x33c1d5858c8297 0x184c20d41ef921e 0x278c0b087fc8757 0x33c429858d02d6) (w 0x3c429a84b709aa 0x12460078009159e 0x7be56780f103dd 0x1d1c2d685110d11)))))) (q (q (q (q (q (w 0x14e631e89268a23 0x1bdc33a82751051 0x1abc31884a31c62 0x15d42be8b7e8b5b) (w 0x160c32786708dbf 0x1bdc22b83471052 0x1abc37086310dea 0x124400781ee8e73)) (q (w 0x335428844918a6a 0x144626b82db05b2 0x10640b284b10ffd 0x74c04d80668e97) (w 0x13c402989a080cf 0x36940b983e88137 0x3c657849082e7 0x1d4650f87708923))) (q (q (w 0x30ba3acc18b0b69 0x15f47174763819e 0x173439c87658aea 0x33c2e6c8390e46) (w 0x2425b885d09aa 0x15bc16e831c8e73 0x15bc17a42dd8e4a 0xbd635787250afe)) (q (w 0x13540678d6105b9 0x12dc39c8acf01e2 0xb7600784910012 0x1d8a18ec3cb0155) (w 0x2b3c07884d502da 0x12dc16e884f10ea 0xb7600784910012 0x1ce600485cd10b9)))) (q (q (q (w 0x1cc03388291869 0x1ce407080e70fee 0x2b3c07884f107d6 0x1af425b885d1072) (w 0x19ca033c52b0012 0x1d8e25687398c26 0x15be40c856f01a5 0xbd4067831d09ad)) (q (w 0x2425b80670ade 0xb74295800f0922 0x19c636887480cf 0x19e24882dd0a56) (w 0x20e400486dd10b9 0x38bc31d86fc85bb 0x15d42be83310d26 0x22cc0a28cad1286))) (q (q (w 0x3c441c805f0dc2 0x135426b852b1116 0x1af427880531342 0x2b3c004885d096e) (w 0x354400780670922 0x516033849105ba 0x19a16ec2cf13ed 0x5dc31042f581b6)) (q (w 0x52a2b7c85310a2 0x35846cf845106f6 0x1b4427684cf010e 0x33bc37081771102) (w 0x52e004856f0642 0x52c190ceb5159d 0x38a20a5c0090ade 0x135c01882470a22))))) (q (q (q (q (w 0x3cc4a582d909aa 0x52c15d8025159e 0x2435e84b705ea 0x19c1688491001e) (w 0x19b20a2c039028a 0x52e30486470552 0xdee01c833b1959 0x135c26a849180a6)) (q (w 0x741624511896e 0x2a22b7caab058b 0x144427840a9803a 0xbd40078acf0d7a) (w 0x19e0338145096e 0x9320a2c3670479 0x21fc45488ed0a6a 0x5dc190424d80ce))) (q (q (w 0x219c007824d05eb 0x93603388a90012 0x19c1268a5d11d9 0x219c00788a905ea) (w 0x27da126c0670012 0x32bc29842f5858e 0x2b3c078800910ce 0x3e033800f049a)) (q (w 0x182c4fb86a51191 0xb2c3578caa80cf 0x47c03f80750fc6 0x154c56780f102d6) (w 0x9360678009109e 0x48c65c8ceb19c9 0x93442e81770a23 0x936004884f019e)))) (q (q (q (w 0x12dc26a852b1a2d 0x2b3c0788cb68a63 0x5dc65c85310a96 0x213c1268a5910ba) (w 0x3c00488530012 0x62c31385b4849b 0xc5639983148a63 0x8a2310c1d10479)) (q (w 0xbfc180870706c2 0x18ee18d87a88453 0x1a4e007855302d6 0x1a4a36ec101127d) (w 0x1abc54046938696 0x227a349c6930696 0x1d9e00785530852 0x1fb43b4c101145d))) (q (q (w 0x5b43b380e101ce 0x154c1268693113e 0xa941b44693801e 0x1f52152ca9f076e) (w 0xa941a683450532 0x26ac43587678e66 0x154c349881d10ea 0x512349c24d001e)) (q (w 0x14d40f7414586da 0x7bc41c863a83df 0x9340b5834b062a 0x7bc44f463b8d26) (w 0x18ec349824d02da 0xc86349824d0642 0x21d231dc1ef1355 0xc84349824d03de)))))))) (q (q (q (q (q (q (q (w 0x2074435863b0ece 0x7be12686930642 0x2174126c16d0a21 0xc86004800f0aa6) (w 0x355a288c16d1ab5 0x39c3f1863b8202 0x21740b6832101c2 0xc86004800f0aa6)) (q (w 0x1a4e0e689f50ef1 0xbec2ed826b00aa 0x156425b84f71c1a 0x1af4004800f06b6) (w 0x3c69381ee8edb 0x176c13586928edf 0xd6c33b8eab08e2 0x12dc27880530012))) (q (q (w 0x1a4e0078acf0d7a 0x38407385110fc5 0x21743498851049a 0x7bc00483210ede) (w 0xc86120839c849b 0x379a214c4291115 0x20a40e88511885e 0x15fc1638bad1476)) (q (w 0x3c2a984290d5e 0x68c2174429849a 0x1dbe414850d145a 0x18160ed8605042d) (w 0x1dbe357801b0edd 0x1dba3bbc5270fed 0x40c3bb850d06fe 0x1fcc0b687688edf)))) (q (q (q (w 0x384073876f1116 0x93400785530852 0x1da60788d608853 0x1db40788d610499) (w 0x37523bfc42903de 0x172410b88e70b3e 0x1acc0d586110c0a 0x1ddc039892311ca)) (q (w 0x10c43a383d10796 0x39c48784d7089a 0x3d43bf80cf01c2 0x1db442280f109de) (w 0x156401c842906b6 0x7bc25b85530aae 0x10a612686bd001e 0x2a6c71082e10731))) (q (q (w 0xe662d086770c82 0xd7438281cb152d 0x2f42d086890732 0x14b422680f7169a) (w 0x10a43b48ace81ef 0x149c44541cb849a 0x349c56780f10ede 0x9340e580e101ce)) (q (w 0x72e00781ef0852 0x3672126c5a1070d 0x1a4c0e543878356 0x213a0e5c1ef0852) (w 0x21d44348009131e 0xe660e5800f0aa6 0x3c40048d61109d 0x2b3c26b8429819e))))) (q (q (q (q (w 0x18160e58399096e 0x3da214c429159d 0x14c5f986130e96 0x315c3af877b010e) (w 0xfb41e5845110ea 0x3c41f5806710f2 0x10a4487886d159e 0x21a435e84b709e2)) (q (w 0xe643028009109e 0x3de00781ef0396 0x30bc06784ad1711 0x1db443a80f102da) (w 0x3dc349854b0aa6 0x12dc0f781cb109e 0x34e407bc00f0012 0x7be0b589608397))) (q (q (w 0x1d9a1ccc89f1072 0x61458943ed82da 0x38445ca83948853 0x239a302ccdf1c9a) (w 0x27dc3a389fb09b6 0xb7c15c82bf0062 0xeec218833b1a92 0x113407b81030732)) (q (w 0x154c2ac855709a2 0x3dc4c78e81001e 0xc7444543998396 0x3c2a981cb0732) (w 0xc430283d4863b 0x352416f8681057a 0x134407b86bd0676 0x11343c787a10f26)))) (q (q (q (w 0xeec00785570ab2 0x1ccc3eb83b08733 0x20644298af306de 0xeee428810302da) (w 0x21741dd83991425 0x152c2a981cb063a 0x3dc0078009096e 0xc763fc89768397)) (q (w 0x135c27880d51d31 0x1af425b8d35159e 0x13c21ccc1cb01ee 0xeee25b86bd0922) (w 0x12dc27883eb08a1 0x1f0a248c1cb0d7a 0x3314307862b0d56 0x19e4d1806689b7))) (q (q (w 0x1f7a1ddc3bb159d 0xdbc4d287d70562 0x14d40788839113e 0x3dc56783990776) (w 0x222a1ccc1cb0922 0xe661cc84910a6a 0x1af40e5809b159d 0x3dc1cc84b709aa)) (q (w 0xdec4d084d68137 0x1af4278805301ee 0xdee0e58acf096e 0x214c1ccc1771b0d) (w 0x2404d852b06f6 0xdec4d084d486f7 0x1af4278805301ee 0x72e0e58acf096e)))))) (q (q (q (q (q (w 0x12dc0e58a1510b9 0x26e004809b01ee 0x1ec434485d907e5 0xc0417f87790e0e) (w 0x72e2ac84ef0452 0xb6c22680311c65 0x13dc07980db09ae 0x1af42ab85590396)) (q (w 0x12dc01282bb0012 0x3dc00782f1000e 0xd8436d41cb8136 0x91c3a3873d0f02) (w 0x32b416d8e6d0062 0x3cc55084d1089a 0x1af40e58a19159e 0x1c25b80250576))) (q (q (w 0x26c07b800f05e2 0x3e07b84b71426 0x29a04dc2ab0765 0xd6c47488a502e2) (w 0x1af4385870d0aa6 0x218c30c861d108e 0x23a2053c009001e 0x1af43858553131e)) (q (w 0x2443186190c3a 0x3c43d80a71122 0x7642ef88f6814f 0x3de30d86190376) (w 0x3dc0e5c3830611 0x1b4400488630d7a 0x224416380a711fa 0xc32114c00f10f6)))) (q (q (q (w 0x1af456780f101ee 0xdee004800f10c6 0x135c47880cf19cd 0x1d6467443bb984e) (w 0x1246067802f05d6 0x152c47e884701a5 0x124448784d18a56 0x109430b86af0776)) (q (w 0x21ec0048863117e 0x1a2416182b9014e 0x8a4007861b0c3a 0x23c2212c4b70d7a) (w 0xeee61383bb0d66 0x10dc26a88291525 0x23dc37086af09a2 0x109407a84f707de))) (q (q (w 0x8a405388fd108e 0x187434482b90a96 0x21ec35e84b70c36 0x1abc1c340a7801e) (w 0x383c30583d111e2 0xeec2ef83cb11ee 0x1a2415c82f709e2 0x12dc56780f301ea)) (q (w 0x1864215861d0d7a 0x8a405388bf0c36 0x24007886310f6 0x218c4c78890814f) (w 0x23f436881ca8453 0x8a447441cb8aa6 0x2443180f70396 0x1a2415c82bb1122))))) (q (q (q (q (w 0x1af4053861b0c3a 0x23f2004c00f096e 0x24385837b0da2 0xaec44882b90c32) (w 0x12dc30e86bd0d12 0x2600780a70c36 0x17b2007c1a714ad 0x184c6dc40a78c96)) (q (w 0xa740e9821881ef 0x8a62b68b768397 0xa7417bc6510ce1 0x1c721bdc8290de6) (w 0x1cbc66243878aea 0x18ac30785c48777 0x2b5452b823c87a3 0x86c13888291582))) (q (q (w 0x21c30883ef842e 0x3ec3f944258356 0x10de0af880c8857 0xfbe0d589af07dd) (w 0xb9416481a30479 0x71c2ef449185d2 0x136026874289a3 0xf4403e80730791)) (q (w 0x6ac2f9860f07de 0x18b41ec85c68ab3 0x86413b871c8adb 0xd1c41485830c9e) (w 0xdf42c143498692 0x118428d85488bb3 0x14f42a281788c0b 0x107c23b84068c2f)))) (q (q (q (w 0x18f42f746898836 0x6b41f085c68d27 0xc44e446db8c22 0x10ae080842a8e0b) (w 0x7a2383ca990789 0x6ec18041e984e2 0x1d661988b448e97 0x12b4228855b0155)) (q (w 0x185630a85888157 0x25d23b3c37f0621 0x72470d4769832e 0x1a4e1f586928edb) (w 0xb6c761803109ad 0xb3410786788edf 0x14cc4fd420f9a86 0x135c26a80030eef))) (q (q (w 0x26405947798ede 0x1dde00087768ef7 0xa6e153829b0479 0x285a0cfc7bb033d) (w 0xd540f942a78c16 0xd141b482f283e7 0xa960b582a5069a 0x1aac1dd869d07a1)) (q (w 0x69c35283d085e7 0x1aac08182431286 0xb34053823c834f 0x1b5421783110d4a) (w 0x126c25389a6814f 0xbcc4cc84db0dc6 0x5141d742f38776 0x1fba253c2b10c66))))))) (q (q (q (q (q (q (w 0x4043f644db8202 0x15f4054477f81f6 0x60c1e8478b8aea 0x1e661b483b08f2f) (w 0x22123cdc1911d65 0x16d23cec4f90c4e 0x1c4a3cfc5a10326 0x121459f465f8cbe)) (q (w 0x882389c6e10e32 0x1dfc093812300ea 0x1cfc68142219972 0x26c443743098612) (w 0x5c43cc473f85be 0x1e9632485ee8f33 0x1f1a3d7c63306d5 0xda23dbc3e90c66))) (q (q (w 0x1eee37b83af0c66 0x25523dec2570369 0x19ca3e6c3e90f5e 0xf6471f47cf8c92) (w 0x17ba3eac6ab0b86 0x1aac69147df84e2 0xfa43d7866c8ff3 0x1f523d7c95d0c8e)) (q (w 0x17223eac5a50c56 0x17c2409c3e10366 0x2bfc3d9482d80c2 0x1af425b84d50c2a) (w 0x1a2c34785ea8c2b 0x5741d986f90cba 0x1c2c2c883530db2 0x396c23884691c5a)))) (q (q (q (w 0x14ac299852d09f2 0x2b3c1f580530c2a 0x1af425b855313fa 0xf646de89a68cbb) (w 0x17142e186e30556 0x21742ff88e49093 0x19b4256862b10cb 0x239243ec5f70ce6)) (q (w 0x1e6442e48938f32 0xaac41f88930bfe 0x1f5443242ad855a 0x1e662fb83b702ee) (w 0x20f43eac6ab1af5 0x60c0c488190bfe 0xab43cc48938bee 0x133c2fb80390cba))) (q (q (w 0x21f2156c0091126 0x1f5c155864b142a 0x12dc44982ad068a 0x26bc15242ad8012) (w 0xab42fb865d810e 0xa6410c42ad8012 0x1a74424487d935e 0x18ac3558acb107e)) (q (w 0x229e50a88e69093 0x21241a282ab1a1a 0x17dc4308c510c56 0x5dc45348bf9082) (w 0x210415288be914f 0xab600484b7055a 0x1ebc45fcd9511e9 0x23562fb88931092))))) (q (q (q (q (w 0x17fc336862b11e9 0x1ebc3eb88670c96 0xd142fb88930556 0x245e32a8cda921f) (w 0x26ba46ac90f11a9 0x19542f6490f810e 0x17dc32e88d48cab 0x1f5c15589809277)) (q (w 0x31443158acb068a 0x24fe37088410bee 0x24fc43088a702f5 0xab449d88fb1082) (w 0x213a0bdc009096e 0x1e62156c8770bfe 0x574155852b0b3a 0x1abc11182311682))) (q (q (w 0x212444984cf055a 0x5ec00485f71126 0xaac325866c8447 0xab43eb862b0b3b) (w 0x88c1a2834b103a 0x19740bd80090bee 0x21f2111c0090bee 0x31423ccc9a9010e)) (q (w 0x229e42085f71092 0xd2c45382a510c1 0x24111884110f2 0x24fc430417b82f6) (w 0x2552111c8d511f6 0x197411146058c0a 0x5ee00485f702f6 0x2e406c80530455)))) (q (q (q (w 0x13544fe8acf0b12 0x88e29a8553096e 0x1dbc16c813d017d 0xaec25b80db09aa) (w 0x5ea09ec2bb1792 0x2124478417b8e62 0x8ae2fb88470bfe 0x211c11582a510c5)) (q (w 0x2fba115c17b0012 0x1c9c47488fd0aa6 0x5ec35e822b0e66 0x18ac398859c8457) (w 0x1e6443185ff11e2 0x8ac1a683450fae 0x242fb88f7108e 0x212442f417b82f6))) (q (q (w 0x242fb865d1032 0x242fe85f90e62 0x40c57a422b82f6 0x9ec336459d82d6) (w 0x38f442e465d90fa 0xaac52e82a510be 0x1dbe1a280090bee 0x1dbc3ccc90f1031)) (q (w 0x17e42fe85f70456 0x19723b7c17b0012 0x247404387d70532 0xd143b7881d109e) (w 0x17f42fb822b0696 0x1cc40bd80090bf2 0x14ac34e8a0a82f7 0x1aac315896f1596)))))) (q (q (q (q (q (w 0xa6630387ae8457 0x1f5c1a6836b122d 0x1dbe30688488cbb 0x1b441b88ae71d25) (w 0x12b473247af858e 0x26e1b4809a9093 0x264a43ec5f90445 0x229e004894b0b5e)) (q (w 0x23564c985af05bd 0x23b2038c0710425 0x14ac0e749179482 0x19b432587d6923b) (w 0x24fe41f82aa9277 0x19b4371864916fd 0x95c127845d1596 0x16942e28db10b86))) (q (q (w 0x228445186ab0c56 0x17dc0f585ff0bfa 0x2ae0b680aa88bb 0xfdc3d24943913e) (w 0x14f42a28b7e8f4b 0x12dc50a89429293 0x2422e885310d6 0x18cc0a5445d82f6)) (q (w 0x8f44d486548297 0xf644ff46558d9a 0x9541e089069287 0x76c4e685ef0cc2) (w 0x39c07087ed07fe 0x209404389650922 0x1f3a330c8530d5e 0x18c433a47cf892e)))) (q (q (q (w 0x160c3e78b7f0946 0x258e41286e30dca 0x17e445185a90cc1 0x2422e85f70bfe) (w 0x88c44f466182f6 0x20a4325829d0ec6 0x117441288970cc2 0x17e445185ff10a6)) (q (w 0x3052330c17b0012 0x16b433088a90dbe 0x17e442988a312c6 0x242fb88250bfe) (w 0x19aa330c45d02f6 0x2dfc3258763892e 0x2b2c41f86e3047a 0x1f7a4b1c62b104a))) (q (q (w 0x192c335866d0812 0x170c1ec89631052 0x17f445185a51376 0x18ac35785f7104a) (w 0x2ee420885aa8813 0xd1c14e866d0cea 0x171434e8acb1052 0x102442981ab08ea)) (q (w 0x209433088a10c56 0x1abc0bd80090bee 0x2094212440988ba 0x2974435441190a6) (w 0x10960bd84090636 0x88a1b2c3650621 0x10245fb831b112e 0x11760bd80090bfa))))) (q (q (q (q (w 0x2444b887d1141 0x5ec2048bf70636 0x5ec22e84250822 0x191c3248b8482f7) (w 0x1096319823c8813 0x1a743728c3f09f2 0xdf411e445d8df2 0x1f7e1518a868cc3)) (q (w 0x5e20a4c6490291 0x17ec5e8487d892e 0x25ac558861692c7 0x594036496982da) (w 0x36c412785c480db 0x263e0dd86929303 0x8f218fc37d063d 0x264634e86e5187e))) (q (q (w 0x35ba4ccc60119fd 0x285447249a38206 0x269e0818126934b 0x135a3b2c7651765) (w 0x1dde3bc84d50eee 0xb5a3bcc5750589 0x15d40bf49a98f36 0x26be19183509357)) (q (w 0x1d9e36a81df0ecd 0xcbc06585250999 0x117a065c2cd1412 0xb1c6fc403f807e) (w 0x10ae081842a88bf 0x1e92266c60d0ad9 0x11345fc45258c0e 0x37e39280de8adb)))) (q (q (q (w 0x21123d2c6cb1b7d 0x1aac1e848458d96 0x26c63628dae87a3 0x204a3cbc1890f2d) (w 0x1cbc42448138d66 0x26ce36a8c3e9093 0x27c20a4c6070291 0x15ec48d43bf877e)) (q (w 0x270e1228ba89237 0x3a8a4e4c5fd1cf9 0xef470749cb8dae 0x16c636485b093db) (w 0x114a05fc2c3017d 0x2a0424844538d82 0x1d9603b87648923 0x3aaa4f8c57f0e89))) (q (q (w 0x1b2c5c549f38d8a 0xef61de8e5a93eb 0x129a1b1c01906c5 0x71c68e44a78e62) (w 0x1e7e2fd879e838f 0xc0a4fbc6b91c19 0x1b2c002430397de 0x1e5e3558796800b)) (q (w 0x156205fc4bf017d 0x10ec1b145598d56 0x71e36481c686c7 0xe144fdc37d1261) (w 0x16524ffc6e1107a 0x2ac2503c5630a7a 0x299c4084a0982da 0x284e23b85ea941f))))))))) (q (q (q (q (q (q (q (q (w 0x1be427c86e50849 0x125c3288672884b 0xf460d583d0942f 0x15ba50cc3531cfd) (w 0x5b4503856f9562 0x15be0b6856e9463 0x28ce34a86a10621 0x193457185d90e39)) (q (w 0xf2c3e186fc8bb3 0x18344a247c38a56 0x287c24c82b694b3 0x107215bc3f70f9e) (w 0xa0c3214a6780ea 0x128424a80168507 0x34bc4fd83e8950b 0x2552543c7230dc2))) (q (q (w 0x9c40f14a9396f6 0x2a5630385250f9e 0x230c09348ad915a 0x295c2e5841307c2) (w 0x1f1431c86f70d3a 0xedc1d88367028a 0x2a5400b43678d56 0x18f44a044138026)) (q (w 0x1abc1a382308c73 0x9cc28d871c94af 0x18342d6866d0a92 0x20a43278cc50c56) (w 0x16b639186e11596 0x21da54cc0db10f1 0x22e40924a9d81b6 0x160c0e882189173)))) (q (q (q (w 0x1abc5d683471052 0x124641484909543 0x314442f85f910c1 0x264c3e184d4954f) (w 0x1f0e00485f7096e 0x2abe42e85fd11cd 0x2b060048d2710c9 0xd92562cd27155d)) (q (w 0x17bc33983eb04e6 0x242fb81df0c96 0x17f447d43658daa 0xe3451b4acf90ce) (w 0x164438586771342 0x27f4029846908e2 0x1af425b855309ea 0x14cc29683bc871b))) (q (q (w 0x12dc27a80530c2a 0x154c4fe838d0d7a 0x2a7472c43bd896e 0x12dc47883bd10ca) (w 0xab455385cf0072 0x2352296c17b0012 0x14b629680db0676 0x27f44f9898f0ced)) (q (w 0x281c60846158aa6 0x12b4456816d1556 0xd6c30a88650e5e 0x2a9c2fb84b7111a) (w 0x28c2456c17b0012 0x8ec4c948d5895a 0x242fb85c30796 0x263e355862b0b4a))))) (q (q (q (q (w 0x27f447984710605 0x5ec35e84b70aa6 0x38ba181c6fd0db2 0x169435581491286) (w 0x1b8c0a48b8491e7 0x1aac6cd4a318d2a 0x26843bb4a378c56 0x1744470870b0d02)) (q (w 0x27f41c6890300a6 0x1af400484b70aa6 0x20a4327866a871b 0x1c8c2d68acb095a) (w 0x5ea2e8c62b0dc2 0x2fbc1de47779a4e 0x1662481c6bd0aa6 0x282a54ec53d0ac6))) (q (q (w 0x282e355852b0dde 0x9dc347820d12ed 0x13c41f58da51aba 0x5ec2fb86bd096e) (w 0x152c32383e91126 0x2a9c3708723182a 0x17fc1624ae38012 0x219406f85611822)) (q (w 0x30543668e3115c6 0x17dc37087230c8e 0x185206fc009154e 0x2b040bd4ae386b6) (w 0x5ec29682ac9583 0xbc400480df117e 0x18cc3fd86748a5b 0x295c1638365047a)))) (q (q (q (w 0x2a9c44985f70a5a 0x22fc56084ad0e5e 0x15ba1b2c00901be 0xd944568a070bfe) (w 0x22fc560872f095a 0x263a06fc00901be 0x242fb8981163e 0x37c2d2862b0d56)) (q (w 0x20a44c88a3686cb 0x1aac2e183cb1376 0x16944d986d50c56 0x263c39183648a5b) (w 0x16b4476436581be 0xf2c1b2840d1126 0x12dc26785a50b86 0x18ac35580090bee))) (q (q (w 0x111c47f440d81be 0x13c42c480b900a6 0xf2c09c854b09ea 0x14ac26a84d3005e) (w 0x10345578acf1ba6 0x16a400486bd096e 0x1b8c479413981be 0x95c51b83030d2a)) (q (w 0x14ac4cc85cf047e 0x16942e183cb09a6 0x17dc06f862b0d56 0xc0e09c84b70012) (w 0x88e00385cf0445 0x88c445835b0c45 0x170c1e5899309a6 0xc0c6d8852d0272)))))) (q (q (q (q (q (w 0x37c31586ab0b4a 0x242fb817b1126 0x4e40048ac5096e 0x17f4162413982f6) (w 0x14f42a2864d02fe 0x2b3c2568dd30cd6 0x88e397862b0bee 0x19ac65f853d0811)) (q (w 0xf6425685d11462 0x88c2d283650b86 0x2444985f7099e 0x1cbc06f862b0d56) (w 0x95c6d842238272 0x55a181c5a51332 0x12141a9815d064e 0x121c1ca839d047a))) (q (q (w 0xa1412882750cae 0xc0c25688490cd6 0x18ac35588930bee 0x55e19887010e5e) (w 0x20a42568d331091 0x1cbc111822b02ae 0x12dc06f862b0272 0x24449817b0bee)) (q (w 0x12dc571890281bf 0x4e669a80090bee 0x21fa0abc3ff0789 0x187c476861f14ba) (w 0xfa40a587c68447 0x8ec453414b8e46 0x8ae47a887f112a 0x15d42c18a1d0ca9)))) (q (q (q (w 0x191c60a837d1aba 0xd96370872307d2 0x1b341b281850bd9 0x242fb822b0c8e) (w 0x2c821b2c22301be 0xdf42c1823d0c66 0x8ac39183e91ad6 0x62434b822301be)) (q (w 0xfac5e1422386ca 0x76405388c901e2 0x1172053c0090bee 0x1b5405383310d1e) (w 0x16bc295889505be 0x8ec4c984d5114e 0x213443f84ad13ae 0x242fb84b711ea))) (q (q (w 0x3854111872f01be 0x206a053c2230e5e 0x23ea0a5c14b0312 0x341a111c8f50bf2) (w 0x16bc0bf82df0c62 0x135429589a50bf2 0xbc400489a11326 0x15d436883830e26)) (q (w 0x152c27a84f100a6 0x1af425b87231766 0x21dc2fc887880a7 0x223c54c88a68457) (w 0x24115823b8bf2 0x12dc02989a506cb 0x24053822b0446 0x10364af88e680a7))))) (q (q (q (q (w 0x3a5211dc23b0011 0x12dc03b823b027a 0x34d402985810446 0x14e00480a70456) (w 0x20e404389c70a21 0x7642e785f70272 0xd4c33b40a78012 0x17bc352863d0622)) (q (w 0x13d41f580f10be2 0x4f62a986d513fa 0x17dc35e84b710ea 0x29e05381d90012) (w 0xf3426989830b71 0x1c3416a84310cfa 0x368c47086771c5a 0x2bfc70b8b3304d6))) (q (q (w 0x229c012884501ba 0x23a4445835b1406 0x1c2e784b70272 0x2b8c43a40258d7a) (w 0x2b8c446413990d2 0x12dc09c802511ca 0x7ac05380090bee 0x960bd805301be)) (q (w 0x29e39780ab01bd 0xbc41de4025804a 0x17e41b288f711ce 0x24012822b1a6a) (w 0x280a055c17b00a6 0x23941c689fd0ba6 0x2425b88ef11e2 0x9411580ab1a6a)))) (q (q (q (w 0x29c0bd80530012 0x14e4618066804b 0x1e5c52e81a711d9 0x222a055c0df004a) (w 0x5ec0558a5d1aa2 0xa1451186748157 0xcc40b18139873a 0x21d439189550a56)) (q (w 0x5ec055887f0276 0x1aac2d480090bee 0x11d2055c0250c56 0xcc41e582df0316) (w 0x37c25b87c309ae 0x9406d862b0d56 0x2ac6938874834f 0x1142055c1a702f6))) (q (q (w 0x19ac17986170902 0x2ac39781a7095a 0x242fb80250c56 0x9606f817b0712) (w 0x2ae178874d13bd 0xc720d3c4b7122d 0x1354278852b07d6 0x1abc06f86bd096e)) (q (w 0x152c36683e9004a 0x8ee3708723182a 0xb560c281890bd9 0x69c32386cd0476) (w 0x12420d3c0090bee 0x1abc426808712ca 0x69c06780df004a 0x8ee3578490834f))))))) (q (q (q (q (q (q (w 0x1b3416a8a870049 0x242fb81a70c8e 0x314c0408348834f 0x164c2c481650a96) (w 0xa7432786730916 0x1354067857f0476 0x88c391840d0a6a 0x242fb84b7034e)) (q (w 0x9435780df02f6 0x9543348906834f 0x3843fb89cd07fe 0x2594414823b01ce) (w 0xf2c26a852b010e 0x12dc69388391326 0x69c01286af01be 0x21c4b2417b82f6))) (q (q (w 0x37c2bf82558476 0x5ec06780250d5e 0x243bb840c82f7 0x37c2ac817b034e) (w 0x2da411e4025804a 0x210206fc6af1052 0x2b6a0bdc83d0bf2 0x6140c4884d0c8e)) (q (w 0xb562fb890e834f 0xf22012c0a70049 0x29e00e8021002e 0xbce34e868f0df1) (w 0x13c218ec1930e7d 0x1ec43c98def0a1e 0xe3637186f486cb 0x27a43fc80411985)))) (q (q (q (w 0xef62d2860307ba 0x11d629f85470589 0x110a248c64b0ce5 0x181c22e81490c62) (w 0x1b8c27c82f30daa 0x28a448642f38df2 0x294222ec6ad0dc2 0x12de1cb82d906a6)) (q (w 0x30f2296c2f91ced 0x1c8c476456f850e 0x16be2ff886e8b5b 0x242427b846f13d9) (w 0x333a2dcc687057e 0x27a22e9c53d0a8a 0x172a311c5a50c06 0x1956356863707c6))) (q (q (w 0x2a2334c2730479 0x5e239fc53f0a8e 0x6b4527474d8aea 0x19e452247778b4a) (w 0x1c2c1a9863d0bde 0x154c09e867f120a 0xf14464413d8daa 0xcf43c246798792)) (q (w 0x12f45a447c3866a 0xcfc3c245578aae 0x182c09e47fb866e 0xaf416c481b83b2) (w 0x206e35e881a90df 0xd4c2fa86a51a85 0x87c48283eb0c7a 0x87e36a84f509e6))))) (q (q (q (q (w 0x1c6142838b00e1 0xc8619c832105bd 0x17d62a989050c29 0x3d4180805509e5) (w 0x3c410f46158d96 0x841e1421f83be 0xf9c1f18443003a 0x224e1ef83c287c7)) (q (w 0x12453c35b0be9 0x1c15d8193031a 0x151c0bc400585e2 0x25dc2ba857d115b) (w 0x1c8c1f48c151922 0x22fe36686e1103a 0x732456c53f1159 0x82416b8b3303da))) (q (q (w 0xe439d87730676 0x736501835b0576 0x27f2104c4bf1d05 0x241433b81bb0d26) (w 0x1a4e1ad855313ce 0x23261b081bd1401 0x34f2470c53712e9 0x240e19d88f386a6)) (q (w 0x1d0a16ec0fd05b9 0x3a43fb490781a2 0x11ec00e491781c6 0x9a43c3495f88aa) (w 0x1e9442282090a32 0x31543cd84bf01e6 0x252c54182470576 0x146607a8b82897f)))) (q (q (q (w 0x226225fc2bb097e 0x150c4b547a58662 0x25ae0b689658e5e 0x2cd2033cab900cd) (w 0x189c0c9898394f6 0x263e66286f511ca 0xc7444c80cf166d 0x29dc16f49938d5a)) (q (w 0x239443281931132 0x1a7c5c749a190ba 0xc0c0c586fd05be 0x268431586011332) (w 0x16e24d0c6ad0676 0xafc01782f91cee 0x2cd444c82df0d0e 0x239443285b98326))) (q (q (w 0x284c33749a590ba 0x169431586011302 0x38bc19d8649134a 0x19c4d0853f0a8e) (w 0xbc441c86ad0b9e 0x379a4d0c1030daa 0x2034149885d03b2 0xe5c1ce835302d2)) (q (w 0x26864d0815d0676 0xd343eb821f0cc9 0x7bc44f421f8742 0x732332c8391342) (w 0xaec54182d7005a 0x26c442280f50676 0x222c2e781cd86b6 0x18cc04d48458cca)))))) (q (q (q (q (q (w 0x26e37c84f90dca 0x268606880d70e85 0x23a419b87fb097e 0x12fe46482bb0a32) (w 0x62c472862b1331 0x217425f82d7166a 0x211418d889f054a 0xe4332888b0576)) (q (w 0x23b425fc8390d5a 0x21d2332c6bd12d6 0x16e2332c66512d6 0x21222dcc6c30bfe) (w 0x1aac2d286011302 0xcec2dc891f119e 0xbc4081806710b2 0x21c446688310b9e))) (q (q (w 0x19e012866511ae 0x173c03381cd110d 0x9433288d710e2 0x7364d087fa80cf) (w 0x20c41f645b98a32 0x234c0e643ed804a 0x26863558998908b 0x26960c5891f119e)) (q (w 0xb5a4e3c94b18aa 0x271c4228b35134a 0x221c15d88c90a32 0x226c1f6885912c2) (w 0x2334418803900ce 0x199443888d70d86 0x1994466816d004a 0xaec59a4067804a)))) (q (q (q (w 0x19962618d4087db 0x211636883711265 0xed41db82770fad 0x269607184e49267) (w 0xe863eb83a119ad 0xebc33a86330289 0x271e19d8b34828b 0x24c448c822d036d)) (q (w 0xba452b86a10d4e 0x8141a5876f05ca 0x326c04449cd8d5a 0x1ab431583dd0c1a) (w 0x24640db82ec8113 0x335234dc6990d36 0xafc5d549d781ae 0xcc416b89df85be))) (q (q (w 0x220c313844f1732 0x9463581931612 0x14fc26184e0940f 0x19743e64a138d5a) (w 0x1f3615d8d0e8cbb 0x15d449489790e39 0x1ab4162847512f3 0x28a61bb8d65191a)) (q (w 0x24a4565853f1821 0x28c664686e10d5a 0x33c2ba80891821 0xcc43eb8a83095e) (w 0x32343568a071462 0xc0407883771aca 0x12be15d81c30d7a 0x12bc0bf853f12f1))))) (q (q (q (q (w 0x323435682a51452 0x12be1bb8d6502d6 0x20f432c8c6b0f31 0x374c486871d0796) (w 0x210429f85751426 0xddc6b284af0886 0x4c41a844af991a 0x14fc294845d0df2)) (q (w 0x359438d8b7f0d32 0x1b8464686df0d5a 0x94424b86708cb3 0x2dfc319864d12aa) (w 0x25dc1be853f047a 0x209436f83190cb2 0x1b8416886ad095e 0x1b443c544af991a))) (q (q (w 0xddc3eb89d10632 0x14fc42280a892f3 0x323435689791252 0x110a422c3771aca) (w 0x61c0c488210cca 0x1ab41bb8d65108a 0x17a332c4af191a 0x284c22e8d1b1186)) (q (w 0x2116356853f0986 0x199444083830cb1 0x69a257c2d1095e 0x323436f46598c0e) (w 0x1b8460a86590cba 0x199625786ad0e02 0xc0a4bcc08713c1 0x2e3a181c62b0c02)))) (q (q (q (w 0x242427a82d9096a 0x281e42682a489eb 0x28de40a849f0ce1 0xecc411893f11e9) (w 0x39fc180835309de 0x7bc44a82bb0386 0x219c42688fb02d6 0x1c0432c865c948b)) (q (w 0x191401487e694a3 0x12d43418ac68fcf 0x8f42ba831894af 0xd341a2881d02f2) (w 0x29761bb8d650696 0x1e9c38e83d30b1d 0x27d44a080290c7a 0x70c58481950b66))) (q (q (w 0x17e435e82f1000e 0x1ebc3f940298b42 0x58414b8a290052 0x5e42218021002e) (w 0x189c545801d02fe 0x205c518852b0a7e 0x359452e89291732 0x1ab40128c8d14a2)) (q (w 0x25c44e6402986ee 0xa5e012884d10fe 0x172a173c1a305cd 0x1e9e0d8858f992a) (w 0x1eec1b486a105cd 0xb9e1a582b112fa 0xa5a3d7c16b11d5 0xdf46b242978052)))))))) (q (q (q (q (q (q (w 0x205e4988b7f0f77 0xdae1a6836b13a1 0x23ae31982510ce1 0x23aa494c33b1101) (w 0xe144bb48eb88f2 0x2ab459a43858dc2 0x33124bec2bb0f3e 0x1e7c47349cd8dc6)) (q (w 0x274643a885d11ca 0x1ab44c9869f131d 0x13a41e58884931f 0x1be427c869f0c4e) (w 0xc74067898f0662 0x16e44a548858d5a 0x16e636182bb1192 0xed24c7ca1911cd))) (q (q (w 0xaac1a6836902d6 0xeda4c9c839068a 0x264c3b74a3182d6 0x33c0e749939072) (w 0x13a20e7c6ad09d2 0xbda124c5cb0492 0xbde1a287d70556 0x27ba1a2cc8d0ec9)) (q (w 0x1934368899511d6 0x168454388e691d7 0x3ac27483cb0b66 0x243431388390d5a) (w 0x297434c8d6a94bb 0x359252ec8391052 0x38bc24b867104e6 0x193c52e853f0de6)))) (q (q (q (w 0x9ce64688391052 0xf2c0c58c9315a1 0x3ac2d085b30b6a 0x2a5402c841c8de7) (w 0x1bcc4738da50c0e 0x3ac34d89ef08fe 0x125c35689550c4e 0x20e4621864d132a)) (q (w 0x14fc71788e510ca 0x21941398c8d186a 0x20e43d7427391ca 0x1a6e2be831888ff) (w 0xa4c338849f1019 0x2cdc60e46f3850a 0x261434f834b0d5a 0x3c43b388fa930b))) (q (q (w 0x10963eb84248ecf 0xac430984970289 0x29761bb8d64828b 0x38bc2d084c31659) (w 0xe141f48d6511ce 0x323441c86ad172e 0x16aa53bc90d0c4e 0x25dc19181b904ee)) (q (w 0x10341f480871caa 0x1b8437c845d1072 0xd144458a770d5a 0x16ae44f88e510ea) (w 0x16ae2d580eb0b99 0x160c11e86331c6d 0x20e434d8d6506fa 0x14fc71788ed0c9a))))) (q (q (q (q (w 0xdf64768c8d0b56 0x16ae29f85471c5d 0xe9a2e6c69f1075 0xcc46c043a7850a) (w 0x29de35686f909ca 0x258253dc443078d 0x353406f4a8b82ee 0x18960e1862481bf)) (q (w 0x2a541fb809d0911 0x122615087d6813b 0x2cd254cca1f0f8d 0x2e64556c33113be) (w 0x31ac2da844f0c4e 0x942d081931106 0x9ce13988748b6b 0x19866b2869b0cc1))) (q (q (w 0x113c3138aad12a9 0x64c4418c6b1612 0x15d46084aad804a 0x271c4304ac18afa) (w 0x15d44e382c4958b 0x1b845628c150afa 0x2b0460a4ac5991a 0x1b8415d8ac511de)) (q (w 0xbe43a14ac1991a 0xaf415f802f1876 0x2cd444c82df0d0e 0x1af42ff8193176a) (w 0x1c7418c89fa958b 0x26ae2be89aa958f 0x14fc49887bb02fd 0x21e44d580d30632)))) (q (q (q (w 0x1eee64686e11082 0x14fc567c57501a5 0x27fe4ff8d651822 0x1e2c5634adb90ee) (w 0x1e2e62186e1132a 0x26560c98bb50c49 0x22522dcc0390b71 0x219a563c8a903de)) (q (w 0x23124e3c2bb138e 0x58c562c33b158a 0xa5e14b88a895c7 0x3ac4c2812b0449) (w 0x261615180328257 0x1f0c71a4ae7845a 0xd64143839a95e7 0x1e4c5e24af595e6))) (q (q (w 0x5a405d4af796b2 0x1f0c1ce40bb81d6 0x2064514886695fb 0x13146704aff90a6) (w 0x3c4580c4e50242 0xcc454184f5019e 0x1af43568e550136 0x20c3bd44f582d6)) (q (w 0x5843fe877b856a 0x11d42c687fd892e 0x20640b584f50a56 0x26943f14b078aa6) (w 0x2cbc10f83a11546 0xa844b08e55075e 0x2064356842506da 0x1634295885310a2)))))) (q (q (q (q (q (w 0x2bfc4278b070aa6 0x258210fc8530d7a 0x214410f836d82ba 0x214c40c884f160e) (w 0x206442987af15fe 0x2eac295879c843f 0xe8601284490b1a 0x1af42ff8209027e)) (q (w 0x2a521d7c33118aa 0x14fc2a38b8506c6 0x213447d816b0136 0xebc2a586651152) (w 0x189459a85190662 0x2ed435682f10576 0x26e35e85ff0326 0x243419886271305))) (q (q (w 0x1b840c986ad0df2 0x191c3a8888086c7 0x12bc3038a5107d2 0xd8c29585890916) (w 0x1e921b1c5ff0d5a 0xbe405c83a11756 0xc740678a5719da 0x94224858d0a56)) (q (w 0x64c35e85ff0d5a 0x213444a836d0173 0x223a17cc3631152 0x2ab460a839304de) (w 0x2134563426f8dc2 0x26c17c854b04de 0xa4435409b8d5a 0x87c04d826f852e)))) (q (q (q (w 0x209436f80d28137 0x205a17ccc8d126e 0xbe429f86df0632 0xa44128c8d0dc2) (w 0xb4414b82f985a2 0x2cd204dc09b052f 0x154c5f782bb0b72 0x2c021b1c1930d7a)) (q (w 0x1cfc212436d9caa 0x20c0598099012e 0x58461088010962 0x2e40ae86ad03de) (w 0x3c418343938aa6 0xc740678a5719da 0x6140c985ff0d5a 0xad404c80328743))) (q (q (w 0x58424583af8046 0x14fc2a385890886 0x20841b783a10a56 0x8bc00f80150036) (w 0x154c05c815d0726 0x33b4078836c845f 0x1ab418e80cf14ae 0x20940ae81930bfe)) (q (w 0x40c0418dc88727 0x2dfc24581611006 0x14ac29f85470b12 0xd8c11788810726) (w 0x2e62a980b902ba 0x138c08080fb0785 0xed2117ce5506da 0x207421282a106e6))))) (q (q (q (w 0xd8e356812b02d6 0x17fc2a9858d0a56 0x5843bd87fe86e7 0x151c2c481790916) (w 0x4ac1b1852b0a7e 0x17fc2a9837302ba 0x6542d089ec8257 0x27f42dd85b3091a)) (q (w 0x12d41e586271006 0x138c2758d6f0092 0x3ac3bf8b251256 0x16442c6852b1caa) (w 0x17fc41285530412 0xfac03d43638d7a 0x35bc078877f09e6 0x200c03dc0eb0962))) (q (q (w 0x4ac435836302c2 0xd8e10f80b90aa6 0x4ae10f80b90255 0x14ac1b9ce551d2d) (w 0x22042a983938b1a 0x87c05c886b06c6 0x2ec40143a18256 0x21ac44083a102c2)) (w 0x2e435683630256 0x4dc09b043e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,6980034645),(5,75566866799992756381286432),(6,35738289143825),(7,1044961022799356073),(8,1008906931979452512),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,712789),(20,77380661254186689064788020),(21,140202833854684),(25,62871669684270893737582734),(28,67),(30,1153061708312076351),(31,13221855373),(38,14942159958721828036612),(41,8523283071797061501060),(47,9408663730893022838934),(49,1099003665686372500),(51,1144041311025496151),(54,79792683055667943508590596),(55,9445881518899099697314),(56,574455261468906966721348640788),(59,17114603703),(61,64382384259434561476943936),(68,15369674900),(73,4353872999242873102374),(77,633894216744902370280824561728),(78,633897239723777446718438031528),(82,1153061707239112815),(83,124809201172684),(84,981897982156128310),(85,9371770247693405970558),(95,391843405895991315),(101,41543324348218522390642658449754120375),(105,1148539965535592610),(111,1153042463034032290),(114,9002970490152766840979),(123,96218610172040),(137,119989023840511190087385094),(138,14899929223),(150,1026908682682105910),(154,1148540514352070819),(156,633896635297198113816643600416),(157,990890882524545076),(158,574474000446755190730780319831),(162,77378890276680877393387682),(164,135255434215631),(165,140203236188329),(166,14430101639),(171,1040440926202380420),(173,127557107744904),(179,797227850733527078),(183,1153027619626958993),(185,9408879917965364355125),(188,981897982156111924),(189,126459139350633),(190,9261373532570748764310),(191,1035947774888738918),(192,130857387729111),(206,722988418740655753939327975428),(207,262473513614020486333089488900),(208,1008875592206434356),(211,127558852305022),(215,17114579127),(218,810742502202318980),(219,1026915284316102788),(220,1026919682631049348),(227,468430989786751023),(229,1044931332159897735),(230,32038969464754120205443078),(231,77379702055031056260169781),(238,127008962699430),(241,819750800968704134),(242,436884902143926289),(243,1035923583082487942),(244,1035927981732978822),(247,12953510050),(249,14905446628856175190060),(252,5192928275054046645277593252061225),(255,140200685887542),(257,114905475432513),(258,117110941851817),(259,1108003719927357575),(260,531476438915145747),(261,53332018733109),(262,121502545199169),(263,631419546256333135290557579426),(272,105565264281664),(273,1144040764491153513),(274,9445759892569351061664),(276,123709823770784),(277,1035953270701236276),(279,9003002016997144002708),(280,9003038032051945513128),(281,90713400713236),(283,1148553160011006142),(285,815247201408401556),(286,102266259734690),(289,1148518521837527202),(292,332154806985943009991273135773549839351976),(294,3837386693624248025165),(297,66800826099900788803485832),(298,1040431031067623572),(301,1071984268623061157),(311,633889682055404553172544913460),(313,633902377547839354395589083188),(316,8781695141208258961583),(318,140203236565207),(320,46733271162933),(321,1472738107891236910),(324,1148524019932536884),(327,15369535652),(330,35665710034617308832768041),(331,77379111583532475747065920),(332,1153061707843117218),(333,837766848812695697),(335,436895898266763281),(338,140750441750690),(339,1040432130579267720),(341,106115355779234),(342,1026919682362122292),(347,42540123653076978916273149024683802792),(354,981897982156013608),(362,11342733417),(366,127005875314835),(368,468429893160902701),(370,103366241058964),(371,9445831950163388997794),(375,9445602259984048193684),(377,9445831971056727326903),(378,1040432131384615062),(379,77379960255401592989655202),(380,77380661254180091995021376),(381,34088551759894),(385,9003051565390950203560),(386,91816603738213),(387,104465886920854),(388,5192905994554511962466671706652840),(391,1107989974220185750),(394,1013416031178530976),(395,9445602261084029599904),(396,140754602934447),(397,17247764544),(398,77379369491158589524746260),(399,140200551743650),(400,292763115857379348),(405,4353927053985890770982),(417,869298644079460514),(418,1153061706635075680),(420,5192928278080751879732366215905416),(434,4516061533593977851806283570440522258583142406),(435,77379701933420120613601440),(436,106115691282594),(437,1148553157863252130),(438,73752592523240603670200468),(441,8412706206639847809192),(442,1153045214430617760),(445,633892100940426292712290197666),(446,633894217150933451918277591136),(450,9445881517799454007458),(451,1153061708313092286),(454,1153055660864930011),(455,2150158271677774314969489882882093),(457,564565039966351459233290764320),(460,15101296833),(463,5963320608758734235036160794886167),(467,797212457570738214),(468,13429698115552707969092),(469,108864805871752),(471,34564126854333641636908916234634952720),(476,80273342496835),(477,137454323245276),(478,8523427210077834477736),(479,32039670540121858879045636),(480,125359158239381),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(487,414377900129812485),(488,125909249466537),(489,1459212464192790532),(490,1459221259950268420),(497,1031444175731146949),(500,17114652862),(502,454896551404675113),(503,1044961019779424392),(504,1468220762757849094),(505,1468229558850871302),(513,122060220784775),(515,1035945575865442438),(516,1076487319165960318),(518,1035953273654026336),(520,1031429879931338792),(521,77379775832995202162032773),(529,882804489857040436),(531,125909182636167),(532,106115154337942),(533,10134519862),(534,531458844850053158),(535,105015642783906),(536,15053020595190753755202),(538,923326993851793540),(539,1008885487811174433),(540,932334193106534532),(542,4353900032388126728239),(543,986377388634980484),(544,4353873005292334759986),(545,119860593524899),(548,53332622811168),(552,15101116585),(553,572024229798355023),(558,1153061707105083565),(559,959367338091946117),(561,756685010942066728),(569,140203236565158),(570,995412629463040040),(575,77379665179546310287884384),(580,106115557105826),(584,9445777927860393476271),(588,1071978770998018193),(594,112713230590085),(595,8744625989032785289378),(599,77380661330758877175087157),(601,3173137230899041058820),(603,609121813218970453612662358036),(607,4685791279963077012662539151663157),(614,15369609380),(616,35667370430758769427669039),(621,1143997328278978686),(625,120960574849172),(633,51682885550102),(634,5192841616534534263177729903353909),(636,140753327849660),(637,69521167678161807717236870),(640,122060220711062),(643,123709488226454),(646,104465886945415),(648,100616858026146),(649,52232909922324),(650,1148539962918191252),(651,127008023134358),(652,4353823444802960957447),(654,74357940935342691024781490),(655,38387748641262869798314016),(658,15503843494),(659,15100878998),(662,19608222523852640706446539721904635908),(664,1067443828376248418),(668,8818075149170713075782),(683,572007736318550042),(684,15369412777),(685,9445746390018014355616),(686,311992929939422362203222278210),(694,418872699906048006),(695,571992889958408224),(703,134152566628500),(705,102266461036706),(709,1153061709118496958),(711,40546241087151246373718810008516706468),(718,140750441865391),(721,99515802632276),(723,15436906723),(725,1008927826861736032),(726,141302277587040),(727,486444288650321940),(728,4058752127206894788649),(730,5172618622004855406780181912133673),(734,122407539720160235898421252),(735,1315888263718934519309604655732203339942871044),(736,1031424932129833108),(739,1062977070777794724),(742,138004079018197),(744,9408884438613731221666),(745,1013431426421997652),(748,77380661339771032286077090),(754,6161744005855072501830),(755,633902378359536635932738773170),(759,1071984270166769830),(761,125906229469331),(762,70126220505421030774784055),(770,633902378138135170255410593980),(778,423386197420032007),(779,1013431426019131444),(783,17114652855),(784,6863013048721104756898),(785,127008962683044),(788,200118431744044),(791,9003056068993060610221),(796,1076416942568824873),(797,1310855),(801,1648378493358686254),(802,1648386740299874350),(809,14315123785353289572356),(810,1031448573777649828),(811,1144045712428351662),(812,15503483006),(814,9445881517800192221346),(815,9408947491206262562978),(816,1153061706232332450),(817,120960709206164),(818,9445881500748097257525),(819,14899929286),(820,860289795288826018),(827,69826371108926),(828,574474000446768720772995268740),(829,69825297104947),(836,8560325195776425787526),(841,574473998380409084107232305202),(845,140754602811567),(859,15100993672),(877,129757741392005),(878,74775851171904),(885,74357940935341591244529842),(888,3837377684775725506565),(889,5192886189328415900447395285442601),(893,1153061708313116883),(895,67624126308374),(898,3136216737647807332357),(899,74356280534697629862477956),(904,4538430527368699109414),(905,1153061708849864894),(910,1153061708313116862),(911,113260906021007),(912,1044934630695026821),(923,1751936540138848260),(924,1153052360450637993),(925,1769950938648330244),(926,1787965337157812228),(928,1751958533056086060),(929,1823994134176776196),(930,74357940741665912989597844),(931,1842008532686258180),(932,468429892288651341),(933,752166012648308758),(934,9408843893572164288564),(935,3350793),(937,1843422),(938,8301967182757513920662),(940,869291495843684413),(941,17248010336),(942,16442359860),(943,3350807),(944,141299324551220),(945,1153052362330144975),(946,1153061706031095904),(947,76773541855596879685664791),(948,17614319690372888063741565640496234533),(949,3252517),(950,17614360195764928077432756408097587204),(951,1153047411641778338),(952,1148522920622260288),(954,3252519),(955,8560329707623531487365),(956,9408843893572164190248),(958,1769972931565568044),(959,105563250786368),(960,1783483730447679532),(961,31435797989182994966487072),(962,1819512527466643500),(963,1842030525603495980),(964,32038895664264827462058000),(965,77380661366782732700762166),(966,32040223973969267557703684),(967,14352044320389790793794),(968,14499618272979467206722),(969,14942340130748496445506),(971,15369314467),(972,15570591784),(973,21103644531929143198848045331077283846),(975,486445391383273513),(977,3252549),(979,40546241087151246373718810008516706477),(980,1153027620096721056),(982,3252551),(983,9445759892569351061666),(984,3318087),(986,60480052568102),(987,1148548212611014818),(988,14610298737421724516418),(989,9445881510102402121780),(990,851279296895164548),(991,32039854998555396720312336),(992,3318097),(993,1819512527936528430),(994,105015844151461),(995,1148522920622260386),(996,1153061707440578750),(997,30239925518358),(998,4353895502397200211990),(999,1153049063459512496),(1000,127005875388591),(1002,127558718603428),(1003,106115557081250),(1005,15100993684),(1007,936844940499099784),(1008,80273342496875),(1009,756685010740740136),(1011,11510641289050226429224025369334342724257126334470),(1012,1026900988382969956),(1013,954843394345042004),(1014,864771401797632064),(1015,1143994578694602878),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1020,70126147164355531113824388),(1021,1819512527668027438),(1022,62569032364962216516321313),(1026,15973785825),(1027,810728206269186100),(1033,1044961022799421573),(1037,8523220013702877814871),(1039,114905475432480),(1041,56631627399206),(1043,574474002033395896488501248134),(1044,103915996954786),(1046,74357498236005667501695111),(1047,1040457422433869993),(1049,1153061708849987647),(1051,81917307691044),(1053,125908847075538),(1055,140752857825467),(1057,141299458768950),(1058,77380661281219287717322914),(1060,15369773232),(1061,15503909011),(1067,8486470663287281696936),(1074,1026943871617933408),(1079,32989308690452),(1086,981899631423553588),(1089,463926292795170823),(1090,5192851522171206339103549041319977),(1097,959375033398083718),(1100,3837377668281373466665),(1107,70126220505421030774808631),(1110,995412629463138356),(1112,2150098844208105591415721020260358),(1114,125908377272456),(1116,73752887527039391577063572),(1117,9003038028203050582164),(1118,15369773189),(1119,9408938482908838395956),(1120,9408663734191759048854),(1121,887309742778802308),(1122,35737685065760),(1124,4686004449718382747689),(1130,140752589226024),(1136,2150175606465544500002193808932908),(1141,9445881497456408453282),(1145,105009870544956),(1148,1148539963052564642),(1151,3689691126247949647876),(1152,2393537278867217863065048172249092),(1153,105009870544949),(1154,69825297276990),(1155,14942159966418610733060),(1156,51682885394454),(1157,531458844581601302),(1158,1153061708178882773),(1159,15570641059),(1160,1148539965200285846),(1161,17114521810),(1162,10134519894),(1163,1008923424519667808),(1164,117112082702469),(1165,140202162430114),(1166,9445764397812339351572),(1167,130306355789908),(1168,1153057310669373660),(1169,15100723336),(1170,12953239688),(1171,4353927054535982620742),(1172,864791188107345973),(1173,120960574963893),(1174,77379369779402712726274088),(1175,8117432152836601970752),(1176,9445858967912862564514),(1177,9445602257235604684960),(1178,140204108906684),(1180,1148524019999588512),(1181,633896635297801651700370899106),(1182,9261364533069014925476),(1183,9445764396169448267938),(1184,495452590638030889),(1185,1099005867797004493),(1186,1099005867797004484),(1187,9003074083391570215081),(1188,1013431426019229760),(1189,30240126828564),(1190,135255031472338),(1191,1098994319703179412),(1192,53332018757652),(1193,1099002018432434381),(1194,1153061708715884732),(1195,69823350923296),(1196,15101255815),(1197,463926292258414633),(1198,1148544911525945506),(1199,1076480171736342663),(1201,486445391383175204),(1202,15101239456),(1203,120960574922900),(1204,140752589324340),(1205,1843413),(1206,756686656652083240),(1207,140752858087612),(1208,1143996227424780340),(1209,8043748802220791185540),(1210,262470492037476332793191841836),(1211,77380476926372390133678242),(1212,12953395366),(1213,127557309087889),(1214,633900866980315649332679712809),(1215,968383332164452484),(1216,604186074354943536044875063464),(1218,62871669679767294110212238),(1219,140754602696880),(1220,1108020212937572502),(1221,125908847091925),(1222,1148522370866495638),(1223,69521499629426508502048809),(1224,75869172023864365237502114),(1225,1153047413722194016),(1226,3837386693622234521641),(1227,123709689569415),(1228,1099008066954502308),(1229,2150190453584585897409895756611588),(1230,127557107761288),(1231,1013429776952729733),(1232,129757876101284),(1233,12282134673),(1234,1098999269653364883),(1235,12282232968),(1236,172881056005568493751888534610895322628102),(1237,1148544363783618662),(1238,468430992873914404),(1239,864796144500637868),(1240,571992890495377430),(1241,1044962122311065775),(1242,9408852891972372971662),(1243,123709488152726),(1244,572022030372397118),(1245,1044961022799421613),(1246,116010759012502),(1247,56631627382820),(1248,999920078253867162),(1249,490934144717955118),(1250,11342733448),(1251,76772988219046801751597109),(1252,463901001410486280),(1253,999917327058518166),(1254,140752858087643),(1255,1144045712428294318),(1256,69521647352044072953806944),(1257,140753327849651),(1258,1153027620230996128),(1259,55528894382085),(1260,4685909891719199383574),(1261,968374537145335958),(1262,1098981675319574661),(1263,207996898736437491427413622790),(1264,106114214838408),(1265,87970997764241),(1266,88515048603696),(1267,571992890495352870),(1268,1044961022799683748),(1269,45633759518740),(1271,1153061708850118878),(1272,9076897063191639670932),(1273,572008833883758630),(1274,468430991934283783),(1275,572017629976780822),(1276,32989040255012),(1277,77380661420818781403725986),(1278,572010484829143110),(1279,633902377547789809852758638692),(1280,531458844581601318),(1281,571992890495377446),(1282,117108055801989),(1283,1153061155536969854),(1284,17181712591),(1285,77682044230938700020359250),(1286,3837377660034230853670),(1287,126453904359440),(1288,10738647061),(1289,14698586308),(1290,53332018872373),(1291,1153049061848645807),(1292,860244157368016937),(1293,9445602264932790042685),(1294,77380034150470326601253037),(1295,1153052362061512877),(1296,1148555905367113890),(1297,114905475416096),(1298,414377898519330836),(1299,55529833930793),(1300,77380661254186693830131752),(1301,81919790981188),(1302,1098981675453816996),(1303,11342708886),(1304,140750441906352),(1305,1130507972356915350),(1306,860257356004376686),(1307,633902075685373372110017118224),(1308,35667370430758767011749926),(1309,1098977826827509908),(1310,9003056068993060544676),(1311,1044935730676441223),(1312,53332018872340),(1313,53332622876704),(1314,348491351381339268186220843593041638514741),(1315,1148553160883396798),(1316,1153061708850118846),(1317,531454996156563478),(1318,123709488275652),(1319,8560320698775009263749),(1320,1153061708715843777),(1321,9371909852130196578344),(1322,75566940623001156706558099),(1324,134155788370116),(1325,7674566190327676371077),(1326,140754602811585),(1327,87970863448087),(1328,936841641964216462),(1329,1108007568822427798),(1330,454899300049502253),(1331,127557309087879),(1332,135254628819094),(1333,1108007568553975958),(1334,11342708884),(1335,117110136520868),(1336,292766963879641105),(1337,2150190453584401461496005454520324),(1338,1013430876867526816),(1339,77380476818282152060166194),(1340,1098996520874180756),(1341,65894242622850078675615876),(1342,1040456870329131143),(1343,1153052362061488304),(1344,134153036538019),(1345,32989040254996),(1346,123709689569413),(1347,140203236171938),(1348,123708347285640),(1349,123708011634850),(1350,9076811512392852299974),(1351,1108009218089869510),(1352,118210789040275),(1353,9445881521099599618236),(1355,4353927054535982620710),(1356,633902377916810261919564226722),(1357,314470321470415540720478142508),(1358,140752589643936),(1359,140750441922748),(1360,70124449861223921988305032),(1361,69521019978091384634785926),(1362,11208491143),(1363,126459139391593),(1364,1153045214430601376),(1365,140752589529248),(1366,633902378137590167621295579177),(1367,1035951070872674400),(1368,140752589545632),(1369,14429905059),(1370,1153045214095073440),(1371,74357424264358147099336872),(1372,10738647173),(1373,118211795378312),(1374,292763115857453076),(1375,140203236565190),(1376,5192928276871493960140774963601461),(1377,114362497957957),(1378,30528586976011525214773280),(1379,1144003374250197046),(1380,38387232159441056772317225),(1381,140754267447484),(1382,9076843046387410083975),(1383,1148538865956855970),(1384,117112082825397),(1385,636364051456599911014700556424),(1386,124807187701924),(1387,124806717800596),(1388,118211795779765),(1389,633902377547789809851483062324),(1390,1013430327111630998),(1391,9445795929613512597664),(1392,1148541614467629206),(1393,30528956005469142141804585),(1394,1040432131183132807),(1395,7674764365205163090062),(1396,1107986125795221654),(1397,9261089783251350077590),(1398,1040435979809628310),(1399,123709488275639),(1400,1044962121102721159),(1401,122105418783585388506456096),(1402,14905446628855638204448),(1403,21103644608687471038461506607202508832),(1404,468430992873930790),(1405,1099008066215968891),(1406,14905446628855168483360),(1407,9445692324827353317416),(1409,1148544912331382946),(1410,959359089606967336),(1412,59380540940324),(1415,9445881510650816422063),(1416,9076870068535266418886),(1418,77380661402821425928437922),(1419,17114259637),(1420,9445795941160196800676),(1425,8560113498003617153156),(1426,8117526758669507674244),(1427,100617059377302),(1428,63777589254200074196631684),(1432,17613609726801645310645872814238875652),(1433,69822679752751),(1434,454896551270432809),(1436,3837386668332997222436),(1438,743151119899574340),(1439,1153061708849987774),(1441,752191854459879465),(1445,1130538760830238870),(1447,35737685082148),(1448,53332018855968),(1450,35738289045521),(1451,53332421550148),(1452,69825498669088),(1453,572010485097603104),(1455,17114521790),(1456,140754602877118),(1457,1153061707239317694),(1458,106115690905654),(1461,7674777876553801015436),(1462,17114521793),(1464,35737148137504),(1465,292763115588943889),(1466,35667149065325183895003177),(1468,8560284662830829052040),(1470,14295908557),(1471,981897982156210240),(1474,1144034165945630846),(1475,1148553159809441982),(1478,141301539963061),(1480,17114521813),(1481,118211393142934),(1483,81917978796085),(1486,4021795574921199894572),(1487,13466600604851732316226),(1488,4021795574921199894577),(1489,906210496653208160525018054702),(1491,127008492937429),(1494,1098981675453816980),(1495,140204243271902),(1497,140754602934455),(1498,58830852235300),(1499,140202632470718),(1503,127008694124740),(1504,4353679326866038972454),(1509,4353900032388126400519),(1514,35667149065323536439697440),(1516,9445701345220747591734),(1519,9445881511203122577584),(1520,486445941273698372),(1523,17247526976),(1524,9076766462650871070886),(1525,968378385771675814),(1526,9445723861023552995476),(1527,69826908086366),(1528,572022031244877918),(1529,69825297129531),(1531,17248010304),(1534,35737684967444),(1536,140203236540631),(1537,4353900032388327727111),(1540,4686022498754260246607),(1541,454899300049428500),(1542,108312969494662),(1544,1026940575633997924),(1545,414377900465856589),(1546,1153061709118496990),(1547,127008023158934),(1548,463926291520102436),(1549,675614714923229234),(1551,3837386693623241170985),(1553,9445795929612170174575),(1554,1144020420103487504),(1555,58830852235332),(1558,423386197419933718),(1561,604179122219522228625630871684),(1562,140202498031797),(1565,14905446628855839596585),(1569,17114243245),(1570,981902380337037398),(1571,21103644601263457654040081686669410348),(1572,118211594346631),(1573,8560316187477793742984),(1575,127008023117960),(1576,126459138875433),(1578,454893802491289620),(1581,122408425186410819356295234),(1582,572024230267830327),(1583,1004420928631717972),(1584,74357498236005667501957255),(1585,127557241962632),(1586,1004420928095387712),(1587,3837386691973973729321),(1588,121502545199136),(1589,463926291520200745),(1591,118211795656837),(1592,1044949476517675141),(1593,127008492937366),(1594,135254360342735),(1595,8560316187477793636484),(1596,4990076940713688697035309785858180),(1597,609136625549358428175966994566),(1599,127557309087877),(1600,8560316187478465282246),(1601,936857587298787463),(1602,8191322751502737924134),(1603,122060220588167),(1604,8523395679379461947524),(1606,140754602860749),(1607,936844940499099788),(1611,127557308579911),(1612,3911173669917072728105),(1614,1468220762757849127),(1615,463906499438460975),(1616,4353895502396998729735),(1617,4353900032388126875727),(1618,140202431144134),(1620,959375034069352613),(1623,53332622876737),(1624,571992890830938144),(1625,515044718053547161498277707908),(1626,67102983767830900373586054),(1628,12148015237),(1631,1126034063100747996),(1632,69825498636355),(1634,140754267447516),(1637,9445777926760882086064),(1639,981901280825409620),(1640,7932856639454627004456),(1641,1108007568553951415),(1642,454892702778163205),(1646,99516540919941),(1648,950348591616041092),(1649,1187975),(1656,1148553160883445982),(1660,1153049061915730065),(1661,572022030170832955),(1662,959370086871089300),(1664,1108003720128938134),(1666,35738289086496),(1668,1099004217925476562),(1669,1153051262080164028),(1671,4353895502396998885398),(1672,140752589668512),(1674,25994783133581884581265412),(1676,34088551882774),(1677,1098999269653364869),(1679,1153061708313141438),(1680,4501537032622733451317),(1682,53332622934081),(1684,1153061707239112879),(1686,70126147096801536703266948),(1693,140752589668572),(1694,53330676531260),(1695,53332622876689),(1698,35737685082132),(1699,35737819324436),(1700,46733606690866),(1701,127558449922184),(1702,140752253788333),(1704,46733606707253),(1706,15369674899),(1708,1040449725517054102),(1709,12282232967),(1711,12953223304),(1714,140754602811582),(1715,38387232159450402621153321),(1718,1108003719927685270),(1719,10067542161),(1721,1098995421161300116),(1722,14462468055461750177808),(1723,292768063391268881),(1724,1108007568553951367),(1726,53331683287072),(1729,1044935730206638215),(1730,1044953324808372359),(1732,14430150861),(1733,1144032512986611838),(1734,125908847075509),(1735,1843420),(1736,118209647952019),(1737,127557309071529),(1739,35738154827793),(1740,9445804952206936891567),(1743,116560313360519),(1744,262474118076930293647676858374),(1745,571992890830938160),(1747,2576128490155799620174094440783916),(1748,1153061706366836926),(1749,114362498449541),(1750,1071984270166909094),(1752,604186074354943536044875022504),(1753,999887088542466111),(1760,125908511531215),(1761,1062977070777794597),(1763,7932955736241568268438),(1766,1044962121103302792),(1767,77380661366800326631866544),(1768,17114652735),(1769,17114636508),(1771,5963320608758734235036160794886150),(1773,14315123789751604518916),(1774,123709354033348),(1775,119859586490514),(1777,118209648001171),(1779,12752183462),(1781,21103746035597721608254844369900052517),(1782,53332488618001),(1783,1468229559052197894),(1784,82473305383048),(1785,572017632325853246),(1786,84024698282161779601981458),(1787,1108003719927611575),(1789,17047142519),(1790,1108003718115508390),(1791,14362787959),(1793,127555161366694),(1795,122060220211335),(1796,127008694296791),(1797,1153051262348558512),(1803,252559716987521837668862312452),(1804,1035953270835454006),(1806,418867754385711137),(1807,17614096561584327188230061121174118446),(1809,792726454291169425),(1810,792726454156722215),(1811,105007723020320),(1813,262460819745340580137078677510),(1815,1008926177124515936),(1816,140753462165709),(1820,122060220588179),(1821,1153049063325302960),(1824,454892702778335252),(1825,17047535735),(1826,14161494171),(1827,1108003718585311410),(1828,118211661512887),(1829,2028404386586195586886435954900998),(1830,14905541226988472623148),(1834,14765695109),(1835,990909029970133125),(1838,127007553274052),(1841,118209782218888),(1843,468400752277233669),(1844,10738622600),(1846,572022030170824763),(1847,119989097627488584571437060),(1848,110016086962603933848379412),(1849,1153058960138141884),(1850,9445881521099197178046),(1853,81917643251765),(1855,463904850171043881),(1858,1099008066820260036),(1859,1062977070778040484),(1860,15089679871965743341574),(1862,127006345191605),(1864,6161744005855139651654),(1867,8412674664949647474820),(1870,53330676514864),(1872,2089185),(1874,2028404386586195586889184733970438),(1875,7342691439533838475398),(1876,53330676531248),(1877,4686004471159463534630),(1878,105009870544944),(1879,572022030170808375),(1880,382843356084346900),(1883,123158255108150),(1884,53332622811201),(1890,8449626720783950127268),(1891,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d40148299095d 0x13d205cc8a1107a 0x154c2c6852b107a 0x223441e81ee8177) (w 0x26460840bb8176 0x20c29f85470166 0x203c27a82b50962 0x5742a9883d02c2)) (q (w 0x228405d815d025a 0x20f43d740b98172 0x26c45080b910ee 0x9cc2da88e68137) (w 0x217441c86ad0532 0xc2205cc86511ca 0x1bdc34a86a106de 0x2654313888b05ee))) (q (q (w 0x16ac47389d1092e 0x1ab41688885097e 0x2394432885d1072 0x227c05c88ed0d7a) (w 0x11fc43a40b98136 0x26e04d889f0172 0x29dc6b284c30589 0x323437086ad070a)) (q (w 0x240c6b240b99032 0x17e44ca80b908ea 0x2e615d89c71582 0xe0c5d98d650ef1) (w 0x2ee4338851191a 0x2e405d8a2715c5 0x1a6c4fd40b98136 0x2b3a095c6e11aca)))) (q (q (q (w 0x323409582c508ea 0x4b640c8867109e 0x1f744a0895b0c89 0x5e431e8386843f) (w 0xe1443c8d651282 0x21fc40e8c8d117e 0x1f9c2d942998d5a 0x220c0e1894112b6)) (q (w 0xd641f487bb0b42 0x17fc01c86bd06a6 0xd8e075822e8613 0x189c19883091a79) (w 0xc2614c890d186a 0x2fb440a833114e1 0x395411781b702d2 0x58c42686ad01d6))) (q (q (w 0x4b414c8d4d0612 0x30540fc87ba8533 0x14ac69286e10a96 0x123c3c98af283f3) (w 0x126417d881506b2 0x208c31e83eb09de 0x23f401c81c31282 0x15342a5846702c6)) (q (w 0x23ec204809c8613 0x16342c9854b0612 0x7e45c28163092e 0xa64295853f0a8e) (w 0x2eca04ec2f1025a 0x207443488eb0e9a 0x1e2c09a871c825b 0x258c0f68a970c7a))))) (q (q (q (q (w 0xd4c1f48d650f76 0x189c2ff8397073a 0x1be40968331121a 0x58c64686e10d5a) (w 0x21a409580a8825b 0x16342a58bb31042 0x4b4295853f02c6 0x13ca096c6bd191a)) (q (w 0x11b423489270ece 0x1efc3e18a70826b 0x112429781350f26 0x17fc35e85910b1a) (w 0x9840b188c711fa 0x258c0f687b4826b 0x23ec303849083db 0x2e8440a84b103da))) (q (q (w 0x19141ce82850526 0x1e443c987dd0f86 0x7b613088c711fa 0x168447d86071365) (w 0x111c22585b30b3e 0x15340f685370b26 0x58c2ff81350aa2 0xe7421e87c2826b)) (q (w 0x1e4c3df829303ca 0x112c2d941ed82c6 0x17fc2d081ed088e 0x181c20482b683db) (w 0x153424581ed11f6 0x164c5c2854b0aa2 0x14ac29f85470b1a 0xb1c0b1813501be)))) (q (q (q (w 0x231c426889510fe 0x27405d812d11fa 0x1af404d83890172 0x11c414183f2813b) (w 0xbf44fe85db04d6 0x3d448286770cf6 0x154c35e89d906b6 0x2c245ea87688173)) (q (w 0x29543f140bb8b42 0x39540f086ed0bd2 0xbcc09e86750ce6 0x4b635686070daa) (w 0x4b455380bb10c1 0xe741ae82851386 0x330419d8b59072e 0x2e44288bf317de))) (q (q (w 0x154c2c8848b0892 0x154c10681630d7a 0xe4a05dccc115c6 0x154c428884f02c6) (w 0x4d635e851e825b 0x33042c8844915ee 0x4b42a98bf317de 0x58c35e80b90176)) (q (w 0xfa04ec09b013a 0x2d429f8a1308ba 0x20c6b281691822 0xa14149880f0962) (w 0xcec1cb839d06a6 0x26c646809d10be 0x58c41e8c8d15b6 0x1efa05dc09b013a)))))) (q (q (q (q (q (w 0xcec5ac839d0526 0x23c42c88449026a 0x154c0b1885f116e 0x2e41b9888c825b) (w 0x154c634812d10ee 0x2740b180bb11ea 0xd14445409d8136 0x1ab41398aad1582)) (q (w 0x26c04e88e510ba 0x29fc3718e2e8177 0x181c32586f90f9e 0xe6c4738331050a) (w 0x4b61ad8d67072e 0x37c09683731115 0x20e4356888510ea 0x26c472886510ba))) (q (q (w 0x4b604e80bb11da 0x239c14286070f9d 0x4f61ad8d670736 0x4f444580eb00c5) (w 0x4b42d58ac510ea 0x219442e88b30d5a 0x2ec476809b11ca 0xd8c43a4063813a)) (q (w 0x57441c86ad110a 0x222c6b388e6825b 0x48404881030826 0x2b40598253055e) (w 0x57c40680990106 0x14fc2a385ab092e 0x23b4031815d025a 0x217447288650176)))) (q (q (q (w 0x922031c09b013a 0x1a7c1a6834b07ba 0x246662896f0d3a 0x1ff204dc62b0d5a) (w 0x14ac23a858d02ba 0x214c57f85530136 0x244497409d80c6 0x18ac2d486ad004a)) (q (w 0x1b8460a84ae8123 0x180452240ad8a96 0x2e1417b893f0cea 0x1af405688a9109a) (w 0x2442a3853f0c56 0x16342c9848b04de 0x12ba056c0910a56 0x18ac35689550606))) (q (q (w 0xecc50c88fa8177 0x19c456382f70812 0x58440a8c25093e 0x2ec454884d170a) (w 0x2442a3853f0c56 0xa5c13780ad02ba 0x8241af89a88123 0x73a056c2bb0a32)) (q (w 0x2ee662869f07ba 0x13a4338849f07c5 0x58440180eb0546 0x122c306866a825b) (w 0x37c0968591027b 0x2ec04d882510d6 0x1b64371870b0c7a 0x1af43568cc50d3e))))) (q (q (q (q (w 0x26e04885530c56 0xb5c28c8cfb0f35 0x2fbc15d8209015a 0x57456f87d6815b) (w 0x110c0b083ae825b 0x4b400f80150036 0x5742a3853f069a 0x6c0b08022825b)) (q (w 0xad449f801f002a 0x1b64385863d0ce2 0x154c315812d1596 0x2c412e8032825b) (w 0x26bc19381508067 0x40c01982af06a2 0xcc405688810163 0x308c38540ad85a2))) (q (q (w 0x2b2c41f86d9047a 0x200c04c8ae7015a 0x4b44128b7f02c2 0x33042a9862b0d7a) (w 0x2b60ae85470a7e 0xd2c40e82f702f1 0x60c2c7881c825b 0x1c2c31e8671127e)) (q (w 0x2b2c34e86a10db2 0x14fc31586ad025a 0x1e9c11e412d8a8e 0x2b2c41f869d0d42) (w 0x200c04c8ae71052 0x20944358b7f02c2 0x57424580ad025a 0x14fc2a3858d0b12)))) (q (q (q (w 0x1af4356809b0a56 0x27404885530c56 0xa14338409180c6 0x26e2c8839d0916) (w 0x11f423c842b02b1 0x2c6417184e8813b 0xa4c51b40ad8d5a 0xf8c328839d050a)) (q (w 0x213406f8163015a 0x18ac2d4892d10fe 0x3314371869f1ba6 0x26a096c96f0662) (w 0x1af4385863d02c6 0xcc466286d90c56 0x2ec096855312de 0x122c705412d804a))) (q (q (w 0xcec1ce8593050a 0x4b4295862b02c6 0x73e2a98d2482a3 0xe5c14283531b9d) (w 0x21fc0bc864d073a 0x26a0fcc3310c56 0x20a43278397007a 0xcc43158b850886)) (q (w 0x19344268828807b 0x288c338409b8ca2 0xf404d839d050a 0x14fc295862b03f2) (w 0x4b40a883310a8e 0x194409e8592807b 0x21fc2c781b1047a 0x1a74350884d170a))))))) (q (q (q (q (q (q (w 0xf4565883f12aa 0x14ac31586ad02c6 0x54409685470a7e 0x244096852b039e) (w 0x264c031403d80c6 0x20e40954091807a 0xc0c4c78d648137 0x23ac445809b10ea)) (q (w 0x1ab46e989550b56 0x217441c80630c56 0xa8c11e409b807a 0x2ee05d80628257) (w 0xd4c04e8c8f1019 0x368c1ca815d02be 0xf8c32886f3073a 0x20a4056803f07ce))) (q (q (w 0x1b8c05d88751a9a 0x18c3158cc50d3e 0x24444f885d1072 0xcc401e809b11da) (w 0x121c0b48032807f 0xa4c379880d08f6 0x2c2019c8c5050a 0x57c406849f0132)) (q (w 0x359c445803302ba 0x21d418188e7155e 0xce44f885d0c56 0x2b9a04ec5f70ec5) (w 0x5740af880d093e 0x1944379809f073a 0x151c2d580331052 0x18ac3568331007e)))) (q (q (q (w 0x227c42e883900c6 0xf404d88ed0122 0x1bcc23d8e0a8067 0x27201fc39d050a) (w 0x33e204ecaaf0c92 0x264573823d0c1a 0x5740af880d093e 0x20e4315833b007e)) (q (w 0x222c0088310807f 0x2612008c35306b6 0x5740af880d093e 0x6ec04f80110736) (w 0x8f432886f303f6 0x163c0c581b30362 0x16ac04e803f10ea 0x1a5434e86a10a8e))) (q (q (w 0xcc565883f12de 0x24444f809b11da 0x18ac01e883910ba 0x1f5a008c6ad00c6) (w 0x3ac27140338b3a 0x242406b852c807b 0xb7c34382bb057e 0x22844358193166a)) (q (w 0x122c5b58802807f 0x16342c4815d02c2 0x1b443b8871280c7 0x841e48ec48123) (w 0x14fc00e801707c6 0x20c20b409b8a8e 0x27e540881c813b 0x2b607581030e89))))) (q (q (q (q (w 0x44058c73110a5 0x1c8c43340bb8b02 0x4f62c08011025b 0x11427486990159) (w 0x5461638e9714de 0x214440c884f12da 0xe5c1c78e4c839f 0x2e40e7833b073a)) (q (w 0x11242c881350f26 0x9409e855316b2 0x58c43188550d5a 0x1c8c529413d8176) (w 0x13b409e852b0b1a 0x2ec0b185810022 0x226406b83d28177 0x65460c413d9ce2))) (q (q (w 0x8244fe87471bde 0x22041e584b50092 0xdcc01e892b164a 0x9472a813d10d6) (w 0x14ac05d85ff104a 0x1e4c3ec84310b1a 0x4d43dc87ad0f46 0x2f9c4528b590b22)) (q (w 0x22845fb85530892 0x1af42c080110e62 0x2c2433e8ba2807b 0x8740c7824b05c2) (w 0x39b40a38e710682 0x1e543ec87e5007a 0x16342c881350f26 0x22945f38b590892)))) (q (q (q (w 0x2ec2ff8bf70aa6 0x160400887311142 0x1ec01f403d8d7a 0x2ec2ff8bf70aa6) (w 0x58440186bd1142 0x16040088731007a 0x112c6048b9c807f 0xcfc72085af0d02)) (q (w 0x4f403d886a827b 0x4fc09b85890aae 0x584401803f0286 0x2fdc2a98be7007a) (w 0x4439888a10176 0xb7a01ec6bd0b02 0x226201fc1430282 0x1ee0c98b3513be))) (q (q (w 0x7b209ac1350b21 0xffc533413d8d7a 0x23ec72a8607164a 0x1634297852b027a) (w 0x21fc0b185910916 0x213447e803915c6 0x13c425a892a827f 0x2b8c43f813f08d2)) (q (w 0x163429585910072 0x2bda09fc6bd02c6 0x2fbc0a0cbf3026a 0x51e35e81630892) (w 0x16040088723027d 0x2ec01e8039028e 0x51e5f788fc827f 0x1e4c57a81511129)))))) (q (q (q (q (q (w 0x58c01c852b0a6e 0x2b20a8c84d11fa 0x4f444a88fb0daa 0x23f40b1879315ea) (w 0xe4571887f109a 0x181c64b84f6827b 0x20c6b788fb01e2 0x20542d981ed0d06)) (q (w 0x4f4247844b088e 0x21fc0a885930916 0x9439188fd12e2 0x1af42c080110d5a) (w 0x4fc2a685510aa6 0xe42ff8ae302c6 0x2b9a09ec03d0176 0x154c0a04097812e))) (q (q (w 0xf405d813f82c6 0x1c8c47a88b711e2 0x2ee09e85810022 0x3ae20a0c5530269) (w 0x23d405d81518aa6 0xf42c080110e46 0x39543fc403d827a 0x138205dc3dd1b1a)) (q (w 0xf743068e551a5a 0xf46c6803d0d5a 0x2fdc2a9858d0a56 0x190a09ec5810022) (w 0x19fc482870b04da 0x9640318b7e832b 0x6d45be803f049e 0x10407586a310d6)))) (q (q (q (w 0x18ac50985c30316 0xf74306828f0112 0x1ab45fb85530e62 0x4f401e85810022) (w 0x1063988010807f 0x1632031c39f09e5 0x34b209ec54d0a5e 0x39546848d8d0c1a)) (q (w 0x73e1ee858d0a56 0x231419082871161 0x33c5fe897083db 0xf7414780890316) (w 0x940e785530e46 0xf42c080110d5a 0xf601f8163007e 0x12ba01fc151027d))) (q (q (w 0x281c09fc7310712 0xa920a8c731007a 0x6144bc41cf8e62 0xf439882a503f3) (w 0x16240a18e1c841b 0x87607484da8287 0x29b409380e90855 0x22a2124c15d010e)) (q (w 0x309c3c2425d8cca 0x9041aa87431c96 0xe5c2b6802d04ca 0xaec54182d7073a) (w 0xaec30a825d0676 0x82401c803d03d6 0x2c92137c58d0d7a 0x21c3098e550396))))) (q (q (q (q (w 0x16cc43b40df81be 0x13c425a86831256 0x107c20e83cb07d6 0x243431380870c26) (w 0x21fc42680de84e7 0xf435e826f04e6 0x14ac2c8848b041a 0x66c39b40df8b1a)) (q (w 0x24ac2db87d310fe 0x3d425a86830752 0xf2c1f584f309e2 0x21c309841f083a) (w 0x14ac06f872311ea 0x16442c684490916 0x1af41048039007a 0x3d60b188a881bf))) (q (q (w 0x3d40b182f910d5 0x8340b1825c81eb 0x58c5fb419b81be 0x9bc0cd80f484df) (w 0xea206fc20d01be 0xfac27884bd173e 0x184c20f841d0796 0x122c05c88a1010e)) (q (w 0xf409a85910892 0x37c5f7820d0072 0x14fc1b640f58d7a 0xf0c5bf877f01c6) (w 0x26404a83df07ae 0x200c2588a61083e 0x2094043861302c2 0x37c07a815d0172)))) (q (q (q (w 0x37e106803d0d5a 0x12bc0488c4310d5 0x3234422814b16fe 0x20944548bf71102) (w 0x184c10d4091807a 0x3d6584818b010e 0x52e44a83e9111d 0x66e47e83e911ed)) (q (w 0x16845ea8ba101e9 0x117207ac2850072 0x223447a82430e46 0x117402f4243907a) (w 0x6140ec88fb0e46 0x3d40a58de70206 0x23141cb83530486 0xf435e813d0676))) (q (q (w 0x112410680df0122 0x2440b1858d0a56 0x1ce202fc20d01be 0x3d614e87230c9e) (w 0x225416380ab1175 0x3ac2bf823b01ea 0x1c8c13940ab8d5a 0x122c29580ab10fe)) (q (w 0x17c0b185910b1a 0x83401e86bd0122 0x12f46f5405f81be 0x168427889270b6e) (w 0x107c45183eb0796 0x21c309881b083a 0x112401c88a11102 0x306a048c5910916)))))))) (q (q (q (q (q (q (q (w 0x21c0818e6d057a 0x387a048c8810122 0xcec462839704ca 0xe40488bf316b2) (w 0x164409a86bd17de 0x3ac55040918892 0x21ac04386130157 0x18a07ac8251102)) (q (w 0x107443c83eb0b42 0x21a404386131036 0x2bf2031c1eb10ee 0x15fc11d82611c3e) (w 0x1e4c3ba806301d6 0xe43568b590f72 0x112409a86bd17de 0x3d45f985910916))) (q (q (w 0xf410680df0122 0x3a43f6405f80be 0x21c5368d5b1cd2 0x17c0ae81631102) (w 0x17e106803d01be 0x18e27188c30249 0xf402f8797039d 0x183c1ee8d928123)) (q (w 0xf42c8848b01bf 0x21aa0a5c05f01eb 0x37c048848b0286 0x58c02f803d0ab2) (w 0x389c286405f8296 0x17c124814a8123 0x388c011405f807a 0x5400d8183030a)))) (q (q (q (w 0x3cc7374143803e 0x814144887e81e7 0x14ac19881388297 0x374c39181399596) (w 0x21fc121c62b0dc2 0x9be2a38b7e84cb 0x1c8c60a815104b9 0x2fc3a141518dc2)) (q (w 0x2fe54181370ff6 0x54209bc6a31285 0x54602f85530a96 0x21ac41280eb0a29) (w 0x152c01e81510296 0x20ca0a5c05f0aa6 0xcc453b83970d32 0x1b843568723126a))) (q (q (w 0x9043c341518576 0xb5c218835906aa 0x231419d8537072e 0x1a6461942738576) (w 0x110c010801d002e 0x33c1a98d65167e 0x32343568a83072e 0x184c2ec42838e46)) (q (w 0x14fc19d82828513 0x52c02f854b02a2 0x1df42478d7482a3 0x58c0a842839c3e) (w 0x249c09d41518296 0x1a6420e892b07d6 0x1c7459f863d0cb6 0x2434198839706a6))))) (q (q (q (q (w 0xa5e39186ad126a 0x1c8c1a485d902f1 0x13744e28613010e 0x14fc2c9848b083e) (w 0x21c30982970a56 0x1c8c60a8c8d0f76 0x152c01e86bd0dc2 0x5440a5805f0aa6)) (q (w 0x29b20a5c14b02c6 0x5ac4928e69043a 0x9041414151810e 0xb5c2c9835906aa) (w 0x231419d8273072e 0x3da10ec1630576 0x3ec08087ef0352 0x21fc4b8823b024a))) (q (q (w 0x21c0a888a9043a 0x940a588fd109a 0x154c01c803d03d6 0x52e02f854d0aa2) (w 0x14a4098845d0479 0x1764054853f0986 0x184c5d983191042 0x8763708723191a)) (q (w 0x40c09280cf096d 0x52c10e42738da2 0x87601e805f0a96 0x25c419d80910fdd) (w 0x92409280e901c6 0x21c0a881031152 0x154c0a5821d112a 0x17e01e802500be)))) (q (q (q (w 0xa22048c48f1af9 0x1cc4173414b8e46 0x87630883ee82a3 0x72014c13f0051) (w 0x125c25187ed1426 0x37c6aa83dd01d2 0xf410688a10112 0xa209fc05f0bf2)) (q (w 0xa639386ad14a2 0x35541ee81570835 0x9720abc777010e 0x27f212ec7010e46) (w 0x1f9420e819507d6 0x11242458365010e 0x4d430a85910b1a 0xaec12e88a90aa6))) (q (q (w 0x834452886b1102 0x17dc01e86bd027e 0xe7209ac00700be 0xaec10486151d4a) (w 0x374c49a8e190662 0x173c003858d0a56 0x29da09fc6bd0bf2 0x30440cac53f0986)) (q (w 0x173c370817b0296 0x52e3918c8d0bf2 0x1b8431581391ba5 0x386415d814a8273) (w 0x1ab409f854b0486 0x17c2fb803d03d6 0x37a09fc5cf026a 0x8ac09d853f10fa)))))) (q (q (q (q (q (w 0x173c380803d027e 0x1c8c646805f0bf2 0x17640ca817e8277 0x21e442082bb1356) (w 0x17c2fb803d111e 0x4fe3918c8d0dc2 0xe6c142881f0ce5 0xfa460a83530a96)) (q (w 0x17dc391813f0c8e 0x4fe370813500be 0x52e22c84550b85 0x55e311818302ad) (w 0x386209dc13b027d 0x4fe2e782230172 0x225419d8e7b0111 0x4d409f80f50aa6))) (q (q (w 0x2e443f40f580be 0x4ec09a80f510d2 0x223c05c88fa81eb 0x854079874a8173) (w 0xd641aa818b0f02 0xe741cb82d7050a 0x299404389d70676 0xaec34988fd11ea)) (q (w 0x1af402f85f7007a 0x1fcc26189a481e7 0xf5c1ff83f70152 0x14ac20f841d1caa) (w 0x21c2c8858d0916 0x2e407988950aa6 0x17c2fb803d0d5a 0x4d407a813b000e)))) (q (q (q (w 0x65615d8b4e81e7 0xf407981570171 0x4ec09a805f0bee 0x229c43c40f381ea) (w 0x17dc079886910fe 0x3d409d813500be 0x6ac1ee828e81e7 0x228441e815081eb)) (q (w 0x17e401e86ad01ea 0x20f44ff413580be 0x27ba09dc723191a 0x1a5c1bd864d08f2) (w 0x1e5c6e98acb0136 0x1c8c37081ab07a2 0x17c2fc803d0276 0xf407a813e8137))) (q (q (w 0x3cc04d813500be 0x3d610288a28137 0x4d6075890f04a9 0x17c2fb803d01ea) (w 0x1eea07ac09b01e6 0x69c543413b8e46 0x17c2fb87010276 0x4d401e413b85a2)) (q (w 0x4ec05c805f0bee 0x26e07a809b01e6 0x17bc1ff80fb0789 0x754390821904ea) (w 0x3ac043823b024a 0x1cc449989788173 0x17e445040f38562 0x5ec07980f59146))))) (q (q (q (q (w 0x2dfa09dc05f007a 0x3cc5be8a13092e 0x1a8c1ee879701be 0x17dc35683dd0b86) (w 0x57409d862b00be 0x3ca09dc09b007a 0x297c61640f3921e 0x275c05f8e17019e)) (q (w 0x17d430a820906c2 0x97415d88a90aa6 0x3cc452886b1142 0xf40f586bd010e) (w 0x574003805f0bee 0x2fe09d85cf0136 0x2fa079c5f70269 0x17c07985f702ae))) (q (q (w 0x220205fc13b007a 0xf405f8821039e 0x2df204dc09b02c6 0x11dc203801d026e) (w 0x21c06f8a130836 0x19b205fc3dd0d5a 0x1f5c25381450cae 0xac4398802903a2)) (q (w 0x5ec07a808713c2 0x26c01e805f0bee 0x17dc01e84ed017e 0x284c137402980be) (w 0x29f43f68c0d1caa 0x4d42928979054e 0x7642fb82dd010e 0xf404d802900be)))) (q (q (q (w 0x1e5c02985c281e7 0x14e31585a50eee 0xf4356802901e6 0xa604d805f0bee) (w 0x6e2079c33b04e5 0x4d651f8d830552 0x18c20f80e30786 0x1644295848b1caa)) (q (w 0x3cc11185530b1a 0x5ec01485f70456 0xbc402f8249010e 0x21c055803d0136) (w 0x5ec04d85f7007a 0x13b405f402980be 0xf4014805f0bee 0xa9c0d285108053))) (q (q (w 0xb5453e80870cf2 0x76402f85f705ba 0x2ae01e809b0052 0xb7416a81070cf1) (w 0x2ac22f82f50bee 0xf404d802900be 0xf4356802900a6 0xa604d805f0bee)) (q (w 0x222c01ecd670eb5 0xa4473801110ba 0xa4008831b154e 0xf418d405392d6) (w 0x4442e8aaf1116 0x32fa01ec02911ce 0x18ac01e85430b9a 0x1ea01ec6ad00a6))))))) (q (q (q (q (q (q (w 0x220c4b1844f0676 0x14e012819318d6 0xcec16f80cf0111 0x23941ee828f0316) (w 0xc6c42e887500a6 0x32a2029c0290022 0x3ac5378b8d1476 0x2abc02982c70d5a)) (q (w 0xf401488e70022 0x14e0b88852807b 0x1bf201ec96b0079 0x7431b86550f7a) (w 0x1d44cb841707f2 0x1ab472a8d8d100e 0x1a8c34f83dd1426 0x17e2a1883b098a))) (q (q (w 0x227c6af86dd122d 0xf4044c0870052 0x574682409b92d6 0x2e5c07880870242) (w 0xe5a055c35b1362 0xcec0eb839d00e2 0x49c067891702ba 0x184c0438e5500c6)) (q (w 0x1c601481031072 0x21c24b8b790249 0x40c03885ab0c26 0x1c601480ab1116) (w 0x3dc2d581a91649 0x184c0438a170396 0x20e4075823b053a 0x1c6014807110ea)))) (q (q (q (w 0x39540318135122d 0x18e04386131072 0xa41c4807106f9 0x72c07d889280e3) (w 0x21c11d8125171a 0x2ac43a80eb0c26 0x2ae014875b1072 0x4942d584dd18c5)) (q (w 0xb44309808700c6 0x1c4055888b0206 0x2c9c11d40638052 0x40c031887501d6) (w 0x1c441c80ab1116 0x25ac01e809b0052 0x125c251801680c7 0x13b430880be80e3))) (q (q (w 0x227a01ec063007a 0x10604480290082 0x42031c1930329 0xf2044c0290b5a) (w 0x26e380802900ce 0x16ac04184b11b99 0x5740af822f101a 0x2ae30388390d5a)) (q (w 0x2cc11780990b55 0x203404181690962 0x2ac1cd82850526 0xd6c41c803d0d5a) (w 0x104044809b01d6 0x19a04dc02910ba 0xa404480ab8e02 0x222c36a80ad007a))))) (q (q (q (q (w 0x20e401e86ad0136 0xe241be40898052 0x1c8c04480290082 0xf4055802911da) (w 0x182c05c40418052 0x22401e80291072 0xd741ca40298082 0xa64b580288083)) (q (w 0x4605d86ef0021 0x1ab41ee85c3077a 0xf430181570b4a 0x17c00840898052) (w 0x169435683dd0b86 0xa401e860302ae 0x2bea008c08905a2 0xd6c42840298662))) (q (q (w 0x42c28b405f90ce 0x26e2b384fe8113 0x26cc2f58a1d0479 0x39d434e86e70dd2) (w 0xdc4395864712ba 0x23f41c1819a8157 0x23c40c98bb4815b 0x2b605688908173)) (q (w 0x177205dc07f1409 0xfac2f240bf8bfa 0x186c30c85011396 0x2b42bd86bb0216) (w 0x2b646f889111fa 0xc2c353854b0a05 0x1c040a3810b0dae 0x186430e8a350d72)))) (q (q (q (w 0x59453840f38d72 0x3ce079889081ef 0x4d630d86190655 0x352209bc6491621) (w 0x3cc056413b8572 0x31fc1e140ad91be 0x4fe4f584d481e7 0x10cc251865704b5)) (q (w 0x6f45984145845a 0x11ac34184f0828f 0x1940f141519946 0x34ea0abc5ed0bd6) (w 0x36c75841958a7a 0x226c008889c8337 0x69e0af8b72834b 0x6e60c381890d51))) (q (q (w 0x21ca0e5c55f0329 0x1faa0e7c871004a 0x81600881d5804a 0x7c00a801b106a) (w 0x1ccc2b18194841b 0x8b61fa84fe832b 0x238a117c7110e19 0x1594116423b8d72)) (q (w 0xf0c4b98bbe845b 0x74010801702fe 0x1ccc01983668493 0x2acc41a403382ee) (w 0xce012803304ab 0xcc2a188311515 0x2ae401080ee8067 0x5dc0858ab50246)))))) (q (q (q (q (q (w 0x20d4012883084b7 0xcc112825b1516 0x5dc3998aab032a 0x17fc46d40338a86) (w 0x54077422590b6 0x29b418b83151cd2 0x1ccc2a18033010e 0x1b5c6fb403382ee)) (q (w 0x333c0128c4504b7 0xf0c1e283c71bba 0xdd42218021002e 0x1ccc6ad8aab0066) (w 0x333a019c177032a 0x33c20cacc45004a 0x1b24687425d8d9e 0x9ce15d87ca84df))) (q (q (w 0x199a144c68b1241 0x1b3c04d428f88ee 0x5dc2b48d108137 0x1a545a542978e66) (w 0xa244c486f48533 0x4441e142a78532 0x10bc72342b78232 0x159c11b42bd8dae)) (q (w 0x20c3ff42378d9e 0xb761a6836885ab 0xb8655f806508e5 0x4de36983f7026d) (w 0x332145c28b0f7d 0x33626482cf0222 0xb9e4448025110d 0x179a179c0091139)))) (q (q (q (w 0x94411e8a21064a 0xdc458783b50762 0xbde16682aa85eb 0xbe601280111199) (w 0xc0e0c281890be1 0xc2641a86d307f6 0x212c20a820701e5 0x73a079c3fb0da6)) (q (w 0x1df20e7c8730022 0xefc3d580938126 0x9140fd420787e2 0x1df218ac18f12c6) (w 0x2f2c3ee83010582 0x2435f82070c8a 0x13c05e8d14840f 0x10f44e482fb05fa))) (q (q (w 0x2f60e186bf038e 0x6e20e3c62b1341 0x972160c4c10d5a 0xd6c4fb425d8ace) (w 0x166422b8442862f 0x1c940ba81cb0b36 0xc263038308864b 0x6c00a801f040a)) (q (w 0x6c10243279082 0x1e62195c015003e 0x61c53743418bfa 0xbc53943458306) (w 0xfd448a8b928693 0x3624331853f0886 0x5400f801b0fe2 0x1b5c54187f2869b))))) (q (q (q (q (w 0xd4600d8015003e 0x5400f83f518f1 0x15e422143638036 0xb04371836309fe) (w 0xcec1a680cf06a2 0x13043f68d890d5a 0x7c00a87f10fd6 0x17dc4f442c18036)) (q (w 0x32c21a6c1890306 0x18344f4435182c6 0xd161a2881c86c7 0x5400f87eb0582) (w 0x17f456442c18036 0x39141928cb486cb 0x1fbc12e89130902 0x5b428083eb06ca))) (q (q (w 0x1fb411c81050ad2 0x7c00d83270fe6 0x2d7c3f7425d802a 0x58c1cb835306b6) (w 0x1fcc3f6825d1072 0xcc400f801b002a 0xc962bf881c84bb 0x543f8825d013d)) (q (w 0x245212ec01f0036 0x149c41c4327802a 0x6e425a83271482 0xb0406786cf0dc2) (w 0x6c00a801f0fe2 0xa140af81428373 0x21341ad8da3072e 0x206404f83310372)))) (q (q (q (w 0x6c3f987ed04ba 0xd020a1c015003e 0x1abc0a141b98bee 0x1abc1924143903a) (w 0x2acc40e832b0286 0x7c00a832b0fe2 0x18dc2e541438036 0x1aac0c4818307b2)) (q (w 0x15c42bb844284bb 0x1b843918aca864b 0x1aac31585ca864f 0x1fb21a0c1890306) (w 0x7c00d80150676 0x9543f982c10502 0x95600f801b002a 0xaec06a80dd1201))) (q (q (w 0xcac12a81428583 0x60c266817a8287 0x12ec6fa42558b9e 0x44e06a81128657) (w 0x5521b2c4bb09a9 0x7c21d85790266 0xd4c0a1816b0472 0x28407789e28267)) (q (w 0x4cc221857302b2 0x8d400d8015003e 0x133c0a1816b05a2 0x10f44ba413386a6) (w 0x211c41586830972 0xb6c1898247142a 0x36c36482bb1506 0x2454099844504aa))))))))) (q (q (q (q (q (q (q (q (w 0x6c00f80150fe2 0x2840778d6e8267 0x15a40ac85010906 0x8d400d8015003e) (w 0x28409988388143 0x50c0b582d106a6 0x245400d801f0fe2 0x54a050c4cf002a)) (q (w 0x4ce2808cb50906 0x5ac0a9ca2f1031 0x39fc00a89150286 0xd340bd40a18142) (w 0x60c1b1417b8b9e 0x26540a942358312 0x5ec0b582350fd2 0x6c00f80150286))) (q (q (w 0x7c48a80a10fd6 0xf2050c01b002a 0x2201ec0a10b9e 0xf4418817b8372) (w 0x7e440c403d8142 0x150424a84428143 0x8e62cc859b0a76 0x110c12ac5411551)) (q (w 0x1cb411c856b0ac2 0x1fcc21584288473 0x50c00d801f002a 0xdbc2158306869b) (w 0x5400f803d0fe6 0xf60a181850036 0x27a1b1c5671a21 0x27e40e834b0d5e)))) (q (q (q (w 0x54a01ec143007a 0x8142ef89150386 0xd34385816b0cfa 0x50c00d8015003e) (w 0xf42aa863f0d82 0x27c0a141538372 0x28bc1d1821086cf 0x39fc0788819010e)) (q (w 0x6140c1835305fe 0xdb615d86c90286 0x9743f189950fd1 0xdb45c3832503f2) (w 0xd9c10287f10d9e 0x54c3f781ff0372 0x50c00a801b003e 0x177c2378bf082a7))) (q (q (w 0x18fc35d81c30b62 0x50c01e834d0142 0xd8c3f8403d8372 0x1cb411c883102f6) (w 0x20e40bb803d0fde 0x7c00a814302a6 0x32742ee403d8036 0x14d451240a18bbe)) (q (w 0x5de29d859882a7 0xf140bdc105136d 0x7e635a84e08373 0x35e20ffc5651af1) (w 0x7cc1cd42398abe 0xc9607484e684bb 0xd3607080e70fe1 0xd9e07e81070fe1))))) (q (q (q (q (w 0x1fc21b6c0eb19f9 0x2e121b9c07300fa 0x86a1bdc49d0952 0x4bc294437d8c1e) (w 0xe1e4168c7a870b 0xe3e36984011519 0xe72072c6b501c9 0x392122c24b048a)) (q (w 0x11ac24940e5898a 0x2472125c5930b1a 0xe4e26b84d50796 0x2efa1d0c55f14c5) (w 0xf7c19243a387f6 0xea63948bde864b 0x5a1d7c0ff0a09 0x5e21d9c97307ea))) (q (q (w 0xef628d847908ae 0x25321e8c53b02f1 0x3fc40343d38d4e 0x8f21f3c10907c7) (w 0xecc28243ef84fe 0x13046c48a6b0ae6 0x16141cd43f3822e 0x97c1f743f98cee)) (q (w 0xfbe19186750ce6 0x24fa200c4a31995 0x5e2203c2a10fae 0xe3c1d18e0907ae) (w 0x254c1e844098982 0x8ac358898b1b82 0x10521e8c4c10812 0x10265d383fb077a)))) (q (q (q (w 0x122c2588ded0ffd 0x37c4c584138a56 0x102443c85fd109e 0x37e2fb83dd1316) (w 0x5e2204c087189d 0x102425184790ae6 0x37c11582ad174e 0x37c1e8887481bf)) (q (w 0xf46142866e81bf 0x102608b86d70a11 0xa3e0e783bd051d 0xa3c30b841310e9) (w 0xfec0d6822a851f 0x6b628184ff07ce 0x31721dec6d719a5 0x224434441386b6))) (q (q (w 0x109635d86bf10f2 0x21d2214c54b0ccd 0xf342c48871149a 0xf2c0e7844d088e) (w 0x10f65e58ca08857 0x1dba225c3e70a2d 0x112a226c7310fae 0x18ac4cc8423008a)) (q (w 0x173c26385a90d56 0x10a42c44045839e 0x107443a848b0a6a 0x21c42fb8451010e) (w 0x73c1fd82ad01be 0x27340bc422b8456 0x19d450b828f055b 0x1cc4203844d0802)))))) (q (q (q (q (q (w 0x8ac31585f7103a 0xa3c24b82ac8897 0x18ac2fb84010cea 0x5945a842ad8456) (w 0x21ac24584b10ffe 0x8ac42488750896 0x37e0e780df10e2 0x21e42fe8e03109d)) (q (w 0x10ec022865704f6 0x17dc31580df0cde 0x11611582ad0e46 0x45c20484c91651) (w 0x73c31586db103a 0x3c4280443b8456 0x20741d9863d062e 0x19bc0228179090a))) (q (q (w 0x21a42fb862b01be 0x73c156872310fe 0x10ec225886b0456 0x4dc43c85fd109e) (w 0x1141d98179090a 0x18ac06f866f103a 0x1162fb81cf0456 0xd6c33b854b0359)) (q (w 0x9fc4278be910d2 0x108c32b85fd04f6 0x1a5c35286a30b4a 0x10cc4a184cd07b2) (w 0x37c337863d008a 0x17dc156872310fe 0x8ac31586ab0b52 0x116225886b039e)))) (q (q (q (w 0x37e2b9857902f1 0xf8442785fd0845 0x8ac31585a90db6 0x17f42d28878826f) (w 0x6b62fb884f1302 0x72a13dc1650735 0xab60e788750ec2 0x21a413d835b04c9)) (q (w 0x381c1f1416582ca 0x5e420e84850a0e 0x1514256881d0766 0xab425683bb0cd6) (w 0x4dc2fb88750ec2 0x18ac0d685830dca 0x73c40e822b0d56 0xb3415e4137808a))) (q (q (w 0x1ffc09b816504cb 0x6b415482b30b06 0x112c4358045050a 0x17dc11586ab0c56) (w 0x992022c1cf103a 0x4de40e85830552 0x73c1dd85070c2d 0x6b40b28874835b)) (q (w 0x1ffc372886b026e 0xacc2c182b107ce 0x18ac0e7881d0db6 0x371a09bc2850c1a) (w 0x6ec0e188691d5a 0x6b41f588750bc2 0x73c21280450a0a 0x5960e7884f020a))))) (q (q (q (q (w 0x22b20d6c731080d 0x8ae0e7898b1b82 0x167c2d2816510f1 0x1a5c34e86a50d46) (w 0x18ac35581371302 0x6b443582850c1a 0x1aac0054137903a 0x167c505400b8c56)) (q (w 0x3a243d941658d06 0x17742ef80a100aa 0x19d4235870902ca 0x14ac14785930b1a) (w 0x1834315804509da 0x21c409b884910ea 0x21e40f586b90456 0x28643481cf105e))) (q (q (w 0x1b94519800f0c41 0x207405086fd0d3a 0xd4c306862b0d56 0x2d0c2e2400f90d2) (w 0x132050c69d1466 0x8040fd87851cce 0x62c11f84bb09b2 0x17146d88a0b0796)) (q (w 0x1aac43d886d0b86 0xef2026c52b109e 0x16342a5804d0d46 0x2840058acb0a56) (w 0x21a408b800f109e 0xd4c189835b06ba 0x90c1cd833110fe 0x18ac35581cf073a)))) (q (q (q (w 0x212443a80450c1a 0x2e1158871026e 0x4dc424816310e9 0x1a0c6098e1e801f) (w 0x18f44e785dd04c2 0xfac1fd866f10f2 0x164c2aa84290916 0x21b429a89571486)) (q (w 0x1ae40228b5b10f6 0x2c12181cf10fe 0x4dc4248875001e 0x18ac306822b10e2) (w 0x5e4147838c8017 0x11342008675142e 0x4dc005886b0e62 0x1aac40e862b0c1a))) (q (q (w 0x73c06f86668017 0x10cc0e783f5001f 0x2860828d6e809b 0x338209bc105039d) (w 0x33c520416580fe 0x41428b42018242 0x90e4568d1a8457 0x316a130c6cf175d)) (q (w 0x57c43d886d0122 0x12b430b85948123 0x1f0a132c8750ec2 0x58443d83970122) (w 0x1c241fa854b04ca 0x73c1fd88790c82 0xecc75389c08123 0x1d742608d8909c2))))))) (q (q (q (q (q (q (w 0x73c1fe881d10e2 0x21a40e1884e84f7 0x1cc440e81ef054a 0x1aec1f580450bc2) (w 0x21e400588770b42 0x24443581cf07f6 0x244130887e8123 0x249c2a581cf0c7a)) (q (w 0xfac0058877008a 0x73c1fd88790d76 0x14ac13d86628123 0x584521858d10e2) (w 0x9ee0e783f504ca 0x362443a8d3f10e1 0x24413d80df0ad2 0x298a048c7ff039e))) (q (q (w 0xa3e36b827b822e 0xecc42781c310d2 0x19c433986310c26 0x12c440e8731056a) (w 0x18f42d085e10122 0xfac0058877124e 0xfec43c80450d76 0x9ec1d942a5839e)) (q (w 0x73c36b881d0c62 0xde41668be884f7 0x207415182af047a 0x9ec43442ad8dae) (w 0xa94435884f1592 0x249c31e826110fe 0x1aec1f5800b10ee 0x73c1fd8879008a)))) (q (q (q (w 0xa3e14781ce84f7 0x5742c98b5b0f7d 0x21c423280b50a56 0xecc2228d89011a) (w 0x102c71c8807051e 0xab413d866f081e 0x21b44278ac910d2 0x28c1fe881d10f6)) (q (w 0x17840dd80910962 0x98443f863f0b42 0xfd413289270c7a 0x1aec1f5800b10ee) (w 0x73c1fd8879008a 0x852046c2a510d6 0xacc042866f0a62 0x18f40dd808d0c26))) (q (q (w 0xfac02289270bc2 0xfec43c85a10d76 0x12c40058877039e 0x2cf410a408d8122) (w 0x28e04282b30c26 0x168405181bb15f1 0x184c042841f0796 0xfac0058877008a)) (q (w 0x24425883fb10f2 0x15a443a4085839e 0x70c15688688147 0x11415181e70bc2) (w 0x168435d83fd07d6 0x21dc0e783fb10f2 0x21442780910016 0x11429c867284cb))))) (q (q (q (q (w 0x1aec1f5800b10ee 0x12c40e783fb10f2 0x2a6a13dc2650122 0xecc0c7842b0a16) (w 0x189c3188b0917c2 0x2fc5f9863d0cde 0x1cc4391886b10fe 0x2074436826504f6)) (q (w 0x168435d83eb008a 0x21dc0e783fb10f2 0x152c04884b10016 0x63e042884f011a) (w 0x9ee0e780df0119 0x1bc41df81690401 0x9ec2228d8910e2 0x2fc2f0863f038a))) (q (q (w 0x11443d872310fe 0x21e42d086bb07d6 0x244005887707f6 0x213c0e7808d09fa) (w 0x2160c7840f010a 0x19c405fc63101bd 0xfac02289270c7a 0x73c1fd88790d76)) (q (w 0x244258800b10ee 0x28c0428265011a 0x25a2022c1cf011a 0x32ba042c8750ec2) (w 0x362443880450852 0xf8a046c085039e 0x2462b98501022a 0x3e0468045001d)))) (q (q (q (w 0x73c28080bf054d 0x5843ff408d808a 0x140406f84a51486 0x21402281cf026e) (w 0x1d7426082428147 0x28e0e780a310e2 0x48420b83c10119 0x5740b082d5020a)) (q (w 0x128c6c488711486 0x73c051809102f2 0x3c4358731008a 0x73c214800b010a) (w 0x982005c04d008a 0x3562007c64d0aee 0x4441864045880a 0x952026c6d7059e))) (q (q (w 0x3a9c29440858e6a 0x1c8c646408d89c2 0x25dc13f89ee8123 0x792051c6e10e36) (w 0xadc60b40bf86b6 0x41449240df87be 0x4de23481508223 0x54608380fd0fd5)) (q (w 0x5e619182510cd1 0x2fa20c7c6bd0475 0x140435383eb1d22 0xe7a0e2c1170a06) (w 0x73e27984f10d06 0x80636a83ff18c1 0x18ba11dc4cb0a39 0x90e30186b30b4a)))))) (q (q (q (q (q (w 0x77c13c827f0621 0xc8c17442518daa 0x3245764255858e 0x31635980c504aa) (w 0xcb45d680c115d9 0x1b5406286a90652 0x31635982c70b4a 0x7c0ef82430479)) (q (w 0x30418640c9818a 0x32636a80c9058e 0x6c42e2825f05d9 0x43412842558d66) (w 0x3140648255047a 0x31616385a5003e 0x32a064c183038d 0x1f44414823d1322))) (q (q (w 0x10bc35982c70daa 0x32606485a51376 0x172402182010785 0xb1c2d281b104aa) (w 0xf0a065c0c50d66 0xf140d985c9149e 0x16942f685eb03c2 0x32411a80c50d66)) (q (w 0x196c20a410d8daa 0x204c1ee83c50b86 0x32411a810d0402 0x32606286b30b4a) (w 0x43636a840518c1 0xf0c1f28649002d 0x32c11e86eb128a 0x17c42f5830303be)))) (q (q (q (w 0x31435982c70daa 0xfec2d280c9021a 0xf942e540c58192 0x312064c6b30366) (w 0xd3c17640c58c06 0x2b92065c6b30362 0x9442d4107820e 0x1f120efc859021b)) (q (w 0x181c20d41e1859a 0x56a128c3c50786 0x1a044f3425587ae 0x18ac3068e8684bf) (w 0x60e0c4818304cb 0x29720c4c3a1133d 0x150c2e942798e56 0x9fe2a185aa84f7))) (q (q (w 0x250a147c10b06cd 0x1b2c10442a38d56 0xa963628eae8413 0x100211cc4c70471) (w 0x13241d742a78c1a 0xace0b589a6855b 0x1dba15ec7270cb9 0x1b2c28c42d58e62)) (q (w 0x2ae36880aa8607 0x1742188c17907dd 0x1aec09a43138c1a 0x9262218248826b) (w 0xc52079c18501e5 0x1b1c09b43158bf6 0x89e113828a826f 0x387a145c6c90879))))) (q (q (q (q (w 0xe41604227844e 0x22246d1889c8583 0x12b41d4431791c6 0xca60c58bfc8647) (w 0x2c52196c29316a9 0x1f1a1b3c6d10f8e 0x17b21bcc3770286 0x1b3434e8a2104e2)) (q (w 0xf1c12d87f2871b 0x31ac473425b878a 0x94467439f91ca 0x22721d7c8db0753) (w 0x7ea1dfc89b004a 0xf842e443c19782 0x24f456543e38c06 0xf9635587310c56))) (q (q (w 0x23421f3c72f1a15 0x223a1f7c0250022 0xfbc46e44018dae 0x101e0088858880b) (w 0x352a0bbc56302ed 0x111c3c6440b8ab6 0x1b9c2ba871a881f 0x27e40e6894a8847)) (q (w 0x10ae3958bde884b 0x15cc2848409070d 0x25ea1c3c4c70da6 0x16941c3440987f6) (w 0x2b241f58c84870f 0x10ee03884168867 0xb1c07380e10e0d 0x110e348894e887b)))) (q (q (q (w 0x37d2225c2c713b5 0x12ec2188da70ebe 0x2372218c6870972 0x15ec38b40c5818a) (w 0x4ae157812a889b 0x178a157c54b0779 0xef2131c26304ce 0xd643a042679c92)) (q (w 0xcae343832a88a3 0x275222ac62d0cdd 0x1e8c1ea445d8e56 0x70c2fe843288bf) (w 0x3843f8443386b6 0x53c04a808b13c6 0xe941b480b3016a 0x369a045c83502de))) (q (q (w 0x2414385833f08da 0x19fc25c84471506 0x1ae406d8a1509b2 0xd0a05ac5350b12) (w 0xad41d6414f95a6 0x5bc2458083029e 0x202c041808b106a 0x22740ae81610916)) (q (w 0x14d4657858d0b12 0x8c4155408b91b2 0xac41a586af035a 0xd2c3988a31029f) (w 0x1aec062416f906a 0x6f41e040c59bfe 0x2aac54e8c44837b 0xaae49c800a8463)))))))) (q (q (q (q (q (q (w 0x59e2668167054d 0x191c2d2860102ad 0xbdc55b41578d9a 0xfa446e42a7876a) (w 0x14f42a28c44856b 0xd0e1a5800a85ef 0xda62b0856b1889 0xd6c0e1825f18b9)) (q (w 0xe962b48a6a84bf 0x7fe11c81ff0039 0x11211cc0110751 0xb1c53743a98212) (w 0xd2c0a783b6875b 0xc04134876c829f 0x9a615d86bf1216 0xd2e367857114c5))) (q (q (w 0x31fa1e0c54112cd 0x2372223c60707f6 0x235a232c6bd0d76 0x11a64718467804a) (w 0x2342236c3cb1b85 0x2aa237c8dd004a 0x24c400542f585ea 0x11e61d9850888e3)) (q (w 0xfca23dc2f911b1 0x207c33843f38dae 0x11fe11c88da88fb 0x6141028beb1069) (w 0x7c0c380150036 0x165a0c2c36f03de 0x61e2b481170312 0x10720c4c4ad0815)))) (q (q (q (w 0x7be20d85ef12be 0xb6c160c0510581 0xd6c36289b11406 0xb0417e436f8576) (w 0x22e2160c2bb05fe 0x2e4a17fcc8901ce 0x2b34578440b820a 0x121619a89748903)) (q (w 0x106a243ca8518fd 0x29ea246c3ff159a 0x1840f7448f802e 0x74247405780ae) (w 0x14a406183c280c3 0x11420f7c4e11a36 0xf7c344445186aa 0x1ab404684e4891f))) (q (q (w 0xb12046c6e30a7e 0x14c0bb80851562 0x1c9c51440538712 0x216a042c8671032) (w 0x21442c802516da 0x440ef408590ce 0x2774005417790b6 0x9402988588923)) (q (w 0x14e14b873510b6 0x3342249c40710b5 0xfd4201850118fe 0x15e42fb849702ee) (w 0x126601284068807 0x102a0bbc40302ed 0x2442d840387ea 0x100c249417782ee))))) (q (q (q (q (w 0x181c6d6417782ee 0x13540ae8a108817 0x1bfc07885350b1a 0x1c3c482818510a2) (w 0x214029885d0d72 0xed424483b08927 0x14d42c6815d0913 0xd4c1c488190162)) (q (w 0x124e029885d0926 0x1e4439d80d9079d 0x36625d832b0eae 0x348406782ef0015) (w 0x7240b580d909aa 0x2c40c2853510a2 0x206443188550bae 0x18fc27686b90712))) (q (q (w 0x1c24029885d0a9e 0x2c604284930e06 0x32e431d8de30fc5 0x280406cc00b02d6) (w 0x21420e4c0850d72 0x2c40e4c1c9030a 0x2c604284930e12 0x1c242c4848b01e5)) (q (w 0x1a8c0dd85350392 0xfec36985eb0816 0x18f405888610c0e 0x2c6042805310ba) (w 0x212c28b81650221 0xf3442f41c9820a 0xcc442883e51b4e 0x1c341e5818b048e)))) (q (q (q (w 0x289416c818508a6 0x1a1c33f84b909b2 0x218406c8a1501b6 0x206443188550392) (w 0x14d405880850d72 0x133c0ef805310ba 0x15cc08a81ee80a7 0x362433182c50dc6)) (q (w 0x11d4356885b0982 0x14c42c8819080e 0x43c280408582ee 0xe6c13187c28163) (w 0xc8a06cc7091a7a 0x366438c410f8c0e 0x15ec03741778c9e 0x140403284fa80df))) (q (q (w 0x72608583bd1396 0x29a416283b31725 0x15e416242639032 0xb2e165800a85df) (w 0x9ea191c01111a5 0x176c4fe432b9412 0x305a1e7cdf3120a 0x68c00543e58212)) (q (w 0xbae175800a8347 0x2a187c30f0015 0x3ac00542e985d2 0xbb6176800a81d7) (w 0x3ba172c2e50015 0x38400540ef85a2 0x39e073800a81c3 0x2a076c0ed0015)))))) (q (q (q (q (q (w 0x1ad400544078d5e 0x124e359800a88a7 0x2a0d4c1a90015 0xb2400542c7858e) (w 0xd1e1a3800a8593 0x2a0d5c1ab0015 0x6cc00541b18362 0x6d616881b48367)) (q (w 0x2a171c2e30015 0x28b4005434f869e 0x129e4f8800a894b 0x2a257cb170015) (w 0x2b6400544b795a2 0x12f651d800a8973 0x2a25fc8290015 0x2b5c00544c595aa))) (q (q (w 0x135647c800a8997 0x2a26dcc430015 0x30d400544dd9236 0x13ae65c800a89d3) (w 0x2a277cd8d0015 0x168c00544f39b22 0x13de1688d2c89eb 0x2a27dcc6f0015)) (q (w 0x170400544fd9232 0x142e2f9800a8a13 0x2a288cde30015 0xb446cf451999ba) (w 0x1476574800a8a37 0x2a28fcaeb0015 0x145400540d381a6 0x886110800a8a2b)))) (q (q (q (w 0x1fe2208c4110015 0x2a1c005452585a2 0xdb61b6800a8a4f 0x19a189c3130015) (w 0x874005406785a2 0xb46746800a843b 0x2a0fcc1f90015 0x32400540e581ca)) (q (w 0x32e065800a8193 0x2a225c44b0015 0x10f400544438886 0xeb61d6800a887b) (w 0x2a045c08b0015 0x53c00540c5818a 0x5be0b7800a829f 0x2a1a6c34d0015))) (q (q (w 0xbfc00542438486 0x55e0ab88dc8017 0xbfe3998ab105ed 0x8c21f1c5a507c5) (w 0x5c439982ff06ea 0xed41d3811e8463 0x37438282de85ff 0xd7e1af879a86eb)) (q (w 0x29e2f68a7f014d 0x1e4c69e8b711c99 0x112462343a782c6 0xae2b3802a8a5b) (w 0x2a3a0a1c14304b5 0x210426081ff011a 0x7ba298ce090abe 0x1a2c34a84e512b2))))) (w 0x38242af88410a62 0x1ef8982 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(3,1491011),(4,6980034645),(5,40546139672626138889457749225423159348),(6,35738289143825),(7,17114521807),(8,1744983),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,712789),(20,1099008066215436349),(21,140202833838295),(25,15101075639),(28,67),(30,1335399),(31,38387305919405099762327593),(32,571992890830880815),(34,1040449725516660871),(38,118209782268051),(41,106114147065896),(43,8560329701575210754183),(47,9371765736939972976680),(48,981900731069595794),(49,454899300183744553),(51,1144041305388277813),(54,79792683055667943508590596),(55,9445881518898629935266),(56,14631444613),(59,17114603703),(61,257522056647699677509469937670),(66,12953387048),(68,127008023134391),(69,8265105167024954974260),(70,67103463621898386686623878),(72,17114505421),(73,7971279160124527977307675252064294),(75,936860884424458385),(77,1148541614467727558),(78,114362498449553),(79,12953346100),(80,14429618321),(81,77380661402833522704220322),(82,1153061707239112815),(83,5192905996973802632397758341185702),(84,981897982156128310),(85,9408884439711967797410),(86,7181353014),(88,122060220711059),(90,314468810091798112895806922805),(92,1026879545892315177),(93,14295416965),(94,141574580437445222013921477573180754567172),(95,4685909879623900274705),(98,1031441970398674996),(100,8707894651364148551732),(101,1031422182813761588),(102,968374535534575763),(105,1148539965535436852),(108,4504923413153946259097893146400535863167033376),(111,8523364153084907806882),(112,10000425012),(114,117111142899764),(115,10000310324),(117,14295408692),(118,117107988668468),(119,954845044417790005),(121,8560329699926749085863),(122,1035953271506542656),(123,436884902009708561),(131,127005875388551),(134,117659019157544),(135,140203236532400),(136,14429986952),(137,14647097636781151133702),(138,14899929223),(149,102266460979345),(150,141298519490600),(153,67103315809224227145515142),(154,58830784634918),(155,468430991934496847),(156,77380661339774873193947168),(157,98411995471925),(158,53332421566496),(159,414377898989232148),(160,572010484829118496),(161,7932964723096904826934),(162,9371990951015598104741),(163,2150098843603716459575852614696964),(164,135255434215631),(165,9003056068993060839629),(166,14430101639),(167,1153027618351874100),(168,954863736451006548),(169,436895896656183316),(171,631418638934743092067461546070),(173,127557107744904),(178,116009349562505),(179,9445764402760879775782),(183,117660696887348),(185,9408879917965364355125),(187,77380661420849021664755887),(188,105016045478050),(189,15101255878),(190,9261373532570748764310),(191,1035947774888738918),(192,130857387729111),(193,1876131),(194,1581239),(195,609134509523296185109586256005),(196,9445777924561254482056),(199,17047404663),(202,981902380739707084),(205,46733808115765),(206,722988418740655753939327975428),(207,262473513614020486333089488900),(208,1008875592206434356),(209,95119098552372),(210,117660629762112),(211,35737685008401),(212,92919806599220),(213,125905424130100),(214,125907034841250),(215,17114579127),(216,125905692565556),(217,125905155432500),(218,774711505958502453),(219,1026915284316102788),(220,8302003196159423725700),(222,35667148849124362691092516),(226,4990022472862527024391017175253095),(227,15504023716),(228,1035949974515802280),(229,140752589643991),(230,32038969464754120205443078),(231,5963320608758734217031109208096808),(234,954843394345042007),(238,127008962699430),(239,117661972627496),(240,860288146155643045),(241,819750800968704134),(242,436884902143926289),(243,1035923583082487942),(244,1035927981732978822),(246,2150098845719521151874586942537734),(247,68010194907121853469917286),(249,14905446628856175190060),(252,990909030104334388),(255,9076811512392852275335),(256,1044962122311065735),(257,114905475432513),(258,80273342496855),(259,772460822341068900767429617575910729520143640027543683076),(260,51682885427219),(261,53332018733109),(262,1753251),(263,631419546256333135290557579426),(270,125905423892532),(271,118479379365666524575940649),(272,105563854209076),(273,1144040764491153513),(274,1026938374059794518),(275,2150158271677774314969489882955825),(276,123709823770784),(277,15503909074),(278,1108009217821393103),(279,38387748699819012279222310),(280,123709421002838),(281,90713400713236),(282,15369674915),(283,140202833797310),(284,15301640279),(285,74357940935342691024519315),(286,102266259734690),(289,127008962355252),(290,59927746158624),(292,8302016736099391078502),(293,12396648917279309037584),(294,3837386693624248025165),(296,8523125425466923597956),(297,66800826099900788803485832),(298,127557644689544),(301,7932829615108083712054),(302,122105418783585388640698400),(303,4685968447310448222249),(304,140203706269911),(305,9076766470346445602856),(306,15369781412),(307,122060220645559),(308,17614360195764928077464281604348329988),(311,463901001544704022),(313,30240126844950),(316,17114456257),(317,123709890871380),(318,140203236565207),(319,121510330744928),(320,46733271162933),(321,1182071540035946371522012016151145408788529192),(324,140754066178268),(325,3837386691972967055367),(327,100615448461398),(330,35665710034617308832768041),(331,15101255873),(332,138003139313814),(333,837766848812695697),(335,436895898266763281),(337,127558718603469),(338,69825297080375),(339,5192905994554511962463921920819360),(341,1148524018724503604),(342,135254360244371),(343,118211594346591),(345,12953510024),(346,1148535565475168342),(347,7932987261437885997188),(350,1148552060901793954),(352,35666484901452295575085077),(354,981897982156013608),(355,12282388532),(356,12550823988),(357,12013690932),(360,127006345191476),(362,125907034931362),(366,106115691421858),(368,140203236565127),(369,103914923008052),(370,103365100077108),(371,117661972742198),(372,1098981675118002228),(373,1098976176620339252),(374,9002857882567748780084),(375,8228229759804418359336),(377,963875880353570880),(378,77380661335251488129433760),(379,1013431426556215382),(380,15033172055),(381,34088551759894),(383,5192774760819871850736395191918630),(385,391843407506776071),(386,91816603738213),(387,104465886920854),(388,15503482966),(391,1107989974219931700),(392,9445777915214869012642),(393,1148543813289263156),(394,463926289976598566),(395,76774685616783690067050544),(396,140754602934447),(397,17247764544),(398,77379369491158589524746260),(399,140200551743650),(400,292763115857379348),(401,7181361236),(402,134154714497157),(403,17114636476),(404,90714071801876),(405,140752589660244),(406,35738288988177),(416,15369535651),(417,12953559092),(418,14295523380),(419,12685107252),(420,17614360203194986091019809019274780693),(421,140202431144086),(422,963852242866847796),(423,12684992564),(424,572010483352567863),(431,21103644531930654356122563617545666566),(433,1153061707440644256),(434,50583239294995),(435,9445881505702342918306),(436,9408852910117939150934),(437,1148553157863252130),(438,117110606282804),(439,38386567995586860485615652),(441,963863238788849750),(442,46733271146501),(444,140200551833772),(445,9371959419221404950654),(446,1031421083033829512),(450,9224371956933029675155),(451,70126220964855271566917800),(454,631425288912419899384035377314),(455,1040455223410835663),(457,9445764336788705812500),(460,15101296833),(463,69521647351997886754103337),(464,1108009218089869462),(465,127008694264004),(466,1108009217821417622),(467,21103644608691097889752363336064270377),(468,127008023134343),(469,108864805871752),(470,117110270623796),(471,125358688600164),(473,981902929958592674),(476,80273342496835),(477,137454323245276),(478,122060220809399),(479,117661972824128),(480,123709353992340),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(487,38387195238944507204976679),(488,1071986469257216049),(489,135255031472307),(490,1459221259950268420),(497,1099005318040682629),(498,127008023158919),(499,129757473317052),(500,17114652862),(502,454896551404675113),(503,15435874391),(504,1468220762757849094),(505,118211795673250),(508,38387453493360987906490416),(512,1112515566226948150),(513,1761487),(514,15436791910),(515,2007092),(516,1044962121573073041),(517,130857387614374),(518,1035953273654026336),(519,32040223973970916959363076),(520,1031429872079503400),(521,572024230267854903),(529,1153061708849963198),(530,32038969437732522441342982),(531,125909182636167),(532,14430027871),(533,9408884439712974512304),(534,531458844850053158),(535,105015642783906),(536,172883050658922936315089959724831226650668),(537,67103315660577396190797865),(538,923326993851793540),(539,1008885487811174433),(540,932334193106534532),(541,981893583572369541),(542,9076694401207132921908),(543,986377388634980484),(544,4353873005292334759986),(545,116009483796532),(547,127008023117957),(548,53332622811168),(549,968374536339898420),(550,9445881521099734106327),(552,14352044306644888641580),(553,16443416628),(554,8781695140107338227888),(558,1148524020603625632),(559,1787984032748314628),(561,756685010942066728),(562,15436791927),(563,139652204838999),(564,139652339761278),(566,1062977070776754213),(567,126458200227942),(568,9445858967912392704052),(569,140203236565158),(570,995412629463040040),(572,609133602755144512689226924182),(573,15034138720),(574,77380034168461628520775712),(575,15302574180),(576,9076843046387410665607),(578,2150158270771006118245676865667116),(579,1044958823239434373),(580,1153027620230938784),(582,9076843046387410567303),(583,70126184003809825900249221),(584,1098981675117879348),(585,16443547700),(588,11275001896),(594,1098981675453677620),(595,9076897063189559279668),(599,17114259508),(601,3173137230899041058820),(603,117112082825268),(604,118211795779636),(606,1098976177224319028),(607,103915527094324),(610,124807187562548),(613,124805576818740),(614,15369609380),(616,35667370430758769427669039),(618,1148539963052408884),(621,17114177588),(622,140202162274356),(625,120960574849172),(628,140202498031668),(629,10738507828),(631,125908847075380),(633,118207835955252),(634,81922609545268),(635,70126147096801535897665589),(636,140753327849660),(637,118211795263540),(638,117112082309172),(640,122060220711062),(643,123709488226454),(644,1031424930988851252),(645,125905423982644),(646,104465886945415),(648,118208238608436),(649,52232909922324),(650,1148539961643008052),(651,127008023134358),(652,87970662096948),(653,116558232870965),(654,1107986125392363572),(655,9261089778302876565556),(658,70126147164355530308223029),(659,140203236016180),(662,172881056634407381060016889311419118747680),(686,311992929939422362203222278210),(695,571992889958408224),(709,1153061709118496958),(723,15436906723),(728,4058752127206894788649),(734,122407539720160235898421252),(735,1315888263718934519309604655732203339942871044),(739,1062977070777794724),(759,1071984270166769830),(762,70126220505421030774784055),(770,633902378138135170255410593980),(783,17114652855),(788,200118431744044),(796,1076416942568824873),(797,1310855),(802,1648386740299874350),(809,14315123785353289572356),(811,1144045712428351662),(812,15503483006),(815,9408947491206262562978),(816,1153061706232332450),(817,120960709206164),(859,15100993672),(888,3837377684775725506565),(893,1153061708313116883),(911,113260906021007),(925,1769950938648330244),(926,1787965337157812228),(929,1823994134176776196),(932,468429892288651341),(933,752166012648308758),(935,3350793),(937,1843422),(938,8301967182757513920662),(940,869291495843684413),(941,17248010336),(943,3350807),(946,1153061706031095904),(949,3252517),(954,3252519),(958,1769972931565568044),(960,1783483730447679532),(961,31435797989182994966487072),(962,1819512527466643500),(964,32038895664264827462058000),(967,14352044320389790793794),(969,14942340130748496445506),(975,486445391383273513),(980,1153027620096721056),(984,3318087),(986,60480052568102),(987,1148548212611014818),(988,14610298737421724516418),(992,3318097),(993,1819512527936528430),(995,1148522920622260386),(996,1153061707440578750),(998,4353895502397200211990),(1002,127558718603428),(1005,15100993684),(1007,936844940499099784),(1008,80273342496875),(1009,756685010740740136),(1012,1026900988382969956),(1013,954843394345042004),(1014,864771401797632064),(1015,1143994578694602878),(1016,963850593599782998),(1017,819735405523927094),(1018,1035908187637710950),(1019,1008886589873487968),(1026,15973785825),(1043,574474002033395896488501248134),(1051,81917307691044),(1053,125908847075538),(1055,140752857825467),(1057,141299458768950),(1060,15369773232),(1061,15503909011),(1067,8486470663287281696936),(1079,32989308690452),(1089,463926292795170823),(1112,2150098844208105591415721020260358),(1114,125908377272456),(1118,15369773189),(1120,9408663734191759048854),(1122,35737685065760),(1124,4686004449718382747689),(1130,140752589226024),(1136,2150175606465544500002193808932908),(1145,105009870544956),(1151,3689691126247949647876),(1152,2393537278867217863065048172249092),(1153,105009870544949),(1154,69825297276990),(1155,14942159966418610733060),(1157,531458844581601302),(1158,1153061708178882773),(1159,15570641059),(1160,1148539965200285846),(1161,17114521810),(1162,10134519894),(1167,130306355789908),(1169,15100723336),(1171,4353927054535982620742),(1172,864791188107345973),(1181,633896635297801651700370899106),(1184,495452590638030889),(1187,9003074083391570215081),(1188,1013431426019229760),(1189,30240126828564),(1190,135255031472338),(1192,53332018757652),(1193,1099002018432434381),(1194,1153061708715884732),(1196,15101255815),(1197,463926292258414633),(1198,1148544911525945506),(1199,1076480171736342663),(1202,15101239456),(1214,633900866980315649332679712809),(1215,968383332164452484),(1219,140754602696880),(1222,1148522370866495638),(1229,2150190453584585897409895756611588),(1230,127557107761288),(1233,12282134673),(1235,12282232968),(1238,468430992873914404),(1240,571992890495377430),(1242,9408852891972372971662),(1244,572022030372397118),(1246,116010759012502),(1247,56631627382820),(1252,463901001410486280),(1257,140753327849651),(1259,55528894382085),(1265,87970997764241),(1266,88515048603696),(1267,571992890495352870),(1271,1153061708850118878),(1273,572008833883758630),(1274,468430991934283783),(1276,32989040255012),(1280,531458844581601318),(1281,571992890495377446),(1284,17181712591),(1286,3837377660034230853670),(1287,126453904359440),(1290,53332018872373),(1293,9445602264932790042685),(1295,1153052362061512877),(1298,414377898519330836),(1301,81919790981188),(1308,35667370430758767011749926),(1310,9003056068993060544676),(1312,53332018872340),(1313,53332622876704),(1315,1148553160883396798),(1316,1153061708850118846),(1317,531454996156563478),(1324,134155788370116),(1325,7674566190327676371077),(1329,1108007568822427798),(1330,454899300049502253),(1332,135254628819094),(1338,1013430876867526816),(1340,1098996520874180756),(1343,1153052362061488304),(1345,32989040254996),(1348,123708347285640),(1352,118210789040275),(1353,9445881521099599618236),(1356,633902377916810261919564226722),(1359,140750441922748),(1361,69521019978091384634785926),(1362,11208491143),(1363,126459139391593),(1369,14429905059),(1372,10738647173),(1373,118211795378312),(1374,292763115857453076),(1375,140203236565190),(1377,114362497957957),(1380,38387232159441056772317225),(1390,1013430327111630998),(1392,1148541614467629206),(1399,123709488275639),(1402,14905446628855638204448),(1409,1148544912331382946),(1410,959359089606967336),(1412,59380540940324),(1425,8560113498003617153156),(1433,69822679752751),(1434,454896551270432809),(1436,3837386668332997222436),(1448,53332018855968),(1451,53332421550148),(1452,69825498669088),(1453,572010485097603104),(1455,17114521790),(1456,140754602877118),(1457,1153061707239317694),(1458,106115690905654),(1462,17114521793),(1464,35737148137504),(1465,292763115588943889),(1466,35667149065325183895003177),(1470,14295908557),(1471,981897982156210240),(1480,17114521813),(1483,81917978796085),(1486,4021795574921199894572),(1497,140754602934455),(1499,140202632470718),(1509,4353900032388126400519),(1514,35667149065323536439697440),(1516,9445701345220747591734),(1520,486445941273698372),(1525,968378385771675814),(1529,69825297129531),(1531,17248010304),(1534,35737684967444),(1536,140203236540631),(1537,4353900032388327727111),(1541,454899300049428500),(1542,108312969494662),(1546,1153061709118496990),(1547,127008023158934),(1551,3837386693623241170985),(1565,14905446628855839596585),(1570,981902380337037398),(1572,118211594346631),(1573,8560316187477793742984),(1576,126459138875433),(1578,454893802491289620),(1581,122408425186410819356295234),(1583,1004420928631717972),(1586,1004420928095387712),(1587,3837386691973973729321),(1592,1044949476517675141),(1593,127008492937366),(1594,135254360342735),(1595,8560316187477793636484),(1597,609136625549358428175966994566),(1599,127557309087877),(1600,8560316187478465282246),(1601,936857587298787463),(1603,122060220588167),(1612,3911173669917072728105),(1615,463906499438460975),(1618,140202431144134),(1623,53332622876737),(1625,515044718053547161498277707908),(1631,1126034063100747996),(1634,140754267447516),(1642,454892702778163205),(1649,1187975),(1664,1108003720128938134),(1672,140752589668512),(1676,34088551882774),(1679,1153061708313141438),(1682,53332622934081),(1684,1153061707239112879),(1693,140752589668572),(1694,53330676531260),(1698,35737685082132),(1699,35737819324436),(1700,46733606690866),(1701,127558449922184),(1704,46733606707253),(1706,15369674899),(1709,12282232967),(1715,38387232159450402621153321),(1718,1108003719927685270),(1719,10067542161),(1721,1098995421161300116),(1723,292768063391268881),(1730,1044953324808372359),(1732,14430150861),(1733,1144032512986611838),(1735,1843420),(1739,35738154827793),(1744,262474118076930293647676858374),(1745,571992890830938160),(1748,1153061706366836926),(1749,114362498449541),(1753,999887088542466111),(1768,17114652735),(1769,17114636508),(1771,5963320608758734235036160794886150),(1773,14315123789751604518916),(1775,119859586490514),(1784,82473305383048),(1785,572017632325853246),(1786,84024698282161779601981458),(1789,17047142519),(1790,1108003718115508390),(1791,14362787959),(1796,127008694296791),(1804,1035953270835454006),(1810,792726454156722215),(1813,262460819745340580137078677510),(1815,1008926177124515936),(1816,140753462165709),(1820,122060220588179),(1821,1153049063325302960),(1824,454892702778335252),(1825,17047535735),(1834,14765695109),(1835,990909029970133125),(1838,127007553274052),(1841,118209782218888),(1849,1153058960138141884),(1850,9445881521099197178046),(1853,81917643251765),(1855,463904850171043881),(1858,1099008066820260036),(1870,53330676514864),(1872,2089185),(1876,53330676531248),(1877,4686004471159463534630),(1883,123158255108150),(1891,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139406089590fe9 0x8b41fa8e570d16 0x13042838495071e 0x228c0b88a748183) (w 0x3c41d241719362 0x1284577888f02e2 0x254c34583d703f2 0xac47d41718982)) (q (w 0x7bc124402b82e2 0xe8c01580c18182 0x3402015c0c107ae 0xf12060c3fd1906) (w 0x5c672a80e3007a 0x3954071803d0869 0x13044a9868b0182 0xac1e084a107ae))) (q (q (w 0x141c56e801c8183 0x46c54441ef87fa 0x7fc0b883c31a02 0x38c72a80c10982) (w 0x7ba08dc02b007a 0x1a2c27083c30212 0x3954071803d0236 0x46e060802b0982)) (q (w 0xf7c015803d0785 0x139434581ff09c6 0xae06084c10236 0x157c53180c70a51) (w 0x1a34116802b0042 0x30408d84e50d16 0xeca015c5430982 0x319a060c53d0a8a)))) (q (q (q (w 0x233a063c2fd0d0a 0x1bec281411b935a 0x15c438b41718d9e 0xb520f7c6cf0dce) (w 0xcc0d241f98686 0x13b417c801105ce 0x226c57781a483ff 0xac44440338066)) (q (w 0xce019822d910e 0x236446683f31115 0xce0ff80331072 0x9475b82970461) (w 0x15a413341ff8066 0x7fc44083bf113e 0xd741b08033099e 0x5d428c403386a6))) (q (q (w 0xc0414584b283ff 0x215a124c6870976 0x1b240634267858e 0x2942d840c78386) (w 0x3a12052c0c706a6 0x280a063c3d90c5a 0xb743d442fd8386 0x194a16ec7310912)) (q (w 0x5e4336430188a2 0x9bc44441799492 0x9be42d82b9058e 0x216c2fe81570449) (w 0x9ac1368a0082af 0x3c417f42258d7e 0x2a0c0e180cf1496 0x2574198815711ba))))) (q (q (q (q (w 0x1cac1da83b10542 0xddc35f82f1106a 0xb2c174415790b6 0x142c1b9821c84db) (w 0xa861988326843b 0x62c0dd85fd03f5 0xb44252830711ba 0xa84471835b1112)) (q (w 0x2454198849306a6 0x57431d42a181ce 0xa861a682a10736 0xe6c1ad832711c5) (w 0x1fc403a811f02ba 0xb1c16589151112 0xa8417282e90366 0x2452150c3310926))) (q (q (w 0xb9408f82d18366 0x20c0598095069a 0xa4c40584b102d2 0xa8619882a1050a) (w 0x876150821d10b5 0xc5a150c28506f9 0x23642868095136a 0x57c0b183531016)) (q (w 0xe241ce839502ba 0x39c1a689150542 0x142c1b981ab043a 0x142c1b982a085ff) (w 0x1d2c10842a18356 0x365c40542118536 0x31441a80f10422 0x22242858373043a)))) (q (q (q (w 0xbac16482b90a12 0xa840d5849305fe 0x3144f2811e818b 0xdcc10e82ff0542) (w 0x4c48a40c58a16 0x9bc1f188dc8423 0xd3417580f10fe2 0xb2c24980c50422)) (q (w 0x124c108834d05d6 0x2541a6421185a2 0x12c404180b3023e 0xa14149880b02d2) (w 0x31442d821d073a 0x5744f140958422 0x338c1a640b38422 0x202a059c0950166))) (q (q (w 0x25604a80b302be 0x254059c16f1139 0xddc22e8156812b 0x31641a816b0556) (w 0x222436882f5054d 0x5ac1bb845d018a 0x31644e872b106a 0x22d20abc33113f1)) (q (w 0x5be6aa823502ca 0x2382108c477002d 0x11dc030421d8a5e 0x18444a3841b08b2) (w 0x130c35183dd0d62 0x5bc6aa823502ca 0x13dc151821084df 0xf7430686a30836)))))) (q (q (q (q (q (w 0x130c11a816f02ca 0x182108c26f1aaa 0x8442778457092e 0x1866aa84c302de) (w 0x107c20a80750789 0x84629f801c82df 0x5bc24b883b08ae 0x355435883250c1a)) (q (w 0x5be1ee8061046a 0xf2420d80870a49 0xc94306816f078a 0x8d46aa8061096e) (w 0x11ea030c3dd0d62 0x18f41e8416f8a86 0x9be113839c846b 0x1f2214dc2b91319))) (q (q (w 0x21442942a18e52 0xaae112870c854f 0x11d215cc57305dd 0xb46008885b0806) (w 0x198c15c81151609 0x216c2608b7d05a2 0x15471542b98022 0xae4657885880ab)) (q (w 0xa2434f894c85a3 0xb4442e872f197e 0x9442d86ab0c56 0x214a144c2b910b2) (w 0x2164144805380a6 0x41413142898572 0xb461a98d1884c7 0x31ea177c24113f1)))) (q (q (q (w 0xbd636980191522 0x120217fc07118fd 0xbfc3f1848d12be 0x1b4c30185a505ea) (w 0xe1a0c0c3fb0302 0x6060c083fb0c06 0xe4a17ac0db027d 0xbfe06d8d490d0e)) (q (w 0x1a5434e80c704c5 0xcc4355862b0dfa 0xc963978d3a862f 0x1c2402f86d70389) (w 0x152c2c3839706a6 0x21442986c10e02 0x7140b18b50838b 0x214429832510ba))) (q (q (w 0x2184144854b062e 0x71615c88590302 0x8d61cd82350e19 0x1a7c37180c708f1) (w 0x98a18bc6ab0d3a 0xcc41ce8227088a 0x1b5c08b83170dfa 0x1c0440c805f06ae)) (q (w 0x15540b1862b0d56 0x152c192885d0a9e 0x215404288530512 0xa411a426390c6) (w 0x17dc2458263072e 0x21740b1862b0d56 0xa242a586c1064a 0x714430808510a6))))) (q (q (q (q (w 0x21740b18b510302 0x21640428853064a 0xa6144854b0572 0x106c20f814b0765) (w 0x1a8c34885c9006e 0x206430683e1098e 0x21408a83c6810b 0xa242a588190992)) (q (w 0x43401488671226 0x242a014c2b910b2 0xa0a028ca0100a2 0xcf419a80859666) (w 0x214402f83510736 0x2d64380885510c6 0xae442c8a430aaa 0xfec0e4805f82c6))) (q (q (w 0x290c2c9854b0a02 0x21640b181df020a 0x436014852b0572 0x3242e580db0651) (w 0x15243f1846108b6 0xd2c6438e390d46 0x77c42c810b077a 0x152c15c80290d56)) (q (w 0x216408688671486 0x3260b182b90b02 0x3244288d510625 0x216408688671032) (w 0x28ac17640c98572 0x21640648052821b 0xf846d540c98572 0x125428380ff0fc6)))) (q (q (q (w 0x151429e80c1058a 0x217421380291032 0xa624c885b0192 0xae4156846318ed) (w 0x1b4c1fd84470052 0x216c01485f7154e 0x99c02f40c98932 0x41443385170b26)) (q (w 0x216c26984b51226 0xae442c85350932 0x316c06c414b82c6 0x249c31e817110ce) (w 0xfac1fd88610d76 0x122c06481050a02 0x218c65785930a96 0x216c014885f10aa))) (q (q (w 0xae442c85350932 0xf3446a885d02c6 0x2164014885f0296 0x82c46a885d0572) (w 0xae442c88d510ba 0x14e15c885900a6 0x2c55140c98e5e 0x4141de8c87058e)) (q (w 0x32bc2c9854b00be 0x216c0148819080e 0x82c0b185350932 0xae442c80c910ba) (w 0x2e029812d054e 0x8c2014c3fb02f5 0xcac1cc4053804a 0x14e14b80530e66))))))) (q (q (q (q (q (q (w 0xaaa02fc0cf1a89 0x221a064c3610d8a 0xfec04d40d98a6a 0x2024012880a8137) (w 0xbfc32884be825b 0x126c1ce82850ce2 0x14c44e883505ee 0x52e198872f0c56)) (q (w 0x1b8c11480c71889 0x232c0a58cc50d3a 0x52e030872f0d56 0x331434e86ab018d) (w 0x8a462241718e5e 0x1cbc66286e302e2 0x25c17a84be82e3 0xbdc24d815f1016))) (q (q (w 0x232c0b8852b0a8a 0x227441a814b12ca 0x25e0b6833100a6 0x14c44e82ff0129) (w 0x25c1f388cb0e5e 0xbdc6c740978c56 0x238a0a5c72f1412 0x86c0054171818a)) (q (w 0x6ae0d5800a8303 0xbaa01ec03d1081 0x9420e2c0e10596 0x1cc40a741c98612) (w 0x9b204fc16b013e 0x42c28e414f81c2 0x86e32c803c83bf 0x2a114c16b0c75)))) (q (q (q (w 0xb1c083407380e6 0x8c6030888c820f 0x84210bc2170015 0x212c0e442118a8e) (w 0xf141d541c989da 0x6f421242358786 0x10ac6d48e2e84a3 0x1b9c41c895d14fe)) (q (w 0x191c36683770e32 0x1132131c6070e56 0xeca133c6e10d9e 0xff42608d89011a) (w 0x9b60b187f6811b 0xd32141c15d1ab5 0x38427a8143004a 0xa0c3ed82f101ce))) (q (q (w 0x58c21b41438712 0x574073811f00f2 0x203203cc1030286 0x574081815f13c6) (w 0x338c13642838286 0x57c406828301c2 0x1e60b180790286 0xb9a0a1c6e11525)) (q (w 0x8d20afc8890022 0x181c4134235810e 0xa641988e7284db 0x189c07889f90a0a) (w 0x5fc0e1879f1496 0x96c17886bf04da 0xf1410287f10792 0x10d421f8439078e))))) (q (q (q (q (w 0x81600587e90326 0x81a04ec4b10139 0x92405e824d017e 0x1bc44a08c6712b6) (w 0x1fac0dc87f7062a 0x81404f84b90fda 0x70c27683b90fc2 0x8c00585fd0d92)) (q (w 0x1fa42d083c3013a 0xf14178826d02fe 0x10d421f84390792 0x1fbc05f87f6817b) (w 0x1cc4391872f0fda 0x274011800b017a 0x2962011c3c50786 0xc2401e409d8d56))) (q (q (w 0x7540bfc3c3017b 0xf4304890e8373 0x6e4008817e807b 0x1fcc41b8a7882ff) (w 0xd140c9820d1566 0x1ab40bf83410fd2 0xf601e88310016 0xf601e80250179)) (q (w 0xd4c08e8e251401 0xb641988a9f076e 0x814158894b0316 0xaec35f8731007a) (w 0x172a05ec0cf013e 0x33c05e862b0466 0x443f8825b14f2 0xf40bf83c9013e)))) (q (q (q (w 0x2e5c53c40bd8d5a 0x1ab401e817f04b6 0x1fc205ec0bd0fda 0x2f605e811d8022) (w 0x5fc05e84b90239 0x8d4011825a817b 0x10d421f80bd032a 0x5fc04e803d0872)) (q (w 0x184c00540238792 0x4760128322817b 0xda200fc01f0079 0x60c16a403d8ace) (w 0x60e36288c882ff 0x1ba0dcc0610625 0x1afc028406f8d9e 0x75604f822080a3))) (q (q (w 0x61a06ec0dd19a9 0x1c8c0bc41878dae 0x160c8800482f3 0x12ca0e7c6c7039d) (w 0xaa400542058072 0x68e0d1800a840f 0x2a106c2b10015 0x182400542218c1e)) (q (w 0x8d614e800a8467 0x2a040c0810015 0x1f40054087810e 0x6a60d4800a80fb) (w 0x2a0e8c1d10015 0x76c00541d383a6 0x7660ec800a83b7 0x2a0ebc1d70015)))))) (q (q (q (q (q (w 0x86400542138426 0x2e10a800a8433 0x79a0f1c1eb03c5 0x7ac0db41e783d6) (w 0x6d60f581b4836f 0x226a0f5c0870835 0x1fb210ac8a100c2 0x2a7a126c88103ae)) (q (w 0x894268425b86e2 0x9b613b81e2844b 0x81213bc2c706d9 0x21c10b42838096) (w 0xa6636b8dfc8513 0xa7610382350479 0x1072153c013091d 0x1e02154c087017a))) (q (q (w 0xaae55e8c0b08be 0x8a156c5691195 0x20409342b180e6 0x13ec07287f68573) (w 0x1aa426f80cc81cb 0xb3c1d985210a46 0x140c3fb8d010b4e 0xf7c1eb82b701be)) (q (w 0x130462486d71072 0x40407d8022819b 0x26341c081e681bf 0x8c42582cf009a) (w 0x49403f808700ea 0x321c0f3404d8216 0xffc0ed85ee81f7 0xd4c09d830a8203)))) (q (q (q (w 0x261a09dc6cf072e 0x2f20f3c72b041a 0xade33a86710c72 0x6d2066c0cd01c9) (w 0x7644de40e5828a 0xa720a2c10b0112 0xa7614c8219059a 0x56e1ec860d02b5)) (q (w 0x70c219854b13e5 0x39c0d482e4858b 0x312403080cc85ab 0xcec00640cd8982) (w 0x6040f48216801b 0xc340f0821883d3 0x74411e41e1860e 0x23043e382cd060e))) (q (q (w 0xb96103818085b3 0x252a176c0870565 0x10b2017c031005e 0xc61468c3b03e6) (w 0x1cc0f0c1e1042d 0x18420642f783ae 0x2762d2809c8613 0x1392189c5711c5d)) (q (w 0xc5e26086ad04fe 0x28340fe806b0f11 0xcdc21280d1028e 0x64c72081bd067e) (w 0x1ae15d89d707da 0x13720a3c6cf06d5 0x5da0dec47b1072 0x50c37a84bf08ae))))) (q (q (q (q (w 0x5de20386e10c62 0x2cd43da83491815 0x23a445988e5073e 0x2332191c33b11ce) (w 0xc8c6e982ff0a7e 0x39fc4458367047e 0x305431e835311ce 0x20e42b881ef16c6)) (q (w 0x239211fc6e108f6 0x36c5fe819305fe 0x8fc7178091119a 0x227c0de847b001e) (w 0x23340678316837b 0xcec23d8d511506 0x9fc18980a2847f 0x3c41c86ad0122))) (q (q (w 0xc445b040a38d9e 0x2f431884a309f2 0x36c09f852b0eca 0x20e419d823f1116) (w 0x6f405188cd001e 0x7ba051c89f08f6 0x5dc25f8b7f0c9e 0x8fe0a3800f0d9e)) (q (w 0x14fc13fc2f51135 0x51c6e983310a56 0x9fa17fc327047e 0x14ac17f8b7f0122) (w 0x51c0078dd30662 0x7a11fc327047e 0x244200ac0150036 0x6e264857101fe)))) (q (q (q (w 0x7e33a820700dd 0x2dfc3188457017a 0x8c00780150036 0x18c4251801e81ff) (w 0x15c41c2401f817a 0x1b8407f801f16fe 0x5401184c9001e 0x64c06d8152803f)) (q (w 0x5dc0a9c89b01ff 0x7c00d8b7f0122 0x8fc00786cf1142 0x6e5b68023002a) (w 0x15ec07882d116c5 0x2f403e841e803f 0x22844be88a284ff 0x5c3488143028e))) (q (q (w 0x1b3c3708a630a06 0x1c46384147801e 0x1f405e8a63002e 0x3c3678015028e) (w 0x197c73f88a2828f 0xb461a987150ce2 0x16c446880ff11dd 0xfac1688a490c7a)) (q (w 0x9fc21d841f18a2 0x1b3c03f807107b6 0x15c400b86310122 0xbc45ec427f801e) (w 0x99e323826685a3 0x189c0a982111219 0xa620a9c1931612 0x4c00c8881049a)))))))) (q (q (q (q (q (q (q (w 0x13e44e983310502 0x228413388a302a6 0x18cc0374019801e 0x1e0200cc0150032) (w 0xd9419b873d044a 0x252c06e8197027e 0x36c2d086bb0576 0x12400c852b17b2)) (q (w 0x228c07a88a5112e 0x5411f88a104ce 0x178421083f08033 0x1a0c4cd88ff0f56) (w 0x285426c83650e76 0xcfc19b8a250322 0x17f435d80db027e 0x2f4323810080df))) (q (q (w 0x8f40d1818081bb 0x5fa080c1d300b2 0x4420a9c62b1276 0x18040a94111810e) (w 0x70c51c4153835a 0x7401080228323 0x151429e8017802e 0x8614989c8803b)) (q (w 0x171a0cbc0531135 0x8a0e9c2210356 0xe32108c8bd084e 0x4041094225943e) (w 0x84e10588868203 0x1f4011424d9102 0xa66167826780e6 0x129214dc3530535)))) (q (q (q (w 0x38425342ff8346 0x464225431181fa 0xd3c17f411983ae 0xbcc44d42ff880e) (w 0x221c004888885e7 0xc5e1a982c08627 0x4e2191cd51113d 0x110209cc7230442)) (q (w 0x1c8c05143258a1e 0xc042de82688653 0x222a195c35503e6 0xaba1a0c8810416) (w 0xabe50a8a43096a 0x4ea1a1c15d113e 0x57408583430676 0x4ee1a080871cc6))) (q (q (w 0x6c00f827f028d 0x35445fb8019047e 0xc8c09d80150e02 0x2fdc16840198276) (w 0x12b453a401b8e02 0x34ec007801c803f 0x6409dc5670e52 0x351414d8d3c8033)) (q (w 0x42c02680cf0676 0x51e19d889a809b 0x34f406882410655 0x27e40168163118a) (w 0x13444381471506 0x233444d88ab11a6 0x6609d801911a2 0x13600c820b08f5))))) (q (q (q (q (w 0x6402680250295 0x4e2026c019077e 0xc120a3c8cf02c6 0xa1452482190c7a) (w 0xcec69e88c506a6 0x9fe39186d102c6 0x35144eb890703e5 0x29940f9c33b1a7a)) (q (w 0x9fc44382bb13ea 0x22ac4698147017a 0x232c04388cd11a2 0x3a8402680191136) (w 0x2ecc2a58d248033 0xd4c21141478e46 0x1f5434b85491a7a 0x221c4fc818b099a))) (q (q (w 0x374c198852b028e 0x51e4668723064e 0x17e475088cf1136 0x13446880190bee) (w 0x1360d182e48033 0x64380821b09b9 0x33c289855c8347 0x152c2c985150e92)) (q (w 0x1c045ea808b0a6a 0x236445788df106a 0x2404a88db0b42 0x58c00488dd08ca) (w 0x68c17988d90032 0x1a94086421b8012 0x124c2e385c50796 0x9fe004814a821b)))) (q (q (q (w 0x236a10dc21b0346 0x8d40c0429b8bf2 0x10140dc829a85a3 0x86c00c8015004a) (w 0x58c09e421b8346 0x9142278b9c827b 0x46e4558b090236 0x21c10b806518ed)) (q (w 0x46c0c581e90026 0x4e411c85a117aa 0x234435d8163027a 0x226c05e80871196) (w 0x4e0d1821b119a 0x4c2fc81b9119d 0x86c46888310032 0x85c03281e88027))) (q (q (w 0x6ac4df88ce80cb 0xaa41e580650316 0x234400984ad1a96 0x6404380bd0436) (w 0x5a009c019095e 0x1afc44740198ae2 0x79c00941398d76 0x68e2ba80168027)) (q (w 0x21c0f583e10391 0x7740ed83fb0466 0x93c1bc820e83b7 0x8cc04382890432) (w 0x15c1e341e783b2 0x26c57084870992 0x255202bce0907f6 0x1b3439187b702f2)))))) (q (q (q (q (q (w 0x3294038409b8c8e 0x8cc04380f30392 0xfec323840b01ba 0x3760098c010d46) (w 0x22240b983f70345 0x27bc71881e71bfe 0x1b3400a80250e46 0x37400982330c8e)) (q (w 0x5dc0f7801681e7 0x149a0b9c00f0e46 0x3ce00980f3002a 0x5e6009801503cd) (w 0x280410381bb014d 0xd4c18f857d0aea 0x1b3439183e913de 0x4c00a82330c8e))) (q (q (w 0x221c06e88cb0d7a 0x4c29380f302f2 0x5f438d40a7802a 0x2941a980f107d6) (w 0x2963678e7f0f9a 0x37616d846d09b1 0xd92079cb6d1145 0x180c151417981aa)) (q (w 0xaec128417d8b4a 0x14cc1ea41a38d7e 0x5e415f84d71c82 0xe00180d50976) (w 0x314206ac3e911cd 0x57a0f3c0a707d2 0x83e00a84d5176e 0xcec1c48e9d0651)))) (q (q (q (w 0xcc430284e8842f 0x1c8c203820f073a 0x85c38081a102c6 0x6c44041a186a6) (w 0x79a00dc025018a 0x1c045fb8015047e 0x2fdc5b68bd8841f 0x1c0401281a1018a)) (q (w 0x223c13e888c8343 0x86e0638016842f 0x2ae055827d1141 0x228211fc09f1101) (w 0x42c1874245813e 0x8143d0800284a3 0x4d40fd818d08a2 0x27243e681c30096))) (q (q (w 0x2d7a001cec70d7e 0x5dc00c404b86a6 0x1b3c3918bb7001e 0x4d62288dda8033) (w 0x4d2001c5fd0005 0xd641aa877d043e 0x4d41238e9c826b 0x70c0fd80270006)) (q (w 0xad446f85fd1392 0x29c1a98701004a 0x2d82001c04b0342 0x314025c70117ee) (w 0xc09ac353004a 0x23941b583268007 0x6464c86cf0146 0x9406a88d90e46))))) (q (q (q (q (w 0x6647480a7002a 0x28e472827d08f5 0xd4c0d080030031 0xc1a982368007) (w 0x6403b88888033 0x6d200cc003004a 0x181c1124077849e 0x1ca4323858b021e)) (q (w 0x25c46d40d5895a 0x18f4323846f1282 0x1ca41a982371a3e 0xc0128019014e) (w 0x1a74373821a8007 0x15c38d8c510d1a 0x29c00a86cf0ace 0x662fb82a10e52))) (q (q (w 0x17f400c80d508dd 0x1e200cc0a7002a 0xe24754888b0652 0x3aa206ac0030736) (w 0x2d9400d410f8006 0x2d7c06a801b8e02 0x11cc170826c82ef 0x68639181bc831b)) (q (w 0x43e08780a70712 0x3ce0538e7f01e5 0x1b3c079864713dd 0x642079c70117ee) (w 0x27c45182610c7a 0x5ca0dec6bf014e 0x5407981bd0c8e 0x228a079c57b0d9e)))) (q (q (q (w 0xc07941bd86ee 0x23620bbc10f02ee 0xc0bb80c51d52 0x6c02541778012) (w 0x2407980c48037 0xe6c0ae83628097 0x9fc0bb80030e52 0x4ec06240f382ee)) (q (w 0x3ce0bb800901e6 0x26a09dc27d03cd 0x17dc00a8c010d1e 0x228c1b8820e82ef) (w 0x17dc00a82170156 0x2ae05385ff0bfa 0x2ac0f3c0250189 0x7ee0c6888c8157))) (q (q (w 0x35607980d50155 0x7c44fc833102fd 0x27c62886bf1402 0x3cc2fe80031146) (w 0x5fe08780d5014e 0x17b4450868f0579 0x5450081bb08e6 0x3cc2ff85f70006)) (q (w 0x43c06a86bf014e 0x3560bf86470d9a 0x29c2ff827d0489 0x5fc06a81e703e3) (w 0x223a06ac0f3021e 0x6405385fd0706 0x2a62087c0d501e6 0x43c32381fb095a))))))) (q (q (q (q (q (q (w 0x29c2ff85f7002a 0x35407980190e52 0x5741cd81bc821f 0x17f4001846f06c6) (w 0x3cc00c80a70e52 0x63446d400381aa 0xbc4001805702ff 0x3540128019021e)) (q (w 0x5407985f70bfe 0x82c26e4003814e 0xe2405380150342 0x152c26a40198036) (w 0x31400a820b195e 0x6418988d90012 0x1c8c71d40198012 0x2ac14988110962))) (q (q (w 0x642fb85fd18a2 0x6e0018285014e 0xc9c0b9864f097d 0x546a880578d9e) (w 0x3162bd80a48157 0x23bc5af831718a9 0x29c00486bf018a 0x5405584dd0e46)) (q (w 0x152c1a98d288157 0x354425f808b1a7a 0x2400a83270662 0x92404940c58e46) (w 0x168432286f10fba 0x31446d895b1282 0x2ac46e88df0386 0xe24143828d0342)))) (q (q (q (w 0xbc400380030e02 0x24053801b0d7e 0x6c09a804a8127 0x55c02b40938126) (w 0x314401288dd064e 0x6c04985fd03ee 0x6e00180a7002a 0x11f2049c6ab0135)) (q (w 0x5c14a86310722 0x9840f783530a96 0x1c8c00783e902e6 0x3e32386cd050a) (w 0xfb462a838b0581 0x54007409b8d7e 0x1afc00d8003001f 0x149a055c0a70032))) (q (q (w 0xad40c683af0136 0x173c00180150156 0x6417880090036 0x3744025409b814e) (w 0x6600c801b0136 0x29c00c82630341 0x12c420440198036 0x5dc10b404b8c0e)) (q (w 0x26e05385ff0b9e 0x26c444809311b5 0x29c2ff85f7002a 0x173c0bf82b48127) (w 0xd4c50081f08137 0x1afc04d813b001e 0x6c012809305e2 0xc00c81f50bfe))))) (q (q (q (q (w 0x642ff80a3014e 0xe75080a70036 0x221a007c0f71011 0x317c00cc003035e) (w 0x64200dc0030e02 0x9845db863d06a6 0x1c0462f80a70d76 0xc468801b0006)) (q (w 0x46c16983248037 0x16840c9831d00f6 0x4dc6e988cf1106 0x16342c884490a56) (w 0xc39180a70d76 0x2344257854b02c6 0x233444380190006 0x6600d80031196))) (q (q (w 0x3264467860d028d 0x6e00188d3014e 0xcbc0a18131002d 0x12fc18f86610592) (w 0x6c26d840708e2 0x5437087230632 0x1ee001801911a2 0x3a018c03104b9)) (q (w 0xadc19883470256 0x6e420388cf0286 0x5439186310036 0x128c00188cd014e) (w 0x1ec2ba857d002e 0x3e00188d10032 0x6600188870c3e 0xfa41a9833b0529)))) (q (q (q (w 0x29c00c86bf001e 0x3a8400780150a4e 0x17f430f88d0801f 0x6600180a7001e) (w 0x291c00b84a308a9 0x640c681e304e2 0x11cc32386cd0bee 0x233c55f83f705c2)) (q (w 0x3c2fe88d10bfe 0x226a007c003014e 0x1b4400a800f06d6 0x226c395825b0006) (w 0x29200cc003001e 0x1aec395809f18be 0x226c05387010bfa 0x8f200dc003001e))) (q (q (w 0x68c098818b147a 0x34a40aa868b0d2e 0x5ac00b85750846 0x3c40b3860d04f2) (w 0x32643e68353119e 0x234c00a809f1cfe 0x3c44d872b1156 0x70c2fe86bb0006)) (q (w 0x6c46589f5014e 0x23442fe8019110e 0x5a00cc003014e 0x1b9c00a82791606) (w 0x226c39583771cea 0xc00c8647001e 0x25fa007cb910007 0x21c05d85051576)))))) (q (q (q (q (q (w 0x5a00cc4c10216 0x3a4011401b8a7e 0x2f4043825480f7 0x26e1fd8e5c8127) (w 0xb72051c53511ad 0x2b2052c01502d6 0x29e30e86190826 0x1d5c26c802f0e75)) (q (w 0xe40288df50582 0x1d62055c1790576 0xb3418540c582d6 0x35600a842f047a) (w 0x3a624e84a9002d 0x5a079c1750571 0x5411e410f94d2 0x4ae00a84be8237))) (q (q (w 0x11c2098c0151645 0x541d94135802a 0x50e00a851e8277 0x10ba069c01501a5) (w 0x540b24147802a 0x55e00a81ac82ab 0xfca0b2c0150879 0x540fc4167802a)) (q (w 0x30600a80c082e7 0x19820bbc01512fd 0x540464179802a 0x5fe00a829c811b) (w 0x54a080c0150201 0x5416c4153802a 0x15e00a8056831b 0x67a00ac0150031)))) (q (q (q (w 0xb6c064833f066e 0x6615d80db0502 0x2402064c0e304cd 0x35e15d80d101ae) (w 0x195c31a82070cdd 0x21c0bf81d101aa 0x1b5c2018105017a 0x133403f80e481ab)) (q (w 0xaa2072c60d02b6 0xd420bfc49707ea 0xa0c0fe41918676 0x6861bf8754833f) (w 0x764186829903c1 0x1ea0d1c6d50466 0x4a6094807b81c6 0x6b609282f700f5))) (q (q (w 0xb6a07ec0fd04cd 0x23ba0d7c2d7039a 0x62420e41b980c2 0x6f625580168313) (w 0x10020e6c0511b41 0x14c44e41e38da6 0x177402a85de80a7 0x23ec00788dc80ab)) (q (w 0x2224007889483cf 0x22a4007889c83df 0x236400788ec83e3 0x7de199886e83eb) (w 0x7e646f800f11f9 0x7ee54182471295 0x81619c82ef1b45 0x236200dc5470035))))) (q (q (q (q (w 0x1324133405380a6 0x12b42b484ff083a 0x81e1fd82330da6 0x7361ad81cd1405) (w 0x83e47a800f11b5 0x237a10bc11d0159 0xc234411d823a 0x9400881968437)) (q (w 0x8ba029c47b00a6 0x1aec32081bf0066 0x18fc1f840338bfa 0x1e143d880551bae) (w 0x233202ac77d0ee6 0xac46b41978612 0xf20dfc00f11da 0x1c9425685950122))) (q (q (w 0x11ec008816f11c6 0x235a01ec1bf0436 0x4dc2c8416f8006 0x2c401141378aa2) (w 0xf7c09d8579029a 0x198c273853f0036 0x3624058c6ad0982 0x52e0a5847a8277)) (q (w 0x68a0a6c0870d6d 0x35c6a241a38206 0xd6c02882bb0072 0x35e103814a80a3) (w 0x42c1a983d30615 0x3cc408800d0dae 0x144447400d8216 0x3c72181e7001a)))) (q (q (q (w 0x3414b88a2801b 0x142006c14b01ae 0x51444581f50d72 0x29444f40d791ce) (w 0x360a5800d01ae 0x7ba06bcd5111ad 0x68c17340f39aa2 0x1c04033800c828b)) (q (w 0x81e008816e8347 0x68e00680250346 0x32609180c9024d 0x3600681a307dd) (w 0x1b540ec810303c1 0x68e11980871112 0xf940f583df0391 0x726119808707f6))) (q (q (w 0x35bc40041a38346 0x68c276815e83c3 0x40c48183068347 0x173c00681a303b2) (w 0x173c0c8800c8347 0xfa447141a38346 0x173c006833b11e6 0x68e0d180110392)) (q (w 0x21c094c2290251 0x31d400d41c982d6 0x1b4c1d4807b09ca 0x68c44e86ad0982) (w 0x5ac09441a38022 0x68e0e481a28253 0x734142826b07f1 0x2ac0c581f70016))))))))) (q (q (q (q (q (q (q (q (w 0x6ec465836f0582 0xd6c10289e70bea 0x8cc08e83bf08d2 0xc2e7800d010e) (w 0x2e35f82bb0346 0x320403884c70455 0x76c0438c77133a 0x68c005823307f6)) (q (w 0x27e40628a008017 0x60410c818b0376 0x21c11986bf041a 0x68c0a2800b8016) (w 0x414201810e801b 0xfec055c99d00e3 0x43e0438233018b 0x173c005800d03c6))) (q (q (w 0x299401c81f28017 0x133c44e803d0576 0x17e42d0828b11be 0x79c15d8061041e) (w 0x21c094800b0022 0x269c07e80c8801b 0xa9c09881ac807b 0x1b4400580bd010e)) (q (w 0x34008888911c6 0x342328050801b 0x2272006c00b0022 0x44043800d0252) (w 0x75c0718022801b 0x40c18380bb024a 0x21c19d839706a6 0x340af803d02ba)))) (q (q (q (w 0xf4159889c807b 0x44006815f010e 0x340098466801b 0xf3c4f940138016) (w 0x48a01ec35b0aa6 0xaec4d880f100be 0xefc01e847b02da 0x34005840502be)) (q (w 0x86a009c0a50026 0x1124137403d801a 0x2d6419d81410b22 0xe42a98bf302c6) (w 0x341df811d007a 0xf40a6847a807b 0xbb4009403d8026 0x35444654013807a))) (q (q (w 0x232a01ec00d0026 0x34009805f8416 0x2ec0a688d88177 0x4e01e815f0026) (w 0x3400980a5077d 0x4e0c283be801b 0x9a41808c030e85 0xe741aa82410f0a)) (q (w 0xe40b18d3d01a2 0x23ec15d8c9f11fa 0xcec4fc8a83005a 0x2c0078e4303e2) (w 0x6fc00684ed03de 0x1402016c00d099e 0x4145be8c65011a 0x236006803d8982))))) (q (q (q (q (w 0x2c0078e4300a2 0x2ee00684ed005a 0xc8414880cf03c1 0x1ec02480548193) (w 0x8c45be80b10b42 0xe741ae83570192 0x41449481631a7a 0x23405380bb111e)) (q (w 0x2c0078e4309da 0x156016800d0982 0x222a046c02b113d 0x390c02840b1845a) (w 0x34276800b001e 0x15404680b10177 0xb4267800d09da 0xb405d8212805b))) (q (q (w 0x15407988d680ab 0xb4006800f09da 0xbc1e6801880ab 0x155426c867f0862) (w 0x2d429a8a1503f6 0x390c276803901b6 0x3c45488a50016 0x15444d8881001a)) (q (w 0x210c6884019805a 0x34445816d0ad2 0x7a02ac0190176 0x7e0bd816d0182) (w 0x3400c8055113e 0x7bc6a881f08033 0xb4007801911ae 0x65a00cc00d09da)))) (q (q (q (w 0x1d4a016c00b1aa2 0x354401584ed055a 0x640c8800d005a 0x3864030824c805b) (w 0x72a02ac00b0032 0x2a402a888b1086 0x3864043815b02fe 0x64006800b005a)) (q (w 0x14d406d80dc805b 0x85431582bb0bee 0x2c07a88a30bf2 0x227c18d81ca80ab) (w 0x5fc0ad801700aa 0xb444080f5010e 0xb600c800d0016 0x7c4111806101ad))) (q (q (w 0x2c00c802d03de 0x66006800f09da 0x6600c81110019 0x1b5c03884a301a9) (w 0x3400c800b001e 0x24a403582148017 0x3600580390676 0x2a0c16f81930461)) (q (w 0x133c03080b9001a 0x2022006c0cf0016 0x66443889b017e 0xb644381911135) (w 0x2294440802f081d 0x2d6c2c984d90aaa 0x3fc29a8a430416 0x3c6fd800d005a)))))) (q (q (q (q (q (w 0x494067812702ba 0x351c0f8400d8016 0x33c276800d03de 0x2002006c105024a) (w 0x64419d802d81ee 0x1ba017c03d0016 0x220434386830516 0x14d407f88a3114a)) (q (w 0x6406d820b1482 0x2c2768039005e 0x1d4011884b0106 0x2052017c00d00fe) (w 0x23ec0f781f10042 0x1d4011884b005e 0x34034808300fe 0x36005800f09da))) (q (q (w 0x23343c0811318a9 0x77460b833311ca 0x6ec0e088e7052a 0x60c17e835b020a) (w 0x227c47482051406 0xe4006888b03ea 0x2c0078dfb09da 0x2022010c167001b)) (q (w 0x58c105800b16e6 0x233a017c10b1ade 0x82c0058c0b01ca 0x1c401780cf001e) (w 0xf6010800d0dae 0x3bc0218203082d 0x31cc0aa854b005e 0xf442583fb0112)))) (q (q (q (w 0xbe010800d0216 0x35bc4018161055d 0x145c072403d8216 0x290407f84b51142) (w 0x226c038803d019e 0x42c36b800f005e 0x86010800b001a 0x2c6b781a71019)) (q (w 0xcc473402f8216 0xdd447282ab02fa 0x7dc19d819b1816 0x59c466802f019e) (w 0x2b436b8071088a 0x2c276800d05e2 0x102010c021113e 0xbd2017c00b050e))) (q (q (w 0x4fa019c8d70146 0x35ca01ec8d70146 0x13046b680170d5a 0xcec019810b0dae) (w 0x7c4534800f11da 0x1b5c085802109da 0x1240f64033801a 0x2b4005803900f6)) (q (w 0xcec06784ed05e2 0x33c0b1833b007a 0x840f888ed0066 0x36006800f09da) (w 0x2af401c802f1161 0x69c00540218016 0x434285be8067 0x2af46a2888f016e))))) (q (q (q (q (w 0x144011802103ee 0x2ae402d80cf0676 0xe401489230246 0x5ec1f5816d020a) (w 0x2c35c80a7001a 0x554090400189da 0xef40828e3902da 0x120c38f40218ad2)) (q (w 0x4cc6ef815917d6 0x26400e403d9c72 0x61c074801d84a6 0x146c0778035007a) (w 0xef41d086a70042 0x436b8aef1c72 0x15a40b6810502f6 0x39ec0914001801a))) (q (q (w 0xdec00e404183de 0x3bc01e8035030e 0x841d086a70a36 0x1b5c5778e39077a) (w 0x15a4000833b0082 0x13b40bd810502da 0x36ca000c00d001e 0x16c0118e7f0186)) (q (w 0x248c0918ab91146 0x2c00088810052 0x15a40b6810502f6 0x2644a4401d801a) (w 0xec0c380e914b6 0x146c01186a7007a 0x8471c83bd0742 0x15a400e86d715de)))) (q (q (q (w 0x40bd810502da 0x1140dc4001801a 0x2c2fe85ff0982 0x1d4092851b0212) (w 0x644447400d8212 0x7600788e711f6 0x8603f884b0045 0x17dc00e86d30189)) (q (w 0x7201ac00b0bfa 0x2c2fe80350042 0x36000801f001a 0x762fb80751b09) (w 0x7e00580e518a1 0x7c01083fb1339 0x17dc0078071003a 0x3600680010dae))) (q (q (w 0x1c428b8691018d 0x762d286d3020a 0x17f400688a11146 0x29400580010bfe) (w 0x3650d82808003 0x236a00fc0010349 0x184000800b00c6 0x57c267801f0022)) (q (w 0x140d7401f8002 0xc0c2a982a50412 0xaec000811d0072 0x11fa002c00b0306) (w 0x67c139402180c2 0x275c0d780d10382 0x18423f819318aa 0xaec000800b0072))))))) (q (q (q (q (q (q (w 0x4740058183000a 0x440b840358002 0xe24000815f006a 0xe240294035803e) (w 0x7e00f80350002 0xdbc202818b038d 0xc234800b05fa 0x3201ac0011196)) (q (w 0x54c2028e7f06a6 0xefc0b5873102ae 0x4465800b006a 0x3407f847e801b) (w 0x4189800b1196 0xc2348005003e 0x400f847b0626 0xd6000814a800b))) (q (q (w 0x14c17e840500ce 0x11a42c083130016 0x400f8003000a 0x7e0c2889c800b) (w 0xee00080611195 0xcc06789a31015 0x2c00080051816 0x1401d847f003e)) (q (w 0x160401a401f8002 0x11ec10580128077 0x400f84cf000a 0x7e00880138076) (w 0x2dc40a0821d0b19 0xe419d8163005e 0x11ec2a98bf311a6 0xc46b800b0002)))) (q (q (q (w 0xbe0098009003e 0x4b40b680830311 0x430684ad0066 0xbe017801f0e5e) (w 0x302c09680cf1345 0x2c00280010066 0x7c01788cf003e 0xbca009c0130012)) (q (w 0x4c0008005030a 0x40104005803e 0x4e00580050bfe 0xd7c0d7400d801a) (w 0x154c2fa83030412 0x17dc01c8183001a 0x142fe8405023a 0x4009821b0016))) (q (q (w 0x1dc424400d8576 0x3423d88bd038e 0x17f4000840502be 0x17fc23f800b000a) (w 0x36000800b000a 0x340c2805f077d 0x1bf200fc0010026 0x95c16786e30476)) (q (w 0xf840da8c0d032a 0x247c04e81c70292 0x5f435585ff004a 0x169410086d50026) (w 0x17f40008405001a 0x3600285f70016 0xebc006801f0069 0x400285ff0026))))) (q (q (q (q (w 0xd6c16240018016 0x2e3e183a6800b 0x20fa006c00511cd 0x252009c001068e) (w 0xac066401f8002 0x38401140218002 0xd1c02182350202 0x74c26284cb0256)) (q (w 0x8840d5862b0faa 0x1f40f4402b8002 0x17f459c402f8046 0xfac2148eaa8067) (w 0xd6c2fe81c31592 0x133434b8070806b 0x1d7c3d9403b84ca 0xb0c5e583f101f2))) (q (q (w 0x279c17d863f0baa 0xd6c0e1825f1592 0x3840bb841c807b 0x1a440a81250962) (w 0xcc0fe8d8b0526 0x42fe81c3006a 0x2fc48a8a0e806b 0x62c0d9803503ce)) (q (w 0xc00e860d0076 0xb201ac00100c2 0x3840a78d6f0662 0xec08a81b30046) (w 0x4140b18a430a96 0x37ec2498035110e 0xac00080610006 0xa142228cb2805b)))) (q (q (q (w 0xe6c62d81b10366 0x14d40b18af5021a 0x1f7c315812b0116 0xd6c30680830962) (w 0x222405f880b02d2 0xac46f800311c6 0x1c03088cb0b02 0x1042016c001005a)) (q (w 0x13ca01ac00102e6 0x319408a8023025e 0x7f4034815b002e 0x100c01d818b0366) (w 0x7445185fd0386 0x8fc01a8001013e 0x405940358002 0x4aa016c02d006a))) (q (q (w 0xbc262807305a2 0x71411081c70faa 0xbe00081ab0926 0x359c01ac5f507dd) (w 0x17f401a403b86b6 0x57c1ad860d0076 0x13b4017821b09da 0xefa01ac02d00c2)) (q (w 0x403084ed013e 0xb601a802d0077 0xbc12f863d1009 0x226c01688cd02de) (w 0xd60008061013e 0x4c08d864b1009 0x234400082430e5e 0xb403088cd006a)))))) (q (q (q (q (q (w 0x10600082ea806b 0x382021c00105d1 0x407340458002 0x14600080ec8093) (w 0x101a029c0010595 0x422940558002 0x17e000849280b7 0x6c2031c001058d)) (q (w 0x417140678002 0x1ae000834e80d3 0x129a037c0010949 0x425e40718002) (w 0x1d6000812a80e7 0x4d203bc00109b5 0x4275407b8002 0x1fe000849080fb))) (q (q (w 0x1442044c00109f9 0x40a1408d8002 0x26600080d2812b 0x67204ec00103a9) (w 0x4065409f8002 0x2a6000844a8147 0x592056c0010885 0x41d640b18002)) (q (w 0x22e000808a8167 0x13d205ac0010699 0x407540b78002 0x2ee00081fe8173) (w 0x41a060c001029d 0x40d440c38002 0x1e60008078818b 0x9da063c00103bd)))) (q (q (q (w 0x416a40c98002 0x33600083108197 0x132068c00105fd 0x408c404d8002) (w 0x15e000805681a7 0x46a000c00104a1 0x9d402980450146 0x2014108801300a7)) (q (w 0x140a540a39092 0xbc0168035004a 0x20140298210800b 0x1cbc051402f9092) (w 0x52c002889f00a7 0xd4012802d014a 0x15c01788ec800b 0x1d6c00980250296))) (q (q (w 0x160028035005a 0x37c01180450245 0x11ea017c63b00fa 0x1401688e7003a) (w 0x940298096800b 0x28a002c035000a 0xb4002888b1086 0x16002806105ce)) (q (w 0x7d200ec00311c5 0x5b4017402d85f2 0x1d4033806e806b 0x14e00080c7028e) (w 0x15e00286d700be 0x1f6057849f0379 0x14b202bc057003d 0x25e2a98141027a))))) (q (q (q (q (w 0xeec03d81a104f5 0x4e3978013000a 0x254033806b00dd 0x25c466816d0026) (w 0x1e402f856f16e2 0x40c01588d300ae 0x1840b7800500c2 0xec02b80250072)) (q (w 0x7c36b80528027 0x16002805f0026 0x62009c0b90275 0x17fc01e88d10096) (w 0x660028887119e 0x49462583fd016d 0x7e0028087017a 0x1ae400981050032))) (q (q (w 0x107c1ef80de8033 0x20c30384b11ade 0x237405f880b0172 0x11a015c5ff007a) (w 0x37c04780c507be 0xbc092804d02d2 0x2e404380bd0126 0x232c46d802b0077)) (q (w 0x1435c80191112 0x226c009889c8033 0x4c46c40198032 0xba00cc019119a) (w 0x7c0f2880902d2 0x45c36b800106a6 0x314020401f82ce 0x62015c05b00a2)))) (q (q (q (w 0x37c4405401f803e 0xe7401b82930206 0x1cc198803b036e 0x18c05c80b30192) (w 0x232c002805b00f2 0x5200fc019003e 0x8446c40158dae 0x7e00c801f119a)) (q (w 0x7c44d81671139 0x5dc63b40198032 0x1404380cb0182 0xd44198801f817a) (w 0x15543a482268043 0xcd465785930736 0x133c02a8020805f 0xbc1a840218032))) (q (q (w 0xd6c4dc853502c6 0x4940348064805f 0x21c00f8c730552 0x164c2a5848b017a) (w 0x15406c8163195e 0x642678021020a 0x152c63988ee803f 0x4140028caf005e)) (q (w 0x29c01e86b9000e 0x8600f80190d72 0x15543a48485074d 0x2dc4657856f0b26) (w 0x223429a816316b2 0x29c003801f0042 0x21200fc0050032 0xe6c19e83350aaa)))))))) (q (q (q (q (q (q (w 0x58c1a88caf0b26 0x29c1ad89b90a6a 0x8600c86b9000e 0x314405f804b101d) (w 0x1400f80210bfe 0xfec04380aa8043 0x223470c85ff0da6 0x1400f85f70042)) (q (w 0x1240bb8c4a803f 0x2f40438125008a 0x12c0064021800a 0x4142678020801b) (w 0x34196880c8043 0x7c445802106b6 0x14cc3c1400d8032 0x47c0678950803f))) (q (q (w 0x272010c08102d2 0x1240bb403782ba 0x4140928501008a 0x21c01b8a430a96) (w 0x5dc5614037913e 0x33c022804909b2 0x122c40180a10106 0x14d42c6858902c2)) (q (w 0xfac60f88a2807b 0xf42a5850118e6 0x17fc00281051142 0x227c44088a1006e) (w 0x360028019001a 0x49402280490045 0xde069810b010e 0x31c63980fb0151)))) (q (q (q (w 0x32bc022c54b0dae 0x2c42804047822e 0x12602a86d700e2 0x3400c8047006d) (w 0x9642b9807c8097 0x8c0db805900ba 0x124066807f00de 0xa4c198880d00aa)) (q (w 0xdc1cd8397050a 0x42c00080a906a6 0x1403c86d700c6 0xf2024c00d0096) (w 0x227c0858037008a 0x3600680190092 0xa7c48a80211015 0xcd411380cb079a))) (q (q (w 0x15541cd85930662 0x22c29a81631a7a 0x26e446f88af11b6 0x2364380818f06b6) (w 0x17fc0174021800a 0x237c46d88af0042 0x64380818f113a 0x86002800d11b2)) (q (w 0x75c03a80b50085 0x3440a3830703a2 0xbe081806300aa 0x22c2aa8c5b0015) (w 0xbc2ff856f003e 0x2d6c46f88db115e 0x222400288d900f2 0x64006889d0042))))) (q (q (q (q (w 0x176c278400b814a 0xd6c4f98df3120a 0x154c36184ed077e 0x3600580110016) (w 0x23441ad82330be9 0x4400584ed077e 0x360058025001a 0x26b45f081990c51)) (q (w 0xfac20c83cb013e 0x1dac3ba87d3039e 0x21c3dc878f0916 0x4f42248591017a) (w 0x154c2fc85a1026e 0x57c11c8079042e 0x54200cc00509da 0x2dc1868041018a))) (q (q (w 0x101406181d90daa 0x69400880630032 0x9401c84ed02be 0x36006800b00aa) (w 0xfa00cc0110015 0x6444d88d31156 0x294005800d004a 0x66002847e801b)) (q (w 0x2e005800d05f1 0x2340938ab90561 0x8a006c16d020a 0xd40054021954a) (w 0x23d400780188017 0x222007c00b000a 0x49448a80c5015a 0x49200cc0b9010e)))) (q (q (q (w 0x157428980cf010e 0x58c657801f17aa 0x17e40068105005a 0x1c2e7813903f2) (w 0x5bc012821b0b42 0x1e005803b001e 0x6c00b85750131 0x244391807702f2)) (q (w 0x238c147818c801b 0x5405c802b00e6 0x3e005806300b6 0x2c00780370039) (w 0xc1118008801f 0x173c007803b02de 0x1e0058005000e 0x1c47d86d3021d))) (q (q (w 0x81a003c00b11c6 0x1e00380250016 0x3e00380190005 0x1c00780110005) (w 0x3e01d8002800f 0x2c00380a51151 0x4c4714007801e 0x2c46b800b0022)) (q (w 0x2c0b7400d801a 0x1b4018400d801a 0xfc43d987b10e9e 0x2dd44ad8027009e) (w 0x70c01983151392 0x2c003820f03f2 0x133c006400f800a 0xf2c04d81e68023)))))) (q (q (q (w 0x1e4c1498b57001e 0x1f04245846b0496 0x58c57a8593003e 0x17fc0048535195e) (w 0x23f4003800d0016 0x17fc00481ef118e 0x1c0058dfb11ea 0x340238005001a)) (q (w 0x7d400588a9000e 0x23d42ff8009003a 0x1c0058011001a 0x2dd447d400f800a) (w 0x23d40bd802907d6 0x74002800b000e 0x17fc6fd800903de 0x14003800b11ea))) (q (w 0x82009c011001a 0x20540ba80bb011a 0x405483531aee 0x4c03c86d70216) (w 0x17fc004801d1152 0x1c005800f11ea 0xc002800d0022 0xa50022))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h60 h64 h76 h79 h92 h100 h108 h120 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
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
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3902,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1015 u28 28) u148 148),Z1808,(R u120 Z2674 120)⟩,⟨⟨(R u76 Z184 76),Z4050,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨(R u79 (R u76 Z543 76) 79),(R (R Z1365 u28 28) u155 155),(R Z2218 u108 108),Z3211⟩,⟨(R u21 (R u1 Z849 1) 21),Z1597,Z2435,Z3521⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3986,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1046 21),(R u37 Z1873 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4071,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u120 Z1217 120),(R u100 Z2048 100),(R u121 Z2941 121)⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1470 u157 157),(R u101 Z2316 101),Z3263⟩,⟨Z908,Z1635,(R u57 Z2490 57),Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4004,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),(R u101 Z1901 101),Z2824⟩,⟨⟨(R u65 Z434 65),Z4092,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1248 57),(R u121 Z2093 121),(R u57 Z3010 57)⟩,⟨(R u14 Z684 14),(R Z1522 u62 62),Z2366,Z3323⟩,⟨Z944,(R u37 (R u1 Z1678 1) 37),Z2587,Z3694⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4027,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1129,(R u101 Z1939 101),(R u120 Z2895 120)⟩,⟨⟨(R u76 Z488 76),Z4128,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1322,(R Z2164 u108 108),(R u126 (R u121 Z3132 121) 126)⟩,⟨(R u14 Z792 14),Z1571,Z2411,Z3445⟩,⟨Z982,(R u100 Z1754 100),(R Z2618 u179 179),Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3907,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u100 Z1845 100),(R u120 Z2680 120)⟩,⟨⟨(R u14 Z261 14),Z4055,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1188,Z2009,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u76 Z547 76),(R Z1389 u92 92),Z2222,Z3231⟩,⟨(R u85 (R u65 Z875 65) 85),Z1606,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1057 21),(R u37 Z1879 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨(R Z376 u136 136),Z4078,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u120 Z1221 120),Z2052,(R u121 Z2945 121)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u85 Z1482 85),Z2325,(R u120 Z3298 120)⟩,⟨Z923,Z1646,Z2541,Z3642⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R u120 Z2838 120)⟩,⟨⟨(R u65 Z447 65),Z4102,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),(R u121 Z2106 121),(R u57 Z3014 57)⟩,⟨(R (R u14 Z692 14) u142 142),Z1537,(R Z2377 u78 78),Z3328⟩,⟨Z956,(R u101 (R u65 Z1704 65) 101),Z2591,Z3755⟩⟩,⟨⟨⟨Z141,Z4034,Z141,Z141⟩,(R u21 Z1140 21),(R u37 Z1959 37),(R u120 Z2905 120)⟩,⟨⟨(R u76 Z500 76),Z4135,(R u76 Z500 76),(R u76 Z500 76)⟩,(R Z1337 u92 92),Z2168,(R u121 Z3144 121)⟩,⟨(R u79 (R u76 Z808 76) 79),(R u79 Z1582 79),(R u79 Z2415 79),Z3489⟩,⟨Z988,Z1763,Z2633,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1036 u92 92),(R u100 Z1857 100),(R u100 Z2689 100)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4059,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1196,(R (R Z2032 u36 36) u56 56),(R u121 Z2933 121)⟩,⟨Z554,Z1393,(R u37 Z2284 37),(R (R Z3235 u64 64) u191 191)⟩,⟨Z897,Z1620,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3559⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3996,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u126 (R u120 Z2793 120) 126)⟩,⟨⟨Z403,Z4084,Z403,Z403⟩,(R u120 Z1226 120),(R u120 (R u100 Z2056 100) 120),(R u121 Z2980 121)⟩,⟨(R u79 Z660 79),Z1500,(R u14 Z2336 14),(R u126 (R u120 Z3305 120) 126)⟩,⟨Z927,(R Z1655 u92 92),Z2560,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4018,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u37 Z1912 37),(R u120 Z2842 120)⟩,⟨⟨(R u14 Z465 14),Z4117,(R u14 Z465 14),(R u14 Z465 14)⟩,Z1288,Z2135,(R u121 Z3038 121)⟩,⟨(R u79 Z771 79),(R Z1547 u78 78),Z2387,Z3384⟩,⟨Z967,Z1732,Z2600,Z3774⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4039,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1156 85),(R u37 Z1970 37),(R u120 Z2909 120)⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,Z1341,(R (R Z2191 u44 44) u171 171),(R u126 Z3200 126)⟩,⟨(R u79 Z813 79),Z1586,Z2420,Z3498⟩,⟨Z993,(R Z1787 u36 36),Z2644,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1040 u92 92),(R u100 Z1867 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z335 79),Z4066,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1213,(R u100 Z2044 100),(R u121 Z2937 121)⟩,⟨Z558,(R u21 Z1458 21),(R Z2299 u173 173),Z3259⟩,⟨Z902,(R (R Z1630 u64 64) u160 160),(R Z2484 u108 108),Z3608⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4000,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1069 85),(R u101 Z1894 101),(R u126 Z2797 126)⟩,⟨⟨(R u1 Z408 1),Z4088,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u57 Z2070 57),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u14 Z676 14),Z1511,(R u14 Z2347 14),Z3318⟩,⟨Z934,Z1659,(R (R Z2566 u58 58) u178 178),Z3665⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4023,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),(R u101 Z1934 101),(R u120 Z2886 120)⟩,⟨⟨(R u14 Z477 14),Z4124,(R u14 Z477 14),(R u14 Z477 14)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u79 Z775 79),Z1558,Z2399,Z3425⟩,⟨Z971,(R u100 Z1750 100),Z2610,Z3816⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4043,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u57 Z2921 57)⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z4149,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,Z1358,(R (R Z2195 u44 44) u171 171),(R u126 Z3207 126)⟩,⟨Z830,(R u79 Z1591 79),(R u79 Z2426 79),Z3505⟩,⟨(R (R Z1010 u28 28) u148 148),(R u100 Z1798 100),(R u60 Z2649 60),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3903,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1016,Z1809,(R u100 Z2676 100)⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z4051,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,Z1180,(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨(R u79 (R u76 Z544 76) 79),(R (R Z1366 u28 28) u155 155),(R Z2219 u108 108),Z3225⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1598 79),Z2437,Z3522⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3987,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1049 21),(R u37 Z1875 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4072,Z353,Z353⟩,(R u120 Z1218 120),(R u120 (R u100 Z2049 100) 120),(R u121 Z2942 121)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u85 Z1475 85),(R u101 Z2317 101),(R u126 (R u120 Z3292 120) 126)⟩,⟨Z920,Z1640,Z2511,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4005,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z437 65),Z4093,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R u57 Z3011 57)⟩,⟨(R u14 Z687 14),Z1527,(R u126 Z2367 126),Z3325⟩,⟨Z945,(R u101 (R u65 Z1692 65) 101),Z2588,Z3696⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4028,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R u101 Z1940 101),(R u120 Z2901 120)⟩,⟨⟨(R u76 Z489 76),Z4132,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1331,(R Z2165 u108 108),(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u14 Z793 14),(R Z1577 u15 15),(R u79 Z2412 79),Z3446⟩,⟨Z983,Z1755,(R Z2619 u179 179),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3908,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1027,(R u100 Z1847 100),(R u100 Z2683 100)⟩,⟨⟨Z285,Z4056,Z285,Z285⟩,Z1190,Z2011,(R u121 Z2930 121)⟩,⟨(R u76 Z548 76),(R Z1390 u92 92),Z2276,(R (R Z3232 u64 64) u191 191)⟩,⟨Z883,Z1608,(R (R Z2457 u44 44) u176 176),Z3546⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3991,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1880 37),(R u126 (R u120 Z2790 120) 126)⟩,⟨⟨(R Z377 u136 136),Z4081,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1222,(R u120 Z2053 120),(R u126 (R u121 Z2977 121) 126)⟩,⟨Z618,(R u85 Z1487 85),Z2329,(R u120 Z3299 120)⟩,⟨Z924,Z1647,Z2548,Z3644⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4015,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z450 65),Z4114,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 Z1271 121),(R u121 Z2109 121),(R u57 Z3015 57)⟩,⟨(R (R u14 Z695 14) u142 142),(R u126 Z1539 126),Z2382,Z3351⟩,⟨Z957,Z1712,Z2592,Z3756⟩⟩,⟨⟨⟨Z147,Z4035,Z147,Z147⟩,(R u21 Z1142 21),(R u37 Z1960 37),(R u120 Z2906 120)⟩,⟨⟨(R u76 Z501 76),Z4136,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1338 u92 92),(R Z2169 u108 108),(R u121 Z3150 121)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1583,Z2416,Z3491⟩,⟨Z989,Z1765,Z2641,Z3865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1037 u92 92),(R u100 Z1860 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4060,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1199,(R (R Z2034 u36 36) u56 56),(R u121 Z2934 121)⟩,⟨(R u79 Z555 79),(R u21 Z1449 21),(R u37 Z2287 37),(R (R Z3236 u64 64) u191 191)⟩,⟨Z898,(R (R Z1627 u28 28) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3560⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3997,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1064 85),(R u101 Z1889 101),(R u126 (R u120 Z2794 120) 126)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,(R u120 Z1227 120),(R u120 Z2057 120),(R u121 Z2981 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1501,Z2340,(R u126 Z3306 126)⟩,⟨Z929,Z1656,(R (R Z2562 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4019,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),(R u37 Z1913 37),Z2849⟩,⟨⟨(R u14 Z466 14),Z4118,(R u14 Z466 14),(R u14 Z466 14)⟩,Z1294,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3039 121)⟩,⟨(R u79 Z772 79),Z1553,Z2388,Z3385⟩,⟨Z968,(R Z1734 u36 36),Z2604,Z3810⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4040,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1157 85),(R u37 Z1971 37),(R u120 Z2910 120)⟩,⟨⟨Z528,Z4143,Z528,Z528⟩,Z1352,(R (R Z2192 u44 44) u171 171),(R u126 Z3204 126)⟩,⟨(R u76 Z820 76),(R u79 Z1587 79),(R u79 Z2421 79),Z3500⟩,⟨Z995,(R Z1788 u36 36),Z2645,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3983,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1041 u92 92),(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z343 79),Z4068,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1214,(R u120 Z2045 120),(R u121 Z2938 121)⟩,⟨(R u76 Z593 76),(R u21 Z1461 21),(R u101 Z2304 101),Z3260⟩,⟨Z903,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2486 u108 108),Z3609⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4001,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u126 Z2799 126)⟩,⟨⟨(R u1 Z414 1),Z4089,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1239 57),(R u57 Z2074 57),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u14 Z678 14),(R u14 Z1512 14),Z2356,Z3319⟩,⟨Z936,(R u37 (R u1 Z1666 1) 37),(R (R Z2567 u58 58) u178 178),Z3668⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4024,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R u120 Z2888 120)⟩,⟨⟨(R u14 Z478 14),Z4125,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2152,(R u57 Z3117 57)⟩,⟨(R u79 Z776 79),Z1560,(R Z2406 u15 15),Z3427⟩,⟨Z972,(R u100 Z1751 100),Z2613,Z3817⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4044,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u57 Z2922 57)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4153,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,(R (R Z1362 u28 28) u155 155),Z2211,(R u126 Z3208 126)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1592,(R u79 Z2427 79),Z3506⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1799 100),Z2651,Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3904,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1018,Z1811,Z2677⟩,⟨⟨(R u100 Z186 100),Z4052,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1182,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1384,(R Z2220 u108 108),Z3226⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1599 79),Z2439,Z3524⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u37 Z1876 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z370,Z4073,Z370,Z370⟩,Z1219,(R u100 Z2050 100),(R u121 Z2943 121)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u85 Z1478 85),(R u101 Z2320 101),(R u126 Z3293 126)⟩,⟨Z921,Z1641,(R u121 Z2516 121),Z3639⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4006,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),Z1905,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z441 65),Z4094,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1256,(R u121 Z2100 121),(R u57 Z3012 57)⟩,⟨(R u14 Z689 14),(R u126 Z1530 126),(R u126 Z2369 126),Z3326⟩,⟨Z946,(R u101 (R u65 Z1698 65) 101),Z2589,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4029,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),Z1957,(R u120 Z2903 120)⟩,⟨⟨Z495,Z4133,Z495,Z495⟩,(R Z1335 u92 92),(R Z2166 u108 108),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z797,(R Z1579 u15 15),Z2413,Z3470⟩,⟨Z984,Z1757,(R Z2620 u179 179),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3909,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1028,(R u100 Z1848 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z286,Z4057,Z286,Z286⟩,Z1193,Z2020,(R u121 Z2931 121)⟩,⟨(R u79 Z550 79),(R Z1391 u92 92),(R u37 Z2278 37),(R (R Z3233 u64 64) u191 191)⟩,⟨Z894,Z1609,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3992,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u37 Z1882 37),(R u120 Z2791 120)⟩,⟨⟨Z401,Z4082,Z401,Z401⟩,(R u120 Z1223 120),(R u120 (R u100 Z2054 100) 120),(R u126 (R u121 Z2978 121) 126)⟩,⟨(R (R Z644 u5 5) u15 15),(R u85 Z1488 85),Z2330,Z3300⟩,⟨Z925,(R Z1653 u92 92),Z2551,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4016,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z1102 u150 150),(R u37 Z1910 37),(R u120 Z2840 120)⟩,⟨⟨Z455,Z4115,Z455,Z455⟩,(R u121 Z1274 121),Z2112,(R u121 Z3036 121)⟩,⟨(R u79 Z753 79),(R u126 Z1541 126),Z2383,Z3352⟩,⟨Z959,Z1729,Z2593,Z3767⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4036,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u21 Z1144 21),(R u37 Z1961 37),(R u120 Z2907 120)⟩,⟨⟨Z505,Z4140,Z505,Z505⟩,Z1339,Z2170,(R u126 Z3193 126)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1584,(R u79 Z2417 79),Z3495⟩,⟨Z990,Z1782,Z2642,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3917,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1038,(R (R u100 Z1865 100) u108 108),Z2700⟩,⟨⟨(R u79 Z331 79),Z4064,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1205 u56 56),(R u100 Z2042 100),(R u121 Z2935 121)⟩,⟨(R u79 Z556 79),(R u21 Z1452 21),(R u37 Z2290 37),Z3257⟩,⟨Z899,(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2482 u108 108),Z3603⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1065 85),(R u101 Z1890 101),(R u120 Z2795 120)⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,(R u120 Z1228 120),Z2064,(R u121 Z2982 121)⟩,⟨(R u14 Z672 14),(R u14 Z1503 14),(R u14 Z2342 14),(R u120 Z3310 120)⟩,⟨Z930,(R Z1657 u92 92),(R (R Z2563 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4020,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),(R u101 Z1932 101),Z2850⟩,⟨⟨Z469,Z4119,Z469,Z469⟩,Z1305,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3040 121)⟩,⟨(R u79 Z773 79),Z1554,Z2390,Z3412⟩,⟨Z969,(R Z1735 u36 36),Z2606,Z3811⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4041,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R u120 Z2911 120)⟩,⟨⟨Z532,Z4147,Z532,Z532⟩,Z1353,(R (R Z2193 u44 44) u171 171),(R u126 Z3205 126)⟩,⟨(R u76 Z821 76),Z1588,(R u79 Z2424 79),Z3501⟩,⟨Z996,(R u100 Z1796 100),Z2646,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3984,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1044 21),(R (R u100 Z1869 100) u108 108),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z344 79),Z4069,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u120 Z1215 120),Z2046,(R u121 Z2939 121)⟩,⟨(R u76 Z602 76),(R u21 Z1462 21),(R u101 Z2310 101),Z3261⟩,⟨Z904,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2487 u108 108),Z3612⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4002,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),Z2806⟩,⟨⟨(R u1 Z420 1),Z4090,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1242 57),(R u57 Z2076 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u14 Z681 14),(R u14 Z1514 14),(R u126 Z2358 126),Z3321⟩,⟨Z941,(R u37 (R u1 Z1672 1) 37),Z2583,Z3670⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4025,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨⟨Z479,Z4126,Z479,Z479⟩,(R (R Z1313 u58 58) u154 154),Z2161,(R u57 Z3118 57)⟩,⟨Z777,Z1562,(R Z2408 u15 15),Z3428⟩,⟨Z979,(R u100 Z1752 100),(R Z2615 u179 179),Z3820⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4045,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨⟨(R u76 Z541 76),Z4160,(R u76 Z541 76),(R u76 Z541 76)⟩,(R (R Z1363 u28 28) u155 155),Z2214,(R u126 Z3209 126)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1595 79),(R u79 Z2428 79),Z3517⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1800 100),(R u60 Z2656 60),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3905,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1021,Z1817,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4054,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,Z1187,(R u101 Z2000 101),(R u57 Z2928 57)⟩,⟨(R u76 Z546 76),(R Z1388 u92 92),(R Z2221 u108 108),Z3227⟩,⟨(R u85 (R u65 Z873 65) 85),Z1601,Z2444,Z3525⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1052 21),(R u37 Z1878 37),Z2753⟩,⟨⟨(R Z375 u136 136),Z4074,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1220,(R u120 Z2051 120),(R u121 Z2944 121)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u85 Z1481 85),(R u101 Z2322 101),(R u126 Z3294 126)⟩,⟨Z922,Z1642,Z2537,Z3641⟩⟩,⟨⟨⟨Z87,Z4007,Z87,Z87⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1265 121),(R u121 Z2102 121),(R u57 Z3013 57)⟩,⟨(R u14 Z690 14),(R u126 Z1533 126),(R u126 Z2372 126),Z3327⟩,⟨Z954,(R u101 (R u65 Z1703 65) 101),Z2590,Z3754⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,(R u21 Z1133 21),Z1958,(R u120 Z2904 120)⟩,⟨⟨(R u76 Z499 76),Z4134,(R u76 Z499 76),(R u76 Z499 76)⟩,(R Z1336 u92 92),(R Z2167 u108 108),(R u121 Z3143 121)⟩,⟨(R (R Z802 u12 12) u15 15),Z1580,Z2414,Z3488⟩,⟨Z985,Z1758,Z2627,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3910,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1031,(R u100 Z1854 100),(R u120 Z2686 120)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4058,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1194,Z2026,(R u121 Z2932 121)⟩,⟨(R u79 Z551 79),(R Z1392 u92 92),(R u37 Z2281 37),(R (R Z3234 u64 64) u191 191)⟩,⟨Z896,Z1614,(R (R Z2459 u64 64) u176 176),Z3557⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3995,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1061 85),(R u37 Z1885 37),(R u120 Z2792 120)⟩,⟨⟨Z402,Z4083,Z402,Z402⟩,(R u120 Z1224 120),(R u100 Z2055 100),(R u126 (R u121 Z2979 121) 126)⟩,⟨(R u79 Z657 79),Z1496,(R u14 Z2333 14),(R u126 (R u120 Z3304 120) 126)⟩,⟨Z926,(R Z1654 u92 92),Z2557,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4017,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u37 Z1911 37),(R u120 Z2841 120)⟩,⟨⟨Z459,Z4116,Z459,Z459⟩,(R u121 Z1277 121),Z2117,(R u121 Z3037 121)⟩,⟨(R u79 Z767 79),(R u126 Z1544 126),Z2385,Z3359⟩,⟨Z962,Z1730,Z2594,Z3773⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4037,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1145 21),(R u37 Z1969 37),(R u120 Z2908 120)⟩,⟨⟨(R Z510 u78 78),Z4141,(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1340 u92 92),Z2188,(R u126 Z3198 126)⟩,⟨(R u79 Z811 79),(R u79 Z1585 79),(R u79 Z2418 79),Z3496⟩,⟨Z992,Z1785,Z2643,Z3867⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3981,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1039 u92 92),(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z334 79),Z4065,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1206 u56 56),(R u120 (R u100 Z2043 100) 120),(R u121 Z2936 121)⟩,⟨(R u79 Z557 79),(R u21 Z1456 21),(R u37 Z2296 37),Z3258⟩,⟨Z901,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2483 u108 108),Z3606⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3999,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1068 85),(R u101 Z1892 101),(R u126 Z2796 126)⟩,⟨⟨Z406,Z4087,Z406,Z406⟩,Z1229,(R u57 Z2067 57),Z2999⟩,⟨(R u14 Z674 14),(R u14 Z1506 14),(R u14 Z2344 14),Z3317⟩,⟨Z932,(R Z1658 u92 92),(R (R Z2565 u58 58) u178 178),Z3663⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4021,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),(R u101 Z1933 101),Z2858⟩,⟨⟨(R u14 Z476 14),Z4123,(R u14 Z476 14),(R u14 Z476 14)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3041 121)⟩,⟨(R u79 Z774 79),Z1557,Z2394,Z3424⟩,⟨Z970,(R u100 Z1749 100),Z2607,Z3813⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4042,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u57 Z2919 57)⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4148,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1355,(R (R Z2194 u44 44) u171 171),(R u126 Z3206 126)⟩,⟨(R u76 Z822 76),(R u79 Z1589 79),Z2425,Z3503⟩,⟨Z1002,(R u100 Z1797 100),Z2647,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3985,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1045 21),(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z346 79),Z4070,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1216,(R u120 Z2047 120),(R u121 Z2940 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R u21 Z1467 21),(R u101 Z2311 101),Z3262⟩,⟨Z906,Z1634,Z2488,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4003,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,(R u101 Z1898 101),Z2823⟩,⟨⟨(R Z429 u137 137),Z4091,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1245 57),(R u57 Z2080 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u14 Z683 14),(R u14 Z1517 14),(R u126 Z2361 126),Z3322⟩,⟨Z943,(R u37 (R u1 Z1677 1) 37),Z2586,Z3689⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4026,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u120 Z2892 120)⟩,⟨⟨(R Z483 u12 12),Z4127,(R Z483 u12 12),(R Z483 u12 12)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2163,(R Z3129 u62 62)⟩,⟨(R u14 Z791 14),Z1566,Z2409,Z3430⟩,⟨Z980,(R u100 Z1753 100),(R Z2616 u179 179),Z3821⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4049,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨⟨(R u76 Z542 76),Z4161,(R u76 Z542 76),(R u76 Z542 76)⟩,(R (R Z1364 u28 28) u155 155),(R Z2217 u108 108),(R u126 Z3210 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1596 79),Z2429,Z3519⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1801 100),(R u60 Z2662 60),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
