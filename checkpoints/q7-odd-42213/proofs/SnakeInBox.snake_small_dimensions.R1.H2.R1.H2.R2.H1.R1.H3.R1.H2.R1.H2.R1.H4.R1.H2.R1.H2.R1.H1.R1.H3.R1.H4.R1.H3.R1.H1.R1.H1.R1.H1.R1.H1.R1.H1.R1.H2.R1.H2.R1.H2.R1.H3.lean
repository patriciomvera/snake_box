import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 123709085524113) (lf 3424553)) (node (lf 110512261111943) (lf 132503030833321) (lf 1153045214564909264) (lf 3211615)) (node (lf 47832447000599) (lf 8523341855) (lf 7315693613) (lf 126453501706256)) (node (lf 417827) (lf 1477224663142154248) (lf 16712016057) (lf 13422362659))) (node (node (node (lf 4630683653) (lf 131954818023496) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 1540278906820018198) (lf 3359031)) (node (lf 95118293082253) (lf 1387137825643986964) (lf 1603340847750348836) (lf 3457383)) (node (lf 963870386017198226) (lf 565315) (lf 69826438291503) (lf 15033630744)) (node (lf 95119098552453) (lf 1794255) (lf 141304358887615) (lf 17046986878))) (node (node (node (lf 4764852231) (lf 2031840) (lf 4764852231) (lf 4764852231)) (lf 4228259887) (lf 136903762043033) (lf 3162439)) (node (lf 7674638256168252833928) (lf 104465954168982) (lf 1071984270166769830) (lf 3539315)) (node (lf 119307280490633) (lf 918844288368394372) (lf 1974385) (lf 14362574934)) (node (lf 56628540137479) (lf 7449731143) (lf 3195139) (lf 12080144436))) (node (node (node (lf 22541666164743) (lf 2031851) (lf 22541666164743) (lf 22541666164743)) (lf 3288719401) (lf 1576329145188204574) (lf 3359055)) (node (lf 99516071190675) (lf 12819341499) (lf 128108474212521) (lf 3473791)) (node (lf 119857237680274) (lf 127008023060679) (lf 9445818464106941382832) (lf 14362001438)) (node (lf 26940786663433) (lf 44535523123217) (lf 3375385) (lf 15033876534)))) (node (node (node (node (lf 1597573) (lf 16107044931) (lf 1597573) (lf 1597573)) (lf 8560118009301034107016) (lf 8855446076609906966672) (lf 3162411)) (node (lf 110511187370117) (lf 1080961229026328744) (lf 9445746397715736690848) (lf 3228003)) (node (lf 47832447049751) (lf 69823216672799) (lf 132507057627309) (lf 139647641436176)) (node (lf 1351717) (lf 119310502125705) (lf 1040507) (lf 1835043))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 119311441649815) (lf 3506487)) (node (lf 112711552966797) (lf 1499191) (lf 1612349146651181126) (lf 3309933)) (node (lf 1261021641035644936) (lf 1614019) (lf 110621361578709332567638062) (lf 15771828248)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 140754603065534) (lf 13087604776))) (node (node (node (lf 9597689991) (lf 15772450916) (lf 9597689991) (lf 9597689991)) (lf 7449600047) (lf 136903761928345) (lf 3342663)) (node (lf 10403111059) (lf 101717107974297) (lf 128108608659657) (lf 3219847)) (node (lf 119309428007049) (lf 47834058006599) (lf 1657386792662171728) (lf 1278059)) (node (lf 100617059377319) (lf 100949364644900102929432590) (lf 3326211) (lf 15033860148))) (node (node (node (lf 22541666164741) (lf 139654083887216) (lf 22541666164741) (lf 22541666164741)) (lf 3288703017) (lf 140202833862871) (lf 3375445)) (node (lf 99516071190661) (lf 103916399665309) (lf 136904835670185) (lf 10470162448)) (node (lf 6936696433977169445004) (lf 127008023044231) (lf 1007667) (lf 876574)) (node (lf 1333091880732508168) (lf 1513254010252492816) (lf 3490073) (lf 15772074038)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 1433773) (lf 680005) (lf 3440943)) (node (lf 110512261177481) (lf 3557187603) (lf 1876069) (lf 3391845)) (node (lf 118207768879251) (lf 139650796044462) (lf 1957999) (lf 10939990040)) (node (lf 55528894308389) (lf 8560262138234951729288) (lf 25502367852) (lf 15435874339))) (node (node (node (lf 11074183301) (lf 131955757547606) (lf 11074183301) (lf 11074183301)) (lf 15906250925) (lf 122060287959190) (lf 3408193)) (node (lf 1187857) (lf 1396149973036613654) (lf 1612349146650951718) (lf 3408241)) (node (lf 153933305790472) (lf 4899512325) (lf 132507192058031) (lf 1277982)) (node (lf 8412526040113556504708) (lf 15906480325) (lf 141304358969585) (lf 125355600674856))) (node (node (node (lf 10134610055) (lf 15435915366) (lf 10134610055) (lf 10134610055)) (lf 11879702671) (lf 14967070875) (lf 3457353)) (node (lf 1677893651) (lf 136901614297241) (lf 132506789404841) (lf 3441021)) (node (lf 7969822186296669536392) (lf 56629748359175) (lf 132507192074449) (lf 286750)) (node (lf 127004935774343) (lf 14027448463) (lf 3514795) (lf 15772057652))) (node (node (lf 40134926016521) (lf 7583703081) (lf 1008928926708973774) (lf 3490133)) (node (lf 17044108140563) (lf 4228341815) (lf 909419) (lf 98965710602256)) (node (lf 846764701413179532) (lf 8486466157489704943750) (lf 1666398938913718322) (lf 17046683678)) (node (lf 128104447402149) (lf 132506252353743) (lf 3227941) (lf 13422362691)))) (node (node (node (node (lf 1409359877) (lf 125357748158536) (lf 1409359877) (lf 1409359877)) (lf 1433763) (lf 1761367) (lf 3424565)) (node (lf 7379454317793767399558) (lf 29140480991253) (lf 1603340847750594628) (lf 3539301)) (node (lf 118209782145171) (lf 21475344432) (lf 69826572574799) (lf 10201096216)) (node (lf 55528894275589) (lf 1695949) (lf 1720444884831944766) (lf 16107462768))) (node (node (node (lf 1105927) (lf 15436873830) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 136904298930391) (lf 3522881)) (node (lf 7674566190327676371080) (lf 101717107859607) (lf 130857454854342) (lf 3539313)) (node (lf 101715631349911) (lf 125907840344261) (lf 140203773452463) (lf 12215091254)) (node (lf 30239321546759) (lf 5436465223) (lf 141304291852528) (lf 131952670539816))) (node (node (node (lf 13356032135) (lf 139653412798566) (lf 13356032135) (lf 13356032135)) (lf 16040452263) (lf 52232641437727) (lf 3195211)) (node (lf 3556974613) (lf 136901614182553) (lf 136905372803301) (lf 3359103)) (node (lf 102814874558611) (lf 98530627489893313900199942) (lf 9445818464107210014928) (lf 12214255646)) (node (lf 8486322024707295297670) (lf 14966972559) (lf 3178765) (lf 12214362166))) (node (node (lf 92918464454791) (lf 97318524493969) (lf 141302345490641) (lf 3424599)) (node (lf 30238650343447) (lf 4228309023) (lf 1958123) (lf 109960827043856)) (node (lf 123705863938193) (lf 1477224663142154308) (lf 17249018089) (lf 12080930868)) (node (lf 101716168335497) (lf 132506252353741) (lf 3309863) (lf 1835075))))) (node (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 8560081976655523119240) (lf 132505178546321) (lf 3457321)) (node (lf 84122371432581) (lf 132503030833297) (lf 1013431976446263456) (lf 3244383)) (node (lf 47830836371475) (lf 34638576148511) (lf 13429734148749317144620) (lf 15771762704)) (node (lf 811043) (lf 1477224663142137864) (lf 16711884985) (lf 13423108168))) (node (node (node (lf 4630814725) (lf 16644636744) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 1540282755446259734) (lf 3408183)) (node (lf 112710479126669) (lf 169328347742228) (lf 15638241477) (lf 3506535)) (node (lf 963870386017198214) (lf 581699) (lf 61029808201775) (lf 125354526933016)) (node (lf 125905692598437) (lf 1925327) (lf 141304358756543) (lf 98967321215016))) (node (node (node (lf 2617434119) (lf 17047486590) (lf 2617434119) (lf 2617434119)) (lf 7449485359) (lf 136904298930377) (lf 3211591)) (node (lf 1204243) (lf 101167352037526) (lf 130857387475110) (lf 3252619)) (node (lf 119309428007061) (lf 1026930679425286276) (lf 62129856946257) (lf 1835164)) (node (lf 88858040197222780681601030) (lf 5302181903) (lf 3227907) (lf 13087703092))) (node (node (node (lf 40133852209159) (lf 17046683755) (lf 40133852209159) (lf 40133852209159)) (lf 62125695688745) (lf 123710025195735) (lf 3457359)) (node (lf 99516339626131) (lf 12685107355) (lf 136905372803273) (lf 3506559)) (node (lf 119859250946194) (lf 118210990497927) (lf 9445818463007429755056) (lf 1835038)) (node (lf 10920688686960707141640) (lf 62127843434513) (lf 3408153) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 16107724912) (lf 1204359) (lf 1204359)) (lf 385069) (lf 712787) (lf 3244331)) (node (lf 110512261111941) (lf 1080961229026328720) (lf 1153045214162190496) (lf 3309923)) (node (lf 47832446984199) (lf 140200551866551) (lf 130307497500845) (lf 10470227992)) (node (lf 29140078370853) (lf 128106595147913) (lf 1007675) (lf 1835171))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 122609976533143) (lf 3522871)) (node (lf 43432789811215) (lf 1396149973036711974) (lf 1612349146651181094) (lf 3211631)) (node (lf 1261021641035644936) (lf 1630403) (lf 110621361574202983892762670) (lf 131951596797976)) (node (lf 125905692565637) (lf 14027432133) (lf 140754602934462) (lf 109962437656616))) (node (node (node (lf 10134560903) (lf 131956697071716) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122137102) (lf 1008925627905540248) (lf 3375433)) (node (lf 84672462880915) (lf 136901614297269) (lf 128108608659625) (lf 3375485)) (node (lf 6789122479188201341064) (lf 56630151028807) (lf 1657386792662171696) (lf 16107405424)) (node (lf 127005338443943) (lf 14027448519) (lf 3350935) (lf 125356405981236))) (node (node (node (lf 40133852209157) (lf 17047683198) (lf 40133852209157) (lf 40133852209157)) (lf 3288702993) (lf 140202833862863) (lf 3391829)) (node (lf 99516339626117) (lf 103915996946589) (lf 8855486620552901755048) (lf 9663922192)) (node (lf 720662262378037388) (lf 8486466157489772093634) (lf 811091) (lf 1925150)) (node (lf 1333091880732491784) (lf 1513271052884099088) (lf 3522841) (lf 131953610063926)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 1417379) (lf 679957) (lf 3178801)) (node (lf 110512261243017) (lf 3959873587) (lf 59930162520101) (lf 3424613)) (node (lf 100615582834823) (lf 21475344432) (lf 69826572574823) (lf 92369177608216)) (node (lf 55528088969221) (lf 8560262142083443769480) (lf 2089087) (lf 15436374118))) (node (node (node (lf 13221666949) (lf 16644751446) (lf 13221666949) (lf 13221666949)) (lf 12684992677) (lf 118761685827734) (lf 3440961)) (node (lf 10035389073414974177288) (lf 11437260579116744491030) (lf 131407277777095) (lf 3441009)) (node (lf 153933305774088) (lf 55530236715013) (lf 140203907735759) (lf 1335452)) (node (lf 1368103) (lf 13758931085) (lf 141304358969569) (lf 126455112319016))) (node (node (node (lf 11208351879) (lf 15772467302) (lf 11208351879) (lf 11208351879)) (lf 16040468655) (lf 14899962010) (lf 3490121)) (node (lf 3556941843) (lf 101716973658265) (lf 136904835915977) (lf 3473789)) (node (lf 7969822190145161576584) (lf 56630687948871) (lf 141303419363537) (lf 1335326)) (node (lf 127005875298439) (lf 14966972615) (lf 3547567) (lf 131953475846196))) (node (node (lf 40134926082057) (lf 62125695639569) (lf 1144036915530088654) (lf 3539285)) (node (lf 30238247673875) (lf 4228341791) (lf 876643) (lf 100065222246416)) (node (lf 10551960982613777399830) (lf 1646665) (lf 2040037) (lf 11274616867)) (node (lf 101716705222823) (lf 123709085573265) (lf 3309861) (lf 13423370312)))) (node (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 52232641372183) (lf 3473717)) (node (lf 7379454317793767399556) (lf 169328347856932) (lf 1603340847750594596) (lf 3359079)) (node (lf 118209782145159) (lf 21475344432) (lf 69826572574767) (lf 13087473688)) (node (lf 88253503491431971867082756) (lf 1679555) (lf 1720444884026638398) (lf 2031651))) (node (node (node (lf 1543577607) (lf 1835115) (lf 1543577607) (lf 1543577607)) (lf 15906218125) (lf 123709622509721) (lf 3547567)) (node (lf 7674638247921714299016) (lf 105015642742935) (lf 130857454854310) (lf 3359091)) (node (lf 119307280507017) (lf 112713432342661) (lf 8855513644349823500462) (lf 1278019)) (node (lf 56628540153895) (lf 6376005711) (lf 141304291786976) (lf 16644374568))) (node (node (node (lf 7305658333200028598407) (lf 16107044971) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 69825364418591) (lf 3244363)) (node (lf 3556941829) (lf 833265998702641304) (lf 132506789388489) (lf 3383707)) (node (lf 120407060603027) (lf 98531217785703672605851654) (lf 9445818464107210014896) (lf 548894)) (node (lf 1384489) (lf 16040714383) (lf 3457297) (lf 13087719478))) (node (node (lf 110510650499207) (lf 132503030849705) (lf 141302345490593) (lf 3473751)) (node (lf 47830836387863) (lf 8523341879) (lf 1941613) (lf 117657408552976)) (node (lf 123705863905425) (lf 12101424440460528091144) (lf 17249018073) (lf 12214255651)) (node (lf 128104447402121) (lf 123709085556881) (lf 3326247) (lf 1835203))))) (node (node (node (node (node (lf 1204357) (lf 1925187) (lf 1204357) (lf 1204357)) (lf 8560118005452542083208) (lf 132506252353681) (lf 3506473)) (node (lf 92918464454789) (lf 132503030800529) (lf 1153045214564909216) (lf 3318163)) (node (lf 47832446984211) (lf 69823216705591) (lf 132507057823949) (lf 131951059927056)) (node (lf 1351843) (lf 114912455614661) (lf 141303956185273) (lf 14362001443))) (node (node (node (lf 9463472261) (lf 139651399532616) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 12617996332616565440534) (lf 3424567)) (node (lf 95118293049477) (lf 12416622757) (lf 1062977070777794724) (lf 3539303)) (node (lf 963870385950048390) (lf 680003) (lf 69826438094895) (lf 126454038577176)) (node (lf 99517145063557) (lf 1794243) (lf 140203773386943) (lf 100066832859176))) (node (node (node (lf 4764917767) (lf 126459138850916) (lf 4764917767) (lf 4764917767)) (lf 4228243495) (lf 123709622395033) (lf 3227975)) (node (lf 1543675923) (lf 104465886920854) (lf 132506789404901) (lf 3449251)) (node (lf 101715631349897) (lf 1026932878448541828) (lf 62129856946225) (lf 15302099044)) (node (lf 88859811084653856798556166) (lf 7449862223) (lf 3252619) (lf 109963242962996))) (node (node (node (lf 40134925950983) (lf 17047576702) (lf 40134925950983) (lf 40134925950983)) (lf 3288719377) (lf 140202833862875) (lf 3178833)) (node (lf 86321931657349) (lf 12819325083) (lf 136905372803241) (lf 3539327)) (node (lf 88521223397525) (lf 127007083520135) (lf 1007715) (lf 15301640222)) (node (lf 1333091880732508196) (lf 62127843385361) (lf 3424537) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 2031683) (lf 1335431) (lf 1335431)) (lf 483373) (lf 679955) (lf 3309867)) (node (lf 92919001391241) (lf 3691421747) (lf 6913040483) (lf 3342691)) (node (lf 84022336846697872777953286) (lf 140200551833775) (lf 1080994218401956012) (lf 10200793112)) (node (lf 55528357437477) (lf 8560262142083443769540) (lf 8523833403) (lf 15301640227))) (node (node (node (lf 10000375941) (lf 14362173526) (lf 10000375941) (lf 10000375941)) (lf 11879686309) (lf 122060287959238) (lf 3350935)) (node (lf 43433863667727) (lf 1396149973036711958) (lf 13208364209366475784230) (lf 3309935)) (node (lf 153933305790484) (lf 1613893) (lf 140203907735783) (lf 16644243480)) (node (lf 6641602578041397330052) (lf 15906513101) (lf 1153061708313116862) (lf 117659019165736))) (node (node (node (lf 11208302727) (lf 16644866148) (lf 11208302727) (lf 11208302727)) (lf 11879702695) (lf 1117015867454570648) (lf 3408201)) (node (lf 1220629) (lf 101717107875993) (lf 136905372803303) (lf 3391869)) (node (lf 7969714099905612644488) (lf 56630687899719) (lf 1657386792661942320) (lf 2031772)) (node (lf 100616656707719) (lf 14966989007) (lf 3416479) (lf 126455917625396))) (node (node (lf 22541666230281) (lf 7583703085) (lf 140202699612375) (lf 3424597)) (node (lf 810733704834072708) (lf 103916332548268) (lf 9150666052579047833768) (lf 10939924496)) (node (lf 846764701413228692) (lf 7896134315035445444742) (lf 811059) (lf 16107044894)) (node (lf 97318121824421) (lf 123709085573321) (lf 3522847) (lf 16644489270)))) (node (node (node (node (lf 873787397950718084) (lf 117661166649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532077) (lf 565269) (lf 3375413)) (node (lf 6198790635083801870468) (lf 3691405331) (lf 55531981545509) (lf 3457381)) (node (lf 118207768879239) (lf 21475344432) (lf 62129856897103) (lf 98966247473176)) (node (lf 29140078338053) (lf 8560262142083443753096) (lf 1720444884832075870) (lf 1335403))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 11611185293) (lf 122060220711062) (lf 3473729)) (node (lf 97317584773257) (lf 105015777091751) (lf 128108608413863) (lf 3457393)) (node (lf 101715094462613) (lf 6778560517) (lf 140203907735727) (lf 11275567144)) (node (lf 30239724216359) (lf 15906480269) (lf 141304358904033) (lf 11275165736))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 12819226791) (lf 1826911) (lf 3539273)) (node (lf 29138736029701) (lf 136901614280873) (lf 136904835915945) (lf 3506557)) (node (lf 7969822190145161560200) (lf 47834057990151) (lf 141303419363505) (lf 11274616862)) (node (lf 6715398561535624495238) (lf 16040714439) (lf 3383707) (lf 16644472884))) (node (node (lf 79790579942186610048679940) (lf 7583703057) (lf 123710025179345) (lf 3359063)) (node (lf 47830433718291) (lf 8523341883) (lf 1007723) (lf 9664225296)) (node (lf 88521223381137) (lf 40136939708425) (lf 2039989) (lf 11275624488)) (node (lf 97318121824393) (lf 123709085556937) (lf 3211559) (lf 14362001475)))) (node (node (node (node (lf 4630585349) (lf 13422649416) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 1540282755446358086) (lf 3506485)) (node (lf 147337511018500) (lf 169328347856916) (lf 1603336999258325028) (lf 3408231)) (node (lf 819738705199775878) (lf 2621488) (lf 62129856700463) (lf 109961363914776)) (node (lf 88255274378863047984037892) (lf 1794253) (lf 14093884496544365527102) (lf 2031779))) (node (node (node (lf 2617319431) (lf 1925344) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 136903762043081) (lf 3178821)) (node (lf 7674638256168252850316) (lf 855785096552431766) (lf 1071984270166769830) (lf 3391859)) (node (lf 101715631349909) (lf 125907571875973) (lf 9372026984762365821102) (lf 1597596)) (node (lf 56627600613383) (lf 7449747535) (lf 3162371) (lf 139649252048936))) (node (node (node (lf 1122313) (lf 16108052592) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 69825364353055) (lf 3293515)) (node (lf 10182836929063844724740) (lf 1116994424628740264) (lf 132506789388457) (lf 3408255)) (node (lf 120409073885339) (lf 118211393167559) (lf 8892402629997261095088) (lf 1597470)) (node (lf 26940786663461) (lf 1712209) (lf 3178773) (lf 109963377180726))) (node (node (lf 92919001325703) (lf 132503030849681) (lf 141302345441489) (lf 3490135)) (node (lf 30238247673863) (lf 4228243487) (lf 7584194661) (lf 15033565200)) (node (lf 303139) (lf 12101424440460528091144) (lf 17249018041) (lf 12215148598)) (node (lf 101716705222793) (lf 132505178579089) (lf 3375401) (lf 15301640259))))) (node (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 3522857)) (node (lf 92919001325701) (lf 797232803100295312) (lf 1153045214564843680) (lf 3514795)) (node (lf 47830836371463) (lf 69823216672815) (lf 132507057823917) (lf 16644177936)) (node (lf 1368227) (lf 119311039013063) (lf 1153058409375531192) (lf 14362632278))) (node (node (node (lf 10000343173) (lf 15034138710) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 122610110881991) (lf 3473719)) (node (lf 112710479093893) (lf 846777897163456660) (lf 1892455) (lf 3244397)) (node (lf 1253401) (lf 811075) (lf 110620845065368920025317422) (lf 10201423896)) (node (lf 125905424130181) (lf 1925339) (lf 140754603065566) (lf 11274838056))) (node (node (node (lf 4765048839) (lf 15301697636) (lf 4765048839) (lf 4765048839)) (lf 7449468967) (lf 136904298930329) (lf 3293511)) (node (lf 10134659219) (lf 101717107974313) (lf 136904835916005) (lf 3187075)) (node (lf 119309428072601) (lf 1630279) (lf 62129722499121) (lf 15436316774)) (node (lf 88859811120685952352403462) (lf 7449731087) (lf 3293443) (lf 117659824472116))) (node (node (node (lf 13745036271621) (lf 16644964464) (lf 13745036271621) (lf 13745036271621)) (lf 7583703087) (lf 123710025162959) (lf 3293521)) (node (lf 99516339658901) (lf 104466222637210) (lf 132506789159081) (lf 83572547584016)) (node (lf 88521223397517) (lf 127008023109831) (lf 1007699) (lf 15435874334)) (node (lf 1333088032240467976) (lf 1513271052884099144) (lf 3473689) (lf 12214689846)))) (node (node (node (node (lf 1597575) (lf 2031811) (lf 1597575) (lf 1597575)) (lf 10994736881380318609442) (lf 5839151123) (lf 3326251)) (node (lf 110511187435657) (lf 3959857203) (lf 106993846205060452603936802) (lf 3375461)) (node (lf 100615582834835) (lf 105015844192430) (lf 1067481769849749676) (lf 10200834072)) (node (lf 29139809902597) (lf 8560226109437932765320) (lf 1007725) (lf 15302156388))) (node (node (node (lf 13221601413) (lf 15772336214) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 999917878962077846) (lf 3375425)) (node (lf 113261375774854) (lf 1396146124410372118) (lf 1612345298024710182) (lf 3375473)) (node (lf 1261021641035644936) (lf 6778593349) (lf 132507192058063) (lf 139648178307096)) (node (lf 8412526040113757855906) (lf 14027432077) (lf 140203706269886) (lf 15033761832))) (node (node (node (lf 13355786375) (lf 139653278580836) (lf 13355786375) (lf 13355786375)) (lf 12819243183) (lf 1117012018962432152) (lf 3424585)) (node (lf 29138736029715) (lf 136901614297257) (lf 132506789404873) (lf 3416479)) (node (lf 7969822190145161576596) (lf 47833655336967) (lf 1657386792527724592) (lf 17046929534)) (node (lf 127005875314855) (lf 16040730831) (lf 3449251) (lf 12080472116))) (node (node (lf 40133852274697) (lf 3288670225) (lf 140202699579599) (lf 3473749)) (node (lf 1237015) (lf 1564735) (lf 893035) (lf 92368640737296)) (node (lf 846763051944411276) (lf 8486430125394151096454) (lf 679987) (lf 2031646)) (node (lf 92919941079177) (lf 132505178595529) (lf 3178789) (lf 139650191573046)))) (node (node (node (node (lf 1089541) (lf 15034024008) (lf 1089541) (lf 1089541)) (lf 1925293) (lf 186922480205844) (lf 3391797)) (node (lf 7379454313395251101828) (lf 1482805) (lf 59930162274341) (lf 3506533)) (node (lf 118209782161559) (lf 2621502) (lf 62129856897071) (lf 100065759117336)) (node (lf 55528894341157) (lf 181426532761666) (lf 1720444884832075838) (lf 16107044899))) (node (node (node (lf 7231862348606289805445) (lf 15302656100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906218149) (lf 123709622509769) (lf 3506497)) (node (lf 6493974569610265067656) (lf 105015777091735) (lf 131407143297191) (lf 3482023)) (node (lf 119307280507029) (lf 11953940559313576148996) (lf 140203773452495) (lf 12080873524)) (node (lf 56628003282983) (lf 1062963875027648652) (lf 141303956250849) (lf 15771959336))) (node (node (node (lf 13355901063) (lf 16644882534) (lf 13355901063) (lf 13355901063)) (lf 11745419407) (lf 69825364418639) (lf 3162443)) (node (lf 1677893637) (lf 136901614280857) (lf 128108608430249) (lf 3539325)) (node (lf 1269787) (lf 56630687883271) (lf 141303419314353) (lf 12080021534)) (node (lf 8486285992611741450374) (lf 16040845519) (lf 3211529) (lf 139650057355316))) (node (node (lf 84122371432583) (lf 91882494582086001678942224) (lf 141302345490649) (lf 3408215)) (node (lf 17044108140551) (lf 4228309039) (lf 1941739) (lf 13087408144)) (node (lf 123705863938201) (lf 44535120437257) (lf 1876149) (lf 12080021539)) (node (lf 128104984289447) (lf 132505178579145) (lf 3227943) (lf 14362894422)))) (node (node (node (node (lf 2483200005) (lf 15772221512) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 1540282755446358038) (lf 3522869)) (node (lf 86321394720901) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 3424615)) (node (lf 963853893275631750) (lf 1597507) (lf 69826438291535) (lf 117657945423896)) (node (lf 99517413531813) (lf 1695939) (lf 141304358887647) (lf 17046683683))) (node (node (node (lf 4764803079) (lf 16107962480) (lf 4764803079) (lf 4764803079)) (lf 3288719399) (lf 119311441666201) (lf 3227973)) (node (lf 7674638256168252850312) (lf 104465954168998) (lf 127558852591782) (lf 3506547)) (node (lf 101715094446217) (lf 1026932878649893058) (lf 9372022478413690945710) (lf 13423050824)) (node (lf 56628540203047) (lf 6375989319) (lf 3187075) (lf 100067638165556))) (node (node (node (lf 13745036271623) (lf 2031723) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 1576312102153994270) (lf 3342667)) (node (lf 86321931657363) (lf 1116994424494424216) (lf 136904835899561) (lf 3441023)) (node (lf 102265051635858) (lf 127007486189767) (lf 9445818464107209818288) (lf 13422362654)) (node (lf 22542605918217) (lf 62127843434569) (lf 3211543) (lf 117659958689846))) (node (node (lf 110511187370119) (lf 97318390276241) (lf 141302345441441) (lf 3539287)) (node (lf 47830433718279) (lf 8523341871) (lf 7584194605) (lf 125353990062096)) (node (lf 319523) (lf 1477220814650114056) (lf 16712016089) (lf 1335363)) (node (lf 6789194545579406164104) (lf 132506252353737) (lf 3408169) (lf 15302418532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1072436c2f9062d 0xbac153486f869a 0xa9a0d4c0eb0352 0x1662438c0eb034a) (w 0x21d618488738b12 0x5a243bc40b083d 0x1a420b4c233046a 0x8d635882338d9e)) (q (w 0x17842ea86750845 0x36414e46918262 0x10b243dc28d10f3 0x1b6c33a446f88de) (w 0x188243fc64b10fb 0x220e2f088818db6 0x364146812d055a 0x221e36786cc910b))) (q (q (w 0x4b2444c3b302dd 0x144c2cb488b8202 0x5c41718162911b 0x21f42f0488f82d6) (w 0x1bc098841f1123 0x16642b482ac9127 0x174436f8629112b 0x225e33c867d0b9e)) (q (w 0xea244cc56f083d 0xab244dc46b08ca 0x1b6244ec109051a 0x2286365889f8db6) (w 0x228e20581090841 0x42422d8897083d 0x221c35848a58816 0x22a624684a8914f)))) (q (q (q (w 0x22ae2248447102d 0x22ac42084451045 0x1c7422187209157 0x19a2456c8ab0e5a) (w 0x18c2457c6750db6 0x1b2432c48b18d9e 0x22be45784169167 0x1aee2ea86bb0ae1)) (q (w 0x22d616982d70f75 0x186245bc5b30b0d 0x1adc33d48b98d8a 0x220430a48bb8d42) (w 0x22fe2748586917b 0x23063b7875f0eaa 0x1852461c6cf0cd5 0x73c25f48c58baa))) (q (q (w 0x23264588616918f 0xd8421948cb8626 0x19b6362866c919b 0x233e20e85670b29) (w 0x234641284451085 0x22d43d182d90fa9 0x234e17d8598916b 0x18ba46ac2d5117d)) (q (w 0xffc1c948d78db6 0x236e36d86ca91b3 0x18ba086c5df0219 0x22e415145df9102) (w 0x161a46ec3130c66 0xb6439a48df89c6 0x188415548e18e9a 0x23961ff848a91c7))))) (q (q (q (q (w 0x1aba473c28d053d 0x23ae34d88e98db6 0x1972476c5df0635 0x83c1cb860d0d0a) (w 0x23c60e682c291df 0x208c479c5750f89 0xf0c1e388ce91eb 0xf1e1b180148787)) (q (w 0x183a467c19f054d 0x10ca307c20f0b96 0x15b424e48f786c6 0xe441d5839291f3) (w 0x23f6116822291f7 0x5247fc6cf0c2d 0x1fb2407c79d101e 0x1872480c2cd05b2))) (q (q (w 0x241633889038d0e 0xa34483c417053e 0x1a5435b866e9213 0x243624e84171217) (w 0x1b62487c30b0445 0x244618d88d791ae 0x19c2489c8c90639 0xcac1e349158d0e)) (q (w 0x245e0bb8762878f 0x24660c281870409 0x1a3c48dc6db0d35 0x105a48fc4af123b) (w 0x183410749218ade 0x23a647486d88c1b 0x74410349238b2e 0x249e1ea853e924b)))) (q (q (q (w 0xb0a494c3b10ab1 0x56c229492b839e 0x24be46b888c925b 0x24c608a81110029) (w 0x1d763a9875d0029 0x24ce3b081150222 0x24d60c382c30ef9 0x1fbc089810f0029)) (q (w 0x177c18b49379026 0x22e645c86d09273 0x1b14368493b853a 0x24fe12f831c927b) (w 0x1c5a4a0c05d0729 0x1efa165c7150596 0xb2e16582d105ae 0xaaa4a1c2f90629))) (q (q (w 0x18bc18b494585f6 0xbec49c82aa928f 0x252e45886cc9293 0x185c4a6c6cf0bfd) (w 0x9c414d81e5129f 0x9d418e49518322 0x2556072815492a7 0x255e30086c50c65)) (q (w 0x18ac21285d30cfd 0x256e0ed82da92b3 0x149c1cb88b30d55 0x19e636286788a4f) (w 0x257e20e895d8dbe 0x193a4b0c3010635 0x1b1431249638d8a 0xaac4b2c6df0c4b)))))) (q (q (q (q (q (w 0x193c1c049678b32 0x42438645cf8b9e 0x25ae03886e692d3 0x182c4b6c6c30b85) (w 0x1b14300496f8002 0x44b6865a8c03 0xa3414d496d872e 0x25ce361865a92e3)) (q (w 0x19324bac5650935 0x238a4bbc66b0d9e 0x15b415548e38baa 0x25ee14682aa92f3) (w 0x127212bc257015d 0x172c2e4497d8322 0x172e343867c8b93 0x6440f2497f8c52))) (q (q (w 0x260e17d897a9303 0x19f42e8862912f5 0x21ea4c2c2ef083a 0x261e31085d50c2a) (w 0x19c42e8861d10f5 0x2626205841c8ba3 0xa74464c8c9062d 0x16a24c6c28d1317)) (q (w 0x8c42ac498f856a 0x109c2d349918ac2 0x9c418d44278b0e 0x15644c8850e9327) (w 0x9340f981d4932b 0x26664a58590932f 0xa344a4499b863a 0x267e4bf82ae933b)))) (q (q (q (w 0x2686080828d0846 0x194a4d1c4ff0b21 0x269630286538d0e 0x17aa4d3c5450b21) (w 0x13f44cd45eb8ba6 0xcbc1bd49a984e2 0x26ae2b987ca86f7 0x170e2e285c30001)) (q (w 0x20a22e2c573109d 0x253433549ad8ae6 0x15841d6850e929b 0x1cc09949af8ab6) (w 0x206427e88209363 0x26d603681309367 0x3bc4dbc4550861 0x26ee039837e9373))) (q (q (w 0x26f63e2832f0f95 0x26fe3f1832f0fb9 0x181a4e0c25f0635 0x174c31546078ba6) (w 0x270e318831a8c57 0x239a4e2c32f1041 0x174c30f48e781b2 0x25be4b7820e8ba7)) (q (w 0x1262305c60b041d 0x196c1cb49c78aca 0xbac17482228cb7 0x1ad635b86b49393) (w 0xde24e5c4550b5d 0x3bc21849cd865e 0x274602e8132939f 0x274e30b86cf0bc5))))) (q (q (q (q (w 0x26024eac2330c99 0x194c1bc49d784e2 0x8cc2ff49d9865e 0x277645e894493b7) (w 0x19424efc0d9053d 0x27862f386518d6e 0x105a4f1c0d90e6d 0x15a4469497792ee)) (q (w 0x175431086d9128a 0x279604f81708bab 0xac24f3c6330635 0x15a42cc49e981f2) (w 0x27b6441813093d7 0x230c2f149ef8562 0x16fc2de800093e3 0x16fe18489e88b7b))) (q (q (w 0x179c4f9c6b70c05 0x27de448842093eb 0x27e620581011116 0xa344cfc99f0841) (w 0x174c4ef49fb8202 0x27fe4f8812c93fb 0x277e0be818113bd 0x18cc2f2c6c50bc9)) (q (w 0xac2501c12d1403 0x3e43b04a0585f2 0x61c4cb4a078202 0x282608087ea932f) (w 0x1d62458c8b10cd5 0xc043ac4a0b81f6 0xa72507c317141b 0x10822e6c5cd0c2e)))) (q (q (q (w 0x28040984a118ade 0xb0250ac31d1427 0x6440f34a178afa 0x286e05080bc9433) (w 0xa7250ec631062d 0x240e09685e91206 0x1d7a4f0c9e10261 0x1cc50c4a1f81f6)) (q (w 0x26ec4d28a189443 0x1b6c32549a580e6 0x1a1c34b84a09447 0x289e04180b8944b) (w 0x17f2514c27111d9 0xc244524a2b8db6 0x25ec17c8770914b 0x28be17c897a945b))) (q (q (w 0xa6a518c6cf0c46 0xc042cc4a339192 0x28de33c841c946b 0x22ce1cb88b30d01) (w 0xbb2513c09f144d 0x24c0aa4a3985c6 0x28f622482d91477 0xc7251fc2750631)) (q (w 0x9d43794a4184de 0x29164bf84209487 0x1adc3694a478566 0x275c2b486030b22) (w 0x10c2524c4fd12a2 0x23a42a54a4b822e 0x146c1318a4d8b2a 0x293e2c488d284c7))))))) (q (q (q (q (q (q (w 0x8444a889af10d1 0x7543de884f051a 0x265c2b987d70fde 0x161c2ba82d105b2) (w 0x6cc4218865088e 0xf4c1b64a51830e 0x161c21384490b4e 0xb640ea4a538656)) (q (w 0x16a412a8a5305a2 0x294602c818714a2 0x61c0ea82550b51 0x102c4fd4a5380b2) (w 0x1c8c41487e30f96 0x105c458831a93f7 0x1fac379840b04ea 0x22c420589849163))) (q (q (w 0x159c4cd48b185de 0x174427e8275082e 0x1c7c41887df0df6 0x27e43e345d19162) (w 0x27ec2e887150f7e 0x22f414e45d18ae6 0xc6c2ef82b09163 0x32c06685d0930b)) (q (w 0xcec1d980150176 0x226c1fa8395065a 0x85411082e5135e 0x48c18780af0ae6) (w 0xd1c0c381b30886 0xf4c1b684550b52 0x15d40e581f90b4e 0x12dc25a899714a6)))) (q (q (q (w 0x1f2205dc0590656 0x1c843f088271342 0x6cc2d384550176 0x2ee25b8575068e) (w 0x36415888830259 0x1d8c3f087c901f2 0x24ec2c8433b88d2 0x6cc19d85a68ba3)) (q (w 0x169a19dc5a905de 0xcec390888388d2 0x263c25b85750176 0x9c441f40bb896e) (w 0x88c0c8899111ba 0x61c0e7830b0f5e 0xcee41e825505de 0x36419d89a10fc1))) (q (q (w 0x22b441387c9106e 0xdb41b983870886 0x16a42d3845507a6 0x161c21385730aea) (w 0xcac1a381b30176 0x2ee25b84b500b2 0x185c36786231459 0x1f5a1c3c87b0677)) (q (w 0x1fbc1c384278aea 0x294405d81b30e5e 0x26921c3c4b5096e 0x110c4278825065e) (w 0x78a44dc5870ae6 0x265412f83b11282 0x78e1ff85610ab2 0x21a40f18a211049))))) (q (q (q (q (w 0x185c36785ff13ae 0x213c0c880d90546 0x226c43285730b06 0x73c3de85750fae) (w 0x2ec3978843070e 0x12d41a381b314a2 0x29242e240bb896e 0x16dc43481b30f7a)) (q (w 0xaba0f1c0bb1086 0xd8441a8101130e 0x73c3f7828d0366 0x159c20b438783c6) (w 0x1a1c36886710b22 0xcbc30c861d0d8a 0x213c27e80d910f6 0x1fbc1c388250ae6))) (q (q (w 0x16dc43481e3039e 0xcea0f1c0bb1086 0x102c4cf433b8366 0x21c0778931106a) (w 0x1d3c0bb8155029e 0xa3419d829d019a 0x29243de81cf0fde 0x111c2b9857d109e)) (q (w 0x61c0d981e30e5e 0x16dc434832b068e 0x78e21380bb1086 0x292419dc573106d) (w 0x20fc0d985750f92 0x2ec0f185b30b62 0x1adc2f38130870f 0x180e0f484278c06)))) (q (q (q (w 0xc7230bc0fb0ec5 0x28c436646199406 0x226e36d868e8d9b 0x15944bd84990c42) (w 0xcbc17c86cd0b22 0x13f41b088170ec6 0x6cc084899e8c43 0x1d8c205828d068e)) (q (w 0x1f840d98621104e 0x20dc1c387af039e 0x1f242d8883f0ae6 0x2ec0f185b30aea) (w 0x78e22d8a348177 0xe1e14f856d0935 0x18ec362861f0d26 0x156a30fc6d70da2))) (q (q (w 0x27a21d6c561075a 0xbec310c0f913da 0x24c603981e88d9b 0x1672491c9230a95) (w 0x47a2cec4a90aca 0x12a249dc011001a 0x16524a0c4210ad6 0x226c36c49878a26)) (q (w 0x4ae4f8812a931f 0x12fa4cbc6c50dbd 0xc08f49a1898e 0xb0c3df49a5800a) (w 0x24f434949d78aea 0x27b62508591127b 0x10b24fdc4670859 0x4642194a0388c6)))))) (q (q (q (q (q (w 0x28b608c880e9443 0x28c6039806d0df1 0x12ac2c888db0d35 0x108246dc48d09fa) (w 0x1a7251ac4b11176 0x1641614a518d9e 0xf5429e4a5380ae 0x295e4ea837e94ab)) (q (w 0x296628f852111dd 0xdfa52dc56b095d 0x1b143594a5d90fe 0x297e34f854b0d67) (w 0x1532530c25503ad 0x297c2554a638d5e 0x2996026815294bf 0xb0c1608a5314c1))) (q (q (w 0x236a530c1170866 0x297a46dc5890a26 0x299e246851309fa 0x12ba534c2350a95) (w 0x19f42b686870d46 0x1a4a33ec421148e 0x138c42e46938d8a 0x242c24c4a47903e)) (q (w 0x1b6646286d89217 0x1a82462c9970d3d 0x294433546a18d6e 0x102c4de84168cd7) (w 0x45c49a499786e6 0x1222530ca6114a3 0x122a535c3f108ce 0x118c2424a6d87f2)))) (q (q (q (w 0x28ae515869a94df 0x1642538c08912a9 0xd1c2614a7389fa 0x29de0d9851114eb) (w 0x27b253cc5110b4d 0x19c24f6c32f09fa 0xb0a338c4fd144a 0x1a5225ac433096a)) (q (w 0x9c0a746958d6e 0x13342c3402782a6 0x1acc3274a258b6e 0xf941c1854f0c9f) (w 0x3bc16046b380e2 0x296c2104a7b85de 0x20c41a6882094b7 0x19d644d867494fb))) (q (q (w 0xd341978421093a 0x93c47e489b891a 0x29fe02784be91fb 0x2a0622a86770839) (w 0x2a0e26d83ff0ac1 0xb0a2e4c5c90001 0xd3433e4a8583a6 0x1fac084876c950f)) (q (w 0x2a2e1a684b09513 0xafc29a852d03ad 0xc344874a8d8b52 0x2a3e28885a8921f) (w 0x2a4616082550585 0x12aa549c8d70b35 0x11a42184a95891a 0x1b8c2e58424952f))))) (q (q (q (q (w 0x2a6e289854a9533 0x1c1254ec5110b5d 0x18e254fc27104de 0x2a8618c86398c76) (w 0x153a551c2ef057d 0x243c1604aa587ca 0x2aa620280c0954f 0x2aae1a6848d095d)) (q (w 0x116c0f1895d083d 0x482557c589155b 0xdfa090c1230016 0xcbc091c69b1446) (w 0x23142cd469b9556 0x19c633884169447 0x294234fc6c50d3d 0xd3442b46c58552))) (q (q (w 0x116c51b4a51883a 0x24440f14a378dbe 0x27b2558c3010b12 0x18ec2f64ab38b12) (w 0x18ee25985a68bdb 0x237a55ac5890b2d 0x16240f148df8886 0x2ae617785aa956f)) (q (w 0x18fa55dc569055a 0x18fe19b839712e6 0x95a4b9c45b10e5 0x13e429f405380a6) (w 0xdc6195837084af 0xdaa29dc4f90a75 0xcac1b7436b8656 0xdb6195836c86df)))) (q (q (q (w 0xd1219fc329067d 0xca41a043458652 0xd0e19483428683 0x7620eac18703a9) (w 0x61c0eb41d9830e 0x14f627c853c83af 0x143a286c4f70a19 0x6140d6450f89ee)) (q (w 0x6c60c281b0835b 0x249a0d7c185035d 0x61447e453f89f2 0x249e27c8a5491fb) (w 0x140a46fc5b711bd 0x5fc0e1450389de 0x71e0bf81c68387 0xcda0e2c17f0389))) (q (q (w 0xc8c1ac43378642 0xd6e191835a86b3 0x14a20cdc17d0335 0x13c4295452989e2) (w 0x123e279848e8a57 0x24da0cec17d0339 0x5d451349378f42 0x23de21e88f6944f)) (q (w 0xf0a52ac1091409 0x9cc35943c388ae 0x29662788a588d67 0x298255ec5750e6d) (w 0x171c0004a618552 0x62e080008b8f 0x92a107c609041d 0x195c1cb424b8c22)))))))) (q (q (q (q (q (q (q (w 0x182632c83968b83 0xe5a308c65d072d 0x19841e443978cbe 0xf2633183c88caf) (w 0x123a32cc689091d 0x1a2c247465d8d1a 0x197e35e8570891f 0x15c2330c6c10ae1)) (q (w 0x1b6c32b45718d7e 0x197e367865e8caf 0xf222edc6b70bb5 0x1a1c2f443c98d6e) (w 0x190636386408bd3 0x1702107c6c7041d 0x1b2400045c18d8e 0x182636486088003))) (q (q (w 0x17da2f8c6c30be1 0x1b0c32245f78d86 0x196636186588c8b 0x199a323c6850c8d) (w 0x1a142e346638d0a 0x184634286108b8f 0x522fdc62d0bf5 0xca400a439f873e)) (q (w 0x18b640380148653 0x5218fc31f0029 0xe6c00a432b8656 0xe961d280148737) (w 0x52333c7a90029 0x1fcc00a46858ffe 0x1a2640980148d0f 0x52345c80b0029)))) (q (q (q (w 0x1f6c00a468d8fee 0x1af640180148d6f 0x5235fc71b0029 0x1f0c00a46c18ff6) (w 0x1b1e37b80148d87 0xea200ac73d0029 0x241d440138026 0x3e00783a88013)) (q (w 0xc7a1d4c7950c59 0x60c32e431f8efe 0x123e0c1848e8c5b 0x199a32cc1830cb1) (w 0x1e3c342465d8eea 0x1a163c186868ccf 0x1a2a343c7a10d11 0x1e1c34646898f32))) (q (q (w 0x1a363be86b68d17 0x1afa35bc7930d79 0x1e2c36046bd8e22 0x1b063bc86c28d7f) (w 0x52361c6ed0d8d 0x6441c340158e66 0x64447c829a870f 0xa44147896e8d8f)) (q (w 0xa8c14e818f0d93 0x23fc11986c68d9f 0x3c009880e8d8f 0x126a36dc8610012) (w 0xc742b286310466 0x1bb60c884fd1352 0x136c1ff833d0729 0x44c087832889b7))))) (q (q (q (q (w 0x44c087880e8def 0xbe408482ac8e37 0x1cf631582ac8e67 0x1ea6232846b001d) (w 0x2a923e1c3091139 0xe4a3edc27509fa 0x23ba3f9c3ff09ce 0x1fde24d84ef0452)) (q (w 0x1fee3e2834d0f99 0x18423ffc25b061d 0x144c3e6480388b2 0xcbc41248078fa6) (w 0xbe43f7480b909e 0xa3439948138602 0xe424d4c7eb11f3 0x43c08986f70656))) (q (q (w 0x11ac1f884808def 0xafc18588fc954b 0x73c2688207040a 0xa34458889c957f) (w 0x1972561c2f91583 0x21da562c113021e 0x43c3604ac7912e 0x73c25d4ac98226)) (q (w 0x2b3626e852d1597 0xa6a567c0f90edd 0x9c437649139226 0x2b4607784328ddb) (w 0xa72206c40d12d9 0x248647f88c31242 0x2b4e0db81bd12dd 0x170a56ac1b303c9)))) (q (q (q (w 0x6ec54a4ad781e6 0x144422a85a695b3 0x2b76149896e95b7 0x152a56fc2710639) (w 0x792570c4ef09e2 0xab2571c17f02fa 0x2b9e0798ae5852a 0x2ba606880f10259)) (q (w 0x1dba575c5110a99 0xc043b74aed85f2 0x2bc60dd84ae95df 0x12a2579c64f0705) (w 0xc7257ac48d0a26 0xcbc1c14af78c72 0x6e41574af980e6 0x24007868695f7))) (q (q (w 0x3dc0984afd90ca 0x126c3c64aff80c2 0x2b5a580c17d0306 0x46c34340fd81fa) (w 0x2c0e07c82ac95af 0x2252582c5ed02e5 0x13f424c4895913e 0xc8419387fd160f)) (q (w 0x13bc27a85909613 0x2c362c48a729617 0x28b2587c05d0251 0x90c2cb4a2d8236) (w 0x17043324b118482 0x2c561b0842c9627 0x126a58bc52d0b4d 0x8fc1584b1989e6)))))) (q (q (q (q (q (w 0x1142574b1b8482 0x90c11f8a94808b 0x1a406b81328487 0x2c7e1e284a8963b) (w 0x1582022c0430089 0x123424c4b218a5a 0xbd42c685989647 0x2c9e1b084b8964b)) (q (w 0x2cae2968b29899e 0xc5a58cc4ef1631 0x124c35d4b2d85ea 0x271c2c84b2f8b1e) (w 0x2cc601a8328938f 0x79a599c2f3062d 0x3c3334b35803e 0x7aa59bc0090026))) (q (q (w 0x4b259cc19300d2 0x27d40f54b3b8bd2 0x14b426049f58266 0x2cc60c28b30967b) (w 0x126259fc2fd0635 0x165a5a0c4ef09e6 0x1aa4281458d8b1a 0x9a43064b438c22)) (q (w 0x3c3454b4584c2 0x2d1e41780130012 0x2d26317889f0b31 0x2d2e18d895703d1) (w 0x16aa5a6c52d0971 0x18e418b4b4f921e 0x2d4e5a4831696a3 0xc5a592cb2511dd)))) (q (q (q (w 0x4ca5aac5e50c66 0x227c2cd4b579402 0x2a4e549831a96b3 0x7a244ac8811129) (w 0x19441c14a2b9456 0x276c0f343838bce 0x2d6e24681bb093a 0x123456c83c1095d)) (q (w 0xd841c94b5d8376 0x2d8618882be96bf 0xc6a5b1c0ef1425 0x2c742e14b6596ae) (w 0x1a9257fcaff15d2 0x266418b4b1d8c56 0x238e47185fc96cf 0x2bf24abc9570625))) (q (q (w 0x2b4257ec8650026 0xbe43104ad1868e 0x6ec51584ae8c43 0x3e45094a2b891a) (w 0x2dae119849896d3 0x2174009800f0d11 0x18bc44082ac96db 0x2dc618b856916df)) (q (w 0xe4a4a5c94b0639 0xd141c84b7380f6 0xbec44a4b7591f6 0x12e412c81d4912b) (w 0x17944f341d5897e 0x1ec201839293cf 0xe4c015838c80f7 0x2de61a2838c96ef))))) (q (q (q (q (w 0x2d2a5bdc1bb1309 0x227c2cb4b7d8376 0x169c12d853a96ff 0x24bc18d4b818b56) (w 0x46c217492f8b12 0x16242ca4b8386c6 0x2e1e2998994970b 0x2cfa5c4c69f0c65)) (q (w 0xd2c58f4b8b84ca 0x3e417c82ac963f 0x1886310876e971b 0xaaa5c7c04706b1) (w 0xaba5c8c2f7037e 0x182c2e380fd0382 0xee425440fd8c1a 0x97c1034b93877a))) (q (q (w 0x14a25cac05d0366 0x9ac18e45298d56 0x2e662f1812c972f 0x66a236c46d0859) (w 0x3e45024b9b8456 0x12e405d84ba940b 0xf541b74b9d8b26 0x10ac1b644b38966)) (q (w 0xaf25cfc05707a6 0xfb42444ba181de 0x2e9632f86dc9747 0x293628985891499) (w 0x29ca5d3c53b0b51 0x2eae36e8ba9910e 0x248a5d6c3d306e1 0x552491c4fd0b12)))) (q (q (q (w 0x10725d7c08901d2 0x1ad42a44bb188aa 0x12d45304bb38cf6 0xf9457987da896b) (w 0x2ed627e89c695e7 0x10b45dbc4b30b4d 0x119c027836e9773 0x101a5ddc4310866)) (q (w 0x13453f4bbd8106 0xb0c026815094ff 0x2f060418154977f 0x161a5e1c1170865) (w 0xf4c1b74bc58b62 0x12a25e3c4330862 0x166a5e4c5150696 0x12c0aa4bcb8a26))) (q (q (w 0x2b6c2544bcd829e 0xcda56dc34d10de 0x197219bc5bd0c7a 0x107a31ec0df01ca) (w 0x1540eb4bcf90fa 0xd241e1865697a3 0xf0e44f887d0a32 0x12a2225c44b0b0d)) (q (w 0x123458346579176 0x2f4e45d84ae960f 0x2f5621e83610719 0x144c4c388e90a91) (w 0x1234197890c91d3 0x21f448d894097af 0x2f661ff85629283 0x105a5edc8c50b2d))))))) (q (q (q (q (q (q (w 0x123424d490b9216 0x2b9c0df8adc97bb 0x122256ec2b1055a 0x2f8621b8bdf87fe) (w 0x2f8e0bf81810555 0x1bd25f2c1010841 0x2f9e0bc813100de 0xac41bf81e10635)) (q (w 0x1a5c31c862b0ca6 0x15cc3fe897d0d32 0xc8c40682d90f4e 0x1fc417c83270642) (w 0x1e9c3508af083c3 0x47415682d90c4e 0x3bc193832305f2 0xa3414e4be98fb2))) (q (q (w 0x3245f4875a97d7 0x10b41b088010862 0x1f641468451087a 0x114408e843097d3) (w 0x1d6c07781e097db 0x11445f68be90862 0x160c21880c90fb2 0x24b439d41e188a2)) (q (w 0xb5c5f68be988a2 0x1fe20f0c1e10f82 0x4720f0c1e10872 0x114421880c9024e) (w 0x20c2db840697db 0x55453884850906 0xe8439d80e502ee 0x25525f7c451073a)))) (q (q (q (w 0x32408e4bf1810e 0x1fe421c8bec97e7 0x2fb45f7871897db 0x10e421880c9063e) (w 0x7860f084510ff2 0x2fb627484d506dd 0x4b25f7c5eb0259 0x17ac2ba87c101b2)) (q (w 0xc941918be50cfe 0x2fde3fa8bf58202 0x225e22d88970849 0xc544d3c9a70b2d) (w 0x18c436e86cb17f3 0xc94146865f0d76 0x2fee17d8589064e 0x2ebc2418bbd02a9))) (q (q (w 0x2ef60bb873a975f 0x2fec3e082d7175e 0x16cc2db88111012 0x1c6422387f8975f) (w 0x2ff63ec81e117ee 0x5dc0728baf0909 0x1fe45f4831f0e76 0x1f645fb871917fa)) (q (w 0x784228839d0742 0x2adc22d8a9883c3 0x2a6619283230212 0x2ebe192832317c9) (w 0x2c162128b050cfd 0x12025f4c9050539 0x121a5fec3ff086e 0x1aec4a34bff880a))))) (q (q (q (q (w 0x16d4408858905f6 0xa3419383250902 0x169c17287fe9803 0x78440647ff8b56) (w 0x29e053888e83c3 0x582601c05d06fd 0xc8c44b416182ee 0x2c1244bc109064a)) (q (w 0x16b2582c3250646 0xc7a2d6c53308d6 0xfc4602c0130012 0xc9c190897c980f) (w 0xc9c1918af09813 0x301e1fc8c0695e3 0x19fa5bccb7716f1 0xfcc244473d8e7a))) (q (q (w 0x30362e986989817 0x1084607c8910259 0x304e06c89f89823 0x1d6a60acb6b0ced) (w 0x185414e4897912e 0xbec44b4c178d76 0x30664c78498912f 0x52a581c28d1605)) (q (w 0x1a5424e4c1b811a 0xa3435d4c1d8c36 0x30865b78316983f 0x30961468c2385f2) (w 0x23ea613c26f0635 0x301a614c36109a6 0xb942d54c07900a 0x20246038c009857)))) (q (q (q (w 0x256444e4c0197f6 0x1d6c3fa82f90212 0x1154192832308d2 0x16245d28a4e985b) (w 0xc9422a8c2d1022 0x1ff2616c28d064e 0x16cc3ff4c2f8ae6 0x12a23ffc80d0ff2)) (q (w 0x144c4468c31918a 0x1f02619c3270646 0x20446008c358aea 0x20343fc84470ffe) (w 0x1f023ffc7d903c2 0x1ffc600c575185a 0x1ffe40687f90fb2 0x2c243e08c1f0d1d))) (q (q (w 0xc9c19285750ae6 0x1a8c32989ba983f 0x1cec5f384868d47 0x4045f2867f0bd6) (w 0xc9419184390fea 0x30de2db848097cf 0x30dc2218be70fe1 0x2f9e2db8c071802)) (q (w 0x2c16184845b1609 0x202261cc2fb0b2d 0x1ffc38c8be7183e 0x20342c481e10ff2) (w 0xc2458141e18fb2 0xc9414685709607 0x2a5a2b8c589064e 0x22bc5d74be797e6)))))) (q (q (q (q (q (w 0xc9406c8be70fea 0x1ffc38c87d90642 0x7863fc81e11022 0x1fd45d780d9115d) (w 0x78419083250872 0x1ffc38c87d90f82 0x20342ba880d0ff2 0x10b402b843083c3)) (q (w 0x78460084390fff 0x58a5d7c7f90fb2 0x9c44a14be788a2 0x300617c893897e7) (w 0x10ca619c2fb1865 0x121261dc055087a 0x14e41874c3d82ee 0x16cc61585a70b56))) (q (q (w 0x17b417c81729857 0x1d6c08484250cfe 0x55c192832308aa 0x1fd43ec8c2b02e7) (w 0x8d42a445ed975e 0x17b43fc42358932 0x30ae43f8be48bdb 0x162460f4c3f86fe)) (q (w 0x172c451875a983f 0x20442ba87c10ae2 0x1fd43ec83230bda 0xbec1564571975e) (w 0x36420b45ed851a 0x2c22620c321064a 0xc84191837913aa 0x20242c48c329887)))) (q (q (q (w 0x30ce2d985b71022 0x1fe42238bf50e31 0x311622a848097eb 0x11441e683f9001d) (w 0x2e9a623c4850916 0x58c239821b05ca 0x122c6238451079a 0x20425d3c00b090a)) (q (w 0x57c1728a990b56 0x1d6c0b0817708a2 0x12041ee837882bf 0x2f9433d865102e6) (w 0x30cc5d3815f0e32 0xc8419288050646 0x20045fa87f90016 0x2c14408415f8fea))) (q (q (w 0x12041f683ff1702 0x2fd43fc815702e6 0x1d6c084815f0fe2 0x2a6440841578fea) (w 0x1fd43ad81570b66 0x1f645d781e10ff2 0x6ec4b341578ae2 0x55e0ab880c82bf)) (q (w 0x197a0b0c8971021 0xfd42414173851a 0x11460078c0683c3 0x11422b8c00f1809) (w 0x15c2228c3f1100a 0x22426d4571900a 0x143611d850c89b7 0x15c244bcbe9082d))))) (q (q (q (q (w 0xe4a54cc46308ce 0x25643e14b058126 0xd8426047c38212 0x20445fd88088983) (w 0x12024acc5b30b6e 0x1f644068959185a 0x122a4acc80d186a 0xf942a64ba782ee)) (q (w 0x1f0c3ad4baf84ea 0xc9419184651022 0x268458447c388aa 0x7a457881b31002) (w 0x192c30382331236 0x1c41be86550c9a 0x20243f886f504e6 0x11441f683f30796))) (q (q (w 0xf7419083230ae2 0x20340ab87d908a6 0x11940b046f592b2 0x2a641e687f50ae2) (w 0x5864ac87d90dea 0x1bd616a87c30f81 0x307c3e1c4e51011 0x1fd440886f50b0e)) (q (w 0x1bd654c847908ca 0x256437a815708a5 0x5843d387d9101a 0x5862b98c4282af) (w 0x11441f688090fe2 0xf7440681570ae2 0x258c319415792b2 0x20222b8c37d08a3)))) (q (q (q (w 0x1fc41ee880d02c2 0x25640ab83f907ea 0x1f6421c8bf682af 0x20340ab84470e32) (w 0x586138854c82af 0x12fa0abc1570ff1 0x134c1b081d51876 0xff405180c08deb)) (q (w 0x1f661b7842c87fb 0x2334049813f14c1 0xbbc162413f822e 0xb140d981e892b3) (w 0xb0c0e78bba9533 0xe52578c157022e 0x73c1024bbb87fe 0x54a5fac1a717d3))) (q (q (w 0x30160898bf780fe 0x2efa603c5731019 0x9c457b4bbf8226 0x30b60bb814e983f) (w 0x121a619c5b5162d 0x197a61ac45507ba 0x2bc43d34c3b8532 0x53c0a98a49027e)) (q (w 0x161c2db847b1012 0x111c2188c070ffa 0x6cc2ba87c10ff2 0x55c16881170586) (w 0x4fc5f684b4827f 0x10c4219846714a6 0x45c3fc844705a2 0x2adc3ad413f82ae))))))))) (q (q (q (q (q (q (q (q (w 0xc9420b44b5913e 0x1f0c3d343258642 0x1f0e3fe8c091612 0xc940668bbd029d) (w 0xc96223815705a2 0x29c402e837f0fe1 0xc84191817702aa 0x43c18f873b01ca)) (q (w 0x194c48a83250226 0x1fe422387c30d2e 0x1f04603815705a2 0x12d436543258aea) (w 0x2024408858914e6 0xc942c385b70b66 0xb44223813f0fea 0x1fe460387fd02ae))) (q (q (w 0xc9613781ea827f 0x54209fc13f1019 0x2f0a015c02b0066 0xbbc4e044b5809e) (w 0x27062b983428f87 0x54a524c5b30901 0x2c262228af18126 0x2a5a5dec1770295)) (q (w 0x17dc0e34bed8876 0x56e0ad80ca980f 0xe345bb83b10689 0x310e06c888a9813) (w 0x16d41cc83f1170d 0x311e44c82ae970f 0xabc17880c512dd 0x14f24b7c2ab1722)))) (q (q (q (w 0x13c1b84c4984a6 0x312e1c6839507aa 0x2aac1a681df06fd 0xc1418388ee989b) (w 0x12bc12381c2860b 0xb3c45f4c4f8952 0x34c06d85c898a3 0x3c00986bc98a7)) (q (w 0x3a62ac7290012 0xab262bc3ed07ea 0x21f444081011132 0x21740048b6c98b3) (w 0xa7400f896c96db 0x1b2414e4c5b8536 0x45c21d842e8d93 0x317626588c6885f))) (q (q (w 0x17c40858afb0339 0x317e306860b0b8e 0x318612e83db0a75 0x86e108821b05d9) (w 0xbb60be81810535 0x42431485cb10ed 0x23241764c63913a 0x15cc3c648c98eee)) (q (w 0x23b617c88ec98cb 0x78c5a8cb510dc9 0xbb2633c5890602 0x102c44d4c6991fe) (w 0x2b8e1388ae29137 0x2d925aacb550259 0x12ba5b2c06d04de 0x31ae0c1817f069a))))) (q (q (q (q (w 0x5f4636c32f0939 0x44c1614c6f8306 0x5ec05f4c71839a 0x1b40994c73880a) (w 0x2f8c17c875098eb 0x288e51184aa8ea3 0x1e6a5f1c9650b2d 0xf541b64c778aea)) (q (w 0x31a43bb4c798976 0x13f43cb4c6998ee 0x137c272878d1602 0x31dc176877698f7) (w 0x31fe2968b9c98fb 0x1e44555891d18dd 0x136426687810f1a 0x188a640c17f09c6))) (q (q (w 0x31aa3a8c75118d2 0x1a3c3c087911236 0x1e4663d84e909aa 0x1e32634c4470b0d) (w 0x15cc3cb877312a2 0x5fc2c38c810f22 0x1e4663b87770302 0xb443c884470f11)) (q (w 0x1d463a8877b0f36 0x162435d86cb14e5 0x16cc2db879f0f2e 0x1e243c8c1830302) (w 0x31943a8879b0816 0x163c58047518f36 0x185430d86bb0d2a 0x1ddc0c1818113be)))) (q (q (q (w 0x1c3c205857318ee 0x23920c0c79b0ea2 0x11145dd470f888a 0x25462228a3a8ea3) (w 0xe324efcae30f2d 0x28ee196834707ba 0x532571c5d30d49 0xf342454b018126)) (q (w 0x31961808316879b 0x2322635c4cd18fd 0x11a43c448c998ee 0x1e1446482ef0b56) (w 0xac43bd48c98302 0x16ac07782b705de 0x10e42348a970b0e 0x5fe0c0878502fe))) (q (q (w 0x1e046378c0d18f9 0x6062b9878d09c6 0x2f623bdc5b11191 0x31bc3c08785927e) (w 0x1b5c2c884fb0f12 0x23fc2e986950c62 0x15cc3c682ed0c36 0x16240c08c770eee)) (q (w 0x1e220c0c77b0f3e 0x277c0c0c1810b6e 0x5fa176c61b13e6 0x16243c4879f0f22) (w 0x13f424f85910822 0x60c0be85730f1a 0x185444081810f2e 0x174c36b861b0d2a)))))) (q (q (q (q (q (w 0x1a54176877318f6 0x12120becc7d0c36 0x444466417f88d2 0x5f60be879a8303) (w 0x60e0e782cd0585 0xbb60bd84050911 0x1c62208c8c5130d 0xc9c247413f827e)) (q (w 0x127e1938658891f 0x1432316c3270c59 0x310409f450d876a 0x60621f81808cb3) (w 0x30a238cc5b51549 0x111426d4773887a 0x1dde277839689b7 0x2e1a3bdc00b178d))) (q (q (w 0x115c1e147818746 0x264001809a8787 0x26e1ef83c28133 0xf0e1c8803316e9) (w 0x1e263dd8081101d 0x1c723c6c48d12f9 0x105a3c8ca3112d6 0x19dc56d47979876)) (q (w 0x11ac2d3479b8d3a 0x174c14d479f8a6e 0x7924b5c28d1193 0x6ec121824911c6) (w 0x3142e3424395b2 0x12741578021008a 0x23fc1198881053e 0x55c14685ff0bfa)))) (q (q (q (w 0x6ec0c8848d0552 0x1a643fb402182fa 0x183401081e512d6 0x6ec5ae82a902ae) (w 0x6441468243091a 0x860be8ad909e2 0x5f42c5840d0cc1 0x1a6424d82290042)) (q (w 0x2d74154815712d6 0xfc0f28ad909e2 0x12340dd84af03ce 0x9260be83368487) (w 0xa8a19bc5b517fd 0x19ac555440d920a 0x220443e8c468cd7 0x103c07a84208fef))) (q (q (w 0x307414f440f869a 0x121c1ff844e91c7 0x224443b4905890a 0x12aa4bec12d12d7) (w 0xd34254497992f2 0x2cda518c48d13bf 0x10ec1764aa59092 0xf40e14adb88d2)) (q (w 0x1f40e68204966f 0x2c00180ec96bb 0x3d41a9896c81db 0x25b60be8877083a) (w 0x1a06304868108c1 0xaba5c3c34d0841 0x14aa14ac105052a 0x177406e4bc7848e))))) (q (q (q (q (w 0xe0206ec17d0b7a 0x17761a489890776 0x53a5ffc0e91781 0x1212070c11101c2) (w 0xfe424343cd879a 0xe1e1198386983b 0xbec1468b6f0629 0x30a61b08a0296df)) (q (w 0x23ba324c64906b5 0x1b5a620c17d08ae 0xa3c43c4c479542 0x31be07d813090f3) (w 0x1b3a52cc17d14b1 0x5f456946cf82fa 0x16f60be85bc95a7 0x1722000c17d0001))) (q (q (w 0x5f42e145c982fa 0x171e0be85c68b87 0x183a306c17d0c19 0x5f4305460f82fa) (w 0x83e0be820e8c17 0x23ba592c17d1649 0x5f45a248ef82fa 0x2bfe0be8afe968b)) (q (w 0x2b7207ec17d01f9 0x5f44b74add82fa 0xc160be830492df 0x316a364c17d0d91) (w 0x5f46294c5b82fa 0x5f60be8c5e98a7 0x317e03e81cd040d 0x31de26a84df1089)))) (q (q (q (w 0x31ee06f80e5101d 0x31f62e385f90389 0x12ba63fc5c70c19 0x45c0c14c8186a2) (w 0x320e06c898a8307 0x321641481910f59 0xe5a643c08d03fd 0x144c5114c8998a6)) (q (w 0x171c2f94a23891a 0x2340a94c8b833a 0x182c2fb81c2991b 0x323e22b859a8387) (w 0x1c6c407807d02a5 0x3c35f4c9197e2 0x324e41e80130012 0x25ea64ac5c9072d))) (q (q (w 0x6fc290830717c6 0x326608c8430992f 0x80264dc191053d 0x5c2014c2070052) (w 0x126211cc23b0472 0x7c6454a5794ae 0x101a645c29b053a 0x32761e5836f0a5a)) (q (w 0x25f2086c0010219 0xda425f4c9f81f6 0x31406e4ca183a2 0x328e48785ae81bb) (w 0xab253ac1b314e9 0xdb2652c28d0202 0x12944244ca7809e 0x32ae26284ba9953))))))) (q (q (q (q (q (q (w 0x12e2656c19103d5 0x32be27c84bb00b2 0x32c632d864506b5 0x552659c1170585) (w 0x25ea65ac153018e 0x6ec4f44cb78376 0x22362c4888c93d3 0x165a65cc5131245)) (q (w 0x3640974cbb94b2 0x32fe58983e8997b 0x2192660c4ff11dd 0x6441514cc38b52) (w 0x17fc47f8970998b 0x2f441604cc78322 0x331c0f24bd1857e 0x332e01182a29993))) (q (q (w 0x2f92324c5c90c91 0x2192666c2af0ade 0x3940a54ccf8b5e 0x299602a8a6499a3) (w 0x1f444bd8ba90c45 0x21242ba885d0b12 0x3356202855899a7 0x13dc27c883d0b6e)) (q (w 0x3366180876a99af 0x13dc196832f1951 0xa1c66b88609953 0x335e10e82170512) (w 0x218266dc30f0b51 0x85c1448cd7099a 0x13544304cd7843a 0x2b2a66fccd719bb)))) (q (q (q (w 0xbec6674ce189f2 0xdb2667c4f905de 0x334a671c4390886 0x7cc6718a250ae6) (w 0x32bc25c88650366 0x218426a8b9d0976 0x335c1d184f9199e 0x33746704caf907a)) (q (w 0x335c6578ccf8fd2 0x16241468966995f 0x2ec17d85750fa2 0x337c25d81b310c2) (w 0x333c657845509f2 0x337c25e4caf99ae 0x7dc25c4ccf89f2 0x32bc66b84f9199e))) (q (q (w 0x126c19a819a995f 0x220e27c88828337 0x327a667c5750fa1 0x111c3948cd381b2) (w 0x1dac18782cf0b0e 0x220c3e88455105e 0x16cc2ba85a90b4e 0x88410e84f9107a)) (q (w 0xb3c1874cd790c2 0x13e42d985a90b0e 0x1a7266ec221043a 0x15cc4244cdf9242) (w 0x8741678b6099cb 0x232c43d4ce78442 0xbec12f85750fa2 0x335c4328ce70fd2))))) (q (q (q (q (w 0x314c3bb4ce790c2 0x16440e0851f19d3 0x221c4bd8597053a 0x18c4440889f11fe) (w 0xbec14683150c5e 0x8745b04ceb8b12 0x1f425b0c2d90442 0x97c402857519d6)) (q (w 0x2d843f48caf10a6 0x21944308ce70e52 0xb3c15f480599ae 0x2d8617782fb0fd2) (w 0x33260dd81911991 0x214c12f8849199e 0x335e2b987b7195e 0x339e147829115a5))) (q (q (w 0x33b62ac84051079 0xa1c27b84f90afa 0x33be10e82170512 0x884677831117a1) (w 0x1fa42c9821d195e 0x1f625e8c80519ae 0x2f4443047d98ffe 0x335e197878c97a3)) (q (w 0xe9c1d1811708e1 0x10142da8558874f 0x296a238c4f709f2 0x20f252dc3570216) (w 0xa245e8886508e2 0x87410b8805050e 0x201655086b888e3 0xe9c2d74bd18a9e)))) (q (q (q (w 0x20f42d98860874f 0x27342a18a3099df 0x8cc32886a10932 0x102c20e86770cf6) (w 0x2174246834d065e 0x13a42728849103e 0x33c6657885309be 0x1f4420e867519ad)) (q (w 0x20bc1a685750816 0x33d607d869099e7 0x13645238cf31091 0x33c43db82890a82) (w 0x20bc43085a708aa 0x85c41e8cef1106 0x32bc429821d09f2 0x116c3b54cef88e2))) (q (q (w 0x33bc432841919e6 0x291c26c88490f6e 0x87410b82890a82 0x33c6657885308e2) (w 0x1fa416881170579 0x15d43e88cc90622 0x32bc429825f0442 0x136442487b719de)) (q (w 0x11c410e82170512 0x335a664ccf1105e 0x6440f585ff0466 0x2124657885304be) (w 0x3324394807309b2 0xa242a08a470f6e 0x333c238821d042e 0x212412f8cb89993)))))) (q (q (q (q (q (w 0x3324272885d09be 0x214c677886508e2 0x33bc4328cd9195e 0xbbc5d0447190c2) (w 0x1340fa81d69743 0x332602c836e83eb 0x2182677c51711dd 0x28bc3b54cf18aea)) (q (w 0x11c40d9862f1102 0x24fe49f8cf10fa2 0x285c21885a30621 0x87411081170882) (w 0x886430893f0fd2 0x207c18c8b891555 0x54450b83c305de 0x7d40d9885304be))) (q (q (w 0xdc441781f3043a 0xe8c65781cd0442 0x11c40fb85731092 0x7d6430893f0fd2) (w 0x2ac44328cdd074d 0x13e40fa82bb0ed6 0x1fa423881f704be 0x8844178861127e)) (q (w 0x20f20fac8610af6 0x7d4110c587088e 0x11c40f981f710c2 0x32a466f8aaa83eb) (w 0x7dc0d98caf10a6 0x15cc424847103da 0x33c43e8886101b2 0x20f20fac1f50e52)))) (q (q (q (w 0x21840fa881f0886 0x7dc0f988610b0e 0x10e441e41f588e2 0x21842c381f5105e) (w 0x7ce23881f303ee 0x21720fac57310c1 0x16cc2db886514ce 0x7cc0fa8849107a)) (q (w 0x6cc657885304be 0x26020f9c86108e2 0x291c4248cd713b6 0x32bc429825f09b2) (w 0x1edc43084710366 0x87410b82890a82 0x13e467641f583e6 0x874144828709ee))) (q (q (w 0x7d60fa821703e6 0x7d40fbc5b71079 0x85c0f9828910c2 0x7ce4308ccf043a) (w 0x7cc2ad86ed10b9 0x15d43e884f709f2 0x7d667282cf0f6e 0x330a10bc9391949)) (q (w 0x87627c82ef05f6 0x219436b85890b21 0x20f443d8cdd0ba6 0x1bb43db82d90e52) (w 0x15cc3e8884909fa 0x7d43f485750b06 0x13e40f9855b10ba 0x88611081f589ee))))) (q (q (q (q (w 0x329419789210c45 0x15cc3e8884901b2 0x10e440f882f0aea 0x884394883d0886) (w 0x87610e81f50b0e 0x364197840b1215 0x10e4394881f105e 0x123441e84470886)) (q (w 0x1bb43db8ce110a6 0x13f42ba87d10b0e 0x156c42e85731092 0x1fa427b84f903e6) (w 0x23ba0fac1f5043a 0x314645421d84da 0xa3465b829d055a 0x260c4d18a730382))) (q (q (w 0x1b942e9862b0b12 0xbec44686dd110e 0x1fa40d989828443 0xe8e27c8ce10976) (w 0x236c44681b316c1 0x1b5c31583a310a6 0x162453986cb113e 0x15d43e885b310ca)) (q (w 0x7d441e85b710ba 0xe8c37687b68747 0x1f440fa85b710ba 0x7d6672883d0aea) (w 0x17e21d1c87d170d 0x11c662783a78b8e 0x20ba2adc2ef1119 0xd343f487291786)))) (q (q (q (w 0xdf45ad8af9068e 0x1c0c34b80710ca6 0xf74202878d0322 0x13942af832f0f6e) (w 0x13dc27c885d148e 0x1e6a1bec1f503e6 0x20f4441882f0816 0x207c19784990466)) (q (w 0x1354429848d09d2 0x217426f884909fa 0x1a722bdc1f509ca 0x24822d1c5891752) (w 0xcbc60c470381b2 0x15ec4328cd9111a 0x2174274881f09fa 0x137c424848d09ca))) (q (q (w 0x15ee0fa84d510a6 0xde2394c8eb13bd 0x15ea3b5c49913aa 0x15ee0fa87b70af2) (w 0x19341198cd7199d 0x20bc1a6832f06f2 0x13344298a470af6 0xf740fa84d91092)) (q (w 0x13dc42e84f90abe 0xdf43e841f383e6 0x7cc41e84390aea 0x136442484cd10a6) (w 0x21740fb81f510ba 0x15d437687d083e7 0x15cc42481f30af6 0x7d65ab831c83e7)))))))) (q (q (q (q (q (q (q (w 0x2bd20fbc95f130d 0x1a7c4ef437d8b46 0x261c0fb86df0ad6 0xa6a27bc34d0a26) (w 0xbec5be44f98322 0x15ee6238a728abf 0x12623dbc32f082d 0xa6a3e8c49d1736)) (q (w 0xa4c15547e9851e 0x3641978920903f 0x7c0628c7e905f 0x63413481ea907b) (w 0x214e58983ea9093 0x64e0c983350939 0x218242ec457072d 0x100424141f383e6))) (q (q (w 0x182c0dc85c290c3 0x220e138854e90cb 0x23ae07a80ff0b91 0xb0249cc58b0b21) (w 0x16244c3493f858e 0x275613683149303 0x40401f803d1999 0x291e02385c893b7)) (q (w 0x299e17f82f50c19 0x12aa589c43b1495 0x21c6684b5b8aca 0x2e2608585c296c3) (w 0x2e6e18a81dd12f5 0x2bc252dc1c114b5 0x36c2e14c19887e 0x18407f812e9953)))) (q (q (q (w 0xf141dd854c80c3 0x17241ab84208a9b 0xf045c24caf91d6 0x1132661c457083a) (w 0xe3e1c8838f07fe 0x1642226c0fb0ea9 0x8fc0e34ccd8a02 0x79a0e3c1e703d6)) (q (w 0xdd431f4ccf808e 0x108409783bf003a 0xdd6205841710ee 0x1d5a668c2750a9d) (w 0x3ec3ab4cd981b2 0x337e0cb82a299bb 0x2a52482c5b51209 0xffc1c641dd83ba))) (q (q (w 0x133c1c64ce1899e 0x33b6149860c99cb 0x3252678c2c90585 0x182a679c3310692) (w 0x74c25f4c07980e 0x2cd600c8b3499ef 0x33e627a84f30d75 0x15220e3c5f5038d)) (q (w 0xa8a1e0c3b90782 0x8a40f54cfb8316 0x13162628b4c8453 0x182a387c1770e1d) (w 0xfaa67ec2f305fa 0x92420b43eb8cc6 0x198e1a78cf28493 0xe5c210810718a5))))) (q (q (q (q (w 0x33fe069840b0cc6 0x79a667c03f199d 0x333c21080430076 0x34060388708999f) (w 0xa441478ad30955 0x61c15f4d038ada 0x32ae2968caa9a0b 0x341e1a7806506fd)) (q (w 0x2b92684c26f0dcd 0x7cc1114ae5820a 0x26be0f989ae8447 0x26524e4c1f31391) (w 0x7cc47e499583e6 0x243e0f9890e91fb 0x2afa553c1f3154d 0x7cc0044abf83e6))) (q (q (w 0x3e0f9800e8013 0x1ea2009c1f30025 0x7cc5a747a983e6 0x315e0f98c56969f) (w 0x1aea0f9c1f31945 0x3140864ca38526 0x162c651410d827e 0x342e00486c09947)) (q (w 0x37609f810701b9 0x1832686c3bf0d01 0xc0c3404d0f85ee 0x1a32181c30511de) (w 0x2bf2182c0090026 0xde2688c3f507da 0x2eea689c3bf0776 0x342a68ac09309ce)))) (q (q (q (w 0x129268bc013001e 0x13740d18d198a0e 0x159458f86809a37 0x347e35a854a9a3b) (w 0x348600480130cb9 0x348e3df80d90e2d 0x313a66cccd90e19 0x27c01b4d25808a)) (q (w 0x2b9452384209a4f 0xe5c17c810914aa 0x11145804a478d02 0x322c113831495cb) (w 0x5dc4a84b018536 0x1c8406c87c89a53 0x111404987f29a57 0x34be1a784209a5b))) (q (q (w 0x3452523c459148d 0x123424e4d15888a 0x34ce39987709a63 0x34d639580d90fa5) (w 0x1c8a4f1c9e30e15 0x34e63e58d3781b2 0x1cc269dc10b1a5d 0xa346994917922e)) (q (w 0x34f648782be9a67 0x1bc269fc08d02a9 0x13f42504d4182f2 0x61c49d82c28943) (w 0x243c4e488ce9277 0x3ec09648cf861a 0x23ba6a2c6811a87 0x39435f4d4785e6)))))) (q (q (q (q (q (w 0xa041114d4981be 0xbf44774d4b84f6 0x34be0838d2e9a9b 0x313a6a7cb2f138d) (w 0x24dc0a94c4f891a 0x23444128bf10126 0x43606d810c9aa3 0xf4c6a9c3d50b4d)) (q (w 0x37c0a74d5586e2 0x356601182489aaf 0x2eba6adc1970535 0x5ec3744d5d8a22) (w 0x89c18e4d5f82ee 0x34860078d20844f 0x2092182c00f0609 0x712468c8d115e2))) (q (q (w 0xcc464a4245848a 0x358e22d87549ac3 0x17226b2cab70ea9 0xdd26b3c0d101ae) (w 0x165a6b4c417065e 0x25443ee4d6b8a36 0x25443af4d6d8fc2 0x35c601d837e9adf)) (q (w 0x52a6b7c2cd1add 0xc526b9c0cd122e 0x268c53385970a8a 0x121a6bac5890b22) (w 0x2c4418a4d7787e2 0x35ee28d854a9af3 0x10726becc89082d 0x19226bfc34d14ba)))) (q (q (q (w 0x6c410046498782 0x5dc5724d818052 0x34a60738d289b07 0x15d43ab4d858242) (w 0x15d43ce4d878ede 0x22ec5554d898ef2 0x168c54a4d8b970e 0x12fa6c6c7d3100e)) (q (w 0x363e26a8c7998f2 0xdfa6c8c9270975 0x116c6c34d938c9a 0x88c06482e69b2b) (w 0xa9c438819f101e 0xafc0e481cd1392 0x21c643588cf127e 0x2fc456448cf8aea))) (q (q (w 0x2e1a49fc177088e 0x1f343fd88a91176 0x294c25f48bb86e6 0xdcc45d84d51b1e) (w 0x110c45f4d978832 0xaec2888d969b33 0x15cc2d585a70f96 0x30545c34d9781de)) (q (w 0x365a60ac4fd091a 0x16cc6cc87c50816 0x111c0a74d978faa 0x6cc6c54d9b82ee) (w 0x3ec49582c30f9a 0x365c6cecd9b0e2a 0x36643e285730f96 0x1f543eb87570b66))))) (q (q (q (q (w 0x367e2058d89119e 0x36246cf88cf0f91 0x15d43a64da188aa 0x161c0fd89d69b47) (w 0x16cc2238d9702a2 0x278c3ea80cd0552 0x36846d187d70f92 0x365606684551b2a)) (q (w 0x7c1198d3110ad 0x37436e892b066a 0x2abc0f180ef01f6 0x16242bb884d0816) (w 0x2abc3b740dd8ede 0x361a6d2c0ef1b43 0x369e077840b155e 0x107206ec57501b9))) (q (q (w 0x1b7c46f86790ff6 0xbbc51188730fa6 0xb043e581b30f9a 0xaa42b989d71256) (w 0x1f546ca840b1b4e 0x2abc3ab49d781ba 0x369e26a88c69447 0x37606e89d70f91)) (q (w 0x233e06688cf1b45 0x91c03183a7166d 0x1f3445d8d8b1afe 0x34406b8da70f82) (w 0x3bc49f8b9f0e2a 0x1f5415481db0816 0x3342058d9d0f8a 0x1d5c4de87c50faa)))) (q (q (q (w 0x15cc2d987cb1b32 0x1f5c3ea80cd1b3e 0x365406e88cf0f92 0x37446787371b12) (w 0xcbc6bf40dd9b12 0x52c411845b00ba 0x102c0bb89511b0e 0x24ac42b8577109a)) (q (w 0x22ee2058da51082 0x1dbc467c0fb155d 0x22ec4a8c72d127f 0x116c3b748bb8816) (w 0xb0c2058da493af 0x38c075880f039a 0x23c440748bb9176 0x22ee45d874c9b0f))) (q (q (w 0x3626197806f15e5 0x230c119819b082d 0x13f432d85f11386 0x102c22c819b891a) (w 0x2ac28a83c89387 0x19ec0cd83e306a6 0x135c42b89c310ee 0x219c3838d891046)) (q (w 0x213412f8d4b04fe 0x67c2bb820503fe 0xc2c487876f044a 0xafc077804b05de) (w 0x1cb440781cd0586 0x21c407380e301d6 0x203406e81db0816 0x2ae45d886b0f3a))))))) (q (q (q (q (q (q (w 0x1d320cdc4551539 0xc4468240ab8156 0x223446284b08793 0x15d405543e38a26) (w 0x21c62d98d988157 0x2ac077840b1445 0x16cc6cc89bc9177 0x19dc46187c9082e)) (q (w 0x23162b9840b10ee 0x231422a8d970f91 0x22ec3eb80ef0faa 0x2ada45dc0ab01ba) (w 0x22ec16148c5946e 0x270e6c687cc9177 0x19ae3e5866b132d 0x1f2251bc44915e1))) (q (q (w 0x270c33587c511be 0x1f343ea85730f96 0x22ec0e781b301ba 0x21c43e449c38156) (w 0x1f5c2b9866b0f8a 0x6cc0e787cd1386 0x2ac3ea80dd1176 0x3762bb884c8157)) (q (w 0xb1e16782c70fa9 0x229c53940ab8156 0x1c1c43387db0cd7 0x215a13cc27904f6) (w 0x229e0d981cb1b16 0x2ac3f688a50edd 0xfcc1fd86da9177 0x7fc3288c029387)))) (q (q (q (w 0x2e1c0c481b30cf6 0x215c1a6889b1b16 0x14d413d89af09a2 0xcbc248840b0b6a) (w 0x1f6c04687068a6b 0x62435a81ff1807 0x29cc13c89ed0da6 0xefc2fd839684f3)) (q (w 0x21dc69d8b87038a 0x18ac43e82b30842 0x159424c86990d1e 0x352e197840b0ad2) (w 0x13f46a588a704f1 0xbac11e853510ce 0x1e740ed840b1392 0x7b45cf84bc84f3))) (q (q (w 0x14b426889af162e 0x226c42b84910b6a 0x7b641180ef0312 0x88c2a582e51539) (w 0x2952172c23d04ce 0x11542fd82e5038a 0x21dc69d83bf072e 0x21f4358816d0842)) (q (w 0x1a6434782330c56 0x7b443384fd0942 0xa9c0c4819f1136 0x39c0bb82f904f2) (w 0x76c20581210ede 0x10643ce87ed02ae 0x208c19780ef10d6 0x22ec05584191b0a))))) (q (q (q (q (w 0x14d40ac82228243 0x219c153819f0196 0x42417c8af304f2 0x2343b7880f0e0e) (w 0x52c02e808700fa 0xcbc3ce80e702ee 0x105c06b8a4683db 0x1784461888110fa)) (q (w 0x1bc4498c6f0bc6 0x9e6080832f0816 0x16d4172c4050915 0x8f46a542eb82f2) (w 0x222a25ec9c916ce 0x14d6205841713e2 0x17ee43e8a4718b1 0x128434c868f0c56))) (q (q (w 0x33406b82a70312 0x219c27e84bd0a6a 0xbe413c870705d6 0x1cb422781010ede) (w 0x1064411832f03da 0x1e7443581db0816 0xf145d98be483db 0x12f634083bf0776)) (q (w 0x18bc06b88810bf5 0x404205886d16aa 0x2e5452a453585f2 0x1784315831b18de) (w 0x21dc62c867f0c5e 0x1dba2fdc2f90202 0x34a4445c72d0a6a 0x1fb40ab812103da)))) (q (q (q (w 0x2f92090c8bb0156 0x48442041ed97a6 0x172c1ba41218e9a 0x188c31488c30bd2) (w 0x229e084876e9127 0x161a06ec12101b9 0x26be27281218b6e 0x27c626a85391739)) (q (w 0xa9a523c8a50ec9 0xe525cac0e71392 0x2dd41cc83cb068a 0x352e31c86b89767) (w 0x81206ec57501b9 0xac402e8d858366 0x1cac17d8101025e 0x2cea6c6c5eb0c56))) (q (q (w 0x70433e4d958202 0x22943b6467d86ae 0x36543148ae69b2f 0x276c0984d958b92) (w 0x367e33b8cae9b3b 0xf940aa817b0de1 0x242c3b5805d019a 0x1f343fd848d14ae)) (q (w 0x26f43e587c50816 0x1d5a6d1c7d5088e 0x16cc6d3c7d7114a 0x13f46d184d50b0e) (w 0x1f2422389af0fa6 0x1efc38a87cb0faa 0x1f326d1c0dd0156 0x139426a87d3182a)))))) (q (q (q (q (q (w 0x36a66d387be982b 0x8b46c780030361 0x1fec52e8b869b57 0x36a26d6c7c50f9a) (w 0x36126d4c0dd0156 0x102c44d8d8b0312 0x1fdc50284bc9b0b 0x102c35c86af0c56)) (q (w 0x2fa3fbc4fd0202 0x152412f83dd00a6 0x13f40d987f70a96 0x8146d582069b17) (w 0x1bc40bc8d8a9b57 0x1efc0ab8d890e6e 0x36ac06e87c90156 0x2e743cf87d30a22))) (q (q (w 0x10646c287cd18d6 0x1efc6d18101182a 0x1f143e589bd0156 0x36a42d985930816) (w 0x361606e87d50f92 0x121c22a85fb0ead 0x1bc42a4817907ba 0x55c6c487f70e6e)) (q (w 0x2ac3df8101182a 0x1f242d985930816 0x6cc27e80dd0faa 0x29fc3e985111b1e) (w 0x1746d68c6b173a 0x305420c8da91b0a 0x2ac3df8da30202 0x1f543e287cb137a)))) (q (q (q (w 0x1f542b980dd0816 0x21c46d345fb81ba 0x2ac3df87d50f92 0x4aa06ec5fb01ba) (w 0xcd448684170036 0x12341cb8d671b2a 0x4ae20581010cfa 0x22ea2fdc9db025d)) (q (w 0x1dba3fbc0dd05aa 0x113c175870704f2 0x21ac42084191046 0x2b7213cc72d0e9a) (w 0x105c24c80d70a02 0x19dc31588c30466 0x4ac1a98be50cfe 0x1234080840b0cfa))) (q (q (w 0x19f61de8cbe8257 0x13f420585350979 0x55c45a888a897b 0xb5405587ed03b6) (w 0xef42a5453581ba 0x1fdc29a488b8a9e 0x1fde05280368a6b 0x344a45dc40b1b41)) (q (w 0x4c24edc3491856 0xd3c52e49e793ce 0xd2461f4a5d9a76 0x102c52e8d67072e) (w 0x276c62c894694bb 0x29740318d67072e 0x12f24edc4150816 0xffc3ab87d3114a))))) (q (q (q (q (w 0x276c3e284430902 0x12f622a87d50f92 0x12f42d98a230fad 0x1f543e481010816) (w 0x3743df88b50e2a 0x14d40ed80ab02ae 0x2c6c01e8c7c897b 0x18ac18d81310562)) (q (w 0x316433f862f0bc2 0x105409584bd10ee 0x4040ab80d101ae 0x1efc0ed88b50e2a) (w 0x2d5429a80dd0156 0x76c45a87150202 0x1f2c06e80ab0f7e 0xe0c09840dd8a6a))) (q (q (w 0xe0e17c87568257 0x14d405587bf01ba 0x2ae29a87d50ae6 0x172c35086e30b39) (w 0x115c28f841d0cf6 0x111c4d740dd86a6 0x14d607d876e897b 0x215a2cecb1710ad)) (q (w 0x2e1c0d98347167a 0xbe443e89ef17ca 0x1bc098876f0bc2 0x213417584dd0e0e) (w 0x10644118279089e 0x210415481570816 0x21ac396874d0202 0x119423586da84f3)))) (q (q (q (w 0x276e2b9884485d7 0x1e5a4f7c449117d 0x2e1c44d86771186 0x1e5e246832f0816) (w 0x197c20b82990939 0x2f5a24ec8c30466 0x288e1cb818918a6 0x1745c981b303fe)) (q (w 0xdfc1bc8aab008a 0x1e5c24e864d0d3a 0x215c197834d091a 0x139c26885571046) (w 0x155e40680ab0816 0x2e4c0d98a230409 0xde4555804500ba 0x1274326869d06fe))) (q (q (w 0x102c2468797069a 0x21aa511c32f0156 0x242252ec5b51176 0xe5c2e18c530332) (w 0x25744c449098cb6 0x257622b8349149e 0x2626082810b1212 0x2974077892b0fda)) (q (w 0x208c1978a2310ae 0x16242ab880d0816 0x155e05585b510d6 0xa4422b8caf0eed) (w 0x19a40cc8b2f10ee 0x105c486890b0cee 0x12342c4840b093a 0x22c3c44add81b2)))))))))) (q (q (q (q (q (w 0x32bc1a380c3071e 0x20340ed84190842 0x125c2c840c38e5a 0x174c443838f8546) (w 0x217258dc67f0cee 0xcd458d88770186 0x1cb406c8add065a 0x1624055880d0816)) (q (w 0x25b642e896c8187 0x127436e8ab70edd 0x21ac2c480ab0816 0x2c6c4b64b2f891a) (w 0x1cb406c80ff11d6 0x2cbc19683351a2a 0x2034055840b1176 0x32c24b6c86b0b12))) (q (q (w 0x21dc2108457007e 0x102c2f18677025e 0x221c1c78920965f 0x364597838f91fe) (w 0x2c240bb874c982b 0x40449587ec9857 0x22ec0778c2b0e5a 0x21ac426896d10ae)) (q (w 0x155e2da884d0aae 0x22ee197840b1311 0x1b244b6c2ff1af1 0x174c1518cdf0332) (w 0x262631886dd0ce6 0x36407f882f082e 0x297445d89010e5a 0x20342058823065e)))) (q (q (q (w 0x29762da886b0b12 0xbec1a38a450559 0x30fe4808d2d051a 0x30fc39680c31829) (w 0x1624055880d0816 0x225a061c4e706e6 0x2b94146832d019a 0x30564808d1502ee)) (q (w 0x262620b89211311 0x30c0778c1512a1 0x16d4435840b0e9a 0x21342ab80ab14ba) (w 0xd3c0698c948187 0x1ad421084170782 0x1b44369887d0cda 0x27b453981990d96))) (q (q (w 0x155e20584fd065e 0x10841e0834f1929 0x1a3c119887d0d62 0x242c24c80d301b6) (w 0x102c19785570aca 0x2b0c3f6455789fa 0x55438d80cd0ede 0x24c0bb8bf102a6)) (q (w 0x35124f6c8231156 0xf044f6872d01b2 0x21f435a842110ee 0x1b2c369874d0bd6) (w 0x13f42058a730dae 0x2976055880d0aae 0x108443b83c11a89 0x187443e86b50bd2))))) (q (w 0x30fe14e86150c36 0x27b42b4872d01b2 0x1d34406855714ba 0x297620580ab09fa) (w 0x105c38380cd1835 0x27b40bb832f0fb6 0x1ad4368866d0816 0xc1b8da6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(16,886396201694690895436865437737),(19,7969822190145161576581),(20,8560118009301034123397),(21,7969880750134456926341),(34,1612345298024325127),(41,13825794191),(48,10330568516986596392967),(61,72846340893919642727358599),(76,900812294652559497),(77,15237582624165011775561),(83,65894021054729772913016965),(85,92915846799412),(93,1121523314164293758),(97,636376142485859156256426377303),(110,4685936913318104653886),(112,65289927187903518518485139),(118,98966516703367),(126,3456759802610970293228846808983953707041439748),(134,16322454054790491575328774),(144,9187564043776003080376),(145,1616832403098599432),(149,2951807851951399550984),(159,548888),(171,1491011),(173,986374640124461203),(175,314473646016437487651898409001),(176,1657386792661942313),(180,6383316631413488566420),(185,15385134050509878386741),(190,28317776298909169624835092882556359134184931999748),(191,9445881507353825304736),(192,1040449724912705683),(193,1040449723704877209),(201,1603336999258103813),(205,140200484135007),(206,10773348923201055662084),(212,828761848849604741),(214,810742502202318980),(215,1026919682631073957),(216,1026919682631049348),(225,262460819745340580137078677510),(226,10847144907794660253702),(227,970634455073768626038872539142),(234,8560329690579020873862),(235,1035923583082487942),(236,1035927981531652230),(238,108202919603131817482592293),(240,8302034751047589240992),(241,1720444884831887391),(246,255045269985471697525504524313),(249,9408911456361258516642),(250,26389956952072),(251,314473646385412919117069566022),(263,1751958533056086060),(267,391847256133115929),(269,12685050031),(270,34156065465173959321722926),(272,4685981958109397442613),(273,102266259734690),(275,21475205157),(276,10920963408737201324040),(281,3416421),(282,34156213174253781957345348),(284,1067448230181314708),(289,59488956659663841706005026728650768388),(290,10847144917140509089798),(292,6896266878035060950692129249738756),(293,126941269622481847775969294),(299,1144045712428351662),(305,38387896287284599256899625),(316,5030634329257076483276211967680567),(330,1396163716931960851),(355,101717107875892),(357,1121498015665127448),(370,9445818456959041667217),(373,1148554259522642124),(374,77380144799411771630887057),(385,262472003194705813433917751340),(386,981897982156128310),(399,80273342496835),(402,1333088032106094600),(404,887298196832829572),(405,896305396087570564),(411,9408924968812025217169),(413,16711942244),(415,125358017413317),(416,112163609419908),(417,125357748953220),(418,125358017388676),(428,12027664488512367419398),(429,12027736546106405347334),(437,1035945575865450695),(438,963883583378350214),(439,1035941177416278150),(440,1035945575865442438),(442,56831393532348857358355299704114429972),(445,12101519019901194911752),(446,572019281996062790),(449,98960274808884),(451,126041880375618785197236244),(455,1878068121601220628),(459,224307486244930),(461,923326993851793540),(463,932334193106534532),(465,15237474523479968129046),(466,986377388634980484),(467,1328598175166021636),(468,80273342496875),(470,9445818464106941358256),(480,1657386792527716423),(481,70126110225834137407889544),(483,7933005284632488460420),(484,9371783760142495236259),(486,1153045214162182304),(497,4685981958109665935398),(501,1824019427172663312),(510,72845344589573134576918664),(518,187470289600532),(519,12618036865012607426579),(520,13245334269153927553118),(531,163279154626568),(535,8302034750497363517593),(549,633900564306683885593407455384),(550,756652568838610967),(552,2695489),(566,1148538315999994054),(567,1148536666665377990),(568,59485042142221567771490256506192969732),(583,222108194734179),(590,126035018155296520531378229),(591,218259904036963),(592,1603343596529418276),(601,1076488417469587590),(602,7969961814377993674887),(606,9187564039924960534681),(608,8781695141207319584934),(610,1148550411634647238),(621,8892362091551219982469),(635,38387896287281850478157897),(636,1387164214124494889),(641,1639371844329701420),(646,16108069005),(647,130307430383788),(659,33854018603831621241552942),(660,14462814868921438027822),(661,13503584176538181550126),(666,136345280520215),(669,1080995317645164718),(670,1144046262788145326),(671,1144045712428294318),(678,1657386791655301168),(683,279806489139349885993846480918),(685,1720480069539733607),(687,4685936895723636596744),(696,11843170023428594368520),(701,549501283724673072),(710,1720444884026376251),(718,9445881519999886803046),(721,197370860937317),(726,9445881516150522241214),(734,1751936540138848260),(735,11437553313091718209561),(736,213862125781058),(737,1787965337157812228),(738,139654687866980),(739,1823994134176776196),(740,1842008532686258180),(741,3514711),(742,229251731570708),(743,1896059428487610376),(744,549498531724279828),(745,3547445),(746,1860056471401062438),(749,3481873),(750,12619050174929168834568),(751,2629943),(754,3449113),(756,3514649),(757,3547417),(758,1396185707164639254),(760,3252517),(763,3252519),(765,6937351691901245574964989965533191),(768,3449129),(769,1771072099553237975048),(771,3547433),(772,216061149036610),(773,1783483730447679532),(774,1819512527466643500),(775,1842030525603495980),(776,222658218803266),(779,123151140986903),(780,26389956968468),(783,14056905428455328612372),(784,1116922946707988488),(786,3449143),(789,3547447),(790,224307217989731),(796,3547457),(797,9445881511752878506183),(798,6198813158030546354216),(799,32040223919922773024587780),(800,3187015),(802,3252551),(803,3318087),(804,61146779985817221543026281707267473412),(807,3023177),(808,3481929),(809,3514697),(811,1544795152240623686),(812,22817562677),(813,217710416478274),(814,756685010740740136),(815,1878068121400131634),(816,1945622115810689074),(817,32039744282058308683579410),(819,1026900988382969956),(821,202868083531877),(822,3449173),(824,4169419069305263521812),(826,2924887),(828,3449175),(830,4095654610459075035152),(832,4649056940367345631262),(834,900800198816596040),(835,1143994578694602878),(836,1080944183911415920),(837,963850593599782998),(838,819735405523927094),(840,3468379737509561810952),(841,3449189),(842,3481957),(845,31133566489232895031689224),(847,3449191),(848,3481959),(849,13245091046183726817305),(857,4169450589554852831249),(858,3481969),(859,1035908187637710950),(861,1860053722890649650),(862,684627416702812184),(863,123155101302916),(864,810728206269186100),(865,657604719426961424),(866,968375087236669593),(867,1878056574514536489),(868,6247244621162274576897000062631940),(870,4685720713594532995080),(871,6247244621162274576897001472032774),(876,3137845),(877,136354073264332),(886,62129185398825),(890,9187518998432269648040),(891,4706053878899433496267874852995204),(897,229252738228249),(903,9445818456958035009689),(908,1148550411231887567),(909,1116993323170717828),(916,13614192578988086059081),(921,1396163716932059167),(926,1544768760739938326),(936,72846340934452039239540872),(942,80273342496798),(949,32644723813294625893433412),(953,9187518998432538239112),(955,224307687571522),(957,8486475169636828758163),(960,9408924972660719100111),(962,96723511387633341406388425),(964,9150490364358582894632),(966,13134545706772720951337),(968,900803498021822473),(971,36876037982436770015780886),(973,1030043493346195127218651938889),(975,1153061707843379407),(980,1148541615004549255),(987,1531279404146696212),(993,21476401329),(1000,881501563282706316697627066372),(1004,8486502191785355886792),(1005,1657386792057905169),(1012,169328750534692),(1017,72846082639502610793832584),(1019,59243748473242993550229637),(1021,8486403092793753395252),(1023,122060287959175),(1025,14942340133497879412767),(1026,24763678768),(1027,8855473082259450224692),(1029,1144039663100477509),(1031,136349240836228),(1033,139650191056927),(1039,1396149973305188390),(1047,1878056574850080793),(1054,2150098843603384418180325745795078),(1060,1333121018059104264),(1065,4132548098606896791568),(1070,15053115179580162498626),(1072,8302034751047320469649),(1074,17613609726801645310645872814238875652),(1078,21475287071),(1079,12618036868861838114889),(1080,9408960997607635091625),(1081,210015244501054),(1082,1720444882952577055),(1083,188022797295638),(1084,169328750534681),(1085,169328482099225),(1086,3383639),(1087,2810185),(1088,3383607),(1089,1657386792527724585),(1090,279253417023709206),(1091,3416445),(1092,7564052382712138514580),(1093,1657386792527716400),(1094,1720444884228038718),(1095,8043501078399339872396),(1096,2810137),(1097,770030744659466982855438155796),(1098,1860056471401062422),(1099,369332556396904468),(1100,1540282755446104086),(1101,3800484190580187103254),(1102,11437373172956055117855),(1103,3383679),(1104,3137917),(1105,1540278906014588959),(1106,69824827285535),(1107,136345280765975),(1108,1612349146651205702),(1109,14563876936),(1110,14563213336),(1111,188571747647508),(1112,170977615298580),(1113,192971404853314),(1114,101715093651496),(1115,9408961001457536663736),(1116,3121461),(1117,2576128493480677651996852024156183),(1118,2548021),(1119,9445854480807251869865),(1120,9445705844418704375838),(1121,3416405),(1122,572004986935361567),(1123,1044962120432017577),(1124,238047824592932),(1125,20737146928),(1126,1040450275608436886),(1127,572004986935042073),(1128,628929156780395609567706202184),(1129,1720444884831944759),(1130,9445854480807251845289),(1131,3137857),(1132,72846340934460285912662152),(1133,572019281996062758),(1134,279252317176627220),(1135,1121528813467541688),(1136,101715295805480),(1137,30528992813381748808515604),(1138,9445818456959042003104),(1139,1387138925356941337),(1140,38387896287284599861264464),(1141,15089828501747556081668),(1142,170977749499935),(1143,3911061060685136248876),(1144,828762948092739719),(1145,136902620020788),(1146,13422362676),(1147,1121514518205350023),(1148,1396163716932083743),(1149,8560262140434176327816),(1150,105015844151461),(1151,3416373),(1152,101716168220726),(1153,238718269719232532),(1154,631424382328704122711700668568),(1155,3025572302003441532948),(1156,17614319670565847140027574413489750022),(1157,3984951637365200814100),(1158,3726683700737352171540),(1159,1148522920622260386),(1160,25703202864),(1161,29140413972516),(1162,3514709),(1163,10805780510),(1164,1044936279962443912),(1165,3383655),(1166,2941285),(1167,1607841698397339686),(1168,229252738228244),(1169,4685981961960037007408),(1170,70126220762169645747732615),(1171,1144046262788087982),(1172,77380144857964063808397509),(1173,1040432681274646678),(1174,122060488810643),(1175,572019281995743280),(1176,10920801280799883444249),(1177,689133764974657566),(1178,101166009729078),(1179,9371635123209427206198),(1180,25502253115),(1181,963871487609299096),(1182,3121509),(1183,1116962532415389721),(1184,15237506057473788264470),(1185,175925551824927),(1186,1396185707164614694),(1187,3375166),(1188,69822679760934),(1189,3121200),(1190,2793769),(1191,2531625),(1192,1116976278995132498),(1193,21475762193),(1194,65288783381671362859958405),(1195,19931840560),(1196,100616455241791),(1197,833265998702510121),(1198,572004986734059575),(1199,1724930340168548422),(1200,175930383663135),(1201,3449161),(1202,3137847),(1203,38387896201690914952200230),(1204,684594975807307799),(1205,154487692648470),(1206,1720550988039798831),(1207,421967749342159458715783104809592705564676),(1208,169328482099236),(1209,1720444882482872351),(1210,1603349094557589540),(1211,180875166253076),(1212,108210298332287599078989862),(1213,1396149973036736550),(1214,423386195406536724),(1215,2810167),(1216,1720444884228038750),(1217,1396185707164639270),(1218,279253416688271382),(1219,14093884496544566927454),(1220,21103969149531001717157855462351339526),(1221,34088417640468),(1222,34088551882772),(1223,3137893),(1224,9445818464106941382829),(1225,175929444253737),(1226,77380144857964065150599372),(1227,102767107193236857987432468),(1228,21542944876),(1229,8188166192),(1230,69822679785510),(1231,26297162157928486757777430),(1232,1121523316177813670),(1233,208915397484589),(1234,117657945956485),(1235,115466435870717335912824881),(1236,93700606277005852295995423),(1237,136901278072884),(1238,136903559774294),(1239,9187564039927108141225),(1240,1261048030589820948),(1241,1080989268317151304),(1242,1261030437330010129),(1243,118761685434463),(1244,118761684983831),(1245,12101392913613734617113),(1246,1026930678283411508),(1247,1026930678417629238),(1248,136902621044868),(1249,1117016417277452433),(1250,1080973869248716869),(1251,1711563578719117380),(1252,851279847053607069),(1253,140203706007647),(1254,1477236208484032582),(1255,122060287959063),(1256,153940822007828),(1257,2531609),(1258,175929444253741),(1259,136347965448279),(1260,1932099770848452678),(1261,136904633532516),(1262,1391682107537244198),(1263,13208364209366475923529),(1264,180871340670984),(1265,98966516727829),(1266,6936696433976766767237),(1267,279249566853939208),(1268,93695551328666361425813529),(1269,1720444882952634419),(1270,5030594710340116095181738765516853),(1271,9445854472559773687961),(1272,1148554809680715945),(1273,3481897),(1274,1771072098453726330888),(1275,1265559329550417942),(1276,391851654179397652),(1277,1013428677844263110),(1278,1950087779065298969),(1279,187468410437652),(1280,2629913),(1281,1013430327178879174),(1282,1396146123605008409),(1283,117651435364375),(1284,8855256872091256037399),(1285,819702964561322007),(1286,100064081469494),(1287,175934075297846),(1288,1540278906014556182),(1289,176473294159880),(1290,26389956968456),(1291,1157562006184059030),(1292,10920927384338228887560),(1293,62870636653085369849487502),(1294,3407934),(1295,900767759061950487),(1296,972895730301067411),(1297,38551344259590241648698860067319521346),(1298,9187564043226247266488),(1299,7674552683927042113669),(1300,170981641928745),(1301,31133566412661804285370376),(1302,1117010917370028164),(1303,1396146124611698719),(1304,13208364209366677250121),(1305,34088417640484),(1306,33249260460539738727956502),(1307,75263048690883548272599190),(1308,103915929829531),(1309,8560262138227098968133),(1310,9187383865151929393300),(1311,175929444253713),(1312,21475172369),(1313,819734304602374193),(1314,1400667318371532822),(1315,1026890540740436023),(1316,9408960997609044639952),(1317,999917878961954969),(1318,4685981960860659859504),(1319,210015244501047),(1320,103372308197990951555842121),(1321,109413756493959),(1322,1396163716931960863),(1323,32644723813290777401393160),(1324,4685972950910142726188),(1325,13209409044479287418887),(1326,41210631867106229907850537859333939222),(1327,34156213174254881468710950),(1328,69521204589656107308613785),(1329,1855545176266244144),(1330,7969822193993922060423),(1331,1819524075560099884),(1332,1607847196761096240),(1333,77380144799408473029337248),(1334,9445818456959042035872),(1335,9445746396066469306528),(1336,65289410679057909577621637),(1337,208915397484645),(1338,130857386434599),(1339,127001042673703),(1340,140754602934383),(1341,101167351193623),(1342,8855401035659521876039),(1343,127558852092039),(1344,1873620046371766342),(1345,77380144857962415681773744),(1346,1040432681274491015),(1347,255041945254959779763485720598),(1348,1080963973643952151),(1349,13208364209365737611302),(1350,5192928280799654395763060313964678),(1351,140754602672239),(1352,101167352111254),(1353,572017632124321840),(1354,1612349146651205670),(1355,1148541614534877334),(1356,89467521238471766960316424),(1357,13577375657532561612848),(1358,140202632265839),(1359,131951059410985),(1360,29058646064),(1361,101167352037439),(1362,1026940575633997924),(1363,9408668240540165488790),(1364,72846082459336082153635976),(1365,13208332683068834390054),(1366,4686022481711024300054),(1367,572004986935042070),(1368,69824827228191),(1369,572019281861615652),(1370,210015244632126),(1371,210015244443679),(1372,140754602934335),(1373,93701196901639459355156502),(1374,16711385140),(1375,77077913371508819166044296),(1376,3210012722242485739540),(1377,391843407708020756),(1378,6752265019837868179496),(1379,4685896380920115945494),(1380,6752319063033396625460),(1381,1071984270166646953),(1382,9408924972111030050985),(1383,136343133036567),(1384,118761684787223),(1385,2150190453584585897409895756611588),(1386,1333157302144147492),(1387,76774722469722402436710526),(1388,13208364209366676987945),(1389,77380661380305078736593041),(1390,2576121065840441917197204358111254),(1391,21475762217),(1392,202317723689008),(1393,2941237),(1394,68009493705636830541693076),(1395,1396149973036507155),(1396,153933708468243),(1397,1657456062095818800),(1398,16643514423),(1399,16644038719),(1400,65289410679062857581273238),(1401,4169419064357461041160),(1402,13208440776058035019846),(1403,3547184),(1404,12101519019901194674201),(1405,11437229051169969717255),(1406,1144034165945630846),(1407,14647975838707683155993),(1408,53175367061162517051377537936527605766),(1409,11437553313092724842521),(1410,70125667467947571359850649),(1411,1603343596663906372),(1412,68009493773195773224362134),(1413,3113067),(1414,208915733028965),(1415,1261083213888143380),(1416,1720444884831576111),(1417,1013431976378949785),(1418,1040453574210543817),(1419,1153061708514517214),(1420,195720251220004),(1421,12655015929249259757588),(1422,2941239),(1423,13208332681420103868489),(1424,77380661380308928101482672),(1425,1603340847884836932),(1426,945824577319936419376008642604),(1427,1071984270166909129),(1428,1085498367583903945),(1429,1148550411634532553),(1430,21475876923),(1431,69122431909309408300100364042254860308),(1432,108312969494662),(1433,21475319839),(1434,1333088032240345093),(1435,10846928735012546469897),(1436,10920927381589449711621),(1437,235846922059796),(1438,9408924972660920205478),(1439,175925082054687),(1440,195720251220036),(1441,33853944816854226891718700),(1442,1819512527466668073),(1443,981902380337037398),(1444,1445725307562344510),(1445,279249567927812104),(1446,1148550411701772486),(1447,9445881505702342918306),(1448,3137598),(1449,69827176415294),(1450,34086538362900),(1451,176473294143496),(1452,1860056472475123774),(1453,1612356293946564646),(1454,70124486763719268796407943),(1455,70126220906306276918108296),(1456,55616823422432118175875205),(1457,176481749901320),(1458,279245718563225617),(1459,8188166206),(1460,1445685719036272648),(1461,1878060425020194884),(1462,1080983771162443888),(1463,571987392802979862),(1464,67624126308374),(1465,70125667467947571359654023),(1466,70126110225834137407783044),(1467,8560262142083443769477),(1468,70126110225837986101665990),(1469,3800308532600855928854),(1470,3800308532600855928840),(1471,1860056473280561214),(1472,9445881515601102094542),(1473,8191327264457543311495),(1474,210015244632158),(1475,12618036865013211799574),(1476,119989097627488584571437060),(1477,175925014814737),(1478,1396146124410314777),(1479,12027664488512367419431),(1480,1396172513025081391),(1481,1612345298024800335),(1482,55617266207344130883035289),(1483,21475205137),(1484,228700096479252),(1485,96725502829749450922336293),(1486,1148554810150944999),(1487,122608969900183),(1488,828762947890700311),(1489,77379554490087314904653984),(1490,1724945734069534770),(1491,9445746394416664518809),(1492,229256362598501),(1493,210564664926309),(1494,1035950524204638342),(1495,1657386792661884945),(1496,1540353673946349638),(1497,70126110225837436143992964),(1498,1711563579054661700),(1499,77380661344274631443931270),(1500,633902377732297789585852268678),(1501,72846340934460285912645768),(1502,68008866462291280396451976),(1503,7969822202789545279623),(1504,65288783381669163501232261),(1505,972895730301067417),(1506,9408961006405808750776),(1507,13503584176538181550119),(1508,13208377720165357969481),(1509,14093884491596093440062),(1510,7969822190145161560199),(1511,1860038328989663254),(1512,508966136889983024),(1513,1544791303614152742),(1514,75264192600710592740270276),(1515,3800484187831408033812),(1516,77380144848956865694474416),(1517,1616862093402554430),(1518,1603340847884836900),(1519,77380144799411771631280288),(1520,77380144799411771564171424),(1521,1400689311288770622),(1522,12617964804669589348377),(1523,122608030015634),(1524,70126220762173494038659208),(1525,169328482099220),(1526,1148541614467260566),(1527,238045945315348),(1528,65288783422205409042309253),(1529,1441214006856851487),(1530,574474002143936741095100186757),(1531,65289410679057909309161607),(1532,115466436739914813378797630),(1533,572019279579766837),(1534,9445818456959444771017),(1535,65288783476248604302254213),(1536,20871307295),(1537,911198828550544612315533975625),(1538,65289410679070554162667655),(1539,262474118076966323544475885574),(1540,71637415128356456089854150),(1541,77379554490087314904318097),(1542,2924853),(1543,188567922065428),(1544,3210102802479491235860),(1545,391851654179627033),(1546,40047557412889227144659269109294972981),(1547,4501446951832146821140),(1548,64987179224159200287596694),(1549,4248629557816339042707330093585360785001603125),(1550,9445818456959444689056),(1551,29059063849),(1552,34088551858198),(1553,30239925461014),(1554,30240126787606),(1555,175926021529617),(1556,8523409192380991725769),(1557,74961702756264869643886742),(1558,68010047175511386971357332),(1559,16710926403),(1560,1724939137335443526),(1561,1148550411634614494),(1562,1153045210403168337),(1563,9187564039927511056592),(1564,1720444884832075831),(1565,126035018141776923609833493),(1566,9445746397715736273049),(1567,1405100773084005616042939307932943386438451220),(1568,314468810017979600957679714348),(1569,1261055728110968857),(1570,1153045214162190431),(1571,25568985136),(1572,1144046262788145329),(1573,591805464962424588981524570308),(1574,7261914757906635710466344683380773),(1575,886453927976558133305177079814),(1576,9445854480807251861673),(1577,1842008535035191302),(1578,981897982155882520),(1579,1013429776953188487),(1580,15237433991081979469849),(1581,762603103612003379225500467206),(1582,1040457421293019305),(1583,70124486763723117422649479),(1584,131957436235919),(1585,3468379733113528819743),(1586,21475876895),(1587,8523538463),(1588,9445854489604955504793),(1589,140204444623079),(1590,1603336999258365988),(1591,1261055726500126728),(1592,828762948092764295),(1593,72846082459332233862955144),(1594,1261030437329993745),(1595,1121524411662123108),(1596,8560329699376321839238),(1597,1116979029519540358),(1598,252559716987521837668862312452),(1599,262463237744553761983627837444),(1600,13208332681418627137543),(1601,34088417640473),(1602,8412679160296561352741),(1603,55617081717386495296479377),(1604,3911061060684800499718),(1605,6247229765881803170348101124898822),(1606,65288783422205408773849233),(1607,14093884489945752133694),(1608,5030572427419925521217902966153362),(1609,123159933731020),(1610,3911061060682451566596),(1611,4686022490505305563183),(1612,999917878961954963),(1613,11363649242107862130708),(1614,631421661064923781390836826246),(1615,423386195809214484),(1616,1044962121572753543),(1617,1860040527677186103),(1618,11437373172956055117849),(1619,963883583378350217),(1620,14647012061239258005510),(1621,1148550411634647206),(1622,10920927384338698674184),(1623,8296352310013454361379438493581316),(1624,32040297706899067997011974),(1625,968375087236694169),(1626,7969822190145161552008),(1627,11437445230550093045801),(1628,4685981958111746310192),(1629,945824577910272755534022524972),(1630,1261037034399776776),(1631,3911074578082027814928),(1632,34156176271745788752117806),(1633,14094852773211485651023),(1634,1387164214124421140),(1635,1337624618357661737),(1636,1035941177416278183),(1637,1387146621938204677),(1638,208915397386285),(1639,103374078441400680801665031),(1640,1657386792527724561),(1641,423386197285658649),(1642,77380144857966264442429585),(1643,13134545706773056495657),(1644,98966247292949),(1645,9445881514498637349038),(1646,810695765172363287),(1647,1387164214124453908),(1648,72846304040972138493558980),(1649,9187491977934352736390),(1650,72846304000435343800713412),(1651,2150190453584401461496005454520324),(1652,4021741525127057809414),(1653,4685936901771420409904),(1654,14905446623357811671084),(1655,279808000481163905360227418156),(1656,824258248752439446),(1657,262469585158621664735882526726),(1658,3468379737509964488712),(1659,1044962120432017543),(1660,227056332455986),(1661,1387137825308483604),(1662,1783483730783207455),(1663,56826646970648284226376762760299274261),(1664,9371594577064925405193),(1665,59485184138905807599756631675460984836),(1666,104465954168995),(1667,12101455965657785245703),(1668,684626311486185496),(1669,65894058146388948185825332),(1670,4649056940366875869214),(1671,14905446627756328017964),(1672,9371959419221405409406),(1675,981897982156111924),(1676,8892375604548789969060),(1677,1085493417432424617),(1678,7261414636175578054418857407823902),(1679,1914091971422289968),(1680,981897982156013608),(1681,819754098428919829),(1682,886453927976544622506294968343),(1683,59243416400319521383055493),(1684,68009493773202370898141337),(1685,123157383151637),(1686,8892344063958369771673),(1687,12617964804669790478343),(1688,1603338098971279396),(1689,11438125309280345579573),(1690,1080962876816883733),(1691,1026904284635504661),(1692,1026919681288339477),(1693,12617964804669790674951),(1694,9408668240540165521570),(1695,65288783422205408773832849),(1696,8301845569623447470096),(1697,1261055726500126740),(1698,5679386681952407127552235848015892),(1699,32039412209135384929861663),(1700,1008892638462648454),(1701,3023169),(1702,32039412209135385735168031),(1703,1022653333537124185966379417637),(1704,5152187652345000851594696985215030),(1705,1153061707239252167),(1706,9445881510102470025350),(1707,65288783381671362860073107),(1708,56494218264863219418957563285276344326),(1709,1387164214124494893),(1710,1657456062095761425),(1711,123705863905296),(1712,32039412240663882198302726),(1713,756674562762661928),(1714,1720467425155801128),(1715,1842008533156143110),(1716,465562775817001835550453265535561078325268),(1717,14093884496544566591535),(1718,455616946817532563767106797622),(1719,557128332270388649966128660510),(1720,12101392913613734469639),(1721,6789090952340601815061),(1722,122115602805093649527742570),(1723,9445818456959444705440),(1725,13577375657532561162287),(1726,841831266273895720851660513286),(1727,31133308234820811101863944),(1728,574473093789347045242760929446),(1729,68009493705635181274251412),(1731,74960190042177784555651204),(1732,508962288129220625),(1734,4828438045105468270670344912664865656831139860),(1735,75264155630653002701127814),(1736,76775645027646453677670566),(1737,1873537581858717704),(1739,1080933737074188343),(1740,9445854485755054194857),(1741,75263934134592488791523476),(1742,846844688952788766475218501639),(1743,8438495061204280295303905735229444),(1746,1116975729239318610),(1749,338959789750933655956196196517401809174664)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x306c689c5350e59 0x300c0a54c1b81de 0x242c11980cd0d62 0x27b40bb832f0932) (w 0x159468984fd0816 0x29740778c1b0b22 0x219c27e80ab0e9a 0x36c3244a5d8b26)) (q (w 0x1084246804701a6 0x1aec35a82af053a 0x1b4c31585d310fa 0x102c53986d70d96) (w 0xc0a324c28d09fa 0x108443b82f70782 0x21f435882ad1ab6 0x1a3c119862b0ba6))) (q (q (w 0x13f420584990d32 0x155c3248565051a 0x21dc1e086808607 0x186c43e86b50842) (w 0x1054561829d0c2a 0xa3427e840b0606 0x17743ed80748607 0x448488230bae)) (q (w 0x33406d84951b06 0x258c35a829d0536 0x1b4c2e9887d0d76 0x29cc36b86cb0da2) (w 0x102c3a6880d03b6 0x1d6055828d024e 0x1a5c1ef834913b1 0x102c19784991212)))) (q (q (q (w 0x229c181449589fa 0x2ac2c9880d1202 0x17765f786d68baf 0x17742c88569187d) (w 0x1aee05580d90816 0x99c1cb851d0a95 0x6640cb86c911d6 0x1b4c30f85d30d6a)) (q (w 0x182a480c0ff0dae 0x14d435d49d984ce 0x13f440685d70e5a 0x16e452e85d78b26) (w 0x30e42680c310ce 0x366c5f7c0ef155d 0x102c066874b0eda 0x2c244e284169807))) (q (q (w 0x2abc36e80ef1186 0x1d2c0bb876d03c6 0x2716434840b1806 0x300e3a781771aa1) (w 0x155c3248d6f1ad9 0x2ac48b814f01de 0x306e093813f088e 0x28f407785571049)) (q (w 0x78c3a781771b36 0x227c093813f1836 0x306e0558a730d96 0x107261fc2671af5) (w 0x1b2462088ef06aa 0xd5614e828f187e 0xa340cc832f1806 0xa7430f841719be))))) (q (q (q (q (w 0x19b435a8c1b019a 0x1b4436985d310fa 0x13f453986d70d96 0x4fc055840b138a) (w 0x33448549c5824e 0x354449b832f029e 0x12544684c0397e2 0xc0c07781050216)) (q (w 0x13f43a781771806 0x27142b2858910d2 0x102c0938447027e 0x18c09748d18156) (w 0x26242f189c581fe 0x300e205832f105e 0x2b764908add165d 0x18741c885e9161d))) (q (q (w 0x125c21082a3068e 0x102c56e832d1636 0x1dda24bc5891806 0x21541778caf01ba) (w 0x2024205892b142e 0x28242d985b710d2 0x3fc4c483351636 0x102c24b80ef01ea)) (q (w 0x300c410844309d2 0x20242d988690b12 0x217206ec5b70156 0x102c5978877195e) (w 0xbbc2908c8e892f 0xb04364839710aa 0x3bc07f88eb1256 0xa743f58291092e)))) (q (q (q (w 0x174c43e889f1b1a 0x221c0c48199032e 0x164430f86d70d96 0x300c41084e901ba) (w 0x2024434872b0b12 0x16dc2d982971a6a 0xd3c6b840dd8156 0xcbc2ab88bb021a)) (q (w 0x1b44336865912c6 0x1b2c44f8ab701b2 0x42c63e410d94e6 0x1c3224bc9450442) (w 0x227c06c872f156e 0x26260558a730d96 0xd5439789010bb9 0x262420b8cdf066a))) (q (q (w 0x21f433686b50cb2 0x1b2c36886d30ba6 0x13f42058a730dae 0xf0469245dd8156) (w 0x24ac32d85f510b2 0x170c000891b0d6a 0x185430d83350fde 0x3bc08080f501fe)) (q (w 0x36435d829d1216 0x15942c488110e5e 0x37427e85dd0ad2 0x16cc0ed840b11a2) (w 0x85a06ec0ab0b6e 0x1cac3f5821785f6 0x125c324498990d2 0x36c691810d051a)))))) (q (q (q (q (q (w 0x55c14b81db01a6 0x1ad461f86d70c56 0x2ac2c48a730da6 0x6641aa410d89fa) (w 0x1ad4086861f19be 0x1b2c36985d310fa 0x102c2c48a730dae 0x43627e81570156)) (q (w 0x1fbc39781010605 0xb640ab8989021a 0x16cc05580dd059e 0xf2c1b840dd8b6e) (w 0x2bd224bc391072a 0x3740614649869a 0x2f34087866681bb 0x111c0bb8bf11b36))) (q (q (w 0xa5c0668d390e8a 0x107467988189313 0x230c33c8b09082e 0x41c36e86df01de) (w 0x78c557845b0206 0x16243fe81770eca 0x1d920f1c40b0e8a 0x26240f18723119e)) (q (w 0x2ac2d9884f0816 0x282452387e29413 0x3292504c5b3109e 0x1c8c17d81011126) (w 0xb3c16c87e31a72 0x3743fe884f1412 0x30c2d980ab052e 0x3760bb874e8187)))) (q (q (q (w 0x125a449c0cd147a 0x12640c4832d16ba 0x2826246809317ba 0x1b7c495867914a1) (w 0x2abc22d8ab701de 0x291e205876f1046 0x291c61584db0e35 0x102c2c985b912a2)) (q (w 0xf451a44db8186 0xdfc1ef85431afa 0xd342c8841506f2 0x194433b88871186) (w 0x150e2058b870cf6 0x7fc052822f02e1 0x12bc28881b303e6 0x7ce1a6856513be))) (q (q (w 0xc6428a85171a8d 0x27c3838275175e 0x105c4a8c32d006e 0x11dc0f989a30a86) (w 0x1d340bb80e51922 0x230c44386a10d6a 0x19fc33b867b0c72 0x43c5c38087034e)) (q (w 0x203420580ef0e36 0x1dbc43380ab0f3a 0xb0a0f9c8570b6a 0x291e0a5847783f6) (w 0x294607280df1b0d 0x324223fc47f148e 0x1d3423f81771aae 0x11fe41184cb03e6))))) (q (q (q (q (w 0x1c6c0f9808717e9 0x52a0f9c47f1046 0x2a8432a4a4794a2 0xb04528c38105de) (w 0x234383827507ca 0x5dc5238b0980ba 0x2c3e411834d0e9a 0x31745f483471611)) (q (w 0x2a9c0d18b0f10ae 0x1e74411847f03e6 0x1d320f9c5b510ce 0x7cc1b9847f93da) (w 0x14dc1b641f38156 0x11641798d4c961f 0x1dbc597cc9f16aa 0x36440686bb09fe))) (q (q (w 0x2cba5fac0ef0156 0x894406876f01f6 0x1cb406c8bf5154e 0x21ac2da886703e6) (w 0x2ac3ce80c309b6 0x136e49f886a83e7 0x136c396493f8816 0xfd436d44db859a)) (q (w 0x2fd644c829c965f 0x183447f887d1006 0xbf42f185e104da 0x2d54096861905e6) (w 0x219c3b78c1b81f6 0x36426d85b5187f 0x102c0f982cd0e5a 0x127a0f9c0ab101a)))) (q (q (q (w 0x197c2e5865b170e 0x2b1c311862908ae 0x1624146840b055a 0x34bc580449f85f6) (w 0x220447f85cb0c5e 0xbe406986230c52 0xa342058ac30e66 0x18e42e98b0089b7)) (q (w 0x19cc6b08d7c9603 0x42c082895d1602 0xa3420582fb093e 0x208c26d876e893f) (w 0x1fb4406849103b6 0x296c629495d8156 0x172c308829d091e 0x23fc42e865f0d42))) (q (q (w 0x188c313862908ae 0x162417d82ad158e 0x672247c28d0816 0x21dc4ea88030be6) (w 0x23fc2e5862f0536 0xbe431186291102 0x76c06d876f0e66 0x3bc146880d0922)) (q (w 0x343443b485d90ce 0x185443e8a5b8842 0x2174563cac3053a 0x3bc146880d0816) (w 0x123c43585b510bb 0x1fb4406849101de 0x323e06181f30156 0x4043968c1513d9))))))) (q (q (q (q (q (q (w 0x102c2c9848f0b72 0x1fb43a6880d0922 0x7cc4ae83730156 0x2b1a648cc8f0186) (w 0x102c0bb8ae5019a 0x2b1e146874d101a 0x21f42f4891506e9 0x21ec1bac6150c3a)) (q (w 0x2b1c39680d915cb 0x323c64888a7101a 0x2ac0f987ed12ba 0x363a0f9c0c30922) (w 0x2abc386495d839e 0x178c0974ac781de 0x323e011801b1242 0x1982648c8cf0ebd))) (q (q (w 0x2c04330cc530c5a 0xa3417d82210216 0xa5c20580d31a46 0x2fe2629c58902ae) (w 0x23fc36b86e50c62 0x42c082829d1602 0x2c062c4828d05f6 0x2b925fcc8cf0eb1)) (q (w 0x30a572c0d90202 0x125a061c1f30ae6 0x44c0d3833d17d2 0x24c27082cd0e36) (w 0x3346c1874c83e7 0x73c5558856993f 0x30c4204cf38366 0x210c55787629a1b)))) (q (q (q (w 0x3bc2d8840b1a27 0x152c177819a9a2b 0x21f4358831910ee 0x1a6434782330c72) (w 0x282650488388337 0x73c5ce85a1057d 0x1bf413a819b1412 0x22b42748a3d02ea)) (q (w 0xb6420c8557102e 0x13f43a18127027e 0x20fc3a180e50156 0x44c08788370d7e) (w 0x20fa0cdcd1501de 0x28263f088370606 0x34542dd85930336 0x2ac68680c301de))) (q (q (w 0x35220cdc127027e 0x22b4049815111e2 0xb643a18a23102e 0x162441c8127027e) (w 0xb6441b88431256 0x124c2c848f189ca 0x23fc443865f0536 0x24c45d88168927)) (q (w 0xab412f81b3040e 0x18c43118315128a 0xa342c482fb0926 0x102c3f088371086) (w 0x23c44a2c127027e 0x30c05585bb09ca 0x16ee0cd8d0d05b2 0x1a5c1ef89151af9))))) (q (q (q (q (w 0x295c24c876b0076 0x24ac41c848d069a 0xb64055840b065e 0x20fc27e8127027e) (w 0x294c1e1403b8b62 0x13a404981511a92 0xb640938817115a 0x23c401d855691e3)) (q (w 0x2ac41b883f0e86 0xee2d88127027e 0xf7c1a4864d1399 0xcbc2b289090926) (w 0x1256146840b092a 0x125440b88ad15e1 0x4140858109122e 0x1f8441b883f1412))) (q (q (w 0x1256093813f0156 0x16ec2c985b10076 0x343406182d90336 0x66e5ed8a948077) (w 0x16ee42188cf0ec5 0x20fc27e86170d75 0x102c2dd85930b62 0x16ee0618d0d0ff2)) (q (w 0x1c8230bc3bf1a89 0xec06188370b76 0x30e529832a8077 0x15941bf803d095d) (w 0x19ec2a186510d42 0xd342058d2f020e 0x107443f8378807b 0x17241cb845907be)))) (q (q (q (w 0xd342058415007a 0xea01ec0db01a6 0x76201dcd0d0ae6 0x82410281d9849a) (w 0x16ee17c8c62849b 0x195a478c4cb17d1 0x13dc1a6886f0aca 0xd243318d7c8caf)) (q (w 0x1b7c4618679083a 0x116c08181070dba 0x1dbc331caaf156e 0xb346d28c2b1046) (w 0x2104055880d0816 0xab424986228cf3 0xa342c4840b091e 0x22ec24f448f85f6))) (q (q (w 0x219c03a8b008927 0x208c4f68c9f182a 0x3bc082810b0926 0x19e43f6874d091e) (w 0x20340ed840b0b12 0x126203ac8410156 0xcbc3cb849f8b1e 0x2e1c33b8233091a)) (q (w 0x2a3c25846798816 0x69c10281b30576 0x1a8433c884d09ba 0x215c1a68b870cf6) (w 0x12c6077840b157e 0x1ad420b89a312a1 0x19ec31c88c3110e 0x150c5c3867f0cee)))))) (q (q (q (q (q (w 0x150e3a6880d0816 0x243c23280a5111d 0x277a052c5a90b4e 0x150c2b280a50a22) (w 0x19ec0bb80e50d42 0x23c442b8b870e9a 0x219c52e884d034e 0x1e74055840b0962)) (q (w 0x1dbc08780ef059a 0xdc2052c71b010e 0x2afc2738d2d0f02 0x208c0f9884d14ba) (w 0xec20c80a5115a 0xb3403a886b1082 0x1cb438d80870226 0x6245eb884c814b))) (q (q (w 0x73462f81ff09ba 0x52c06680df101e 0x215c3a6817716c2 0x2a9c140840b157e) (w 0x33ca0f9c2cd0f3a 0xd02091c32f0246 0x141c68d856307f2 0x7ec1a68123109a)) (q (w 0x21c49582c310ae 0x2a9c14081f300ba 0x48e1b982cd0f3a 0xb343a68177148d) (w 0xd34495885683e7 0x219c16681f31612 0x210403a886b0246 0xb34052847f0076)))) (q (q (q (w 0x29639688410156 0x172c67f8d2f1af9 0x188c31484591186 0x2b0c17c889d18c6) (w 0x7ce3b781238816 0x11fe3f6880d0156 0x219c2eb885d1099 0x22b441189ed11ca)) (q (w 0x1d4435803b08fe 0x2943f6874d02ee 0x1d639688410156 0x2943f6880d03e5) (w 0x2b0c3b741f38156 0x1d40f98823193e 0x2ac42080a50fda 0x170c67e40758e5a))) (q (q (w 0x7ce13a81f4814b 0x174c35a819706a9 0x1b5c369861f1636 0x102c27e8a7315ba) (w 0x187c647858901b2 0x36427e8a731202 0x2b3442b43558b12 0x20bc43e884d170e)) (q (w 0x102c09685e30bc2 0x9e43f6853501b2 0x164c055812706e6 0xf9c0594279927e) (w 0x1c1c020803f013a 0x170c2ec866519be 0x196c2e0863f02f2 0x115422c8421120a))))) (q (q (q (q (w 0xa7401188990522 0x248443e85db0546 0x178c2f085e711fe 0x10643a6876f025a) (w 0x364093880d0816 0x9e429a85411082 0x203461f893f0156 0x106055807501b2)) (q (w 0xc5a03ac3f70ac5 0xb6425e409d96ae 0x9e61a38bb08167 0x1c921f3c101091d) (w 0x3bc511847f9256 0x1c34391871d155e 0x1624167840b027e 0x1d6c60187648963))) (q (q (w 0x3642c4840b119e 0x102c2588c91097b 0x1c0c5cc44b18156 0x1dc440580d901f6) (w 0x15cc6cc84b10e5e 0x139401d80ab059e 0x123a258c0410166 0x55c38b870d0212)) (q (w 0x102c1f38bf88a87 0x2b0a2a1c54302ae 0x1fbc3b885d781b2 0x2ac25885430e5e) (w 0x2d32258c0410166 0x2e1c21087e5068e 0x176634e89de8a87 0x21ec44b832f06e9)))) (q (q (q (w 0x176e2218bde86eb 0x17a45f2861710ed 0x185e30a861d10fa 0xa3406c840b06e9) (w 0x8cc24f43758202 0xcbc246879b1446 0x31ac391871d0e4a 0x102c16785731b32)) (q (w 0x10405984e50076 0x20bc5cc461f827e 0x303c5c3479781b2 0x364205879713b6) (w 0x20bc34e8aaa8f2f 0x1d943b3885d8366 0x1e5c07780fb0586 0xa446574797859e))) (q (q (w 0x21f41cb829d066a 0x178422c88ff1242 0x3ec096897d0bc6 0x1d7c40c881b113b) (w 0x36420587970fe2 0x366463587978156 0x22ee01d82cf0ae6 0x4b42f0887d0a85)) (q (w 0x102c1ba875901f6 0x2cea1bac15701b2 0x30245ec454381f6 0xc4c1a3825f11e3) (w 0x172c31785730842 0x22b4314888107fe 0x1ccc17c81090e3a 0x1c5c146870d0246)))))))) (q (q (q (q (q (q (q (w 0x2ac205813f0c3e 0x10405984e50076 0x274c43d461f8962 0x22ec02049019886) (w 0xa7422a88989177 0x178447f887d0902 0x110c1ff812d0bc6 0x24163ac87dd01f6)) (q (w 0x22ec1ba890101b2 0x104272803b0156 0x17721bac4b10c3e 0x2344395872f0b12) (w 0x213c4c481e28963 0xb3c05584b10e46 0x78e020857306ea 0x155c01e80ef08fd))) (q (q (w 0x4fc395871d0e1a 0x11fe0558041059e 0x43c04386790d6d 0x12c60a7815501de) (w 0x245c3a5803d0e8d 0x2ac06684b102ee 0x2fc408786848963 0x12c439f8d9b02ee)) (q (w 0x111c2c384d5177e 0x4fc066898908fe 0x2ac2b982cf1b32 0x1e6a23fc03b0082) (w 0x1b545da8855091a 0x19bc46189150d2a 0x12c6205832f082e 0x54c65a81130ccd)))) (q (q (q (w 0x199c08782c28c3f 0x2fc430f807d03f6 0x15cc258874502ee 0xb3c223858709aa) (w 0x43c08986849177 0x240423b81529203 0x22ec39f817717e2 0xb3c6cc84470b0e)) (q (w 0x1a5436a8d4e88ef 0x19a433789150ada 0xcbc20b86711216 0x1c74391867189fa) (w 0x102c23f84770e56 0x1042b982cf1b32 0x78e1ba81e30076 0x213c3f1822118ed))) (q (q (w 0x161c26f88d11096 0xec05582d9088e 0x43462944778082 0x1cac3978717091e) (w 0x11fe09f80ab03b6 0x2c0223bc13f08ed 0x1c5c23f848f021a 0x76c23b872b0e5e)) (q (w 0x366a23bc13f0156 0x21543a5867901de 0x2bcc6af447f819a 0x3bc0a8814f00ba) (w 0x111c197847f0aae 0x3bc181447f819a 0x1f74410873f1b36 0x1d9223fc0cd08fe))))) (q (q (q (q (w 0x11fc40c87e309b6 0x11fe05582d903b6 0x123e3ee8ac31181 0x12c43f18ac30ec9) (w 0x161c26a847f091e 0xb6422385731b32 0x2ac020803b03b6 0x25a4181447f8b26)) (q (w 0x1c8a181c593027e 0x104181848f8ae6 0x1c32181c0ab0e56 0xc0c38b44db9586) (w 0x78c09f847708fe 0x25fc39941e386ea 0x162460143039146 0x36440488691096))) (q (q (w 0x17742b2890a88ef 0x11fe20584fd065e 0x11dc23f84bd109d 0x11fe05580d9024e) (w 0x1e7c5f48ca7118d 0x24340c4879709aa 0x212c19788970ada 0x15cc06c840b0832)) (q (w 0xec02082cf1b32 0x15b444b44bd8156 0x177627e832f1216 0x17743fe8c1b0ec9) (w 0xdd4205847f097a 0x78c020857301b2 0x287c35d447f8156 0x20844d9881906aa)))) (q (q (q (w 0x15cc1ba847f0fe2 0xec02082cf1b32 0x36aa1aac0ab03c6 0xb3c0e7895d14fe) (w 0x2b0c3b6447f89aa 0x282a25ec0d90fd6 0x13f435d87338202 0x55c09384bd021a)) (q (w 0x15cc3f1410d8156 0x55c020810d15ca 0x102c30b410d8156 0xd5408644bd8202) (w 0x11fa086c1e306ea 0xbe444241e38ae6 0x1624511883886ab 0x12721bac843027e))) (q (q (w 0x12343cd8233093e 0xcbc0f183751072 0xa5c205841906e6 0xec27280ab059e) (w 0x13942c388ad0082 0x20dc01d8041059e 0x242a1bac0410ae6 0x20fc3b184fd007a)) (q (w 0x2ac246832f0816 0x78c40b8839027e 0x10405582970832 0x22b445f403d86ea) (w 0xb3c01d803d06e6 0x1042b988370082 0x12c423b403d821a 0x17740f1844b09ca)))))) (q (q (q (q (q (w 0xa5c205841906e6 0xec0208573059e 0xdd605580d9024e 0x364205889d0ec5) (w 0x344a225c0ab0ff2 0x11de167892b01de 0x81c23b830b11f9 0x231c15f838917d2)) (q (w 0x22fc2258839039e 0x102c1ba881709d2 0x20dc02082cf0076 0x43401e80410ae6) (w 0x127448d8d1c807b 0xdfc6bf864d0c96 0x124c44b8d7300ba 0xa34091848d01de))) (q (q (w 0xb641978679069a 0x1c8440b87e11072 0x2ac0ab81db0816 0xb644f741238082) (w 0x48c225c72106eb 0x1252091c0410076 0x31ac41f855701de 0x205c16c89450b26)) (q (w 0x124405581570e42 0xec091844b09aa 0x15cc3b2403b8082 0x10401d833a8247) (w 0x1062b988188077 0x1f841f384bd10f5 0x434055803b01b2 0x1fba01dc03d02ae)))) (q (q (q (w 0x4363f2803d98d6 0xf9e0c281870401 0x73c4638389040d 0xd5c1a98c948897) (w 0x11fe39e887688ef 0x124e0e08357133d 0xbde17882f718fd 0x2f2a24ac2f11a1d)) (q (w 0x2bdc35c449d8602 0x24846ac82a2893f 0x24aa258c8ff1186 0x111c24444bd859e) (w 0x177628986568aaf 0xcd430bc91b0485 0x331c14f88e30c2a 0x195e1468191091a))) (q (q (w 0x2112249c10b0925 0x185a33cc4cd09b2 0x126c34c868f0c0e 0x185e146848d0322) (w 0x1bca35dc56d1219 0xc846b0473d8802 0x116c184847e8f2f 0x203a23fc28d0212)) (q (w 0x15425f479b80fe 0x2216049891880ab 0x64c12148978f06 0x189c11989f30d42) (w 0xa340c8848d0c46 0x22ee6c884be913b 0x92632c82910491 0x4c004800f0d09))))) (q (q (q (q (w 0x23060b987ce8cb3 0x2a4a468c9d30545 0x2243cd45258a4a 0x23f60ae84528f37) (w 0xbec480c89d196d 0x242e46b89ea9213 0x16642ca82f514b1 0x24fe3c8837e9233)) (q (w 0x17ac4a2cd430ea9 0xd34181875492a3 0x29a45ee49698f66 0x1a1c49b8d5692ff) (w 0x26263f78a71180a 0x333a4f5c06d13e9 0x347a4f6c5ff0cee 0xbec3ac49ef8a26))) (q (q (w 0xa3c47749f59026 0x282e2238ba69413 0x7d2511c3030e61 0x6cc49841f580e6) (w 0x2b843948850948f 0x298a394c4f109e6 0x26e1ef809b0a32 0xeda52ec51519dd)) (q (w 0x62c14d4a638146 0x279607289e494d3 0xc54485c90b1315 0xbec465829c957f) (w 0x1dc4074acd851a 0x2b8621b8c2895bb 0x2b6a572c2cd16b9 0xb4c6944adb8b6a)))) (q (q (q (w 0x28de16c8a3685a7 0x18fa2edc5b70bb5 0xc8c658463f8642 0x112e26b844a95e3) (w 0x11da57bc4ef1981 0x3e41aa43238646 0x11de2788a5c86ab 0x161a121c1910485)) (q (w 0x22943864a5d8892 0x2c2640e803a9603 0x2c2258dc7cf0155 0x1c9c01d4b0989d2) (w 0x2d361a084a49677 0x1c5a5abc8630075 0x4ca5aec2d9059e 0x11fc3864b6180de))) (q (q (w 0x2e6616c8c6888ff 0x90e48d89f30485 0x24825d3c323095d 0xfb40044bb1866a) (w 0x2c742574bb587ea 0x242e485831697bf 0x4040f6856d133d 0x279e03689e683db)) (q (w 0x5325fcc6c70bfd 0x6ec5434c038106 0x2ab607d8aac950f 0x3672604cc590c5d) (w 0x18cc440887d0bca 0x4c6854c0f8c5e 0x165a3d4c4650f52 0x13d427884f3174a))))))) (q (q (q (q (q (q (w 0x9b4133860e974b 0xe141d583408c1f 0x30561668aa6870b 0x3b260dc1cf1a79) (w 0x24c41040ed82ee 0x2bbc4854c298e56 0xa8c0cc86c89857 0x23fc1c34c3f99be)) (q (w 0x310e13088ee870f 0xb0a53dca7b0259 0x6cc1614c53830e 0x257402b88c698bf) (w 0x93c111495d89aa 0x242e180890a849f 0xb12631c32b118d 0xa3c14e4c69921e))) (q (q (w 0x89e11382a298ef 0x71a647c1d30579 0x62c0be41c78002 0x9c450a417d8322) (w 0x55c146817c942b 0x24b4009417d8552 0x9c413a86ee993f 0x2bee0858afa994f)) (q (w 0xa8a658cc650ec5 0x13e24a7c1eb129e 0xa3427c48cb9196 0x4b44e98bea9983) (w 0x23fc43e8bf493a7 0x2fd609685e30bc2 0x331e383806f1045 0x326a1c3c3870bc5)))) (q (q (q (w 0x1a6430385d3166a 0xa340c8861717ba 0x174c27c46178376 0x326e4688132966b) (w 0x2f7a4f0c9e10701 0x267e4cf82af0ad6 0x267a5efcc6b0f25 0xa8a0f6c1ed0ade)) (q (w 0x119458b4ccf981a 0x33ce0398c6e99df 0x6ec5554cff9046 0x343608089d29a17) (w 0x2c1263fc29318fd 0x4040f64b0589ae 0x32920f6c1bb069a 0x178463748b19162))) (q (q (w 0x2cd43524c5998b2 0x2cd622d8cf48d4b 0x2fa192c0710649 0x159c2ee40bf84be) (w 0xd4c45444f789ee 0x321c36145dd8a2a 0x1c0068185030e 0x4145c44c878022)) (q (w 0x13c451888509713 0x18241238528994b 0x14a66528a311556 0x26ea323c6470bf1) (w 0x13c1c64a31869a 0x42444a4ca5872a 0xe9c6924cf588b6 0xfbc1fb8008874f))))) (q (q (q (q (w 0xd34207847087df 0x103e0bc886087ef 0x12e425d805906d9 0x21f448d83f688e3) (w 0x9dc107861287ef 0x184e59a875684ef 0x12fa430c179090d 0x10ca59ac36109ae)) (q (w 0xadc2d54d0f8882 0x10e423485871a27 0x45c06c87269a2b 0x216c37688469a37) (w 0x12f43da8c6b0ae6 0x15d43e78d1b1a3b 0x346e43187e7105a 0x243268fc573108d))) (q (q (w 0x64419788e30ade 0x218c68e87e69a4b 0x11a45dc85869a3b 0x2ee641d84390b66) (w 0x1ed40398387025d 0x13bc40e8bb9059e 0xb3c37687b4870f 0x2c9c2cf842c9773)) (q (w 0xfbc42d8bb90b0e 0x134c21e8b7708da 0x15cc423838706c2 0x46408d87270752) (w 0x1f9c68e80ef022e 0x15d43e7438790c6 0x217c4168d1b070e 0x344c54b438790a2)))) (q (q (q (w 0x14ea1f7c5b308d2 0xc341ea84b311be 0x16ac2d3842d0ffe 0x10e423485b30b0e) (w 0x1f9c42f883b08db 0xe1c2538863105a 0x12ce21c885e870f 0x2ee641d8a971076)) (q (w 0x10b421483ef10bd 0x2ee425987e708d2 0x218c41683871076 0xfbe08b8bec870f) (w 0x2d02259c0ef025d 0x31943b44b41865e 0x13bc2c886d70c72 0x2d9a1c3c38709ea))) (q (q (w 0x247458c4bb98602 0x2c6627881911152 0x21925f6c4d30971 0x4fc64a4865836a) (w 0x227c36b89a6992b 0xa7456686150ba6 0x31f24d3c589051a 0x45c1624c7d8086)) (q (w 0x2f162728bc49a27 0xdb268dc4fd0a95 0xb0c297842914a6 0x66a68ec4bb097e) (w 0x35a20cdc307037e 0x102c2f489150b96 0x63c1988906860f 0x3c407b85c89a53)))))) (q (q (q (q (q (w 0x2bc05b4d2d872e 0x15bc14884b09a73 0x1dc443687ee8963 0x286411f81ea9a8b) (w 0x2c8a6a3c19100e6 0xcbc5914d4d8466 0x10dc2338ba29a9f 0x302e2338c0a9747)) (q (w 0xca26a8c11d1199 0x322a6abc11b0232 0x4b2645c4ff09fa 0x21ba00cc1310032) (w 0x19d62058d4f0cea 0x8cc34f81dd0935 0x144c52686dd0dbe 0x77627e848d1302))) (q (q (w 0x126e26280591955 0x10b2655c03f095d 0x31943ae4d598656 0x165a6b0c82f0c62) (w 0x64414d86d98db2 0x1a3432e828d05f6 0x358435e82d105b2 0x14442c486c10d0a)) (q (w 0x12ec2ba866706c2 0x13345128573097e 0x16242bd4d618872 0xf74240457b85f6) (w 0x11a42d98ab917a2 0x10e427e857b0d0e 0x78e2ba81e29ad3 0x7aa6b6c4471449)))) (q (q (q (w 0x255e137807112ae 0x75c5df80ed14c9 0x2cc16082c304aa 0x24ba076c2d1088e) (w 0x246c2944a6584e2 0x4c44f085e10776 0xeee1a684a70d22 0x2e124f0c0c7023d)) (q (w 0x2fa26b7c51108aa 0x26ba5f4c2cf09aa 0xa344584d718872 0x34942b587b69163) (w 0x35e60c384be9ae7 0x28ca6bdc78706c2 0xbec1468a338322 0xf9e27283e69afb))) (q (q (w 0x1a3252ec4e314b9 0x1b04362899d933a 0x44003800d0aea 0x360c168899c9b07) (w 0x1c00885750d82 0x16c466d499d801a 0x1e3a66dc21f0432 0x36163768d838ae6)) (q (w 0x1b0466d8d878f32 0xb6416b82d10cba 0x362e00680070022 0x13a40498b350499) (w 0x1b046c6c6ed0eea 0x336c33387990aea 0x6146c586c50ae6 0x340038011030e))))) (q (q (q (q (w 0x1dd426a8d7a99b7 0x362e28986ed0f26 0x225e44b8d7d0cb9 0x199c6c5868909c6) (w 0x4436285730d1a 0xdcc20c800d000e 0x1adc0dd899c9afb 0xb4432e86f50d1a)) (q (w 0x34003801105b2 0x15d46be86c0933b 0x144466d87a1133a 0x267600680070022) (w 0x97c3ba83e70d11 0x221c18a84f914e6 0x1b9436e86390ba6 0x1b0417d828d0b2e))) (q (q (w 0x15cc2ba868d0cce 0x442c4899d0d8a 0x32da1f3c00d000e 0x1a3435b82fb17c6) (w 0xb4432e86f50d82 0x16241f382d905ae 0x267400680070022 0x1a9456c43e78f42)) (q (w 0x1adc2b986a58cce 0x1b0434686f5051a 0xb6416b82d10cba 0x2f8e00680070022) (w 0x1e6266dc5b114b9 0x199c3608cdb1b1a 0x2f8c36285730aea 0x61c0c2899d07ce)))) (q (q (q (w 0xf9e00680070022 0x804126808d0515 0x61c0c2800d0426 0x127c5d741858432) (w 0x127c2a5428b84ea 0x13f41458c8704be 0x361432e428b9b06 0x4400680070516)) (q (w 0x2f7c352865c8517 0xa2c3448bc50ae6 0x1c362868d051a 0xa2e2208011001a) (w 0x64427c8c0d18d9 0x2f7c32e8667091a 0x1c0088bc50ae6 0xbe43a9449f801a))) (q (q (w 0x446b4878a8d4b 0x321a4cec00d000e 0x1e3a5e2c25f04ea 0x129c4ce818509be) (w 0x1e646c28775178a 0x1b14346828d093e 0xf9c34285750d82 0x3400380110882)) (q (w 0x1e4c26a84ba8f1f 0x1e646c287750f1e 0xa341458511093e 0x1b142ba868d0d82) (w 0xf9c3428441030e 0xa2e008800d000e 0xb6432e8bdf1b0d 0x3414582d70d82))))))))) (q (q (q (q (q (q (q (q (w 0x360a1f3c011000e 0x28bc31188ff09f2 0xa341f381bb0eba 0xb4432e86c10d1a) (w 0x4414582d905ae 0x199a145c00d000e 0x15cc1f3c65d1212 0x1dfc11086890166)) (q (w 0x1c00685750d82 0x358445d449f8022 0x1e2c346849f0f26 0x8640c383111a26) (w 0x4414587a1043e 0x24d224fc00d000e 0x1c008868d05a2 0x443468117001a))) (q (q (w 0x1972362c00d000e 0x13941f3478f9212 0x44110868909b2 0xf9e3bf800d000e) (w 0x135445dcd870cb9 0x441f38793099a 0x1de21f3c00d000e 0x1e8424f83e70aea)) (q (w 0x342a145c6c50516 0x1e2a1f3ccb7163a 0xbec1f387750166 0x1a3416883c887cf) (w 0x86400680070022 0x4444b421f843e 0x1e0c271800d000e 0xf2416c878e8793)))) (q (q (q (w 0x34003801107ce 0xa2c3c387a1043e 0x1c00685750d82 0x2c7c43743e78022) (w 0x1b1c33b869d0a52 0xcbc205803b0cba 0x1e543bf8cdb0d0a 0x44003800d0d82)) (q (w 0x164c24684a70a82 0x25c45718020893f 0x64448082f10a02 0x3436080218c2e) (w 0x19743468011000e 0xf9c24f82d905a2 0x342ba828b0f0e 0x25c21f3c011000e))) (q (q (w 0x19740c885890db2 0xdb41b983c905b2 0x12ec17d85110a5e 0x13343d0821f097e) (w 0x61c1f3879317be 0x1e742ba86c10516 0x360c0088007001a 0x88410f43c98f3a)) (q (w 0x15d4360877f0b26 0x44003800d0f3a 0x361a10fc3c90f32 0x1e742ba86c10792) (w 0x3400380110e22 0x127e49c88ee87cf 0x221c1ef8b911ab6 0x18c45e8888111fe))))) (q (q (q (q (w 0x1dfc18a84fd0c5e 0x199c352828d0f2a 0x61427484df0d0a 0xf9c3ba82d9178a) (w 0x1e642ba86c10552 0x4438884a70792 0x6163ce8007001a 0xd342108aa10cfd)) (q (w 0x1bb432e43e78816 0x442b983750cce 0x197226fc00d000e 0x1a141f3803b04e2) (w 0x34003801109be 0x3bc68282ef0f2a 0x1e2a1f3c2d118a6 0x61434683e70b66))) (q (q (w 0xa2c3c3821f0d0e 0x343ce85750d82 0xf243cc8011000e 0x135444241858e22) (w 0x61c0068d8f05b2 0xf240c287931176 0x1e7414585750d82 0x3400380110e22)) (q (w 0x61c0068c78830b 0xa2e459845e843f 0xde21e4c2710af5 0x32a21f3cb930696) (w 0x2e844a0445f81a6 0x137e44f8513111a 0x10d2294c0d91ae5 0x2e3c2544617823a)))) (q (q (q (w 0x90c30d44a98956 0x472121c28d0c2a 0x161c2d58431056e 0x12fc49385b308d2) (w 0x8640c385410976 0x614093800d0022 0x1b02352c78b0872 0x1c00885750dda)) (q (w 0x1354362c65d001a 0x442b986670d4a 0x35e2352c00d000e 0x15042d989270af2) (w 0x199a2bcc78b0432 0x442b986c58d8a 0x1d4a36cc00d000e 0x1b0434680d91586))) (q (q (w 0x1b646c7857518a2 0x15e43528787030a 0x340038011030e 0x110c2bf821e8af3) (w 0x87e352878b0af2 0x12ec26384d50d89 0x1c0088187043e 0x19ac2a54187801a)) (q (w 0x87e27e85130b12 0x70c44f82ef0b19 0x11c36582cf1a0a 0x29cc346823f04da) (w 0x88446d821f1152 0x1dfc2d185130b12 0x1dd40c386b70f2a 0x3400380110dda)))))) (q (q (q (q (q (w 0x22045c68752898f 0x15e6146887b0c2a 0x1a34167846d1275 0x1dd426387a10af2) (w 0x1e2c2ba86c10dda 0x440c38185024e 0x339a0c3c00d000e 0x61c6c144c7831e)) (q (w 0x15e60398684830f 0x440038187101d 0x10e42164187801a 0x6cc26186b68aff) (w 0x11a42bf880e8b1b 0xe42352c1870656 0xa3461046c58122 0xe7c3528c928db3))) (q (q (w 0x1a960c3839b074a 0x2fb42618a470d09 0x18cc35b85110c02 0x9c418d892f1526) (w 0x318a388c1870656 0x29cc333475389aa 0x127436e88870ae6 0x1c4432e87530d6e)) (q (w 0x324c2bf84550b12 0xcac1d2875d0602 0x1a1c0c3839b073e 0x14442c6449d8d4a) (w 0xcac54985d51796 0xc6c317889f030e 0x15e4098458d85f6 0x10d46ac80ef087a)))) (q (q (q (w 0x18cc2f2858d08aa 0x61c19582710636 0x1a34352868705f6 0x18c63f4435893a) (w 0x4c400c8ae7055a 0x185a2bcc5e50c4a 0x49c0c3832b08aa 0x135425c45d5893a)) (q (w 0x166c5e585110d6e 0x15e230bc1870656 0x10e4649462581de 0x1b12312c6250866) (w 0x189432c843d09d2 0x99c36186170dbe 0x17542c6827504da 0x1a3417d84350cba))) (q (q (w 0xe9418f83a9093a 0xe6c1cf832b0652 0x203c3528687030e 0x3154220880e886b) (w 0xe941cf839b086a 0x22544a3449d830e 0x10cc07781170d1a 0x315435286870656)) (q (w 0xe941cf839b086a 0x163622a849d030e 0x61c195849d0859 0x1274219458d8b1a) (w 0x31542c683011266 0xe943528687086a 0x61c1cd839f0656 0x35c2e344358832))))) (q (q (q (q (w 0x96429e449d81a2 0x14a22c6c4bf0972 0x17560398a19129a 0x15fa30bc0731979) (w 0x15cc552462588d2 0xea401d46598dda 0xe6c1cf8435168e 0x19721d4c187074a)) (q (w 0x15d436083a90cb2 0x61c1d2839b073e 0xe7e28989de8737 0x31c21d2c39b101d) (w 0x118c3ff43a9859a 0x49c2bb82de8cb3 0x20cc42f803a8d4b 0x44c34546a58d4a))) (q (q (w 0x39c5de46c5821e 0x20c03b868a8e23 0x606780008ea7 0x4c5b680090735) (w 0x122c23283f518ae 0x110c2d98485079a 0x134c1af8b78819f 0xe6e4408a5486bf)) (q (w 0xfde035806307ed 0x7aa03cc0791249 0xf4405b41eb884e 0x9c40f240b78182) (w 0x6ec1a6899e83cb 0x109e2b48a7287a3 0x1a542e986d30536 0x1dd627e8bdd0d32)))) (q (q (q (w 0x1dfe25c83d70859 0x7523c1c11915ad 0xd9c4fd405580aa 0x1e4e23184308f1f) (w 0x35123cac3bf15e1 0x28e40b847a18552 0x13642c3488582d6 0xfc461b48978b6e)) (q (w 0x1b4c21382a09167 0x2f7434c86950ba6 0x11dc52f42a189fa 0x22ee24684fd1272) (w 0x247a492c36119c1 0x247e246878d0376 0x13e448f83330485 0x5a40d64333851a))) (q (q (w 0x247e17d898c82d3 0x10b2499c5b51641 0x10e42d9846d0c76 0x24ee2c0863b88d2) (w 0x24ec4a0cd15152d 0x1f2449dc5b30872 0x1d62848074928f 0x16341cc83cf06bd)) (q (w 0x2adc3ab435f97da 0x267617d892e929b 0x277e1fd83f31a2d 0x29a2afc0710abd) (w 0x25343e340a7873a 0x1efc3658117113e 0x13f4138857b0b22 0x27ee2c485730f96))))))) (q (q (q (q (q (q (w 0x45c3ab89430f7d 0x5524a6c94d0f8e 0x824378803102f6 0x28e6043825f04ea) (w 0x1b2c31c889f1299 0x162427e85910dae 0x27ec3d188b51472 0x25362b987cb088e)) (q (w 0x9c41c188051a35 0x161c28888b50596 0xe0e3eb85b3173a 0x1f2c2238127129a) (w 0x1c42b848058ae6 0x155c37883dd184e 0x10ac3e289bd05da 0x75409283470dea))) (q (q (w 0xb44165813905f2 0x16dc6b687a30eae 0x49c40287d30166 0xc0028573088e) (w 0x293c4db87c6824b 0x122a215c89f19ea 0x1bc42b8c40502f6 0xbe4215862f184e)) (q (w 0x1e8c3ab82cb0fae 0x2cc2db8d6d18d6 0x10ae0928447024e 0x22d41e4c3c90595) (w 0x20162b987cb024e 0x1d5c3e382751561 0x11ec0bd84310de2 0x111c4028587004e)))) (q (q (q (w 0x49621587d3024a 0xe0a402c0e50299 0x49c21587d3024a 0x4962b987cb088e) (w 0x19d43e2808911f5 0x11ac5d68d170f8e 0x169c22a846508d2 0x13f41388a5f0a22)) (q (w 0xe0e3e6848d0006 0x342c02e88d90f89 0x189c4f986a103d2 0x6ec3e38d5514aa) (w 0x4e45f0442b8f9a 0x11a43128a9706de 0x2ba46cc5b3088e 0x31cc2b0825d84ba))) (q (q (w 0x9bc37884050106 0x1d5c46c842b04be 0x6ec1c187d30f02 0x16cc2c388b50596) (w 0x15cc3e58447024e 0xe0e09287cd0006 0x31cc2b083d904b9 0x1bc420282ed0106)) (q (w 0xf66001825f04de 0xda215cbdb15b1 0xec41da848b027a 0x26544c88559035e) (w 0x1bc42af87c4827b 0x122a0d7c40507fe 0xf640d7813d028a 0x10ac28882d9088e))))) (q (q (q (q (w 0x22d409382cb05f6 0x1f341c187d70b12 0x16dc2b987cb024a 0xb2c17d842b100e) (w 0x15cc3e58127116a 0x1f5c2c481250f9a 0x2a8c491413d8706 0x6cc0dd82710f7e)) (q (w 0x16dc3e985a3152a 0x15cc3e584470b0e 0x8140c4897e828b 0x5143d180871472) (w 0x13f42d18a950366 0x161c2db87d3100e 0x111c1c187d7027a 0x4943e685730f96))) (q (q (w 0x4f65be87cc824b 0x5163ed8d4b184d 0x1c409e84cd0fa6 0x4f617c87c504de) (w 0xb60aa802d0181 0x1cda0d7c9110b31 0x1614538438382ee 0x77422a84850e6e)) (q (w 0x1f341c180cf0fae 0x13a426987d30f46 0x1f2c092844709c6 0x19ac2a743d98ae6) (w 0x20c378827307ca 0x552215c58909fa 0x111c093842b0792 0xf643e285730f96)))) (q (q (q (w 0x1ea21e4c0e502ee 0x16cc24283cd014e 0x5dc07283c90fae 0xf2639b8005088e) (w 0x1f1c2348bb70c49 0xc3e785b30156 0x2232215c3d9024a 0x1efc17d8d4f131e)) (q (w 0x19241a387c7085e 0xf643e285a315ea 0x1f342b987cb09fa 0x10ac3eb812509aa) (w 0xb22acc3c90f46 0xf9412f86f102f6 0x11544748a4d07ba 0x10ac3eb85890ab2))) (q (q (w 0x22d426a80870f9a 0x111c27e83c90f46 0x1f1409285730f96 0xb2c4aa402d87b2) (w 0x1c445287371abe 0x49c2058d7f00ba 0x2cc3d187c5088e 0x1f4c26687cd0eae)) (q (w 0x11544de8125005a 0x1cda1e4c57307b2 0x10ae68b83f91416 0xf243e3846708c6) (w 0xf2601687d30b6e 0x1efc558842f0f8d 0xdbc378813d04de 0x111c1e488b305da)))))) (q (q (q (q (q (w 0xf6400185730f96 0x2cc3d18125099a 0xb43e985b70eae 0x12042a885a6827b) (w 0xbb4232842a85db 0x16dc09e87d70e32 0x111c092802d0fa6 0x1efc56480ec805b)) (q (w 0x1fec3e280711456 0x1f2c26684e30f9a 0x2cc3d1802d0ae6 0x6ec1cd862e824b) (w 0x31ac17c87cd0626 0x9bc09285870596 0x1e8c245817b0de2 0x111c09380b307f2))) (q (q (w 0x2dc45b341258b66 0x2bca176c4fd027b 0x33c3e289bd00e2 0x1f4c2b987cb0706) (w 0x4963eb87c7024a 0xe6e0bd89df0915 0x1bc458d81250f45 0x1f5c2d984470736)) (q (w 0x11ac3ab8d170f8e 0x4963eb846508d2 0x1f144de86b30f45 0x1dc602807d0de2) (w 0x366c0a980df0d82 0xb2c2b9844702ee 0xb43df8ac9024e 0x15cc3e584fd0e6e)))) (q (q (q (w 0x16245d58a4e8737 0x11542b987cb0793 0x23ba1cdc39b024a 0x9bc55843d98a32) (w 0x293c46b8c268857 0x1e8c09284550612 0x15c437887570166 0x111c1cd87d30b6e)) (q (w 0x3b66b680ec824b 0x4943df82cb1592 0xb4093839b0fa6 0x111c1c18484824b) (w 0x44436042cb824a 0x12021c1c4310ffe 0x1e041b7439b87fe 0x16042168b170ffe))) (q (q (w 0xc045d589728aa3 0xe0c3e385598b12 0x16dc3e985b30fae 0x1f2c01681250596) (w 0xb63ab84470ae6 0x25e2092c0df1b35 0x12ba165c62b0d3e 0x277a1c1c48d0d46)) (q (w 0x5e4242848b08c6 0x362437887370abf 0x15cc01687150f96 0x11a42b985508b03) (w 0x4c4568837e8b33 0x18cc4b185e5137a 0x1bc1b985730636 0xb438a855f0de2))))) (q (q (q (q (w 0x23ba324c7570602 0x4ac31983e1165a 0x3e42b989bd0af2 0x9943d182cf0f7e) (w 0x1f3c3e0826f04d6 0xb438a806f06e6 0x1bc43ab86490602 0x1f4c2cc87d70abe)) (q (w 0x99639b83730b02 0x2e022afc64f1105 0x11a4216835d06c2 0xd7a1aec4370b66) (w 0x134c22185410922 0x16664d587c506c2 0x19a2324c301125d 0xb2c36f464f96fe))) (q (q (w 0x3602165c5970dca 0x134c2c3466b8422 0x244443946b38886 0x9761ed825c8d83) (w 0x18e03580630b85 0xf6e262849b06d9 0x306a1e5c3cb08dd 0x5ec646446f845a)) (q (w 0x1b7e08c82c28937 0x1f6c27e8d4d0d61 0x1ea62d188a88e33 0x236623184671a2d) (w 0x327247dc1790905 0x1684240848502f2 0x221c4e3494d8b4a 0x96c29e49738466)))) (q (q (q (w 0x1407280a684b7 0xecc1a040a782ee 0x1904332402f805e 0xee413a83e906b2) (w 0x1ea44748a4d008e 0x123428985a30956 0x299a1acc4fd0b12 0x2e142cb84570c22)) (q (w 0xece2c48615113e 0x93a000c0d50001 0x292127c2e1045e 0x170a052c0f101ee) (w 0x83a29ec0f101ee 0x33da107c2fd05e6 0xe9434445c386ca 0x61e0c387988c83))) (q (q (w 0x1cb20fac27103e9 0x24442cb46898d4a 0x1e6650989608d4b 0x2684089811b089d) (w 0x1ea60e984bf0992 0x243c474c0a9111d 0xb1416f81470286 0x3c0c3874d0586)) (q (w 0x15dc0e989a118ba 0x113a3d4c6410f52 0x1ea42b9836906ca 0xb4452949118c82) (w 0x243c474874c92f3 0x294c0a38143058a 0x15c0c3800f03a6 0x19043d4891112f2)))))))) (q (q (q (q (q (q (w 0x30540d18ae48f53 0x5dc0b441a38996 0x9c446e874d019a 0x25640c487bb10ce) (w 0x190402b81d30faa 0x68c4bc81630aee 0x5a60c3864100ae 0x8540b489791081)) (q (w 0x120442041698c82 0xe1416285a50b42 0x3c2858169094a 0x12ec02b89790f52) (w 0x61c634864103a6 0x5a6320805703a6 0x74c02b818718d1 0x15c16242158c82))) (q (q (w 0x1c1a1c2c64103a6 0xf741fd838100e2 0x2a44b18841076e 0x9c418a874d0c66) (w 0xd1c3dd882310ce 0xd944bc81870346 0x128c285864100ae 0x5a410a838505de)) (q (w 0xb7a0b4c641001e 0x19042bb8a530ae6 0x1a2406141a382d2 0x15c0b481a3097a) (w 0x30e320818706d2 0x5a61ad86470489 0xcda0d1c40510c1 0x914157421582f2)))) (q (q (q (w 0x103420b4245855a 0x40452282b0866f 0x45c36243698816 0x10360ba89e4870b) (w 0x2492323c1171a1d 0x10f44664689886e 0x8865fd82208d8b 0x5a23bfc3670efd)) (q (w 0x9bc4f54169808e 0x218613789e68f53 0xfda46ec0db1a51 0x16cc2a843f780e6) (w 0x24c22283928aa3 0x24461ff893291d3 0x13d427988c10fcd 0x143411c88849183))) (q (q (w 0x143629d85ae8473 0x3592492c5b519dd 0x2c2c1cb4933913e 0x24a44ca495991d6) (w 0x25e600486409253 0x263e1958bc30d19 0x268641b878d1071 0xeda172c5b705c9)) (q (w 0x26de05485098a12 0xb2a076c2d101d9 0x1e5420f49e585f6 0x279e0808be50f2b) (w 0x31924f5c301157d 0x25024fdc3011692 0x2e1a4a0c5b30872 0x1eda457c40b115e))))) (q (q (q (q (w 0x2ecc1b847b78816 0x28e60bd8d3e9427 0x291617c807318b1 0x31b22afc55f15f1) (w 0x2244024a478466 0x2e1c4488616900b 0x25dc51846178816 0x115c3cb48918816)) (q (w 0x19cc2b689fc92ef 0x3640c885291a4a 0x1aee35d89068a53 0x241e31586391735) (w 0x2d2a4fec36d03a9 0xf0c5df4a3184de 0x9540eb8a53009a 0x15cc1688a170586))) (q (q (w 0x10fc5fb4a4d8892 0x44454b4a53822a 0x1a8c4544aa18876 0x1d82351c51f0696) (w 0x21b43b04aa3971a 0x1f1c2ba8832957f 0xed42874ac98a52 0xdbc501423b8476)) (q (w 0x31045c2436f9a2e 0xbd4443889f199a 0x248c35886af05fe 0x24e21dac5891a36) (w 0x12ea491c2f5188e 0x2122568c4d315aa 0x1f5456887c506ee 0x128468d854f0a22)))) (q (q (q (w 0x181c34986b50f9a 0x1b5c36886d3043e 0x162427e89a3031a 0x11a421b8b14843f) (w 0x285607d8a1486ef 0x25ca568c36516e5 0x29dc68d4ad589fa 0x193435889311376)) (q (w 0x1c5456a82710bfe 0x1f144de87c9005a 0xf641da4a778922 0x166422a87c704c6) (w 0x1f3c06784830fae 0x9c427e85410f82 0x98e53b844306e6 0x180c35a8bc71a35))) (q (q (w 0x2bfc29e85e70f32 0x1f041f4875700da 0x1f5453b837304e2 0x134c5ea43b58f9a) (w 0x16cc22a8ab887b3 0x3ec3eb869110c2 0x5e43ab86f11562 0x1741a387c70e2a)) (q (w 0x87c491826287d3 0xfa406787d70b12 0x1f24221838d072a 0x150456a832d07b2) (w 0xf7453b84d304e2 0x19941da426389fa 0x196c30885c10d5a 0x17fc59c87c10f9e)))))) (q (q (q (q (w 0x98c3588d1b077a 0x1f343ea87150e6e 0xb43e4426384e2 0x98e3ea8263076b) (w 0x1ae21eccaff19f9 0x9c4131854f183e 0x15c320426389fa 0xfa60a98a71196a)) (q (w 0x127a1dac3b50fa9 0x170618e8631110e 0x12ae28b81b70955 0x13f43e087cf0b81) (w 0x1f1c25585dd04e2 0x18422e0c263091a 0x32e40ee8a67077e 0x1f043e7821f15ea))) (q (q (w 0x127a0eec27104c6 0x346c0c685150a2e 0x8cc44386af17ba 0x9c427e869d1236) (w 0x243c547897e843f 0x251c2e08225031a 0x1f5c0ed82db0ef2 0xed4138821f03ba)) (q (w 0x1f3c3e0826309fa 0x110c3e4449f8afa 0x127c16f45178f8a 0x295a16fc3b503b6) (w 0x24ec3e3834d137a 0x127e1b9848d0922 0x2f3a0eec5a303b9 0x1d5c317840b01f6)))) (q (q (q (w 0x1154234831b0f8e 0x16cc2d485a705de 0x1c5413885110faa 0xed60ee87d7076a) (w 0xb7c253846d0b81 0x25fc0c681dd0fae 0x13f410f8ad90f7e 0xed413187cf0f82)) (q (w 0x7763e487d504e2 0xe0c06880d715a5 0x1fec24f88910a02 0x24ec3e38c6b0f9a) (w 0x26f403987c10f9e 0x7743e983730922 0x10e40f687c681a3 0xb6c63585870f9a))) (q (q (w 0x49c0ed80d10f7e 0x7743e987d50b6e 0x10b41a3838281a3 0x1f1c2348439137a) (w 0x12443df81bb03da 0xeea0f6c7d506e6 0x7b449d87c719ba 0x164c06884cd0f9a)) (w 0x1f4c3ea80730f82 0xd183ba 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438108649850052614),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,85771705958532),(12,153933305790469),(16,463926290647785513),(19,7969822190145161576581),(20,8560118009301034123397),(21,7969880750134456926341),(22,1121520014354227252),(23,13423386765),(29,11342266455),(30,9187564043223360847926),(32,136902620250184),(34,1612345298024325127),(41,13825794191),(42,8560329690579020873879),(48,10330568516986596392967),(49,14647043593583743614985),(58,77380144830927622167199917),(60,70126220762169645747806343),(61,72846340893919642727358599),(76,900812294652559497),(77,4685981949314176983088),(78,34086538346504),(82,262463237929012188375112933380),(83,1013422626637553797),(85,92915846799412),(89,1121528813467279513),(91,7637744768020833730696),(93,1121523314164293758),(95,7674566190327676338225),(97,42374010715946587046437488984683856004),(103,9408961005855583051936),(104,5172571576354242832986118000287769),(110,1144038011216011390),(112,65289927187903518518485139),(118,75264524615064727682490518),(126,3456759802610970293228846808983953707041439748),(134,9187564016281567674422),(144,9187564043776003080376),(145,16710926366),(146,75263934134592488791523475),(149,2951807851951399550984),(158,59377789100054),(159,548888),(162,4169419064357058584593),(171,1491011),(173,986374640124461203),(175,314473646016437487651898409001),(176,1657386792661942313),(180,30830486416546752706707495),(185,15385134050509878386741),(190,421967749017621098016838501415330152333316),(191,9445881507353825304736),(192,1040449724912705683),(193,1040449723704877209),(194,1335320),(195,1966243),(201,1603336999258103813),(205,38387896273771052065546287),(206,10773348923201055662084),(209,9445818456959444295825),(212,828761848849604741),(214,810742502202318980),(215,572024229194088496),(216,1026919682631049348),(225,262460819745340580137078677510),(226,10847144907794660253702),(227,49183504813245866964854251157456994308),(234,8560329690579020873862),(235,1035923583082487942),(236,1035927981732978822),(238,810710062112079913),(240,8302034751047589240992),(241,9187518997882446733481),(242,1333127614860410916),(245,1771072098453726347272),(249,508920503130529800),(250,508946892818948116),(251,314473646385412919117069566022),(263,1751958533391613983),(266,9408924968812025192593),(267,572004985123282969),(269,12685050031),(270,34156065465173959321722926),(272,572019281995685941),(273,102266259734690),(275,1441321209106374676),(276,10920963408737201324040),(281,3416421),(282,34156213174253781957345348),(284,8855504607459056787604),(285,15906668685),(289,93393320049403090404974596),(290,767611684168060962188527058950),(292,6896266878035060892162376658370564),(293,126941269622481847775969294),(294,574473698252265855907775185030),(295,105016045478050),(299,1144045712428351662),(301,1144046262788145343),(302,16040190086),(306,5192913420684439063045766487023668),(315,277330607474187983474303238160),(316,1540353681462583378),(325,3911137632875260166174),(330,1396163716931960851),(336,4169428086948872093716),(355,101717107875892),(357,38387896273771049448300582),(361,8301940156211544694937),(370,9187564039927107944593),(373,1148554259522642124),(374,508962287391268886),(379,262463237929061735117369688068),(385,391851654179602463),(386,981897982156128310),(387,1062184593451138331420399943700),(399,80273342496835),(401,3911173662221564788740),(402,1333105624627838993),(404,887298196832829572),(405,896305396087570564),(409,31133566426180849974550569),(411,369332556396789780),(413,16711942244),(415,125358017413317),(416,112163609419908),(417,125357748953220),(418,125358017388676),(426,30240126787609),(428,38387564200851427920887880),(429,12027736546106405347334),(430,9408961005855583166665),(431,5152348606011197913644326050144454),(436,3210048754887929675801),(437,1035945575865450695),(438,963883583378350214),(439,38219868955832237306895808844723699764),(440,1035945575865442438),(442,1153058407294771353),(443,1148544913673740489),(445,12101519019901194911752),(446,572019281996062790),(449,255046176163273530137538510873),(450,824242854582845526),(451,7181353014),(455,1878068121601220628),(459,224307486244930),(461,9445818456959444779209),(463,108203546837467422681391177),(465,15237474523479968129046),(466,80273342496881),(467,487301465229079083184048181301482392436740),(468,100616656593031),(470,9445818464106941358256),(473,93394205533679064938201132),(480,1657386792527716423),(481,70126110225834137407889544),(483,7933005284632488460420),(484,572019281861787703),(485,1148536666665394383),(486,1153045214162182304),(488,31133049917338539434254358),(492,693278460969286710314831962137),(493,77077913371533560258347208),(497,4685981958109665935398),(499,108210962383546307593183300),(500,4868313155729237254552852064575624),(501,1824019427172663312),(503,1148541614467506329),(507,8376890211578125316253144548843529),(510,72845344589573134576918664),(518,846763051877277829),(519,8302034751047320445073),(520,13245334269153927553118),(531,208914793406515),(533,572004984183578641),(535,8302034750497363517593),(538,968354193227153521),(549,69823472874997517238272169),(550,756652568838610967),(552,2695489),(559,1787965339506745350),(567,631419242290852760208438239394),(568,8781695141207252517064),(571,4169464116846275280940),(575,5608382203392826974232),(583,136899399024664),(585,3800421137435417001991),(586,1819512527802261548),(587,574473699433001609407595872390),(589,68010047175517984041123985),(590,1823994134646661126),(592,1603343596529418276),(596,886463599641378489965073776712),(597,13208377720165357707305),(600,1032472218566125928325299994630),(601,1261090910469521416),(602,7969961814377993674887),(606,1121523313090568342),(608,8781695141207319584934),(610,1148550411634647238),(611,2150190453584401461496005454520357),(621,5608202041815411654676),(623,8377090783557078043452415968731206),(635,4685981958111276752969),(636,1387164214124494889),(641,1639371844329701420),(644,8892267504963593543820),(646,77077876473537964384174254),(647,130307430383788),(651,1121515616307052596),(658,4685896376522069377071),(659,33854018603831621241552942),(660,454903698095939609),(661,13503584176538181550126),(666,136345280520215),(669,1080995317645164718),(670,14647012049144898576388),(671,1144045712428294318),(673,1932092070978330644),(678,1657386791655301168),(680,42374193282391518724050490324602650809),(683,77380439947316950446899353),(684,572019281861730335),(685,1720480069539733607),(687,34156139355740743177412633),(696,9445818456959041609873),(700,69952773394358380187960934883754450966),(701,572019281861468208),(703,1121520017173307590),(704,5192913420684439063043013211660340),(710,9372026980913873797318),(716,5152348603290856493010389243068468),(718,9445881519999886803046),(721,197370860937317),(726,9445881516150522241214),(733,423386197420056607),(734,1751936540138848260),(735,11437553313091718209561),(737,1044962120633344135),(738,139654687866980),(739,1823994134176776196),(740,1842008532686258180),(741,3514711),(742,229251731570708),(743,1896059428487610376),(744,549498531724279828),(745,3547445),(746,3726571094801937383449),(747,391843407708020761),(748,15348186521916783910985),(749,9187564039927510933664),(750,13208377720165559361615),(751,2629943),(754,3449113),(756,3514649),(757,3547417),(758,1396185707164639254),(760,3252517),(763,3252519),(765,6937351691901245574964989965533191),(768,3449129),(771,3547433),(772,216061149036610),(773,1783483730447679532),(774,1819512527466643500),(775,1842034377115516977),(776,222658218803266),(777,54406347747504689065959432),(779,31133049917337439318515734),(780,26389956968468),(783,4624924235346892072202711593943140),(784,1116922946707988488),(786,1148554809278390470),(789,3547447),(790,224307217989731),(796,3547457),(797,77078208528443739909587127),(798,6198813158030546354216),(799,3911160146474947878916),(800,131951194325124),(802,3252551),(803,1121514518004293785),(804,572019281995628575),(807,1535797300109885502),(808,3481929),(809,3514697),(811,3800484172986658922516),(812,1013430327178879111),(813,217710416478274),(814,756685010740740136),(815,1878068121400131634),(816,71780786478927096825868539432771166214),(817,314468809722809181629017661471),(819,1026900988382969956),(821,574473093789347045242962256038),(822,3449173),(824,508962288733593620),(826,3984960646214528458825),(828,1121528814003601508),(830,4095654610459075035152),(832,4649056940367345631262),(834,900800198816596040),(835,1143994578694602878),(836,8892371098751414640836),(837,963850593599782998),(838,819735405523927094),(840,3468379737509561810952),(841,3449189),(842,3481957),(845,31133566489232895031689224),(847,3449191),(848,3481959),(849,314467903544939793922256085017),(850,572024230267830320),(857,9445854489055199830200),(858,3481969),(859,1035908187637710950),(861,3726611635445726216212),(862,684627416702812184),(863,123155101302916),(864,69825297104944),(865,657604719426961424),(866,1121523315238314134),(867,1878056574514536489),(868,6247244621162274576897000062631940),(870,4685720713594532995080),(871,6247244621162274576897001472032774),(876,34088551882774),(877,136354073264332),(879,968375087236694163),(886,62129185398825),(890,9187518998432269648040),(891,4706053878899433496267874852995204),(897,229252738228249),(903,9445818456958035009689),(904,68008866570379870677942408),(908,4169428086950214533137),(909,1116993323170717828),(916,8486011239493997764656),(921,100061396803607),(926,8301976196004551507984),(936,72846340934452039239540872),(937,7895895594564756512854),(942,80273342496798),(949,32644723813294625893433412),(953,9187518998432538239112),(954,508963389520125988),(955,224307687571522),(957,8486475169636828758163),(959,1044962121640239311),(960,9408924972660719100111),(961,9371914363979785339006),(962,96723511387633341406388425),(964,9150490364358582894632),(966,13134545706772720951337),(967,1040455223477985487),(968,900803498021822473),(969,1013430327178879126),(970,6936846558568018288584864599031814),(971,3911061064534164914182),(972,4685689184548448026632),(973,1117003218775326857),(975,1153061707843379407),(976,175938907127863),(980,184667377609375761),(987,1531279404482240532),(993,21476401329),(1000,881501563282706316697627066372),(1004,8486502191785355886792),(1005,1657386792057905169),(1012,169328750534692),(1017,72846082639502610793832584),(1019,59243748473242993550229637),(1021,8486403092793753395252),(1023,122060287959175),(1025,14942340133497879412767),(1026,65289410570969868984828037),(1027,8855473082259450224692),(1029,1144039663100477509),(1031,136349240836228),(1033,139650191056927),(1039,1396149973305188390),(1047,1878056574850080793),(1054,2150098843603384418180325745795078),(1060,1333121018059104264),(1065,4132548098606896791568),(1070,50476453453101348231225369),(1072,279245718563242001),(1074,2150098843603716459575852614696964),(1078,21475287071),(1079,12618036868861838114889),(1080,9408960997607635091625),(1081,210015244501054),(1082,1720444882952577055),(1083,188022797295638),(1084,169328750534681),(1085,169328482099225),(1086,3383639),(1087,2810185),(1088,3383607),(1089,1657386792527724585),(1090,6641602573642813833356),(1091,3416445),(1092,7564052382712138514580),(1093,1657386792527716400),(1094,1720444884228038718),(1095,8043501078399339872396),(1096,31133049917345685655724052),(1097,628948803891184339928281497621),(1098,1860056471401062422),(1099,9187564042126735638712),(1100,1540282755446104086),(1101,3800484190580187103254),(1102,11474338740137988890665),(1103,3383679),(1104,3137917),(1105,1540278906014588959),(1106,69824827285535),(1107,136345280765975),(1108,1612349146651205702),(1109,14563876936),(1110,14563213336),(1111,3800421132488486862868),(1112,3210012722242485690388),(1113,9187564039927511056591),(1114,101715093651496),(1115,9408961001457536663736),(1116,3121461),(1117,940868585811777301231157215270),(1118,2548021),(1119,9445854480807251869865),(1120,1878101112252096594),(1121,3416405),(1122,572004986935361567),(1123,1044962120432017577),(1124,238047824592932),(1125,3726521555206640369705),(1126,1040450275608436886),(1127,572004986935042073),(1128,154484940767252),(1129,1720444884831944759),(1130,9445854480807251845289),(1131,3137857),(1132,8302039254097393516596),(1133,572019281996062758),(1134,3025594820001578426373),(1135,1121528813467541688),(1136,101715295805480),(1137,30528992813381748808515604),(1138,9445818456959042003104),(1139,1387138925356941337),(1140,70125999509340898131779737),(1141,15089828501747556081668),(1142,170977749499935),(1143,3911061060685136248876),(1144,42540184500304883287636203684192895152),(1145,136902620020788),(1146,13422362676),(1147,1121514518205350023),(1148,1396163716932083743),(1149,8302034751047790207121),(1150,122060489056413),(1151,3416373),(1152,3800484176835083935785),(1153,238718269719232532),(1154,348490520837027634600105572523190492798996),(1155,15975159621249495539749),(1156,4685936921012873895977),(1157,572008833279582228),(1158,3726683700737352171540),(1159,1148522920622260386),(1160,77077913376038260135502000),(1161,29140413972516),(1162,3514709),(1163,10805780510),(1164,115457101795687594107355180),(1165,3383655),(1166,2941285),(1167,69822679785492),(1168,229252738228244),(1170,1148550411634614491),(1171,1144046262788087982),(1172,77380144857964065150599365),(1173,1040432681274646678),(1174,122060488810643),(1175,572019281995743280),(1176,10920801280799883444249),(1177,1860079013604286504),(1178,101166009729078),(1179,9371635123209427206198),(1180,25502253115),(1181,1148554809278390455),(1182,3121509),(1183,812149117670648948683478433833),(1184,9408961001457536655543),(1185,175925551824927),(1186,10330933333846187515924),(1188,69822679760934),(1189,3121200),(1190,42373990418677773397892898532730577030),(1191,1955571067137730707464),(1192,15975637020401310310420),(1193,21475762193),(1194,65288783381671362859958405),(1195,328796860410265617),(1196,114851162948175653555593220),(1197,833265998702510121),(1198,75264155630653003640676503),(1199,1724930340168548422),(1200,175930383663135),(1201,3449161),(1202,3137847),(1203,38387896201690914952200230),(1204,69519433125703247401992232),(1205,154487692648470),(1206,1720550988039798831),(1207,421967749342159458715783104809592705564676),(1208,169328482099236),(1209,229255422976068),(1210,1603349094557589540),(1211,314468810017979604806708379654),(1212,8855419053362740609158),(1213,1396149973036736550),(1214,423386195406536724),(1216,1720444884228038750),(1217,1396185707164639270),(1218,279253416688271382),(1219,14093884496544566927454),(1220,5152266890179807130077861703041078),(1221,34088417640468),(1222,34088551882772),(1223,534855082711522775972787028022),(1224,9445818464106941382829),(1225,175929444253737),(1226,77380144857964065150599372),(1227,102767107193236857987432468),(1228,21542944876),(1229,8188166192),(1230,572019281995685936),(1231,31133049903827740552118294),(1232,107602884474919767849213993),(1233,208915397484589),(1234,117657945956485),(1235,4685981935568670859284),(1236,93700606277005852295995423),(1237,136901278072884),(1238,136903559774294),(1239,9187564039927108141225),(1240,1261048030589820948),(1241,1080989268317151304),(1242,1261030437330010129),(1243,8892267504963593543837),(1244,118761684983831),(1245,12101392913613734617113),(1246,1026930678283411508),(1247,1026930678417629238),(1248,136902621044868),(1249,1117016417277452433),(1250,10330568534578782437383),(1251,1711563578719117380),(1252,851279847053607069),(1253,140203706007647),(1254,1477236208484032582),(1255,122060287959063),(1256,153940822007828),(1257,247727118241415188),(1258,175929444253741),(1259,136347965448279),(1260,14610330271413866733612),(1261,136904633532516),(1262,1391682107537244198),(1263,8302016732799110881332),(1264,963853893275656326),(1265,98966516727829),(1266,4686022494356817502246),(1267,6936846558568018288584863525314566),(1268,93695551328666361425813529),(1269,4685896362227478552596),(1270,15348082927576656674823),(1271,15680304481935450497072),(1272,1148554809680715945),(1273,3481897),(1274,139650191581247),(1275,1265559329550417942),(1276,391851654179397652),(1277,69827176415263),(1278,574474001590633507422337302662),(1279,187468410437652),(1280,2629913),(1281,1013430327178879174),(1282,1396146123605008409),(1283,117651435364375),(1284,32039412209129887707283500),(1285,9445854485755523735705),(1286,100064081469494),(1287,175934075297846),(1288,1540278906014556182),(1289,38552277396537348002912304428684984452),(1290,4169355996368008847368),(1291,1157562006184059030),(1292,10920927384338228887560),(1293,62870636653085369849487502),(1294,3407934),(1295,900767759061950487),(1296,972895730301067411),(1297,702609375323676722),(1298,9187564043226247266488),(1299,7674552683927042113669),(1300,170981641928745),(1301,31133566412661804285370376),(1302,1117010917370028164),(1303,1396146124611698719),(1304,279245719435616264),(1305,454897650782060585),(1306,33249260460539738727956502),(1307,9187383865151929393302),(1308,68010047175517984041107601),(1309,8560262138227098968133),(1310,9187383865151929393300),(1311,175929444253713),(1312,21475172369),(1313,819734304602374193),(1314,28412966823205623187103769),(1315,1878056576527966244),(1316,9408960997609044639952),(1317,999917878961954969),(1318,5213195832404227363577883562025110),(1319,210015244501047),(1320,7047016564264110784520),(1321,7933005276386017091719),(1322,1396163716931960863),(1323,32644723813290777401393160),(1324,4685972950910142726188),(1325,846789071945619570728416559126),(1326,9445854494551147217049),(1327,34156213174254881468710950),(1328,69521204589656107308613785),(1329,8707800064226497896593),(1330,572019281995743273),(1331,1819524075560099884),(1332,1387137825644060713),(1333,77380144799408473029337248),(1334,9445818456959042035872),(1335,9445746396066469306528),(1336,65289410679057909577621637),(1337,208915397484645),(1338,130857386434599),(1340,140754602934383),(1341,10331005444218327080980),(1342,8855401035659521876039),(1343,127558852092039),(1344,1873620046371766342),(1345,77380144857962415681773744),(1346,1040432681274491015),(1347,255041945254959779763485745174),(1348,1080963973643952151),(1349,13208364209365737611302),(1350,5192928280799654395763060313964678),(1352,101167352111254),(1353,572017632124321840),(1354,1612349146651205670),(1355,1148541614534877334),(1356,89467521238471766960316424),(1357,13577375657532561612848),(1358,140202632265839),(1359,131951059410985),(1360,1148541614467260563),(1361,11437945143302870679577),(1362,1026940575633997924),(1363,9408668240540165488790),(1364,72846082459336082153635976),(1365,13208332683068834390054),(1366,4686022481711024300057),(1367,572004986935042070),(1368,69824827228191),(1369,572019281861615652),(1370,210015244632126),(1371,210015244443679),(1373,93701196901639459355156502),(1374,16711385140),(1375,175936222445623),(1376,3210012722242485739540),(1377,391843407708020756),(1378,6752265019837868179496),(1379,5608490311776264142872),(1380,7895661374393951789081),(1381,1071984270166646953),(1382,571987392802979860),(1383,136343133036567),(1384,70126220906302428157190279),(1385,2150190453584585897409895756611588),(1389,9408924968811555397777),(1390,9150274191577006022788),(1391,21475762217),(1392,1040455223679312073),(1395,1396149973036507155),(1396,153933708468243),(1397,1657456062095818800),(1398,16643514423),(1399,16644038719),(1401,4169419064357461041160),(1402,13208440776058035019846),(1403,4169455095903125192750),(1404,12101519019901194674201),(1405,11437373169107428777991),(1406,1144034165945630846),(1407,14647975838707683155993),(1408,684616968187600920),(1409,11437553313092724842521),(1410,69823436013043914066174105),(1411,1603343596663906372),(1412,1121524411662000200),(1413,3113067),(1414,208915733028965),(1415,77077839584549018143350918),(1416,1720444884831576111),(1417,1013431976378949785),(1418,1040453574210543817),(1419,1153061708514517214),(1420,3948067158065498464297),(1421,98967388610612),(1425,1603340847884836932),(1426,945824577319936419376008642604),(1427,1071984270166909129),(1428,1085498367583903945),(1429,1148550411634532553),(1430,21475876923),(1431,9150598490336890831049),(1432,108312969494662),(1433,21475319839),(1434,1040449724912836774),(1435,10846928735012546469897),(1437,92918933807128),(1438,9408924972660920205478),(1439,175925082054687),(1440,195720251220041),(1441,33853944816854226891718700),(1442,1819512527466668073),(1443,981902380337037398),(1445,279249567927812104),(1446,71335183677949800816607364),(1447,9445881505702342918306),(1448,3137598),(1449,69827176415294),(1450,34086538362900),(1451,139649319157847),(1452,1860056472475123774),(1453,1612356293946564646),(1454,1121498023382663192),(1455,70126220906306276918108296),(1456,1261048029516038161),(1457,176481749901320),(1458,279245718563225617),(1459,8188166206),(1460,1445685719036272648),(1461,1878060425020194884),(1463,571987392802979862),(1466,70126110225834137407783044),(1467,8560262142083443769477),(1468,70126110225837986101665990),(1469,3800308532600855928854),(1472,9445881515601102094542),(1473,8191327264457543311495),(1474,210015244632158),(1475,12618036865013211799574),(1476,14647106643980540108804),(1477,175925014814737),(1478,1396146124410314777),(1480,1396172513025081391),(1482,55617266207344130883035289),(1483,21475205137),(1484,9445854489604955381913),(1486,1148554810150944999),(1487,122608969900183),(1489,9445746393866841956512),(1490,572015982051573810),(1491,886397108463022744279858692100),(1492,229256362598501),(1494,1035950524204638342),(1495,1657386792661884945),(1496,1878056573507633157),(1497,70126110225837436143992964),(1498,1013429776953188485),(1500,69827176529951),(1501,72846340934460285912645768),(1504,65288783381669163501232261),(1508,13208377720165357969481),(1510,7969822190145161560199),(1513,1544791303614152742),(1515,3800484187831408033812),(1516,77380144848956865694474416),(1518,1603340847884836900),(1523,122608030015634),(1524,9187518980837935972488),(1525,169328482099220),(1526,1121527164602753222),(1527,680113368560451615),(1528,65288783422205409042309253),(1529,1441214006856851487),(1530,3468379728163712974868),(1532,1337624619230076969),(1534,9445818456959444771017),(1535,65288783476248604302254213),(1536,20871307295),(1537,65287897906426778783719557),(1539,262474118076966323544475885574),(1540,11843233081519421972505),(1541,77379554463065167384281233),(1543,11843201538727361036295),(1544,3210102802479491235860),(1545,391851654179627033),(1547,4501446951832146821140),(1548,64987179224159200287596694),(1550,9445818456959444689056),(1552,34088551858198),(1553,30239925461014),(1554,30240126787606),(1555,175926021529617),(1556,8855198339041673674776),(1557,1116962532884914196),(1558,68010047175511386971357332),(1559,16710926403),(1560,1724939137335443526),(1561,1148550411634614494),(1562,1153045210403168337),(1563,9187564039927511056592),(1564,1720444884832075831),(1565,126035018141776923609833493),(1566,9445746397715736273049),(1567,762603104460553606615871422470),(1568,314468810017979600957679714348),(1569,32039412209132636352118825),(1570,1153045214162190431),(1572,1144046262788145329),(1573,591805464962424588981524570308),(1574,7261914757906635710466344683380773),(1575,886453927976558133305177079814),(1576,9445854480807251861673),(1581,762603103612003379225500467206),(1583,101167351906343),(1584,131957436235919),(1586,21475876895),(1587,8523538463),(1589,140204444623079),(1590,1603336999258365988),(1591,1261055726500126728),(1594,1261030437329993745),(1595,169328750534676),(1597,1116979029519540358),(1598,252559716987521837669197955076),(1600,13208332681418627137543),(1601,34088417640473),(1602,8412679160296561352741),(1604,3911061060684800499718),(1605,6247261965319256779952525995556870),(1607,8523251547150365147271),(1608,7379269634470756024345),(1610,3911061037592707383300),(1611,4686022490505305563183),(1612,999917878961954963),(1613,238710573137821704),(1615,999912380665405587),(1616,1044962121572753543),(1617,1860040527677186103),(1618,8560262142083443753095),(1619,92368641335345),(1621,13208332681416278089735),(1622,10920927384338698674184),(1623,8296352310013454361379438493581316),(1624,21476671615),(1625,968375087236694169),(1626,7969822190145161552008),(1627,11437445230550093045801),(1629,945824577910272755534022524972),(1631,3911074578082027814928),(1632,1387164214258737193),(1633,14094852773211485651023),(1634,1387164214124421140),(1635,1117002668414541833),(1636,1035941177416278183),(1637,1387146621938204677),(1638,208915397386285),(1639,196266382622740),(1640,1657386792527724561),(1641,423386197285658649),(1642,77380144857966264442429585),(1643,13134545706773056495657),(1644,98966247292949),(1645,9408961006403728113817),(1647,1387164214124453908),(1649,9187491977934352736390),(1650,72846304000435343800713412),(1651,2150190453584401461496005454520324),(1652,4021741525127057809414),(1653,4685936901771420409904),(1654,14905446623357811671084),(1656,824258248752439446),(1657,10330568534579856269337),(1660,227056332455986),(1661,1387137825308483604),(1662,1783483730783207455),(1663,84633957858852359148658713),(1664,9371594577064925405193),(1665,59485184138905807599756631675460984836),(1667,12101455965657785245703),(1668,684626311486185496),(1670,391843407707971604),(1672,9371959419221405409406),(1675,981897982156111924),(1676,8892375604548789969060),(1677,1657386792662114352),(1678,596757225156464094129975386278),(1679,16710983780),(1680,981897982156013608),(1681,819754098428919829),(1682,3726683695788543254548),(1683,59243416400319521383055493),(1685,123157383151637),(1686,32039412209117791334359044),(1687,12617964804669790478343),(1688,1603338098971279396),(1689,11438125309280345579573),(1690,1080962876816883733),(1691,1026904284635504661),(1692,510084495341827310257418862726),(1693,12617964804669790674951),(1694,9408668240540165521570),(1696,8301845569623447470096),(1697,1261055726500126740),(1699,89464237222577361268318233),(1700,1008892638462648454),(1701,3023169),(1703,1603340847884836937),(1704,571993588077110152264798060678),(1705,1153061707239252167),(1706,9445881510102470025350),(1707,7932987261437885997188),(1708,67103352950414751847989380),(1709,1387164214124494893),(1710,1657456062095761425),(1711,123705863905296),(1713,756674562762661928),(1715,1842008533156143110),(1717,14093884496544566591535),(1718,9187564043226247004313),(1719,210022761750655),(1720,9187564039927041032361),(1722,122115602805093649527742570),(1723,9445818456959444705440),(1725,1044962120633180246),(1732,508962288129220625),(1737,1873537581858717704),(1739,1080933737074188343),(1740,9445854485755054194857),(1741,75263934134592488791523476),(1743,8438495061204280295303905735229444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc1b987fb0c25 0x7b625380d10fae 0xe0c28081b711dd 0x6de246807314ae) (w 0x9bc5a283eb0255 0x10cc07787570f32 0x26f435181b7068e 0x1f3c0f687c70872)) (q (w 0x1cc1b984910f82 0x3443eb81dd0faa 0x10e41328a24836f 0x212462141ed8b6e) (w 0x1cc37286071262 0xc1c3028848843f 0x106c6b382ff11de 0x87c5c283970b2e))) (q (q (w 0x12e425f85110366 0xd3c1a3858900e6 0x87e3e687c10f9e 0x265c21080d712b1) (w 0x192c461888710fa 0x1f0410f89bb0c9a 0x102c1b98491137a 0x26ec43f841c843f)) (q (w 0x102c10f834908ae 0x13344de81ed0f8e 0x3443eb81b70f9a 0x7743e984910faa) (w 0x7744d540d186e6 0x87e1498c20836f 0xab2131c101181d 0x996440887d1422)))) (q (q (q (w 0x2c6c0dbc1b70f45 0x102c556875685bf 0x1c5463587d70b12 0xd2616f87d3005a) (w 0x1d5c07d89f718dd 0xb438a80730816 0xdcc3fd8b1b0f46 0x26d46a043498692)) (q (w 0x107c33f85eb0916 0x3ec2408455157a 0x1c5428b83ff0eae 0x2c6c20585b70f46) (w 0x1f1416f87d3005a 0xf544ca42df8692 0x1f140f6836e8693 0x1f1c21c8d170cb2))) (q (q (w 0x2364240436f85be 0x16dc16f87c70872 0xc045a88a4e8707 0x115423487d70eae) (w 0x1efc2db84390902 0xb7c3e38d71059e 0x21cc46b8b32876b 0x1f5c3ab830101a2)) (q (w 0x7b43ec845508d2 0x10e401687150f8a 0xb7c3e385730f96 0xed43d183830732) (w 0x11544fd875681a3 0x24ec3eb84810b12 0xed406888df05b6 0xb7c3e38439005a))))) (q (q (q (q (w 0xfc41b740d18b6e 0x34606883ff07f2 0xb7c3e384390b01 0xbb20f6c0d10fa6) (w 0x1f2c3df82f901f2 0x7b43e2857318a2 0x1f1c21c802d0e2a 0x1d5c06887d305be)) (q (w 0x6de06887d3036e 0x23ba0f6c49d0c19 0x24e46b5887308ba 0x192c443889f1346) (w 0x280c1a389cd0c9a 0x1f043e783dd13be 0x1d5c18084fd0b12 0x15cc3e58d890de2))) (q (q (w 0x1f4c01687150f8a 0xb7c3e3843901a2 0xdbe0db85b30fae 0x2b2a1c1cba90f95) (w 0x1efc288880709aa 0xe0c36e88750b36 0xc041b7848308aa 0x1bc439b81790eae)) (q (w 0x1f2c0ee8d890f46 0xb438a87c50ae6 0x162406887d30872 0x1f1c0db85b30fae) (w 0x11541ac402d85be 0x1f2c1be83470afe 0x16643e687d70ae6 0x1f1c06887d306e6)))) (q (q (q (w 0xb40db85b305be 0x9a44a58ccc805b 0xb601687c881a3 0x6de1b38467085d) (w 0x300a0eec4691865 0xe845c042df81ca 0xb601687d486cf 0x2d1a1b7c46b1aed)) (q (w 0xb21c1c46508d6 0xeee37683b58aea 0x3f21f5c58916cd 0xbe44c640f381e6) (w 0x23bc6b58b4281fb 0x106e4398597078a 0x10762e9890712e1 0x10be581896510e9))) (q (q (w 0x9c320818114c1 0x45c21f8a531832 0x127e2348b4e88db 0x145e267836116ed) (w 0x136026804b0579 0x35ea15ec46317f9 0x8ac151457f899e 0x16665dc87588b03)) (q (w 0x17062c888b90545 0x2e12301c9990629 0x16242e0460592be 0x1ea22e0c82501b2) (w 0x15a42e6461381b2 0x16422e6c99b0c62 0xf5467146658ad2 0x1ab663387628d47)))))) (q (q (q (q (q (w 0x1b9a357c5891771 0x1ab441346f18856 0x31242378be88e2b 0x12ec22583d50712) (w 0xb3c26a8187118e 0x168412d4187839e 0x12ec0c383d5117e 0xb3c26a82bf118e)) (q (w 0x16842c34187839e 0xf544ae825b0852 0xafc46384bb1256 0x96e0e782cf09aa) (w 0x213c3b2840b119d 0x61c12d43899052 0x1f7a12dc7e1030f 0x96c21c83d58076))) (q (q (w 0x105a214c1870fce 0x30fa20bcd23137e 0x13f42cc444b938a 0x1fac2b987e30b12) (w 0x290c30c446f830e 0x1ce4067873302f2 0x1fbc1ae87df1a46 0x1fac12d82d508de)) (q (w 0xf52237c127030e 0x11bc438835f06c2 0x15cc21487e709aa 0x1d62237c18704b6) (w 0x2c34365889f156e 0xd7c3f783610fbe 0x13542378b5d10e2 0x10a43f585730fc6)))) (q (q (q (w 0x1ce2237c25b030e 0x32d40e883a517e2 0x105c046817b040a 0x12643ed856b0de6) (w 0x1b4c33686930d6a 0x26fc58681890da2 0x16cc27e87ef1566 0x1f7426a85870aea)) (q (w 0xc1220bc5730fc6 0x1e3c2458a6f07f6 0xec39c87df02f2 0x1f9c2be8d890de6) (w 0x105c5ae85730fc6 0x10a412d846f0fba 0x122a0c3c1870fd6 0xa5c16d425b87f6))) (q (q (w 0x15cc1dd87e2882f 0x10a63f581870f4a 0x245434a86d5138d 0xbbc1f5446f8cde) (w 0x45c54b82c10f7a 0xfae21482d1030e 0x126658689330d95 0x11be197846f0f6d)) (q (w 0x1ef42d986b30f56 0x61c1f587ad0932 0x1bb421482d109fa 0x1bbc1978af287d7) (w 0x17453880830f56 0x5dc6cd8155158a 0xb441f580cd0e6a 0x10a40c386ed0e26))))) (q (q (q (q (w 0x4941d243eb876a 0x5dc1688a85004e 0x3bc55787648933 0x1d1420584990b33) (w 0x242328c3c8b43 0x44c08783a5014e 0x213c2d9879f0932 0x199a24cc7450b42)) (q (w 0x4940538153096a 0x1e4c552874502ee 0x49616881b7022e 0x1c8c09284991051) (w 0x496214857307d6 0x1c8c0dbc3bb0e25 0x61c2b98125088e 0x1eac23787ac824b))) (q (q (w 0xfae27e84430872 0x11be2b785670ba1 0x1eb224cc6650539 0xd7430e87550a86) (w 0x2c342b487bd053a 0x11bc33887ab0b22 0x150e37680d909fa 0xd7a2b3c0d91289)) (q (w 0x1eb42d0c36106ba 0x150c36b85eb0ace 0x11bc33887ab09a6 0x1bb427e80d907d6) (w 0x1cc50a876487d7 0x206406783888a87 0x159e0bc84190a86 0x2b445bb8a210749)))) (q (q (q (w 0x1746269840106c2 0x20a42e881f51031 0x7ca0fac0d90ace 0x7d437f41f380da) (w 0x20a20f9c0d903e6 0x110c21c88190a86 0x15cc1f587b103e6 0xed40928429030e)) (q (w 0x7ce3768744824b 0x4942ba802d0e6a 0x3482092c1870ae6 0x1b1c50e41f587f6) (w 0x150e434830107d7 0x159e16887b90c76 0x1db42b389410a85 0x2fe465645438f72))) (q (q (w 0x1904041870504de 0x2f340aa810f00ba 0x1d2c06681771b36 0x150c418840b0d76) (w 0xcbc39582d1088e 0xb40c888210a52 0xfa22a1c7b91096 0x1d2c3828d5f011e)) (q (w 0xd7c434876d0856 0x134c16886b30b66 0x9e41c6435f8886 0x1c140bc84010906) (w 0x21f42f48c750e96 0xcdc30a861d065a 0xd7c3958d350546 0x134c42581910816))))))) (q (q (q (q (q (q (w 0x20c213cc02d0886 0x134c22182790b42 0x1db213cc7b90a86 0x31943b6435f98ce) (w 0x15d413c442b8c62 0x10a40c38573024a 0x2b7a13cc83f024b 0x14a43a244298c62)) (q (w 0x20c1d245438e7e 0x53c0aa8bcd021e 0x34942b586ba874b 0x15ae1dd88368acf) (w 0x15cc0c382790f5e 0x2ddc35f4125824a 0x290437e807b0806 0x288415188ff0c62))) (q (q (w 0x36440b8361087a 0x1ee0c884cd0a52 0x205c177832f07d5 0x45c2c386c5142e) (w 0x1ec39082d10882 0x18c4658407b899a 0x15cc03d8836830f 0x210a03dc1250fc2)) (q (w 0x49463582798d5a 0x61a03dc07b104e 0x205a0c3c721105e 0x73c0c18187166a) (w 0x20dc38a8c6b1086 0x1ebc63588430ae6 0xed409287e100f6 0xe641f8899480f7)))) (q (q (q (w 0x15cc25c818399c6 0x49451285b7099a 0x16862a1870a830f 0x35b45128439023d) (w 0x17460928003000a 0x20a440a85290e3d 0x16dc35181828c77 0x174416889a48307)) (q (w 0x29bc60e80088ccb 0xc740988d088cdb 0x1c72337c6390bd6 0x1baa1bdc72306f6) (w 0x3645aa86130602 0x1e44337865506f6 0x59c0b280370312 0xfe419f800908a6))) (q (q (w 0x5e404c848107ba 0x1dfc1a38b9f0cda 0x15cc3328439097e 0x15d401681db01de) (w 0xb4409284cd0b6e 0x47a01bc5d10572 0x2661ff84430a2e 0xdc08fc003000a)) (q (w 0xde2e882d1024a 0x15d401685730b41 0x174416880370132 0xde0018005024a) (w 0x4e44728b9f0909 0x7540c1858712b6 0x16dc2b980370aea 0x76c0018125099a))))) (q (q (q (q (w 0x1d541808b54806f 0xb44167871301b2 0xdc2ba802d01de 0x3644ff87b68133) (w 0x1ec438987ab0f5a 0x289446f843903c6 0x15d401680991ada 0x49401b80ef0ae6)) (q (w 0x1e94059811c8133 0x1409280370132 0xf409240378006 0x237c68e4099806e) (w 0x1ef416781cf144a 0x4940b2c4cd18d6 0x1cba0b3c099006e 0x213c0f1c8250a52))) (q (q (w 0x14a408f882486f7 0xb463582d10e5e 0x237c0f1411f8aea 0x31ac427811f1ada) (w 0x2642ba802d02ce 0xde0928573006e 0x36404cc8d11a85 0x64441a872f0ee2)) (q (w 0x31ac4278783126e 0xb401b857302ca 0x1ef208fc1250aea 0x47c086416786f6) (w 0x60a08fc125094e 0xec16d418380ae 0x204c5aa41e38fce 0x1c5c2ba8d230eb2)))) (q (q (q (w 0x1ec08f859301de 0x2e7c1f8855686f7 0xcac472811113fa 0x35b409c805500ae) (w 0x1df41bd80b3088e 0xdc09285b7099a 0xffc61b405580f6 0xdee02b836d0273)) (q (w 0xc042f581290e19 0x16445b389e30dae 0x2d40bc8bd909f6 0xd141ca805d012a) (w 0xdec239839d0916 0x164c077836d07fe 0xb3c16885b70aea 0x1a1204ac58900ae))) (q (q (w 0x199c32e86bd0a52 0x14bc04a811906c2 0x160c25f84bb00ae 0xb408f80370ae6) (w 0xb4409284cd0aea 0x2b1a01bc2b9059e 0x17543af40958816 0x164c1c48aaf0eaa)) (q (w 0x2541b6c8df0816 0x1eb204ac43901de 0x12fc0d980950c76 0x237c0c1843912ba) (w 0xb401b8d6d144a 0x15cc08f80550aea 0xde03d8125099a 0x1d9402ac5290ebd)))))) (q (q (q (q (q (w 0x34740d9836d01f6 0x31ac25e81670c76 0xdc0768a250872 0x1ec2ba802d11be) (w 0x2562b98125099a 0xcbc2cb86c70db9 0xbbc04a8723115a 0x12f40b385890582)) (q (w 0x237c0768a2518d6 0x14442b98575005a 0x49401b8a85030e 0x193c3db409580f6) (w 0x1c4c3d887ab01b2 0x162428880950f5a 0xb040b3818705de 0x237c21c84bd150a))) (q (q (w 0x3b42b98a2518d6 0x1ec2ba802d006e 0x178c4a24095824a 0x1eb43d887ab105e) (w 0x31ac0b3411f81b2 0x4942ba802d0ae6 0x60c2c983888307 0xdc0768095059e)) (q (w 0x1ec2b981250aea 0x1be42888cd4830f 0x184c27d85010766 0x20743f885c10546) (w 0x164c0c385290322 0x36408f863b0306 0xb401b80ed0ae6 0x133403d85b70aea)))) (q (q (q (w 0x47e04a82cf024a 0x1b5c2c884fb0f09 0x162447f85d30c62 0x61e06c802c8307) (w 0x6446428c670ea9 0xb40c181870546 0x4942db8573099a 0x49463585730712)) (q (w 0xe542f489d0830f 0xa8c196861d06db 0x64406c840b066e 0x61c0b2884f106a) (w 0x47c1ff844318d6 0x1ec2ba802d0ae6 0x2541678125099a 0x1d9402a8754823f))) (q (q (w 0x115406c81671216 0x10e44a088cd0862 0xdc0768573023e 0x133403d8575005a) (w 0x15604a82cf024a 0x1c8c19783eb0059 0xc0416787130ae6 0x15d401b80ed0e1a)) (q (w 0x47e04a812500f6 0x1bc20b2ccc31911 0x1c7c2458cd902f2 0x60c15188cd13c6) (w 0x47c456871d07fe 0x1c8c0c88c6b0e5e 0x3b42b980550e26 0x16dc2ba802d006e))))) (q (q (q (q (w 0xb3c09284cd00f6 0x319c3ac4055812a 0x31ac3f788cd0fbe 0x49402a80370886) (w 0x78c3ef409580f6 0x10c422a890a823f 0x348c08f84390eb2 0xdc01e8127005a)) (q (w 0xf602a807b024a 0x1f9c0ab896d0895 0x174c44f8589005a 0x19cc33486390bd6) (w 0x4346b887df0f6e 0x348c29487a5007a 0x15cc3f184a7005a 0x15404a87dd024e))) (q (q (w 0xf62ba807b024a 0x19dc36e89ed02c9 0x64419786bb0d8e 0xfe4505410d8816) (w 0x1e3c3c98305023f 0x1f7408687390fbe 0x31ac01687ef012a 0x2cc22385750f4a)) (q (w 0x1f9c3f1803d0e2e 0x16dc01b805502ae 0xde092857300f6 0x159a01ec57505b5) (w 0x279a02ac32f0322 0x220443e85e90bf6 0x36443d86150c3a 0x20d203dc40b0202)))) (q (q (q (w 0x9c468d409596ae 0x18544408d32821b 0x1ef427c85c4824b 0x20d40928037051a) (w 0x2542ba8037005a 0x29bc08f8afc812b 0x5dc43485b70f1e 0x186c34a88430942)) (q (w 0x13e404a8441065e 0x12440c881670e9e 0xdc0ed828d104a 0x2dac318411f8b8a) (w 0xbe430183150aca 0x213c405877109fa 0x19c2092c0370ae6 0x59606c84fd08de))) (q (q (w 0x59e47f86310f41 0x82465a80310869 0x2340bd8a3900f2 0x1e621c84d505b2) (w 0x1cbc0b3c16710f5 0x9d4384884300f2 0x47c3de8037012a 0x1d3a03cc12504be)) (q (w 0x2d8438482e502f2 0x1cbc06c882f0bc6 0x15cc0598439109e 0x1ef403c88691086) (w 0xed44128095023e 0x1dc407c812880f3 0x21ec06c861d0bd2 0x2c141c9872f00ba)))))))) (q (q (q (q (q (q (q (w 0xb44218ae11a22 0x10f426980370aea 0x1bd404a807906c2 0x25403c80370552) (w 0xfe01f89e680f3 0x171a04ac2f1043d 0x356c24a810b003e 0xabc14a829b053a)) (q (w 0x55c31585d312f6 0x35b200fc28d0552 0x42e38f883105b2 0x35b42d98d9710d1) (w 0x135401b82d91732 0x1d8a085c10b1676 0x209c6358079114a 0x42e01b810b107e))) (q (q (w 0x308a08fc83b0075 0xd3c64441258212 0x16ec1818ac308b2 0x61e14682a902ae) (w 0x1c3208fc11f104d 0xdc2d98b99024a 0x2e9401d41e389aa 0x102c0f1807905f6)) (q (w 0x78e0168037051a 0x9d40668a390df5 0x1e417d857b134e 0xb645cc84470b66) (w 0x78c01b84d50e3e 0x78e016810b023e 0x166210fc5730e89 0x33416c8d9b0ae6)))) (q (q (q (w 0x1e401b847f0816 0x269a172c02d043e 0x1e4172830385f6 0xb964d6802d006e) (w 0x2e6401684db006d 0x3362182c5b309aa 0x16cc5cc8305024a 0xa340f189ad05ca)) (q (w 0x47c26a8037005a 0xea085c5750216 0x25942f6411f99f2 0x10cc22a80ef0b36) (w 0x2522092c2fb085a 0x8fc63e41e38366 0x17b44c180d301b6 0x18e43158921062a))) (q (q (w 0x30e419786e50dba 0x12ec59a85110e3a 0x76c1548157094e 0x15cc39181e305f6) (w 0xa3426a810b0b12 0xb9601b8575005a 0x31c1d782e102dd 0x27c44a6830f02b2)) (q (w 0x1ffc218811d06ba 0x10b42d384810b56 0x1e42d9846918d6 0x1c8421c870b05ca) (w 0x31e01b810b0552 0x81412f81891225 0x44432080870052 0x167c21684310176))))) (q (q (q (q (w 0xa3403c8c6b173a 0x110416c8587006e 0x19aa05dc4d51942 0x4764938c49096e) (w 0x15140b7c3c50a4d 0x164418a896d1872 0x221c31786e51616 0x259c31188810c56)) (q (w 0x47425d81b31306 0x55c253858d0b12 0x15cc016828d0552 0xdc17d859309aa) (w 0xa340f184ba823b 0x78e01b80bb09aa 0x11542cd88c90dc9 0x62419581110862))) (q (q (w 0x49425b82010052 0x4740f185110aaa 0x32843bf80bb05f6 0x31c16c84410b0e) (w 0xdc2ba802d051a 0xa60c2810b09aa 0x1b7415989b910e9 0x10c205dc3090c46)) (q (w 0x45432040c78222 0x47644f88748217 0x1c8421c8b010e3d 0xaa401e858683c7) (w 0xf62db84cd006e 0xf40f18c6b00f1 0xf63908029006e 0x1c8c01e83bb0e55)))) (q (q (q (w 0xf601487130ae6 0x78e01b82fb00f1 0x8064a98d4b0fb5 0x1d943aa86ed0ed9) (w 0x15cc17c8575005a 0xa40f1803718d6 0x20fc2b9856a83c7 0x20fa170c7af18d6)) (q (w 0xcbc4b942e598d6 0xa4170430589fa 0x9c42bd833a85c3 0x1e401b80290f5e) (w 0x232c281430985c2 0x149c354820b04c2 0x293c2cb83c50c22 0x1b5c372820b8b22))) (q (q (w 0x15d4016828d083a 0x78c1548157094e 0xdc01487af1076 0xc2417080790b12) (w 0x1b94585820a85c3 0x55c2c4841d0dae 0x1d2a105c28d0552 0x2a244184309987a)) (q (w 0x2204156830908d2 0xaa44258cc10c2a 0x1e463585b3051a 0x129c01b81e30416) (w 0x15cc01e82e1088e 0x1d5431588f88613 0x293c23186e50f5a 0x12141fc84551a42)))))) (q (q (q (q (q (w 0x23840bb8a0b079a 0x35b42db8c6b00f2 0x111c01b83090f72 0xc26014803d05c2) (w 0xed2085c10b0861 0x13f45b343098612 0x316a195c589061f 0x30e44c185190372)) (q (w 0x1b94062888111fe 0x10745b7862f0c62 0x211c3d882711326 0xb414689a70656) (w 0xaa40ab85730aea 0x78c2c480370612 0x10c41e432b8052 0xab414d829d04ce))) (q (q (w 0x174c18a89d512f6 0xaa40ab86390c56 0x11940fa437b851a 0x5ec242848b079a) (w 0x33c0bb873483eb 0x7d437787db0f56 0xc3c2c5837b0d72 0x15cc2a087b50f62)) (q (w 0x111c2d98575005a 0x104c65141f5806e 0x3142e488650c5a 0x55c4bd82ad0372) (w 0xa7414d818f0552 0x220414688ff14d2 0x1bb43178631108e 0x15d401681f51326)))) (q (q (q (w 0xc2419580790ae6 0xa40f18037094e 0x42a014c03d05c2 0xbec105403d818e) (w 0x107457d82f6818b 0xa3415481570c56 0x42e4ba8590818f 0x39c5ff8bcd0869)) (q (w 0x38622082d701c2 0xb20f1c32f0f55 0x2ed45bb40e181c2 0xd9453f839083eb) (w 0xb8600789788417 0xb8217bcac91051 0x5e412d42e18026 0x29bc60582e084b7))) (q (q (w 0x23ea184c17904b6 0xf041bc430f87f6 0xcae358864d07be 0x2bda1b2c0f90261) (w 0x20ec03d437b8a32 0xebe2538389904e 0xeee1da8029006e 0x134c5f6855316f1)) (q (w 0xc1a2820a87d7 0x161c1f584088417 0xf3c25f81f90122 0x82c0ea8bed16f2) (w 0x134c01b82a90ae6 0x146a883ba83ab 0xdc15481d516ea 0x82c1b98029024e))))) (q (q (q (q (w 0x209a0eac4d30ae6 0xd1c1b0820b9826 0x75401b8029076a 0xeee2cf807883ab) (w 0xfae59a81f90ee5 0xa41b983af0769 0x4941dd43af806e 0x2c9c2c38511085a)) (q (w 0xdc1d7836107d6 0x4960ea84d3076a 0xaa425386f50711 0xdcc1da8029006e) (w 0x13cc60b4125824a 0x36403d840b09ea 0xa401b84a7051a 0x2afa0eac3b506e6))) (q (q (w 0xe2643d88ff0c62 0xa401b83b503aa 0xebe4438b0c83ab 0x18940fc8d710b19) (w 0x2dd437a84bf0efe 0xd842b98ae103ea 0x134c01b82a903aa 0x20ec4f34125824a)) (q (w 0x2204146840b15f6 0x209c473861510fa 0x110c0148037094e 0x6441b98125087a) (w 0x445841d5876a 0xefc0b4835b0c86 0x55c2538421083e 0x4041da83730552)))) (q (q (q (w 0x2faa0b4c0370052 0x174c12285f50002 0x129c0b4867f0c56 0xed414682a902ae) (w 0xdc014810103aa 0x110c10580288003 0xdc1da8125087a 0x5a4023800082d3)) (q (w 0x10f422188268003 0xfc09741d5824a 0xa5c15480d91182 0x18a42f485cb0202) (w 0x5a400082af0c46 0xa3425381d50202 0xdcc0148037076a 0x420581d48003))) (q (q (w 0x494221833a8003 0x1b5c08540018002 0xa6c30d85d30d2a 0x25b40b78c38807f) (w 0xbec36c410b949e 0x10c4097c0ef024b 0x234c41786dc82d3 0x115421787650ebe)) (q (w 0xa401b858902d2 0x5be21c8001076a 0x75606c85e316c1 0x11a42d582ef1905) (w 0xa340b780790b66 0x5be0148037076a 0xa41da8165107d 0x42a0fcc001102e))))))) (q (q (q (q (q (q (w 0x150441786310dba 0x129c03c858903f2 0xa401b82a902ae 0x20dc41d8001102e) (w 0x5941724079876a 0x20dc00088170052 0x15cc0b78079076a 0xdc1c483b48003)) (q (w 0x2faa000c0010052 0x274a03cc5911172 0x408083b501b2 0xb82000c0370052) (w 0x96c24283cd08ca 0x21ec08f86148053 0xb401bc40b051a 0xffc524410b8aea))) (q (q (w 0x11a4551411f8886 0x10e42b9855082df 0x22040b7811f102a 0x42c146887b0c2a) (w 0x2ff2085c575005a 0x1f9c1ea811f88d2 0xb3c2d9810b0fba 0x172c19184248217)) (q (w 0x23e406980db0c52 0x115438681091586 0x47c38f839b0816 0x1c5c456871d0e4e) (w 0x4167810b0e4a 0x16cc2ba802d1732 0x47e01d88148217 0x35c46cc81f9903a)))) (q (q (q (w 0x47a085c5b30216 0x205208fc81d1282 0x47c3ee8439006e 0x15d40168b990e3a) (w 0x354c5c0420b8b66 0xdc40a8469085a 0x1c7408f87dd0416 0x15d40168b990002)) (q (w 0x2aea08fc10b0b66 0x22040b78b9101e6 0x65c0cc858b0c2a 0x13f401f807910f6) (w 0x20ac414883101b2 0xfe146871f105a 0x55c01f80371675 0x15cc1ae8d99059e))) (q (q (w 0xb40008b990216 0xde08f85b30aea 0xb3c01b87e707a9 0x42c08f8d9906ba) (w 0xfe58480378b66 0x11a42168d530fb1 0x401f88150872 0xde01b84e90b66)) (q (w 0x2e042d383cf0901 0x3ce16a802c807f 0xe5404889530e11 0x2c32085cb23065a) (w 0x5be4c0811f9142 0x1d2c3a387450e9e 0x115401b80010ae6 0xfa423c88e88417))))) (q (q (q (q (w 0x30a416c837502ee 0x208422184e90e56 0xabe485876c848b 0x9142ba802d01b2) (w 0x82c22a803710d2 0x31945868122848b 0x1b9436e8639110e 0x2ee43b342e1848a)) (q (w 0x261c2b9884509fa 0x91422a800105c2 0x1a4c08542e18b12 0x42e36b86d10c72) (w 0x152c023823f0385 0x246c35a88a9152a 0xa7423b86150c36 0x42c53989390ad2))) (q (q (w 0x13f406c82a1032e 0x15cc2ba884f005a 0xb8442c881110c6 0x76c0008d9908f2) (w 0x110c2748037048a 0x1b9431c8a0e8387 0xb3c3f287ef1302 0x91422a80010386)) (q (w 0xebc40c41c3806e 0x20944c085730dba 0x115401b80011036 0x24c1f488e885c3) (w 0x1c8c0b7872e85cb 0x11ec17287250ae6 0x70c5ae8d9908f2 0x417084e90886)))) (q (q (q (w 0x9141058455006e 0xb416988f28387 0x7e621c81f885a7 0x23fc4b984150539) (w 0x11dc1e088a885c3 0xd6e27e893911de 0x21ec14e88930e5d 0xd6c36b85d306bb)) (q (w 0x188c34e86b11722 0xa34154815705c2 0x1dd40cb886309fa 0x152a1cdc00110b2) (w 0xf241cd43af88ee 0xd76146835c8737 0xeee1468b8d0ee1 0xdd40bb847905c9))) (q (q (w 0xb9622184e905b2 0xdc1ae88bd0775 0xed41cd85c486bb 0xdc22a82450386) (w 0x269c06c872486eb 0xb941ba822105f6 0x9141058001076a 0x88447a420b8386)) (q (w 0x2094000881b0386 0x70e12280370416 0x2de43f981fd1505 0xffc1cc83d307ae) (w 0x8442878bd88417 0x2de44ca853f04a6 0x27d45b3424587fe 0xd7439742e58b12)))))) (q (q (q (q (q (w 0x314405982e50fde 0x110c46a802d006e 0x2f6427d81c30b6e 0xdc2db853f04a6) (w 0xb960e184e50002 0x158449481fd1775 0xb9447841fd87fe 0x15cc0fe825704a6)) (q (w 0x16dc27280010416 0x70c1ff88df0886 0x10bc3af41fd806e 0xb3c16a87dd005a) (w 0xdc4128455135e 0x7f40e180b30e3a 0x94e2058c908417 0x1c741058439102a))) (q (q (w 0x70c05981fd104a 0x94c41241c3806e 0x191432d41fd806e 0x144c1ac83bf0952) (w 0x16dc41085a306fa 0x206c246881d0fe2 0xefc145420b8002 0x26cc1be8bb902de)) (q (w 0x124440e87f10b12 0x2094000881b1042 0xd22129c1fd006e 0x10b43ec839907e2) (w 0x2054105825309ca 0x20940e1800103fa 0x7f624881f9006e 0x2054216834706f9)))) (q (q (q (w 0x208401d80011036 0x70c0fe871d0166 0x7e401b8825103a 0xcb411a403b8082) (w 0x24c474839107ba 0x7f611083b483f3 0x156a105c0010e4a 0x6cc36582bf113e)) (q (w 0x15cc39188db14e6 0x1c941058b5d0e2e 0x7e2105c5890002 0x123427e837d068e) (w 0x29c430f41f98a26 0x110c3f1874502ee 0x7e42b9809305b2 0xec0fe844309d2))) (q (q (w 0x28f42b983c283f3 0x110c274817707d2 0x7e43a382d90126 0x150401d80010416) (w 0x2cc0bb874a83f3 0x9340188d5883fb 0x13a4000846d14a6 0xb640498cb5147a)) (q (w 0x18ac37b89a88063 0x1d2c37282d314e2 0xb6404984e9156e 0x7f40188831146e) (w 0x2cc0e1803b0886 0x1caa0fec0b30eda 0x70c0fc81fd0272 0x7e601d81850886))))) (q (q (q (q (w 0xea437b8033092d 0xce04984e90002 0x204c2ba898d0059 0x37451e80cd0ee2) (w 0x28dc01880330fde 0x1cbc05980dd147a 0x70c01b818503f2 0xb2018c03b0886)) (q (w 0xdc018857502ce 0x221c21382e08067 0x6cc45d40dd89fa 0x824085820504be) (w 0x254c38484010122 0x6240cb80dd0c62 0x21a427e80d90542 0x15d44d7884f005a))) (q (q (w 0xcc3f782cf0ae6 0xdc00088591022 0xc401d844309d2 0x2c8c51d85488067) (w 0x1a4c3b3851306fa 0x162427e8a730da2 0x10ac3188c650d62 0xde00084e90886)) (q (w 0xda048c4430271 0xde2c480d9071e 0xc0463288d71119 0x4e642587650217) (w 0x15cc0488037108a 0xcc01d81c30002 0x792019c3b50062 0x15cc27540378376)))) (q (q (q (w 0x25a201dc0010b0e 0x353a048c28d0002 0xa64119865f0b1e 0x22bc210889b0cee) (w 0x3b424681e301de 0xb442b9803b0f62 0x102c22380910f4a 0x43d9834d06e6)) (q (w 0x358c27b403b852e 0x16cc2db87bd0f72 0xed400087b30076 0x10844a8867e8077) (w 0x1ecc1a6840b089a 0x3641da40918002 0x3482048c7130122 0x10e46058a6f04b6))) (q (q (w 0xfd42318d2082cf 0x2e8c21b848b090a 0x423283668387 0xcd40cc88e283cb) (w 0x6fc0e081ec83f3 0x7f626784c083db 0x1eea0facae103e9 0x133c488420b8886)) (q (w 0x3ec622897c846b 0x3644a087ad0eaa 0xffc2ba802d05b6 0x93638988df09c6) (w 0x22ca0b3c17902cd 0x374318425388ce 0x39e073802c8533 0x9041138a090539))))))))) (q (q (q (q (q (q (q (q (w 0x1d52113c317063a 0xf42120c7b30c92 0x67c01642a18212 0xb4e16b802c833f) (w 0xb20d4c1a90059 0x3ac01642a7854e 0x38e071802c81d7 0xb2074c0e90059)) (q (w 0xa9401642d58aee 0x6960d2802c854b 0xb2164c2c90059 0xa5c16e42d785d2) (w 0x6b614b81ac85b7 0xb20d8c2970361 0xa5c10d42dd9392 0xb865ff802c8437))) (q (q (w 0x34aa172ccf10059 0xa5c4f142e9852e 0xd6614b8d348693 0xb21aecb950059) (w 0xa5c442402d8e22 0x8e614b823886eb 0x121a076c29701d9 0x30920a3c481028e)) (q (w 0xf1414542978212 0xdf62c4859710e6 0xe3e0f48a750701 0xd9a1c8c0e51a4d) (w 0x12920b1c16317ce 0xd9e28285630756 0x1cac1b98033036d 0x6de39685730e46)))) (q (q (q (w 0x1eea1cdc27116f5 0x401f43a995be 0x1eb201fc4430b66 0x1db21d5c75519a6) (w 0xeac0f9883119a6 0xed401f845508d2 0xfe0db83730066 0x33ec14e84c703d1)) (q (w 0x23fc300806d0c26 0x1ff442388450dfe 0x2b7c37686310c66 0x1b44a743ab81b2) (w 0xeac42587050322 0x254a1d5c0d9153e 0x1ee43d886ef0532 0x33c0bc83b50756))) (q (q (w 0xdcc0008033007e 0x18c41d4403f836e 0x220a14cc03f10ce 0x1ad463a810d0cfa) (w 0x18cc31a84150bca 0xdcc14c83a912e6 0x13f4406885f036e 0xfc43387bb109a)) (q (w 0xa6621b8b5e836f 0xea613a85cd12a5 0x15a414e88b906b5 0x1ac434e8775032e) (w 0x2cdc655435b81ba 0x182c02285f70252 0x1b5c2e98879187e 0x99c1ad80790b22))))) (q (q (q (q (w 0x123406c84fd063a 0x178c3188775032e 0x122a022c0dd0d3a 0x2e8c21b8a6f165e) (w 0xc0413a86c080f3 0xeae4d88822832f 0x16ba1ddc4650429 0x221c24c43bf8a6e)) (q (w 0x30ac43543c191fe 0xf162c48cba8787 0x22221e4c437152d 0x62c11443cf8192) (w 0x16dc37688308453 0xf56281859087a3 0x1bec1ebc32f0e31 0x3943a043eb9472))) (q (q (w 0x15cc10088288813 0x20c42048a390df6 0x49c01880b305b2 0x5dc3a04201888e) (w 0x330220fc44702aa 0xb4416987df0486 0x5c000882b083e 0x10244d682010f5a)) (q (w 0xc0454688348403 0xf44418895705de 0xed43768761190a 0x1d4c37d80030f0e) (w 0x20542b98829000a 0x80404387ad0112 0x356c4b7829e87a3 0x1fd44168c85051a)))) (q (q (q (w 0xed43d681bb1052 0x17f41a888ff1102 0x9bc0f48a2b0bfe 0x1d4c37d805d002e) (w 0x20542b98829000a 0xf443ef81bb0112 0x20ac10080870f5a 0x90c4b840058002)) (q (w 0xb4416987df190a 0x15cc3d68829000a 0x20ac00b8201010e 0x743c640058002) (w 0x90c4f9869503ce 0x5e0dd8cc10c36 0xe1437680ed1061 0x1eb464280170fbe))) (q (q (w 0x20a400280011056 0x1f6c24d86fa802f 0xfac06683c10d62 0x4415838509fa) (w 0x49c0188005088e 0x16059883105b2 0x188c60b8b9106b5 0xfac06683c108de)) (q (w 0x111c3fa882d09fa 0xb640938031091a 0x441580b31062 0x5c00287df051a) (w 0x20cc1da88331052 0x5e08f888c800b 0x189c16586a116b5 0x2ce17d89830a26)))))) (q (q (q (q (q (w 0x12076c1bb13c9 0x1641388330ae6 0x1b2208fc0e702a9 0x62c0c7856d0956) (w 0x1582100c2a3053a 0x1f7a14fc489016a 0x2fd2165c733140e 0x118c3ec43518a6a)) (q (w 0xe162da85ac86b7 0x174c1d986d71345 0x11441c043b38b12 0xfae2d987bc87a3) (w 0xe940a984b50c79 0x8843d2811705a2 0x15cc3dd40e181c2 0x1d5465389608813))) (q (q (w 0x3645b0441f82f2 0x24401d87ba884b 0xf7c2a4403b8f56 0xd6e21c835a8123) (w 0x902213cb370701 0x103c3dc86ef04ea 0x90600084430bb6 0xd6e00083a106b5)) (q (w 0x1974538857d0f75 0x5dc0e1843f0222 0x1ee411087a48857 0x1ecc1da85b7149a) (w 0x10cc0e1838b0f76 0x19740c08aa10f7a 0x18f42158805029a 0x1eea0c0c177087e)))) (q (q (q (w 0x1fc5298b750b0a 0x70c0c0800306c6 0x1ebc21f840902ee 0x364622890a80ff) (w 0x1c4c3dd83b50b6e 0x1ebc1ff843700fe 0x12020c0c7550f7a 0x6040e1c4690b6a)) (q (w 0x6063d7843707fe 0x60403f8409036d 0xed43dd407f8f5e 0x102453987b0836f) (w 0x1ef42c481810f72 0x1154120436380fe 0x1eec00087b31302 0x1b2c31c889f083e))) (q (q (w 0x6043dc83630dae 0x1fe03f87bd0f5e 0x5dc0b380e107d5 0x59438c87130dde) (w 0x1ec40f187ab0872 0x1fc20480010f66 0x3863d781b70f76 0x16dc5358a6d1a41)) (q (w 0x1fc1ad80e10f72 0x7520c0c7af0872 0x10243d887ab105e 0x6040bb8713076a) (w 0x1ee42db81670dde 0x1eec03f87af01c2 0x138c3c0824480ff 0x1202070c0010b6e))))) (q (q (q (q (w 0xffc1ce824508ca 0x10240708d2082cf 0x1204126847281c3 0x59c07083990e1e) (w 0x102410583ff09c6 0x1fc3dd85b70002 0x1eb401d87ba81c3 0x1141da403b80fe)) (q (w 0x10243d887a70f6a 0x1ee43dd80010f66 0x5ba0b3c03b01c2 0x5dc06787bd1ac6) (w 0x3843dc81670e26 0x1eec00087b30076 0x1fc3d684090f62 0x1b6a01dc7350f5e))) (q (q (w 0x2d04423407f88c6 0x104457a40e1903a 0xe841ce840682cf 0x6de21b840e8303) (w 0xec0eac0711461 0x32020f1c1b3039e 0xa440c7820115a6 0xa74151856d051e)) (q (w 0x12ec58784be8403 0x21ac27b88568417 0x102c33142419066 0x3540348c9a848b) (w 0x93606c890281ab 0xdfa1b1c3e519a1 0x82401d4047808e 0x44408a880e8413)))) (q (q (q (w 0x1f603e803a8717 0x110400081110ef5 0xc4376803a8223 0x1a3419986668063) (w 0x816102803a873b 0xeb62d487c30759 0x14220fec53103f9 0x203a1f5c0a907f2)) (q (w 0x11a412b44078002 0x16dc27189290902 0x8641a283990f3a 0x10dc19484190afe) (w 0x203a12bc64107fe 0x95e12b84098ae6 0x95e12b89c1101d 0x104619485730f39))) (q (q (w 0x122c14380b50725 0xec4019856306e2 0xffc22184e30732 0x10441a1834506e6) (w 0x95c3ce80010b6e 0xca410c82130c82 0x139c01d40338d7e 0x84e1aa875c816b)) (q (w 0x11a41c142198d1a 0x7962d981e484af 0xdba143c17505bd 0x20c1c842df8b6a) (w 0xd160008b808653 0x66a1b7c5b5093d 0x13bc5a1419b8a42 0xa60bc80288707))))))) (q (q (q (q (q (q (w 0xdea0fcc0db03f1 0x16244b6437b8a36 0xa7e202829e8723 0x2a9a0bec18f02f9) (w 0xea1d8c2a9126a 0x10462c382d985b2 0x107e6a7858f1875 0x313401d80ab091a)) (q (w 0x38433d86a10ca2 0x34c445783730922 0x102c5c386770466 0x139401d40ab865e) (w 0x9fe13f803a81c3 0xea140c2810075 0x67c01d41a18342 0x10ae274803a833f))) (q (q (w 0xea216c4dd0075 0x138401d442f8996 0x10d6268803a8863 0xea21fc4d70075) (w 0xa1401d42cf859e 0x9ee13d803a850b 0xea046c08d0075 0x21c01d40938126)) (q (w 0x216042803a810f 0xea040c0810075 0xb3401d41a5834a 0xb1e163803a859b) (w 0xea0fdc1fb0075 0x72c01d41c98392 0x7460e8803a8397 0xea0e7c1cf0075)))) (q (q (q (w 0x22c01d41a7834e 0x7be0f7803a8117 0xea0f8c1f10075 0x3cc01d41cd839a) (w 0x7fe0ff803a81e7 0xea103c2070075 0x76c0eb403b8406 0x6b60ed81ac83af)) (q (w 0x13b2101c1db0511 0x76c04b428983b6 0x105e0ed8416812f 0x106a0edc1db05b5) (w 0x73416142db89de 0x2aac48e8c6c8837 0x11245ba444b891a 0x3842238120889b))) (q (q (w 0x190435f812185b2 0x111c35f4451901e 0x843334453901e 0xb44169868d0ae6) (w 0x114440780010d6e 0x161c2db86be8043 0x203c32084530042 0x118e1da880e8043)) (q (w 0x3bc0668d9b0d7d 0x102c05580150d76 0xd341ce82d1065e 0x138c34280010d6e) (w 0x199c22884630322 0x203c320802109b2 0x33040fc8242802b 0x54002898f051a))))) (q (q (q (q (w 0x1364333848d08c6 0x1adc22884530042 0x49c4078001030a 0x60c34340158c82) (w 0x138c35f85b71282 0xa8c40786850c82 0x64429486570d1a 0x8600a86bd01b2)) (q (w 0x8601084090ccd 0x8601084070d6d 0x10e42c382cf0431 0x5435e86bf0b6e) (w 0x203c320802101c2 0x5410986bc8043 0x19a41fb8d92830b 0xcbc417834d03f3))) (q (q (w 0x199c34287b7091a 0x1a34167857311be 0x435b86bf030a 0x1a2c06c8641063e) (w 0x61600a86bd0042 0x312c1c68bad053d 0x16dc1ff8443072a 0x138c3d486bf0d86)) (q (w 0x199c29481910d0a 0x203c00081850ae6 0xcc320802101b2 0x118c00ac0150d7a) (w 0x333458882768067 0x84e0bc8aa8830b 0x9de04f8219850a 0xa62124c56f0491)))) (q (q (q (w 0xb34659429987fe 0xa0413d8222853f 0x19402381e684f7 0x32da023c64d0bfe) (w 0x19617c827111da 0x79e16681fb0585 0x5a203fc46700fd 0x10e41da8a4f08aa)) (q (w 0x7ee21c825282d3 0x2f2048c5150121 0xca024c0c10092 0x2f665a81530226) (w 0x13605e804d0065 0xca129ca1f0e39 0x2340a9431f81be 0x53c25a831e872b))) (q (q (w 0x9c18fc11702a6 0x44c0878032873b 0x101e2d284c287ef 0x28ba065c1590195) (w 0x35220acc2f91452 0x5f20a8c15111ee 0x28a452a417d85e2 0xda178c1bb05f2)) (q (w 0xaac14a8b9102fa 0x185430d888113e6 0x104201bc1bb051a 0x1bb4022417d8b62) (w 0x191c1e98cc8808b 0xa560008a4b053e 0xa7e0c88ccf19ad 0x3a607481a5054d)))))) (q (q (q (q (q (w 0x1b7c160825503ad 0x6cc34d41d78232 0x21c35f810f0586 0xd3416c805d00fa) (w 0x81212ac0011072 0xcea0ecc20903b2 0x441c80ef0156 0x23e416a42ab902e)) (q (w 0x2ac33f88370c56 0x205c1a681091146 0xe9a1e9c0011072 0x2f5c34780db1236) (w 0x12340c4819f18da 0x3841408208874f 0x17e448d8c4e8813 0x2c1c33a868f1006))) (q (q (w 0xe9c204883f09fa 0x2ac19781070206 0x2a9c2b9883704aa 0xf4c3f088c51086) (w 0x20ec3c587f90ec6 0x20e440b834d05b2 0x41e155840b0002 0x21f428889cb10ed)) (q (w 0x2c1c27e868f14be 0x2abc4218cdb107e 0x6cc15d825f0ec6 0x81410481d9091a) (w 0xd4205883701de 0x125c196833d0056 0x441c84190006 0x1124215809305b2)))) (q (q (q (w 0x284c226402b820e 0x24c0008573039a 0x113201ac4490856 0x1642b9842b0126) (w 0x4102803503b2 0xd6215809305b2 0x81c11681b10769 0x2dd45d9837100b2)) (q (w 0x10ac04982d90002 0xac2b980350892 0x9e2015c419020e 0x20dc376883f19b6) (w 0xd60158573076a 0x7c12186990325 0x12340dd883b1982 0x15cc41b80011072))) (q (q (w 0xd416882d30fc2 0xd34199401f8056 0x1661f38c94806b 0x8cc023891b0ca6) (w 0x36c069868f0d2e 0x64402a8cd7065e 0x7c40b81271076 0x441c848d0056)) (q (w 0x34ba00fc33b076a 0xae1a681bd17a6 0x81a083c5130765 0xb0a0c9c1cf086a) (w 0x7c42041b1839e 0x2d1424a881e803f 0x10bc25f41d984d2 0xbf410e4205839e))))) (q (q (q (q (w 0x11641478b550c32 0x3ec669824d01b2 0xa446738ba6843b 0x2f74280858f182e) (w 0x185430d891b0d2a 0x64448682a3066a 0x182121c40b091a 0x18607f835713ee)) (q (w 0x1a6034818f129d 0xca059c1bb0165 0x26004800f0026 0x10b428382810ac5) (w 0x4e1f88008801f 0x3fe03e80870029 0x8c611882370411 0xb1c0e6811b0585))) (q (q (w 0x7e00f88268237 0x1a9a12ac60f072d 0x29213cc19d0be2 0x2a2a035c26d00d6) (w 0x9e41ea40a58366 0x11a42da85aa84db 0xca155c2ef04f3 0x1e0088007001a)) (q (w 0x242006c5071699 0x2e2c30640119916 0xb4e53880bc8123 0x5dc199c093059a) (w 0x222c4774335888a 0x11a42da8bfc86af 0x47e0bb811e86e3 0xe9e2228093116a)))) (q (q (q (w 0xf4e15d824f03fd 0x12ea00fc01f0e41 0x9ec0c943d5839e 0xafc087830b01fe) (w 0x64e0e782cd0586 0xf521f8c3f90011 0xb0a1eac4350a5a 0x10bc25f820b00ae)) (q (w 0x117c3644409839e 0x2e41288202885f 0x8b61168a1a8407 0x52026c0270099) (w 0x111440284c90b86 0x9462a68460802b 0x10be17e842f19f9 0xa34534444d837a))) (q (q (w 0x64420a82a288a3 0x114e41b82331342 0x83610683831271 0x2cf222fc36119c9) (w 0x3943434461839e 0x69c252446381be 0x11b6148879688cf 0x11be16782cd0e59)) (q (w 0x1d9a147c28f1315 0x15cc42544738002 0x11fe17d8a0c88f7 0x89a011c0230c7d) (w 0x178c2f488ff0c6e 0xa8c66f8022844f 0x196a011c8ff1242 0x4cc1bc80630696)))))))) (q (q (q (q (q (q (w 0xd2e2f1864d15d2 0x12560c88ccf0f19 0xe7224bc2f91201 0xe7608b844105a2) (w 0xd6a24cc90b0ec9 0xfc415ec5b7057a 0x7ec2db8a0b06b7 0x126622a84988937)) (q (w 0xabc0b7890b0ecd 0xd12157c4550932 0x16cc23484810796 0x5fe2d9817e868b) (w 0x10941e5ca011481 0xf2e1e58c74893f 0x1874271840306d9 0xa8c19688170dfa))) (q (q (w 0x64424a829f0f52 0xba400088390676 0x2c0eb436d8e42 0x14a419d400b8002) (w 0x1c841b6843d102e 0x9b6198826c83af 0x23fc4908ccb0b91 0x18c407b80f10eee)) (q (w 0x242c6328b5508ba 0x1fe43b186af0602 0x12b2078c72105d2 0x3bc1de82c30366) (w 0x4b45b088530772 0xcbc2f1869d0696 0x10f42468817105e 0xb3c2b98587106e)))) (q (q (q (w 0x16c43b183550fc2 0x75c07080f11086 0x20e43fc883b107e 0x3c639082e90002) (w 0xcea0ebccfb0401 0x20ec39080f1008a 0x3c600088390ff2 0x18c42b988ff08a5)) (q (w 0x5d437e80011482 0x227419d42e9873a 0xba43f081bb145e 0xba600088390ec6) (w 0x110414a809302a1 0x2ea14ac11705b2 0x8240d98189148e 0x205c08880ff040e))) (q (q (w 0x20e42b98837091a 0xb64220828d0002 0x24c09781508177 0x210c675825f0176) (w 0x1d8c3fc80e102fa 0xa543f0844105b2 0x287205dc0011072 0xbe405d883f01ba)) (q (w 0x20dc3b182950fc2 0x2ee07882e90ae6 0x1baa078cd370931 0x6444fd870d0c26) (w 0x3c622a858901e2 0x1c2439781910c25 0x70c24080f1109e 0xaf400483f904b6))))) (q (q (q (q (w 0x10e42b981fb0b6e 0xfcc1fd800881e3 0x20842078704825f 0xd64395829f0c26) (w 0x5460c886ed10aa 0x1cac386830114c9 0x13fc44f82da82fb 0x54409c42078c5e)) (q (w 0x4e60be80d9055e 0x4e442286ed10a9 0x4e621c80010ae6 0x33ec14e84771a05) (w 0x18c448d88ff10f2 0x9c418e80690c5e 0x364434881110c6 0x54621c834480d3))) (q (q (w 0x544034c0690e5d 0x5f40a8885882fb 0x2ec00080f10272 0xa3417c815e81e3) (w 0x283209cc7eb0eda 0x57e1388a65133a 0x1b5c47789090419 0x325c20e845d04d2)) (q (w 0x1db409c82f919d6 0x16240af885b0fd6 0x6e420986608273 0xa340ac841d159a) (w 0x1f9437682710602 0x162409c88550ece 0xe74093813f0002 0x5fa09cc49b02ee)))) (q (q (q (w 0x1943f741598872 0x56442c877110d2 0x5dc1ce849b0272 0x19605d800101e2) (w 0x3c62c4847f16a5 0x1cbc3b883550fdd 0x70c240845501e2 0x161c00482cf07f2)) (q (w 0x3840fd85b7057a 0x16041e240f18872 0x18bc318889f11fe 0xc043578c65051e) (w 0x4e640483590eda 0x42c3ad80450ec9 0x1c8c180801682b3 0xe1c2b981590e1a))) (q (q (w 0x81a09cc1390442 0x1abc632828f09fa 0x21543b380d90602 0x162409c88010e4a) (w 0x56607880010832 0x15cc42c8045109d 0x21a4408872f10c6 0x4078815902a2)) (q (w 0x5cc2098bea81e3 0x56637286dd0ba6 0x29c45298cb50065 0x394010415f8126) (w 0x3fc0a98155022a 0x5dc16c815f0222 0x2ec21c806501e2 0x138c0c18cc48043)))))) (q (q (q (q (w 0x15cc2db85430e8a 0x1d2c085873080cb 0x196000874700ca 0x54424088b306b5) (w 0x2ee21c85b308d2 0xd2438580650e9d 0x5a2032c7430176 0xb3c246873902b2)) (q (w 0x15cc2db85870e8a 0x43a3843901c2 0x4e405d874f0b12 0x2ec03287470e9e) (w 0x8400084190e86 0x1d2c059873880cb 0x11544fd89168167 0xfe42c484810916))) (q (q (w 0x7ec2db82bd0012 0x132078c7430882 0xbbc180800b122e 0x2cc532811705a2) (w 0x1d1c07884410e96 0x1d0c05d874f0002 0x2f24180828a8017 0x12342d1801702de)) (q (w 0x1d3c3a587450062 0x4842b987470e92 0x4fc3a180bb0016 0x40108065024e) (w 0x2ca4411400b8832 0x29641c18857105e 0x2ad415185110456 0x18bc318889f11fe)))) (q (w 0x1abc632828f08ba 0x15043b783c30602 0x164c39680d9101a 0x227c55a40178016) (w 0x3194147862f06f6 0x219c3b783010d5e 0x1cb406c880d002e 0x178016))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(2,14362550358),(3,163),(4,14631420108),(5,16711868469),(6,596757225082618571039243010180),(7,9445818459157528158248),(8,4103756363183115978497263405010582165765898246),(9,1085491219885859020),(10,314458960750366351488698489624831343083573),(11,118207701573685),(12,153933305790469),(15,15034138648),(17,126034427755889074798698516),(19,7969822190145161576581),(20,77380661375801479176364177),(21,255045269985471699173832384519),(22,68008866462291280396353588),(23,13423386765),(24,75263933814806123486027800),(25,9798992004),(26,31133566489232894025179177),(27,765081100343942785382335553577),(29,8560081975006121230376),(30,8855437073259546484868),(31,77078208559970587239850136),(32,136902620250184),(34,34156065577783191996375065),(35,15348019869485292093447),(36,7674638256168252833927),(41,13825794191),(42,454903698095939604),(44,487338849928801524486887458657947812413444),(48,31133049957863237821300743),(49,14647043593583743614985),(52,76775644667300752684130345),(53,18777495556639119118030821365003771913),(58,77380144830927622167199917),(60,9445849982156366487712),(61,32040297747431463569498137),(62,84121834545192),(63,1117016417613045964),(64,110510113611816),(66,79723788017704),(67,84121834528808),(69,110510113595432),(70,84122371432488),(72,122113314174698170049880081),(73,110511187370024),(74,3959873558),(75,7379346223155702169641),(76,3209972179399002497044),(77,4685981949314176983088),(78,34086538346504),(82,13208620918393862283337),(83,1013422626637553797),(85,463926292795432982),(90,132506789158952),(91,7637744768020833730696),(94,65288783485255803556921476),(95,7674566190327676338225),(97,42374010715946587046437488984683856004),(98,4685977453959276044329),(99,8782545827965667751368703279775748),(101,842259452048605331),(103,9408961005855583051936),(104,67076987658281),(106,238713322655129605),(110,229255758520373),(112,136905372803112),(113,86321663205428),(115,86321931657268),(116,6936804518167793008680),(117,86321663090740),(118,4686022494356817502249),(121,136901613223976),(126,30240126787604),(127,689131016530862120),(131,93394205547189864894226498),(133,69826572509215),(134,1657386792662114345),(141,968374534258720808),(142,1860056471401062431),(143,68010047175511386971242548),(144,1121528813467148328),(145,16710926366),(146,69822679785494),(149,2951807851951399550984),(151,123709689569425),(158,59377789100054),(159,548888),(162,4169419064357058584593),(163,9445746397715199631513),(171,1491011),(173,986374640124461203),(176,1657386792661942313),(177,77380661375804225942151314),(178,508962288129450009),(179,38387896287281850947977286),(192,1080984321119551632),(193,93398965383690911682732159),(194,520014597561161866563181221468176250109968),(195,3911101596929872011295),(201,631422266339395731462660988968),(203,572019281391509521),(205,4686022490508392587311),(206,10773348923201055662084),(207,95118829191208),(208,95118829854760),(209,9445818456959444295825),(210,90718635196456),(211,125905155432488),(212,828757449729155124),(214,774709854475821097),(215,572024229194088496),(216,1040432681274490920),(219,8302034750497564631185),(226,10847144907794660253702),(227,49183504813245866964854251157456994308),(228,100617059360808),(229,127005338427432),(230,100616522227752),(231,127005875298344),(232,127004801294376),(234,328796860410282001),(235,59489200073339399240009749745679802388),(236,122112945239815046927032358),(237,1116994424627699753),(238,1148550411634614487),(240,8302034751047589240992),(241,8523220012599742021649),(242,1148554810285105371),(243,8597006981203166830632),(245,1771072098453726347272),(246,2150190453584585946951140925186069),(247,91820295004200),(248,128104313167912),(249,1026906484531175465),(250,574474001996506921287833665669),(251,314473646385412919117069566022),(252,566286518989092786962789976285161749659673),(254,8892371093252916764838),(255,6789194543930004275240),(256,487335527000796358574159869916609142661140),(257,4868293341434057538506059779473449),(258,1040457421293019176),(260,8560118009300698333224),(261,77077581330131986209357958),(263,1751958533391613983),(265,72846082459334432886194312),(266,9408924968812025192593),(267,572004985123282969),(268,72846082373759442560811048),(269,12685008949),(270,34156065505706355632365593),(271,16711385188),(272,572019281995685941),(273,102266259734690),(275,10367547593870652383252),(276,10920963413135516311560),(278,62870525936592130573213838),(280,8744801627218558124072),(281,3416421),(282,9408924972110761762992),(284,8855504596463739109429),(285,15906668685),(288,76775940166535082154901577),(289,262474421894989847324214501396),(290,38387305874361406907129887),(292,841829452516118818094086930436),(293,126941269622481847775969294),(294,29140413784086),(295,105016045478050),(296,111234088692913162590486558),(297,900803494196871191),(298,4169441585104243081265),(299,1148541615004549206),(301,9445746394416463192209),(302,16040190086),(305,1445703312832929799),(306,15237402456538739040278),(310,7707617740610833020712098579415077),(315,72846082373759442292351016),(316,1148550411231879358),(317,1085469776657268776),(319,97318390079528),(320,132503030833192),(322,132503030603816),(323,7969700589106730508421),(324,9150666052579047833641),(325,3911137632875260166174),(331,47832447229983),(332,72846340961486832418758792),(336,31133049917338539434254367),(338,12416491572),(339,846777896022474804),(341,1148550411231879231),(355,101717106917416),(356,101717107744820),(357,117659958190103),(358,101717107744808),(359,136901614297128),(361,534850852282945979700842012808),(362,1876020),(363,103916399468596),(364,136901614051368),(366,851275997957562420),(367,1148550411231813792),(368,65288783381669163299807284),(370,824250001542791220),(373,1148554259522642124),(374,508962287391268886),(376,4169428079252424957983),(379,8412679115215712100377),(385,572019278774444052),(386,229255758520393),(387,1062184593451138331420399943700),(388,77380107905920325609824401),(391,8302034751047588880529),(399,534855083523314630902953484420),(401,3911173662221564788740),(402,1333105624627838993),(404,7231862353554964619397),(405,15348200035463169908804),(409,65289410674554309950251048),(410,8301940157310250983464),(411,369332556396789780),(415,125358017413317),(416,112163609419908),(417,125357748953220),(424,9150008446757223211028),(426,30240126787609),(427,7464206541237601348562794282598444),(430,55617007907890002828402740),(431,131949919076439),(433,1657386792527667217),(434,1261038134314082312),(435,77380144830940816575168676),(436,3210048754887929675801),(437,1035945575865450695),(439,77077913344504263832076450),(440,1148550411231879369),(442,6346400623618061074485),(443,1148544913673740489),(446,115457101723620652341510174),(450,1148550411231813822),(451,7181353014),(452,963817602948702233),(453,1117010915356762244),(455,6653363282440613867338033996832776),(456,210028196782127),(458,65288783381669163635449896),(459,224307486244930),(461,4169428065508529610774),(463,108203546837467422681391177),(465,15237474523479968129046),(466,534845714311215542739106144369),(467,8301940143016330559528),(468,508966135077699601),(469,10331293683938851233812),(470,96723511450686485371355341),(471,911158025053404622570599612460),(472,1148519072331563158),(473,93394205547192064118808642),(474,2039860),(477,9408924968811823866001),(479,1148544913472348350),(480,229255422582804),(483,7933005284632488460420),(484,1148541614467653782),(485,22541666254865),(486,1153045214162182304),(487,61964717119177838510112915),(488,1445699465750560776),(489,3874408231249658874001166062125096),(490,1148550411634270248),(491,508963389520289809),(492,693278460969286710314831962137),(493,77077913371533560258347208),(497,4685981958109665935398),(499,108210962383546307593183300),(500,4868313155729237254552852064575624),(501,8892344066157258842269),(503,1148541614467506329),(504,1085491219885859022),(507,100615582834820),(510,72845344589573134576918664),(515,9408879931714629525670),(516,631419243951199351076136869928),(518,846763051877277829),(519,8302034751047320445073),(520,9445854489604351270952),(523,833265996822650921),(525,828762946817548328),(527,69293230073153816955446648006699687957),(530,1261048031395127313),(531,6653358282922057634865348012736551),(532,27918213161),(533,136904835670056),(534,132506789388328),(535,6247244621162643543303672383455236),(536,128108474212392),(538,132506789404712),(543,128108608430120),(549,3800484190580187119652),(550,419245490406791953426038427645489642201092),(552,1387138925357015081),(559,72846304000439192561197252),(560,77077913376038258323415080),(561,9371653138708589232254),(563,8707908163811694125096),(566,32039412240663881326157830),(567,101717106819096),(568,8781695141207252517064),(569,16710942750),(571,4169464116846275280940),(573,136905304703076),(583,136899399024664),(585,3800421137435417001991),(586,3800484180133484503060),(587,3800484172986658922527),(590,1823994134646661126),(591,328791912607850513),(597,13208377720165357707305),(600,1032472218566125928325299994630),(601,1261090910469521416),(610,1148550411634647238),(623,8377090783557078043452415968731206),(646,77077876473537964384174254),(658,4685896376522069377071),(660,454903698095939609),(661,13503584176538181550126),(669,1080995317645164718),(670,14647012049144898576388),(684,572019281861730335),(687,34156139355740743177412633),(696,9445818456959041609873),(700,69952773394358380187960934883754450966),(718,9445881519999886803046),(733,423386197420056607),(734,1751936540138848260),(735,11437553313091718209561),(738,139654687866980),(739,1823994134176776196),(741,3514711),(743,1896059428487610376),(745,3547445),(747,391843407708020761),(748,15348186521916783910985),(749,9187564039927510933664),(750,13208377720165559361615),(751,2629943),(754,3449113),(756,3514649),(763,3252519),(768,3449129),(770,4685968442364122513478),(771,3547433),(772,216061149036610),(773,1783483730447679532),(774,1819512527466643500),(776,222658218803266),(779,31133049917337439318515734),(784,1116922946707988488),(789,3547447),(796,3547457),(808,3481929),(812,1013430327178879111),(813,217710416478274),(826,3984960646214528458825),(828,1121528814003601508),(832,4649056940367345631262),(836,8892371098751414640836),(840,3468379737509561810952),(847,3449191),(848,3481959),(850,572024230267830320),(858,3481969),(867,1878056574514536489),(870,4685720713594532995080),(871,6247244621162274576897001472032774),(876,34088551882774),(877,136354073264332),(879,968375087236694163),(886,62129185398825),(897,229252738228249),(903,9445818456958035009689),(908,4169428086950214533137),(909,1116993323170717828),(916,8486011239493997764656),(926,8301976196004551507984),(936,72846340934452039239540872),(949,32644723813294625893433412),(954,508963389520125988),(960,9408924972660719100111),(964,9150490364358582894632),(970,6936846558568018288584864599031814),(971,3911061064534164914182),(972,4685689184548448026632),(973,1117003218775326857),(980,184667377609375761),(987,1531279404482240532),(1000,881501563282706316697627066372),(1005,1657386792057905169),(1012,169328750534692),(1019,59243748473242993550229637),(1031,136349240836228),(1047,1878056574850080793),(1060,1333121018059104264),(1065,4132548098606896791568),(1070,50476453453101348231225369),(1072,279245718563242001),(1078,21475287071),(1079,12618036868861838114889),(1083,188022797295638),(1084,169328750534681),(1085,169328482099225),(1086,3383639),(1087,2810185),(1088,3383607),(1091,3416445),(1093,1657386792527716400),(1095,8043501078399339872396),(1096,31133049917345685655724052),(1098,1860056471401062422),(1099,9187564042126735638712),(1100,1540282755446104086),(1103,3383679),(1105,1540278906014588959),(1107,136345280765975),(1109,14563876936),(1110,14563213336),(1114,101715093651496),(1115,9408961001457536663736),(1118,2548021),(1121,3416405),(1122,572004986935361567),(1134,3025594820001578426373),(1135,1121528813467541688),(1141,15089828501747556081668),(1143,3911061060685136248876),(1148,1396163716932083743),(1150,122060489056413),(1151,3416373),(1153,238718269719232532),(1154,348490520837027634600105572523190492798996),(1157,572008833279582228),(1159,1148522920622260386),(1163,10805780510),(1164,115457101795687594107355180),(1165,3383655),(1167,69822679785492),(1168,229252738228244),(1170,1148550411634614491),(1172,77380144857964065150599365),(1174,122060488810643),(1175,572019281995743280),(1180,25502253115),(1182,3121509),(1183,812149117670648948683478433833),(1185,175925551824927),(1188,69822679760934),(1194,65288783381671362859958405),(1199,1724930340168548422),(1201,3449161),(1203,38387896201690914952200230),(1205,154487692648470),(1211,314468810017979604806708379654),(1214,423386195406536724),(1216,1720444884228038750),(1218,279253416688271382),(1220,5152266890179807130077861703041078),(1224,9445818464106941382829),(1225,175929444253737),(1226,77380144857964065150599372),(1231,31133049903827740552118294),(1233,208915397484589),(1238,136903559774294),(1243,8892267504963593543837),(1249,1117016417277452433),(1255,122060287959063),(1258,175929444253741),(1259,136347965448279),(1260,14610330271413866733612),(1261,136904633532516),(1262,1391682107537244198),(1264,963853893275656326),(1268,93695551328666361425813529),(1269,4685896362227478552596),(1270,15348082927576656674823),(1271,15680304481935450497072),(1273,3481897),(1276,391851654179397652),(1277,69827176415263),(1282,1396146123605008409),(1285,9445854485755523735705),(1290,4169355996368008847368),(1292,10920927384338228887560),(1293,62870636653085369849487502),(1297,702609375323676722),(1299,7674552683927042113669),(1302,1117010917370028164),(1305,454897650782060585),(1306,33249260460539738727956502),(1311,175929444253713),(1312,21475172369),(1314,28412966823205623187103769),(1319,210015244501047),(1320,7047016564264110784520),(1322,1396163716931960863),(1325,846789071945619570728416559126),(1326,9445854494551147217049),(1329,8707800064226497896593),(1330,572019281995743273),(1331,1819524075560099884),(1332,1387137825644060713),(1338,130857386434599),(1340,140754602934383),(1341,10331005444218327080980),(1342,8855401035659521876039),(1344,1873620046371766342),(1346,1040432681274491015),(1347,255041945254959779763485745174),(1349,13208364209365737611302),(1352,101167352111254),(1353,572017632124321840),(1356,89467521238471766960316424),(1357,13577375657532561612848),(1358,140202632265839),(1359,131951059410985),(1360,1148541614467260563),(1365,13208332683068834390054),(1366,4686022481711024300057),(1367,572004986935042070),(1368,69824827228191),(1373,93701196901639459355156502),(1376,3210012722242485739540),(1377,391843407708020756),(1383,136343133036567),(1389,9408924968811555397777),(1390,9150274191577006022788),(1391,21475762217),(1395,1396149973036507155),(1396,153933708468243),(1397,1657456062095818800),(1398,16643514423),(1399,16644038719),(1403,4169455095903125192750),(1404,12101519019901194674201),(1407,14647975838707683155993),(1413,3113067),(1417,1013431976378949785),(1418,1040453574210543817),(1419,1153061708514517214),(1420,3948067158065498464297),(1426,945824577319936419376008642604),(1429,1148550411634532553),(1430,21475876923),(1432,108312969494662),(1433,21475319839),(1439,175925082054687),(1442,1819512527466668073),(1445,279249567927812104),(1447,9445881505702342918306),(1449,69827176415294),(1450,34086538362900),(1452,1860056472475123774),(1457,176481749901320),(1458,279245718563225617),(1459,8188166206),(1460,1445685719036272648),(1468,70126110225837986101665990),(1469,3800308532600855928854),(1473,8191327264457543311495),(1475,12618036865013211799574),(1476,14647106643980540108804),(1483,21475205137),(1495,1657386792661884945),(1496,1878056573507633157),(1501,72846340934460285912645768),(1504,65288783381669163501232261),(1510,7969822190145161560199),(1516,77380144848956865694474416),(1525,169328482099220),(1527,680113368560451615),(1529,1441214006856851487),(1532,1337624619230076969),(1536,20871307295),(1539,262474118076966323544475885574),(1540,11843233081519421972505),(1544,3210102802479491235860),(1545,391851654179627033),(1550,9445818456959444689056),(1555,175926021529617),(1558,68010047175511386971357332),(1559,16710926403),(1560,1724939137335443526),(1562,1153045210403168337),(1566,9445746397715736273049),(1568,314468810017979600957679714348),(1583,101167351906343),(1584,131957436235919),(1586,21475876895),(1587,8523538463),(1591,1261055726500126728),(1595,169328750534676),(1597,1116979029519540358),(1604,3911061060684800499718),(1607,8523251547150365147271),(1610,3911061037592707383300),(1612,999917878961954963),(1613,238710573137821704),(1615,999912380665405587),(1618,8560262142083443753095),(1622,10920927384338698674184),(1623,8296352310013454361379438493581316),(1631,3911074578082027814928),(1632,1387164214258737193),(1635,1117002668414541833),(1638,208915397386285),(1651,2150190453584401461496005454520324),(1652,4021741525127057809414),(1654,14905446623357811671084),(1657,10330568534579856269337),(1660,227056332455986),(1661,1387137825308483604),(1663,84633957858852359148658713),(1664,9371594577064925405193),(1667,12101455965657785245703),(1670,391843407707971604),(1676,8892375604548789969060),(1679,16710983780),(1686,32039412209117791334359044),(1687,12617964804669790478343),(1692,510084495341827310257418862726),(1693,12617964804669790674951),(1694,9408668240540165521570),(1697,1261055726500126740),(1699,89464237222577361268318233),(1706,9445881510102470025350),(1707,7932987261437885997188),(1710,1657456062095761425),(1715,1842008533156143110),(1719,210022761750655),(1722,122115602805093649527742570),(1732,508962288129220625),(1741,75263934134592488791523476),(1743,8438495061204280295303905735229444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18dc13782ab0625 0x85438384250bd2 0x861b8882308d2 0x624196842d1a31) (w 0x20bc64d8703109a 0x841aa87ed06de 0x1c1c66384250bc6 0x3641b882151046)) (q (w 0x8600384690e5a 0x1c1c1e4806d0965 0x18cc2f283ab036e 0x219c23480d915be) (w 0x4b40358132809b 0x18c42f18317063a 0x83c07b8b5480cb 0xa440ce85ef0b7a))) (q (q (w 0xa7415184ff0662 0x19447f83c10e06 0x203442f882302ca 0x119a032c72d01b2) (w 0x213427d8431067a 0x1c1c01980450752 0x6dc5c188571932 0x1fb40328377086e)) (q (w 0x84433804d01fa 0x5c43584690ede 0x217c420872d01b2 0x2d4a00bc00b101a) (w 0x16244fd402188aa 0x1dbc22a846910d6 0x10c22e8ce8809b 0x25240928b6716a6)))) (q (q (q (w 0x2c4c3f6828d123e 0x16d443585890602 0x10ec406804d090a 0x210400b876f02ee) (w 0x16e418440438016 0x210402184690876 0x25a026c00b002e 0x78c0a684c3009e)) (q (w 0x1e406687ed1046 0x215c2dc89eb149e 0x18bc2888513113e 0x5dc21d8c271526) (w 0x11a4435830108aa 0x1dbc03f80a70716 0x1c1c13a8841002e 0x2c0218867009a))) (q (q (w 0x49c237831e809f 0xc6c08e862e80cb 0x9d402780650fda 0x29c180804d0e0e) (w 0x1154234807f10d6 0x5c3b781770876 0x2c02188671082 0x10c2c985b8809b)) (q (w 0x10ec0bb804d090a 0x13e0058841002e 0xf463d81db1781 0x120c4e186591626) (w 0x223a035c43b02ee 0xf404480250302 0x1fb45f580cd02aa 0x18c447f8b1303b6))))) (q (q (q (q (w 0x2a8403587071482 0x120c021804f10d6 0x5c21d8177009a 0x192012c00b1082) (w 0x49c2378117004e 0x53407786d8804f 0x2a8407f80fd019a 0x1fb402782f910d6)) (q (w 0x5dc3b78025004e 0x2c42080170876 0xe52005c00b0e9a 0x20bc2f1401782f6) (w 0xe3a013c133004b 0xe2a01ec9f30ca2 0x1c1114043810e 0x13e00382dc809b))) (q (q (w 0xd72032c007121d 0x1c6ab406b800e 0x1fe003824e80f3 0xf1a04bc007169d) (w 0x1c0c940b3800e 0x3c600383d28177 0x34f207ec00704f5 0x339c0f44007800e)) (q (w 0x8245988bba8223 0x45605a80330116 0x215a08ec36103e9 0xb340d841258956) (w 0x53c06f80fe8273 0x14e4026415182a6 0x56643687ec82a7 0x123a0afc5730dfd)))) (q (q (q (w 0x21120b4c3730062 0x3143f2416f8a52 0xa3417c8a32818b 0x5ce3f28767108a) (w 0x144c48d80a509bd 0x115c0fb40a5869a 0x115c0b3417b86a6 0x367a0b3c58906a6)) (q (w 0x24bc5338023032a 0xa7415182550522 0x102c06c810710f2 0x1dba0bec3970c22) (w 0x20cc435817f98ce 0x142c1db41818016 0xa5c3b740a98152 0x17842b783a28327))) (q (q (w 0x20cc07d8d431206 0x1a0443b41958016 0x304c30a835310fa 0x8743b7419d90f6) (w 0x20cc42f880d10ce 0x301a0d8c72d0016 0x28646a3834f14d2 0x27cc3f484231132)) (q (w 0x17842f388ff10fa 0x6e60c880730bc6 0x16720e1c44f0911 0x6c42da8823032a) (w 0x319c43584551082 0x2c419872d0ede 0x9b20cac72d01b2 0x248441782a30456)))))) (q (q (q (q (q (w 0x76e47f88870782 0x23e421a84610fd9 0xd1c1a6888110ae 0x31bc348886b0bc2) (w 0x20cc3b780fb18ce 0x1cb400588230362 0x5fc41941e3832a 0x131442641f58016)) (q (w 0xd1c1a688570372 0x3ec6798a450d22 0x78c0fa886b0ede 0x208c0d8883310be) (w 0x6560ca872d0016 0x5e41fe82eb0385 0x7d443585b50e9a 0x331c0398405050a))) (q (q (w 0x208c420819500ba 0x6560d8872d0016 0x6e600589d71065 0x8c401d82b50b55) (w 0x2d41408bd9046e 0x299a01dc5b5012e 0x4cc04e85e30046 0x7419b402381b2)) (q (w 0x89c09688eb0036 0x184420580d90046 0x24b43c4401b872e 0x1e0403a808b0db6) (w 0x2d401d800f0502 0x3e2da809707fe 0x131442b80610491 0x3c0c8818f109a)))) (q (q (q (w 0x3ec2b78421068e 0x230c43e876f053a 0x1fb42f185e111fe 0x20cc68681331936) (w 0x1d3422a83730e5a 0x21ac00581b1032a 0x1c1a00ec8410372 0x1fb4007806d042a)) (q (w 0x1cb406c8d0d003a 0x1d340dc886b1082 0x20cc0d8819508aa 0xd44419400f8016) (w 0x364007872d0016 0x6ec4cf400f8e5a 0x257c2ca401d851a 0xee0a985ae8047))) (q (q (w 0x1d62c48271035d 0x20ca045c08315b9 0x54e3f6800b0326 0x102c14684931911) (w 0xf0433b8a5a8327 0xd1c10241958816 0x15644628241109a 0x54c435876f08b6)) (q (w 0x6be00588330816 0x52e0a5841b18f5 0xd342e741b1859a 0x73c51f88570c66) (w 0xb0416183e505de 0x6c402e808d0e0e 0x5dc0058833059a 0x54c411800f1082))))) (q (q (q (q (w 0xaec54e8a348363 0x11da0dcc0ef0366 0x2ebc51f84ff05e6 0x9fc00341c386c6) (w 0x6e40ff81c30e0e 0x19fc33d86390d6a 0x69c42b834d170e 0x208c205880d0812)) (q (w 0x6e6077876f1066 0xca404f81a106e9 0x13f435883630e0e 0x6e4426833f060a) (w 0x21c05380e505d6 0x5dc0d781b10e36 0x210400588230e9a 0x219c0078153059a))) (q (q (w 0x6be19a874c8343 0x3c0a988410342 0x102c462876e8343 0x4e609c8857069a) (w 0x21043a681770295 0x52e0078153059a 0x8241758281012d 0x1d3421681a7014e)) (q (w 0x2ec42b80ab109a 0x1dbc557886b0b6a 0x21040a580ef0e36 0x6840078153059a) (w 0x2c41988230816 0x3fc08781388177 0x20cc00781530176 0x3209cc8230016)))) (q (q (q (w 0xfac36d400d86ce 0x56c00683430f02 0xa040f7874d18f6 0x16d41d881e70586) (w 0x21c087813910d6 0x210405d80ff00fa 0x6840078153059a 0x21040078153035e)) (q (w 0xc0422d8074801b 0x2c419886b001a 0x4ba03ac8670ede 0x1f6242848b08ca) (w 0x1b4c37086111ae9 0x357401e40bb8c6a 0x217c4068244807b 0x2c419886b1046))) (q (q (w 0xf4452041398ede 0xb020a5c07107ca 0x8b40d6415b8286 0x6865138341094a) (w 0xfcc0d08c610b5d 0x12920d0c1770732 0xdd4206802f035a 0x68428682110436)) (q (w 0x21340bb815b0472 0x52c38382890dda 0x1d43a68857069a 0x2c419800f02a6) (w 0x34420882310ce 0x56e22c8c88805f 0x23fc697886f0402 0x18bc318887d1236))))))) (q (q (q (q (q (q (w 0xbbc0328993044a 0x8bc1ba41a18816 0x5240a180c102e2 0xbac23a80a30582) (w 0x52c38381a1005e 0x217c4068857069a 0x343a6817710ce 0x54c42080751046)) (q (w 0x1dbc0058833001e 0x18d435a803c805f 0x9c403883e51482 0x31ec0a18c8e807b) (w 0x1b6c47e803a834f 0xf438383750146 0x3c03a817710ce 0x208c420800d0e9a))) (q (q (w 0x286c02480ae8077 0x8bc2d5847d015f 0xec10880a102e2 0x1c1c0bb81a7077e) (w 0x3c3a6802f007a 0x208c433815300ea 0x2a1201dc00d1082 0x6b60078c7b0286)) (q (w 0x1740a48c5f03d1 0x28405740b7816e 0x11f453c8160815f 0x1fc05b80af07ba) (w 0x180435a81ad02e2 0x264c05086330c6a 0xec1778065061a 0xf4383827102ee)))) (q (q (q (w 0x1d4007874d005e 0x2104411886702a6 0x8bc057403b801a 0x1fe0b883750436) (w 0x69c0e980c3080d 0x28c03f8c7b01be 0x11ac2328475014e 0xf4383803b05d6)) (q (w 0x1bb44268177005e 0x210403a88230e9a 0x34433800f02a6 0xe8423e807e805f) (w 0x5ac44782e302c6 0x52c383840d013e 0x2c4198857069a 0x21040bb8867001a))) (q (q (w 0x8bc69c403b801e 0x86c44783750742 0xf4383840d013e 0x44c09b813b0076) (w 0x5dc017871b021e 0x210403a88230e9a 0x34433800f02a6 0x318412c805a805f)) (q (w 0x16bc045880f0a76 0xfcc097836b125a 0xee14381770906 0x3342e986a103ad) (w 0x28c03f867f0cf6 0x11ac23c886f00b7 0x217c406845505d6 0x5dc006800b1066))))) (q (q (q (q (w 0x14ea057c00f1082 0x1c6c20685af0436 0x2bc241803b07e6 0xbc0bb840b0052) (w 0x1c1c406885f0342 0x1dbc42b834d0296 0x3c0a980750e9a 0x208c433800b1066)) (q (w 0x11b201dc00d1082 0x1b3c14e81610a3a 0x18d447f89210d6a 0x1944c982250c62) (w 0x74c06682c505de 0x22c407814d0072 0x120c1ee812f125a 0xa1c0bb885f101a))) (q (q (w 0xec01e8707005e 0x54c03a800f0e9a 0x34420882310ce 0x74c06184c28117) (w 0x28c03f8c7b01be 0x11ac23284790b3e 0x5dc143808b05d6 0xf4383802f0052)) (q (w 0x3c01d86ed109a 0x343a6886702a6 0x22e42080751046 0x6ac3fb84a30415) (w 0x27c1d283750572 0x1c6c08980e50106 0x1c1c01781770116 0xec376884d007a)))) (q (q (q (w 0x54c03a800f0e9a 0x210441188670016 0xcbc5fc402f801a 0xd34528403b995a) (w 0x1b6c49288570b56 0x16d42438c1d07ba 0x63c226403d85be 0xc4c19281e90316)) (q (w 0x19fc31c86070ba6 0x21341ed885710de 0xf422a840b0076 0x217c406807104de) (w 0x2c411800d1066 0x4e401782df0ede 0x3c420874d02ee 0xa0c0298006807b))) (q (q (w 0x50c0a080490172 0x1b6c051807f18f6 0x1c1c20283bb0ae2 0x3c0bb82df007a) (w 0xbc3a681390b6a 0x1b3a003c84102a6 0xe400a856d024a 0x31ec09a829d19f6)) (q (w 0x213442f880d019a 0x18bc48d88670dda 0xb4c520863111fe 0x1c1c14b87ed0f36) (w 0x5dc3b7800d1066 0x2104222800b0e9a 0x16ba00ac00f000e 0x540a682b715d6)))))) (q (q (q (q (q (w 0xfb464f879b05a6 0x219c139848307ba 0x1fb452086350d6a 0x344198707052e) (w 0x7840c0800b0ede 0x3c222874d02ee 0x52017c0071082 0x563a6800f01be)) (q (w 0x540a6805d1531 0xce4054871b00ca 0xbc17583f5014e 0xa5c31987ed0c02) (w 0x1c1c139876f1482 0x213400584451066 0x5dc43381810dda 0x3c420800d0e9a))) (q (q (w 0x80c0604015800e 0xbac05183390152 0x54200808f081e 0x1d340bb86ed109a) (w 0x1c222800d10ce 0x360c08841001e 0x562da870f0e99 0x21040038181001a)) (q (w 0x63c06a4007801e 0x11242158410801b 0xbe002871e801f 0x10201cc45715ed) (w 0x319c3b3403d8062 0x14e2b9803e8093 0x288a03ac00113b5 0xa340008747069a)))) (q (q (q (w 0x15cc007803e80ff 0x1d3c2d9807f0e7e 0x43a3874b0442 0xfe0b2821e801f) (w 0x3bc38c80170dd1 0x15cc3a280ab065e 0x1d1c01f870b088e 0x5f200bc2cf0002)) (q (w 0x16cc018874f02ce 0x10ac2b985870e8a 0xb3c00b873f0886 0x2c3a0800f0e72) (w 0x1cec00380010e8e 0x3e3a587430e92 0x26c57b89ef0175 0x9c453282ff05ea))) (q (q (w 0x3c2b981f2802f 0x1a007c0070e96 0xa34150403f88e6 0x20e085876080ff) (w 0x23bc620835303ed 0xe5a045c5890816 0x66407a8caf0bba 0x1dd40ca86770d3a)) (q (w 0x87420584fd01ba 0x20ec10e8762811f 0x7c00588270ff2 0x20a204dc83f0016) (w 0x20b43fa8573008a 0x1438f80011056 0x1d9a002c0070016 0x44008851043a))))) (q (q (q (q (w 0x27e10e8758808b 0x2ec2b686a1073d 0x3641d9817d053a 0x102c2c4817b0a26) (w 0x2be34e839e8153 0xc8419387f10e06 0x20741e080ae816f 0x2dc05484ef09e6)) (q (w 0x87409140af81b2 0x11405780d9011e 0x1fc40b28c2e815f 0x20741e085d8816f) (w 0x2bc27784f109e6 0x1c06c8045016e 0x2abc3b340af800a 0x1c0205bc0ef0816))) (q (q (w 0xc1435887db00fa 0x21642d98573108a 0x5dc16c8151016e 0x4392881b088e) (w 0x99c2a3842680fb 0x184453383e30632 0x268c585865b0bee 0x18bc365864b0b22)) (q (w 0x5ec3ac82cf014a 0x102c09f834d118a 0x1f401e85890442 0x3c04d8005015e) (w 0x61c38640a5800e 0x34c0088192816f 0x19ec2e986b517d6 0x54407784210cfe)))) (q (q (q (w 0x2dc223817705b2 0x102c09f828d0926 0x2ac3f14011869a 0xb640a8857301de) (w 0x2e638b844702ee 0x4467c86cb1615 0x1c8a008c40b051a 0x5e4373857307ae)) (q (w 0x3bc05540bb82ee 0x1cbc22381510b8a 0x1daa060c0b9059e 0x12341978675186a) (w 0x2552061c34d09fa 0x54408783f701fe 0x15cc0618723088e 0xb3c05d80c10b66))) (q (q (w 0x2bc03e80110172 0x1c007809b000a 0x1c057803d014a 0x1d6c05440118136) (w 0x11cc01ecc670ed2 0x33e40ce407d98ce 0x4042eb81570c2a 0x102c154828d10f6)) (q (w 0x2940ab809e814b 0x23c2e2409f808a 0xb3c2c385b31022 0x23e02280d9013e) (w 0x1f9c43182cf116d 0x1f402280a5011e 0xc0a03ec42b0886 0x24c3f28155019a)))))))) (q (q (q (q (q (q (q (w 0x1c940bb833505b2 0xe4a047c4430002 0x116c1f481970e7a 0x1d640bb82d90126) (w 0x88421584430e2e 0xcd40b4408f811e 0x2b0c4c4408f811e 0x33c0aa80cd0ee2)) (q (w 0x123c0bb82d90126 0x110c03e8031011e 0x1c002801106e6 0x1d9a002c09b001e) (w 0x4428881b048a 0x2bc017813f000e 0x1ca400b40118016 0x24bc180875f04e2))) (q (q (w 0x400282710022 0x2bc017813f000e 0x1d400340118016 0xc600286ed002f) (w 0x19fc35c825110dd 0x2e2422880c70d06 0x7446e8037020a 0x102c138834d0e52)) (q (w 0xbc43af82f1051a 0x44018813f0002 0x14057800b005e 0x1dc05e401d800e) (w 0xb441d280e508c6 0x1fbc384844702ee 0x16c00440378e5e 0x121c22a846b10de)))) (q (q (q (w 0x111c373812f02f2 0xd340a5840b027e 0x57a02dc1e50b66 0x16cc02d807d8052) (w 0xd34394814b006e 0x10437682710002 0xbc0088031003a 0x3c003800b015e)) (q (w 0x4600286ed0136 0x400580831055 0x2ac401f401d800e 0xf40028271003a) (w 0x16cc03e401d803a 0x11406c83cb00d2 0x2c093801d135a 0x110c00286ed001e))) (q (q (w 0x7604d80070022 0x30c2018c6ed00e9 0x310448c818f0646 0x33ec151856d0522) (w 0x144c2c48107053a 0x9c449782f505fe 0x268c44389ec806f 0x5ec0458c950316)) (q (w 0xbfc2058589027e 0x34c138892f05ea 0xe454d403d81b6 0x1b4c44f86b51302) (w 0xf401b40398d96 0xbfc17a80391616 0x4fc1388031125e 0x5dc06785c48063))))) (q (q (q (q (w 0x740178031091e 0x2c00286ed0022 0x1604d800f000e 0x14005835f1061) (w 0x20bc0fc87b68023 0x15cc425848d065e 0x215453e88211826 0x20c406c88090002)) (q (w 0x14c00380050016 0x140088869024e 0x11ea00ec09b000e 0xc600088550156) (w 0xbec0668ac10ed9 0xccc04987eb02aa 0x54407780311042 0x212a018c72b05b2))) (q (q (w 0x33c2b988210156 0x544077803110d2 0x111c000885505b2 0x2faa018c72b02ee) (w 0xde14681bb13ba 0x2a7c038803b08f5 0x33c01488210e0a 0xc400888690b66)) (q (w 0x74395844702ee 0x3c04d80051062 0x1582002c0070016 0x101414281a31ade) (w 0x178c36e84250df6 0x15042c481db0e82 0x209c2db80e101b2 0x3e00280070016)))) (q (q (q (w 0x158a008c00b0711 0x101414283b10462 0x1bc09686fb01de 0x20bc01385e300ba) (w 0x1f7c16785731052 0x36400788350022 0x2c41385b701c2 0x1f7a007c005000e)) (q (w 0x205446f82cf0712 0x1c0028827001e 0x242c3b0400f8016 0x1d0437d81a308aa) (w 0x209c2db80d9093e 0x14003800b001e 0x27cc088829c8023 0x178c2f3818b11fe))) (q (q (w 0x9bc21287a9001a 0x852006c07301b2 0x12943a0850504ae 0x178c0c48703065a) (w 0x3437d81331936 0x1cc26c8011106a 0x20b43fa800505ee 0x3c06c80011056)) (q (w 0x460058007104e 0xe346528d551069 0x1254151832d0306 0xffc2b988290322) (w 0x4440a84e30886 0x36400788270b6e 0x1c000800b1056 0x85c052400f800a)))))) (q (q (q (q (q (w 0x400787e11072 0x85c3ac4011800e 0x1ea00ec00f18ce 0x187467c8307014a) (w 0xa3443d81010c2a 0x3042013c0d90816 0x102c005834d0596 0x401387e501b2)) (q (w 0x1c00e800f02ae 0x36400289050053 0x55c00380270022 0xc5a018c01d001e) (w 0xe631885e314f6 0x178c1488bb10645 0xee6a189031822 0x20ec41b876301f6))) (q (q (w 0x36420580011072 0xf60038573001e 0x1d9c42280251a85 0x21743b2402581b2) (w 0x304407780fb0586 0x102c0008025069a 0x94c01d402581b2 0x206c40e88190ebe)) (q (w 0x401e88df004a 0x3c06c840b024e 0xc400282cf0ae6 0x16dc0084025800e) (w 0xc60028007004a 0x150406c81db0071 0x1c01882cf000a 0x441c40318b12)))) (q (q (q (w 0x147c1a986048073 0x20ec205801b08ae 0x16dc01880390ff2 0x3c0028007004a) (w 0xc42db88428063 0x1c00280250b62 0x42b9816e804b 0x1f72018c025000e)) (q (w 0x105c00888df004e 0x1c0ab801d0052 0x940078127000a 0x1c00080488023) (w 0xe44367401d801e 0x174c1e086e30452 0x19dc2e586390c0e 0x102c4bb886f0cfe))) (q (q (w 0x18407a87690642 0x2ab400e86171122 0x1cc20580d90b12 0x8a013c025001e) (w 0x8e22b851f06a6 0x7401180270035 0x1d6c007840b0b12 0x16242058aad0ed2)) (q (w 0x185c07d8771001e 0x19200dc025001e 0x761c285331322 0x74004850514c5) (w 0x136437584050776 0x1cc43b48765001a 0xc8400d85b10ec6 0x185c44880fb065a))))) (q (q (q (q (w 0x1c06c80550062 0x44012800f000a 0x93425885e2801b 0x64442240119a86) (w 0x43b385730132 0x1d9407d80108037 0x4606c85730ffa 0x26419087690485)) (q (w 0x1840088191092a 0x3420580d90036 0x360038025001e 0x1d9c66088bd11f1) (w 0xbc0038001108a 0x51a007c00b001a 0xbec2c4896708aa 0x15cc0034011851a))) (q (q (w 0x7609180068037 0x7c0908727016d 0x340178007000a 0x107c49040258016) (w 0x112c555869d0466 0x1c5c16782c30366 0x123405580ef004a 0x1c9400d8723065e)) (q (w 0xbc20580010242 0x1c005800d003e 0xf341f8401b800a 0x9622385b71416) (w 0xbc00b807f0039 0x5e005800d0036 0x5c2488035001d 0x2c006802f0036)))) (q (q (q (w 0x2d14056824a801f 0x1b3c217869f0a46 0xac25787970b8e 0xcc42b6829119ce) (w 0x248414e8cfb18ee 0x1c9c205813f11fe 0x1c94005802f069a 0x6c00680070002)) (q (w 0x68c3cb893e802f 0x34bc22a84590206 0x193433b886f170e 0x761a683730816) (w 0x9e697887f1a0d 0x15b454581df0535 0xde41bf83e7077a 0x21bc33d86510d42))) (q (q (w 0x10540138c9508b2 0x23fc00b80d301b6 0x102c385870d003a 0x1c9c00f80050b6e) (w 0x1c94005802f069a 0x6c00680070002 0x342478006802f 0x55402e81c6803b)) (q (w 0x1b1c02381770bfe 0x33406980db0e8e 0x19e402a832f0322 0x43f282d10b0e) (w 0x6c00285b7027e 0x1c00b8447001e 0x3e005800d003e 0x5dc48b82450e9d))))))) (q (q (q (q (q (q (w 0x3400f802f027e 0x91468040278016 0x19ec32881230702 0x122c22a83dd10de) (w 0x102c09f8027090a 0xbc00d800f069a 0x111c00285b70ae2 0x3400f8007002e)) (q (w 0x9e0038d1f0016 0x16dc24284650049 0x1d14012c177088e 0x5c00280270ae6) (w 0x2c006801f000e 0x193434e8058802f 0x34c06d86c7008e 0xcbc0c8848d1632))) (q (q (w 0x3c1a6801700aa 0x2c006802f0036 0x2c006801e801f 0x16ec0ad8ac2802f) (w 0x1c5c14684930e1a 0x4fc00b88df059e 0x1c9c00087250816 0x1c002800f0e3a)) (q (w 0x6e005800d005e 0x120419186c71501 0x36c069840b082a 0x7c45685b707fe) (w 0x1c7400e801b0486 0x4fc00087250e4e 0x3c005800d005e 0x31200dc007000a)))) (q (q (q (w 0x206c42c8a5d05a2 0x16dc00785410002 0x1c00d80170242 0x36c64a401d800a) (w 0xa3401b849301a6 0x14003801b0242 0x16242058023002e 0x7e005800d005e)) (q (w 0x3346cd8bef0ebd 0xb4444b88190486 0x209439f801f0fba 0x3c205813f103a) (w 0x1c00d8121088e 0x340178017000a 0x1ce2011c01d0016 0xb4400e801f0e1e))) (q (q (w 0x5c2db802314ba 0x7e003801b000a 0x176c22a85bb0ee1 0xbc3f7874f02ee) (w 0x2974168800b001a 0x1400b85b70046 0x42005c0070036 0x2c00f87e70376)) (q (w 0x8c52e83ff05a2 0x5c09085b7003a 0x2e00280070036 0x206c52e82d102e5) (w 0x4842db800f0002 0x6c00380170ae6 0x3c39f4001800a 0x6c00b800b004a))))) (q (q (q (q (w 0x1d12006c007000a 0xb4439c8731092e 0x4012800d14ba 0x16dc090800b0ae6) (w 0x14003801b002e 0x160e482be8003 0x15242a583dd017d 0x152c1ef8254800f)) (q (w 0xfe4009400b8a92 0x3e696828a801b 0x460e88057097d 0x32c16081c90621) (w 0x1dc01940138dbe 0x6e00083b4802f 0xac200ec00105a9 0x33b200fc26514ea))) (q (q (w 0x8e15882ad036a 0x963b78c011409 0xca013c0b30725 0x39c0ba8bcd05c2) (w 0x13fc2bc40298002 0xbe4436813d0c66 0x40d4402b81f2 0xd600082a68063)) (q (w 0xb5a01bc0010549 0x402740398002 0xf600082e48077 0xb201fc00100d5) (w 0x43e8402d8002 0x11600080e28083 0x39a023c0010591 0x407540498002)))) (q (q (q (w 0x14e00080f2809f 0x69202ac0011169 0x416340578002 0x16e000819e80b3) (w 0xe9a030c00101d1 0x408f40698002 0x6000811a80d7 0x1240a68287002d)) (q (w 0x1be2da870e802f 0xbec63285df13d1 0x18ac0ec831480e3 0x1c41be86e50c72) (w 0xbec0dd851f0c22 0x1143c4802680e3 0x6fc2bc4027809e 0x1d617d80f90b7e))) (q (q (w 0x2252027c04f0065 0x9a42f088ef08ba 0x1e641b28095036a 0x23ba03bc0f90d9a) (w 0x21413b407b837e 0x171c033812880fb 0x15a44d1860d03da 0x221c2f282ad15ce)) (q (w 0x18cc0df81c11102 0xc6c4c2862f0c62 0x27e2033c09504ea 0x1fe0f6807b06a6) (w 0x5dc0358043029d 0x10e02a843b0092 0xae50281bf0055 0x27544a1806313b1)))))) (q (q (q (q (q (w 0x17a43178ae906ca 0x25401586291102 0x215c3b780f905f2 0x2da45f9402b90be) (w 0x20e4e7839a80c7 0xd5a031c07300c5 0x72c0fe40858d6a 0x116022804e8117)) (q (w 0xdf2027c01b1081 0x1404440889f00ea 0xc5c5b3862f0c66 0x27203ac58905f6) (w 0x2132047c3971ace 0x1e42194099803a 0xd8422f84cf023a 0x213203cc43707fe))) (q (q (w 0x1d3204dc01d0036 0x6c021c04f0086 0x22044e78022813f 0x18bc22a845d0c22) (w 0x10ec068831716a6 0x217c17d809b0b12 0x6c3b7804f0036 0x219a011c09f027e)) (q (w 0x124616409f8036 0x45c023874d014b 0x6c027843b0fda 0x6c39640238046) (w 0xd2011c02f0046 0xcc07e80570072 0x4a017c045022a 0x164c022802f0232)))) (q (q (q (w 0x13c21b800100b2 0x10cc01d83ce805f 0x1a24045878916f2 0x9c08e83610532) (w 0x7405a843707fe 0x3e417d8b54804f 0x1e6413581ec8073 0x217c15481570c42)) (q (w 0x3332045c76f01f2 0x17cc3068041127a 0x17c5dd849d065a 0xe406b808b00ba) (w 0x25401081b70e0e 0xaa40ab876f01f2 0x2d421b82fb10be 0x9c42b819b091a))) (q (q (w 0x9e2c4804f0e9a 0x55c2c4807101d9 0x8458a40398552 0x217c2c4803910ae) (w 0x9c02782fb086e 0x55c03a809a804f 0x23ba01cc0230552 0x1e641f0823f04d6)) (q (w 0x1c1c663812b0d9a 0x25442f82a902ae 0x208c197876f01f2 0x240ae816c8083) (w 0x14c4297803b009a 0xff411d80a10aba 0xa1420284350432 0x612004c01d02f2))))) (q (q (q (q (w 0x178c2f08887113e 0x162404d83650f32 0x174004405f81f2 0x2c45aa80cd00be) (w 0x13c01c88570082 0x26c013882310be 0x1dbc07c809505f6 0x1da004c74d0046)) (q (w 0xaa4039885f02ae 0x208c00480230ede 0x6c04d8023004e 0x28b400980328013) (w 0x4e000804500b2 0xec18b8b631521 0x15c03e8035198e 0xbc57780450026))) (q (q (w 0x13c2c980590002 0x147c036808e8027 0x9bc5a586a5037a 0x20340db870700da) (w 0x841808589009e 0x1e442b85890602 0xf8457c4021809e 0x359c4b18397004f)) (q (w 0x21845b2863301ee 0x20340d18707184e 0x258c0138b24805f 0x18bc3198247113e) (w 0x9bc0ea8c271526 0x3a013c3010136 0x2d9401380d708ba 0x9e180802310c2)))) (q (q (q (w 0xc0441180730139 0x166c1de8af88073 0x18bc319889f12c6 0x14f4047860b165a) (w 0x1624068807301ee 0xef45ac40418602 0x4c409585e110a6 0x1492027c09b065e)) (q (w 0x14f4020865b04c2 0xc04039809b009e 0x214c007812a8083 0xe406b804108ba) (w 0x8c039880d004e 0x16240688823065e 0x8c00980210136 0x1dbc00487ed070e))) (q (q (w 0x20ca004c01b0e9a 0x5fc04f80090036 0x3e4b581308013 0x2d9a004c01b0011) (w 0x213427e858915de 0x2600d801d0012 0x4e02980550e59 0x20ca010c25f1285)) (q (w 0x4f2011c72d0086 0x6dc38340278a02 0x217c0ab82f900ce 0x8c3f68acf08d2) (w 0x21ac420837110ce 0x1d343b780091066 0xf9c666807a8073 0x221c4b18a051576))))))))) (q (q (q (q (q (q (w 0x18c431988811236 0x3e404a81590c5e 0x1fb442f848d02ae 0xcbc011883308d2) (w 0x16d401c88230132 0x24420886b10ce 0x129c3f6802b0ede 0x55c01c88230046)) (q (w 0xae17688668047 0x1cb442080690e99 0x26445380aa8073 0xe441187ed0046) (w 0x6457483228083 0x29541b486290bd2 0x40404a802700fe 0x217c0ab801985f2))) (q (q (w 0x10404c87ed0046 0xc3400240238ede 0x28b41d8400580b2 0x21ac02c805b00ae) (w 0xec01a40418012 0x1163a68043808a 0x16441980010082 0x24011886b000a)) (q (w 0x16c01f874c8083 0x1402c871b0762 0x1d32027c00910d6 0x13c03080538076) (w 0x21ac00280590e5a 0x10a027c0090046 0xec4161805b039a 0xeba02ac00500b2)))) (q (q (q (w 0x18d444386b51272 0x219c27e83190c62 0x16c0ff825f01fa 0xbbc1858065044a) (w 0x1640e68081057e 0x1040558823101a 0x24011886b109a 0xb9c026405f803a)) (q (w 0x10c064805b00ca 0xec02a805f0066 0x21ac3b780fb000a 0x104027802300b2) (w 0x112019c74d0012 0x14019800300ae 0x24011805910d6 0x215c0ee88408007))) (q (q (w 0x2443588330006 0x21b418286308047 0xddc411876f0067 0x1fb4435884d1082) (w 0x219c419800310ae 0x8e004801d0046 0x24a423880930ea1 0x16d4492800d0f02)) (q (w 0x21ac42b84350a5a 0x8c20c80031082 0x106004801d0e5a 0x1444003805104b9) (w 0xd40f884c2800f 0xacc149800a8087 0xec11e81c50a56 0xd1c00384b90086))))) (q (q (q (q (w 0x1dbc07782f91146 0x5dc383808d005a 0x1f6c2fb86ab0092 0x196c304874d1a76) (w 0xcac31186770d62 0x215c42f8157060a 0x4c20588410fda 0x8c43384fd0e5a)) (q (w 0xe4411832f0082 0x740048003109a 0xeb422a8c08800f 0x3457689950b4e) (w 0x10d429685b5124a 0x1c420886b10ae 0x7401180030fda 0x1e54132400b8012))) (q (q (w 0x102c317826310fa 0xbe4015400d8202 0x1fb400381010ede 0x740058023109a) (w 0x21c0788060800f 0x112005c05907ee 0x19402d80050002 0x215c0e782bf10d6)) (q (w 0x1c1a000c00900b2 0x10fc13f88231b12 0x2784025801103fe 0xf54433884d006a) (w 0x16c00580010e5a 0xb0c15f886b00ca 0x1c02c8857039e 0x14c00e80090006)))) (q (q (q (w 0x24003886b000a 0x220400f40018036 0x222c65f854e8007 0x24435400589fa) (w 0xbe44e78b7a800f 0x2b6c383876f04de 0x11a421b8b2b10ae 0x9439640098002)) (q (w 0x2cac42b81bb0012 0xbe404140098002 0x24433843708d2 0xddc42b876f0002) (w 0x1c42087ed1046 0x21041b880068013 0x212423b810c8017 0x221c30086b51272))) (q (q (w 0x13f431886330c6a 0x2142f340118002 0x2ccc59f8b9707b2 0x1c1c03680110636) (w 0x203442f8857081e 0x1dbc138843708d2 0x219c42684fd0e9a 0x7400083ef0e5a)) (q (w 0x2104004800b06ee 0x8d2004c0071046 0x6442b800d0042 0x208c406884d10be) (w 0x1cb4576876f003a 0x1fb44198823002a 0x18d40da80848017 0x254013831b130a)))))) (q (q (q (q (q (w 0x42400084fd04e2 0x2034426885f05f2 0x7443387ed1066 0x1222005c00b0ede) (w 0x360bc825b05d6 0xbf422c818d11dd 0x218400781eb05e6 0x407d806d04de)) (q (w 0x5c413e803a8023 0x28c02e80cd0426 0x1154175800f12fa 0x443838179042a) (w 0x3ec406884d10be 0x1bc39688330ede 0x2104411874d003a 0xfda007c0070012))) (q (q (w 0x11c03580a50112 0x1b450a40119156 0x1ad400240138002 0x9c40098adf0c6a) (w 0x44396876f0002 0x208c406884d10be 0x74433800b1066 0x1c004800f0e9a)) (q (w 0x10ec61e40059082 0x217c17c802e8013 0x1dbc00e8001109a 0x11a400280090e5a) (w 0x1c3f688410b6a 0xbbc01740098e9a 0x1cb43a6876f04f2 0x217c2da800907de)))) (q (q (q (w 0x2104234884d000a 0x2600e8001000e 0xcfc1c580370651 0x10ec014830f002e) (w 0x740bc84691542 0x2c031872c8017 0x213417c81450e0e 0x74000886706e6)) (q (w 0x210400287ed0ede 0x196a005c0070012 0x431985e515fe 0xf7c3b7800115be) (w 0x2c1f7872d0abe 0x2104406885f09fa 0x24433884d000a 0x1d3400e8001000e))) (q (q (w 0xc5c001862e8013 0x42454388570a5a 0x1fb4419840b05f2 0x1c00480050002) (w 0xcc42640038ede 0xc433876f003a 0x112a001c0050fda 0x62401e88570366)) (q (w 0xc401f871b162e 0x11c42680970422 0x26dc1d8400b803a 0xfe405383430e36) (w 0xdcc023800b05d6 0x242005c01d0b6a 0x341c5998707093a 0x18dc00687b71092))))) (q (q (w 0xf7446189f30ca2 0x4ac2f185e70bd2 0x113c03980fb19fe 0x16d43b7800b0e5a) (w 0xcbc1b9880d10be 0x740008833109a 0x213418284288017 0x2c433801d0002)) (w 0x2400388410006 0xd874d000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h42 h44 h46 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u46 (R u42 Z2335 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2341 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2346 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2348 42) 46) 62)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1037,Z2055,Z3510⟩,⟨Z177,Z1221,(R Z2482 u110 110),Z3752⟩,⟨Z522,(R u32 Z1563 32),(R u62 Z2771 62),Z3911⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1843 u44 44) u52 52),(R u122 Z3093 122),Z3993⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4110,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),(R (R Z2194 u44 44) u59 59),Z3572⟩,⟨Z287,(R (R Z1313 u30 30) u58 58),(R (R Z2567 u52 52) u58 58),Z3789⟩,⟨(R Z561 u79 79),(R u37 (R u1 Z1666 1) 37),Z2824,(R Z3931 u48 48)⟩,⟨Z921,(R u101 Z1895 101),Z3246,Z4016⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4138 u48 48) u60 60),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1131 21),Z2259,Z3642⟩,⟨Z405,(R (R Z1390 u89 89) u123 123),(R Z2645 u123 123),Z3841⟩,⟨Z606,(R Z1760 u106 106),Z2859,(R Z3951 u14 14)⟩,⟨Z956,(R u37 Z1970 37),Z3319,Z4036⟩⟩,⟨⟨⟨Z149,(R Z4157 u60 60),Z149,Z149⟩,(R u32 Z1187 32),(R (R Z2406 u45 45) u48 48),Z3680⟩,⟨Z488,(R u85 Z1475 85),Z2689,Z3884⟩,⟨(R (R Z666 u69 69) u79 79),Z1799,Z2910,(R Z3971 u79 79)⟩,⟨Z995,Z2018,Z3432,(R Z4056 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1041,Z2061,Z3517⟩,⟨Z182,(R Z1230 u96 96),Z2486,Z3769⟩,⟨Z531,Z1572,Z2795,Z3917⟩,⟨Z883,Z1853,(R u62 (R u57 Z3106 57) 62),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),Z2205,Z3578⟩,⟨Z293,Z1341,(R (R Z2615 u52 52) u59 59),Z3816⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 (R u65 Z1692 65) 101),Z2830,Z3935⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R (R Z3259 u123 123) u125 125),Z4021⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4143,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1144 21),Z2269,Z3651⟩,⟨(R u65 Z443 65),Z1423,Z2676,Z3868⟩,⟨Z611,Z1770,(R (R Z2880 u52 52) u64 64),(R Z3955 u14 14)⟩,⟨Z967,Z1983,Z3327,(R Z4041 u48 48)⟩⟩,⟨⟨⟨Z155,Z4164,Z155,Z155⟩,(R u32 Z1193 32),Z2414,Z3707⟩,⟨Z499,Z1532,Z2693,(R Z3896 u14 14)⟩,⟨Z718,Z1811,(R u57 Z2925 57),(R Z3975 u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R Z2033 u38 38) u48 48),Z3437,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1060 85),(R u46 (R u42 Z2122 42) 46),Z3539⟩,⟨Z186,(R u57 Z1245 57),Z2541,Z3776⟩,⟨Z542,(R (R Z1603 u79 79) u96 96),Z2806,Z3921⟩,⟨Z898,Z1868,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64),Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4129,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1106 85),(R (R Z2219 u105 105) u123 123),Z3615⟩,⟨Z353,(R (R Z1366 u28 28) u59 59),(R (R Z2619 u52 52) u59 59),Z3827⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u42 Z1727 42),Z2839,(R (R Z3940 u14 14) u79 79)⟩,⟨Z934,(R u101 Z1937 101),Z3295,Z4026⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1158 85),(R u101 Z2317 101),Z3656⟩,⟨(R u42 Z463 42),Z1430,Z2680,Z3876⟩,⟨Z615,Z1775,Z2891,(R Z3961 u79 79)⟩,⟨Z972,(R u101 Z1988 101),Z3337,Z4045⟩⟩,⟨⟨Z160,(R u32 Z1200 32),(R Z2430 u79 79),Z3713⟩,⟨Z513,(R u32 Z1554 32),(R u37 (R u21 Z2716 21) 37),Z3901⟩,⟨(R Z723 u110 110),Z1817,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3980 u79 79)⟩,⟨Z1019,Z2045,Z3491,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4106,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1065 85),Z2170,Z3566⟩,⟨Z192,Z1296,(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨Z554,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z2814,Z3926⟩,⟨Z903,(R u101 Z1889 101),(R (R Z3234 u59 59) u64 64),Z4010⟩⟩,⟨⟨⟨Z88,(R Z4134 u48 48),Z88,Z88⟩,(R u85 Z1111 85),Z2255,Z3619⟩,⟨Z401,Z1375,(R (R Z2641 u113 113) u123 123),Z3832⟩,⟨Z597,Z1750,Z2850,(R Z3945 u14 14)⟩,⟨Z944,(R u37 Z1959 37),(R (R Z3312 u96 96) u126 126),Z4030⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1168 85),Z2400,Z3663⟩,⟨(R u42 Z475 42),Z1440,Z2684,Z3880⟩,⟨Z650,Z1787,Z2906,(R Z3965 u79 79)⟩,⟨Z988,(R u101 Z1999 101),Z3372,Z4051⟩⟩,⟨⟨Z173,Z1214,Z2469,Z3719⟩,⟨Z518,(R u32 Z1559 32),(R u101 (R u85 Z2742 85) 101),Z3906⟩,⟨Z818,(R (R Z1839 u44 44) u52 52),(R u122 Z3089 122),Z3984⟩,⟨Z1023,Z2051,Z3505,(R Z4085 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1038,Z2056,Z3512⟩,⟨Z178,Z1224,(R Z2483 u110 110),Z3753⟩,⟨Z525,Z1565,(R Z2776 u38 38),Z3913⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1844 u44 44) u52 52),(R u122 Z3094 122),Z3994⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4111 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2195 u44 44) u59 59),Z3574⟩,⟨Z288,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u122 Z2581 122),Z3791⟩,⟨(R Z563 u79 79),(R u37 (R u1 Z1672 1) 37),Z2825,Z3932⟩,⟨Z922,(R u101 Z1896 101),Z3247,Z4017⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4140 u48 48),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1133 21),Z2266,Z3644⟩,⟨Z406,(R (R Z1391 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3854⟩,⟨Z607,(R Z1762 u106 106),Z2862,(R (R Z3952 u14 14) u48 48)⟩,⟨Z957,(R u37 Z1971 37),Z3321,Z4037⟩⟩,⟨⟨⟨Z150,Z4160,Z150,Z150⟩,Z1189,Z2409,Z3684⟩,⟨Z491,(R u85 Z1481 85),Z2690,Z3885⟩,⟨(R (R Z670 u69 69) u79 79),Z1800,Z2911,(R (R Z3972 u48 48) u79 79)⟩,⟨(R Z1010 u28 28),Z2021,Z3433,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4096,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1044 21),(R u57 (R u42 Z2067 42) 57),Z3521⟩,⟨Z183,(R Z1232 u96 96),(R Z2487 u110 110),Z3773⟩,⟨Z532,Z1592,Z2798,(R Z3918 u14 14)⟩,⟨Z894,Z1854,(R u62 (R u57 Z3112 57) 62),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),Z2214,Z3579⟩,⟨Z309,(R (R Z1363 u28 28) u59 59),(R (R Z2616 u52 52) u59 59),Z3820⟩,⟨(R (R Z587 u16 16) u44 44),(R u101 (R u65 Z1698 65) 101),Z2832,Z3936⟩,⟨Z928,(R u101 Z1932 101),(R (R Z3260 u123 123) u125 125),Z4022⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4144,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1154,(R Z2271 u106 106),Z3652⟩,⟨(R (R Z455 u89 89) u105 105),Z1424,Z2677,Z3873⟩,⟨Z612,Z1771,(R (R Z2881 u52 52) u64 64),(R Z3957 u14 14)⟩,⟨Z969,(R u101 Z1985 101),Z3328,Z4042⟩⟩,⟨⟨⟨Z156,(R Z4166 u60 60),Z156,Z156⟩,(R u32 Z1196 32),Z2416,Z3708⟩,⟨Z502,Z1543,Z2696,(R Z3897 u79 79)⟩,⟨(R Z719 u110 110),Z1812,(R u57 Z2926 57),(R Z3976 u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2035 u38 38) u48 48),Z3439,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1061 85),(R u46 (R u42 Z2124 42) 46),Z3545⟩,⟨Z187,(R u57 Z1248 57),Z2548,Z3778⟩,⟨Z546,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),Z2811,Z3922⟩,⟨Z899,Z1869,Z3211,Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1107 85),(R (R Z2220 u105 105) u123 123),Z3616⟩,⟨(R Z375 u16 16),(R Z1367 u59 59),Z2626,Z3828⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1728,Z2840,(R Z3942 u14 14)⟩,⟨Z936,(R u101 Z1938 101),Z3296,Z4027⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4149,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1159 85),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3658⟩,⟨(R u42 Z469 42),Z1434,Z2681,Z3877⟩,⟨Z616,Z1782,Z2893,(R Z3962 u79 79)⟩,⟨Z982,(R u101 Z1995 101),Z3339,Z4046⟩⟩,⟨⟨Z161,Z1201,(R Z2434 u79 79),Z3715⟩,⟨Z515,(R u32 Z1556 32),(R u37 (R u21 Z2719 21) 37),Z3902⟩,⟨(R Z747 u16 16),Z1818,(R u122 (R u121 Z2974 121) 122),Z3981⟩,⟨Z1020,Z2046,Z3495,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),Z2188,Z3568⟩,⟨Z193,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨Z558,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2815,Z3927⟩,⟨Z904,(R u101 Z1890 101),(R (R Z3236 u59 59) u64 64),(R Z4011 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4135 u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1112 85),Z2256,Z3620⟩,⟨Z402,Z1384,(R (R Z2642 u113 113) u123 123),Z3833⟩,⟨Z600,Z1751,Z2855,(R Z3947 u14 14)⟩,⟨Z945,(R u37 Z1960 37),(R (R Z3314 u96 96) u126 126),(R Z4031 u60 60)⟩⟩,⟨⟨⟨Z139,Z4154,Z139,Z139⟩,(R u85 Z1170 85),Z2401,Z3665⟩,⟨(R u42 Z479 42),(R Z1441 u96 96),Z2685,Z3881⟩,⟨Z651,Z1788,Z2907,(R Z3967 u79 79)⟩,⟨Z989,(R u101 Z2000 101),Z3395,Z4052⟩⟩,⟨⟨Z174,Z1215,Z2471,Z3721⟩,⟨Z519,(R u32 Z1560 32),Z2753,Z3908⟩,⟨Z821,(R Z1840 u44 44),(R u122 Z3090 122),Z3985⟩,⟨Z1025,Z2052,Z3506,(R Z4086 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1039,Z2057,Z3514⟩,⟨Z179,Z1227,(R Z2484 u110 110),Z3756⟩,⟨Z528,Z1566,Z2791,Z3914⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,Z3096,Z3997⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4113,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,(R Z2196 u59 59),Z3575⟩,⟨Z290,(R u122 Z1329 122),(R Z2590 u113 113),Z3792⟩,⟨(R Z564 u79 79),(R u37 (R u1 Z1677 1) 37),Z2826,Z3933⟩,⟨Z923,(R u101 Z1898 101),Z3257,Z4018⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4141,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1140 21),Z2267,Z3645⟩,⟨(R u1 Z408 1),(R (R Z1393 u89 89) u123 123),Z2674,Z3861⟩,⟨Z608,(R Z1763 u106 106),Z2863,(R Z3953 u14 14)⟩,⟨Z959,(R u37 Z1972 37),Z3322,Z4038⟩⟩,⟨⟨⟨Z151,Z4161,Z151,Z151⟩,(R u32 Z1190 32),Z2411,Z3689⟩,⟨Z496,(R u85 Z1487 85),Z2691,Z3886⟩,⟨Z698,Z1801,(R u57 Z2923 57),(R Z3973 u79 79)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2030,Z3434,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4097 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1046 21),(R u57 (R u42 Z2074 42) 57),Z3524⟩,⟨Z184,(R u57 Z1239 57),(R u57 Z2490 57),Z3774⟩,⟨Z533,Z1597,(R Z2803 u126 126),(R Z3919 u79 79)⟩,⟨Z896,Z1865,(R u57 Z3118 57),Z4001⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4127,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1103 85),(R (R Z2217 u105 105) u123 123),Z3613⟩,⟨Z320,(R (R Z1364 u28 28) u59 59),(R Z2617 u52 52),Z3824⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1712,Z2837,(R Z3937 u60 60)⟩,⟨Z930,(R u101 Z1934 101),(R Z3261 u125 125),Z4024⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4145 u60 60),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1156 85),(R Z2272 u106 106),Z3653⟩,⟨Z459,Z1428,Z2678,Z3874⟩,⟨Z613,Z1773,(R (R Z2884 u52 52) u64 64),(R (R Z3958 u14 14) u60 60)⟩,⟨Z970,(R u101 Z1986 101),Z3331,Z4043⟩⟩,⟨⟨Z158,(R u32 Z1197 32),Z2420,Z3710⟩,⟨(R Z510 u106 106),(R (R Z1548 u96 96) u126 126),Z2698,Z3899⟩,⟨(R Z720 u110 110),Z1813,(R u57 Z2927 57),(R Z3977 u79 79)⟩,⟨Z1016,Z2042,Z3467,(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4104,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1062 85),(R u46 (R u42 Z2135 42) 46),Z3563⟩,⟨Z188,(R u57 Z1251 57),Z2551,Z3780⟩,⟨Z547,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2812,Z3923⟩,⟨Z900,Z1870,(R (R Z3232 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1108 85),(R (R Z2222 u105 105) u123 123),Z3617⟩,⟨Z396,Z1372,Z2630,Z3829⟩,⟨Z594,(R u42 Z1732 42),Z2841,(R Z3943 u14 14)⟩,⟨Z941,(R u101 Z1941 101),Z3298,Z4028⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1166 85),Z2382,Z3660⟩,⟨Z473,Z1435,Z2682,Z3878⟩,⟨Z617,Z1783,Z2894,(R Z3963 u79 79)⟩,⟨Z983,(R u101 Z1996 101),Z3341,(R Z4047 u60 60)⟩⟩,⟨⟨Z162,(R u32 Z1202 32),Z2466,Z3716⟩,⟨Z516,(R u32 Z1557 32),(R u37 (R u21 Z2720 21) 37),Z3904⟩,⟨Z814,Z1822,(R u122 (R u121 Z2976 121) 122),Z3982⟩,⟨Z1021,Z2048,Z3500,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R (R Z2191 u44 44) u59 59),Z3569⟩,⟨(R (R (R Z272 u5 5) u14 14) u38 38),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R Z559 u79 79),(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),Z2816,Z3928⟩,⟨Z906,(R u101 Z1891 101),(R Z3237 u59 59),(R Z4012 u60 60)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4136 u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,Z2257,Z3632⟩,⟨Z403,(R Z1388 u89 89),(R Z2643 u113 113),Z3835⟩,⟨Z603,Z1754,Z2856,(R Z3948 u14 14)⟩,⟨Z946,(R u37 Z1961 37),Z3317,Z4033⟩⟩,⟨⟨⟨Z141,Z4155,Z141,Z141⟩,(R u85 Z1171 85),Z2402,Z3668⟩,⟨(R Z480 u14 14),(R Z1442 u96 96),Z2686,Z3882⟩,⟨Z654,Z1796,Z2908,(R Z3968 u79 79)⟩,⟨Z990,Z2011,Z3412,Z4053⟩⟩,⟨⟨Z175,Z1218,Z2478,Z3722⟩,⟨Z520,(R u32 Z1561 32),(R u62 Z2764 62),(R Z3909 u48 48)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1841 u52 52),(R u122 Z3091 122),Z3986⟩,⟨Z1032,Z2053,Z3508,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1040,Z2060,Z3515⟩,⟨Z181,(R Z1229 u96 96),(R Z2485 u110 110),Z3763⟩,⟨Z530,Z1571,Z2792,(R Z3915 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1849,(R Z3103 u123 123),Z3998⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4124 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),Z2201,Z3577⟩,⟨Z291,(R Z1335 u89 89),Z2594,Z3813⟩,⟨Z565,(R u37 (R u1 Z1678 1) 37),Z2829,Z3934⟩,⟨Z925,(R u101 Z1901 101),(R (R Z3258 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4142,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1142 21),Z2268,Z3649⟩,⟨(R u65 Z434 65),Z1422,Z2675,Z3866⟩,⟨Z610,Z1765,Z2875,(R Z3954 u14 14)⟩,⟨Z962,(R u37 Z1974 37),Z3325,Z4040⟩⟩,⟨⟨⟨Z152,(R Z4162 u60 60),Z152,Z152⟩,(R u32 Z1191 32),Z2413,Z3694⟩,⟨Z497,(R (R Z1496 u89 89) u125 125),Z2692,Z3895⟩,⟨Z699,Z1808,(R u57 Z2924 57),(R Z3974 u79 79)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R Z2032 u38 38) u48 48),Z3436,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4098 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2080 57),Z3525⟩,⟨Z185,(R u57 Z1242 57),Z2511,Z3775⟩,⟨Z541,(R (R Z1600 u79 79) u96 96),(R Z2804 u126 126),Z3920⟩,⟨Z897,Z1867,(R u62 (R u46 Z3166 46) 62),Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4128,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),(R Z2218 u105 105),Z3614⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1365 u28 28) u59 59),(R (R Z2618 u52 52) u59 59),Z3826⟩,⟨(R (R Z589 u28 28) u44 44),(R u42 Z1726 42),Z2838,Z3939⟩,⟨Z931,(R u101 Z1935 101),(R (R Z3263 u123 123) u125 125),(R Z4025 u48 48)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1157 85),(R Z2273 u106 106),Z3654⟩,⟨Z462,Z1429,Z2679,Z3875⟩,⟨Z614,Z1774,(R (R Z2885 u52 52) u64 64),(R Z3960 u14 14)⟩,⟨Z971,(R u101 Z1987 101),Z3333,Z4044⟩⟩,⟨⟨Z159,(R u32 Z1199 32),Z2425,Z3712⟩,⟨Z512,Z1553,(R u37 (R u21 Z2710 21) 37),Z3900⟩,⟨(R Z722 u110 110),Z1814,(R u57 Z2928 57),(R (R Z3978 u60 60) u79 79)⟩,⟨Z1018,Z2043,Z3488,Z4064⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4105 u48 48),Z35,Z35⟩,(R u85 Z1064 85),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3564⟩,⟨Z190,Z1288,Z2560,Z3782⟩,⟨Z548,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2813,Z3924⟩,⟨Z901,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u45 45),(R (R Z3233 u59 59) u64 64),Z4009⟩⟩,⟨⟨⟨Z87,(R Z4133 u48 48),Z87,Z87⟩,(R u85 Z1109 85),Z2254,Z3618⟩,⟨Z400,Z1373,Z2639,Z3830⟩,⟨Z595,(R Z1735 u38 38),Z2849,(R Z3944 u14 14)⟩,⟨Z943,(R Z1957 u110 110),Z3307,Z4029⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4151 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1167 85),Z2399,Z3661⟩,⟨(R u42 Z474 42),Z1436,Z2683,Z3879⟩,⟨Z618,Z1785,Z2903,(R Z3964 u79 79)⟩,⟨Z985,(R u101 Z1998 101),Z3352,Z4049⟩⟩,⟨⟨Z172,Z1205,Z2467,Z3718⟩,⟨Z517,(R u32 Z1558 32),(R u101 (R u85 Z2736 85) 101),Z3905⟩,⟨Z816,Z1831,(R u122 (R u121 Z2981 121) 122),Z3983⟩,⟨Z1022,Z2049,Z3501,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4109,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),(R (R Z2193 u44 44) u59 59),Z3570⟩,⟨Z284,(R (R Z1312 u28 28) u58 58),(R Z2566 u58 58),Z3787⟩,⟨(R Z560 u79 79),Z1659,Z2823,Z3930⟩,⟨Z920,(R u101 Z1894 101),Z3245,Z4015⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4137 u48 48),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1130 21),Z2258,Z3635⟩,⟨Z404,(R (R Z1389 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3840⟩,⟨Z605,(R Z1759 u106 106),Z2858,(R Z3949 u14 14)⟩,⟨Z954,(R u37 Z1969 37),Z3318,Z4034⟩⟩,⟨⟨⟨Z146,(R Z4156 u60 60),Z146,Z146⟩,Z1182,(R (R Z2404 u45 45) u48 48),Z3670⟩,⟨Z486,(R Z1446 u96 96),Z2688,Z3883⟩,⟨(R (R Z665 u69 69) u79 79),Z1797,Z2909,(R Z3969 u79 79)⟩,⟨Z992,Z2017,Z3424,Z4055⟩⟩,⟨⟨Z176,Z1220,Z2480,Z3724⟩,⟨Z521,(R u32 Z1562 32),(R u62 Z2768 62),Z3910⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1842 u44 44) u52 52),(R u122 Z3092 122),Z3991⟩,⟨Z1036,Z2054,Z3509,Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
