import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1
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
private def s2609619 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362894422) (lf 57349) (lf 57349)) (lf 4228243495) (lf 5704925252) (lf 2007221)) (node (lf 11611021453) (lf 2039991) (lf 2072781) (lf 17249050873)) (node (lf 12282175639) (lf 680003) (lf 131407143297191) (lf 3195205)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 132507192058031) (lf 131951596797976))) (node (node (node (lf 4630585349) (lf 117661971955796) (lf 4630585349) (lf 4630585349)) (lf 62125695639569) (lf 122610110881991) (lf 8523849851)) (node (lf 936845489248256136) (lf 8254906427) (lf 140202833862871) (lf 3318163)) (node (lf 17593863946260) (lf 6912925767) (lf 7584161833) (lf 3244383)) (node (lf 1384489) (lf 16040730831) (lf 508967238281003088) (lf 1925283))) (node (node (node (lf 4764803079) (lf 139652339056726) (lf 4764803079) (lf 4764803079)) (lf 132503030800529) (lf 136904298930389) (lf 8389607484)) (node (lf 29138736029715) (lf 1548461) (lf 6510329888) (lf 3244321)) (node (lf 103364428988556) (lf 7047012361) (lf 1958123) (lf 3342703)) (node (lf 8560081976655523119240) (lf 5436448785) (lf 9445818464106941382832) (lf 131952670539816))) (node (node (node (lf 2751537159) (lf 16643981419) (lf 2751537159) (lf 2751537159)) (lf 32988906012708) (lf 16846151899) (lf 9445881521099734106302)) (node (lf 12147957909) (lf 12819325111) (lf 1099005867595432100) (lf 3309867)) (node (lf 1351843) (lf 1925325) (lf 16980484269) (lf 136349106503696)) (node (lf 7315267629) (lf 1080987069898670224) (lf 2023635) (lf 139650057355316)))) (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 14564368581) (lf 16712130775)) (node (lf 11745239183) (lf 2039989) (lf 69825498701915) (lf 141303956250849)) (node (lf 14429642899) (lf 1728707) (lf 9076843046387410583718) (lf 3162439)) (node (lf 10846892702916925472774) (lf 1695823) (lf 140203773452495) (lf 11274616867))) (node (node (node (lf 10000343173) (lf 15772319828) (lf 10000343173) (lf 10000343173)) (lf 97318524493969) (lf 9076798002144061571270) (lf 8523833403)) (node (lf 1812111379) (lf 1548349) (lf 17114603743) (lf 3227925)) (node (lf 972861642219094152) (lf 56630687883271) (lf 15638257833) (lf 3162467)) (node (lf 468400752277372936) (lf 13893165199) (lf 508966138500743216) (lf 16912769148))) (node (node (node (lf 10134560903) (lf 131956428636256) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 1008925627905638552) (lf 17249050861)) (node (lf 46730922074117) (lf 16980091061) (lf 15101272273) (lf 3195173)) (node (lf 122056126677134) (lf 57179302821896) (lf 68727060930637) (lf 83572547584016)) (node (lf 876603) (lf 6510223377) (lf 1007667) (lf 12215287860))) (node (node (node (lf 22541666230281) (lf 17046683755) (lf 22541666230281) (lf 22541666230281)) (lf 12148170917) (lf 16980386011) (lf 9408965512754617893054)) (node (lf 117110136316053) (lf 140200551833775) (lf 61029808365639) (lf 3244337)) (node (lf 1351717) (lf 1794243) (lf 69826572574823) (lf 10939990040)) (node (lf 11879686309) (lf 6107603027) (lf 2056371) (lf 14362787926)))) (node (node (node (node (lf 1204359) (lf 16107044931) (lf 1204359) (lf 1204359)) (lf 12819226767) (lf 52232641470535) (lf 17114783927)) (node (lf 1187857) (lf 2039977) (lf 69825364451415) (lf 9482770506747171700960)) (node (lf 14429905047) (lf 5704818693) (lf 66528037642343) (lf 3195211)) (node (lf 127004935774343) (lf 6375989319) (lf 8855513644349823500462) (lf 1491107))) (node (node (node (lf 13221601413) (lf 139652204838996) (lf 13221601413) (lf 13221601413)) (lf 11879686313) (lf 9076798002144061472918) (lf 17114816731)) (node (lf 5570224147) (lf 1423205656064114732) (lf 140202699579599) (lf 3227927)) (node (lf 1532059) (lf 127007486173319) (lf 16175145129) (lf 3178861)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 132507057856721) (lf 11274838056))) (node (node (node (lf 13355835527) (lf 15435915366) (lf 13355835527) (lf 13355835527)) (lf 12550856883) (lf 1794139) (lf 69827176546398)) (node (lf 10182981044251920580612) (lf 12819325111) (lf 13060772241828601151522) (lf 3162407)) (node (lf 999903581216882830) (lf 745549) (lf 13429734148749316948012) (lf 12214992912)) (node (lf 1532077) (lf 123709085573265) (lf 67076786634802) (lf 117659824472116))) (node (node (node (lf 84122371432583) (lf 139654083887216) (lf 84122371432583) (lf 84122371432583)) (lf 12819292327) (lf 15101239501) (lf 17249067261)) (node (lf 1237015) (lf 2105535) (lf 495453140528414790) (lf 3178813)) (node (lf 10773132750418740527108) (lf 5436448837) (lf 69826572574767) (lf 10201096216)) (node (lf 15906218149) (lf 102157552558725185994768402) (lf 9224480056518695862450) (lf 1925302)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 51682885648406) (lf 2039929)) (node (lf 792713258540826760) (lf 4228358203) (lf 12913288357382577635406) (lf 3227907)) (node (lf 18143619768341) (lf 954875284410613892) (lf 66527500754985) (lf 3178833)) (node (lf 127005875298439) (lf 7449731087) (lf 62129856946257) (lf 14362632278))) (node (node (node (lf 7231862348606289805445) (lf 15772336214) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16174686381) (lf 119311441764505) (lf 2072701)) (node (lf 12013723795) (lf 139100906021045) (lf 9371954918371161194702) (lf 3244315)) (node (lf 1269909) (lf 5436399685) (lf 909419) (lf 3211631)) (node (lf 11342749833) (lf 5436465169) (lf 9445818464107210014928) (lf 123156577386536))) (node (node (node (lf 1122313) (lf 138553901154406) (lf 1122313) (lf 1122313)) (lf 1482805) (lf 1827035) (lf 141304358985967)) (node (lf 12147925139) (lf 17114325175) (lf 15906414757) (lf 3326247)) (node (lf 303139) (lf 12175328519692063703106) (lf 16175177901) (lf 123154966773776)) (node (lf 1532067) (lf 132505178579089) (lf 2007251) (lf 15772057652))) (node (node (lf 92919001391241) (lf 12282405033) (lf 1843405) (lf 141304358904033)) (node (lf 1252047976952643590) (lf 140750240579760) (lf 131407277777095) (lf 3309887)) (node (lf 99517413499013) (lf 1712333) (lf 110621361578709332567638062) (lf 123155503644696)) (node (lf 1433647) (lf 14698602707) (lf 2072821) (lf 17047142526))))) (node (node (node (node (node (lf 155653) (lf 15033172035) (lf 155653) (lf 155653)) (lf 7449468967) (lf 5704925204) (lf 16443416757)) (node (lf 13758505101) (lf 12282306713) (lf 1135030266031145164) (lf 141304224686305)) (node (lf 14429659287) (lf 811075) (lf 9076870068535266394310) (lf 3227973)) (node (lf 1368103) (lf 13758931085) (lf 140203907735759) (lf 136349643374616))) (node (node (node (lf 2483200005) (lf 123159530176596) (lf 2483200005) (lf 2483200005)) (lf 11215841098488869093392) (lf 119311441649815) (lf 8389615707)) (node (lf 936845489248239752) (lf 12819325083) (lf 15101321431) (lf 3326211)) (node (lf 13745371906056) (lf 5839052807) (lf 8121032745) (lf 3293535)) (node (lf 26940786663433) (lf 14027448463) (lf 508967238281003056) (lf 16107462768))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 16174686353) (lf 123709622493337) (lf 68727664902204)) (node (lf 46730922074131) (lf 16980091053) (lf 53332622835744) (lf 3293473)) (node (lf 10403111055) (lf 5436383241) (lf 1925347) (lf 3252619)) (node (lf 385069) (lf 62128917192781) (lf 9445818463007429755056) (lf 136350717116456))) (node (node (node (lf 22541666164741) (lf 16644923512) (lf 22541666164741) (lf 22541666164741)) (lf 32988906012692) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 14295441557) (lf 140200551866551) (lf 1099008066618687652) (lf 3326251)) (node (lf 1368227) (lf 1695939) (lf 15906480301) (lf 138548129792016)) (node (lf 4094009381) (lf 1080987069898653840) (lf 2023603) (lf 1491011)))) (node (node (node (node (lf 1204357) (lf 1925187) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 14564368533) (lf 16712130743)) (node (lf 13892722831) (lf 16711590057) (lf 53332690001999) (lf 17249018097)) (node (lf 118209782145171) (lf 1859779) (lf 9076870068535266164902) (lf 3227975)) (node (lf 10847144907794593103878) (lf 5436465223) (lf 140203773452463) (lf 11275624488))) (node (node (node (lf 11074084997) (lf 131955623329876) (lf 11074084997) (lf 11074084997)) (lf 11879702673) (lf 8191327264458147414166) (lf 17114833147)) (node (lf 3422724115) (lf 68723570860085) (lf 140202699612375) (lf 3277077)) (node (lf 1269787) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3228003)) (node (lf 468400752277356552) (lf 16040845519) (lf 141303419363565) (lf 17046986878))) (node (node (node (lf 11208302727) (lf 136354475212896) (lf 11208302727) (lf 11208302727)) (lf 11289668610479358230546) (lf 1117012018962530456) (lf 9445872513900345131196)) (node (lf 46732801155093) (lf 16980091053) (lf 17248821457) (lf 3227941)) (node (lf 122058542629014) (lf 57179973926920) (lf 68727060930605) (lf 10939924496)) (node (lf 10994736881380318609442) (lf 7583965201) (lf 811091) (lf 12080144436))) (node (node (node (lf 1677860873) (lf 17047576702) (lf 1677860873) (lf 1677860873)) (lf 12148056213) (lf 1843419) (lf 141304359002361)) (node (lf 12147925125) (lf 17114325175) (lf 61029808365607) (lf 3309873)) (node (lf 29140078370853) (lf 1925339) (lf 62129856897103) (lf 92369177608216)) (node (lf 15906250925) (lf 5704933395) (lf 1859795) (lf 15033876576)))) (node (node (node (node (lf 1335431) (lf 16107724912) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 47834326425623) (lf 16577781975)) (node (lf 44533509529617) (lf 2039961) (lf 69825364418639) (lf 3162371)) (node (lf 118209782145159) (lf 11953868503918561476612) (lf 7584161895) (lf 3244363)) (node (lf 100617059360903) (lf 7449731143) (lf 9372026984762365821102) (lf 1335363))) (node (node (node (lf 11074183301) (lf 123159664394326) (lf 11074183301) (lf 11074183301)) (lf 97318390276241) (lf 9076798001593970114710) (lf 17114816699)) (node (lf 10134659219) (lf 12685107381) (lf 14967038159) (lf 3277079)) (node (lf 1794203) (lf 127008023044231) (lf 1117024664621465768) (lf 3309933)) (node (lf 11342766217) (lf 1712209) (lf 132507057856689) (lf 13087604776))) (node (node (node (lf 11208417415) (lf 15772467302) (lf 11208417415) (lf 11208417415)) (lf 12282388627) (lf 6376087635) (lf 69827176546366)) (node (lf 10182981059645083369476) (lf 1564859) (lf 1892579) (lf 3211559)) (node (lf 53328528744465) (lf 647235) (lf 13429788191944845393964) (lf 13087408144)) (node (lf 1925293) (lf 132505178595473) (lf 2023669) (lf 123157382692916))) (node (node (node (lf 92918464454791) (lf 138555109113976) (lf 92918464454791) (lf 92918464454791)) (lf 16577388711) (lf 16980386005) (lf 141304358969585)) (node (lf 47830433718291) (lf 1548465) (lf 495453140528414758) (lf 3309885)) (node (lf 11611218085) (lf 7315529805) (lf 69826438291535) (lf 13087473688)) (node (lf 15906349229) (lf 14430150867) (lf 16980582645) (lf 16107618416)))) (node (node (node (node (lf 873787397950718084) (lf 16913031292) (lf 873787397950718084) (lf 873787397950718084)) (lf 26941189333009) (lf 47834259308566) (lf 16712016089)) (node (lf 936828446616682632) (lf 4094124083) (lf 123710025195735) (lf 3252619)) (node (lf 13745439023113) (lf 1630279) (lf 7047274537) (lf 3162451)) (node (lf 6715398561535624495238) (lf 4058707078566841466894) (lf 62129856946225) (lf 15033720928))) (node (node (node (lf 1105927) (lf 131955757547606) (lf 1105927) (lf 1105927)) (lf 132503030833297) (lf 136904298930391) (lf 68727732019261)) (node (lf 12013756563) (lf 16980091067) (lf 1843297) (lf 3293467)) (node (lf 1269901) (lf 7047012421) (lf 876643) (lf 3244399)) (node (lf 15637749925) (lf 62128917192783) (lf 9445818464107210014896) (lf 126455112319016))) (node (node (node (lf 1140924423) (lf 139653412798566) (lf 1140924423) (lf 1140924423)) (lf 33538661834773) (lf 1794259) (lf 141304358953199)) (node (lf 14295408787) (lf 1564847) (lf 1099008067021586628) (lf 3162411)) (node (lf 319523) (lf 1695949) (lf 139104396091565) (lf 126453501706256)) (node (lf 1053944579064430754) (lf 132506252353681) (lf 2007219) (lf 131953475846196))) (node (node (lf 756683911430455428) (lf 16711606453) (lf 2072801) (lf 17249067249)) (node (lf 10268893331) (lf 1597507) (lf 131407277777063) (lf 3326271)) (node (lf 12148121765) (lf 15906513101) (lf 110621361574202983892762670) (lf 126454038577176)) (node (lf 3288719399) (lf 14430134419) (lf 16980549845) (lf 14227767363))))) (node (node (node (node (node (lf 548871) (lf 15033983072) (lf 548871) (lf 548871)) (lf 7449600047) (lf 46734747664404) (lf 17114800375)) (node (lf 9731956871) (lf 1482921) (lf 1826911) (lf 17249050865)) (node (lf 118207768879239) (lf 1614019) (lf 9076870068535266394278) (lf 3293509)) (node (lf 56628003282983) (lf 1941709) (lf 140203907735727) (lf 138548666662936))) (node (node (node (lf 4630683653) (lf 126458065109076) (lf 4630683653) (lf 4630683653)) (lf 11216124826914795126800) (lf 135804250415255) (lf 8389615675)) (node (lf 1204243) (lf 16845889723) (lf 140202833862863) (lf 3350935)) (node (lf 17593863946248) (lf 6912794631) (lf 16175145191) (lf 3318163)) (node (lf 468400752277372964) (lf 14966972615) (lf 4169459615997977296944) (lf 16643981347))) (node (node (node (lf 4764917767) (lf 15033262176) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 136903762026649) (lf 8389492796)) (node (lf 46732801122323) (lf 2072765) (lf 6510215200) (lf 3326241)) (node (lf 12819062927) (lf 7046995977) (lf 2056427) (lf 3187075)) (node (lf 483373) (lf 53331750395921) (lf 1007715) (lf 138549740404776))) (node (node (node (lf 1677795333) (lf 16912449643) (lf 1677795333) (lf 1677795333)) (lf 29140413874196) (lf 16846119067) (lf 9445881521099197104318)) (node (lf 99516071190661) (lf 17114325179) (lf 1099008067021340836) (lf 3178801)) (node (lf 1466531) (lf 1794255) (lf 9298240007368015970476) (lf 139647641436176)) (node (lf 7315234853) (lf 1728595) (lf 2056419) (lf 1597622)))) (node (node (node (node (lf 1335429) (lf 1597547) (lf 1335429) (lf 1335429)) (lf 11745419407) (lf 9002984002601856041108) (lf 17114783975)) (node (lf 13892968591) (lf 16711590041) (lf 69825498701911) (lf 17249018081)) (node (lf 12282159239) (lf 1613893) (lf 9076870067985174806694) (lf 3342663)) (node (lf 127005338443943) (lf 6376005711) (lf 131407143362735) (lf 12080930868))) (node (node (node (lf 13221568645) (lf 136353669906516) (lf 13221568645) (lf 13221568645)) (lf 16174686383) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 5570207763) (lf 68723570810925) (lf 14967070935) (lf 3162391)) (node (lf 155035032051730) (lf 127008023109831) (lf 132506789404841) (lf 3309923)) (node (lf 11342766245) (lf 14966972559) (lf 141303419363537) (lf 98967321215016))) (node (node (node (lf 13355786375) (lf 138553498501216) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 1117015867454570648) (lf 2089087)) (node (lf 46732801122309) (lf 1564735) (lf 1153045214564909264) (lf 3309861)) (node (lf 122058542629006) (lf 57179973910536) (lf 62129722466349) (lf 92368640737296)) (node (lf 1433773) (lf 101553901350691461298487312) (lf 811059) (lf 13087703092))) (node (node (node (lf 2751602697) (lf 136355548954736) (lf 2751602697) (lf 2751602697)) (lf 9002857884217955877012) (lf 1794261) (lf 141304359002353)) (node (lf 14295408773) (lf 17114325167) (lf 56631493189671) (lf 3326257)) (node (lf 29139809902597) (lf 1053962173398220994) (lf 62129856897071) (lf 98966247473176)) (node (lf 12684992677) (lf 6107619411) (lf 1859763) (lf 15436529766)))) (node (node (node (node (lf 1597575) (lf 16643981379) (lf 1597575) (lf 1597575)) (lf 16040452239) (lf 52232641372183) (lf 16577781943)) (node (lf 114908697059469) (lf 1116992775226982552) (lf 12913153249393756520526) (lf 3187075)) (node (lf 7896026202252887867526) (lf 14295867589) (lf 62129454243881) (lf 3293515)) (node (lf 127005875364007) (lf 5302181903) (lf 9372022478413690945710) (lf 1597603))) (node (node (node (lf 13221666949) (lf 126458199326806) (lf 13221666949) (lf 13221666949)) (lf 132503030833321) (lf 123709622509781) (lf 16846119099)) (node (lf 12013707411) (lf 1548475) (lf 17114587351) (lf 3293463)) (node (lf 12550627475) (lf 963883583311200390) (lf 1925227) (lf 3342701)) (node (lf 15637749927) (lf 6510223439) (lf 141303419347153) (lf 116559507521576))) (node (node (node (lf 13355901063) (lf 131956831289446) (lf 13355901063) (lf 13355901063)) (lf 12550824083) (lf 8255168603) (lf 69827176415294)) (node (lf 10268876947) (lf 17114325179) (lf 15235326117) (lf 3227943)) (node (lf 158331889188880) (lf 876623) (lf 16980517101) (lf 116557896908816)) (node (lf 1532079) (lf 132506252353741) (lf 2056437) (lf 126455917625396))) (node (node (node (lf 84122371432581) (lf 139654620758136) (lf 84122371432581) (lf 84122371432581)) (lf 9076653868811560468630) (lf 1843413) (lf 141304358969569)) (node (lf 47830433718279) (lf 2105533) (lf 468430992672604198) (lf 3326269)) (node (lf 12148088997) (lf 7315497029) (lf 69826438291503) (lf 116558433779736)) (node (lf 15906218125) (lf 14698586323) (lf 2040053) (lf 16644489336)))) (node (node (node (node (lf 1089541) (lf 17046683715) (lf 1089541) (lf 1089541)) (lf 62125695688745) (lf 51682885550102) (lf 9445854497302812360920)) (node (lf 7674638247921714299016) (lf 8254890043) (lf 140202833862875) (lf 3260675)) (node (lf 18143619768329) (lf 5839118407) (lf 8121098345) (lf 3277139)) (node (lf 8486285992611741450374) (lf 14027448519) (lf 62129856716849) (lf 15436374118))) (node (node (node (lf 1543577607) (lf 136353804124246) (lf 1543577607) (lf 1543577607)) (lf 11879653521) (lf 123709622509721) (lf 8389607532)) (node (lf 7748434236364146507923) (lf 1548469) (lf 53332689952801) (lf 3178785)) (node (lf 1548443) (lf 4765294601) (lf 1007723) (lf 3285391)) (node (lf 15637815465) (lf 6510223437) (lf 8892402629997261095088) (lf 11275165736))) (node (node (node (lf 22541666164743) (lf 16107044971) (lf 22541666164743) (lf 22541666164743)) (lf 29140480991253) (lf 2056411) (lf 140204578824383)) (node (lf 117110136283283) (lf 17114325167) (lf 1099008067021586596) (lf 3195179)) (node (lf 417827) (lf 1679555) (lf 132507057627309) (lf 15771762704)) (node (lf 3288703013) (lf 1080987069898670284) (lf 2056439) (lf 136351522422836))) (node (node (lf 756688309476966532) (lf 1499305) (lf 1745101) (lf 17249067233)) (node (lf 118207768879251) (lf 565315) (lf 128108608413863) (lf 3350935)) (node (lf 11611185285) (lf 14027432077) (lf 140203907735783) (lf 10201423896)) (node (lf 4228259887) (lf 8043744303020015894674) (lf 16980549813) (lf 14228676692))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 5704810516) (lf 16712130791)) (node (lf 96216999387271) (lf 1482905) (lf 53332690034775) (lf 17249050849)) (node (lf 12282159251) (lf 1630403) (lf 8781695141208057757862) (lf 3342661)) (node (lf 56627600613383) (lf 15906480269) (lf 132507191861423) (lf 139648178307096))) (node (node (node (lf 4630814725) (lf 14227955796) (lf 4630814725) (lf 4630814725)) (lf 11879702697) (lf 118211661586583) (lf 8523833435)) (node (lf 1543675923) (lf 9224227824150620029082) (lf 15101321423) (lf 3178773)) (node (lf 17593863929864) (lf 56630687948871) (lf 16712016103) (lf 3342687)) (node (lf 468396903785332744) (lf 16040714439) (lf 508967238012370992) (lf 16644333688))) (node (node (node (lf 4765048839) (lf 15772418144) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 136904298930329) (lf 17249050869)) (node (lf 29138736029701) (lf 12685058221) (lf 17248821471) (lf 3178789)) (node (lf 104463940632718) (lf 57179973926980) (lf 1941613) (lf 3219847)) (node (lf 876591) (lf 7584096337) (lf 1007699) (lf 139649252048936))) (node (node (node (lf 2751537157) (lf 16913358972) (lf 2751537157) (lf 2751537157)) (lf 32988905898004) (lf 15101288661) (lf 9445881518900173848766)) (node (lf 117108257235077) (lf 12819292335) (lf 1892455) (lf 3211569)) (node (lf 1859747) (lf 1925327) (lf 1957999) (lf 10200834072)) (node (lf 7315365933) (lf 5839167571) (lf 2056403) (lf 14228570196)))) (node (node (node (node (lf 1597573) (lf 1925315) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 1761367) (lf 17114783959)) (node (lf 927837190414786694) (lf 1384601) (lf 69825498701903) (lf 17248952545)) (node (lf 14429642887) (lf 5704884293) (lf 1908841) (lf 3162443)) (node (lf 127005875314855) (lf 7449747535) (lf 140203773255855) (lf 1490979))) (node (node (node (lf 11074117765) (lf 138552693194836) (lf 11074117765) (lf 11074117765)) (lf 132503030849681) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 3422740499) (lf 1423171021246464044) (lf 17114587355) (lf 3211543)) (node (lf 1269907) (lf 118211393151111) (lf 16712081641) (lf 3342691)) (node (lf 11879653543) (lf 16040714383) (lf 141303419347177) (lf 12215189544))) (node (node (node (lf 11208351879) (lf 139653010145376) (lf 11208351879) (lf 11208351879)) (lf 12148170899) (lf 1117015867454554264) (lf 69827243663455)) (node (lf 10182836929063844724740) (lf 174826577149998) (lf 1859683) (lf 3326245)) (node (lf 122058542596238) (lf 647245) (lf 13429788193594314408012) (lf 98965710602256)) (node (lf 1417379) (lf 132506252353743) (lf 679987) (lf 116560312827956))) (node (node (node (lf 2751668233) (lf 138554572243056) (lf 2751668233) (lf 2751668233)) (lf 12282388647) (lf 2072795) (lf 141304359002337)) (node (lf 14295670933) (lf 1564849) (lf 61029808136231) (lf 3277107)) (node (lf 10773096719422698307588) (lf 1679437) (lf 69826572574799) (lf 12215058456)) (node (lf 11611185293) (lf 5839151123) (lf 1728691) (lf 1491051)))) (node (node (node (node (lf 1335443) (lf 16644595832) (lf 1335443) (lf 1335443)) (lf 8781505959783715618958) (lf 51682885648454) (lf 16577650871)) (node (lf 114908697059465) (lf 1531963) (lf 12913288357932669026382) (lf 3195139)) (node (lf 1253401) (lf 14295801989) (lf 8121032807) (lf 3342667)) (node (lf 127005338427527) (lf 7449862223) (lf 1974385) (lf 14228414548))) (node (node (node (lf 13221798021) (lf 14362173526) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 136903762043093) (lf 9372081034554964132026)) (node (lf 10403111059) (lf 16980091067) (lf 17114587343) (lf 3326231)) (node (lf 14698373275) (lf 1035941177349128326) (lf 893035) (lf 3162479)) (node (lf 11879653541) (lf 7583965263) (lf 141303419314385) (lf 117659019165736))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 6863008549520194945170) (lf 549490837693284378) (lf 69826371108926)) (node (lf 117108257235091) (lf 1564855) (lf 15637979301) (lf 3309863)) (node (lf 158336117121040) (lf 876635) (lf 16175177933) (lf 117657408552976)) (node (lf 1925295) (lf 123709085556881) (lf 2007267) (lf 12080472116))) (node (node (node (lf 92918464454789) (lf 139654889193596) (lf 92918464454789) (lf 92918464454789)) (lf 1499317) (lf 16980385997) (lf 17249067257)) (node (lf 1252013892092182534) (lf 2105521) (lf 495453140528185382) (lf 3211583)) (node (lf 11342749829) (lf 14027432133) (lf 110620845065368920025317422) (lf 117657945423896)) (node (lf 8707709976289488437388) (lf 14295916691) (lf 16712114389) (lf 16912924796)))) (node (node (node (node (lf 1409359877) (lf 17047249022) (lf 1409359877) (lf 1409359877)) (lf 62125695672361) (lf 119311441748167) (lf 2056315)) (node (lf 936845489248256140) (lf 4228341787) (lf 123710025162959) (lf 3293443)) (node (lf 18143619751945) (lf 6912860231) (lf 66528037642281) (lf 3211615)) (node (lf 8486322024707295297670) (lf 14966989007) (lf 62129722499121) (lf 1335403))) (node (node (node (lf 2617319431) (lf 138552827412566) (lf 2617319431) (lf 2617319431)) (lf 16174686377) (lf 136903762043033) (lf 68727664902204)) (node (lf 1220629) (lf 16980091061) (lf 6510329936) (lf 3211553)) (node (lf 1220749) (lf 5436399625) (lf 1941739) (lf 3309935)) (node (lf 15637749897) (lf 7583965261) (lf 9445818464107209818288) (lf 15771959336))) (node (node (node (lf 1677795335) (lf 16108052592) (lf 1677795335) (lf 1677795335)) (lf 33538661720085) (lf 1794203) (lf 9445881521099734106334)) (node (lf 10268876933) (lf 2089151) (lf 1062977070576468132) (lf 3244331)) (node (lf 811043) (lf 1794253) (lf 16980484301) (lf 131951059927056)) (node (lf 4094042157) (lf 1008921229322190992) (lf 2023651) (lf 138550545711156))) (node (node (lf 9731940485) (lf 1499289) (lf 2072789) (lf 141304224751857)) (node (lf 10268893319) (lf 581699) (lf 127008828350631) (lf 3178821)) (node (lf 12148056197) (lf 1679557) (lf 132507192058063) (lf 15771828248)) (node (lf 7449485359) (lf 1744981) (lf 2007253) (lf 14362001475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fca43cc321082d 0x195243dc7ed0a22 0xf9c20c487d8c42 0x7b40f7814090ff) (w 0x18f42e384009103 0x221616e81da9107 0x171c32a42d585aa 0x22260658262910f)) (q (w 0x222e30784b10851 0x1392446c3210839 0x141226fc4df0bae 0x194a272c5e30bda) (w 0x179c32f488f8ad2 0x1ac09248918bc2 0x22562e784189127 0x10b244bc3e70805))) (q (q (w 0x226e08188998c1e 0x227607d80ff0035 0x10ae21585e10861 0x10c61058271033d) (w 0x17863ed85550fbd 0x227e4158555105d 0x228616982db03b5 0x228e33b868110ed)) (q (w 0x1f0a452c7470e21 0x169a453c293051e 0xb7c33148a98a22 0x155426d48ab896a) (w 0x9fc14787ae915b 0x1dbc13e876a915f 0x1e0a459c8af1163 0x229e453876b0522)))) (q (q (q (w 0x194245ac4a30859 0x22e620b88b78b8e 0x22ee14382850ed5 0x3da45ec62b0c95) (w 0x8c40ed48bf8d5e 0x1a8635086b48463 0xd6437087250e29 0xe6445c46b58396)) (q (w 0x1a943714395872a 0xb7c0a743998396 0x226e25a889a8dc7 0x1f3a45cc7430d61) (w 0xdb2070c0e101c6 0x1c82460c46d08fa 0x1ada358c6b10e86 0x205c00d46b78d4a))) (q (q (w 0xf9c20247218f4e 0xb8e17181da902f 0x1952461c4a30855 0x173c20248c58c4e) (w 0x1b8637081ca918f 0x195a464c4a90999 0x12a437148cb8ad2 0x1e64400889c8dc7)) (q (w 0x75412b489d8206 0x58c14882890336 0x233e2a384dc919b 0x1902468c07f0131) (w 0xdec26d48d38c42 0x118c25c48d586ee 0x53c0a383a511af 0x236e31a85f091b3))))) (q (q (q (q (w 0x105a46ec5cf04c5 0x18ac32f48df891a 0x238e3a1869891c3 0xc4a472c0070dbe) (w 0xd6438786950dfe 0x13840f8856491cf 0x238c38948e989b6 0x18fa471c359000e)) (q (w 0x17a433448eb8a8e 0x23be18b88e891db 0x76a478c3e711bd 0x1a8a15dc2bb0596) (w 0x233c31e42cb8d4a 0x17c430f863c8d47 0x233e2a3863c8d4b 0x18da479c2510be1))) (q (q (w 0x109c46685f108ca 0x15c0a6814f016e 0x100c054812c884f 0x23d6310863c8153) (w 0x138247bc3c7097d 0x18b42f848f982d2 0x23ee224861c8c5b 0x130a47ec30d09c1)) (q (w 0x82c0a748ff878e 0x1dba480c19b041a 0xc1c19a49038502 0x241e1e384c4920b) (w 0x16ec1ce855d06d9 0x16e22aec3070b82 0x197a484c5c103d6 0x175430e490b8842)))) (q (q (q (w 0x243633386610842 0x243e2fb84370c39 0x82c13882910335 0x244602b8163121a) (w 0xcd41d282df0ccd 0x140402b83071222 0x66a488c60709fa 0x76a0d7c207035e)) (q (w 0xf1c1a549138c66 0x245e03789158a42 0x246e3d789198636 0xcd41ce85c10fe5) (w 0xa040cd82071236 0x247602b8163060e 0x247248fc5210351 0x247614884fd0a02))) (q (q (w 0x754106820b084d 0xa4414084278336 0x247448784211052 0x15c0b186070c3a) (w 0x17d431c84ff09fa 0x1a48ec9111206 0x1a8a34cc69b0d32 0x24860b4869b8bea)) (q (w 0x136a491c2810ff1 0x249e18689258bea 0x100a494c9111245 0x32c495c2650b9e) (w 0x248448e8903125b 0x24a431084ff09fa 0x24be0a984c49243 0x6c31b84650179)))))) (q (q (q (q (q (w 0x9a4135817f0be2 0x542134c1d703aa 0x23342f8863708ca 0x82c13481810016) (w 0x7340ea81d7041a 0x17d431c81630336 0x1384186840684d7 0x74431b44658bea)) (q (w 0x17c43ec818106be 0xdc137827b0632 0x151c26e84db04d6 0x18e40b186210c7a) (w 0x151c186888284d7 0x66c13484dd09c2 0x58c13587e104f6 0x52a134c3ff0c72))) (q (q (w 0x108c134426b8262 0x1874224841f0842 0x13fc25d8607060e 0x2474148892107fe) (w 0x17d402b84fd1222 0x107e034812484d3 0x16f2466c3f911b5 0xdd431e48db8a8e)) (q (w 0x1a5439885509223 0x76a48ec3590e1e 0x23940e54921831a 0x24c60b4892a91cb) (w 0x1a6e31080cb0d36 0x1eb2499c06f0695 0x1a2c14887db122e 0x13fc27e831b0d36)))) (q (q (q (w 0x66a49ac2691206 0x17c431b81d504f6 0xc641fd824f06be 0x249426e80370036) (w 0x17d402b8163060e 0x24e631088ce926f 0x5d418c8361126d 0x24e449284dd006e)) (q (w 0x181c183864d126a 0x18e41ff84ff09fa 0xf1c49749358bea 0xd8433b89369277) (w 0x137401b81750632 0x24de2fa8307124a 0x6c1fd824f0d49 0x15c0b1830702fe))) (q (q (w 0x1592352c5470bea 0x9ec0cd81cd0d16 0xa2c35284e10702 0x15c0b189370a7e) (w 0x23f2145c5f50c72 0x9542f846a582d2 0x24c423248fd8c66 0xa2c33b87e10196)) (q (w 0x13fc27e8607126a 0xa2e13483ff1206 0x72a232c3c7068d 0x171c31e46df8dbe) (w 0x1bc1a449318806 0x1c4e3898358926b 0xace16382b303b5 0x24de20085c70c81))))) (q (q (q (q (w 0x17cc315890b0c39 0x24f62b184dc9217 0x18cc0d6836d03b6 0x9c432f819b0c62) (w 0x187448684210416 0x17d402b8163060e 0x181c43388771146 0xcb427f850109fa)) (q (w 0x228c4858922835b 0x140427e8607035a 0x9c60658264835b 0x7da05dc0bb04ad) (w 0x1ac3a648a38102 0xa04480490b80de 0x1a0430e84210846 0x13f402b81630c0e))) (q (q (w 0x1012480c2910be6 0x172432a490d861a 0x1a543498006927f 0x108414884268d27) (w 0x181c14085f50c3a 0x13fc27e805702c6 0x1a2c43381ad0c9a 0x4bc0a541ad90de)) (q (w 0xa4448b87c4884f 0xa2c48081ad0636 0xa043fb41ad9206 0x1a5648684e08517) (w 0x1072480c2d90cc1 0x32c44b490d81e2 0x244e2a289129283 0x9ee33b827b0fc1)))) (q (q (q (w 0x9ec4a1c6770ff1 0x25041f3831b11be 0x19dc34d884084f7 0x9a413d84ff09fa) (w 0x1f4234dc903035a 0x9a413d869b0512 0x9ee48181ad0516 0x1bdc167469b8d02)) (q (w 0x251e12882a6928b 0x6ba4a4c62b0cc1 0xa043f441af82c6 0x17cc34d88fa9297) (w 0x181c1ff81ad04f6 0x49a0d6c4fd0976 0xe7419a427b818e 0x246c3f983070b82))) (q (q (w 0xcd62f9861d086e 0x245c415889f0b75 0xa040d783350f6a 0x15c303831b0522) (w 0x6b4481850109fa 0x138219ac6810c72 0x1a2c3f9469b862e 0x246e14087e6913f)) (q (w 0x20aa4a6c2eb0cd1 0x9a448189190d16 0x253e0d68335105e 0x6b44a782910f69) (w 0x66c0eb88c0835b 0x15c0b183070522 0x2412460c1ad065a 0x2ec2f8494f80ae))))))) (q (q (q (q (q (q (w 0xe940a881310c6e 0xb344a783650752 0x107443e83e501e2 0x1fc43f4848d11be) (w 0xc6c32688c10fee 0xcd427f81630c0e 0x2ee0d685f70512 0x19020a8c081013d)) (q (w 0x250a0d6c2630b92 0x27a05dc2810176 0xf2426144ff8476 0x1edc24687c68c6f) (w 0xfdc12985f09183 0x36c09780bc9287 0x254e172866892a3 0xcd405d82690515))) (q (q (w 0x1d404d40bb8526 0xcd61f9842c84d3 0x25562a582ad0c7d 0x22961ac88a50e3d) (w 0x1fc13449578932 0x254e319895284d3 0x5224acc20d011d 0x1bc48f495b825e)) (q (w 0x257603781a8923f 0x24a405d868d109d 0x25861e585a892bf 0x24a6494867712bd) (w 0x10324afc06f0245 0xdec2dd496387e6 0xcb422449658b82 0x25a62e584f092cf)))) (q (q (q (w 0xf2c1a5496b8836 0x25be2b4865092db 0x10a24b8c58b03b5 0x126c2144973893e) (w 0xfec217497587f2 0x198a4bbc6170216 0x25e630b82d90942 0x25ee15f88670565)) (q (w 0xad615a82c103b5 0x138a4bec4a90cc5 0x1d1c380497f861a 0x26061d385928e03) (w 0x260e2b985750d69 0x14124c2c5cb09e9 0x1714278498789a6 0xce619c84009313))) (q (q (w 0x13324c5c6210ca1 0x128c266498d879e 0xf3c24f84cc931f 0x135e26b840c9323) (w 0xd324c9c31b0a19 0x4c415349958796 0xcd621a8334854f 0x192a4bcc67d12f1)) (q (w 0xc8441d49978aaa 0x3a6074840c9333 0x14ca4cdc5691315 0xb2c003499d8a1a) (w 0x149430985088597 0x1b41a6499f89a6 0x268e190841a9343 0x53a4d2c32109ed))))) (q (q (q (q (w 0xba417149a78112 0xba62b485a285c7 0x19824d4c20d029d 0x13c04c49ab9226) (w 0x17e4325404b8096 0x26be2698502935b 0x194a4d8c02d0819 0x161448949b38c42)) (q (w 0x22144dac6670cc6 0x2216306857d12a6 0x198a4dbc5e509c5 0x26e648981db05ca) (w 0x199633285dd0ccd 0x95a333c04f12b1 0x15042ca425782ca 0x16462a085908b2b))) (q (q (w 0xff219bc307066d 0xc1418c43fd8612 0x66e0b1819a8633 0x6720cfc163033d) (w 0x15042c9419d82c6 0x159629f85648b27 0x10c20c0c1610301 0x1824487443182c6)) (q (w 0x25662a08980921f 0x154a2a7c5370a9d 0x14dc2a845538a6e 0x6260ad81888aa3) (w 0x92a0c5c15b0315 0xc041f8415d82ba 0xc4e17e83128497 0x15e2195c2ff0655)))) (q (q (q (w 0x14e42bd43f18a72 0x15de29c85768af3 0x5ba268c53b09a1 0x5640b8416f82b2) (w 0x15ee2ff869a82e3 0x1572074c60301d1 0x124c1ca455d83a6 0x1a6e2ff88ee872b)) (q (w 0x1a477c5391305 0x1a5c003469f8d3e 0x1e34e80068d2f 0x72a34ec6db0395) (w 0x1bbc0ae41cb8dba 0x1b6e387835882bb 0xd6236ec71106b1 0x1c5c1ac46ef8e2a))) (q (q (w 0x1c3e38e824a86b3 0x1342125c71b0495 0x1cbc26847118e56 0x1c5e39684d08e2b) (w 0x1ab2268c72909a1 0x1d1436846ad8e8a 0x1c263a287088da3 0x1a7238dc7450e6d)) (q (w 0x1d1436d469d8e8a 0x92e3a2824a8db7 0x1b22268c74509a1 0x1d1c34b46c98e8e) (w 0x72e3a381ca8d2f 0x1aa236ec7470db9 0x1d0c36546a98e86 0x1b563a186d48d97)))))) (q (q (q (q (q (w 0x1c2a381c7430e05 0x1d0c388470b8e86 0x1e39e80068e23 0x1b0a35dc7250d75) (w 0x1c9438246c38e4a 0x1c7639287228e0b 0x1bba34fc7250d3d 0x1bf437d46ef8e4a)) (q (w 0x1b3e37e86ce8df7 0x1bd236cc6fd0db1 0x1bf436246f58dfa 0x1bb637e86ec8d8b) (w 0x6a37ec80f0035 0xc2400d436386c6 0xc16182801a8613 0x6a391c80d0035))) (q (q (w 0xc1c00d42fb85f6 0xc2e185801a860f 0x6a1aec35d0035 0x1ecc00d436986d2) (w 0x1ca63fe801a8e4b 0x6a395c81b0035 0x204c00d472d903e 0x1cde400801a8e5f)) (q (w 0x6a39ec7e50035 0x1dcc00d47439012 0x1d1e402801a8e8b 0x6a3b9c7cd0035) (w 0x641b6401b8ea6 0x1d4e3ca836c8033 0xdb2007c00f06d9 0x1e843a94015802a)))) (q (q (q (w 0x1bf63d086fc86db 0xbea391c79f0e45 0x59c18542fb8f26 0x1c560af87148617) (w 0x134238bc15f0e2d 0x57c38844d182be 0x1c463c5872482bf 0x1caa392c7970e51)) (q (w 0x1eac39647298f52 0x1cb63d1872e8e57 0x1cf2397c7990e6d 0x1e743a147378f22) (w 0x1d0e3b487448e7b 0x1dca3a2c79b0e8d 0x1d2c00d47478f1a 0x92412388e48037))) (q (q (w 0x99c131816d0e97 0x5400c87208ea7 0x14223b9c863001e 0x1e560c787938c2a) (w 0x1a623cfc3210fa9 0x106420e83ef0646 0x1f6c2b487d48f43 0x1f3628e89608f67)) (q (w 0x8843f2c0690355 0x20062b386528ffb 0x20161f583e911c5 0x98a404c3c70699) (w 0x61c472480d918e 0x18ac331480f830a 0x8dc11581da9027 0x206e24488c48457))))) (q (q (q (q (w 0x207e1dd83c306b1 0x168a126c24d054d 0x2f2462c5370a72 0x4bc12783fb0212) (w 0x1c359424f81b2 0x1ccc2a946b381f2 0x9dc3fa48c78dde 0x2396307881291c7)) (q (w 0x258616b82df0ff1 0x19c425a82df11c9 0x1aae00386aa9303 0x260e25984ad0ee5) (w 0x21ac00780150e55 0x26f633888129377 0xbe24dfc5470b41 0x15a427849c185be))) (q (q (w 0x271604080989387 0x1bc09249c7810a 0x272e2b485a09393 0x14dc29e863f10c9) (w 0x273e37882ae939b 0x18f429e829d0d3a 0xb3417c49d18c8a 0x275629e863c93a7)) (q (w 0x19024ebc4b30855 0x7fc32949d98c4a 0xbf420049db83fa 0x7fc32b49dd8602) (w 0x19c445e49df83fa 0x278e45082f893c3 0x1b924f2c67b1381 0x1c624f3c2250d3a)))) (q (q (q (w 0xbac40947198db6 0x275629b89d493d3 0x5660ad8159034d 0x1baa0adc1df0c89) (w 0x1aac06946eb8e0a 0x27ae1f288988d57 0x13c24f6c04509e9 0x10c4f649ef872e)) (q (w 0x1eac43589e293db 0x27c62be85c093c7 0x27ce3fb86850fe5 0x19424fac2cf0ca5) (w 0x21c24fbc53d0a72 0x21da4fcc6710d0a 0x27e64fc886f0cf6 0xd2a4fdc57d0cc9))) (q (q (w 0x29c35549fd876a 0x27fe01b83048d57 0xd32500c06f024d 0x7840ad4a038792) (w 0xafc3d4897a82b7 0x2816166865492f7 0x10aa4ffc16113fd 0x12142154a0781e2)) (q (w 0x1cec2bb4a098636 0x1d9412188709417 0x283e3148652941b 0x284604583d3013d) (w 0xb7c4da823905f1 0x79c48e4a138cf6 0x285e3a08576942b 0x141250cc6230c81)))))))) (q (q (q (q (q (q (q (w 0x1cba50dc581032a 0x20e400c800f002a 0x287e15488d2943b 0x69a510c3f30865) (w 0xb544da4a238306 0xb544d54a258cf6 0x26ae33d8239045a 0xbe2511c1691445)) (q (w 0xc6c2154a278486 0x28ae03f809e9453 0x27fa516c62f0c95 0xbb44da49ff802a) (w 0x123c24486ee945f 0x123c24487129463 0x21ac00c89ba9467 0x28d625a88309377))) (q (q (w 0xf7251bc66b1179 0xf142624a39873a 0x8e411681da878b 0x28f618d84329477) (w 0xccc2174a3f81e2 0x290e25984289483 0x1424281820f0335 0x37606e840c948b)) (q (w 0x2384109c2130b21 0xe1451b48e591ca 0x291e1fd8308946f 0x8be1178089013d) (w 0x1872524c3891439 0x280a525c6050ce6 0xc7c4f74a4d80d6 0x293e25a866893df)))) (q (q (q (w 0x13c2528c7050e65 0x10a2529c38f0716 0x24a42824a558956 0x181432689298a06) (w 0x29661d3833694af 0x103252dc1530c6d 0x15f44d54a5d8bee 0x13419b49ab8c1a)) (q (w 0x10f408188b494bf 0x29862ff840c916b 0x12fa531c6711291 0xe9419b4a65890a) (w 0x13c2533c42f085a 0x1eea534c56b063e 0x177c2704a6b8a2e 0x261443c4a6d8ba6))) (q (q (w 0x15640bd84dc930b 0x29c628e87c094df 0x2ee28180bb0a09 0x2492539c4d309b9) (w 0x26253ac52709a6 0x81e0cd8089040e 0x29de083810d0e21 0x1c4253cc3f3085d)) (q (w 0x8642d14a7b81b2 0x29fe065840294fb 0x1e8407980f50595 0xe6a540c71306b2) (w 0x15bc18e8395872a 0x2a0e36587128737 0x25b2542c6770cc5 0x44c53c4a8780d6))))) (q (q (q (q (w 0x29ee0758a7a9513 0x100a545c4870981 0x32c2024a8d88a6 0x1992547c2fd0602) (w 0x8540a74a918b0a 0x14742324a938cca 0x197a232c2fd05fe 0x226a54ac60d0afa)) (q (w 0x106a44dc3f30872 0x199254bc30105fe 0x2a6e2c18a99894a 0xbfc54ec5230691) (w 0x184c2174a9f85fa 0x2a8e0f881809543 0x2a7a552c5890a19 0x12a43324aa780de))) (q (q (w 0x160c25b86649553 0x2ab6161864a9557 0x2abe2b085f90c56 0x2ac621683a5085d) (w 0x2ace30484370859 0x13c255ac37f0819 0x149c30e4ab78ace 0x10a402a842c9573)) (q (w 0x43c197842a9577 0x2afe28984f0957b 0x18241f984371575 0x10ec344861c9583) (w 0x14c2174ac38c12 0x181c2fa8ab8958b 0x2b1e2b181809573 0x84e32f82130cc5)))) (q (q (q (w 0xcbc2194ac98c0a 0x2a9e55387709597 0x2b362ee85e71575 0x28b2567c5691365) (w 0x7d42b24a2d8aaa 0x2b4626984e083eb 0x2b4e17e82ff0691 0x19924cbc5f9132d)) (q (w 0x2aea56ac39f0742 0xbfc55f4ad787f2 0x28a55fc5690606 0x2b6e1ec8ad98106) (w 0x10b256ec67b0cc5 0x10b256fc3f9095a 0xbac13a4ae187f2 0x22b62fc88ac95c7))) (q (q (w 0x270e18182ff1385 0xfc2572c61704e9 0x18444a64ae78406 0x2ba613f87e2929b) (w 0x13c20f7c1ef0301 0x18445714aeb8a2e 0x2a9e5748aa695c7 0x60c2b388ed15c5)) (q (w 0x1c92576c4f509e2 0x20a400a800f0032 0x936172824c95df 0x10ac2168333148d) (w 0x89c1184a478c26 0x8c61f3841a844f 0x2412578c60d0a05 0x2bce28285070c26)))))) (q (q (q (q (q (w 0x602479c61511e5 0x80c0c44af5806e 0x1e5257bc4f109ea 0x152431e4af989a6) (w 0xd2c08e84c295f7 0x29a62898a6895fb 0x2bfe06280cd0595 0x3c00a80190e85)) (q (w 0x147442a4b018efe 0x1d2c1314b038a2e 0x183c1fc8a548e97 0x2c1606b840c94ab) (w 0x10ca583c2ad0c81 0x23e047832d075a 0x2be2584c56309c5 0xb143254af98a52))) (q (q (w 0x1642585c5d70bca 0x562586c215075e 0xc3426f415980de 0x261e0ca8986961f) (w 0x49a45bc8b70831 0x86417c4b1180d2 0x15f430689489627 0x8541d78592962b)) (q (w 0xdd41a34b17829e 0x159c24286649633 0x2c761c083189637 0x2c7e33485e70865) (w 0x1942590c48512dd 0x2bca591c621091a 0x2412579c507073a 0x1e3a592c505074e)))) (q (q (q (w 0x2c943ca4b2784fe 0x1e9429181588f2b 0x1d9c13e82810f12 0x137a0acc78f164e) (w 0x19b44cb476782ee 0x1e3e19089168f13 0x261a3d2c10d029d 0xb6453149878c2a)) (q (w 0x1c0c5194b258c22 0x170c1d08594964f 0xdc18c4b298b76 0x137426d84811657) (w 0x2cb64cb85e50bf2 0x1dc2597c3850ac9 0xc0c38b477195d2 0x57e181815e8e2f))) (q (q (w 0x134238ac3030e29 0xe1c0fa44d18606 0xe1e1f98ab283eb 0x2aba547ca8f0ee1) (w 0x19b458a4aaf8ce2 0x279612189e49567 0x2a1205dc6070175 0x17e45164a858c0a)) (q (w 0x2a2630b8a88945b 0x2392463c537118d 0x184c04748e58c1e 0xe6e249839a811f) (w 0xf861f1835b07c1 0xf8e28385df0a15 0x27fa1cdc3b70735 0x148c53545078032))))) (q (q (q (q (w 0x61c02e81a68a17 0x19fc2aa8b2c93ff 0x29ae1bf8b2a8cff 0xc841f780f30835) (w 0x27a630889e895d3 0x13da58ac32109e1 0xc8c2b4841b0086 0xd6437782cb0e2e)) (q (w 0x2cb60ac85cb0736 0x622598c5cb0805 0x3f43954b33807e 0x1c7c24b4b35820a) (w 0xfe42194b378dba 0x24442004b398c1e 0x1a4c35380ce9677 0x7740b84b3d82b2))) (q (q (w 0x196c32c85f0967f 0x196e2c586688cb3 0x1834286854112e1 0x102459784da92e3) (w 0x3c00c801a965f 0x23825a0c75d002a 0xc444024b438cd6 0x5642a48403080e)) (q (w 0x183c2508432968b 0x2d2622984be968f 0x2d2e0fd82030b4d 0x231a5a6c2df12f9) (w 0x2d3e2d085a703c2 0x10aa387c4530e1d 0x10aa5a8c05300ae 0x291a024c049009a)))) (q (q (q (w 0x5c00584a30212 0x189c248865096a7 0x124424986b496ab 0x91c4444b5782b2) (w 0xf5c1e8800e9113 0x2d6e33789e896b3 0x1d4a477c15911dd 0x564407475382b2)) (q (w 0x1a4e0ac8692901f 0x1a5a003c159000d 0x564402469782b2 0xb2e0ac82ca900b) (w 0x1a7a34cc1590d31 0x564370469f82b2 0xe660ac83988dc3 0x1a7236fc1590dbd))) (q (q (w 0x5640e5469d82b2 0x1e860ac87a08397 0x1aca4e8c15913a1 0x56435a46b382b2) (w 0x279e0ac89e68d6b 0x2a02355c1590d55 0x5643a54a8182b2 0x5660ac8afe8e97)) (q (w 0x134c0c785290a09 0x5bc34f86cc95ff 0x1b7c36a818896bb 0x2d0e3028b428313) (w 0x216a5afc3c70b4d 0x1d125b0c6050c0e 0x211c00c800f002a 0x2d96165835896c7))))))) (q (q (q (q (q (q (w 0x248253ec54714f9 0x8c5ae492182c6 0xbe25aec26104c6 0x16820f5c1f303d6) (w 0x7ce2b78651071a 0x2d9e249831d082d 0xc8419181590e29 0x22fe34b88be96d3)) (q (w 0x184c0c883330a11 0x2db60538b3c96d7 0x2dbe24584870e25 0x264a5b8c30f16c9) (w 0x8fc3df49938306 0x15144d64b7390be 0x2cac26e49ad8a7e 0x150c29f836109b6))) (q (q (w 0x148c28e8b7296eb 0x2de630a8afe96ef 0x14125bdc48d10f9 0x15c2814b7d8a4a) (w 0x2dfe2a185410a0a 0x6aa5c0c15f0e25 0x17f43254b8380da 0x2dca5c2c53f0a8a)) (q (w 0x2bd25b9c5110a32 0x14bc49284dd0512 0x150c29f81d30bea 0xd340b4897e970f) (w 0x25fe2a1853f0356 0x1f625c4c06d0792 0x9dc2028b010196 0x61c3f8880504fe)))) (q (q (q (w 0x25fc1dc83c10352 0xc3418c806d003a 0x2d043df880b0a6a 0x20a41b0836b06ce) (w 0x138c0b48b828773 0x150c29f83b90783 0xdac1b38b410f7e 0x8641e043b986c2)) (q (w 0x90c5a085430a7e 0xf061b0836b06ce 0x10d454489770df9 0xc6c19087f1143a) (w 0xdac1b383610692 0x2e2418b884700da 0x8641dc83c1061a 0xd9c1218b410f7e))) (q (q (w 0x218c5b9836106d6 0x32c09143b9970e 0x2c0437ec0f10783 0x60c3f8827f04ea) (w 0xd9c1b0806d0352 0x17fc3ec882906d6 0xee42e985db0c02 0x2d045c3886316e6)) (q (w 0xd9c1b082190486 0xee63df82ef06d6 0x2aa24bbc2c51359 0x6144d24b738a82) (w 0x1454405853516ae 0x2e0e2b486210ca2 0x61c3ec825f1689 0x1bc48f86010356))))) (q (q (q (q (w 0x10f42998b0116ea 0x190414c8b83143a 0xecc242838d099a 0x169c32885490a96) (w 0x15a43108acf05d2 0xd9c1b08b7310d6 0x139c405853506d6 0x20a43df885f0a2a)) (q (w 0x14542b48b5e968b 0x2e0e1f3887896eb 0x199430784851072 0x2d8c5ba886b0cc2) (w 0xbcc4d68867168a 0x15042a282191052 0xbbc1b5836706c2 0xbdc3df83b910be))) (q (q (w 0x2d1630887f0935b 0x2e1e2a085450cc2 0xecc2668533165d 0x74c32885a7090a) (w 0x188442f85ff0a86 0x2dd45b14b2f90ce 0x21ac2b48977165e 0xd8410c89ad170e)) (q (w 0x139c177836b06ce 0x1efc1dc885f0a2a 0x152c35a43b985ee 0x2cbe14087f0935b) (w 0x181433043b98772 0xaac3704b758cee 0x15a41e588a89713 0x19842e984dc9717)))) (q (q (q (w 0xa444318b8b10d6 0x86417b81bd036e 0x150c29f85410a8a 0xd9c11e8b4105de) (w 0x8fc42f836106d6 0x19c45c241b78772 0x6f60eb886712f6 0xd1a0ebc60f149d)) (q (w 0x185c2f843b98642 0x25ee2a1854507e6 0x214a0d7c281035d 0x6ba527c1b70a4e) (w 0x1504527850516fe 0x6dc42986070a86 0x293e3068660835f 0x1efc035823d0eb9))) (q (q (w 0x218c5bb89330696 0x25743df4b7f835e 0xd240b48b0e970b 0x8f43df806f0356) (w 0x16e442f83cb0eba 0x14fc10c8b7f0766 0x218c5bb831b0a82 0x18543f841af835e)) (q (w 0x214c2a181af0a06 0xdac5808541036e 0x2e120d7c36106ce 0x143c10c81830362) (w 0x1d7629288528363 0x24324bfc06f12fd 0x20a2486c2750636 0x17fc13a87d90dfa)))))) (q (q (q (q (q (w 0xc3427185db0c02 0x1bc0d5834902d2 0x143418d853f0432 0x214c30a85430362) (w 0x143c2a082ef036e 0xd9c1b58b010f7e 0x2c3e3f881af06c2 0x2d0442f83cb16fd)) (q (w 0xc6c587823d047e 0x2c040d781b10a1a 0x15041b0836706d6 0x214c3f886150a86) (w 0xc620d7c2f7036e 0x2bd426d4035806a 0x14fc0e981b189ba 0xfbc2e841b78a86))) (q (q (w 0x57e0af85d086cf 0x6be0d7827f0fe1 0x1f62531c60d14c5 0x1440a74b0f84ee) (w 0x2dde44388789683 0x1c325bfc1110855 0xc844c2470d8596 0x2e16311863c930b)) (q (w 0x4a25c5c06f0355 0x22fa52fc42f14be 0x15c5624b8d818a 0x2e3e1cc8740958b) (w 0x1ad25c8c16904c1 0x188431f4b938ada 0x144c57e841c972b 0x1b5a5cbc3c70642)))) (q (q (q (w 0x2e6e57b8b998d3e 0x2e7643c85cb1629 0x1ad25cfc4851315 0x123425f4ba18532) (w 0x1ad25d2c3c71747 0xaa40d64ba78c46 0x2eae02883369753 0x15042a286111201)) (q (w 0x19ec16f8b869203 0x287e50f82f8970f 0x25dc4338bad85ae 0x217c5c3886b0fe2) (w 0xaa41314baf835e 0x17fc2414bb185f2 0xd8413e836b036e 0x217c34786850fe2))) (q (q (w 0x203a0dbc7f104ee 0x7406082ab055a 0x6040d3826504c2 0x202c29a81d302d2) (w 0x2d920e9c7d90f7e 0x17fc4bd43618182 0xdac53f882886d7 0x100a1b5c2450b9e)) (q (w 0x32c1878311100a 0x74c27185ff1052 0xc7c186883906d6 0x24cc1a683250642) (w 0x202c2a1853f0a6a 0x74e3ec87bf00de 0x1a7451885750ca1 0x18f42a887310e66))))) (q (q (q (q (w 0x202c29a82ab055a 0x74c1de88d30c42 0x21ac34288670fb2 0x217c3478847170e) (w 0x217c298850f0fe2 0xdae123826083a7 0x217c0db81d30eb9 0x6dc13b87f0836f)) (q (w 0x123c2b98650836f 0x1dfc0db8bae83a7 0x1aae01286aa836f 0x1d7616587070625) (w 0xf3242fc69d0e61 0x41c4a843cd8e32 0x131238cc3f704a6 0x1a1c4bb4951877a))) (q (q (w 0x1ad414c89b292ef 0x2c3e58787f092f7 0x17fc4bf4b879112 0x1b843618156975f) (w 0x1ad415588889767 0x18043ec80cb151a 0x15c42b7882912fe 0x169c5d7854b0a92)) (q (w 0x1dfc40585350b52 0x2cbc43181b70a3e 0x25dc46988668fb3 0x25125dbc847176b) (w 0x2ee614c89458396 0xfa435d80a908ad 0x2ed414c86b50dc2 0x21f440585350a96)))) (q (q (q (w 0x1884328856f0ae2 0x15240db897710ce 0x25dc43386210c7a 0x32c15740a9836e) (w 0x1ad434e8a8d0de2 0x2c3a157c80b0a6a 0x15c45db82af0556 0x219c2d485a70a96)) (q (w 0x1dfc0db851f12ee 0x211c0548b2f10c6 0x2ed6100891e8d77 0x26cc5db8299055e) (w 0x25dc433854b0b32 0x18f43bf81b7108e 0x25dc43386210d76 0x169a157c8470152))) (q (q (w 0xaba35dc38d0ade 0x188405486bb15f6 0x147c423897710ce 0x2a60db8b2f10c6) (w 0x147c3bf8599175d 0xabe5978863036e 0xa645da85351289 0x152c15789b311a6)) (q (w 0x2a4414897710ce 0x6dc3df877f108e 0x25dc43386210c7a 0x2ee45db40a9908e) (w 0x26cc10f821d0a6a 0x25dc43380a90b36 0x2a63df81b7108e 0x18f2157c06f0699))))))))) (q (q (q (q (q (q (q (q (w 0x25dc43386210152 0x23dc0db40a9908e 0x1aec25e897e8d77 0x6dc28f877f0bf2) (w 0x6a24bbcb2f10c6 0x25dc483497f8402 0x2a24bbc867036e 0x32c5874bb5897e)) (q (w 0x123c5a78375080e 0x166c2cf8bb50912 0x1dfc054880b12ee 0x218c0db87bf0a3e) (w 0x11fc4334977965e 0x16a24bbc9771052 0x2cbc431851f078e 0x18a435a4b0f836e))) (q (q (w 0xeec2ce86510c4e 0x12fc40585350786 0x6dc587821f043a 0x143451184e2976b) (w 0x24cc157831b061a 0x15a4429861300de 0x150c29f85410b42 0x218c0db851f0efe)) (q (w 0xa645c3453f965e 0xf0c2ce86b5141e 0x123441c85f90a7e 0x87c5da8489091e) (w 0x202c29a8b0f043a 0x150e43381b70efe 0x12341e3853f1071 0x150c41485fb176a)))) (q (q (q (w 0x1efc054886712ee 0x274c4d9453f836e 0x1a440d787d90b32 0x165c25d864d0c72) (w 0x6dc35d88d30552 0x166c4bd41af965e 0x122424781af043a 0x202c29a88d30d76)) (q (w 0x18f40db85490a96 0x1efc054853f0c42 0x19f416f8b728153 0x6be42380a910d6) (w 0x225a29fc67d0cc9 0x20e22a1c87f0232 0x1514260854303ae 0xf1c5d741d78a82))) (q (q (w 0xa520ebc1d71052 0x219c0de86711202 0x6f659780a910d6 0x6bc3f882d903ad) (w 0x1efc28f80a910d6 0x1dfc0db8b2f10c6 0x3cc07a82ca83af 0xb7c5a286688a87)) (q (w 0x150624285410a8a 0x75e054886b03ae 0x6ba2a2c2990c7d 0x18945d346bb897e) (w 0xf0c1dd859f0c7a 0x6bc40585350d76 0x75c0de821f043a 0x18fa0d7c1b70f7e))))) (q (q (q (q (w 0x21aa0dbc6250556 0x2a605481af0a82 0x2a6054827d0fe1 0x1ad20d7c5710dbd) (w 0x7842d041bd83be 0xc8c34c41d78b4e 0x185c08883348777 0x15a44c4888e866b)) (q (w 0x14d61f38b3a8787 0x2a22a0c3cb1695 0x13da054c7f104fe 0x171427946bb8306) (w 0x1efe2b4896f0eff 0x1f6634e86f10561 0xd623f8c5d30a19 0xb1417c480b890e))) (q (q (w 0x80410284f29053 0x211e01683189073 0x1a62429c1e70b51 0x3d40914863819a) (w 0x11c0d4486780ba 0xe5c1c685a690d7 0x25de0228b6c9203 0x204a4bdc4a916b5)) (q (w 0x5742e8466f8cde 0x262a0aec53d0392 0x124c20b8a238726 0x106c02e886a961f) (w 0x2aca435c5430596 0x14ec0ae4b2f85d6 0x2d1613b87f682bb 0x62a5adc2770ff1)))) (q (q (q (w 0x2db60d381ab03f6 0x9dc5b9c47b0fd5 0x11c0d34b87890e 0x3d402e841b174f) (w 0x2ed62bc85a0975f 0x25843fc86710cc5 0x17a423d87eb091a 0x9dc164826d0bc6)) (q (w 0x62a164c4850bfa 0x2cfc0b881a90386 0x9dc3f54bb796da 0xaf417c8b5b0cfa) (w 0xc845db4b5b92c2 0x1a5c34f86d30d9a 0xbfc44b80c90236 0x21fc20b80f301ea))) (q (q (w 0x2eee12c8bb987ce 0x574499838d06b1 0x3cc17e8543000e 0x168442e4bbd882a) (w 0x7940f18642977f 0x2d6c10c81ab02e2 0x11542488b87168a 0xf9c5b78401177a)) (q (w 0x2c4a321c0f504b2 0x5ec34381ab1142 0xb243f5816102d2 0x2a415e8b4504ee) (w 0x23d41ba84008593 0xd3c1f384970592 0xdc426242c986a2 0x190c1648b5b8802)))))) (q (q (q (q (q (w 0x1a6438f86cd02ba 0xf9c34b869f000e 0x32405f8bbb04b2 0x46c08c80f50186) (w 0x225c08d8a9f112e 0xb2c59f8bae82bb 0x2eda164c6cf10d6 0x1a5c34f86d30d9a)) (q (w 0x106c03783210646 0x96406480c3152e 0x2cfc0d4464387ce 0x56c4e8486b834e) (w 0x190a4e8c5a9043a 0x48a0aec89702ba 0x51a321c41b067a 0x9dc3d74a9f8262))) (q (q (w 0xf9c3218404967f 0x5760ae8b3e8c87 0x1d1a59fcb5b06b1 0x11ec3ef4b5b8032) (w 0xb3a5d7c7d3170f 0x262c43e8299040a 0x2d342f48ae29777 0x262c3f0867d0c22)) (q (w 0x21ac5db818309de 0x46c3e487d3175e 0x1b4c36688970196 0x3cc07886970d3e) (w 0x105c17f887f01ea 0xc442024baf87ce 0xf9c5d78bb78192 0xb044da4baf82ba)))) (q (q (q (w 0x14d41ac4a139426 0x2ef624884930c42 0x2f061c8838d1265 0x2b54007801516b5) (w 0x19f422584cd06f2 0xffc22884910fc2 0x2a43e98485081e 0x1f2c5e0835896b7)) (q (w 0xd3c24b4bc18fae 0x1c9c08b8b5b1782 0x1f7c5de87e105be 0x1f5c3e982c908f6) (w 0x225c06580c30f96 0x2ebc30c815d07ce 0x125c1f38bb6892f 0xf9c53f8bb8892f))) (q (q (w 0x19c44f4829496b7 0x54c4f2874e975f 0x191426287db0552 0xdd45d787df13a2) (w 0xb241ac840106e2 0x1f8444b80c90186 0x12141f387cb0fae 0x2d6c243848d0916)) (q (w 0x125c0ae8619022e 0x1eb2164c3e714fe 0xf9c0ae82c914fe 0x162c176894882bb) (w 0x1b3c38a42c98c1a 0xc4418e8b64892f 0x279613f87c893a3 0xa742e84b5b850e))))) (q (q (q (q (w 0x2ede0cc8508975f 0x2ee629e853b0ba1 0x2db2143c2870edd 0x9dc1434bbd8da6) (w 0x14dc47a8864850f 0x105c01289769783 0x1dc41f3887f0802 0xd624bbc89702ba)) (q (w 0x7840d54bc38c4e 0x105c0228b8c978b 0x2e36066887f07ce 0x1fca4f2c9e50ed9) (w 0xc845b64bc784fe 0x2e3444b433d867a 0x9fc3f54b8d8ee2 0x1e1413f87f69793))) (q (q (w 0x5745c689769797 0x18a414c865492ef 0x2d165a287de971b 0x8740d482030b49) (w 0x15f42698af08b4b 0xc845c04bcd8a4a 0x9fc3fc4bcf863a 0x17425e9c78717a3)) (q (w 0x9fc3f74bd58e2e 0x2f66308827497af 0x252630882d91291 0x2f6e10f821d0dbd) (w 0x265c27181670575 0x2f7605485f90aaa 0x1db21b5c2ab06d5 0x1b640c54bdf84fe)))) (q (q (q (w 0x2f8618e832106b2 0x18f25f1c3750c89 0x13c0ce4be58b92 0x16142be8bd917cf) (w 0x184433186650bd2 0x2fae23d884497d3 0x2746187832313a1 0xecc2df858517b9)) (q (w 0x69c1a5821902d2 0x22fc021803d0352 0x15543158771082a 0x27445e6885097bb) (w 0x2f7420d89a30636 0xc343b883e70cda 0xbac5f4814e8cdb 0x121433c81018202))) (q (q (w 0x2e9e0208ba690a3 0x69a4f4c9e90fe5 0x2e9c20d8043007a 0x155416288bc974f) (w 0x213245ecbd30bf2 0x21dc3c287f710a2 0x1e02428c9f9117a 0x27a2428c851178e)) (q (w 0x12141f384010cda 0x1fdc080886e8cdb 0x2144243866d0f0a 0x225c06680c517a6) (w 0x138a080c48513f2 0x5645d381691616 0x2fac2fc855506b2 0xc3c186877107ce))))))) (q (q (q (q (q (q (w 0x19b61f386850802 0x2f2c336847b1091 0x123424884930806 0x25dc0ae83e70202) (w 0x19b61ba85a88203 0xd620f7c02f03dd 0x231a336c81f0cda 0xb644de485186ea)) (q (w 0x203c27948bd8c22 0x278453e82f8937b 0x25843328567058a 0x12145e985f90ce2) (w 0x4044bb815d1796 0x8743148b5693d3 0x5ac12e81a90ba2 0x106c5d380610086))) (q (q (w 0x2cb41ac89d102b2 0x334249849107ce 0x2fac200830f018a 0x5743b883e7112e) (w 0x4044f48977091a 0xd2a080c15d1796 0xe441c6841b007a 0x22fc19e841a93d3)) (q (w 0x9745d386970da6 0x1dc406280cd07ce 0xcf644b83e70802 0x27445b484550ba1) (w 0x3343b888bf0836 0x11561f38bb9018a 0x1834269857d16f9 0x184416c86628da7)))) (q (q (q (w 0x225c19e8454917f 0x1dc44f48b3688ab 0x28645f183e71772 0x11545d3825f11a6) (w 0x40444b83e7067a 0x15424e8c15d12ee 0xc8c0308733122a 0x121c32283750dde)) (q (w 0x5ac12f89d10916 0x225c3b88455174e 0x25dc080833d1772 0xd22080c3e702ba) (w 0x100219ec32300c2 0x2f52080c3e70202 0x279222ac64f0ad2 0x406080815d050e))) (q (q (w 0x1f6a143c52509b5 0x193e3f087d50da6 0xa1a4bbc5610301 0x1f6c2fc828789a6) (w 0xb524e8c7d50bc2 0x2a40ed42d58152 0x228605488a083b7 0xaea34dc0a90d35)) (q (w 0x2a415942bb8152 0x23a605488e88567 0x221215ac0a90569 0x2a417148858152) (w 0x26e605489b885c7 0x8aa007c0a9001d 0x2a400a422b8152 0x660548018802b))))) (q (q (q (q (w 0x28ea4f4c0a91449 0x2a44d549f98152 0x89e05482269357 0x141a512c0a916b1) (w 0x2a449045078152 0x4060d081008153 0x2192490c7711679 0x1b4c3ce4a3b93aa)) (q (w 0x29f60b187ab0f46 0x16842bc821d0b51 0x2cf60f38550965b 0x26ca5acc00f0e8d) (w 0x273a5b4c2030402 0x6439b49cf8d3a 0x643944b7d801e 0x6400a873c9797))) (q (q (w 0x5743b54bd5801e 0x9f43e4415d8202 0x22cc44b80cb17bb 0x273a5f1c15d0202) (w 0xa140ae4be98c4a 0x545ac415d97c6 0x13725f1c01916b3 0x14c45f5c1730ab2)) (q (w 0x2fbe13f87ae97db 0x137a080c15d0202 0x2fc629881730ab2 0x4060ae828f0201) (w 0x57630882d91369 0x26d600780190e21 0x2a425f9c28f0f8d 0x32c3b74bf585da)))) (q (q (q (w 0x2bda5fcc7c917ef 0x1fc01c4bfb93da 0x2ff62e482608073 0x2f2a568c52915a1) (w 0x19025e5c00f002a 0x2c340a74bfd97fa 0x76c30682e50cca 0xbb45494bff9372)) (q (w 0x1e0406587da9527 0x1834176865a9803 0x2a4e5498bfe8cb7 0x2ffe300817515a1) (w 0x1faa601c27d0f59 0x301e3dc8c0584fa 0x302617382e103b5 0x1f1c605c27d0ff1))) (q (q (w 0x303e13e87c6981b 0x16fa608c28517b9 0x188c22b4c138b0a 0x26d600a89b4982b) (w 0x169a5bec01516f9 0x4642604c178ada 0x2dc260dc48d1833 0x3241654b718622)) (q (w 0x15c43294c1d8186 0x2be44ac8afe983f 0x7941304aff8c2a 0x302413581da9843) (w 0x30962b885a29847 0x99413181e302dd 0x30a64fc82f8984f 0x30ae08681070e41)))))) (q (q (q (q (q (w 0x273a60dcc1b10fd 0x30be1028c2d83ce 0x532618c3e71345 0x16042824c33961a) (w 0x30de2358772986b 0x9360ed89130499 0x271a2c3c5870b7d 0x15a44c449c780e6)) (q (w 0x155429884dc9313 0x30ee10581da9873 0x2dba58ecb1d09b9 0x276c6124c3d8d32) (w 0x30fe2b48b14984b 0x26b24e3c233138d 0x54c3b249ad8a92 0x310e07d87469883))) (q (q (w 0x311623584790031 0x23a2542c2df1509 0x47c1a64c478632 0x26e651789b89893) (w 0x2d62517c479186d 0x2f8a5acc46b188a 0xf8a234c46908ee 0x2c343344c378ace)) (q (w 0x9c4064c4b829e 0x313e5b88404989b 0x217a628c85f0aa1 0x2c5242fc5530c52) (w 0xb941354c538ace 0x3156173827485cb 0x30da62bc18f15fe 0xf9c6274c378636)))) (q (q (q (w 0x185462b4c4f81e6 0x316613e87f498af 0x76a34ac1690d29 0x9d42f68251186a) (w 0x1f6262dc6151812 0x317e14c8c5d83c6 0x2df2630c3c90695 0x2412631c4af096e)) (q (w 0xa4c4814c6580a2 0x31a655782d498cf 0x18ac33083ab1025 0x107e0a9841e98d7) (w 0x2c42636c22b05f1 0xffc47d4b1182a6 0xa243e448fb881e 0x2caa638c28118df))) (q (q (w 0x155453a84dd08ee 0xffc22484d308ef 0x14ac08b85f3081e 0x1a042f9852b0c3a) (w 0x6ac36a8bda8a57 0x9c41238a7596da 0x1bc43f80f509ce 0xf9c26987f30d2a)) (q (w 0x14ae2f9852b0196 0x1bc1e080f5189d 0x32c29584930922 0xa043d785270fc6) (w 0x124c2488b708a57 0x3d407983491706 0x1fb4190806f1346 0x1f8c295869587ce))))) (q (q (q (q (w 0xbf45b8452b8f5e 0x31bc140852a90ff 0x14ae63382910502 0x249426e82c315e9) (w 0x1a52161c555132e 0x14ac30587e30c0e 0x182c14887af18ce 0x11645be452b8a56)) (q (w 0x31ac16285f3146e 0x1e4455782d51026 0x14ac14086810ff2 0x204e14087ae8d2b) (w 0x1fe2557c45917c5 0x14ac34a86050c16 0x1a5614087c88a57 0xf0257ac2810fd5))) (q (q (w 0xa043f74b2b80de 0x12ec47d452b8a56 0x143c2f986810526 0x156c16a48fb8a56) (w 0x148423b87f296e3 0xffc3f587ed09a6 0xa443d7850f0be6 0x11de29588fb0502)) (q (w 0xa4423b851b0f5d 0x228223bc52b0502 0x181c3f648fb8ab6 0xb0c3f94b838c16) (w 0x182c2ef85dd0be6 0x145414882890d02 0xa443d78b830a1e 0xb0e23b852b0c16)))) (q (q (q (w 0xc620f6c1ed0301 0x29ac26e447786fe 0x17e42aa852509b6 0x9fc3fa452b89a6) (w 0x4045c1c7830c17 0x1e9c4504c4f8586 0x136c4bb84e08f4f 0x2dc42dd49778bf2)) (q (w 0x2ace4d5857d1566 0x229c290852b10d9 0x215c62782c307fe 0x14c28448a78586) (w 0x31be51689f896e3 0x31ce3e3851f10e1 0x31a415d858b14c5 0x31d62c5850494c7))) (q (q (w 0x31de3ed851f0f59 0x31e6285852b0f81 0x15540bb847709b5 0x11de2fc84d31872) (w 0x1e0261cc50f07fe 0x1dea61ccc39051e 0x147463c8c39051e 0x229c62783ff0a46)) (q (w 0x2e0e1618b82914f 0x229c5c185170201 0x4c43178946914f 0x1f0413e87f28c5f) (w 0xb0c4a087dc9707 0x11dc3ea4c39914e 0x31e44a0850f0fb6 0x404291851d0a2e)))))))) (q (q (q (q (q (q (q (w 0x11de45383ff1872 0x11da453cc590f85 0x31e2161c2c311c6 0x147429183ff050a) (w 0xb0e23b82c30202 0x18340ed80a918e9 0x15f42bf89ba88ef 0x6c40f484dc9873)) (q (w 0x19fe297867e989f 0x29ca62ccc09029d 0x1740924a738a4a 0x62e5cc818a80bb) (w 0x25da5ccc19518a9 0x18448a49778632 0x31d62908b5e98ab 0x2e4a4c3c58b130d))) (q (q (w 0x5ac1304b938ad6 0x31ee0c281a898f3 0x6a25ccc6151731 0x17cc51b4c7d80c2) (w 0x28de2558b388be7 0x286a59cc67d1699 0xc044024a1b8c2a 0xba628882e88603)) (q (w 0x932402c63913a1 0x19ec559424d8566 0x2ace1818bce93a3 0x2e4a4d6c5371359) (w 0xb7c5094b4d8a72 0x2e4e1918be09427 0x2aca17ec2fd0cd9 0x19ec509466d8a76)))) (q (q (q (w 0x2ace17f8b929427 0x2d9217ec8c505f9 0x2152462c3bf00ce 0x49a5b2c5210a36) (w 0x124443f4b9380d6 0x17742f48274979f 0x31fe0f385a297c3 0x269e60489a71845)) (q (w 0x14841a388c50691 0x15e65c78578918b 0x9925c7c1330295 0x1d40944c2382da) (w 0x149c2c48a569903 0x148c5384a5789a6 0x320e29187c694e3 0x159c13a82cd0cad))) (q (q (w 0x3c428483e30bda 0x185446f84190636 0x145c3ea4c85891a 0x3226086872a990f) (w 0x1f52645c5170fd9 0x1fca646c7db0a22 0x14743ed4c8f8a3a 0x310e07f8c429923)) (q (w 0x31aa649c24904c9 0x2e9c53a4c9585b2 0x121445e88c094eb 0xb0c23f891a974f) (w 0xb0c23f882c992f 0x2cbc4184c97992e 0x2e9c2604b2f9056 0x186414a840f1402))))) (q (q (q (q (w 0x11fc3924ba7992e 0x326600b800d0026 0xb1417c862f0455 0x11fc317c2d70eaa) (w 0x18ba64dc2c31932 0x54c64d462f8f2e 0x327623f87b49937 0x18645d38c9b0529)) (q (w 0x8ac04f4c97992e 0x51c1d981310276 0x2bbc246808b097e 0x120423787551062) (w 0x3266161847f1932 0x326264dc24504e9 0xb5c338815301e2 0x2e9e4af8c97174e))) (q (q (w 0x2e9e5d382c31939 0x27cc3388ba50ff1 0x2e9e31c8c97174e 0xb0c64bc47f0ee9) (w 0x2db25d3cba71933 0x1a5c3688c9f82da 0x53a650c6bf0d7a 0x32962538ca38116)) (q (w 0xb0c653c47b1045 0x53c1cf80a09953 0x32840ab4cab8116 0x32a623f8ca89943) (w 0x7742d44ba7974e 0x18543ca4cad83ca 0x1dc04c4795831e 0x134c0bb857a995f)))) (q (q (q (w 0xf8c272890c9963 0x221c32882cd0ace 0x18542468c850b8e 0xfb4313845689cb) (w 0x9f45d3490d8922 0x321623f87e6974f 0x9d25d3cba70586 0xb8e1718cb384a2)) (q (w 0x1d1a65ac24704c5 0x14742d04cb781b6 0x5400c83049973 0x32ee18b831506da) (w 0x282a65ec11b152d 0x107445b87a10726 0x282e18d83b08f43 0x2ef265fc05f0249))) (q (q (w 0x296c3174bbd8d2e 0x11ec411848d0586 0x18be161847f0fce 0x3306161847f1045) (w 0x20aa343c62f0d0e 0xb0c343847f174a 0xd22317c62f0d0a 0x3d402e468786e2)) (q (w 0x32fe07a8cbe80bb 0x330e161847f0f9d 0x22dc20c8205110d 0x54445047a18f42) (w 0x11bc57748b785de 0x331e29082ae998b 0x2ed2653c47f194d 0x1ce418983750b4a)))))) (q (q (q (q (q (w 0xc8c34986970dfe 0x1bc48b82af063a 0xf1c28e827d0f6a 0x31c16187fb09ce) (w 0x20b441587e70182 0x2e9c31782c308fe 0x2cbc3f34ba79952 0xb0c5d3859708fe)) (q (w 0x12dc5a14b2f8c5e 0x17cc6624b438b12 0x1e5c1648b430576 0xb0c23f88310cd6) (w 0xb266618b2f0c5e 0x179428681b50a05 0xfb420c41b58bba 0xb2464c462f8922))) (q (q (w 0x1a4c35380d08593 0x15340d740d18ee2 0x2f6c1df85a90b4e 0xe6450b41af8e26) (w 0x19ae13f87e68a9b 0x3252353c5f914e5 0x14bc5254a178c22 0x2cbe6348c6a9497)) (q (w 0x1d825a1c5cb082d 0xfd42f84ba780d6 0x2ed62e7887887eb 0xadc15d89f90b0d) (w 0x161e24e8a94856f 0x2a62555c2df1555 0x159c5ce42dd85ba 0x2c6c4b54c6b890a)))) (q (q (q (w 0xb762c782dc992b 0x232c4b782a1059d 0x25bc2e388788b1f 0x274e10c89d29933) (w 0x9ea654c0630a85 0x2143d2406380c6 0x330e4fb88688f4b 0x15de32882050aed)) (q (w 0x138c26f84d30a65 0x6ac186854702d2 0x88403689a10b52 0x1b6c35e81549343) (w 0x33261de8358998b 0x2efe29b8539177d 0xd2c1a380210625 0x332c3818b6e9997))) (q (q (w 0x333e011816e999b 0x334606380c10595 0x334e2e5841109e1 0x13d245ec8bd0fdd) (w 0x3222573ccd315ce 0xb243bd4c89820e 0x335628e887099a7 0x1dea66bc51710b5)) (q (w 0xc8449a4cd98a2e 0x61c013875c926b 0x24cc48f81ab077e 0xc84574806f126a) (w 0xc845748b9a99b7 0x270e4e188109737 0xca607a832912d5 0x14124a3c2d1128d))))) (q (q (q (q (w 0x16424a7c503129e 0x10cc1078501074e 0x198c33285e717c2 0x117c2414cdd8c22) (w 0x5041bc84c919bf 0x15740ed4ce18146 0x18c43198a1b0a06 0x15f44d58a4f0bca)) (q (w 0x2efa2aec2d90cf6 0x22f2527c85d078e 0x20dc4348a3b096a 0x28ee28c84f0917b) (w 0x2efe1f984350851 0x1c9a2bfc57f135d 0xd5424a82cf0df6 0x330c1ab81c70392))) (q (q (w 0x193429c853d0ca6 0x2baa0e4c8bd0976 0x209a1aac53b0a72 0x2f04065853d88fe) (w 0x330c49984bd1402 0x113a4d7c5230c9a 0x10ac2198aeb87e6 0x9f43de89af0636)) (q (w 0x186466184850222 0x21143be864d0c2e 0x2f5c0e482770fae 0x7263f788bd106e) (w 0x100a45ec28110c1 0x12145bf48dd91ba 0x1fbc0e488bc935f 0x22f626784dc8393)))) (q (q (q (w 0x2d0a5e0c3750aa1 0x76a529ca53071a 0x15c0cd4b438476 0x23a25ebc5050a06) (w 0xd2a661c5d30bbe 0x2ce251fc125147e 0x26a413a4ce38c1e 0x15c13a42e785ce)) (q (w 0x1f3c16187d09353 0x339e24e88be99cb 0x33a623f82c30e49 0x2672675c3a70b7d) (w 0x6a24cec31b0ace 0xb0c5774ced93b6 0x5419b4aef943a 0x15bc32b4cef873a))) (q (q (w 0x16b41ee4cf1891e 0x16b633486630742 0x2bc21dcc5130771 0xc12679c589065a) (w 0x105a67ac1130216 0x19ba61bc98b186e 0x702337c60f0942 0x33de0bb84e1005a)) (q (w 0x15e5e680570da5 0xc0263cc2ad18f1 0x101c201803d0042 0x10a201ec121024e) (w 0x10a22f1c5e30bde 0x18f267cc3070612 0x1f9a5f4c64517d2 0x268267dc7e90586))))))) (q (q (q (q (q (q (w 0x1cd42a94cfd8796 0x123464c45538732 0x340629384e099ff 0x340e05d85671645) (w 0x341631286231359 0x21e2683c4851309 0x3392684c3ed0922 0x2a8c4924ce588fe)) (q (w 0x2a8e29785f509c2 0x19921b6c46b06d9 0xc8427b85671a0e 0x1a9e2aa86a69a0f) (w 0xdb2685c43d0999 0x167c665436d88f2 0x229645284949a1b 0x138a315c62b0f11))) (q (q (w 0x59c0b085f90aaa 0xea41d78b1e8f13 0x218a58fc14f0c1e 0xfac2014863818a) (w 0xcda062c0c51a1f 0xd2a688c42b0752 0xe7419b4d138a2e 0x345e13f87369a2b)) (q (w 0x1da4009800d002e 0x19f42508d0a8ed3 0x34660888ae49a17 0x138a68dc16302ca) (w 0x14342b385ff137e 0xc84186879d0c2a 0x1c4448b82af0636 0x58413f827d0e86)))) (q (q (q (w 0x1c941e3816702c6 0x1c843cc851d0202 0xa040098017001a 0x5c39b82d71a36) (w 0x2d3a0b0c013001a 0x220a0b3c51d08aa 0x40222ac30f0a92 0xa0439b48838a3a)) (q (w 0x5c009800d137f 0x347613e85329a37 0x5860b084750f35 0x1c840b088830f2d) (w 0x5c00680131a36 0x44416b827482c3 0x346e39b88838c2e 0x5940b181610e5e))) (q (q (w 0x58600680170026 0x1cda68fc111134d 0x348e2198d218222 0x584692c309060e) (w 0x10f408188c29a4f 0xc1c44e84329187 0x2d8a44ec40f0612 0xd8c18388c311ee)) (q (w 0x12140b0835d06d2 0x138c0dd85329a53 0x15a42d0854709b6 0x1c84581873d078e) (w 0x10fc2e9861316c6 0x34a42158433087a 0xc1418585970206 0xda41b18309060e))))) (q (q (q (q (w 0x1cda0ddc16106ba 0x29942194d298c2e 0xf1c39b81111a57 0x34a40b08309060e) (w 0x34be21a8a609a5b 0x1c9406582770e8d 0x10ca697c0bf1a5e 0x34bc09180f10946)) (q (w 0x1bc6968b630e6e 0xc1c18285290e22 0xd741b483630612 0x34a40dd874302c2) (w 0x140c10785928377 0x10dc52e420f8a12 0x165c0dd820e94bb 0x5841b183070616))) (q (q (w 0x1cda0ddcd290c9a 0x12146914d2d84ee 0x58418483071316 0x6ec39e85691a52) (w 0x34bc23d87289a5f 0x5846948d249a5f 0x207c10f88a89a4b 0x1bdc37d87110396)) (q (w 0xbec391858f04fa 0x1cdc4b786270ad2 0x1efc4b782010542 0x34bc5b18d25090a) (w 0xd741b183690a22 0x6ee0dd873d02c2 0xd8c0dd89bf0ee5 0x6ee0b0836906ba)))) (q (q (q (w 0x349424288870805 0x6ec69687470196 0xa8468b8b008543 0x5841ae836306d2) (w 0x143413787368543 0x187c39e85670be2 0x17ec32a88cb0cae 0xc2c242887d0e52)) (q (w 0xa843928309060e 0x349c0b081bb1a52 0x12d454241bb9a52 0x6ec25a872a84df) (w 0x58418483071a46 0x6ee0dd872b0c1e 0x1c42150c0810281 0x16403780a3047a))) (q (q (w 0xb7c0a580f10246 0x24ec39584850036 0x4fc05f8ba5097e 0x11341e3840d0272) (w 0xc142cb8b6307ba 0x147408087250612 0xd741b181bb143a 0x26fc390816106d2)) (q (w 0x9f439b413f8e86 0x40423a87248b1f 0xd8c0dd8a1d0a3a 0x1c840b0836906ba) (w 0x1c942ff813f137e 0x6ec50e851d0202 0x5841b4835d06c6 0x12fa09fc9bf0e42)))))) (q (q (q (q (q (w 0x195e1e385fb890e 0x404392847516c6 0xd8c0dd8a1d0a3a 0x1c840b0836906ba) (w 0x2d2c0d247bf937e 0xa6c38889ad043a 0x19b439e85d10a52 0x5a466583210822)) (q (w 0x17fc47484e30e06 0x151c2a4848b16de 0x165c320863d097e 0xc1417d87230616) (w 0x1ca428e81010e4a 0xd8c0dd8a1d19d2 0x1c840b0836906ba 0x10461e387bf137e))) (q (q (w 0x1044336c47516c5 0x287428e81010e4a 0xda41ae83630376 0x10464df872102c2) (w 0x151c2ff8b9109c5 0x1c94182830b0c8a 0x10442e4851d0202 0x26fc3908ce90e52)) (q (w 0xd741b181bb143a 0x1c423dfc16106d2 0x174c14781551342 0xb7c0e586690d7e) (w 0x16842d4856703fe 0x12143df863b055a 0x165c1e384c5097e 0x4fc08b851d0e46)))) (q (q (q (w 0x188439586250c3e 0x1c8467487290822 0xd8c0dd8a1d137e 0x19b40b0836906ba) (w 0x1c8428e81010e4a 0xd8c0dd8a1d137e 0x19b60b0836906ba 0x16a40ad81ff17d1)) (q (w 0x93231dc63b0b42 0x34140fc84e302f6 0x122c31d86450a8e 0x110c5b183c7097e) (w 0x19b43a3860301d2 0xc1417d87230616 0x147408087250612 0x1044310872b027e))) (q (q (w 0x26fc3908ce90e52 0xd741b181bb143a 0x2aea074c16106d2 0x171c20d413f8936) (w 0x49435581268377 0x126e290886c8823 0x18ee480856f1315 0x26ea336c0c10d2d)) (q (w 0x2e6a34bc3d107ae 0x15fa355c06500be 0x7c4594457f865a 0x21d23dfc1cd03d2) (w 0x24d240fc7f90502 0xe8c04c48878a36 0x155c26d48a98146 0x11b44dd49358a5e))))) (q (q (q (q (w 0x2e461f98a5c950b 0x2e6e084810f0e55 0xfcc01b803314b9 0x2fa60bb872a94bb) (w 0x148c2698b6b0f8d 0x1f1a674c50f19ae 0x2fa62918ce917d2 0x1cac4dd832f1511)) (q (w 0x102c06d847d08da 0x102e41880330ff2 0x4a2544c4751061 0x10e42068037166a) (w 0x20c420585ff07e6 0xeac22c850699d3 0xecc18d85bd0856 0xd341a4821910e2))) (q (q (w 0x5a43e381ab1012 0x136418684d7156a 0x10e42068037166a 0x20c420585ff07e6) (w 0x33a402c8a89109e 0x1e450187649a0b 0x10e4206830d1a0a 0x20c420585ff07e6)) (q (w 0x33a402c8a89109e 0x11641d28cba80f3 0x184c501ca47085e 0xdc59a807919ae) (w 0x207c3d58439081a 0x102c41885ff07e6 0x184c1f98a0280f3 0x11742bf8cba9407)))) (q (q (q (w 0x184c50180b90be2 0x1eac66b8cd517d2 0x135401b85ff07e6 0x140c1d5842889ab) (w 0x23fc4384a898c26 0x103401b8b9a966b 0x20c42ff840b07e6 0x165c50685bc9737)) (q (w 0xe9c1d5842a99d3 0xd1c50484be9a0b 0x341423685069a47 0xecc1e3887119d2) (w 0x1e43c38a4d1a46 0x135426c830d156a 0x10345cd881f09ae 0x20c42ff840b07e6))) (q (q (w 0x102c23a884e8817 0x185c3fc440b9062 0x30e412a88cc89ab 0x184c4cf85030152) (w 0x20c4204840a89af 0x135c1968a8489b3 0xa1c3e381f10aae 0x33545f4852309a6)) (q (w 0x12fa26bc5ff19ae 0x1ad439383bd0932 0x2e2c0fd81df0732 0x282a283c06f034e) (w 0xd2c04585b50b56 0x54c25e89e30eca 0x255a2dac485023e 0x21a42da84c5077a)))))))))) (q (q (q (q (q (w 0x53a2dac389103a 0x1d94259808b1142 0x99411f85b514b6 0x141c3e381750fc2) (w 0xaa423689bb0712 0x2f9432286230c4a 0x7c42aa88770c7a 0x207443487ab0a8e)) (q (w 0x136426b840f02d2 0x1e1c2058435109e 0x141e418881f00f2 0x90c4dd81b91955) (w 0x54c3b2846d1142 0x10c09241b98f56 0x1b6457b85b580be 0x13c410183f10e82))) (q (q (w 0x27bc219831b09ea 0x5cc0dc84c1090a 0x6e62cb83f30342 0x2b9460482f10f7d) (w 0x1bc0d381830ff2 0x133c42d81b90f8e 0x136c14385df0bda 0x135c0b487ab0a0e)) (q (w 0x10d442784d90bfe 0x207c03c87870816 0x6e6418847d1062 0x22c1ce88b7029d) (w 0x11b466189bb0866 0x1d94242847f08fa 0x21c41e3893b097e 0xfcc3d584d90372)))) (q (q (q (w 0x10d442780790f0e 0x53a0dcc8310816 0x26ec259808b12c2 0x54c3b2847d08da) (w 0x10d442780790f0e 0x1d72178c8310816 0xd240928025014e 0xc6c0378a0113fe)) (q (w 0x121429884330f8e 0x241c26083bd10e2 0xfcc0b4881d098a 0x10d442780790f0e) (w 0x20c40dc850f0816 0x28fa012c4d505e2 0x1f1c1e3848500de 0x14942948871166a))) (q (q (w 0x9442d44d78a1e 0x6e417884d509ae 0x213c03c878707e6 0x96418840b086a) (w 0x9601281110ff1 0x3a03ccb711489 0x6e623e846d1152 0xbc623e846d001d)) (q (w 0x102e309832d12e5 0x322206ec60301b9 0x134c3c944d582fe 0x32240bb8c8289af) (w 0x2cc05b814089b3 0x1d9411582168a0f 0x76c20f81950b1a 0x4c40a1884f1376))))) (q (q (w 0x50423a847d08da 0x50e3d58c0901e2 0x4c40fc817d03b5 0xcc34f81410dc2) (w 0x21a43d5801d005e 0xab41238249103a 0x173c20d804104ce 0x5a423f887704ca)) (w 0x21043f080f10246 0x58d9912 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(18,1144032513926086740),(26,116561924366485),(28,7231862348606625349765),(30,32039670517602758277931028),(36,999917878961578119),(37,792725353370058887),(43,140203907670151),(46,391835709717291015),(49,238713322386694149),(60,609136625549358428175966994583),(71,571993285661066193087746924678),(84,1040433780048076967),(93,9187550532977523703905),(98,5704687635),(104,3099161102320341663748),(110,7969952822025031950483),(112,84122639433780),(116,80273342496881),(128,66527433515093),(159,74357239927539943622721671),(161,2832509096514933020032191769143103575290093593),(168,936845491127328910),(172,15089819494550180372486),(173,8389009453),(174,77380661380303427321823394),(175,1787996129121157170),(176,1335409),(179,36904332608725566237581775298567482631582969774130),(183,1315075283132653572),(184,1315079681447600132),(192,810742502202318980),(196,32038674249289998237229062),(197,30830043577577798159613956),(205,819750800968704134),(206,1035923583082487942),(207,1035927981531652230),(214,68723503702036),(215,65799361937179488720926154768555393065),(216,73753182904654541010337960),(218,1130534363857469609),(219,68726724976693),(220,7859105688658675564677),(221,67625804152854),(222,2150158270771006118243477641109550),(228,876630),(229,1769972931565568044),(233,572024229798355023),(235,508967238012370989),(237,102266259734690),(245,140753394712749),(246,851279296895164548),(247,98967322140813),(249,4686022496006420889679),(250,138554573168781),(259,55012323650655255618715782),(263,628947897750361596845895565510),(265,633902378359595187678180262094),(275,102266461036706),(277,102266460979345),(279,1085481871150817420),(280,47834460635158),(293,14351972260597132320786),(294,1148517422460141730),(295,14429888659),(299,837769598330101906),(308,936832844864536709),(309,122058542899350),(311,140204511797463),(312,382835108740366361),(317,238708374114467845),(323,1099010816069132484),(325,16913473660),(336,846771848037433489),(339,1126004373065261234),(343,468418346275381273),(345,103915996954786),(346,12685000866),(347,633901773564598933446817456290),(349,139100905914530),(353,16979255381),(356,1139537711398584407),(357,1842008532686258180),(362,140200551743650),(366,1153061707440578735),(369,631423775873356776761120276630),(370,140202632241302),(371,9076797983999636398230),(372,4686017992406793510960),(376,14295875717),(381,80273342496835),(382,1010193228048634083570570797104),(384,32039670540121858879045636),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(393,1459212463857246212),(396,116561924366468),(404,4058752127208035393543),(405,12027736550504854511622),(410,1013431976379195575),(411,126457663250566),(412,46734747770951),(414,468422194566078471),(426,66527634972742),(428,15053020595190753755202),(430,923326993851793540),(432,17614096554156082120614521895129235460),(433,932334193106534532),(435,549493036447842323),(436,986377388634980484),(437,68723436593188),(438,15101182115),(451,1121518367436087446),(458,38387453479846891496267846),(460,1842030525603495980),(461,69826572378191),(476,508963388580823108),(477,14647106646730057334788),(480,382835107062530056),(481,4685981958661636407358),(482,53331481591825),(486,2271892347914856037619194541916176),(496,131956429430928),(497,1071984270166769830),(504,13503584177088541343790),(506,75566940623001157109457074),(510,981902380739747986),(517,8523409190731657134287),(520,207994783005536661040464461830),(527,436871705521209361),(531,122058542596243),(533,999917878962077846),(536,126456656355462),(554,68727060734029),(562,66528037576771),(564,1139534414608760884),(571,631419546256495266526410383522),(587,19663732835),(589,1117024657037140009),(616,26106183779),(618,9371770247693137535102),(619,1044962120432017574),(620,76773541797036890390470761),(623,129757942939812),(626,70126220757660545743331415),(639,8892267487367984693388),(643,103364227653772),(645,126455112474729),(661,139104396042452),(666,563017029469773901),(670,16979419220),(671,1148548761964495038),(672,508963935651946513),(673,15089828501747556081668),(674,563017030878879803),(678,277332120402588641210264829996),(679,1639378441600868428),(680,1639371844329504812),(681,37480722275684918933962796),(686,77078097884011944035672226),(690,1135039063399170220),(699,906210496653181138927253831743),(700,311994441502579288907440308268),(701,1044959372659425413),(703,9076883579334148415695),(707,77380661420846272550281435),(710,345762445961179491725963699686445878026260),(711,92918531539076),(712,1080995317645164718),(713,1144046262788145326),(714,1144045712428351662),(722,34156139369251540314693640),(726,631424986976076867163420983486),(730,21442624430087),(752,1067452076055724084),(753,999917878962077875),(761,1148557009912176828),(765,53332421566544),(773,16644251768),(789,140204713058492),(790,76473634987712128990462130),(791,69825095983126),(795,53332622442513),(797,4686036006805034360880),(801,391859898503315476),(807,6641575533350331662388),(811,62128917274711),(812,77682892848727232232439986),(813,1148555359436914863),(818,1153061708313116862),(819,113260906021007),(821,14228332628),(822,118779396986059571631013892),(823,1148557008301646014),(831,1139547611097366716),(835,468418896635412488),(841,1751936540138848260),(842,16711581748),(843,9371959419221404950654),(844,1787965337157812228),(845,76171182117836391251017861),(846,1751958533056086060),(847,1823994134176776196),(848,3318039),(849,9003056067339631960186),(850,1099005867594391589),(851,139104396042404),(852,3252501),(853,257522661627167861781488148489),(854,3186967),(856,2875671),(857,3173137230899041058820),(858,262470492037476332793191841836),(859,3350807),(861,752161617890566214),(865,3318049),(866,3350817),(868,3219749),(869,3252517),(871,3350821),(872,3186983),(873,140203907670182),(874,3252519),(876,3350823),(877,14352044320389790793794),(878,14499618272979467206722),(879,1783483730447679532),(880,1819512527466643500),(881,140202833264782),(885,2662705),(886,3350833),(887,14942340130748496445506),(890,3350845),(893,3350847),(894,680090276534099976),(896,3219781),(897,3252549),(898,3318085),(900,3187015),(901,3252551),(902,1472713363241877508),(903,14757823148216879308818),(904,756685010740740136),(905,14610298737421724516418),(906,27381252195),(907,27112816739),(908,14295687315),(909,3187055),(910,3318111),(912,1116972980930379896),(913,80273342496875),(914,954843394345042004),(916,1134987379439861884),(917,1143994578694602878),(918,1080944183911415920),(919,963850593599782998),(923,100065357119620),(926,1035908187637710950),(929,684627416702812184),(930,1008886589873487968),(931,810728206269186100),(933,2150098844208105591415719610859524),(937,2150098844208105591415721020260358),(947,1062977068562980997),(948,1335320),(952,548888),(953,1117012568181407864),(959,554003234286264358),(964,139104395755683),(967,4169428084752130580505),(970,70126220951341721758015622),(975,1035926876180766772),(976,314470623664994976676175855620),(978,999903583162998919),(979,136352261046392),(985,8855473082259450224692),(998,544997684566949905),(1004,4575269945379467411500),(1010,3837138962656105013265),(1016,9039976579837755703462),(1022,4169432557562009690129),(1024,131400163344446),(1026,9334935305787561263156),(1028,508963939007627272),(1029,1010191112170186332089059213378),(1030,382843355748802580),(1031,2150190453584585897409895756611588),(1033,16711483432),(1035,47834460618772),(1037,69825498669118),(1039,17046683768),(1044,140754468454576),(1052,468430992672546863),(1059,116561924366473),(1064,37480722203628425146023980),(1065,4169432579004164341805),(1071,314474251217284636099943448620),(1073,14647097636781151133702),(1075,391835709247488007),(1077,88255421988844984502124548),(1084,56631157776466),(1085,1080990366620917865),(1086,69827377741886),(1087,32039855016569794759639046),(1088,95118830026900),(1089,118209782366374),(1090,77380661380308377741394082),(1091,463918594938707993),(1092,382838957635182617),(1093,9408812373322977894598),(1094,56631157776406),(1095,572024230469492798),(1096,1153061708313116883),(1097,17593863946257),(1098,51682885394454),(1099,5839167508),(1100,9408839395470833500310),(1101,140202162692249),(1102,609133602644225326126745043076),(1103,141303955767408),(1104,12819202210),(1105,8707709976289488437393),(1106,262472306053458114634320543810),(1107,16643981352),(1108,932341889620869256),(1109,1153061709118619863),(1110,1139543212446990532),(1111,1253416),(1112,10200875032),(1113,327704),(1114,1108009217821393049),(1116,3252503),(1117,12147032088),(1118,1099008067021078627),(1119,1153061709118423223),(1120,9371909852130196578344),(1121,123709488152729),(1122,18777495598732707489532599266479063046),(1123,37480722203628425615786028),(1124,1153061707440652496),(1125,572019281996005438),(1126,74357940935341591244529842),(1127,15905824890),(1128,792713258540793989),(1129,8523849788),(1130,1099005867595538637),(1131,9371954918370892693659),(1132,76775054650753708889129102),(1133,8892402627796626964589),(1134,46733271146516),(1135,572010484829143110),(1136,9445881522749001547998),(1137,16644481144),(1138,633902378470248625024578281678),(1139,262470492258846274375257702404),(1140,76171329727821077353693380),(1141,130300517498940),(1142,9408947493956987895987),(1143,314470321470415540720478142508),(1144,572010484829167686),(1145,75566866777478066511241399),(1146,8523849836),(1147,7584096350),(1148,1099005867595431973),(1149,1139543212782248098),(1150,77078097897519442973646995),(1151,62128917299232),(1152,508963938873499696),(1153,16711352344),(1154,117661570228358),(1155,7584096288),(1156,9445818464106941382829),(1157,92368640614409),(1158,69825095983130),(1159,1153058409375523029),(1160,68727664648261),(1161,1148555905367113890),(1162,508960088904769544),(1163,508960088904769561),(1164,896278454763593753),(1165,16711843924),(1166,277331515939624790701357154348),(1167,508933148923707417),(1168,1918569481602930360324),(1169,17047691390),(1170,1121526065158439108),(1171,1121526065158438981),(1172,75264709141079201391853694),(1173,46732801245204),(1174,46732801245209),(1175,53331682861073),(1176,68726725189652),(1177,468418346409599001),(1178,9187577559522754535620),(1179,68725181546556),(1180,15905841277),(1181,62128916733969),(1182,9003056067342383816868),(1183,69825297104947),(1184,47834460495897),(1185,75566940623001156706558099),(1186,477416199010238508),(1187,1126003273486491802),(1188,1153061709319880887),(1189,16711860310),(1190,1148555359906676919),(1191,74357719601440902302318798),(1192,6510190624),(1193,1148553160883421371),(1194,563017031214342189),(1195,311992929939422362203222278210),(1196,1144046262788087982),(1197,122055858217102),(1198,468400752277372953),(1199,22541666271252),(1200,1564798),(1201,9002984003701568995476),(1202,9445818464106941358256),(1203,69823731201487537983512728),(1204,495453140528291910),(1205,4058752127208035762198),(1206,508963937195270152),(1207,572024230469492830),(1208,631419243840446821342454792354),(1210,9076811514592278274246),(1211,626467785914823264191076696196),(1212,1148555359034204343),(1213,140204712927415),(1214,9445881521099733999806),(1215,3837206520499544596488),(1216,17114833111),(1217,1117015317564457080),(1218,468430992404308006),(1219,1148545463831945391),(1220,4686026999605779816518),(1221,69827377872990),(1222,9445818456959444779215),(1223,1153045214162247888),(1224,9445818456959042117839),(1225,9076870067985173766183),(1226,508963937061052424),(1227,1153060609606951100),(1228,1080981565830127687),(1229,572025879736934494),(1230,5030646720749089049756153724919879),(1231,1085494518219325606),(1232,5030641768986533322563523849822225),(1233,56630687973398),(1234,495453140528324646),(1235,8191178622027722571921),(1236,74356280566225577106915463),(1237,1148550411634221218),(1238,309519165997544756919495245870),(1239,972895730301067359),(1240,73752444949314401467441285),(1241,69827377872958),(1242,981897982156013608),(1243,1130537662727880868),(1244,77380661402831873436385442),(1245,1144034165945630846),(1246,149741855825782718108185127149784916967428),(1247,136898996650116),(1248,140754602655920),(1249,1080933736537448515),(1250,792728651904958600),(1251,95119098388615),(1252,22542136057878),(1253,4685981960860727042128),(1254,16912310332),(1255,3910984495093021786156),(1256,9408979020804318355618),(1257,140750105337905),(1258,1024107),(1259,972895730905170070),(1260,8389099579),(1261,69827176046639),(1262,696387),(1263,69825296998447),(1264,1148557009576886460),(1266,12080021528),(1267,33853833920188962826453008),(1268,9408947495606255190178),(1269,9408839395470833008723),(1270,468430992672219143),(1272,77380661380308928101482672),(1273,141299458998384),(1274,11732701255109542625326),(1275,8523702366),(1276,132503634845858),(1277,9445881516150925017278),(1278,468427692862652424),(1279,3837386660635610390535),(1280,22542136057876),(1281,571993588077164203707334836356),(1282,105011884277854),(1283,999917878962077719),(1284,972895727079120967),(1286,1144011620587798544),(1287,69826370846779),(1288,1085481321462112396),(1289,1148553161084747938),(1290,277331515939624790701357154365),(1291,1153061709319626935),(1292,8389353532),(1293,8892375605650314944687),(1294,981902380337037398),(1295,1153025970023686269),(1296,9076798001594171441302),(1297,572025878461669447),(1298,1013429776952729733),(1299,1153054008510218385),(1300,999917878961684551),(1301,936845489248256133),(1302,1153060609002537147),(1303,136354543026296),(1304,122408425186410819356295234),(1305,119688342092277903713206338),(1306,1004420928631717972),(1307,1148538315932745878),(1308,1080987069898653895),(1309,4464607518428148318249),(1310,9076798001593969721415),(1311,4990022472863264538348699038982152),(1312,74357461274957479163379847),(1313,9076770979996205965510),(1314,609136625549358428175966994566),(1315,69823657410009289765077124),(1316,981902380201853007),(1317,1148554810553671896),(1318,468427692124086289),(1319,131948576833633),(1320,2990405),(1321,3837386685927398170694),(1322,1148538315999994054),(1323,140204444541135),(1324,131407076188294),(1325,53332622385169),(1326,1121514519010779269),(1327,4990042280206309504228329669181588),(1328,972894631594852500),(1329,1148557008704086178),(1330,14966071376),(1331,74357424381469331744276614),(1332,62129319985231),(1333,14228693157),(1334,135805256892580),(1335,9003096603038974386349),(1336,131952670613609),(1337,1099010816069132452),(1338,18777495633402282771693279241564356616),(1339,824251100920053800),(1340,9076770979996407218326),(1341,815243901531111464),(1342,89618654298214),(1343,46734747541529),(1344,2150168177918503742550628370685956),(1345,10810269458237556883522),(1347,508963937195335697),(1348,574474002033400409435856822470),(1349,53332421566496),(1350,52232909922324),(1351,5704802357),(1352,9445881516150320775343),(1353,77380661375799826956173462),(1354,9445881521099398504670),(1355,5839020054),(1356,9445881514501254799550),(1357,9445881516150522241214),(1358,544974042382540808),(1359,104466155225230),(1360,8523368657784919343254),(1361,75264524619575474135564420),(1362,77078097838972647616594086),(1363,8120721449),(1364,1153061708313141438),(1365,140754603090127),(1366,9445872513900345131181),(1367,1004415980292964404),(1368,9076770979996205965462),(1369,32039855025575894637199399),(1370,9002984002601856114836),(1371,1076417492459208774),(1372,140754200355032),(1373,9076798002144061571207),(1374,999917878962151559),(1375,69826572509251),(1376,1121518367436087431),(1377,9187577559523157352663),(1378,9076770979996205637767),(1379,8744680027829260558468),(1380,633902378359608698477062373582),(1381,74357129229057803783684231),(1382,1130525566757953671),(1383,572025879736934462),(1384,1099005315826131108),(1385,6979870728),(1386,1153061706366836926),(1387,9076798003793396162695),(1388,936861434247258248),(1389,1085480221950484616),(1390,9408965512754819219646),(1391,1108005919353659542),(1392,9076798003793396162710),(1393,1148518522240155798),(1394,7932955736241568268438),(1395,498194322785074921205992951625526486351942),(1396,56630687506451),(1397,9150593986187910340760),(1398,42374132388109499931057606114581168198),(1399,9335034403677772824780),(1400,9408911461862038323398),(1401,71939646596776409890603142),(1402,16711942240),(1404,127006882062505),(1405,68727664943181),(1406,31435650401713008331137047),(1407,9372026980360896495785),(1408,981897982155882520),(1409,131956831363177),(1410,73752444949314404688797843),(1411,68727664451629),(1412,9003029034199143522468),(1413,140754468831459),(1414,131957436235919),(1415,572025877991931983),(1416,436871705521192977),(1417,140750240579633),(1418,495453140528414807),(1419,9372026984761560383638),(1420,490949539357368390),(1421,1153061705090981983),(1422,73753035303672658129092740),(1423,9408839394920540651670),(1424,1004372544080191591),(1425,572025879535558743),(1426,140204713033911),(1427,98229908794118235862171714),(1428,633902075796053850299794063534),(1429,382835108136296470),(1430,7423673909982550660257605707481129),(1431,9445881522749001293986),(1432,6644473876),(1433,1324083581899038729),(1435,311992929976338370547801489474),(1436,140204511772897),(1437,563017029335531597),(1438,1639371844329504829),(1439,8275485590897981956027835883208736),(1440,999908531435126919),(1441,8892168410377152118929),(1442,16912449588),(1443,9408852905719624155286),(1444,53332421533776),(1445,508963937866604583),(1446,279808000370424893023302664236),(1447,2515298598550982996049172416266306),(1448,999917878961823879),(1449,1040455223477985427),(1450,69826371084375),(1451,2576128491667288936085707345477676),(1452,1013423179547705396),(1453,1253428),(1454,163426221028544491710826299398),(1455,508967238012510256),(1456,136905774579814),(1457,1008926177124515936),(1458,131956831232041),(1459,69824827506767),(1460,69827377356839),(1461,8560329705974398263431),(1462,88859885123832280323784710),(1463,119687567288493311217205314),(1465,16980033632),(1466,1148555360645005502),(1467,572013783833829438),(1468,130857387352233),(1469,572025878663061566),(1470,119860593524918),(1471,999917878962077879),(1472,32040297801484556246286402),(1473,16107044904),(1474,8389492827),(1475,123707138736180),(1476,122106119944511073196294188),(1477,468400752277356569),(1478,69825297096763),(1479,122060489080982),(1480,1121514519011033236),(1481,17593863929873),(1482,69827377856572),(1483,4169428084752600719385),(1484,1040432131183337622),(1486,495453140528382039),(1487,122604070346862),(1488,2150158270771006118244577354039340),(1489,69825498636368),(1490,69826572460119),(1491,1116971880478351369),(1492,103912237867028),(1493,126457663250575),(1494,1153022121732989053),(1495,441397847553171506),(1496,9445588746429071245332),(1497,32040076255883895471611920),(1498,56631157776435),(1499,74357498236005667501957255),(1500,7181320242),(1501,1432214508881559613),(1502,2109623158496576760461501847879684),(1503,9076811516241478590662),(1504,1639371844329447468),(1505,123315119627687931564097602),(1506,4021858607171692167176),(1507,16107380848),(1508,15033639008),(1509,1135026966690889852),(1510,140203907670214),(1511,2576128491667288976624701799546886),(1512,17046904958),(1513,17046683672),(1514,1035947774888738918),(1515,609138438975003871658447847592),(1516,9408695262138332397718),(1517,14610330271413866733609),(1518,12080980020),(1519,100617393963032),(1520,1130507972356915350),(1521,981897982156111924),(1523,1035923583082487951),(1525,9003096603038974320809),(1526,1099010815397568681),(1527,11275542568),(1528,132504305901737),(1529,139648245415976),(1530,1153061708514443439),(1531,819738700769828885),(1532,819754098429173781),(1533,88859885128367218314510359),(1534,68723503702052),(1535,127006747828393),(1536,8855247886883912065045),(1537,100617393963048),(1538,15033770080),(1539,15033172008),(1540,105015642783906),(1541,17047036030),(1542,17046683688),(1543,139650258681896),(1544,1384500),(1545,77380661380311125580972207),(1546,563001636575395866),(1547,4169432591649823129647),(1548,436900842579353621),(1549,38386973864500975383027733),(1550,15089819494548301324294),(1551,572024230469156911),(1552,490925348289396781),(1553,238718270792957957),(1554,4686022496006420889647),(1555,10773137257317103992836),(1556,9445818437715709345954),(1557,1116993323036344440),(1558,4021867623168180912174),(1559,33551713361930227492012084),(1560,56630687997974),(1561,8855513642150263242906),(1562,74357830281905344559308966),(1563,574473999819390250738065793106),(1565,860289794953240738),(1566,2150175607069896720337864199553028),(1567,4685981958661636636759),(1568,9371594577066535952409),(1569,810732055700734004),(1570,15101182099),(1571,623995533130310265681993105540),(1572,3837283092687386517525),(1573,631424986976148929156377723030),(1574,3136216737647807332357),(1575,73753182904654541010378920),(1576,33853944816841031409844268),(1577,1076417492459208791),(1578,508960088904769543),(1579,76775645023116464361906326),(1580,8191178622027722571918),(1581,596757225156310956348273868950),(1582,4575269945379467411493),(1583,4575269946479180365861),(1584,468427692258238472),(1585,140202699489462),(1586,117661570228367),(1587,2039832),(1588,140204712648866),(1589,1076482913468211287),(1590,9445588753035067408529),(1591,9445872508948784226466),(1592,2039860),(1593,9372026945722454581353),(1594,508967237542346793),(1595,8855247895680609230900),(1596,562979093835259945),(1597,3837386664484639416328),(1598,468400752277372935),(1599,4169459613796068098093),(1600,7969682573058819367045),(1601,1144006672785547369),(1602,16980033620),(1603,1035926878462746676),(1604,1144014920800567422),(1605,126456051998825),(1606,8855473082259047522356),(1607,131953610137705),(1608,1080962874736451636),(1609,29139474219027),(1610,5192928265382676990855906528378902),(1611,139098422149144),(1612,572019281996005463),(1613,9076653868810755031091),(1614,139099495890984),(1615,727940178934488086356751859717),(1616,141574414243331404533669282663422087987206),(1617,999912929481638033),(1618,1013423728363749521),(1619,16979329108),(1620,123615875086324775648419849),(1622,508963937866588197),(1623,6494015102006911402117),(1624,1044962121438535813),(1625,9076653871010919268502),(1626,32989308690452),(1627,7859123705255805616180),(1628,544997684701659216),(1629,119861063303365),(1630,391850002898657289),(1631,47830903496711),(1632,139103254085719),(1634,262470492037476332791513939984),(1635,508950742921715737),(1636,123314344747334449559617602),(1637,11953958580309893677126),(1638,17614380554937997909390970015904743490),(1639,1315075283132653589),(1640,15089733919008555704326),(1641,9334863232799689334808),(1642,1144046255204147305),(1644,1035911485299957784),(1645,2292169807873860083887400928223257),(1646,633902377990552206066352316566),(1647,1135030265628426395),(1648,5111704550177276009935982604419208),(1649,140204511600855),(1650,139102583685172),(1651,9445881521098324664503),(1653,77380144848943670346965168),(1654,38387896246718663949074440),(1655,1035947775090065607),(1656,572019281593229374),(1657,9408884439714182652111),(1658,7932987261437885997188),(1659,73753035303652865040760965),(1660,609133602681357510002217107588),(1661,139102583947446),(1662,614092012815738930976992337937),(1663,572019281996030039),(1664,9187577554025196322980),(1665,616564265785070670788873166935),(1666,1076479072627450006),(1667,77380661150554969770483750),(1668,69825901322327),(1669,1148541614467711129),(1670,802219301633189160023335944241),(1671,5704417299),(1672,69521425955105631666036870),(1673,544992185129943048),(1674,126457864577158),(1675,84122438516868),(1676,968378385771675814),(1677,7932901683698043240580),(1678,1117024664621465783),(1679,8191322743263783567505),(1680,968356942811545732),(1684,1112507315259490436),(1685,74356870952116172817702992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2609619,get4 s2609619 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2609619 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x303c0a189ff10b5 0x76c0fc86df0d32 0x2ff415682ab02fa 0x322401781410262) (w 0x163405f80c1018e 0x207443487ab09b2 0x1f8423f887702d2 0x21dc0b48bfc8287)) (q (w 0x136615487e108fe 0x20c440f84d50286 0x26c6204143804a 0x53c242839f0982) (w 0x26ec09881db011a 0x117c23a847d109e 0x60401580330282 0x2360f787ab1812))) (q (q (w 0x9ec2a1880b0981 0x1a420f8153078a 0xbe43488a110eca 0x213c4dd838912c2) (w 0x220422f847508fa 0x11fc30c881d10d2 0x31cc3fe427b83d2 0x258417c868f10e2)) (q (w 0xf163e38b11109e 0x118c1cf86970971 0x2140a78147013e 0x1cac1e2876512c2) (w 0x9ec05f803301b6 0x7bc26c808d03d2 0x5a43f0827d0f8e 0x20c40a182771082)))) (q (q (q (w 0x372012c025103e 0x2bcc2e0403387ee 0x9601287f8811b 0x2f4a06ec5231715) (w 0xdc41894025804a 0x17d42698d008287 0x77c0ee826683df 0x134c5b0892884f7)) (q (w 0xe7c1bc8be2878b 0x119c5f1441f88b2 0xf541e78b5888c7 0xf5c1e88be28973) (w 0x41407e874689ab 0x16362378be289b3 0x33e2311c32d1485 0x1a5e523810f0212))) (q (q (w 0x1d76089810b0e8d 0x2d623c9c47917c5 0x13323d5c99108f2 0x1b468947bf8766) (w 0x343466d47fd8e9e 0x1f2c221876d0f3e 0x1d3a405c7cf0faa 0x119c2d384d50442)) (q (w 0x23d440584cd0766 0x121424987130e06 0x1ecc57d899b16aa 0x18843eb87cb0fb6) (w 0x1f5428c81010f9e 0x202e2078ce50fbe 0xecc1ed879f0ff9 0x133c62943db8faa))))) (q (q (q (q (w 0x17fc2e185b9189e 0x1eb428c81010f9e 0x1eb440583db1272 0x103c67287df0faa) (w 0xf6e5ee8c710fba 0x8746868545059d 0x26cc080879f19b6 0xd6437d87130e06)) (q (w 0x1f5c5aa899b0926 0x1f7c31087d515f6 0x27943e5840f19ca 0x1ecc6468bdd0f5a) (w 0x1f741ed868f0fb6 0xea45d543db98e2 0x9d41738be68a8b 0x53c2a284330bde))) (q (q (w 0x1f443e486170222 0x12143d989b3059a 0xf6c3ed87d51336 0x11c423142e7970e) (w 0x273c10c8c7a88c7 0xaa414c81e705f2 0x26cc16686410c7a 0x1464310868f0fae)) (q (w 0x27e22dcc7ad00de 0x79c2dd89cf052e 0x15d4320863d0a8e 0x1e343b685b90ace) (w 0x16e6310868f0fae 0x1a3c2dc843d0f55 0x1f541ed87d105ce 0x170a2dccc710fba)))) (q (q (q (w 0x11a41e782b718de 0x1a3c2dc87df0bc2 0xade3c682e70b2e 0xbe2173cc710fb9) (w 0x12d45094469856a 0x292a2f0c78d0b73 0x4cc5f147fd8bea 0x148410f85a89017)) (q (w 0x207e2918100903b 0x183c2f0486985ce 0x178643487d10fc2 0xb4630b82d11965) (w 0x8b611682bb18dd 0x2aec5588557155d 0x6043a38a6d09be 0x103407380d709b2))) (q (q (w 0xaee1f985ff0872 0x17c2434c47117c5 0x2cc05a842d08c2 0x280c05c85f08167) (w 0xfcc059840d08ba 0x2ce26986130bfe 0xa1a05ac6130afd 0x2f8c05cccbb0aae)) (q (w 0x32c43a380b3016a 0x134c3d687db16d6 0x1e3464385230a3a 0x2f8a230c5ff0a1e) (w 0x54c093457f88da 0x22de49c87de9103 0x24a62ff880509b6 0x143c28b89738812)))))) (q (q (q (q (q (w 0x118464384d30a3a 0x23f647e847688c3 0x2fac47e84610fc1 0x1f6c5b58cb10e8e) (w 0x184c26985ff0f5a 0x1e3464385230a3a 0x2ca230c50f07e6 0x11f45f149cf8016)) (q (w 0xfcc311846d13c7 0x44414a46238c26 0x34ac21c861913cb 0xfcc3d689170636) (w 0xf1c21c876d0c26 0x1f6c31184350fa6 0xeac25a859293df 0x10842848503031a))) (q (q (w 0xeae29484d30c26 0x9541b788cd17c5 0x141437f80a91996 0x19402f85670d26) (w 0xffc3e5834b1972 0x2943ed83c708c2 0x151c56881730636 0x10cc196840909b6)) (q (w 0xeac08483f30c26 0x10e43b684350fa6 0x188c5b58cb10e8e 0x27bc29485ff09a6) (w 0x165c2738972814b 0xfcc30988fd0fc2 0x2fac5b58cb10e8e 0x134c05285ff0a4a)))) (q (q (q (w 0x32ec49440a98f1a 0x165c27380a90166 0x184c47e87e1016a 0x2dac658874707e6) (w 0x2942ff852517d6 0x1032054c78d09a6 0x10e406b80b31976 0x273a12ac5ff07e6)) (q (w 0x13845f183ab8812 0x1e340d881810aae 0x149405a84d30bfe 0x102600580a9014a) (w 0x156426d83ab1975 0x134c2ff878d0812 0xeae0528525016a 0x1bc0d386a50691))) (q (q (w 0x193c5e681830636 0x165c26984e70fc2 0x22dc14344098a4a 0x165c27385ff100a) (w 0x267c0cc87c88843 0x108418b87470666 0x2a43d684090756 0xeae23085ff014a)) (q (w 0x136412a8a4106d1 0xfcc3c683171976 0x156415d42558c26 0xaee29285ff050e) (w 0x1db415d843904a9 0x149405a80a90756 0x2b5c19b40a5814a 0x4243a340a994aa))))) (q (q (q (q (w 0x1e3467a87c884ab 0x11841a4831b0856 0x10ca15dc06f061a 0x1a62204c1110c2e) (w 0x1e7a210c06500be 0x6fc0d9834b07c6 0x2f8c1d0839d00f6 0x4400583b309aa)) (q (w 0x4a41bc846700b2 0x1f3c06b800b1886 0x1ee14987dd0202 0x1c43a38c4312b5) (w 0x1c620f809700ea 0xe8420f867111c1 0x1f6c0558166812f 0x136c35485b7019e))) (q (q (w 0xc3c1888a331462 0x1f3c2008403061a 0x10cc1f285eb07e6 0x1f5c3e581170206) (w 0xe741c4841f0766 0x4443e440ab8912 0x2ac23f844f0856 0x186420f86470c92)) (q (w 0x25c3f0839d0c72 0x2ae3e983b3097e 0x1fc03b823d0131 0x43c0888363052a) (w 0x11fc227842b0212 0x1e343b681530e9e 0xe8c1ce87d3083e 0x158461d850c819f)))) (q (q (q (w 0x1f6c28e85a10f66 0x192c47d85470f1a 0xa8c2f385d90bd6 0x5240a78433027a) (w 0x107c1d9878d0206 0x33c1d1839d0742 0x10e421440cf8c32 0x183c04b416787e6)) (q (w 0x185c3e4409799ca 0x33a151cce5037f 0x25c3f082a30156 0x339425d83b3098a) (w 0x25c23d87d2812f 0x52a04bc3790b1a 0x148c3d640ab8222 0x15c48240cf97ba))) (q (q (w 0xeac24142a3979a 0x25c1bc83dd06ca 0x102e2058b588757 0x140c215852913c9) (w 0xfe45f183a1073a 0xeac264840b0bd6 0x18641bc841f0c26 0x11d43e743ab8eda)) (q (w 0xeac3e881010817 0xb403e44d5819e 0x22a4286840d0096 0x179c09c813b036a) (w 0x53411585d50bca 0x183416f89530b5a 0x2e941d083a30fc2 0xf7451c83e1089a))))))) (q (q (q (q (q (q (w 0x4043e784d50fa6 0x107c3c683ab0fa2 0x1f6c067861906f2 0x1f4430988b48097) (w 0x119c22d87cf0202 0x12c067837917c6 0x134c3f88cfc836b 0x88403681a90306)) (q (w 0xeae3ed86190f5a 0x1f3c03d8cb106c5 0x64430987d10202 0x134c29483e30a06) (w 0xeac1ce83a10f1a 0xe841ce83d10e9e 0x12c06784c9036a 0x4ec621814880f7))) (q (q (w 0x8ac04c41b580fe 0x1f843068953036a 0xe843e9878d174a 0xf741f080710746) (w 0x107c025837900f6 0x184c0b341b58fb6 0xd9424181b50fa2 0x107c03d83dd1472)) (q (w 0x12e025809706f2 0x19ec54a407b8972 0x1eb42928766836b 0x24cc34b8547061a) (w 0x6d43f088f5068e 0x10a418d81030eda 0xf86309878d15c2 0x50406a80df06d1)))) (q (q (q (w 0x10cc0a48333012a 0x1e3446982a90206 0xf84227845f0c26 0x33c025845d08b6) (w 0x18641d9841f0fbe 0xde4241836507be 0x81a06ac07b012e 0xd1c186864f17e2)) (q (w 0x76c18d8333012a 0x253432d8a370292 0x139c3c6810312a6 0x1c422f86130b2e) (w 0x33c22d83e1089e 0xf7c30c83b30fbe 0x3543f0857d06ca 0xde403d848308ba))) (q (q (w 0x35620f804b012e 0x59c3a7892f0ed9 0x107c1d9839d07a6 0x354309807b0fa6) (w 0xde406a857f0096 0x1f843068a1281ab 0x3543e884bf091a 0x12c20f83b30f1a)) (q (w 0x19a2025c07b0fa6 0x2140a4407b9866 0x1f2206acd1500aa 0x116c06a81678812) (w 0x1d3c1e98be308be 0x13141bc841f02a6 0x101a103c3b30096 0x338436e80bf061e))))) (q (q (q (q (w 0x84404a848f056a 0x5240a5842b0fc2 0x40c06a86bf146e 0x1e343eb87cb02aa) (w 0x1c4048804b083e 0x117c228876d012e 0xf4c5f1846d0f9e 0x131425f824306f2)) (q (w 0x10aa038c2070766 0xe7424181030872 0x1db403883df06ca 0xde420f84bb040e) (w 0x13243d54071812e 0x1c603887d30996 0x169a04ac8911115 0x1ecc56782a913a6))) (q (q (w 0xe8404a87e111a6 0x132c2358be319de 0x33c1bc841f0766 0x12c3ea80710fb6) (w 0x10a206ac0970fbe 0xd9424183f3037e 0x107c06a83dd1472 0x35604b807106f2)) (q (w 0xd9424183f302cd 0x35426483dd1472 0x25c1bc841f00e2 0xd8c68e869a80e3) (w 0x1f244a6810d0bca 0xb7c0a7814d016e 0x11b45f183a10746 0x18641bc841f0f1a)))) (q (q (q (w 0x1c43e881010f9e 0x12c04b80cf0b2e 0x25e23a87d28097 0x2f8c22e88bf0f91) (w 0x1f6c16f867b15aa 0x12e1bc841f0096 0x12c3f08ba3012d 0x1c43e881010f9e)) (q (w 0x12e17383b3019e 0x1c61d0839d0129 0x2ae430e852f1591 0xa1a04ac6050bea) (w 0x1c0c66540b78ab2 0x12b42598be2819f 0x6fe342822c81ab 0x81e338860f165d))) (q (q (w 0x172c214831b09e1 0x354215421187ca 0xc3c200422d8206 0x2d629280b485cf) (w 0xcaa1d1c5770ca9 0xcae1a3834d0082 0xf7e24783b5097d 0xa6431e8c2f1315)) (q (w 0xf86310887d11a6 0x107e269852916d5 0x165222dc04b0999 0x11762de85c30cf6) (w 0x1f2225cc60f13d1 0x2d4421685ef1106 0x132e1998aa08993 0x321c291841f0f59)))))) (q (q (q (q (q (w 0x1d3c12180a089ab 0x245c1d983c90fb6 0x2f743d6806f0696 0x134028831b09aa) (w 0x136607389b089ab 0x13641868b050e8d 0x10b418d85d30692 0xfcc06a822d0092)) (q (w 0x118423e80590872 0xc6c1a440498206 0x2e4422c8cba845b 0x2ac4026874701ae) (w 0x18241c384d9085e 0xfcc02487dd0bee 0x116a024c1030872 0x4a206bc4a10cfa))) (q (q (w 0x40c02483ff01c2 0x3b465b40498872 0xe1e05287dc81c3 0x95222dc47d01a9) (w 0x11fc3ef4255821e 0x10ac26a833689b3 0x14c42de82551a0a 0x14263e987dd0482)) (q (w 0x152424481fd1741 0x1ecc4cd8b5f159e 0x151c0f385090fb6 0x1d3c26c88d311ea) (w 0xaec52683df0f5a 0x1f2c05283170faa 0x1243b684610fae 0x12c18686950fba)))) (q (q (q (w 0xfcc530845b0fa6 0x1be45dd40a588ea 0x135407042bb8dde 0xfcc3e48617085e) (w 0x1f4c024876d014a 0xd6c43486950fba 0x43c070445b86be 0x15fa22dc0a508b6)) (q (w 0x354087842b065e 0x29622d80a501c2 0x26a070c7030625 0x11b45f1808b0096) (w 0x1db4035874f00b2 0x4ec0a4445b8092 0x1d3c03f82550116 0x15fc024876d00d6))) (q (q (w 0x32bc3a3445b88b6 0x4bc45089c70102 0x2f8c0458149029e 0x3c43a7823d08da) (w 0x116c093812302a6 0x1f4c024876d0f1a 0x59a22dc0a5086a 0x116c3d689330636)) (q (w 0x1184024876d07e6 0x59e05284370fba 0x27e445080811421 0x10940a4814f0262) (w 0x16404d44258116 0x3c412a812300fe 0x28ac1178b4288b7 0xcbc3a384d580fe))))) (q (q (q (q (w 0x524219812f0262 0x1e34045842508b6 0x294024876d07e6 0xf1c3ed83b30afe) (w 0x1f4c0b383c90e9e 0x2f8a0b3c0a5086a 0x8f403f846d1152 0x224a22dc25500ee)) (q (w 0x116c14a44d982a6 0x108c20484d90e9e 0x1243b683f301e2 0x29421b84350fa6) (w 0x52c045880a88b7 0x12c04f4509829e 0x2041608141028a 0x142416988a10456))) (q (q (w 0x116c26c874f0f1a 0x29421a87d3017e 0x5160b380490eda 0x15de1a581430691) (w 0x29341a580450821 0x206c389458d8792 0x1aa428483b5059a 0x402280d30696)) (q (w 0x29c08d87d70f96 0x10cc212857e814f 0xd24404831b0fb6 0x16343a780a70822) (w 0x51408d811912a2 0x1e343e5816708b6 0x1243b683f307fe 0x1f7421a87d308c2)))) (q (q (q (w 0x29623e80a5086e 0x27a053c22f0569 0x12043ef409f810a 0x1214069c7d707c2) (w 0x35a052c0a501aa 0x35e05287e1086a 0x27ea0a2c6310425 0x43c56541678cf6)) (q (w 0x104621087128427 0xc62212c06d02a9 0x19b2018c0310706 0xe2c5294383818e) (w 0xfb41f788c48717 0x8ac1698a9e88b7 0x11861e38a6485a7 0x19422c6c82b1046))) (q (q (w 0x51a2cac98b10be 0x94409882750cce 0x148c67e87808b5b 0x1b6a2dbc7830ed6) (w 0x50c2a386ff170a 0xc340b4802709be 0x2f0452881428b7b 0x1fea2fbc02703ca)) (q (w 0x29ba30ec81908fe 0x3a439646238c02 0x19260378a9c8c8f 0x193e30a8333176d) (w 0x18b232dc1610f45 0x16dc3a4462d87f2 0x19b631989708b6f 0x19762f8865d04e9)))))))) (q (q (q (q (q (q (q (w 0x76a34dccbb09b5 0x2b444c3817305c6 0x1f0a171c6150a52 0x1f4224dca710936) (w 0x1a963e787dd0202 0x2b8a34dc5ff0d35 0xdf405046a98bb6 0x85a1bec22b0132)) (q (w 0x1be62c5866105ee 0x9942db80cb0b19 0x1984263849b0d4a 0x138c27c81690cd2) (w 0x158c269837f09b6 0xa041be86f903b6 0x9d412285db04a2 0x9dc30a82d917c2))) (q (q (w 0xccc00a81990cb6 0x191c0288055009a 0x191c00a847d04fe 0x17fc65d82e286fb) (w 0x13740b98476898f 0xb8c32e838104a2 0x2de429484d30c2a 0xdf426383fd0d52)) (q (w 0x66432d833300aa 0x2a92171c647002a 0xcc60cc86150662 0x32ec34d8ac703dd) (w 0x30521bec52709a6 0x11c44da43fd87d2 0xa64616447788ce 0xa1c53586a6898f)))) (q (q (q (w 0x149c1e2458d8aaa 0x58428b8a7c878b 0x2de44ae87ac82c3 0x10c022834b0b3a) (w 0x49c06180c90d66 0x159c28e81010f96 0x166415d863e8b3b 0x15bc1a4834b061e)) (q (w 0x2e142cd891e8b6f 0x2bfc45281830f5a 0x17ac5cc8b3b0a1a 0x44420485ef07ca) (w 0x12ec2cb87cb0fae 0x1aa624285670c2e 0x165c3d9859d0249 0x171455b86688b3b))) (q (q (w 0xdcc58c46f98c3e 0x8144c5472d91ea 0x5323d1c87d0ecf 0x1e2432d47ab8262) (w 0x1ece3388a168f13 0xb723f8c67b1555 0x139c1e242dd8cfa 0xcd62518334878b)) (q (w 0x4fa402c63119cd 0x17d449a413f87f2 0x1c625880709017 0x2c7a2aec6110ab9) (w 0x14dc2a9485f896e 0x21a61968a888aa7 0x30fa34bc6130d2d 0xb5c055488b8a26))))) (q (q (q (q (w 0x19b62f2866c8157 0x1532263c537098d 0x196c549454d8a72 0x224e0608c929123) (w 0x297a44ec4851139 0x1bc35548b59562 0x6be29081ae8d57 0x33f215dc9f70575)) (q (w 0x14844d048b78342 0x233616187f6918b 0x23ee3c280cb0fbd 0x17420f5c1eb09b5) (w 0x8c416680f11936 0x23f61f386211366 0xc340788bf118b5 0x40428788170462))) (q (q (w 0x1ea457c831b031e 0xc0c5c049298586 0x188447e85350a76 0xf9c20b849316aa) (w 0xad409b89468a77 0xc1c5e641378c6a 0x26ec00c8015001e 0x19e431885868c6b)) (q (w 0xaa42a38b948b0f 0x23ee13c88fa925f 0x24241e783d50c69 0x1934287857d0b0e) (w 0x198a0e7c1cf0cf2 0x7040cf843104e6 0x3c0168631093a 0xf3c1ea83190012)))) (q (q (q (w 0x15645f881730b86 0x7340e7850b046a 0x22120cfc6790a1e 0x70633c864d02c2) (w 0x19920e7c51717a9 0x19e4326816105aa 0x4041ff819f0952 0x160c23581ce82c3)) (q (w 0xffc0cf81c102c2 0x58623c81010952 0x1e54008800905c5 0xd7c1ad84d315f2) (w 0x70628e886e833f 0x67c0808161191d 0x58430c849b1606 0x67e20781010a1e))) (q (q (w 0x1e541d3846b0029 0x73e2698af916f2 0x323a11ac00f0c8d 0x126c581819f039e) (w 0x143c30c840f02c2 0x4b448641618202 0x2ee45c085d0825b 0x103c3ca8c8e833f)) (q (w 0x2c0c269849b0a1e 0x2c720e7c1010c32 0x134c3008bff02ea 0x323c0868c5682eb) (w 0x3244547819f048a 0x64461b849102ea 0x14d458781cf0012 0x70466a84e70c42)))))) (q (q (q (q (q (w 0xb0c1ff849b1606 0x40428783e70c32 0xc6c2b388fc839f 0x9ce57c8b790c2a) (w 0xd6443f8159102d 0x2c3c24882730fde 0x143c1f38c370a6a 0x9242e685c90202)) (q (w 0x23ec494435f951e 0xd7c3fb82830863 0xd7e0c8803b0586 0x159c141853b0861) (w 0x2be45bc86150636 0x1bba141c4e70586 0x1c5c5b38c370922 0x1fbc31085350ba2))) (q (q (w 0xd7c14187e30fee 0x143c1f382c31816 0x64427381cf0202 0x9cc3e4428382c2) (w 0x2d9c24886ef0e2e 0x1f2c3108535186e 0xa0c3eb87e10fbe 0xb0c1ff819102ea)) (q (w 0x584080850f07ce 0x1f120bac00909ce 0x9dc3d641918a46 0xa0e29182738f5e) (w 0x124412d89cd06b1 0x1d0438a83a30ba2 0xa0c44b8a8f02b2 0xf9c3108535161e)))) (q (q (q (w 0x139c0b081cf0b2e 0xb0c0ba81910076 0x4040ba8c830202 0x2c1c2a8417582c2) (w 0x18840ac873511ea 0xd6424883a282b3 0x148c457425b8e82 0x103c3ca876f0202)) (q (w 0x134c0ba81010a1e 0xe8e5f7876a86bf 0xd7e080852306be 0xd7c07a83230461) (w 0x1ef43ca87ee86bf 0x1f8c60e825a8863 0x225c06582830f2a 0x139c287840f0862))) (q (q (w 0x2c3c080852309a6 0x165c310853507ce 0xd7c0ba8161039e 0x1f1c3ca87f88863) (w 0x143c20785230862 0x134c0ba81610202 0x10c45f987868863 0x14ee080852302c2)) (q (w 0xa0c3ca82850f91 0x143c207889702b2 0x4043b884d30b2e 0xd7c21886210a6a) (w 0x14ec0b081cf02ea 0x5865e1825a82b3 0x103c0c887951199 0x5d4080850f09a6))))) (q (q (q (q (w 0x1dea0acc2c302b2 0x40428b8c8b04fe 0x9e4643894102b2 0x4040ac850b1916) (w 0x15544db899682b3 0x2b0a0bac5f90d0a 0xde44c7425b8a5e 0xb0c23f882484f3)) (q (w 0xd7e30b87ec850b 0x288a218ca8d1149 0xe344c5453b8722 0x2fb40ed438d871e) (w 0x1f122c1c5ed04a2 0x81427b4635993a 0x12bc5c747178402 0x221603884cc8f2b))) (q (q (w 0x21fa466c58b1225 0x1fda47dc4910926 0xcd441f48fd866a 0xa2c0ac8872866b) (w 0x21342468c1a9213 0xd14093490d9212 0xd164398101102e 0x24a648484c11099)) (q (w 0x150c09283410461 0x122c2438b3f0202 0x21941a280c91252 0x242442683e71032) (w 0x12bc5e5423190e6 0xad42c28bf512ca 0x1ea451382430fe2 0x1d8c28781c105be)))) (q (q (q (w 0x2424426823102a6 0x702118c8730202 0x21cc08082310cf6 0x205c19d88f08383) (w 0x242442688730202 0x7060e08877121a 0x6440e0828f0f09 0x311a0e0c8730202)) (q (w 0x83c522835b0012 0x2414522420f89a6 0x18c4099807a8463 0x70614581c080f7) (w 0xa3e31884af0cc5 0x85a19dc16d0595 0x14940cb83e300a2 0xd0633d89f080a3))) (q (q (w 0x12b4219840900f1 0x21fa1a2c3f90c26 0x101c20183e907d6 0x48465481268f53) (w 0x20662ed8582902f 0x1f6a478c48d0f45 0x12143c689071426 0x8ac51549098982)) (q (w 0x22c12a87ab121b 0x12d416f8be30a12 0x12c23e846d0e9e 0x1243b6878d02a6) (w 0x2422024c0a50fc2 0x2943f080490c1e 0x12e2e58ae68093 0x18f43e4861f1299))))))) (q (q (q (q (q (q (w 0x1b741de834706ea 0x12143e587d70e72 0x12343f084870916 0xbac33d866484ab) (w 0x12343f084850f92 0x17fc2c145098fb6 0x60c0c282750f5a 0x7e4284856709ee)) (q (w 0x1a9419087db0f1a 0x184428b8619081e 0x2b72284c48d0fc2 0x159c27b818317c2) (w 0x268c07884850a2e 0xc843e4861105d6 0x2f822c1c48d0fc2 0x9544a683f10d76))) (q (q (w 0x3c417585090b06 0x145c3ed89a30f92 0xc842078ce50fbe 0x12343f0848b090a) (w 0x10841de834a84ab 0x12c39c873b0dba 0x1234245848704aa 0xc8428b87cb0fae)) (q (w 0xfc2025c76d15d2 0x80c377873f07c2 0x2bf4278838b077a 0x10744c285cb07da) (w 0x1f2c3eb804b10f2 0x1f7c190876d0a2e 0xd2a025c40f19ca 0x1cec36e84210d0e)))) (q (q (q (w 0x13ca12ac3f10e72 0x27f2284c56d030a 0xf942164583863a 0x17d412d468781e2) (w 0x1aee65f82ca84b7 0x1cd41ac85511709 0x1cee24684c08e73 0x188447a84c70c81)) (q (w 0x1cfe2ff8a72898f 0x123447884c710f9 0x1f8408b82c90fbe 0x24a629189329213) (w 0x102a27fc08109fd 0x1a543ee87d302b2 0x33dc3a3440b9212 0x315c10485db04a6))) (q (q (w 0x2de457f8529083e 0x1f44088818f09a6 0x17e43ef49098816 0xb3415289b30be2) (w 0xfec085825304ea 0x5dc0b9874703b6 0x206468c42a58f1a 0x1a9c3ef89b3059a)) (q (w 0x107c61a8567054a 0x242429684d316f2 0x1f4430a878d031e 0x2da152c7e10816) (w 0x4444418c5b0bb6 0xc6c0378349061a 0x1f743c684d70506 0x2de29286950f5a))))) (q (q (q (q (w 0x1d1c0d8817d14e5 0x2f8c2ec83fb0aae 0x193c05a83450812 0x262c24284d30a4a) (w 0x2dc280852b0fbe 0x165205bc567014a 0xc3c10e821f135e 0x20245af85a10636)) (q (w 0x1f4c22783c7122e 0x2943e781170fae 0x2c5a1a2c06f0d2a 0x262c16684850222) (w 0xd1423d87df1366 0x159c05b87db18ee 0x1f743f0840b0fa2 0x2de34a82a50f5a))) (q (q (w 0xedc45284510f25 0x143418d832d1252 0x134c30a87cb0fae 0x1f443d686950fba) (w 0x2e14452441f8976 0x138a2cac3b70b3e 0xc342a384090bb2 0xd2c15785a10636)) (q (w 0x247c0d381690b2a 0x12ec242841f0306 0x1f2c3eb83451316 0x11543d6806f09a6) (w 0x1f4405287cf0506 0x24a21a2c6950fba 0x1aa45c2831b0b32 0x1eb43e587d7114a)))) (q (q (q (w 0x2943e784550c42 0x15bc34a87dd0fa2 0x102c15280b7068a 0x55a20fc4bb0fc2) (w 0xd6418d86c50756 0x52c09583fd0b6e 0x21f416681110946 0x1f5c25d859d083e)) (q (w 0x1154310806f0f96 0x1f6c3d683450ade 0x2943e780b70506 0x1f743f0840b0fa2) (w 0x26ba095c695054a 0x113c48b83e10636 0x1eb43eb812b0fa6 0x1f8420587d1014a))) (q (q (w 0x1f6c08b8695054a 0xc6c4d784be8257 0x1f4c22783c7122e 0x1f6c09587df08f6) (w 0x102c3e880a50f5a 0x45c34a82a50fc2 0x1b3c1c687388257 0xc4435381710fbe)) (q (w 0xd240b481dd061e 0xc6c0d381a91252 0x149428285030306 0xa0c037812b0b2e) (w 0x1f2c3eb84d3016e 0x1f4405287cf0c2a 0x1eb43ee87e10816 0x51a05bc695054a)))))) (q (q (q (q (q (w 0x2e342a6412b91ae 0x2f7a0b8c3df11a6 0x14942ae40b7816e 0xedc1df85bc83bb) (w 0x1bc4948649034e 0x141418d81830202 0x18543e587d715e2 0x1f6c26987ad016e)) (q (w 0x1f743b68ce50fbe 0xa0e13e86950fa2 0x1f4c171867d1009 0x241448b80110012) (w 0x1f6c13e87ad0636 0xa963c680b703ba 0x32ec3a386311285 0x69c0b484e10af6))) (q (q (w 0xa9426b81830332 0x1854141858900de 0x2dc0ee84d30f5a 0x1db435285ff0f1a) (w 0x1972141c27d0d2a 0x1d1c12983f7020e 0x2dc2ff84d30c2a 0x278c25787a4820f)) (q (w 0x1d3c27d8589020e 0x7743ed8283116e 0x1a942ff878d016e 0x41e13e87ad0d2a) (w 0x17fc65d8b0917c5 0x7d60fa88a885c7 0x138c1868809012d 0x18c448982e303ea)))) (q (q (q (w 0x1f40b482191286 0x6640d3891f0e8e 0x41c2868183032a 0x1d3c03784d30c2a) (w 0x1db467287db116e 0x17fc3c680b703ba 0x9f43d686950d4a 0x151c312863c812f)) (q (w 0x87c36384e30d3a 0x247c4358169043a 0x16242868183034e 0x1f7c3ed84d30fae) (w 0xc5c00e806f0bfe 0xa5c1f28a74803b 0x60c336897111e6 0x139c0b4817d034e))) (q (q (w 0xe142bf410789a6 0xc5c00e810709c6 0x134c30a87d7012e 0x1db467287db00de) (w 0x1e3405b81dd0fa2 0x1eb434a86a50bfe 0x14fc3e9401d84fa 0x13e41528917074a)) (q (w 0x1eb4141801d0636 0x7743ed876d04fa 0x77463b878d016e 0x2dc34a87dd0f1a) (w 0x1a6a00ec27f04fa 0x1a541c340978ac6 0x337421187be820f 0x24a43e984a10cfa))))) (q (q (q (q (w 0x1f6c3b6831b122e 0x9f43d680b7003a 0x33720fac6950fba 0x128433e821f8222) (w 0x2dfa141c0b7003a 0x7d4141844f096a 0x2dc00e81070d2a 0x12d405b816704fe)) (q (w 0x2dc175801d016e 0x10c1f780f6803b 0xd644c288790d6e 0xd6205bc3bd097a) (w 0x2efc3e840f78716 0x2bb2083c31b0f3e 0xdcc31e41f58c22 0x1a146144283897e))) (q (q (w 0xb8e13f844e854b 0x1a543ee827f0095 0x10aa1a2c01d0faa 0x21419b82e385c6) (w 0x124088814f0116 0xf1c3a783450fa2 0x130426284850792 0xb5c34a84bb003a)) (q (w 0x113c2648d10870f 0x7434a814f04fe 0x12430b82d70976 0x34c3f040498222) (w 0x12424284b501aa 0x2dc08b804a8093 0x22341c583c707da 0x1f2c3eb84bf10f2)))) (q (q (q (w 0xe1c00e87d50a2e 0x1a543ee80490fa2 0x1be457d8ccc8097 0x12341a287e10c22) (w 0x1f7c0258485097a 0x1f4467281010f3e 0xb5c3e587d70092 0x1f5434a87dd0a2e)) (q (w 0x300a024c387003a 0x1f7400e87d50a32 0x1fc4231404b8d2a 0x1f4c025840f0d4a) (w 0x37205bc6950092 0x18f417c85f70432 0x24cc31088d30552 0x5642cb8321110e))) (q (q (w 0x1db416b80b70fc2 0x11ec3ef87d504fe 0x1a3c025827d0f5a 0x1f7400e80490fa6) (w 0x60c16840b78d2a 0x287c10c89f90352 0x9f408887ad00de 0x12c347878d05ae)) (q (w 0x1db43e9847b0fbe 0x12405b87d104fe 0x17845f687ac8097 0x34c06b87ce81a7) (w 0x12842ea85e502ba 0x1f4402587e112f2 0x1f4c3c6868f016e 0x10d43df404b8092))))))))) (q (q (q (q (q (q (q (q (w 0x1eb44d189330fa2 0x60c13a827d01e2 0x17a427884f70b96 0x199445f81070ace) (w 0x12c646861105b2 0x1243e9801d0faa 0xf6a05bc6950fba 0x12c05287d11a3a)) (q (w 0x1a5402487d3003a 0x12a433e80b6814b 0x1243e980a50fc2 0x289448640a597be) (w 0x2c343ae88b70e9e 0x199466e85d50c66 0x19f440284a912f2 0x14cc15b87e105b2))) (q (q (w 0x294352827d0f5a 0x1f6c02487d30f1a 0x1f7400e804b191a 0x152c40e401d8d2a) (w 0x12e3f882a28093 0x1742052c4891359 0x1941a640b78826 0x18cc113829481a7)) (q (w 0x35616f8b3905f2 0x1f2206bc3650289 0x12944c6401d803a 0x51615f801c820f) (w 0x23b20aec7990569 0x18c433142278742 0x244435a42758c1a 0xafe16d82b4856f)))) (q (q (q (w 0x8ac11b88a10f55 0xb4613b801c846f 0x20ba1a2c98912dd 0x35a1c3c83f0382) (w 0x36c32340d78956 0x32c0d643a581da 0xb6c2ac8b288757 0xf121edc2ef1142)) (q (w 0xb1433f43c58afa 0x11fc161882a87df 0x102e15589d887fb 0x1022209c3e50805) (w 0xeb40a3441f8966 0x9241b343ad8296 0x44c085864686cf 0x1e1c1e088308217))) (q (q (w 0x21040ac88308227 0x24441f4891c8783 0x19040f38403080e 0x289a211c6211262) (w 0x6fc2e14463858a 0x129634285250aaa 0x21e0c98087042d 0x2e540c9c1e504cd)) (q (w 0xa1441a44c9855a 0x13ee6608832850b 0x164a29fc94510f9 0x15922bfc68b0cee) (w 0x17d40f784dd062a 0xc560c0852709a6 0x2ae433b8b230ff1 0x134c05d85670fee))))) (q (q (q (q (w 0x25c5be45958a4e 0x1fa42ca87ea812f 0x132a2cacab90d1a 0xdf203cc33300f2) (w 0x2cc5be8cbb0066 0x1e443487910e6e 0x134c293829107e6 0x29742bd40338c0e)) (q (w 0xce29384d30066 0x1a242d580bb0fd5 0x196203cc52709a6 0x7445eb859304ae) (w 0x1e42b28289039a 0x13741c08b7d07f2 0x2c55c85f503de 0x149c0048a45065a))) (q (q (w 0x1654148860709a6 0x2ae4196857e8167 0x149c0048a450b2a 0x7be148860709a6) (w 0x2743a882210b45 0x159c0f78209042a 0x14842a3802f0056 0x15941bd87af0fe6)) (q (w 0x5f40d88ab900f2 0x134c29382910bea 0x1faa017c0b302fe 0x134c01780bb0d1a) (w 0x1cda017cab90a4e 0x14143f5819716a6 0x134c30380bb17ae 0xbc14885950a4e)))) (q (q (q (w 0x1a8c0e6818080f3 0x1fe4107862112b2 0x181c2cb86770512 0x2ae429384d30bea) (w 0x165401982910fee 0x2ae444f8079005e 0xbc3408ab8805f 0x1fa414482c8805f)) (q (w 0xce0178445086e 0x2df40ea82570c59 0x24522896712b2 0x33ec26989770016) (w 0x164c0e681b080f3 0x134c03c835b0abe 0x2762378b7c80f3 0x1e4452b8a630be6))) (q (q (w 0x2cc2c680788167 0x17d430382910512 0x149c26980bb0976 0xbc0198cfb087e) (w 0x1e649384068067 0x1fac220843b19f5 0x225a019c02f0066 0xa24059c7e717f2)) (q (w 0x110421d87e9088e 0xd820cbc02f0fd6 0x18c404b41d5818e 0xfd20f7c7911226) (w 0xc540e8809704ae 0x7bc11880110012 0xa4401985f50c0e 0x162c52b864d078a)))))) (q (q (q (q (q (w 0x149c26981970176 0x263f482930166 0x460e883850361 0x440ed856300f1) (w 0x134c05d858b0bea 0xc3466340118a4e 0xf1c5fc801111d2 0x10fc21b876f0fce)) (q (w 0x149c26985f50012 0xa443d7802f0f22 0x65c32683c50fe6 0x134c68140098066) (w 0x243fc81970a4e 0x164a008c0330fee 0xd6c1bb857f0b86 0x6c401b81cd0632))) (q (q (w 0x233c2fa8925189e 0x443f484370d46 0x17d400487f90c42 0x2ec01987f7005e) (w 0xa4429384d3032e 0x3045ae40098512 0xe841ee401184c6 0x261408008805f)) (q (w 0x9d2019c39112ad 0x30435d4079893a 0x3a04bc817018e 0x190a059c46b08f2) (w 0x337c0a040bb8196 0x6c604589c4832f 0x191a0f7c4b50d2d 0x162454c4105820a)))) (q (q (q (w 0x4160828a46841f 0x3f608280fd148d 0x532082c10313ad 0xa8210ac08905da) (w 0x4bc10a824d0566 0x311418340d981b2 0x5411a40b38166 0x11e4622846b042b)) (q (w 0x85600c82148463 0x238211ac6271149 0x26b212bc5890962 0x120410a42898ade) (w 0x245c43742a188de 0xc5619185768567 0xd861568c210c7d 0xdde1fd81090859))) (q (q (w 0x1daa1bdc60912e9 0x242c630437d8206 0xaf400e43818e9a 0xe162a48cca857b) (w 0xf7c25f8489169d 0xc5c4b143a1878e 0x183c3c58a12878b 0xfd61218ad887bb)) (q (w 0xb7c25a8109084d 0x10fe575842a884f 0x143c24d855d0a15 0x32c20988988883) (w 0x26d423e87b5089e 0x9fc3ca801d0ed6 0x12d4088827710be 0x1ebc16c84bb1026))))) (q (q (q (q (w 0x1e2c220810084ef 0x204c3e187b70f5e 0x12dc651444184ee 0x289c04180a6888b) (w 0x12fc0a983b30e9a 0x1fc424289b50982 0x29e3c5867b1426 0x10362ea85e70819)) (q (w 0xb6017802d0cd2 0x1fc5158099089a 0x111411b8a7701da 0x11f44da84b70116) (w 0x29c3e0893b0e9a 0x1ed4459811708da 0x184416c82770882 0x204c3c584bb0f5e))) (q (q (w 0x10243db402f8f8e 0x1ed41188159074e 0x2b5411840a788ea 0x179c053866484ef) (w 0xb6433e897d0952 0x1ee42cb87c70c22 0x29e40987c3005e 0x110603280c70245)) (q (w 0x12a433e82770999 0x7a4136427785be 0x76c09c85d50bd2 0x338c30789c101aa) (w 0xad43d5814d1186 0xb741d783a70f6e 0x11d43da823102b2 0x29c25482df0cca)))) (q (q (q (w 0x19f440987c30f16 0x165c3e3802f0f72 0x1f1c3f88476814f 0xbc3dc80a70f82) (w 0x1edc25083dc81ab 0x1f0c06a87b502b2 0x1f1c01787b91026 0x72017c0a70f82)) (q (w 0x2e3435a40a79176 0x1edc46088f10506 0x79c32687bd0f62 0xbc310863d0c82) (w 0x15c44ef85a681ab 0x53605a850a8273 0x347c38881d109a9 0xea41c0878b0e32))) (q (q (w 0x102418d832f073a 0x1f20f4c3f30966 0x345216ec0a11456 0x2040a88099009a) (w 0x345416e41518a8a 0x4cc0a342dd8a8a 0x2841ec8cef1142 0x54416e804d00aa)) (q (w 0x1e2c2a283810486 0xb72026c31b022e 0x151410c814f00aa 0x121408b838116be) (w 0x171432982cd068a 0x1f042b4831b09e2 0x13601787bb009a 0xd641808c1d0805))))))) (q (q (q (q (q (q (w 0x17c47b8489091e 0xd1c1a5830f0622 0xbc3d887bd078e 0x190450a88f4828f) (w 0x123c24486210e5a 0xb7429587c485bb 0xffc01787bd0f62 0x159c46d43458f82)) (q (w 0x12943e2898b11ea 0xd1429284bf0766 0x1e2c0a387c10486 0xc6c017804d0702) (w 0x134c228869a828f 0x1ef43d8891d0a4a 0x5c21a2c7c10a8e 0x122440d898b040a))) (q (q (w 0x234c0f3834482e3 0x1ed41ef872d11ea 0x13418d802f028e 0x139c0b880d5065a) (w 0x234c0f3804d07be 0x12fa026c02f11ea 0x1341e38385164e 0x1ef43d8872d11ea)) (q (w 0x18d40a3802f0636 0x32c01e404d828e 0x3563128366807b 0x26e2077c0ef0039) (w 0x2ba42084171896a 0xd9425580a8868b 0x116425989b48153 0xe062e7836086cf)))) (q (q (q (w 0x26da1c2cae90841 0x17fc05c43af8baa 0xf76175828e8173 0x10462b889db0b4d) (w 0xaac223c2470021 0x219222cc62112aa 0x79417444778a7a 0x24441df834c83cb)) (q (w 0x67c057841a85d3 0xd0c34c871708b6 0x10440d78afb067e 0x188429181c7183e) (w 0x1dc403380610736 0x26b447a419f80de 0x1bc3b8839b033e 0x1a7c057815e833f))) (q (q (w 0xcfc02486e10dbe 0x105c64c87a30832 0x67c1ab83ed0922 0x1dc403380610c42) (w 0x19f403840af80de 0xb1c00e40719a16 0x5e60bc801c82bf 0x720cfc28d0039)) (q (w 0x180400e41c784da 0x3ae075801c84db 0x72072c0e50039 0x180c00e428d8bfa) (w 0xae615c801c858f 0x720bdc17b0039 0x96414a417f82fe 0x60612c8180852b))))) (q (q (q (q (w 0x721abc8e30039 0x29ec00e424f849e 0x936126801c8833 0x334a20dc2591801) (w 0x964551445b84b2 0xb2612c82c8893b 0x720f6c25903d9 0x36400e42598c46)) (q (w 0x10142e78270803b 0x2a621e80a881b3 0x6ae28f82210355 0x194c43e83971149) (w 0x14ec1a544058c42 0x313413344a5871a 0x9fc3f444cb819a 0x3e2282c77709ab))) (q (q (w 0xe5c54684950d62 0x372293c87d1366 0xbe43db821902da 0x1fa433e82d904fa) (w 0x14f641084cb0552 0x4cc2aec4791439 0x2a3424a814b0712 0x1c9c102898b090a)) (q (w 0x3e435786b70396 0x14f41e08527059a 0x20dc25d84cb0556 0xc23d838701e2) (w 0x141441080cd0002 0x247c02187a8840b 0x141641080cb106e 0x24a2293c3b70b4d)))) (q (q (q (w 0x1414293838f0726 0x9f43db851f0432 0x65441a438f8fd2 0x17343a58bd913da) (w 0xad413181f9048a 0x147c1c782f90552 0x3c43ff8799106e 0xb6433e80cb040a)) (q (w 0x1fa4410827d0f6e 0xe3e54d855c840b 0xb6440282051076 0x108a102c7e90cfa) (w 0x20dc23c846b1492 0x32c23d83870ffe 0x229415d43939042 0x1904201838907d2))) (q (q (w 0x165c31084bb0462 0x32c3ff883708aa 0xe4c23d83871042 0x132459582050782) (w 0x11ec1c388210196 0x81413e87b6840b 0x9dc1e042058fd2 0x45c2258597040a)) (q (w 0x9fc3bb42058c32 0x8163f482d1040a 0x175c0c1899d09bd 0x5a42a385a70696) (w 0xf2c45b81a9061a 0x1b44ca81ab0f9a 0x14742cb86190442 0x264c1a541ab8342)))))) (q (q (q (q (q (w 0x37c01c42778352 0x37e0b582668073 0xf0416c8805071d 0xb4413f87770726) (w 0x1fa4102883b0d1e 0xad41798c12840b 0xe3e23a820485e7 0xe4e236847d0429)) (q (w 0x2342225c0c71845 0x276c0de45058116 0x7cc2d18b850532 0x188457d89b3172a) (w 0x214097835c837b 0x11140a7814b0ee6 0x18441758c2b00f6 0x5b44de407b8cb6))) (q (q (w 0x183c510412f969a 0x18c4255865e8297 0x28d450941f38c1e 0x2e52255c7971062) (w 0x5ac15681a503c2 0x17a401a81c6834b 0x1a144cb817506fe 0x20fa0bac26d028a)) (q (w 0x20bc426852791fa 0x6422aecca70a7b 0xb0c0e0419184fa 0x9fc4ae87848383) (w 0x1fdc0c8827d0f8a 0x1bc13f87788323 0x1fac3dc85230352 0x11ec602456388f6)))) (q (q (q (w 0x7f410081910ac6 0x1a6436081568323 0x158e250888483fb 0x342a2b2c16b1789) (w 0x40c219457f86f2 0x12fc20880a48b1b 0xaac47a83df014b 0x18841e3851d11a6)) (q (w 0x16564a5883c8b27 0x19ec16f815d05f1 0x2b542578a1c8b3b 0x57415344af87b2) (w 0x16744fc82510c66 0x1d5a0aec2d90f32 0xbca128c77714b6 0x289c25782a911d6))) (q (q (w 0x94416c867b0f32 0x187c54884851066 0xe3c0ae85850cc2 0x184416c883b0cf6) (w 0x5742c28949107e 0x1fa426a883b0cf6 0x172431f415d8b2a 0xa9e10e8c1684a3)) (q (w 0x137a02ac0551351 0x6a179c55902f6 0x105a257c7431102 0x122c2b5832712d2) (w 0x122e541816e882f 0x18d22c2c9a70e99 0x134c4a745958382 0x2e44da459d8c2a))))) (q (q (q (q (w 0x2a6a05cc50b029a 0x1bec167459f8cf2 0x2e943dc416182c2 0xaac32045a388ea) (w 0x168c0b084c70b4f 0x23c43d887bd0642 0x1234310828310fa 0x11d43dc85950a76)) (q (w 0xaec60c826282c3 0x1eec287859c8b47 0xe241da81d315fa 0x173c1f682d10b46) (w 0x58446f841d0f5e 0x188424685670506 0x165420787b11646 0x71a0b0c4750f72))) (q (q (w 0x71a0bcc15f02f2 0x58401743b582f6 0x1656326802e82c3 0x2e20b0c1611165) (w 0x16760b087b708da 0x167402684090529 0xa0c24285930f82 0x5843db83f30c32)) (q (w 0x1ec401781170c42 0x206a2cec4750f72 0x247434e8a310ece 0x15441ef87310e66) (w 0xa540f489b48aa3 0x18643d882bb08a2 0xf7c08b81610f6e 0x1eba0f4c4750f72)))) (q (q (q (w 0x7a424282bb8812 0x5843db83f308fa 0x7a623a87b9009a 0x1ec40f485930f81) (w 0x23d20f4c4750f72 0x16740f4851d0aa2 0x1ef43d8802f055a 0x188432084750f72)) (q (w 0xbc31085a7005e 0xd24186896283d3 0x4a418d85d300b2 0x2e408181051562) (w 0x11f423687c1136a 0x1dac21c80e30b26 0x1edc1f987b103d2 0x11d43dc802f02c2))) (q (q (w 0x5860f385508173 0x1f1205cc0b904e5 0x1f0a05cc0b908fe 0x25ba05cc0b91026) (w 0xa640b041e98926 0x21f432088f50506 0x2c4c2d441618c42 0x153c28e8b5e8b3b)) (q (w 0x1b6c463873103c2 0x137401b831906de 0x32e22a7c54709b6 0x5a406c45a3878e) (w 0x32c26d84dd061a 0x22cc0a3840881b3 0x2e43da88830bde 0x51c27e82e2828f)))))))) (q (q (q (q (q (q (w 0x2424280b90f72 0x4fc19b41478a1e 0x4fe304843b06f6 0x15a42088b4b0efd) (w 0xc3c1de834685c7 0x1a7c5c4892086f7 0xd341f5801f023e 0xc3c1de8b3b12a2)) (q (w 0xc940f387a9123a 0x123c32082dd11ea 0x7e31085170912 0x7ee4ed81fb0efd) (w 0x4fe0048365027d 0x1ea21b2c17f038d 0x1ef405f84190076 0x2a0a20cc0b90f6a))) (q (q (w 0x9c0b783e9061e 0x32c4968403080e 0x1ef4139c27309fb 0x188432081e70f62) (w 0x2e43da802f11ea 0x1f144da83890746 0xe8e23d847908d6 0x120c5c782d70f5d)) (q (w 0x1214460836f0206 0x79c15581610aa2 0x193446988f50b26 0x2e43d887bd005e) (w 0x1ee431c88130f86 0x65a241c76b0746 0x29a0cbc03106fe 0xf7c13940a78906)))) (q (q (q (w 0x1ef446988f503ce 0x1ee405c87b50f62 0xbe01780a70746 0x13f418d837d0865) (w 0x7841bd85df0bd6 0x32e41d08b5f0a9e 0x1ef43dd85330ad2 0x17e40e087b70f62)) (q (w 0x12fc24484850f8a 0x16543e383c7005e 0x1ee43e185970936 0x29e05c87b50746) (w 0xfac02080cd0e19 0xdec20388090656 0x7861e3830f05ce 0x140c3d78111028d))) (q (q (w 0x184c0f083a10ace 0x29c27384d3065a 0xf1c25f88130936 0xe8c3dc87b10b2e) (w 0x2e43da81c10f6e 0x26d41c485950f8e 0xbc3e2846f0902 0x5f402d8584814f)) (q (w 0xc943d783090696 0xc3443184e30076 0xf941fd84010806 0x17e43d8878b0866) (w 0x53405a87bb0aaa 0x7043db80a70f82 0x1f142378481136a 0x1f0c25f8485005e))))) (q (q (q (q (w 0xe8c3dc80b90f6a 0x24ac02d8862828f 0x138c04d81690e9a 0x52418680590276) (w 0xe741d483470696 0x17e43d881470636 0x29c3e0814d0aaa 0x1f142378481136a)) (q (w 0x121401781c10f6e 0x2e43da87c3097e 0x13d202dc3a30f72 0x10cc18d834b1666) (w 0x1eec02d85eb099e 0x29c3e0814d016a 0x12044da81c10f6e 0x121401787c508de))) (q (q (w 0x1ef45198a310dae 0x2e43da87c3097e 0x1ee42ca87c70f62 0x218c3d4405b8746) (w 0x185c088805a8137 0xbc0e087b70f5e 0xaea02dc0b90f6a 0xb9c1bd83e50636)) (q (w 0x53425f848500b6 0x15d41d187b90f86 0x2d43dd85950f8e 0x12044da80a70f82) (w 0x7043db87c508de 0x16e05c87b5005e 0x9a4081895b0e21 0x22c3b5803b0277)))) (q (q (q (w 0x12f4519803d0136 0x1ed43d887bd090a 0xef41d983890172 0x1daa01ec3c90e9a) (w 0xec4026832f0276 0xf243a684b30116 0x5342b3805b0766 0x7043db80a70f82)) (q (w 0x1f142378481136a 0xe8c3dc87c3005e 0x13c202dc0b90f6a 0x19442e285c70672) (w 0xf605c87b5007a 0x100c19288631465 0x17142e384f105ce 0x4f409882a48277))) (q (q (w 0x32c3b58103075a 0x1e2c3de83250f52 0x11bc24089b50712 0x26a09ec0b90f6a) (w 0xd2c27b8a33007e 0x194c166813d06f6 0x16c01e84bf0276 0x1ec43de87c3029a)) (q (w 0x1eec1c483a30f72 0x26d405387c1016a 0x1edc3e2846f0902 0x2e43da802f0382) (w 0xf640985950f8e 0x178c026832d0a15 0x2af4388817f038e 0x1dac227824f06ce)))))) (q (w 0x5142fc81c10f6e 0x1f0c1ef803d0832 0x2e43da83a30f72 0x12044da85950f8e) (w 0x2fbc01787c508de 0x2f9026 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(4,2040039),(7,119860593524869),(8,163426221028544491710826356742),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(14,9408839365779455615028),(15,172884214037719771400895155008103600635950),(18,139649050722388),(22,23295425663328979656730324974697896842064867434629),(23,1376296),(24,14228693133),(25,311992929939422362203088019522),(26,116561924366485),(28,7231862351355404419205),(36,563012081197359145),(37,140203907670230),(40,72846562322396472862433415),(42,9076694405056833142919),(43,140203907670151),(46,391835709717291015),(49,238713322386694149),(56,9408852906269715587225),(60,9445881510652964200638),(61,5172628539734697185774288241721464),(67,71938096854073946101915783),(70,5192893617573409778599405383106694),(71,571993285661066193087746924678),(74,77380661420850669992739022),(75,123615875086331373792002073),(77,119989798689344425724125190),(78,139102047010998),(79,936845489248239751),(82,172884214058004657791356654383473143332922),(84,77078097834468499038855321),(85,122060220588186),(87,314474553374970567414339936265),(89,1013423179212013702),(90,132506655056079),(91,4501446954582133850135),(93,391859900382388246),(98,5704687635),(103,14647183215071488213062),(104,3099161102320341663748),(105,468418346275250181),(106,4612127419023585878035),(107,77380661402831324217827543),(108,73753182904654534634020889),(110,544961945942655001),(111,270245117720600596),(112,1787975236655292420),(114,84122639835188),(116,80273342496881),(117,10000310324),(119,14295408692),(123,8275485593014081778220100504617026),(126,594281042514392541241344729220),(128,66527433515093),(130,972895730905170073),(131,9445881516150522314959),(133,1080982120351064196),(137,76774611649632621593542664),(149,628941248031083339339705532558),(150,10404535664758481174546),(151,84566322337542999411057872516837757148457970239315986),(155,986391135013683362),(156,4685981958661032509487),(159,136904298946775),(161,1459212464192790532),(162,16980090932),(165,9408839394920943370390),(168,1035937327514755217),(172,123703179010133),(173,8389009453),(174,140202094755926),(175,12684992564),(176,38388006963244342576922690),(179,1148550411634589886),(183,1315075283132653572),(184,77380661402831872966623394),(186,1139543211104305204),(188,9002812843821622140980),(189,11611185204),(191,11074052148),(192,774711505958502453),(196,32038674249289998237229062),(197,30830043577577798159613956),(200,558512880690389039),(201,490925348289355796),(203,9298167936027599536276),(205,819750800968704134),(206,1035923583082487942),(207,16711360564),(210,38388006927186405009727526),(213,1107952036370259985),(214,68723503702036),(215,8032148673972105493696688343695401),(216,932341891499958408),(218,1148555360108077278),(219,68726724976693),(220,7859105688658675564677),(221,67625804152854),(222,314474553079809162984198832194),(223,139104395600034),(224,8322211925),(227,9002857882567748780084),(228,876630),(229,1769972931565568044),(231,1144046254868324437),(233,572024229798355023),(234,2150158270771006118239077379776518),(235,508967238012370989),(237,102266259734690),(238,1148550411634270370),(240,18777455063629804117056425609992355893),(242,38387859393793699971702821),(244,4686022496006085206095),(245,77380255511403608961171629),(246,851272699623800885),(247,9408879927867479441540),(249,1153061708313092311),(250,5172564151739347282571593406758982),(253,4685968447862754123823),(254,29016654789597514235428868),(258,1013427578130604118),(259,1148557007630491810),(263,9445881510652964102334),(264,609133602681357481412095959123),(265,9076798001593970188423),(266,131956026753228),(271,77380661375799829842084023),(275,77078097798430905121358003),(277,102266460979345),(278,109408386842632),(279,1085481871150817420),(280,16107970766),(282,2576170584953502769928000296812610),(283,999896434928132238),(293,14351972260597132320786),(294,1148513574035144756),(295,14429610036),(296,68726724984883),(298,1405099412452998472800808536914027672087240722),(299,77380661434359820211380431),(300,1085495068713132084),(301,136905372737751),(309,122058542899350),(310,2007092),(311,140204511797463),(312,382835108740366361),(314,9445881510652762874046),(315,4990062091780815244786372289306632),(316,1153045214162247885),(317,29140346839060),(321,563017030140936269),(322,139103657705574),(323,1099010816069132484),(324,2576175538829833561149505236582446),(325,16913473660),(326,16980549684),(327,1153061708849963198),(330,1116992774421545013),(336,16980508878),(337,1148550411634524366),(338,9335137973273452036258),(339,4169432591649823121449),(343,468418346275381273),(345,76171181631376703397109785),(346,12685000866),(347,20771662150581448055358514477337526316),(348,139100906020916),(350,1548340),(351,12819341474),(353,16979255381),(355,16443416628),(356,1139537709519003701),(357,1842008532686258180),(360,1499188),(361,797226204553945230),(362,140200551743650),(366,2576175538527417616290962947489858),(369,4685981958661636489263),(370,140202632241302),(371,5704925261),(372,4612235519711314026504),(376,14295875717),(377,1085495066699866164),(381,80273342496835),(382,1010193228048634083570570797104),(384,32039670540121858879045636),(386,887298196832829572),(387,896305396087570564),(388,950348591616016516),(389,124804368744580),(393,1459212463857246212),(394,97926828703411642344464388),(396,116561924366468),(404,4058752127208035393543),(405,98531291680774055686422596),(408,9408879933364500881543),(410,9298172440176042672214),(411,126457663250566),(413,123615100264526885496700934),(414,468422194566078471),(416,9408924972660920287408),(418,2150190460839210879395576554921993),(426,66527634972742),(427,16643981364),(428,15053020595190753755202),(430,923326993851793540),(431,135805122830438),(432,563017027187785773),(433,932334193106534532),(434,9002857882566674915380),(436,986377388634980484),(437,68723436593188),(438,15101182115),(443,1108007568621101203),(448,563017029201076269),(449,14499438108649850052614),(450,14647178713120188342281),(451,138552828133500),(453,468430991934496847),(454,69827377635407),(455,123709420413014),(457,16107872462),(458,38387453479846891496267846),(460,1842030525603495980),(461,69826572378191),(466,131955690741894),(469,562996686692458521),(470,113812205420694),(471,138004548583588),(474,9002857882568352759860),(476,508963388580823108),(477,14647106646730057334788),(480,9371959417022582866041),(481,4685981958661636407358),(482,9002984003701568602245),(486,2271892347914856037619194541916176),(493,77380624486820780615131298),(494,1153061708849963191),(495,8523620431),(496,572025879267098676),(497,1071984270166769830),(503,139104932995284),(504,13503584177088541343790),(506,1085481873164083336),(510,139104327958615),(514,2576175536713659888931101622157374),(516,999917328870719671),(517,8389091381),(518,1130522268021588116),(520,4686022496006152257583),(521,14160666644),(523,4169432591650964299855),(525,8855121764102300934165),(527,968389382498730167),(528,1787965337627672585),(529,314474553042897647792007168020),(530,1297059234885861385),(531,17114521747),(533,999917878962077846),(536,2150173131189781296628164591108116),(543,614085967522769794242440265878),(544,29138736037893),(546,1148531717184864401),(547,163426221249918931394223087622),(549,238718270792998917),(554,68727060734029),(556,2576175538828173128982547298197510),(557,9334737104521325355032),(558,596758434119235748101247860910),(560,14966202465),(561,1153060609002553489),(562,66528037576771),(564,1153025970024071330),(571,8322375764),(581,2150158270771006118234130584215556),(587,19663732835),(590,75264524619575473329963061),(594,572025879132758024),(597,9076883569987023781972),(599,376377903048437385686906208264),(604,9408924967162288111778),(611,572025876381073454),(612,572025875709927444),(613,46733271146501),(616,26106183779),(618,14362550358),(619,1044962120432017574),(620,53327991848977),(623,129757942939812),(626,70126220757660545743331415),(637,139103255052384),(638,262468980880156771362684600345),(639,1085481871016599694),(642,932341889620836485),(643,103364227653772),(644,4169432591651031081001),(659,1135030815450693718),(661,139104396042452),(666,563017029469773901),(669,69827377619015),(670,1134975282261442644),(671,38388006936216145125294124),(672,508963935651946513),(673,15089828501747556081668),(674,15436669071),(678,33854018585804027250196524),(681,4575283464424686731308),(686,68176164077652),(689,9445881507353825304783),(690,4021858611570007154696),(699,11953958580309222031364),(700,311994441502579288907440308268),(701,1044959372659425413),(703,1148541614467686553),(705,468427693399597064),(707,1148550411634614491),(710,9076798001593970114713),(711,92918531539076),(712,1080995317645164718),(713,38388007003780587513724981),(718,77378263064823136412041296),(719,1148550411231813822),(721,544997684701659233),(722,34156139369251540314693640),(726,74356538820644808399437968),(730,21442624430087),(732,1148553161084690594),(753,999917878962077875),(763,4132561611055247695909),(765,53332421566544),(773,16644251768),(782,8322187331),(789,140204713058492),(791,69825095983126),(795,53332622442513),(797,4686036006805034360880),(803,131951194325124),(804,544974042382540825),(811,62128917274711),(813,1966243),(818,1153061708313116862),(819,113260906021007),(821,14228332628),(823,1148557008301646014),(835,9076798002144060530711),(841,1751936540138848260),(843,8523395679932774629508),(844,1787965337157812228),(846,1751958533056086060),(847,1823994134176776196),(848,3318039),(851,139104396042404),(853,31435871780660139377500169),(854,3186967),(857,3173137230899041058820),(858,262470492037476332793191841836),(865,3318049),(866,3350817),(868,3219749),(869,3252517),(871,3350821),(872,3186983),(873,140203907670182),(874,3252519),(876,3350823),(878,14499618272979467206722),(879,1783483730447679532),(880,1819512527466643500),(881,140202833264782),(885,2662705),(886,3350833),(887,14942340130748496445506),(890,3350845),(894,680090276534099976),(896,3219781),(897,3252549),(898,3318085),(900,3187015),(901,3252551),(903,14757823148216879308818),(905,14610298737421724516418),(906,27381252195),(907,468430990793498671),(908,14295687315),(909,3187055),(910,3318111),(912,1116972980930379896),(913,80273342496875),(914,954843394345042004),(916,1134987379439861884),(917,1143994578694602878),(918,572025879132741702),(919,963850593599782998),(923,100065357119620),(925,69825498636320),(926,1035908187637710950),(927,1085497268072259748),(929,684627416702812184),(930,1008886589873487968),(937,2150098844208105591415721020260358),(948,1335320),(952,548888),(953,1117012568181407864),(964,16980148387),(967,4169428084752130580505),(970,140202430939286),(976,314470623664994976676175855620),(977,69827377741871),(979,136352261046392),(980,477428294980108294),(985,140204712779959),(1004,4575269945379467411500),(1010,3837138962656105013265),(1016,17114734799),(1022,140204444623064),(1024,131400163344446),(1028,508963939007627272),(1029,1121528813534683332),(1030,382843355748802580),(1031,2150190453584585897409895756611588),(1037,69825498669118),(1039,66526292647977),(1044,140754468454576),(1052,468430992672546863),(1059,116561924366473),(1064,37480722203628425146023980),(1065,4169432579004164341805),(1071,1148536116372553878),(1075,391835709247488007),(1077,88255421988844984502124548),(1084,56631157776466),(1085,1080990366620917865),(1086,69827377741886),(1087,32039855016569794759639046),(1089,118209782366374),(1091,463918594938707993),(1092,382838957635182617),(1093,572019281996038231),(1094,56631157776406),(1095,572024230469492798),(1096,9445881515600564813974),(1097,29139474259987),(1098,51682885394454),(1100,9408839395470833500310),(1101,140202162692249),(1102,609131485068645592466734481503),(1104,12819202210),(1105,8707709976289488437393),(1106,262472306053458114634320543810),(1107,16643981352),(1108,932341889620869256),(1109,1153061709118619863),(1110,1139543212446990532),(1111,1253416),(1112,10200875032),(1113,327704),(1114,609136020532996765649315479700),(1115,74962403908141019048517649),(1116,3252503),(1118,1099008067021078627),(1119,1153061709118423223),(1122,614092012815738930975381725201),(1123,37480722203628425615786028),(1124,1153061707440652496),(1125,572019281996005438),(1126,9408970012505484394658),(1129,8523849788),(1130,1099005867595538637),(1132,76775054650753708889129102),(1134,46733271146516),(1135,572010484829143110),(1138,633902378470248625024578281678),(1139,262470492258846274375257702404),(1140,76171329727821077353693380),(1143,314470321470415540720478142508),(1144,572025878663061551),(1146,8523849836),(1147,7584096350),(1148,1099005867595431973),(1149,314468810017979611403778146310),(1151,62128917299232),(1152,508963938873499696),(1153,16711352344),(1155,7584096288),(1159,1153058409375523029),(1160,68727664648261),(1161,1148555905367113890),(1162,508960088904769544),(1163,508960088904769561),(1164,896278454763593753),(1165,16711843924),(1166,277331515939624790701357154348),(1167,508933148923707417),(1169,17047691390),(1170,1121526065158439108),(1172,544979540074897433),(1174,46732801245209),(1175,130304812507261),(1176,68726725189652),(1177,468418346409599001),(1179,68725181546556),(1180,15905841277),(1181,62128916733969),(1182,9003056067342383816868),(1183,69825297104947),(1184,47834460495897),(1186,477416199010238508),(1189,16711860310),(1190,1148555359906676919),(1192,6510190624),(1194,563017031214342189),(1195,311992929939422362203222278210),(1199,22541666271252),(1200,1564798),(1201,9002984003701568995476),(1202,9445818464106941358256),(1205,4058752127208035762198),(1206,508963937195270152),(1213,140204712927415),(1215,3837206520499544596488),(1216,17114833111),(1217,1117015317564457080),(1218,468430992404308006),(1221,69827377872990),(1224,9445818456959042117839),(1228,1080981565830127687),(1229,572025879736934494),(1231,1085494518219325606),(1233,56630687973398),(1234,495453140528324646),(1235,8191178622027722571921),(1237,1148550411634221218),(1238,309519165997544756919495245870),(1240,73752444949314401467441285),(1241,69827377872958),(1247,136898996650116),(1248,140754602655920),(1249,1080933736537448515),(1252,22542136057878),(1253,4685981960860727042128),(1256,9408979020804318355618),(1258,1024107),(1261,69827176046639),(1262,696387),(1264,1148557009576886460),(1267,33853833920188962826453008),(1269,9408839395470833008723),(1270,468430992672219143),(1273,141299458998384),(1274,11732701255109542625326),(1276,132503634845858),(1279,3837386660635610390535),(1280,22542136057876),(1282,105011884277854),(1283,999917878962077719),(1284,972895727079120967),(1286,1144011620587798544),(1287,69826370846779),(1289,1148553161084747938),(1292,8389353532),(1293,8892375605650314944687),(1295,1153025970023686269),(1299,1153054008510218385),(1300,999917878961684551),(1301,936845489248256133),(1302,1153060609002537147),(1303,136354543026296),(1304,122408425186410819356295234),(1305,119688342092277903713206338),(1306,1004420928631717972),(1309,4464607518428148318249),(1310,9076798001593969721415),(1311,4990022472863264538348699038982152),(1319,131948576833633),(1324,131407076188294),(1325,53332622385169),(1330,14966071376),(1331,74357424381469331744276614),(1332,62129319985231),(1340,9076770979996407218326),(1343,46734747541529),(1344,2150168177918503742550628370685956),(1347,508963937195335697),(1349,53332421566496),(1350,52232909922324),(1351,5704802357),(1355,5839020054),(1363,8120721449),(1364,1153061708313141438),(1366,9445872513900345131181),(1368,9076770979996205965462),(1369,32039855025575894637199399),(1370,9002984002601856114836),(1374,999917878962151559),(1375,69826572509251),(1376,1121518367436087431),(1378,9076770979996205637767),(1380,633902378359608698477062373582),(1382,1130525566757953671),(1383,572025879736934462),(1385,6979870728),(1389,1085480221950484616),(1391,1108005919353659542),(1394,7932955736241568268438),(1396,56630687506451),(1399,9335034403677772824780),(1402,16711942240),(1405,68727664943181),(1408,981897982155882520),(1409,131956831363177),(1411,68727664451629),(1413,140754468831459),(1414,131957436235919),(1416,436871705521192977),(1418,495453140528414807),(1421,1153061705090981983),(1424,1004372544080191591),(1425,572025879535558743),(1426,140204713033911),(1429,382835108136296470),(1430,7423673909982550660257605707481129),(1432,6644473876),(1435,311992929976338370547801489474),(1436,140204511772897),(1438,1639371844329504829),(1440,999908531435126919),(1442,16912449588),(1443,9408852905719624155286),(1444,53332421533776),(1445,508963937866604583),(1447,2515298598550982996049172416266306),(1451,2576128491667288936085707345477676),(1453,1253428),(1457,1008926177124515936),(1458,131956831232041),(1460,69827377356839),(1462,88859885123832280323784710),(1463,119687567288493311217205314),(1465,16980033632),(1466,1148555360645005502),(1467,572013783833829438),(1469,572025878663061566),(1473,16107044904),(1474,8389492827),(1477,468400752277356569),(1478,69825297096763),(1481,17593863929873),(1482,69827377856572),(1483,4169428084752600719385),(1486,495453140528382039),(1487,122604070346862),(1490,69826572460119),(1491,1116971880478351369),(1492,103912237867028),(1494,1153022121732989053),(1495,441397847553171506),(1496,9445588746429071245332),(1497,32040076255883895471611920),(1498,56631157776435),(1502,2109623158496576760461501847879684),(1504,1639371844329447468),(1507,16107380848),(1508,15033639008),(1510,140203907670214),(1511,2576128491667288976624701799546886),(1512,17046904958),(1516,9408695262138332397718),(1517,14610330271413866733609),(1520,1130507972356915350),(1530,1153061708514443439),(1531,819738700769828885),(1533,88859885128367218314510359),(1534,68723503702052),(1539,15033172008),(1542,17046683688),(1544,1384500),(1548,436900842579353621),(1550,15089819494548301324294),(1551,572024230469156911),(1554,4686022496006420889647),(1555,10773137257317103992836),(1557,1116993323036344440),(1560,56630687997974),(1566,2150175607069896720337864199553028),(1572,3837283092687386517525),(1573,631424986976148929156377723030),(1576,33853944816841031409844268),(1577,1076417492459208791),(1578,508960088904769543),(1580,8191178622027722571918),(1581,596757225156310956348273868950),(1582,4575269945379467411493),(1583,4575269946479180365861),(1585,140202699489462),(1586,117661570228367),(1587,2039832),(1588,140204712648866),(1589,1076482913468211287),(1590,9445588753035067408529),(1592,2039860),(1594,508967237542346793),(1596,562979093835259945),(1598,468400752277372935),(1599,4169459613796068098093),(1600,7969682573058819367045),(1602,16980033620),(1604,1144014920800567422),(1607,131953610137705),(1610,5192928265382676990855906528378902),(1611,139098422149144),(1612,572019281996005463),(1615,727940178934488086356751859717),(1616,141574414243331404533669282663422087987206),(1618,1013423728363749521),(1622,508963937866588197),(1626,32989308690452),(1629,119861063303365),(1630,391850002898657289),(1632,139103254085719),(1634,262470492037476332791513939984),(1635,508950742921715737),(1636,123314344747334449559617602),(1637,11953958580309893677126),(1639,1315075283132653589),(1640,15089733919008555704326),(1644,1035911485299957784),(1649,140204511600855),(1653,77380144848943670346965168),(1654,38387896246718663949074440),(1655,1035947775090065607),(1656,572019281593229374),(1657,9408884439714182652111),(1661,139102583947446),(1663,572019281996030039),(1667,77380661150554969770483750),(1668,69825901322327),(1671,5704417299),(1675,84122438516868),(1677,7932901683698043240580),(1679,8191322743263783567505),(1680,968356942811545732),(1684,1112507315259490436)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2609619 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a42e38b210421 0xfe2918c7c807b 0x15840bd83af0c95 0x5143c488a1051a) (w 0x1360a281bf05f2 0x2caa02dc88d1079 0xc643c440a781e2 0x304401740b9801a)) (q (w 0x1340bf83188277 0x22dc3aa404d82ea 0x174c0d5413d9056 0x51e0d08619118a) (w 0x33e38983cd019d 0xe342b984930729 0x1f9c0ac87e88293 0x114359414d8fd6))) (q (q (w 0x151c16289e08423 0xf1c2ce42698bf2 0x19c43cc8c6904d2 0x147c23d82c51066) (w 0x20042df426982ba 0xa3628f810084e7 0xba15dc5110201 0xe742e042918522)) (q (w 0x2f342be82a31356 0x2d8a151c5250cf6 0xcbe05a852512ca 0x12c467985e50369) (w 0x15f40f9832e8673 0xcbe3cd89ab0cf6 0xa8e197879b0545 0x2d8a197c299141d)))) (q (q (q (w 0x3a1b3c4b3095a 0x22a4051845f06f2 0x1fc17a82f70282 0x7de11c81f68147) (w 0x2ab2038c43d00e1 0xe5c2a642f58ab6 0xde60c88c1e85ef 0xd921bdc5491395)) (q (w 0x11fc67d436581d6 0x178c1b2869686fb 0xd2c25f831b090a 0xaf4608802f00de) (w 0x13e4334436584da 0x25841d784df0852 0xf9418684850ff2 0x100c20384bf0b26))) (q (q (w 0x24c4496854702d2 0x1f8c30983650196 0x4043f483c70f22 0x2caa1bfc7e70a3a) (w 0x29a427e87a913da 0x24b446e8b3103c6 0xe2628e87e30196 0x1ea421089ed0245)) (q (w 0x29a41f5830f0e26 0x2cc42018407151a 0x5fc39b43958a3a 0x178c21581c7021e) (w 0x2fc08f834b0636 0xaf41ca811f84da 0x12fc2428389049e 0xf1c3f787e3098a))))) (q (q (q (q (w 0xe2628e81010fd2 0x10b208fc0cb023d 0xf9402f83650dfa 0x2c08f84030f52) (w 0x1fe424283df0d2e 0x13141628981097e 0x1fa430987ef0f22 0xdfc3fb87e70202)) (q (w 0x14741e383890fda 0x12ec08b844f0fce 0x120404e400b8fea 0x47e29888ac813b) (w 0x58c0b288830f21 0xc843244365860a 0x1c8401787690e7a 0x191c29785310a4a))) (q (q (w 0x1e721bfc305061a 0x192418d832109ae 0xbc3c882810e42 0xdfc1828163061a) (w 0x1da42c783650e5e 0x2fc0cb4305860a 0x65e49b84070552 0xd9639483050f11)) (q (w 0x12721bfc47f0e51 0x34845774389823e 0xd8c1ae872906d2 0x10ba1cac37f06ca) (w 0xc2418383951a52 0xd74394836915de 0x45c227836506c6 0xe5630c84bb06fe)))) (q (q (q (w 0x187c152889d1409 0x191c34282f50bba 0x1ca41b4837f15de 0x7441b2836306ba) (w 0x7b40c0862b0e56 0x47c2fc855509c6 0x1ca4182830b0c8e 0xd741b483951602)) (q (w 0x1d1208fc36506c6 0x47e394811f08f6 0x191c08f83890ee5 0x1ca41b483050616) (w 0x47e1b2836306ba 0x11da0e8c1c10c39 0x5c1b241ed8382 0xbd62598abc854b))) (q (q (w 0xd9a1b1c61107b9 0x76409b43658946 0x35e30780d6826f 0x2ca0ecc60d04ad) (w 0xf641fa40b386da 0xe603a803884af 0x7021b3c0091591 0x145428443698a6a)) (q (w 0x1462c0805086db 0x3f2054c60f0151 0x14e42bc40fd8cb6 0x5c630781708713) (w 0xa9a1cac53718a1 0x14dc48e42a78a2a 0x6e603f81b88743 0x7ea00ec0170039)))))) (q (q (q (q (q (w 0x15c414441fb83fe 0xa2617085ac83ff 0xba0a4c3270291 0x8f401742338466) (w 0x8fe11f802e847b 0xba170c531005d 0x14b401743278a52 0x9f613e802e8747)) (q (w 0xba120c241005d 0x1dc01742298452 0x1ce039802e80ef 0xba0c6c18d005d) (w 0x5cc017418f831e 0x5de0bb802e82e7 0x66a017c1b3005d 0x6840ce419b8342))) (q (q (w 0x6060d08180833b 0x1f20d9c1a10a65 0x68414a407d8342 0x13605c804c8343) (w 0x95205cc597116d 0x165c0a342558a72 0xdfc342804c828f 0x47c39482a506ba)) (q (w 0x5841b2404d8c8e 0x102425a872b090a 0x3a417d87230e6e 0x1341ae8309060e) (w 0xab42b28b94823f 0xa9630785b8852b 0x13840f8c1f10301 0x136a183c5f5124a)))) (q (q (q (w 0x194a0f8c4e103e2 0x1382184c5751072 0x3421aec2e10bfe 0x151c32240ad815a) (w 0x17fc5fe816909c6 0x66e105819a81a3 0x47c0b181651a35 0x58e2978306823f)) (q (w 0x138a0b2c2d70e6d 0x8e40f881810b66 0x24bc2df4181847e 0x1a4257420b85f2) (w 0xbe4513823f0036 0x59432381ad0552 0x1a60268d170e86 0x8fc00d85230fc9))) (q (q (w 0x97c17c8a270432 0x1d0c0b286470552 0x11d43a280691a2e 0x1a62ff84e28037) (w 0xc2c182801b01a1 0x6e323867b009a 0x72c07a889506c1 0x188416786f70706)) (q (w 0x596246887d11e2 0xdac0b284c91289 0x1cac246887d11e2 0x1cbc23a87450036) (w 0x13468b8743023e 0x191a0b2c2fb0e46 0x5a4185830506ba 0x16c42d7820a859f))))) (q (q (q (q (w 0x17fc0f880690302 0xb340b28169059e 0x1234591887d0ace 0xc14323801b0e56) (w 0x11d43a2804d0616 0xa4200dc11f0e5e 0x191c00d872102c6 0x1d0a00dc30b060a)) (q (w 0x47c3978d171282 0x1c8200dc01b0e4a 0xb4439b404d937e 0x113c21540698036) (w 0x1754075817882c7 0x15142c640eb8bd2 0x12d4625814f0bce 0x323a0b2c1030c1e))) (q (q (w 0xb842e1417984fa 0x25b20c0c23f0d1e 0x602105c761174e 0x6720c0c3d50aae) (w 0x1c1c2bb42cf810a 0x1c1c1db8cca85f7 0x17c21082cb0e26 0x2334331430580ca)) (q (w 0xa403e43078cca 0x76c09a80688053 0x116209ac1950332 0xaac00080c70ea6) (w 0xc2e1f685d0832b 0xa121aecc970f09 0x98a1bfc40f0592 0xaac123836b199e)))) (q (q (q (w 0x299a1d7c6c90396 0x11c458043b1958a 0x11409143cd88ce 0x3ec03440418082) (w 0x5dc2bd40fb81fe 0xd9207fc32709a6 0x15140a7417788fa 0x28241e143dd8856)) (q (w 0xaac65a43c39196 0xdac19d835887eb 0x168219dc9ad0a92 0xcf21c4c0490712) (w 0xcec389800101c2 0xe7467540e18a92 0xcdc0a581628677 0x35c2bf82148297))) (q (q (w 0x76c0b9893c81af 0x175431982150b16 0x196c33182750cca 0xb7c03c416389a6) (w 0x9d6038857f042a 0x17fc2f2847111d1 0x83c03c8214866f 0x6400a801a80f3)) (q (w 0x1c4054801b801e 0x203415481f68153 0x156426f830d0062 0x1f9c5fb82e102e6) (w 0x2a62bf80a8841f 0x167c33186310035 0x6a19ec60f0942 0x1a21cec47108ce))))))) (q (q (q (q (q (q (w 0x3e00c8015001e 0xd044b28015879e 0x15f42c383a3047e 0xfee22184cc8033) (w 0x11c41e78467001d 0x264400743cf87f6 0x9e621a827908ce 0x2a02167c089059d)) (q (w 0x21e42e783ed0896 0x119c253800e87f7 0x117e23c800e8833 0x232235c99108d6) (w 0xe8c2c0818d00a2 0x14611f846909a6 0x1dba046c5d91479 0x18643f587f30016))) (q (q (w 0x12d41758c4a8017 0x1540a544778c22 0x253421585ef074e 0x184425a82eb085a) (w 0x1f9c08087e880ab 0x12d4175821e8297 0xe9e0ef8852843f 0x179c5668a590851)) (q (w 0x120e30786630cca 0x124e42f8795001d 0x21620cbc30d032d 0x29a4245449b88f6) (w 0x99c2e485cd12aa 0x2a3c2658a1904c6 0x2cc4534448b88aa 0x179c2a28b46893b)))) (q (q (q (w 0x183c2508c4b029e 0xa3c00744a7821e 0x3a257c6790b3e 0x4c03444b18116) (w 0x622006c017001a 0xb7c0b240138406 0x5c13e800a802f 0xb7c25a848282cb)) (q (w 0x19ec30c88af089e 0x11ec3c2416582ca 0x19bc10f87f68997 0x135e33e864d12c2) (w 0x122c156849d09f9 0x87c0658a8f0fe6 0x122e20781c90cfa 0x122c24ec27d0fd9))) (q (q (w 0x59409d84d71166 0xb640c0833c8917 0x128425c867d041e 0x594054848b001a) (w 0x19f410f40a98276 0x12ac107c7e70303 0x2a40b2860f0c9a 0x59613e814a8153)) (q (w 0x336210fc0a91606 0x57408088af1282 0x2a6054821f0b2e 0x2a410fc27d0fcd) (w 0x24441a240a98276 0xf1c20b83b90696 0x1114007433d8642 0x52a245c795068b))))) (q (q (q (q (w 0xaec41944b990f6 0x56410244d79086 0x9f4457800a840b 0xc9e19380a889e3) (w 0x76633881d90541 0x3a27bc51d0f01 0x15f433d81f30672 0xce6065893083e7)) (q (w 0x12fc30f84850369 0x151c0f983870c7a 0x16ec4b289d10766 0x15f41d182a30682) (w 0x34278823f0cf6 0xb7c0b141b58152 0x6425084d319e6 0x6d4102860d0cfa))) (q (q (w 0x6c200cc3270152 0x2dbc47f40a98466 0x6410f416392a2 0x22411482168033) (w 0x6362c5818d05da 0x315201fc187007d 0x260413441b1864a 0x22620dac0190586)) (q (w 0x113c08880550bce 0x186423080170016 0x172c1f4812e80ab 0xb3c333412f8a92) (w 0x11dc42f814f17c2 0xab409741f38222 0x24b41fa84031a1e 0x1ddc06583ab0672)))) (q (q (q (w 0x15425c838704fe 0x72428f8a8f036a 0x7ca02ac019051a 0x20d4097c2d9096a) (w 0x6414680550fda 0x5b44f686b280ab 0x106c4968b2b1662 0x57440880170f02)) (q (w 0x215428c80c50202 0x6200bc0550032 0x5c42484d7025e 0x35a00bc0170fd6) (w 0x5a02ac0710cfa 0x186402a81a10302 0x67202ac0170032 0x1541024071841a))) (q (q (w 0x1560ec8017802e 0x76c034817d0071 0xb940a78089010a 0x1d444b084270206) (w 0x3432681970356 0x1543fb80170c1a 0x9fc3f584610032 0x1a6420586de8073)) (q (w 0x21654780c500ab 0x17bc33485011105 0x444215842d0bce 0x183430c844f0016) (w 0x5c3268961096a 0x35e5e380398072 0x100c25a80f113d5 0x106c097c44f1656)))))) (q (q (q (q (q (w 0x186401c80d70f02 0x19f413a40398032 0x68200bc039002e 0xe430c80d78302) (w 0x9a400bc0170032 0x135201cc019051a 0x5f600c828d002e 0xfa447b8033122d)) (q (w 0xe1c19c84030a92 0x5f43bb80cb0072 0x20dc3ff864d1066 0x81400b8019051a) (w 0x207c41d4033802e 0x6400b80330073 0x28ea019cb5b002f 0x172c4ab856b0722))) (q (q (w 0x24c42018a8d0a92 0xb44005417d93ba 0xed2019c033002e 0xc1a0afc26d02be) (w 0x3ac126418185be 0x129c332820900d2 0x93c67182df1382 0x5c006867d057a)) (q (w 0x2d1a0cec0330942 0x3ac3238333021e 0x6041278ce30bce 0x674250860f0cfa) (w 0xce00680170066 0x1fa20c0c1031901 0xa34019801705a2 0x6401980390032)))) (q (q (q (w 0x113c5148916802f 0x4443ba88230067 0x1864415864d146a 0x1f9c00c801704fe) (w 0x5c1074039802e 0x5c33540398072 0x16441048828833b 0xb2459287b30ce2)) (q (w 0xe4410819d05b2 0x2aca0dac0170fce 0x7661e38b4b0bf6 0x1a7426880d50d25) (w 0x8740b683130dfe 0x1bc0ec891f034e 0xc8c19083c70092 0x6dc2d2838881ab))) (q (q (w 0x160c19080d50a92 0xf1c0378917055e 0x1dd40da882f01ab 0x1fec413864d033a) (w 0x64411882b0a3e 0xb4401c80171042 0x25ec01cc0170fce 0x5c41780170fce)) (q (w 0x13e0278070833b 0x67445f861f0c81 0x31b2038c0390cfa 0x22fc03886330552) (w 0xb6401c867d001a 0x12a459c85d5027a 0x147c30c87e70c22 0x6400b882b0072))))) (q (q (q (q (w 0xe65ad876e802f 0x5c038c00d0549 0x4f440f815c827b 0x4f600b85970032) (w 0xd0c03681550989 0x6d623c84ae833b 0x21fa0ecc2eb0fed 0x15c0cd41f380c2)) (q (w 0x79c31e40578da6 0xbac0da419b8c82 0x193425541b58c22 0x79e308813d002e) (w 0x816037858307f5 0x5c0068a13090a 0x209428c87fb104e 0xdbc09e88210032))) (q (q (w 0x1fc41b1800f05a2 0x18440f3827f0eea 0x4f441180170cf6 0x19920f3c13d0fce) (w 0x15f400c867b00ae 0x660f384b5002e 0x6416c8a3502cd 0x5c0f3813d0c9a)) (q (w 0x5c02581e68033 0x4f43f340198032 0x6600c8017036a 0x1dc32340579136) (w 0x19c4472407380e6 0x4f6006820680ef 0x620b3c8af0edd 0x1cc28241e78726)))) (q (q (q (w 0x3c426c8751047a 0x84c213885f0c8e 0x183c32687eb12c2 0x79c459801907e6) (w 0x19f44b0848283cf 0x6432681e7086a 0x54c5c9420784fa 0x6407f81ee8413)) (q (w 0x79c1038435001a 0x94c03441e78032 0x42c2198bd90666 0xb6407f818f0c1e) (w 0x640f3820707e6 0x6da07fc00d054a 0x1da085c1c50742 0x15203bc7f7027a))) (q (q (w 0x3c422081230182 0xc6c02482a70866 0x245c0d883c700de 0xfcc3f9876f0fda) (w 0x183c00c8a4f0fc6 0x1dc3f580ff0a46 0x17fc1e2405580ae 0x10e407e80e700af)) (q (w 0x68202ac0550032 0x3fc02a80778c32 0x151c45e85d080ab 0x6dc0b4816d015a) (w 0xdac1fa8625048e 0x44423e8492815b 0x15600c805505b2 0x152073c1510811)))))))) (q (q (q (q (q (q (q (w 0x89c515405580e2 0x15401c4071838e 0x5fc11b8070827b 0x4241c980e90116) (w 0x258415e80ef021e 0x2e418d87510866 0x193430c87f3122e 0x6416383f30c1e)) (q (w 0x148c09e800d01fe 0x34152805501fe 0xb443f5805505a2 0x12d400c847500aa) (w 0x1c623e800e80ab 0x3a647a8b070741 0x282077c27d0fed 0x118a07fcadb0962))) (q (q (w 0x1884074413d8d0a 0x3a074c489091e 0x90456d80ff07a6 0x5465c6888881ff) (w 0x24b446e81e309f9 0x103c0e48c0d07be 0x22cc54780cb00aa 0xc426f417f843e)) (q (w 0xc62ac817303ee 0x347a0b9c52b0fed 0xc04200418f8966 0xd341b7831f00ce) (w 0x71e1868319068e 0x1acc2f588f91125 0xc6c1868311085e 0x245c66380f103c7)))) (q (q (q (w 0x9fc3c3844f1656 0x18640d98aa70976 0x21c442d81b1078e 0x5fc20787f90c2e) (w 0x3340be41e780aa 0x21dc47b8049010a 0x6c415381e70bf2 0x5fc438885b078e)) (q (w 0x33602a840f0392 0x137426d8037038d 0xa7c244845682fb 0x231c1808629141e) (w 0xd3418783110aa6 0x133c53484f30346 0x168c0eb854702fa 0x6c42b482a718ea))) (q (q (w 0x78a0bec3c7154e 0x2cac48b8cc7008a 0x9fc227877b0222 0xf1c0be87ed0c2e) (w 0x5fc55384bb0c32 0x71e2fc840f0392 0x1584237818f0429 0x2c4406c875f0abe)) (q (w 0x17e413f841b0f02 0xec4441418f801a 0x1e0459580f103c7 0x17b42f5827f089e) (w 0x71c3f98617031e 0x18640bf81b30976 0x4440f1418f819a 0x17642ed827f089e))))) (q (q (q (q (w 0x2164437861702fa 0x72425d818f0fee 0x18640bf81b3081e 0xf1c052417d819a) (w 0x9fc20d40a58c42 0xf7c05287f30846 0x5f4052c40b11ea 0x7240bf8aa7019a)) (q (w 0xcbc3ec40cd881e 0x9fc019878682fb 0x186447b84850222 0x21c43fc817f0976) (w 0x1224662403380aa 0xf7c26284bf03c2 0x26a0c7c3c709ce 0x28cc5958917008a))) (q (q (w 0xf7c25f81e1031e 0x139c20781c9154e 0xcc1e38147019a 0xf94558404582fe) (w 0x106c08882a10806 0x12ec30c827f089e 0x294437409b8c26 0x2a9c02287f30136)) (q (w 0x33420781c902fe 0x12cc62c40338066 0x4441e9808b09fe 0x1545e84045801a) (w 0x137c2928a668137 0x100c04f816907ca 0x20c1ec8197125a 0x4f400788770aae)))) (q (q (q (w 0x1d94506804515be 0x32c58889610222 0x185c04d8787089e 0x12ec02a86190ff2) (w 0x26e019859702fe 0xcec139839f0b19 0x17742f3861f059a 0x17e432582f9013a)) (q (w 0x27cc16281bf0aaa 0x27600685970fee 0x7c17385cb0611 0x274310816101d2) (w 0x165c20781c90fda 0x234143401f954e 0x151c24282dd0206 0x18e447a8161032e))) (q (q (w 0x12ec00f861302e6 0x103c0e4817f154e 0x68404d80330b2e 0xd2a00fc17f0c32) (w 0xac2046c34703e6 0x171451d409d82d6 0x3360e98573063e 0x992074c27f003d)) (q (w 0x4f204ec263013a 0x4f63c2874905ae 0xb7404680cb0792 0x10ac1f2831b0806) (w 0x12142448111085a 0xf7c06286170b2e 0x171c6768c5c811b 0x100c46e87a90086)))))) (q (q (q (q (q (w 0x1bc595892d02a2 0x12fc1e4813d0196 0x113c1ef808d02c2 0x186404d801f01d2) (w 0x7240bf8aa70976 0x7e0198597081e 0xce2b8821d18e9 0x2361318c5f04c9)) (q (w 0x91404dc1831105 0x4f655f880681d3 0x3a0a8c9ed01f1 0x18dc3b0416191aa) (w 0x426084811e82e7 0x134c292855501b1 0x47e2af800e81b3 0xfe425680e71a3d))) (q (q (w 0x240445240e7801a 0xf441eb800e831f 0x71e3418278832f 0x75206fc2ad01bd) (w 0xbe20eac31f064a 0x54c0b941e185b6 0x78e013831282e7 0x1d820f3cb410811)) (q (w 0x31c132417382e6 0x34a0f7c31303c6 0x63c4c540d38622 0x6820c7c5210442) (w 0x11aa055c1330156 0x1d82099c43d0d1e 0x11b400741f39276 0xab436f420788fa)))) (q (q (q (w 0x22c1c9420d8556 0x287c107c00d05a6 0x68408882d70427 0x1a4448381530ec2) (w 0x229c43a847f10e6 0x8563c1884b10da 0x11f424981110341 0x856453821505be)) (q (w 0x10a4271832d023d 0x223c42b861309a6 0x121437a809d0532 0x21841ef84bf06b2) (w 0x17e41e38639102a 0xc34187827102d2 0x173c2e383e507d2 0x113c46e8403080e))) (q (q (w 0x21b441680cb08de 0x1e0c45382151096 0x4445cf842c813b 0xf941f481ff0c2e) (w 0x113c201863d0342 0xaac31080cb102a 0x1e0c41688a70756 0x21b443a809d10e6)) (q (w 0x4bc453409d842a 0x2743c1882d0196 0x183c455409d842a 0x289c16b81a0823f) (w 0x79c23e8982825f 0x44416b82f1009a 0x1361f98719008a 0x1343b042158fea))))) (q (q (q (q (w 0x1363fa84c50792 0x1d8210bc9e70351 0x212c0268153042a 0x2802026c09d0f06) (w 0xb1409742158196 0xc3c1d0412f8d0a 0x100c203863d07d2 0x4c40fb81da8443)) (q (w 0xa403e81410056 0x20c2ab809f045e 0x34121825707b2 0x11456f800e8053) (w 0x3c401481a10c2e 0x21cc1d582a91656 0x8540a98761025e 0x212c04e88a7089e))) (q (q (w 0xa63c1804d105a 0x35c43a402b88ea 0x17bc0278ae4809b 0x23a027c5450812) (w 0x63a041c14f03ce 0x100c2a483e903fe 0x3294517408f91ea 0x103c16b808f0ec2)) (q (w 0x21cc25d881510c2 0x1fd459580f108f6 0x32c0d682ab10da 0x21cc015882d0f06) (w 0xa4026802908f6 0x340ed402b914e 0x23e00688a0809b 0xad204ec00d1225)))) (q (q (q (w 0x34115409f801a 0x4be00689f881af 0x316a0a0c00d0499 0x344d3418f801a) (w 0x79e00682d483b7 0xf6a0dfc00d037d 0x3411b41f7801a 0x85600682be83ff)) (q (w 0x7720b8c00d02e1 0x3402841dd801a 0x89e006846880a3 0x1e9a006c00d0269) (w 0x6b415482e10062 0xaa417c882d0196 0x9e441680cb035a 0xa4347847b10e6))) (q (q (w 0x4d63c1802b047e 0x2d402742298342 0x2ac23c814f0ee6 0xac25182d70222) (w 0xa601481350452 0xa2015c04f029d 0xaac4d640298c16 0x4d61488028809f)) (q (w 0x2c2c45488471249 0xbe404785610102 0x1204259808b03fe 0xb14114c61b0542) (w 0x10dc004875b0d02 0x10dc11487508457 0x8a614082c50d02 0x2d3a117c489118d))))))) (q (q (q (q (q (q (w 0xc3c2e383e903a6 0x8ac2b484070806 0xf1c09e8b650c72 0x246c0658b110012) (w 0xa043f6422b886e 0x122402742338012 0x266c4e581ad03a6 0x8cc153828b0c42)) (q (w 0x246c5b280cb0456 0x241e3813d086e 0x444015404f9206 0x6a2115c2d7027b) (w 0x8a211bc18503f6 0x8a6037812702a6 0xeac0e982ad0441 0x106c114886f0c42))) (q (q (w 0x13c3c088551022 0x13e00484371236 0x248c027843b15e9 0x1c92027c029026a) (w 0x43c49284dd006e 0x2c342d0814f0a8e 0x186c2f286650ace 0x17d408f82df084e)) (q (w 0x2441583c7146a 0xde33b864d086e 0x22442f2861b03d5 0x19dc08f84b505be) (w 0x101c18680a70bea 0xa043b780370196 0x4d457a800916ca 0xde014843b009e)))) (q (q (q (w 0x1f9c59586870805 0x182414083c714ca 0x1fca027c91b0196 0x246453c40a78502) (w 0x2b04084410f8c12 0x2fc02b84bf090a 0x1bc08780f10246 0x240c053804f078e)) (q (w 0x13e01b8029026a 0xddc3a283a500ad 0x11d430481771582 0x15e014804f006e) (w 0x13346778a071655 0x1f9c1188479093e 0x4fc004868d0502 0x4d4027803715ea))) (q (q (w 0xf7201bc0570052 0xdc481404f859a 0xde01482930052 0xa2a02bc0290a5e) (w 0x7dc1f78a271752 0x2fdc50081530ea2 0x24140876f0fce 0x4d402b890f0d16)) (q (w 0x15e01480370d16 0xa402b825b15e9 0x15d44a24057806e 0x18c40b0845c8213) (w 0x73411c85590bca 0x240b887f104de 0x15c2fa852f0ce6 0x76a01bc029006e))))) (q (q (q (q (w 0x15e25680e70476 0xa60148293006d 0x11ec42b8cff1095 0xde014883d0592) (w 0x21ca087c1310099 0xde43a886d006e 0xda08fc157012d 0x212a09ac87511a6)) (q (w 0x20f4246813f88ea 0x1ad20a7c02910ea 0x20540a7839b0f46 0x21b443a883d10c2) (w 0xdc15682ab0052 0x188457d4135826a 0x4d401b886d10ea 0x53e4a0882c826b))) (q (q (w 0xa441e8783026a 0x21f43d18944826b 0x102c58381618922 0x21d401b862110c2) (w 0xde014883d026a 0x4d63108945111d 0x212c33e847100f1 0xe944d880a280f3)) (q (w 0x43461585d50bce 0x162422286650cd2 0x7cc16c860d0726 0xdc436884b089a) (w 0x11d424287830052 0x23dc43640a390ae 0x28c01b82d900f2 0x20f43fa814f10ae)))) (q (q (q (w 0x28aa03cc7830052 0x22c0ff8099005a 0xbc4076807f06b6 0xb630882d900f6) (w 0x144c19084e70416 0xa441e848510da 0xb425b839280f7 0x5cc22684e7006e)) (q (w 0x1ec3c180291096 0xdc3c18029089a 0x53c3fa807908ea 0xb63c18029107a) (w 0x1c841d68087021d 0x22c27f8a2b1856 0x123402d403787a6 0x4fc014883d10ae))) (q (q (w 0x1fc4103405b90ea 0x16e016805b00f3 0x9f203dc0c70f41 0x123403d878312be) (w 0xb42cb881510ea 0xa441e84e70f06 0xb4025805b0fea 0x16e09f805b0052)) (q (w 0xa441e80bb0f05 0x20f44a0878280f7 0x1ec416407f8052 0x4ac0ed405b80b6) (w 0xdc04f82c10112 0x5cc2b38243144e 0xb5c43a848d1646 0x1c6403c883d0976)))))) (q (q (q (q (q (w 0x1ee3c18029005a 0x90c38c8037040d 0x123459181730ace 0x21cc03d867b10ea) (w 0xb5c078802d08fe 0x20f43c1805b0fea 0xeb4144402d8052 0xb5c121812f0262)) (q (w 0xb6016813e806f 0xb6016807f1059 0x319201bc037044d 0xb202dc8d90752) (w 0x146c4c2402d8c16 0x4bc177826a80f7 0x21e00487ec80ff 0xb2044c2910059))) (q (q (w 0x11fc14540998466 0xa0467d40a3805a 0x252c0e080a3105e 0xb2051c029005a) (w 0x1d4a05dc0291296 0x1884244895503aa 0x3b619283c7054e 0x22405d878f0131)) (q (w 0x332204cc02d15ea 0x43e2618a8b012e 0x264053c0a70059 0xb4149802d1206) (w 0xb2095c4750133 0x2f3a095c12b1236 0x4c63108c9903d2 0x25843718b0d1551)))) (q (q (q (w 0x1a3444381310ff2 0x30c43f780f101e6 0x219c051802d0012 0x4ac06580890132) (w 0xa0401680bb0466 0x29c0168c67005a 0x21e043802c8133 0x2ec0e08c850fed)) (q (w 0x74c3f7810e8147 0x2240518621010e 0x28e05d848d0fc6 0xaac156894516ed) (w 0x10742e7811904c6 0x2c8c3f7857510f2 0xdf43fb80870642 0x2ec24680290146))) (q (q (w 0x3cc47d88788147 0x32c618888710ce 0x1fac23a87e707ce 0x2ec04480870fde) (w 0x314c5ba40a38146 0x202a053c5e5099e 0x146c053800f1976 0x25843458605051e)) (q (w 0x22405187f90fe2 0x29e01680990176 0x1fe405384490ff9 0xb401484bb010e) (w 0xa605181170132 0x2ce425785e51015 0x1814443830d12c2 0xa404387eb0ff2))))) (q (q (q (q (w 0x28c05d8099005a 0xa601682810112 0x13d2043c54305f5 0xa463340898406) (w 0x11c2bb4029805a 0x11e3968a30805b 0x3e204cc1df18fd 0x1234091834b0082)) (q (w 0x98c124893f0842 0x22e401483c708ca 0x29e11182fc8147 0x10844a8880902a6) (w 0x33c437780a30182 0x1a744a286e51036 0x119436f86e10732 0xdfc07740a38052))) (q (q (w 0x17445a4824a8177 0x3040b786c709a2 0x222413082630046 0xf1c0518629048e) (w 0x15bc24786508047 0x8e5d28022821f 0x4402f88511011 0x122424785c90c42)) (q (w 0x15c409c84110b46 0xf1c01484650046 0x8e23f80ee8023 0x5fa08cc27d0fd1) (w 0x2ec01481190046 0x9842e489550257 0x461e38011195a 0x4c603280271011)))) (q (q (q (w 0x1ba40a980a70655 0x1b3c36589070e12 0x15c41e3816f0d8e 0x29e13281310ade) (w 0x10602f80410695 0xa6414d881b014d 0x441d380bb0fb2 0xcaa053c571078e)) (q (w 0x1c2c40d8b7b056e 0x1884155820d128a 0x11942b8856f014e 0xa41e38011074e) (w 0x1b1c384832a814f 0x4c4463816f06ea 0x122424785c904ca 0x2ec3ec81390822))) (q (q (w 0x168c1e383a708ca 0x2512098c029065e 0x4fe31089b30822 0xe9c053832f0262) (w 0x1ad2053c3c70022 0x2514210881b05d2 0x4ac31082ab041a 0xe9c23285710ade)) (q (w 0x30401483c70022 0xdd419540a7814e 0x1bcc2478a310e12 0x1f6415881390de2) (w 0xf1c1d384650176 0x168c197813f0052 0xf1c00883a7014e 0x5e45278b830052))))))))) (q (q (q (q (q (q (q (q (w 0x121451f40118052 0x4460640a794b6 0xc9402f834a8023 0xb8c22380a28257) (w 0xf1c095856903ae 0x1f62051c0290a2e 0x75c051832f026a 0x145c1e3856905c6)) (q (w 0x270c5278b830052 0x4460680290a2e 0x1dc008c8b3180e 0x10fc20440a38052) (w 0xc6c30c84610222 0x1f62098c029122e 0x3143594135971a 0x32c59580d30082))) (q (q (w 0xdfc098847f1042 0xa429183c7154e 0x4c45d2883e818b 0x3160518011018a) (w 0x122435a819511cd 0x294174853b11ee 0x2a9c06286210092 0x20241e38917149e)) (q (w 0x44019806f0a46 0x7c41840c58052 0x4fe23f81398052 0x148c43b837f1082) (w 0x4c4008414f8052 0x21040e780d48263 0x314051814f0262 0x442918a4f154e)))) (q (q (q (w 0x7c41540a38052 0x1dc01440c58052 0x20ec23f80c480ef 0x148c43780c587fa) (w 0x97c06841318052 0x16d403481a7062e 0x148c20786b30076 0x304031806f154e)) (q (w 0x20ea068c0291402 0x134c068814f8e76 0x12343d041719392 0x3c4088816d1076) (w 0x2eb410c820f01ba 0x1c640b881530ebe 0x1a4403b80a51056 0x215443881310c72))) (q (q (w 0x293c55386190146 0x28e01480110a46 0x75c1ba822f11ed 0x202455385690b46) (w 0xc7c291806f078e 0x21da098c029122e 0xc840988841027e 0x4c60148523122e)) (q (w 0xdec4a2829901d9 0xa9c48b8acf1336 0x2a9c1e380490a46 0xdbc0f140ed8052) (w 0x39c38181a7001e 0x2f6c2778219083e 0x6dc2d085a90342 0x1d9401284df0a8e))))) (q (q (q (q (w 0x4e40a383ff07e6 0xc3409880ed1082 0xf1c404831b0642 0x148c527806f122e) (w 0x4405184e70366 0x312073c0290c32 0xe4a062c0290a46 0x3c4273802b0966)) (q (w 0x1fcc16b814f1392 0x20ac08882128057 0x2a9c2918a4f014a 0x3b63f982d70052) (w 0x2664246872d07f5 0x54c3af80ed1076 0x21bc052882b0056 0x21c406680c50d22))) (q (q (w 0x186452780a301ce 0xa40088aa70a46 0x184c209842c8057 0x28e037812301e2) (w 0x32c051848106c9 0x186423f844f1046 0xa4426884309f6 0x2132051c02b0022)) (q (w 0x29fa052c02b08fe 0x2942278823007a 0x13ec05187eb0c2e 0x442918619109a) (w 0xa4015884f1092 0x208c38c80d0807b 0x49450084d30196 0x28e3f5884300de)))) (q (q (q (w 0x1c541ac825d0615 0xe6c02e8097177a 0x280406080a31066 0x18841748aa700c6) (w 0xa4422852300de 0x27c0fc81ca8147 0x83c0ab82f90d7e 0x18844aa83f505ae)) (q (w 0x2963ac8849108a 0x1c1434f802d034d 0x102c32086e104be 0xb60148aa70a46) (w 0x31610e897f183d 0x255406583f51765 0x148c0378621018a 0x3c405240cd8052))) (q (q (w 0x334411806f0246 0xb2052c849108a 0x39e06380d18182 0x18540d580cd014a) (w 0x255442180a30fd6 0x212431080c5108a 0x28e014852300de 0x18c50080cb01a1)) (q (w 0x382052c62100de 0x135c1cd8ae91a12 0xb34242813d1066 0x2b3c4cd87eb037a) (w 0x31405184e70ad2 0xf431c86210d22 0xac424884f108a 0x2a9c291861900de)))))) (q (q (q (q (q (w 0x1dd2015c0290022 0x11fc01ec029003e 0x148c01587790147 0xac3c280290022) (w 0xac3c2845b0eee 0xa40a3874881a3 0x72a070c781078e 0x2eb435f80d7052e)) (q (w 0x38403b809102aa 0x18844aa8691120e 0x1df430c80d10c72 0x443bc87870066) (w 0x24601587810052 0x33fc051c0a30eed 0x148c3bc87870122 0xac3c080290022))) (q (q (w 0x1b82068c02b0f0a 0x266c51885ff015a 0xf41ff80d106f6 0x33fc0d981d70eee) (w 0x24427381b10ad2 0x1de43c383c70066 0x2a9c01587810efa 0xa430c80110a46)) (q (w 0x4401180168023 0x141c039402b8052 0x19a404e80a90102 0x27c1c98589088a) (w 0x1d4416f860d031a 0xa400b84850fda 0x23dc008890702a6 0x2162019cb8304fa)))) (q (q (q (w 0x10344a64073850a 0x48c1c980bf0b12 0x5c2428081882a 0x148c404830d122a) (w 0x1fdc47b802900de 0x5c039847f107e 0x18640088055089a 0x1fa2048c0290066)) (q (w 0x148c5278aa701aa 0xe94206409d8052 0x12dc2c48331129a 0x35441a84d30726) (w 0x20241868091013a 0x113400b83ff0c9a 0x2a9c30c801100aa 0xcc2918a4f00de))) (q (q (w 0x30461e40918052 0x28044a8805d0982 0x1760148aa700c6 0xabc1a5830d0101) (w 0x2060378485097a 0x7fc515807d0141 0x12dc222808b021a 0xecc103807d85be)) (q (w 0x1fcc04084bf013b 0x20ec02e81530ebe 0x148c527809110aa 0x15422680170066) (w 0xce01486190022 0x20602a847f107d 0xcf40b1811d0375 0x2e5c1a58487070a))))) (q (q (q (q (w 0xa428b8465078e 0xac08c8b830642 0x145c527801100aa 0x5a015c0290066) (w 0xaca040c0290102 0x5c040847f0642 0x3e422040818052 0x126447b40038006)) (q (w 0x1c1c001831306a2 0x72c1cc86af0e3e 0x2024153831f0816 0xf1c48b80490362) (w 0x293c03783ff1076 0x812024c0290a2e 0x17449483bd097a 0x2a9c04080490642))) (q (q (w 0xcc28b8a4f0056 0x4402a80170c9a 0xce603802b8052 0x11b423e82df0689) (w 0x1d64037812501e2 0xc741db89288093 0x15240f18b6c80bb 0x331c4998b2d0646)) (q (w 0x1b4435f870100de 0x55c04e86bd0e36 0x1d6442483ff0c9a 0x6ac024851d0fd6) (w 0x13ec42688430c1a 0x20cc019805d002e 0xac424801100aa 0x325444640498052)))) (q (q (q (w 0xfb447340818642 0x7c2048c4411346 0x7d4267807d05e2 0x24407885ff05b2) (w 0xecc1df83fb090a 0x221c02e8929061a 0x1d643f580330366 0x1242738321150e)) (q (w 0x211440188330a3a 0x5c1ff802b1092 0xa430c801100aa 0x1b72019c8b10057) (w 0x1c6c35f8b2d0a92 0xc7466540498d7a 0x1afc3808049069e 0x6ac0aa89068093))) (q (q (w 0x195c024877b0c1a 0x1543bb83c706ba 0x19341ff87710efa 0x1de43c080330052) (w 0xac27b8011002e 0x8447340338052 0x68c0c440218696 0x15b40ad84f50086)) (q (w 0x16842d485c50376 0x842a48afb0816 0x105c19083b90696 0xf1c1ae86570066) (w 0x1e043be87790eee 0xffc015877109ee 0xa4008801700aa 0x86309835e8023))))))) (q (q (q (q (q (q (w 0x44015c47b01dd 0x12623d80108067 0xb5c02ecca50461 0x20bc59580f10fee) (w 0x184c0d587630a4e 0x440198859107e 0x1f8a019c0490052 0x125c2e8407d84fa)) (q (w 0x92444983eb02de 0x49c02f80650d66 0x18844aa80cb0242 0xcc0088475043e) (w 0x27654787fa8123 0x303400884750122 0x104402080848123 0x255428e83cb01a6))) (q (q (w 0x10601480cb0c42 0x15c431d84311315 0x55c35f83af13b6 0x147406584550082) (w 0x87c014862112aa 0x12ec0488475013a 0x21660680330022 0x314048c9550059)) (q (w 0x30423a88310c42 0x14740318a010196 0x4204ec06f0052 0x1743aa409f88ea) (w 0x1f9c0d5811105ae 0x332050c0210052 0x12ec05080418082 0x1bc04840a18022)))) (q (q (q (w 0xedc3d440918182 0x87448f8b4b0086 0x37c28e81ab1766 0x184c01480cb07ea) (w 0x28442d88310226 0x4425d809d013e 0x276042806f0066 0x18c50080cb0121)) (q (w 0x10423a882080c7 0x210431080c500c6 0x12ec042806f013a 0xcc014851d0022) (w 0x8d446540338392 0x6441bc83b7077e 0x20ba031c51d05c6 0x794133408588f6))) (q (q (w 0x194a048c02904f6 0x98c2e48247128a 0x12ec031856902fa 0x11cc29e40638052) (w 0x18c06584bb010a 0x244065808480c7 0x1474031809908ea 0x15da031c5690052)) (q (w 0x28634f809d864a 0x14744e180630021 0x242031c0330052 0x11ec43b40918132) (w 0x1c5a031c01100c6 0x49c4a282e3067e 0x2554567851d07ea 0xd2a04cc0290c42))))) (q (q (q (q (w 0x22940ea838d060a 0x14743108afb1336 0x2a606080cb0052 0xc9419f86b30249) (w 0xaac4a282e30e2e 0x31c06080a91432 0x2554567851d0132 0x5ba04cc0290c42)) (q (w 0x1b2435680038006 0x55c13286bf0d7a 0x1c5c1e585cd064a 0x2b3c4a282e31072) (w 0x147404c862112aa 0x7f2056c02907ea 0xb8c38b83cb064a 0x2a450c82ab128a))) (q (q (w 0x26405680c70182 0x270c567862112aa 0x12ec60680290a3a 0x266019801100c6) (w 0x2512048c5690121 0x29402080e707ea 0x2b3c3108955018a 0x106014806f0a3a)) (q (w 0x2584251813d0ff1 0x18c020884109ce 0xcc00884bb0132 0x11d400b40338392) (w 0xce00880330052 0x327c34c40418176 0x6ac65040638daa 0x48c3fb80f30c2a)))) (q (q (q (w 0x1040378a0110ce 0x4425d837f00e6 0xcc0e8840f0a3a 0x11fc43b40418052) (w 0x251204cc40f0782 0x98c1bc8653065e 0x222c04885cd0b8a 0x7b402080990ad2)) (q (w 0xcc28e80110976 0x9f40a640418052 0xa420784bb08ea 0x55c2a0891e8123) (w 0xa428e86df17b6 0x3cc03189d50d82 0x280406f88670246 0x12ec0488aa700de))) (q (q (w 0x29601483f50a3a 0x2b3c26487171289 0x133c1b640a987ea 0xc342ff84e11766) (w 0x37c0d983c1004a 0x24405488871402 0x139c1908355150e 0x186402083f5014a)) (q (w 0x40420780110976 0x106014851d0066 0x404381831500c5 0x30406380290a3a) (w 0x4b40d7406380de 0x1c5405b40918d72 0x18a412387070aee 0x55c0488097024a)))))) (q (q (q (q (q (w 0x18540d580630d82 0x404077806f0fee 0x7b406080c70a3a 0xa4039839b03a2) (w 0x10425d837f081e 0xa401980110132 0x334408d82fa80c7 0xc842b4832912d6)) (q (w 0x440e8809900c6 0xa428e80330202 0xd22031c041018e 0x24647387130776) (w 0x18bc0b080f508b1 0x24204bc62112aa 0xa428e810105d2 0x1b7c2a48c24814b))) (q (q (w 0x17c21084590e26 0xa431089550a3a 0xe6c3108097014a 0x31c080802c812f) (w 0x1bc06289550182 0x25c014851d0c42 0x2b4a04bc0c1018e 0x147404b80a5997a)) (q (w 0xf0204bc9d50052 0x25c207802908ea 0x44019804100c6 0x19f416f8aa88067) (w 0xcc04f80168083 0x94413140338052 0x21e08d808680c7 0xcc5c14097818e)))) (q (q (q (w 0x21f417b89b28153 0x17bc04d40ad928a 0x1d7c10d80830352 0x2b402e81f905ae) (w 0x215442e84a305ae 0x21bc014805510e2 0x48c07887f308f6 0xa429183f501be)) (q (w 0x20e23d886f00de 0x32c04dc4751055 0x440548083016f 0x97c32040838066) (w 0x188401489db01ba 0x31c037802c817f 0xa5405f86210182 0xb603780290a46))) (q (q (w 0x20ec01481590135 0x20e01980110106 0x23bc35a87171365 0x524684872d0992) (w 0xa41fa83210a2e 0x31c1c280908137 0x3424396809b0e26 0x2ba419085170292)) (q (w 0x128c11540918052 0x2ce205fc4e70fe6 0xc344388611066e 0x221c04d882b0fe6) (w 0x204405f883b02b2 0x186427381b310ba 0x12405b886f0052 0x4401980830152))))) (q (q (q (q (w 0x42024c8b10067 0x172041c0330996 0x1d243b782d70222 0x443bb86130356) (w 0x1dec02480290f02 0x2d5c29f405d8066 0x255405782e9018a 0x102c054c0290c42)) (q (w 0x1df43c084f70ee2 0x17422d87850092 0xf32057c0330052 0x2bc3c380410b12) (w 0x1740ac87750ef6 0x4601980290022 0xb5c4cd84850279 0x1ddc02a876f0f0e))) (q (q (w 0x139c02480330f02 0x10604180290022 0x10415d809f0ee9 0xcc01487810022) (w 0x54c1e480a68023 0x208c0bf88208067 0x11fc0bf40418052 0xa43f587e90fee)) (q (w 0xc6018808e8093 0x1fdc3f681c70a55 0x12600880490fd2 0x17642d80551069) (w 0x1fe2041c15d1081 0xd2204fc7e900aa 0x122053c1250422 0x2d4103404984fa)))) (q (q (q (w 0x2de2fc80d8815f 0x2092024c0bb0091 0x148c23f8029003e 0x2ee41a80290092) (w 0x2ee05d849b1085 0x19240c1831b133d 0xa1c0b4830d034e 0x148c2fc85550d4e)) (q (w 0xa4024801100de 0x11fc41040bf8176 0x2ec00880bf016e 0xa400f882e816f) (w 0x2fe05780108177 0x20fc42680bb10b2 0xa40248523016e 0x1a3c16b80368177))) (q (q (w 0xcd44178b2b01e2 0x184c26985251436 0x2ec008883f00ee 0xde02480b710b2) (w 0x94c06d800d0179 0x1a42ac80f107ee 0x5b42bd873f0f42 0x60c0cc81a702d2)) (q (w 0x165c269852509ca 0xa40378aa70a46 0x11043d0400d891a 0x1cc00687f6816f) (w 0xe1a006c40f070e 0x103c006884d08ea 0xdc024837f0022 0x1dc0ee8876801b)))))))) (q (q (q (q (q (q (w 0x103c03980490022 0x3601b837f001a 0xa43f480af02fd 0x9f400887ed0fd6) (w 0x7e00f87e6806f 0x18844ed8b690351 0xa5420580ac8093 0xa4291806f0092)) (q (w 0x724008800d0b2e 0xc201bc03700e7 0x1a3c1d18051042a 0xe3c014403188ea) (w 0x4401887ec80a3 0xc6039827d006e 0xf8c017846d01fd 0x1d4416680f100b6))) (q (q (w 0x296c43e80b70ace 0x25042468b230fce 0x165c3f687eb0746 0x103c326800d0022) (w 0x2b2017c7e30062 0x53201bc4c907ea 0xa401784bb08ea 0xbe13e8031081e)) (q (w 0x124080802d006d 0x2754014852300de 0x165c018800d005e 0x1ac019400d8022) (w 0xa413e809e805b 0x1540578138805f 0xbc29185970106 0x2ac00740318052)))) (q (q (q (w 0x186425180b508f2 0xc442780110052 0x165c0418055005e 0xa4006805d0022) (w 0xce02580108063 0x3034018840f093a 0x1e44124037801a 0xa4291810110b6)) (q (w 0x1a40cc818e8093 0x1cfc2bd85591912 0x1fe438c84d30a4a 0x148c0808831004a) (w 0x103c02480330052 0x4401b800d0062 0x8c0bf8164801b 0x301c014800d0a2e))) (q (q (w 0x4ac00140258056 0x1b2c43e8a31077a 0x1b8436f89450d42 0x13241fa81c90a2e) (w 0x24e426e40038052 0xc2426782e10bfe 0x188428b81690006 0x54409140038052)) (q (w 0x1b8436f86a10842 0x224c13285cd0612 0xc0e480290a2e 0x13241fa80110c42) (w 0x102001c025001a 0x442cb80030442 0x34264862103a6 0xc240c44003804a))))) (q (q (q (q (w 0xbfc002830309ea 0x145c1fa84c90006 0x940e486210052 0xc940234003801a) (w 0x1b844a2869f10fa 0x2444624402b8a2e 0x752018c3bd12a2 0x26cc4c587170912)) (q (w 0x145c31080310aea 0x188458340318052 0x724018840b0056 0x1f401480c1018e) (w 0x301c00680250006 0x9cc1ea80148007 0x12542288b850a8e 0x26cc43e871d0ae6))) (q (q (w 0x12ec31089450dc2 0x17345d840158392 0x15d44d982cd1072 0x13241fa868f002a) (w 0x5611f80290a2e 0x540658279043d 0x4400180510d1e 0xe0178025001a)) (q (w 0x1c1434f84210139 0x1c1405040158dbe 0x145c00a86e0804b 0x173c100808c802b) (w 0x123446f898516ee 0xc841aa809b0a2e 0x3304426402b8052 0xbc0118084805f)))) (q (q (q (w 0x40404d802b0047 0xa419083550a2e 0x123460c888c8057 0xc404880228063) (w 0xd5428b81010056 0x1fda011c0290642 0x1b34613402b86fa 0x194355869f0b9a)) (q (w 0x145c090812701ea 0xaa018c02915d2 0x99201bc40f04fa 0xd2c01384bd176a) (w 0xa428b80650692 0x17c2bb40418642 0x1b1c36686930e0a 0x268c0218012808f))) (q (q (w 0x17342e78b1509ea 0xd5428b816f04ca 0xab4021c0290642 0xfd40d68041008e) (w 0x2ba428b8101006e 0xc601880290642 0x173458a801309e9 0x9c1338265055a)) (q (w 0x145c00080650692 0xa41fa832106aa 0xab40c980628003 0xfd400080470086) (w 0x2ba428b81010642 0x6d401540018052 0x4018802f0132 0x60118029081e)))))) (q (q (q (w 0xfb41cb808904a9 0x22344d1896b0b96 0xa457483210a2e 0x406380870027) (w 0x40419085970046 0xfc2000c0290a2e 0x1b640c487410992 0x13d45fd83f50406)) (q (w 0x74454b80a5162a 0x41a980050606 0x165c001832106aa 0xa400685170022) (w 0x7ec13d87d88003 0x112c5c58267048e 0xe014851702da 0x5f43ec84e9175d))) (w 0x224c058826302d6 0x48c00186b30492 0x1bc11b8aa70392 0xe19280290a2e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,83566440808473),(1,2576173059926517932991568540803092),(3,1805979735667294212),(4,2040039),(5,8855446078257563369593),(6,83569729249305),(7,14631420108),(8,16107372597),(9,311994743623286167530660634646),(10,164714279949974549503727336136979947601924),(11,140203840405625),(12,17114497145),(13,119860593524789),(14,1148539960636350516),(15,64987585043495230605369397),(16,16577650790),(18,1002762867692875620864791478276),(20,983093),(21,14362787964),(22,74356870952064492213837841),(23,123153624596567),(25,1148544912935026741),(26,116561924366485),(28,12214239256),(30,64987584908377895465295896),(31,544992182982221831),(34,1085485721589309585),(37,140203907670230),(38,12483674284),(39,8486502191785355427903),(42,17114521721),(43,72846267120461842346066065),(52,9798992004),(56,14631477454),(61,463922444504473638),(63,132506050764950),(64,77380661150554969770483734),(65,117656200806486),(66,123709286219860),(71,1564844),(72,2576175536713918129836234490945561),(74,77380661420850669992739022),(75,2109586025736634433602592729915413),(76,9371959368638165622871),(79,100064014835798),(81,76470166369251396336132120),(83,2109583545020704857293155593158660),(84,21104030014092485191181277075637444649),(89,123708884181126),(90,132506655056079),(92,9150684000998402629649),(95,1040449725718003765),(98,38387896287282397079478280),(103,152464114761132892238154662332372349370384),(111,562979093499682836),(114,84122639835188),(116,118209781325863),(117,138000320208948),(123,8275485593014081778220100504617026),(125,10268893316),(126,72544072572557683256926340),(128,66527433515093),(130,972895730905170073),(131,9445881516150522314959),(132,38387490427387029395816492),(133,309518863065059534166198542389),(135,572024230469443663),(143,8296218610373591283919408542720016),(151,16174760113),(153,132506252402841),(154,38387970042727997907517484),(155,120409074098350),(156,76774722600313044916248629),(157,426024),(158,8486502191233922162729),(160,140199410892852),(161,1459212464192790532),(162,16980090932),(164,572025879065714767),(165,963886880704634984),(166,963886880704634976),(175,97868145918004),(179,12214140952),(186,1139543211104305204),(189,11611185204),(190,38387970060748993486766124),(192,7969961797884983779461),(197,30830043577577798159613956),(203,123709689569425),(205,8389607469),(206,10625761473556459487241),(207,16711360564),(210,38388006927186405009727526),(220,959363487385059461),(222,314474553079809162984198832194),(223,16980517041),(228,876630),(229,1769972931565568044),(236,140204645539964),(240,140750106263727),(243,17114325164),(247,97926090784100854744367129),(255,122057670140046),(259,1745102),(260,53327991832593),(267,18611342133915868590760382262033907720),(275,140750240481454),(278,109408386842632),(280,16107970766),(283,4685941425711475925000),(300,1085495068713132084),(301,136905372737751),(310,2007092),(315,4990062091780815244786372289306632),(317,29140346839060),(321,563017030140936269),(328,2039848),(330,38388006927186405009727496),(343,468418346275381273),(348,139100906020916),(350,1548340),(357,1842008532686258180),(360,1499188),(372,4612235519711314026504),(377,1085495066699866164),(378,118761685901447),(426,66527634972742),(427,16643981364),(430,83571205898264),(432,563017027187785773),(435,77380661420850671200747726),(436,67076048461901),(443,1108007568621101203),(448,563017029201076269),(449,14499438108649850052614),(453,468430991934496847),(458,4132561606655657492524),(460,1842030525603495980),(462,123709354000437),(464,33853944744784538091667500),(481,534855082268683806469490794558),(487,9445818456959444754585),(496,572025879267098676),(506,68723436593172),(509,17614360265098335838291605338993270809),(514,2576175536713659888931101622157374),(517,8389091381),(524,123710025146572),(530,1297059234885861385),(536,2150173131189781296628164591108116),(546,1148531717184864401),(549,238718270792998917),(554,68727060734029),(559,15101280462),(577,77380661330763833635692734),(581,1148530067917422737),(594,572025879132758024),(599,9408947495606456778942),(611,572025876381073454),(613,123705259687960),(671,38388006936216145125294124),(678,33854018585804027250196524),(686,68176164077652),(689,9445881507353825304783),(699,11953958580309222031364),(705,468427693399597064),(763,4132561611055247695909),(804,544974042382540825),(811,62128917274711),(818,1153061708313116862),(841,1751936540138848260),(857,3173137230899041058820),(858,262470492037476332793191841836),(865,3318049),(866,3350817),(871,3350821),(880,1819512527466643500),(885,2662705),(886,3350833),(887,14942340130748496445506),(903,14757823148216879308818),(910,3318111),(918,572025879132741702),(937,2150098844208105591415721020260358),(952,548888),(1004,4575269945379467411500),(1016,17114734799),(1031,2150190453584585897409895756611588),(1075,391835709247488007),(1077,88255421988844984502124548),(1084,56631157776466),(1086,69827377741886),(1091,463918594938707993),(1105,8707709976289488437393),(1106,262472306053458114634320543810),(1111,1253416),(1112,10200875032),(1114,609136020532996765649315479700),(1119,1153061709118423223),(1124,1153061707440652496),(1135,572010484829143110),(1144,572025878663061551),(1146,8523849836),(1147,7584096350),(1155,7584096288),(1160,68727664648261),(1163,508960088904769561),(1172,544979540074897433),(1186,477416199010238508),(1192,6510190624),(1200,1564798),(1201,9002984003701568995476),(1221,69827377872990),(1229,572025879736934494),(1231,1085494518219325606),(1234,495453140528324646),(1241,69827377872958),(1252,22542136057878),(1267,33853833920188962826453008),(1270,468430992672219143),(1274,11732701255109542625326),(1279,3837386660635610390535),(1280,22542136057876),(1292,8389353532),(1293,8892375605650314944687),(1302,1153060609002537147),(1363,8120721449),(1370,9002984002601856114836),(1382,1130525566757953671),(1383,572025879736934462),(1396,56630687506451),(1411,68727664451629),(1418,495453140528414807),(1421,1153061705090981983),(1425,572025879535558743),(1435,311992929976338370547801489474),(1438,1639371844329504829),(1442,16912449588),(1465,16980033632),(1474,8389492827),(1477,468400752277356569),(1478,69825297096763),(1486,495453140528382039),(1504,1639371844329447468),(1508,15033639008),(1520,1130507972356915350),(1530,1153061708514443439),(1550,15089819494548301324294),(1585,140202699489462),(1589,1076482913468211287),(1592,2039860),(1596,562979093835259945),(1634,262470492037476332791513939984),(1637,11953958580309893677126),(1640,15089733919008555704326),(1661,139102583947446),(1667,77380661150554969770483750),(1668,69825901322327)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2609619 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x25140d484ef1365 0xc1fa80df13ce 0x145c03782370392 0x98a002c0290412) (w 0x27b44f385cd171a 0x8e0148517007e 0x8e01181350ea5 0x9e0b5827b1715)) (q (w 0x12f401183f50a7d 0x280410480051252 0x2a9c0e480270246 0xa428b806f046e) (w 0x98c2e689ec800b 0x24c0d440238ea6 0x174436284eb02ae 0x22940a184530e0e))) (q (q (w 0xa745c6844b0862 0x5f43ec8573048e 0x8dc01180051402 0x1bc09180270392) (w 0x24a41b88517154e 0xe01480030c92 0x12541a883951709 0x1954329871d0ae6)) (q (w 0xaac31086e1128a 0x8dc00280230006 0x1bc0918aa70392 0xe0148517004e) (w 0x1d9404f8045040d 0x20c02a82090272 0xa42cb80030a2e 0x2584251813c800b)))) (q (q (q (w 0x154002884f013e 0x165c00184e70106 0x400680110052 0x7bc37582248007) (w 0x1acc05383c9007e 0x544a88247098a 0x72403782371392 0x160148517154e)) (q (w 0x174200ac80f042d 0x13bc27686510e1e 0x1c37382250352 0x91c06583250706) (w 0x8dc0e480150c52 0x2a9c03780c70182 0xfa003c0290a2e 0x1c1c34986ed044a))) (q (q (w 0x54c00385770dfe 0x30406380cb000a 0x145c553806f046e 0x9437040058052) (w 0x1bc0148aa70a2e 0x1e06080c70196 0x165c00280cb0ab9 0x1bc11b80070816)) (q (w 0x1601485170392 0x17242bb84ef13e9 0xe0c13087070dee 0x27fc0d381df19a2) (w 0x140e2816b1716 0x8dc55380c70196 0x16014851700de 0x444022805700e1))))) (q (q (q (q (w 0x27c30b802d0eca 0x20c423a83f3109e 0x139c2cb808300aa 0xa400280cb0a2e) (w 0x400680110006 0xbc23a80848007 0xfec080848d0122 0xe2c553888706e2)) (q (w 0xc841aa85171252 0x76425740058052 0x214308847f08e2 0x103c017802b0132) (w 0x1b1410d811e800f 0x1cd45c583f5072a 0x1c5c28bc10bee 0xa40808aa70b2e))) (q (q (w 0x12f459b802706e2 0x221c1b883fb1402 0xd5428b89290716 0xa455380050642) (w 0x4040028013012e 0x455380030642 0x165c014800d0a2e 0xe45880018022)) (q (w 0x16310838111bd 0x148c3bd80bf0079 0x1e00080290006 0x89c097813708bd) (w 0x14943b782d71436 0x1a3c3bd80b509a6 0x400387790022 0x148c00080a2800f)))) (q (q (q (w 0x132c3bc80290006 0x21f2006c0010f0a 0x4f4242898b0212 0x139c02a87870efa) (w 0xc205876f05ae 0xa43bb800d000e 0x3a43b740078002 0x1c0068c79034a)) (q (w 0x43bb80550f0e 0x1e01480030a46 0x72c2c186bf0849 0x2c8c20584c10a9a) (w 0xa429188f1091a 0x40423a8774801b 0xc29180070002 0xd7400687790052))) (q (q (w 0x1c01485230202 0x442cb877d0006 0x103c01940138002 0x19c0c54015800e) (w 0xa540d2824900c2 0x188400983610386 0xd743b880150f0e 0xc29180070202)) (q (w 0x4e000877b0052 0x56478840b0dc1 0x42c03682370d69 0xa4291872d019e) (w 0x52439686ef002a 0xa429181011a12 0x2e1407b40158642 0xa408083951996)))))) (q (q (q (q (q (w 0x8e1cc87070642 0xef41a3819d0695 0x1dc437086c30046 0x8e19080290a46) (w 0x964d28b1b00f5 0x2f8445f8c6b0cc1 0x341c0c1876f0c22 0x19ec16f808101e2)) (q (w 0x148c00380010022 0x9e00980290006 0xa54002806d019d 0x34240a4872d002a) (w 0xc8401485230202 0x140138786800b 0x1c080835d0026 0x1dc43be80030a46))) (q (q (w 0xa400885970002 0x1fda001c8af0003 0x10641e7400788f6 0xa2008c68f08e2) (w 0x4cc3f54013803e 0x4a00ac0010026 0x1c3fb87eb08fe 0xc341168104803f)) (q (w 0x11b455a89630036 0x4a445a80590ba6 0xfcc000810301c6 0x128c0278ace804f) (w 0x4c00a87eb0fe6 0x1543fc801f004e 0x408187ed0052 0x10e400987ea803f)))) (q (q (q (w 0x7e000801f087a 0x8c4013c32d0209 0x5623a8014805b 0x4c21c8027040d) (w 0xb2009c001003e 0x4c3f5843d002a 0x413f8001003e 0x4e01480030a46)) (q (w 0x41c1ce40158056 0x14583800c803f 0xc00081170ee2 0x1fbc0008bc90c42) (w 0x4400a80130fd2 0x8a002c7f30002 0x80c20585cf18f2 0x45c5ce887900f6))) (q (q (w 0x1fa43f780150006 0x4c02587ed1792 0x1fcc00080050ff2 0x2c542e68c78801b) (w 0x61420585670046 0x12144b080250cca 0x45c02587ed001a 0x1fa43f780150006)) (q (w 0x1fcc00287f90cf6 0x3600980011792 0x19ec0068443003d 0x43f980050ff2) (w 0xa0c6628906800b 0x1dc4310848d021e 0x3632b8001022e 0x3ec0ff80750371))))) (q (q (q (q (w 0x11f400d848b0116 0x23dc242800108da 0x1d4400687f912c2 0xc30c85ff0172) (w 0x143f487ef002a 0x400980291792 0x23242338196801b 0x102c05487f90cfa)) (q (w 0x110c2ff80b90ea2 0x1fbc3f48005001a 0x408b8771002a 0xa400180130c32) (w 0x9fc00980290296 0xc01485230002 0x2d12001c13b0003 0x28b2002c47f0002))) (q (q (w 0x31c2006c0010572 0x244415740118002 0x23d40cd83a106e6 0xe2009c5230c42) (w 0x416840158002 0x4a00fc0150037 0x1bc25283e10912 0x1f8c011c0010a46)) (q (w 0x96002809f0fde 0x23c2a3817b1145 0x12cc0ff82f911ea 0x1a443a882070116) (w 0xaf401285970172 0x19343f4863904da 0x1fac001809f0a46 0x960008005003e)))) (q (q (q (w 0x1fbc002848d07c1 0x14c28640058002 0x134c3068589022a 0x25843f68445003a) (w 0x2e418d83210ea2 0x3c3f887f3122e 0x9b4236847d18c6 0x45c20780050ff2)) (q (w 0x1fac01280030a46 0xb4423a8001003e 0x4400083570002 0x9642f6815e800b) (w 0x784026400f8002 0x6fc342800d02f6 0xa006c14502ea 0x543f187f70046))) (q (q (w 0x643fc87ef0b2e 0x4002800d000a 0x5408b800a801b 0x2e00284bb001a) (w 0x3631e8b3d0c81 0x4638800b0fe9 0xbd456683668017 0x415e401d896a)) (q (w 0x8e00080e4803f 0x21aa012c00104d9 0x40a040278002 0xae00084c68053) (w 0xbca016c001033d 0x4075402f8002 0xa65fa80288003 0xa40178035001d))))))) (q (q (q (q (q (w 0x3e254800508f2 0xa64d985390809 0x1faa009c3510025 0x9a003c00b000e) (w 0xbe36782cb030e 0xba006c7350019 0xbe2017c0c90186 0x21f425182cd00fe)) (q (w 0x1f8c091843101e2 0x7c347840f0fde 0x2cc4cf401f8fd6 0xec3f68183016a) (w 0x32460e802f004e 0x4c00686cf003e 0x1884291806f094a 0x1fd400a8003000e))) (q (q (w 0x2c3f587f304b6 0x1e3f180050fce 0xc3c0068ae90595 0x188443388870622) (w 0xbc1b4800c8027 0x1f8c037851b0026 0x1dbc00487ed0c42 0x1fdc3fa802d0522)) (q (w 0x1c67d87e9029a 0x1e00580050fce 0x19e43fa852f001d 0x1fac00387f90032) (w 0x1e00580050fe6 0x2e142cc859b04ed 0xba44d980290ace 0x602006c51f0c42)))) (q (q (q (w 0x9405c400f8046 0x13c1e140138a42 0x3c07e401589ce 0x4c3a880150fda) (w 0x128c2cb87f9087a 0x1c0b385210206 0xb400587eb0ede 0xb43fa400f8ede)) (q (w 0x143b7800f002e 0x2dca007c0070b2e 0xa6450c40138016 0x152c25288a5128a) (w 0x2b3c4cd8455037a 0x1f8c11b80130fee 0x1f9c005840f0fde 0xc0378521000a))) (q (q (w 0x560038569001e 0x252008c0110fe9 0x79c03480010ac6 0x19d41bb8483003a) (w 0x27c30787f50876 0x139c25180150ff2 0x2c3f580070b2e 0x3140154001881e)) (q (w 0x4c3fb8621001a 0x2426987f5013e 0x1bc00087ed0042 0x103c00780030a42) (w 0x600580070fc6 0x2c000814d0021 0x1b000a 0x0))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h110 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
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
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2609619 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4084,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1140 21),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u78 Z287 78),(R u96 (R u92 Z1427 92) 96),(R u110 (R u78 Z2375 78) 110),(R u96 Z3303 96)⟩,⟨(R u79 Z544 79),(R u37 (R u1 Z1677 1) 37),Z2639,Z3633⟩,⟨Z930,(R u101 Z1937 101),Z2839,Z3936⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4114,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1201,Z2201,(R u57 Z3106 57)⟩,⟨(R Z404 u80 80),(R u21 Z1462 21),Z2414,Z3326⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u36 Z1773 36),(R u36 Z2666 36),Z3753⟩,⟨Z989,(R u101 Z1987 101),(R (R Z2880 u64 64) u184 184),Z4008⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4132,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1227,Z2261,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z462,(R u96 (R u78 Z1540 78) 96),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3471⟩,⟨(R (R u78 Z718 78) u80 80),(R u36 Z1828 36),(R u101 (R u85 Z2742 85) 101),Z3825⟩,⟨Z1038,(R u36 Z2024 36),Z2910,Z4030⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4156,(R u36 Z151 36),(R u36 Z151 36)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2316 101),Z3259⟩,⟨(R u78 Z497 78),(R u79 Z1591 79),(R u114 Z2591 114),Z3524⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1892 101),(R u114 Z2797 114),Z3915⟩,⟨(R u21 Z1080 21),(R Z2062 u100 100),(R u121 Z2937 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),(R u110 Z2154 110),(R u121 Z3028 121)⟩,⟨(R u79 Z334 79),(R u96 (R u92 Z1433 92) 96),Z2385,Z3307⟩,⟨(R u79 Z551 79),(R u101 (R u65 Z1703 65) 101),Z2644,Z3642⟩,⟨(R Z957 u27 27),Z1958,Z2849,Z3981⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4119,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1214,Z2217,(R u57 Z3118 57)⟩,⟨(R u1 Z411 1),Z1500,(R u79 Z2418 79),Z3415⟩,⟨(R Z613 u80 80),Z1785,(R u114 Z2677 114),Z3765⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1997 101),(R (R Z2885 u64 64) u184 184),Z4014⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4137,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R Z2271 u100 100),(R u110 Z3198 110)⟩,⟨Z474,(R u78 Z1545 78),(R u110 Z2472 110),Z3489⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2767,Z3895⟩,⟨(R u21 Z1057 21),(R u36 Z2029 36),(R u57 Z2925 57),(R Z4034 u27 27)⟩⟩,⟨⟨⟨Z158,Z4160,Z158,Z158⟩,(R u92 Z1316 92),(R u110 Z2358 110),Z3263⟩,⟨Z501,Z1597,Z2606,Z3547⟩,⟨Z883,(R u101 Z1898 101),Z2811,Z3921⟩,⟨(R u85 Z1103 85),(R u57 Z2070 57),(R u121 Z2941 121),(R Z4055 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4095,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1169 85),Z2181,(R u121 Z3038 121)⟩,⟨Z353,(R u96 (R u92 Z1438 92) 96),Z2394,Z3311⟩,⟨(R u79 Z557 79),(R u36 Z1727 36),Z2652,Z3663⟩,⟨Z972,(R u37 Z1969 37),Z2855,(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4123,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u96 Z1219 96),Z2221,(R u121 Z3143 121)⟩,⟨(R u1 Z421 1),(R (R Z1524 u14 14) u32 32),Z2425,Z3425⟩,⟨(R u79 (R u78 Z647 78) 79),Z1810,(R u114 Z2686 114),Z3810⟩,⟨Z1022,Z2009,Z2897,Z4020⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1274 121),Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z481 u14 14),(R u96 Z1580 96),(R Z2511 u50 50),Z3498⟩,⟨(R u79 Z776 79),(R u37 Z1875 37),(R Z2776 u50 50),(R Z3902 u27 27)⟩,⟨(R u85 Z1062 85),Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4040⟩⟩,⟨⟨⟨Z172,Z4164,Z172,Z172⟩,(R u92 Z1372 92),(R u110 Z2366 110),(R u96 Z3294 96)⟩,⟨Z512,(R u96 (R u92 Z1639 92) 96),(R (R Z2615 u59 59) u179 179),Z3598⟩,⟨(R Z908 u50 50),(R u37 Z1906 37),Z2815,Z3926⟩,⟨(R u85 Z1109 85),Z2086,(R u121 Z2945 121),(R Z4060 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3052⟩,⟨(R Z400 u80 80),(R u21 Z1449 21),(R Z2408 u15 15),Z3321⟩,⟨Z566,(R Z1760 u100 100),Z2656,Z3689⟩,⟨Z982,(R u37 Z1974 37),Z2862,Z3998⟩⟩,⟨⟨⟨Z87,Z4128,Z87,Z87⟩,(R u96 Z1223 96),Z2253,Z3158⟩,⟨(R u65 Z446 65),Z1533,Z2429,Z3445⟩,⟨(R u110 (R u78 Z704 78) 110),(R u36 Z1819 36),(R u37 (R u21 Z2716 21) 37),Z3820⟩,⟨(R u92 Z1029 92),(R u36 Z2018 36),Z2906,Z4025⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z1288,(R u110 (R u101 Z2304 101) 110),Z3239⟩,⟨(R u78 Z491 78),(R u96 Z1586 96),(R u114 Z2586 114),Z3506⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),(R u114 Z2792 114),Z3909⟩,⟨(R u85 Z1069 85),Z2053,(R u121 Z2933 121),Z4045⟩⟩,⟨⟨Z184,(R u92 Z1422 92),(R u110 (R u78 Z2370 78) 110),Z3298⟩,⟨(R (R Z538 u15 15) u27 27),(R u96 (R Z1656 u80 80) 96),Z2626,Z3611⟩,⟨Z926,(R u110 (R u101 Z1933 101) 110),Z2830,Z3931⟩,⟨Z1129,(R u121 Z2102 121),(R u121 (R u114 Z2977 114) 121),(R Z4064 u27 27)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4085,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1142 21),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2982 121)⟩,⟨(R u78 Z288 78),(R u92 Z1428 92),(R u110 Z2376 110),Z3304⟩,⟨(R u79 Z545 79),(R u37 (R u1 Z1678 1) 37),Z2641,Z3635⟩,⟨Z936,(R u101 Z1938 101),Z2840,Z3937⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4115,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1203 u32 32),Z2205,(R u57 Z3111 57)⟩,⟨(R Z405 u80 80),(R u85 Z1487 85),(R u79 Z2415 79),Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u36 Z1774 36),(R u36 Z2667 36),Z3755⟩,⟨Z995,(R u101 Z1988 101),(R (R Z2881 u64 64) u184 184),Z4010⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1228 96),Z2262,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z463,(R u96 Z1541 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3473⟩,⟨(R u79 Z761 79),(R u36 Z1831 36),(R u101 (R u85 Z2745 85) 101),Z3854⟩,⟨(R u21 Z1044 21),Z2025,Z2911,Z4031⟩⟩,⟨⟨⟨Z155,Z4157,Z155,Z155⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3260⟩,⟨(R u78 Z498 78),Z1592,(R u114 Z2592 114),Z3525⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1894 101),(R u114 Z2798 114),Z3916⟩,⟨(R u21 Z1081 21),(R Z2063 u100 100),(R u121 Z2938 121),(R Z4051 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1166 85),(R u110 Z2156 110),(R u121 Z3029 121)⟩,⟨(R u79 Z335 79),(R u92 Z1435 92),Z2387,(R u96 Z3308 96)⟩,⟨Z554,(R u101 (R u65 Z1704 65) 101),Z2645,Z3645⟩,⟨(R Z962 u27 27),(R u37 Z1959 37),Z2850,Z3982⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4120,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u96 Z1216 96),Z2218,(R u121 Z3132 121)⟩,⟨(R u1 Z414 1),Z1507,Z2420,Z3417⟩,⟨Z618,Z1791,Z2678,Z3769⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1998 101),Z2887,Z4016⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4138,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u27 27),(R Z2273 u100 100),Z3206⟩,⟨Z475,(R u78 Z1546 78),(R u110 Z2475 110),Z3491⟩,⟨(R (R u79 Z773 79) u80 80),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2768,Z3899⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 Z2030 36),(R u57 Z2926 57),Z4036⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4161,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u92 Z1328 92),(R u110 (R u78 Z2359 78) 110),Z3291⟩,⟨(R u78 Z502 78),(R u79 Z1598 79),Z2607,Z3550⟩,⟨Z894,(R u101 Z1901 101),Z2812,Z3922⟩,⟨(R u85 Z1106 85),(R u57 Z2074 57),(R u121 Z2942 121),(R Z4056 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4096,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1170 85),Z2185,(R u121 Z3039 121)⟩,⟨Z373,(R u96 (R u92 Z1439 92) 96),Z2399,Z3317⟩,⟨Z558,(R Z1737 u50 50),(R u36 Z2653 36),Z3665⟩,⟨Z979,(R u37 Z1970 37),Z2856,Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4124,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1220,Z2222,(R u121 Z3144 121)⟩,⟨(R u65 Z434 65),(R u96 Z1527 96),(R u79 Z2426 79),Z3427⟩,⟨(R u79 (R u78 Z648 78) 79),Z1811,(R Z2698 u100 100),Z3816⟩,⟨(R u92 Z1023 92),Z2011,Z2898,Z4021⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4149,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1277 121),(R u37 Z2287 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u14 14),(R u96 (R u79 Z1582 79) 96),(R u121 (R u114 Z2516 114) 121),Z3500⟩,⟨Z795,(R u37 Z1878 37),(R Z2778 u50 50),Z3905⟩,⟨(R u85 Z1064 85),Z2047,(R u121 Z2930 121),Z4041⟩⟩,⟨⟨⟨Z173,Z4165,Z173,Z173⟩,(R u92 Z1376 92),(R u110 Z2367 110),Z3295⟩,⟨Z516,(R u96 (R u92 Z1643 92) 96),(R (R Z2616 u59 59) u179 179),Z3603⟩,⟨(R u114 Z922 114),(R u37 Z1908 37),Z2823,Z3927⟩,⟨(R u85 Z1111 85),(R u121 Z2093 121),(R u121 Z2973 121),(R Z4061 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4100,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1188,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u92 Z3098 92)⟩,⟨(R Z401 u80 80),(R u21 Z1452 21),Z2409,Z3322⟩,⟨Z567,Z1765,(R u36 Z2657 36),Z3697⟩,⟨Z983,(R Z1983 u167 167),Z2863,Z4000⟩⟩,⟨⟨⟨Z88,Z4129,Z88,Z88⟩,Z1224,Z2255,Z3167⟩,⟨(R u65 Z449 65),(R u78 Z1536 78),Z2435,Z3447⟩,⟨(R u110 (R u78 Z706 78) 110),(R u36 Z1821 36),(R u37 (R u21 Z2719 21) 37),Z3821⟩,⟨(R u92 Z1030 92),Z2019,Z2907,Z4027⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4153,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1294,(R u110 (R u101 Z2307 101) 110),Z3242⟩,⟨(R u78 Z492 78),(R u96 (R u79 Z1587 79) 96),(R u114 Z2588 114),Z3517⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2794,Z3911⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2057,(R u121 Z2934 121),Z4046⟩⟩,⟨⟨(R Z190 u100 100),(R u92 Z1424 92),(R u110 (R u78 Z2371 78) 110),(R u96 Z3299 96)⟩,⟨(R u79 Z539 79),Z1659,Z2627,Z3612⟩,⟨(R u114 Z927 114),(R u101 Z1934 101),Z2832,Z3933⟩,⟨(R u21 Z1130 21),(R u121 Z2106 121),(R u121 Z2978 121),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1144 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3026 121)⟩,⟨(R u79 Z331 79),(R u96 (R u92 Z1431 92) 96),Z2382,(R u96 Z3305 96)⟩,⟨Z547,(R u101 (R u65 Z1692 65) 101),Z2642,Z3639⟩,⟨Z943,(R u110 (R u101 Z1939 101) 110),Z2841,Z3938⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4117,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1206 u32 32),Z2206,(R u57 Z3112 57)⟩,⟨Z406,(R u85 Z1488 85),Z2416,Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u36 Z1775 36),(R u114 Z2674 114),Z3756⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1995 101),(R Z2882 u184 184),Z4011⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4135,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2265,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z469,(R u96 (R u78 Z1542 78) 96),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3475⟩,⟨(R u79 Z764 79),(R u36 Z1834 36),(R u101 (R u85 Z2746 85) 101),Z3866⟩,⟨(R u21 Z1046 21),Z2026,(R u57 Z2923 57),Z4032⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4158,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3261⟩,⟨Z499,(R u79 Z1595 79),(R u114 Z2593 114),Z3545⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1895 101),Z2803,Z3917⟩,⟨(R u21 Z1083 21),Z2064,(R u121 Z2939 121),(R Z4052 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4093,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1167 85),Z2167,(R u121 Z3036 121)⟩,⟨(R u79 Z346 79),(R u92 Z1436 92),Z2388,(R u96 Z3309 96)⟩,⟨(R u79 Z555 79),Z1712,Z2646,Z3651⟩,⟨Z969,(R u37 Z1960 37),Z2851,Z3984⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4121,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 Z1217 96),Z2219,(R u121 Z3137 121)⟩,⟨(R u1 Z415 1),Z1518,(R u79 Z2421 79),Z3422⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1808,Z2680,Z3773⟩,⟨(R u92 Z1017 92),(R u101 Z1999 101),Z2893,Z4017⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4139,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),(R Z2274 u100 100),Z3211⟩,⟨Z479,Z1553,(R Z2486 u80 80),Z3495⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2769,Z3900⟩,⟨(R u85 Z1060 85),Z2035,(R u57 Z2927 57),Z4037⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4162,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1339,(R u110 (R u78 Z2362 78) 110),Z3292⟩,⟨(R u78 Z503 78),(R u79 Z1599 79),Z2610,Z3551⟩,⟨Z897,(R u101 (R Z1904 u69 69) 101),Z2813,Z3923⟩,⟨(R u85 Z1107 85),(R u57 Z2076 57),(R u121 Z2943 121),(R Z4058 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4097,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1171 85),Z2188,(R u121 Z3040 121)⟩,⟨Z383,(R u92 Z1444 92),(R Z2404 u15 15),Z3318⟩,⟨Z562,(R u114 Z1755 114),Z2654,Z3668⟩,⟨Z980,(R u37 Z1971 37),Z2858,Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4126,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1221,Z2250,(R u121 Z3150 121)⟩,⟨(R u65 Z440 65),(R u96 (R u78 Z1529 78) 96),(R u79 Z2427 79),Z3428⟩,⟨(R u78 Z650 78),(R Z1813 u100 100),Z2700,Z3817⟩,⟨(R u92 Z1024 92),(R u36 Z2016 36),Z2899,Z4023⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4150,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1280 121),(R u37 Z2290 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z486 78),(R u96 Z1583 96),(R u114 Z2577 114),Z3501⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u37 Z1880 37),(R u114 Z2790 114),Z3907⟩,⟨(R u85 Z1066 85),Z2051,(R u121 Z2931 121),Z4043⟩⟩,⟨⟨⟨Z178,Z4166,Z178,Z178⟩,Z1393,(R u110 (R u78 Z2368 78) 110),Z3296⟩,⟨Z521,(R u96 (R u92 Z1645 92) 96),(R (R Z2618 u59 59) u179 179),Z3604⟩,⟨(R u114 Z924 114),(R u37 Z1911 37),Z2824,Z3929⟩,⟨(R u85 Z1112 85),(R u121 Z2096 121),(R u121 (R u114 Z2974 114) 121),(R Z4062 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4101,Z35,Z35⟩,Z1189,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3099⟩,⟨Z402,(R u21 Z1456 21),Z2411,Z3323⟩,⟨Z570,(R u36 Z1770 36),(R u36 Z2664 36),Z3703⟩,⟨Z985,(R u101 Z1985 101),Z2869,Z4004⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4130,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1225 96),Z2256,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z455,(R u96 (R u78 Z1538 78) 96),Z2444,Z3469⟩,⟨(R u110 (R u78 Z707 78) 110),(R u36 Z1822 36),(R u37 (R u21 Z2720 21) 37),Z3823⟩,⟨(R u92 Z1033 92),(R u36 Z2022 36),Z2908,Z4028⟩⟩,⟨⟨⟨Z149,Z4154,Z149,Z149⟩,Z1296,(R u110 (R u101 Z2310 101) 110),Z3252⟩,⟨Z495,(R u96 Z1588 96),(R u114 Z2589 114),Z3519⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2795,Z3913⟩,⟨(R u21 Z1077 21),(R Z2058 u100 100),(R u121 Z2935 121),Z4047⟩⟩,⟨⟨(R Z191 u100 100),(R u96 (R u92 Z1425 92) 96),(R u110 (R u78 Z2373 78) 110),(R u96 Z3300 96)⟩,⟨Z542,(R u37 (R u1 Z1666 1) 37),Z2630,Z3613⟩,⟨(R u114 Z928 114),(R u101 Z1935 101),Z2837,Z3934⟩,⟨(R u21 Z1131 21),Z2112,(R u121 Z2979 121),Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3027 121)⟩,⟨Z332,(R u96 (R u92 Z1432 92) 96),Z2383,(R u96 Z3306 96)⟩,⟨(R u79 Z550 79),(R u101 (R u65 Z1698 65) 101),Z2643,Z3641⟩,⟨Z946,(R u101 Z1941 101),Z2842,Z3939⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4118,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u96 Z1213 96),Z2211,(R u57 Z3117 57)⟩,⟨(R u1 Z408 1),Z1496,(R u79 Z2417 79),Z3412⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1782,(R u114 Z2675 114),Z3757⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1996 101),(R (R Z2884 u64 64) u184 184),Z4012⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4136,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),Z2268,(R u110 Z3196 110)⟩,⟨Z473,(R u78 Z1543 78),(R u110 Z2464 110),Z3488⟩,⟨(R (R u79 Z771 79) u80 80),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2753,Z3868⟩,⟨(R u21 Z1052 21),(R u36 Z2028 36),(R u57 Z2924 57),Z4033⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4159,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 Z2356 110),Z3262⟩,⟨Z500,(R u79 Z1596 79),Z2594,Z3546⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1896 101),Z2806,Z3920⟩,⟨(R u21 Z1085 21),(R u57 Z2067 57),(R u121 Z2940 121),(R Z4054 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),Z2170,(R u121 Z3037 121)⟩,⟨(R Z349 u69 69),(R u96 (R u92 Z1437 92) 96),Z2390,(R u96 Z3310 96)⟩,⟨(R u79 Z556 79),(R u36 Z1723 36),Z2647,Z3661⟩,⟨Z971,(R u37 Z1961 37),Z2852,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4122,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1218,Z2220,(R u121 Z3138 121)⟩,⟨(R u1 Z420 1),(R (R Z1521 u14 14) u32 32),(R u79 Z2424 79),Z3424⟩,⟨(R u79 (R u78 Z645 78) 79),Z1809,(R u114 Z2684 114),Z3774⟩,⟨(R u92 Z1020 92),(R u101 Z2000 101),Z2896,(R Z4018 u27 27)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1271 121),(R Z2275 u100 100),Z3225⟩,⟨(R Z480 u14 14),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2488,Z3496⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 Z1873 37),(R Z2774 u50 50),Z3901⟩,⟨(R u85 Z1061 85),Z2045,(R u57 Z2928 57),Z4039⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4163,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u92 Z1369 92),(R u110 (R u78 Z2365 78) 110),Z3293⟩,⟨(R u78 Z504 78),(R u96 (R u92 Z1637 92) 96),Z2613,Z3559⟩,⟨(R Z906 u50 50),Z1905,Z2814,(R Z3924 u27 27)⟩,⟨(R u85 Z1108 85),(R u57 Z2080 57),(R u121 Z2944 121),(R Z4059 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1180,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3041 121)⟩,⟨Z386,Z1447,(R Z2406 u15 15),Z3319⟩,⟨Z565,(R u114 Z1758 114),(R u36 Z2655 36),Z3670⟩,⟨Z981,(R u37 Z1972 37),Z2859,Z3996⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4127,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u96 Z1222 96),Z2252,Z3155⟩,⟨(R u65 Z443 65),(R u96 Z1530 96),(R u79 Z2428 79),Z3430⟩,⟨(R u78 Z654 78),(R Z1814 u100 100),(R u37 (R u21 Z2710 21) 37),Z3818⟩,⟨(R u92 Z1026 92),(R u36 Z2017 36),Z2902,Z4024⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1282,(R (R Z2299 u46 46) u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z489,(R u96 (R u79 Z1585 79) 96),(R u114 Z2583 114),Z3505⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u37 Z1885 37),(R u114 Z2791 114),Z3908⟩,⟨(R u85 Z1068 85),Z2052,(R u121 Z2932 121),Z4044⟩⟩,⟨⟨⟨Z179,Z4167,Z179,Z179⟩,(R u96 (R u92 Z1421 92) 96),(R u110 Z2369 110),(R u96 Z3297 96)⟩,⟨(R (R Z533 u15 15) u27 27),(R u96 (R u92 Z1650 92) 96),(R (R Z2619 u59 59) u179 179),Z3608⟩,⟨(R u114 Z925 114),(R u101 Z1932 101),Z2829,Z3930⟩,⟨Z1128,(R u121 Z2100 121),(R u121 Z2975 121),(R Z4063 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4102,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1195,Z2198,Z3105⟩,⟨(R Z403 u80 80),(R u21 Z1461 21),Z2413,Z3325⟩,⟨Z576,(R u36 Z1771 36),Z2665,Z3752⟩,⟨Z988,(R u101 Z1986 101),Z2875,Z4007⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4131,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1226 96),Z2259,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z459,(R u96 Z1539 96),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3470⟩,⟨(R u110 (R u78 Z715 78) 110),(R u36 Z1825 36),(R u101 (R u85 Z2736 85) 101),Z3824⟩,⟨(R u92 Z1035 92),(R u36 Z2023 36),Z2909,Z4029⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4155,(R u36 Z150 36),(R u36 Z150 36)⟩,Z1305,(R u110 (R u101 Z2311 101) 110),Z3258⟩,⟨(R u78 Z496 78),(R u96 (R u79 Z1589 79) 96),(R u114 Z2590 114),Z3521⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u114 Z2796 114),Z3914⟩,⟨(R u21 Z1078 21),(R Z2059 u100 100),(R u121 Z2936 121),Z4048⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u92 Z1426 92) 96),(R u110 (R u78 Z2374 78) 110),Z3301⟩,⟨(R u79 Z543 79),(R u37 (R u1 Z1672 1) 37),Z2636,Z3632⟩,⟨(R u114 Z929 114),(R u110 (R u101 Z1936 101) 110),Z2838,Z3935⟩,⟨(R u21 Z1133 21),Z2117,(R u121 (R u114 Z2980 114) 121),Z4083⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
