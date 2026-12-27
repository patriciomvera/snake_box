import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1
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
private def s2614020 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (lf 26940786663433) (lf 127008023044231) (lf 123710025179297)) (node (node (lf 110510650499205) (lf 1925283) (lf 110510650499205) (lf 110510650499205)) (lf 11879702671) (lf 7449747535) (lf 893035)) (node (node (lf 10537312389) (lf 136352864600136) (lf 10537312389) (lf 10537312389)) (lf 1556658) (lf 50583239688212) (lf 2007253)) (node (lf 4362346525) (lf 35738221944865) (lf 6510321749) (lf 3326217))) (node (node (node (lf 1409359877) (lf 109960827043856) (lf 1409359877) (lf 1409359877)) (lf 1044931881915957384) (lf 128106595147973) (lf 15906414757)) (node (node (lf 112710479093893) (lf 136350717116456) (lf 112710479093893) (lf 112710479093893)) (lf 11215841098488869093392) (lf 14966972559) (lf 13503516619794991923246)) (node (node (lf 10738630792) (lf 15033262176) (lf 10738630792) (lf 10738630792)) (lf 16845889723) (lf 999917878962176198) (lf 17114816731)) (node (lf 12953329809) (lf 1153027620231151776) (lf 121510330736797) (lf 3260709))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 1053944579064430754) (lf 12175328519692063703106) (lf 495452590436827174)) (node (node (lf 6493974569610265067656) (lf 109964048269376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879653521) (lf 14027448465) (lf 17248936145)) (node (lf 51129237069845) (lf 4094009373) (lf 136904298930389) (lf 69827176415294)) (node (lf 29139809902597) (lf 46734143692805) (lf 69825364451415) (lf 3309875))) (node (node (node (lf 1122313) (lf 1597475) (lf 1122313) (lf 1122313)) (lf 12684992653) (lf 7315497029) (lf 15638257865)) (node (node (lf 29139004465171) (lf 15033983072) (lf 29139004465171) (lf 29139004465171)) (lf 29140480991253) (lf 6107619411) (lf 679987)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 14967087323) (lf 17249018049)) (node (lf 56627600613383) (lf 56630687899719) (lf 1144037465621479630) (lf 3342667)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372936) (lf 8486466157489704943750) (lf 123709890896033)) (node (node (lf 13490069641) (lf 17046986878) (lf 13490069641) (lf 13490069641)) (lf 16040452263) (lf 5302181903) (lf 1941739)) (node (node (lf 14295408773) (lf 126458065109076) (lf 14295408773) (lf 14295408773)) (lf 4228358203) (lf 8117540287063797563540) (lf 1153058410180968664)) (node (lf 6510092321) (lf 35738289045536) (lf 6510321693) (lf 3227925))) (node (node (node (lf 4630683653) (lf 126453501706256) (lf 4630683653) (lf 4630683653)) (lf 483375) (lf 119311039013061) (lf 1099005867595432100)) (node (node (lf 5301739535) (lf 13087703092) (lf 5301739535) (lf 5301739535)) (lf 11879702697) (lf 44535523123217) (lf 16040911023)) (node (node (lf 14496825480) (lf 15435915366) (lf 14496825480) (lf 14496825480)) (lf 4362575931) (lf 122060220809414) (lf 8255283293)) (node (lf 1008911880453062800) (lf 1597507) (lf 995415378645057692) (lf 3227943))) (node (node (node (lf 4764803079) (lf 126454307012636) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 1925325) (lf 1071984270166999238)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959857203) (lf 15101206733) (lf 17248886961)) (node (lf 51131384569877) (lf 103916399665309) (lf 16711885013) (lf 1153061709118554334)) (node (lf 95119098552453) (lf 13758963909) (lf 6376054863) (lf 3350935))) (node (node (node (lf 40133315338245) (lf 13423108168) (lf 40133315338245) (lf 40133315338245)) (lf 1433647) (lf 14027432133) (lf 15638257833)) (node (node (lf 46731190509573) (lf 1597547) (lf 46731190509573) (lf 46731190509573)) (lf 29140413874196) (lf 14295916691) (lf 2007251)) (node (lf 2214780943) (lf 8523341883) (lf 14967070931) (lf 3162371)) (node (lf 96218610196615) (lf 56630151012359) (lf 53332690051105) (lf 3178845)))) (node (node (node (node (lf 1597573) (lf 85771570872336) (lf 1597573) (lf 1597573)) (lf 128104447402149) (lf 40136939708425) (lf 9445746397716005191840)) (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 14027448519) (lf 1941613)) (node (node (lf 117110136348821) (lf 139652204838996) (lf 117110136348821) (lf 117110136348821)) (lf 4228341811) (lf 9003002018649834291348) (lf 140754200363224)) (node (lf 53330676293649) (lf 106115691323553) (lf 6241755165) (lf 3244315))) (node (node (node (lf 10000343173) (lf 139647641436176) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 7969930299079227113608) (lf 61029942616135)) (node (node (lf 1187857) (lf 123157382692916) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 10404369013426366930962) (lf 16643981419) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 35738221977629) (lf 14564384981) (lf 8188166204)) (node (lf 417827) (lf 811075) (lf 69825498701915) (lf 3195179))) (node (node (node (lf 4765048839) (lf 139648446742556) (lf 4765048839) (lf 4765048839)) (lf 3984766962290204639244) (lf 1794243) (lf 1071983720075411622)) (node (node (lf 3422724115) (lf 139650862661696) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 123709085524113) (lf 1153052362329948336)) (node (lf 103914386186381) (lf 103915996946589) (lf 16711885001) (lf 1148555359906676926)) (node (lf 11342749829) (lf 13490495621) (lf 123710025195735) (lf 3342661))) (node (node (node (lf 9740205138888510980100) (lf 14362632278) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 7449485359) (lf 15906480325) (lf 1908905)) (node (node (lf 10182981046450943836164) (lf 17046683715) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 846776247694688404) (lf 8043744303020015894674) (lf 2056371)) (node (lf 1812127759) (lf 140200686117051) (lf 1810525) (lf 3252619)) (node (lf 127004935774343) (lf 118211393167559) (lf 53332622934048) (lf 3228003)))) (node (node (node (node (lf 1335443) (lf 98965710602256) (lf 1335443) (lf 1335443)) (lf 128104984289417) (lf 468418346611163144) (lf 1859683)) (node (node (lf 112709673787525) (lf 123156577386536) (lf 112709673787525) (lf 112709673787525)) (lf 35737416605737) (lf 14966972615) (lf 15906480301)) (node (node (lf 10805747849) (lf 15772336214) (lf 10805747849) (lf 10805747849)) (lf 12685107379) (lf 51682885648406) (lf 1007675)) (node (lf 15100813469) (lf 141300197728433) (lf 121510733455517) (lf 3326241))) (node (node (node (lf 11074117765) (lf 98966515908636) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 8560262142083443753096) (lf 495453140528414790)) (node (node (lf 44533509398537) (lf 136351522422836) (lf 44533509398537) (lf 44533509398537)) (lf 12953460909) (lf 14027448521) (lf 17248936173)) (node (node (lf 119859250946194) (lf 139654620758136) (lf 119859250946194) (lf 119859250946194)) (lf 4362575901) (lf 136903762043081) (lf 2089087)) (node (lf 1466531) (lf 1859779) (lf 6510338135) (lf 3326251))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 5436448837) (lf 57731273269289)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (lf 12550824083) (lf 1728595) (lf 1007699)) (node (lf 8117288054694580748428) (lf 851282596235411612) (lf 8255152219) (lf 17249067233)) (node (lf 6641602578041397330052) (lf 7822338331541218279556) (lf 140202833862863) (lf 3162443))) (node (node (node (lf 11342520455) (lf 15436374118) (lf 11342520455) (lf 11342520455)) (lf 7449600047) (lf 8707854109071898083468) (lf 16712016073)) (node (node (lf 14295408787) (lf 123158724870216) (lf 14295408787) (lf 14295408787)) (lf 9002857884217955877012) (lf 50583239802948) (lf 1126034062429536434)) (node (lf 423372451980984334) (lf 17114325179) (lf 6241869909) (lf 3350935)) (node (lf 8486285992611741450374) (lf 118210990497927) (lf 141302345490653) (lf 3195245))))) (node (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (lf 26940786647049) (lf 8486466157489772093634) (lf 141302345490593)) (node (node (lf 11342520453) (lf 16643981347) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 5436465167) (lf 909419)) (node (node (lf 12147990677) (lf 139651399532616) (lf 12147990677) (lf 12147990677)) (lf 1458342) (lf 121510330785941) (lf 2007221)) (node (lf 6509830173) (lf 292768064666468384) (lf 53332555767837) (lf 3244301))) (node (node (node (lf 4630585349) (lf 116557896908816) (lf 4630585349) (lf 4630585349)) (lf 1044931881915941000) (lf 110514274869385) (lf 1099008067021586628)) (node (node (lf 918828891648401540) (lf 139649252048936) (lf 918828891648401540) (lf 918828891648401540)) (lf 11215908654132681342992) (lf 16040714383) (lf 13503584176538449985582)) (node (node (lf 118757994430600) (lf 15772418144) (lf 118757994430600) (lf 118757994430600)) (lf 1548349) (lf 122060287959250) (lf 17114816699)) (node (lf 15100813457) (lf 9445602264933595480224) (lf 1008927827197329612) (lf 3309861))) (node (node (node (lf 1105927) (lf 116558702215196) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 1695949) (lf 131407277777063)) (node (node (lf 7674566190327676371080) (lf 116561118134336) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12953460881) (lf 123709085556937) (lf 17248936113)) (node (lf 33537319477269) (lf 95507501207548606221221916) (lf 15101272277) (lf 69826371108926)) (node (lf 10773096719422698307588) (lf 11953832472922519257092) (lf 6376087639) (lf 3178813))) (node (node (node (lf 22541129293831) (lf 1335363) (lf 22541129293831) (lf 22541129293831)) (lf 15906349229) (lf 5167947789) (lf 15638257833)) (node (node (lf 46731190509587) (lf 15435874371) (lf 46731190509587) (lf 46731190509587)) (lf 33538661720085) (lf 5839151123) (lf 67076786634802)) (node (lf 2214813719) (lf 4362592303) (lf 14832853203) (lf 141303956119745)) (node (lf 10846892702916925472774) (lf 47833655336967) (lf 1144036915530088654) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (lf 468400752277356552) (lf 1646665) (lf 141302345441441)) (node (node (lf 110512261177481) (lf 98967321215016) (lf 110512261177481) (lf 110512261177481)) (lf 12819226767) (lf 7449862223) (lf 1958123)) (node (node (lf 14295670933) (lf 14227955796) (lf 14295670933) (lf 14295670933)) (lf 4094124083) (lf 9003002018649834406036) (lf 140754200461544)) (node (lf 35736342732817) (lf 35738154827808) (lf 6241820749) (lf 3277077))) (node (node (node (lf 4630814725) (lf 9664552976) (lf 4630814725) (lf 4630814725)) (lf 876591) (lf 114912455598217) (lf 1099008066618687652)) (node (node (lf 9961593105863934074886) (lf 109963242962996) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751783057) (lf 53331750412305) (lf 17114718415)) (node (node (lf 118757994430600) (lf 15772467302) (lf 118757994430600) (lf 118757994430600)) (lf 4094124085) (lf 123709622509781) (lf 8255152189)) (node (lf 1335331) (lf 565315) (lf 1008927826794610844) (lf 3309863))) (node (node (node (lf 4764852231) (lf 10469859356) (lf 4764852231) (lf 4764852231)) (lf 4094009381) (lf 1695939) (lf 1071984270166999206)) (node (node (lf 7674638256168252833928) (lf 12885778496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187603) (lf 123709085556881) (lf 1153052362330144976)) (node (lf 2213753419977885646860) (lf 106115557138605) (lf 136904298930377) (lf 1153061709118554302)) (node (lf 11611218085) (lf 112713432342661) (lf 8523604055) (lf 3178821))) (node (node (node (lf 40134925950981) (lf 14227767331) (lf 40134925950981) (lf 40134925950981)) (lf 3288719399) (lf 14832771277) (lf 128108608430249)) (node (node (lf 46732801187861) (lf 1925315) (lf 46732801187861) (lf 46732801187861)) (lf 270245118056103956) (lf 14698602707) (lf 2007219)) (node (lf 4228128791) (lf 8523341871) (lf 16846151899) (lf 3187075)) (node (lf 127005338443943) (lf 56630687883271) (lf 53332689952801) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 9663963152) (lf 1204359) (lf 1204359)) (lf 97318121824393) (lf 44535120437257) (lf 9445746397716005126304)) (node (node (lf 15944059559941) (lf 109962437656616) (lf 15944059559941) (lf 15944059559941)) (lf 35737416622121) (lf 14966989007) (lf 1639370194860736556)) (node (node (lf 7822230220957683957892) (lf 123159664394326) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8254906427) (lf 1761367) (lf 2056315)) (node (lf 10625756967207516209168) (lf 141300197744817) (lf 105180088500219139439820828) (lf 3293467))) (node (node (node (lf 11074084997) (lf 10469269532) (lf 11074084997) (lf 11074084997)) (lf 1417379) (lf 8560226109437932765320) (lf 61029808365639)) (node (node (lf 26939175854089) (lf 126455917625396) (lf 26939175854089) (lf 26939175854089)) (lf 97318390276241) (lf 12396576851988690042896) (lf 140203773255855)) (node (node (lf 102814874558611) (lf 16644923512) (lf 102814874558611) (lf 102814874558611)) (lf 4362575925) (lf 123709622509769) (lf 8188035132)) (node (lf 811043) (lf 1614019) (lf 6510338139) (lf 3244331))) (node (node (node (lf 9597689991) (lf 11274616867) (lf 9597689991) (lf 9597689991)) (lf 11879686309) (lf 1925339) (lf 1908841)) (node (node (lf 3422740499) (lf 13422362691) (lf 3422740499) (lf 3422740499)) (lf 12148170899) (lf 14027399313) (lf 1153052362061512880)) (node (lf 103914386137229) (lf 864795044787683500) (lf 9150593986187843240136) (lf 17249067257)) (node (lf 12148121765) (lf 14295867589) (lf 140202833862875) (lf 3211591))) (node (node (node (lf 9731907719) (lf 15033172003) (lf 9731907719) (lf 9731907719)) (lf 4228243495) (lf 13758931085) (lf 16712016073)) (node (node (lf 10182981059645553156114) (lf 17047249022) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1098981675319574692) (lf 1744981) (lf 1859795)) (node (lf 4228079639) (lf 12953575599) (lf 53332555817045) (lf 3260675)) (node (lf 11745419399) (lf 127007486189767) (lf 436900847076114464) (lf 3309923)))) (node (node (node (node (lf 1597587) (lf 105562780467216) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 468418346611146760) (lf 13060772241828601151522)) (node (node (lf 95118293082253) (lf 126455112319016) (lf 95118293082253) (lf 95118293082253)) (lf 26941055115281) (lf 16040714439) (lf 1957999)) (node (node (lf 14563942549) (lf 136353804124246) (lf 14563942549) (lf 14563942549)) (lf 12685107355) (lf 47834259308566) (lf 8523833435)) (node (lf 106113677893777) (lf 141300197728417) (lf 123709890928845) (lf 3178789))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (lf 1925295) (lf 647245) (lf 495453140528414758)) (node (node (lf 2951623176328392572936) (lf 139650057355316) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11879686289) (lf 114912858284177) (lf 16040960209)) (node (lf 1286173) (lf 33538661785629) (lf 14564384969) (lf 69826438225983)) (node (lf 1859747) (lf 1613893) (lf 69825498701903) (lf 3178801))) (node (node (node (lf 13355835527) (lf 12885426211) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 6241787981) (lf 66527500509225)) (node (node (lf 14161240211) (lf 14362001475) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 5839167571) (lf 1007667)) (node (lf 8117414157133615939732) (lf 864795044384964764) (lf 6376087635) (lf 17249067201)) (node (lf 1368103) (lf 1630279) (lf 140202699612375) (lf 3195211))) (node (node (node (lf 13490004103) (lf 876579) (lf 13490004103) (lf 13490004103)) (lf 4058562945784431820814) (lf 1695823) (lf 16712016041)) (node (node (lf 99516339626131) (lf 126457259802696) (lf 99516339626131) (lf 99516339626131)) (lf 1098981675319459988) (lf 50583239802900) (lf 2040053)) (node (lf 423372451980951566) (lf 17114325167) (lf 51133398294557) (lf 3178761)) (node (lf 1384489) (lf 127007083520135) (lf 123710025212065) (lf 3244397))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 155655) (lf 155655)) (lf 468400752277372964) (lf 7896134315035445444742) (lf 123709890961617)) (node (node (lf 13490004101) (lf 16644333688) (lf 13490004101) (lf 13490004101)) (lf 12819226791) (lf 6375989319) (lf 876643)) (node (node (lf 14295474325) (lf 117661971955796) (lf 14295474325) (lf 14295474325)) (lf 1556646) (lf 117112149942421) (lf 16443416757)) (node (lf 4362346513) (lf 35738289143856) (lf 6510321741) (lf 3244303))) (node (node (node (lf 2483134469) (lf 117657408552976) (lf 2483134469) (lf 2483134469)) (lf 385069) (lf 119311039013063) (lf 1099008067021586596)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 106114751783081) (lf 1712209) (lf 17114718439)) (node (node (lf 14496825492) (lf 136354475212896) (lf 14496825492) (lf 14496825492)) (lf 35738222026805) (lf 118761685926086) (lf 16846119099)) (node (lf 15101075617) (lf 1153027620231053472) (lf 1008927827197329564) (lf 3326245))) (node (node (node (lf 1543577607) (lf 117658213859356) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 1679555) (lf 128108608413863)) (node (node (lf 7674638247921714299016) (lf 117660629778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7084346957107568115856) (lf 14027432137) (lf 17248919785)) (node (lf 51129505521685) (lf 106115557187765) (lf 136903762026697) (lf 141304358756543)) (node (lf 10773132750418740527108) (lf 11953868503918561476612) (lf 8523604059) (lf 3244351))) (node (node (node (lf 40133315338247) (lf 1597603) (lf 40133315338247) (lf 40133315338247)) (lf 15906218125) (lf 7315628109) (lf 16712016103)) (node (node (lf 46732801122323) (lf 15436636262) (lf 46732801122323) (lf 46732801122323)) (lf 32988906012708) (lf 14430150867) (lf 2056437)) (node (lf 4228128795) (lf 69823350956079) (lf 16846135515) (lf 17248821441)) (node (lf 10847144907794593103878) (lf 56629748359175) (lf 1843297) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 44535120453701) (lf 9445746397716005191888)) (node (node (lf 13490266249) (lf 105564391079976) (lf 13490266249) (lf 13490266249)) (lf 16040583343) (lf 7449731087) (lf 1925347)) (node (node (lf 99516339626117) (lf 15772319828) (lf 99516339626117) (lf 99516339626117)) (lf 4094124059) (lf 9002984002601856041108) (lf 140754200461528)) (node (lf 53328528777233) (lf 106115691421873) (lf 51132995575837) (lf 3293461))) (node (node (node (lf 2508919334607006007301) (lf 15771762704) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 876603) (lf 119310502109321) (lf 1099008067021340836)) (node (node (lf 113809185431687) (lf 116560312827956) (lf 113809185431687) (lf 113809185431687)) (lf 12953460911) (lf 53331750395977) (lf 17114718383)) (node (node (lf 3959660571) (lf 136354877866086) (lf 3959660571) (lf 3959660571)) (lf 4094124061) (lf 119311441764553) (lf 7315628093)) (node (lf 303139) (lf 581699) (lf 1826911) (lf 3326247))) (node (node (node (lf 2617434119) (lf 15771861020) (lf 2617434119) (lf 2617434119)) (lf 7315234853) (lf 1794255) (lf 1044962122311188646)) (node (node (lf 1204243) (lf 15772155968) (lf 1204243) (lf 1204243)) (lf 11289668610479358230546) (lf 14027432081) (lf 1153052362330144944)) (node (lf 3394471143134332141580) (lf 106115557138589) (lf 15101272265) (lf 1153061709118423230)) (node (lf 99517145063557) (lf 14295834821) (lf 8523604047) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 14228414548) (lf 40134926016521) (lf 40134926016521)) (lf 4228259887) (lf 15906513101) (lf 2040041)) (node (node (lf 46732801122309) (lf 16643981379) (lf 46732801122309) (lf 46732801122309)) (lf 32988905898004) (lf 14430134419) (lf 2056419)) (node (lf 6375612439) (lf 11732696719620923932718) (lf 14967070875) (lf 3195139)) (node (lf 11342766215) (lf 98531217785703672605851654) (lf 53332622934096) (lf 3342687)))) (node (node (node (node (lf 1335431) (lf 10939924496) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 468418346611163204) (lf 9445746397715736690848)) (node (node (lf 9887797121271134789636) (lf 116559507521576) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 26941189333009) (lf 16040730831) (lf 1941709)) (node (node (lf 5838659603) (lf 126458199326806) (lf 5838659603) (lf 5838659603)) (lf 4501284810151336230938) (lf 52232641470535) (lf 1040507)) (node (lf 10805813393) (lf 141300197744801) (lf 123709890978005) (lf 3326235))) (node (node (node (lf 13221568645) (lf 10940022812) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 8560262138234951729288) (lf 56631493189671)) (node (node (lf 26940249612297) (lf 12080472116) (lf 26940249612297) (lf 26940249612297)) (lf 11879686313) (lf 12396644407632502292496) (lf 9372022478413690945710)) (node (node (lf 120407060603027) (lf 17046683755) (lf 120407060603027) (lf 120407060603027)) (lf 35738221912093) (lf 136904298930391) (lf 67077457805372)) (node (lf 1351843) (lf 1630403) (lf 53332690001999) (lf 3260715))) (node (node (node (lf 11208302727) (lf 11275624488) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 1053962173398220994) (lf 66527500755017)) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (lf 1532083) (lf 15101206673) (lf 1153051262549885104)) (node (lf 121506572181645) (lf 864795044787683484) (lf 1794139) (lf 141304358969569)) (node (lf 11611185285) (lf 13758931077) (lf 123710025162959) (lf 3227975))) (node (node (node (lf 92918464454791) (lf 15033720928) (lf 92918464454791) (lf 92918464454791)) (lf 3154436111) (lf 14832738445) (lf 16712016041)) (node (node (lf 10537312403) (lf 116561655005256) (lf 10537312403) (lf 10537312403)) (lf 1098981675319574676) (lf 46734814781461) (lf 1859763)) (node (lf 6375858199) (lf 17114341567) (lf 6510321755) (lf 3293443)) (node (lf 15503581351) (lf 113812943986823) (lf 53332622835744) (lf 3342691)))) (node (node (node (node (lf 873787397950718084) (lf 9664225296) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915957412) (lf 114912455614661) (lf 1892579)) (node (node (lf 112710479126669) (lf 11275165736) (lf 112710479126669) (lf 112710479126669)) (lf 35737416605713) (lf 13893165199) (lf 69826438291535)) (node (node (lf 14563844233) (lf 139652339056726) (lf 14563844233) (lf 14563844233)) (lf 16845873339) (lf 51682885550102) (lf 8523833403)) (node (lf 123705863938193) (lf 869299194305052832) (lf 123709890928797) (lf 3195173))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 1532067) (lf 745549) (lf 468430992672604198)) (node (node (lf 2951695233922430500872) (lf 12885450816) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 106114751733905) (lf 15101206735) (lf 16040927441)) (node (lf 33537319477275) (lf 4094074925) (lf 16711885015) (lf 69827176546398)) (node (lf 1351717) (lf 46734412161093) (lf 6510338127) (lf 3244337))) (node (node (node (lf 13356032135) (lf 12886237248) (lf 13356032135) (lf 13356032135)) (lf 11611185293) (lf 7315529805) (lf 1908967)) (node (node (lf 945853788618653843) (lf 14362894422) (lf 945853788618653843) (lf 945853788618653843)) (lf 33538661834789) (lf 6107603027) (lf 811091)) (node (lf 8117414157133615939724) (lf 1564735) (lf 8255135771) (lf 141304358772929)) (node (lf 25841275035655) (lf 47834058006599) (lf 140202699579599) (lf 3244363))) (node (node (node (lf 110512261111943) (lf 1925155) (lf 110512261111943) (lf 110512261111943)) (lf 11879702695) (lf 5436465223) (lf 15638012073)) (node (node (lf 117108525670547) (lf 13422649416) (lf 117108525670547) (lf 117108525670547)) (lf 12819259559) (lf 46734747664404) (lf 16712114389)) (node (lf 1318945) (lf 1144019871287689390) (lf 6241869853) (lf 3211529)) (node (lf 26940786663461) (lf 127008023109831) (lf 123710025179345) (lf 3309933))))) (node (node (node (node (node (lf 548871) (lf 3309935) (lf 548871) (lf 548871)) (lf 468396903785332744) (lf 8486430125394151096454) (lf 141302345474257)) (node (node (lf 11342585993) (lf 17046683683) (lf 11342585993) (lf 11342585993)) (lf 11745419407) (lf 7449731143) (lf 1007723)) (node (node (lf 12147925125) (lf 123159530176596) (lf 12147925125) (lf 12147925125)) (lf 12752142502) (lf 9003002018649834406084) (lf 2039929)) (node (lf 6509830161) (lf 35738289143840) (lf 53332555702301) (lf 3178773))) (node (node (node (lf 2483200005) (lf 123154966773776) (lf 2483200005) (lf 2483200005)) (lf 483373) (lf 128106595147913) (lf 1062977070576468132)) (node (node (lf 3154255887) (lf 12080144436) (lf 3154255887) (lf 3154255887)) (lf 97318524493969) (lf 53331750412361) (lf 16040911055)) (node (node (lf 14496727176) (lf 139653010145376) (lf 14496727176) (lf 14496727176)) (lf 35738222026781) (lf 122060287959238) (lf 1144052309766652090)) (node (lf 123708011454609) (lf 1153027620096835744) (lf 1008927827197264028) (lf 3211559))) (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 1794253) (lf 131407143297191)) (node (node (lf 7674638256168252850316) (lf 123158187999296) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 114912724066449) (lf 17248919761)) (node (lf 51129237020685) (lf 106115557187741) (lf 14564368585) (lf 140203773386943)) (node (lf 99517413531813) (lf 117111747322053) (lf 69825364418639) (lf 3277119))) (node (node (node (lf 40134925950983) (lf 13422362659) (lf 40134925950983) (lf 40134925950983)) (lf 8707709976289488437388) (lf 7315496973) (lf 15638257865)) (node (node (lf 29139004465157) (lf 1925187) (lf 29139004465157) (lf 29139004465157)) (lf 32988906012692) (lf 14698586323) (lf 2007267)) (node (lf 6375612443) (lf 8523358271) (lf 14832853147) (lf 1157564758855778496)) (node (lf 11745435815) (lf 56630687948871) (lf 53332690051153) (lf 3293521)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 57729259987013) (lf 8302034753247350751392)) (node (node (lf 7379454313395251101828) (lf 11274838056) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040452239) (lf 4058707078566841466894) (lf 2056427)) (node (node (lf 117108525670533) (lf 136353669906516) (lf 117108525670533) (lf 117108525670533)) (lf 8254890043) (lf 9003002017000365523092) (lf 136905574121688)) (node (lf 53330676293661) (lf 106115691421857) (lf 6241820701) (lf 3326229))) (node (node (node (lf 9463472261) (lf 136349106503696) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 113261375774854) (lf 117659824472116) (lf 113261375774854) (lf 113261375774854)) (lf 11879702673) (lf 44535388905489) (lf 140203773452495)) (node (node (lf 6107144219) (lf 139653412798566) (lf 6107144219) (lf 6107144219)) (lf 35738221977645) (lf 136903762043093) (lf 8188166236)) (node (lf 319523) (lf 680003) (lf 53332690034775) (lf 3162411))) (node (node (node (lf 4764917767) (lf 136349911810076) (lf 4764917767) (lf 4764917767)) (lf 7315365933) (lf 1925327) (lf 1071984270166769830)) (node (node (lf 1543675923) (lf 136352327729216) (lf 1543675923) (lf 1543675923)) (lf 1482931) (lf 15101206729) (lf 1071986469257216176)) (node (lf 3394471143134332092428) (lf 106115557073053) (lf 16711950553) (lf 1153061708313116862)) (node (lf 12148088997) (lf 117111478853765) (lf 105785658228184424664186958) (lf 3293509))) (node (node (node (lf 9740061023700435124228) (lf 14362001443) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3288719375) (lf 14832738501) (lf 1908937)) (node (node (lf 10182836931262867980292) (lf 16644595832) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996881045) (lf 14698569875) (lf 2056403)) (node (lf 6375858209) (lf 12953575611) (lf 14698569883) (lf 3227907)) (node (lf 15503532199) (lf 98531217821735768159698950) (lf 436900847076114464) (lf 3162467)))) (node (node (node (node (lf 1597575) (lf 92368640737296) (lf 1597575) (lf 1597575)) (lf 128104447402121) (lf 468414498119122952) (lf 9445746396616225063072)) (node (node (lf 86321394720901) (lf 117659019165736) (lf 86321394720901) (lf 86321394720901)) (lf 35737416622097) (lf 14027448463) (lf 1941677)) (node (node (lf 5838659591) (lf 14362173526) (lf 5838659591) (lf 5838659591)) (lf 12819341499) (lf 51682885648454) (lf 1007707)) (node (lf 12953329821) (lf 106115557105825) (lf 123709890977949) (lf 3244321))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (lf 1925293) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 44532435656713) (lf 15772057652) (lf 44532435656713) (lf 44532435656713)) (lf 106114751766673) (lf 123709085573321) (lf 16040960233)) (node (node (lf 119859250954395) (lf 17047576702) (lf 119859250954395) (lf 119859250954395)) (lf 4362575917) (lf 15101272279) (lf 7248511036)) (node (lf 1368227) (lf 1728707) (lf 69825498701911) (lf 3309867))) (node (node (node (lf 13355786375) (lf 12080021539) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 1679437) (lf 66527500754985)) (node (node (lf 14161191059) (lf 14227767363) (lf 14161191059) (lf 14161191059)) (lf 1466515) (lf 8265082710607389065360) (lf 1007715)) (node (lf 6936696433977169445004) (lf 864795044787617948) (lf 6376104027) (lf 141304358969537)) (node (lf 12148056197) (lf 14295801989) (lf 140202833862871) (lf 3342663))) (node (node (node (lf 110510650499207) (lf 15435874339) (lf 110510650499207) (lf 110510650499207)) (lf 7449468967) (lf 15906480269) (lf 15638012073)) (node (node (lf 12147925139) (lf 117661166649416) (lf 12147925139) (lf 12147925139)) (lf 1098977826827436180) (lf 51132995510293) (lf 1728691)) (node (lf 279240770828025870) (lf 140200686117039) (lf 53332555816989) (lf 3326211)) (node (lf 15503515783) (lf 127008023060679) (lf 53332488618016) (lf 3178861)))) (node (node (node (node (lf 1089541) (lf 13087408144) (lf 1089541) (lf 1089541)) (lf 1044928033423917192) (lf 119310502125765) (lf 15637979301)) (node (node (lf 112711552868493) (lf 15771959336) (lf 112711552868493) (lf 112711552868493)) (lf 35737416572945) (lf 16040845519) (lf 69826438291503)) (node (node (lf 14563942537) (lf 126458870415456) (lf 14563942537) (lf 14563942537)) (lf 12819325083) (lf 122610110881991) (lf 8255135803)) (node (lf 123708011454621) (lf 1153027620231151792) (lf 123709890863261) (lf 3227941))) (node (node (node (lf 13221666949) (lf 13087506460) (lf 13221666949) (lf 13221666949)) (lf 1925307) (lf 876621) (lf 495453140528185382)) (node (node (lf 2951695242168969052172) (lf 13087801408) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12953460905) (lf 123709085573265) (lf 16040927409)) (node (lf 33537051025429) (lf 4094074909) (lf 123709622493385) (lf 69827176546366)) (node (lf 29140078370853) (lf 42336097181701) (lf 8523620447) (lf 3277107))) (node (node (node (lf 891803995215036551) (lf 548899) (lf 891803995215036551) (lf 891803995215036551)) (lf 15906218149) (lf 6241755205) (lf 16712016103)) (node (node (lf 1220629) (lf 15033172035) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 5704933395) (lf 811059)) (node (lf 8117414155484147122316) (lf 4362592315) (lf 4501428942933745877018) (lf 17249018081)) (node (lf 56628003282983) (lf 56630151028807) (lf 1008928926708973774) (lf 3293515))) (node (node (node (lf 9731907717) (lf 1335403) (lf 9731907717) (lf 9731907717)) (lf 12819243183) (lf 6376005711) (lf 1925227)) (node (node (lf 117110136283283) (lf 15772221512) (lf 117110136283283) (lf 117110136283283)) (lf 12752142502) (lf 414377900465750036) (lf 16712114357)) (node (lf 2214830097) (lf 1581121) (lf 53332555767885) (lf 3293449)) (node (lf 22542605918217) (lf 118211393151111) (lf 141302345490649) (lf 3342701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x145a49dc3e10a2d 0xbea49ec3e70b6a 0xc02178c2f10dd6 0x1c543a042fb859e) (w 0x250626d8518927f 0x250e12d825d02ad 0x251639786d909f1 0xdc61b883770481)) (q (w 0x28a4a3c6d90e81 0xd3417a494988e6 0x25362ee85209297 0x57e239846f02bd) (w 0x189e31386e70c59 0x192a316c2130739 0x1bbc3a4494f8dea 0x58418d813892a3))) (q (q (w 0x1b8428c495382b2 0x1444374850892ab 0x1446377850a8a13 0x1cca4abc4db09f5) (w 0xfc429349598e2a 0x154447a495b8baa 0x151c487495d8a92 0x23e24aec95d1202)) (q (w 0x24024afc5510a9e 0x257e4af89250a9a 0x258645585471159 0x1f6a4b1c10b0a15) (w 0x150c44c4965901e 0x1bf43844967912a 0x25ae3ae861092d3 0x25b647c8547120d)))) (q (q (q (w 0x25b42a6854311e9 0x23e429d891292db 0x14dc2a688f692df 0x19dc311496f92de) (w 0x25ce1fb852492e3 0x25d628b86d90e79 0x231a4bbc3c70a0d 0x249a4bcc8c10a9a)) (q (w 0x258a4bdc9030a9a 0xfe429349638e0a 0x20e4085884292fb 0x2606158824092ff) (w 0x185a4c1c3c70a11 0x42c4454985899e 0x24424c4c895130f 0x1f7a4c5c8bb0216))) (q (q (w 0x8bc22087b70fd6 0x263e0f68302931b 0x25d24c8c2d305e9 0x72246c489091a) (w 0x71c178497587f2 0x26561ae83009327 0x1ee611787790f71 0xfe438786e90a49)) (q (w 0x2666272850a932f 0xc024cdc1ed0609 0xd741c4499d85ae 0x40c08288ac933f) (w 0xb3c17a497f92fe 0x10da4d1c7051343 0x9024d2c43508d2 0x23bc00e49a784a6))))) (q (q (q (q (w 0x154448d48ef910a 0x14f447b49a98a76 0xc124d4c9a91202 0xde412049ab83ce) (w 0x26be37b850e935b 0x26c645881a51149 0x230a4bac3b512e9 0x23124d9c907034a)) (q (w 0x231a4dac913034a 0x87a4dbc199032e 0x13f24dcc1b5036e 0x17444be49bb89b6) (w 0x26fe0cc8122937b 0xc0a4e0c71b0e81 0x1b8427e49c38dee 0x1ede3db822e938b))) (q (q (w 0x11524e3c49b0d69 0x185c24c856108de 0xafc1d249c98c2a 0x65c081812a9397) (w 0x6dc0dc8302939b 0x162419f8732939f 0x274e2c4873293a3 0x14324eac5a11305)) (q (w 0x22409149d7879a 0x11a4236862293b3 0x129434a86ce93b7 0x277e37d870e93bb) (w 0x2786142827d0739 0x18a24f1c0df024d 0x1c9437c49e5879a 0x27a6262843893cf)))) (q (q (q (w 0xb9a4f5c33f05c9 0x16dc28b49ed8dc2 0x27c62dc851693df 0x20024f9c1890be1) (w 0x2596350844112ca 0x27d610281bd0c49 0x6244fbc3670711 0x1dba4fdc29113f3)) (q (w 0x27f600487b31016 0x24fa4ffc5710a1d 0x1a443984a0186ce 0x281619187309407) (w 0x27ba503c2cf05ed 0xc8c17a4a0989b6 0x9040e982f29417 0x283e0e78624941b))) (q (q (w 0x1dda143c287015d 0xb4c06e47778ef2 0x284616a86f88ef3 0xe22509c4eb0e4a) (w 0x20421c4a158312 0x1dac3e583c2942f 0x286e22087d91433 0x9024c8c0fb1321)) (q (w 0x16b45004a1d85aa 0x288638a872e943f 0x13ea511c1bd0c51 0xba2512c58301d6) (w 0xdbc1d04a27837a 0x28ae37d87089453 0x1b34248869908a9 0x1b2a516c3b50da6)))))) (q (q (q (q (q (w 0x1c2a517c6d304b2 0x147c3a44a318df6 0x28ce38587110dca 0xe2a51ac7230481) (w 0x12942fb4a378666 0x28ee348872e9473 0x1dbe3b8876f0011 0x13ea3b8c6fb0c45)) (q (w 0x6f43134a3d8dc2 0xe7a520c691147f 0x1b2a521c28504fa 0x1bfc3854a4589ae) (w 0x29262df85f0948f 0x279a525c3230e65 0x118439749e789d6 0x293e1068626949b))) (q (q (w 0x1f643b587f70d25 0x28741804a518882 0x1402529c1b703ea 0xb3c1794a5581be) (w 0x29660f5824094af 0x8ba52dc35d0e7d 0x74c52b49fd93fa 0x297e3b088d094bb)) (q (w 0x8ba530c6db05cd 0x1b6439747b38f66 0x1f742204a6389f6 0x29961a282408fbb) (w 0x299e1a883490481 0x13e4534c6d90e65 0x29b64e282e894d7 0x99a537c25b05e9)))) (q (q (q (w 0xeec27e4a718136 0x29d636d874094e7 0x2253bc57f09f1 0x1da23b5c76b0ed2) (w 0x17c23b4c0091432 0xdd43a54a198b06 0x28d63478a3494f3 0x17c253dc5810be1)) (q (w 0x12443694a7d8b5a 0x37c2b8850a94ff 0x2a0e1b383869503 0x18a2542c5b91239) (w 0xccc5014a8787ae 0x2a2604d80c69407 0x1cca545c5b90be9 0x2a3e1738a8d8db6))) (q (q (w 0x1892548c2c705cd 0x1c544e84a93841a 0x2a5e1638300952b 0x142254cc2bb018d) (w 0xf3421c4a9b87ae 0x2a7e1e68506953b 0xd9c550c5bf127d 0x13a416b86f89547)) (q (w 0x3ac2c18956954b 0x2aa629e89de954f 0x30a511ca23040d 0x1bf43874aab80fe) (w 0x14f43874aad8a92 0x2ac607582e6955f 0x17c2559c0df09f5 0x13942914ab58306))))) (q (q (q (q (w 0xd9c3b088c2956f 0x28242df87150e82 0x2ae63228aad07b6 0x16044f987611189) (w 0x19145568ab9120a 0x1bec3228aaf0b7e 0x2ae62dc89f2955f 0x14f42c0891d14be)) (q (w 0x2abc556870f1222 0x297e3a986450df6 0xd4a555c0971555 0x2340954aaf8636) (w 0x2af614f838a9577 0x145a55fc33f1075 0x1bfc3874ac18db2 0x2b162dc8a7a9587))) (q (q (w 0xd2c5324ac78312 0x2b2612d835694cb 0xd6a565c1d705ed 0x28c21aac355046a) (w 0x28aa1adca5f0c8a 0x1012515c9270a9e 0x1b942a887490932 0xed438587111466)) (q (w 0x191c322805d1456 0x11c43124a2b86b6 0x1d7c4934a338c52 0x28ac3a98a2b06b6) (w 0x297e1b387409457 0x163c3994acd8b96 0x163c4ab4acf867e 0x1b32569c0eb15a3)))) (q (q (q (w 0x1c3a56ac6d308da 0x18e256bc6fd0a5e 0x1c3256cc51b0dba 0x163c27d4adb8a6a) (w 0x4b4097898c95bb 0x8c411a837c825f 0x2b8604d816095bf 0x1482571c6eb05fd)) (q (w 0xd1c1204ae58baa 0x2b9e1d283a104aa 0x2ba627585d10a41 0xbc2575c4ed0a49) (w 0x1b52576c3a704a6 0x1d32321c6d10c86 0xbd2577c3750bae 0x197c3854af18e06))) (q (q (w 0xd1c1a7824095e7 0x2bde1dd862a95eb 0x263257cc05d0605 0x18f257dc69d0d3e) (w 0x18743254afd8dba 0x2c0614281f895ff 0x2c0e37b89c30602 0x2c02582c0550251)) (q (w 0x1494181830115f2 0x2c1e15683a49603 0xe941d3837315e9 0x90457a8a289613) (w 0x28a658482b9055a 0x1852585c4c30c2d 0x12f430a4b0d8b5a 0x2c064e78b00961f))))))) (q (q (q (q (q (q (w 0x2c4625e85d50c29 0x2c4e2e885970c21 0x143258ac67911e9 0xf6c3284b178c3e) (w 0x2c6e1ae893e9633 0x191629286450605 0x2c7609480310249 0x2b2258fc65f13bd)) (q (w 0x2b2617b82f5062e 0x902590c54f163d 0xe9c1b783730572 0x7d417f4b238742) (w 0x2c9e1f0851c964b 0x902594c58f12b1 0xdd417f4b2b86de 0x2cbe34d8648965b))) (q (q (w 0x23ea577c75d15dd 0x18aa598c65b0cae 0x14dc0944b338d22 0x2cde2e5893e966b) (w 0x19324d3c27f134d 0x42c2864b3980ae 0x1b9c37a82f29677 0x1b9c37a82f6967b)) (q (w 0x1c142728b3a967f 0x11de23b80a49683 0x19323bbc7770011 0x18aa5a1c61d0cba) (w 0x1b420d425984b2 0x2d1e1568a64968b 0x2d2609480550605 0xe9c1d2837314c9)))) (q (q (q (w 0x2b2e3818aca9697 0xdf25a6c3e10c7d 0xdec4d64b4f862e 0x2d4611c8356935b) (w 0xb3c17d82850605 0x2d3e17d8b4f16a7 0x148a537ca6f05ed 0xd741824b558bae)) (q (w 0x2d6618e86f896af 0x2b2a5adc3391651 0x26b417d4b5d820e 0x2d8626a80ca96bf) (w 0xbd25b1c7151599 0x28325a7c2cf169e 0xbec5a9836f14ca 0x2d963b28b22941b))) (q (q (w 0x1d2a5b3c37505f5 0x199c21b4b69946a 0x1640604b6b899e 0x19b43854b6d80aa) (w 0x2cbe1ed8b2e96df 0xd625b8c0eb15b9 0x1d2a5b9c2310472 0x18743244b758de2)) (q (w 0x2de61b98b0696ef 0x1cfa5bdc0350a19 0xfec5b54b7d8e2a 0x1d343568a3496d7) (w 0x2d1c5914b7f8e9e 0xae41d34b479696 0xec4a44b4b8696 0xa1e02c82869293))))) (q (q (q (q (w 0x1ad2393c68f0e4d 0xed420446b58d16 0x100e1da84028813 0x1012203c3b5080d) (w 0xedc2784405876a 0xf661d983d889e3 0x7e24adc53312b5 0x6d40ec41f9836e)) (q (w 0x271e34589c683b3 0x281a5c0c6ff14ad 0x14c45a04a078dfe 0x269e0da89a69683) (w 0x1a4a4a5c1031295 0x6bc0f146938d02 0x7960d781e483c7 0xf12166c1b10599))) (q (q (w 0xeac1e143c58756 0xfbe1d683ee8787 0x1a8a1f6c3ad07d9 0x1a0c35046a38d06) (w 0x186e342861a8d43 0x7120e1c1ad0385 0x1c044f241c5835a 0x2aae0ca8aaa93cb)) (q (w 0x2cea543c701150d 0x14e44cb4b3b8e0a 0x27261d989c8932f 0x1232516c2371459) (w 0x162455a448d8b8e 0x2bee3418afa9707 0x223bac7750011 0x1dcc004476d8eda)))) (q (q (q (w 0x1dce3d7822e8013 0x8ba3d7c7b1045d 0x1efc166422f8f6a 0xb363e082cc8f63) (w 0x11023dac7d90881 0x1f7c22047bf8fb6 0x11063f084408f83 0x186a3ecc7f10c35)) (q (w 0x1fcc30d47db8fea 0x186e3f7861a8fbf 0x1ed23b9c80d0ee5 0x203430d47b5901a) (w 0x1e76407879c8c37 0x1db23f0c80f0ff1 0x203c3d7476d901e 0x1efe40787be8f5f))) (q (q (w 0x1e7a3c4c80b0f11 0x202c3d4479f9016 0x1f3640587cc8f53 0x1f623eac80b0fa9) (w 0x20143d047d99016 0x2640280088f43 0x1dfa117c805045d 0x1fac3c6477f8fd6)) (q (w 0x1e4e3f587928f1b 0x1f9a3e7c7eb0f9d 0x1fac3ba47e78fd6 0x1f063f587c08eeb) (w 0x1e523d2c7c90f49 0x1f243d647958f92 0x1e063e487808f5b 0x1e623c7c7c90f1d)))))) (q (q (q (q (q (w 0x23ac00e47998f92 0x112e225801c8f93 0x721dbc3b70039 0x218400e43b38766) (w 0x1fbe474801c8fd7 0x721d4c3a90039 0xee400e43b5876a 0x1116222801c8773)) (q (w 0x72228c4510039 0x235400e47f19122 0x1fd646c801c8fe7 0x723fcc8bf0039) (w 0x237400e480591e6 0x2036472801c9017 0x72407c8e10039 0x207c00e48619152))) (q (q (w 0x7641f801c903f 0x115200dc01b08a9 0x4422a483f90ca 0x5e00b84548023) (w 0x1f2222ac881107d 0x6ac3f547c99102 0x1fbe43f87ee8fd7 0xee21d4c8630751)) (q (w 0x6cc3ed43b98376 0x1f7e0d987de8fb7 0x1f6230dc1b30c35 0x21543f847d98366) (w 0x1fce43487f28fe3 0x1fe23fac86d0fe9 0x222440247f990ba 0x202e438880a900b)))) (q (q (q (w 0x203a406c8791019 0x2164430480f90ea 0x205640a881e907f 0xc1200ec8350039) (w 0x2ccc39b481f94a6 0x142428685710de6 0x1ec5b548618e02 0xb2c16489fc90cb)) (q (w 0xbb417381c11123 0x22fe3378a9c9153 0x6c47748d5899e 0x23664998011002e) (w 0x19bc26783d10871 0x23860f7864c91bb 0x239634a84c90d95 0x23a62e985d9002d))) (q (q (w 0x23ae0e782d305ed 0x1432479c9ad0601 0xcc41c54a538776 0x2dae07584fc953b) (w 0x2e1607c81090fe1 0x2e1e267867d086d 0x22ca5c4c3311505 0x1b325c5c8ab07c2)) (q (w 0x1dba5c6c6690d4a 0x146428e84e307c6 0x17242e187c0971f 0xccc19c88389723) (w 0x270c0f683b69727 0x176425e860c972b 0xbfc1bc89a6972f 0x19a44a78221043e))))) (q (q (q (q (w 0x28d21bcc1ef0d4a 0x1d2c325869703d6 0x19c430e86a5171a 0x2e660f7864a83d7) (w 0x19c430e8b9b8d4a 0x2e7e1bb83a4973b 0xe8415582b71655 0xeec2874b2b874e)) (q (w 0x2db65b683029743 0x27f24e2c9c505cd 0x8124fec1df03c2 0x2e960de8ba383b6) (w 0xade15b82ab0481 0x27025d3c35d0739 0x16cc2f849c18b62 0x6bc0d682049753))) (q (q (w 0x24cc15b882e9757 0x37c27e4bad910a 0x2ec62b984f8975f 0x2ece2b985b10be1) (w 0x2925dac5731751 0xfd42184bb788e6 0x5c00d87f887eb 0x5c4024bb98022)) (q (w 0x3025ddc9370022 0xda43a04bbd8136 0x2f0625180ae977f 0x17da4ffc0df13fd) (w 0x1a1c3984bc38b02 0x1f0c1a14bc58d02 0x1f0e1ba87508687 0x1cca5e3c6870e5d)))) (q (q (q (w 0x2f2e1968bc98e32 0x2f3613682710e7d 0x2f3e1d783ab09f1 0x2f4613682710e85) (w 0x1eea5e9c2cf05f1 0x1f8a5eac2a30ee6 0x2f662598bd78f6a 0x18f25edc3f70a41)) (q (w 0x1a045e34bdd8dbe 0x6bc0d68206978f 0x2f86123873697bf 0x18f25f1c3291791) (w 0x122c31c4be5809e 0x2f925f4c48517cf 0x1a943694be5809a 0x2fb6098817897d7))) (q (q (w 0x2fbe34386830e79 0x2fc61b0871d0e81 0x19225f9c6a50e9d 0x1a943338bf587ee) (w 0x2fe6269843297ef 0x16ec2fa84810e79 0x2ff61b0838697f7 0xe1a5ffc0410765)) (q (w 0x2fb2600c32906be 0x12c420d4bed84de 0x2f861248be09807 0x24fa602c6a50ea1) (w 0x1d6c1d14c078b5a 0x302e0fb83069813 0x303627281110a1d 0x2ffa607c35d0e81)))))))) (q (q (q (q (q (q (q (w 0x23345dc4bff836a 0x304615d86d09773 0xe22609c2c31061 0xe2445e4c1586c6) (w 0x306638e873e982f 0x306e286846f0b4d 0xed260ec69b14b5 0x11744a24c1f8036)) (q (w 0x93c528494588b2 0x308e40486a09843 0x192a612c3710e95 0xca45fe4c278d4a) (w 0xa4c14c87b697fb 0x1aa40fa864a9853 0x4400b880a9857 0x1922616c9190036))) (q (q (w 0xfdc35285290de6 0x1bb43a84c2f8cce 0x1c1407f89d69863 0x30d61fc85249867) (w 0x13e261bc1db040d 0xdc45bf4c3989ba 0xdc45b44c3b8eb6 0x2da63ad82b9055a)) (q (w 0x1c141a681111341 0x199c3528ad4987b 0x30fe3ad86a516d2 0x2f6a620c4d909f1) (w 0x2ba5edc52d09ca 0x131446c4c438026 0x7741044c458972 0x312600b8bfe988f)))) (q (q (q (w 0x312e2dd85b10f81 0x2eea5d8c4dd1761 0x142a5ddc9370036 0x1d42626c4e50a5e) (w 0x16242f84c4f8936 0xae4156824098a3 0x1a3c3a4893698a7 0x6e40da82f298ab)) (q (w 0x31563458c5485e7 0xe9a62bc4010a49 0xd341794c598586 0xfe460f42f3906a) (w 0xabc0634c1f87e2 0x31761e5843898b7 0x10da62fc3f70a4d 0x10da040c4d30102))) (q (q (w 0x10ba630c07709a6 0x2c0a631c437006a 0x15943934c65939e 0x319e27683b68acb) (w 0x582634c7150e79 0x1ab43a54c6b813a 0x31be3a9870898db 0x3052525c7131495)) (q (w 0xf7c5f34c15852e 0x31c65e788d697cf 0x1ff25f4cbe90be9 0x31ce34983c30f9e) (w 0x31d627d824f0052 0x31de240847d0c71 0x20043514be997d2 0xeac20a88d298f3))))) (q (q (q (q (w 0x16f42fa4c7b875a 0x31fe0f382fe98fb 0x1482640c6910e6d 0x19a45cd4c838bb6) (w 0x1d4434d863a9737 0x321639987130dae 0x1ce43248a2b0c95 0x321e19987309457)) (q (w 0x1692644c53d0e19 0x2cea2d2c5ab088e 0x1fdc34945ab879a 0x32363b087109917) (w 0xbd2647c0a50195 0x5540524c918206 0x32412b803708ea 0x126420441558186))) (q (q (w 0x325637e850c9927 0x2bb264bc07b0fe1 0x2bb63ae83710696 0x256264cc5ad0a2d) (w 0x2de45734c9b8ae2 0xdc2573c75d06ea 0x1a945b44c9d8d2e 0x328602b8406993f)) (q (w 0x328e29185250baa 0x189a59cc0551671 0x1a5436a4ca58d2a 0xc0c02a8126994f) (w 0x32ae2c488369953 0x7e2656c5bf1705 0x32be02e82890c8e 0x1c42658c9c30a49)))) (q (q (q (w 0x1ec1db4cb38ea6 0x32de24c8406996b 0x32e65a583710741 0x226a640c3231901) (w 0x10ca65dc8930caa 0x26c0654cbd894a 0x33062dc85ec997f 0x24ea661c70505e9)) (q (w 0xc140ed8cc595fa 0xf8432a893f06ba 0x1a5c0e98624998f 0x3d408087f09993) (w 0x19241ad864a9997 0x33360c48a8a86b7 0x2dba667c61d0c49 0x1fc0904cd18ea6))) (q (q (w 0x18743b84cd38202 0x13942924cd58cbe 0x3ee07d87f099af 0xd6a66cc3cd0a11) (w 0x123a66dc65f0c3a 0x1394283448d891a 0x19cc29c870e891f 0x337637f8cd08a73)) (q (w 0x266254fc53f153d 0x133c36a4cdf8a56 0xd461a88a5c99c3 0x17c207dc10d01f5) (w 0xe2a086c5750b5e 0x1852671c33717c2 0x156c27d4ce5899e 0x187437c455b8aae)))))) (q (q (q (q (q (w 0x16045e74ce78df6 0x33ae27e88d699d3 0x1c22676c5830a01 0x163c5e74cef8ce6) (w 0x33ce2dc8ab499e3 0x20f267ac7010a15 0x150c4b14cf199e2 0x33de26a861292c7)) (q (w 0x1abc67cc3f30c91 0x33f6352874899f7 0x1d3a050c0a112a5 0x34063558cff8bb2) (w 0x340e00d80110751 0x23aa682c3d10861 0x196c20b48eb8e06 0x762683c3ab075a))) (q (q (w 0xf344304d0984be 0x343604681269a17 0x237c41e858318e1 0x31c646b81a5032e) (w 0x70a687c1cf05e1 0xbc0914d118f3e 0x4e2689c10102c2 0x12642924d15863e)) (q (w 0x6940924d178a46 0x148a68dc54f1a33 0x21c0904d1d8a5e 0x142c237850c9a3f) (w 0x306e60d850a9a43 0x3342691c29f0711 0x1a6c31c4cd18df6 0x153c3b187109a4b)))) (q (q (q (w 0x349e33287088ec7 0x149a694c59b0a11 0x139468e4d2b87fe 0x14d43af87089a3b) (w 0x34b61ec86288a6b 0x2182697c3cd0c45 0xb9417381bd01be 0x34c619882e690c3)) (q (w 0x48a4ebc70113ad 0x34ce1d583af175e 0x10c269ac3f91349 0x26ea69bc4c30792) (w 0x42c66c4d3981be 0x256c4de801699b3 0x34ee2eb860c937b 0x340a69ec4e90a15))) (q (q (w 0x34aa681c8e7002e 0x21446e4d3f8baa 0xfe469b89bc9a83 0x13a44eb49bd80f6) (w 0xeac1d684169a6f 0x340a6a2c0611a87 0x1d3a6a3c5d10baa 0x10ba6a4c493092a)) (q (w 0x2146824d4b879a 0x35360d286149a0b 0xb926a7c4eb0a45 0x13b44b94d518666) (w 0x1bf40828c4c9aa7 0x133404e80ca9aab 0x356625c86d29aaf 0xfc425c866f1a95))))) (q (q (q (q (w 0x356e0c783869a97 0x48a6aec07b0895 0x20c1d44d5f80f6 0x151c66c4d6180f2) (w 0x358e0c4838699b3 0x266608585311331 0x10d2247c3cd091d 0x307c6818aeb1aba)) (q (w 0x13fa6aec8e710c6 0x3e441e88d70b06 0xb5c06e80df01ea 0x15b46a383a911be) (w 0x35742758523186a 0xc1a6aec3ab075e 0x27a46ae4d6586ba 0x359e0ed82089abb))) (q (q (w 0xb5c27689731601 0x3574046807b0752 0x340c6a38d4e9abb 0x33b446b4d698986) (w 0x37c0808109107a 0x12446b488df024e 0x35740428439086a 0x42c6754ced8756)) (q (w 0x4a40be85f499d7 0x148c2d68d4711be 0x149a6aec4a509d6 0x357468184910926) (w 0x2074555883c9abb 0x229c683806d16d6 0xea40e881d7111e 0xffc24e862911ae)))) (q (q (q (w 0x1ba437984e509da 0xeac1d785230a4e 0x33b446989df11da 0x2aae67488d687ff) (w 0x126446f852509ca 0x20721ffc3ff1a8e 0x12c441e8d69832a 0xeac1d684151432)) (q (w 0xb544d34d6b82fa 0x87c1108303060a 0x196c471888f03de 0x34ca6b6c8e70caa) (w 0x1c042834d339ad6 0x237c69988d71adf 0x148c2d68d470ac2 0x35741ff8d0309d6))) (q (q (w 0x23b467688d31ada 0x2e0c46f43ff93be 0x141c41e85ad0b36 0x1c0428681050a46) (w 0x278c27e4d3389ca 0x235c1d583af13c7 0xea21ffc3ff1a66 0xb5c02a86290066)) (q (w 0xc0418286eb0dea 0x357616b83029a8f 0x238c44781ef1ac2 0x350c6b8c6550cb6) (w 0x33b446983ff00c2 0x25421ffc9df11da 0x34243114ced8d4a 0x342637486f30c52))))))) (q (q (q (q (q (q (w 0x237a6b9c4cf0871 0xeb44f84d758b72 0xffc6bbc8db075e 0x341c4694d7991be) (w 0x35841d4888f00f6 0x229c19883869a0f 0x5d427e88d70216 0x22f441e851b0a2e)) (q (w 0x5f40d2819901be 0xebc1d68129024e 0x35e41ff88db0756 0x35f619983869af7) (w 0x146c6a3835d02da 0xffc46d83ad0a2e 0x33aa1ffcd7b075e 0x33ae1d583af01be))) (q (q (w 0xe2c447829f1039 0xc8c0e7817d0346 0x33ac17a82f7024a 0xffc45382cf0e06) (w 0x3e468343ff9af2 0x2c7406f84fd11ae 0xffc45e81a5024a 0x1846bc83ab075e)) (q (w 0x7bc10f43ff9af6 0x341e07c8d3699d7 0x23b269bc07b0251 0x278a1ffc3ff13be) (w 0xeac1d78d4300c2 0x158424c8d0293c7 0x34cc28385250a46 0x278c46b4d0389ca)))) (q (q (q (w 0x278e1ff86531a06 0x76c09384271961 0xeb427e863d01be 0x194c1d883ab075e) (w 0xea2681c66111c6 0x341c2868c350212 0x234c68188d709ca 0xffa4f1c3ff13c6)) (q (w 0x35d428b4d038cde 0x1b4094881d0346 0xebc1d68d4300c2 0xffc3298671111e) (w 0x278c46d8d0311a6 0x237c0cc8cf087ff 0x2ebc09249e399d2 0x235c1d583af13c6))) (q (q (w 0x188a1ffc3ff0e02 0x1d3c37289ad0d2e 0x218c3ac86a50e92 0x145c2d6861d11ce) (w 0x236c32e83af075a 0x278e1ff88df0a6e 0x14c45554cf18b72 0x33c428b4d0387fe)) (q (w 0xebc1d68d0311b6 0x37c09049e393c6 0x340e6b88d6c99e3 0xebc1d685cb0a2d) (w 0x14c455588de9a67 0xffc69988db0a6e 0x33c24f1c9e311e2 0x33c640e84fd0346))))) (q (q (q (q (w 0x5f4638835d182d 0x305e2798121060a 0x78c037877f0f55 0x1c00182010172) (w 0x76c13b8c170007 0x18f431c8c7b01be 0xeb46a1806109fa 0x102c1d883ab075e)) (q (w 0x35dc46f40078caa 0x8062a1853100df 0x1ba3bfc00711ae 0x1dfc469854d0a76) (w 0x278e4f188e307fe 0x1ba60bc1db0c79 0x278c476854f0a7a 0x1524386406f87fe))) (q (q (w 0xdd418243ff8dfa 0x34ce0f7830293c7 0x351e085870505ed 0x35b601a803f024d) (w 0x35c602a80571961 0x4a26bac4470bc1 0x25fc4d14d459a8a 0x13cc1998339114e)) (q (w 0x6945b249a38646 0x35e63368aac96cb 0x18e463d82710005 0x35140be838b0c7a) (w 0x1974471877f1a86 0x234c1d883ad0ca6 0x35e4476806f079a 0x2a4418040039346)))) (q (q (q (w 0x37c085835d114e 0x350c0308127070e 0x5f403783cd11a6 0x234c68182011a8a) (w 0x35e4476806f079a 0x31ea001c0031346 0x68446f881d0962 0xf344698d45034a)) (q (w 0xe00188bd00de 0xa4d1c6531a05 0x35e447689a30402 0xe03783cd11a6) (w 0x277a100c1811711 0x33444784b898cda 0x340e1d783ad13de 0x237c6a2c54f1711))) (q (q (w 0x14f45c44d039a06 0x340e68188db1af7 0x19ce2a8867313bd 0xc1416a828d0481) (w 0x218c0f781cb0606 0x35ac090428d91ce 0x13e463d80df0bce 0xebc6a1806109fa)) (q (w 0x268c00188d70756 0x218e68188ed11a6 0x108c46d8d39024d 0x1bc1d5841f07ee) (w 0x1b3a63dc00311ae 0x1b46784d3988d2 0xebc4d18d4300c2 0x235c68188ed0756)))))) (q (q (q (q (q (w 0x5241c349a38006 0x69427c883d117a 0x37c092817d0332 0xc0446d835d1376) (w 0x7dc1d482d715d6 0x234c63d854d0c9a 0x235c1d583af1346 0x2aaa63dc61d0006)) (q (w 0x2aae63d88df0006 0xa3416b8d61043d 0x223c0f7864b0606 0x234a146c61d1556) (w 0x33ac44783d11346 0x1bc14680350082 0x268c43188de9347 0xa36037828d07a2))) (q (q (w 0xb3c4d1c70305ed 0x1dfc21688d29557 0x23b403781250242 0xa7c1c1477f9a06) (w 0x20f440e814918f7 0x5260be81990346 0xe2441e829f1ad1 0x22f40a488df0b06)) (q (w 0xc140be8c7106ba 0x18f406f81db0efe 0xeb432b84fd09f2 0x235c1d883ab075e) (w 0x52668188ed0006 0x234093853b1aed 0x37c0a4888f10c6 0x235c1d583af09fa)))) (q (q (q (w 0xbda40ec8e30006 0x218e38181cf01ee 0x4a240ec28d1039 0x33ae2a68c71811a) (w 0x235c1d583af175d 0x2dac41e4baf8006 0x229c5d7877f0332 0xebc1d482d710c6)) (q (w 0x223c00188d70756 0x237c14688e30292 0x195460b477f903a 0xf4402088d3043e) (w 0x1bc1d883ad006a 0x5244478d0311da 0x4a2037c28d11c6 0x234c1c4854d02fa))) (q (q (w 0x269c1b788bd000e 0x87c110835d0522 0x1dfc0f68079060a 0x223c40e88df00de) (w 0x239c14688e30292 0xc46b8d0311da 0x238a003c6710007 0x1c44781490cba)) (q (w 0x66409040038006 0x1be2eb8748800f 0x7620a4c7a903c9 0x4d406e428d84ba) (w 0x1eaa277c4ef026b 0x2aaa3bfc4b50fce 0x18745fb481d839e 0x4400d87f4907b))))) (q (q (q (q (w 0x1fd2469c90d002e 0x319a471c0f7020e 0x2dae29385230802 0x146a4c0c2a51301) (w 0x15c2044baf89b6 0x319e21784390936 0x25a2678c6a50c9d 0x1040ec49698a82)) (q (w 0x18f413b81e29a07 0x18744704d438c72 0x39407687769ac3 0x35ae2c08a6a9ad3) (w 0x35de27480ff0ef1 0x123a448c89105cd 0x13ac641448f8e02 0x35fe19e87329907))) (q (q (w 0x360604685470255 0x360e25881870be9 0x48409280890aa5 0x361e29b85269b0b) (w 0x25da6b0c6631ac1 0x93439b49778b36 0x362e19e82e51b13 0x8e6118823906a5)) (q (w 0x36360d681b11aa1 0x363442d4d8f90ae 0x18f26c9c7611b23 0x197c43b8d9587c2) (w 0x194c2a5886f10ce 0x1d7c523870d15b6 0x2b6e37f81b3035e 0x88a63fc37318fd)))) (q (q (q (w 0x189a6cbc0310cea 0xce41c34d998776 0x6cc0d78d949b37 0x153c3af870c9b2b) (w 0xf845044d9d8dfe 0x21ac43788671b3f 0x1c3c556853d0aa2 0x221c37f88770cda)) (q (w 0x2b6e56d887319ba 0x21bc6d0c4db0dc5 0x1c3c556853d10d6 0x1c5437f81b30362) (w 0x2b6c32f8cdd110e 0x21f40d58a0c95b7 0xce44ac4a0d859e 0x1ce45a781031066))) (q (q (w 0x21aa506ca0d10b6 0x331c26d88670b56 0x1c5437184d90b6e 0x6c456d88830366) (w 0x16ac292886e8b57 0x13640d7863d07b6 0x6cc38a86530dc6 0x197443b45ab8362)) (q (w 0x187c59d45ab8b56 0x17542034da39a8e 0x149418181ed1b4b 0x21bc3228b010a46) (w 0x19bc6d1886b09b6 0x16ac43986e309b2 0x1c5416781b30362 0x21cc2c08a0c8b57))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c26d886f0a6e 0x6c40d987150b56 0x326c28745ab8e06 0xbd430f86458646) (w 0x16ac435810b1a8e 0x1b8c26c82cf0e06 0x16ae0d881b30e2a 0x1c14085864505e9)) (q (w 0x28365378b5e8c8b 0xce464dc181070d 0x6ac0858a0c9b47 0x221c38282cf10fa) (w 0x361a6d3c86b0b56 0x7b43f54da98bae 0x20744318303020e 0xce45354dab859e))) (q (q (w 0x18f441984110b1e 0x19745af887706a2 0x36ac42982070e06 0x6ac0d7866f10ce) (w 0x194c0d981ad10fa 0x369e6d385ab110e 0x221c6d38b6710b5 0x41c3f545ab8b56)) (q (w 0x16b428c4da781ee 0x133c3674dad8ea2 0x36c60fa8afe9b5f 0x148429985bf10e5) (w 0x1b8c39e84d90b5a 0x1924443869b0e2a 0x6cc0d883f717ee 0x219c32b88770c3a)))) (q (q (q (w 0x15c451d4db38cb6 0x21cc1e68a9f0c46 0x136426d85b710d6 0x221c38a86e30e7a) (w 0x6cc0d8869b0d4a 0x1c9400d4db58c3a 0x74c34a87eb0482 0xf344f2862303ae)) (q (w 0x1c4c37184db10d6 0x6cc43e81ab0362 0x192c0fb870316a6 0x16ac30e864907e6) (w 0x195c43b865b10ce 0x36ac4298adb1106 0x1d642dc88728e4b 0x1c542d6888712a2))) (q (q (w 0x1be426c86e30a2e 0x36d432483db0e4a 0x21dc30e81b30362 0x21bc32d88670cae) (w 0x36ac42987031b66 0xb3c56d88830b56 0x1c962c18ab48b57 0x2b6e2c185bf1569)) (q (w 0x221c56d8b6510e5 0x21f40d58a6516ce 0x68c0644b6596a6 0x11645ec4db389aa) (w 0x14042fb84dd0822 0x21cc2c1818f09f6 0x216c14f88131b66 0x18f431d848716ca))))) (q (q (q (q (w 0x164435883310ee 0x369c085810303ee 0x21ec42f81b301be 0x81c0308bab0522) (w 0x214c2d581ad035e 0x217e16783031b56 0x65442d8d9b1065 0x21ba43dc17d0342)) (q (w 0x2d9c29d8887166e 0xa7c036885b10ce 0x49c090887b1026 0x2eac17d835d10be) (w 0x6b40d7820700c2 0x16ae6d588530b56 0x4a242fc0110fd5 0x1bdc17b487b9ae2))) (q (q (w 0x369e33a870a96cb 0x36ae272852d13ad 0x10526d9c10b1a1d 0x2eac4294db588c2) (w 0x36de37f8c889757 0x36e634d85ad0e9d 0x217a6ddc47107b1 0x1d54385485f802e)) (q (w 0x6cc0d88da09b7b 0x1c542db873c9b43 0x37062c089569b7f 0x5a6e1c6930e61) (w 0x12c42fb4dc5893e 0x30ce2748c329b8f 0x2c1a6e4c40d0bd9 0x32e45a58a6506e2)))) (q (q (q (w 0xbac19f8832960f 0x6b40d880df020a 0x275a5a5c5ab10ae 0x2d2c4338cb98a8e) (w 0xdd44e54dcb90d6 0x192c24d84049397 0x373e03c81209b9b 0xc0c04182d70fd5)) (q (w 0x37460f78dcf0242 0x81a6cac6551b29 0x374403088530cb6 0x374e0d681af0242) (w 0x216c0cb8d9510ee 0x15243b0870c9b2b 0x20cc6ca88830dfa 0x3634172885b067e))) (q (q (w 0x21ac0d68b4b1b96 0x16ac42b86e309b2 0x363a5a5c1b10366 0x5c3f54d8d8b56) (w 0x372e6e688e09b1f 0x7ae0f58c9d1719 0x363a5c6c6ab1ab1 0x1b544f2869503a2)) (q (w 0x13a427386f310fa 0x217a64ec653171a 0x1d6c5c68c9d098a 0x139c329887d057e) (w 0x37c174485f89d2 0x363442d885f1972 0x16ac42b81ad0362 0x1c2242fc715110e)))))) (q (q (q (q (q (w 0x151637e85450eae 0x188c34b875b1849 0x1a9438083cd0c3a 0x1514441865710ee) (w 0x217c4298d8d10b6 0x221c389887d0356 0x7aa2a2c6530e2a 0x214c42d8c9f0eb6)) (q (w 0x195432d8d8d10ee 0x1c2a0f5c87d0356 0x364437e86530eae 0x151443381eb1106) (w 0x1c5444385ab10ae 0x221c3ab83fe83d7 0xffe6c6885b0e2a 0x2eaa2a2c19b1811))) (q (q (w 0xe7443382911b02 0x221c0cb83751b2a 0x37c6c6885b0e2a 0xcfc419832305d2) (w 0x215c0d881ad05ca 0xffc44181eb0b56 0x88a0f5c86b1696 0x319a1ffc0830392)) (q (w 0x2cdc4434709879a 0x20ca42fc35d06ea 0x6940cb8873195a 0x2eae3528a2a9697) (w 0xe82604c2d505fd 0x1c5442f88870eb6 0xc8c41981971b42 0xba4172885b01d6)))) (q (q (q (w 0x215c0d681b11b1a 0xbaa0f5c1eb0b56 0x6b40d8833f01d6 0x28c242fc5ab10ae) (w 0x1bec5b74c258ec2 0x32761ed8d6096df 0x2aea4c2c54d1309 0x2342a94abb8a9a)) (q (w 0xba26acc1250242 0x16ac42b81ad0362 0x16ac6c988569b1f 0x364e24986169b23) (w 0x185a6cac5b70be1 0x27ba6d0c4cf0a7e 0x2fee5fd847d0db2 0x1a9438586e71455))) (q (q (w 0x2eaa373c7530cca 0x7bc20346658cca 0x32244374a2b8932 0x2eae6c886fb03d6) (w 0x364637486eb1601 0x37561e880850869 0x149c4d284eb1b89 0x354c3f58b3912e6)) (q (w 0x18741fb86491baa 0x26960f5886f10fa 0x1b3436a84950d69 0x196c4d288669673) (w 0xf624d2cbab1106 0x14ec4b94dc58082 0x68c26a861492e7 0x21f40d58a289bab))))) (q (q (q (q (w 0x20cc5a58d8d10b6 0x6b40d882e5067e 0x363442d85ab10ae 0xc0416a8c529697) (w 0x21f40d58375074a 0x2d2c4438d8d10b6 0x65c4f588328357 0x215c0d681b10356)) (q (w 0x6ae6c6885b0b56 0x196c43b8dd110a5 0x21f65d588830caa 0x129433882bf0d9d) (w 0x81c20d869b10a6 0x48443b80610c76 0x13d4348887d1ba6 0x363c06f86e30e5e))) (q (q (w 0x6bc39c87150ece 0x220c0d981ad0362 0x21cc2c081ab1756 0x36343ad885a835f) (w 0x6bc44381ab0367 0x6cc44344f582fa 0x12c44098195035e 0x21cc2c084f50bee)) (q (w 0x21ac0d5885f1066 0x7ac43785310a6e 0x6ac29d88668357 0x33d20d5c1eb10de) (w 0xe5418241af8b3a 0x28ac18141b38252 0x13b457582d70a46 0x35c404680830fd6)))) (q (q (q (w 0x6ac0f5886f024e 0x21da0f5cd8f01be 0x220c3298657134a 0x7ac42981ab1756) (w 0x1840d5812689eb 0x214c17480df17be 0x16ac42b81b103d6 0x1f7a0d5c4f5035a)) (q (w 0xec43ec41ad8762 0x7ae1d887da8363 0x31321d8c3b10c35 0x42c47144f58dfa) (w 0x123e296848e8b57 0x266230dc5471a0d 0x14ec6a947d98e0a 0x1f7e29f88d48fb7))) (q (q (w 0x2e5a3f5c54d10c9 0x1c1460648138eb2 0xd4638183509067 0x3502429c701153d) (w 0x14b46a548578a9a 0x217e0c28c1490b7 0x2c1a432c53b1379 0x65c57348678eb6)) (q (w 0x218e169886290d7 0x2512437c449187d 0x15fc22048738b16 0x6c62448778ae6) (w 0x220e5988cba90fb 0x33da3b4c1ab0ed1 0x1f9c3fe48878eb2 0x3fe07f88ea91ab))))))) (q (q (q (q (q (q (w 0x2e82471c3e10c71 0x23ae28b841509b2 0x2516267853f0c19 0x26662eb85371ba9) (w 0x78a4d2c6dd09f5 0x7b410f4047808e 0x2c08949bd80f2 0xf8428d49eb8026)) (q (w 0x2a7e27585289457 0x2b9e220857909f1 0x2c1e2c58a4d09f1 0x6ac3b5878701dd) (w 0x2e5e12281c49697 0x4925d0c29b0969 0x6940954bab81ee 0xa2410d4bdf8a86))) (q (q (w 0xa263458a651302 0x73459f8671150d 0x169c2874c0d8216 0x305622284510766) (w 0x2132542c5bf1509 0x7a45328c3f98a2 0xe6c3a5821b150a 0xa240be838f072e)) (q (w 0x1bdc60a80790242 0x73c17b86f10372 0x3034085870510c6 0x343c1a683450a62) (w 0x7a410d42898216 0x31260e7821a871f 0x1e4626c863101d 0x31240f48c4c9977)))) (q (q (q (w 0x26045328c0d1976 0x36cc43a8923068a 0xe3c12042898512 0x305422980791302) (w 0x6e437b82d31836 0xd141a681cf05ee 0x42c3828db30696 0x2042144c289181a)) (q (w 0x20521a2c183030e 0x20b400b80110036 0x30366c98610871f 0x184a60ac5d70a51) (w 0x1cca624c4c90b3e 0x1742934c4d866e 0x33de02b85269977 0xfb2683c3f715d1))) (q (q (w 0x116c2f84d418fae 0x6ac0974d4b8bea 0x2bee0d58afa825f 0x27f2454c1ab1151) (w 0x6ac3b549fd8356 0x260d580088ed7 0x1dda3b6c1ab0ed9 0x6ac3b747778356)) (q (w 0x1dd60d587748edf 0x1ee23dbc1ab0f6d 0x6ac3d947b98356 0x1dce0d587728f67) (w 0x8ba3d7c1ab0f5d 0x6ac5c7422f8356 0x26360d5898c971f 0x2f52614c1ab1851))))) (q (q (q (q (w 0x6ac4484bd58356 0x6ae0d58d689123 0x26326a9c5610bbd 0x14c448d4d69894e) (w 0x7b41104d8d8a92 0x14f44824d8f80f2 0x3d408088ee9b27 0x37462b085e09b67)) (q (w 0x1eda6e9c3671ac5 0xf9431e4dd78eea 0x2f6414e898c9bb3 0x37762fa8d4b1bb7) (w 0x364a055c0ab02f1 0x192a6c9c7071b1a 0x377e30e81ef0cc6 0x1b3a6f0c6b50d9d))) (q (q (w 0x1dea6f1c25f04a6 0x1dd43d14de58ed6 0x1e445f64de78386 0x2fb63ba876f0f6e) (w 0x37a60ca80870251 0x78e3d987a903c5 0x6c0088017101d 0x1ddc2204deb9246)) (q (w 0x37be0c78c509bdb 0x2cca6f8c4ed0a45 0x872599c6f50dd6 0x185a6f9c2210066) (w 0x29626fac1a50a6e 0x1bdc1804a59836e 0x1ed43f485929bef 0xb9c0138de68b27)))) (q (q (q (w 0x75431347e985ca 0x1c5417388ba9bcf 0x145a6fcc7330db6 0x7aa6fdc5c707ba) (w 0x37f61f083e30356 0x7c60f884010c99 0x2d2a6ffc53b13b1 0x16bc3ee4e01819e)) (q (w 0x79c50e4e038b6a 0x38161828301143b 0x28761828a1d11e5 0x163c703c0eb151d) (w 0x382e4d687509c13 0x37b2558c3311561 0xfc0954e0d877a 0x27ca707c3d9006a))) (q (q (w 0x151c2844e118b02 0x38561e781091c27 0x248a66dc68b19b5 0x336e58f8cdb0a9e) (w 0x49270bc2bf113d 0x133c3654e1981be 0x198470dc6890d16 0x359c3254e1d8726)) (q (w 0x18926b3c68d0d16 0x359a6e2c6231b8a 0xafc44f865b00da 0x1124148838f0cba) (w 0x336c4998453089e 0x37126b3ce1d11fe 0x371634686890892 0x1b2a6b3c2c31acd)))))) (q (q (q (q (q (w 0x1a2c16184d70cba 0x112422783930d12 0x387e32d8e169c3b 0x2462710c58109f5) (w 0x16043308bf512ae 0x359c6f58e1d1c32 0x114c22784490d16 0x34ba6b3c3910d1a)) (q (w 0x1a3434487010cc2 0x24dc542893e9a5f 0x3876289835d06ea 0xdd449b8c07156d) (w 0xcfc4264e2386ba 0xdd459b89369c4b 0x1012713c91906ba 0x388c7134e2980ae))) (q (q (w 0x189a6b3cd67121a 0x192c324820d083e 0x388e34686890d16 0x23fc36584250c91) (w 0x1a2434586531c3e 0x28fc10244258d1a 0x192c32481db083e 0x198434686890d16)) (q (w 0x19ac711441f913e 0x359c2128291083e 0x107e1c98cdb1266 0x19ae346868b1731) (w 0x19743254a3f8cc6 0x1a2c10481db1733 0xb0c1c7806d0d1a 0x107c47f8a3f113e)))) (q (q (q (w 0x11241488d67084a 0x24cc1c98453089e 0x198c312439399b6 0x109637b8b3a883f) (w 0x192266dc10b0249 0x1a34345864b00ba 0x387e69788fe9acf 0x388e3ee87d507d9)) (q (w 0x37c0818ad11099 0x38ae0d887dc9c4f 0x227a716c06d0415 0x3712717c657039e) (w 0x389c4864e318aa2 0x2cdc48c4e278216 0xdd449b81291ae2 0x3572719c39106ba))) (q (q (w 0x38cc3e482bf03f2 0xe4458e83930476 0x38ce1ec86268727 0x112434582c31489) (w 0x385a522c689089e 0x14dc4914e178cae 0x24fc59b85bf185a 0x113c2248375126e)) (q (w 0x24ca71ac35d08a6 0x38d41c94e378cda 0x38d62df8dea8727 0x1a241e687010c45) (w 0x38ee47f8e398d1a 0x1cfc49f85c515f5 0x29142a08dc49c7b 0x1dc436587110852))))) (q (q (q (q (w 0x1a2c3b086fb0cda 0x23fa522c68d0d12 0xb0c1c782911c5a 0x6f42248453089e) (w 0x38b6344868d0c4a 0x38fe0c685830bed 0x11242278deb109a 0x10ac4e6890d08a6)) (q (w 0x38b470d8e390852 0x18943658d03094a 0x1a2434582370c46 0xb0c1c7889f0d1a) (w 0x10a62248453089e 0x82c20d81bd15ed 0x1b4258868d0d12 0x8240ed83048857))) (q (q (w 0x10a433788ff00da 0xe3c44f83930522 0x1124229844f0586 0x10a652289331c2e) (w 0x10ae1e6842b11fd 0x160428080df1341 0xeec681842b121a 0xe646f586230c4a)) (q (w 0xa4421487650d92 0x227c3468689046e 0x114c22782c3071e 0x29144998e170892) (w 0x16042df85ec8733 0x1b2c70d84a51bd6 0x113c224868b0cde 0xbfa214c68908a6)))) (q (q (q (w 0x2736104842b83b6 0x24dc21488ff00da 0x10a6345868f0e96 0xb8c31383bb0a01) (w 0x25642158205037a 0x1b246f589370b02 0x243421487650eb6 0x1bac3818701116e)) (q (w 0x29144998e170732 0x112414882c3071e 0xe4c3448453089e 0x1bec29c438f913e) (w 0x1bec56b8dc48733 0x1a2c347874a8853 0x291619587b68a73 0x1d4256bc10917bd))) (q (q (w 0xac1764af78bbe 0xafc1c74bdf9436 0x136c697890c871f 0x1a343244d2f8a2e) (w 0x105c0de8d989c2f 0x1ddc6a04e2d8416 0xe3c32e892a9a83 0x38e65fa88fe871f)) (q (w 0x340e3128d030c45 0x39063468689046e 0xafc72086eb0601 0x24da721c2db0726) (w 0x4040904e458ea2 0x26764ce87c89c8f 0x22da1c7c38f1c85 0xe3e1c9838f05f6)))))))) (q (q (q (q (q (q (q (w 0xe4e07b81070f91 0x1b2a721c0f9024d 0x3926491875f09aa 0x1a34344868b06b6) (w 0xccc1b383849c97 0x1be4382890c9c9b 0x1a3434784d909b6 0x1840d181289c9f)) (q (w 0xfdc47f865b0412 0x39445b189189ca3 0xa44346864b03b6 0x1d6449b88cd113e) (w 0x1a2c34484d50d96 0xe3c1628e4b1266 0x385a728c23b046e 0x15342024e178d16))) (q (q (w 0x2462729c44f0a26 0x359c7298e558a6e 0x3662728ce171ca2 0x151c4864d998d12) (w 0x113c48c84051412 0x6f46cc4e5387b6 0x1b2c2528205082a 0xfdc47f87670cb6)) (q (w 0xa4434489371ca6 0x24cc7288923113e 0xe3c11b82c51c96 0x8ec6b381db07b6) (w 0x1d9e345868d0c96 0x1d44729c35d1429 0x1a2c34784050a3e 0xe3c4668291089e)))) (q (q (q (w 0x2fd469789189caf 0x24642dc868b0d1a 0x359c3b38e5717ea 0x3944491868d0d16) (w 0x34bc202476787b6 0xf6c22785130b72 0x3d41da4d2f9ace 0x395e0ca81230202)) (q (w 0x21340c783390715 0x196c10480611cae 0x34bc48c83f711fe 0x1d9c3258d6703b6) (w 0x24cc72889231c2e 0x1a34440868b1c96 0xb1444f88cd0522 0x197411d838f046e))) (q (q (w 0x1a343448a0e8ecf 0x34be4e18522941f 0x13e23b3ca3f0ecd 0xb1c17f4a3f8ae2) (w 0x25226b3c1bd05ca 0x37c42681610582 0x29ac4e28e090ae2 0x1c041dd890d06a6)) (q (w 0x5f46b386250c4e 0x8dc1c2838b06ba 0xa443468689047e 0xccc16d838f119a) (w 0x1d426b3c38f119a 0x385e345868f0bae 0x22dc507c703141d 0x195471d4d679ace))))) (q (q (q (q (w 0x1a2c347806e9c77 0x24646cf88fe80df 0x392e1be82fe9b3f 0xc02728c089086d) (w 0x8fc38786eb06fa 0x396639c823b071e 0x14f42a88d9f1219 0x367e3b3892b0a92)) (q (w 0x3962214c4291231 0x1a243458e491b3e 0xe3c11b8d67058a 0x1c0c45b4d9f8476) (w 0x33c069862305d2 0xeec6cc876f037a 0x106420a806700d6 0x1f743df87e5096a))) (q (q (w 0x37ec28b8b070b82 0x150c48684db175e 0x1a34344867f07c2 0x195c38a892311ce) (w 0x248c72a87671256 0x39561b38b7c9c93 0x4a2716c6891c59 0x195c1488e2d00c2)) (q (w 0x38b647f87671256 0x38b41ed8a1f0a4d 0xe3c46689330346 0x396656689189c5b) (w 0x23fc72487151c5a 0x367c49988cd1246 0x8dc1c782c50162 0x367e6b3889f0476)))) (q (q (q (w 0x297e55b85ad14bd 0x2045758c610765 0xb5c7254081885e 0x237255bc23f0476) (w 0xfe43e485330846 0xfe455b87c9142e 0x1ce444085330102 0x8dc16284d51b3e)) (q (w 0xe3c6b389230476 0xe3c46687151cb2 0xe3c4fd88cc8103 0xb3c72040818102) (w 0x14ec72844238dd6 0x23341488e529103 0x108c18349fb871e 0x1b2a211cd6713f6))) (q (q (w 0x1a2c26a8a178eb2 0xf846624ab78d12 0x2adc2118922998b 0x359c1628081126e) (w 0x2061c7823b046e 0x14e2211cde500e1 0x3d43e44ab793f6 0x2043648ab69acf)) (q (w 0x1c5c2bc872e956f 0x37962a181249b3f 0x1d2a716c6c90101 0x19c40404e4186ba) (w 0x213408182f09c93 0xc8c1998339116e 0xe3c4668291070a 0x1a2c3478e409ca3)))))) (q (q (q (q (q (w 0x4a403987c89c83 0x1c042a18aa5163a 0x1a3c28b84db121a 0x1d242d681a30d1a) (w 0x24641f0868b0d1e 0x23fc3b3892b00de 0x8dc72482c50cde 0x38b4040838f0476)) (q (w 0x34ba55bcab71246 0x27e44918537180e 0x2adc49b88cd0522 0x32840914e2d871e) (w 0xd9c7164e498a4a 0x2adc49b838f119a 0x8fc11d8e4a9c5b 0x2c9a725cab7071e))) (q (q (w 0x18fc3b7873b019e 0xf8420b81ff00ce 0x19bc31588ff0776 0x6fc1b083650f66) (w 0xb9c1c281bd0382 0xb3c45b833305ca 0x1a34344867f113e 0x204329829111ce)) (q (w 0xe3c46687671256 0x38b448c8ab7126e 0x19c472586eb058e 0x84c0fc40818102) (w 0x17466b421380aa 0x1742924ab783f2 0x13942958b549c5b 0x394e20385249c97)))) (q (q (q (w 0x1d9c040844f1c5a 0x2a4a72cc53109ca 0x16e46624a93842a 0x24ac32a808103b6) (w 0x1a245494e5b8ece 0x1d22549c0810d1a 0x1b7428b85ad0eb2 0x76c345868f0c7a)) (q (w 0x24ac1f086550102 0x246472d89230ece 0x2b3272cc8ff1cb2 0x76c1f0863d0dae) (w 0x233472c89370102 0x24ac47f8655071e 0x1c045494e598ece 0x396c2988ab69cb7))) (q (q (w 0x1d9c11d8e591232 0xf342184ab78102 0x8dc16284d30426 0x8ec55b81f900ba) (w 0x39663b3838f0102 0x396429f89f91245 0x2adc1c788cd0522 0x20410987de9cb3)) (q (w 0x397611d8ab70ece 0x1d2c364854718c1 0x24dc72e892313f6 0xb14345868f1cb2) (w 0x7e402e8237071e 0x8ec3b38081156e 0x180c70c49fb9cb6 0x1f2436e8df109fa))))) (q (q (q (q (w 0xf6c02e863d0812 0x386c6b984370776 0x113c267866f11ba 0x8ec040821303b6) (w 0x27ec48687671256 0x2ade02e84068c07 0x185a527c215149d 0x48c0aa86270d92)) (q (w 0x81426a81bd0346 0xf64527889f058a 0x112411b800b00b2 0x76c1c782910d12) (w 0x8ec3b380810426 0x15c40b0415593f6 0xe2c399884d02fa 0xfc1998715159e))) (q (q (w 0x252445b835307b2 0x8541608a0f149e 0x8ec11b815503f2 0xa443448449047e) (w 0x27ec48687670102 0x5561c788cd0c06 0x1bac19989950709 0xb165078a93116e)) (q (w 0x5543298657113e 0x23343b3892b0522 0x153447f4155871e 0x5543b3892b0caa) (w 0x233414882c48c07 0xb160408215071e 0x153448c83e111fd 0x1cec7284a938a6e)))) (q (q (q (w 0x246431f84db0a2e 0x8140de85371526 0x55430182c5113e 0x24ac04081db0522) (w 0x5564fd890d0ece 0x6f43ac8e411ca1 0x76c1488657040a 0x24ac0aa89370102)) (q (w 0x17fc3a846038ece 0x5f41ae8e410256 0x13f41c5838501be 0x1a2c34784db0666) (w 0x84c1c788cd0522 0x1d9c0aa89370476 0x293c1dd89fb121a 0x1a240408603113e))) (q (q (w 0xe141ae8e168427 0x22dc10983331232 0x180c44f8215141e 0x2041c788cd0522) (w 0x5564918155126e 0x16041998959126d 0x1c0c1ae88b70a72 0x6f41ec862b1ca2)) (q (w 0x7e410286c90016 0x112411d8215113e 0x76c148868d0d12 0xe3c46681550102) (w 0x1d9c49588ff0caa 0xb92109c9fb121a 0x35ac36d8d99037a 0x22dc2c083330e66))))))) (q (q (q (q (q (q (w 0x24341098dc50e06 0xe3c466815513f6 0x18f41f48a1a8427 0x118436b87170ed2) (w 0x1ccc39b802901ca 0x19fc1998a8f1ad6 0x24ac04081db11ce 0x2334109840b0ece)) (q (w 0x27ec4868581071e 0x27d444f421582aa 0x1a343448a0f0e06 0xfa604081db0522) (w 0x19bc1f48215116d 0xccc6b542158426 0x283c52788b70776 0x19bc10a8657113e))) (q (q (w 0x24ac04086890426 0x5544fd890d0ece 0x38dc0aac38f119a 0x24dc6e989228427) (w 0x24cc19987530ebe 0x28c41c788cd02aa 0x84e0aa89330426 0xb3c37c8db709e1)) (q (w 0x22dc37f868d0d1e 0x4c0aa89330426 0x20411d82c503f2 0x85627984530ece) (w 0x85436489970851 0xb3c37c84f10a26 0x13cc10988b70dfe 0x4c34684530d1e)))) (q (q (q (w 0x20411d82c503f2 0x2060aa89330ece 0x20448686c91559 0x1c2a109c1551266) (w 0x24cc040890d0dfa 0x24cc336821302aa 0x1c54398408182aa 0x2ab4718870e82ab)) (q (w 0xccc6e942138df6 0xb162a789de842b 0x238a1c7c7750f55 0x84a1f4c93b0dba) (w 0x162442642138cda 0x14e62db85ec8853 0x141c64a81050b4d 0x180e08281248bff))) (q (q (w 0x1f22364c5bf126d 0x1cee0948b1d1ae2 0x101a3b3c0730251 0x1a3c53c499780b6) (w 0xd7455049f58d16 0x28c6507889e93f7 0x2562527c5b7198d 0x10a6191834d0852)) (q (w 0x1cf253cc2c905c9 0x24aa549c5bb0d3a 0x1dcc3fb4aad8cd6 0x31864fe863c959f) (w 0x30a2663c637040d 0x2f5c25a4d998eea 0x36de33786ce97af 0x183a60cc3611831))))) (q (q (q (q (w 0x1d744fa44d189a2 0x1c5c2ab872e93eb 0x1c6419587309b8b 0x3866010876e9c2f) (w 0x207270dc57f0bed 0xd741c34e3181be 0x11fc24284149c6f 0xd941b087b69ca3)) (q (w 0x1a2c34787c29cb3 0x396e1be82fa8f87 0x39760f683931039 0x396a72fcb631199) (w 0x396e39c823f0476 0xe92730c4db160d 0x398e0d280810eca 0x398e731835d166d))) (q (q (w 0x246429b8bab0e75 0x1f2239dc1a51cc6 0x2eae0948b1d19ee 0x243239dc73b1cb5) (w 0x3d407c884d1c12 0xe1272dc7c919ef 0x37c45d54e65853e 0x38244268199143e)) (q (w 0x246429b8a5f121a 0x22dc19987151cbe 0x297e46689230e76 0x2c740928b051cb5) (w 0x43c54d4bab860a 0x33dc07a8e24821f 0x2c740928d710f92 0x398c48c85370252)))) (q (q (q (w 0x297c39d88b7034a 0x1354321473b9246 0x7e414f882d0eb2 0x8ec03080550412) (w 0x227c0ed80810d12 0x182c3008c548477 0x48472e823a8c03 0x389c30082cf0606)) (q (w 0x218c3e44601926e 0x2332305c0790106 0x8ec18146018c02 0xb3c4668e27024e) (w 0x248c3008e27103a 0x248c4fa873b126e 0x1b4211dc73b126e 0x1a2c3ac8c550bfa))) (q (q (w 0x1cec49b80810d12 0x5ac6d645fd9246 0x1a3c1c2838b06ba 0x1b42300c4db0d16) (w 0x20b43ac8a5f89aa 0x204344868b053e 0x4e406d8cf49537 0x21342fc810502b6)) (q (w 0x5f40c0890d0ea2 0xe2c300835d1c82 0x1a2c3478a9b070a 0x17e61998453047e) (w 0x20b4300c185070d 0x6645d58de906ba 0x1d647204a9b8666 0x2a6c4268181070e)))))) (q (q (q (q (q (w 0xd4c19985f9113e 0x22dc466823f046e 0x8ec39d89371246 0x24dc49189f50bfa) (w 0x1d64037423b8e76 0x1cec49b823b1232 0x196c518406f9246 0x8ee32982131266)) (q (w 0x196c2fccdaf11fd 0x24cc04086890d16 0x1bc32989230426 0x1a2c32a85f88bfb) (w 0x84c49980810d12 0x2ab403786531246 0x1bc32985fd113e 0x17e6335889e80df))) (q (q (w 0x134c2fa81911059 0x36dc2fec06f094a 0x16dc04086890d16 0x352c6b4473b80de) (w 0x33344e082990526 0x19fc1b389f90312 0x1bc2db8bf111ce 0x17d4258882c9247)) (q (w 0x1cec49188fe93eb 0xbea39dc89f126e 0x2e9a491c06f1c3a 0x1bc040893f0852) (w 0x1cec49188cc8853 0x248e2fe86ce8e77 0x2f445f4893b1bb9 0x6244a389c10dae)))) (q (q (q (w 0x19fc1b38acd13f2 0x1bc2db8bf111ce 0x24dc1678d331256 0x5f453d4a318e76) (w 0x243403785b70852 0x1cec51888cd0512 0x10a603789370bca 0x18ea39dc29f1539)) (q (w 0x19f44914a318dae 0x248e04086890d16 0x352c54dc4811319 0x1d0c4e0832f17a2) (w 0x374c4fc8189199a 0x239c33f8bf106ce 0x22dc03789370b6e 0x151c5d549f98852))) (q (q (w 0xc8c4ac8581121a 0x2ab60378081073a 0x2ab40be8197187d 0x254a556c06f126e) (w 0x7dc4ce800d012e 0x24344958105060a 0x25642c08a4f0ae2 0x6841ce832306b2)) (q (w 0x2ab447f8d83105a 0x204229823f046e 0x84c499806f0b6e 0x233421488b7126e) (w 0x23340378e1d13f2 0x1e24078409793f2 0xd7457b423f8f66 0x114c227868b0d1e))))) (q (q (q (q (w 0x1bc2f280970a26 0x30042ba898c8853 0x17c46a582990526 0x624666847d0712) (w 0x19fc1678e4f0a2e 0x19fe03785b911ce 0x22dc3c4c1891af9 0x1bc44f867f11cf)) (q (w 0x23fa33fc429119a 0x2e6c495893b1246 0x16e434682cf1c9e 0x19fc466806f012e) (w 0x1bc466842911ce 0x19fe0418e468853 0x113c21485df0f85 0x1bc28985e508a6))) (q (q (w 0x9e431d4097812e 0x358c037442984e6 0x239e0c4806e8bbf 0x3762491c109024d) (w 0x14c467a49f983c2 0x2134486810509ca 0x27cc6f785810ae2 0x233403780971232)) (q (w 0x14ec2108524955b 0x2bde01a83d88843 0x112409281210a62 0x5f40d089f49737) (w 0x189421088ff1736 0xb9406f81bd0c56 0x1bc346868905ce 0x1bac55680971232)))) (q (q (q (w 0xbec18088b7058e 0x1c9442644219bee 0xd7421049f5921a 0x2eae29d8d0c9737) (w 0x30fe1ba893f126d 0x5f40cb8a191099 0x30fc2104c5580de 0x30d2210cb9b155a)) (q (w 0xb1c5134b9b8a76 0x2040f6898f0436 0x40407a87c900f2 0x12ac4c64a2781be) (w 0x1402686c85f19ef 0x40c4fa4d7d8782 0x26824fac06f0216 0x10841918dad8e06))) (q (q (w 0xd7461f49f593ea 0xc8c0408c55073a 0x279261fcaad0842 0x14ec6384c558cde) (w 0x180e0cb86029b5f 0x30fc48685311c4a 0x22dc21080971232 0x2db2210caad13ea)) (q (w 0xe4c0528cbb0236 0x112411b81070206 0x16b404b89190102 0x20b457882cf0842) (w 0xe1c1c48323053e 0xbec181835d11ce 0x39121c9c89f059e 0xe4c45b48e78b7e)))))))))) (q (q (q (w 0xd744734393919a 0x10842d6868b0d1e 0x4046b3468f80de 0x1e263c4806e91cf) (w 0x1e224fac1911a45 0xe4e1c988cd0d1e 0x1a3e55886e11449 0x1bc364c7c30d91)) (q (w 0x16044ac47898b5a 0x10843c483928f87 0x139429885228727 0x2f0a512c90d0f13) (w 0x6544168aad8962 0x182c0908af182fa 0x24640818bab11fe 0x182e0378393012e))) (q (q (w 0x12c45b6c5710bed 0x28c41681610322 0x8dc0908083010e 0x1ba11bc06f0892) (w 0x373c4ce4af195e2 0x20c19185df06ba 0x23fc5788121046e 0x25c48c8a271756)) (w 0x233430588b70726 0x46f 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,123705595429000),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(35,1324083581899038729),(55,1925216),(64,1925297),(75,15771435095),(80,544759511306622050728527675525),(85,5476483349289677751891024563798022),(125,6678478045741919027240),(127,117110136447123),(134,53332421566496),(135,990910679572783237),(151,262466865186185465618499870747),(154,8080619758073603588243),(164,1787985130246430726),(170,8523710524),(175,7564052382712138514580),(213,15089819494550180372486),(214,27112816739),(215,8302007727800892760212),(216,26643054691),(217,1157543864443388040),(225,1315075283132653572),(226,1315079681447600132),(236,810742502202318980),(241,32038674249289998237229062),(242,1324114368627269638),(245,27381252195),(248,8560329705974398263431),(252,1035923583082487942),(256,69823350874141),(265,2040043),(266,69825498456117),(279,1806001728584532012),(283,1058451476085276757),(284,105565801316527),(285,129204763828297),(287,2150143409444798691865274177699844),(300,9003029029250066129060),(323,13825794191),(324,1008923427472842921),(326,810740302977540228),(347,8633945523490613641361),(354,16712007905),(358,1819486138784964626),(376,103366241058964),(377,1098984424098521116),(381,1556661),(417,117268165960611931365933084),(418,85771571437601),(424,12148121757),(426,105565801316508),(429,9187550532977523703905),(440,9408893426020367302818),(444,1148546563343458440),(455,1328598175166021636),(457,15771959400),(460,16711868617),(468,80273342496835),(472,26106183779),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(481,1459208065542299652),(482,1459212463857246212),(492,954875284611965060),(500,4058752127208505663561),(502,12027736546106405347334),(503,12027736550504854511622),(506,65289669037080275546341511),(511,1044931882184417413),(513,1035945575865450695),(514,963883583378350214),(515,1035941177416278150),(516,1035945575865442438),(527,9003074084491081621668),(528,15771435102),(529,21763099804354644795244548),(530,972894630655205555),(532,468430992672546863),(533,12752142375),(544,15053020595190753755202),(546,923326993851793540),(549,932334193106534532),(552,986377388634980484),(554,119860593524899),(571,1067447680156934276),(582,38387453479846891496267846),(583,120960709206217),(616,68010268698602296885641361),(631,986386185466314899),(632,981902380739747986),(634,1121517267924459668),(644,990910679573102740),(648,9261364524272049627284),(666,1121530463204942039),(668,572010485164728400),(674,77076142299432356880294033),(685,52232909922324),(690,139654822863034),(713,2150173130585465956269840052797468),(722,123160135106716),(725,99515802632276),(764,129208187412520),(766,1058460824886820929),(767,5050924173756326852867019085807812),(768,35738289143825),(769,118761551569053),(781,14295834771),(787,129757942939812),(790,58337681405923517195878537),(801,9445795942258902958247),(802,7859258839086304477311),(818,140204444541154),(821,129208187412649),(825,2040009),(831,92919471251589),(839,436895897461628957),(841,200118431744044),(848,1648378493358686254),(849,1648386740299874350),(858,1144045712428351662),(868,1058467971175555167),(883,17114800359),(900,591805464962424588981860171977),(914,53332622876701),(915,139654822838458),(925,2398315442904628437009),(945,136904768757953),(947,118757994406023),(948,22972247214609227875139588),(949,1751936540138848260),(950,1769950938648330244),(951,1787965337157812228),(952,1121526065158439108),(953,1751958533056086060),(954,1823994134176776196),(955,1842008532686258180),(956,945855437886095507),(959,10884011393588319059984),(960,3350793),(964,14899929301),(966,3318037),(967,3350805),(969,3318043),(970,3350811),(972,3350817),(974,3219749),(975,3252517),(976,3285285),(978,3350821),(980,3252519),(982,3350823),(983,1769972931565568044),(984,1801471740275482642),(985,1783483730447679532),(986,14352044320389790793794),(987,1819512527466643500),(988,1842030525603495980),(991,14499618272979467206722),(992,14942340130748496445506),(993,69825498619964),(996,129202415255684),(998,3252549),(999,3318085),(1002,3252551),(1004,120960709206197),(1005,127008023060627),(1006,14610298737421724516418),(1007,123709353959560),(1008,3219821),(1011,3318097),(1012,163426221028544491710826299398),(1013,127008694149255),(1015,80273342496875),(1016,756685010740740136),(1017,900800198816596040),(1018,954843394345042004),(1020,864771401797632064),(1026,1143994578694602878),(1029,963850593599782998),(1030,1035908187637710950),(1031,1008886589873487968),(1033,1148541614803321039),(1034,657604719426961424),(1038,12148088980),(1039,128658364154028),(1049,8117535783463230546077),(1054,140203236450505),(1055,810728206269186100),(1065,1013430876733325513),(1067,15101141125),(1069,118211795869897),(1071,4362461201),(1072,7969952814319322701874),(1073,12148088979),(1074,1053966022292873351),(1075,9408893426019696132256),(1077,9408893443612687483037),(1079,9408879921819226218658),(1081,5704917069),(1083,123314344747336099095494722),(1085,118761685516423),(1086,8634058124478226407589),(1088,8560257638483816398993),(1089,1035937876733272169),(1091,9408852909568585629841),(1096,2150098844208105591415719610859524),(1108,2150098844208105591415721020260358),(1119,972894631460675720),(1129,981901280825409620),(1130,2990417),(1132,1117012568181407864),(1134,1013428676904157317),(1136,1044962122311188649),(1137,4058752127208774099017),(1138,1153052362061652173),(1139,129203153576070),(1140,9408893443614701092999),(1141,40545916528959928319303275651009159238),(1143,1116972980930379896),(1145,1148546559786713250),(1169,118761551102085),(1181,463922444504809545),(1182,463924093772251215),(1183,8523595838),(1184,51682885672982),(1185,6383316631413488566420),(1186,9445746397716005167305),(1187,69825297276990),(1188,108313439240333),(1189,1098984424098644125),(1190,9408812373322977894598),(1191,1071984270166614182),(1192,1153061708313116883),(1193,66498963579883003948712076),(1194,51682885394454),(1195,50583374045204),(1196,8523579452),(1197,123709488226505),(1198,119305065365576),(1199,119305065463880),(1200,977380080823631924),(1201,1013430876733325493),(1202,274854729019115366590001463342),(1203,977373484559269928),(1204,1153058409375604949),(1205,77077323035185857238147232),(1206,119303454752840),(1207,119303454769224),(1208,9003074081740625051817),(1209,127008023134409),(1210,7933005284632488460420),(1211,73752777004220180550230217),(1212,977386678698704960),(1213,1144033610820223048),(1214,999917878962102407),(1215,81919253839900),(1216,8633945523490613698722),(1217,8117540287063462060180),(1218,1153045214430568608),(1219,959359089606295592),(1220,756686656652083240),(1221,1143996227424780340),(1222,262470492037476332793191841836),(1223,11946762375),(1224,1098981675319402643),(1225,846776247359185044),(1226,1458239),(1227,1035941177416278159),(1228,1153061707440644241),(1229,12752068743),(1231,105007722922016),(1232,134153036538004),(1233,99517749035156),(1234,54432000286740),(1235,1053947328648847525),(1236,119305065381960),(1237,12752117929),(1238,1148546560659128482),(1239,9003002016999425859732),(1240,810736450055700532),(1241,954851638131720256),(1242,963858837386477632),(1243,88521222914112),(1244,127554691555464),(1245,47834460618772),(1246,127554691563655),(1247,1013428673951465608),(1248,69825498669118),(1249,1728678),(1250,382843355748802580),(1251,1144045712428294318),(1252,633896030576569881606447734944),(1253,1153061705292783776),(1254,7010564445921127768072),(1255,163),(1256,67076719288349),(1257,67076719345693),(1258,7969952819276588228756),(1259,972894631594893460),(1260,972888031169249425),(1261,1099005867595538637),(1262,1071984268421759057),(1263,16712007896),(1264,869298093920936096),(1265,17114341542),(1266,1044959372659728548),(1267,9003029041897000100018),(1268,8560262140434176311432),(1269,954862087519248519),(1270,45633759518740),(1271,572010484829143110),(1272,53332153090118),(1273,53332622934081),(1274,436884902143926289),(1275,69823350833184),(1276,3837386691974174941191),(1277,12818833505),(1278,2150190453584585897409895756611588),(1279,9002970490152766119957),(1280,8523595841),(1281,130300315705397),(1282,12684574828),(1283,136901345706132),(1284,572010484829167686),(1285,1098977826827305021),(1286,77078024065482410702422164),(1287,129208187003049),(1288,1126034062429536443),(1289,1099002568590942395),(1290,53330676531248),(1291,9408911464061128679632),(1292,436900846605959197),(1293,262470492037476336092465086468),(1294,9408893424369824768162),(1295,14966317121),(1296,8523710556),(1297,604184865207614306663943946248),(1298,129207516192852),(1300,9445786914165840150685),(1301,463918595878494230),(1302,77380034150470326601253037),(1303,1153052362061512877),(1304,554003234286264358),(1305,1099005867595505828),(1306,1148555905367113890),(1307,35737685065760),(1308,114905475416096),(1309,15905800284),(1310,50583239548948),(1311,121501739794500),(1312,127556503052325),(1313,1153027620096827559),(1314,14905446626656480772140),(1315,140754200363189),(1316,69825498677280),(1317,16845873244),(1318,67076383940677),(1319,4686017986908497043529),(1320,32947139699609123953328172),(1321,9002984002601855647813),(1322,81919790981188),(1323,134153036538020),(1324,8634116660276118233255),(1325,105011884277870),(1326,134153036538029),(1327,9445804952208077619345),(1328,67623992074260),(1329,59379802611732),(1330,8633945525140149616802),(1331,8633927506343123763357),(1332,6174695484),(1333,50583239688252),(1334,382843355278901268),(1335,1098977826827509908),(1336,71333560125763489279221905),(1337,108307600261140),(1338,69825297104947),(1339,436895898602676292),(1340,32989308690468),(1341,53332622876704),(1342,122602056810528),(1343,9445804950007846592688),(1344,9002984002601855197205),(1345,69823350931488),(1346,139652338819167),(1347,1044959372659425413),(1348,62870636653085369849487502),(1349,53332153073696),(1350,6174507059),(1351,50581561843732),(1352,98410317651988),(1353,572024229798355023),(1354,69825498357789),(1355,1556531),(1356,7674624745369370738828),(1357,2251609936497483573855380341899308),(1358,292763116058705949),(1359,122060489285830),(1360,8523620414),(1361,8523620417),(1362,1126034062429560979),(1363,436896998315434013),(1364,16712007895),(1365,12148048020),(1366,436895897998327825),(1367,864795044384964763),(1368,382841706011574301),(1369,81919790981202),(1370,53332622934045),(1371,1035941177416278183),(1372,53332488675393),(1373,1013420428419661972),(1374,292766963879641105),(1375,864776894657568821),(1376,67626274054214),(1377,136904768684213),(1378,53332153114656),(1379,53332153114689),(1380,73751559406503730701631636),(1381,99517748904069),(1382,69827176357953),(1383,1643872141999194156),(1384,47834460299284),(1385,47834460495901),(1386,1153052362061488304),(1387,1013427027099844741),(1388,4058752127208035762198),(1389,69825498619933),(1390,46734747344916),(1391,139650863194285),(1392,66497856833787026402869393),(1393,16443228326),(1394,8302007728900404797638),(1395,1010191111727405922576937549890),(1396,1013430327178879174),(1397,118761685827731),(1398,5172593872878760172897590335242388),(1399,1148555359034204353),(1401,140754200461543),(1402,8633945525139679756445),(1403,954875284611965065),(1404,13356122247),(1405,314470321470415540720478142508),(1406,468430991665971238),(1407,130857454854310),(1408,8486475169637500076200),(1409,1035943924047560838),(1410,118758464290951),(1411,67075914219597),(1412,77379886400854259230048413),(1413,77379554481080115515695264),(1414,9445746394416664543327),(1415,9445746397715736682656),(1416,9445746394417134690464),(1417,77379554476576516559077533),(1418,1121524414547656776),(1419,73753072152125359902728340),(1420,1071983720075149383),(1421,12818833502),(1422,14496825477),(1423,16711999704),(1424,16711999713),(1425,9445786914167584997536),(1426,127006345150639),(1427,463922444504735766),(1428,69824693108765),(1429,77379886400860856299815057),(1430,140200686010534),(1431,1044962122310475847),(1432,1035937873579024425),(1433,107764153352301),(1434,123709487841416),(1435,8523538494),(1436,77380624464302782478155950),(1437,972894631594852533),(1438,124807187701924),(1439,124806717800596),(1440,118211795779765),(1441,15503769766),(1442,3837283095438514528273),(1443,9445786914167115235488),(1444,118759202488455),(1445,19949194611137382822494212),(1446,4058752127208035786790),(1447,1144048458657079444),(1448,864795044049420444),(1449,1482927),(1450,1148541614534877394),(1451,1359935),(1452,9003029036947452944562),(1453,69824693149725),(1454,12148162693),(1455,1148546559988039842),(1456,8301827554674377588872),(1457,8523538497),(1458,1098994319703179412),(1459,17114341557),(1460,9408911462958999412898),(1461,8523395679932774629508),(1462,121502545084448),(1463,2097401),(1464,46734747541533),(1465,103915929854108),(1466,1153061708312854707),(1467,130857454854342),(1468,140750441799840),(1469,73752444949314401467441285),(1470,8523726910),(1471,9445881505702812680354),(1472,136901815607460),(1473,6510329885),(1474,959359089606967336),(1475,8302007721203017785480),(1476,2040024),(1477,8486403092793753395252),(1478,9445881511201511907504),(1479,119989355976491107170304004),(1480,14942340133497879494722),(1481,98966516015165),(1482,950352440980553860),(1483,1315079681783144452),(1484,130857387704486),(1485,118211594494087),(1486,17114652841),(1487,9445881489758954578080),(1488,831924723608170158329017245737),(1489,752158315597078564),(1490,752191854459879465),(1491,869298093987987519),(1492,53332488708128),(1493,118210990252180),(1494,9150454357554480742416),(1495,47834460635158),(1496,53332421550148),(1497,572010485097603104),(1498,53332421550112),(1499,887303695062114436),(1500,981897982156210240),(1501,1144034165945630846),(1502,53199119357155448965939336),(1503,69827176415291),(1504,131403317633158),(1505,53332018855968),(1506,876604),(1507,876636),(1508,6174507067),(1509,6174498845),(1510,69827176046639),(1511,6174711875),(1512,69825296998447),(1513,1098981675319459988),(1514,32038895664264827462058000),(1515,262472305868950137102397882384),(1516,262470492148165809933201719312),(1517,1040453574143418569),(1518,468430990793400358),(1519,17614096554156082342047530916287782932),(1520,6174416941),(1521,6174548027),(1522,468430992672219143),(1523,3837386691975651647561),(1524,3837386691975785865248),(1525,9445881511203122577584),(1526,9683496604854182252543147880195922846789358632964),(1527,8523702366),(1528,69825297129531),(1529,1153061707843354814),(1530,8781695141208057897161),(1531,1148544913740849353),(1532,8560194582591139094664),(1533,4685909891720273322016),(1534,69823350923296),(1535,108312969494662),(1536,4362559520),(1537,3837359656632179630088),(1538,1148555359436914878),(1539,14966317118),(1540,12752216230),(1541,127006345150599),(1542,9445746396616225054880),(1543,105011884277854),(1544,9445804952206936744081),(1545,1144020420103487504),(1546,1148541614467727558),(1547,752158319288533062),(1548,69826370871355),(1549,604182447060917304153515196564),(1550,131404458352762),(1551,579421832775745762476176982148),(1552,32947139699609123953328189),(1553,1837529677708247086),(1554,16712007873),(1555,1148545463832297638),(1556,14905446628855839596585),(1557,127558852821167),(1558,981902380337037398),(1559,1148544913472413897),(1560,1148548762098712766),(1561,972894630990749843),(1562,972895731106521223),(1563,752158315127275528),(1564,50583642480708),(1565,9408893441963420123298),(1566,117110941851805),(1568,116004651442244),(1569,113261375807631),(1570,1117012568382709880),(1571,3837138965954975301639),(1572,9445746397714998100125),(1573,122408425186410819356295234),(1574,67076383842349),(1575,9408965499558397796542),(1576,53332622442525),(1577,1053948428160475298),(1578,124259109773476),(1579,1040450275608510599),(1580,1153027620096704657),(1581,7674633752568625479820),(1582,70125667467949770584162437),(1583,1040453574210543817),(1584,144297005627753958997277645950011090026500),(1585,8560262142083443769477),(1586,126457998540934),(1587,591805464962424588981524570308),(1588,8523726942),(1589,66498484090639526938181777),(1590,1153061709118161071),(1591,1148554810553598168),(1592,118760746066080),(1593,4021732521227411881988),(1594,269898736994379865885369737277),(1595,468430992672694351),(1596,1765480330611507246),(1597,2398355985747239239697),(1598,53331683303456),(1599,106114818891945),(1600,15906349148),(1601,1148538315999994054),(1602,631416522428763731119649030182),(1603,67077457584181),(1604,140754200461527),(1605,213312571277356),(1606,136904768684225),(1607,4219246330294658346999938901147780),(1608,1098981675319574685),(1609,1035950524204638342),(1610,9187451443338951557268),(1611,7416347802642181816360),(1612,122601385640006),(1613,35738289143837),(1614,15503532103),(1615,9408893446911222489250),(1616,1035941177416278153),(1617,69521536635570077950345353),(1618,127557107744932),(1619,1153049061915992240),(1620,118759202390151),(1621,756690505815531560),(1622,8523620381),(1623,131404995559591),(1624,118761685827750),(1625,140204444549336),(1626,7785431311700773118084),(1627,1035950523265114246),(1628,117112082866324),(1630,8560194582591139020881),(1631,62870636653085369849487496),(1632,53332488675408),(1633,959370086871089300),(1634,3837386689776091471910),(1635,33551528880983088218537992),(1636,1099005867595309229),(1637,756691059061342248),(1638,53332153073729),(1639,1099008067021627556),(1640,2089209),(1641,87971467501701),(1642,136905037242564),(1643,118761685950662),(1644,120960574890165),(1645,118761551470752),(1646,17114800309),(1647,9003024538847128756372),(1648,9445795942809799827632),(1649,50581897322528),(1650,9445746397715736633504),(1651,1126036811544150194),(1652,6510256195),(1653,123708548391072),(1654,1153061707843354835),(1655,1153058410180837577),(1656,1148545463832068262),(1657,53332488675357),(1658,990910679573217428),(1659,17614238560735380151424580822902341649),(1660,8781695141208057831625),(1661,9408884439714182586569),(1662,1153061709118496990),(1663,9445881514501254799550),(1664,1153061707440578750),(1665,73753182904654541010337960),(1666,972891882211819653),(1667,8523409192380991725769),(1668,8560239617486827618436),(1669,7969952817075081871420),(1670,17614238560735380151424584671998345233),(1671,103366241099924),(1672,1787953244006555652),(1673,8117540273316546453637),(1674,119859586490514),(1675,118761685926095),(1676,123709555220628),(1677,136904298733716),(1678,136904097587413),(1679,92919471177873),(1680,9002984002601856114836),(1681,292768063391268881),(1682,1076417492459208774),(1683,1153058410180960472),(1684,8302007727800557535380),(1685,999917878962151559),(1686,604184865207686419244234604676),(1687,122060287959206),(1688,292763116192899092),(1689,15503605929),(1690,70125667499474967975755911),(1691,118760745992327),(1692,8781713156154913759408),(1693,77380661308244735987212496),(1694,9003002018649833898131),(1695,1013428677844263047),(1696,252563344724350999821138575364),(1697,88859885128367218314510342),(1698,2040033),(1699,117110136520868),(1700,1153061706366836926),(1701,53332622811168),(1702,9445746397715736690881),(1703,122060489294039),(1704,35737685082148),(1705,1008928926910300366),(1706,1121517267924459677),(1707,7563957791726800871560),(1708,74961665921338910543446164),(1709,436884902144081949),(1710,1360019),(1711,972888031169249415),(1712,15503769769),(1713,53330676531260),(1714,11946737727),(1716,17614238560735380151456110419145769004),(1717,53332018757692),(1718,14497128581),(1719,990910679573217476),(1720,118761685328007),(1721,8560302678878136598664),(1722,1144037465621381325),(1723,117110136324243),(1724,2040021),(1725,2040023),(1726,414377899861377029),(1727,67076383744045),(1728,959377232891216020),(1729,53332622778385),(1730,74961665921338909939368081),(1731,123709958054086),(1732,50581561778213),(1733,50581092057133),(1734,119311306784854),(1735,127555161366663),(1736,1103508367040241832),(1737,136903760986196),(1738,572010485164728352),(1739,9187271275161513533573),(1740,2150098845719447346883892655210500),(1741,35738288914461),(1742,16711950517),(1743,7248502869),(1744,9445746396616023679136),(1745,4362584093),(1746,69521536667095274670841990),(1747,140754200461481),(1748,140202833797318),(1749,118211795820692),(1750,12617949332),(1751,118210990252192),(1752,130857454854319),(1753,1116979029250982008),(1754,4021858626415561875526),(1756,1153061705090981983),(1757,1067469673342738564),(1758,1148554810553598177),(1759,69826371133527),(1760,53332153114644),(1761,1639377339672920108),(1762,7248535643),(1763,436899746289025041),(1764,3579091739247060246597),(1765,574474002033391393987513073798),(1766,574474002033391393989526339718),(1767,92919471177863),(1768,1144037465621504206),(1769,69825498456124),(1770,1153045214564909201),(1771,262463237744553761983627837444),(1773,144294679032498808326202026140991415001134),(1775,15973802153),(1776,628944875140655635248625090734),(1777,1071984268623061157),(1778,123709353623700),(1779,1062977068563013765),(1781,1008926177124515936),(1782,262470492037476332790507159556),(1783,53332622712861),(1784,122060287959187),(1785,1044931881915957381),(1786,9445746396616157954241),(1787,1728702),(1788,1144013267573112852),(1789,572004986935435337),(1790,245138425051357206955090681877),(1791,968384431541878929),(1792,19949194611138482535448580),(1793,119687567288493311217205314),(1794,1053946777953444002),(1795,414377898989232157),(1796,46733271146525),(1797,77078245444454833737531554),(1798,17614096571487847391846150224063021060),(1799,7969948315127138263200),(1800,53332622876737),(1801,990909029500354708),(1802,120960574890117),(1803,7248240693),(1804,14647012043646870560774),(1805,436895898468458528),(1807,129208120156232),(1808,53332018872340),(1809,2150187984958800258232302042628102),(1810,129203085746229),(1812,963883583378350217),(1813,32040297801484556246286402),(1814,972895731106242695),(1815,8670784956893873643623),(1816,12148088853),(1817,71335183601388607151308932),(1818,8265123243004034801759),(1819,105007723020320),(1820,71939757281747201695604808),(1821,8671014666863148605543),(1822,314473646016356425058098823212),(1823,436895898468065297),(1825,118761551192200),(1827,87971467427973),(1828,569517707998579937309007020180),(1829,140202833797333),(1830,69823350874160),(1832,468426593351049284),(1833,69521204589670402503540870),(1834,8523726913),(1835,65289336793000772864376966),(1836,14905541226988472623148),(1840,67076048461901),(1842,292768064666411025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614020,get4 s2614020 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614020 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17dc25286710d9d 0xe4c04086890d16 0x21342c188cd031e 0x1b2211bc06f046e) (w 0x8dc03784210b5a 0x16b404b8919144a 0x16e42fe40978842 0x23fc3678bf51232)) (q (w 0x227c32b865b1256 0x20434686890d16 0x84c49980970ca6 0x2eac48c423780de) (w 0x1f2442685b901ea 0x7440c8868f0bea 0x12942698223105a 0x23fc36788b7011a))) (q (q (w 0x363c4958655141e 0x204344868b0cd6 0x84c49980970ca6 0x1dba11bc23700de) (w 0x160429c439381da 0x1b34252875b126e 0x204344868b0d9e 0x108603780970ca6)) (q (w 0x194c0408d8f11cd 0x108448c45df812e 0x24aa210c237119a 0x1a2c32b865b1c72) (w 0x194c10989330d1a 0x135c36745fd812e 0x36bc2ef8121010e 0x113c224868b032e)))) (q (q (q (w 0x1bc2f280810d12 0x17f444f80970ca6 0x44c2f08df08893 0x1b3401e8e2f0eb6) (w 0x14ec5d582231256 0x113c345808d17ea 0x204346868908a6 0x1bc2f282131266)) (q (w 0x17f444f80970ca6 0x22dc7128e068103 0x160c04088ff0476 0x23342108449109a) (w 0x1bc2798097046e 0x24ac32d8e1e80df 0x24cc037890d1c76 0x17e404b86530426))) (q (q (w 0x1bc4868e3b1256 0x25c32982131266 0xe2c19a8e5880df 0x25e0278e008103) (w 0xc26d89410a2e 0x8b43d886e28427 0xf0c57342378d0e 0x121c634423b8fa2)) (q (w 0x11262e385170843 0x1cca11bc685046d 0x1f72227c5790e2e 0x352c2f8847d0ae6) (w 0x114e26d85f50a2e 0x15ce4288b671075 0x792188c3110599 0x177e103820b04d6))))) (q (q (q (q (w 0x17e62cb859f1771 0x370a2fec051040d 0x26343fb860b8e32 0x1cc2335c5790f6a) (w 0x8940f246898e32 0x177c5cb81c50412 0x1a2e3d685de844b 0x892305c3290c15)) (q (w 0x1db43ba87a70f46 0x81c5cb82088d1b 0x1ec61a689a08d93 0x1f2601184110ed1) (w 0x1a043438c871195 0x30a40408388905b 0x18dc3a1408197e2 0x2fbc243898c909b))) (q (q (w 0xb3244fc3ad18d2 0x18e42ef42cd8eea 0x26343d7848b0f4e 0x22de103820b04d6) (w 0x31a449f8279113d 0x2336267842e913f 0x1ea411248e78cce 0x23fe3da87dd0f36)) (q (w 0x243600181150ed1 0x89248cc7ad0449 0x1e9450d841107c2 0x388a495c4410f5a) (w 0xf04011802b198e 0x15e463484871256 0x7ac3cd89189267 0xb3c181479b8762)))) (q (q (q (w 0x117c00189329233 0x250426d8517009e 0x13c22f890c9267 0x1b8c2ac88fe921b) (w 0xf8434680d30f36 0x156648683dd0822 0x81c31a868b03d5 0x1a2e3308cf083d7)) (q (w 0x1c0c08182cf1419 0x229442e88d10ae6 0xca4335479b80de 0x1a2247fc579131a) (w 0x182c3d7490d8652 0xf9c2ef87a70fc2 0x81c135829911fe 0x117c011802b0416))) (q (q (w 0x117c26d879b0ab2 0xf746f64559809e 0x2b442ac460b8782 0x13ec27e80031266) (w 0x15664a084db0a2e 0x1f8648c89e31175 0xf040158cc707d9 0x121c3ee892b0faa)) (q (w 0x136c28b804f18d2 0xd346d6492b9282 0x15ce1bf85730206 0xdd418081b910d5) (w 0x15cc45888bb1072 0xc495857380de 0x15ca495c57908be 0x104450d848718d2)))))) (q (q (q (q (q (w 0x2b442bc892b0046 0x13f422f80030ab2 0x156626d851709f6 0x1cc4495c1031415) (w 0x1c0c3408ad11096 0x136c34286e3058e 0x15662ac88b50d0e 0x24ce1f381df1319)) (q (w 0x10ca0a4c1490f65 0x24bc04484d30cc2 0xc0249bc9031062 0x16042ac499d86ea) (w 0x19322acc4db09f6 0x303c1804a0d83ee 0x6dc1204a0f8e26 0xc04181836f06e6))) (q (q (w 0x16346f64a2580de 0x82a513c0e90af6 0x2132573c021004e 0x1ecc3d485df06ce) (w 0x2b9c10382930532 0x21360278021004e 0xc0c0108027186d 0x163c578c2cf0426)) (q (w 0x82405f80709757 0xd8c1af81e51852 0x12241ee83e702f2 0x1e9c11b8a2708fa) (w 0x1db43ba80090efa 0x3a40a281470282 0x13c067800315e2 0x1df64a084db0a2e)))) (q (q (q (w 0x2bc634386850dc5 0x2fd616d8bab0ab1 0xf0a040c1810101 0x303e3bb87d10c16) (w 0x2f2c1a082790f65 0x8dc5948c69127e 0x145c02780090ede 0x3804001894109b6)) (q (w 0x33c5fa84f90052 0x13c00182db0ab2 0x2ca64a084db0a2e 0xbb25fac2950f65) (w 0x20261fc1bf065e 0xc4268e010eea 0x22945f880cf009e 0x145c5948559116a))) (q (q (w 0xbb2040c94109b6 0x2efa426c1bf048e 0x2f443d94bbf8e3a 0x1c6c2204bf1909a) (w 0x32ee3a18741090e 0x1ecc0df87c90415 0x2efc5f88cbb06d6 0x331e124820a97e3)) (q (w 0x13ec27e845f17e1 0x145c02787770ede 0x2fc6001894109b6 0x10ba678c0290d19) (w 0x359e2a684cf0cde 0x36be20883e10bbd 0x1a326dbc0bf0845 0x22ac10383e1004e))))) (q (q (q (q (w 0xc142a6806103b6 0x69406f81250242 0x33c040893f06ba 0x2ca400185591162) (w 0x250426d8517009e 0x15e4195889e8103 0x6fc5f882cb05ce 0x13f422f85170382)) (q (w 0x1a365f784db09f6 0xb242bc833d113d 0x145c34682e905da 0x136c27d84fd08be) (w 0x1f742bc855e8d1b 0x31a45838173090e 0x1dbc5f78715127e 0xc02780ed01ca))) (q (q (w 0x136c4a085170d1a 0x121c3e040818102 0x1b6c53a873d0622 0x1ea42ef468d97de) (w 0x227e10387b31266 0x1d0c499c16b0be9 0x24f449d863717b2 0x32ec23e89329653)) (q (w 0x1e9c3d687bf1267 0x227c14d8b290bbe 0x2ec45e8857f177e 0x9c573820709f2) (w 0x1c9410980210052 0x145c0278bef0006 0x2042ac894109b6 0x1c7418487409653)))) (q (q (q (w 0x15fc49988768e3b 0x116465d457f97de 0x13e42f885ed02d6 0xc6e081ab0afe) (w 0x136c28b804f17de 0x2060408b291282 0x15fe32e86a516ed 0xe12499cdaf0ed1)) (q (w 0x108c1054b2986c6 0x1e9c614885f1b5e 0x1dbc3b687750f66 0x182a5d8c04f0006) (w 0xc0e087690af2 0x1e9c4994bf188be 0x13ec27e845f0eda 0x250426d8517009e))) (q (q (w 0x9ac2bc889e9267 0x8c103820b109a 0x2fc417482c91266 0x13ec27e845f0006) (w 0x250426d8517009e 0xf741f08e2a909b 0x1f2c1f383b09267 0x1b8c49983c31436)) (q (w 0x1b8a1d8c45f0e56 0x45442647cb835a 0x2674416484d9282 0x213449a8af1058e) (w 0x213604084db0ab2 0xd8c21181850705 0x1dbc61487b30412 0xc4fe80030eea))))))) (q (q (q (q (q (q (w 0x32ee0cc898497e3 0x2344493897b1a31 0xdd442e89ac9bb3 0x15e43ee4ddd80de) (w 0xa6c5fa4de98b16 0x212c43588ca97eb 0x1bc43f8921126a 0x30a41288bf09c3b)) (q (w 0xc3ba82c905be 0x9ac21182069c3f 0xc3b787b317ea 0x29e61958a789c4b) (w 0x389e1af83630f65 0x29c13a84230411 0xc9c09f87b302f2 0x1dbc71381810706))) (q (q (w 0x12240bc413f8006 0x5060a28141144e 0xe0e1f0841119e1 0x1eca5d5cbab1149) (w 0x5c40a68341065a 0x108c0ef817f017e 0xc3b7820b040a 0xe141b181e482e3)) (q (w 0xb2416f8c29040a 0x1a8c518831499e3 0xe143448c289c5f 0x1a265e28e270d26) (w 0x1a240df8cf105c9 0x162c5e2844107ce 0x1dd43b78333089e 0x1db43d381ab0ffe)))) (q (q (q (w 0xc067804f01da 0x1c7c61483848d13 0x2bc4371860b1c4e 0x36bc0df82e105c6) (w 0x1dbc26d8dfd077a 0x3b43b687a70eea 0x7f40b18e2e99e3 0x2fc41c283870452)) (q (w 0x6fc17082e31c4e 0x58e00180cf0ede 0xb9419783251761 0x118c6a081631c3e) (w 0x1da421d843f08c2 0x202406780ed19e2 0x13e402780030356 0x5e20b1c4db0d12))) (q (q (w 0x5e221fc27304ea 0x10fc102826f04da 0x1a241b680aa8d13 0x145c1ee8de88157) (w 0xc076876f09b6 0x5e2344c0eb1c3a 0x2fd4137826d0326 0x9ec0b580be84df)) (q (w 0xc1048423014e 0x9ee6db8208814f 0x2f60c981690179 0xc4fe8e250409) (w 0x2fd40c980aa82d3 0xb7c098816904a2 0x1e443c287c50592 0x3874001876f0f2e))))) (q (q (q (q (w 0x2d405981788157 0x7ac31a8423040a 0xc3c184830d0dc6 0x2f605e843e816b) (w 0x1dbc3cb80a703fe 0x64c5f640a78006 0x1ecc0538bf504da 0x25437187190262)) (q (w 0x1e443c181bf05c2 0xc067876f0f2e 0x7fe0be8120814f 0x2fd410281e5087e) (w 0x38743b787910262 0x1e9c2ef842300c2 0x136c28b804f0eda 0x29c53c80031282))) (q (q (w 0x11f424383e7035a 0x1a242c585791bd2 0x3b43ba876f01be 0x38740278003019e) (w 0x250426d851702c6 0x2f410440a781d6 0x157438f87b304de 0x6fc17080950dc6)) (q (w 0x37f41de8daf0c16 0x3ac26d8411081a 0x1e9c3b787970f06 0x33c02780ed0eda) (w 0xb8c39b40958006 0x2d419e8168817b 0x350405e80ab05ca 0x10ec21e846108c6)))) (q (q (q (w 0x29c27c80950ed2 0xc067804f01da 0x136c28b81631c3a 0x213404080eb1282) (w 0xa7c22d877e812b 0x9c573841b0bbe 0x22d451382130042 0xf841c184f90efa)) (q (w 0x29e00184db07ba 0x389c6148327070d 0xc3ba876f027e 0xcd41c540ab8302) (w 0x60411b80ab0532 0x33c00182130012 0x250426d8517009e 0x15340d189d88157))) (q (q (w 0x1df445888ab1032 0xa457384f9053e 0x33c06f80a70156 0x136c28b804f109a) (w 0x13e2053c0951282 0x136c1ee8383144e 0x2d6001827a8157 0x9b41b683130f95)) (q (w 0xc443f081db016a 0x50423e848907ce 0x2eac0a38145144e 0x2ac3b787c50eea) (w 0x13c1098009046e 0x250406784db0a2e 0x92c6c440b58006 0xc3ba87a3038a)))))) (q (q (q (q (q (w 0x5c46a0413f809e 0x1da421d845908c6 0x8dc09f8003009e 0x136c001804f0012) (w 0x1dd43d18b96827f 0x2f8471241418006 0x5160018009046e 0xc3b787bd0545)) (q (w 0x1b8c05981ea828f 0xc24185830f02f2 0x4b40a3817f029a 0x118c0a282270452) (w 0x4fc0a080030ed2 0x8dc05580b509f2 0x33c00182130012 0x250426d8517009e))) (q (q (w 0x11043d681e48013 0x2eaa055c3dd07c2 0x3a401484f90ae6 0x136c42680810012) (w 0x1da2004c0a7012a 0x20627d84fd08be 0x13e204ac4610e6d 0x136c28b85811b92)) (q (w 0x1dbc0c48452814f 0x13c00180cf01da 0x8ea059c4db0a2e 0x3b40d5847d08b2) (w 0x13ec27c8bc70bda 0x145c02780a70b02 0x2400184db1282 0x2d62c08008814f)))) (q (q (q (w 0x1da40c184590bdd 0xa406780030706 0x145c0148213009e 0x2426d894109f2) (w 0x2605a80a70ab2 0x13e428b8029012d 0x25e00184db1282 0x182a053c4190785)) (q (w 0x6aa05ac3bd07c6 0x2d4220851b022e 0x4b607284db077a 0x4b209fc54d19c9) (w 0x17f2096c5c90b86 0x50608b851b0092 0x17242e184410356 0xe4146414589b6))) (q (q (w 0x53608b851a828f 0xbfa0b1c9fd0c75 0xbb20b8c1b9036e 0x1dda0f2c1bf0676) (w 0x1a943a541eb8596 0x30fc3b58c8a8427 0xb9c16582ed0382 0x19c6148c468453)) (q (w 0x8de50d87c1131a 0x8243fb82930ee5 0x146c022804d0d26 0x1cc41148237090a) (w 0x2f140e086db0592 0xccc61f82ed05ce 0x8de2e58e1c8453 0x8dc11dc5c90881))))) (q (q (q (q (w 0x8de00182cb0eee 0x172422081150eed 0x2bc417383b10a36 0x8a42c08b71046e) (w 0x13f42ad84fb0b16 0x12d211bc4db0006 0x77420c8209052a 0x26341f180670fca)) (q (w 0x370a0eeca1b0f7e 0x10641e187cf0ffa 0x121423f851b008a 0xb2416e8bc503ba) (w 0x5040df80030db6 0xf0c3e781ac8497 0x11402684190c7e 0x1b8c28d847f0916))) (q (q (w 0xcac39583b103ba 0x6fc1258af105ce 0x162c2c082370282 0xc27e855b09f6) (w 0x2e9c5be41dd89b6 0x24844658e1d034a 0x227c45b42378d06 0xcf4148826b046e)) (q (w 0x82c36f82c90646 0x8c17482ed040e 0x8a40ee80010382 0x13f42ad85810b16) (w 0x136c5b8800309f6 0x1a04230814483bb 0xb7c36d84f70e6a 0x512114c00305c2)))) (q (q (q (w 0x2f140a2c58b0006 0xb8416f822909f2 0x4b2114c1dd09b6 0x8de26d8af10006) (w 0x92e30e86a51731 0x2fa128c3750e99 0x1c428d827502da 0x38942ef83ed040a)) (q (w 0xcac19e87b702d2 0x1dec3ba80bd05ca 0xc3b687a70ed6 0x10ec22c846108c6) (w 0x1f443eb82370786 0x39407680030356 0x13dc26d822915e2 0x4b450d40bd83ba))) (q (q (w 0x1a4c39b40bf81da 0x10641e187cf0ffa 0x121423f851b008a 0x2bc40768003017e) (w 0x50417181bf09ee 0xb8c227809509b6 0x8a427b80bd0282 0x2f600481dd09b6)) (q (w 0x5a600181ab0475 0x8de2c582930cd5 0x5be1c2816f0715 0x6c43fd4237846e) (w 0x8da11dc6e30d26 0x136c57880030b92 0x9b40c9817684df 0x1c644c68131052a)))))))) (q (q (q (q (q (q (q (w 0x12c10481b10dc6 0x146c024805107d6 0x11043cc8795022e 0xc6f48af10006) (w 0x155c2c084db15e2 0x5a413785c90b16 0x162c0a281bf05c6 0x2bc405e84f90aae)) (q (w 0x240ee80e50452 0x892025c4db16e2 0x2f628d8a2b0822 0x5161e1877701a6) (w 0x286c0a6c3e30299 0x1f3c3d141778002 0x13420c86c90786 0x121423f851b008a))) (q (q (w 0x13428d41938002 0x1e8c1f180670d92 0x40c987c11436 0x170c2e48ded0327) (w 0x1e8c3d580bc8363 0x2e440c98a1b019e 0x170c2e480290362 0x2aac0de8140817b)) (q (w 0x8b457880d1059a 0x188a0eec0df0006 0x92c45942298cba 0x69457683a0845b) (w 0x76c125426f80de 0x8a630e822884eb 0x90213dc06f06e1 0x1bc4e4424180de)))) (q (q (q (w 0xa8e037881e851b 0x2992166c06f14cd 0x1bc57a42dd80de 0xc2e0378b0885bf) (w 0x269a186c06f168d 0x1bc4d6430f80de 0xc4e0378b228623 0x23ca193c06f16bd)) (q (w 0x1bc1bc433580de 0x4603780108677 0xada1b8c06f1655 0x1bc00b42b780de) (w 0x6e037801a802f 0x2da21bcc06f11d1 0x1bc61d438380de 0x10460378aec8787))) (q (q (w 0x219a21fc06f18a5 0x1bc64f445380de 0x12260378a2888c7 0x21922acc06f183d) (w 0x1bc435455d80de 0x182e03789808bfb 0x3812335c06f10f9 0x1bc705468980de)) (q (w 0x1db60378a588e3f 0x712037c06f1439 0x223bdc78b0f42 0x77445a477d8b72) (w 0x13402286c883bb 0x92c43c404d8a36 0x132364c1b71112 0x1e2c3da87a1090a))))) (q (q (q (q (w 0x407781dd0f0e 0xb72026c003000a 0x69413783a50506 0x1c0c505426f8eba) (w 0x2bc439a8283858e 0x1cd63408687116a 0x1c0c2c7894b1095 0x33c077477f858e)) (q (w 0x110450d878f1456 0xc023c1c0290006 0xb3c38187859592 0x1e2c5b38dd88f17) (w 0x22ac3ac813e8f17 0x1e2c45889b11176 0xc02580bd077a 0x1df406f80090b5a))) (q (q (w 0x136c2c784f90276 0x21423c5c0090b96 0x694423478f8f62 0x1ec44234791832e) (w 0x9be137874e8f2b 0x1e543ae87910822 0x1e6c38182f30f1e 0x1e3e378830085e7)) (q (w 0x22ec3ae837504a2 0xbce17988b1114a 0xbca3cac7650619 0x16b4025878b0b96) (w 0xbce3be80df0012 0x2bc4465877f0e69 0x12c26d82f3116a 0x2b743cd42f381be)))) (q (q (q (w 0x172c02582f309b6 0x2b442b947358012 0xbcc6e087350096 0x15ce008883e85e7) (w 0xbce00485cb05e5 0x13e439b84610179 0x3a42c7833903ba 0xc025800909b6)) (q (w 0x45c70041dd85e6 0x217c03847358006 0x1ebc3d68781044a 0xfb43e987d70f3a) (w 0x5043bd80ee80e3 0x37c6d640ef800a 0x2e2c6b388b0844b 0x3bc038862f044a))) (q (q (w 0xcdc39a851b07b6 0xef423087370646 0xc0258009017a 0xeec5f181dd0efa) (w 0x136c17984f90052 0x5ba038c0090b92 0x6b205ec2370532 0x71437182050c6a)) (q (w 0xca419b872b1852 0x37a43e0879f017a 0x3804068851b090a 0xc02584db1696) (w 0x162c004855705e6 0xa642e488fe81a3 0x34457380ef8526 0x1c42ab858b009a)))))) (q (q (q (q (q (w 0xc025800909b6 0x2f12026c1dd05e6 0x13445a8af10506 0x13606f804b09b6) (w 0x1f340a283b10a35 0x11043d187ab022a 0x17245c881b10fba 0x2f2038c0030326)) (q (w 0xc02580710b92 0x162c004855b09fa 0xbcc26d804d09f6 0x8c077820a80e3) (w 0x13ec2c584fd0056 0xc00482f3009a 0x24aa004c07109b6 0x2f1442582c70e06))) (q (q (w 0x136c00488b515e2 0x260268ad10096 0x12e33086a50c91 0x13613b827316f9) (w 0x2032038c7730685 0x2f6008801b002e 0x2264208875d04dd 0x22640d28ab310aa)) (q (w 0x35ca068c00909b6 0x1cda077c08d0cfa 0x1c0c19182f71666 0xf0a0a2cd0f039e) (w 0x15ca0b7cd0f0696 0x6b600d8193802e 0xe841d382b104f5 0x72c34b86248363)))) (q (q (q (w 0x3420eec671038b 0x2262068c5ad0b72 0x3ac41b85b90bfa 0x228c27d80d11116) (w 0x34600484db10aa 0x8960dc81b51345 0x5be06f85ad02de 0x26c411bc0eb0f21)) (q (w 0x9bc1ba83a484df 0x5bc3ad82bf0b72 0xdd41ce416f81a2 0xa0e34b862684df) (w 0x22ea179c6710396 0x2aec4818145025a 0xeec2dc8927034a 0x136c06f816f09f2))) (q (q (w 0x3464ab80d10006 0x2dfa096c12d1181 0x2aec096416f9bba 0x20ec4db88c7117a) (w 0xeec0a288a501d6 0x223406f84db09f2 0x255c06885b90012 0x4400d87f081a3)) (q (w 0x9ec30583a4825b 0xd0e0e58222828b 0xe9c1d0836f0c15 0xec65f28d428697) (w 0xb92208c3330e6d 0xcbc3db455b8db6 0xce441b4635864a 0x2aac0e983348e57))))) (q (q (q (q (w 0x37c00488551146 0x37c40e82cf12ae 0x1ffc349477b92ae 0x1dfe2ad87328efb) (w 0x226c33084191125 0x146c31c8627008a 0x121423f848b037a 0x1b6c36b80bf05ca)) (q (w 0x1184399844f02d2 0x222c20883330d22 0x13e43bd83bb179e 0x24068895709b6) (w 0x146c64e88b28f03 0x1dbc07180cf0f06 0xa426d87dd02ee 0x2aec0cc8b928f07))) (q (q (w 0xef423088ab0e6e 0x22c42e485c30f06 0x136c27c877b179e 0x3442dc895701be) (w 0x1f3c05345c38f02 0x70c28d87a3008a 0x362c172848508fe 0x113c0b486db017e)) (q (w 0x104419984610e66 0x13e45e780290b86 0x34400484db12ae 0x15340468b86808b) (w 0x6e40da82f6814f 0x3462a680ee817f 0x87a077c1cf14ad 0xc9a0dcc1cf0cee)))) (q (q (q (w 0x170e42a883706a2 0xb344c9477b8012 0xbec3c0c37b0622 0x40c11287838206) (w 0x41c4c7801c844b 0x1dec112881d01ee 0x1dee16780450b1e 0x1e2e046854d024d)) (q (w 0x6c41a3834f0289 0x16e445841458eba 0xf6c6b08b8a8363 0x18419d43478a36) (w 0x129420a841b1716 0x2aec45587590c26 0x4541a3433b9116 0xcec1e081770eee))) (q (q (w 0x16b426d8abb1156 0x664004888b0ae2 0x1104458858f1072 0x1142dc858b0aae) (w 0x86a19dc77b114e 0x1bac37a81cb04b2 0x1e418283030622 0x13f441f83bb03da)) (q (w 0x216406f80f50202 0x9642e4833a84b3 0x11426d858f1072 0xcee3bd80091116) (w 0xa5c14e835f1319 0xd1e199838b070e 0x6544db85c9104e 0x4823bdc8df02fa))))))) (q (q (q (q (q (q (w 0x4923cbc899011a 0x1e5e28987970aa6 0x1e6607a8101101d 0x13cc1ba899b0f2e) (w 0xcec2c5877b0e0e 0x211c00488990aae 0x1dee02285810b1e 0xf6c1f58d61123d)) (q (w 0x136c0d581170a36 0x242c0889911be 0xac0bb876e8f2f 0x13f417382ed0596) (w 0x136c6f484410f2e 0xccc46f858b0aae 0x1142c0877b118e 0xad412041778676))) (q (q (w 0x17240bb477b8552 0xdd40b8814482ef 0x20dc2fe888c828b 0x66441d417190aa) (w 0xf8c28d4797834a 0x6ac55d81171182 0x1e6e00184db01be 0x1e861f08d611191)) (q (w 0x1e8e4bc8c711181 0x1e862f283db0f42 0x45c3d183c10edd 0x26ec3d0851b022a) (w 0x179426d81450f36 0x1e5c00481710006 0x2dcc1588a348f37 0xdd41a58251074a)))) (q (q (q (w 0x1e6c41a883b0eba 0x155c2c587dd0882 0xc19d82db008a 0x240b885ad0b92) (w 0xd1a3cdc1770f2e 0x20442e483478b16 0x155c0be81990346 0x6141a347a18006)) (q (w 0x13462a684d0868f 0x13f417383c103d5 0x110426d814d02d2 0x224a0f5c0030b92) (w 0x23ea268c81709a2 0x146c1ed83eb1ac2 0x37c0b48abb022e 0xccc0f584d109b6))) (q (q (w 0xc2e483470b16 0x242d685710aae 0xd1c5ef84fc868f 0x162c19985c903d6) (w 0x1e84001855709b6 0x11419d81770f36 0x3ba0bbc0450b1e 0x40c40e40ef8e06)) (q (w 0x214400488a31176 0xcee0bb80450b1e 0xd1e4bd8c711205 0xf6c268cd61125d) (w 0x1dbc08a851b1456 0x136c0a688f10782 0x5340b484fc8a37 0x17246f483470a36))))) (q (q (q (q (w 0x228c2ab84db033e 0x249c2c588f10012 0x1142c788510b02 0xd1a0b4c33b02ee) (w 0x2344199819903d6 0x228c2ab833b02d2 0x1604493858b0012 0x5dc022858f10a2)) (q (w 0x20140f681b8808b 0x240c046878b01ee 0x249c26d84fd0a36 0x17c20b4c0091146) (w 0x2d9c446417782fa 0x35620dcc0091116 0x255c06f85f102fa 0x1794383851309e6))) (q (q (w 0x1be188806e83d7 0xa422c840d0ed1 0x255c2f684f9019e 0x136c28b804f0006) (w 0x5c00e433b9282 0xcea206c0110036 0xd0a19dc0450b02 0x41c3fc4343856a)) (q (w 0x2d9c0f6881d01ee 0x146e0dc82cf0606 0xdd41d282b100dd 0x229442c88b10eba) (w 0xcec28d81b91362 0x146e38b855e8373 0x1ccc2308717181d 0x25c07483390e6e)))) (q (q (q (w 0xc27d84f9019e 0x250426d8517009e 0x21d43c18846812f 0xf8442440e99132) (w 0xb3c1128d331082 0x89600485c30f16 0x743b4c2cf131d 0x89408180f7020e)) (q (w 0x3a42c780090b86 0x163c26d85170012 0xb5c41f40e9812e 0x2e2c04182259a66) (w 0x9646e7878b0242 0x20e40cc888b09b6 0x25c2c780e91162 0x25e00484db0a2e))) (q (q (w 0x3a6267867d0da5 0x11419d80970371 0x211c3cc8d58812f 0xdd44cd8ad30f22) (w 0x231c383851309e6 0xe1a0dcc0091132 0x35643b7817d1c4e 0x13cc06f80cf01da)) (q (w 0x20212cc3330e0e 0x13f4165802b016a 0x113c26d82e705da 0x1bc12182588103) (w 0xccc040887511be 0x2444c88df0a26 0x250426d8517009e 0x11404b833b0372)))))) (q (q (q (q (q (w 0x21040a288c08373 0x212443c85fc828b 0xf6c1f08d611192 0x5c455d81450a2e) (w 0x37c022800909b6 0x6e404b80eb0f2e 0x96616b8d32828b 0x136c27e83bb05e5)) (q (w 0x5c44e7806f02e2 0x5140dc8ad10012 0x2d46f484f8828b 0x389a0b8c4db07ba) (w 0x6141c58387053a 0x6642a689d88677 0x170e41b8893102e 0x17f60cc81a31021))) (q (q (w 0x17f455d8d1f1041 0x5c406f833b0b86 0x20407280ed0ede 0x136c5b88333089e) (w 0x145c02780030012 0x514022894109b6 0x4b2040c0970372 0xdbc1204097802e)) (q (w 0x5162c081ea825b 0x249a0b8c58310a1 0x244518045028a 0xf8426841b98102) (w 0x24451833b87b6 0x1141a384db0a2e 0x23440dc85e5034a 0x6e604080091146)))) (q (q (q (w 0x228a268c2cf1a65 0x170e00480811c62 0x514451478392ae 0x5a43ee41458012) (w 0x23c426d851707ce 0x41c268892f0b86 0x16342bd89030f16 0x228c1a3819910a2)) (q (w 0x1140a289270012 0x24bc49d87830102 0x228c02284db09a2 0x20120a2c0090102) (w 0xf84041892f04b2 0x6644818dcf0242 0x214405989270f16 0x2445180df01d6))) (q (q (w 0x51445d85171282 0x11426d81b90102 0x19dc65e8ccc8167 0x240c27e83bb07b6) (w 0x240c04680b309b6 0x1140dc84db0a2e 0x2ce04080091146 0x228c05980a7124d)) (q (w 0x136c28b83db0012 0xcec0408903008a 0x11404088a30a2e 0x172c022c00909b6) (w 0x15e449986e28103 0x1d041ae82fa8167 0x51602287150102 0xbfa0b4c0091116))))) (q (q (q (q (w 0x18cc71141b983de 0x45434680b50dc6 0x1cf424383ab009e 0x15e427e84db0a2e) (w 0x1c544ab89410b16 0x4b219dc04509b6 0x37c19d412d86e6 0x20e42c181ea8677)) (q (w 0x7ae45289b1032e 0x1c1c28984f31ab1 0x18b410c864e868f 0x31a41ae869b073a) (w 0x15e44b24219927e 0x31a44ac8e6104f2 0x37ec0018715127e 0x136c28b83e1008a))) (q (q (w 0x2e2c10c83230102 0x136c090851707b6 0xd1c55d88ab114a 0x1140b4808103d6) (w 0x516040833b028a 0x38320b4c54d1abd 0x5f454141eb8782 0x1145b181448433)) (q (w 0xcee1d58a1a828b 0xeb426d87150165 0xd1e12682e48167 0x12221e0c4bd0c25) (w 0x2f341c244d18eca 0x2d416580b28af7 0x1dbc6f440b38756 0x13f427c80e501da)))) (q (q (q (w 0x18cc54b86e2816b 0x37a405987d507da 0x1c54730835d0af2 0x13c6348487016a) (w 0x2ce26d80030a2e 0x1c7407280ed1bad 0x2cc4ac84fb1afe 0x145c634804f04f2)) (q (w 0x1c5449f80031282 0x2040a2804509b6 0x2063d487dc808b 0x3ba059c45b0829) (w 0x1a1c34087310646 0x172c39e40b5916a 0x2405a889c828b 0x67c2684009808a))) (q (q (w 0x16044658921016b 0x1cc4397884b0666 0x1a1c43f868116e2 0x2602284db0012) (w 0xd2c18582a505bd 0x2212152c197008b 0xd2e0da8859140e 0x19321f6c6750589)) (q (w 0x19d46de44d19b9a 0x2445c858d8df6 0x22e42c688ba8b87 0x6c2316c009103a) (w 0x172c71888bb0b86 0x130c1e584308b87 0x18b606f862c8c67 0x18b4327ce111161))))))))) (q (q (q (q (q (q (q (q (w 0x170e2e18b631c62 0xb3c5378a25169d 0xac43b0830a8c5b 0x20c41f82d7144a) (w 0x1a360cb8dcf0242 0x1c613c824f00e1 0x1a3645280df0d19 0x172c68d87251161)) (q (w 0x22e4452868d1072 0x1a3606f834b1c62 0x1e0e49c8b67119d 0xb723cdc32711a1) (w 0x29bc3cd87a198fe 0xb3c3c186ff05ea 0x1d5c152478381be 0x33ca152c8a51176))) (q (q (w 0x346c45887578b06 0x22e445282a51072 0xd2c2e1868d0f06 0x23ba152c00901be) (w 0x207408380f7131e 0xb322e1c2cf0012 0x40c648834b16a6 0x36521a5c6ff059e)) (q (w 0x241a5468d8b02 0xecc315434b8b86 0xc0c0f681b70772 0x95413180f71b2e) (w 0x2b2417783170482 0xbec5a98303036e 0x3bc167837f0dfe 0x213a177c5c30696)))) (q (q (q (w 0x170e26d800915ba 0x1e823c1cad1109d 0x2b4441d479b859e 0x28940e38b808f43) (w 0xc0c0db87a10f36 0xb3c177834b0b86 0x38a411042ef854a 0x170e00f87748697)) (q (w 0x136c2c68e211161 0x2d8c45d80091172 0x1b32152c2ef054a 0x1c2a2c6c39f183a) (w 0x2445c867b0ec2 0x229400488b90df6 0x1e6e37d8da68d9b 0xa9617782a50d99))) (q (q (w 0x2362177c59711b1 0x1b362ec85d30b3e 0x185a3d0c1911b8d 0x1e447747a389aa) (w 0x1ec60cd839c8f57 0x20123dec75f0e21 0xb3417847c580f2 0xfc6dd47cb8206)) (q (w 0x6a3e9c6290c4a 0x1123eac5970b3e 0x167c1774045833e 0x1a541e4862685df) (w 0x174c2ec88d88fc3 0x165c3ea81928fcb 0x126c3bd834a8327 0x34cc6b082d5129e))))) (q (q (q (q (w 0x2d6c427434b83de 0x15ee1b2857a8937 0x35aa3fdc02b1389 0x2d8c493481f8776) (w 0x219657c83b4909b 0x219e2c585791319 0x24e2435c323174d 0x2b3c349487d8eb6)) (q (w 0x22de5c68408913f 0x342474cd111c4d 0x23ce26780a7051a 0x1aac47fc6970da1) (w 0x24ae5b8884e8d57 0x1b52499c4c90c2d 0xb7c1d34957898a 0x1ea47014979832e))) (q (q (w 0x6dc10e497b8762 0x24ec4964981836a 0x268e25884189327 0x2d124d3c0eb10a1) (w 0x1afc1c149ad8962 0x281e2dc893a9393 0x7aa2a5c54b19dd 0x79445441eb8756)) (q (w 0x282e2b081ac9153 0x391a50dc6a70da5 0x10b40904a1d810a 0x1ec477442d824a) (w 0xf440eb8628944f 0x21a404689b89453 0x2966358864a9373 0x1fca532c0df14e5)))) (q (q (q (w 0x299e00d8011002e 0x1db6120876d14b1 0x13e250dc4b91435 0x1a9c5dd4a5989b6) (w 0x2145134ab38d4a 0x2aee3538cf8944f 0x2b3e68182530c49 0x1b7c16582c918c1)) (q (w 0x1cf41b08afa95db 0x30ac12043618e82 0x2c2632e8cce95eb 0x3962591c6731205) (w 0x7dc2024b2b8f82 0x482599c64b0c92 0xd9c3a14b47832a 0x1ac63588db096bf))) (q (q (w 0x4e25b4c1bf05c9 0x15bc2784b718ada 0x19c10440db81b6 0x2e0601d8bb68adf) (w 0x2a7a5c3c5331a0d 0xb3c5ae4a9f8bb6 0x1f8633787e096bb 0x390a4ccc7591331)) (q (w 0x1bec2a54b978a62 0x28a63818a288a97 0x2d2a55dc6671575 0xc2114b4b8006) (w 0x1f261d687c88847 0x23ca4e5c75b1395 0xeb471148f38a9a 0x283e3788a0e9733)))))) (q (q (q (q (q (w 0x2aa1a5c6690695 0x1243e440ab87c6 0x1f2619f8e0887c7 0x3312055c3ad0155) (w 0x1bc41834ba783b6 0x130c25b80109757 0x2ec61dd8d668987 0xc9a5dbcdb30249)) (q (w 0x2f3e44282cf14de 0x22ea5efc07f0245 0x6c2b94bed934e 0xde62ec85d306f2) (w 0x15ce4518657125d 0x107620e846907b1 0x340a5f8c6f50601 0x2fd630e8b0904b6))) (q (q (w 0x1db63bd8a2d0ed9 0x145a1a1c34300dd 0x309c44446318c62 0x27c2607c1b70376) (w 0x6644f549f187b6 0x307e1928c28983b 0x17d254bc35d152d 0xadc0634bfb97f6)) (q (w 0x177e0e085de856f 0x279630e866113c9 0x107a61dc27f0481 0x7bc6e5441f8c3a) (w 0x18740e88a86988f 0xee41da88e098a7 0x138438d855e91c3 0xb24173471b8b82)))) (q (q (q (w 0x1a6c58c851698c3 0xeca58cc743128e 0xf4c22a80170036 0xebc28b4c7187ae) (w 0x31c428443ad875a 0x31fe54285f4875f 0xc3b5878701e1 0x1dbc08b8b8e81e3)) (q (w 0x3e4084880e8f0f 0x1eae04187aa9917 0xa8a611c7b91845 0x19b463742a3825a) (w 0x324624c840498df 0x145a5fac65d17e9 0x174c67e4c9d8dba 0x32f608582f4993f))) (q (q (w 0x1ace359837719fd 0xeda667c4b70c19 0x28bc1884ce588aa 0x23ce0d288f299df) (w 0x161e25685870bed 0x286a678c2930711 0xd946784a1b8cce 0x2ad62b88ab499f3)) (q (w 0x20ea67fc18310a1 0xa440644d078306 0xabe15782409a1f 0xe92688c0890861) (w 0x151c2124d1b8342 0x151c2834425997a 0x8bc3e34cbd879a 0x1f1e085850e845f))))) (q (q (q (q (w 0x226a54ec1811539 0x4543c34d1f8d5e 0x2fbc49a4787971e 0x2fbe2db8bfa971f) (w 0x24ec0ed8b57128d 0x2e625fdc5b7198a 0x13e28b8519009e 0x147228cc1050a11)) (q (w 0x24ec1f086dd0762 0x16bc2bb85f09733 0x35061e68e128aef 0x10e26a1c36b0e85) (w 0x151c6acc08d0cee 0x8c1e24d5f879a 0x380a6b0c419082a 0x35026c4cd610f9a))) (q (q (w 0x9c0e14d41820a 0x1b7428a86389b2b 0x232432a88c08a2b 0x24bc32a89029b2f) (w 0x22cc32a88aa9b4f 0x14662a385189b5b 0x33d2684c1091a11 0x1541834daf820a)) (q (w 0x326e1988c9a9b6f 0x2c7409480f90f89 0xe3e1c783b08f8b 0xe121d8c6d711c5) (w 0x33c078436586ca 0xf5c4d78aca819f 0x2b2e4bf812a935f 0x9026ddc5670b45)))) (q (q (q (w 0x1c8c6158649145a 0x118c3a586ed0e42 0x28b61ba875b0d4a 0x1f644854dbd8cba) (w 0x321c2b88581116a 0x1a1c3408bc71b87 0x212a6e4c8cb122e 0x321c19c88b506a2)) (q (w 0x1d643a78bc50622 0x1a1c43f86810d4a 0x248449a85d71252 0x36f448b88cb1b92) (w 0xd4649a892910fe 0x248a43fcab70609 0x76c3204dc9810a 0x1a0c320c3db1a5e))) (q (q (w 0x18e26e5c5d70d0a 0x14ac2904dcd8cae 0x1d643a64dd789ca 0x14dc6e58da89bb3) (w 0x1a0c32085269b97 0x370c2f846418d0a 0x1a1634386810312 0x1fbc42581971639)) (q (w 0x37dc16b8e2d1706 0x232c1ba899d060a 0x248432085ad0d0a 0x16045e346419b96) (w 0x248432085311216 0x245c49a83511b96 0x14dc2df892086a3 0xc0437b85ad0a46))))))) (q (q (q (q (q (q (w 0x1a1c52d8739171e 0x64455e46418d06 0x1a162768ca28323 0xd42343c6a716ed) (w 0x141a1a8c9170c82 0x1bfc386464198e2 0x2af663183b294b7 0x230a4f6c9ed09f5)) (q (w 0x378a33cc679184a 0x8c422184c50d6a 0x2b7e56f830696ef 0x1f746f4857d01e1) (w 0x141a612c0030ede 0x1a4a684c5091a12 0x11fc64e4dc388c2 0x19ec6594c9d98ee))) (q (q (w 0x372e0c5873a9967 0x14826eec5d304a1 0x17546674de987e2 0x17542998de8999f) (w 0x37c463183b69bd3 0x12dc1f88de912fa 0x239a25bc5d50a66 0x4405e83b30ab2)) (q (w 0x37a629980170036 0x149c29285690bc1 0xf3433b86268ad3 0x1abc1fe86489bdb) (w 0x15fc648874e8d5f 0xcdc1c54c918eb2 0x2f8c3d94dfd8532 0x182c1be4e0199c6)))) (q (q (q (w 0xc14181827f05aa 0x206404488aa8c17 0x15fc02e824a9c07 0x382e2cd85069c0b) (w 0xcf45b44e0d98e2 0x1bac37b8d2096d3 0x38760c68c509c27 0xbc431585711901)) (q (w 0x75c1eb89af167e 0xc6c1ab49af8e0a 0x387e14b8bd89903 0x337e382811119bd) (w 0x388e27682d701b9 0x38961da83b70a41 0x16243fa88330039 0x2312419c5710b02))) (q (q (w 0x25fc17a4e298012 0x38be16d83230672 0xc9a718cd7b1209 0xb3c37f8a6f10da) (w 0x2c5271cc6ff0c5a 0x38ee32985b7198a 0x242471d87531221 0x16ac18181db03ee)) (q (w 0xb3c52d8ac31c72 0x16ae7188d9d120e 0xc3252dc11b0c59 0x2d8c461430d8ec2) (w 0x296c7188911061a 0x1bfc43685ab19ba 0x16ae1988dd2861b 0x230a373c6e71221))))) (q (q (q (q (w 0x22b432f8c8d042a 0x2c8448386e7061a 0x2c8410a890694b7 0x3376373830d115a) (w 0x1c2c3758b1b0601 0x197c66e88c30ec2 0x1b9c52d8d930b6e 0x1222373cb21120e)) (q (w 0x3344488470b8ec2 0x19b43b14a5b9ba6 0x1c2e0cb870a8ec7 0xe94590c2d5087d) (w 0x2e9c1824cdd8602 0x32b44888375174f 0x1964436870b1086 0x36762dc86e71212))) (q (q (w 0x3674461833314b5 0x1fd252dc30d115a 0x1a2416b82b507fe 0x19ec436899b0602) (w 0x363c6f987f487ff 0xb5c16a82fd0ef6 0x2f0406242fd90da 0x21c1118de304ba)) (q (w 0x2a2c25284b11046 0xbf418181ed03ce 0x296c44a867b07fe 0x1a266e9891085fb) (w 0xbf2037c86d00de 0xccc0378189056a 0x296c44a830d115a 0x210c656891080df)))) (q (q (q (w 0x1bc461870b06ea 0x21b452d889507fe 0x32a460e8b0480df 0xc04181828503f2) (w 0x1d7c1f6870d0dd6 0x1d4c34442fd8a9e 0x2c5433c87110666 0x1c1c03788f512ba)) (q (w 0x1b9c17e8907115a 0x854488406f861a 0x1d843a983ed9186 0x241c4568d911912) (w 0x241418686e705fa 0xfb21ffc06f1b26 0xffc33d8cb3191a 0xbf4483806f1b26))) (q (q (w 0x1be373830d115a 0xe8217ec1951045 0x170449d430d85be 0x280c31343ed89c2) (w 0xbb417381bd0db6 0x11a46f043ff8666 0x20c47045c18886 0x9640f7821f137a)) (q (w 0x19ee136898c8cf3 0x1a260db81bb0c99 0x6b2373c87107ee 0x2af2385c5dd0bb6) (w 0x1f6c29d842f1c5a 0x1d7c693470d87ee 0x296e29b86148ef7 0x6ec0db801509a1)))))) (q (q (q (q (q (w 0x13842ab851689a3 0x2ce22f80b29517 0x1b9a55ec5ad0f11 0x32dc29246e78cc2) (w 0x2c5629884e50f12 0xccc3e14bc18fea 0xe4e07283928f87 0x307607284df09f5)) (q (w 0x3152646c6550831 0x101a62ac1bb036a 0x166c5854cb38922 0x1d863b08b6e9617) (w 0x17b265bca6909f5 0x175c52d4d278b7a 0x6d45194a5b8eba 0x167428441bb8376))) (q (q (w 0x17442ca86109467 0x163c5348adc9b1f 0x337e2ce8cde9b23 0x36762cd859508a9) (w 0x35ba546c5711519 0xed42924de18ae2 0x14dc71a4df3876e 0x111422584511c4a)) (q (w 0x32562978c949c63 0x17fa71ac7050a0d 0x145a2ffc6fd0a92 0x28ca71cc4e11b8a) (w 0x1c143e34a338a86 0x38ee0d28b488f8f 0x19224b5c1a512d5 0x1bb439087230eda)))) (q (q (q (w 0x1d6467e86a50cd2 0x8c41bb83568cd3 0x4242864357862e 0x3dc083880a8edb) (w 0x330e0858cc29c83 0x202a003c103000d 0x202a721c07f00e6 0xbaa722c0790106)) (q (w 0x6141c542eb947a 0x132c5dd4a3d853e 0xf842114e4f897e 0x27f431e820907d6) (w 0x23c449a88a30ae6 0x2f9451543eb925e 0x37b43f489031b4e 0x108e49781fb11e2))) (q (q (w 0x1fa638086911611 0xf8448185471a15 0x24bc2b989fd0c7a 0x23c449a88a30fd2) (w 0x9340de87330dae 0x1b6c21147e98e6e 0x6f439986d90dae 0x1fa439b8691049a)) (q (w 0x37e406f80e701c2 0x1f24488877f05b6 0x108e2c4833f1796 0x1fa42118701083d) (w 0x1a4406f80e701c2 0x1dfc39b8df9037a 0x1f2419f8bcb1222 0x1c3a070c2db0b12))))) (q (q (q (q (w 0x16142fb441f8c3e 0xff43434423895a 0x94c12f8b388e1f 0x19b44b447e98462) (w 0x125c06049698ebe 0x2ce60cd84978196 0xb7a5f2c6950c45 0x35e449c42ab8556)) (q (w 0x37b630d89029a17 0x244264ac4e51929 0xb541204d0b9a16 0x2a041764df9944a) (w 0x2eea540c3330efe 0x17542e88c711c16 0xc1a705c70109ca 0x2a940f782410642))) (q (q (w 0x201272dcc2b05ae 0x14b4272861b186a 0x36ae4888dab007a 0x249c094817d18a1) (w 0x335c2d68e0b00ae 0x201442885310f12 0x244401e80f9020a 0x14c470587889cbb)) (q (w 0x2af42f84e0b9222 0x142c2b8812302fa 0x397438084e50a62 0x2af670589271222) (w 0x149c24f85610cd5 0xa4425283db0d9e 0x228c105841b082e 0x2c5c690850b037a)))) (q (q (q (w 0x14c428686210776 0x3974481870109ca 0x2af403089111b56 0x21c6018830893f) (w 0x14c428683bb093e 0x3974481870109ca 0x382c49389111b56 0x31c224fcabd00c2)) (q (w 0x2dac29285610932 0x10424f8da70c43 0x2224298850d0a16 0x244438084e51a16) (w 0x188224fce5d1b56 0x1664008462189ca 0xff4572466b8b42 0x24ce2cd89329113))) (q (q (w 0x2af612782490715 0x17c23e2c7c50249 0x2c5e4938ae5950a 0x1932601cc471145) (w 0x159c09c4dab8c3a 0xf341144e5d82c2 0x1c042b9865b1206 0x12ca72fc8a303f6)) (q (w 0x398e2fb85f108fe 0x145a640cc811aed 0x1edc4c68b9107ce 0x24bc12484650afa) (w 0x1b840dc87310e66 0x23c449a82c70db6 0x330c64088048373 0x22ec16781c7039a)))))))) (q (q (q (q (q (q (q (w 0x266c60081b91aa2 0xd7409d837f037a 0xce41c5838704da 0x6e624f891d1222) (w 0x262a4cdc5891b8d 0x32060de80df05da 0x1f7c6e3c07b1009 0x2f62733c61b10ae)) (q (w 0x37bc2fb85b508ba 0x1ccc14f87170e6e 0x399c49385890716 0x228c47889350816) (w 0x11fc4c64e678672 0x161c2bb8def17c6 0x145a2bbc5890bee 0x117425a847d08fe))) (q (q (w 0x74c0308c8e896b 0x115c230841b03ae 0x30a43f384b5113e 0x29a45f187371176) (w 0x196c0de89350efe 0x20c414c82930522 0x2e0225ac8a3053e 0x2ac20b458784ba)) (q (w 0x161c0658061040e 0x16442be85090776 0x68c26a84b50ae2 0x32042bb89270a86) (w 0xa7c14982991062 0x240c32d838b0522 0xce40dc88a31cce 0x6f447889350276)))) (q (q (q (w 0x342c488849f123a 0x15c42ce8b168373 0xc8c5ab8386896b 0x65408284b502c2) (w 0x240c32d820703b6 0x228c03081bd0112 0x54406e4577810e 0x51c38082d31322)) (q (w 0x1cc40284e90aee 0x15de0198105010e 0x196c481861b1b8d 0x184451829f0416) (w 0xe1c1ae8ae28b0f 0x3fc45d83331502 0x12c463f40ff89d2 0x3fc2a189271323))) (q (q (w 0x83c03c8903100a 0x15dc4188587011a 0x26fa07fc1bd0066 0x4144c889270a86) (w 0x373a2bbc0ff1bda 0x360a4c8c1050332 0x240c4c88927150a 0x15dc40284b51a82)) (q (w 0xa5c11f82ec896b 0xe2c16482cb053a 0x73445d83331aa2 0x6f449a84b5003e) (w 0x21446858911093e 0x2d1c41841cd8372 0x214407f8105039a 0x2444685849f0372))))) (q (q (q (q (w 0x4142a18122839b 0x12d60828120847f 0x217c19b857519ed 0x300455c8ccd1a96) (w 0x249c5428831147a 0x23c449a8199032a 0x73445184b5123a 0x127c0dc885101fe)) (q (w 0xd4a07fcd0b1222 0x58418d825b135e 0x4140be837f02b2 0x62449340398072) (w 0xe601c859d0373 0x7360be823f0371 0x3cc23084670059 0x11ec3c687c10eea))) (q (q (w 0x2eec61487170282 0x1dfc39b873314d2 0x15c42d0859917c6 0xe0409d88f1126a) (w 0x244424f891d0416 0x6e2016c0ff037a 0x13a40168cf50a86 0x240c402865b019a)) (q (w 0x161c418808900e6 0x41401c81cd00c2 0x3fc6858911037a 0x604428402d9146) (w 0xb607f802d0073 0x3360ac8aaf02c1 0xe601c810503fd 0xe404381851061)))) (q (q (q (w 0xb648880ff005a 0x24442a181a50f89 0x20c201cc02d11a2 0x4840438a851b06) (w 0x4140cb8d811206 0xa2445d80e110a2 0x127c48e8039124e 0xb44688d0b1222)) (q (w 0xcac0c38bd48073 0x15c4135877f0be2 0x397c0b0820b040e 0x2144121825f04b6) (w 0xb6c070814703b2 0x3ce45181bd126a 0x3644a58b8310a1 0x20c403988051aee))) (q (q (w 0x4942a389031b06 0x234407988bb0e0a 0x1ac07840d980c2 0x2a1406c812081e7) (w 0x342c4888039005a 0x266a01cc49f123a 0xe449340d9831a 0xe401981208073)) (q (w 0x41407088508073 0x244424f891d1316 0xe649380391a16 0x65c4288a8518a1) (w 0x127c493803902fa 0x22ea01cc02d11a2 0x694488854319b6 0x38601688d10072)))))) (q (q (q (q (q (w 0x320207fc1a51bc9 0x3fc0828851067e 0xb4468803901c2 0xb1c71d402d9222) (w 0x2014428833f05ce 0x37c4c580f9020a 0x69409289110a86 0xe2a01cc9110a86)) (q (w 0x2442070c3390316 0xce451e40ff9bca 0x68c42888310283 0x228a0acc8a30332) (w 0x56407f41b98282 0x302a07fc03911a2 0xa4c1c283eb06ba 0xb1c36f82c90596))) (q (q (w 0x10c0dc88a90382 0x201442882ed05ce 0x3e40828c3f0666 0x234407f80df1316) (w 0x244447889350072 0x382c48e40399146 0x4140d740398072 0x5662e88d4e81ff)) (q (w 0x26ec32983bb07fd 0xfdc47341af8012 0x7361e7876c8373 0x142a0ffc10510a1) (w 0x414285423f8b32 0xc6e0828a328513 0xfae01e80d50769 0x4921ffc94303b1)))) (q (q (q (w 0x61469144678332 0x12d63ac8bea893f 0x15de2c088730bed 0x6c22c3c69912ad) (w 0x1af40a384790b36 0x145c31586230ce2 0x1b7430c86950e02 0x1b520d8c69b11c6)) (q (w 0x6c235ec6950ce2 0x110c4558b8b18e2 0x22b435288b3088e 0x1b520d8c6530012) (w 0x6c236fc4c90cda 0x1b5436f88b90cde 0x169a0d8c4c90da2 0x422d3c443089a))) (q (q (w 0x6b22acc55907e2 0x1b7e2b0849308d6 0x34a23b6c97f0a15 0x16540d6478d87a6) (w 0x111c2cf80a08f8b 0xa3e14780ae8143 0x6b23d1c1a30f45 0x6b2473c4bd0992)) (q (w 0x64c30848f18b3e 0x239a0c9cb111892 0x250e30886170ba2 0x64c4a185d111e1) (w 0x32320c9c19f1622 0x22ac5c5881900da 0x22cc25284cf09aa 0x14fc47188aa91e3))))) (q (q (q (q (w 0x22b463485ad0c2a 0x2b3c30c869b0012 0x22b438086d50d96 0x186644586570012) (w 0x28842b885430c2d 0x69447886190d22 0x222c32b8009115a 0x18663b188b91166)) (q (w 0x2df41ae8a050745 0x1b5436986910d36 0x23c630c82bf0e2a 0x18445685430251) (w 0x36b45c58c8d054a 0x23c425284cf1156 0x18643b188b91166 0x23c634d8c688c33))) (q (q (w 0x18663b281a50c31 0x24fa4a5c3e5082d 0x370c5a2495782da 0x129426a87f71032) (w 0x1a6c34f86cb0ee6 0xe824c5c691116a 0x195c4c58b7d06ba 0x17944d887651116)) (q (w 0xab435a498b86fe 0x22ac2678ce10d96 0xc8c1a086911316 0x20e4399872f1796) (w 0x250c58881930ae2 0xdfc38a89b10a6e 0x22bc3b285e50e72 0x1d8c45c88b30c32)))) (q (q (q (w 0x1b2e2008cd68327 0x28d24a1cd490c29 0x1b4c0d686ad0b0e 0x1c8c390843f171a) (w 0x2c841cf46ad90b2 0x65c5cf89788e47 0x262e37d8c6e92f3 0x22e24c8c1831071)) (q (w 0x16fc45d499b8ec2 0x281637d8af2935f 0xaae18582ab06e1 0x172c6348b2f0a2d) (w 0x216451688bb0617 0x22cc30e865309b6 0xdc64cd80090cae 0x28ce33784c5194d))) (q (q (w 0x17c2540c1870bed 0x25e468d8581068a 0x2bbc21f85ad1162 0xc0437882d50e9a) (w 0x22bc45d885906ea 0xdbc604437186e2 0x345c34a8a0a955f 0x4240ec86270a46)) (q (w 0x1c04298850d1a12 0xb6406e4a0b89ca 0x216c4bb87c485b3 0x14ac2728701091e) (w 0x1c0470681ac8f8b 0x36b4444815912ef 0x1f16272852b0f8a 0x354291856b0df1))))))) (q (q (w 0x142c310850c81ab 0x187438084e501aa 0x188634a822881ab 0x1c3c0d6888998e2) (w 0x7c4629883f01aa 0x36b432d861d1116 0x1c0432988591156 0xfdc36f842e959f)) (q (w 0x2db42474af397b6 0x6b42cc8839031a 0x129426984c51032 0x222c6af848f10b6) (w 0x123c57988b30cae 0x2b3e3298acf079a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,123707206115464),(4,66527433515093),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,139649050722388),(28,76775091337039435514454100),(34,9445746381769663594653),(35,1324083581899038729),(37,1148544913740734662),(38,8523210791),(39,2150187986168168849249794175631432),(55,16711843924),(56,2251617368972795316747496375877660),(64,10884056434532395089986),(74,50582702825532),(75,981897982156013608),(80,68009641239055373968752773),(83,123708548628649),(85,262470492369517729969126883367),(89,468425493705203782),(90,123708011462813),(94,1035947774888738918),(95,134152566628500),(102,544751652366511396798814388364),(103,3099179117818564100100),(104,123708548612265),(106,571994494808431418821982707844),(108,53331213131793),(109,117661972979867),(112,35737349365777),(116,9445804946159153053865),(119,12617949353),(120,3099179116718851145732),(121,207995991008910979545320988678),(125,6678478045741919027240),(127,1013428677710069917),(134,53332421566496),(135,990910679572783237),(150,106115691282594),(151,262466865186185465618499870747),(154,8080619758073603588243),(159,1153045214564786336),(160,35736879603729),(162,69827176546391),(163,98967322140813),(164,32040297616812779986280454),(166,47834259333127),(170,8523710524),(172,123709756735703),(175,7564052382712138514580),(177,149741855825782718108185127149784916967428),(180,1013420427815583879),(183,9445881505701604638784),(184,9371648620262064889941),(187,88517196365916),(200,436884902009708561),(201,574473699764948415595441807412),(213,15089819494550180372486),(214,981897982156111924),(215,4464503925738899415060),(216,5192928279289788487903876957790260),(217,1157543864443388040),(220,8523409190731657060548),(221,134155989524643),(225,1315075283132653572),(226,1099005867595243689),(230,9002984002601856082053),(236,810742502202318980),(238,134155586609321),(241,32038674249289998237229062),(242,238715522013962260),(245,262470492295739760873408970758),(248,8560329705974398263431),(252,1035923583082487942),(255,1144031413340717084),(256,69823350874141),(265,1153061709118496958),(266,69825498456117),(268,88519209394236),(274,8523206502904465752116),(276,134156258173124),(278,1148516872166883380),(279,1436706559140151340),(283,7121168344774156394517),(284,105565801316527),(285,36876259347866505580003372),(287,73752555643291296035217556),(288,102266259734690),(293,17114652838),(296,1153061709118423233),(300,15503532179),(311,1148524020469465248),(314,17114652711),(317,1148524020670759074),(321,127556503576740),(323,13825794191),(324,9003002018649834406045),(326,77379554463061318557016224),(327,131405465116806),(337,127006546428066),(338,761165517469425716),(341,9445602249538553487505),(343,837766849014022289),(347,515041393876433066745964642444),(354,16712007905),(358,851279847053607069),(364,945858736420978835),(366,869298644079460514),(367,869298643609600157),(373,3394583748519789887508),(375,9150598491985956544632),(376,103366241058964),(377,13154754729),(381,1556661),(382,954851642225360912),(389,8560329705968492011602),(390,77378373754328316653076637),(391,105015844151461),(392,140200551743650),(393,1153027620096721056),(397,123709353918621),(403,140199880655010),(410,140199679328418),(413,32039854985043498058162180),(417,1148545459671023752),(418,85771571437601),(419,490925348289396781),(421,1040449175089914018),(424,876630),(426,105565801316508),(427,1148522921024938140),(429,9187550532977523703905),(432,2576168108166656024956687278940204),(434,571992890830880815),(440,77378373709265926932037673),(444,9408852910117267865652),(449,1148548759816642722),(455,17282053276050488806731322601660006404),(457,14647097636781151133702),(460,16711868617),(468,80273342496835),(470,6308945987),(471,8117549295912521154708),(472,4538394495273078022217),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(480,9445746397716005118112),(481,1148539963723579554),(482,1459212463857246212),(492,954875284611965060),(497,342312608973602825),(500,4058752127208505663561),(501,7342610376390283010182),(502,572013783632502857),(503,12027736550504854511622),(506,65289669037080275546341511),(511,445709195115306919975552450692),(513,1035945575865450695),(514,963883583378350214),(515,1035941177416278150),(516,1035945575865442438),(518,981897982155915292),(520,59379802447925),(526,954878033323925636),(527,1121530462130970789),(528,69825297244231),(529,53331481927712),(530,9002970485204964573365),(532,468430992672546863),(533,12752142375),(534,110514140348564),(543,106115355779234),(544,15053020595190753755202),(546,923326993851793540),(548,69824827506767),(549,932334193106534532),(551,6107603004),(552,986377388634980484),(553,1148524019999588512),(554,119860593524899),(561,1148544911525945506),(563,123709554925716),(571,1067447680156934276),(580,1153027618351874205),(582,38387453479846891496267846),(583,120960709206217),(587,7637744768020833730696),(589,9150287691928849522753),(591,35738288988177),(602,9408884439714115485872),(603,8560302678328783478946),(609,1013429776953188485),(616,1044962121505898659),(631,986386185466314899),(632,981902380739747986),(634,1121517267924459668),(644,990910679573102740),(648,9261364524272049627284),(650,4058752127208572772435),(652,990909029500354717),(653,423388948615282714),(666,1121530463204942039),(668,572010485164728400),(674,77076142299432356880294033),(677,140754200305865),(684,8043748802220925706402),(685,67623992074276),(686,123709488177287),(690,139654822863034),(692,9371954914522669105350),(695,3837251556495415623687),(697,9371981909726180876393),(699,53332018831392),(701,572024227247915055),(703,17114652870),(707,9445777913566272553133),(710,633896635297630512164878934138),(713,2150173130585465956269840052797468),(722,123160135106716),(723,123160135065756),(725,572010483352510493),(736,628944875140655633598753669294),(737,1824030971037630470),(751,727940178934488086356751859717),(764,8302030241949530955840),(766,123705862881296),(767,75263897394257518854242500),(768,35738289143825),(769,118761551569053),(773,1144011623473922210),(780,574473699764948415592690016308),(781,14295834771),(784,134155922415812),(787,129757942939812),(790,139654352773268),(792,4095650118955552137298),(793,68010047270111171421732997),(794,14905446628856040955950),(800,73752592545788292178264270),(801,9445795942258902958247),(802,7859258839086304477311),(807,8264952044637557104692),(818,140204444541154),(820,9408879932815751585954),(821,995412629462950021),(825,2040009),(828,1044962118485704866),(829,2150158270771006118244577152737324),(831,92919471251589),(834,69521536635570077278822537),(835,127558852665542),(836,127558852591779),(837,1148544912062988454),(838,572010484829167648),(839,436895897461628957),(841,200118431744044),(848,1648378493358686254),(849,1648386740299874350),(853,9445881498007372169389),(854,5192928283823518579398113192476724),(855,9408884439714182652111),(856,140203303690415),(857,9445881507353221144751),(858,1144045712428351662),(862,1153035867574894761),(868,10939777126),(869,1040450275608535175),(870,77078171598925696362324088),(879,1004424226965717044),(883,127007083225174),(900,591805464962424588981860171977),(901,9408843898519966613556),(902,574474001627545014367587459234),(903,127558852731087),(909,572007736318550042),(910,69825297096763),(911,9408965508355497230498),(913,9445602264933595504802),(914,53332622876701),(915,139654822838458),(917,756690503667785768),(922,3209967671400791711748),(925,2398315442904628437009),(939,53332153114653),(944,2040001),(945,16711950529),(947,118757994406023),(948,12148088967),(949,1751936540138848260),(950,604181238061297200772896161820),(951,1787965337157812228),(952,1121526065158439108),(953,1751958533056086060),(954,1823994134176776196),(955,1842008532686258180),(956,945855437886095507),(957,1121530463137833176),(958,224307687555116),(959,50581561843748),(960,77076068471913219095765140),(961,9150287688078344232980),(962,9002875898616465293460),(963,14647138180724012105732),(964,14899929301),(965,123708548391060),(966,1013428677710028948),(967,2056382),(968,106113677393948),(969,3318043),(970,1013416031178473632),(971,123705863176220),(972,1008892638194090080),(973,17181909161),(974,3219749),(975,3252517),(976,436899746289295377),(977,1153045214430691473),(978,3350821),(980,3252519),(981,1116985626119446648),(982,3350823),(983,1769972931565568044),(984,7121298999746992775313),(985,1783483730447679532),(986,14352044320389790793794),(987,1819512527466643500),(988,1842030525603495980),(990,136904768757976),(991,14499618272979467206722),(992,14942340130748496445506),(993,572010484694786101),(994,68010010412640270981865524),(995,990909030104334517),(996,5704687645),(997,815247201072857245),(998,3252549),(999,3318085),(1001,73753035303672658330419349),(1002,1013431426018943123),(1004,120960709206197),(1005,127008023060627),(1006,14610298737421724516418),(1007,123709353959560),(1008,13758963876),(1010,9408956494009484279928),(1011,3318097),(1012,9445877007603427811493),(1013,127008694149255),(1015,80273342496875),(1016,756685010740740136),(1017,900800198816596040),(1018,954843394345042004),(1020,864771401797632064),(1021,3136216737647807332357),(1026,1143994578694602878),(1029,963850593599782998),(1030,1035908187637710950),(1031,1008886589873487968),(1033,1148541614803321039),(1034,657604719426961424),(1038,12148088980),(1039,108308405592124),(1046,12885778485),(1049,532373460936253588940776022109),(1054,140203236450505),(1055,810728206269186100),(1062,1144037457097580609),(1065,1013430876733325513),(1067,15101141125),(1069,118211795869897),(1071,4362461201),(1072,7969952814319322701874),(1073,12148088979),(1074,896314193254432900),(1075,262471398990104467996261335084),(1077,869291495843684413),(1079,9408879921819226218658),(1081,5704917069),(1083,123314344747336099095494722),(1085,118761685516423),(1086,1157561456629104760),(1087,1035941177416278206),(1088,8560257638483816398993),(1089,1035937876733272169),(1091,9408852909568585629841),(1092,9003051559345247076557),(1096,2150098844208105591415719610859524),(1103,4021867631414518071340),(1108,2150098844208105591414070947512326),(1115,5192928278081047176273927941259398),(1119,972894631460675720),(1126,8560302678878136615108),(1129,981901280825409620),(1130,2990417),(1132,1117012568181407864),(1134,1013428676904157317),(1136,70126220694607953212260484),(1137,4058752127208774099017),(1138,1153052362061652173),(1139,1013429776953016372),(1140,32038932580268223836233732),(1141,40545916528959928319303275651009159238),(1143,1116972980930379896),(1144,16040058974),(1145,1153045213155434665),(1151,1153052360450637997),(1158,7248289851),(1164,1482918),(1169,118761551102085),(1173,9150287688078209990709),(1177,9445746394417000456352),(1179,76774095338956944619143184),(1181,463922444504809545),(1182,463924093772251215),(1183,8523595838),(1184,51682885672982),(1185,633902377437149884405962490016),(1186,9445746397716005167305),(1187,69825297276990),(1188,108313439240333),(1189,3837386678229943779335),(1190,9408812373322977894598),(1191,1071984270166614182),(1192,1153061708313116883),(1193,66498963579883003948712076),(1194,51682885394454),(1195,69823149383703),(1196,8523579452),(1197,123709488226505),(1198,119305065365576),(1199,119305065463880),(1200,977380080823631924),(1201,1013430876733325493),(1202,274854729019115366590001463342),(1203,977373484559269928),(1204,16711950549),(1205,9408852909568586088641),(1206,119303454752840),(1207,119303454769224),(1208,9003074081740625051817),(1209,127008023134409),(1210,7933005284632488460420),(1211,557138912105542943020330418228),(1212,9445881489758954471581),(1213,1182081070102560498963226379280519164936388631),(1214,999917878962102407),(1215,81919253839900),(1216,127555161366691),(1217,8117540287063462060180),(1218,1153045214430568608),(1219,959359089606295592),(1220,756686656652083240),(1221,17114800344),(1222,262470492037476332793191841836),(1223,11946762375),(1224,810733701343641633),(1225,74961886858864553395634249),(1226,1458239),(1227,1035941177416278159),(1228,140202833797265),(1229,106114952658996),(1230,17114341554),(1231,105007722922016),(1232,134153036538004),(1233,3837359656632313847816),(1234,54432000286740),(1235,9371648620261259255829),(1236,119305065381960),(1237,12752117929),(1238,3837359656632179826705),(1239,1144013267908943924),(1240,810736450055700532),(1241,954851638131720256),(1242,963858837386477632),(1243,88521222914112),(1244,127554691555400),(1245,47834460618772),(1246,127554691563655),(1247,1013428673951465608),(1248,69825498669118),(1249,1728678),(1250,382843355748802580),(1251,1144045712428294318),(1252,1148546011037573282),(1253,140200685936800),(1254,7010564445921127768072),(1255,163),(1256,67076719288349),(1257,67076719345693),(1258,7969952819276588228756),(1259,972894631594893460),(1260,972888031169249425),(1261,1099005867595538637),(1262,1071984268421759057),(1263,16712007896),(1264,869298093920936096),(1265,17114341542),(1266,127007888842916),(1267,9003029041897000100018),(1268,8560262140434176311432),(1269,954862087519248519),(1270,414377898989232148),(1271,572010484829143110),(1272,109407917236306),(1273,53332622934081),(1274,436884902143926289),(1275,69823350833184),(1276,3837386691974174941191),(1277,12818833505),(1278,2150190453584585897409895756611588),(1279,9002970490152766119957),(1280,8523595841),(1281,130300315705397),(1282,17181909223),(1283,463924093772251209),(1284,572010484829167686),(1285,574469165850416513766158303284),(1286,1044962122311188615),(1287,16845365342),(1288,1126034062429536443),(1289,1099002568590942395),(1290,53330676531248),(1291,9408911464061128679632),(1292,436900846605959197),(1293,1153048512093036720),(1294,110511657296005),(1295,14966317121),(1296,8523710556),(1297,604184865207614306663943946248),(1298,12953469100),(1299,1117003218305491064),(1300,1044959371854258309),(1301,463918595878494230),(1302,1148545463832027298),(1303,1153052362061512877),(1304,554003234286264358),(1305,140751247319216),(1306,1148555905367113890),(1307,35737685065760),(1308,114905475416096),(1309,15905800284),(1310,35738154770449),(1311,121501739794500),(1312,127556503052325),(1313,1153027620096827559),(1314,14905446626656480772140),(1315,140754200363189),(1316,69825498677280),(1317,16845873244),(1318,67076383940677),(1319,4686017986908497043529),(1320,32947139699609123953328172),(1321,9002984002601855647813),(1322,81919790981188),(1323,134153036538020),(1324,50583374045252),(1325,9408852905719489896608),(1326,134153036538029),(1327,9445804952208077619345),(1328,67623992074260),(1329,59379802611732),(1330,108311895253074),(1331,981897982156275784),(1332,6174695484),(1333,50583239688252),(1334,382843355278901268),(1335,1098977826827509908),(1336,71333560125763489279221905),(1337,108307600261140),(1338,69825297104947),(1339,436895898602676292),(1340,3959857188),(1341,53332622876704),(1342,122602056810528),(1343,9445804950007846592688),(1344,53332488618001),(1345,69823350931488),(1346,139652338819167),(1347,1044959372659425413),(1348,62870636653085369849487502),(1349,51133398310982),(1350,14831550515),(1351,50581561843732),(1352,98410317651988),(1353,572024229798355023),(1354,69825498357789),(1355,516147),(1356,7674624745369370738828),(1357,2251609936497483573855380341899308),(1358,35737685065757),(1359,140202431144134),(1360,8523620414),(1361,8523620417),(1362,1126034062429560979),(1363,436896998315434013),(1364,16712007895),(1365,12148048020),(1366,436895897998327825),(1367,12953542822),(1368,382841706011574301),(1369,1076487319165960318),(1370,121502545199133),(1371,1035941177416278183),(1372,53332488675393),(1373,127008761307337),(1374,59927746158624),(1375,864776894657568821),(1376,67626274054214),(1377,136904768684213),(1378,53332153114656),(1379,53332153114689),(1380,73751559406503730701631636),(1381,7969714090555333836828),(1382,69827176357953),(1383,534855084593212254935258505268),(1384,47834460299284),(1385,47834460495901),(1386,1153052362061488304),(1387,1013427027099844741),(1388,4058752127208035762198),(1389,69825498619933),(1390,46734747344916),(1391,1144019870415167654),(1392,66497856833787026402869393),(1393,16443228326),(1394,1144031959606591520),(1395,468400752277233669),(1396,1013430327178879174),(1397,118761685827731),(1398,17614380569785721819540063253036343300),(1399,1148555359034204353),(1400,7181320242),(1402,8560329705972452130978),(1403,954875284611965065),(1404,13356122247),(1405,314470321470415540720478142508),(1406,468430991665971238),(1407,130857454854310),(1408,8486475169637500076200),(1409,1035943924047560838),(1410,118758464290951),(1411,67075914219597),(1412,134156258173092),(1413,77379554463064067738771616),(1414,9445746394416664543327),(1415,9445746397715736682656),(1416,9445746394417134690464),(1417,77379554476576516559077533),(1418,1035946126091026566),(1420,69823804758733514997424190),(1421,12818833502),(1422,14496825477),(1423,16711999704),(1425,139654687866952),(1426,127006345150639),(1427,463922444504735766),(1428,35738154827823),(1429,2576128490155799620174094575067180),(1430,140200686010534),(1432,1035937873579024425),(1433,71939646596776410226475208),(1434,123709487841416),(1435,8523538494),(1436,62569032400989367489888392),(1437,972894631594852533),(1438,124807187701924),(1439,124806717800596),(1440,118211795779765),(1441,15503769766),(1443,86321596080264),(1444,118759202488455),(1445,1918587496001439842308),(1446,4058752127208035786790),(1447,1144048458657079444),(1448,864795044049420444),(1449,1482927),(1450,1148541614534877394),(1452,9003029036947452944562),(1453,69824693149725),(1454,1482885),(1455,69826371108929),(1456,8301827554674377588872),(1457,8523538497),(1458,1098994319703179412),(1459,17114341557),(1460,29140413947945),(1461,8523395679932774629508),(1463,2097401),(1464,122608030015634),(1465,103915929854108),(1466,1153061708312854707),(1467,76775349870719781553152165),(1468,140750441799840),(1469,73752444949314401467441285),(1470,8523726910),(1471,9445881505702812680354),(1473,6510329885),(1474,959359089606967336),(1475,1040455223679312073),(1476,2040024),(1477,8486403092793753395252),(1478,9445881511201511907504),(1479,17046528094),(1480,14942340133497879494722),(1481,98966516015165),(1482,950352440980553860),(1483,118211795378312),(1484,88859885128365020432375848),(1485,118211594494087),(1486,17114652841),(1488,831924723608170158329017245737),(1489,752158315597078564),(1490,752191854459879465),(1491,7010231179002033922121),(1492,53332488708128),(1493,16845881510),(1494,9150454357554480742416),(1495,47834460635158),(1496,123708548628549),(1497,572010485097603104),(1498,53332421550112),(1499,9150557926050917040248),(1500,981897982156210240),(1501,1144034165945630846),(1502,53199119357155448965939336),(1503,8523595835),(1504,69521167628593071469396052),(1505,53332018855968),(1506,876604),(1507,876636),(1508,6174507067),(1510,69827176046639),(1511,9408956504452025712760),(1512,69825296998447),(1513,1098981675319459988),(1514,32038895664264827462058000),(1515,262472305868950137102397882384),(1516,262470492148165809933201719312),(1518,468430990793400358),(1519,972865490375549061),(1520,6174416941),(1521,6174548027),(1522,1099005867595505860),(1523,3837386691975651647561),(1524,3837386691975785865248),(1526,9371756723147742289941),(1527,572010484829118496),(1528,1859774),(1529,1153061707843354814),(1530,9003074084488598683816),(1531,1148544913740849353),(1532,8560194582591139094664),(1533,4685941425714831745097),(1534,69823350923296),(1535,108312969494662),(1536,4362559520),(1537,5152306513329557679076586990583848),(1538,1148555359436914878),(1539,14966317118),(1540,12752216230),(1542,9445746396616225054880),(1543,127558852305022),(1544,9445804952206936744081),(1545,1144020420103487504),(1546,1148541614467727558),(1547,752158319288533062),(1548,69826370871355),(1549,604182447060917304153515196564),(1550,50583239565331),(1551,122105418783588687511167017),(1552,32947139699609123953328189),(1553,33551602663459632861003820),(1554,262471398731841019023376564228),(1555,1148545463832297638),(1556,14905446628855839596585),(1557,127558852821167),(1558,981902380337037398),(1559,1148544913472413897),(1560,1148548762098712766),(1561,972894630990749843),(1562,972895731106521223),(1563,752158315127275528),(1564,50583642480708),(1565,860289795288826018),(1566,117110941851805),(1567,292763115857453076),(1568,116004651442244),(1569,113261375807631),(1570,1117012568382709880),(1571,70126220951341722898866310),(1572,9445746397714998100125),(1573,122408425186410819356295234),(1574,67076383842349),(1575,9408965499558397796542),(1576,53332622442525),(1577,1044962121438535813),(1578,14295834787),(1579,1040450275608510599),(1580,1153027620096704657),(1581,7674633752568625479820),(1582,70125667467949770584162437),(1583,1040453574210543817),(1584,32989308690452),(1585,8560262142083443769477),(1586,126457998540934),(1587,591805464962424588981524570308),(1588,8523726942),(1589,66498484090639526938181777),(1590,1153061709118161071),(1592,119861063303365),(1593,4021732521227411881988),(1594,269898736994379865885369737277),(1595,468430992672694351),(1596,1765480330611507246),(1597,2398355985747239239697),(1598,53331683303456),(1601,1148538315999994054),(1602,631416522428763731119649030182),(1603,67077457584181),(1604,140754200461527),(1605,1008923424519667808),(1608,631421359645220200265587081350),(1609,1035950524204638342),(1610,1121514519011033236),(1611,7416347802642181816360),(1612,122601385640006),(1613,35738289086493),(1614,3837386685927398170694),(1615,9445881521098727366875),(1616,1035941177416278153),(1617,69521536635570077950345353),(1618,127557107744932),(1620,118759202390151),(1621,756690505815531560),(1622,8523620381),(1623,131404995559591),(1624,118761685827750),(1625,1035942826683719814),(1626,7785431311700773118084),(1627,50583239622676),(1628,117112082866324),(1629,1153045214430568605),(1630,1098999269653364937),(1631,62870636653085369849487496),(1632,53332488675408),(1633,117110606307506),(1634,3837386689776091471910),(1635,4021858607171692167176),(1636,1099005867595309229),(1637,756691059061342248),(1638,53332153073729),(1639,77379554481080116186833097),(1640,2089209),(1641,87971467501701),(1642,136905037242564),(1643,118761685950662),(1644,120960574890165),(1646,1153027620230938784),(1647,1013428127954018461),(1648,9445795942809799827632),(1649,50581897322528),(1650,65894242622850078675615876),(1651,1126036811544150194),(1652,6510256195),(1653,123708548391072),(1654,1153061707843354835),(1655,77380661366798127675728034),(1656,292768063793995808),(1657,53332488675357),(1658,990910679573217428),(1660,571992889958408224),(1661,9408884439714182586569),(1662,1153061709118496990),(1663,1144000075715584033),(1664,1153061707440578750),(1665,73753182904654541010337960),(1666,972891882211819653),(1667,864776896872185889),(1668,604184864986343509705763487912),(1670,17614238560735380151424584671998345233),(1671,7674566190327676338225),(1672,7969930299079227113617),(1673,8117540273316546453637),(1674,119859586490514),(1675,118761685926095),(1676,123709555220628),(1677,1153027620231053457),(1678,136904097587413),(1679,9408915951713541472296),(1680,9002984002601856114836),(1682,1076417492459208774),(1683,53332488618063),(1685,999917878962151559),(1686,604184865207686419244234604676),(1687,122060287959206),(1688,292763116192899092),(1689,15503605929),(1690,70125667499474967975755911),(1691,118760745992327),(1692,8781713156154913759408),(1693,77380661308244735987212496),(1694,9003002018649833898131),(1695,1013428677844263047),(1697,69826371108911),(1698,2040033),(1699,117110136520868),(1701,53332622811168),(1702,9445746397715736690881),(1703,122060489294039),(1704,35737685082148),(1705,1008928926910300366),(1706,1121517267924459677),(1707,7563957791726800871560),(1708,972891882211803305),(1709,436884902144081949),(1710,1360019),(1712,97926828689898649003040838),(1713,53330676531260),(1714,11946737727),(1715,123708548628676),(1716,17614238560735380151456110419145769004),(1717,53332018757692),(1718,14497128581),(1719,990910679573217476),(1720,118761685328007),(1721,8560302678878136598664),(1722,1144037465621381325),(1724,2040021),(1725,2040023),(1726,414377899861377029),(1727,67076383744045),(1728,959377232891216020),(1729,53332622778385),(1730,74961665921338909939368081),(1731,123709958054086),(1732,144297005506052078873730826370291860029506),(1733,50581092057133),(1734,119311306784854),(1735,77379554476576516559511712),(1736,46733270949908),(1737,136903760986196),(1738,1315075283132653589),(1739,8486403099393105141824),(1740,2150098845719447346883892655210500),(1741,35738288914461),(1742,1013431426489106595),(1743,7248502869),(1744,9445746396616023679136),(1745,4362584093),(1746,69521536667095274670841990),(1747,9371981927318366920809),(1748,140202833797318),(1749,127558852591782),(1750,8486403092796035375156),(1751,990910679573217437),(1752,130857454854319),(1753,1116979029250982008),(1754,4021858626415561875526),(1755,104465551138951),(1756,1153061705090981983),(1757,1008927826794610843),(1758,140203236270242),(1759,69826371133527),(1760,53332153114644),(1761,200118431686700),(1762,7248535643),(1764,118761551634565),(1765,292763115588919313),(1766,4464607518428148318249),(1768,1144037465621504206),(1769,69825498456124),(1770,1153045214564909201),(1771,1013431976379195590),(1772,1148555359034261694),(1773,144294679032498808326202026140991415001134),(1774,9445881521098324664513),(1775,15973802153),(1776,972894631594852445),(1777,1071984268623061157),(1778,123709353623700),(1779,1062977068563013765),(1780,557138912068617926376649146470),(1781,1008926177124515936),(1783,53332622712861),(1784,122060287959187),(1785,7969961802832651796612),(1786,9445746396616157954241),(1787,1728702),(1788,106114550431906),(1789,572004986935435337),(1790,35737148137504),(1791,968384431541878929),(1792,14610298738520363483168),(1793,810723254305456144),(1794,17114652807),(1795,414377898989232157),(1796,46733271146525),(1799,7969948315127138263200),(1800,53332622876737),(1801,972894631259168916),(1802,120960574890117),(1803,7248240693),(1804,14647012043646870560774),(1805,436895898468458528),(1806,53332622417937),(1807,17614096561584327188257083269163917359),(1808,53332018872340),(1809,118207835963539),(1810,67103352950414751847989380),(1811,1783483730917580844),(1812,7896071221203576725568),(1813,32040297801484556246286402),(1814,972895731106242695),(1815,9002826357364987797565),(1816,549710363182915807476980899935),(1817,71335183601388607151308932),(1818,8117540287063797563573),(1819,105007723020320),(1820,59379735519302),(1822,314473646016356425058098823212),(1823,436895898468065297),(1824,963869836059918422),(1825,963850594338021462),(1826,963863238788849750),(1827,87971467427973),(1828,569517707998579937309007020180),(1829,140202833797333),(1830,69823350874160),(1831,9371959419221404950654),(1832,468426593351049284),(1833,69521204589670402503540870),(1834,8523726913),(1835,65289336793000772864376966),(1836,14905541226988472623148),(1837,4949482417293040970318124036669587),(1838,465521675725580317569332691084),(1840,67076048461901),(1841,101553347930352102320373776),(1842,292768064666411025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2614020 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18740f88c530449 0x22ac32d888b0ca6 0x896567852d1b5a 0x22c2567c5d112ed) (w 0x352112c2250f8a 0x396c41f47c5801a 0x19740e281f118a6 0x71642c861d0e02)) (q (w 0x3e406a8c710a19 0x35638084e50a62 0x31c406a8c5708a1 0x356272885907ae) (w 0x1c0411486971415 0x14c406a41f18cba 0x197438781c503e2 0x716385852281ab))) (q (q (w 0xa3a0f8c0d91031 0x133c6d6428f8946 0x22bc00488ac8947 0x2292385c5370a86) (w 0x6342fb4a0b8312 0x15c425284d31032 0x2bce2b88a38831b 0x36b432d8b9d1115)) (q (w 0x14ec2914b179156 0x28b455c88a49643 0x22c4329857110b2 0x222c0468342965f) (w 0x22bc59788b30cae 0x1b7c42c8b171642 0x96447043438ca6 0x196c0ca888b0cfe)))) (q (q (q (w 0x22ac26b8dad0802 0x14e44578b210a52 0x129442c83431176 0x22c432986df0ae2) (w 0x3814202434388d6 0x23866d6867f8afe 0x169422685630685 0x133c1a1c46b0b46)) (q (w 0x22ec5c989588b47 0x222c47386690b2e 0x21642d188ab0cb6 0xd0c25186df0ae2) (w 0xc5c17983588b47 0xafc1d38e0f074a 0x239c2cb88a51116 0x181c23588ab0cb6))) (q (q (w 0x168c1a186090c0a 0x148a1a1c343099e 0x239a2b1c8e70ac6 0x181e1a185a38b2a) (w 0x11ac0d684951bbd 0x36b4455865b1116 0x238429c88ba8cd3 0x15c42528669089a)) (q (w 0x89445786071162 0x63445845398686 0x166441c85390c0e 0x12e40d6418d8686) (w 0x6362358539031a 0x14021a1ccc11161 0x25e229cc0df077a 0x16fc45d85998eb6))))) (q (q (q (q (w 0x264450582c310b2 0x15c425285f70bda 0x181c0c388188c0f 0x181e2b884a50bee) (w 0x22c436f86050ac5 0x25444a645638c0e 0x12942d183428c0b 0x22bc00488ad0ae2)) (q (w 0x22c20c6c18d0ac6 0xd0e0c688b91a8a 0x125624a84910c09 0x22940c48af30685) (w 0x6360c683431336 0x8a21a1c5bf0be5 0x1f346b045638d2e 0x17ce28c88388b47))) (q (q (w 0x18160048da9115d 0x1892303c5bf16bd 0x16fc50c4669974a 0x2386014833a8dbf) (w 0x14a24a6c4f909f6 0x156429349518dee 0x282e0428cb49323 0x29da579c4431ae9)) (q (w 0x19743874a77877a 0x1cf424384148e1f 0x17b258bc5bb094e 0x31a2597c5bb094e) (w 0x2564184872f00e2 0x3602038c715127e 0x18425a2c8ad12fe 0x86a5abc615031a)))) (q (q (q (w 0x2c6c45d4b5f8396 0x16bc4a64b6d860a 0x1d9452f45af89b6 0x14b461a494d8586) (w 0x2dea52fc8ab09ca 0x17545674b7b8212 0x2b3e29884e50f12 0x20fa540c4b11501)) (q (w 0xb5c5804b818c36 0x2340428973107e 0x14c427288ab14be 0x26744f988a4973b) (w 0xff42d685610bc2 0x2c543c482d715d6 0x102c2f285310ae2 0xf6c20b49f3973a))) (q (q (w 0x27cc28483bb0a4a 0x14c4272883f01f2 0x8965ce822500c2 0x27ce298805719ad) (w 0x61c29185ad0be9 0x89403f88190962 0x14c42728b9d13e6 0x1fc56788b080ff)) (q (w 0x32542b08c7080ff 0x15c41f80f909ea 0x34745bd85251a2e 0x139403f88b90dfa) (w 0x7c44d8407f8a62 0x26320f8c8a50342 0x2ad44bf42258b66 0x1c04638850d0a0e)))))) (q (q (q (q (q (w 0x2d544588d1709e6 0x14c429185db0b5a 0x4144df49f389ca 0xed40f88a5e937f) (w 0x49c094810912fe 0x1fc2798859172e 0x1fe27285310a4a 0x1fc0f8ca1f1175)) (q (w 0x24ca03fc9f30f12 0xb7c1ce49f38eca 0x2ad63ad8bf294bf 0x1d42567c4a718f9) (w 0x3634285451f8a3e 0x3408080a0973b 0x11cc1ec40a18332 0x2eac3a8403b8076))) (q (q (w 0x2e7e23e8c9c88e7 0x2e9618b82551875 0x345c29284271941 0x2eae4f5878a884f) (w 0x2f2e2028499189d 0x2f6e1b1835f0ee5 0xbd21fdc3fb1419 0x35c17d82cf062e)) (q (w 0xc8417d4beb8e06 0xb3c30e8beb0df2 0xce44214beb8e06 0x33241204bf39186) (w 0x64381861d03ea 0xbe200cc91917d6 0x1c0c0e9862504c6 0x9042788b5897d7)))) (q (q (q (w 0x1f4c34b844d05f2 0x75c5148625080a 0x240a278c7030016 0x1c925acc8a30cb6) (w 0x36fc4074c0b8b96 0x7dc27883b4986b 0x192c3248db1036e 0x13c600c82cf0c3a)) (q (w 0xfec1d94c3b8d4a 0x2fac314803f0fa6 0x1c0c167861d03a6 0x2be4326403f8032) (w 0x2fae167861d03ee 0x202c40287150289 0x13c434d801917d6 0x13420a2cb5d1876))) (q (q (w 0x1c0c66444d198aa 0x31c45f2801689e3 0xc1c19086f909ce 0x1c0c1678647080a) (w 0x187461584f10482 0xc86353814509a2 0x10163148a870765 0x13cc0168bff0c89)) (q (w 0x10140eb83b70d4a 0x64190864d03ee 0x134430e8703059e 0x75c2024321828a) (w 0x192c32481f7076a 0x134400c87030c3a 0x14fc61a4645828a 0x202c31186bb085e))))) (q (q (q (q (w 0xf344f2802d076a 0xc8435283fb1452 0x13cc26886450d36 0x64381861d028a) (w 0x10145ff8b40828b 0x1c0c30e81450032 0x92c2b287d88643 0x1be419081b7047a)) (q (w 0x1874167814509ca 0x1004506423d8e06 0xf5435380108643 0x16b471844058766) (w 0x1be455987130e7a 0x18a40eb8445076e 0xfc12089e7080a 0x192434481f50d36))) (q (q (w 0x6438182cf0c9a 0x18740a28321047a 0x444f38af4880b 0xed40eb862907aa) (w 0x6438182cf007e 0xff430e8321047a 0x34b200cc145080a 0x6400781b50376)) (q (w 0xc8411e840507ee 0x1974381861d028a 0x4b416e8a5c8033 0xcd45a7403f8e06) (w 0x32da0a2c2cf14de 0x1d1c18341bb8672 0x614413423d8ca2 0x13466388622880b)))) (q (q (q (w 0x22ba2b2c70b1171 0x191645688b90012 0x11e2268c70109a1 0x15e428d4147828e) (w 0x155c4b2447989ba 0x1d0439f82710916 0x321c2328bc5070a 0x146e19989590e2a)) (q (w 0x191e07c81090895 0x19462ca859b012d 0x3722187c2d5061d 0xf342b146898a8e) (w 0x199c21a45638e02 0x2632353c3b50766 0xe1c39b826d08ba 0x1c2e6718be30716))) (q (q (w 0x1b223a0c667181d 0x67444347d98caa 0x33f413f8a3493cb 0x15d46b4427f896a) (w 0x28366a585f10bea 0x263e4c78d331ca5 0x1c4c36b8d250ea1 0xe1412487309453)) (q (w 0x11746da4a5d866e 0x31a2543c0b31442 0x2bd649f8ab384f2 0xfaa359c75d0d65) (w 0xdcc4d543eb836a 0x23ce3b288f29357 0x296a5f2c7011979 0x1c846ee4a5b834a))))))) (q (q (q (q (q (q (w 0x303e2998cce97d7 0x6e2343c65d0d0d 0x177424a41b98a66 0x26fe2a189be892b) (w 0x159201fc373007d 0x1c1421245659a8a 0x308e3418c22884b 0x37a25e7c703179d)) (q (w 0x11c42e04c3588aa 0x6de0db870c88e3 0x1e1a05fc0bf0289 0x1c046844145875a) (w 0x17067028c90875b 0x387a305c9cf0c15 0x345c724422b8456 0x8ae1158dda8e1b))) (q (q (w 0x1c2a3c3cbc71c01 0xa04057470b978e 0xed2140c0cb0186 0x2d7443181cf137a) (w 0x133c25a49bd814e 0x1044520877e9877 0x290619983bb09ee 0x19e24a4c9490199)) (q (w 0x24329840b1372 0x2343f586a68cf3 0x194c20589b90a9a 0x19e40e882590012) (w 0x19e634b8ce084b3 0x51e34a81470fc1 0x26e63b281a5027d 0x13e427d8bc711c1)))) (q (q (q (w 0x194c26d830a91c3 0x13a185c61d0012 0x30e25e3c5cb171e 0x15e42278d9f18ea) (w 0x15fa61cc4db087a 0x6c00b8011076a 0x2fb427d4bbb9776 0x2fb43528a1697db)) (q (w 0x1a540a385710b3e 0x6455d8bbb0792 0x133c004865309b6 0xc2c3a082590c3a) (w 0x1d643908c9e828f 0x201416b84ee84b3 0x23440d780df10ae 0x2432983fb0eca))) (q (q (w 0x51c12c88bb0c3a 0x165c65d80190616 0x1f2442841af828e 0x6445d81af07f7) (w 0x51e185814704b2 0x6944dc85611309 0x2382277c765035f 0x20da3a0ce610892)) (q (w 0x5044244a178332 0x375409f88290332 0x184a5f6c6570a9a 0x28fe1c4817d147e) (w 0x313e46486571119 0x94c31383bb147e 0x1a5c6708291056a 0x1d344e7835d0622))))) (q (q (q (q (w 0x1d645f587210ba6 0x1022129c4cf0ca6 0x144c4de80a71756 0x51c226865309e6) (w 0x66467549bd8012 0x313a4dec9cf137a 0x163c41b80b516c6 0x1c54730844911c2)) (q (w 0x195c4e789bd0ae6 0x136c12985550816 0x2f1a4dec009028e 0x28fe38a8e610892) (w 0x2412989bd125e 0x15540a3840b09b6 0x2074532862684a7 0x1a440aa49bd839e))) (q (q (w 0x3bc4de8a658646 0x18c63188c68937b 0xc445bf4bab8b96 0x30261888c08978f) (w 0x2ec2629c9cf0621 0x15c428b84f907b6 0x6944dc89850b5a 0x204a5d8c4db0eca)) (q (w 0xf2427c80970ae2 0x29c6b385730776 0x136c28b863107b6 0x195c2a68253028e) (w 0x172c4284c6f8012 0x183430787590332 0x153426785710b1e 0xce439a4c758b5a)))) (q (q (q (w 0x11ec47084610e6e 0x1ec5208baf0812 0x359c6b98c4f07b6 0x13e41dd802901a2) (w 0x2ec46378c7509f6 0x194c26d85131872 0x242a681470816 0x26ec06f878a8e6b)) (q (w 0x1d023c5c0d10776 0x2fb43ac85730e2a 0x136c00485ad18ea 0x51c39a878b1136) (w 0x13a2b9c40b1872 0x13e405e858b08f6 0xf6c6b383bb0792 0x136c61c85730a2e))) (q (q (w 0x1cd449482530816 0x2ec44644253828e 0x51e0a3873504a6 0x1bb451a827d0c95) (w 0x12f42648bba84a7 0x194c3528259145e 0x8ce11987590e72 0x13241ec80350445)) (q (w 0x1a5c17981cb0daa 0x194c1198883056a 0x1f6443442338eb2 0xccc0778dac84fb) (w 0x20a40c2838b0646 0xa4415f82c11192 0x220c05e84c90d7a 0xbce35285c0817b)))))) (q (q (q (q (q (w 0xc8c19980ef1155 0x230441081850716 0x1af414882bf0582 0x2f432a8a670992) (w 0x17642e982f31106 0x9f42898bc718a6 0x51c11987590e72 0x212205ec4f30012)) (q (w 0x1b8a119c8410caa 0xd2a13ecaf11c56 0x560a380150a26 0x222a179c0191155) (w 0xbce179865b0032 0x2400a830b16b1 0x1a4a00ac0bd028e 0x30943ff8a211afe))) (q (q (w 0x1c5407680e50356 0x9f406981ea8617 0x13ec2078579175e 0x2473084db1376) (w 0x53626d814c81a7 0x9f64818c39147d 0x51c05e84db029a 0x311c44e414d8c5e)) (q (w 0x26ec1d580d2881f 0x34e26d84490e2a 0x300a1d5cc4705e5 0x2f430e80150ca6) (w 0x2432d8513028e 0x34c18583aa8ae7 0x18bc3298513081e 0x2432d80030c3a)))) (q (q (q (w 0x1c5473084db0892 0x51c0a680150ae6 0x51c05e84db04fa 0x2d8c46440158c5e) (w 0x1f244248879016a 0x194c44189bd1b5a 0x2f40a38da709b6 0x34e00a80090caa)) (q (w 0x369c0698bab11f5 0x136c0a380bd002a 0x160439940158012 0x2e1c1e48c3481a7) (w 0x53631781b90e1e 0x1cca0dcc23116a1 0x386a13ec7170aae 0x54462430b895a))) (q (q (w 0x308a1d5c8cf1186 0x17b457d82790902 0x299a207c93f18d2 0x34f22b9c5950b36) (w 0x19b429a40fd81fa 0x17061ea82288a6b 0x183a325c4d518b5 0x2a0a35ec4bf0baa)) (q (w 0x121421046e3830a 0x120423f8c688843 0x1cd60ee82408903 0x1cd2300c3330c01) (w 0x18fa39ac6f505aa 0x18523a0c27304f2 0x11ac30a478b892a 0x11d406547d98c22))))) (q (q (q (q (w 0x21e65d182fe88eb 0x214a470c28d1ae5 0x317a4ddc4e70b2a 0x65c24449bd8a76) (w 0x290e5b98a42947f 0x10224f8c9f10afd 0x16544b144098cce 0xd9c24f496389ce)) (q (w 0x41c07b886495e3 0x1ba45b24b51859e 0x137426f81ea96b3 0x2d525b2c50109f6) (w 0x1d325d1c53709da 0x162c5eb439b8736 0x32bc28f4baf8af2 0x1cd637587348a3f))) (q (q (w 0x22ac042807b1701 0x4140954b81915a 0x17c40c180709763 0x256409e80709777) (w 0x16dc2ba871b0be2 0x4f62db8af480e3 0x1d343898a510e5d 0x229c45a85b306ea)) (q (w 0x21641e182430eb6 0x16244bf43c3895a 0x1a8a38dc5ed11d6 0x12b43e08807149e) (w 0x238c13b871b173e 0x24ec66286dd09c2 0xf8445688a7116a 0x36b466888b88e37)))) (q (q (q (w 0x2db2403c62f0816 0x2d5a5b6c8a513c6 0xde63ac893306f2 0x1d3c4738a2f04fd) (w 0x1d6442c86a504b2 0x22b45c087de84ff 0x2e8c1db81c49703 0x29c45783c907f2)) (q (w 0x153444580bd1ab2 0x201c32b88571702 0x9fc4598dad0946 0x351445c88590ca6) (w 0x1bbc71b874c817b 0x6640be8b931642 0x1d642b285d716ae 0x90c3fb8dc2838b))) (q (q (w 0x2f1c02187370ed6 0x101c53580e30052 0x110c5c98605196e 0x20e43ac88a710b2) (w 0x34ac0d640e38ae2 0x101c57444a382b2 0x16a44094605835a 0x1fc2518605089a)) (q (w 0x128e3ac8b570332 0x22c42b2875916ad 0x1dae3ac89448c0b 0x15c42c085191159) (w 0xabe15d82ae900f 0x14d24a2cb631175 0x16f44c645358df6 0x2c860c48a4895d3)))))))) (q (q (q (q (q (q (q (w 0x2fb61fc80891cad 0x131462e4c038a4e 0x282c1fc8559107e 0x148c2938d4f09da) (w 0x16143e044c590b2 0x266c59088a4984b 0x351445885810e0e 0x29662c08a589337)) (q (w 0x2e242a4899b1159 0x266c66888ba9337 0x11043498d9e9337 0x1c045844b898ffe) (w 0x2a6604d8a98988f 0x313e1fe85d51b0d 0x148c5b586e90b81 0x1d9447245c18d2a))) (q (q (w 0x287c63488a50d36 0x216432e85c10b5a 0x56462781ad1176 0xc122e0c8b10a6e) (w 0x3e441f81f71636 0x2c742a188bb024a 0x150c4a289b10b96 0x17044578015115a)) (q (w 0x22ec4cd88b91162 0x22b42c08b208b83 0x17b24a2c5c11176 0x23c43674a1f8b02) (w 0x129432e86970572 0x229415189af143e 0x170442c88ad128a 0x1a5c31548f19176)))) (q (q (q (w 0x7dc41f83d703aa 0x283c1ae8aa5060a 0x170445785b7127e 0x1c0430e807f1176) (w 0x75642c82a311e2 0x1c540ea8acd1149 0x22ec478807f115e 0x18bc0f7822d03ab)) (q (w 0x136464c8750845b 0x23940d645c18dde 0x23c635282590eb2 0x25161208a351421) (w 0x1ac430e87010ac6 0x1c4c73045638cc2 0x16b42da87510b5e 0x22b426d85810a2e))) (q (q (w 0xf6c45885c10ac6 0x33ec352857f11e2 0x22d442c840b0cc2 0x158e30e88af03aa) (w 0x28d434b8de30c49 0x19fc0fa8bcb0922 0x92c702865d0afe 0x1c040ea88590c3a)) (q (w 0x22e42b182f30c8a 0x754352899b045a 0x1a943c7875085e7 0x1d6c1b8456383aa) (w 0x384445245af8e72 0x16b42eb88b10b5e 0x75406a88ad0ac6 0xbce179822d1116))))) (q (q (q (q (w 0x9fa2b1c07f1159 0x127c40c427f8cba 0x6b434c81b10576 0x9643ac827f0bb2) (w 0x45409841ad915e 0x2f64241817b02f2 0x1edc50685750f26 0x17c46668def1a96)) (q (w 0xe2414f82931802 0x6b445881890b72 0x22d445680d5115e 0x3564458243114e) (w 0x30042bb8ae91c21 0xe241498189176a 0x62412188a7116a 0xdd445280d51116))) (q (q (w 0x8b4179835d18a6 0x175c13f413183aa 0x229406a8015115e 0x266c45c8c5306ea) (w 0x75411682f306ba 0x183206ac1311162 0x239c0cc84a301c6 0x2f40ac8b57038a)) (q (w 0x22e406a87590a6e 0x2c1c57d40e39336 0x68c307857117c6 0x171452e849f1032) (w 0x229c4458b7d127e 0x4c638a853706ce 0x66406f8add1071 0x2e540418b1d024e)))) (q (q (q (w 0x35445988590262 0x239c6f880e31176 0x14dc29184d902b2 0x4c62eb81f081c7) (w 0x215c5bb80d103b1 0x34633787e10792 0x193c071c13101c5 0x16b433784c48263)) (q (w 0x1cba098c53b0262 0x1a4c13582711462 0x338c4c683630712 0x5e63e087fd1802) (w 0x2ed41858acf0b02 0x62409888ab1b5a 0x229c45a80e31162 0x266c45c80d51166))) (q (q (w 0x5456388b081c7 0x266c45c80e3115e 0x4c629d8c0281c7 0x22ba0bdc10117bd) (w 0x38c456807f16c6 0x6c62a1876c835b 0x1c6a0e2c57117c9 0x15c445785e70e02)) (q (w 0x266c45c88ad00fe 0x22e432a8ab9199a 0x22b403f88af1336 0x22bc0e28ab883ab) (w 0x75445588ad00fe 0x71607180d51166 0x17da0eacb9f0881 0x162419c81f18e16)))))) (q (q (q (q (q (w 0x7160e288b0845b 0x206213fc5431bc1 0xce40d1838b0172 0x105c25285930c1e) (w 0x9fc1dd84151ca2 0x179445388b50a86 0x155c2b885ad038a 0x1fc45783e10166)) (q (w 0x22e432a80e3115a 0x2e606a88b31336 0x129420a83bb1add 0x266c45c86550c1e) (w 0xf8405c817d0aca 0x22b42b8807f115e 0x19542d681c501c6 0x266c45c80d51166))) (q (q (w 0x6b430288ba8173 0x19542d681c50bca 0x354459899b1172 0x375c457427f82fa) (w 0x18fa179c3db1716 0x5e2241c26b04e2 0x1a4c6b08dc508fe 0x2f8c67187b90ffe)) (q (w 0x128e32a87870f9a 0x2b640ba8d9b0361 0x10ec21e86a30b9e 0x1ee43f688090946) (w 0x179445688a7116a 0x22e432a8ce317c6 0x120c1c441b19336 0x1c040d844a38e82)))) (q (q (q (w 0x22e432a84a3115a 0x2e4459827f1336 0x7142d6840b05e6 0x35407188ad035a) (w 0x1ccc1ae8a288363 0x167441c8b931b36 0x2e413f82f30362 0x354459840b0caa)) (q (w 0x6b445d81c50b5a 0x266c45c80e3115a 0xe1c1ae8dd88173 0x2e4c39981810e26) (w 0x214c2b8859d1072 0x7142d680b91156 0x38c45681ad1176 0x6c65c088aa8173))) (q (q (w 0x18f434d81db08e5 0x17644bb427f8c72 0x150c0d688bb0ba6 0xbce07188ad038a) (w 0x1b746cd835d04fd 0x6641f0893b1072 0xde40d880bd02fa 0x22ec06a88b305e6)) (q (w 0x7142a180b9035a 0x38c456807f115e 0x42404181268173 0x13a442c888b172a) (w 0x2f607188ad0172 0x38541e7818d0861 0x68c0a08818831b 0x14144df81691072))))) (q (q (q (q (w 0x222c0c68431107e 0xf6c5c580a71416 0x22bc27480d510b2 0x139c473854309ca) (w 0x29e07188ad0172 0x13a442c8a0b0fbd 0x5a607188ad0172 0x68c09185030c1d)) (q (w 0x26fc41c81411032 0x9f45eb418d8a86 0xc6c41c8b930282 0x105c23f84590776) (w 0x16b40c680610832 0x195c0b488ab1276 0x22cc45388b5017a 0x139445784d901aa))) (q (q (w 0x150c2f2899b1172 0x22b405c84e711ce 0x22ca053c0a701c6 0x22bc26c80d5140e) (w 0x38c45680b909ca 0x17ca05ec0a71162 0x16e455c8def0ae2 0x2f445583cd115a)) (q (w 0x139445780a71162 0x29e07188ad0172 0x22cc32b83cd0c89 0x266c28988b901aa) (w 0x17b422e872e8173 0x380c56540bd8b0a 0x5f40c3818312c2 0x20e2071c5b90be2)))) (q (q (q (w 0x2e40718589100e 0x22cc32b80090816 0x2e64cd88b901aa 0x76c4f18a4f1175) (w 0x2e44558169998a 0x229406a88b30cae 0x266c45c85b9014e 0x22ac6d681688173)) (q (w 0x266c45c80d51166 0x2f620b4c0a7114a 0x61c61c818d90e6 0x136c53d85ed127a) (w 0x229c45a88ad0b02 0x65c5a241ad8b72 0x13cc07185891072 0x222c0b4840b035a))) (q (q (w 0x229406a88b30172 0x22ea05cc5b9014e 0x272c45d40e38eb6 0x16fc2d788ba82d3) (w 0x222a0d6c1870be2 0x17c40d685bf02d2 0x1fc45681870b02 0x29c45280b9115e)) (q (w 0x22942df81688363 0x1bc428f4169814e 0x26744f185290a46 0x5a40e2c3751bee) (w 0x22bc2d685bf1176 0x5a605388a50172 0x20e41558bbb01c5 0x22d442c85f10306))))))) (q (q (q (q (q (q (w 0x22b42c081b11032 0x229405c88af00fe 0x5da071c169014e 0x38c0cd88390b06) (w 0x2e4457807f115a 0x17da0b4c0a7114a 0x5f445388b5031a 0x20640cd88390b06)) (q (w 0x22bc03f88ad01c6 0x16f405388a50172 0xf0c2fb41778b66 0x16f42df88bb02ee) (w 0x20e42c1817d0b5a 0x22b407188190336 0x229405c88af00fe 0x5a640c8169014e))) (q (q (w 0x19f43ad86ad04a1 0x16fc44588ab1176 0x6b425284b10b5a 0x5a42c085f70be2) (w 0x1fc45680e302fa 0x29c45280b9115e 0x38e2f38d888173 0x29c45288f31b59)) (q (w 0x35445986571116 0x2db20b4c99b1172 0x172c49d86dd182e 0x19142b2837882ef) (w 0x22940b481a50a26 0x266c05c88b1014e 0x22ac5c58176831b 0x63445d86190cde)))) (q (q (q (w 0x29c45280d51166 0x5a605c88b102d2 0x2c7441f80d7084d 0x26c443d81250252) (w 0x22c405380d50a6e 0x35e0b488af0172 0x1cbc19186910b19 0x11441c858f0e66)) (q (w 0x35442c8193057e 0x2e445887150eca 0x1fc45680a7114a 0x11606b8169115e) (w 0x1d941b881dd1115 0x5bc2b180a7114a 0x2bbc2eb86e50dda 0x5a445780451176))) (q (q (w 0x2e445888590eca 0x360a022c0a7114a 0xac105407f8b7e 0x1614660402b8046) (w 0x2e60c7822c814f 0x239206ac26508ed 0x12744cb40d798ce 0x17d41238a9a82d3)) (q (w 0x2f444e08bbf1a96 0x6241c48a830c0e 0x1764587417786ce 0xe0c35f8c66831b) (w 0x1120c9c375074a 0x17641e0419b88a6 0x16542e9896a835b 0x77616e80448363))))) (q (q (q (q (w 0x30b2123c45f1499 0x30b213fc5d30bb2 0x184430a8595097a 0x169c6a942dd9266) (w 0xdc601f82fa85e7 0x210a1bcc52b1b1d 0x2fa1c1c5890b02 0xc7412043c18dd2)) (q (w 0x1cfc2458a50863b 0x6402243c3927e 0x109e1678d46879f 0x13e2db8449009d) (w 0x35ca224cdc30a01 0x133c1468c9300ae 0x114e1958bc8851b 0x353a22cc46118e5))) (q (q (w 0x166c4c1445f8bb6 0x13162eb8bc688ef 0xbec1828a431bf1 0xc641804503825a) (w 0xc02282c3590633 0xb3c282451f8e46 0xfdc63145638602 0x1ad436945658cce)) (q (w 0x16a22c6c4cf096e 0x11342ea8c0f1bae 0x169e35a89c70886 0xdcc1c682630da2) (w 0xe362678765025a 0x169a2d7c39719b9 0x133c36885630462 0x1d941c685af0eca)))) (q (q (q (w 0x1e3c577438d816a 0xc4555456386ea 0x98c28281d711ba 0x3c05a851f071a) (w 0x14cc26785650ac6 0x19bc2c640318eca 0xc41b78373087e 0x159400787650ac6)) (q (w 0x161a007c4cf0a66 0x102431940318572 0x2c2a680851ae6 0x3e00783cb0886) (w 0x69430a84991a09 0x133c3b284ef0022 0x247400a891086df 0x3c2a6836e871b))) (q (q (w 0x21b40a38870801f 0x6bc2d48984828f 0x6be3b281a5016a 0xdbe42280151085) (w 0x234a0d7c147035d 0x33721e5cc2d002a 0x2fac6808455034a 0x26e2204c76506ea)) (q (w 0xc1222ac4090bc6 0x286c384450580aa 0x3a615f867d01d2 0xd7439983230741) (w 0x15c42d68715127e 0xe40d28da10c2a 0x14fc27984cf0eca 0x133c3b2845501d2)))))) (q (q (q (q (q (w 0x26ec0d7853f0812 0x10ba01cc00f035e 0x156400b801b0766 0x3a629984b702b2) (w 0x5a0d7c4cf139e 0xe86299815912b6 0x3a6267866f01d1 0x3c01c866f035d)) (q (w 0xe60da87e0801f 0x199c36885630d69 0x8c415c85870d32 0x133c3b280b50a06) (w 0x11da01cc0390886 0x5448441af8a7e 0x6945854409922a 0x21bc0c944558a7e))) (q (q (w 0x26e44c285e308de 0x133c3b281a50a9a 0x11540a384470886 0x3e3b2800f0072) (w 0x1d940d285431265 0xdd459b89028073 0x21a466e414786ba 0x23dc0d281470eca)) (q (w 0xde45334147801e 0x6942958b111266 0x51e00781470eca 0x140412384dd14a1) (w 0x298c399824f09f6 0x190c65141938e2a 0x98c2768d5d0992 0x140c6f98a670572)))) (q (q (q (w 0xc4c58e812902b2 0x2d429b887b1622 0x23d400a88f7034a 0x1d940078869028e) (w 0x103c0b28478828f 0x24fc38e85f1017a 0x288412787150b7e 0x39740ab44558b02)) (q (w 0x2dec0934477869e 0x38b44f144b789ca 0xdd43ad83a48a07 0x158e61e80448a7f) (w 0xbb209ac2d70269 0x159619e8155049a 0x117425988d50d25 0x1c405e840e88bb))) (q (q (w 0x1c544ac8341065a 0x273c1b840718b12 0x21ac4ac4371808a 0x12ce161840f927e) (w 0x34ca2c3c715190d 0x1e6c36189810e6a 0x163630e865f1856 0x6402282c71aa1)) (q (w 0x152403745a7837a 0x1ae440f87708b5f 0x187432f835b140a 0x16bc00c80450666) (w 0x15ae2b587268b5f 0x16be32f85af13bd 0x339a2e0ca4114d5 0xc845ff82d709da))))) (q (q (q (q (w 0x23122e7c65f0c3a 0x1c9c2e785f39b7e 0x1041ec8235088e 0x1ae43b886251a06) (w 0xd6c34d86fb140a 0x187433288d10cbe 0x17ca302c7610032 0x197c1ad869b0a5e)) (q (w 0x2c7c30e866511a2 0x18741ad858d0c0a 0x18163b085af0cbe 0x234430283990be5) (w 0xd6c34d86650ec2 0xd6e2d7865f0c3a 0x321a1ccc3d50021 0x213448943d58db6))) (q (q (w 0x1d842a0852f118e 0x249a2a0c61d0cca 0x161e02288c70b0e 0x16be19983d505c9) (w 0x3354348854f0b0d 0x187433287610032 0x36c2d386f88b0f 0x37c223815f0e4e)) (q (w 0x10411a84fd07b2 0x1a443128d0317ea 0x136c4af840b190e 0x197c37d87071226) (w 0x241c3e488470e2a 0x231c30e8665124e 0xeec3b085410a9e 0x35ec00c80450b0e)))) (q (q (q (w 0x173c2b58b6a81b7 0x1a5c3b886250082 0x199432f86fb046a 0x279c6f5415f8c3a) (w 0x340c120869505aa 0x30ac00c870f02be 0x1dec43a861d0cbe 0x244a00cc6fb01b6)) (q (w 0x231c493801916c6 0x1d8433280db0ef6 0x661ad861d0df6 0x6600c858d1bbd) (w 0x1ee206dc4cb0c2d 0xf54173415f866e 0xf561bd8b2486b7 0x2832223c3731649))) (q (q (w 0x30041c582990526 0x4227ec5b90312 0x23822a0c59f0b2e 0x36ec0ab456b899e) (w 0x8b613e822c8b0f 0x48c0bd8073076d 0x169e2e88c708b1b 0x1bf4272852f0a0d)) (q (w 0xccc2e08a8e8a5f 0x17e430845c18b02 0x8fa2e7c83b0f2e 0xc8c6b5423f89ce) (w 0x130e2618c628be7 0x2232302c01119c9 0xce442246078e56 0x95c0524619918a))))))))) (q (q (q (q (q (q (q (q (w 0x36a052c0c90186 0x5c30240db833a 0x18163b088c084af 0xd1e19e83470e61) (w 0x183430a81990b51 0x3f2319c44d0886 0x167c06d40fd8b3a 0x190e2e8809681b7)) (q (w 0x22621a6c34d0089 0xe6c09546458b72 0x275c6198a0b084a 0x1c8460d412b879a) (w 0x1c4c51d439b8dde 0xeba212c7490da2 0x27521d7c531020a 0x168467a464f820a))) (q (q (w 0x41465c465f820a 0x194c51688828cc3 0x16e40e288968ccb 0x1d6c15546ad8b5a) (w 0x1d6c1618d1a8557 0x1ab41ba8d83102e 0x10b428c46ad9126 0x2254216c197020a)) (q (w 0x1ab42c488370b02 0xdd46fb45198ae2 0xb5c4ce46ad9736 0x1ab635687f10d6b) (w 0x65c29d81010249 0xaac40b46ad8d5a 0x65c0e285ad1b06 0xaae356889310aa)))) (q (q (q (w 0x384a356ca191129 0x278c4ce8e2d170a 0x16b435684e50a62 0x20dc0c18837038a) (w 0x176c2ee80968d5b 0xaae15586ad038a 0xaac44b851919e5 0x287416b8c968d5b)) (q (w 0x1ae60cb899d0242 0x246e0866501be 0x1d84450889710aa 0x1afe15586ad106e) (w 0x16b41f08d1f0ea1 0x12c433585ed0832 0x334c01a88170a1e 0x15444986650fe2))) (q (q (w 0x1bac37b82d700c2 0x278c09086b90de2 0x21540cb8105133a 0x228444b851906ea) (w 0xaac35688370ec2 0xd645186bf112a 0x185430b85d90ca1 0x13cc01a89668557)) (q (w 0x25c2e986108a33 0x24cc15584bd0ca2 0x1d7428c81a50557 0x146645180351132) (w 0x2c442648d4f012d 0x175c29b81a514b6 0x146444a8015112e 0x22643ae87611142))))) (q (q (q (q (w 0x228201ac8a3006a 0x2562007c761001e 0x223c22ac58108aa 0xd400788990a33) (w 0x15c42168caa8c2b 0x10b60078899112a 0x20dc40b810513b1 0x17c40be8183030e)) (q (w 0x16fc44a8547085a 0x185401a800f1132 0x120423c898c801f 0x2f4127836b02ca) (w 0x24fc39985f10bda 0x2efc2c087151442 0x2e1c26141658b7e 0x11e62df8034885b))) (q (q (w 0x2a2406080571965 0x225a0b4c1690136 0x288230ac8950012 0x160454380d31842) (w 0x19962dd85b10e2a 0x1c2a0bbc5bf02ed 0xf341d6466b84fa 0x199c61d43ad8a8e)) (q (w 0x1ae666f80448d5b 0x181c19981110089 0x285c3084111911a 0x322235fc5710b1e) (w 0x228a361c7530df6 0x1d8444686c31546 0x1b4e2d685228d87 0x34bc293805d18c9)))) (q (q (q (w 0x16843c246f98a46 0x351c561861f0a12 0x1bf43b085491c26 0x2a3a384c987008a) (w 0x1c6e199870b8b12 0x1c762d083d30a11 0x1c6c41b8723820a 0x1c9e2a48761111a)) (q (w 0x1cae3b08ab91119 0x1c7441b47358b12 0x1c9c2a480df0e6a 0x1c263618709112e) (w 0x1c2444a85810e55 0x112384c6c3112e 0xccc547471d8206 0x1cd606f8dc08e4f))) (q (q (w 0x2624082871b106d 0x1d844468735112a 0x854451471b81be 0x148c68b80970bb6) (w 0x1cd644a898909ca 0x20dc0c785811491 0x34aa3a0c761111a 0x228c22f80970bba)) (q (w 0x40c07b87f10e82 0x16043938045020e 0x1c6c44b853d0e6a 0x37c3848761111a) (w 0xbee17d80448207 0x2d62169c2d30089 0x1bf42858509083e 0x15d42f8441f808a)))))) (q (q (q (q (q (w 0x32a408787f08e13 0x142c41b86f709d2 0x152439585710b12 0x223456388950dfa) (w 0x1b841a3410f8ec2 0x1b0c0878896868f 0x1c0444441038206 0x37c5308988821f)) (q (w 0x1fdc349878d0e62 0xe1c1c5829d17b6 0x22742a187a3102e 0x2a0c451875908ae) (w 0x1bf644a837f0c0e 0x156a38dc1831085 0x2af41c58c87048a 0xce45dc4245865e))) (q (q (w 0x1d7424a440d881a 0x71c022449594b6 0xbde17b8044838f 0x11217ac2f50089) (w 0xbe4022410b8216 0xbc6178804485f3 0x44a2adc7030089 0x3dc022411385b6)) (q (w 0x41e083804481ef 0x11237fc6ff0089 0xb3c02247038e0a 0xd6616d8358859f) (w 0x112168c2d10089 0x73c02243498692 0x74e0e98044839f 0x7620ebc1d70089)))) (q (q (q (w 0xb6c1aa41d985b6 0xd4e16d835286ab 0x112382ca570089 0x291c02242cd859a) (w 0x1cd65b380448e57 0x1123a0cb3b0089 0x29bc022476d9682 0x1e1656480448ef7)) (q (w 0x1123c3cb4f0089 0x2cf40224327864e 0x1e4e59f80448f1f 0x1123cdc2db16e5) (w 0x268402247cd97a6 0x1fb666c80448fbf 0x11207dc0fb0089 0xb6c11c48079a8e))) (q (q (w 0x1de63bc80448473 0x11240cc81d0089 0x218c022481d9556 0x20e616d89ea903f) (w 0x11241fcb530089 0x2464022485396ba 0x18b6316804490b3 0x112077c0ef0089)) (q (w 0x1e0402247958f2a 0x1f2e3e580448f03 0x112431c2db1a05 0x38bc0224869979e) (w 0x20ce419804490d7 0x112003c0070089 0xb6c066486f9986 0x222671a8044819b))))) (q (q (q (q (w 0x1123e3c7c70089 0xb6c1ff47698ed2 0xfe01f804487ff 0x252205fc0bf0089) (w 0x13c4022488b85b6 0x22964b1804489e3 0x112068c2db01a1 0x109c02248a796a2)) (q (w 0x22ae5618044884f 0x112456ce410089 0x4ac02243c18782 0x4ae16d83ac808b) (w 0x10da16dc53708bd 0x22be26783ad8cde 0x22c624084210831 0xbb2186cb790619))) (q (q (w 0x255a3fdc0ed0ff6 0x2d41b748b382d6 0x24140d287950f92 0x21c405a48b590e2) (w 0xe9418c843e9173 0xb742d6893f06ba 0x21c40d285430626 0x30b45f5891d116a)) (q (w 0x247218cc765097a 0x9fc2b888bb92b2 0x6942a182dd0c2e 0xcfc18c8765116a) (w 0x22d445c8039108a 0xe40d287948073 0x11a4313403990e2 0x250a16ec6950daa)))) (q (q (q (w 0xc662ec83750eba 0x246a01cc0391225 0xe648980390ec6 0xd26168834905f1) (w 0x190209bc567026d 0x11a629584e50e02 0x119a2b3c7930c51 0xca40af44678a86)) (q (w 0x190623588d882bf 0x165c4f245618ac2 0x273c6f9475d8ba6 0x1e4e19f8a8e8ec7) (w 0x3a245cc7151c79 0x166c42d8d9d0022 0x23d2074c48f0b2a 0xcfc3bf448f9276))) (q (q (w 0x66e0d0819a90b7 0x1d2639085db0e91 0xcf4102824902a9 0xf0429148d3837e) (w 0x1e2e2eb878a91ab 0x213a46ec2cf1601 0x65c09248e186de 0x8cc1a5883691cf)) (q (w 0x144c2a988e7106a 0x546e080df0eae 0x2432d840b09e6 0x22641a5891e8eaf) (w 0x144c205875710ea 0x2432a865b002a 0x36ac0fb8bb68697 0x1a341ed884f02fa))))))) (q (q (q (q (q (q (w 0x28b449c8a09195a 0x154c49688850cba 0x102c27985130bca 0x20d62ad87de8eaf) (w 0x136c2dc893b0ead 0x249444280b48eaf 0x1e5426d892b0eae 0x1d5c49281a5110a)) (q (w 0x27c15b434b8696 0x263c46c808f0996 0x5640948d17015e 0x13b444281a50a6e) (w 0xb5c51282350462 0x1c94427409f91de 0x24942df81251b66 0xb5c4ce8939013e))) (q (q (w 0x190454442b791de 0x2a22320c231015e 0xff429484930942 0x4d404d81610c82) (w 0x23bc276811d011e 0x12866d98120826b 0x2b6c427834f026a 0x27c492899d1272)) (q (w 0x8c46ae81f9056e 0x4d647782d7144a 0x8d409a8d831759 0x27c49285bf144a) (w 0xb5c4ce89390816 0x360c417413591de 0x36cc0908087056f 0x16fc09a8adb109e)))) (q (q (q (w 0x24e4205809f124a 0x4d647782d7133a 0x5f40cb8a19109d 0x27c49285bf026a) (w 0x23bc16b899d1272 0x12c41a1409f8816 0x16b42f741358b06 0x5f409a8939038a)) (q (w 0x160c0d0882f0962 0x6944928197109e 0xd0e6568938838b 0x213c0e281ed13c6) (w 0x7160d28197124a 0x278c41781351271 0x44c090805500e6 0x4c279813b0306))) (q (q (w 0xf64132862a826b 0x2dc457983ff02ae 0x13cc08e80570a52 0x14dc39c80130816) (w 0x16fc0c38a7a84cb 0x2dc42b0815c87b3 0x32c59c805b0a52 0x20bc5d6809b0182)) (q (w 0x1bd41a7826507b2 0xc14181812d0dd6 0x24940098aaf1386 0x221404f887b0a6e) (w 0x20bc5d68bbc80b7 0x7cc6fc8d83046a 0x16fc02d805900aa 0x249409a884f110a))))) (q (q (q (q (w 0x27c0e2887b0a6e 0xdd43ad830c80b7 0x213c442805b1272 0x21ec29b8925026a) (w 0x2d7a02dc09f038a 0x1eac4f18df90c16 0x4c02d89ab03da 0x11da02dc885013e)) (q (w 0x292443e409f846a 0x27c096830d0b02 0x484417802f030e 0x344428db319a6) (w 0x1e6c4f0409f8016 0x22140968df9060a 0x32b429f8938826b 0x2ab45d6415d84aa))) (q (q (w 0x8d40ae834304de 0x27c4278183026a 0x16c58e8537124a 0x12c40be8bc280b7) (w 0x69449281a1105e 0x16e1a5891b00b6 0x303204fc1bf198d 0x4d6221844d0b52)) (q (w 0x175c52d846b12d5 0x1a54337862282bb 0x3d422241c58792 0x119434942658202) (w 0xccc3998c8704df 0x1e343598c2c861b 0xd0e08588a50a86 0xe6c3f682f30089)))) (q (q (q (w 0x23da022c10b0e02 0x684412804501b2 0x21141ab810b024a 0x7741a18913069a) (w 0x66c412404590e2 0x1142a388f701b2 0xd341a188451226 0xe7a022c87103ba)) (q (w 0x9040cdc75b055a 0xbd40e982d104f6 0x1c04438804505e2 0x36442240458216) (w 0x7764628197136a 0xab608587010fbd 0x162448989b51bc9 0xc8c022810b1176))) (q (q (w 0x2314156834d108a 0xb466a2891a808b 0x246c10a8cd11239 0x107a179c2d11226) (w 0x16044bf89051b26 0xb4448985710b12 0x334448d43439236 0xbcc1a18b208697)) (q (w 0xd2c48e82d11226 0xbce0de82f685a3 0xa4414f80c11049 0xb443b088c48183) (w 0x42c40c42d19236 0xd2e1ae82fa8687 0x3794489434d9ac6 0xd5e022810b069a)))))) (q (q (q (q (q (w 0x156c1ab83230fbd 0x28f441243578216 0x1141a689130346 0xc8c1a1889706ae) (w 0x1162ad810b0fbe 0xdfc41a871d0c31 0x1c7442243438646 0xd360be81810242)) (q (w 0xd0c1a6834b070d 0xbca1abc81f1c8a 0x184721820705a6 0x18410442f38242) (w 0xc1442281db000e 0xe2c489835d0316 0x1e14f8191070a 0x76c182828b0c95))) (q (q (w 0x390c3bc82cd02a2 0x36141e082f505e6 0x21c438e81950242 0x2094167837f0ab6) (w 0xf3c48a8657000e 0x1141a18357112e 0x2fa145c2d10e0e 0xdfc2ad8073115a)) (q (w 0x245432b8007104a 0xd0c1ab8897079e 0xd3471b42f385a2 0x2921a6c059060a) (w 0x18aa1cdc443097e 0x8141ae81bd17e2 0xa4401d80d5070a 0x76c26a80c90186)))) (q (q (q (w 0x15341cd840300be 0x4a416889150cae 0x53c04880c080bf 0x244c0c785830716) (w 0x37c456834d00be 0x214c2ad82f30242 0x195c0038825120a 0xd5c44b83cf122a)) (q (w 0x211416880450686 0x26541c340078516 0xd0c167800702fa 0xb3c01f8300800f) (w 0x1e00388c510e2 0xfe113826f1c2d 0x30b2022ca7d0071 0x9440b787210062))) (q (q (w 0x23dc3378b8d008a 0x21c41cb81dd0b12 0x21140be80390eb6 0x23140d08825032e) (w 0x23143ad83750a3e 0x21c41ba8cdd10e2 0x213a018c8c50eb6 0x16d411640458b56)) (q (w 0x226430388370be2 0x151c45f405f912e 0x24630d8c551416 0x30623584b904ad) (w 0x32630d84e70122 0x4aa06ac33f0e15 0x95a064c0c90cde 0x25c421a846d0922))))) (q (q (q (q (w 0x151c1e687010cee 0x315450584e70de6 0x32606480910c36 0x24406480c10fd9) (w 0xfd2048c61b09ce 0x1ec1da40c18976 0x17da064c439085e 0x1e4c423412b868a)) (q (w 0x275c06f86610256 0x133c5f284a50ae2 0x73433780c909a6 0x1d0462a861b0e02) (w 0x2461e685470122 0x95a095c3110e95 0x37aa0a7c4e909ce 0x5be3768721038a))) (q (q (w 0x73634b81d30c4d 0x1d2a0eec75b18d9 0xccc1ad422d84f6 0x1de03b80c084af) (w 0x960a5802505d9 0x20dc0c7888f00bd 0x4ec2c48899111a 0x244441405f8bca)) (q (w 0x6943b28cdc8183 0xd449f835d10aa 0x2a54038413b911a 0x223401a813b1132) (w 0x1c641b888f113a 0x2a605484a90175 0x25c20d82591105 0x1a422b83bf095e)))) (q (q (q (w 0x15f42af40bb9126 0x263409784e10e2e 0x1a404980a90176 0x30043d98d01028a) (w 0x205c136829d06ba 0x5f40d1838b070e 0x2d8c45187590556 0xce46f7889912ce)) (q (w 0x13cc447889d00e2 0x25a034c8371126 0x1c62958b111266 0x1c2049ce4b1145) (w 0x1e240d287650ba2 0x1b4c49f8367111a 0x3fa038c4e50126 0x14ac038409389ca))) (q (q (w 0x1cc05680a480e3 0x191c0d181050212 0x49425f844310aa 0x204c45140a58346) (w 0x2b63ac8d008153 0x25642c8857d1655 0xa741ae80ad1146 0x181c0c580e1070e)) (q (w 0x11ec447889d111a 0x2c3403440bb906e 0x1c444b84bd0eca 0x205c05d81a5001e) (w 0x1d9460640a5814a 0x2ee052859d033e 0x2ec0548b631119 0x1c444b80a50b3a)))))))) (q (q (q (q (q (q (w 0x172c05a8068814b 0x225c42a800f006a 0x2b3444640a980e2 0x1c444b87150152) (w 0x44412288908177 0x194284888901be 0x106425183bb0046 0x226c06083e1082a)) (q (w 0x25c0a7881704b2 0x227425284c909aa 0x22340528651111e 0x1d64155817d0152) (w 0x1c444b80bb1146 0x16b40cc80688047 0x225c44980230c1a 0xaac052865100e2))) (q (q (w 0x8e05d88a30eb2 0x25c0d781050df9 0x5f4011876b0ba6 0x2ec45187590556) (w 0x194427980a9111a 0x1dda011c543014a 0x5dc45140658092 0x1dec447889d066a)) (q (w 0x8c44c810b0e06 0x20da034c2cf10aa 0xd42b1871513a6 0x21bc1918069111a) (w 0x1a60118899059e 0x1eec4c684ab0541 0x1c246008bdb04da 0x91451b83871a96)))) (q (q (q (w 0xccc0c48071999a 0x7d452f40a58b72 0x293c44d83050586 0x2cdc6c1835d102e) (w 0x3c01a81971126 0x20dc2dc80a5111a 0x22644478855113a 0xd2052c0690046)) (q (w 0x1a4052805f152a 0x17e01188990a26 0x226444e88e91ab5 0x1dfc6c580e70046) (w 0x22642c4833301aa 0x162439986db0046 0x223419980231132 0x1c0469040a5806a))) (q (q (w 0x17742ed80970153 0x139429881050f12 0x29441b805f112e 0x2acc4e040a59146) (w 0x1ff452887731896 0x1cb43498b2f0fee 0x3062df8bbe8177 0x414272857119e9)) (q (w 0x22640528a95106e 0x17c44b85310046 0xccc473888c81ff 0x14c408280ff0e66) (w 0x20dc38a805f112e 0x8c44c80a5152a 0x93c05d402380d2 0x2e423f8dee80bf))))) (q (q (q (q (w 0x162439987170bee 0x223c44e817680d3 0x8c4b488a0814b 0x2ec08188988177) (w 0x78a011c0231142 0xc94630405180a2 0x14d436188988177 0x2c44264864281ff)) (q (w 0x69429b8df50c22 0x220c30a81118eca 0x2284011800f0c5e 0x4be500888d0ec2) (w 0x4ee01185191129 0x288405e830900bd 0x1c5449f80d30b02 0x4ee09d889880bf))) (q (q (w 0x3844446412f825e 0x8c44a812f006a 0x78e29b860c8297 0x25a137c5d70992) (w 0x9bc29b82db1026 0x3ec0eb87cc84df 0x14cc1d08df10fe2 0x75e3ac826e81f7)) (q (w 0x52c44c812f1146 0x546a288a084df 0x224a13dc023112a 0x22843aa854b1276) (w 0x9bc44b84db002a 0x4bc451814b1132 0x25a097c023112a 0x1a9412c875911ca)))) (q (q (q (w 0x5444b870f0cba 0x644508023112a 0x444500888c8297 0x8c44a8015112e) (w 0x4bc44d80191142 0x384444a413b8276 0x223444c826f8046 0x4ec45180350296)) (q (w 0xf3a097c12f1136 0x8c44a813b8b82 0x52e0978479111a 0x18746d88a130481) (w 0x215434b8695012e 0xa2e30e864907fa 0x10741e78de310c5 0xa2c31186250082))) (q (q (w 0x10630e86490046 0x16b4145c5370a45 0x1ba40a58899025e 0x1b0430840418082) (w 0x20dc29b81990c1e 0x225409785ad0f92 0x1040a588990046 0x1cc0904041879e)) (q (w 0x10632e80408297 0xaae34f836b16f9 0x1052179c0411136 0x181a184c3bd095a) (w 0x1afc30889590332 0x4bc2d685370222 0x2d2a088c023112a 0x50c0108775148a)))))) (q (q (q (q (q (w 0x2c1c185841b09be 0x2d9452883bd095a 0x199451083e5049e 0x16c42dd858101a6) (w 0x38620a1c7150caa 0x2a1c26f841b07ca 0x1a4c28084f910e6 0x93e32a8a211b86)) (q (w 0x11fc31f80470831 0x155c4338afb090a 0x1ffc3d3824f0b16 0xcdc0af87af0f66) (w 0x3062023c6550652 0x93e528889f0916 0x162c127836714b9 0x11c0aa827d12b2))) (q (q (w 0x22640888765111a 0x228417987150286 0x2254447889d01fe 0x10444d812f0046) (w 0x17142e68440808f 0x2f341358a3081ff 0x50e72a888c8223 0x11042ad845701f5)) (q (w 0xc8c0af86070666 0x2a0c446888f113a 0x183c0be81430d3e 0x173444c8533099e) (w 0x4bc2d685bf0b8a 0x3c44680411136 0x1562023c0471126 0xcc21a843913b6)))) (q (q (q (w 0x13ac37986e90c52 0x3ee42a866f07a2 0x13b407d897d076d 0x148c09785ad10aa) (w 0x3ee29d812f0b5a 0x9f41268a7714a1 0xccc2088a690efe 0x22542c0888f113a)) (q (w 0x5e20a1c8930046 0x22742d981798312 0xd44468581111e 0x2d2a126c023112a) (w 0x140426f83e50042 0x12b418480b90836 0x160421e83bd14ee 0x19540a1824d0173))) (q (q (w 0x4bc44781031142 0xd444680411136 0x225407d8893008e 0x10609785bd0046) (w 0x228c02081d71131 0x543224041808e 0x22540208897025e 0x9ec44b40478046)) (q (w 0x11c45081031132 0x2b4c39540418082 0x14d4336875f112e 0x11e41b8023112a) (w 0x8c44a81bb106d 0x10a207dc0410ae2 0x8a444f889b1106 0xef41e18691113a))))) (q (q (q (q (w 0x140436e84dd0776 0x1ccc1a0832d15ba 0x3ec44680350e2a 0x15c4447889d14c6) (w 0x20dc3e4855b0082 0x225402388a11126 0x346430340fb8046 0x225c07d853701be)) (q (w 0x225402388a1002a 0x175c46a412f8046 0x4bc4ac88a3006a 0x1f2407d80df0a6e) (w 0x225c41b80410ae2 0x225402388a1002a 0xccc46a40478046 0xdfc020857112b2))) (q (q (w 0x34ac66585370baa 0x165c04b85d50a6e 0x3ee02380410b3e 0x165c04b87590f15) (w 0x66429b80410b3e 0x9ec44b80fb1146 0x10c5b240fb808e 0x1edc34f8b7c825f)) (q (w 0x13b429441439cb2 0x34ac66581248377 0x5444b85d50a6e 0x22343b0819f1142) (w 0x167c2cb809701f6 0x1040118895008e 0xd60b28034808f 0x8c44a888f113a)))) (q (q (w 0x1df207dc0471132 0x29dc20881c30f4a 0xccc06986d90efe 0x362a0cfc72701da) (w 0x34c0cf81c38db6 0x225407d888d0666 0x224c02085710046 0xf3c07dc0471132)) (w 0x33f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,67),(3,14362001460),(4,66527433515093),(7,110513871978536),(8,119860593524869),(10,123703179010133),(11,119860593524871),(12,2040039),(13,119860593524883),(14,702641815212294172),(17,14295564328),(18,18135842793222383572516869),(21,468412297619251205),(22,139649050722388),(24,140202094542912),(26,58336869379849516608929832),(28,117660696969302),(29,116561655931021),(31,200117357862965),(32,14765326376),(34,74959156772281136095698997),(35,123708481273896),(37,1148544913740734662),(38,8523210791),(39,2576128493783278118354723858382920),(40,32039153918680209994088487),(45,9150454321264422625333),(47,38387305919408949328158786),(50,15089756444153048276996),(52,3578965623613214162973),(55,16711843924),(56,17614238570640713485497660992020348960),(59,7969925795479465107591),(63,69825498521617),(64,10884056434532395089986),(72,1745097),(73,1013428677844312221),(74,50582702825532),(75,981897982156013608),(79,4021858611570007154696),(80,123708816728197),(82,756674562896699432),(83,53332153073741),(84,972894631594926228),(85,262470492369517729969126883367),(86,140202833731774),(89,468425493705203782),(90,123708011462813),(92,17282053273579142642872635357521256500),(93,35738087759892),(94,67076719624269),(95,134153304703028),(96,8523620411),(100,574469467897426503479915069572),(102,544751652071309446774061629493),(103,3099179117818564100100),(104,9371981941067564523573),(105,67076719550524),(106,53329870954516),(107,42540001953665783239045755561695584452),(108,53331213131793),(109,9445746394416463192209),(112,35737349365777),(113,144297005506052080687230254271076388880450),(116,123709488275657),(119,12617850932),(120,3099179116718851145732),(121,207995991008910979545320988678),(123,10000425012),(125,109962437500968),(126,9003024536647970824339),(127,15053115179580162408514),(129,136900472741928),(131,10000310324),(133,14295408692),(134,53332421566496),(135,1040451374985887949),(136,4685968447862754123823),(137,7822122130718134927413),(149,9445881521099196694690),(150,106115691282594),(151,40805157536115261268631572),(152,8191322753158717087889),(154,77379554463063518116839580),(155,121508518396059),(157,1044962113653219393),(158,69825498636335),(159,1153045214564786336),(160,35736879603729),(161,122106193731510458584088620),(162,1787980734951661572),(163,123708011126856),(164,32040297616812779986280454),(165,87970863521927),(166,127008694264009),(167,117112150016204),(170,8523710524),(172,123709756735703),(174,9408852906269715570881),(175,1842030526073380910),(177,149741855825782718108185127149784916967428),(178,572015433302581314),(180,569512871704852527901645709457),(183,77078282364959080289214560),(184,9371648620262064889941),(187,572015433302425665),(188,17614380569793883028219801864629665857),(189,972865490979528837),(198,9445881507353825239200),(200,436884902009708561),(201,38387305896886002919161876),(205,1148524020603781295),(207,127007016157224),(213,15089819494550180372486),(214,9445881507354093674656),(215,1013427027905683604),(216,9408852907919050186945),(217,1157543864443388040),(219,70126220901799928511668391),(220,105565801275548),(221,122060220711059),(225,67626139557933),(226,134155586871497),(227,95119098552372),(230,127556503576628),(231,11342749748),(233,11611185204),(234,8275485593014081778220100504617026),(236,774711505958502453),(238,1148555356886515887),(241,9445746397716005183696),(242,238715522013962260),(245,262470492295739760873408970758),(248,240188176235980160128348815392),(252,1035923583082487942),(255,1144031413340717084),(256,69823350874141),(265,1153061709118496958),(266,69825498456117),(268,88519209394236),(274,2150175607069564678944540112306220),(277,17614096561584327188257083269163991089),(278,77380661420844620732268706),(279,1436706559140151340),(281,8486403079601895841820),(283,7121168344774156394517),(284,105565801275445),(285,36876259347866505580003372),(286,77077544414130788321607846),(287,9002997515050206601364),(288,102266259734690),(290,35737685041184),(291,8187912261),(293,17114652838),(295,21103705478204341151896856181499871276),(296,1153061709118423233),(297,631425288912419899384035377314),(299,59377990410260),(300,140203236532443),(306,923326994590113926),(311,756658070020956200),(314,17114652711),(317,123706333126696),(318,6376087612),(319,9408852910117939150934),(320,62871743399174749788635270),(321,127556503576740),(323,13825794191),(324,9003002018649834406045),(325,123709958054098),(326,42540001953665783497309183091150479520),(327,16040190086),(337,127006546428066),(338,761165517469425716),(341,8523669551),(342,14295728180),(343,102266460979345),(347,9150233644883486949449),(354,16712007905),(358,851275997957562420),(359,1466420),(360,14362280022),(361,12013690932),(364,945858736420978835),(365,140202833830103),(366,1153049061714428068),(367,869298643609600157),(373,3394583748519789887508),(375,9150598491985956544632),(376,103365100077108),(378,1098981675118002228),(379,1098976176620339252),(380,9002857882567748780084),(381,1556532),(382,954851642225360912),(389,436895898267099168),(390,1639377338934665260),(391,105015374389413),(392,140200551743650),(393,1153027620096721056),(396,9408852906269178601632),(397,123709353918621),(398,1130507421997170850),(400,1044962122311327879),(403,140199276593204),(410,140199679328418),(413,32039854985043498058162180),(418,85771571437601),(419,67075779764269),(420,9002853371271070253108),(421,516148),(424,876630),(425,864795044787617845),(426,105565801119797),(428,851282595698409525),(432,2576168108166656024956687278940204),(434,571992890830880815),(439,8301998720048258031644),(440,1581108),(444,9445746396066402181280),(449,116558702321757),(454,9371959417022582866041),(455,17282053276050488806731322601660006404),(457,14647097636781151133702),(460,119860593467525),(468,80273342496835),(469,9150598488138068787264),(470,972891882211819656),(471,8117549295362765340829),(472,4538394495273078022217),(473,887298196832829572),(474,896305396087570564),(475,950348591616016516),(476,124804368744580),(480,116011362844724),(482,1459212463857246212),(485,68010121097625910757654649),(487,1892404),(490,140203236147375),(497,342312608973602825),(500,4058752127208505663561),(501,896314743211597958),(502,572013783632502857),(503,12027736550504854511622),(509,1144000075715485749),(514,1008885487811174433),(515,1035941177416278150),(516,8486515701484524347494),(518,8043708269823675039805),(519,7121235933955757949020),(520,59379802447925),(528,8523472967),(529,53331481927712),(530,77380661366792630117466204),(531,14295531572),(533,12752142375),(534,574474001996506921287833665669),(543,106115355779234),(544,15053020595190753755202),(546,923326993851793540),(547,127006546477231),(548,13429720628603176452116),(549,932334193106534532),(551,6107603004),(552,986377388634980484),(553,6174498869),(554,69825498619970),(556,490931946432856068),(558,4021755042524284944400),(559,140202431152343),(561,1148544911525945506),(563,123709353599124),(564,8302025744948517314766),(568,76775349870719781284741294),(569,1148548761762906278),(570,66800826302577616448790664),(576,8523489359),(577,468430990793383983),(580,1153027618351874205),(582,38387453479846891496267846),(583,64080447601127274584899666),(586,9408852906269715587265),(587,7637744768020833730696),(589,9150287691928849522753),(591,35738288988177),(592,9150305722821107564664),(593,3837386676580475330592),(601,7121163868115382812764),(602,9408884439714115485872),(603,9002984003701568602245),(609,70125999554385140944257157),(610,9445881507353757843618),(616,8707908162163903733966),(631,123709756612801),(632,127558516842548),(634,1121517267924459668),(638,262472607989688540922607271977),(641,9408812373322977779847),(642,12751806599),(648,9261364524272049627284),(650,4058752127208572772435),(653,4685932398172464201781),(655,1153027620231151778),(663,1121517267924459716),(668,671086927717965897),(671,140200685994144),(672,1013431426018943109),(674,77076142299432356880294033),(684,8043748802220925706402),(685,2007092),(686,123709488177287),(690,69822545502228),(691,9003056050846957731892),(692,9371954914522669105350),(693,633895426113660070443569381512),(695,3837251556495415623687),(697,8302030245798761529416),(699,53332018831392),(701,572024227247915055),(703,17114652870),(707,4543806984795933870967810870640780),(710,534853873785734692589257506961),(713,2150173130585465956269840052797468),(716,1148524019664044189),(721,119989724897865631441428550),(722,123160135106716),(723,8302039254097997709509),(725,572010483352510493),(727,59377990410276),(736,1044888445568688181),(737,1824030971037630470),(743,633893310382795283148564856860),(751,727940178934488086356751859717),(761,103910359081028),(764,8302030241949530955840),(766,123705862881296),(767,75263897394257518854242500),(768,35738289086481),(769,118761551569053),(770,136902620020800),(784,134155922415812),(787,129757942939812),(790,139654352502836),(792,4685945929314257789010),(793,77379554490087315240255695),(794,14905446628856040955950),(807,972894631259349149),(815,972894631594926237),(820,604186074354929992805298602025),(821,235236415746797245701980389408),(825,2040009),(828,9445777924561388830893),(829,2150158270771006118244577152737324),(831,1148544912935469256),(834,69521536635570077278822537),(835,15503843526),(836,14295834757),(837,1148544912062988454),(838,572010484829167648),(839,436895897461628957),(848,1648378493358686254),(849,1648386740299874350),(851,571993587560425658023180025988),(853,9445881498007372169389),(854,1148544913673625776),(855,9408884439714182652111),(856,140203303690415),(858,17114341523),(860,1013428127953821748),(862,68010194893611054184792209),(868,10939777126),(869,1040450275608535175),(870,77078171598925696362324088),(879,572010484694515741),(881,69823350931473),(883,127007083225174),(892,1035949974583173288),(895,16712114228),(897,16443416628),(898,134153036398644),(900,53332622925856),(902,69521204589670402100560020),(903,15503909071),(909,954848889419759649),(910,10537312308),(911,9408965508355497230498),(913,118761551667357),(914,53332622876701),(915,50581897388052),(922,17114341428),(925,2398315442904628437009),(932,1153061708313092311),(942,1148541614735728785),(944,2040001),(945,972895726811005060),(947,118757994406023),(948,11342503988),(950,118211795779636),(951,1787965337157812228),(952,1121526065158439108),(953,1751958533056086060),(955,1842008532686258180),(957,1098976177224319028),(959,50581561843748),(960,77076068417866174941003828),(961,9150287688078344232980),(962,73751559406502079957729332),(963,1144048458656809012),(964,14899929301),(966,1013428677710028948),(967,124807187562548),(968,106113677393948),(971,123705863176220),(972,1008892638194090080),(973,103915594154037),(974,3219749),(975,3252517),(976,436899746289295377),(977,1153045214430691473),(980,3252519),(982,3350823),(983,1769972931565568044),(984,7121298999746992775313),(985,1783483730447679532),(986,14352044320389790793794),(987,1819512527466643500),(988,1842030525603495980),(990,136904768757976),(991,14499618272979467206722),(992,14942340130748496445506),(993,572010484694786101),(994,69823546729544850930417811),(995,990909030104334388),(996,5704687645),(997,783716505988866100),(999,3318085),(1001,73753035303672658330419349),(1002,1013431426018943123),(1004,9445746397715736666272),(1005,127008023060627),(1006,14610298737421724516418),(1008,13758963876),(1010,9408956494009484279928),(1011,3318097),(1012,9445877007603427811493),(1013,127008694149255),(1015,80273342496875),(1017,900800198816596040),(1018,954843394345042004),(1020,864771401797632064),(1021,46733271146501),(1026,1143994578694602878),(1027,117109935079476),(1029,963850593599782998),(1030,1035908187637710950),(1031,1008886589873487968),(1033,1148541614803321039),(1034,657604719426961424),(1038,11007066164),(1046,12885778485),(1049,532373459644927459483718492212),(1052,954848892909838389),(1054,140203236450505),(1055,1433652),(1062,1144037457097580609),(1065,1089588),(1067,15101141125),(1068,1359924),(1069,50581091942429),(1071,4362461201),(1072,7969952814319322701874),(1074,896314193254432900),(1075,262471398990104467996261335084),(1076,1148554254354415668),(1077,9002812794887784079412),(1081,5704917069),(1083,123314344747336099095494722),(1084,7010564445921127768100),(1085,118761685516423),(1087,1035941177416278206),(1088,8560257638483816398993),(1089,1035937876733272169),(1091,9408852909568585629841),(1093,4462617919213631675222523984871477),(1096,2150098844208105591415719610859524),(1103,4021867631414518071340),(1107,109412279820340),(1108,2150098844208105591414070947512326),(1109,136904768684084),(1111,1013428676904665224),(1112,572014332582895624),(1113,8523096087),(1114,8301998720050741059670),(1115,5192928278081047176273927941259398),(1116,38387195144353520189653036),(1126,8560302678878136615108),(1129,4685941398223551012902),(1130,8191327264456939044916),(1132,1117012568181407864),(1134,8486475169637499994164),(1136,9150598488138068492316),(1137,4058752127208774099017),(1138,1153052362061652173),(1141,40545916528959928319303275651009159238),(1143,1116972980930379896),(1151,1153052360450637997),(1158,7248289851),(1169,118761551102085),(1177,9445746394417000456352),(1179,76774095338956944619143184),(1181,463922444504809545),(1182,463924093772251215),(1183,8523595838),(1184,51682885672982),(1186,77078024029469556333707426),(1187,69825297276990),(1189,3837386678229943779335),(1190,1071986468787331217),(1191,1071984270166614182),(1192,122060220711091),(1193,66498963579883003948712076),(1194,51682885394454),(1196,8523579452),(1197,123709488226505),(1198,119305065365576),(1202,274854729019115366590001463342),(1206,119303454752840),(1207,119303454769224),(1209,127008023134409),(1210,7933005284632488460420),(1212,9445881489758954471581),(1213,1182081070102560498963226379280519164936388631),(1214,999917878962102407),(1218,1153045214430568608),(1221,17114800344),(1222,262470492037476332793191841836),(1224,67103426741923787264565410),(1225,74961886858864553395634249),(1226,1458239),(1228,140202833797265),(1230,17114341554),(1231,105007722922016),(1233,3837359656632313847816),(1234,54432000286740),(1235,9371648620261259255829),(1236,119305065381960),(1238,3837359656632179826705),(1241,954851638131720256),(1243,88521222914112),(1244,123709957939393),(1246,127008492937417),(1247,123709353599112),(1250,382843355748802580),(1251,1144045712428294318),(1252,1148546011037573282),(1254,7010564445921127768072),(1255,163),(1256,67076719288349),(1260,972888031169249425),(1262,1071984268421759057),(1265,17114341542),(1266,9408852909568585605265),(1268,8560262140434176311432),(1270,414377898989232148),(1271,572010484829143110),(1272,1148544905082757202),(1273,8302007727800557510816),(1274,436884902143926289),(1275,69823350833184),(1276,3837386691974174941191),(1277,12818833505),(1278,2150190453584585897409895756611588),(1279,9002970490152766119957),(1280,8523595841),(1281,130300315705397),(1284,572010484829167686),(1286,2150175606767148711559750597574688),(1290,53330676531248),(1292,436900846605959197),(1296,8523710556),(1297,604184865207614306663943946248),(1299,1117003218305491064),(1301,463918595878494230),(1302,1148545463832027298),(1303,1153052362061512877),(1304,554003234286264358),(1305,140751247319216),(1306,1148555905367113890),(1307,35737685065760),(1308,114905475416096),(1310,35738154770449),(1311,140750441693341),(1312,8559672094107072110613),(1317,16845873244),(1319,4686017986908497043529),(1320,32947139699609123953328172),(1321,9002984002601855647813),(1322,81919790981188),(1324,53332153114692),(1326,67074571878445),(1327,58337681351883070110957725),(1329,59379802611732),(1330,15906349183),(1332,6174695484),(1333,50583239688252),(1334,382843355278901268),(1336,71333560125763489279221905),(1337,108307600261140),(1338,69825297104947),(1340,3959857188),(1341,53332622876704),(1343,9445804950007846592688),(1344,53332488560657),(1345,69823350931488),(1346,139652338819167),(1347,572014332448677958),(1348,62870636653085369849487502),(1349,51133398310982),(1350,14831550515),(1351,50581561843732),(1352,98410317651988),(1353,572024229798355023),(1354,69825498357789),(1355,516147),(1356,7674624745370176069774),(1358,35737685065757),(1359,140202431144134),(1360,8523620414),(1363,436896998315434013),(1364,16712007895),(1368,382841706011574301),(1370,1148544913472233662),(1371,1035941177416278183),(1372,53332488675393),(1373,127008761307337),(1375,864776894657568821),(1376,67626274054214),(1378,53332153114656),(1379,53332153114689),(1382,69827176357953),(1383,53331616145440),(1384,47834460299284),(1385,47834460495901),(1386,1153052362061488304),(1387,1013427027099844741),(1388,4058752127208035762198),(1391,1144019870415167654),(1392,66497856833787026402869393),(1393,16443228326),(1394,1144031959606591520),(1395,468400752277233669),(1397,118761685827731),(1398,17614380569785721819540063253036343300),(1400,69823350775825),(1401,139653010940109),(1402,8523595823),(1403,954875284611965065),(1404,13356122247),(1405,314470321470415540720478142508),(1406,468430991665971238),(1407,130857454854310),(1409,1035943924047560838),(1410,118758464290951),(1411,67075914219597),(1412,134156258173092),(1416,9445746394417134690464),(1417,77379554476576516559077533),(1418,1035946126091026566),(1419,38387896246746154290192452),(1420,69823804758733514997424190),(1421,12818833502),(1422,14496825477),(1424,69825498677313),(1425,139654687866952),(1427,463922444504735766),(1428,35738154827823),(1430,140200686010534),(1432,1035937873579024425),(1433,71939646596776410226475208),(1434,123709487841416),(1435,8523538494),(1441,15503769766),(1443,86321596080264),(1444,118759202488455),(1445,1918587496001439842308),(1446,4058752127208035786790),(1450,1148541614534877394),(1453,69824693149725),(1456,8301827554674377588872),(1457,8523538497),(1458,32039928803546089866297350),(1460,29140413947945),(1463,2097401),(1466,1153061708312854707),(1467,76775349870719781553152165),(1470,8523726910),(1471,9445881505702812680354),(1473,6510329885),(1475,1040455223679312073),(1476,123314344693284656625762348),(1479,17046528094),(1480,14942340133497879494722),(1483,118211795378312),(1484,88859885128365020432375848),(1486,73752592523266991143714902),(1487,468430991934496847),(1488,831924723608170158329017245737),(1489,140202833797267),(1490,105016045478050),(1491,7010231179002033922121),(1492,53332488708128),(1493,572014883949437010),(1495,262472305979648617592566333456),(1496,972894628239089800),(1497,572010485097603104),(1498,53332421550112),(1499,9150557926050917040248),(1503,8523595835),(1504,69521167628593071469396052),(1505,53332018855968),(1506,876604),(1507,1153061707238965410),(1509,77078245336349749439611014),(1510,69827176046639),(1514,32038895664264827462058000),(1515,262472305868950137102397882384),(1516,262470492148165809933201719312),(1517,1751958533525987372),(1518,468430990793400358),(1520,6174416941),(1521,6174548027),(1523,3837386691975651647561),(1524,3837386691975785865248),(1526,65289927264474607922684049),(1527,572010484829118496),(1528,1859774),(1529,954868684588482621),(1531,1148544913740849353),(1532,8560194582591139094664),(1533,4685941425714831745097),(1534,69823350923296),(1536,4362559520),(1538,1148555359436914878),(1539,14966317118),(1540,1148520720860758178),(1541,572010484829167645),(1544,9445804952206936744081),(1545,1144020420103487504),(1546,1148541614467727558),(1549,604182447060917304153515196564),(1550,50583239565331),(1551,122105418783588687511167017),(1553,4095636594410358423596),(1554,122407650382625127550009410),(1555,1148545463832297638),(1556,14905446628855839596585),(1559,1148544913472413897),(1560,1148548762098712766),(1562,68010121102126211715899494),(1563,752158315127275528),(1564,50033618231368),(1567,292763115857453076),(1568,116004651442244),(1569,113261375807631),(1570,1117012568382709880),(1571,129757875970212),(1572,9445746397714998100125),(1574,67076383842349),(1575,127008694264015),(1576,53332622442525),(1577,17114325164),(1579,1040450275608510599),(1580,1153027620096704657),(1584,32989308690452),(1588,8523726942),(1589,66498484090639526938181777),(1592,119861063303365),(1595,468430992672694351),(1596,1765480330611507246),(1597,2398355985747239239697),(1601,1148538315999994054),(1602,631416522428763731119649030182),(1603,67077457584181),(1605,1008923424519667808),(1613,35738289086493),(1618,127557107744932),(1620,118759202390151),(1622,8523620381),(1624,118761685827750),(1629,1153045214430568605),(1631,62870636653085369849487496),(1632,53332488675408),(1634,3837386689776091471910),(1638,53332153073729),(1640,2089209),(1641,87971467501701),(1643,118761685950662),(1649,50581897322528),(1652,6510256195),(1654,1153061707843354835),(1655,77380661366798127675728034),(1656,292768063793995808),(1658,990910679573217428),(1660,571992889958408224),(1661,9408884439714182586569),(1662,1153061709118496990),(1663,1144000075715584033),(1667,864776896872185889),(1670,17614238560735380151424584671998345233),(1671,7674566190327676338225),(1672,7969930299079227113617),(1673,8117540273316546453637),(1674,119859586490514),(1675,118761685926095),(1677,1153027620231053457),(1678,136904097587413),(1680,9002984002601856114836),(1683,53332488618063),(1685,999917878962151559),(1687,122060287959206),(1688,292763116192899092),(1690,70125667499474967975755911),(1691,118760745992327),(1692,8781713156154913759408),(1693,77380661308244735987212496),(1695,1013428677844263047),(1697,69826371108911),(1698,2040033),(1701,53332622811168),(1702,9445746397715736690881),(1703,122060489294039),(1704,35737685082148),(1706,1121517267924459677),(1707,7563957791726800871560),(1709,436884902144081949),(1710,1360019),(1712,97926828689898649003040838),(1713,53330676531260),(1714,11946737727),(1715,123708548628676),(1717,53332018757692),(1718,14497128581),(1720,118761685328007),(1721,8560302678878136598664),(1724,2040021),(1725,2040023),(1726,414377899861377029),(1727,67076383744045),(1729,53332622778385),(1730,74961665921338909939368081),(1731,123709958054086),(1734,119311306784854),(1736,46733270949908),(1737,136903760986196),(1738,1315075283132653589),(1739,8486403099393105141824),(1740,2150098845719447346883892655210500),(1741,35738288914461),(1745,4362584093),(1746,69521536667095274670841990),(1747,9371981927318366920809),(1748,140202833797318),(1751,990910679573217437),(1753,1116979029250982008),(1755,104465551138951),(1756,1153061705090981983),(1758,140203236270242),(1759,69826371133527),(1760,53332153114644),(1761,200118431686700),(1765,292763115588919313),(1766,4464607518428148318249),(1768,1144037465621504206),(1769,69825498456124),(1770,1153045214564909201),(1779,1062977068563013765),(1781,1008926177124515936),(1783,53332622712861),(1784,122060287959187),(1785,7969961802832651796612),(1786,9445746396616157954241),(1788,106114550431906),(1789,572004986935435337),(1790,35737148137504),(1791,968384431541878929),(1795,414377898989232157),(1796,46733271146525),(1800,53332622876737),(1802,120960574890117),(1803,7248240693),(1806,53332622417937),(1808,53332018872340),(1809,118207835963539),(1810,67103352950414751847989380),(1811,1783483730917580844),(1812,7896071221203576725568),(1814,972895731106242695),(1817,71335183601388607151308932),(1819,105007723020320),(1820,59379735519302),(1823,436895898468065297),(1827,87971467427973),(1829,140202833797333),(1830,69823350874160),(1831,9371959419221404950654),(1836,14905541226988472623148),(1841,101553347930352102320373776),(1842,292768064666411025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2614020 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169401d846f0b0d 0x16cc2de817883af 0x22742de80b902f3 0x9bc2b88895111e) (w 0x67c44d88830046 0x228444980fb0082 0x2e602388990206 0x227405c80351119)) (q (w 0x22640118895111e 0xe4c5b24035808e 0x8c2d28040808f 0xccc33540b98bca) (w 0x17dc2f8888f08fe 0x3ee0c480410ae2 0xb3c081cc530601 0xeec52a82f8833f))) (q (q (w 0xb340cf81cd03a6 0x19bc5c487b904d2 0xb3c2bb8ce317c6 0x17dc23f80fb0ab6) (w 0x215444e81890be2 0xd40208571111e 0x8c44a80a51146 0x3c44640a58172)) (q (w 0x2262007c035014a 0x25a052c00f04f6 0x2264020859f0b2e 0x34446e4097801e) (w 0x56458185d70b52 0x10401188550df2 0x22642ae8533029a 0xd40528897001e)))) (q (q (q (w 0x8c4ad80968047 0x3c44c80a5112e 0x196c2b7400f806a 0xd62e888d88047) (w 0x1063ee8bd70b45 0x120434e85c70919 0x2960c385f0812f 0x3a05cc00302c9)) (q (w 0x3ee19180ef81de 0xca45f184f718c1 0x8a6191878e839b 0x892126c5710849) (w 0x12d2112ca0d159e 0xc5c1a9426f8cba 0x1054010806484f7 0x1245a540658836))) (q (q (w 0x8620d84150042 0x582024c58114c5 0xe6465241d783ae 0x14dc2e742f38022) (w 0x73e0e7800e85f3 0x3a184c1a31309 0x1c3c2b4432d8446 0x2d0c59843418802)) (q (w 0x20c406c88508687 0xb4c17b434d9206 0x1b9c35342d381ee 0xd4e001845485ef) (w 0xd5e47a84551205 0x14a21adc1a10ecd 0x273c16788650782 0x24fa1cbc00b0026))))) (q (q (q (q (w 0x1bc417a43998b6e 0x16e448342f58dca 0x211c0bf88268737 0x244420417f868a) (w 0xe86048890e873f 0xefe2e3848111d5 0x221e0c06f121d 0x369c00443c38cae)) (q (w 0x1e400743cd9272 0x167c2648df480f3 0xf6643d8b1487a3 0x3a1fac10508cd) (w 0x162439b43fd8cea 0x140c6f943ff867e 0x271c47f4401939e 0xc1409683730722))) (q (q (w 0x135c09489cf0366 0x335c68b8af312ea 0xd6c20085231c5a 0x273c6f98129034a) (w 0x2e5c3b18c57172e 0xd6e6c188108367 0xbda10fc21f001d 0xbde29d85130fb6)) (q (w 0x1a9433f846314fd 0xdce32e875b0afe 0x1c3c32e8ad51bd5 0x118c3ad86a50e92) (w 0x33ec0b7439190ea 0xe4443a865d06e6 0xdd43a586ed0dca 0x99a0b7c75b0d4a)))) (q (q (q (w 0x14dc24a44018572 0x33e01380ce8807 0x211c1528b351089 0x1f2c32981811086) (w 0xacc0e38223100e 0x21c0be82cf0462 0x88e0c489cf064e 0x5f408380830241)) (q (w 0xace0c28814854b 0x1bfc38188e10aa5 0x2fc092808d0f02 0x5fa20dc2fb0242) (w 0x4943c0841b0a6e 0xa9415982fb01ee 0x6043b4817d06fe 0x23820bfc9cf0446))) (q (q (w 0x42c4238da90a9e 0x17458281210e3a 0x20fc42c81f900aa 0x5f40c4817f0302) (w 0x3dc0c0801c82ff 0xf3c0bf4223820e 0x14dc0c088e0854b 0x492159c5430a9e)) (q (w 0x2d24111441b82fa 0x5f416782b30836 0x20bc00a88228447 0x156c3c342b3904a) (w 0xa941bf841b8e3a 0x62440742238446 0x10160c48404883b 0x6040c4841b108d)))))) (q (q (q (q (q (w 0x88e152837f0446 0x247a152c3dd077d 0x134c688441b879e 0xece4e783b2883f) (w 0x1c22212c7591a75 0x19f4007442984fa 0x9fe2eb827e885f 0x5ea11bc23706e1)) (q (w 0x654669417b832a 0x6b63ac81ac8873 0x572087c443021d 0xddc0cd415d8a6e) (w 0x7761bb81dc8337 0x13121bbc9cf1bf1 0x1a0444f443d8eb2 0x11ae1b888d488cf))) (q (q (w 0x21aa236c55b0acd 0xecc41944778666 0x1206341896488f3 0x2fb2242c68114a1) (w 0x9c4088448d8a76 0x9607380248223 0x15ea073c581175d 0x6542c644918e2a)) (q (w 0x25e1f38096892b 0x1b943bd831d05e9 0xac400742f58de2 0xad615a800e8563) (w 0x3a0e4c1c9001d 0xaf400741c7838e 0xafe15f800e857b 0x3a18ec671001d)))) (q (q (q (w 0xb0400744a98cc6 0x836106800e8583 0x3a154c2a9001d 0x21c00742a7854e) (w 0x22e045800e810f 0x3a046c08d001d 0x1d400740838106 0x1f603e800e80eb)) (q (w 0x3a10bc217001d 0x7a400741e783ce 0x7be0f7800e83d3 0x3a0e5c1cb001d) (w 0x83c00741d183a2 0x846108800e841f 0x3a0f6c1ed001d 0x86c007421d843a))) (q (q (w 0x3e110800e8437 0x7620fcc1fb03f1 0x7ec04741d983f6 0x7ee2d68e10811f) (w 0x203c60a8a011009 0x8861db83b51c22 0x1d6c4e489790039 0x14dc6f585e10e4a)) (q (w 0x16b42258451088a 0x14a42d682210ff2 0x1fd46f983b7076a 0xcf404f8154895f) (w 0x12ee2ba8ba8813f 0x12bc32e866f1629 0x131629988cc895f 0x135e2ad81cf0c51))))) (q (q (q (q (w 0x17dc25681790be1 0x2c84402857f101a 0x6241da83a90fde 0xf3c406417988f2) (w 0x1ae43fa858b1172 0x5542068329066e 0x10f440283671442 0xea41bf8179101e)) (q (w 0x13c42258451088a 0xecc2ad86230d22 0x1fe20bcc4af0772 0x7620bcc17906e2) (w 0x1dc4314825f84be 0x267440243298df6 0x37cc29b8deb02ca 0x1fbc37587010fea))) (q (q (w 0x112c22884450752 0x18a412f8622881b 0x170429b880e84bf 0x1fd420687f91be6) (w 0x12bc0bc825f0e02 0x19320bcc3b90766 0x139e406840d83de 0x13c625783b50772)) (q (w 0x1f2440780b50039 0x2f041d487ef02ca 0x18bc20583670ff2 0xee41d984af09ae) (w 0x361a278c17909e2 0x24fc40785ad076a 0x3a278c4f11542 0x16643fc4503857e)))) (q (q (q (w 0x1fd43e48221003a 0x14a410685ad0a62 0x5944028c53060a 0x1fbc6f985310fea) (w 0x135c1db83b50752 0xee41d986290396 0x17043fc4221895e 0x594402899d0a13)) (q (w 0x88437587010fea 0x12bc26b83a90fde 0x1032110c3b90766 0x72c141440d8772) (w 0x19542788805087a 0xed41d9840d101a 0x196c0bc4283895e 0xa0e4078283081b))) (q (q (w 0x13c62578aa911dd 0x107406484791471 0x1fcc262853b1bd6 0x11141da83b302f2) (w 0x1fe4257844b08a2 0x5dc40240c986e2 0x30d44068deb17ee 0x32432d86570fe6)) (q (w 0xea43f783710ff2 0x112c22884450772 0x16b405240c989e2 0x107c7128581102a) (w 0xecc262853b1bd6 0x112c2288445076a 0x107638087f5095e 0x97c20e840d0fe5))))))) (q (q (q (q (q (q (w 0x12bc1d983b90192 0x88414140c989e2 0x10d2110c0c909e2 0x8843f9853b011a) (w 0xed41d984af0192 0x10bc0458bf88193 0x88604888c28117 0x7b43fc42839182)) (q (w 0xc743808628881b 0x107e08c832c883b 0x11e60cb812d14bd 0x38fc00e81e70a12) (w 0x129440788150396 0x359c045832d001e 0x1fcc26b808d0866 0xee41d986530caa))) (q (q (w 0x22e3fa89cf076a 0x202a21ac5470869 0x28d409544af8192 0x18fc016869b0eb6) (w 0x7419f81b502aa 0x1a442d787f908f2 0x202c26884d707c2 0x79c4068b150caa)) (q (w 0x6f41dc81cb03de 0x76c279844b08a2 0x84421a87f3041a 0xecc0da83b5041e) (w 0x17fc2a487bc886b 0xedc1d9843511de 0x8440da8451088a 0x1fe415f808a8423)))) (q (q (q (w 0x202c00486570b82 0x2443fa80c90cde 0x73c1e1880a886b 0x7ec29043c38192) (w 0x7ee004880b0a76 0x2443fa84350785 0xee41da804b101a 0xed41db81fa8787)) (q (w 0x194c32b84d683f7 0xecc1b887f903f6 0xee41da804b101a 0x1b1c35d822c83f7) (w 0x10cc3fc86e50d2e 0x2342e086290c4e 0x20341d986530cae 0xf0c1dc83b50096))) (q (q (w 0x2425741fb83f6 0x1d6c28f41fb83f6 0x2443fa422d86ea 0xdd428f41fb83f6) (w 0xccc11687f88787 0x2dd417f422d8646 0x72c62983048867 0xee41d9841d0422)) (q (w 0x1dfc4ff82ec886b 0x1cc4389812a895f 0x1a4436286b70d2e 0x97c25781bd0c56) (w 0xecc1168701086a 0x4ae4e783b70772 0x3243f98bfb1015 0x20144e786570122))))) (q (q (q (q (w 0xc5c1ac412b8256 0x6943b283a7074a 0x34540ab422d8636 0x15c439b8323073a) (w 0x7408281970a1e 0x28c116880f07fe 0x1fe415f800f010e 0x1a541db84510b5e)) (q (w 0x6f410881cb0d22 0xc7420e8623036a 0x28e1dc83b30e02 0x202c05189cf02f1) (w 0x5e604887f282af 0x196c0bc415782ae 0x55e051815702f3 0x97c32e812b1019))) (q (q (w 0x28c1dc83b30e02 0x7940e08aec8257 0xcfc06f82ed05ce 0xc6c2a1801d0a1a) (w 0xedc1f0812b101e 0x97c32e89cf101a 0xea404887010fe6 0x5e41dc83b30fde)) (q (w 0x1fe200ec1570146 0x15c43b6880b1572 0x14342a187c7101e 0x1c0c1b889cf076e) (w 0x761d9801d0216 0xecc051c31d09ad 0x2884402412b8772 0x188c40686910afe)))) (q (q (q (w 0x242c086530cae 0x3241e5880b101e 0x1144225812b0ab6 0xecc4e783b5088a) (w 0x4ae00e87f50772 0x59440286c903f5 0xea432b865b0fe6 0x55e00e87f50fde)) (q (w 0x5e640589cf0191 0x743fa81570012 0x203c00a817882af 0x55e00e87f502ae) (w 0x1fe415f808b09cd 0x202c00486530b82 0x743fa83b90192 0x55c4e783b50256))) (q (q (w 0x203c06483ca8117 0x1114228844b0116 0xb1200ec01d139e 0x2c84402408b87fa) (w 0x1d843fc87110ea6 0x17fc3fa858107fa 0x11441d983b7088a 0x23bc045880f139e)) (q (w 0x334440240c9803a 0x1fcc095c3e11412 0x32429e85511016 0x22c40785ff0fea) (w 0x11141db880d0766 0x23bc00c89cf08a2 0x4ac3fa408b803a 0x1524405880f0fe6)))))) (q (q (q (q (q (w 0x203429e854f0aa2 0x32600e88ef0032 0xecc04583b90651 0x23bc455801d11de) (w 0x23bc33680c9003a 0x12a4613401d803a 0x1c04315408b83de 0x11fc13e81f08193)) (q (w 0x6745b0412b8bee 0x357400e41578582 0x5e2019c03302f3 0xc8c133419d8106) (w 0x7ee0f6801c836b 0x6600c87611191 0x84615a82a90481 0x221448089a91321))) (q (q (w 0x8b622684430a26 0x32c213ec5810821 0x36cc1fc82c583da 0xbb6046853b024e) (w 0xca6046842f086d 0x20c03c821702f1 0x85e0f6843282f3 0x2cb201ac5d50069)) (q (w 0xf4c31343a983de 0x51c46043b38d2a 0xee65c887b6876b 0x14e0658053018d) (w 0x4921e9c1551239 0x20c56b43fd81f2 0x4a4282801c883b 0x10d62a186028867)))) (q (q (q (w 0x110e1f08afd1455 0xc0c1ae86f51631 0x112e0f78445860a 0x113609480790039) (w 0x514000806b0bbd 0x365417340018f52 0xcac1648a7908a3 0x7223fc79d0f5e)) (q (w 0x2c7443d84af81ea 0x13460cb84c5824a 0x26ca26bc1c90435 0x20c58e81270212) (w 0x13c61b3851a89cf 0xc12284c0790365 0x345c43f450d83da 0x1fd2287c4e519ae))) (q (q (w 0x139c43d81290d0a 0x4a228cc9071366 0x35c4257451b810e 0x7e2257c129024a) (w 0xb5c6ae830106f6 0x23403d801d0fb6 0x149a290c127010a 0xfdc37b86f3047a)) (q (w 0x4cc16c423d92e6 0x37ac2ee85228267 0x241c48984e508be 0x244c08284e50152) (w 0x1c0460d42d9920e 0x152604888f88a6b 0xbfa2a5c6f11339 0x1e140dc82ff83f2))))) (q (q (q (q (w 0xdc416782ad1952 0x6a20dcc7030216 0x153e0938125010e 0x2a422a8c0831245) (w 0x3e40858865067e 0x335c2a8854f01be 0x153e1bf884710ea 0x6ca2a9c1ed13c5)) (q (w 0x139427988c709ce 0x2c6b881b289cf 0x374467a455789ca 0x2c27285088abf) (w 0x7665bb81d88a13 0x15860f68c8b024d 0x8422b1c42f0a06 0x159e181800f05aa))) (q (q (w 0x15be1e4866f13d1 0x6722bdc499156d 0x1c0c316458383de 0xc0414281f88b0f) (w 0x3a142c2d71aba 0xc3e1828303061e 0xb5418281e70481 0x213219ac3350622)) (q (w 0x16363b088c719a2 0x2ff45f1803f0445 0x10407085928b33 0x16640a18c29189a) (w 0xfb454387c10ffa 0x25c004871507c2 0x241c2a4892111be 0x3862c689250012)))) (q (q (q (w 0x109a0a1c549120d 0x92451b8599839e 0x1040c588df090a 0xfb4483833902aa) (w 0x50c1f08a87012e 0x2449088df01c2 0x1212070c58d124a 0x3842c98a21189a)) (q (w 0x50c1f083ed150e 0x237c04b80090e2a 0x3862c689251242 0x163449280090285) (w 0x1eb42e58b988493 0x164e1f68a870882 0x25c49088df07c2 0x15862b0800e8b47))) (q (q (w 0x23e44b6808d0ac5 0x249400489070b46 0x158e07088c70b1a 0xfb43ee85cb0289) (w 0x25c12483e1150e 0x26322d1c92111be 0x106410581df1742 0x7040358a79040e)) (q (w 0x237c49087b50fc6 0xf841f68a870b46 0xdc42b180970492 0x2eaa035c0e1118e) (w 0x23e4048890709b6 0x1634492806b0caa 0x3860e7881c80d7 0x1ac48f85cb0895)))))))) (q (q (q (q (q (q (q (w 0x112e03c819c8493 0x247a2b1c06b0835 0x121c6114445888a 0x158c4aa851d16d2) (w 0x172c5df8af518d2 0x203a124c06b0492 0x90c16b87b70b86 0x45c08a82a30602)) (q (w 0xd7422281f70492 0x2cdc57a8bbf118e 0x21d446f85cb159a 0x1ac48f87151242) (w 0x456043812080d7 0x1c744838ad1108d 0x384124c0df0216 0x1116111836319e2))) (q (q (w 0x121e0f784a9001d 0x158e19681cb0669 0xa5c4138087063a 0xccc59488750522) (w 0xa5c1498b28852f 0x249c46384450666 0x2d342a4444580d6 0x16344928009120e)) (q (w 0x3ac2c782ea8b47 0x5bc49345a5867e 0x16c622285a980d6 0x1a6c3ad854b0e95) (w 0x195c1ba85a30a97 0x24942d8891f03be 0x111403589270b1a 0x168c0ed89e28b63)))) (q (q (q (w 0x111403589270a96 0xcb40e583768a97 0x195447c808d057e 0x1634492854b0ca6) (w 0x247c22285b104d2 0x1114035892706ea 0xac404184d68a97 0x1bdc16b8945003a)) (q (w 0x154c0f786eb0dea 0x11142d8854b0752 0x1ac493887504d2 0x11161958c608753) (w 0x1d442d68cc50285 0x1bc40ed85a30d36 0x249c1ba899d13c6 0x247c32b800900d6))) (q (q (w 0x50e2c689250b52 0x11ce23985ad164d 0x76c03589e3124d 0x211c0de85a489af) (w 0xafc4838979065a 0x21d4329875b0122 0x2341b8806b124e 0x244483454b8286)) (q (w 0x249447c854b0012 0x2f74172454b8b1a 0xf8426b832d037a 0x16a448f854b0caa) (w 0x1d6c4bc8847067e 0x1ac493814310ea 0x135e2c6892506e2 0x722a5c1430639))))) (q (q (q (q (w 0x135c03c80830d6a 0x50c03589270a96 0x31e20a1c143057e 0x168c49d847f0916) (w 0x135e1d4806b1242 0xb3c26b808b123d 0x22e03589270dea 0x247c64584d701c1)) (q (w 0x22c18181ef03da 0x16344928009120e 0x1ac49383350486 0x7bc57f408b90ea) (w 0x33a070c4a90d4a 0x368c17282e7022e 0xc0c199835d058e 0x231c0048859060a))) (q (q (w 0x135e2c689250286 0x135c0ed8afd0115 0x249c070891f07c2 0x110c48f408b80d6) (w 0x2f8a221c1db03de 0x90c3df87af0166 0x11cc3518c531002 0x2c9c34d84e10916)) (q (w 0x11ce1f08ad91456 0x110c23980e1123d 0xea449088df0116 0x1ac4938143118e) (w 0x23421785608117 0x241c04588f912da 0x22e2c689250012 0x195447c808d0ac5)))) (q (q (q (w 0x194c43a81ef123e 0x110c225800e8887 0x1634492808b0ca6 0xcd2007c06b124e) (w 0xad4035892710ea 0x5b41c3400f801e 0x22e515893b02ea 0x15fc34b8a351795)) (q (w 0x92c0fa81f7188e 0x144c43a808b123e 0x1ac4938143118e 0x247a0b6c09111f2) (w 0xccc0b641758116 0x21e20b6c143118e 0x119c12182990622 0x1dfc53c82c708ca))) (q (q (w 0x5d2221c3331aa2 0x110c0de8175988e 0x1ac49388750d22 0x50c46383330752) (w 0x3c04888f90cb6 0x5d2221c58d124a 0x6f40b68c530d2e 0x24447c84430b5e)) (q (w 0x231c199806b124e 0x35820b6c9070286 0x247c5988c7707ce 0x311c3e087cf11f2) (w 0x1a4423287fd0122 0x321c399830d037a 0x1b742708d5116d2 0x241c0b686e10db2)))))) (q (q (q (q (q (w 0xccc007892111be 0x16344928143118e 0x6fc170823a82db 0x90c51a871e82eb) (w 0x5d453c846703ea 0x5d648f88750e52 0x16bc48681bf0771 0x162c28b85ad02ea)) (q (w 0x92c2bf8a6b07b6 0x195c48f8a410d4a 0x5b400484db0ca6 0x249c49088df0666) (w 0x231c00783a900d6 0x1ae2c689250286 0x3c0b6c6570835 0x2fa0bac58d124a))) (q (q (w 0x241c38180df0286 0x163449281750012 0x92405f406b80d6 0x2448387030286) (w 0x5d62c6892502ea 0x187432e81db1445 0x1194233423b8496 0x30fc12b8a8f088a)) (q (w 0x3c03581750666 0x3e0a188c70752 0x87a035c6d70e61 0x7b403e8143861e) (w 0x231c1c8891e82eb 0x31c40644249924e 0xdc41738237120e 0x2674163837517e2)))) (q (q (q (w 0x8de18e832c8193 0xe9412d82630191 0x10fc12085db0bba 0x1bc416a81dd04a2) (w 0xc8c43a8375133a 0x842064c8750786 0x140a106c20d1812 0x1f603e842f03da)) (q (w 0x15412081c70659 0x1a940fc41c783d2 0x267437881dd0e96 0x66a0f4c375060a) (w 0x96c11b419b8f36 0x2bac2bd8df08423 0x47c0ce801d04a3 0x7208fc0790106))) (q (q (w 0x4600880170036 0x1b5200bc8a708d5 0x6e18e8697056a 0x189a170c4bd0c65) (w 0x721c8c31d039e 0xea65d188570aba 0xe4663886950721 0x94a1dcc65d11c9)) (q (w 0x1a9425a8253945e 0xe9e0d283a687cf 0x100e20182db0021 0x87220dc4bd0d55) (w 0x6c400841c7838e 0x6c62a181a51266 0x110e2ca85d30c25 0x42235c5431a99))))) (q (q (q (q (w 0x1654008448b9266 0x11ac4998611097a 0xbfa235c543034a 0xafc21f800b05aa) (w 0x2e1fe83a50866 0x6941fe841d0899 0xde424542ff8a86 0x27321bcc52b1622)) (q (w 0x10fc56b82d500c2 0xff41d284330522 0x96c623441d834a 0xf44008443384c6) (w 0xf460d28b111626 0xe1a226c66f0cf1 0x1892245c2e7152e 0x20c00e44d78396))) (q (q (w 0x7ea2a5c0790a57 0x152a187c30f0392 0x3dc05f455d85ae 0x216408381fa81ef) (w 0x86a0fdc0f7017e 0x32fa03ac1ed00ea 0x38a4461421b810e 0x15ee00789128ac3)) (q (w 0x19607284f700c9 0x152c00e81c9046d 0x726180850d05ae 0x160411bc12b0be1) (w 0x4aa2c6c0030666 0x16342c085f101f6 0x7ea07dc1890006 0xeec2f9412b8ab6)))) (q (q (q (w 0xc740e7846d05e2 0xc8c06f81d683f7 0xeec01d8d6b0a02 0x300411241d78b02) (w 0x28dc211838704da 0xccc46b890b11ea 0x62443683350486 0x71c295832c85e3)) (q (w 0x1c743e583490552 0x73c2ad82d3063a 0xe0c5f98236838f 0x21b40e3823791ae) (w 0x3ee07d82f10312 0xb04043885d0ac5 0x16042fb84b11036 0xd5413342a9863a))) (q (q (w 0x72c313803b03ae 0xee18e82b50d2e 0x349a133c85d0669 0xec13342f1894e) (w 0x230c46082a902fa 0x8a46c8403b81f6 0x7ec41d80df0fa6 0xc740e7855b038e)) (q (w 0x3ec461885d0076 0xad41ae81c88077 0x101207dc875066a 0x10c44841c7810e) (w 0x71c09080df0f32 0x90c07d838702fa 0x248446f8297066a 0x211c19987fb10ea))))))) (q (q (q (q (q (q (w 0x241c09588c70f92 0x8bc1b6403b8076 0x6643ec801081f7 0x1d6429b82db05c2) (w 0x2be420341c78bae 0xa2c6c382e10dee 0x7262eb87590a6e 0x1c841e541fb8076)) (q (w 0x8a63ac80ad0e9a 0xacc043809b02ad 0x2f1c114835d0c02 0x273c3ac87071892) (w 0x6c19a41578332 0x1d640ab827f0992 0x7ec3e4836f139e 0x28a0abc03b002a))) (q (q (w 0x1bcc264842508de 0xb6c1708b550022 0x175c0ab87590a6e 0x5400340a38076) (w 0x28e01d81570146 0x9dc2398117071d 0x238c31e802703b6 0x1b742718d5105ce)) (q (w 0x4ac199808b0dc2 0x195446b890b0e72 0x24240fd890507c2 0xeaa013c0a311ea) (w 0x9c01d87070392 0x129c5f385ec804f 0xc3c196403b934a 0x1ad418e854b066a)))) (q (q (q (w 0x9e01382bf139e 0x107a051c6971c65 0xcd421782b50396 0x2344e781290a42) (w 0x95a0abc0270a76 0x17020e4c44508ce 0x55c013857b085e 0x664046812883f7)) (q (w 0x15343e4836f045f 0x8be2a6822e84af 0x55c0fd8257004d 0xcec4398cc083f7) (w 0x29646e0893d0052 0x136c465840b1872 0xeac46288c70b02 0x9c38381fb1192))) (q (q (w 0x63c11b402982ae 0x19ea0fdc8c31086 0x1c246008387173e 0x33346a58245146e) (w 0x235c485839b0312 0xa8211bc333120e 0x2f6c13684ab0f76 0x28dc60083870456)) (q (w 0x33346a58709048a 0x235c485839b0312 0x24142058333120e 0x8343f0422b9186) (w 0x2b42e983cb1466 0x1d6400d8c53178e 0x55c014822b099e 0x36a2014c027139e))))) (q (q (q (q (w 0x5e4e785d7002e 0x1ec2014c0290255 0x5445a412b857a 0xcb412d833482af) (w 0x9c15f842f011a 0xa43ad89cf0786 0x6942b588ae804f 0xa6217808d0a9a)) (q (w 0xc840f785830285 0x34ba106c4a90c3a 0x1324008422b8a6e 0x33f437683e70d5e) (w 0x95e12c87590bae 0xe1a12dc0e1004d 0x8a133c389183e 0x654635429783c2))) (q (q (w 0xaa61c988908543 0x22411e81f70501 0x230440d809d0a76 0x1c6406941f79076) (w 0x114c3d9423d8656 0xb6e0018c1d0ede 0xb3c111899f0601 0x25f408383b68677)) (q (w 0x14ec29185211be2 0x20ec38e8396820f 0x20fc42c818303f2 0x14dc00b434986e2) (w 0xd565738d7c802f 0x28da1b6c4230449 0xdd468d438f8312 0xc2c56787c0876f)))) (q (q (q (w 0xac5364407976a 0x23e2015c1c101da 0x10c14b87991bfe 0xd8c1548e26852f) (w 0x814163842a88db 0x8a215c1bf16d2 0x247c6ff88f904ea 0x11b402182970f32)) (q (w 0x62420288470856 0x1fec1c5800302fa 0xccc12d87c906ba 0x23e213ac51306a2) (w 0x196c48f8297907a 0x96c1c782750cae 0x4213ac38f0af6 0x9d419d41c5838a))) (q (q (w 0x84c52583a284eb 0x1d6c51f433b88c6 0x12121c7c8c91092 0x11840df845905e2) (w 0x35ac22787370efe 0x7aa1d1c5810ff6 0x116426e82f10046 0xb8c0248e210a02)) (q (w 0x3ec13982050382 0xc1d1833d0656 0x230207dc581183a 0xe3c139ca2d107a) (w 0x3ec32986570cb6 0x96c4e787390f92 0xd7417d851306a2 0x5ac53d40fb84ea)))))) (q (q (q (q (q (w 0x3ec01885b91282 0x32448940fb84ea 0x1d6c48f86570012 0x9d407d88c702de) (w 0x118423340fb84b6 0x35ac6e1873682df 0x112402442758b02 0x116428044058b02)) (q (w 0x119a024c5810092 0x10ae39987310b16 0xa2a224c75b0191 0x1d642eb874d0dde) (w 0x15c40f1446186ba 0xd7c1b184670e5e 0x4438984c908ae 0x1d642eb874d0e42))) (q (q (w 0x78e07d835d015a 0x14204869b02c5 0xac15482130e96 0x10ac11187130dae) (w 0x236c3ac835d0716 0xd7c12d80fb002a 0xbea002ce2706c6 0x161ae80050666)) (q (w 0x84c356866704a5 0x58e26787590d4a 0x541a881e30009 0x1184018400581f6) (w 0x1607d8005002a 0x1b9437687210389 0x175c12b874d1662 0x2b43ac825b139e)))) (q (q (q (w 0x58c47b41c58ca6 0x195c32d81c50812 0x2dfa0b1c25b139e 0x3320e2c7590bae) (w 0x30fc2cf809d01be 0x60411182b306de 0xcdc1c58a3d02fa 0x55c018825b0e0e)) (q (w 0x7143ac8bc704fe 0x540b180050486 0x164e7835d01f6 0xe241c283330445) (w 0x18f20abc00501f7 0x1b6436e824707c6 0x321417184fb0a02 0x8f44fe82050412))) (q (q (w 0x7162c08c1d0056 0x241a8825b05f6 0x1a4433441e3917a 0x96c397865d0496) (w 0x30c437287130b02 0x78c46486a5180a 0xe3a0f1c157118e 0x273c3e48003038a)) (q (w 0x2ad4004835104b6 0x78c3ad80c905f6 0x104c02441c582ae 0x8241d182e30a02) (w 0xac11e89fd040a 0x8a024c581183a 0x2e24125877703b6 0x23240fb835505e2))))) (q (q (q (q (w 0x5f40c384a50092 0x1f2460e85f10bda 0x231c45e858105f6 0x55c004835104b6) (w 0x177400884570b5a 0xe3a0f1c1c50bb6 0xc3e489cf0092 0x241a8804984b6)) (q (w 0xcec2d685810bda 0x16b44e785f102fa 0x32417d85810eb6 0x55c0e281e30eb6) (w 0x71622488c68193 0xe8c0de86970369 0x206c102809b0576 0xac11e818713fa))) (q (q (w 0x33a446480490bee 0x1f2441d8581183a 0xb8c5b2402b84b6 0xe8c0ed82050046) (w 0x30bc46082f10496 0xd444e783110056 0x96c67485810012 0xae03381ea8047)) (q (w 0x2d92011c3750045 0xe5c2fb80df094e 0xd441a481f90086 0x23041e788590012) (w 0x96c4e7837b020e 0x8c1b880498b02 0x1a64608881a8047 0x1d1c3a28311030e)))) (q (q (q (w 0xdd42ed85dd0022 0x273c2f685f1094a 0x160401181b58b5a 0x32400280fb038a) (w 0xc450a89128047 0x1600480050046 0x6fc2c0833d0efd 0x714018402384b6)) (q (w 0x8c17d40c98012 0x78e00281570192 0x1261ba81b50091 0x324011858103c6) (w 0x240ab8031000a 0x175c0ae82f8800b 0x8c20185ce8047 0x175c3ac853705c2))) (q (q (w 0x32632e82568047 0xc400b87c90045 0x140ab80090047 0xdc43e4838e800b) (w 0x273c139815d9192 0x96c32d86570ca6 0x195c4e7815c836b 0x27c4463415d84b6)) (q (w 0x136c32989cf145a 0x6d60ae81b50062 0x2cc20abc00502ae 0x96c32b84090752) (w 0x33ba0f1c157000a 0x1a9412b88f7099e 0x196c32989cf03c6 0x540b1875904b6))))))))) (q (q (q (q (q (q (q (q (w 0x99a002c157000a 0x12344404157880e 0x5ba0b1c66f09a6 0x160413e8d6b17c6) (w 0xf7c20b416f8666 0x29e423284850406 0xa644868be3039a 0x736199844f0006)) (q (w 0x10ac15486d713f1 0xa6414981cd0f66 0x73619987fb0006 0x23e20f1c58b0391) (w 0x209c42381cd02c6 0xa7c3e4816f123e 0x55a0b1c2990526 0x58a0abc0030312))) (q (q (w 0x140048351139e 0x129c5c4416384b6 0xe042bb85f71cc6 0x1ee43f387f704ea) (w 0x16045f187b70ee6 0xc8c538416f99d2 0xe1c34b81d3108e 0xbec1ae83111b36)) (q (w 0x58c0b7882702fe 0x273c14f82930532 0xd44002829104b6 0x18c10341638012) (w 0xb8c1c9838f13fa 0x1fdc202827501da 0x273c3d9877317aa 0x2f8460e80030f92)))) (q (q (q (w 0x160412d8453000a 0x1ccc518838e80c7 0xf8c103417f8b02 0x388458384f905c6) (w 0x18ec51884830dba 0x9c41358581183a 0x21242a288c883ef 0x5fc19181f71052)) (q (w 0x18c1358271052a 0xd440028291139e 0x5fe12d87c90012 0x18c46481f70745) (w 0x96c001817f06ea 0x18e0048351000a 0x18c024816305f6 0x58c0e281630b02))) (q (q (w 0xa4c14c816e8093 0xc44898063853e 0x96c00483510092 0x24a40314049800a) (w 0x12432b815d123e 0x18a024c00504b6 0x42031c00906a2 0x57637287210c42)) (q (w 0x176c2f689dd0021 0x1a5c69c41638b5a 0x1c8451a815d0022 0x58c4e786b1180a) (w 0x1a942c0865d0e1e 0x57600282910092 0x106420a85b30055 0x1b3c17884a50bda))))) (q (q (q (q (w 0x57418882730d2e 0x1a9414889cf183a 0x18c01883510b02 0x1974004825b000a) (w 0xf3c024857f07b6 0x29e46cc402b8092 0x290420b820300ce 0x78c547406381ca)) (q (w 0xf6c19987fb00c6 0x19742bf83cf052e 0xa64149892111be 0x18e31787390492) (w 0x1c740ca82cd15c1 0x120aec83f064e 0xac489804900c6 0x122015c25b0012))) (q (q (w 0x6d401586530276 0xa5c2bd40638056 0x124015865b00c6 0x2664410402b84b6) (w 0x266441440498056 0x1414f8049039a 0x10f4226825b0056 0x1d640028291139e)) (q (w 0x126015801506a2 0x12602480170055 0x1244e780c90055 0x23ec226843c8093) (w 0x194c32b865b04ae 0xa4412d89cf0092 0x1260158759000a 0x18e48b81cd000d)))) (q (q (q (w 0x4fc044847504fd 0x68c03188f7130a 0x13543ac80150522 0x96c14f87070566) (w 0xac0248409000a 0xacc26a829104de 0x96c14f87070092 0x1022031c02b000a)) (q (w 0x18c3298657096a 0xa7c02482b309aa 0x14148825b0e0e 0x5401140058056) (w 0xdb2002c02b000a 0xd7c1c5824504da 0xccc011c1891ac6 0x1446b890b05f6))) (q (q (w 0x624600836c8057 0xc4407d82430526 0x242c4e7802b06ba 0x96c002890711ae) (w 0xccc0c888228057 0xac47a81070262 0x96c48381fb139e 0x2fa2015c37f000a)) (q (w 0xccc4c6846700d6 0x12ec1ae836305f6 0xccc0ae40498312 0x1244fa83871046) (w 0x7ec46b890b139e 0x37f4600837f000a 0x352c2b8825b0312 0xac2d681890be2)))))) (q (q (q (q (q (w 0xae0028909120e 0xac48282371211 0xd7417d8049800a 0x1c740ca8d8480c7) (w 0x27d441180490e0e 0x241c1bf81fb00c6 0xae002825b0056 0x23d42c2835f0449)) (q (w 0x30c43898bf70e66 0xe2c1ae8293180a 0x235c4858245070e 0x241c01583330d4a) (w 0x241c0c4800504b6 0xac48283cf000a 0x352c2334049800a 0x1c4c1cd8c8706be))) (q (q (w 0xe1c149835d180a 0xccc0248245146e 0x1412d89070056 0x18e00289070312) (w 0x9744fa82fd02c1 0xbd4602871f06ba 0x1c741ea87cb059a 0x1a944e78ab90ae2)) (q (w 0xb3c002825b120e 0xac0fd804900c6 0x1261bf8005120e 0xd8c1b6883d11e9) (w 0x6246008245070e 0xccc01588d71216 0xc32031c005120e 0x26343fb847d1582)))) (q (q (q (w 0x352c2fa8c0117b6 0xe2c14983330852 0x235c4858245070e 0x1412d83330b5a) (w 0x241c03189050312 0xac1e780050092 0x28f44cc88228057 0xccc12d802b000a)) (q (w 0x15c4534808a8093 0x68c6ea888712da 0x208c01587590bca 0x18e002825b147a) (w 0x27406382870609 0x92035c1a309aa 0x96593814502e6 0x210c0128a3311e9))) (q (q (w 0xa441ae8e2700d6 0x242c1228a37070e 0x961998a3d1046 0x354417381c101e1) (w 0x2c9c37084e3022e 0x36c184896d091e 0x940c088430b3e 0x16b42ec85d30796)) (q (w 0x179451e882300c6 0xccc12d802b0eb2 0x24240248005120a 0xac00b8025800a) (w 0x6646248228802f 0x28f424f8bf306ba 0xac3ac837f000a 0x31241e5404984b6))))) (q (q (q (q (w 0x221c5f985970836 0x1d641bf81a300c6 0x1448289090056 0x1402488230576) (w 0xac3ac8bc7002e 0xd2c24f4017939e 0xa8441f82cc8093 0x368a031c59f0e3a)) (q (w 0x273c03188430696 0xf2c024c0491046 0x5c2ec85d70ba6 0x96c0158005004a) (w 0x1c4c50186d0802f 0x1a945e38cfd0576 0x18e1dc8010804b 0x208c26a80250bb2))) (q (q (w 0x96c3ac8333147a 0xac00b82590d4a 0x2792012c005139e 0x2fcc14884d5049a) (w 0x127c1c383891046 0x1d641bf874f06ba 0xac00b86a504b6 0x1ae00280250446)) (q (w 0x1ac2ec80490021 0x1400b8259004a 0x28da00bc25b0056 0x6540c482871a1e) (w 0x15fc1f9824b0112 0x208c269837f03f6 0x24241e783330322 0x5c32d88f50cae)))) (q (q (q (w 0x18a012c00504b6 0xae352875904b2 0xfcc0158025120d 0x196c48488f50afe) (w 0x1412d80170cae 0x16b45c18842802f 0x7cc02e895105be 0x7a41e18305133a)) (q (w 0xdd412d875b139e 0x241c00280171186 0x19bc3124025800a 0x90447a81bd04c6) (w 0xb5466282e503ba 0x76c16386f10dd6 0x195c4f1899d17e2 0xc8c1b8837504b6))) (q (q (w 0x144e780171186 0x1d6c4e783c30736 0x241448480171186 0x273c6de8005004a) (w 0x9600280171186 0x1e6c1d282b906ed 0x273c4d980b50786 0x230c1ba85e50eb6)) (q (w 0x5c01288c30e6a 0x1f3c6b04005800a 0x96298850e802f 0x1a242928b9712e9) (w 0x12629684e5011a 0xcb202ec33900d1 0x63c02e406383a2 0x89c2428e1680bb))))))) (q (q (q (q (q (q (w 0x1ae34b84d680d3 0x12da064c7890009 0x57a06dc1090e02 0x30a41c5838906c6) (w 0x300456784410f82 0x72078c4230976 0x91411240fb8212 0xccc6b1836306be)) (q (w 0x1bac2988288820f 0x442d084e50606 0x1406485dd0bb6 0x38458a411783da) (w 0x102c002811701c3 0x41c628883a822f 0x14c403c8128820f 0x16b4002810702fa))) (q (q (w 0x17742ed801108ae 0xc28983510192 0x102c00280e1022e 0x14c416c854e80f3) (w 0x175c00284f30a26 0x175c03c88c70192 0x154c07040798192 0x1e6205800500f2)) (q (w 0x1394298810b1a41 0xe4400840e18e06 0x1406485dd0bb6 0xebc083407980f2) (w 0x16b42f8857108ae 0x17742ed8011105a 0x41e00180050192 0x204408bc2c3076d)))) (q (q (q (w 0x1427285311b5e 0x15c42fa84b118a2 0x1d6c06485ad0be2 0x310c54c4107820e) (w 0x41406689530462 0x20ec266809d0b42 0x360c0c181891036 0x4c62d6817d0022)) (q (w 0x14c432f81170689 0x176c008800509ca 0x4c43ad80c90bba 0x3242ee85db020e) (w 0x4400280e1000a 0x41e06485dd0bb6 0xa640e480df0151 0xccc1c3838b06c6))) (q (q (w 0x14c422b84e5118e 0x17742ed801101c2 0x175c0838079000a 0x41c22440798192) (w 0x211a054c0c90bae 0x231c03c818105b2 0x13cc28985310152 0x3242eb8107000a)) (q (w 0x1c8c628884080f3 0x17742ed80110b5a 0x1429880790192 0x3861998abe8153) (w 0x2a600280910151 0x2102083c1891a0d 0x1e427281830cbe 0x17742ed80110a62))))) (q (q (q (q (w 0x72098c0050192 0xa04091809901f2 0x224263843107f2 0x4c41e3864f068a) (w 0x176c00880050a62 0x2a40be80c90bba 0x1403c85488133 0x1e606485d70132)) (q (w 0x201204cc1711221 0x6ea054c0f50202 0x1842a5841907b6 0x1e42df89028193) (w 0x240c36f88408263 0x2a4090413b91ea 0x16cc3ee80470086 0x21c0ca8047926a))) (q (q (w 0x12c425385e71062 0x51618580791786 0x17c425884a701cd 0x24440a2815d8bea) (w 0x5160018079126a 0xc742b341638b7e 0x21c09080f5081a 0x5720b7c9cf032a)) (q (w 0x1e40b1815d971e 0x242c0bb41638006 0x4ac0a9812082e3 0x5c4461893f06ba) (w 0x21c0ca82c10196 0x17d425284b11046 0xc0a281630b7e 0x1e40bb89108257)))) (q (q (q (w 0x23020a2c8d71216 0x4c453d415382ee 0xfea095c12b11ea 0x57409585bf00f2) (w 0x2442098c0790006 0x4c44218079152a 0x1e4095813b0256 0x48429c80468257)) (q (w 0x11e2d680790192 0x32606f812f0151 0x5f41788003008d 0x322023c5eb0bd2) (w 0x20c408a80c9926a 0x16042f684b1094e 0x11e0be8079008e 0xb5c2a58e470039))) (q (q (w 0x4aa097c50d0602 0x10e40b741318312 0x103a09dc1871036 0x5f42df813b057e) (w 0x4c40958581008e 0x1e40018356808f 0x24fa023c0470277 0x86a0aec35d0bd2)) (q (w 0x61c2f68823094a 0x230c09682b10b7e 0x5f4097815d0312 0x72c196415d939e) (w 0x24440ae812a82c7 0x33fa023c079008e 0x11c2df815d80f2 0xb5c4ca416f8256)))))) (q (q (q (q (q (w 0xdc27d8113128e 0x21c09080cb01be 0x5f41a28107057a 0x5bc1c185ed094a) (w 0x1c6c095804702ba 0x369a01bc12b008e 0x5da023c079041a 0x4ae001851306a2)) (q (w 0x4ba0aec20d1b2d 0xdc0ae819713f6 0xce019821c82df 0xdc023813102dd) (w 0x1a3c10682328263 0x5c6656823282df 0x5c40f7844b090d 0x5bc023815d057e))) (q (q (w 0xe72023c0370262 0xcc2814131832e 0xc840a288c3057e 0x1954484861d03de) (w 0xdc329804711ea 0xde00181768067 0x11e1638d6514e9 0x51627d84d91a2d)) (q (w 0xd7c61486350715 0x55c0c4840706c6 0x20120abc51306a2 0xec064415d850a) (w 0x10e40ae814b01be 0x65c4978a811062 0x30da01dc58100f2 0x20140908d5d00c2)))) (q (q (q (w 0x189c19081bd0152 0x187432e86971bce 0x65c0eb803b0546 0xc0ab88d10bca) (w 0xee4e780790066 0x3732064c1eb1881 0x2a4c34e83df0dae 0x2bec6a1898c82af)) (q (w 0x19c0f0820682bb 0xf94064852882df 0x16fc01d40c987b6 0x144c1a8800300be) (w 0xdc481403b8076 0xec09d405f80f2 0xec1a983fa8077 0x2da4233403b80f2))) (q (q (w 0x244448580368277 0x35820b8c0790076 0x26343e784a70842 0xdac22285650f6e) (w 0x15d42c28aa11216 0x52c16b801c82e7 0x208c0cb83010872 0x2c5a0a5c5bf1b06)) (q (w 0x70424287cf078a 0x385c01f8a790ffa 0x15d42c28715044e 0x23d41ae814a82ff) (w 0x1e401d89111186 0x5c40b98aa101be 0x1e448888f50006 0x43c46c414b8076))))) (q (q (q (q (w 0x3e462b801c821f 0x1c045ce417189ca 0x43a0c1c10502e7 0x144c0c1410f8e1e) (w 0x63e487884f09ca 0x7fa0dac1051091 0xf0427a898b042a 0x16042c4818f1b26)) (q (w 0x37fa0c7c5710a26 0x14f426241bb832a 0x7160f2898c8383 0x420e4c5d50b4d) (w 0x14ba0e6c4bf0996 0x20ba0e4cd1d0392 0xa4472641d798f6 0x7740298bb683bb))) (q (q (w 0x1b8c41741dd813a 0xd449c84c903ba 0x14dc0cc83330bae 0x2364275828a806b) (w 0xd430784bd0992 0x249401ac5370332 0x7766bd8571031e 0x213a0f1c1a30a35)) (q (w 0x7766bd81dd0402 0x204c264845f0021 0x77449c8537084a 0x15c40c78d7b124a) (w 0x230c2c088c6831f 0x7962c0891083bb 0x7a62e885d508d1 0x243c42784e50305)))) (q (q (q (w 0x144c49285810b12 0x5c41ec41838ae2 0x3a40d285370212 0x63c467858f121e) (w 0x243c27281730306 0x3a62b885130b1e 0x42629b876507a1 0x14dc07484d1109d)) (q (w 0x3a60c788cf0306 0x63c46385891075 0x7720b8c0e90ec2 0x1d842b881711aaa) (w 0x230a0b8c18f01d2 0x1d842b8858f0392 0x7020b9c7611076 0x5c42f28173136e))) (q (q (w 0x1212074c18f01d2 0x140439784dd077a 0x564008417189f6 0x28d20b9c53312b6) (w 0x273c16f4183939e 0x7064e78312831f 0x12220e4c9cf087d 0x273c2ac41dd939e)) (q (w 0x7de4e7871e83e7 0xa8a096c9cf0259 0x273c05a41fb939e 0x7fe4e78978816b) (w 0x2e92101c9cf0f89 0x273c5e34207939e 0x8964e788648437 0x1232113c9cf055d)))))))) (q (q (q (q (q (q (w 0x273c24a4229939e 0x8f64e78264846f 0x25d2120c9cf0a3d 0x273c1b94249939e) (w 0x94e4e7841c849b 0x11e2005c9cf0015 0x273c1f34257939e 0x9764e7833484b7)) (q (w 0xe3a132c9cf1811 0x273c0244267939e 0x31c147894c8093 0x4b4130826300a6) (w 0x13540d38c59074a 0x1a5c20040c78eca 0x98e15d841a834f 0x72135c3f70859))) (q (q (w 0x3e42a5426f8406 0x58e217816284e3 0x243a116c5dd0459 0x243a139c05b05fe) (w 0x36c137427d80b6 0x144c6c68c57021e 0x155c58a410f89ca 0x240413e85131b1a)) (q (w 0xb1c4ca8a7484df 0x9f4087826e8503 0x114137c8cf1202 0x35406f8534808b) (w 0x3634022893908be 0x2494427851309ca 0xcc407489ec808b 0x11448780eb04de)))) (q (q (q (w 0x256449c4045909e 0x35b40e886288513 0x37c400e86e90de6 0x14dc2ea8d2b1a2e) (w 0x3a4725828883a3 0x9bc022884f0662 0xa2e3e4890e808b 0x116048884f008a)) (q (w 0x15bc3f0808503b1 0x11414541d98cde 0x1bcc55d4045909e 0xfdc29d89730ad2) (w 0x1bcc62281b68517 0x12e025868b1906 0x152a068c0d102e5 0x6de094812501ea))) (q (q (w 0x8da147c75b03fd 0x77214ac70d09da 0x3a459042978eb6 0x2362151c26f1272) (w 0x26c6ab8a9f092e 0x20bc043819502d2 0x3a412e82b50f42 0xa8c1378901008a)) (q (w 0x1dfc0df827482d3 0x62420383330ffa 0x3a4298890f02d2 0x9bc480893111da) (w 0x20bc0ca829482d3 0x5a439387a101be 0x114074890104de 0x13444674169924a))))) (q (q (q (q (w 0x11213ac53b008a 0x9d40b442a385da 0x12e41f8832884eb 0xfc41d642a98a76) (w 0x8a42b4853b0972 0x24e4578882f0112 0x5a4151853b008a 0x28f441742af84ea)) (q (w 0xccc29d856f0112 0x8b422f88d88563 0x9d415182af0562 0x5a60b4840b0a76) (w 0x5a2116c5371a7d 0xa2213ac0450212 0xd42ce81c70666 0x5a40748275119e))) (q (q (w 0x43e08780e9808a 0x43c32e85c1121d 0x43e137892501d2 0xbba049c5370125) (w 0x4244678035189e 0xd60748045021e 0x11601a828b01d1 0x199c1fb853b0095)) (q (w 0x1fac26188ee8097 0x199c0258045170e 0xd429d87db07ee 0x444104403581d2) (w 0x60c0fb404583be 0x7a42cd80108097 0x1492074c7890baa 0x11c457b410f8452)))) (q (q (q (w 0x1a5c0e5832d0c4e 0xd2088c231056a 0x1b9428840359af6 0x7d44a7844682d3) (w 0x4b20c1c18f0d52 0x12c42f741c78d2e 0x7de15f828e83d3 0x24e44278c0b0741)) (q (w 0x2ec2137c0351236 0x160414442758a8e 0x2574301884e8513 0x1964662428f921e) (w 0xa24656828e8547 0x21c15b42899272 0x213c0cb81050242 0x16c48785b9195a))) (q (q (w 0x7a202dc0351236 0x213c0be882f0b12 0x1d6c0fb853f076e 0x246c2dc805b1272) (w 0x233c48082bf006a 0x7a60cb84a080b7 0x9bc35a830f04b9 0x10bc196807d03d2)) (q (w 0x233c02d808d057e 0x2c6c32c8ba680b7 0x2c6c1ce41e98b6e 0x7ec15c834f04df) (w 0x213c0cb81e9125a 0x233c49c85b70b12 0xd448d805b1202 0x7a649c87150e66)))))) (q (q (q (q (q (w 0x84c2d682a31259 0xdd437881db0e9a 0x7a43ad899d13c6 0x233c01a891b1202) (w 0xa24467405b80b6 0xe820f4c05b0816 0x7240ff884f154e 0x7a43ad899d05aa)) (q (w 0x233c01a891b00b6 0x26c096839c80b7 0x58415b81c98586 0x15c42c0890f020a) (w 0x7a60cb85b71202 0x9ba052c5b70149 0x7a4052882f0586 0x16dc19f884f032e))) (q (q (w 0x16c19188cf1272 0xa5a052c0351236 0x29419f884f032e 0x4a2052c05b119e) (w 0x7a62a383fd144e 0x134c16181c90195 0x1a340c3882f0112 0x246c49c81e9121e)) (q (w 0x65c0528323006a 0x233c02d833f109e 0xcfc4278197052e 0x50a02dc8cf00b6) (w 0x12a40f783030aba 0x32e07c80fa814b 0x246c02d85b91bdd 0x360c48040fb806a)))) (q (q (q (w 0x7be01a891b0b72 0x7bc41781950229 0x3ee07d884f020a 0x23b407d833309f9) (w 0x246c480805b1262 0x2b1448740fb806a 0x62401a891b01f6 0x243a07dc09100b6)) (q (w 0xd448d80fb158e 0x4dc67a405b80b6 0x3ee49c825d046a 0x7be02d82731249) (w 0x7b40ffc31d0285 0x150c09380cb04df 0x3ea139c05b124a 0x374092819916c6))) (q (q (w 0x152c07c84e905ae 0xd448d854304e6 0x7bc467805b124a 0x2d8c46740fb9202) (w 0xd448d81ef04e7 0x9bc6d941ef9202 0x2b4c42781990242 0x3ec487805b124a)) (q (w 0x28a144c0351236 0xc0c15a820f05ba 0x24e43ac825d02f2 0x152c04182d703de) (w 0x16c49280fb0512 0xa63b280288107 0x213c49c8b5b0741 0x249401488cf045e))))) (q (w 0x22da051c08300b6 0x1d6412e8175056a 0x10bc01a80a50146 0x20c2a684cf0652) (w 0x8fa041c05b124a 0x1f9423540a38e02 0x1d642a181a513e6 0x1f7))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,982955827027461095863823540265),(1,67),(2,17114497145),(3,14362001460),(4,66527433515093),(5,633894821318695354604677611680),(7,15033172055),(8,14631420108),(10,123703179010133),(11,122407576537094889790840902),(12,16710942784),(13,140751448416296),(14,9798992004),(16,257515709381282297887949234194),(17,32040113216937033827057717),(18,1035946126091026622),(19,1148544363044741160),(20,123708548587560),(21,140203236532430),(22,139649050722388),(24,140202094542912),(25,64987585124560023427915816),(26,14429388853),(27,69826102698049),(28,117660696969302),(29,532378297340395715772730220597),(31,200117357862965),(32,144297005485757288962770558487691243569168),(34,4685941425711475925000),(35,91267988701235),(36,118211795820584),(37,1148548761762775212),(38,8523210791),(39,2576128493783278118354723858382920),(40,32039153918680209994088487),(41,7674638256168252833927),(45,136347495702581),(46,53330743664669),(47,64987142046909637499355201),(49,1044931879701094440),(50,8295763047532366175352370523185173),(52,3320765255824525713461),(53,1099005867595243560),(55,16711843924),(56,17614238570640713485497660992020348960),(58,792723704102576168),(59,7969925795479465107591),(60,17114521721),(62,110513871708200),(63,69825498521617),(64,10884056434532395089986),(65,136347495342120),(67,9731907624),(69,3800421137436625084476),(70,13490004008),(71,7379346223155702169641),(72,1745097),(73,123709488275613),(74,50582702825532),(75,69825901289551),(76,9371900838335818244189),(79,4685941398223551012872),(80,123708816728197),(81,986407079945412756),(82,1892392),(83,53332153073741),(84,1144000627015204990),(85,262470492369517729969126883367),(86,140202833731774),(89,468425493705203782),(90,15101075613),(92,69826102698069),(93,35738087759892),(94,67076719624269),(95,134153304703028),(96,8523620411),(99,123708011577489),(100,302206466978370536613345442407785978978322),(101,14295408774),(102,544751652071309446774061629493),(103,3099219652964123844614),(104,9371981941068235612213),(105,67076719550524),(106,53329870954516),(107,42540001953665783239045755561695584452),(108,53331213131793),(109,118761685950597),(112,105563585749045),(113,144297005506052080687230254271076388880450),(115,32039965697035886888763408),(116,123709689618645),(119,12616892456),(120,32040113216937033826902048),(121,207995991008910979545320988678),(123,134153304694836),(125,9408956494008813101176),(126,9003024536647970824339),(127,15053115179580162408514),(129,17114218668),(131,105563586043937),(132,123709488111773),(133,14295408692),(134,53332421566496),(135,7969961829224622039185),(136,76775349870723629776740392),(137,7822122130718134927413),(138,87970863521832),(139,140754602696849),(143,8486470657788246827048),(149,118206023606337),(150,12953575596),(151,104464343343144),(152,869299194305052829),(153,945858736622305427),(154,77379554463063518116839580),(155,121508518396059),(157,32946032750835767664033833),(158,69825498636335),(159,1153045214564786336),(160,35736879603729),(161,127554490007592),(162,7969961827568039141396),(163,123708011126856),(164,32040297616812779986280454),(165,4361243011813849945748555816476725),(166,127008694264009),(167,117112150016204),(169,60453375102471196505604162),(170,8523710524),(171,38387859348754407243718697),(172,123709756735703),(174,21103644623547587729727411729937678380),(175,1842030526073380910),(177,905320293735661608),(178,572015433302581314),(180,1130524467246309524),(182,8264686338307594289193),(183,3837386678228132069383),(184,302085178015781736984567185428),(185,123709488201929),(187,572015433302425665),(188,15637487656),(189,118757793079429),(191,21103604043872797502123644498672525353),(193,1044962120096522397),(198,9445881507353825239200),(199,106115557081245),(200,436884902009708561),(201,38387305896886002919161876),(205,1148524019596886069),(206,91268660117544),(207,17114169396),(211,869298093786693772),(213,15089819494550180372486),(214,1148541614803247264),(215,1013427027905683604),(216,9445881507353623904449),(217,65289927318523852845285508),(218,1035945022283628572),(219,118757994504232),(220,8486475168534363537449),(221,968384431340552337),(224,140750441906336),(225,67626139557933),(226,144294678971646624732258756920171603140628),(227,15906382015),(228,7121289977153300078733),(229,11611185192),(230,123709689569425),(231,11073388584),(232,1044958823038181416),(233,11611185204),(234,8275485593014081778220100504617026),(235,614061785242566088755213836320),(236,76775276020693091930775593),(238,140750441676957),(241,123709554827304),(242,1144030862041161821),(243,11745419304),(244,1117009819066433656),(245,262470492295739760873408970758),(246,11208286248),(248,240188176235980160128348815392),(249,981902929958609095),(251,140200685838376),(252,1035923583015108649),(253,15503728812),(255,11141185576),(256,69823350874141),(257,8523382169133892935827),(259,12819341489),(262,15503908904),(264,851277098207215656),(265,1153061709118496958),(266,69825498456117),(267,9445881514498905399336),(268,88519209394236),(269,140754602934444),(270,1044931881714614312),(271,1044926384022028328),(272,110513804181568),(273,4362502177),(274,109413353537668),(275,12483698833),(276,968384434159198353),(277,123709958054054),(278,123709488226439),(279,123708548292648),(281,8486403079601895841820),(283,7969943785685497561233),(284,105565801275445),(285,77078024051979853190471688),(286,112710479159430),(287,9002997515050206601364),(288,140750441922748),(290,35737685041184),(291,8187912261),(292,968384434159108228),(293,17114652838),(294,1148544912935420097),(295,21103705478204341151896856181499871276),(296,8486475169636828897427),(297,633893310161420836318208655401),(299,869291496784101533),(300,140203236532443),(301,77380661425344924375326928),(302,17114169384),(303,73753035303663857673084969),(305,9445881507353220980881),(306,140200283308198),(307,1148544355662299164),(309,70126220946839223790018693),(311,9127911464),(312,117107988701224),(313,1116998269227958359),(314,959377232287211656),(317,864796144500572213),(318,9150539929791865888821),(319,1148541615004549206),(320,8523595827),(321,105558754000960),(322,126453703295017),(323,13825794191),(325,1144041313979261129),(326,42540001953665783497309183091150479520),(330,569517707998534876021080096913),(331,140200685863069),(336,8117490733720443977873),(337,3800452665382795550758),(338,4949452701289053853503239628644425),(339,97318524297256),(340,118211393167400),(341,8523669551),(342,14295728180),(346,11879686184),(350,106114751537192),(351,12953460776),(354,972895730300674088),(359,1466420),(360,14362280022),(361,134151425646644),(365,262471096758536963352227266564),(373,3394583748519789887508),(375,9150598491985956544632),(377,1044954974143152261),(379,8523364146483743998084),(381,1556532),(383,123709353893928),(390,1639377338934665260),(396,9408852906269178601632),(397,123709353918621),(398,1908776),(400,1044962122311327879),(406,1044931881580167208),(416,9371986444118174392455),(417,7379589433477626142761),(419,67075779764269),(422,9371846795141497995361),(424,876630),(425,8523620437),(427,9371900862523127693378),(428,851282595698409525),(429,5756032722676344234012),(432,2576168108166656024956687278940204),(434,571992890830880815),(440,1581108),(443,12953436332),(444,1153045214095122592),(454,9371959417022582866041),(457,14647097636781151133702),(460,69825498636350),(463,117108457930780),(467,1153045212618522800),(469,9150598488138068787264),(470,972891882211819656),(472,4538394495273078022217),(473,127557644689572),(474,1013419875441901632),(475,1153061705292841105),(479,40545916528959929167898539037855129670),(486,76775940166527386445865045),(487,1892404),(489,1144031960344739900),(500,4058752127208505663561),(501,896314743211597958),(502,572013783632502857),(503,12027736550504854511622),(506,15101239453),(510,118761551298707),(511,59380137893917),(516,8486515701484524347494),(518,7084301905715446415400),(519,7121235933955757949020),(520,59379802447925),(527,8560081973906408382504),(528,8523472967),(531,14295531572),(532,53332421345312),(533,4501388392942698610732),(535,15638011944),(537,127007888744621),(538,123709353894045),(544,15053020595190753755202),(545,77380661308244186030014624),(546,3959857172),(551,6107603004),(552,88253798679875045894193189),(553,6174498869),(554,69825498619970),(556,490931946432856068),(558,4021755042524284944400),(563,490934144717930540),(565,1153045214564884673),(571,1098976171250950205),(575,14499618252636354347048),(576,33551455035463848864268334),(578,4021795574921199894572),(581,292766964684947476),(584,69823350931503),(589,9150287691928849522753),(591,35738288988177),(593,3837386676580475330592),(599,972895727750717572),(601,7121163868115382812764),(605,6510305312),(616,118761685786781),(627,554662427527168846319212560424),(631,123709756612801),(632,572013232198787125),(638,262472607989688540922607271977),(641,1044941227563221032),(642,12751806599),(644,7969961830873352429608),(650,4058752127208572772435),(652,4665489063924440606332902877691944),(672,1013431426018943109),(677,9799016488),(680,118761551077416),(683,972895731307782279),(685,2007092),(687,628941248031092350388593606804),(688,7896161332229927927872),(690,69822545502228),(692,9371954914522669105350),(697,8302030245798761529416),(701,15034138720),(703,17114652870),(707,139652272128052),(713,21103644626026187780711839104122765352),(716,14294614056),(725,572010483352510493),(736,1044888445568688181),(764,8302030241949530955840),(766,123705862881296),(768,35738289086481),(770,136902620020800),(792,4685945929314257789010),(794,14905446628856040955950),(825,2040009),(831,1148544912935469256),(834,69521536635570077278822537),(835,15503843526),(836,14295834757),(838,572010484829167648),(848,1648378493358686254),(849,1648386740299874350),(858,17114341523),(862,68010194893611054184792209),(869,1040450275608535175),(870,77078171598925696362324088),(898,134153036398644),(903,15503909071),(910,10537312308),(914,53332622876701),(925,2398315442904628437009),(942,1148541614735728785),(944,2040001),(945,972895726811005060),(953,1751958533056086060),(955,1842008532686258180),(961,9150287688078344232980),(964,14899929301),(966,1013428677710028948),(968,106113677393948),(971,123705863176220),(972,1008892638194090080),(973,103915594154037),(975,3252517),(977,1153045214430691473),(985,1783483730447679532),(987,1819512527466643500),(988,1842030525603495980),(992,14942340130748496445506),(993,572010484694786101),(996,5704687645),(1002,1013431426018943123),(1005,127008023060627),(1010,9408956494009484279928),(1012,9445877007603427811493),(1029,963850593599782998),(1031,1008886589873487968),(1033,1148541614803321039),(1046,12885778485),(1052,954848892909838389),(1065,1089588),(1068,1359924),(1069,50581091942429),(1071,4362461201),(1072,7969952814319322701874),(1075,262471398990104467996261335084),(1076,1148554254354415668),(1081,5704917069),(1083,123314344747336099095494722),(1085,118761685516423),(1093,4462617919213631675222523984871477),(1108,2150098844208105591414070947512326),(1112,572014332582895624),(1113,8523096087),(1114,8301998720050741059670),(1129,4685941398223551012902),(1132,1117012568181407864),(1177,9445746394417000456352),(1179,76774095338956944619143184),(1181,463922444504809545),(1183,8523595838),(1189,3837386678229943779335),(1193,66498963579883003948712076),(1196,8523579452),(1207,119303454769224),(1213,1182081070102560498963226379280519164936388631),(1214,999917878962102407),(1218,1153045214430568608),(1222,262470492037476332793191841836),(1225,74961886858864553395634249),(1233,3837359656632313847816),(1235,9371648620261259255829),(1238,3837359656632179826705),(1243,88521222914112),(1244,123709957939393),(1246,127008492937417),(1247,123709353599112),(1250,382843355748802580),(1256,67076719288349),(1260,972888031169249425),(1270,414377898989232148),(1271,572010484829143110),(1275,69823350833184),(1278,2150190453584585897409895756611588),(1284,572010484829167686),(1286,2150175606767148711559750597574688),(1292,436900846605959197),(1296,8523710556),(1299,1117003218305491064),(1301,463918595878494230),(1304,554003234286264358),(1310,35738154770449),(1319,4686017986908497043529),(1321,9002984002601855647813),(1324,53332153114692),(1326,67074571878445),(1330,15906349183),(1332,6174695484),(1337,108307600261140),(1338,69825297104947),(1340,3959857188),(1341,53332622876704),(1345,69823350931488),(1346,139652338819167),(1347,572014332448677958),(1348,62870636653085369849487502),(1349,51133398310982),(1350,14831550515),(1354,69825498357789),(1356,7674624745370176069774),(1358,35737685065757),(1359,140202431144134),(1360,8523620414),(1368,382841706011574301),(1372,53332488675393),(1379,53332153114689),(1385,47834460495901),(1391,1144019870415167654),(1393,16443228326),(1394,1144031959606591520),(1402,8523595823),(1404,13356122247),(1411,67075914219597),(1412,134156258173092),(1418,1035946126091026566),(1421,12818833502),(1422,14496825477),(1425,139654687866952),(1427,463922444504735766),(1432,1035937873579024425),(1433,71939646596776410226475208),(1443,86321596080264),(1446,4058752127208035786790),(1457,8523538497),(1460,29140413947945),(1463,2097401),(1470,8523726910),(1476,123314344693284656625762348),(1479,17046528094),(1480,14942340133497879494722),(1484,88859885128365020432375848),(1487,468430991934496847),(1497,572010485097603104),(1498,53332421550112),(1503,8523595835),(1506,876604),(1510,69827176046639),(1516,262470492148165809933201719312),(1517,1751958533525987372),(1527,572010484829118496),(1528,1859774),(1534,69823350923296),(1536,4362559520),(1539,14966317118),(1545,1144020420103487504),(1550,50583239565331),(1553,4095636594410358423596),(1554,122407650382625127550009410),(1556,14905446628855839596585),(1567,292763115857453076),(1571,129757875970212),(1572,9445746397714998100125),(1575,127008694264015),(1576,53332622442525),(1577,17114325164),(1579,1040450275608510599),(1588,8523726942),(1592,119861063303365),(1597,2398355985747239239697),(1603,67077457584181),(1613,35738289086493),(1622,8523620381),(1624,118761685827750),(1629,1153045214430568605),(1634,3837386689776091471910),(1638,53332153073729),(1640,2089209),(1643,118761685950662),(1654,1153061707843354835),(1658,990910679573217428),(1660,571992889958408224),(1662,1153061709118496990),(1670,17614238560735380151424584671998345233),(1673,8117540273316546453637),(1675,118761685926095),(1688,292763116192899092),(1690,70125667499474967975755911),(1691,118760745992327),(1698,2040033),(1701,53332622811168),(1703,122060489294039),(1704,35737685082148),(1709,436884902144081949),(1710,1360019),(1712,97926828689898649003040838),(1715,123708548628676),(1720,118761685328007),(1721,8560302678878136598664),(1724,2040021),(1725,2040023),(1727,67076383744045),(1729,53332622778385),(1731,123709958054086),(1739,8486403099393105141824),(1745,4362584093),(1746,69521536667095274670841990),(1747,9371981927318366920809),(1753,1116979029250982008),(1755,104465551138951),(1756,1153061705090981983),(1759,69826371133527),(1760,53332153114644),(1765,292763115588919313),(1768,1144037465621504206),(1769,69825498456124),(1770,1153045214564909201),(1784,122060287959187),(1789,572004986935435337),(1790,35737148137504),(1795,414377898989232157),(1796,46733271146525),(1802,120960574890117),(1803,7248240693),(1806,53332622417937),(1809,118207835963539),(1811,1783483730917580844),(1819,105007723020320),(1820,59379735519302),(1831,9371959419221404950654),(1836,14905541226988472623148),(1842,292768064666411025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2614020 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x26c5448053015d 0x584066823904aa 0x2be569890e8137 0x249401a891b0a86) (w 0xd9c63d40cd80b6 0x68c467882f0662 0x2494041817d034a 0x2c6c005416180b6)) (q (w 0x11ac0e085ad0f36 0x2b4c48780cd0eca 0x213c0b080351236 0x2e49c805b124a) (w 0x2c066c141119d 0x2e4178083109e 0x246a063c2c3018d 0x24e40a0c03516c6))) (q (q (w 0x249400580c7119e 0x10cc0fd400b80b6 0x9f40d287650382 0x33402d89251202) (w 0x9ca066c083105e 0x24e400580cd018e 0x16c49280351236 0x3ec13e400b909e)) (q (w 0x33602d89251202 0x20a07dc14f0a15 0x334467818b0e76 0x3752066c84f0016) (w 0x1d642a189330fca 0x33441780af0346 0x213c02d89251236 0x96a005c0350016)))) (q (q (q (w 0x176425e8cfd0cba 0x2d40a088ce815f 0x24e402d89250016 0x3f411b850a819b) (w 0x50608285430e02 0x24b41f086590831 0x312425288d904b2 0x5860d687590c26)) (q (w 0x243c26d867f1325 0x1f9426486170a86 0x246c03681610b5a 0x1d6401a89010106) (w 0x2c0cc80cd035a 0x9920b0c05b124a 0x30c15d8227050e 0x26c6d9811d00a6))) (q (q (w 0x1d743d188d9013a 0x6b40b0882f09aa 0x3343ac8199016a 0x14e02d89250016) (w 0x233c1998e650105 0x334056835d016a 0x2494005805305de 0x98c41740c380b6)) (q (w 0xbbc3f2821b0186 0x3343ac80530b3e 0x2e02d89250016 0x14e48d89b904e5) (w 0x1d942f181e90269 0x2d8c46781a509de 0x2494005854d00a6 0xd448d893900b6))))) (q (q (q (q (w 0x2d8c05a88ce80a7 0x24e402d892500a6 0x13fa029c0351236 0x35cc26d80eb0776) (w 0x246c048866f121e 0x18342b8884f006a 0x153426780530eb2 0x2d602d89250016)) (q (w 0xc0c06e8ced03f1 0x1ec513811905ae 0x8c411a8137016a 0x133c2a6821b0c1a) (w 0x249400580830eb2 0x35a041c05300b6 0x176433783c90056 0x153401a80830fca))) (q (q (w 0x14c3ac800b099e 0x359a041c05b124a 0x1534337802b051a 0x11bc3ac813f0bb2) (w 0x20c09f89850fca 0x2c0298759006a 0x4fa015c05b124a 0xac0cc8cbb0d9a)) (q (w 0x249400580530eb2 0x1d84468400b80b6 0x14e26680108057 0x2c0378d790015) (w 0x3344504802a80b7 0x16c01a82d10016 0xb44005801907c2 0xd41688ac7006a)))) (q (q (q (w 0x35142bd401980b6 0x6600580350032 0x2c00c86730c09 0x2c6e98b228057) (w 0xac66883330032 0xd4168800f0016 0x646a2800a8033 0x2c01d89108017)) (q (w 0xda40b383148033 0x1c5419582c9177e 0x18e4028863a8057 0x241c0198904806b) (w 0xc448e40518016 0x249c01d891c80b7 0x20e00580051222 0x2d649780791229))) (q (q (w 0x1c545e6804d0411 0x234403c88c4809b 0x244c03c89268187 0x27604e809a819b) (w 0x164a06bc00309e1 0x25420a40dd812e 0x27ba04ac4ad0b0a 0x114a09ac715068e)) (q (w 0x4de005865b02fe 0x308c21088b30a39 0x16dc6df8137141a 0x196c0048003027a) (w 0x2bc33f413f8016 0x4dc3db40af8eb2 0x2c32d8009027a 0x1b4022898c82c3)))))) (q (q (q (q (q (w 0x196c543804100d2 0x2a1c3e081610016 0x196c00483ed012e 0x752022c3e10016) (w 0x242338d611c72 0x1ee43e883e10016 0x58425680a682c3 0x29e005865b0006)) (q (w 0x38c06781e11989 0x114c53c85850b12 0x196c0048003088a 0xa8a067c3e10016) (w 0x5a071cb4d1b72 0xfc24287fd173e 0x114c70b80b31516 0xf84005865b0012))) (q (q (w 0x4d40368040802f 0x25c5438045013e 0x2c32d800907da 0x1a8c1d8403f87c2) (w 0x10ec05988090e66 0x196c00b81610f72 0x5e01f83e10016 0x1a7c0ef8a310e79)) (q (w 0x1160a3800a8083 0x59e47b80791205 0x5d642880791089 0x17d20bfc0051221) (w 0x35fa0d6c5b5173e 0xed447c41c18386 0x75645a88c48387 0x53632b814d1191)))) (q (q (q (w 0x240f4c4db0c61 0x2c06b80b483df 0x826052891483f3 0xde418b811106b1) (w 0x69401483a5074e 0xc7408482bf0eca 0x82403c81f91192 0x247a014c0a50016)) (q (w 0xa6014857b041a 0x42609282710251 0xc3436d84511aa1 0x389c5ed879f0fee) (w 0x20a40c28601048a 0xccc2a1892903c6 0x29400785130812 0x2322092c00b0052))) (q (q (w 0x294204812505fe 0x2c0148513001e 0x6242dc8070801f 0x21c15e832c8053) (w 0x6842dc835a80e3 0x65c13a4125832e 0x6860cb81b6830b 0x18404389a31035)) (q (w 0x360c5a3881a83f3 0x25ea104c1050b72 0x1ccc49d8a2b0dae 0x3842c4809514d2) (w 0xc0fc82091076 0x29446483e11196 0x105c2748a52812b 0x466030854b0232))))) (q (q (q (q (w 0x154407c840d03fd 0x4243808119024e 0xf8404a857b0a86 0x2944648d971182) (w 0x8c47d40958016 0x2940018929001e 0x20b401440f98666 0xa604a83330006)) (q (w 0x29a4122859102c1 0x22c0c08c0104da 0xccc0018a9d1936 0x172435185148233) (w 0x20045cc83330116 0x914251847f0f4e 0x150c1f0810902fa 0x32c0b4408b905a))) (q (q (w 0xc320b0c74b042e 0xd634d80350dae 0x2b43fb857302c2 0xd7414e8bdb0eb2) (w 0x217c60083870716 0x78c084882102fa 0xccc416808b1206 0x2fc4035408b8a86)) (q (w 0x3ea035c70104ba 0xecc20f8609097a 0x314c0e582b50036 0x1c043ac810900d6) (w 0x150c04586531b4e 0x25407c80290af6 0x6e048800b014a 0xdda014c0cb024d)))) (q (q (q (w 0x1ad42a582bf0422 0x66c3ad83750482 0x454418406b83ee 0x15ec0828a851b06) (w 0x1c2045c01b05fe 0x22a038c34d063a 0xb44818071032e 0xbfc2bd84f300d6)) (q (w 0x8a00dc0910036 0x6c0b389170006 0x582011c3330016 0xd42a1874f0bf6) (w 0xa745ed87590fee 0x30041c3838b06ba 0x424412817d10be 0x8c489854303c6))) (q (q (w 0x195448b891d0666 0x29400d80b502ce 0x24400d88c50016 0x8c1bf805a8047) (w 0x3e4464401b8036 0x23f40a94023814a 0xd6001800b149e 0x15f404b80811731)) (q (w 0xf842e58a8712b2 0xc46588c10f2e 0x150c084819901c2 0x2d8c6cb406b96c6) (w 0x8c01a857b00d6 0x24400d800b014a 0xf7457183be8047 0x15d40c7848103ce))))))) (q (q (q (q (q (q (w 0xafc207839d0ae2 0x2f409281b51092 0x31a41ae8279152a 0x16dc38a80030732) (w 0x63a01ac0a511f6 0x1ae098830503ce 0x2940438d831051 0x6d40cb81210b6e)) (q (w 0x23ec01a8cad0466 0x210201ac00b014a 0xe641ae8a9500d6 0x2c01a8a4f057e) (w 0x23403e8028806b 0xbfc2bd80350a8e 0x23da011c01b0046 0x245c01b40298122))) (q (q (w 0x42201ac0230036 0xd448985430432 0xd6011801b0666 0x20941ae82bd00d5) (w 0x21145428d831542 0x6c39c88f7152a 0x8c01a88c50072 0x61454a884480d7)) (q (w 0x231401c806b011a 0x6e011801b006a 0xbaa011c3cd1221 0x6f44d38851067e) (w 0x79c0b1832d04ae 0x17044688503057e 0x15ec046865303ca 0x24441c680230012)))) (q (q (q (w 0x29400d80270e0e 0x2e448440238016 0x1582035c929006b 0x16dc00588c303d2) (w 0x6c052806b042a 0x2d8c1d5406b8046 0x2c383806b0af6 0x3a035c0230036)) (q (w 0x6c0528929006a 0x58c1bb400f8046 0x234217850303ce 0x293c15f801b11ea) (w 0x1ac00780230016 0x8c00585b703de 0xf8406e4035801e 0x3c01180030caa))) (q (q (w 0xd42bd80151216 0x1ac0a3801b0016 0x3e00580350af6 0x3fc0158a5d0f71) (w 0x1c5400183671506 0x162c48b80238666 0x241419984910e66 0x6c013891d0e2a)) (q (w 0xae00580a5001e 0xf9407380b7082d 0x11040d584f700ca 0xd8434e82450aca) (w 0x23dc32a802b18d2 0x162c2bc8845045e 0x245c00187330f92 0xccc0698913122a))))) (q (q (q (q (w 0x9c48e8715120a 0x3c00580a50036 0x15ec1a9891c8057 0x9c01581d5006b) (w 0x3c00d89050016 0x244481400f814a 0xd9c011893e8037 0xccc643895908ca)) (q (w 0x5dc41d40238e2a 0x286446140278006 0xd442df80270b56 0x4a40be80490a26) (w 0x9e007853b011a 0x4043b182490589 0x14ec046812701ea 0x2a0c06888c68057))) (q (q (w 0x2c052807901c2 0x14ec046812902fa 0x9e007802b004e 0x6a4153861f00e9) (w 0xb54283810506fa 0x374409381430dd6 0x345c08f81ed15f2 0x2c54012878919ae)) (q (w 0xcc29884e50212 0x2c03c80a50bca 0x9bc3cc4025801e 0x47c0cc812700d7) (w 0x9400780a5036e 0x1ac0904071804e 0xc040f3837c80d7 0xb5c2768d5d0266)))) (q (q (q (w 0x203c18e806280eb 0x27dc148826f00ea 0x231c035817d0236 0x1c401380250a6e) (w 0x18e005800f00f2 0x1e42a5811d00e9 0x1c4031800f0016 0x231c100884680c7)) (q (w 0x8ac6d28cb080e3 0xc740e882f280eb 0x1d41288113007a 0x564052826f162a) (w 0x152a01ec00f024e 0x1d600780a50d0a 0x940318071007a 0x18c0388537004e))) (q (q (w 0x9e0138025001e 0x49c0be80df0915 0x6640db403d8252 0xac01280cd0a6e) (w 0x9600785130016 0x152c48885310079 0x1e416382d71562 0xae198800b001e)) (q (w 0x334418853703c5 0xd741c38d5b0316 0x5d4198802b0602 0x144c01380c3004a) (w 0x96007800b00f2 0xddc18083950fd1 0xcb42b481e707d6 0xafc21782a90286)))))) (q (q (q (q (q (w 0x9e04681270252 0x12404681271072 0x3c00580790342 0x2c52015c025014a) (w 0x2c01580330a12 0xae012800f014a 0x1462013c07d004d 0x211c1bf84e70f92)) (q (w 0x2c03c80270342 0xf6012800f014a 0x35c42a582510339 0x1e40158027007a) (w 0x94007800b014a 0x4a40468074804f 0x9e0138025034a 0x442015c19700d5))) (q (q (w 0x4bc015812d02f2 0x943e48791108e 0x14dc29d80510066 0x1e401385130a62) (w 0x3e00580a5001e 0x15b470a8e230491 0x963c485e11ba2 0x157a013c1050145)) (q (w 0xce365802b8196 0x71201ec4f30441 0x41c41d80df1a96 0x3042aa802719ea) (w 0x3c00185e11ba2 0x232402081570b5a 0x3c289835100f2 0x16b42728d170016)))) (q (q (q (w 0x4ac01e88c10f12 0x13943c48d170066 0xba2013c00b00f2 0x76c0f080470356) (w 0x57414d81bf040a 0x12ac43b828b1192 0x2ecc2fa85f11a96 0xd4403c8003030e)) (q (w 0x3c06085bf0a26 0x29cc03b40338016 0x3d42b484d90ec6 0x8a4087817b01be) (w 0x20ec019881b0376 0x230c03c85bf0e4a 0xce00580270256 0xf601d81771185))) (q (q (w 0xd4400180270066 0x12ba013c00b0a26 0x127c413817b032a 0x231c007836700e2) (w 0xa4c1b24027804e 0x3c40b34033801e 0x139466b8d17004a 0x6241a8800f0006)) (q (w 0x2c03c89270a26 0x17d46a58d0c804b 0x7ca020c1890006 0x149c6a787c108ae) (w 0x2ed402085ad0b7a 0xd8c1af832f0c6a 0x20c414f83890716 0x9400c89110376))))) (q (q (q (q (w 0x6241a8800f0006 0x2c03c89270a26 0x1e242d68c50804b 0x1060058079124e) (w 0x10448880991c0d 0x62401281750662 0x2c03c89270a26 0x15a424983ac804b)) (q (w 0x64124807b12fa 0x2a408280f50202 0x940058079124e 0xe1c1b188a88033) (w 0x3c00180cb0086 0xcc406f851306a2 0x244404c89ec8083 0x640ba83310082))) (q (q (w 0x144c0c4802501be 0x30c0058079124e 0x660058513004e 0x20c1a880030079) (w 0x6428985310a76 0x33e401140258016 0x3c289808306a2 0xf619988c6804f)) (q (w 0x1ee453a83bd01fd 0xf401982e7138a 0xd4400180bb187e 0xd9c483896f001e) (w 0x14ec0418025118e 0xf628980190a62 0xfbc0f580b309f1 0x17342e280ff0db2)))) (q (q (q (w 0x9dc3eb87430e7e 0x27f403381490eee 0xe0417182050416 0xd44001832f064a) (w 0x3b40728367001e 0x10e033894a8083 0x104023c0330045 0x20c1a8803d004e)) (q (w 0x144c4b788c70a76 0x642988025120e 0x1af415080108033 0x3a012c1990a6e) (w 0x8a013c7db03b2 0xccc019851306a2 0x6ec51e88308047 0xccc0058079001e))) (q (q (w 0x1f5404e40338046 0x1cc62787630022 0x20c4727817b052a 0x3c1998033147a) (w 0x48c0ac800b00f2 0x8c00c81990a6e 0x66429b84ae8067 0xcc01ec1010032)) (q (w 0x10651e800e8067 0x3a024c333008d 0x3a448840519b96 0x144c0ba80790f92) (w 0x8c29b81590016 0xc1a011c0330032 0x56c37b8139063e 0x15c02a85f90a4a)))))))) (q (q (q (q (q (q (q (w 0x48c0ac8013045a 0xce29b85e5136e 0x344c2a085710289 0x642f289b70a6e) (w 0x9c0b940638046 0x1e4007801d011e 0x9e29b81230016 0x23240b7804d05b5)) (q (w 0x23042b88c4f05c6 0x214689854100c6 0x26dc4658537003e 0x18404f80190bca) (w 0x3c03c802311a2 0x17e200fc3230016 0x9c6f880250baa 0xc8c019801f003a))) (q (q (w 0x230c29b812302b2 0x642f289b70126 0x9ec183401f8046 0x254c29282610dee) (w 0x4c02b80550066 0x26dc29b812302b2 0x1ccc2b880190bca 0x8c4688715003e)) (q (w 0x254a009c00b00f2 0x26a006c00d005e 0x73401286bd02a2 0x3400e80271c46) (w 0x7c39985710026 0x2c03c88d10e2a 0x26dc29b812302b2 0x3600c80230bca)))) (q (q (q (w 0x1343dc88b11711 0x4e007800300da 0x230a006c03d0019 0x3441d87c901d2) (w 0x6429b81590046 0x743ed8284801b 0xd0a00cc00f010a 0x2c02b807b00aa)) (q (w 0x24a40bb401f801e 0x15a2011c91f125e 0x149c012c4370926 0x2c329807907f2) (w 0xd04598402f803e 0x2c03c800f005e 0x315c0488b30805f 0xce007800b09ca))) (q (q (w 0x1f6c011c0030045 0x195c03c8085003a 0x7201ec00f0016 0xbda031c0850fb6) (w 0x8a031c06304d6 0x8e007800b0cae 0x8c1fb80251379 0x2c03c802f007a)) (q (w 0x7c69a40238ca6 0x18c0ec401f8ca6 0x194c03c8173003e 0x7e011800f0016) (w 0x9a011c05f0015 0x2842cf823d013a 0x132410088410332 0x8c47c81590022))))) (q (q (q (q (w 0x144c32d816706a2 0x194c30e83210e1e 0x3c005801f1662 0x5dc0b3401f801a) (w 0xd4400f853b12de 0x3432d85130006 0xa2a00fc00b001e 0x53432b88c900f2)) (q (w 0x3c006865b1182 0x210a006c01f0016 0x7e0018455152a 0x7c48387c9108d) (w 0x1a2400c81b2803f 0x3429d84e50aae 0x14ec268801e8033 0x3200fc019001a))) (q (q (w 0x352011c40b008a 0x249c488817501d6 0x2c03c8513003e 0x64006853b09a2) (w 0x345c01540198046 0x14c427287890aae 0x21ec063808e803f 0x69429b8b1d0252)) (q (w 0x52c25988228047 0x16fc4218d83032e 0xd5c01d871513a2 0xc2f2801f0106) (w 0x6400580790a26 0x10c1c94025801a 0x219c3d982470326 0x22c438a80030026)))) (q (q (q (w 0x4e007806d013e 0x385c2e2858b0909 0x27c0098bbf08a6 0xaac001806d1162) (w 0x2da44334013801e 0xa045df840f0d3a 0x3c155800318d2 0x3fc0328564804f)) (q (w 0x162c0738069131a 0xae2e285cd0006 0x114c0648a871319 0x17140158c1d0382) (w 0xb0c01385ad0b9a 0xc1558013104e 0x1f243c8851306a2 0x249c00c88f9001a))) (q (q (w 0x114a009c00b00f2 0xc61184810b16 0x19741908798804f 0x13403081210c3a) (w 0x2df42e685c5004e 0xd3c1ce835d127e 0x247c0fd82430572 0x343c8800f0026)) (q (w 0x1e449387c9108e 0x1e400f89070016 0x8c012800d0016 0x4e0068019001e) (w 0x7412f820318e1 0x14c401980db0e02 0x2cc4387861d0ca6 0x64007800b0026)))))) (q (q (q (q (q (w 0x23d40b281c2803f 0x196c0b388fd003e 0x341bf80190026 0x2c00780030a26) (w 0x35fc2ba80aa801b 0xfc09f813511a6 0x4f438a800f0006 0x2da43708dfa8027)) (q (w 0x440187b30d42 0x31a457a8003007e 0x66007893f06d2 0x33c3708b69014d) (w 0x3a00fc2a304ee 0x23da011c3330322 0x245c007800301e2 0x2762012c189001a))) (q (q (w 0x940ca81050a8e 0x344228023104a 0x24143e1891c8047 0x340058023000a) (w 0x3403f805a8047 0xb2c03380f2804b 0x119c09d8565013e 0xdac1ce832307a6)) (q (w 0x16fc55080bd06ba 0xc438a8845032e 0xc007805b026e 0x231401288250586) (w 0x24447b800d0046 0x2412012c00d09e6 0x8c0188025006a 0x2b7a011c00d0af6)))) (q (q (q (w 0x26fc409888b00aa 0x1bdc0a7880b046e 0x1e341eb850b01fa 0x179401c81990e02) (w 0x167418d8105001a 0x3401188450a86 0x14023838c804b 0xe44628333004a)) (q (w 0x245c00580230bca 0xc02e4023801a 0x8a013c023004b 0x68c499402b8402) (w 0x24743ac8dd504fe 0x8c02888250056 0x34013857b0a86 0x8c54a805a804f))) (q (q (w 0x9c00688c50072 0x9c7048904804f 0x8e0068023067e 0x9e380823f18e1) (w 0x23ea015c59d0281 0x2f6423d8b9f0cfe 0x62455c845b021a 0x6440068003199a)) (q (w 0x8c01b89030666 0x2441bf882d001e 0x127454c804a805f 0x15fc26081f50932) (w 0xc6352867f0496 0xccc00184fd005d 0xdfc416800d0af6 0x20a2017c00f0046))))) (q (q (q (q (w 0xa4c41080170d0e 0xc1c1ae8385053e 0x222c02b80550486 0x7401586f7137e) (w 0x8fc1eb8c710a16 0x66418d859d01fa 0xdfc4168003020a 0x150c1998023001e)) (q (w 0xae3808091005e 0x42019c3330081 0x1d640c689330886 0xd40248850806b) (w 0xcc2fe881109aa 0x150c1bf882d0056 0x36dc4df402b805e 0x3f4285801d0dee))) (q (q (w 0x4142a1870107ae 0x234a019c59d0636 0x263424081350c6e 0x61c06084bb17de) (w 0x2f46df813d0006 0x8c38a800f0b6e 0x7743ad8903006f 0x230447e8821032e)) (q (w 0xa5c41840398122 0x20ac40d8019024a 0xee01185b91b06 0x1c542db80bd0025) (w 0xf8413340138046 0x1b41dd84190476 0x8c00789ad0962 0xac01d8038807b)))) (q (q (q (w 0x13a01cc00d0af6 0x4d446986e10c6e 0x36fc09e84670276 0x8c2db8715017a) (w 0xc8c1b4800f02aa 0x103c1ae8575073a 0x1d6c48183990b6e 0x230447e81dd0586)) (q (w 0x244011800d0af6 0x69c096403b832a 0x2da201fc39d0392 0xc00b893b0dc2) (w 0x60a00bc00f0046 0x9a400b892f0cba 0x304c01f8323031e 0x8c00488d1005a))) (q (q (w 0x4c0ca80b10016 0x24ec00f83e8802f 0x7e011800f164e 0x3400b803104cd) (w 0x2e3a00bc01f032a 0x65400b88cb052e 0x8c01c803b0b72 0x244006857b0056)) (q (w 0x34dc042801c802f 0x7e2a383fd0252 0x214201cc017073d 0xee4258013007a) (w 0xb0c428875b076d 0x2044425883b0026 0x15ec01c87010076 0x4e00b802b001a))))))) (q (q (q (q (q (q (w 0x12f44688c070c1d 0xcc013835d1026 0xc6c08287970a86 0xac00984350b3a) (w 0x9e18c81b0802f 0x11ac2d6801910a2 0x212c2a180230eca 0x1e5c41d801f1082)) (q (w 0x4e00b802b0026 0x2e7c22e4017804a 0x16b470e85ed1052 0xdd408b874d0426) (w 0x6c38982830eb6 0xffc54a89d10382 0x8c00980090b12 0x342bd80170016))) (q (q (w 0x29c0ef863c802f 0x311c464801f87c2 0x114c0e0882d002e 0x274436b83ff0d22) (w 0x15ec2c4885b037a 0x8c0078013001a 0x77c0534025805e 0x1d6c1ba882901c6)) (q (w 0x9441887011612 0x2f1400b80d9152a 0x1a4422981c1067e 0x162442d81bd07fe) (w 0x4c007800d0af6 0x7c011402b8046 0x311c497401f801e 0xbc3ad8116805f)))) (q (q (q (w 0x1a4454a80250056 0x7c42d81bd07fe 0x70422989d10dae 0x4c19f8bc50b12) (w 0x5e006857b002e 0x4451881af11f5 0x37c0fe85d30d36 0xb94109874d0e96)) (q (w 0xc3436d87131a62 0xa643b980ad0fee 0x2a741af835d06c6 0x6c41687591b46) (w 0x240a382830402 0x8c009833f002e 0x2e42008c00b001e 0x1ecc20880010b22))) (q (q (w 0xd8c14c8c290d22 0x368c54e835f005e 0x2f1400880030232 0xb40078013067e) (w 0x80400580230012 0x46441440018026 0x14419f8bc50022 0xd200fc0130046)) (q (w 0x962a181a309aa 0x401280af003d 0x5c008840b001a 0x8c2e580188003) (w 0xcfc5e280110033 0xeec430401f8026 0xf8449d84170dc2 0x8c00880170a86))))) (q (q (q (q (w 0x94a015c013067e 0x16b4015802f038e 0x694094846b00c2 0x7c468802d0eca) (w 0x8c00b85430012 0x7e000800b001e 0x16b44308a8d0c19 0x106401583bb094a)) (q (w 0x206c1f0806d082e 0x5c2a1800f1192 0x4c19f80230022 0x150c0d280268027) (w 0x2bc00940278eb2 0x7c3ac8025004e 0x44205800d0002 0x2d8c4884001802e))) (q (q (w 0x8c0048001000a 0x299436740118016 0x244416184d3073a 0x15840118009000a) (w 0x2c00680010022 0x4c01b88228027 0x210c1ae869b032e 0x15ec54a83991b7e)) (q (w 0x244447a81470cde 0x442b0890b000a 0x8c0048001001a 0x6448840118016) (w 0x24000890b000a 0x6008800b0046 0x432d800d0051 0x308a004c00f0016)))) (q (q (q (w 0x2ccc1ed847b026a 0x194c0068bbf0c92 0x244598861d0cae 0x36fc34d813d0b6e) (w 0x3c00580010012 0x20840ca80308023 0xccc02e81911082 0x4400d824d0506)) (q (w 0x3400180911662 0x2c000865b09e6 0x2d8c0044011801e 0x6c27981470506) (w 0x15ec0488b31015e 0x432d800d0022 0x2472004c00b001e 0xc48b890502ca))) (q (q (w 0x340058009000a 0x12040b58bee8023 0xf6c4f7851d09c2 0x24fc05e869b0c92) (w 0x16dc09e8dbf0c3a 0xc48889090e2a 0x3c00086570ca6 0x440058009000a)) (q (w 0x145c1ed89368027 0x28845428ae5030e 0x70407683bb08b2 0x136c2c08dc114b2) (w 0x195c32d80110026 0x24002800f0002 0xe32008c00d0016 0x51c1d5800501ae)))))) (q (q (q (q (q (w 0x442bd87070cb6 0x2c32b800d0012 0x161a000c001001e 0x16000810b00f2) (w 0x1202004c0010b31 0x4003400b854a 0x40858586800f 0x160028006801b)) (q (w 0x6c72c8c2503e1 0x37f40d68429070e 0x74c11181030646 0xab447e88fb1662) (w 0xdc404884270506 0x416783cf09e6 0x2a007c0090006 0x256405e85710aea))) (q (q (w 0x36fc09e85b7149e 0xc8c085865b0e2a 0xb2005c001055a 0x109c0e9800b0206) (w 0x416784f30ab6 0x24001857b001e 0x6e2002c0050a26 0x14000854307ea)) (q (w 0x160008009079e 0x87410f82070a09 0x32004c31d03da 0x4002810b10d2) (w 0x42ad40059af2 0x3600082ce8017 0x1c12007c00103a5 0x442940118002)))) (q (q (q (w 0x5e00088588027 0x2fa00cc00110d1 0x41e7401b8002 0x8e000871c803f) (w 0xdc2012c001039d 0x401040278002 0xa600082228043 0xb4a015c001033d)) (q (w 0x4077402d8002 0xc600080f6805f 0xbea019c00102d9 0x113c12740018002) (w 0xd65c4815f02aa 0x21cc0b884df0041 0xd42c58b07048e 0x2df449f8a5d0d3a))) (q (q (w 0x5fc48740218e2a 0xde06188ce806b 0x2c009802d0039 0xbc0128009004a) (w 0x423b8e368013 0x96014800d0016 0x2242698225086d 0x4c018896f0cde)) (q (w 0xd9c0bb849f104e 0xd441bf800d0016 0x102c00180090a26 0xcc01088f8805b) (w 0x5941b3802d123e 0xce4001851306a2 0x7c6fe87150856 0xa40128cf917fa))))) (q (q (q (q (w 0x8c00d40218012 0x4c1128d86805b 0xc41ae8c07001a 0x84017c00b0002) (w 0xce40ba402186fe 0x6c1ae8023070e 0xa41bf800b0002 0x126a010c5130042)) (q (w 0xdfc005801b0046 0x14a00dc021004a 0x9840eb80c50982 0x213c0088339040e) (w 0x3c54f805900aa 0x89400b801d0046 0x401880190056 0x24006800b0026))) (q (q (w 0x6c49c802906fe 0xd74000400d8042 0x1a000cd7b001a 0xd2006c00116c6) (w 0xa4002800d14f6 0x4003857b0b72 0x3c53d806e801f 0xa4002857b0b72)) (q (w 0xd2007c001000e 0x4003800516c6 0x37c01187828023 0x5400689390032) (w 0x3c00080070022 0x230a000c00f1a8a 0x360008005004e 0x40138455118d)))) (q (q (w 0xba001c00d0006 0xe0038003004e 0x232446786570ac1 0x7c0028513004e) (w 0xda003c0010012 0xc0038001004e 0x23146bd8003800e 0x334446840078002)) (q (w 0x1a3401681068013 0x2c5b7875f118e 0x1446180070006 0x400180090002) (w 0x30ec2 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h28 h44 h58 h59 h62 h64 h75 h76 h91 h92 h114 h120 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2614020 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,Z995,Z1811,Z2468⟩,⟨⟨Z180,Z4008,Z180,Z180⟩,(R u85 Z1158 85),(R u37 Z1961 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u76 Z496 76),Z4111,(R u76 Z496 76),(R u76 Z496 76)⟩,(R (R (R u91 (R Z1390 u75 75) 91) u92 92) u123 123),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 (R u114 Z2980 114) 121)⟩,⟨(R u15 Z780 15),Z1620,(R u62 Z2341 62),Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3906,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1040 u92 92),Z1847,(R u114 Z2586 114)⟩,⟨⟨Z291,Z4031,Z291,Z291⟩,(R Z1205 u56 56),(R u101 Z1999 101),(R Z2829 u56 56)⟩,⟨⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z4135,(R (R u76 (R Z612 u75 75) 76) u92 92),(R (R u76 (R Z612 u75 75) 76) u92 92)⟩,(R u85 Z1488 85),(R Z2217 u123 123),(R u121 Z3143 121)⟩,⟨(R u76 Z820 76),(R Z1655 u92 92),Z2373,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 (R Z1888 u5 5) 37),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z400,Z4067,Z400,Z400⟩,(R u120 Z1227 120),(R u120 Z2047 120),(R u120 Z2893 120)⟩,⟨Z678,(R u62 Z1520 62),Z2261,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z897,Z1727,Z2394,Z3560⟩⟩,⟨⟨⟨Z141,Z3990,Z141,Z141⟩,(R u85 Z1110 85),(R u37 Z1911 37),(R u114 Z2676 114)⟩,⟨⟨Z465,Z4086,Z465,Z465⟩,Z1296,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨Z723,Z1557,(R u101 Z2304 101),(R u120 Z3308 120)⟩,⟨Z946,Z1773,(R Z2432 u79 79),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1014 u28 28) u148 148),Z1817,Z2476⟩,⟨⟨(R u76 Z185 76),Z4016,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1168 85),(R u37 Z1971 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u76 Z500 76),Z4117,(R u76 Z500 76),(R u76 Z500 76)⟩,(R u21 Z1449 21),Z2165,(R Z3099 u123 123)⟩,⟨(R u15 Z787 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u62 Z2345 62),Z3415⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3911,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1050 21),Z1855,(R u114 Z2591 114)⟩,⟨⟨(R u15 Z309 15),Z4037,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u120 Z1215 120),Z2018,(R u120 Z2839 120)⟩,⟨⟨(R (R u76 (R Z616 u75 75) 76) u92 92),Z4148,(R (R u76 (R Z616 u75 75) 76) u92 92),(R (R u76 (R Z616 u75 75) 76) u92 92)⟩,(R u62 Z1504 62),(R (R Z2222 u75 75) u123 123),(R u62 Z3166 62)⟩,⟨(R Z827 u79 79),Z1659,(R Z2380 u126 126),Z3501⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3954,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1080 21),(R u101 Z1892 101),(R Z2641 u123 123)⟩,⟨⟨Z404,Z4072,Z404,Z404⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R u120 Z2903 120)⟩,⟨Z690,Z1532,(R u76 Z2265 76),(R Z3258 u123 123)⟩,⟨Z921,(R u114 Z1750 114),(R u15 Z2400 15),Z3613⟩⟩,⟨⟨⟨Z154,Z3994,Z154,Z154⟩,Z1129,(R u101 Z1932 101),(R u120 Z2680 120)⟩,⟨⟨Z477,Z4093,Z477,Z477⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u121 Z2100 121),(R u121 Z2933 121)⟩,⟨(R u15 Z729 15),(R u15 Z1569 15),(R u101 Z2313 101),Z3317⟩,⟨Z968,Z1784,Z2439,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3896,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1019,Z1822,Z2484⟩,⟨⟨Z247,Z4021,Z247,Z247⟩,Z1182,(R u101 Z1985 101),Z2753⟩,⟨⟨Z504,Z4123,Z504,Z504⟩,(R u21 Z1458 21),Z2169,(R (R Z3103 u92 92) u123 123)⟩,⟨Z797,Z1640,(R u62 Z2349 62),Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3917,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),Z1866,Z2600⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1219,Z2029,Z2850⟩,⟨⟨(R Z643 u5 5),Z4156,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1512,(R u76 Z2253 76),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1678 1) 37),Z2385,Z3519⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3960,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1102 u150 150),(R u101 Z1898 101),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z414 1),Z4078,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1268 121),Z2055,(R u120 Z2909 120)⟩,⟨Z705,Z1543,(R u76 Z2269 76),(R Z3263 u123 123)⟩,⟨(R u114 Z925 114),(R u114 Z1754 114),Z2409,Z3641⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3998,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u21 Z1133 21),(R u101 Z1937 101),(R u120 (R u114 Z2686 114) 120)⟩,⟨⟨(R Z481 u12 12),Z4101,(R Z481 u12 12),(R Z481 u12 12)⟩,(R Z1335 u92 92),Z2112,(R u121 Z2941 121)⟩,⟨(R u15 Z735 15),Z1583,Z2329,Z3322⟩,⟨Z972,Z1796,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3901,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1034,(R (R Z1843 u44 44) u164 164),Z2488⟩,⟨⟨Z286,Z4025,Z286,Z286⟩,Z1193,(R u101 Z1995 101),(R u120 Z2795 120)⟩,⟨⟨(R u76 Z602 76),Z4128,(R u76 Z602 76),(R u76 Z602 76)⟩,(R u85 Z1478 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u76 Z816 76),Z1647,Z2362,Z3475⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),Z1870,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z372,Z4047,Z372,Z372⟩,(R u120 Z1223 120),(R u120 Z2043 120),(R u120 Z2887 120)⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4166,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,(R u62 Z1516 62),Z2257,Z3211⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1704 65) 101),(R u15 Z2389 15),Z3525⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u37 Z1906 37),Z2657⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u121 Z1280 121),Z2064,(R u57 Z2924 57)⟩,⟨Z719,(R Z1551 u126 126),(R u37 Z2284 37),(R u120 Z3298 120)⟩,⟨Z930,Z1760,Z2416,Z3661⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4004,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u21 Z1144 21),Z1957,(R u120 Z2690 120)⟩,⟨⟨(R u76 Z489 76),Z4105,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1339,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R u121 Z2945 121) u123 123)⟩,⟨(R (R u15 Z748 15) u143 143),(R u91 Z1592 91),(R u62 Z2335 62),Z3328⟩,⟨Z985,Z1800,Z2464,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1001,Z1812,Z2471⟩,⟨⟨(R u76 Z181 76),Z4011,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u85 Z1159 85),(R u37 Z1962 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u76 Z497 76),Z4113,(R u76 Z497 76),(R u76 Z497 76)⟩,(R (R (R u91 (R Z1391 u75 75) 91) u92 92) u123 123),Z2150,(R u121 (R u114 Z2981 114) 121)⟩,⟨(R u15 Z781 15),(R (R Z1627 u28 28) u160 160),Z2342,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3907,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1041 u92 92),Z1848,(R u114 Z2588 114)⟩,⟨⟨(R Z296 u69 69),Z4033,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1206 u56 56),(R u101 Z2000 101),(R Z2830 u56 56)⟩,⟨⟨(R u76 (R Z613 u75 75) 76),Z4136,(R u76 (R Z613 u75 75) 76),(R u76 (R Z613 u75 75) 76)⟩,Z1500,(R (R Z2219 u75 75) u123 123),(R u121 Z3144 121)⟩,⟨(R u76 Z821 76),Z1656,(R Z2376 u126 126),Z3495⟩⟩,⟨⟨⟨Z88,Z3950,Z88,Z88⟩,Z1076,(R u101 Z1889 101),Z2627⟩,⟨⟨Z401,Z4068,Z401,Z401⟩,(R u120 Z1228 120),Z2048,(R u120 Z2894 120)⟩,⟨Z683,Z1521,(R u76 Z2262 76),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z906 u50 50),(R Z1735 u50 50),(R u15 Z2395 15),Z3598⟩⟩,⟨⟨⟨Z147,Z3991,Z147,Z147⟩,(R u85 Z1111 85),(R u37 Z1912 37),(R u114 Z2677 114)⟩,⟨⟨Z466,Z4089,Z466,Z466⟩,Z1305,(R u57 Z2080 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u15 Z725 15),(R u15 Z1561 15),(R u101 Z2307 101),Z3309⟩,⟨(R Z957 u27 27),Z1774,(R Z2434 u79 79),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1015 u28 28) u148 148),Z1818,Z2480⟩,⟨⟨Z186,Z4017,Z186,Z186⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u76 Z501 76),Z4118,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u21 Z1452 21),Z2166,(R (R Z3100 u92 92) u123 123)⟩,⟨Z791,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u62 Z2346 62),Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3912,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1052 21),Z1857,(R u114 Z2592 114)⟩,⟨⟨(R Z323 u5 5),Z4038,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1216,Z2020,(R u120 Z2840 120)⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4149,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,(R u62 Z1507 62),Z2250,(R u62 Z3168 62)⟩,⟨Z830,(R u37 (R u1 Z1666 1) 37),(R Z2381 u126 126),Z3505⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3955,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1081 21),(R u101 Z1894 101),(R Z2642 u123 123)⟩,⟨⟨Z405,Z4073,Z405,Z405⟩,(R u57 Z1245 57),Z2052,(R u120 Z2906 120)⟩,⟨(R Z692 u142 142),Z1537,Z2266,(R Z3259 u123 123)⟩,⟨(R u114 Z922 114),Z1751,(R u15 Z2401 15),Z3632⟩⟩,⟨⟨⟨Z157,Z3995,Z157,Z157⟩,(R u21 Z1130 21),(R u101 Z1933 101),Z2683⟩,⟨⟨Z478,Z4094,Z478,Z478⟩,(R (R Z1313 u58 58) u154 154),(R u121 Z2102 121),(R u121 Z2934 121)⟩,⟨(R u15 Z730 15),(R u15 Z1573 15),(R u101 Z2316 101),Z3318⟩,⟨Z969,Z1785,Z2444,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3898,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1021,Z1831,Z2485⟩,⟨⟨Z258,Z4022,Z258,Z258⟩,Z1187,(R u101 Z1986 101),(R (R Z2776 u50 50) u56 56)⟩,⟨⟨Z510,Z4124,Z510,Z510⟩,(R u21 Z1462 21),Z2170,Z3105⟩,⟨(R Z803 u12 12),Z1641,Z2351,Z3447⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3941,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1061 85),Z1867,Z2606⟩,⟨⟨Z359,Z4043,Z359,Z359⟩,Z1220,(R Z2034 u56 56),Z2852⟩,⟨⟨Z650,Z4157,Z650,Z650⟩,(R u62 Z1513 62),Z2254,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1692 65) 101),(R u15 Z2386 15),Z3521⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3981,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1103 85),(R u101 Z1901 101),Z2647⟩,⟨⟨(R u1 Z420 1),Z4079,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u121 Z1271 121),(R u120 Z2056 120),(R u120 Z2910 120)⟩,⟨Z714,(R Z1548 u126 126),Z2270,(R u120 Z3295 120)⟩,⟨(R u114 Z927 114),(R u114 Z1755 114),Z2411,Z3644⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3999,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u21 Z1140 21),(R u101 Z1938 101),(R u114 Z2687 114)⟩,⟨⟨(R Z482 u12 12),Z4102,(R Z482 u12 12),(R Z482 u12 12)⟩,(R Z1336 u92 92),Z2117,(R u121 Z2942 121)⟩,⟨(R u15 Z736 15),(R u91 Z1584 91),Z2330,Z3323⟩,⟨(R u91 Z979 91),Z1797,(R (R Z2459 u64 64) u176 176),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3903,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1036 u92 92),(R (R Z1844 u44 44) u164 164),(R Z2511 u50 50)⟩,⟨⟨Z287,Z4027,Z287,Z287⟩,Z1194,(R u101 Z1996 101),Z2806⟩,⟨⟨(R u76 Z604 76),Z4130,(R u76 Z604 76),(R u76 Z604 76)⟩,(R u85 Z1481 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨Z817,Z1648,Z2366,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3946,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1068 85),(R u37 Z1873 37),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R Z375 u136 136),Z4049,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u120 Z1224 120),Z2044,(R u120 Z2888 120)⟩,⟨Z671,Z1517,(R u76 Z2258 76),Z3231⟩,⟨(R u85 (R u65 Z875 65) 85),Z1712,Z2390,Z3545⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3987,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u37 Z1907 37),Z2667⟩,⟨⟨(R u65 Z450 65),Z4083,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨Z720,(R Z1552 u126 126),(R u37 Z2287 37),(R u120 Z3299 120)⟩,⟨Z936,Z1765,Z2420,Z3663⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4005,(R u76 Z176 76),(R u76 Z176 76)⟩,(R Z1154 u151 151),Z1958,(R u120 Z2691 120)⟩,⟨⟨Z491,Z4107,Z491,Z491⟩,(R Z1340 u92 92),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 (R u114 Z2974 114) 121)⟩,⟨(R (R u15 Z749 15) u143 143),(R u91 Z1597 91),Z2336,Z3351⟩,⟨Z989,Z1801,Z2465,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3823,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1011 u28 28) u148 148),Z1813,Z2472⟩,⟨⟨(R u76 Z182 76),Z4012,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u76 Z498 76),Z4114,(R u76 Z498 76),(R u76 Z498 76)⟩,(R (R (R u91 (R Z1392 u75 75) 91) u92 92) u123 123),Z2152,(R u121 Z2982 121)⟩,⟨(R u15 Z785 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u62 Z2343 62),Z3385⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3908,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 Z1044 21),Z1849,(R u114 Z2589 114)⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1213,Z2011,(R u120 Z2837 120)⟩,⟨⟨(R (R u76 (R Z614 u75 75) 76) u92 92),Z4138,(R (R u76 (R Z614 u75 75) 76) u92 92),(R (R u76 (R Z614 u75 75) 76) u92 92)⟩,Z1501,(R (R Z2220 u75 75) u123 123),(R u121 Z3150 121)⟩,⟨(R u76 Z822 76),(R Z1657 u92 92),(R Z2378 u126 126),Z3496⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3951,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u101 Z1890 101),Z2630⟩,⟨⟨Z402,Z4069,Z402,Z402⟩,Z1229,(R u120 Z2049 120),(R u120 Z2896 120)⟩,⟨Z684,Z1527,Z2263,Z3247⟩,⟨(R Z908 u50 50),(R Z1737 u50 50),(R u15 Z2398 15),Z3609⟩⟩,⟨⟨⟨Z148,Z3992,Z148,Z148⟩,(R u85 Z1112 85),(R u37 Z1913 37),(R u120 Z2678 120)⟩,⟨⟨Z469,Z4090,Z469,Z469⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u121 Z2931 121)⟩,⟨(R u15 Z727 15),Z1562,(R u101 Z2310 101),(R u120 Z3310 120)⟩,⟨(R Z962 u27 27),Z1775,Z2435,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1016,Z1819,Z2482⟩,⟨⟨(R u76 Z187 76),Z4019,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1170 85),(R u37 Z1974 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z502,Z4119,Z502,Z502⟩,(R u21 Z1455 21),Z2167,(R (R Z3101 u92 92) u123 123)⟩,⟨Z792,Z1634,Z2347,Z3418⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3913,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u21 Z1057 21),Z1859,(R u114 Z2593 114)⟩,⟨⟨Z333,Z4039,Z333,Z333⟩,(R u120 Z1217 120),Z2022,(R u120 Z2841 120)⟩,⟨⟨(R u15 Z621 15),Z4151,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u62 Z1510 62),Z2251,(R u62 Z3178 62)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1672 1) 37),Z2382,Z3506⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3956,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1083 21),(R u101 Z1895 101),(R Z2644 u123 123)⟩,⟨⟨Z406,Z4074,Z406,Z406⟩,(R Z1256 u27 27),(R u120 Z2053 120),(R u120 Z2907 120)⟩,⟨(R Z695 u142 142),Z1538,(R u76 Z2267 76),(R Z3260 u123 123)⟩,⟨Z923,(R u114 Z1752 114),(R u15 Z2402 15),Z3635⟩⟩,⟨⟨⟨Z160,Z3996,Z160,Z160⟩,(R u21 Z1131 21),(R u101 Z1934 101),(R u120 (R u114 Z2684 114) 120)⟩,⟨⟨Z479,Z4097,Z479,Z479⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u121 Z2106 121),(R u121 Z2939 121)⟩,⟨(R u15 Z731 15),(R Z1575 u27 27),(R u101 Z2317 101),Z3319⟩,⟨(R u91 Z970 91),Z1788,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3899,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1022,(R (R Z1839 u44 44) u164 164),Z2486⟩,⟨⟨(R Z272 u5 5),Z4023,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1188,(R u101 Z1987 101),(R u120 (R u114 Z2791 114) 120)⟩,⟨⟨(R u15 Z525 15),Z4126,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1470 u157 157),Z2181,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u76 Z814 76),Z1642,Z2356,Z3449⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3942,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),Z1868,Z2610⟩,⟨⟨Z370,Z4044,Z370,Z370⟩,(R u120 Z1221 120),(R Z2035 u56 56),Z2858⟩,⟨⟨Z651,Z4160,Z651,Z651⟩,Z1514,Z2255,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1698 65) 101),Z2387,Z3522⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3982,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u101 (R Z1904 u69 69) 101),Z2655⟩,⟨⟨(R u65 Z440 65),Z4080,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u120 Z2057 120),(R u120 Z2911 120)⟩,⟨Z715,(R Z1549 u126 126),Z2276,Z3296⟩,⟨(R u114 Z928 114),(R u114 Z1757 114),Z2413,Z3645⟩⟩,⟨⟨⟨Z173,Z4000,Z173,Z173⟩,(R u21 Z1141 21),(R u101 Z1940 101),(R u114 Z2688 114)⟩,⟨⟨(R u76 Z486 76),Z4103,(R u76 Z486 76),(R u76 Z486 76)⟩,(R Z1337 u92 92),Z2126,(R u121 Z2943 121)⟩,⟨(R u15 Z743 15),(R u91 Z1586 91),(R u62 Z2332 62),Z3325⟩,⟨(R u91 Z980 91),Z1798,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3774⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3904,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1037 u92 92),Z1845,(R u121 (R u114 Z2516 114) 121)⟩,⟨⟨Z288,Z4028,Z288,Z288⟩,Z1196,(R u101 Z1997 101),Z2823⟩,⟨⟨(R u76 Z606 76),Z4132,(R u76 Z606 76),(R u76 Z606 76)⟩,(R u85 Z1482 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨Z818,(R Z1653 u92 92),Z2368,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1069 85),(R u37 Z1875 37),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z376 u136 136),Z4065,(R Z376 u136 136),(R Z376 u136 136)⟩,Z1225,(R u120 Z2045 120),(R u120 Z2891 120)⟩,⟨Z674,(R u62 Z1518 62),(R u76 Z2259 76),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z883,Z1723,(R u15 Z2391 15),Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3988,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1108 85),(R u37 Z1908 37),(R u120 (R u114 Z2674 114) 120)⟩,⟨⟨(R Z455 u75 75),Z4084,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1293,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨Z721,Z1553,(R u37 Z2296 37),Z3300⟩,⟨Z942,Z1770,Z2425,Z3665⟩⟩,⟨⟨⟨Z177,Z4006,Z177,Z177⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u120 Z2692 120)⟩,⟨⟨Z492,Z4108,Z492,Z492⟩,(R u91 Z1378 91),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2975 121)⟩,⟨Z777,(R Z1603 u79 79),(R u62 Z2339 62),Z3352⟩,⟨Z990,Z1808,Z2466,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3824,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1013 u28 28) u148 148),Z1814,Z2475⟩,⟨⟨(R u76 Z184 76),Z4015,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u76 Z499 76),Z4115,(R u76 Z499 76),(R u76 Z499 76)⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),Z2164,Z3052⟩,⟨(R u15 Z786 15),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2344,Z3412⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3909,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1046 21),Z1854,(R u114 Z2590 114)⟩,⟨⟨(R u15 Z308 15),Z4036,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1214,Z2016,(R u120 Z2838 120)⟩,⟨⟨(R (R u76 (R Z615 u75 75) 76) u92 92),Z4140,(R (R u76 (R Z615 u75 75) 76) u92 92),(R (R u76 (R Z615 u75 75) 76) u92 92)⟩,Z1503,(R (R Z2221 u75 75) u123 123),(R Z3155 u126 126)⟩,⟨Z823,(R Z1658 u92 92),(R Z2379 u126 126),Z3500⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3952,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1891 101),Z2639⟩,⟨⟨Z403,Z4070,Z403,Z403⟩,Z1235,Z2050,(R u120 Z2899 120)⟩,⟨Z689,Z1529,(R u76 Z2264 76),Z3257⟩,⟨Z920,Z1749,Z2399,Z3610⟩⟩,⟨⟨⟨Z151,Z3993,Z151,Z151⟩,Z1128,(R u37 Z1915 37),(R u120 Z2679 120)⟩,⟨⟨Z476,Z4092,Z476,Z476⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u121 Z2932 121)⟩,⟨(R u15 Z728 15),(R u15 Z1563 15),(R u101 Z2311 101),(R Z3313 u126 126)⟩,⟨(R u91 Z967 91),Z1782,Z2437,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1018,Z1821,Z2483⟩,⟨⟨Z190,Z4020,Z190,Z190⟩,(R u85 Z1171 85),(R Z1983 u167 167),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z503,Z4121,Z503,Z503⟩,(R u21 Z1456 21),Z2168,(R (R Z3102 u92 92) u123 123)⟩,⟨Z793,Z1635,(R u62 Z2348 62),Z3420⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3915,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1865,Z2594⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4040,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u120 Z1218 120),Z2024,Z2849⟩,⟨⟨(R u15 Z622 15),Z4153,(R u15 Z622 15),(R u15 Z622 15)⟩,Z1511,Z2252,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1677 1) 37),Z2383,Z3517⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1085 21),(R u101 Z1896 101),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z408 1),Z4076,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u120 Z2054 120),(R u120 Z2908 120)⟩,⟨(R Z697 u142 142),Z1540,(R u76 Z2268 76),(R Z3262 u123 123)⟩,⟨(R u114 Z924 114),Z1753,Z2403,Z3639⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3997,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u21 Z1132 21),(R u101 Z1936 101),(R u120 (R u114 Z2685 114) 120)⟩,⟨⟨(R Z480 u12 12),Z4098,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1331,(R u121 Z2109 121),(R u121 Z2940 121)⟩,⟨(R u15 Z734 15),(R u91 Z1580 91),(R u101 Z2320 101),Z3321⟩,⟨(R u91 Z971 91),Z1791,(R (R Z2457 u44 44) u176 176),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3900,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1025,(R (R Z1842 u44 44) u164 164),Z2487⟩,⟨⟨Z284,Z4024,Z284,Z284⟩,Z1190,(R u101 Z1988 101),(R u120 (R u114 Z2792 114) 120)⟩,⟨⟨(R u15 Z530 15),Z4127,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u85 Z1475 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u76 Z815 76),Z1646,Z2359,Z3471⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1064 85),Z1869,Z2613⟩,⟨⟨Z371,Z4045,Z371,Z371⟩,Z1222,Z2042,(R u120 Z2886 120)⟩,⟨⟨(R (R Z668 u69 69) u79 79),Z4161,(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R u62 Z1515 62),(R u76 Z2256 76),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1703 65) 101),Z2388,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3983,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),Z1905,Z2656⟩,⟨⟨(R u65 Z441 65),Z4081,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2059,(R u57 Z2923 57)⟩,⟨Z718,(R Z1550 u126 126),(R u37 Z2278 37),Z3297⟩,⟨(R u114 Z929 114),(R u114 Z1758 114),Z2414,Z3651⟩⟩,⟨⟨⟨Z174,Z4003,Z174,Z174⟩,(R u21 Z1142 21),(R u101 Z1941 101),(R u114 Z2689 114)⟩,⟨⟨(R u76 Z488 76),Z4104,(R u76 Z488 76),(R u76 Z488 76)⟩,(R Z1338 u92 92),Z2135,(R u121 Z2944 121)⟩,⟨(R (R u15 Z745 15) u143 143),Z1588,Z2333,Z3327⟩,⟨(R u91 Z982 91),Z1799,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3810⟩⟩⟩,⟨⟨⟨⟨Z35,Z3905,Z35,Z35⟩,(R Z1039 u92 92),Z1846,(R u114 Z2583 114)⟩,⟨⟨Z289,Z4029,Z289,Z289⟩,Z1199,(R u101 Z1998 101),Z2824⟩,⟨⟨(R u76 Z609 76),Z4134,(R u76 Z609 76),(R u76 Z609 76)⟩,(R u85 Z1487 85),Z2201,(R u57 Z3124 57)⟩,⟨Z819,(R Z1654 u92 92),Z2370,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1073 85),(R u37 Z1876 37),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z377 u136 136),Z4066,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u120 Z1226 120),Z2046,(R u120 Z2892 120)⟩,⟨Z677,(R u62 Z1519 62),Z2260,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z894,Z1725,(R u15 Z2392 15),Z3559⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3989,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1109 85),(R u37 Z1910 37),(R u114 Z2675 114)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,Z1294,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨Z722,(R u15 Z1556 15),(R Z2299 u173 173),(R u120 Z3307 120)⟩,⟨Z943,Z1771,(R Z2430 u79 79),Z3668⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4007,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1157 85),(R u37 Z1960 37),Z2700⟩,⟨⟨Z495,Z4109,Z495,Z495⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),(R (R Z2142 u58 58) u170 170),(R u121 Z2976 121)⟩,⟨(R u15 Z779 15),Z1606,Z2340,Z3357⟩,⟨Z992,Z1809,Z2467,Z3817⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
