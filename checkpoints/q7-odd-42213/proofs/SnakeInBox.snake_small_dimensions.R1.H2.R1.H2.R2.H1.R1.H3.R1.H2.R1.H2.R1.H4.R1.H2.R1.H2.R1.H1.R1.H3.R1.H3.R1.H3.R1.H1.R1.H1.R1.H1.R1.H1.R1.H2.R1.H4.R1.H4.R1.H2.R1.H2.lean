import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s2508504 : Store4 := (node (node (node (node (node (lf 548869) (lf 4161159206) (lf 1117015867454570708) (lf 2072701)) (node (lf 2951695242168969052168) (lf 46734412161093) (lf 15101206689) (lf 3244363)) (node (lf 2214830097) (lf 8560262138234951729288) (lf 132506789388457) (lf 16644333688)) (node (lf 1417261) (lf 132505178595529) (lf 508967238281003088) (lf 139651399532616))) (node (node (lf 4630585349) (lf 33539064504349) (lf 15101239501) (lf 1148555359906676926)) (node (lf 1946329107) (lf 125908377247941) (lf 8707908163813707907236) (lf 3187075)) (node (lf 55528894341157) (lf 1794243) (lf 1958123) (lf 16912810108)) (node (lf 7449485359) (lf 8855378520966094717072) (lf 1007667) (lf 131955757547606))) (node (node (lf 13355786375) (lf 16980091061) (lf 6510338139) (lf 3227925)) (node (lf 117110136283283) (lf 98531217821735768159698950) (lf 131407143526599) (lf 138548129792016)) (node (lf 6912532487) (lf 5436465223) (lf 139104396091597) (lf 13422362691)) (node (lf 1450033) (lf 5704925204) (lf 1859795) (lf 136354743648356))) (node (node (lf 110512261111941) (lf 17114325167) (lf 123710025162959) (lf 3326257)) (node (lf 6107144219) (lf 44535120453641) (lf 62129454227529) (lf 136349911810076)) (node (lf 15637815465) (lf 16040845519) (lf 110620845065368920025317422) (lf 16643981379)) (node (lf 434227) (lf 9076798002144061571270) (lf 16712130775) (lf 136355548954736)))) (node (node (node (lf 1106053) (lf 1482921) (lf 1794139) (lf 68727664902204)) (node (lf 7674638256168252850316) (lf 55530236715013) (lf 15504023779) (lf 3277139)) (node (lf 10805813393) (lf 745549) (lf 136905372803241) (lf 1376323)) (node (lf 4094009381) (lf 123709085556937) (lf 132507192107217) (lf 126458065109076))) (node (node (lf 10000343173) (lf 68723570810925) (lf 15101173917) (lf 3187075)) (node (lf 46732801122323) (lf 8412670170696942895236) (lf 1892455) (lf 11275468816)) (node (lf 99517413531813) (lf 5436448837) (lf 68727060930661) (lf 109963242962996)) (node (lf 4228243471) (lf 5704933395) (lf 67076786634802) (lf 125359358771296))) (node (node (lf 13355901063) (lf 103915996946589) (lf 69825498701903) (lf 3326245)) (node (lf 117110136283269) (lf 127008023060679) (lf 8781695141208057757862) (lf 98966515908636)) (node (lf 783718705347707014) (lf 7449731143) (lf 139104127590573) (lf 14362001475)) (node (lf 132503030849705) (lf 16443449557) (lf 16980582645) (lf 15772467302))) (node (node (lf 900812293645844612) (lf 1548465) (lf 140202699579599) (lf 3309885)) (node (lf 33537051025429) (lf 468418346611163204) (lf 132506789404901) (lf 12080930868)) (node (lf 876589) (lf 1712209) (lf 132507192058031) (lf 17046683715)) (node (lf 12550840499) (lf 9076798002144061472918) (lf 2039929) (lf 139654620758136)))) (node (node (node (lf 1204359) (lf 16644473000) (lf 1794203) (lf 69826438225983)) (node (lf 369322658980069395) (lf 97926090784102505085681668) (lf 55531981545509) (lf 3309933)) (node (lf 303139) (lf 12175328519692063703106) (lf 9150634525732254580904) (lf 14362673238)) (node (lf 15906250925) (lf 123709085556881) (lf 1085498367919587536) (lf 136353669906516))) (node (node (lf 13221798021) (lf 11658900734477227884572) (lf 16980287645) (lf 3260675)) (node (lf 3556941829) (lf 56630151028807) (lf 56631493189671) (lf 116557896908816)) (node (lf 125906229502117) (lf 1712333) (lf 68727060930605) (lf 125356405981236)) (node (lf 12819243183) (lf 14430150867) (lf 2007251) (lf 131956428636256))) (node (node (lf 1140924423) (lf 516155) (lf 6376087639) (lf 3309863)) (node (lf 14362534022) (lf 127008023044231) (lf 1908841) (lf 116558702215196)) (node (lf 92919941079177) (lf 4058707078566841466894) (lf 1957999) (lf 15301640259)) (node (lf 132503030833321) (lf 1761367) (lf 16980549845) (lf 139653412798566))) (node (node (lf 112711552868493) (lf 581699) (lf 1843297) (lf 3293509)) (node (lf 34087008157710) (lf 110514274869385) (lf 136905372803303) (lf 14228414548)) (node (lf 1433773) (lf 53331750395977) (lf 140203773452463) (lf 123158724870216)) (node (lf 1482805) (lf 136903762043093) (lf 8389615707) (lf 1482805)))) (node (node (node (lf 1597587) (lf 8254890043) (lf 15101288605) (lf 69826371108926)) (node (lf 12013723795) (lf 125907840344261) (lf 468429893160960036) (lf 3285391)) (node (lf 1368227) (lf 1925325) (lf 909419) (lf 1376363)) (node (lf 8707709976289488437388) (lf 132505178546321) (lf 1085498367650955440) (lf 125358687682646))) (node (node (lf 4765048839) (lf 103916399665309) (lf 1135026967093543068) (lf 3178761)) (node (lf 46732801122309) (lf 56630687948871) (lf 468430992672604198) (lf 9664552976)) (node (lf 8412526040113556504708) (lf 13758931085) (lf 110016824881924623630434348) (lf 131953475846196)) (node (lf 16040452263) (lf 14430134419) (lf 2023603) (lf 126459138850916))) (node (node (lf 9740205138888510980100) (lf 8523341871) (lf 8523604055) (lf 3260715)) (node (lf 163848) (lf 8486466157489704943750) (lf 66528037642343) (lf 126454307012636)) (node (lf 97318121808009) (lf 14027448463) (lf 69826572574799) (lf 1925187)) (node (lf 16174686377) (lf 6308945990) (lf 16443416757) (lf 16912449643))) (node (node (lf 9961593105863934074886) (lf 1630403) (lf 6510215200) (lf 3227975)) (node (lf 6509830173) (lf 128106595131529) (lf 136904835915945) (lf 15436374118)) (node (lf 1433763) (lf 62127843385361) (lf 9372022478413690945710) (lf 15772221512)) (node (lf 29140413874196) (lf 123709622493385) (lf 16980599003) (lf 29140413874196))))) (node (node (node (node (lf 155655) (lf 507954) (lf 1117012018962530504) (lf 8389607532)) (node (lf 6493974569610265067656) (lf 55530505183301) (lf 1013431976446263456) (lf 3293515)) (node (lf 6509830173) (lf 8560262142083443769480) (lf 136904835899593) (lf 16912769148)) (node (lf 3288703013) (lf 114912858284177) (lf 508967238281003056) (lf 117661971955796))) (node (node (lf 2483200005) (lf 68723570860085) (lf 16980386005) (lf 1148553160883421374)) (node (lf 3556941843) (lf 125908377182341) (lf 9003056068993060733092) (lf 3219847)) (node (lf 55528894275589) (lf 1925339) (lf 1925347) (lf 17047027838)) (node (lf 4228243495) (lf 1728595) (lf 811091) (lf 136353804124246))) (node (node (lf 10134610055) (lf 12684992669) (lf 53332690001999) (lf 3178789)) (node (lf 99516339626117) (lf 118211393167559) (lf 131407143297191) (lf 139647641436176)) (node (lf 10847144907794593103878) (lf 6376005711) (lf 139104396091565) (lf 13423370312)) (node (lf 1369121227842879504) (lf 46734747664404) (lf 1859763) (lf 138553766936676))) (node (node (lf 110512261177481) (lf 139650796044462) (lf 140202833862871) (lf 3178813)) (node (lf 119859250954395) (lf 57729259986953) (lf 66527500738633) (lf 138548935098396)) (node (lf 15637749897) (lf 14966972559) (lf 110621361578709332567638062) (lf 16644595832)) (node (lf 3959857203) (lf 8191327264458147414166) (lf 17114783975) (lf 138554572243056)))) (node (node (node (lf 1204357) (lf 2039989) (lf 6376087635) (lf 8389492796)) (node (lf 7674638256168252850312) (lf 55531042086981) (lf 8634112179769926238370) (lf 3318163)) (node (lf 123705863938193) (lf 876621) (lf 132506789159081) (lf 1597608)) (node (lf 7315234853) (lf 132505178579145) (lf 132507192107185) (lf 14227955796))) (node (node (lf 11074084997) (lf 68723570810909) (lf 16980385949) (lf 3195139)) (node (lf 1946329093) (lf 8412670172895966150788) (lf 61029942616135) (lf 98965710602256)) (node (lf 125905692598437) (lf 7315529805) (lf 62129722662989) (lf 116560312827956)) (node (lf 7449600047) (lf 6107619411) (lf 2023669) (lf 126458870415456))) (node (node (lf 13356032135) (lf 139100905971885) (lf 6510338127) (lf 3162407)) (node (lf 810733704834072708) (lf 118210990497927) (lf 9076843046387410583718) (lf 10469531676)) (node (lf 1035923583082487970) (lf 5302181903) (lf 130307497500845) (lf 14362894422)) (node (lf 11879702673) (lf 16443416773) (lf 16712114405) (lf 131956831289446))) (node (node (lf 9887797121271134789636) (lf 104466222547104) (lf 1008928926708973774) (lf 3350935)) (node (lf 6936696433977169445004) (lf 468414498119122952) (lf 136904835916005) (lf 1335363)) (node (lf 483375) (lf 53331750412361) (lf 140203907735759) (lf 17047249022)) (node (lf 12148170899) (lf 9076798001593970114710) (lf 1121531563521933528) (lf 139654889193596)))) (node (node (node (lf 1335431) (lf 4228358203) (lf 16846151899) (lf 69827176546398)) (node (lf 10134659219) (lf 97926681079912863791333380) (lf 59930162274341) (lf 3342701)) (node (lf 319523) (lf 1695949) (lf 9150666052579047833768) (lf 15033761888)) (node (lf 15906218149) (lf 132505178579089) (lf 1085498367919587504) (lf 138552693194836))) (node (node (lf 1105927) (lf 12685107381) (lf 16980222109) (lf 3293443)) (node (lf 5704425477) (lf 56630687899719) (lf 61029808136231) (lf 117657408552976)) (node (lf 125906229436549) (lf 15906513101) (lf 68726792429645) (lf 126455917625396)) (node (lf 11879702671) (lf 14698586323) (lf 2056439) (lf 136354475212896))) (node (node (lf 4899020807) (lf 8523341883) (lf 8523604059) (lf 3162411)) (node (lf 2214764553) (lf 7896134315035445444742) (lf 62129454243941) (lf 117658213859356)) (node (lf 11879653543) (lf 14027448519) (lf 69826572574823) (lf 15302418532)) (node (lf 11879686289) (lf 51682885648454) (lf 16980549813) (lf 16107044971))) (node (node (lf 112711552966797) (lf 680003) (lf 6510329936) (lf 3342661)) (node (lf 1318945) (lf 119311039013063) (lf 132506789404873) (lf 14362632278)) (node (lf 1417379) (lf 62128917192781) (lf 140203773255855) (lf 125357748158536)) (node (lf 33538661720085) (lf 123709622509769) (lf 8389615675) (lf 33538661720085)))) (node (node (node (lf 873787397950718084) (lf 12819325083) (lf 16980336853) (lf 1148555360443678942)) (node (lf 14161240211) (lf 125908377215173) (lf 486445941139210276) (lf 3309935)) (node (lf 1466531) (lf 1695939) (lf 876643) (lf 1925288)) (node (lf 1433647) (lf 132506252353681) (lf 1085497268139327664) (lf 126458199326806))) (node (node (lf 9597689991) (lf 139100906021045) (lf 1826911) (lf 3293449)) (node (lf 83418980840616371454885892) (lf 56630687883271) (lf 495453140528185382) (lf 15771762704)) (node (lf 1368103) (lf 1941709) (lf 139104396091621) (lf 136351522422836)) (node (lf 16040583343) (lf 14698569875) (lf 2056419) (lf 15301697636))) (node (node (lf 110510650499207) (lf 1040447) (lf 8523604047) (lf 3309867)) (node (lf 262152) (lf 1646665) (lf 62129454243913) (lf 10469859356)) (node (lf 11342749833) (lf 14966972615) (lf 69826572574767) (lf 1597547)) (node (lf 132503030800529) (lf 122610110881991) (lf 9298276040562678857908) (lf 16913358972))) (node (node (lf 113809185431687) (lf 1728707) (lf 15101321433) (lf 3342663)) (node (lf 270353) (lf 8560262142083443769540) (lf 128108608430249) (lf 1335403)) (node (lf 1925295) (lf 62128917192721) (lf 1974385) (lf 131954818023496)) (node (lf 32988905898004) (lf 136904298930389) (lf 16980598971) (lf 32988905898004))))) (node (node (node (node (lf 548883) (lf 409638) (lf 1117015867454570696) (lf 68727664902204)) (node (lf 7674566190327676371080) (lf 55531042054213) (lf 1859683) (lf 3342667)) (node (lf 53328528777233) (lf 8560262142083443753096) (lf 128108474212521) (lf 17046986878)) (node (lf 4094042157) (lf 132506252353743) (lf 508967238012370992) (lf 123159530176596))) (node (node (lf 4630683653) (lf 68723570860061) (lf 15101239453) (lf 9408965512754617893054)) (node (lf 5704425491) (lf 7822338331541218279556) (lf 9003074083391570215076) (lf 85771570872336)) (node (lf 10773132750418740527108) (lf 1053962173398220994) (lf 2056427) (lf 12080144436)) (node (lf 3154436111) (lf 5839167571) (lf 811059) (lf 138552827412566))) (node (node (lf 13355835527) (lf 16980091053) (lf 69825498701911) (lf 3227941)) (node (lf 117108525670533) (lf 127007486189767) (lf 9076870068535266394310) (lf 10940022812)) (node (lf 127005338443943) (lf 7449747535) (lf 132507057627309) (lf 14227767363)) (node (lf 1369155862660497452) (lf 5704810516) (lf 1728691) (lf 139653278580836))) (node (node (lf 756683911430455428) (lf 1564849) (lf 140202833862863) (lf 3244349)) (node (lf 119859250946194) (lf 44535120437257) (lf 66528037642313) (lf 139648446742556)) (node (lf 8560081976655523119240) (lf 16040714383) (lf 140203907735783) (lf 16912449603)) (node (lf 483379) (lf 9076798002144061571222) (lf 17114783959) (lf 139654083887216)))) (node (node (node (lf 1335429) (lf 16711590057) (lf 1827035) (lf 1139548161054703804)) (node (lf 7674638256168252833928) (lf 46734412128261) (lf 1876069) (lf 3211625)) (node (lf 15100813469) (lf 745551) (lf 9150666052579048063176) (lf 13423149128)) (node (lf 7315365933) (lf 114912724066449) (lf 132507057660081) (lf 15772319828))) (node (node (lf 13221568645) (lf 68723570745373) (lf 16980287693) (lf 3227907)) (node (lf 3557007381) (lf 1630279) (lf 57731273252903) (lf 13087408144)) (node (lf 125906229469349) (lf 7315497029) (lf 62129722662957) (lf 117659824472116)) (node (lf 4058562945784431820814) (lf 5839151123) (lf 2056437) (lf 15033262176))) (node (node (lf 7305658333200028598407) (lf 139100905971869) (lf 8523620447) (lf 3211559)) (node (lf 10134634630) (lf 127007083520135) (lf 9076870068535266164902) (lf 13087506460)) (node (lf 1035923583015338118) (lf 7449862223) (lf 9298240007368015970476) (lf 15033172035)) (node (lf 16174686383) (lf 14295802005) (lf 16712114389) (lf 136354877866086))) (node (node (lf 95118293082253) (lf 1597507) (lf 1144037465621479630) (lf 3178821)) (node (lf 4228128795) (lf 468418346611163144) (lf 128108608659657) (lf 1597603)) (node (lf 876591) (lf 62127843434569) (lf 140203907735727) (lf 116561655005256)) (node (lf 12550824083) (lf 123709622509781) (lf 2056315) (lf 12550824083)))) (node (node (node (lf 1597575) (lf 4094124083) (lf 15101288661) (lf 69827176546366)) (node (lf 12013707411) (lf 97926681115943859833552900) (lf 486445941139456068) (lf 3211631)) (node (lf 417827) (lf 1679555) (lf 1925227) (lf 15302197348)) (node (lf 15906349229) (lf 132506252353737) (lf 8892402629997261095088) (lf 139652204838996))) (node (node (lf 2617319431) (lf 12685107357) (lf 1135030266031145164) (lf 3326211)) (node (lf 5704687637) (lf 47833655336967) (lf 495453140528414790) (lf 123154966773776)) (node (lf 6641602578041397330052) (lf 1679557) (lf 68726792429613) (lf 12080472116)) (node (lf 16040468655) (lf 14295916691) (lf 2023651) (lf 138553498501216))) (node (node (lf 4899020805) (lf 8523341883) (lf 69825364418639) (lf 3195179)) (node (lf 2147647496) (lf 8486430125394151096454) (lf 66527500755045) (lf 123155772080156)) (node (lf 128104984289447) (lf 14966989007) (lf 62129856897103) (lf 15435874371)) (node (lf 16174686381) (lf 6308946002) (lf 16443547861) (lf 16108052592))) (node (node (lf 1171471) (lf 811075) (lf 6510329888) (lf 3162439)) (node (lf 270365) (lf 114912455614601) (lf 132506789404841) (lf 15033720928)) (node (lf 1532077) (lf 62128917192777) (lf 8855513644349823500462) (lf 126457259802696)) (node (lf 32988906012708) (lf 136904298930391) (lf 8523833403) (lf 32988906012708)))) (node (node (node (lf 1409359877) (lf 16845856923) (lf 14698586269) (lf 1148555360443678910)) (node (lf 7748434236364146507923) (lf 117111478853765) (lf 9003074085041039229124) (lf 3342703)) (node (lf 1859747) (lf 1794255) (lf 1007723) (lf 16107503728)) (node (lf 3288719399) (lf 8855446076609906966728) (lf 1007715) (lf 14362173526))) (node (node (lf 10134560903) (lf 12685058221) (lf 53332690034775) (lf 3244301)) (node (lf 99516339626131) (lf 98530627489893313900199942) (lf 131407277777095) (lf 131951059927056)) (node (lf 3154436103) (lf 15906480269) (lf 132507057823949) (lf 138550545711156)) (node (lf 16040452239) (lf 1744981) (lf 2056403) (lf 15772450916))) (node (node (lf 110512261111943) (lf 8523341871) (lf 123710025195735) (lf 3326251)) (node (lf 2147647496) (lf 57729259987013) (lf 66527500755017) (lf 15771861020)) (node (lf 15637749925) (lf 16040714439) (lf 69826438291535) (lf 16107044931)) (node (lf 16174686353) (lf 119311441649815) (lf 17114800375) (lf 17046683755))) (node (node (lf 113261375774854) (lf 1859779) (lf 15101321377) (lf 3162443)) (node (lf 794657) (lf 7969930299079227113608) (lf 136905372803301) (lf 1925283)) (node (lf 1925307) (lf 101553901283135817486237712) (lf 62129856946257) (lf 136352864600136)) (node (lf 12148056213) (lf 136903762026697) (lf 17114816731) (lf 12148056213))))) (node (node (node (node (lf 9518817198302440767492) (lf 507942) (lf 1117015867454554312) (lf 8389607484)) (node (lf 7674638247921714299016) (lf 46734143692805) (lf 6913040483) (lf 3178833)) (node (lf 6509830161) (lf 647245) (lf 136905372803273) (lf 12080971828)) (node (lf 7315267629) (lf 123709085573265) (lf 508966138500743216) (lf 125358553464916))) (node (node (lf 4630814725) (lf 33538661785629) (lf 16980385997) (lf 3162371)) (node (lf 29139004465171) (lf 8412634141899923931268) (lf 9003074085041038983332) (lf 10939924496)) (node (lf 10773348923200854310916) (lf 1679437) (lf 1941613) (lf 13087703092)) (node (lf 7449468967) (lf 6107603027) (lf 679987) (lf 139652339056726))) (node (node (lf 11208417415) (lf 16980091037) (lf 6510338135) (lf 3309861)) (node (lf 117110136348821) (lf 113812943986823) (lf 9076870068535266394278) (lf 11275567132)) (node (lf 127004935774343) (lf 6375989319) (lf 139104127590605) (lf 14228676692)) (node (lf 11879702697) (lf 14564368581) (lf 9224480056518695862450) (lf 15435915366))) (node (node (lf 900799099506311300) (lf 1564833) (lf 140202699612375) (lf 3277117)) (node (lf 1286173) (lf 57729796874249) (lf 13282160193960349040712) (lf 1376419)) (node (lf 385069) (lf 8781650092566125265038) (lf 132507192058063) (lf 16913031292)) (node (lf 417811) (lf 9076770979996205891734) (lf 16577781975) (lf 138555109113976)))) (node (node (node (lf 1597573) (lf 2039977) (lf 2056411) (lf 2089087)) (node (lf 1204243) (lf 55531042021381) (lf 59930162520101) (lf 3178861)) (node (lf 15100813457) (lf 876623) (lf 8855486620552901755048) (lf 14228455508)) (node (lf 11879686309) (lf 132506252353741) (lf 132506789224625) (lf 131955623329876))) (node (node (lf 11074183301) (lf 11658617006051033448476) (lf 14295867549) (lf 3252619)) (node (lf 5704491029) (lf 47834058006599) (lf 61029808365607) (lf 109960827043856)) (node (lf 125905424130181) (lf 14027432133) (lf 68727060930637) (lf 123157382692916)) (node (lf 11879702695) (lf 102157552558725185994768402) (lf 2007267) (lf 15772418144))) (node (node (lf 1122313) (lf 1564735) (lf 69825364451415) (lf 3227943)) (node (lf 14362534034) (lf 127008023109831) (lf 9076870067985174806694) (lf 109961632350236)) (node (lf 11342766245) (lf 7449731087) (lf 9298226494919463764140) (lf 15033983072)) (node (lf 11879686313) (lf 9002984002601856041108) (lf 16980549861) (lf 138553901154406))) (node (node (lf 112710479126669) (lf 565315) (lf 1144036915530088654) (lf 3227973)) (node (lf 6375858209) (lf 468418346611146760) (lf 128108608659625) (lf 13423108168)) (node (lf 10994736881380318609442) (lf 62128917192783) (lf 140203773452495) (lf 117661166649416)) (node (lf 837768498751226002) (lf 119311441764553) (lf 8523849851) (lf 837768498751226002)))) (node (node (node (lf 1335443) (lf 4094124059) (lf 16980386011) (lf 69827176415294)) (node (lf 10403111059) (lf 117111747322053) (lf 486445941139456036) (lf 3244399)) (node (lf 1351843) (lf 1794253) (lf 893035) (lf 15436415078)) (node (lf 15906218125) (lf 123709085524113) (lf 1085498367919390896) (lf 123159664394326))) (node (node (lf 4764803079) (lf 16980091067) (lf 1135030266031079580) (lf 3350935)) (node (lf 46732801187861) (lf 56629748359175) (lf 495453140528414758) (lf 126453501706256)) (node (lf 8412490009117514285188) (lf 15906480325) (lf 110016382146554406048989228) (lf 15772057652)) (node (lf 12819226791) (lf 14698602707) (lf 2023635) (lf 139653010145376))) (node (node (lf 4899086345) (lf 516143) (lf 6376054863) (lf 3244331)) (node (lf 262164) (lf 8486466154191170060422) (lf 57731273498697) (lf 125354795368476)) (node (lf 11879653541) (lf 16040730831) (lf 62129856897071) (lf 15436636262)) (node (lf 11879653521) (lf 5839142982) (lf 16443547829) (lf 16644923512))) (node (node (lf 5301985295) (lf 1614019) (lf 53332622835744) (lf 3211591)) (node (lf 2214830097) (lf 128107668906183) (lf 136904835915977) (lf 15302156388)) (node (lf 1925293) (lf 53331750363153) (lf 9372026984762365821102) (lf 13422649416)) (node (lf 32988906012692) (lf 136903762043081) (lf 17114833147) (lf 32988906012692)))) (node (node (node (lf 2483101701) (lf 1548349) (lf 16980336797) (lf 1148555360443547838)) (node (lf 1220629) (lf 125907571875973) (lf 9003074085041039229092) (lf 3252619)) (node (lf 1351717) (lf 1925327) (lf 1941739) (lf 16644374648)) (node (lf 4228259887) (lf 8265082710607389065360) (lf 1007699) (lf 15772336214))) (node (node (lf 11208302727) (lf 12685058205) (lf 69825498701915) (lf 3211535)) (node (lf 117108525670547) (lf 98531217785703672605851654) (lf 128108608413863) (lf 136349106503696)) (node (lf 6912598055) (lf 1695823) (lf 132507057823917) (lf 139650057355316)) (node (lf 8781505959783715618958) (lf 5704925252) (lf 2056371) (lf 131956697071716))) (node (node (lf 110510650499205) (lf 17114325179) (lf 140202833862875) (lf 3309873)) (node (lf 3959660571) (lf 40136939708425) (lf 66528037642341) (lf 131951865233436)) (node (lf 11879653513) (lf 13893165199) (lf 69826438291503) (lf 16107724912)) (node (lf 1466419) (lf 135804250415255) (lf 16712130791) (lf 17047576702))) (node (node (lf 2951695233922430500872) (lf 1613893) (lf 15101272273) (lf 3195211)) (node (lf 6509830161) (lf 8560226109437932765320) (lf 132506789388489) (lf 16107462768)) (node (lf 1053944579064430754) (lf 123709085573321) (lf 62129722695761) (lf 138551887888456)) (node (lf 9002857884217955877012) (lf 136904298930377) (lf 17114816699) (lf 9002857884217955877012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x185a3f6c0b501ad 0x1fc612d87ef8bde 0xefa3f9c3a507a9 0x5fa3fac6030b3e) (w 0x185a3fbc25f04c2 0x176415547f98b3e 0x111c1ec47fb8bae 0x78405a81f68ffb)) (q (w 0x179423483e08fff 0x12e42d282049003 0x201622687f09007 0x128625085af094d) (w 0x189c3148643024d 0x154c30a44a7800e 0x16dc2de861a900f 0x202e02b80da9013))) (q (q (w 0x185c406c5a10405 0x20462d383d4901f 0xf02409c1e10405 0x17941f24815874a) (w 0x20662f78606902f 0xf5240dc15b03fd 0x207e1d2881d88b2 0xf8e1f185b707d1)) (q (w 0xf3a1f4c4610586 0x7da410c0c9053a 0x121c25a4823815a 0x209e351867e904b) (w 0x17aa414c5c90bd5 0x13642c2482b8b9a 0x20be2d18498905b 0xf9a418c2c90995)))) (q (q (q (w 0x17bc30948338592 0x20de2cf8612906b 0xe941e1483987a6 0x20f62f786149077) (w 0x5fa41fc5f70c19 0x45c094812d0f7a 0x210626a87a88253 0x7e2421c1cf02fd)) (q (w 0x694100484583c2 0x174439541a58352 0x1a2c34141a98ba6 0x211e0b783110cb6) (w 0xd3e1a5834f1071 0x197241cc2cb0035 0x126232ec16f0c6e 0x154c30c48498b4a))) (q (q (w 0xc0419783029097 0x1c043b1801a909b 0x20e613c88388ec7 0x5ba427c5a70785) (w 0xd742bc465b8cb6 0x103419a832490a3 0xf52429c48306b6 0x8ac30348558ff2)) (q (w 0x21660f081f690af 0x14a4305485b8456 0x217e20785c690bb 0x21861b4804f0609) (w 0x11da431c29b0945 0x209c34a486586ea 0x8022b0c5610622 0x17dc30d482783c2))))) (q (q (q (q (w 0x21a634f862c90cf 0x127425181930a99 0x8ec125817e90d7 0x1c43486808477) (w 0x7840fa48698622 0x21be34f868090db 0xefa438c59d092d 0x9fc1df4873850a)) (q (w 0x7b42fd85c690eb 0x21e62d2820090ef 0x125231ac6370c69 0x21ee1df86378b46) (w 0x127243ec5270c05 0x17bc301487f84fe 0x220e07e84749103 0x22160db820f0291))) (q (q (w 0xf12443c04b0232 0x83c3884889850a 0x223610f826a9117 0x17f42f583db08d5) (w 0xd6c443861d0b5a 0x130c25f84710bbe 0x221e1ba847888d7 0x164c1a985450649)) (q (w 0x188a447c2790b32 0x4642ef846b110a 0x1642235c4c30096 0x17aa442c5990322) (w 0x188c30e83db0b5a 0x22460f0820487b7 0x224e2e683f10bd5 0x22562c888850a9d)))) (q (q (q (w 0x54e0d781530291 0xf6244bc5ff02fd 0x1c8c1568899888a 0x2276107870e9137) (w 0x11e244fc0af0d91 0x18b400348a186d2 0x83c391462d8c5e 0x11ae402846b0c5f)) (q (w 0x164c2cc83330a9d 0x229629486029147 0x1cc2453c3a507ad 0x180a454c729050a) (w 0x27c1e248ab865a 0x22be0a2817e915b 0x1c32458c0b51089 0x83c38348b3841e))) (q (q (w 0x17fc0f685c6916b 0x22de1ba82e883db 0x180a32bc65702dd 0x180a45cc3c10b3e) (w 0x167424a48bb8b42 0x1a063408310917b 0x5fa119c23302fd 0x181a11cc2490472)) (q (w 0x22fe1df82498b3e 0xa14460c0b50789 0x231602780dc9187 0x21da463c20f0e41) (w 0x221c38648778772 0x232e05a81f89193 0x1fb244fc0b5113d 0x15c35448cd81fa)))))) (q (q (q (q (q (w 0x82c4668706919f 0x152424f48d1841e 0x23562d0861691a7 0x189e3148627000d) (w 0x11d2314c25b040d 0x2d440a48d78206 0x236e2f788a491b3 0x229a44bc525112d)) (q (w 0x27c06b48dd855a 0x23862fb861c91bf 0x81a0a9c11902a5 0xff416948e3849e) (w 0xfc444d871091cb 0x1c3c47085c90bd6 0x177c1078149036e 0x130c25f804b0232))) (q (q (w 0x169c102489b91a2 0xa8c25148e787ae 0x23ae05880dc91d3 0x23b609d82ad11cd) (w 0x226c468846b0f25 0x23c6036808891df 0x23ce0fb85a10c0d 0x7da47ac7fd0f49)) (q (w 0x78447bc0ad0456 0x23ee42b86c691f3 0xab4167846b11e9 0x224c472446b9136) (w 0x11ac2e682790bd6 0x177c02584bf11de 0x8ac05b81f688d7 0x23961d883e49137)))) (q (q (q (w 0x23be29882290c09 0x1c4a119c23d0465 0x17ac16988f587fe 0x187431185ad06b6) (w 0x4640a481b707b6 0x177c107804b04f2 0x18bc23584c3097e 0x128c19b849e87b7)) (q (w 0x1664199859288d7 0xacc22c83d8897f 0xf5c2d184b48987 0x23fe057881491fb) (w 0x211a480c5530c25 0x5fa06fc0df01c2 0x11841f040e18ae2 0xedc22e83e09207))) (q (q (w 0x241e1dc83e6920b 0x8ca484c4630c3d 0x5fa485c2410fb6 0x12da11ac2350486) (w 0x157c423490d890e 0x11643f8490f8aba 0xe1423084829223 0x245629486049227)) (q (w 0xf6248bc5290935 0xfb447249198566 0x6dc023814891cb 0x247629d860c9237) (w 0x132a48fc4590fdd 0x16ec30e49218082 0x248e2b885e3099e 0x249627f83950b31))))) (q (q (q (q (w 0x131a31ac635000d 0x118c1f149278bc6 0x24ae16683029253 0x12e2496c5530b05) (w 0x225c30e492f890e 0x34400880ce9263 0x3460da8896819f 0x6d6122823702fd)) (q (w 0x131211bc0b70781 0x15b444b49338912 0x187a49ac6230c3e 0x16842f68203049e) (w 0xc44437866e926f 0x16cc311466f8526 0x46448d46218c42 0x52e08c814a8c47))) (q (q (w 0x15e20f7c11b03dd 0x9e416c45798a42 0x15d6290857485b3 0x122a16ac27905a9) (w 0x9e4169448b84fa 0xaae13b82aa85a7 0xa923fdc2770ff5 0x9dc15342a584ee)) (q (w 0xaa613b82a8854f 0x5221f4c3f307d1 0x4640a641498232 0xb5e13c82d6829b) (w 0x15322bbc5210aed 0x147c2a7454d8a3e 0x4de08b81368a9f 0x4e209ac1170269)))) (q (q (q (w 0x14844284139822e 0x21be2f0889290a3 0x14da29cc5170a71 0x44c0a145378a2e) (w 0xebe13983ae8287 0xa4a14ac26f0529 0x9c415e429384de 0xb0613882c0857b)) (q (w 0x49215fc271057d 0x14642b141258222 0xa4613782908ac7 0x218a093c111024d) (w 0x173c46948638baa 0x234e2ea88e89127 0x223a429c27710a5 0x11541a7488f82ee))) (q (q (w 0x23a628c890e869f 0x1a088c111094d 0x18ac00344a78c66 0x1e31880068c57) (w 0x5ba318c65302dd 0x19640b746338caa 0x194e33e831082df 0xc4232ac67f0621)) (q (w 0x1a1418846598d06 0xebe34483ae8623 0x19d2325c6a10c95 0x1a8431846758d42) (w 0x194e35086528c63 0x18ca315c6a30c55 0x1a8c32a46338d46 0x190634f86408cab))))))) (q (q (q (q (q (q (w 0x193a322c69f0c89 0x1a7c33c464f8d3e 0x1e34c80068cf3 0x18ea0b7c69902dd) (w 0x1a2c338463b8d16 0x129e34584a68ce3 0x192232cc68b0cb1 0x19ac33046498cd6)) (q (w 0xc6e18d801a8cc3 0x6a13dc27b0035 0x1d6c00d427784ee 0x9b6136801a8cd7) (w 0x6a13cc2790035 0xc5400d427d84fa 0xc86190801a862b 0x6a33ec70b0035))) (q (q (w 0x1d0c00d467f8ea6 0x1a163a3801a8d07 0x6a344c7670035 0x1d7c00d468b8ed6) (w 0x1a7e3a5801a8d33 0x6a350c7570035 0x1c9c00d46a38e9e 0x1ab6356801a8e17)) (q (w 0xc9200dc6cd0035 0x1bb419240198032 0x3e00783248d9b 0x1b3200ac0150649) (w 0x47424543258dfa 0x19ae37d866a8917 0x9f2136c6eb04d9 0x1b9c33e427d823a)))) (q (q (q (w 0x19fe37b867e8cfb 0x1a12341c6ef0d05 0x1c0c34446858de2 0x1a2e382868a8d13) (w 0x1a7a34cc6ff0d31 0x1be4350469f8de6 0x1a8e37a86a28d43 0x1ab2366c6e90e15)) (q (w 0x1b1400d46a78d4e 0x182c29384a48037 0x1bb642481f48d5b 0xe5427f829b0609) (w 0x5400c87628e17 0x204a393c7d7001e 0x142c181474384b6 0xacc3994747872a))) (q (q (w 0x15942c9474b8e52 0xad4316474f89ea 0x1d4e1ea83d9075a 0x1d5e39c85530e65) (w 0x1d6e39c84df0e61 0x1d7e3e284df0fc9 0x1d9e3c084e30f89 0x1dae26f84e50ee5)) (q (w 0x212626a84df0f95 0x243e39484e30e61 0x246e24b859d0c05 0x21a61d483a710d1) (w 0xbba49cc0af0789 0x213c0fb493b86ea 0x24f62fb861e909f 0x72e0e981cb02fd))))) (q (q (q (q (w 0x24fe1b783730621 0x203a4a0c44108e9 0x14642c1494384b6 0xcb41e249458a2e) (w 0x25260f38202928f 0x24f24a5c0f301ad 0x9c1e2494d8bca 0x254605280d6929f)) (q (w 0x80a4a9c4670e4d 0x63c09b49558b4e 0x25661f783e092af 0x256e12d844d0c31) (w 0x129a4aec2c31001 0x154c25a495f8142 0x543454961890e 0x11e24b1c7df001e))) (q (q (w 0x95430b496586e6 0x25a62a9858092cf 0x1d944b5c5290929 0x25b613782750ea2) (w 0x246a331c663045d 0x194c331496f8a52 0x25ce28e860292e3 0x181a4bac1e50b51)) (q (w 0x25e611289778be6 0x20824bdc5e50c49 0x9bc1df48218bb2 0x15442cb497d84e6) (w 0x194c347853892ff 0x194c34345398a2e 0xb241f0437d86fa 0x18d433946878bce)))) (q (q (q (w 0x1a3e13780250522 0x26061d883ef07c9 0x260e0cf819d040d 0x182a4b9c51712e5) (w 0xa2c43d4985830a 0x121c24b49878a66 0x262e1a684b49313 0x15942cc498d868e)) (q (w 0x26462438494931f 0x264e2e98241107d 0x13124cac5650c41 0xe6417f49978592) (w 0x266e45e86049333 0xbba4cec03104ed 0x5433f499f86ee 0x26124d0c00f0032))) (q (q (w 0xca41df4985830e 0xec41f788329347 0x904381890a9067 0x17942b284cc9217) (w 0x267608b899c934b 0x269e194832b10f5 0x10da4d4c5f50c29 0x20fa4d5c3cf066a)) (q (w 0x174c12589ad8a86 0x26be00c82788497 0x26c6194832b0fe9 0x26ce32c86910a6d) (w 0x1a7a4dac62307d5 0x1e7c00c800f002a 0xfac2e084c4936f 0x26e627982c90aca)))))) (q (q (q (q (q (w 0x18924ddc21f1031 0x26e426286230b76 0xb242f38565134a 0x269614b82fc8c47) (w 0xefa4dcc3b107d5 0x1fdc49a49bd874e 0x7343fb8930937f 0x13cc311493183aa)) (q (w 0xfbc1d886868c47 0x270616483028d0f 0xcd415349c389e6 0x17ec30649c5879e) (w 0x8ec2a1860c8bf7 0x113423a49c782fe 0x272e00a899c9393 0xcd44e6c00f054d))) (q (q (w 0x10fc32c49cf879e 0x644b149d18892 0xd4c1ce49638fbe 0x275605780d693a7) (w 0x275e0ea81cd02fd 0x6a125c24b0fed 0x26ba4ecc0c70192 0x1a624d7c2c30596)) (q (w 0x276e3ea8019002a 0x9e24eec93f08f1 0xec441049df8182 0x278e2f8860293c3) (w 0x279642682ab0601 0x5224ecc0c113b1 0x279e26584c50372 0xbea245c5230915)))) (q (q (q (w 0xbea4f4c303005a 0x3041e749eb8556 0x6ee0dd857493db 0x20fa4f7c94d10ce) (w 0x17bc40349f18676 0x27ce1dc827a900f 0x187244ac56b1129 0x17742f549f58ada)) (q (w 0xb0633d82c093ef 0x4924cfc057133d 0x14c06d46498c92 0x262e158898a93f3) (w 0x27ee14185330929 0xba24fec97d0e89 0x263423b49ff8562 0xaf601c82bc931b))) (q (q (w 0x14dc14986710d21 0xf040c680250ce3 0x28062f886068d23 0x8120a6c14d02c9) (w 0x196c2538a038282 0xd141a084b4940b 0x11da4c6c98d140f 0x119c1f04a098896)) (q (w 0x28360c581249417 0x283e14780b30789 0x183c26283db098d 0xd7416a43db8bba) (w 0x9e225ec4bd1423 0x108420a8093001e 0x11ca509c049079e 0xddc23b4a1586ea))))) (q (q (q (q (w 0xdfc2414a17820e 0x286e1ad82d89433 0x28762f185651261 0xbaa50fc4bd0c35) (w 0x149c2504a21850a 0x248601f89209447 0x1c72512c53d0b35 0x11d2513c71509be)) (q (w 0xdec23c4a29888e 0x155415884b49457 0x28be3f78720945b 0x28c638684dd0e2d) (w 0xa4e313866d0525 0x1c5c519c4d90e39 0x28de2238472946b 0x28e629f8131093d))) (q (q (w 0x127a51dc4e50e39 0x30433e4a3d8912 0xa1449c4a3f8192 0x29062ac86129273) (w 0xd423a9c7530d01 0x1914340434f869e 0x29161ca859a9487 0x125a31bc6370785)) (q (w 0x120a523c48709a6 0x292e1f98a49872a 0x2936139827107ad 0x25b63a884df12d9) (w 0x1c94527c2090e11 0x294e06683e494a3 0x35a52ac20f0e11 0x29660818a57815a)))) (q (q (q (w 0x9cc52dc1e10b51 0x15b43104a5d84ea 0x298607a80d694bf 0x9bc13884e5116d) (w 0x1da42f28936916f 0xf5c3a44a638bde 0x9c445b874107de 0xb142624a6584e6)) (q (w 0x29a62f1856f14cf 0x29ae2f185650c35 0x9d4139821912e9 0x265e2f3899684eb) (w 0x15ac536c4650c41 0x64007826c94df 0x29ce0c9813494e3 0x279a53ac29b079d))) (q (q (w 0x40c06b4a7789da 0x29ee2e8860c94f3 0x15044f5c9e913d5 0x29f6522839507e6) (w 0x17dc53fc2450c19 0x93c1014a818b9e 0x15262a48a809507 0x208a322c645024d)) (q (w 0xe1c241482383c2 0xf941ad83e69503 0x17841f883e4950b 0x2a2628389f6950f) (w 0x13dc545c5df0bd5 0x2a3e2a884b4951b 0x86e10e821b0c3d 0x8762ef84f10bd5)))))))) (q (q (q (q (q (q (q (w 0x392548c4eb1515 0xf9210dc21b076e 0xfc4024c3e10092 0x52549c5e10762) (w 0xf9c1f18355076e 0x17841fb8303109a 0x127a01fc03f008e 0x24844f2484d8a76)) (q (w 0x17ac2d785cd0b96 0x177c00484f7059a 0x186c0dd861e93cb 0x2a5614d849c8377) (w 0x29d254bc1db0b31 0x16f40244a758baa 0x2bc53045b38b66 0x2a6e2318a4a9533))) (q (q (w 0x166a54ec42513f9 0x1a1c3aa4a9f83b2 0x29c600a8a709543 0x29c22fdc53b0bf5) (w 0x6c42cb4a718eb2 0x2a8e28287088363 0x2472552c4890945 0xf4c3a4491d8b9e)) (q (w 0xd541ab8620954f 0x108c47b87649553 0x7844fe8a9d0d96 0x122527ca4f0e4a) (w 0xfc2654a9d876e 0x13dc16485e113ce 0x2aae037808c807f 0x18842f2843b154d)))) (q (q (q (w 0x29c43fb856b11c2 0x20fc216841b0a86 0x9cc3ac86eb04e2 0x40c4e44aa78ba2) (w 0x2a9c3b484310d96 0x293c3a6897d0e8a 0x2ab61c08598954f 0x91c39288230d95)) (q (w 0x1d94553821f0482 0x11d421d8a629047 0x29343a481030c0e 0x29c2531ca4f0e9a) (w 0x1da42338469085e 0x24dc52e8a50954f 0x1d1453186cb154e 0x1d243b485e512fa))) (q (q (w 0x1992531c823149a 0x297405d822f0c82 0x60407e80d7126e 0x1bac3658aa7137e) (w 0x1d1400280010eb2 0x1d243b485e512fa 0x1d345318275149a 0x8ac5284001949e)) (q (w 0x2014411800114c6 0x6527874d1046 0x1606e886108f1 0xec453a809f01fa) (w 0x1d143a48a650536 0x1d044be8a4d1546 0x1d34000875d116e 0x2ee52a8761149e))))) (q (q (q (q (w 0x11d44b0843b1541 0x1b2c4ae81030ed2 0xec420d843114e2 0x1d244fe8a65085a) (w 0x1d4426f8a4d12da 0x1d7445b87410176 0x293c3a682710002 0xbea000ca550ec2)) (q (w 0xb0c1c084ff0536 0x9d608f84a08177 0x1272320c2d507c1 0x29cc24e46658b82) (w 0x1b2e2d885c10946 0x158a3a0c3950609 0x118c30d4751834e 0x208e26e84b48ec3))) (q (q (w 0xbf2430c24d03fd 0xe1444a405f80be 0x204410248958626 0x3c00c868492db) (w 0x27ca4fec78d002a 0x179c1f183e505a2 0x71e0e3884293e7 0xc141ae804105b1)) (q (w 0x178c262484385f6 0x20ce2f38832949f 0x29462b285e30999 0x29561298259108d) (w 0x180a415c3fb1055 0x136c5164a5d8a5e 0x2a405c8634945b 0xdfc1c4801494c7)))) (q (q (q (w 0x137427287ca94cb 0x29ce408820294e3 0x2d436f84310f1d 0x3c4ed4aa1815a) (w 0x3d452b49db8faa 0x10bc20e89da9547 0x17941db8a0a954f 0x2abe11486069417)) (q (w 0x1292558c0ff08ed 0x191432b454b8a96 0x7d40c5860a8c8b 0xfbc4f04ab38452) (w 0x2ad621d83d493c3 0x29d241bc83707a9 0x81255bc3b107de 0x2382089c1150226))) (q (q (w 0x2ae62b281158bc6 0x188255dc32d05d1 0x16f41f54abd8876 0x178c30f4abf8c4a) (w 0x2b0e08080dc9583 0x2ab2562c0fd1451 0xff44fb4aad8ad6 0xff45444ac78b9a)) (q (w 0x2b26199849c9513 0x17aa1edc56507b5 0x15b40da4acb87fe 0xf6e27883da959b) (w 0x19b2567c5270b21 0xec454346758cea 0x1c2e1fc870a950f 0x2432497c4d5125d)))))) (q (q (q (q (q (w 0x177430f490d89aa 0x17ee2e785fa95a3 0x258205dc3ef0175 0x13544c4496189a6) (w 0x225618f88949313 0x86a4f7c5e513dd 0x137c4b5421b8b6e 0x271e2e989c692d7)) (q (w 0x132626485b50999 0x241a04dc09b0435 0x2ac4af421b8126 0x644e544cd8226) (w 0xa4e0898292920f 0x257e15983ad07ad 0x80c09f82131409 0x12da4e5c113040a))) (q (q (w 0x67e0d0819f10f2 0x26820d0c2b30969 0x168c1e048798f7a 0xa0c29584949343) (w 0x3244ef42838b46 0x17941db83ea8193 0x2b4e14983be93bf 0x11e2455c8ab077d)) (q (w 0x138c3bd4105820a 0x291a3b5c76b0f7e 0x96c42a4a478a52 0x21c448a485588b2) (w 0x3e407f86a490e3 0x133c29080e095ab 0x72c35740e18bc6 0x72e1ba837b0ef2)))) (q (q (q (w 0x5400780190d4d 0x118c1f546af8d76 0x69c2c24ad78bca 0x167c520419d833a) (w 0xebe20583ae9483 0x102e01e804107c5 0x2b662f382c91209 0x20da02fc29d00bd)) (q (w 0x11441ea4adb88b2 0x2b7e33d82be95bb 0x35c01b80b30c6a 0x2b86089895101b6) (w 0x18ac059828d0785 0xe415f86770caa 0x2b8407782071292 0xe943f9845107ae))) (q (q (w 0x1784414428d8226 0x37e08980de9053 0x189a474c11311d1 0x44c00346278226) (w 0x18ae089862a800f 0x18d2434c11310d1 0x44c31646358226 0x129e08984a68c5b)) (q (w 0x197232dc1130cb5 0x44c32b465d8226 0x18c608986308caf 0x5ba319c1130c65) (w 0x44c423416f8226 0x1a3e089868e908f 0x1d4a502c1131409 0x44c52a47538226))))) (q (q (q (q (w 0x298e0898a6294ab 0x50a089c1130c89 0x196a322c4a70ca2 0x63c2ca4651894e) (w 0x189c31c418f8326 0x54351463980b2 0x2b863d78019001e 0x2b8e2a0838b0b21)) (q (w 0xba2572c6350621 0x9aa573c36b055e 0x169425b4ae98212 0x2b344704aeb840a) (w 0x2d405686d091c3 0x22be08c88ae959b 0x7d40fb80230221 0x6540c8826a8223))) (q (q (w 0x184c1a185808323 0xb442654aed8ab2 0x23ca577c5e7028e 0xa045724af1816e) (w 0x2bd627c871a95e7 0x1f5457bc1d90e35 0x2bee0eb871a95f3 0x2be257ec13b099d)) (q (w 0x13b454a4aff89ca 0x2a56291851f0baa 0x2c0635d81dd0fa9 0x29ee28f852514f5) (w 0x2112581c24f1025 0x13a42634b05813e 0x131c02584c4960f 0x1c6a584c5230a42)))) (q (q (q (w 0x2c2e267815582aa 0xafa586c4fb0e35 0x1832587c6810cf2 0x2c4628f85250ba6) (w 0x127257cc4d915f1 0x148c28f829b0baa 0x2c5657d86ba9627 0x36258bc0fb01b5)) (q (w 0x14c44234b19816a 0x1e7c05a883a9637 0x29ec1f9827f0f1a 0xab43ed830305fe) (w 0x1e3258ec9610a52 0x1284431827f1182 0x1ebc3bc8b1d0f7a 0x20b41b4837b06f2))) (q (q (w 0x148c28f8553125a 0xf642598582905b 0x1f6c43c852912da 0x10ec306849f0f3e) (w 0x187431085ab0bca 0x1f5c57c882d0fbe 0x9a40af820f0e6e 0x7040b081570412)) (q (w 0x148c28f85210a4a 0xc7c0eb86af04ca 0x7643ea83190646 0x2b436e415f8e36) (w 0x242c588482d83ee 0x2c4a485c17b0fb6 0x24643c687790a0a 0x88c42c4af98fe6))))))) (q (q (q (q (q (q (w 0x2c4e08384789623 0x1f2258ec0fb01ad 0x54a57ac15f15ea 0x148457a84c71612) (w 0x57c3e485df0a46 0x2bd62f1861c82a7 0x265c584c8550f3d 0x1f2457a87df0a46)) (q (w 0x1494290826502be 0x15c0eb86ba963f 0x1f5c57f82ed0e36 0x4ec3144aff82a6) (w 0x2bd43ef84c91643 0x1484132815f0f92 0xde458a4b238a4a 0xda42c883798faa))) (q (q (w 0x1de4290851f15fe 0x2c7e58f8b23055a 0x404591c4250db9 0xfe43bc805701b6) (w 0x116458a87f30f1a 0x57c3e48af50fbe 0x2c56292852104ca 0x2c544db85e71615)) (q (w 0x14840af87c90a46 0xc6418f8323163e 0x2b7e31a8ade9617 0x133c2f38b0d0809) (w 0x1f242918b0b02aa 0x54c58f852102be 0x72c1bb8b0082a7 0x72e3bc817d0dfa)))) (q (q (q (w 0x1de457f8af706f1 0x54c15682f706f3 0xb245844153963e 0x2bd43ef82ad06f2) (w 0x1484132815f0f92 0x2c8426742f78a4a 0xde629185210bce 0x10160af8b0d0f91)) (q (w 0xf44191831f08dd 0x36c02b86ae88df 0xc7c18c80f3021e 0x11bc24146af8646) (w 0x2bec1d0446f8d5e 0xc7c18c846f0b1e 0x9940af87c915ea 0x10143bc85250a42))) (q (q (w 0xe841bc89b68743 0x1f2457a87df05ee 0x1494290826502be 0xc6418f8323163e) (w 0x72c57f415382a6 0x133c15682c90ef2 0x1f2429185210bce 0x72c23942f782be)) (q (w 0x1f2457a87df088a 0x1494290826502be 0x55417b879f161a 0x57c3e4815315c2) (w 0x2c7c18c831f0646 0x131c47684c482a7 0x148c4cb879f02ab 0x4a424f415f8a42))))) (q (q (q (q (w 0x147c0be817b0f7a 0x235410041298a46 0x72e4aa83d682f7 0x1892100c1f30789) (w 0x996290852508c6 0x4a63de85d70251 0xbde0c4818d092d 0x148429285e50ec1)) (q (w 0xde62ea849e8647 0x1a721d0c5010e35 0x1d1a202c5630cba 0x155c423446f87f2) (w 0x1a76107871a8b1f 0x20ea357c5ef0c09 0x11ca3b0c0b5050a 0x11416a48d5888a))) (q (q (w 0x147c3a7871a808b 0x91c41648ed82a6 0xa141e1482d843e 0x29ec461878c95ef) (w 0xacc3cf48c3905a 0xe7c02b832305da 0xda418f83190d76 0x2af423b43198ef2)) (q (w 0x1ebc10180fd049e 0x1cdc0f083190736 0x164c268850b0412 0x147c290859706d2) (w 0x1c6c47687c902a6 0x164c27a871a8633 0x54c28f87d50a42 0xe7e285871a863f)))) (q (q (q (w 0x2c4476c0a31409 0x230c40287da94f7 0x1ef4104873703c2 0x1f7c1cf87790a02) (w 0x14842c987af0632 0x1f5438d81530a3e 0x230e104871a873f 0x16a400383af0c25)) (q (w 0x8142f780a30966 0x1e3421187db01b2 0x1d6424382850512 0xa260f082b3056e) (w 0x1cdc14483a10f79 0x1f7c17682ef1186 0xda42c984d10632 0xe6c35d80570f92))) (q (q (w 0x14842cb83950ef2 0xc7c1cf81530a3e 0x283424a42898faa 0x78c0fa43198932) (w 0x2d4142884e863f 0xe8614289bc873f 0xacc1d5844f07a5 0x1f5621586dc8d77)) (q (w 0x213e08184310db9 0x992506c19d040d 0x88c30242658bca 0x1fcc3c64abd8be6) (w 0x2bee3ed87af0846 0x2bfe191825b0fbd 0x1e3405a87f90781 0x242c21187df0e6e)))))) (q (q (q (q (q (w 0x2bec3cf8aff0646 0x1de23fcc7db0f5e 0x13ec32a87bd0506 0x132432684d109de) (w 0x240452087c90286 0xa243ac85150a42 0xa0e2cf813b0e36 0x160c0c280271395)) (q (w 0x14a448a896b092e 0x136457c84b30f7a 0xa0c3ef80e10f92 0x167c2d183ab075a) (w 0x4ec0d18039055a 0x25b41ec83d51022 0x14540be86fd02ee 0x1fe438d87590a46))) (q (q (w 0x29cc34e87d70512 0xe9c297831081c3 0x8a41e086030cba 0x20641048737016a) (w 0xa2438d87590a2a 0x5de12982590bde 0x9943ef87f10ff1 0x3843cf87af049e)) (q (w 0x57e27d815e82fb 0x996243828512d5 0x1fbc141c3230fbd 0x3843cf87f90f5e) (w 0x265c3e440e182fa 0x148c29084d109b2 0x16020bec69d0fae 0x3820c3c585030e)))) (q (q (q (w 0x2bc3ea40e19106 0x1bf615a862c8647 0x9aa3eac4230f19 0x78441687f99606) (w 0x54c079890b0e6e 0xc8c06b81538fb6 0x1f6c3ea87af0fb6 0x295410143238f5e)) (q (w 0x38422487590a2a 0x242c3f687368fab 0xd4473415382a6 0x111c0704811806e) (w 0xdcc11387d491cf 0x2b421f847910b2 0x10c441f86dd0fbe 0x242c39b81e1105a))) (q (q (w 0x54c3c685d1109e 0x384144851f0646 0x230c39b41538fb6 0xc8e319864c844f) (w 0x113c52e88ef14a9 0x1d6428a85ef08aa 0x204c144815301c2 0x93c31087de86e7)) (q (w 0x1e7c113881306e6 0x89e070843b0a42 0x190c294894f024d 0x9640bb863115da) (w 0x54c2f782890a2a 0xc8e191814282ef 0x8a411181770405 0x54c3ff88b1016a))))) (q (q (q (q (w 0x181c0a9417783c2 0x230c0bb873686e7 0xdcc1158b2282ef 0x54c2f781770f1a) (w 0xa0c46187370f5e 0x3820a9c7af044e 0x54a0bbc153089a 0x179430d415391ce)) (q (w 0x5dc3ef81530f3e 0x38421d85210a4a 0x20ec2d5887e81c3 0x1e7c3c680b502be) (w 0x1de439b817d152a 0x13943e487bd0252 0x38426884d909be 0xa2438d85230a3e))) (q (q (w 0x22aa070c69d0fae 0xe6c2cb4129874a 0x57e0d5858482a7 0x5de0d181ab096d) (w 0x127a0bec285105d 0x2e431642278b9e 0xa0e08f88448173 0xa2631a82bb07ad)) (q (w 0x20d21b9c28b077d 0x10fe22a83d30692 0xc0417f83950801 0x145656e83108803) (w 0x19ec18883a1057d 0xad414642bf8c6a 0xa241b985148a3f 0xf5c1a387190e12)))) (q (q (q (w 0x1c4a1b9c7f3074a 0xafa290c42b088e 0xe941eb83470a3e 0x205405980a506e6) (w 0x261c3f987090e32 0x2bc36385210e42 0x16a215fc7f3102a 0x16043e94373895e)) (q (w 0x147e0e0826a895f 0xa4a200c4ff0801 0x11e2290c02105be 0x178c53b45239346) (w 0x113c38b87230912 0xa4c33780330576 0x1c5438c87090e1a 0xc42292c347055a))) (q (q (w 0x18d428a45238a46 0x1c643848525056a 0xf5c1a380a50166 0x205415f87f3074a) (w 0x1c8228ac3a5077e 0x178c21587231102 0x1c5c24484ed13ce 0x149615680330576)) (q (w 0x80c34ec5a11155 0x8ba36ec3a501de 0x182c2c385f3030a 0x13c200871d0252) (w 0x10ac39086dd01b6 0x1c3429284a70cd2 0x9fc1408329065a 0x7c41e883bd0bd2))))))))) (q (q (q (q (q (q (q (q (w 0xab405280b30e12 0x1c543f983a507ae 0x2bc3638713057e 0xe941df8515102a) (w 0x199a15fc7f3088e 0x1c1a0b7c23102de 0xbea118c2bf11b2 0x166a15fc4f3072a)) (q (w 0x2b92200c53b09fe 0x16a228ac287055e 0x1602292c51d0a36 0x259a2d4c3410692) (w 0x122452745f58bea 0xc7a333c4e90aca 0x10ac36d431f8446 0xad428a46dd8f5a))) (q (q (w 0x1594583471b8502 0x127239bc5e30912 0x13a424e47598b6a 0x15942b789da8ef3) (w 0x1de23c6c5e310ce 0x3843fb47798912 0x5fe070817e8f3f 0x228a3d7c0e110a5)) (q (w 0x38411c47bd81c2 0x1f26070886a8473 0x8d2119c0e10465 0x3840da423581c2) (w 0x8ee070823a836b 0x52007c0e1001d 0x38400c401581c2 0x1f5607089308033)))) (q (q (q (w 0x273a3ebc0e1138d 0x3844df47db81c2 0x1fde07089cc8fbf 0x284a416c0e113ad) (w 0x384125482f81c2 0x20ee0708a1c8497 0xfa427c0e1135d 0x3840e3403f81c2)) (q (w 0x214e0708a64838f 0x22ba435c0e1120d 0x384470487f81c2 0x1bfc39b86f881c3) (w 0x228e08c86f70e0a 0x1b32455c5f312e9 0x18c433148af801e 0x230e12888468cc7))) (q (q (w 0x23861c4837f12c5 0x3c00c80150d41 0x105c213878d11cf 0xa2c14483108f1b) (w 0xf041df897d014a 0xbf2480c3a5141e 0x13ec17d490780c6 0x24c610482309217)) (q (w 0x293443989010519 0x13d4528428d874a 0x114422b828c9203 0x1cfc05a83c0851b) (w 0x17cc1968b1a88af 0x8d4303860b0336 0x14fc3cf494f843e 0x22be00a88ae92cf))))) (q (q (q (q (w 0x1ca455689758032 0x10a420c84510e36 0x1c6e39281d90a02 0x5840ab8a230b05) (w 0x28044a741578382 0x15440ab4161843e 0xa4a0abc62104d6 0xe409484510a2a)) (q (w 0x55c1278207101a 0xd1c38d873902c2 0x4341df83d704fe 0x1cf439787310dd2) (w 0x2cc05280b50e4a 0xa3421d8447113e 0xe9449884570462 0x4ac29f849e82af))) (q (q (w 0x55e0ab881482c3 0x1282146c27f0d59 0x1146280812b0a7e 0x1cbc22bc42b113d) (w 0x2d411882090a2b 0x55e0ab8447102a 0x19f2118c0b50a29 0x7d228ac00f0032)) (q (w 0x13bc552471b8b42 0x253e05a873c9263 0x181a4bec0b50e5d 0xad41eb471b8e36) (w 0x265e2438498930f 0x18824d1c0b50e71 0x142c52249af8aa2 0x271e242896a937f)))) (q (q (q (w 0x272e2eb812d1261 0x27360e481d102fd 0x6a4e7c35d0c35 0x275e0078019002a) (w 0x284e1ca850b0b31 0x14520abc1570fe5 0x68c0a14515802a 0x142c4218a12943b)) (q (w 0x207c0ab484383b2 0xa1e1438af282af 0x290605280b30c69 0x1852528c23903fd) (w 0x62c0fa4a558ab6 0x193e327868083eb 0x49a532c3810af1 0x82439a4a778312))) (q (q (w 0x296a54ac1570e32 0x55c28d851d074a 0x9fc17f4157952a 0x224e09588928a3b) (w 0x127a52dc4190e4d 0x229254ac53b0a02 0x29041884aa5917a 0x2bce09f84b695db)) (q (w 0x14bc58d45578aae 0x1064214801895f3 0x2bfe45d820295f7 0x36a580c0350c89) (w 0x10ec3f94b07809e 0x824107873a9613 0x178c4334b0b82ae 0x10a452d4b0d8ade)))))) (q (q (q (q (q (w 0x15b40e4892494b7 0x14f414c84a08393 0x117c2328726962b 0x106457d88ae9637) (w 0x15c17648af8852 0x2c8602b86aa963f 0x42e079810b01b6 0x2c8e20b842712e9)) (q (w 0x14a414288bd1229 0x2c9602980d8917b 0x1faa593c5510991 0x16d42514b29903e) (w 0x4ec1024b2b8b56 0x124624883c2965b 0x352515c1071455 0xe2c2cd40d580ae))) (q (q (w 0x2cc646c8b0a965f 0x166a524c3ff1491 0xae45724b338a7e 0x50432842bb8576) (w 0x2c9e1568b268ca3 0x2cd620b84270e4d 0x5ba59bc24f1119 0x2a5437f4b398312)) (q (w 0x2c0c30f4b3b822e 0x17743f9843b167b 0x15243cf4b3f8bee 0x24f25a0c61f0a93) (w 0x2d0e2fb861d06c2 0x1c1a5a2c0fd01ad 0x13dc5654b478416 0x2d2620b85149597)))) (q (q (q (w 0x1c8a143c26f050d 0x2d1c40f820f167e 0x150c3cf4b3f841e 0x2d2e44f83c0968f) (w 0xc45a6c3350549 0x14ec274849d093e 0x164a5a7c4890b9e 0x20ec2b28ab9168e)) (q (w 0xa7c09984a29573 0x2d1e104871e8267 0xa6443583810b35 0x127c24e85f9105a) (w 0x21362e7884c96a3 0x24742fd85bb16a1 0x1c8a5a8c53b0b9e 0x15c408a4b539572))) (q (q (w 0x2d562b884c6822b 0x1c525a9c4d116a5 0x2d3e518871d169e 0xa7e14f812f1261) (w 0x1b9c38e8b510e29 0x2d1c39d49318e1a 0x2cfe59f88d9168f 0x6d4122879f0229)) (q (w 0x10061ca8400822b 0x6400780150d05 0x2d5e104871c96a3 0x2d4c5acc4d50e2d) (w 0x2d4e26886e71262 0x29de4588a770ffd 0x1fcc22382311029 0x12345a98a268463))))) (q (q (q (q (w 0x2d4e0ab820909be 0x13642a48ac10e2d 0x1c8c49887150bee 0x55c5a9820909a2) (w 0x82437349318876 0x207c11889311583 0x2052498cb3f0fe6 0x24c41208247113e)) (q (w 0x1efc26c87b89263 0x82446c873e96a7 0x17ee2fd882c96b7 0x138c5a782090461) (w 0xb6c59f815709ca 0x29aa118c3bd1262 0x21fc5aa49319612 0x166a59fc5e302fe))) (q (q (w 0x159c5334b4f8a82 0x2c9e09d8b2694cf 0x28f25a4c4271691 0x65c0754a3d89d2) (w 0x2b2e2ef8aca96ab 0x27c22c7c5550b1d 0xfcc56c4b5d8b92 0x277e23389de95b3)) (q (w 0x2a4258ac4ff1629 0x173c54a4a918b96 0x2cee08e8b3a952b 0x299a099c5d70265) (w 0x9cc4344a6789e6 0x21a61d58adc84e7 0xa4a496c4d91259 0x9c456f429384de)))) (q (q (q (w 0x1486138852095bb 0x2c3a137c26f0cdd 0x145c57c466f84e2 0x9c613882ba95bf) (w 0x29f215dc5190b1d 0x4fc0cf44018802 0x163e12989a8833f 0x2cea53ec27315a5)) (q (w 0xdc2904ad38b9e 0x2bc61158af08a43 0x160a57cc9f70e45 0xdfc0074b0f831a) (w 0x2bc3634b3b8712 0x36c02782fe96bf 0x1b1605786c496c3 0x27da5b1c1b70e6d))) (q (q (w 0x2bc36c4b658b92 0x2d665ac871496cf 0x2da638684e30e29 0x2cfa51dca3b0e19) (w 0x1f42447c9cd111e 0x1cca4e6c7c509aa 0x1eaa5b5c73109aa 0x12ac1e948419082)) (q (w 0x110c4088adc87a7 0x1bdc26a86f88957 0x138c26a877496db 0x1dcc26e87b896df) (w 0x1594493477396de 0x249e08c811d0e0a 0x5400c800f04f9 0x21264248b5296df))))))) (q (q (q (q (q (q (w 0x2d4e39c84d90e65 0x1dd25b8c45f13b5 0x17aa5b9c77b09b2 0x10b428a4b7587fa) (w 0x6ac3184b778836 0x1224276886296f3 0x62c0c1858696f7 0x106c21689d696fb)) (q (w 0x4bc46949d78862 0x10ac368412f8912 0xcbc15348d38846 0xeb4292863296ff) (w 0x84c0a186450c9a 0x68c00f88110312 0x204c10280d910b2 0x149600081e1108a))) (q (q (w 0x22644b68b27106d 0x2e0605f86cc964f 0x1b242118a790e5d 0x8c4292872b0862) (w 0x11145934b838952 0x177c27b8b74964f 0x81401c83d896eb 0x5400c8276970b)) (q (w 0xa8e15182a1064a 0xbaa14ac66d0529 0x3f439743298652 0x2e1e08086aa8cdb) (w 0x1b525c4c20f0e25 0x2e0c05684310846 0x2e2c46987849717 0x234e5c180ad0462)))) (q (q (q (w 0x12ae1ea84ab07ad 0x25d2469cac511a5 0x2b143974b83885a 0x2e0e20d8b829717) (w 0x521d6c3ad07a9 0x29d25c6c32f06ae 0x14ec14d84ff0cca 0x48450246658ba2)) (q (w 0xc8e12b8322971f 0x2b4e3738ad316d9 0x237a5c8c35b05a5 0x1e7c0704b9381fa) (w 0x1d0c39140e1848a 0x2e562238918848b 0x237a5cbc45f14d5 0x2a8c36a4b9981e6))) (q (q (w 0x106c2168ae09737 0x2e7e1308a6c973b 0x2e7a5d0c1011015 0x154447e45738ae6) (w 0x29c45b94b9f8c42 0x2dce104873e94e3 0x72c47e824f135d 0x2e8e04980ca935f)) (q (w 0x9ea2bcc5790b2d 0x11945864ba5864a 0x2e9e21d83d8961b 0x215439149af935e) (w 0x2eae1b884789753 0x28a25d6c43b11ad 0x4ec4714a2981f2 0x145c28c84ae91c7))))) (q (q (q (q (w 0x2ebe2dd84ce895f 0x18d25d8c2b3135d 0xbfa5d9c0b10146 0x218a5dac5050536) (w 0x8424d4bb78a0a 0x13943c04bb9803e 0x139436f4bbb8fca 0x13743c04bbd8d9e)) (q (w 0x13743944bbf8fa2 0x108c3894bc18e66 0xbea5e2cac51787 0x26ba5e3c3050082) (w 0x10c45cd49af8e96 0x8243974bc9958a 0x108c5e28ac51792 0x24b60c1892c978b))) (q (q (w 0x2f261c0838b001d 0x72c47e861107b1 0x2dc62328b708c23 0x5925e5c0f501b5) (w 0x138c3774bcd83fa 0x29643634bcf8dee 0xd742ba4bd18862 0x118c1f983e08aeb)) (q (w 0xb2427d84ca97a7 0x1f4c1ba84ae97ab 0x2f661fa89f697af 0x2f6e1d883ed07c1) (w 0xf822b3c5671265 0x3bc06b4bdd8b62 0x146c28c882297bf 0x131402581489047)))) (q (q (q (w 0x16d43e44149898e 0x227c06b4be18b56 0x2f9602482d497c7 0x18de45486370e61) (w 0x2f9e08d811d0b8d 0x2fa639582310e59 0x1a125f5cbc50e1d 0x1bcc5f6cbc50462)) (q (w 0x2fbe00b800d0026 0x26425f8c2c307c1 0x8c43884bf3850a 0x11841f98bf097eb) (w 0x233e467870c97e3 0x2fde1f984611431 0x239c13b884f057d 0x5400c800f13b6))) (q (q (w 0x2fd43874bf987e6 0x26dc11889fc97f7 0x2ffe2f2886697fb 0x30061a9801505a9) (w 0x2f72540c4611501 0x17945e94bdd8b56 0x300e4a58bf697a7 0x332602c0cd07c5)) (q (w 0x14142504c078012 0x15bc1678a4e9813 0x14c429481109817 0x36c00e80d6981b) (w 0x25164a287d2981f 0x30462f284631279 0x304e333804b0e6d 0x12e260ac1e50405)))))) (q (q (q (q (q (w 0x305e06d8035006e 0x16e62dc85c507c1 0x1c3a2e2c20f0cf9 0x2f143c24c1989f2) (w 0x4742654c1b8462 0x1bcc2f382c90232 0x11a42338974983b 0x1cb45e28be8983f)) (q (w 0x308620c832497d3 0x19f2611c6790cad 0x3096009800d002e 0x2f9e1d885d117cd) (w 0x2f9a610c4291841 0x118c5ff4be78bee 0x30a65ea867c984f 0xde608e811706f1))) (q (q (w 0x27fa615c4930c15 0x17945f349ff940e 0x137443186ee97cf 0x30b608e811709a2) (w 0x24725dbcbb70cf9 0x2c5434c491d8bee 0x137426c8b6d0dde 0x45c009800d002e)) (q (w 0xd1c4234c2f8952 0xd7c1b28abe9863 0x2a405c4abf8bca 0x50415b84ba8173) (w 0x30d61d483c09867 0x30b45b640a98152 0x13fc4314c2d8952 0xb5261bc11d022e)))) (q (q (q (w 0x96c4034c3986a6 0x92612483c09877 0x153408e811708d5 0x83c373446b893e) (w 0x11aa61fc701187b 0x11ae08e811702e6 0x11e2620c4471429 0x3341f54c4381fa)) (q (w 0xa0429787f4988b 0x31261ba8c42988f 0x3014625c43b1105 0x312437783ef0586) (w 0x5c0068bed0d3e 0x106c1924c058026 0x1ba2602c42d180a 0x27c05a86c510c2))) (q (q (w 0x19f2430c1170236 0xaf425a4c4d8a0a 0x174c37442bd896e 0x3f406b80b510c2) (w 0x218660286f1096f 0x182a602cac10dd1 0x14a4602891b03e6 0x1d8c430870309be)) (q (w 0x313e0098017001a 0xa6c252833b0a99 0x5cc05a86850baa 0x45c009800d002e) (w 0xa6c356454d823a 0x7fc10f8703023a 0x1ab608b811b0bae 0x1ab4378828d117d))))) (q (q (q (q (w 0x1ba42eb81ff043e 0x27c62786f70a9a 0x47408b811b0af6 0x21843818c490dde) (w 0x47408b8bb6851b 0x5c0068c490dde 0x3134250454d8026 0x1bbc08b83c504fe)) (q (w 0x1bc445c85271892 0x3414686f70a9a 0x21843818013002e 0x88c2ab865a8a9b) (w 0x211442c84870242 0x82427d86cd0d42 0x1640eb863b02ca 0x1bec08c81170d4e))) (q (q (w 0x21843818c490dde 0x1d8c2a684df051a 0x30940098017001a 0x41c06b4059809e) (w 0x364146800300b2 0x13ec37c4003851a 0xd401b8165125e 0x13c353863903ae)) (q (w 0x5c06b80d9020e 0x46408b8013001a 0x309400186ef0dd6 0x343b1828d0a9a) (w 0xe6248013002e 0xc5dc80fd01b9 0xa342a684df0a52 0x5c3b188610e06)))) (q (q (q (w 0x19f41078013001a 0xe009800d002e 0x32a02cc46311c9 0x2424382428d884a) (w 0x1536101824f04b6 0x1bbc37385e717a9 0x46426c84e50df2 0x3461e8763023a)) (q (w 0x1bd231dc013002e 0xc92356c003084a 0x6a375c421082a 0x1b3435686f99546) (w 0x4c00b800d1582 0x1bee05a85248d5b 0x1ab4378815709b2 0x2b043668c3d0ec6))) (q (q (w 0x1ab600b800d0026 0x179408e81191851 0x5c00686ad0d3e 0x7cc48b48618026) (w 0x25ac45e85a315ee 0x18ec56086cd050a 0x30f43b186ad0d3e 0x18ee0098017001a)) (q (w 0x78423585ad0a99 0x1bdc33e85e509de 0x1c0c43086830c76 0x1a7c56086cd0af6) (w 0x4c00b800d0d5a 0x3042235c0030dea 0x15d41f5463b9606 0x153412785bd0c42)))))))) (q (q (q (q (q (q (q (w 0x17940bc80cd0406 0x784009801708c6 0x1b3400186f50af6 0x34356869f1582) (w 0x18ec2358013002e 0x2b0436686ad0d3e 0x3400980030dea 0x294a235c6f1002e)) (q (w 0xfb42a6c4630bca 0x1ab434f846b0762 0x1bd40098017001a 0x1d0c38240038006) (w 0x3456086cd0006 0xf82001c013002e 0x1a82235c5e107ea 0x9f426884d90996))) (q (q (w 0x241a2bac00304f2 0x2cc253463b872e 0x6e42bb46ad814a 0xaf20dcc4cb098a) (w 0x2b82262c6810cf2 0x1f2443c46f7889a 0x21862bd84d109be 0x137c43085d710f1)) (q (w 0x1a842f38c44920f 0x1a243f7843b100e 0x96c001827b04f2 0x2bc4aa83c09213) (w 0x108c342842b0036 0xc5437b890904b6 0x1bde00183210636 0x179c267813b02f5)))) (q (q (q (w 0x212c30c86a10aa2 0x96c13c827d0dee 0x113450a417b8006 0x11ae231846a8c33) (w 0x10ec231888315c1 0xc18a83210636 0x9e4622817b0d16 0x1a2c2f2800304f6)) (q (w 0x172c3e4417b82f6 0x2d1457046f78a06 0xc19083150636 0x21744aac1f31213) (w 0x2fb426f868912de 0x26dc1fe83f90ec6 0xc6c1908b5102f6 0x182a42ec003062a))) (q (q (w 0x294e212801b0456 0x294c48d89550c15 0x19fc34484df0a52 0x17342ea85d10ec6) (w 0xa3404f890892ab 0x7c413d8277079e 0x1f22146c00312aa 0x217443c8bed0a0a)) (q (w 0x9f42bd8955051a 0x2d440bd89b704ee 0xc18a831b0642 0x4ec448428d8cfa) (w 0x2f843b18b310aea 0x9f42bd88790dee 0x1a1433e8b5104ee 0x5ec1468bfd136e))))) (q (q (q (q (w 0xc18d83150642 0x2cc42ed88608aeb 0x26dc13b827d0ec6 0xc840bd8bfd0d0a) (w 0x83c001831b062a 0x19f40f88575091a 0x13445984575851a 0xc840bd89b70aea)) (q (w 0x19f400183150636 0x1b32146c28d0d0a 0x190a106c28d041a 0x494101858116f2) (w 0x25ac17f802706d2 0x22ec10c81890b3a 0x14a448d860b114a 0x9e42bd87c90cfe))) (q (q (w 0x28ac35380630bb2 0x2c2c34283f915c2 0xa3436689070cd6 0x2fb4344827d04ee) (w 0x8343b1817b136e 0xc5418d832116a2 0x155c31842198006 0x9c17b81250c86)) (q (w 0x2644243860b0be6 0x1a84294891b114a 0x86428284fb0cfe 0x2fb4483868916a2) (w 0x9f413b820d0ec6 0xc5418d817b136e 0x1b3433580030642 0x40406b4219851a)))) (q (q (q (w 0x10dc31d86a705ff 0xf3c04f89d9018e 0x2c2c34285d90432 0x8343b18bed120e) (w 0x9ec13c827704fa 0xc845a8817b136e 0x1b3400183150636 0x2b82106c67d051a)) (q (w 0xc6c0bd89b7158a 0x8660018321062a 0x1a1421288f90035 0x2fb434484e502ae) (w 0xc5418d817b136e 0x17143b180030642 0x184210cc219041a 0x1d8c10684e50566))) (q (q (w 0xc6c0bd89b70b8a 0xa360018321062a 0x1a844e588a50cfd 0x1a2413b85ef051a) (w 0xc6c0bd89b717da 0xa360018321062a 0x26dc5f688a50d11 0xc8418a831b02f6)) (q (w 0xc13b89cb0cfe 0xabc32781428aeb 0x261c1eb82050346 0x167c2f889fb101a) (w 0x19fc2ba85a10b3a 0x9b433586a11396 0x2fb434484e504ee 0xc5418d817b136e)))))) (q (q (q (q (q (w 0x17143b180030642 0x1a2c5d8867d041a 0x19f410c86cd051a 0xc6c0bd89b709ca) (w 0x1d8c0018321062a 0x1220a1c20d0b8a 0x223c527417b88ba 0x13d42dd85fd0bfe)) (q (w 0xf5a106ca6b0aca 0x2b243e442198b3e 0x167c439428d85f6 0x28c31545758c06) (w 0x5f60be83be8b8b 0x1b2a2b3c2cf0acd 0xd6404145db8536 0x29d21acc109011a))) (q (q (w 0x28c32245db8bb6 0x1c8c10787e88c77 0x1bde05688448c9f 0xbf4049803d0199) (w 0x213c4b188e107d2 0xfbc3828421082a 0x1cfc096872290bb 0x223e53c86e490c3)) (q (w 0x1edc582873f018e 0x27c14d811f10ba 0x21763ca8ab7005e 0xf9c206835b0545) (w 0xd6e2f383b113e6 0x4b431680a30e7d 0xdc422087230d02 0x303c23c847500a6)))) (q (q (q (w 0x1da43ee80d701b6 0x22ee07e885d0f02 0x109437286f710c1 0xdac23c46f7823e) (w 0x1edc07e88bb10c3 0x1e5442e87810dee 0x10bc20e800e8def 0x179c167890290bb)) (q (w 0x1f444e689969177 0xc41e589c491c3 0x103434388e08797 0x47c47049038f8a) (w 0x54426448e18f8a 0x13ec1aa83610606 0x213c43588e10d0e 0x1c141e582971206))) (q (q (w 0xc413f83b1023e 0x21c0de857682a3 0x133c26581d709ea 0x121c10287d10276) (w 0x126436185a5090a 0x3f406d804f00ae 0x21e13f83df07ba 0xb44322808f0d15)) (q (w 0xfac60789f90346 0x11b407e82050406 0x1f442f387b70ed2 0x47c24c85a5090e) (w 0x21c018827f0762 0xc4c18b8339065e 0x1e043b382a70f6e 0x47c0a883ef07da))))) (q (q (q (q (w 0x1cfa018c0310f8a 0x21e04f828303fa 0x1bdc32787950062 0x10344b140318e46) (w 0x1a1c17d83810716 0x1d7c4e683ef0592 0x36a0a8c4d10ece 0xe543db81bd820e)) (q (w 0x21440c741fd85f6 0x17644f6418f82e2 0xbd40c781390507 0x1b0c34581fd0592) (w 0x13c015806300ba 0x1eda09cc50b0762 0xda41cc86c31626 0x142c09c83050e82))) (q (q (w 0x1e5437b87230062 0x63e4b787ea8273 0xbc0fec3cf0ba2 0xb463f283b1023e) (w 0x1a2c2d7821b079d 0xc041aa805d0372 0xb2434384fb1216 0x1f920dcc3b10bce)) (q (w 0x291c3f541fd83fa 0x10c4447421b8fca 0x27c10d84230f6e 0xb440dc87d103fa) (w 0x1f141d8811f0272 0x1bdc391803102a2 0x11e209cc7950c9e 0xdd437281b981f2)))) (q (q (q (w 0x1f9421184310f6e 0x63e08f87e5031e 0x12e441281a70809 0xab416787d1090e) (w 0x16520fec33f0fba 0x2f741aa836102ba 0x10740ec896303fa 0x8ac11186e5085e)) (q (w 0x1cfc29385350e36 0x21c1e785d91236 0x63c2bd83b1023e 0xc40a881390f02) (w 0x193c37b87c50e46 0x21c1e741398f2a 0xec409c87eb0ba2 0x11e2043c7950062))) (q (q (w 0x18ca09cc49905ca 0x68c50e864d04a2 0x4e42d28487040a 0x1e044fc87dd01b6) (w 0x1edc08f87c502a2 0xc404383ef07da 0x63e32786f70f2a 0x80c06d85a50271)) (q (w 0xfbc3c0811f031e 0x1f1404383ed0f6e 0x193c37b803102a2 0x28c5b9418f8f2a) (w 0x169424382050c8a 0x303c06b80db0272 0x63c0b389f90ed2 0x1edc1f78781023e))))))) (q (q (q (q (q (q (w 0x5443e2808707da 0x193c37b87230062 0xfb43db80fd0f2a 0x3aa018c795010e) (w 0x7ea043c093012e 0x39204bc0ad0456 0xed414141398822 0x59e07783d882a3)) (q (w 0x63e408803901b6 0x88c50281fd8c8a 0x68c05180b10452 0x204c102884510da) (w 0x1f74104873f03c2 0x2f143f5811f0ed2 0xc601887a70f2a 0x86e11685310c15))) (q (q (w 0xafa018c0310e45 0x141c41442838592 0x26c423c42bf87ee 0xbd62a28b2e85a3) (w 0xc5e29e85010b35 0xd86189831d086d 0xf2e42782c3001d 0x2f54366887710fd)) (q (w 0xa7c57785e71126 0x1c1c5a985cf0912 0x1ca214fc4d10eb6 0x15ec2728b530d0e) (w 0xd54198897487bb 0x10544ba43df881a 0xe441c38974880b 0x11b64b087328823)))) (q (q (q (w 0x131225cc5491685 0x2d3a262c965131a 0x113423b45498726 0x18ce00480ca8aef) (w 0x25d2327cba31389 0x2e1a37bc385071e 0x10ac59186c91502 0x244c457471b81e6)) (q (w 0x8742d783da8ebf 0x213e15688249053 0x16f42d984bd08d5 0x12f6133848288d7) (w 0x244c202c4210809 0x134c4c8486b87da 0xb2423644d38a52 0x22d439d446d855a))) (q (q (w 0x21fe11a826a90ef 0x198a447c5cd16e9 0x1ef2449c25304b2 0x1ef611a82430ad2) (w 0x20d2470c8a50e61 0x76438349038aa2 0x24261c58a24920f 0x6d60e681b50bf5)) (q (w 0xa0c56c829712e9 0x10122fdc3b11176 0xfb42fd8b6b0176 0x242e21089748bf7) (w 0x17ec5e088bb0809 0x171a2fdc3b107da 0x24c04a83e50826 0xd6c04c85c6812b))))) (q (q (q (q (w 0xec404a83cf081e 0x25624485e70baa 0x1de21adc5e70acd 0x25d415184138a7a) (w 0x4bc366809506b6 0x1224383873915de 0x1ba43948bc109ca 0xbea04ac5d509a2)) (q (w 0x159e34382c907be 0x25d420e81050d91 0xda41cc838b0d56 0x41c06e49558176) (w 0xc1402780630d56 0xa6c55b809f12aa 0xa6c2b38b530e0e 0x1aaa04ac4d1012a))) (q (q (w 0x270c0278063037a 0xe6455886aa8acf 0x1a1c21d856706d2 0x243c3ad8b6b0e0e) (w 0xb9c23b4095812a 0x2541f7872901b6 0x2cfa2b3c44d01fa 0x159c39f41ed83da)) (q (w 0x4bc366816103da 0x1754383873915de 0x243c27285e70912 0x2541f787291782) (w 0x25626883b10dd2 0xf7445d845d1215 0xfb42fd873916a6 0x2561d880950e5e)))) (q (q (q (w 0x4be12d844d101d 0x7b61f681618e5e 0xf765058a9d05a9 0x1542b3c0530c59) (w 0x2f041ca8b528bf7 0x1ca427287388d9b 0x242e1cb839b101f 0x25563978b130d55)) (q (w 0xe0e1b4837f0706 0x1aac06ac0f701a9 0xe1c39586c9113e 0xe0c39484230856) (w 0xe0e226847281ef 0x3dc397896186d2 0x3dc5ff873e81ef 0x3de1ef8be906ae))) (q (q (w 0x107c36483690371 0x2c8c397833112ea 0x41435540f781ee 0x228439741058732) (w 0xb4a0dcc72f01fa 0x2f0448786671826 0x227c06a4987873a 0x1ce437b84190d92)) (q (w 0x242c355872909ca 0x1b2206ac72b0372 0xdfc4ba841911fe 0x1cac198872d01aa) (w 0x2b644ba40d58372 0x2e8436449b186fe 0x1ca427287390ebe 0x242c35580d51362)))))) (q (q (q (q (q (w 0x6e423f84810d9a 0xdfc40740d58662 0xcc420a89750dee 0x201439f490b81aa) (w 0xcc44ba83530cce 0x242c39780f70e7a 0x2f0439484e50e72 0x235439f490f921e)) (q (w 0xda4487831d130e 0x1cb4485872f0662 0x1f2246ac0d5012a 0x1d6c14d85d50912) (w 0xcc4082875b89a2 0xda420e86c911aa 0x354485872f01ee 0x243c0828b52921f))) (q (q (w 0x1cbc1b4841d0d92 0x41646a80d51216 0x25d41c0875b16a5 0xcc406a88d5020a) (w 0x28dc39740d581ee 0xda44ba837f020b 0xf7c343872d0662 0x1d6c20a81048eb7)) (q (w 0xf7c1b486870e5a 0x2356621872e8eb7 0x1cac0ab872d1362 0x35419883690eb6) (w 0x80c3268a1c8eb7 0x15c58b464d840a 0x1ca41c386ab1217 0x29823adc1b90eb6)))) (q (q (q (w 0x261e364890f913e 0x25d420a84190e56 0x6e619881b90eb6 0x1d5c3adc25b1079) (w 0x27661b48c429387 0xaec25a852101b9 0xea430188a50a5e 0xf041e2859f0b46)) (q (w 0x227c4bc821b0202 0x105420c872b0d92 0xe5c4ba86ab0812 0x1ce44ec872f06fe) (w 0x3dc39e83310e4a 0x27b60dc873301aa 0x27b41cc839512a9 0xac4143495586d2))) (q (q (w 0xf1417683a9056e 0x1cac44f80570782 0x21ac3af86ab0812 0x11fc240839b0dee) (w 0xda439a89d90e5e 0x1ca40dc873301aa 0x227c4d046f792aa 0x201a3afc2ad096a)) (q (w 0x282c39f8819166e 0xaec2c281c10ebe 0x1b2462389790436 0x102420a84190e56) (w 0x1ce406a83690e4a 0x1ccc4aa87290dee 0x120407b873d0372 0x1d7e40488008813))))) (q (q (q (q (w 0x87c2c2824f0a3d 0x1cfc40c8757100e 0x25d460083570ebe 0xf7c1b484810812) (w 0x1bdc39c80d50662 0x1cf40dc873312aa 0x63444943df81ee 0x1cfc40c8969100e)) (q (w 0x10d407383b11002 0xe744e9831d06c2 0xcc41b4873507be 0x255437b873901aa) (w 0x3dc39e81b90e66 0x3dc23f88d481ef 0x1d2c58f40f786d2 0x10441bf86ab0e52))) (q (q (w 0xcc41b4841512ea 0x3dc39681570e56 0xda408281b901aa 0x35643b80f70e5a) (w 0x3de1ab83530ebd 0x17841f883b107c1 0x6e6243896a820b 0x1c1a1a9c2bb0969)) (q (w 0x307c535439d8a16 0x13442fb856515c6 0x22d439d8be9053e 0x1aac07f857687bf) (w 0x256a07fc3690732 0x100439785990aa2 0xa7c268870703b2 0x1cfc5f482c9012a)))) (q (q (q (w 0x22d439d8b6b07be 0x764200872f01fe 0x1c1c04a829f09a2 0xf7c39f8be90592) (w 0x3fe45a873b16d6 0x1ba40da80d50b35 0xa7c07f853b09a2 0x3fe45a873b17d2)) (q (w 0x12e20dac02504dd 0x17945a0426f8bca 0xf7e46b86c8853f 0x10ec60f84018866) (w 0x4bc39f85f7053e 0x2f8a14fcbe90dd2 0x2c8c5fb872b01e6 0x1cbc204c4230856))) (q (q (w 0xa7e5f4829f086b 0xefa23fc0fd08ed 0x118c4f744b98a3a 0x1cac1d18b4a8a3b) (w 0x1e7a28fcbe90762 0x24f441f809b16aa 0x27c21d844d0e7e 0x1aac1e084750212)) (q (w 0x16dc374847906f6 0x3f428f82470746 0x2fa41d8872b0b62 0x1c6c22b80d68137) (w 0x1cac04d872f07e6 0x1caa04dcbe90762 0x10245f443a397c6 0x115e097873e8813)))))))))) (q (q (q (q (w 0x1cbc04d897512ba 0x1cfa28fcbe90812 0x307c0dd457793de 0xb24236873f0bca) (w 0x282c22b46f78af6 0x1024397851f17d2 0x147c18e85f90dee 0x147e14f873117d2)) (q (w 0x27bc2fcc43b0801 0x1cc4164846d0e7e 0x2fa4189857b053e 0x15da236c4090e5e) (w 0x10045f4843b089a 0x1cbc28f83130af6 0x17e41f044018812 0x2fa404d84010bce))) (q (q (w 0x147c23684090e5e 0x100621d84748137 0x1d5c39f85e510ce 0x3f44a084c50aa2) (w 0x1cd43928733090e 0x1cc407f82db07a2 0x1024397857b053e 0x220c397446d97d2)) (q (w 0x290228fc409098b 0x36c06b8207006a 0x112c49e8311049e 0x25944a0851f0876) (w 0xfbc39587350e4a 0x26c07e846d0bce 0x1cfc204872f17d2 0x26e204872f025e)))) (q (q (q (w 0x1026383850b153d 0x11b61cc850b152d 0x9ca21ac43517d1 0x2634412890d0072) (w 0x11e44d38b4b141e 0x3fc39a8b830e56 0x2fa45ff8551086a 0x1ccc24388b50e76)) (q (w 0x26c39c85f714d6 0x1b2407c829f0e62 0x25d207cc73f086a 0x3e607c8433083e) (w 0x150404d84090e71 0x1cfc07c8c1f0716 0x3e604d873917d2 0x3e207fc1dd15d1))) (q (q (w 0x10d407c844d1286 0x115c2b58bfe81f3 0x2fa404d873901f2 0x11a422b409b886a) (w 0x3e421a8be90136 0x15ac2348bfe8137 0xa7e274835a81f3 0xdac309834905d1)) (q (w 0xdac23943498892 0x13bc577435b8892 0x35424144098912 0x2cc13983be886b) (w 0x115e2208ae48893 0x26b228fc5e50fbd 0x15de2f2851f01c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,67),(1,1335409),(2,70125667436419618410070036),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(24,139649050722388),(31,9187519004480523280552),(34,1035941177416278159),(36,9076798002144061571207),(44,9408947486809692741782),(47,65289853509024612403519621),(67,6936696433976968110220),(74,7933059317379904643124),(75,68723033800733),(77,139101711269940),(84,5704687635),(92,14647097636781151133702),(93,8892362086054467592393),(100,7859209291242790887558),(103,1753239),(104,9408970012501860516002),(106,14027227188),(111,262466865186185465618499870747),(112,9408979023553701060770),(123,9408839395470833492175),(124,1148557009375387855),(127,1085471976418680977),(130,1121518367436087494),(133,8301845569623447642164),(136,247607957346947703477347958790),(137,32040223829836485148057604),(138,1148557008704086178),(146,1315079681447600132),(147,1315106069726666756),(148,563017029469773901),(151,1040481),(153,8560320698774204096645),(154,810742502202318980),(155,1026915284316102788),(156,12483518610),(161,80273342496881),(164,74357719601440902301991080),(165,126455515512999),(166,574473697957081921931403395206),(168,972894630655205523),(169,8892402629996791070865),(170,9076870068535266394199),(171,66527433515093),(175,4169432579004298559535),(176,123157382946868),(179,47833453944865),(183,37480611392548597035008028),(187,468430992672546863),(189,74357239927539943622721671),(190,3837377677628094840868),(191,102266259734690),(195,508967238012370989),(199,47832983986183),(200,130304879992992),(206,508963937866604583),(207,57181517258799),(208,4058752127208774099017),(210,3355828239),(212,139104663273524),(216,8892402629995650343087),(218,262473514794756239832910438421),(220,4612231016111619743812),(221,77078245480486929828659406),(222,6509699080),(227,102266461036706),(228,77077913362524161107681449),(229,5839044670),(246,8006855319019899052084),(247,102266662445202),(250,490925348289396781),(254,252566064586048164061541187588),(256,382843355815911461),(262,9408924972110560174242),(268,8255103046),(269,68727060406301),(270,1121530463808970968),(275,9335115478367811158180),(280,16979255381),(281,103915996954786),(282,103915527094429),(283,46734747541533),(284,851279847053607069),(285,1139514621721690274),(290,17047027765),(292,68725181480980),(293,9408979020801566482594),(306,37783396483986388941447241),(310,80273342496835),(311,9408979014206107541666),(312,262474421489161483201370275844),(313,32039670540121858879045636),(314,1062977070777794597),(315,887298196832829572),(316,896305396087570564),(317,950348591616016516),(318,124804368744580),(321,72846304040972139433107652),(323,262470492295739760873408970758),(324,123616465476733269268643844),(326,41875631369449486008200264007363903684),(328,11953868503918762827780),(329,30225949719762040749342724),(330,14315123807345938309124),(335,1085494519158989007),(337,1031444175731146949),(338,954875284611965060),(339,1026932878649892996),(340,1026937276696404100),(341,1026937276964839556),(349,279808000370424893023302664236),(350,807170154911494033511581073480),(351,1139547611097391305),(352,15053002578593220976646),(360,563003285440143392),(361,963883583378350214),(362,1035941177416278150),(363,1035945575462789254),(364,1035945575865442438),(378,8892375591354986004653),(379,468429893160902701),(383,1946320913),(392,15053020595190753755202),(394,923326993851793540),(395,8892362082205639770281),(396,88255422209552704338296836),(397,932334193106534532),(399,68723436593188),(400,986377388634980484),(401,32040297639337375192899590),(402,119860593524899),(404,3837287601237500936200),(420,38387896246746154290192452),(423,38387453479846891496267846),(425,18777455066105986574615505611329585196),(428,7637744766371566289032),(429,69825498570825),(432,138553499181212),(441,4501505510174120886311),(444,1062977070777933987),(446,2271892346101135253292025345753104),(449,8523620432),(462,1085495616791281716),(463,454910296508039221),(464,55531444805705),(465,954862087518453792),(470,6308945939),(471,14757823148216879308818),(485,8043748802220925706402),(489,4095650118955552137298),(493,1148554810352263394),(494,5172623584951930333818784113606856),(495,810733701343985716),(497,999917878962077846),(500,1013428127551529110),(512,14966071328),(514,1013427027972620340),(516,1040457422433755271),(517,999917878961578119),(520,8302016732799110881332),(521,9003096602489420095684),(538,8302034751045911183412),(543,572025877991931983),(548,32039670517602760693817350),(552,1085493417432424617),(555,2150175607069564678944537427623940),(565,42374233867021091497122782124558704840),(566,1085498365570261137),(567,72846082625991811911721096),(575,6510329936),(581,15436906723),(584,3726688205987186515988),(592,1062977070777794724),(595,1823994134176776196),(597,252569087675446034415440961540),(599,131948576833616),(603,139099160453205),(604,70125372288515541186551890),(606,1013431976446263487),(607,1085498367650930864),(609,69825901289545),(610,123157382676532),(612,1071984270166769830),(614,1823994134915096582),(617,563012082741321796),(650,119860593524904),(654,77078356133924276428005582),(655,9408924967162288111778),(656,3689691127350883926025),(657,8275485590897981956027835883208736),(658,56080931921940),(667,13429734148748914294828),(668,307042983687519092713074475052),(676,9335137996364336988305),(677,73752924623204367514050724),(678,77077323008161510291816582),(679,1135037413527748780),(683,508963939410526255),(688,2271904730338006202848682145497134),(689,13503584177088541343790),(691,14647043593583273779204),(697,140202833731759),(698,563009333827903561),(699,77078356151944722050113698),(700,628946386445504106124769886382),(711,8523726907),(724,508966138500735047),(729,1130525566757953671),(732,999917878962077875),(738,14499438108649581494276),(749,4706086069875033720009534223843460),(762,8523595835),(765,1787969188669833225),(776,572014334193623110),(780,69826572460105),(784,140203706269886),(785,77077913371529712034717864),(787,1751936540138848260),(788,1040422),(789,1769950938648330244),(790,1787965337157812228),(791,17047691390),(792,1751958533056086060),(793,810733704834072711),(794,1842008532686258180),(795,564561110846428449288239874068),(796,21763099804354644795244548),(797,252559717245803276298761584644),(800,4990042282019735149658621567631494),(802,30830043577577798159613956),(804,1842000837849948164),(805,3186983),(806,215511124557830),(807,40546078795684046724134862921820987524),(808,2150190453584585906418744278794244),(809,14352044320389790793794),(810,14499618272979467206722),(811,1783483730447679532),(812,14942340130748496445506),(813,1819512527466643500),(814,1842030525603495980),(816,3350833),(817,32038784983802034472189980),(818,76473450452711899523522708),(819,1148550411634647238),(821,80273342496875),(822,123157382332449),(823,262474119257666047147497807878),(824,277331515718200808123054522372),(826,2679109),(828,3252551),(830,92368775725188),(831,1026900988382969956),(832,14610298737421724516418),(833,900800198816596040),(834,954843394345042004),(835,1040453574143418569),(836,1134987379439861884),(837,1143994578694602878),(839,25390246441303524251942918),(840,2271899776763833106577235863183421),(844,1080944183911415920),(846,562996688169050163),(847,963850593599782998),(848,1035908187637710950),(849,1008886589873487968),(851,657604719426961424),(854,1824004582758588422),(855,69827377856572),(861,572013783632502857),(866,89620667342869),(869,70126147096801536703266948),(870,69521536604025633131798580),(878,139095402348572),(885,123709354000547),(886,3837377668281373466660),(892,702641815212294197),(893,56080932184117),(894,119989097659022580941733892),(901,8892362091552025682056),(915,1117012568181407864),(923,1148550411634647206),(928,72846340934460285912645768),(929,1040437),(931,72846082639502610793832584),(933,8486403092793753395252),(935,9408924974859943280809),(936,13503584177088541343783),(937,2150168177918503742550628840783876),(939,8855473082259450224692),(940,9113790580479540109508),(941,8523849838),(943,77077802650529574596239558),(944,454911396825079861),(945,1116972980930379896),(947,9371972920119112179817),(949,1080989268317249641),(953,1035953272043544681),(956,9003096605238333579460),(966,77078356066365882695024742),(975,140200551743650),(983,8302007725051375820960),(990,5111763977345377460462385349542045),(996,623995533130310267332200071364),(1002,9408947495607328972962),(1003,76473782548131927001776290),(1005,4949472509843348838667799039115412),(1007,9408947495606255190178),(1014,5704687648),(1015,69827377741886),(1016,8523849822),(1017,6308946005),(1018,68726725189700),(1019,8412697195593711812805),(1020,103365905481781),(1021,1103494072113733764),(1022,6510272582),(1023,5704745013),(1024,9408812373322977894598),(1025,57181517430822),(1026,8523849825),(1027,572025879736934462),(1028,140203706269907),(1029,4899209233),(1030,1007678),(1031,8855337974270226407476),(1032,5838544903),(1033,507957),(1034,5839167508),(1035,9408839395470833500310),(1036,8523849788),(1037,73751411787513494880026761),(1038,8523538514),(1039,8523538517),(1040,7969952822025367494789),(1041,544994385696727110),(1042,495453140528439366),(1043,4161183782),(1044,1148554810352263384),(1045,1121531562716569813),(1046,132503634845858),(1047,40546017948455235769150623125876261015),(1048,74357498236005668642955430),(1049,1040449725718405270),(1050,69827377872990),(1051,69826371108951),(1052,7933005284632488460420),(1053,1148550411634221218),(1054,69827377872958),(1056,8486529217774857560160),(1057,4888630234908171157745157717655721),(1058,3557064724),(1059,262470492037476332793191841836),(1060,1080990369707925609),(1061,572019281996005438),(1062,9335137996365948010660),(1063,896276805966422117),(1064,1144045712428294318),(1065,1013429776953188487),(1066,1040471),(1067,68727664451613),(1068,4026966036),(1069,68723033743380),(1070,117111814070405),(1071,9076897086833690296498),(1072,53331616145440),(1073,8560320698775009566884),(1074,508960090515644448),(1075,1148557009711120606),(1076,745559),(1078,4026966052),(1079,136904768676053),(1080,37783101313563761207377956),(1081,55531042127945),(1082,13221142610),(1083,12080578612),(1084,1026940575633997924),(1085,486445941139349572),(1086,15905824890),(1087,7010555477212431384733),(1088,8523849836),(1089,794718),(1090,1085498367650955437),(1091,62128917127200),(1092,55531042054164),(1093,16711860310),(1094,104465417109565),(1095,136904701550793),(1096,434214),(1097,38387305766268417840873500),(1098,77078319244940828349309135),(1099,1148555905367113890),(1100,69825498636358),(1101,562996686222671901),(1102,16711843924),(1103,98966516178965),(1104,14026547232),(1105,734156016010969188),(1106,68727664943205),(1107,5839167558),(1108,8412616116498780954676),(1109,68726054076475),(1110,9999917124),(1111,1013423177936904244),(1112,5704687652),(1113,16711745608),(1114,16711581748),(1115,544997683828957251),(1116,68726725189652),(1117,8523409190731657134287),(1118,37783101295547712356819004),(1119,68725181546556),(1120,5704810549),(1121,262470492037476332793527386156),(1122,9194176532),(1123,16913473660),(1124,900812292034928672),(1125,46732801359908),(1126,6510256181),(1127,109962438246409),(1128,16710901845),(1129,1139537711398051893),(1131,6510329885),(1132,5839167541),(1133,69827377897573),(1134,13355376725),(1135,1220640),(1136,8412526014272147169332),(1137,1564839),(1138,9076811516241478590614),(1139,1035947774888738918),(1140,314470321470415540720478142508),(1141,29139205685253),(1142,17614360195764928003663795611616059396),(1143,563017031214342189),(1144,62870636653085369849487502),(1145,68723503702036),(1146,1121515617717125216),(1147,68723033915421),(1148,8389042205),(1149,756690507694817333),(1150,495453140528324678),(1151,5839167517),(1152,9408924972108949561510),(1153,131400163369054),(1154,9076811514592278274246),(1155,132503232192564),(1156,8892375604549394178224),(1157,598033),(1158,544996034964398118),(1159,98966516178973),(1160,8523849815),(1161,8892344072205848141984),(1162,563017031214735420),(1163,4612194982366663966756),(1164,56631157776457),(1165,563009334029361188),(1166,1148557009375502524),(1167,69827377684542),(1168,9076843046387410083975),(1169,9408879917970197176486),(1170,8892402626148500578480),(1171,1085495069048594558),(1172,9408852906269715513494),(1173,70126220906302428157116551),(1174,38387859393796452441759781),(1175,544992186539229222),(1176,9408965510005367955541),(1177,9076870068535266418886),(1178,77078097884006443725979810),(1179,140204243140731),(1180,55531042054173),(1181,4169432588350818648072),(1182,1148557009710989502),(1183,123314603042287727034376258),(1184,6510305312),(1186,131948576833584),(1187,59929088598036),(1188,507923),(1189,1318932),(1190,1148557008100319422),(1191,1135006070466060309),(1192,5704515603),(1193,77078171589914098054824056),(1195,1026918033095172228),(1196,74357129229059453252870342),(1197,8523726945),(1198,9408812373322977894601),(1199,56630687899667),(1200,14026793057),(1201,1144034165945630846),(1202,62128917159968),(1203,9408924975409564999842),(1206,6308945958),(1207,563012082808430628),(1208,17614096554156082120650568836170743836),(1209,1024107),(1210,981897982156111924),(1211,8389099579),(1212,8389091357),(1213,9408965508355497582782),(1214,1008905279020638229),(1215,1085497266528452719),(1216,9076798001594171465878),(1217,401455),(1218,8389009453),(1219,98966516178996),(1220,544994935452770340),(1221,3837386691975651647561),(1223,9408924972660920287408),(1224,486445941273698372),(1225,140204713017525),(1226,1148550411634589886),(1227,468430992873914404),(1228,72846340826363998915141768),(1229,4612172464368527114300),(1230,108312969494662),(1231,468427692459982865),(1232,6644473876),(1233,1080962874132307989),(1234,65289853509026811628535944),(1235,468429892288651341),(1236,69826370846779),(1237,5111771402567281864138860839272596),(1239,631418940649680115974363865140),(1240,571996308160240326075376631860),(1241,2271899778577775274351287710793772),(1242,609133602644441523650890629287),(1243,981902380337037398),(1244,9076798001594171441302),(1245,12684615805),(1246,6107603012),(1247,8892393616748611764393),(1248,70126220906306276918108296),(1249,8855473082259450339380),(1250,604183655912936430039030988932),(1251,8375384825945595355204),(1252,8523620384),(1253,1040457421158785193),(1254,9371981942711529709673),(1255,9408965512753544028359),(1256,122408425186410819356295234),(1258,5704515613),(1259,139102516789276),(1260,1712225),(1261,1080983771162443888),(1262,123314603042287727034253344),(1263,1148538315932745878),(1264,968391031363379333),(1265,8389492827),(1266,1121523315305422983),(1267,74357498236005667501834374),(1268,8560262142083443769477),(1269,574473094970082798742581878982),(1271,77078356133924276226678990),(1272,1148557009576632508),(1274,9408965512754818957487),(1275,1148554810553598168),(1276,4899209223),(1277,4612154448320548937801),(1278,981901280825409620),(1279,3837386691974577856580),(1280,8389353532),(1281,6912622599),(1282,2150190453584585924434242635448324),(1283,468430992672694351),(1284,53331683303456),(1285,1148538315999994054),(1286,508963937866727471),(1287,6778691589),(1288,1076486768202145926),(1289,8892402623947866505385),(1290,62128917299273),(1291,53332622778385),(1292,8302034751047723458720),(1293,1035950524204638342),(1294,1324114369768120326),(1295,631424986976117399559463297158),(1296,3837377677628094857224),(1297,1044961020786016365),(1299,1080989266169765993),(1300,6510272541),(1301,7584096273),(1302,508963389319012425),(1303,1134999473597694014),(1304,1035937876733272169),(1305,1080956277666685031),(1306,1080990365681393769),(1308,73753367372096930460377261),(1309,1080973873006977129),(1310,9003096605238333579428),(1311,959366237707739270),(1312,1842018981268070406),(1313,10810269458237556883522),(1314,8892393620598513279152),(1315,563012082741321764),(1316,9187564039927510933664),(1317,8892344075504382976160),(1318,712771),(1320,604169449632427742867517317268),(1322,572024230469156911),(1323,3557031965),(1324,6509994013),(1325,1117016416471720056),(1326,68727664943181),(1327,1148550411030347951),(1328,237588),(1329,15089819494550180372486),(1330,76775681952659249403863214),(1331,9076883578784056991945),(1332,9408884439714182586569),(1333,1148555360108077278),(1334,1148548761964372158),(1335,1148550411231813822),(1336,1080990367828877417),(1337,6308945982),(1338,8449581680390569533588),(1339,1315106072478261252),(1340,6509797396),(1341,2150190453584585937947240675246101),(1342,17614299395583884019244364937715302404),(1343,1139548161054703789),(1344,8302007728900203085969),(1345,1564722),(1346,9076770979996205965462),(1347,1121518367436087446),(1348,9408961008055680147657),(1349,1121530463204991192),(1350,1121530463137759433),(1351,1076417492459208774),(1352,136904701681880),(1353,1121518367436087431),(1354,9335137994716478775460),(1356,696349),(1357,9408924968811555791008),(1358,9076798003793396162695),(1359,1085497268139327657),(1360,1139542654636695573),(1361,434205),(1362,4612194984565888819268),(1363,1080981022382989424),(1364,140201759989950),(1365,62871706577752443885592712),(1366,9408924972659309617328),(1367,68727664451629),(1368,53332622835729),(1369,68723033915437),(1370,14965989458),(1371,1031442526463664276),(1372,9408979020804318355618),(1373,4021858626415561875526),(1374,68726724976693),(1375,77077212323189069018480783),(1377,15944260919304),(1378,794711),(1379,1148554809748136137),(1381,1121530463137833161),(1382,116558701961237),(1383,1085498367650955373),(1384,1148555360644874430),(1385,9335088418829647085673),(1386,85771571437601),(1387,9408852905719624155286),(1388,1040455223679312073),(1389,8523726935),(1390,30830486416546749686530052),(1391,309519165997544756919495245870),(1392,1008926177124515936),(1394,262470492037476332790507159556),(1395,3837359664329499680836),(1397,60480119693350),(1398,262470492295739762522475110406),(1400,68725181423645),(1401,495453140528414767),(1402,1148555359906750654),(1403,454910297112125460),(1404,9187577554574280818814),(1405,123708883837075),(1406,9076870067985174806567),(1407,8389492798),(1408,30830043577577798159638532),(1409,1564725),(1410,9999654948),(1411,1122336),(1412,14965989461),(1414,1148557008704381135),(1415,4169459613796068098093),(1416,68723436593172),(1417,6510215185),(1418,1085493418036633764),(1420,5704687624),(1421,9408956494009484279928),(1422,163857),(1424,810727102663262217),(1425,1139534414608760884),(1426,4899110919),(1427,1044962115666583639),(1428,1144052852139417685),(1429,1112516666678870180),(1430,1368114),(1433,8892375604549595300013),(1434,1139547060267761784),(1435,96767761178685),(1436,37480611392548597034950684),(1437,1013429776953188485),(1438,1148555360443547701),(1441,1148557009710866622),(1442,794644),(1443,16643981364),(1444,139103322095784),(1446,116561655931012),(1448,981897982156275784),(1449,8855473082259047522356),(1451,16107610224),(1452,1035953269896061033),(1453,1144007222541082709),(1454,1148557009912176828),(1455,92369446412309),(1456,8560226109437932765216),(1457,9408924972111030116527),(1458,1148557009912398040),(1459,1035913683047981077),(1460,1026930677478531177),(1461,8486529193585601749044),(1462,1035953269560516713),(1463,124809201172684),(1464,9408920465212465315952),(1465,139649319157812),(1467,139102516789416),(1469,1040457422299799716),(1470,508963937866588197),(1471,1026935627428962436),(1472,64381941429492603098791988),(1474,51682885386247),(1476,16711942240),(1477,123157382619188),(1478,1076480171736342663),(1479,144296839433610434885718817571138760228868),(1480,1004420378071195782),(1481,1220705),(1482,56631359103049),(1483,9408965510005369086171),(1484,1319061),(1485,123155772080181),(1486,1139533865322922080),(1487,77077212210542447646400582),(1488,4899184657),(1489,810733704968315012),(1490,65894242622850078675615876),(1491,14965989446),(1492,17047027799),(1493,53331481927712),(1494,14966071325),(1495,9261373541367915528358),(1496,1148475086497046601),(1497,1842008535035191302),(1498,69218862422772157221511304),(1501,9372026963314640625769),(1502,8855337961076086874140),(1503,9371981927318366920809),(1504,8486403092796035375156),(1505,139102516478048),(1506,16980287575),(1507,8560262142083443753095),(1508,1085487370991116421),(1509,237576),(1510,70124376051729629281689736),(1511,1026930677142986857),(1512,1139527814988177461),(1513,9408852905719624179910),(1515,1080922741421121609),(1516,9408961008055076266199),(1517,9076811516241478590662),(1518,1103503968993730758),(1519,6375858196),(1522,4990042282019735149658621567631559),(1523,1148557007630540963),(1524,139102583685172),(1525,139099495915604),(1527,16980295843),(1528,9076811512392852299977),(1529,3984965150914137202761),(1530,139102583586901),(1531,1013428127551529120),(1532,4564081967666118052877509807964262),(1533,139102583947432),(1534,9335034403677772824780),(1537,1013428127551528980),(1538,1335348),(1539,10134634629),(1540,8707894637619649519780),(1541,9408884439714182652111),(1542,2535581007851001123897026340339718),(1543,262149),(1544,1148557008301646014),(1545,1148550411634647175),(1546,507963),(1547,468430992672292871),(1548,1121524415823773780),(1549,139103254085719),(1550,1044962120633180246),(1551,9408843898519966613556),(1552,123708883886237),(1553,1472735356159115308),(1555,1148557009174143191),(1557,563005483389517861),(1558,959356338948612199),(1559,923327541929648231),(1560,2150170653798176453410861072367660),(1561,495453140528209927),(1562,5704417299),(1563,1085493418573504675),(1564,1035942826683719814),(1565,69827377897575),(1567,1335416),(1568,62128917241929),(1569,794704),(1571,563012081533165641),(1572,7584096329),(1573,1826913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508504,get4 s2508504 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508504 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ed20dfc1bf112d 0x54a2fcc05d058e 0x1fc439f415383ba 0xf9c1f185e50876) (w 0xfbc165809b0e7a 0x11bc38343e38762 0x4bc41e872f0eae 0x17942f3873f04b6)) (q (w 0xf4165809b0e7a 0x1fc439e43e787c6 0xf9c024843b0136 0x11be1d8872907de) (w 0x307c14b80d505f9 0xf9c024846f0e7e 0xfbc16583e3007a 0x10d21f1c3b10e52))) (q (q (w 0x3145c043e788c6 0x2a1c0498278818b 0xf7a082c1051526 0x14042ca43df885e) (w 0x13340d3865a88df 0x27e406b8629107a 0x1c9455b872904b6 0x3d4211873d0e6a)) (q (w 0x211c0bb86148c27 0x1cc4243853311d2 0x17bc39a87250c26 0x1cec04a84230e7a) (w 0x241c2cb4613916a 0x114c41a85510eae 0x8b444085270c26 0x108c39e8819044a)))) (q (q (q (w 0x22ec399833f0d92 0x109420a89750762 0x18d20b0c16101aa 0x184e1888c0f13f2) (w 0x1084397844d07bd 0x44319416182c2 0x58404f8a6087bf 0x58421286c882c3)) (q (w 0x1a020b0c12f0e5e 0x41c405444d8ace 0x5860f681608acf 0x58439f83ed07cd) (w 0x6ea0f6c0f30cda 0x1bde4ba86338bfa 0x1c6e05085fb0d01 0x18de39885290c6d))) (q (q (w 0x30322e2c0b10b89 0x2164053860b1406 0x332053c22b03c2 0x118c1f089290772) (w 0x7c42247f18bca 0x20fe475880b8162 0x1b4a435c8cf01b1 0x235639688cf815a)) (q (w 0x2b43948ba10d55 0x86010829091d7 0x241e3b28bc50e89 0x28e21ddc3bb10bd) (w 0x50c34c485f8bae 0x250e00186fe8d33 0x152e2eb81310a95 0x2f605e80c30d31))))) (q (q (q (q (w 0x1b1a061c2a30939 0x28ec38f49559136 0x1c440ab870e92d3 0x30e2ea80c292d7) (w 0x26363c882310f45 0xecc1e7841d07bd 0x274e142887a935b 0x27b620a84210a29)) (q (w 0x2b0a4f9c10f1501 0x204c6024a25815a 0x13cc4934a37849e 0x1e7a51cc0030dfe) (w 0xb0c3af4a37946e 0x118c1f98c210ad6 0x2b4a527c0030dfe 0x13fc1134a538006))) (q (q (w 0x1bfc08e81170a76 0x1374451411d8006 0x2092113c00309c6 0x16237fc92f0ea2) (w 0x287410240598bca 0xea457b47518406 0x190c32386270d5a 0xf12497c05300aa)) (q (w 0x84c10144498892 0x12d42d2822f143b 0x278c29884e50afa 0x85c03c80f09503) (w 0x34c117816b0426 0x181c54082ed00ae 0xc344f185f10a62 0x1ab433480af09ca)))) (q (q (q (w 0x294392862b0c7e 0x6740e140798166 0x161425d8057130a 0xc441b6855505da) (w 0x311c272873500f2 0x1c94356865f1482 0x1674547862480af 0xcac55d40798bda)) (q (w 0xc45140d39102 0x5ae49389428007 0x87210bcc371285 0x108c5ce430d8b92) (w 0x31606380c486db 0x5ea1b1c363157d 0x13fc484417b876e 0xa0e1f98282876f))) (q (q (w 0x288207bc46901ed 0xe244d8458589c6 0x18fe234875e8c57 0x22f23afc32517f1) (w 0xa140be48a389be 0xb5e2a682d682fb 0x1f22a6c4d5182d 0x21604680850366)) (q (w 0x6ce3bf84dd0f9d 0x764556831712e9 0x13445e08b530d9a 0x196452a865a8d9b) (w 0x81c07780da917b 0x242656e8039006e 0x2943f983d7068e 0x268c26c83a50166)))))) (q (q (q (q (q (w 0x82416d881502ae 0x2cc0528908924f 0x229c3f98815068e 0xb6c49381571466) (w 0x1fac0e48238868f 0x115432a42398dc6 0x249e37d873e9213 0x1fcc094844f1211)) (q (w 0x8c439e87350bde 0xab45d3444f8002 0x28e44938667041a 0x24261a382090952) (w 0x139c34686fb089d 0x55c24683470af6 0x242410484a905b6 0x139e0158064889f))) (q (q (w 0xefc1e089730369 0x104e14c8412836b 0x28044f186911379 0x199a184c3a50612) (w 0x6400a800f04f2 0x29a4391468d92c6 0xd1c0ab84d10d1a 0x207c51c844f0912)) (q (w 0x131c0d781488d23 0x8dc37246fb8b2a 0x10a437d85650e7e 0x14f420985ab0bae) (w 0x55c26883a50d22 0x113c2448347072a 0x17f45cb4237903e 0x207c11b87230d23)))) (q (q (q (w 0x227a11bc347089e 0x106440a86c70412 0x217c0bf444f91fe 0x4b40ff85c303d2) (w 0x2bc4a782390bae 0x20d211cc703013e 0x8e440a43d387a6 0x1c8440f87eb0392)) (q (w 0xd1c0ab84d10462 0x82405a86cc8393 0x113c11b8b5b102a 0x1a74138423982ae) (w 0x12b405980a5040a 0x55c18488a7102a 0x113e38b8719074a 0xd1c2bd82db0472))) (q (q (w 0x8e60e48237091a 0x76422c89031425 0x15ec2468237089e 0x8e40e482db068e) (w 0x14fc0e88a448393 0x225456d87d0846f 0x284c2a884d10462 0x7240ab8b5903b2)) (q (w 0xcec2cd4239868e 0x13440e48b5903b2 0x113e1a3839502ae 0x239c20c8b670781) (w 0x8e61d28239089e 0x7843ff8b370405 0x1b5c08682090e62 0x76411c84d511fe))))) (q (q (q (q (w 0x7240ab8b59068e 0x113e41d898e8473 0x5d408682630321 0x1b945788b728323) (w 0x263c3f5854f0322 0xcec2b481d90b36 0x8c40ec859b1426 0xd1c1ca815709a2)) (q (w 0x2b6a0c8c2390392 0x6bc26341c98aa2 0x24c42f185bb112e 0x55c2688565131e) (w 0x207c51c8347072a 0x64439141af8472 0x6be0d78263903e 0x6bc13185651109))) (q (q (w 0x13441a383950472 0x138c43c41af82ae 0xe141c78b510d1a 0x13442b28691110a) (w 0x53211cc1730c1e 0xe3c1528009005a 0x14fc228812b0b36 0x8e4518877303a2)) (q (w 0x1bba0e8c4d102e2 0x2d8c44b4227844e 0x834535862116d2 0x8e630782270aca) (w 0x2d42131c38506cd 0x188219dc8e709ba 0xef40e88b09146e 0x1b621a3c157035e)))) (q (q (q (w 0x28da1c2c6cf09ba 0x55c0d783bd03a2 0x211405b8384895b 0x47c0968bc10832) (w 0x15ac19d87731462 0xef40e88239068e 0xcee0ab81af1612 0xb42c580090299)) (q (w 0xcec595849f054a 0x12b449a85ab0b6a 0x28c4307822709a2 0x74458482390ee6) (w 0x15b40d78157077a 0x2dc422402d868e 0x128408f812d1782 0x14f42148335070a))) (q (q (w 0x8e45188773005a 0x13441de81d11612 0x1f8a016c1af02ae 0x272a05bc77f09ca) (w 0x25a4578880f10ea 0x536538876b0bd2 0x178c31088e3098d 0xcee00786988473)) (q (w 0x175c09680bd14a1 0x25a40ef81e1101e 0x514102876b0bd2 0x2374265813b028e) (w 0x178c05b814d177a 0x25a43b58a710912 0x8c43078227005a 0x55c26883a50bd2))))))) (q (q (q (q (q (q (w 0x244405b402d835e 0x55c5dd81570462 0xb440e8766816f 0x2f61d281af02ae) (w 0x1e020a2c2b5114d 0xb41d28145103a 0x19bc1eb4145835e 0xc242f7843f0252)) (q (w 0x15ec1d287770f02 0x1234254802d016e 0x2de0d78145017a 0xe941eb82dd077d) (w 0x2de05b80bd82ae 0x8c405b802d1651 0x1dd422c83d2816f 0x2dc5df81b3017a))) (q (q (w 0x8c41d281af005a 0x62c436402d82ae 0x220205bc2290d5e 0xa643af40bd95be) (w 0x12a4141829f15b2 0x4403441298af6 0x85450e40118016 0x12242768830828b)) (q (w 0x118c02441478bce 0x2f143c4414d8bca 0xd0c41a41af8462 0x14bc4b841b3868a) (w 0x181c3018145031a 0x1b445e286e283bf 0xa0e5f58720844f 0xa7e0d181ab0975)))) (q (q (q (w 0x2f7215ac0f70979 0x16ec57e42dd97ca 0xbec19a89ea8613 0xd1e08386c0868b) (w 0xe16463802d0fcd 0x36c45382e30955 0x148c0ab83a50512 0x2943f98443087a)) (q (w 0x1d943ec80d70166 0x1f9c1c287b5074a 0x83c1c287b501fa 0xea414342e38e42) (w 0xe161e283c1074e 0x80a1d2c4d51321 0x27ec57643d384b6 0xb0221ec487056e))) (q (q (w 0xcf42a742c19482 0x31455b4197832e 0x18d2062c72907c6 0x27e406d81e700aa) (w 0x79e392824f0406 0x664246815d0a21 0x181c301821f1366 0x25d42a280710b36)) (q (w 0x18842f685fd0ad6 0xc440f389950c3e 0x17a439287350882 0x6040ee82db10ee) (w 0x1aac37487390fbe 0x1794443837106ee 0xd0c0b0873f1896 0x7b423c836908ea))))) (q (q (q (q (w 0x1a6c37f89b280e3 0xbc252415d8cb2 0x2adc14d84851746 0x1cc415e85d5018a) (w 0x19e40ae88a50afa 0x634293832b0d02 0x1c9439a86070c06 0x1ca404a816107a2)) (q (w 0x16845418078818b 0x1ccc1568441018a 0xfbc343898107c2 0x11e41a180710e52) (w 0x2541d88c4b08ea 0x7b40b0873f0bca 0x312c2bb407190ee 0x1ba423c83750e72))) (q (q (w 0x6a40f681610e7e 0x1cf404d8729077a 0xca4176407180e2 0x1a5434b86550bf6) (w 0xb5448240798ac6 0xaec0d0409592ea 0x182c2ce85f10a5e 0x278c49f40c58c0e)) (q (w 0x16c416e41a98a52 0xe1c0bd809483cf 0x196a04ac4110722 0x2c066417b8d5a) (w 0xec408289c483db 0xaee28489f6820b 0x1704365802b10c5 0x110c1b5847685ab)))) (q (q (q (w 0xc4429b89e285bb 0x175451e42ed8d26 0xcf6028862c8653 0x184a1bbc5fb01b5) (w 0x25045d5886112a2 0xf8e29f846e8723 0xab43a58bdb0e59 0x9c66078270887f)) (q (w 0xcae239832b0c05 0x3f43fe83ad04e1 0x3f41c84271888e 0x110e202872a8723) (w 0x86c4bc83a706a5 0x1b2444f83c11342 0x6d21a9cc470e4a 0x6d64f186030b3e))) (q (q (w 0x1cd404d83910e51 0x1cb4038872b0e4a 0x12e2237c72f1716 0x81439985a70592) (w 0x141406d803515d6 0x15f42bf873114fa 0x18c1b487250a52 0x28ac35588870e52)) (q (w 0x35c05280b30e0e 0x1cd426284790686 0x1cac237873d05a2 0x2e2c396872f00e2) (w 0x6a417b8648894b 0x6d42ce84df12de 0x2cc25286030c16 0x11e4443834301ae)))))) (q (q (q (q (q (w 0x1314392873505a2 0x1c4395846f0e7a 0x1cec3978b8b0e5a 0x6a639780fd116a) (w 0xdf406d80511481 0x35c22083910622 0x19b416884790686 0x11bc395873d0352)) (q (w 0x1cbc392873500e2 0x1c62628b8b0e5a 0x6a60ec84f5131d 0xbba0dac8550e59) (w 0x165c1b4839b1642 0x1cc44548bf30a4e 0x26ba237c72900e2 0x1ccc45a873b1782))) (q (q (w 0x57421e8888894b 0x22a45f983a113fe 0x27ec2bd87250e6a 0x1ccc39884870e52) (w 0x110c45a873b1782 0x1ba428f8181112a 0x1804038873f08c6 0x1ba428f81d51666)) (q (w 0x576038873f08c6 0xac439588a90891 0x121c4fd8825087e 0x30cc03887350e62) (w 0x1ca445a873b1782 0x2fc4475443d8e66 0x43c20280d70d92 0xf9c1d880f3021a)))) (q (q (q (w 0x1cfc03885e507da 0x1d407480f0887f 0x72c15682630c12 0x93c29380f514c2) (w 0x186c31085970bda 0x15ac23286c90faa 0x1ba406a8405084a 0x1cb45f4873d00e2)) (q (w 0x1c1a074c73f087e 0x1e7c0ea84a51426 0x10142b584650c42 0x10fc39680e90bc6) (w 0x3a639f80710dd2 0x1544398884f0689 0xfcc509850b046e 0x1cec395802d0e5a))) (q (q (w 0x3540ec8071116a 0x574280843c8887 0x15442b58b230e7a 0x1ccc22180d50bca) (w 0x118c374851f041a 0x22d439d802d0e5a 0x1c439587070e7e 0xf8c237415d81d2)) (q (w 0x76428f844302ba 0x1cb4231820d0e66 0x1ba445a873b005a 0x3a439587070e7e) (w 0x2daa0aec0d500e2 0x147c26881d1046e 0xb43968463041a 0x1ba445a873b0e56))))) (q (q (q (q (w 0x3a4383815d00e2 0x5840da40e98e7e 0x6d61c7831682bb 0x20f42a88acf1101) (w 0x26c39e825b073a 0x158204dc0d501d2 0xefc14082870282 0x69c2d3845b08a6)) (q (w 0x252410186170c2a 0x1cd412d880d0c52 0x1ca4074857b0e4a 0xe1204dc72b0136) (w 0x57404d41d1964a 0x311c45e409b81d2 0x894116845b08a6 0x1cd439488190fde))) (q (q (w 0x17bc04d87390e4a 0x14bc57f40e984b6 0x18d432d831104ae 0x21a40508811094e) (w 0x3cc06b80db181e 0x1b2424189790436 0x1014212833f08ca 0x1cac392873501aa)) (q (w 0x1cf4038872d005a 0x1cec04d873917d2 0x13bc11c40d5916a 0x22942dd87310e0e) (w 0x178c2b789370c36 0xfe4202847b094a 0x1cb4038802d0e56 0x1cf404d873901aa)))) (q (q (q (w 0x35645a873b17d2 0x35c364810f11d5 0x1ca403880f30216 0x35606a873e8217) (w 0x16b4095879f0c3d 0x118c374849d0942 0x1cfc06a85e500e2 0xab406689de8257)) (q (w 0xa9417489750016 0x149c095827f065e 0x8e460585510b02 0x1c1c244840909de) (w 0x118c085843507da 0x1cec40787390e7e 0x18ac394809b116a 0x4ae1b4807101aa))) (q (q (w 0x161c0c2892f0249 0x228c48b80b305de 0x1cc431b88a90a52 0x10d41f6872b0256) (w 0x1ca41b487250216 0x18ac407873f08c6 0x26c39c807101aa 0x252059c8b50e76)) (q (w 0x3542f28071072e 0xdfc37b40958e7e 0x1aac48587290712 0x17940388463012a) (w 0x1cfc04d80b301aa 0xfcc4858728812b 0x25606a8071012a 0x1aac20883870c65)))))))) (q (q (q (q (q (q (q (w 0x118c04d80b3012a 0x1cfc06a85e500e2 0x2ce18e8632812b 0xd4c06c82df0789) (w 0x42e04d8739113e 0x1124052852100ad 0x99439a8053070a 0x22d439d809b0e72)) (q (w 0x1ab4334822e814b 0x15a095c725056e 0x26c39c88030282 0x36409588b50e76) (w 0x10a44ba833f014a 0x514298810b01ce 0x1ca462386070c06 0x1ccc1f683f30e56))) (q (q (w 0x1cec39c8b53126e 0x118c2f280b3116a 0x26c39f807101aa 0x296087848280af) (w 0x1cfc06a846300ae 0x292085c09500e2 0x25403880d508c6 0x13bc4da40958e7e)) (q (w 0x8e426786211012 0x12242f2856f059e 0x2944578986814b 0x2541f6872b11c2) (w 0x17940388463126e 0x26c39c873f01aa 0x29402b40958216 0x1064086897507ce)))) (q (q (q (w 0x24dc45287310852 0x1c406a85e508c6 0x15e04d87390e7e 0x15c364889f05fd) (w 0x254355843f0e56 0x3d41d1405781aa 0x10ac36480d5087e 0x15e03880570e7a)) (q (w 0x58439580e7121d 0x25639e805717d2 0x254364842b00e1 0x236c39840958e7a) (w 0x15c04d873909de 0x354499873081ab 0x26c39c870711b6 0x15c2f38551012a))) (q (q (w 0x15c488809481ab 0x15a06ac0d50e5a 0x35404a810b8eb6 0x15c04a809b1386) (w 0x15c48f872c812b 0x17ec0a2865681ab 0x114c0ef412b9292 0x584164872b01d2)) (q (w 0x1c9439a87ef01aa 0x15c2ac85ef012a 0x15c12d809b0e72 0xb3c59140d58216) (w 0x1cf45f48071012a 0x96c30a407181aa 0x25415684b50b3a 0x2d4c02b87570e66))))) (q (q (q (q (w 0x22d439d809b00e2 0x1161af804480af 0x2e42038c25111d9 0x199c6098995124a) (w 0x52204ac5651076 0x178c2b2848909d2 0x91c46788588137 0x242c3b740d5843e)) (q (w 0x42e104805681d3 0x18c20a4c3951085 0x9c0928643182a 0x121c24b84950306) (w 0x354120805682bb 0x15c46a885881ab 0x87c3798233046a 0x117c23289b682c3))) (q (q (w 0x8f40e9826a8307 0x178c2fe861e83a7 0x211c52a89b28413 0x8ce3f78615069a) (w 0x2c0211bc46912a5 0x83c38e423984ae 0x1e9417187928483 0x9961058056848f)) (q (w 0x10645b88a1913b5 0x16bc4f342878852 0x13dc4f28acb0592 0xb7e2f083ff041e) (w 0x166a17fc4670165 0x7741cc826b12ce 0x83c46c8710862f 0x2ea2197c20f0e1e)))) (q (q (q (w 0x83c1978507158e 0x83c38882650482 0xd4e466870e869b 0x141c107834d10de) (w 0x1ef21a6c24104ca 0xd34386426984d2 0x21bc388434d841e 0x1043a0435f8e1e)) (q (w 0xe1e1ca87af1436 0x1c8a1cbc5cb15f1 0xd1452483871052 0xd162838395072e) (w 0x29241a284630e45 0x83c47a820f0e26 0xaec38643459166 0x17343b8878107f6))) (q (q (w 0xaee120834d068a 0x141c1078ac70e45 0x9041a683450576 0xd163a182648577) (w 0xafc5fa42bb8576 0x10c452b86c6857f 0xafe07982bf0e1e 0xd3638888d90e1d)) (q (w 0xd4c389810d12a9 0xafc0f087210e1e 0x1c4215dc2bb1166 0x2b1c39182bf90aa) (w 0x22cc15d850710de 0x166c53285928577 0x99410782ba86a7 0x1f92120c2410577)))))) (q (q (q (q (q (w 0x67c0d643878e86 0x9640d2855f027e 0x2f14118878e833f 0x6b6601851c834b) (w 0x1e840d68b450f61 0x2a9a0d6caa1034a 0x9661f783b112ba 0x257447b8aa70dbd)) (q (w 0xe5e3f183ef0762 0x9fc2498c090f7d 0x22e408f8527078a 0xa1a1cec7e3108a) (w 0xe72143c3f3021a 0xe5c1cec78f016a 0x1b7a1cbc1ad03c2 0xe8e3c788f9084a))) (q (q (w 0x64630787b10322 0x167c1d5832b04e1 0x88c4bb427187aa 0x64422382708657) (w 0x6b43f183970f42 0x1dec3e5871d070e 0x64612087e10fa6 0x2c432284471709)) (q (w 0x8140d185250146 0x12a43ae881303c2 0x1c7412c839c835b 0x1f8c0f088f70dbe) (w 0x6b60d687a10ef6 0x6440d68aa11689 0x1e84231878c835b 0x12a40f888d3161a)))) (q (q (q (w 0xa1c55186de84b3 0x1e8401683a2850f 0x1ec412c87e3050e 0x1dec12087e1035a) (w 0x68c59c41918322 0x6b61028203028a 0x18920c8c191070d 0x124c3384259975e)) (q (w 0x211445c83c5004e 0x8140d18650850f 0x15a1cbc1e11026 0xbea1cec19116ae) (w 0x40c4ea42c7858e 0xb0c23083668747 0xefe11586ae86cf 0x120a1eac1d505e9))) (q (q (w 0xb436843e3881a 0x13cc60e43e78da6 0x1e6c016878887f7 0x102629383be880b) (w 0x7ea208c7d700ad 0x7ee11486af0316 0x1e6a21ac0290635 0x306c3cb41af835e)) (q (w 0x265c1968020887b 0xcb434740219312 0x7dc0518110865b 0x82622f82088223) (w 0x18fa21fc5290ae9 0x21c2221c56f059e 0x4e407544498a52 0x15942dd8af48273))))) (q (q (q (q (w 0x2a2a1edc3db08df 0x6542a7447b8b92 0x7ac06081fe894b 0x12b60668a848957) (w 0xc0a25ac5291549 0x12e618084c9171a 0x29b225dc00b180d 0x16bc54544bd8ade)) (q (w 0xfe27b83f7007e 0x14a44cd8c2b0891 0x1316490892a8893 0x287a263c11f10d9) (w 0x132e5058467153a 0x133e38682850e1d 0xc0226fcb3b13d1 0x2e92166c2cd1242))) (q (q (w 0x11c25c44e3801e 0x5419d4047807a 0x10a457d84190677 0xcee00c833a8973) (w 0x219a277c90b0d51 0x138a279c56f08d2 0x2d7419d44e3802a 0x7c4469888a8a43)) (q (w 0x83c5fd452384ca 0x148c1f8889c8a63 0x83c3898265119a 0xcea291c52307ea) (w 0x110c29bc41b085a 0x18bc30c870c8887 0x83c186871d0886 0x1c442e48523151a)))) (q (q (q (w 0x9940f888d3041e 0x306423d4443913a 0x83c5e1447b8a46 0x1482221c44308f6) (w 0x2fec08a84f30996 0x177c5b285f709f2 0xef4291830d1286 0x27cc435430d8886)) (q (w 0xd161a2862e8887 0x17242918a8d061a 0x11ee26289e6861b 0x177c10789e513cd) (w 0xb2419744cb89ee 0x99454685cd0996 0x148619782648997 0x282c291c7430c5d))) (q (q (w 0x158e1328ae10a7f 0x2334132853f13f9 0xf844f583550ac6 0x9942ef85210592) (w 0x132c2e08a9109ee 0x17bc47d826486ab 0xd5644783548997 0x18ba29fc30d118d)) (q (w 0x1484563842f0996 0x14fc107835509ee 0xcea01fc20f007e 0xd3413243558712) (w 0xfc107888f05be 0x9042bd84b8807f 0xff419742df85b6 0xfe132803f07ee))))))) (q (q (q (q (q (q (w 0x78418688f7118d 0xa8c3fb432f84ca 0x239441784150842 0x250c01f85df17b6) (w 0xec445d85cd043a 0x24256885c87ef 0xec41f885df0016 0x83c10e871c895b)) (q (w 0x1c32265c5cd07e2 0xfc082843b142a 0x13de4a183f10b9a 0x132c27b84ad0d8d) (w 0x17341f8820f043a 0x8741f88a90843b 0x874468889c843b 0xfc459421d865e))) (q (q (w 0x10a42218514895b 0x99405a803f0832 0x83c38986c707ea 0x132e212889c8887) (w 0x1b441fb84630a45 0x110c5c483f50996 0x222c197821d04ca 0xcbe2e2864c843b)) (q (w 0x406d80d700a6 0x994254805383c2 0x20aa01fc03f1166 0xa521fbc4eb0bbe) (w 0x3f401f42958ca6 0x132e42a821c8887 0x13e441588d90f0d 0x9942ef87150f52)))) (q (q (q (w 0x1c4a275c443043a 0x2364107870f07ee 0x110c275821d04ca 0x1d84415870e87ef) (w 0xfdc10e82650bbe 0x3f438944eb841e 0xfc10784eb09ef 0x109421f870e89d7)) (q (w 0xfde1fb84eb09f2 0xfc1fb80f50d8d 0x13e427b84eb09f2 0x231c256803f09d6) (w 0x13e438e403f861a 0x1812186c03f09e2 0x18ba0fac22903ea 0x2c0c1ed43f78996))) (q (q (w 0x1e3a1edc3f704ca 0xf6c3d8882b11b2 0x8742ef830d0886 0x188201fc265007e) (w 0xfd42ee861f08d6 0x273c0f3421d88c6 0x118c0f3c5ad17ba 0xf6e2d48824861b)) (q (w 0x10ec23187ef0e45 0x1c8412783890906 0x1c341f98bf71692 0x179405943f784ce) (w 0x110c40387228887 0x2b641ca87170e3a 0xfdc28a83e308ba 0xfcc5fb8b490e42))))) (q (q (q (q (w 0xf8e3868267049e 0x120c07d839b0d51 0x87402b82670fda 0x234438983f50416) (w 0x2a4c0f643f78a0e 0x17341f88a87020a 0x13f437383f70e1e 0x2e4c3ed41058a0e)) (q (w 0x118c23384690e26 0x141c27e83b107e2 0x246438841ed8b9a 0x1c5c2bd82bb03da) (w 0xd7a0f6c43b007e 0x2f621afc3d111a2 0x177401f83f5061a 0x7b4468870e861b))) (q (q (w 0x7b6231871306be 0xb6c186835f0e25 0x1c3a1afc57b0576 0xfde38882b3114e) (w 0xaec01f8b950e2d 0x11ae38987110af6 0xfdc21188f70e41 0xaec01f871703c2)) (q (w 0x996132846b0af6 0x994363842507ed 0xaec01f871708d6 0x4141af42658af6) (w 0xe42082c26503da 0xd120f6c7190e12 0xec45f84105820a 0x117c05942658bc2)))) (q (q (q (w 0x1b1a059c03f0bba 0x15c55182bb884a 0x3dc25c43458416 0x2a8c13386c70906) (w 0xfd4231830d043a 0x1c5c105805707ee 0x1c341a28105007e 0xc361a2834c843b)) (q (w 0x257444d82df0d8d 0x118c1f18ad10b7a 0x82c02b81e1061a 0x1c3c10e82db07fe) (w 0xad44a6421d868a 0x2fec1fa851d08c6 0x41401f821d0e42 0x82c02b8245068a))) (q (q (w 0xfc46208710843b 0x1c4c38783fd0e1a 0x916082871d043a 0x91410e88cd0e25) (w 0x13da122c20b00ae 0x234438942b5843a 0x140c46442df843a 0x1c7430185290e2a)) (q (w 0x177438785cd0bd6 0x155c32e89dc861b 0xc342ce85f1068b 0x1c6438482290446) (w 0x41438e821d0e26 0x15c2ee85eb09a2 0x1c3c2e682450416 0xc3601f871705be)))))) (q (q (q (q (q (w 0x17c42f98ab30689 0x1c5c38c87090b3a 0x1c7410e8713007e 0x17742f584d1020a) (w 0x1734105805703c2 0x181c12282df0e1e 0x87438980fd061a 0x1c8c4e48712861b)) (q (w 0xad610e830d056a 0xc36391855312b5 0x10b420d851512ba 0x143c16f870f0762) (w 0x41438e803f0e2e 0x17842f5821d0e26 0xad439085c9048a 0x9bc29b870e848b))) (q (q (w 0x1c8408286e705be 0x1c5c1868245056a 0x1c4c082871d007e 0x2f445fd4105843a) (w 0x1c841058057020a 0x41610e8713056a 0x11a4400835d10cd 0xec45bb820b8bca)) (q (w 0x15a10ecbc50e22 0x16b42ec861f1606 0xad647c8720848b 0x171c09884c10915) (w 0x8f406681eb0956 0x103c30d861f0f3e 0xad402b8a3f1356 0x39c23886e7048a)))) (q (q (q (w 0xf941f08049043a 0x1c8c5d683b10bca 0x9165148710847b 0xe8c387423d847a) (w 0x2d7c06b423d847a 0x35c38d80da856b 0x235c23c83430882 0xfbc38681031756)) (q (w 0x8f41d1870f048a 0x160a11ec7190e12 0x121c2a8855702ba 0x1c74127871510ce) (w 0x9bc2348717146a 0x145427980f91686 0x264c20f85270866 0x1c7c373871903e2))) (q (q (w 0x10c45fd85e5020a 0x14545818b4282bb 0x2fec2f28433083e 0x576218815d00ae) (w 0x112c1be833d0d01 0x11e41c8894112a2 0x21f2122c0fd08ea 0xb7e30d85970bda)) (q (w 0x112c1b582b106a1 0x298c32b82ed00ee 0x15c422831f0172 0x144408f848d0262) (w 0x30cc2cd81990e1e 0xc9c2a28073085e 0x159428a87171462 0x276416f85510ad6))))) (q (q (q (q (w 0x1c8438c87090e1a 0x60438e85e50e3e 0xaf44558c2280ef 0x4fc621834104e6) (w 0x2434412828f0282 0x2d6408f8487132e 0xedc0cc870f0e2a 0xc9c2a28073085e)) (q (w 0x1c642a8856b0a2a 0x41438f815d0e42 0xb6c0ea82430302 0x276416f40738e2e) (w 0x188c03985e50e42 0xf44082815d00ee 0x1b9c28f81d50486 0x303c12240738e3a))) (q (q (w 0x1de07e80db05a2 0x1c24039841d0e1e 0x1b1c0ae87210e32 0x4240ee8aaa80e7) (w 0x1dc217870e8173 0x1cc23484670a2a 0x57439087190e12 0xcc57240738d8e)) (q (w 0x2144a08951181e 0x1c3c193831301fa 0x1aa4084806f085e 0x1c241b4837b06de) (w 0x8f436380730e32 0x36a042cc430e46 0x216042804f01fa 0x87c11f87ff00ad)))) (q (q (q (w 0xd42d082048263 0x2504515863903be 0x303c06d88cd12a2 0xec44ac419981fa) (w 0x1c341e581990e1e 0xcfc37387190e12 0x11a407e88870a2a 0x1c8403985e50a2a)) (q (w 0x6620eac6c702ba 0x1c3c23a84790686 0x1c2407e8c49083a 0x57439080730e32) (w 0x8f404281d50d8e 0x260c0af40738e46 0x1cc5628710810b 0x16b42de83ce80e7))) (q (q (w 0x15405880d882bb 0x95c09f820680ab 0x84438b81f10cc6 0x5140c68715014a) (w 0x24dc3038603114a 0xb439087110bca 0x1094387842b0972 0x39c2bd87230e32)) (q (w 0x41438f80730e26 0x29423284b8814b 0x1cc389857b0e46 0x57e485870c814b) (w 0x87c2a580d104d5 0x24e402b82490e2a 0x1c3442b8b5f066a 0x17b42fe870f0872))))))))) (q (q (q (q (q (q (q (q (w 0x1c841f683f30b76 0x304424186210c3e 0x1c4c37384630bca 0x294363872300e6) (w 0x1c5424287c881a3 0x1c5c28985290342 0x1c3451d84bd0b06 0x10844f683c70792)) (q (w 0x1c3c2bd848307f2 0x1c7c01682830c02 0x68623289ec8333 0x1c4c016870f0e46) (w 0x756082871f00e6 0x1c5c0e0888d0189 0x86c4bc84bd0332 0x27b42a8870d1476))) (q (q (w 0x754241862107f2 0x1b1c2bd87230e12 0xb4141870f014a 0x1cc38980d10e22) (w 0x120a062c1050e3e 0x29cc38840d18342 0x1c4c391843b08c6 0x2834095419980e6)) (q (w 0x36c0e5860705c2 0x28ec39080f5101a 0xfe421187110e1a 0x1c240cc848307da) (w 0x15ec03987130e32 0x60412780a50d8e 0x1c8c06286e70f3e 0x2982062c1050e3e)))) (q (q (q (w 0x1b1c062870f16be 0x298436340c5814a 0x4ae0528b5f014a 0x196a0cccbb10e2d) (w 0x7940ce8035099a 0x80c06b80db040e 0x93c3cf818101ea 0x67637387190e12)) (q (w 0x1c4c0ce8aa913d9 0xda405286c700e6 0x1c8c095870f018a 0xdfc20a8514833b) (w 0x1c3c0ce89690712 0x1c4c2bd80c50256 0x1204062c10500e6 0x139a0cec0730e26))) (q (q (w 0x6862448305059a 0x28d414d8b7b0bc6 0x2dea0e0c4d1144e 0x27b20d0c29b0342) (w 0x77e17d81d5858a 0xa7403289c70989 0x68438a81df04fe 0x314087819d0bc6)) (q (w 0x41438f80730e26 0x4ac387821d0e42 0x75418141a18e46 0x674095870f0342) (w 0x246a0d0c0730e26 0x129c1168647024a 0x28405580510892 0x14a455180d701b6))))) (q (q (q (q (w 0x1c240d084ed0e2a 0x1aa407980a50d8e 0x1c3c0e0821d0e42 0x314087819d0256) (w 0x1c8c2bd80730e26 0x2022055c1050e3e 0x145417e847d06ba 0x108420a829b14ea)) (q (w 0x8411681248343 0x191c0d087150892 0x14431a84a70ce6 0x303c04f80a1009e) (w 0x1c2455180d71796 0xb6c38786a901e6 0x1c7c0e080ab0e2e 0x294363857b020a))) (q (q (w 0x1cc38980c5021e 0x1c3c10e8721033a 0x1c32010c7230256 0x29436380211742) (w 0x1c4c062810f0d52 0xfe40af402180e6 0x1aa4095870f0042 0x1cc38980c5021e)) (q (w 0x26c0db80948043 0x1465188b690e6e 0x3940758bcb0d8d 0x1b9c3cf825f032a) (w 0x25453789ec812b 0x4401d80690052 0x65c0468089009e 0x1594227815309d2)))) (q (q (q (w 0x43c1cd8bc50d22 0x1c7438684ef03ba 0x1c4437387230042 0x664039871307da) (w 0x1b9c1f6871100a2 0x1cc38981050e3e 0x1c34010871d0e46 0xe6c08780d08023)) (q (w 0x1c7439180730e26 0x1c3400884ef0042 0x1460e982108023 0x1a609f814102f5) (w 0x4ec38a87370e2d 0x7941e0887300d2 0x93c10182070b4e 0x57c354810f00a2))) (q (q (w 0x60438687190e12 0x1c4423186e70a3e 0x41438f870f005a 0x44010871d0e46) (w 0x342008c0730e26 0x2a6c388405187f2 0xe54028870f005a 0x43407982b480a3)) (q (w 0x8438e801100a2 0x1c4c082871f0e46 0x99c537406980e6 0x144034870f13da) (w 0x1c4c010871d0022 0x41438f872300e6 0x28ba010c2bf0023 0x96c2418b490876)))))) (q (q (q (q (q (w 0x44010839507e6 0xad44f6870e80a3 0x14602880f3021a 0xd9c06f807501e1) (w 0x15442af85330a6a 0x1c5c390883d1102 0x2ec34384230e2a 0x1c6438482b50e1e)) (q (w 0xcfc008839504b6 0x43436380f308c2 0x841f980511226 0x8409787128043) (w 0x124c1e240218022 0x1a6097801080a3 0x156c2ac85f50179 0x1c2456d845910d2))) (q (q (w 0x1ce00880210e3a 0x4438e88db0e29 0x5445d183e880eb 0xa6c55b89ed084a) (w 0xfe4010867d00ea 0x1b1a03ac0690e26 0x2784212805711f2 0x1d6034871300ea)) (q (w 0x1c7400888070e2d 0x145401e89a4812b 0x2b6445d883310a6 0x44165825b012a) (w 0x1a438983f90042 0x1c4203ac0750762 0x1c82039c07500e6 0x1c4a039c0730846)))) (q (q (q (w 0x1ce039807580d2 0x16942d184911195 0x1d0c0084095816a 0x20c0208c388137) (w 0x116022806d11e2 0x28638b803f0e3d 0x1872052c0c700ad 0xc62055c56d0362)) (q (w 0x3161d08a0f1486 0x31e18e846707b9 0x1842068c1eb00ad 0x7ba06fc2b309ba) (w 0x7fc02b40e583e2 0x32e0f880ca81d7 0x15a078c7fb00ad 0x174c02b40c18182))) (q (q (w 0x54e2ec80568257 0x15a0afc5d700ad 0x7a402b417b9036 0x4b60968056832b) (w 0x15a09ac1f10269 0x8ec02b4197849a 0x67641080568333 0x1b2a0d0c24b00ad)) (q (w 0x278402b41b183e2 0x3260648056836f 0x227a0e0c1f112f9 0x4cc02b41d383e2) (w 0x7560f888d28267 0x15a0efc1f11745 0x7c4327415182a2 0x7a60f889ac83cb))))) (q (q (q (q (w 0xb520f5c1f107bd 0x12ac02b41ef83e2 0x7c60f885da83ff 0x1e0a02bcbcd00ad) (w 0x742108c3e71532 0x43410840af815e 0x121c2a982bc8423 0x75c58e86b28437)) (q (w 0x2d410f8a8304d6 0x1e0c10881e10ffe 0x42a108c7110216 0x204c085421d9606) (w 0x2e3c3cd423b8e22 0x6d40d4879904a2 0x1e7452f8183071e 0x66c0f081d90e92))) (q (q (w 0x13d419482688307 0x94c2938a050f36 0x60c3d380b70d5e 0x28c0b0819b0476) (w 0x1e9408f8023119e 0x87c06a886d10b2 0x1bcc3ce821d04d6 0x1e840ec82110e92)) (q (w 0x2de388810b03c2 0x3cc08688cf01ad 0x2de388810b016e 0x35620e842f0675) (w 0x60e46384230a61 0x304428e826717ed 0x60e01f88c70306 0x6d6613856f1669)))) (q (q (q (w 0x102c17e826f0555 0xc4c23187f10012 0xfcc28e835d06fe 0x26340da8c271286) (w 0x60e0c187e70846 0x16e02d805f0ec5 0x109437088f9168d 0x13434c405f8306)) (q (w 0x38c14e82f9013a 0x17fc0ae835d06ca 0x2b4431085bd0b7e 0xfc2b982670296) (w 0x120c2ee882b041e 0x119421283f906fe 0x13621080b30676 0x2762ff81950b8d))) (q (q (w 0xcec13280cf0099 0x13602f84210166 0x12d202fc37f06a9 0x14a44f188470516) (w 0x33e1f989c08167 0x292c02f8ad90885 0x26e2071c4630906 0x484523414b8bca)) (q (w 0x4fc00f81128307 0x6560f0820503f2 0x6d61d883ef12b9 0x86a10ec4d30fcd) (w 0x145c29586550cee 0x86e22d8453074a 0x1fa20dcc1b90fd5 0x145c1cb423b8e86))))))) (q (q (q (q (q (q (w 0x48c42c83a50446 0x8f60f081f90242 0x8f405687430dc9 0x8fe3a187ea847b) (w 0x1d0c3e2423d847a 0x8f611d8001047a 0x1294122c1d9137d 0x8f42dc874702f6)) (q (w 0xec45ee83cf04fe 0xf2c13281b508c2 0x2adc1f98425011e 0x105400c83e90126) (w 0x1cc2118421002e 0x7fc08f899682f7 0x26ec3e7423d84fe 0x20f40c9897e8493))) (q (q (w 0x7fc085813712ae 0x1f4412d88130492 0x2c211817b0f9e 0x2adc45d837f036a) (w 0x5c1e5846117ba 0x641f4809307e6 0x2e1d88421082a 0x1f443dc88db0f95)) (q (w 0x12d40c841378f9e 0x181c10f827f047a 0x30ec3df417b8bde 0x86c425417b82f6) (w 0x1f0c0c8c7e304b6 0x5ee13f800102f6 0x6e63e281b90fc9 0x5ee424827f02f6)))) (q (q (q (w 0x5ec3e0821d0fc1 0xf3c13f800b026e 0x22ec0498bdd156e 0x9940da83e908c2) (w 0xf4400b80190796 0x108c1d883f305b6 0x192005c421082a 0x1414205802900b6)) (q (w 0xa6c53a828d05fa 0x1fa43f388db0f82 0x2f740da83b10fc2 0xbf4205843480b7) (w 0xec414d8a7502f7 0x5ee1e6817a83ff 0xe7210dc75b0f85 0x86c0c883a50a52))) (q (q (w 0xf4402d88490372 0x7fc00081b505b6 0x2f741e7827f1286 0xd9c2a881370762) (w 0xf3c14e86990086 0x2f742da81ff02f6 0xfa423088bb17e2 0x17c1e58265036a)) (q (w 0xec41f989430676 0x2c21084150846 0x1c8c3ad872080b7 0x108c066803d0e8e) (w 0xfa402d81b50016 0x33209bc3f30586 0x4dc2a882630086 0xb0c23083e90016))))) (q (q (q (q (w 0x142c4f6413780b6 0x3c13c827705f6 0xe5409b80150dd6 0x1054210800b00b6) (w 0x119c30d400b87e6 0xb8a02dc5e50bfa 0x251c14341378462 0x90c09c417b9172)) (q (w 0x13fc24e413982ea 0x12820bac2990a7a 0xc120c8c505025a 0x209a0dcc4ff1792) (w 0x1aca0d3c1a70356 0x252c46781090ace 0x6ac0b0826a8357 0x1e5c08581e11506))) (q (q (w 0x1e840ec876f016e 0x265c051832c8357 0x13544658497108a 0x1aa0ffc1e1090e) (w 0xd2c040807f0202 0x71415e8307140e 0x18d432f863d0cf6 0x1a7c04784a70c5a)) (q (w 0x184031805d0d66 0x4840918165009e 0x142c08581ff023e 0x4fc0a081ab05b6) (w 0x121c48688250276 0x15440ec874909aa 0x1e842b2879b0ada 0xedc20e89b680d7)))) (q (q (q (w 0x1e5c03b80e90f06 0x1b4c084810d0d66 0x9ac48e87a511ee 0x1d243ce8a8302c2) (w 0x1e6408581e10f42 0x7642b5856d00d6 0xda4558406b8f42 0x142c23685990d66)) (q (w 0x2061b4847e80ff 0x3a6310843b0b32 0x36a040c43b0101 0x165c29383a505ca) (w 0x10ec23b87a10102 0x14043cc40818c42 0x13d43cd80fd0102 0x10ec03f876f01d2))) (q (q (w 0x42c0f08a830c42 0x76403580b70f2e 0x1e8a035c7110f42 0x10da035c06b1116) (w 0x2b5423c407f8662 0x14ec06140818e26 0x1a9205bc43716de 0x289436040c39626)) (q (w 0x1b5451286b481d3 0x13c47c80e88203 0x2dc20d81010186 0xcc41ca83990702) (w 0xc0417d804f06d2 0x29d2061c4ff0536 0x47c21b83b3160a 0xd8416c8b7b0826)))))) (q (q (q (q (q (w 0x30c2ea83d1178a 0xc5c35240e988e2 0x1b9400280f3020e 0x1b8c479821f025e) (w 0x13fc14d821713ae 0x40655b809f0176 0x13fc216841b016d 0x40c00240bb8176)) (q (w 0x2adc04f8101000b 0x1b4a080c4ff0536 0x3a408088cf000a 0x10f2002c4ff0536) (w 0x47c04b40e98846 0xd8416c8b7b0203 0x3a406187b50daa 0xd742cc40e9800a))) (q (q (w 0x32c09a801902b2 0x127453a802b0326 0x17542da85b71656 0x10541ca84ff0536) (w 0x192065c70b0842 0x7bc0878a750052 0xa6c50d81490906 0x43e385839509fe)) (q (w 0x299c015801904f1 0x43c10b848916f6 0x1c2c20a84210196 0x29d2015c0c301d2) (w 0xa6c030802903de 0x1edc204849c8053 0x17544c088170b6a 0x18600583b10536)))) (q (q (q (w 0x103421b81011629 0x13fc01481df00c2 0x1b5405d87b5156e 0x30e002802b0016) (w 0x18655b809300c1 0x162402d83bf0f6d 0xc8401784a10a4e 0xc1403f840d00c2)) (q (w 0x2ec3da86d50186 0x140158ab70016 0x1627f829b042e 0x10da015c8f90fcd) (w 0x170402e81750e16 0x7a453a866503e2 0x1754002800903d6 0x17e2002c4ff0536))) (q (q (w 0x138c0d8827b0702 0x13fc14d8217076a 0x541c082c68013 0xe640ad8064805f) (w 0x9f418082fb10c6 0x2453a80bf04f2 0x10bc20e802f042e 0x2614d84ff000a)) (q (w 0x107400480290371 0x1627f829b000a 0x138c01781330635 0x10bc53a841d0b82) (w 0x54427f8217014a 0x2da004c29b000a 0xc5418d82fb072a 0x54427f821704f2))))) (q (q (q (q (w 0xa6004829b000a 0xbe017838b178d 0x18609985c10339 0x18414d802f0051) (w 0x202014c4ff000a 0xe6420a800906d2 0x13fc0308321178e 0xa6c0028151042e)) (q (w 0x163402b402f8052 0x104025802f0322 0x85c0308321178e 0xa41d98a7502a2) (w 0xbe14d84ff000a 0x37407d8ad50d69 0x240178301009e 0xecc53a809f082a))) (q (q (w 0xa41908bc70732 0x140a8821700c2 0x1322002c29b09fe 0x2dec3bc8589029e) (w 0xbcc27f829b0baa 0x1d62004c073000a 0xa631087df0b12 0x41c35c82710d6d)) (q (w 0x28dc014843b08ee 0x1754035845106d2 0xe6427f82170af6 0x141f780090536) (w 0xef44b0803100e6 0xa651b861c8013 0x220423c81070d85 0x16ec29385890052)))) (q (q (q (w 0x2459588630942 0x11441cc836909fe 0x1aca004c29b00e6 0x22841a38bc5020e) (w 0x141f783990012 0x2b420e86d48013 0x62411181948053 0x149442c884501b2)) (q (w 0x2b843d6848d0052 0x243cb843d0f6a 0xfe41f7838b0702 0x1c4a014c10b000a) (w 0xa400283f90012 0x47c51186048013 0x8ac47b80970b42 0x13fc14d841d0daa))) (q (q (w 0xfe41f7843d0f6a 0x1662014c10b000a 0x2427f856b03b2 0x149c0e48594805f) (w 0x1e5c3db81d91102 0xfe41f7843d0f6a 0xbc27f8009000a 0x2b8429e8a9e805f)) (q (w 0x2427f8029005e 0xfe4389800507f2 0x3442e34029800a 0xfbc44087a4805f) (w 0xc629d8527000a 0x1f3a020c5271101 0x25b444c88370966 0xc42228041164e)))))))) (q (q (q (q (q (q (w 0xc601484ff0a76 0x13fc0188009153d 0x1ac3d3400980e6 0x141f7857b0063) (w 0x160148ac50012 0x1e8a004ca590dc1 0x2c6c2414029888e 0x6dc06086988083)) (q (w 0x1c7a025c005156e 0x27cc3544057820a 0xfb4005870d1742 0x4415f89ed0576) (w 0xabc05e856080c3 0x116412e825507b2 0x247c43484c315b6 0x186030807480cb))) (q (q (w 0x11ea039c60f0021 0x2b641f9812900be 0xb242f384ed0912 0xa041b882e880eb) (w 0xa0412d82328103 0x8941e083c5074e 0x442f78607045a 0x123438487191172)) (q (w 0x184387870d0d8e 0x24e030870f16be 0x1843878719015d 0x109c20b8515067e) (w 0x1b1c38680930e42 0xe9c1408a428127 0xf041e28027024e 0x198a04bc0b51162)))) (q (q (q (w 0x2960a28207027a 0x19a411782150405 0x224c0e880a50d5a 0x12343848719012e) (w 0x17bc303818d01ce 0x18438780111102 0x10643908515067e 0x1c34049842b0852)) (q (w 0x2962d08ab28127 0x1c3c04981ed0e25 0x3aa049c70d00c2 0xb402b40af915a) (w 0x1a438980610e1e 0x2ee0108092816f 0x1d438b8c3b0e39 0x1a438980b70e22))) (q (q (w 0x1b1a03ac0bb0126 0x1d4390842b1532 0x1a438980610e1e 0x27c07540758022) (w 0x10ac46d87208127 0x8438e80750e2a 0x1a438980730e46 0x1c3c29689d280d3)) (q (w 0x1c5438684e100c2 0xe410240bb80ea 0x191c49786ad0b0a 0x1d438a8709024a) (w 0x2d401180610e1e 0x126c2d285a315ee 0x18438784cf092a 0x1d438a870d09c2))))) (q (q (q (q (w 0x2bda05dc0690176 0x16742d183490582 0xf443848499132e 0x1c3403a8715099e) (w 0x2f6030870f00d2 0x123c00f892f0631 0xba401b809b017a 0x10ac38983751276)) (q (w 0x1c2405d85290e42 0x1384030870f099e 0x1d438a80690e1a 0x192202bc0570022) (w 0xf14188802303e6 0x14cc29a817d137a 0x220440c835b16d2 0x1c6439081050e3e))) (q (q (w 0x1d438a84cf0e12 0x26e030870f0e1a 0x190c17780370c4d 0x14e409289a70102) (w 0x63401bc0230752 0x21ec1ad817d10e6 0x20630083c5137a 0x20405dc20102f9)) (q (w 0x14e44d383828103 0x1bb4090887b06b6 0x1d438a89bd0e12 0x21ca05ec0610e1e) (w 0x21ec1ad83c5006e 0x5f40c58601137a 0x2da404080bd13a6 0x1d438a84cf0e12)))) (q (q (q (w 0x184387870d00ae 0x1cc391809b0c02 0x133c24c403780d2 0x1c5426b848700c2) (w 0x1c5c034870d00ea 0x15e01b871f007e 0x149c30685bf015d 0x1c3c267819717e6)) (q (w 0x135c04d85c900c2 0x1a438680750e2a 0xdc38f803f0e2e 0xde08f80730e46) (w 0xdc03088c10e1d 0x1c5403084cf00ae 0x28201bc06900ea 0x1d438a8b6909ae))) (q (q (w 0x10a438940578e1a 0xcfc0624073806e 0x1454299848f016a 0x274c0be83c50e42) (w 0x1c64039842b0832 0x133c386870f0e12 0x1c4c03a871500c2 0xde0348057006e)) (q (w 0x25ac5b48021144d 0x1d401b81050e3e 0x24e4386403780c2 0x1c5401b86c70042) (w 0x86030870f00ea 0x2d7c1e185a707a5 0xdc00880610e1e 0x1c4c6018b4880af)))))) (q (q (w 0x15c2678b5f14f2 0x1c7400888db0e42 0x1b1c05b87110042 0x1c3c03a8715006e) (w 0x3d40d6401180c2 0x78442280d703ee 0xde10781048043 0x1e8a02bc10b0021)) (q (w 0x2b32030c77d1232 0x1e2c30080210856 0x1d0c3ca40698846 0x1d614280ba80e7) (w 0x8406b80f50db9 0x18042388069016a 0x1a63f687908043 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,67),(1,89618654216292),(2,132506520821961),(3,1805979735667294212),(4,1116978477548707893),(5,123709488275657),(7,119860593524869),(8,168),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(16,16980385845),(20,1117010363385913439),(21,1135043453592707101),(22,123703179010133),(23,75566940623001156504936500),(24,117656200806486),(27,249),(31,2040039),(32,631424381738367772259096199288),(34,569512871704852527901645709457),(35,574474001738252496559116836999),(36,9076798002144061571207),(37,8449577176790337634356),(38,77077876451015018109108344),(40,490947890425143316),(41,56079992397856),(42,4899381253),(43,52),(44,1148541614467752086),(45,140203706245335),(47,1080987620258488521),(48,9150548940839411572830),(50,38388006936212298042777666),(52,1117009263873925152),(53,140202094755926),(56,17614360195766439160938313898084442116),(57,139652204494901),(58,3837377677628094783541),(59,4612190479866279927874),(60,1405099412452998472800808536927540671334957074),(63,1135030266031120540),(66,508963937866735663),(67,6936696433976968110220),(73,9002857882567747993621),(74,55531981676597),(75,262473514610288797446144696364),(78,77078097897519442973646900),(82,68727731560493),(83,4612194981814559219741),(84,5704687635),(85,77078245480487479987011759),(89,170159960956102633712153737105174216163372),(92,8892267504960976068744),(99,77078097834465200302645448),(100,7859209280796557885492),(103,70126220946838673564442760),(104,12013690932),(105,4686036001855420047430),(106,131955691208861),(111,572023680042459209),(112,9408979023553701060770),(113,9408852906269715538080),(114,102266595065909),(117,9002857882567748780084),(120,1103494072113332276),(123,1148536666665394383),(124,1148557009375387855),(127,1085471976418680977),(133,1384500),(136,30225580730828577084637190),(137,32040223829836485148057604),(138,1148557008704086178),(142,139103590490275),(149,16980549684),(150,125905424130100),(151,1040481),(152,12684861525),(155,8322211925),(156,6383294111765480226956),(161,80273342496881),(163,1040457422434017446),(165,9408839394920943370390),(166,9408852906269715611783),(168,972894630654926900),(169,16443416628),(170,9076870068535266394199),(171,66527433515093),(174,1130522268021588116),(175,16443547700),(179,47833453944865),(181,127558852305022),(183,37480611392548597035008028),(187,468430992672546863),(189,37783064316475226951352340),(190,468429892288585764),(191,102266259734690),(193,4612194981816908029997),(195,508967238012370989),(199,47832983986183),(204,1139514621251829812),(206,7969952822025367101492),(207,572014334193319983),(208,9408979020801566326836),(210,139104327958615),(211,7449518127),(212,1148550411634475177),(214,4575269945378930466844),(215,139103657705574),(217,69827377635407),(218,1148536116775346377),(219,968391031362986036),(221,77078245480486929828659406),(222,6509699080),(223,5172635966768994041551097521520782),(224,1008859098793811989),(227,102266461036706),(229,5839044670),(233,85767611654165),(234,139103723774005),(242,40546078795684046724134849727345754165),(243,631423778013390785985061249224),(250,563017027187785773),(253,572025875709927444),(254,252566064586048164061541187588),(255,36573806527524865042579462),(260,1148544913673773246),(261,9408979007059281985743),(262,9408924972110560174242),(264,1013427578130604118),(267,125908377215139),(268,8255103046),(275,702629717429878812),(280,16979255381),(282,103915527094429),(283,9408956492909435781240),(284,30830043654138991824936964),(285,139654620708917),(287,139654889177141),(288,16711024712),(290,1085497267669508265),(291,138552828133500),(300,631423777755140872551546732710),(310,80273342496835),(311,9408979014206107541666),(314,1062977070777794597),(315,887298196832829572),(316,896305396087570564),(317,950348591616016516),(318,124804368744580),(324,123616465476733269268643844),(328,11953868503918762827780),(329,30225949719762040749342724),(330,2150183033198864486649485104529412),(335,468430990793498671),(337,1031444175731146949),(338,954875284611965060),(339,1026932878649892996),(340,1026937276696404100),(341,1026937276964839556),(350,807170154911494033511581073480),(361,963883583378350214),(363,5172583969359294525661622545039494),(366,436896997912944672),(378,8892375591354986004653),(379,468429893160902701),(383,9408947495057036632279),(388,9261373541367915528231),(392,15053020595190753755202),(394,923326993851793540),(397,932334193106534532),(400,986377388634980484),(401,32040297639337375192899590),(402,119860593524899),(405,8389091381),(407,3763433057752568733702),(413,131956026753228),(423,38387453479846891496267846),(425,628946386445513125418316988590),(428,7637744766371566289032),(433,9408807865323961368719),(438,139102516789344),(441,4501505510174120886311),(443,1787969188669947922),(444,1062977070777933987),(450,3911092592480604028934),(451,139654083772469),(456,477434892520071234),(459,262474420603587150627922395140),(462,16107044936),(463,454910296508039221),(466,544994935452770372),(470,6308945939),(471,14757823148216879308818),(475,1085493418036633776),(477,9076897086833690034323),(485,8043748802220925706402),(490,1085495067304075437),(493,34156213174255431560503375),(509,1085494517279514710),(512,14966071328),(514,8486515701484524347494),(520,76473782548131926531915828),(542,139103255052384),(543,563012082606973001),(550,2150158270771006149771421127090180),(555,2150175607069564678944537427623940),(567,1148550411634630846),(581,15436906723),(592,1062977070777794724),(599,131948576833616),(603,139099160453205),(605,1237125),(606,1148544913673674942),(607,1085498367650930864),(611,11073454133),(623,70125999554385140944257157),(633,9408979023553030185167),(655,9408924967162288111778),(658,56080931921940),(667,139104328786126),(676,9335137996364336988305),(678,4464575992131244785671),(679,1135037413527748780),(683,508963939410526255),(691,6510157841),(700,628946386445504106124769886382),(711,8523726907),(729,1130525566757953671),(765,1787969188669833225),(784,140203706269886),(787,1751936540138848260),(790,1787965337157812228),(794,1842008532686258180),(796,21763099804354644795244548),(797,252559717245803276298761584644),(800,4990042282019735149658621567631494),(802,30830043577577798159613956),(805,3186983),(811,1783483730447679532),(813,1819512527466643500),(816,3350833),(821,80273342496875),(826,2679109),(831,1026900988382969956),(832,14610298737421724516418),(833,900800198816596040),(834,954843394345042004),(836,1134987379439861884),(837,1143994578694602878),(844,131951194325124),(847,963850593599782998),(848,1035908187637710950),(849,1008886589873487968),(851,657604719426961424),(861,572013783632502857),(866,89620667342869),(892,702641815212294197),(894,119989097659022580941733892),(915,1117012568181407864),(923,1148550411634647206),(929,1040437),(935,9408924974859943280809),(936,161635054796806),(937,2150168177918503742550628840783876),(945,1116972980930379896),(975,140200551743650),(1007,9408947495606255190178),(1014,5704687648),(1018,68726725189700),(1020,103365905481781),(1023,5704745013),(1025,57181517430822),(1026,8523849825),(1029,3556843525),(1033,507957),(1039,8523538517),(1041,544994385696727110),(1042,495453140528439366),(1046,132503634845858),(1050,69827377872990),(1052,7933005284632488460420),(1053,1148550411634221218),(1054,69827377872958),(1055,3557031941),(1056,8486529217774857560160),(1058,3557064724),(1059,262470492037476332793191841836),(1060,1080990369707925609),(1062,9335137996365948010660),(1064,1144045712428294318),(1066,1040471),(1068,4026966036),(1069,68723033743380),(1072,53331616145440),(1074,508960090515644448),(1075,1148557009711120606),(1076,745559),(1078,4026966052),(1079,136904768676053),(1087,7010555477212431384733),(1088,8523849836),(1089,794718),(1091,62128917127200),(1092,55531042054164),(1096,434214),(1112,5704687652),(1115,544997683828957251),(1116,68726725189652),(1119,68725181546556),(1120,5704810549),(1121,262470492037476332793527386156),(1122,9194176532),(1126,6510256181),(1127,963856087936049173),(1132,5839167541),(1135,1220640),(1140,314470321470415540720478142508),(1143,563017031214342189),(1145,68723503702036),(1147,68723033915421),(1148,8389042205),(1150,495453140528324678),(1152,9408924972108949561510),(1155,68175560081475),(1157,598033),(1160,8523849815),(1161,8892344072205848141984),(1162,563017031214735420),(1164,56631157776457),(1166,1148557009375502524),(1169,9408879917970197176486),(1172,9408852906269715513494),(1174,38387859393796452441759781),(1179,140204243140731),(1181,4169432588350818648072),(1182,1148557009710989502),(1183,123314603042287727034376258),(1184,6510305312),(1185,1966243),(1186,131948576833584),(1188,507923),(1189,1318932),(1190,1148557008100319422),(1198,9408812373322977894601),(1199,56630687899667),(1202,62128917159968),(1209,1024107),(1213,9408965508355497582782),(1220,544994935452770340),(1221,3837386691975651647561),(1222,1139547059529613432),(1223,9408924972660920287408),(1228,72846340826363998915141768),(1230,108312969494662),(1231,468427692459982865),(1232,6644473876),(1236,69826370846779),(1237,5111771402567281864138860839272596),(1254,9371981942711529709673),(1256,122408425186410819356295234),(1271,77078356133924276226678990),(1272,1148557009576632508),(1274,9408965512754818957487),(1276,4899209223),(1281,6912622599),(1282,2150190453584585924434242635448324),(1284,53331683303456),(1285,1148538315999994054),(1288,1076486768202145926),(1291,53332622778385),(1302,508963389319012425),(1307,17114325164),(1318,712771),(1319,9408852905719019888797),(1321,1139537160501665897),(1323,3557031965),(1324,6509994013),(1325,1117016416471720056),(1326,68727664943181),(1327,1148550411030347951),(1333,1148555360108077278),(1335,1148550411231813822),(1336,1080990367828877417),(1337,6308945982),(1339,1315106072478261252),(1341,2150190453584585937947240675246101),(1343,1139548161054703789),(1345,1564722),(1348,9408961008055680147657),(1354,9335137994716478775460),(1356,696349),(1361,434205),(1364,140201759989950),(1366,9408924972659309617328),(1367,68727664451629),(1369,68723033915437),(1370,14965989458),(1372,9408979020804318355618),(1374,68726724976693),(1378,794711),(1382,116558701961237),(1387,9408852905719624155286),(1388,1040455223679312073),(1392,1008926177124515936),(1394,262470492037476332790507159556),(1395,3837359664329499680836),(1401,495453140528414767),(1409,1564725),(1411,1122336),(1415,4169459613796068098093),(1416,68723436593172),(1420,5704687624),(1421,9408956494009484279928),(1426,4899110919),(1427,1044962115666583639),(1430,1368114),(1438,1148555360443547701),(1442,794644),(1446,116561655931012),(1448,981897982156275784),(1456,8560226109437932765216),(1462,1035953269560516713),(1470,508963937866588197),(1471,1026935627428962436),(1482,56631359103049),(1484,1319061),(1485,123155772080181),(1487,77077212210542447646400582),(1493,53331481927712),(1496,1148475086497046601),(1497,1842008535035191302),(1502,8855337961076086874140),(1506,16980287575),(1511,1026930677142986857),(1513,9408852905719624179910),(1515,1080922741421121609),(1517,9076811516241478590662),(1518,1103503968993730758),(1519,6375858196),(1523,1148557007630540963),(1527,16980295843),(1534,9335034403677772824780),(1541,9408884439714182652111),(1543,262149),(1550,1044962120633180246),(1558,959356338948612199),(1559,923327541929648231),(1560,2150170653798176453410861072367660),(1562,5704417299),(1567,1335416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508504 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xe7a040c02100ad 0x944409407580ea 0x157422a834e8137 0x140400840a18366) (w 0x118c1068010815f 0x2c6401a8750816f 0x29dc321864b1122 0x1f643b28390806b)) (q (w 0x8c43d340bb8efe 0xb245e940bd8f2a 0x3060f08034817f 0x42061c4f50021) (w 0x50457240c58a16 0x37609680108197 0x42074c4470f09 0x13640ab4101838e))) (q (q (w 0x302c2dd8a6a820b 0xccc570810f88d2 0x20ec3a781a909ea 0x442b2805b0dea) (w 0x29ac1848206824b 0x29cc0e5843b055a 0x1e5c12785e30aca 0x2aa45704125824a)) (q (w 0x1bd441d84bf131e 0x178c092861d0bfa 0x26a2092c0c30aca 0x106c1e541278426) (w 0x150c53f4129885a 0x119c234833a825b 0x117423083248267 0xaac19b8244826b)))) (q (q (q (w 0x4f600886990016 0x293c07986c501ad 0x2f720a2c3f301c6 0x149c24f859110a2) (w 0x3c424f41499102 0x5140a4868a81e3 0xa6427f8689026a 0xe54342813d023a)) (q (w 0x1a641fd800b07e6 0x9dc0bc899d04fa 0xb5c5ed411d87a2 0xcd415283b107da) (w 0x4d608e85e508c6 0x213434488810d15 0x9f424f85270d32 0x1cdc09a413d933a))) (q (q (w 0x4d613b81190d32 0x4d409e85d51699 0x4d634c80af023a 0x4d41548421054d) (w 0x19ac032411d823a 0x204344832704da 0x47434f82970d06 0x1a8426b8bb080cb)) (q (w 0xb4c08c80111202 0x1a7c14b86830626 0x1c14150867f023a 0x19634c827700ca) (w 0xa8c47b84190035 0x42c2cc81e10ad6 0x19416d82a70a02 0x204344801103b2))))) (q (q (q (q (w 0x153c12241358d32 0x4409a86ef000a 0x19413b81730d32 0x14040b241358102) (w 0xa9c008806703b2 0x267409a83950736 0x1a6403282770232 0x19e0b2801080cb)) (q (w 0x1a2209ac0af0d31 0x47434f80811222 0x30fa032c0650d16 0x1a7c0328685005a) (w 0xaaa032c277023a 0x76434c411d866a 0x5162858352827b 0xa9c5bf83130af1))) (q (q (w 0x5e434c813d028a 0x9dc35083a50a4e 0x2f9c008867f04fe 0x9dc381869f023a) (w 0x7740618548827b 0x1a0c153899f0d4e 0x9fc34c813d07f6 0x9dc38180650d46)) (q (w 0x294c60e8bce827b 0x9dc381813d09a2 0x2f3c60e8b6c827b 0x1f4044414589a2) (w 0x42c47c801b0212 0xc4c19c827702f2 0xa9c5bf869903b6 0x9fc341899f0d4e)))) (q (q (q (w 0x1f600880650d46 0x13c03181bd0d4d 0x26740ec810b82ca 0x142c03286a30232) (w 0x4403e82770d32 0x1f613b813d028a 0x4434c850910dd 0x1a7c03e8701023a)) (q (w 0x303c3a9407d84ee 0x4f607e844710d2 0xc9c573826d0cd6 0x194351827f0d06) (w 0x42a0a2c07d054e 0x1a640ec81450a16 0x4413b8119133a 0x2a22085c0650d46))) (q (q (w 0x135c38086ef0b9a 0x1c140b586a116da 0x516268867f0d32 0xfc35084d70481) (w 0xfe085867f0286 0xfc3b18b2716d9 0x1f408584d1028a 0x1943518277023a)) (q (w 0x21344408688807f 0x149c34c827d133a 0x134401f827706f2 0xf1405a815e80fb) (w 0x2204293849f0217 0x1a2413f807d0d0a 0x267401f84d1109a 0x3c203ec69904fa)))))) (q (q (q (q (q (w 0x1fd41e28527016a 0x9fc6168c2f0d0a 0x9f44ce884d0d12 0xfc24680030d32) (w 0x30fc13b84d100fa 0x87c049400384ee 0x46c46088bf078a 0x1c0c54a801080fb)) (q (w 0x267413e86990127 0x1f2078c277007e 0x9fc34280f10216 0x1f613b803f133a) (w 0x1a6410f8a3701fd 0x182c078c27702e6 0x267c35380ad0036 0x1a0c29388810e0a))) (q (q (w 0xc01f807d042e 0x9dc13f80650d46 0x3ac10f860a8217 0x175408d85270216) (w 0x9dc01f807d013e 0x2bc1bc40eb933a 0x1f434c80eb0217 0x42a075c277007e)) (q (w 0x3c434588810a4e 0x267c353869911e6 0x9dc03e82170d06 0x6c13f8003007e) (w 0x15c03286a311f2 0x9f434c809301d6 0xe01f8277133a 0xfe040812f0d45)))) (q (q (q (w 0x12dc35140658d12 0x2fba03ec6890102 0x1c1403e86f117ce 0x272032c68900ca) (w 0x17944fa817f14ae 0x1e7c0818bc50d3e 0x17dc218812d0036 0x1744032827b04fa)) (q (w 0x1a2404086a30d32 0x6c01f868a8037 0x2d14351401b8d12 0x1a2c13c827b17a6) (w 0x2ff45a880b50e86 0x19418d83150642 0xfe00d86850d12 0x1a14335826d0721))) (q (q (w 0x1a8a01fc03f0036 0x1a2401f807d8102 0x24e09b8906807f 0x19202fc39500bd) (w 0x4dc1134065802e 0x3c62f282fe81d7 0x31a085c5e309e5 0xe4c05c40c78bca)) (q (w 0x38e1f980e28173 0x79a08dc26113e9 0xae4050411d8b56 0x4b6243854c8143) (w 0x420a1c1cf0021 0x764008414583ae 0x53e28280108293 0x420acc4fb0021))))) (q (q (q (q (w 0x174008406380c6 0x460b1801080bb 0x104203cc51900f1 0x17942fb809d0236) (w 0x1a6413e812f0d16 0x2ff413d803f0256 0xc5400d831b0642 0x1a2403e868900ca)) (q (w 0xfcc02f82fa8037 0x57c06e84a2807f 0x2760668ad680fb 0xc09a874300f9) (w 0x10041f5407d84fa 0x27457080cd01fa 0xc6c190831504f6 0x1f434582790bca))) (q (q (w 0x11e41b48b6080fb 0xc6c190803f15c2 0x1a0c34c80c5062a 0x266204ec00304f2) (w 0x27206ec0c500c6 0x2b8406e86a7020e 0xc34180c5007e 0xc8418a82790d32)) (q (w 0x69c579403f8636 0x22fc0f98888813b 0x22e206ec28502fa 0x128400d80b50a4e) (w 0x2bc001807d022e 0x14445840038d32 0x6c45c807d816a 0xe001867f016a)))) (q (q (q (w 0x45c08c8b0700cd 0x524341803f018a 0x28c1bb401b8d32 0x35c335826d0d02) (w 0x11e41b584750882 0x6e07e801b1756 0x1a8c01fc4250df1 0xe00186850036)) (q (w 0x1a8c0018ac50d3d 0x236434f401b807e 0xe00d86850006 0x7540d7401b80ae) (w 0x154322403f87a2 0x7e201cc0390566 0x7e05880d9003e 0x41e5928c350c4d))) (q (q (w 0xee046803b0111 0x168c1eb84b11121 0x45e5058ae08113 0x4660db81510d45) (w 0x4d6217841d15c1 0x8ac3da820b06d9 0x1b5405688590762 0xa5c03f82fc82b7)) (q (w 0x6d45058ae1085a 0xb2424583ba82bf 0x12c1b680d11356 0x57c16588390192) (w 0x179437a8153033a 0x56c064c1b50762 0xbc408b40d18ee2 0x17408c81b5052e))))))) (q (q (q (q (q (q (w 0x9442240c98192 0x29744614025804e 0x45e4af85fa804f 0x209441a81771861) (w 0x17bc24388e90c2a 0x14d409084968233 0x1ec4002877082b7 0x1eac42084d909ba)) (q (w 0x4240a2826a82bf 0x2a8c35a824f0daa 0x1bd408a890b1026 0x3862f280e0822b) (w 0x2bc50281210f51 0x2b8440984bf04a2 0x15b452f85fd08d2 0x66c0e682610236))) (q (q (w 0x28c05886d5046a 0x21640f088f910da 0x1eb43a6821f00ae 0x4943d587b50dea) (w 0x131c033411b8bca 0x13c50280c50452 0x36c12887710146 0x1ad4079890b01ae)) (q (w 0x4ec0d180ff04d6 0x224400f824f0292 0x1b543d6874d1026 0x4943d581e111ee) (w 0x1ed408d816180ae 0x66419880aa8237 0x4ac2fb854113e2 0x3400980648157)))) (q (q (q (w 0x253458181a080cb 0x3dc2cc412b88ce 0x10c437240f78ad6 0x42c29b4163815a) (w 0x5400c801a8217 0x5343204165801e 0x5fa0a6c5e508c6 0x9ac2ff85710286)) (q (w 0xcea0b5c61f0c42 0xa0b9c4bd0412 0x17f40078019002a 0x17942318a6f0c3e) (w 0x1f3c47c86d8801f 0x66086887e802b 0x5c00680130005 0x105421081648007))) (q (q (w 0x17a0bac3ed1226 0x5e61fc8483082a 0x5e4232845f02c9 0x99c00741798842) (w 0xc231851f07aa 0xe443c4400f818a 0x1dda0bec7550eea 0x1434033417f97ae)) (q (w 0x41c3214189891a 0x28441f0410794ee 0x187c31085bd0b66 0x2ac0b2418d8bca) (w 0x1942f280f9018e 0x268451640658c02 0x1bc03d833a8157 0x6a01dc03b0116))))) (q (q (q (q (w 0x3600b800d0026 0x4e15b81411005 0x5e000817f0721 0x1ffc4588a990359) (w 0x15c0f080170f5a 0x3f43f68056802f 0x5e53880170ee2 0x26841b5898b08e5)) (q (w 0x37455980b5012e 0x6e0f0800102fe 0x70459280ab0709 0x6e00d87ad0f62) (w 0x14bc0128a030525 0x30d41e2807d00f7 0x6c1ce80b51172 0x5f200dc05703c2))) (q (q (w 0x5c00d87ab0f8e 0x19405d401794e2 0x25cc03b401b919a 0x101c00d80010af6) (w 0x1ea200dc0170bd2 0x384032891d00ea 0x1eac3b884dd0236 0x5c203801b0dea)) (q (w 0x408340178bd2 0x9ac2ff81008037 0x252c58180658c3e 0x1de3ff80b5043e) (w 0x3423185e500ae 0x202c49d4017802e 0x28c22b407d804a 0x4c43288611756)))) (q (q (q (w 0x22e03e80fd168a 0x1d143c5878f09ba 0x5c3c4876d0f0a 0x2e42348164812f) (w 0x93c566804f031a 0x80c5a286b101b6 0x101c06380fd1216 0x1db42f4809703c2)) (q (w 0x25e02b80170f0a 0x23bc10f89150221 0x4c127893700ca 0x1b4408681e11026) (w 0x1bc42f2878f11f2 0x13743c984630e8a 0x2c0c00c40ab8102 0x5c405dc8f90da2))) (q (q (w 0x1bc405581490a3e 0x1e4c231876d0f12 0x15c00b80970102 0x2d403a801a802f) (w 0x1e5c3d0876f00fa 0x6e00b8a7102ae 0x6c2bd88d900d5 0x2e543c2401b802e)) (q (w 0x6c3b687890f06 0x13745d8401b802e 0x844016876d00d7 0x15c00b801b080a) (w 0x6e2a88186802f 0x1d60f08ab302f5 0x24204bc36f1411 0x51403340918752)))))) (q (q (q (q (q (w 0x81407d813b0d6a 0x78400b814f01ae 0x23340e08845023e 0x19c02780d880cf) (w 0x592033c8cd0382 0x9bc2e780f113e2 0x1eb40d640ab9286 0x2cc2aa83da818f)) (q (w 0x155c06382230a52 0x2164422809505ee 0x1eb43d581c10f52 0xb6c1ce80e7119a) (w 0x2d1204ac1e11092 0x254059cb9b03a6 0x19e000801700ce 0x3cc08681d301ad))) (q (q (w 0x19c016821101c6 0xb41084067802e 0x19e0338056812b 0xa642a3827510d9) (w 0x2ac078833b043e 0x32a055c94304de 0x442065c205012e 0x3760f08ab31406)) (q (w 0x28c06e8223072d 0x1e4c5598b450162 0x12343a2878b0156 0x1e240f08785029e) (w 0x1e0a055c01700ce 0x19c3c280ab158a 0x2c4411481128157 0x2812070c859108a)))) (q (q (q (w 0x28c06e8ab30446 0x81400f81a301c2 0x1d143c581e11026 0x2043c9848d0f12) (w 0x2d12055c0670156 0x1c60f0820300e2 0x280c0ff81210246 0x1d143c581e10aae)) (q (w 0x1e140558787090e 0x5c16d839d09b2 0xeb206ec0670f12 0x2524071878317be) (w 0x1b44502810d0146 0x23e40128abd0aae 0x1e2c0f08183074a 0x1e2424384d90e8a))) (q (q (w 0x37404087930a52 0xe7403380ab0f0e 0x220a033c01705b6 0x2592055c78501d2) (w 0x19c02b40dd8206 0x3a62fe8b3c80cf 0x2ab41db816508ce 0x3ce2f280c50292)) (q (w 0xc219812b02c9 0x23340b080c68203 0x2d442281e101ce 0x19c05987ff043e) (w 0x25400780e28167 0x3e03380170166 0x1354243815b1409 0x1e1c0d182510f26))))) (q (q (q (q (w 0x3cc40982050202 0x35c00e8acd0146 0x52455680fd01b6 0x1e2c0338017018a) (w 0x1e140f087890e8a 0x2ac3c1401d801e 0x2ea00ec00f003a 0x2042cc87930ada)) (q (w 0x5c062801d072a 0x3c00180670292 0x11c13d400380ae 0x2fc49484df0772) (w 0x3e1f98ad90592 0x1ed421f801f0181 0x23343d88771022a 0x5e00184a903c2))) (q (q (w 0xd200ecb2d028d 0x22e41e28529004a 0x31a012c1e1016a 0x7201ac1e11546) (w 0x14a445c401d83c2 0x211401a801d0f52 0xe7446681c10ffe 0x5e001801705b6)) (q (w 0x1e5a00ec1450d65 0xd600b8137119a 0xd446c80250f41 0x5e00184a9002e) (w 0x159402d810f02c9 0xd605a88b8804b 0x11cc2f6843b14d5 0x149c01282470c06)))) (q (q (q (w 0x164c25f8ab906d2 0x15940618125131e 0xc00680170292 0x3e0ac800e802f) (w 0x342f1846300ed 0x5e0018017012a 0x159406184bf0049 0x5c02b40258292)) (q (w 0x36c0518238802f 0x2d144098205181e 0x12a4023c1e101fa 0x1e143a2800300b7) (w 0x1de0408067802e 0x51431085710031 0x242c40986b1049e 0x19c00b8003001a))) (q (q (w 0x34231800f0eda 0x23e436880670006 0x3e00b80770f26 0x28c44881a303f9) (w 0x19e40985250162 0xc254800f0f06 0xe02b80170e8a 0x632007c0511171)) (q (w 0x6c31240179606 0x204c042824f00e2 0x4cc09483e08037 0x250c1d885e5085a) (w 0x237c0ae405187de 0xa5c1f785e50376 0x1de0da80f10676 0x20e434c805d05f9)))))))) (q (q (q (q (q (q (q (w 0x6dc0a880d500fe 0xcec14b83ef1286 0x3e420d816480bb 0xebc1b9407f885a) (w 0x28c0c385ed000e 0x2d14038801b10ca 0x1f6400183bd01fa 0x50403e81e106ea)) (q (w 0x204c4488085000f 0xf443da87cf06ea 0x17944f7800114e2 0x2594051844c8037) (w 0x2d144a0809701b6 0x5fc03ec05501fa 0x354001408594e2 0x23e404286d4812f))) (q (q (w 0x6e000801b012e 0x28c4a089650195 0x7845a280fd003e 0x25e3b887750eee) (w 0x2b9200dc0010036 0x28c4a088611756 0x4c5a280fd00aa 0x1ec43e5877b0157)) (q (w 0x4538801b0fa6 0xfac04c80e48037 0x122c12f835d0b8e 0x9bc2e8893d10ce) (w 0x341d885e50bee 0x81412b80068133 0x7843e780011026 0x29c42f283d10f6a)))) (q (q (q (w 0x1e001801b0132 0x25ea042c0010109 0xd740228099837e 0x342f283eb06c6) (w 0xd5c03680988167 0x10c01e803b0106 0xe5a01dc00d063a 0x334047803d9566)) (q (w 0x51408480b30076 0x93c12886b50276 0x204c485820500aa 0x2143d687ab0daa) (w 0x23e40f080010762 0x1e003801b0006 0x1f4c3d880ab0f95 0x1e0008a71000e))) (q (q (w 0x400380970ef5 0x1c1f68016800f 0x1da003c0570006 0x5e001800701fa) (w 0x6e00181b501a9 0x1eac3da80a70da9 0xe74028801b002e 0x1c16d80030016)) (q (w 0x296437140178002 0x17f4245802e8037 0x6dc02e804b1072 0x1241f0801702a6) (w 0x2c1f781b500a2 0xc1d885e5000e 0x4ec12c4007801a 0xb3c4098891049e))))) (q (q (q (q (w 0x16a00bc5e50ade 0x1b52017c0070002 0x5c47c803b81aa 0x1c085802f0f6a) (w 0x10840b940178006 0x5c0038813049e 0xf2a003c0570006 0x5e006841d085e)) (q (w 0xbe02388230155 0x204c41f825700e1 0x10e3ba877701fa 0x17f42b5842f02c9) (w 0x204c127861f0c42 0x12600385e50006 0x23e402a86db00e1 0x5440988910346))) (q (q (w 0x1fc024801b0086 0x1f7c0c080010006 0x5600680070bca 0xbd41f080e90795) (w 0x46c00a80c507de 0xec42f281490fbe 0x34001800700fe 0x540128006802b)) (q (w 0x12ec0f2401580ae 0x17fc41680f7015e 0x4742b5861b084a 0x16400583b1029a) (w 0x6e00685e507da 0x15c00d800d016d 0x1e0018007002a 0x1f8c371804f0171)))) (q (q (q (w 0x21943608aa301b6 0x10b43da80fd142e 0x594231843b0006 0x15c003846908ce) (w 0x424583808c802b 0x1af41b4814500de 0x3f450b886508ee 0x10ec234846702ca)) (q (w 0x2ac023401b800e 0xb6c00d86db177a 0x540f088f70002 0xc0f088f70076) (w 0x54003846908c6 0x1c231811a8037 0xb9c170802e8077 0xbe07e80db08ee))) (q (q (w 0x10ec000801b0076 0x15c00a8601000e 0xe3400b82fc802b 0x1004003401780c6) (w 0x10bc001401b81fa 0x1c234846702ca 0x34405688c48077 0x1dc41f7803b0daa)) (q (w 0x1c23180150036 0x5c35a403b8006 0xfbc07a80fb0daa 0x594001803b052e) (w 0x6c3b8846908ce 0x5e0038463002a 0xfbc00b81350191 0x11a400a801b0ee2)))))) (q (q (q (q (q (w 0x1e001800708c6 0x3f400387ed00e5 0x5e093816e802b 0x35a00dc8cd0f21) (w 0x159c35f403b9766 0xee01d83108087 0x1df2024c0090f65 0x10bc393404b910e)) (q (w 0x12c1f7895d083a 0x6c07e83b10fc2 0x1d0c3f487b30092 0x10bc20e81648037) (w 0x2e400884be8097 0x12e0da804a8023 0x8da021c0430ef9 0x8d452f856d0022))) (q (q (w 0x46006814901fe 0x4e411b80870295 0x90c0368045085e 0x10c08480110f3e) (w 0x27c05a87910096 0x1fa40128149168a 0x6c3d9800d0e86 0x20401540118092)) (q (w 0x4200dc6e10022 0x296a012c01b084a 0x1b406c804f06b2 0x50c06b80fb0d7e) (w 0x23cc10f80650f3e 0x2d411d85e508c6 0x2043f380250f22 0x34008801b021a)))) (q (q (q (w 0x6e00682348023 0x62012c00d02d5 0xdc008400d801a 0x263421880088023) (w 0x1f9c04087b30022 0x18842b8801a8013 0x2c0c2f1810d004a 0x4401440198dc2)) (q (w 0x6647c80188037 0x1ecc1ba801b08e5 0x2c6a00dc77d0fc2 0x8ec00d80190842) (w 0x1e42004c7cd0012 0x1e8c004801991b2 0x2c0c5cf40098022 0x136c00887a30566))) (q (q (w 0x1f84004843b0efa 0x2400880610476 0x4456287a28013 0x5e45cc804c8037) (w 0x8ec004801b0f66 0x2600887a30032 0x1ecc55184250dc1 0x9603480198036)) (q (w 0x6420184290081 0x9407d86bf0736 0x1fa455186e1021a 0x6c3d980090e86) (w 0x2ab452d40198022 0x1ecc00480c50292 0x1e4440f87e90036 0x1e8c55186e1084a))))) (q (q (q (q (w 0x6400d87b30022 0x143e24009806e 0x402340118f02 0x6e3a187b68033) (w 0x22c3f240258032 0x13740bf8001025e 0x24b2014c00905b6 0x8c0518a050316)) (q (w 0x240f0886d03ee 0x61458740238002 0x94014801a8057 0x70c330867a8037) (w 0x5fc45b807c804b 0xa600484e505b6 0x1d745d582dd0279 0x6c00387a10fa6))) (q (q (w 0xa601480fd0012 0x1e9201bc1af0f9d 0x27e419740418862 0x1d34021c1e10a4a) (w 0x11600480070f2e 0x22440d1803902cd 0x12629288130146 0x1c3cb874d008a)) (q (w 0x11601480090036 0x28b41d588ef004d 0x2241eb821902ee 0xacc00484e51026) (w 0x1e5c21e87b5004f 0x1ec43d6874d000e 0xa400d80450012 0x6c040823e8037)))) (q (q (q (w 0x11604087a48053 0x1d0c025c4250dc9 0x302026c05301ea 0x1d0c3ca843f00aa) (w 0x13600d8029009a 0x1e4a028c7430fb9 0x12c3ca40538102 0x35c02cc0b5015a)) (q (w 0x624070405b8e86 0x47c12b813b009e 0x204c102805501b2 0xb6c2f481e1108a) (w 0x514027c0090952 0x16402d80fb0d86 0x13400d80290e86 0x1c022402980a2))) (q (q (w 0x8a4191404d8012 0x21644098205164a 0x2c44003879d03c2 0xb4c49140518012) (w 0x12f40a28033001a 0x1acc12b813b0c8a 0x242c40982051506 0x1e6c3a482db03c2)) (q (w 0x28c4678009000e 0x6c02680510162 0xce0048029000e 0x1e74485801d009d) (w 0x6c004804d000e 0x195a00ec0330052 0x18b412b82511566 0x13940f080131026))))))) (q (q (q (q (q (q (w 0x1c3a4879d0012 0x2c40518009009a 0x6c0148033003a 0x208c52680268027) (w 0xbaa00ec0090566 0x9e14a86810dfa 0x2934019c0490085 0xca024c0130087)) (q (w 0x13945d880130126 0x7400480130052 0xe1a009c0130092 0x4c00ec009000e) (w 0xf6407789f88053 0x22440d180390c8a 0x28c058875d1026 0x4c01487a10a4a))) (q (q (w 0x4c00e87a08053 0x211c14f883c803b 0x1aec06981fb11d2 0x2c4415984dd0142) (w 0x1ac00440338012 0xcac55981188073 0x45c14480270b4e 0xcc34083110162)) (q (w 0x137405086bb01a6 0x9e004895f0566 0x1f8c01380390fc9 0x6c00e81a5005a) (w 0xa400987d30eba 0x11c3db40138012 0x1e5a00dc009000e 0x1e9a00dc01b008e)))) (q (q (q (w 0x2400187b7002a 0x6e000801a803b 0x11400380210fd5 0x6e3a1801b0012) (w 0x863e880070f35 0x9e3f580070f49 0x11ba014c8550035 0x30c4098155049e)) (q (w 0xf4401b85650bc6 0x6c01f80290fd6 0x27e401d40298026 0x3f4220844b1756) (w 0xc400387dd005e 0xbe00480010af6 0x5d43ca81310ff1 0x1b9401787b7021a))) (q (q (w 0xc4003814911f2 0x4c004857b005f 0x1eda014c7430052 0xa2019c797000e) (w 0x58c5a240298086 0x1c040801d0f6e 0x15ec3a180270062 0x29ea00ec0090026)) (q (w 0x1d0c017403183c2 0x24009857b003a 0x1e7400387dc803b 0x1d240038768805f) (w 0xe606f8008806f 0xa7c1d5898b00f1 0x2241eb891911fa 0x257c15984dd1026))))) (q (q (q (q (w 0x29342bd80390012 0x4e0148013003a 0x760f1822103ed 0x7432d89d108e9) (w 0x76056810301ba 0x1e52014c0450f2d 0x1eda01cc6e50862 0x9c01480070102)) (q (w 0x1f1400387988077 0x6c0498066807f 0x1c3a187808037 0xac00e80168087) (w 0x67c2a9858f0046 0x10c3b7401783c2 0x296401c401d8012 0x41de8007002e))) (q (q (w 0x9200bc00909b2 0x12bc4a282bd06f6 0x5a40b685190a36 0x15ec26c8017061e) (w 0x27403840178012 0x4b424381ff0242 0x273407e8011107e 0x400484a90e86)) (q (w 0xa4433a82bc8023 0x26241d284d50246 0xc2c28c851b0f76 0x140088517061e) (w 0x1c00e8017073a 0x4c00d83bd0012 0x1b4a008c009002a 0x56008804114b2)))) (q (q (q (w 0x4400a88cd0f05 0xc42a80bc8023 0x2400883d1178a 0xb45e280528023) (w 0xea00ac43d0052 0x2400a83d10e86 0x5e0af8784802b 0x1e52008c0110029)) (q (w 0x1c3c087b70016 0x1d0c56280268017 0x3aa00ac0090022 0xc0bc810d1546) (w 0x1dfc00a87b50012 0x1d0c01387eb0026 0x1e02008c0090022 0x1e52003c76f000e))) (q (q (w 0x280c31a40158006 0x40f08b7d127e 0xe7200dc00909b2 0x48400d803f000a) (w 0xc4051822910da 0x250441f80d7027e 0x3f4102820304a2 0x1c017800103c2)) (q (w 0xf12000c009100a 0x3c03a80a900f6 0x1e5405a80351162 0x78440280010006) (w 0x6400880130012 0x3e0528aae8003 0x216a000cac50001 0x5e408686d3119e)))))) (q (q (q (q (w 0x1c00580150f4e 0x2e00480330026 0x17c3618063019d 0x25406b8ad901f6) (w 0x2c1de80b50006 0x56400080330022 0xe0048013000e 0x7c07d80910c71)) (q (w 0x35c58c814101da 0x2c1028203016a 0x4008801303c2 0xc0108009006e) (w 0x1492001c0090e86 0xe5a003ca4d0c76 0x5e408686db001e 0x12c0f0801f149a))) (q (q (w 0x2408280150146 0x3ec1d686388017 0x3e06b80d917be 0x293400587770079) (w 0x2e05181e1003e 0x28c00587ad0079 0x95c0c78007001e 0x204c04d8205003e)) (q (w 0x215455181e1149a 0xc426a815a8017 0x109400486db0dae 0x2ad452f4019800a) (w 0x5240fa800d0b3e 0x1ddc3c086cf0062 0x93c52681e10032 0x2d400a80891026)))) (q (q (w 0x56c3d4400d8012 0x1dc400b8031000a 0x2d400a800d0f5a 0x1c00784a90112) (w 0x81400f8257031e 0x78452688130136 0x2a8c42a800b073a 0x4400480130006)) (w 0x570002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  intro h12 h15 h20 h27 h28 h44 h58 h59 h64 h79 h92 h96 h110 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u27 (R u15 (R u12 Z518 12) 15) 27)
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508504 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2272 u76 76),Z3158⟩,⟨(R Z378 u136 136),Z1723,(R u110 Z2476 110),Z3665⟩,⟨(R u12 Z788 12),Z1868,Z2686,Z4012⟩,⟨Z1076,Z2043,(R (R Z2880 u64 64) u184 184),Z4113⟩⟩,⟨⟨(R u1 Z39 1),Z1506,(R u110 Z2366 110),(R Z3261 u128 128)⟩,⟨(R u12 Z460 12),Z1755,Z2590,Z3866⟩,⟨Z901,(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101),(R Z4032 u20 20)⟩,⟨(R u21 Z1133 21),Z2060,(R u57 Z2925 57),Z4129⟩⟩,⟨⟨(R u65 Z118 65),(R u96 Z1539 96),(R u15 Z2386 15),Z3415⟩,⟨Z495,Z1791,Z2632,Z3916⟩,⟨(R u27 Z956 27),(R u37 Z1959 37),Z2793,Z4079⟩,⟨Z1182,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u121 Z2942 121),Z4145⟩⟩,⟨⟨Z183,(R u96 Z1588 96),Z2413,Z3551⟩,⟨(R u15 Z622 15),Z1825,Z2659,Z3958⟩,⟨(R u92 Z1033 92),(R u101 Z1998 101),Z2829,Z4097⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2217,(R u121 Z3028 121),Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u96 (R u92 Z1431 92) 96),Z2276,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z403,Z1728,(R u121 Z2516 121),Z3703⟩,⟨(R u96 Z817 96),(R u37 Z1875 37),Z2691,(R Z4020 u20 20)⟩,⟨(R u21 Z1081 21),Z2048,Z2888,Z4117⟩⟩,⟨⟨(R u65 Z63 65),Z1518,(R u110 Z2370 110),Z3318⟩,⟨Z469,Z1762,Z2594,(R Z3900 u20 20)⟩,⟨Z920,(R u37 Z1906 37),Z2764,Z4038⟩,⟨(R u21 Z1143 21),(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4133⟩⟩,⟨⟨(R u65 Z129 65),Z1543,Z2390,Z3496⟩,⟨Z505,Z1799,Z2643,Z3944⟩,⟨(R Z983 u91 91),(R u37 Z1970 37),Z2797,Z4083⟩,⟨Z1215,(R u110 Z2155 110),(R u121 Z2973 121),Z4149⟩⟩,⟨⟨(R Z191 u76 76),(R u96 (R u92 Z1643 92) 96),Z2425,Z3603⟩,⟨Z677,(R (R Z1839 u44 44) u164 164),Z2674,Z3984⟩,⟨(R u21 Z1048 21),Z2011,Z2839,Z4101⟩,⟨(R u121 Z1268 121),Z2221,Z3052,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u92 (R (R Z1444 u76 76) u91 91) 92),(R u110 (R u101 Z2311 101) 110),Z3231⟩,⟨(R (R Z429 u11 11) u137 137),Z1734,Z2551,Z3816⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R Z1888 u5 5) 37),Z2697,(R Z4024 u20 20)⟩,⟨(R u85 Z1106 85),Z2052,(R Z2906 u128 128),Z4121⟩⟩,⟨⟨(R u65 Z71 65),(R Z1524 u32 32),(R u110 Z2374 110),Z3323⟩,⟨(R u12 Z473 12),Z1771,Z2610,Z3907⟩,⟨Z927,(R u110 (R u101 Z1933 101) 110),Z2768,Z4042⟩,⟨(R u85 Z1157 85),(R u121 Z2093 121),(R u121 Z2933 121),Z4137⟩⟩,⟨⟨(R u12 Z146 12),(R u27 (R u15 Z1565 15) 27),(R u15 Z2395 15),Z3505⟩,⟨(R (R (R Z563 u76 76) u79 79) u91 91),Z1811,Z2647,Z3950⟩,⟨Z1018,(R Z1983 u167 167),Z2806,Z4087⟩,⟨Z1221,Z2170,(R u121 Z2978 121),Z4153⟩⟩,⟨⟨Z289,(R u37 (R u1 Z1672 1) 37),Z2435,Z3639⟩,⟨(R (R u15 (R Z745 u11 11) 15) u143 143),Z1848,Z2678,Z3996⟩,⟨(R u85 Z1060 85),Z2022,Z2850,Z4105⟩,⟨Z1288,Z2252,(R u57 Z3111 57),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u21 Z1456 21),(R u110 Z2359 110),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z446 65),Z1750,(R (R Z2565 u58 58) u178 178),Z3823⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37),(R Z4028 u20 20)⟩,⟨Z1128,Z2056,(R Z2910 u128 128),Z4125⟩⟩,⟨⟨(R u1 Z104 1),Z1532,(R u110 Z2380 110),Z3351⟩,⟨Z479,Z1782,(R (R Z2618 u59 59) u179 179),Z3912⟩,⟨Z934,(R u101 Z1938 101),Z2777,Z4046⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),(R u121 Z2938 121),Z4141⟩⟩,⟨⟨(R Z164 u20 20),(R u27 Z1571 27),(R u15 Z2401 15),Z3522⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),Z1817,Z2652,Z3954⟩,⟨Z1027,(R u101 Z1988 101),Z2814,Z4092⟩,⟨(R u96 Z1226 96),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u121 Z2982 121),Z4158⟩⟩,⟨⟨(R Z323 u5 5),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3645⟩,⟨(R u15 Z781 15),Z1860,Z2682,Z4004⟩,⟨(R u85 Z1065 85),Z2030,Z2858,Z4109⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2260,(R u121 Z3137 121),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),(R Z2273 u76 76),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z400,Z1724,(R Z2486 u128 128),Z3668⟩,⟨(R u12 Z790 12),Z1869,Z2687,Z4014⟩,⟨(R u21 Z1077 21),Z2044,(R (R Z2881 u64 64) u184 184),Z4114⟩⟩,⟨⟨(R u1 Z43 1),Z1507,(R u110 Z2367 110),(R Z3262 u128 128)⟩,⟨(R u12 Z462 12),Z1758,Z2591,Z3868⟩,⟨Z903,(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101),(R Z4033 u20 20)⟩,⟨(R u21 Z1140 21),Z2064,(R u57 Z2926 57),Z4130⟩⟩,⟨⟨(R u65 Z125 65),(R u96 Z1540 96),Z2387,Z3488⟩,⟨Z502,Z1796,Z2639,Z3917⟩,⟨(R Z959 u20 20),(R u37 Z1960 37),Z2794,Z4080⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z2943 121),Z4146⟩⟩,⟨⟨Z186,(R (R Z1605 u79 79) u91 91),Z2414,Z3598⟩,⟨(R (R Z668 u69 69) u79 79),Z1828,Z2661,Z3959⟩,⟨(R u92 Z1035 92),(R u101 Z1999 101),Z2830,Z4098⟩,⟨(R u57 Z1242 57),Z2218,(R u121 Z3036 121),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 (R u92 Z1433 92) 96),(R u37 Z2287 37),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z404,Z1729,Z2537,Z3756⟩,⟨Z818,(R u37 Z1876 37),Z2692,(R Z4021 u20 20)⟩,⟨(R u21 Z1083 21),Z2049,Z2889,Z4118⟩⟩,⟨⟨(R u65 Z64 65),Z1519,(R u110 Z2371 110),Z3319⟩,⟨(R u12 Z470 12),Z1763,Z2600,Z3901⟩,⟨Z922,(R u37 Z1908 37),Z2765,Z4039⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R u121 Z2930 121),Z4134⟩⟩,⟨⟨(R u65 Z130 65),Z1544,(R u15 Z2391 15),Z3498⟩,⟨(R Z506 u76 76),Z1800,Z2644,Z3947⟩,⟨(R Z984 u91 91),(R u37 Z1971 37),Z2798,Z4084⟩,⟨(R u96 Z1216 96),(R u110 Z2160 110),(R u121 Z2974 121),Z4150⟩⟩,⟨⟨(R Z272 u5 5),(R (R u96 Z1656 96) u128 128),(R Z2430 u79 79),Z3613⟩,⟨Z718,(R (R Z1842 u44 44) u164 164),Z2675,Z3991⟩,⟨(R u21 Z1050 21),Z2016,Z2840,Z4102⟩,⟨(R u121 Z1271 121),Z2222,(R Z3099 u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1449 21),(R u101 Z2316 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),Z1735,Z2560,Z3817⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1889 101),Z2698,(R Z4025 u20 20)⟩,⟨(R u85 Z1109 85),Z2053,(R Z2907 u128 128),Z4122⟩⟩,⟨⟨Z88,(R u96 Z1527 96),(R u110 Z2375 110),Z3325⟩,⟨(R u12 Z474 12),Z1773,Z2613,Z3908⟩,⟨Z929,(R u101 Z1934 101),Z2770,Z4043⟩,⟨(R u85 Z1158 85),(R u121 Z2096 121),(R u121 Z2935 121),Z4138⟩⟩,⟨⟨(R u12 Z150 12),(R u27 Z1566 27),(R u15 Z2398 15),Z3517⟩,⟨(R u12 Z576 12),Z1813,Z2648,Z3951⟩,⟨(R u92 Z1020 92),(R u101 Z1985 101),Z2811,Z4088⟩,⟨(R u96 Z1222 96),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2979 121),Z4154⟩⟩,⟨⟨Z293,(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3641⟩,⟨Z777,Z1849,Z2679,Z3998⟩,⟨(R u85 Z1061 85),Z2025,Z2852,Z4106⟩,⟨Z1305,Z2254,(R u57 Z3112 57),Z1305⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1487 85),(R u110 Z2361 110),(R Z3258 u128 128)⟩,⟨(R u65 Z450 65),Z1752,(R (R Z2567 u58 58) u178 178),Z3824⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37),(R Z4029 u20 20)⟩,⟨Z1129,Z2057,(R Z2911 u128 128),Z4126⟩⟩,⟨⟨(R u65 Z115 65),Z1533,Z2382,Z3357⟩,⟨Z484,Z1785,(R (R Z2619 u59 59) u179 179),Z3913⟩,⟨Z936,(R u110 (R u101 Z1939 101) 110),Z2790,Z4047⟩,⟨(R u85 Z1170 85),(R u121 Z2109 121),(R u121 Z2939 121),Z4142⟩⟩,⟨⟨Z174,(R u27 (R u15 Z1572 15) 27),(R u15 Z2402 15),Z3524⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),Z1818,Z2653,Z3955⟩,⟨(R u92 Z1029 92),(R u101 Z1995 101),Z2815,Z4093⟩,⟨Z1227,Z2201,Z2998,Z4159⟩⟩,⟨⟨Z333,(R u101 (R u65 Z1703 65) 101),(R u110 Z2462 110),Z3651⟩,⟨(R u15 (R u12 Z782 12) 15),Z1865,Z2683,Z4007⟩,⟨(R u85 Z1068 85),Z2031,Z2859,Z4110⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2261,(R u121 Z3138 121),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),(R Z2274 u76 76),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z401,Z1726,Z2488,Z3670⟩,⟨Z792,Z1870,Z2689,Z4016⟩,⟨(R u21 Z1078 21),Z2045,(R (R Z2884 u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u1 Z44 1),Z1510,(R u110 Z2368 110),Z3263⟩,⟨(R u12 Z463 12),Z1760,Z2592,Z3896⟩,⟨(R Z904 u20 20),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101),Z4036⟩,⟨(R u21 Z1141 21),(R u57 Z2067 57),(R u57 Z2927 57),Z4131⟩⟩,⟨⟨(R u65 Z127 65),(R u96 Z1541 96),Z2388,Z3491⟩,⟨Z503,Z1797,Z2641,Z3942⟩,⟨Z969,(R u37 Z1961 37),Z2795,Z4081⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z2944 121),Z4147⟩⟩,⟨⟨(R Z188 u76 76),(R u96 (R u92 Z1637 92) 96),Z2416,Z3601⟩,⟨(R (R Z670 u69 69) u79 79),Z1831,Z2664,Z3960⟩,⟨Z1038,(R u101 Z2000 101),Z2837,Z4099⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2219,(R u121 Z3037 121),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u92 Z1435 92),(R u110 (R u101 Z2304 101) 110),(R Z3206 u128 128)⟩,⟨Z405,Z1730,Z2541,Z3794⟩,⟨(R u96 Z819 96),(R u37 Z1879 37),Z2694,(R Z4022 u20 20)⟩,⟨(R u21 Z1085 21),Z2050,Z2901,Z4119⟩⟩,⟨⟨(R u65 Z65 65),Z1520,(R u110 Z2372 110),Z3321⟩,⟨(R u12 Z471 12),Z1765,Z2604,Z3905⟩,⟨Z924,(R u37 Z1911 37),Z2766,Z4040⟩,⟨(R Z1154 u151 151),(R u57 Z2080 57),(R u121 Z2931 121),Z4135⟩⟩,⟨⟨Z139,Z1545,(R u15 Z2392 15),Z3500⟩,⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z1801,Z2645,Z3948⟩,⟨(R Z988 u91 91),(R u37 Z1972 37),Z2803,Z4085⟩,⟨(R u96 Z1217 96),(R u110 Z2161 110),(R u121 Z2975 121),Z4151⟩⟩,⟨⟨Z287,Z1659,(R Z2432 u79 79),Z3632⟩,⟨(R u15 Z727 15),(R (R Z1843 u44 44) u164 164),Z2676,Z3992⟩,⟨(R u21 Z1052 21),Z2017,Z2841,Z4103⟩,⟨(R u121 Z1280 121),Z2250,Z3105,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1452 21),(R u110 Z2356 110),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z440 65),Z1737,(R (R Z2562 u58 58) u178 178),Z3820⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1890 101),Z2700,(R Z4026 u20 20)⟩,⟨(R u85 Z1111 85),Z2054,Z2908,Z4123⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1529 96),(R u110 Z2376 110),Z3327⟩,⟨(R u12 Z475 12),Z1774,(R (R Z2615 u59 59) u179 179),Z3909⟩,⟨Z930,(R u110 (R u101 Z1936 101) 110),Z2771,Z4044⟩,⟨(R u85 Z1159 85),(R u121 Z2100 121),(R u121 Z2936 121),Z4139⟩⟩,⟨⟨(R u12 Z156 12),(R u15 Z1569 15),Z2399,Z3519⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u44 44) u140 140),Z1814,Z2649,Z3952⟩,⟨Z1022,(R u101 Z1986 101),Z2812,Z4089⟩,⟨(R u96 Z1223 96),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R u121 Z2980 121),Z4155⟩⟩,⟨⟨Z300,(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3642⟩,⟨(R u15 (R u12 Z778 12) 15),Z1851,Z2680,Z4000⟩,⟨(R u85 Z1062 85),Z2028,Z2855,Z4107⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2255,(R u57 Z3118 57),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1493 85),(R u110 Z2362 110),(R Z3259 u128 128)⟩,⟨Z455,Z1753,Z2588,Z3825⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37),(R Z4030 u20 20)⟩,⟨(R u21 Z1130 21),Z2058,(R u57 Z2923 57),Z4127⟩⟩,⟨⟨(R u65 Z116 65),(R u96 Z1537 96),Z2383,Z3375⟩,⟨Z491,Z1787,Z2626,Z3914⟩,⟨(R u27 Z953 27),(R u101 Z1941 101),Z2791,Z4048⟩,⟨(R u85 Z1171 85),Z2117,(R u121 Z2940 121),Z4143⟩⟩,⟨⟨Z177,(R u15 Z1573 15),Z2409,Z3525⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1821,Z2655,Z3956⟩,⟨(R u92 Z1030 92),(R u101 Z1996 101),Z2823,Z4095⟩,⟨(R u96 Z1228 96),Z2205,(R u121 Z3026 121),Z4160⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u101 (R u65 Z1704 65) 101),(R u110 Z2465 110),Z3661⟩,⟨(R u15 (R u12 Z784 12) 15),Z1866,Z2684,Z4008⟩,⟨(R u85 Z1073 85),Z2034,Z2862,Z4111⟩,⟨(R u92 Z1328 92),Z2263,(R u121 Z3143 121),(R u92 Z1328 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),(R Z2275 u76 76),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z402,Z1727,(R u57 Z2490 57),Z3689⟩,⟨(R u12 Z795 12),(R u37 Z1873 37),Z2690,(R Z4017 u20 20)⟩,⟨(R u21 Z1080 21),Z2046,(R (R Z2885 u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u1 Z45 1),Z1517,(R u110 Z2369 110),Z3317⟩,⟨Z465,Z1761,Z2593,Z3899⟩,⟨(R Z906 u20 20),Z1905,Z2753,Z4037⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R u57 Z2928 57),Z4132⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1542 96),(R u15 Z2389 15),Z3495⟩,⟨Z504,Z1798,Z2642,(R Z3943 u20 20)⟩,⟨Z972,(R u37 Z1969 37),Z2796,Z4082⟩,⟨(R u96 Z1213 96),(R u110 Z2154 110),(R u121 Z2945 121),Z4148⟩⟩,⟨⟨(R Z189 u76 76),(R u96 (R u92 Z1638 92) 96),Z2420,Z3602⟩,⟨Z671,Z1837,(R Z2670 u20 20),(R Z3982 u20 20)⟩,⟨(R u21 Z1044 21),Z2009,Z2838,Z4100⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2220,(R u121 Z3039 121),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 (R u92 Z1438 92) 96),(R u110 (R u101 Z2310 101) 110),Z3211⟩,⟨Z406,Z1732,Z2548,Z3810⟩,⟨(R u96 Z823 96),(R u37 Z1880 37),Z2696,(R Z4023 u20 20)⟩,⟨(R u85 Z1103 85),Z2051,Z2904,Z4120⟩⟩,⟨⟨(R u65 Z69 65),(R Z1521 u32 32),(R u110 Z2373 110),Z3322⟩,⟨(R u12 Z472 12),Z1770,Z2607,Z3906⟩,⟨Z925,(R u101 Z1932 101),Z2767,Z4041⟩,⟨(R u85 Z1156 85),Z2086,(R u121 Z2932 121),Z4136⟩⟩,⟨⟨Z141,Z1553,Z2394,Z3501⟩,⟨(R (R (R Z561 u76 76) u79 79) u91 91),Z1808,Z2646,Z3949⟩,⟨(R u92 Z1017 92),(R u37 Z1974 37),Z2804,Z4086⟩,⟨(R u96 Z1219 96),Z2167,(R u121 Z2977 121),Z4152⟩⟩,⟨⟨Z288,(R u37 (R u1 Z1666 1) 37),(R Z2434 u79 79),Z3635⟩,⟨(R u15 Z734 15),(R (R Z1844 u44 44) u164 164),Z2677,Z3994⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2019,Z2849,Z4104⟩,⟨(R Z1282 u91 91),Z2251,(R u57 Z3106 57),(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1455 21),(R u110 Z2358 110),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z443 65),Z1749,(R (R Z2563 u58 58) u178 178),Z3821⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37),(R Z4027 u20 20)⟩,⟨(R u85 Z1112 85),Z2055,(R Z2909 u128 128),Z4124⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1530 96),(R u110 Z2379 110),Z3328⟩,⟨Z478,Z1775,(R (R Z2616 u59 59) u179 179),Z3911⟩,⟨Z932,(R u101 Z1937 101),Z2776,Z4045⟩,⟨(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z2937 121),Z4140⟩⟩,⟨⟨(R u12 Z159 12),(R u27 (R u15 Z1570 15) 27),(R u15 Z2400 15),Z3521⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),Z1815,Z2650,Z3953⟩,⟨(R u92 Z1026 92),(R u101 Z1987 101),Z2813,Z4090⟩,⟨(R u96 Z1225 96),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u121 Z2981 121),Z4157⟩⟩,⟨⟨(R u15 Z320 15),(R u101 (R u65 Z1692 65) 101),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u15 Z779 15),Z1852,Z2681,Z4002⟩,⟨(R u85 Z1064 85),Z2029,Z2856,Z4108⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2257,(R u121 Z3132 121),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1500,(R u110 Z2365 110),(R Z3260 u128 128)⟩,⟨Z459,Z1754,Z2589,Z3854⟩,⟨Z883,(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101),(R Z4031 u20 20)⟩,⟨(R u21 Z1131 21),Z2059,(R u57 Z2924 57),Z4128⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1538 96),Z2385,Z3384⟩,⟨Z492,Z1788,Z2630,Z3915⟩,⟨(R u27 Z954 27),Z1958,Z2792,Z4049⟩,⟨Z1180,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u121 Z2941 121),Z4144⟩⟩,⟨⟨Z180,(R u96 Z1583 96),Z2411,Z3550⟩,⟨(R u15 Z621 15),Z1822,Z2658,Z3957⟩,⟨(R u92 Z1032 92),(R u101 Z1997 101),Z2824,Z4096⟩,⟨Z1235,Z2206,(R u121 Z3027 121),Z4161⟩⟩,⟨⟨(R Z376 u136 136),Z1712,(R u110 Z2472 110),Z3663⟩,⟨(R u15 Z786 15),Z1867,Z2685,Z4010⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2042,Z2871,Z4112⟩,⟨Z1339,Z2266,(R u121 Z3144 121),Z1339⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
