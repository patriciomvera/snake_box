import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1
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
private def s2705605 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15772319828) (lf 155653) (lf 155653)) (lf 12819243183) (lf 1728595) (lf 8523849851)) (node (lf 918828891648401540) (lf 1531963) (lf 53332555767885) (lf 3293443)) (node (lf 101165137297544) (lf 9445602264933595545776) (lf 1153045214564909264) (lf 3162451)) (node (lf 6912532487) (lf 1695949) (lf 15906480301) (lf 1335403))) (node (node (node (lf 873787397950718084) (lf 126459138850916) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702697) (lf 50583239802948) (lf 68727731888189)) (node (lf 936845489248256136) (lf 68723839311917) (lf 139103322218701) (lf 3326231)) (node (lf 14832328853) (lf 55531042021381) (lf 486444291670442020) (lf 3309933)) (node (lf 6789194545579406164104) (lf 6241755149) (lf 140203773452463) (lf 1925288))) (node (node (lf 2617434119) (lf 3557187603) (lf 51682885550102) (lf 69827243663423)) (node (lf 1220755) (lf 12685058221) (lf 12913153249393756520526) (lf 3162411)) (node (lf 53330676293649) (lf 56630687883271) (lf 495453140528414790) (lf 98965710602256)) (node (lf 1925307) (lf 7449731143) (lf 1007699) (lf 13087801408))) (node (node (lf 11342520455) (lf 9002857885867424759956) (lf 1843417) (lf 141304359002337)) (node (lf 1237015) (lf 12953575599) (lf 14967038159) (lf 3227973)) (node (lf 10773132750418740527108) (lf 14027366537) (lf 876643) (lf 548899)) (node (lf 11611185293) (lf 1712209) (lf 2056403) (lf 15301640259)))) (node (node (node (node (lf 548871) (lf 125358687682646) (lf 548871) (lf 548871)) (lf 11745419407) (lf 6107619411) (lf 8523833403)) (node (lf 13892722831) (lf 4228341787) (lf 12839366271999406669900) (lf 3178761)) (node (lf 118759605059720) (lf 1153027620096901296) (lf 106993846205060452603936802) (lf 3277149)) (node (lf 127004935774343) (lf 1925327) (lf 1957999) (lf 17046683683))) (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 106114751766697) (lf 50583239688212) (lf 68726725247036)) (node (lf 3422724115) (lf 11658900734477227950124) (lf 14832804045) (lf 3178785)) (node (lf 120958896783508) (lf 15369609413) (lf 1062975421309026468) (lf 3285391)) (node (lf 828759099802173576) (lf 14832738501) (lf 16040960177) (lf 12080144436))) (node (node (lf 10134560903) (lf 12148170899) (lf 9076770979996205891734) (lf 69827176546366)) (node (lf 14295408787) (lf 9298023808194401697964) (lf 140202833862875) (lf 3309867)) (node (lf 303139) (lf 15503843527) (lf 495452590436827174) (lf 117657408552976)) (node (lf 4094042157) (lf 4058707078566841466894) (lf 679987) (lf 125357211287616))) (node (node (lf 1122437) (lf 4228276247) (lf 8255152219) (lf 141304358772929)) (node (lf 1237139) (lf 17114325167) (lf 1843297) (lf 3211591)) (node (lf 125905692598437) (lf 118760544960648) (lf 1925347) (lf 14227767331)) (node (lf 15906218125) (lf 15101206735) (lf 1728691) (lf 876611)))) (node (node (node (node (lf 1106053) (lf 138552827412566) (lf 1106053) (lf 1106053)) (lf 16040452239) (lf 14698586323) (lf 16980599003)) (node (lf 927837190414786694) (lf 12819325083) (lf 139103322218715) (lf 3178773)) (node (lf 1269907) (lf 680003) (lf 59930162520101) (lf 3293535)) (node (lf 97318121824421) (lf 1679437) (lf 13503584176538449985582) (lf 1376323))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (lf 12953460909) (lf 9002984002601856041108) (lf 9445872513900345131228)) (node (lf 10403094675) (lf 12685107381) (lf 1826911) (lf 3178789)) (node (lf 14966546575) (lf 15369543813) (lf 1892455) (lf 3187075)) (node (lf 10994736881380318609442) (lf 14832738445) (lf 17248690353) (lf 123157382692916))) (node (node (lf 13355835527) (lf 32988906012708) (lf 14564384981) (lf 141304358756543)) (node (lf 1745045) (lf 4362592303) (lf 15101321431) (lf 3178813)) (node (lf 1351843) (lf 127008023109831) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 7315234853) (lf 14027448463) (lf 2007267) (lf 138551351017536))) (node (node (lf 1384585) (lf 4161159190) (lf 14967087323) (lf 17248821441)) (node (lf 14429642887) (lf 35738356162593) (lf 53332622934048) (lf 3162443)) (node (lf 99517413499013) (lf 745549) (lf 68726792429613) (lf 15033172003)) (node (lf 7449485359) (lf 15101206733) (lf 16980549813) (lf 16913031292)))) (node (node (node (node (lf 1335431) (lf 15033262176) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 14698569875) (lf 16846119099)) (node (lf 114910844559501) (lf 68723839311931) (lf 16980353243) (lf 3211543)) (node (lf 12550627475) (lf 1728707) (lf 59930162274341) (lf 3309923)) (node (lf 97318121824393) (lf 6241755205) (lf 17114718415) (lf 15033761888))) (node (node (node (lf 13221666949) (lf 17047576702) (lf 13221666949) (lf 13221666949)) (lf 11879653521) (lf 52232641372183) (lf 9335178535360133824700)) (node (lf 46732801122323) (lf 139101174472885) (lf 69825498701911) (lf 3227943)) (node (lf 122056126677134) (lf 8412670172895966150788) (lf 61029808365639) (lf 3342715)) (node (lf 1925293) (lf 5436465223) (lf 1153052362329948336) (lf 15772057652))) (node (node (lf 145136138895364) (lf 99517816152213) (lf 1777879) (lf 9445881521099197104318)) (node (lf 12147925125) (lf 8523341871) (lf 140202699612375) (lf 3244351)) (node (lf 1351717) (lf 14027382981) (lf 197919140266084) (lf 12080021539)) (node (lf 12685025453) (lf 16040845519) (lf 2023651) (lf 14362001475))) (node (node (lf 13758505101) (lf 12953526453) (lf 1810525) (lf 3195139)) (node (lf 14563860617) (lf 35738289045536) (lf 9445746397716005191888) (lf 3293515)) (node (lf 8412490009117514285188) (lf 876623) (lf 15906676941) (lf 15435874339)) (node (lf 4228243471) (lf 14027432081) (lf 17114783975) (lf 123159530176596))))) (node (node (node (node (node (lf 548869) (lf 138552693194836) (lf 548869) (lf 548869)) (lf 11879702671) (lf 5839167571) (lf 8389615707)) (node (lf 1216014783430647814) (lf 4228358203) (lf 68725987057749) (lf 3318163)) (node (lf 118757323341960) (lf 1153027620231151800) (lf 1153045214430691536) (lf 3277139)) (node (lf 10847144907794593103878) (lf 1679555) (lf 139104127590605) (lf 1925283))) (node (node (node (lf 1089541) (lf 15301697636) (lf 1089541) (lf 1089541)) (lf 106114751783057) (lf 50583239802900) (lf 68727664902236)) (node (lf 936845489248239752) (lf 68723570810925) (lf 15101305037) (lf 3162395)) (node (lf 12684845197) (lf 11953868503918561476612) (lf 486445941139210276) (lf 3342701)) (node (lf 828759099802173604) (lf 14027432133) (lf 131407143362735) (lf 16912810108))) (node (node (lf 4764917767) (lf 483379) (lf 9076798002144061571270) (lf 69827243532351)) (node (lf 12147925139) (lf 139100905971885) (lf 12913288357932669026382) (lf 3195179)) (node (lf 158333969637392) (lf 12027664488512300269574) (lf 495453140528414758) (lf 9664225296)) (node (lf 1053944579064430754) (lf 5302181903) (lf 1007667) (lf 116561118134336))) (node (node (lf 9731907717) (lf 9002839869819446395028) (lf 1794139) (lf 141304359002305)) (node (lf 5838659603) (lf 140200686117039) (lf 17114587351) (lf 3260741)) (node (lf 10773348923200854310916) (lf 118761216065732) (lf 1007723) (lf 1597475)) (node (lf 15906218149) (lf 53331750412305) (lf 2056371) (lf 15302418532)))) (node (node (node (node (lf 286739) (lf 126458199326806) (lf 286739) (lf 286739)) (lf 16040452263) (lf 5839151123) (lf 8255135803)) (node (lf 11745222791) (lf 8254906427) (lf 12839492374438441861196) (lf 3211529)) (node (lf 118759605043336) (lf 1597507) (lf 15504023779) (lf 3342685)) (node (lf 783718705347707014) (lf 1794243) (lf 69826438291535) (lf 17046986878))) (node (node (node (lf 9463472261) (lf 15435915366) (lf 9463472261) (lf 9463472261)) (lf 97318390276241) (lf 9003002018649834406084) (lf 141304224719069)) (node (lf 5570207763) (lf 106115557187765) (lf 16980353237) (lf 3211553)) (node (lf 120958896783500) (lf 13758931077) (lf 1099004218327990436) (lf 3309935)) (node (lf 828759099802157192) (lf 15906480325) (lf 17248936113) (lf 13087703092))) (node (node (lf 11208302727) (lf 12550824083) (lf 9076798002144061472918) (lf 69827176415294)) (node (lf 117110136283283) (lf 1564735) (lf 15101321435) (lf 3326251)) (node (lf 319523) (lf 15503909063) (lf 131407143526599) (lf 125353990062096)) (node (lf 7315267629) (lf 14027448519) (lf 67076786634802) (lf 126456722931776))) (node (node (lf 11342585993) (lf 3422871575) (lf 6376087635) (lf 17249050849)) (node (lf 14429642899) (lf 1144019871287689390) (lf 53332690051105) (lf 3227975)) (node (lf 99517145063557) (lf 118761216065672) (lf 2056427) (lf 14228414548)) (node (lf 1433647) (lf 1712335) (lf 9224480056518695862450) (lf 1925187)))) (node (node (node (node (lf 1335429) (lf 139652339056726) (lf 1335429) (lf 1335429)) (lf 8781505959783715618958) (lf 14295916691) (lf 16980598971)) (node (lf 1187857) (lf 9224227824150620029082) (lf 15101305051) (lf 3227925)) (node (lf 1532059) (lf 811075) (lf 55531981545509) (lf 3318163)) (node (lf 101716168335525) (lf 5436448837) (lf 17114718439) (lf 1597608))) (node (node (node (lf 11074117765) (lf 16912449643) (lf 11074117765) (lf 11074117765)) (lf 11879686289) (lf 9003002017000365523092) (lf 9445872513900345131196)) (node (lf 10403111059) (lf 139100906021045) (lf 53332690034775) (lf 3227941)) (node (lf 12819030159) (lf 125908377247941) (lf 61029942616135) (lf 3219847)) (node (lf 1433773) (lf 15906480269) (lf 140753462198480) (lf 125356405981236))) (node (node (lf 11208417415) (lf 32988906012692) (lf 14564384981) (lf 9445881521099734106334)) (node (lf 12147925125) (lf 8523358271) (lf 140202833862863) (lf 3277117)) (node (lf 1368227) (lf 118211393151111) (lf 1108012517094375590) (lf 139647641436176)) (node (lf 4094009357) (lf 14966972615) (lf 2007251) (lf 139650862661696))) (node (node (lf 9731940485) (lf 3355754518) (lf 14832853147) (lf 1157564759124213952)) (node (lf 14429642899) (lf 35738289143856) (lf 53332622835744) (lf 3195211)) (node (lf 125906229502117) (lf 876621) (lf 13429720636300764741676) (lf 15033720928)) (node (lf 4228243495) (lf 1712333) (lf 16443547861) (lf 17046683715)))) (node (node (node (node (lf 1597575) (lf 15772418144) (lf 1597575) (lf 1597575)) (lf 1369121227842879504) (lf 1744981) (lf 2072701)) (node (lf 792713258540826760) (lf 68723570860085) (lf 123709890928845) (lf 3227927)) (node (lf 14698373275) (lf 1859779) (lf 486445941139456068) (lf 3342691)) (node (lf 101716705222821) (lf 7315497029) (lf 17114718383) (lf 15302197348))) (node (node (node (lf 13221798021) (lf 139654889193596) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 51682885648454) (lf 9445872510601273245884)) (node (lf 46732801122309) (lf 12953559213) (lf 69825498701903) (lf 3260711)) (node (lf 122058542629014) (lf 1630279) (lf 61029808365607) (lf 9663963152)) (node (lf 1532079) (lf 6376005711) (lf 140753461969072) (lf 138550545711156))) (node (node (lf 9731907719) (lf 103915996881045) (lf 15101272277) (lf 9445881518900173848766)) (node (lf 14295408773) (lf 11732696719620923932718) (lf 14967070935) (lf 3277119)) (node (lf 29140078338053) (lf 14564253893) (lf 1925227) (lf 12080930868)) (node (lf 11879686285) (lf 14966972559) (lf 2023635) (lf 14362894422))) (node (node (lf 11610988677) (lf 12416622761) (lf 53332555817045) (lf 3227907)) (node (lf 14564139159) (lf 35738154827808) (lf 1013431976714764496) (lf 3342667)) (node (lf 8412526040113556504708) (lf 745539) (lf 15906676909) (lf 15436374118)) (node (lf 7449600047) (lf 1843409) (lf 17114783959) (lf 125358553464916))))) (node (node (node (node (node (lf 155655) (lf 139652204838996) (lf 155655) (lf 155655)) (lf 16040468655) (lf 6107603027) (lf 8389615675)) (node (lf 9731956871) (lf 4094124083) (lf 68725987057741) (lf 3326211)) (node (lf 118759605059732) (lf 1153027620231151792) (lf 1859683) (lf 3178845)) (node (lf 96218610196615) (lf 1695939) (lf 139104127590573) (lf 16912449571))) (node (node (node (lf 2483200005) (lf 15772450916) (lf 2483200005) (lf 2483200005)) (lf 12953460911) (lf 46734747664404) (lf 68727664902204)) (node (lf 1543675923) (lf 11658630518499585720364) (lf 16980386013) (lf 3293467)) (node (lf 103364428988556) (lf 11953940561512599404548) (lf 1099008066820260036) (lf 3211631)) (node (lf 792726454291169416) (lf 14832771277) (lf 9372022478413690945710) (lf 17047027838))) (node (node (lf 4765048839) (lf 417811) (lf 8191327264458147414166) (lf 69826438225983)) (node (lf 14295408787) (lf 16980091061) (lf 12913288357382577635406) (lf 3244331)) (node (lf 158336117121040) (lf 12027736546106338197510) (lf 468430992672604198) (lf 13087408144)) (node (lf 1417261) (lf 7449862223) (lf 811091) (lf 117660629778496))) (node (node (lf 9731907717) (lf 9002857884217955877012) (lf 6376104027) (lf 17249067233)) (node (lf 5838659591) (lf 17114341567) (lf 17114587343) (lf 3293509)) (node (lf 99517413531813) (lf 972891882010476680) (lf 1941739) (lf 1335363)) (node (lf 12684992653) (lf 53331750395921) (lf 1859795) (lf 15435874371)))) (node (node (node (node (lf 548883) (lf 14362173526) (lf 548883) (lf 548883)) (lf 12819226767) (lf 102157552558725185994768402) (lf 114248139091603012690067514)) (node (lf 13892706439) (lf 12819341499) (lf 12839492372788973043788) (lf 3211535)) (node (lf 155035032051730) (lf 565315) (lf 1876069) (lf 3211615)) (node (lf 8486285992611741450374) (lf 1925339) (lf 69826438291503) (lf 12080971828))) (node (node (node (lf 10000343173) (lf 15772467302) (lf 10000343173) (lf 10000343173)) (lf 11879686313) (lf 8117540287063797563540) (lf 141304224653501)) (node (lf 3025491222364862709779) (lf 12953559227) (lf 16980353229) (lf 3244321)) (node (lf 120958896734348) (lf 15369674949) (lf 9003074083391570215076) (lf 3342703)) (node (lf 385059) (lf 13758931085) (lf 17248919761) (lf 116560312827956))) (node (node (lf 13355786375) (lf 1482805) (lf 9076798001593970114710) (lf 69826371108926)) (node (lf 1220741) (lf 4362592315) (lf 123710025162959) (lf 3178801)) (node (lf 417827) (lf 14430036103) (lf 1108016365720846534) (lf 126453501706256)) (node (lf 4094009381) (lf 14966989007) (lf 2023669) (lf 12885778496))) (node (node (lf 1187977) (lf 4228177943) (lf 8255168603) (lf 17249050817)) (node (lf 1237127) (lf 1581121) (lf 53332689952801) (lf 3293511)) (node (lf 125906229469349) (lf 118761216049288) (lf 1941613) (lf 14362001443)) (node (lf 3288719399) (lf 15101206735) (lf 16980549861) (lf 1925315)))) (node (node (node (node (lf 1597573) (lf 125359358771296) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 14698602707) (lf 17114816731)) (node (lf 2951695233922430500872) (lf 1548349) (lf 139103053766869) (lf 3293461)) (node (lf 1794203) (lf 1614019) (lf 59930430971973) (lf 3342687)) (node (lf 92919941079177) (lf 6241787981) (lf 16040911055) (lf 14228455508))) (node (node (node (lf 13221601413) (lf 16913358972) (lf 13221601413) (lf 13221601413)) (lf 106114751733905) (lf 9003002018649834291348) (lf 9445872513900345000124)) (node (lf 7748434236364146507923) (lf 16980091067) (lf 69825498701915) (lf 3309861)) (node (lf 14966841495) (lf 117111747289221) (lf 61029942616103) (lf 3277179)) (node (lf 1417379) (lf 8707854109071898083468) (lf 140753462198448) (lf 126455917625396))) (node (node (lf 13355901063) (lf 29140413874196) (lf 15101272279) (lf 9445881521099734106302)) (node (lf 14295408773) (lf 69823350956079) (lf 15101321423) (lf 3309885)) (node (lf 1466531) (lf 127008023044231) (lf 1108016365720617126) (lf 1376291)) (node (lf 7315365933) (lf 16040714439) (lf 2007219) (lf 14227767363))) (node (node (lf 112709673787525) (lf 4161060886) (lf 14967070875) (lf 3162371)) (node (lf 14429642887) (lf 35738289143840) (lf 53332488618016) (lf 3244363)) (node (lf 125906229436549) (lf 647235) (lf 13429788191944845393964) (lf 15301640227)) (node (lf 3154436111) (lf 14027432081) (lf 16443547829) (lf 17047249022)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 106114751783081) (lf 51132995624981) (lf 68727732019293)) (node (lf 936828446616682632) (lf 35738221977645) (lf 139103322218709) (lf 3277079)) (node (lf 10403094669) (lf 1613893) (lf 486445941139456036) (lf 3342697)) (node (lf 97318121808009) (lf 5167947789) (lf 16040714415) (lf 15436415078))) (node (node (lf 7231862348606289805445) (lf 434227) (lf 51682885648406) (lf 2089087)) (node (lf 1243022085866012676) (lf 139101174472877) (lf 69825364451415) (lf 3309863)) (node (lf 122058542629006) (lf 56630687948871) (lf 56631493189671) (lf 10939924496)) (node (lf 1925295) (lf 7449747535) (lf 140753327751344) (lf 139650057355316))) (node (node (lf 11342520455) (lf 6936804533563976614036) (lf 15101272277) (lf 9408965512754617893054)) (node (lf 14295670933) (lf 12953575611) (lf 17114587355) (lf 3350935)) (node (lf 55528894341157) (lf 14027382921) (lf 893035) (lf 12885426211)) (node (lf 15906250925) (lf 16040714383) (lf 2023603) (lf 15033172035))) (node (node (lf 13758472325) (lf 12953526441) (lf 68725987057755) (lf 3252619)) (node (lf 12416360585) (lf 106115691389105) (lf 1153045214564942040) (lf 3178833)) (node (lf 1368103) (lf 876635) (lf 16980484301) (lf 876579)) (node (lf 4058562945784431820814) (lf 15101206673) (lf 16577781975) (lf 126458065109076))))) (node (node (node (node (node (lf 286727) (lf 123159664394326) (lf 286727) (lf 286727)) (lf 12819226791) (lf 5704933395) (lf 8523833435)) (node (lf 11745239183) (lf 8254890043) (lf 68725718556749) (lf 3350935)) (node (lf 972878684649324680) (lf 1153027620231119024) (lf 6913040483) (lf 3244381)) (node (lf 127005338443943) (lf 1794255) (lf 9298226494919463764140) (lf 16912769148))) (node (node (node (lf 4630683653) (lf 138553766936676) (lf 4630683653) (lf 4630683653)) (lf 11879702673) (lf 414377900465750036) (lf 68727664771132)) (node (lf 1812111379) (lf 11658900736126696767532) (lf 139103053717709) (lf 3326235)) (node (lf 120956615032972) (lf 14295867589) (lf 1099008066820260004) (lf 3260783)) (node (lf 828755251310133384) (lf 15906513101) (lf 16040960209) (lf 105565196386356))) (node (node (lf 9597689991) (lf 12550840499) (lf 9076798002144061571222) (lf 69827176546398)) (node (lf 12147925139) (lf 16980091053) (lf 123710025195735) (lf 3260715)) (node (lf 1335331) (lf 14430101703) (lf 495453140528185382) (lf 116557896908816)) (node (lf 3288703013) (lf 7449731087) (lf 811059) (lf 123158187999296))) (node (node (lf 11342520453) (lf 9002857885867424645268) (lf 6241869907) (lf 17249067201)) (node (lf 1252047976952643590) (lf 17114325179) (lf 9371954918371161194702) (lf 3342661)) (node (lf 95119098552453) (lf 114362498449544) (lf 1958123) (lf 1597603)) (node (lf 15906349229) (lf 1513254010252525584) (lf 1859763) (lf 15436636262)))) (node (node (node (node (lf 9518817198302440767492) (lf 15772336214) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040583343) (lf 14430150867) (lf 17114833147)) (node (lf 13892968591) (lf 12685107355) (lf 123709890978005) (lf 3244303)) (node (lf 155037179789339) (lf 581699) (lf 59930162520133) (lf 3244383)) (node (lf 1035923583015338118) (lf 1053962173398220994) (lf 13503516619794991923246) (lf 12886278208))) (node (node (node (lf 11074084997) (lf 138553901154406) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 9003002018649834406036) (lf 139104127525053)) (node (lf 10134659219) (lf 139101174472891) (lf 9298167940976811344076) (lf 3326241)) (node (lf 12819062927) (lf 14295801989) (lf 1099008066820014244) (lf 3252619)) (node (lf 483375) (lf 15906611405) (lf 15906513073) (lf 117659824472116))) (node (node (lf 11208351879) (lf 33538661720085) (lf 123709622509781) (lf 572024230268092478)) (node (lf 1482901) (lf 69823350956091) (lf 140202833862871) (lf 3211569)) (node (lf 811043) (lf 15503777927) (lf 1108016365720846502) (lf 15771762704)) (node (lf 3020201997) (lf 16040730831) (lf 2056437) (lf 15772155968))) (node (node (lf 11342585993) (lf 4161159206) (lf 4501428942933745877018) (lf 141304224555201)) (node (lf 1761431) (lf 35738356260897) (lf 53332622934096) (lf 3342663)) (node (lf 125905424130181) (lf 647245) (lf 68726792429645) (lf 14362632278)) (node (lf 4228259887) (lf 14027448465) (lf 16980549845) (lf 16912449603)))) (node (node (node (node (lf 1204359) (lf 126458870415456) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 14430134419) (lf 17114816699)) (node (lf 114908697059465) (lf 35738222026805) (lf 14832853205) (lf 3326229)) (node (lf 14698111123) (lf 1630403) (lf 57731139018789) (lf 3162467)) (node (lf 101716705222823) (lf 7315529805) (lf 16040911023) (lf 14362673238))) (node (node (node (lf 11074183301) (lf 17046683755) (lf 11074183301) (lf 11074183301)) (lf 12953460905) (lf 1761367) (lf 9445872513899808129212)) (node (lf 1220629) (lf 12953559221) (lf 53332690001999) (lf 3211559)) (node (lf 104463940632718) (lf 125908377182341) (lf 57731273252903) (lf 3309947)) (node (lf 1532077) (lf 1695823) (lf 130857723101360) (lf 12080472116))) (node (node (lf 13356032135) (lf 32988905898004) (lf 15101272279) (lf 9445881521099733975230)) (node (lf 14295670933) (lf 8523341883) (lf 17114603743) (lf 3211583)) (node (lf 1859747) (lf 8486466157489704943750) (lf 7047274597) (lf 1376419)) (node (lf 11879686309) (lf 13893165199) (lf 2056439) (lf 14228676692))) (node (node (lf 11611021453) (lf 106115288703145) (lf 9224371956933029675162) (lf 3187075)) (node (lf 12416376969) (lf 292768064666468384) (lf 123709890961617) (lf 3260747)) (node (lf 6641602578041397330052) (lf 745551) (lf 16980484325) (lf 15302156388)) (node (lf 7449468967) (lf 15101206733) (lf 16443416757) (lf 117661971955796)))) (node (node (node (node (lf 1597587) (lf 139653010145376) (lf 1597587) (lf 1597587)) (lf 97318524493969) (lf 51132995510293) (lf 68727732019261)) (node (lf 936845489248256140) (lf 68723839311925) (lf 15101305045) (lf 3293463)) (node (lf 12684845205) (lf 55531042086981) (lf 468429893160960036) (lf 3178861)) (node (lf 101716705222793) (lf 7315628109) (lf 140203773452495) (lf 1376363))) (node (node (lf 1105927) (lf 3959857203) (lf 47834259308566) (lf 69827243663455)) (node (lf 1243039678052057092) (lf 16980123837) (lf 69825364418639) (lf 3326247)) (node (lf 122058542596238) (lf 56630151012359) (lf 61029808136231) (lf 11275468816)) (node (lf 1532067) (lf 6375989319) (lf 1007715) (lf 12885450816))) (node (node (lf 1122439) (lf 9002857885867424759972) (lf 1777877) (lf 17249067261)) (node (lf 117110136283269) (lf 140200686117051) (lf 140202699579599) (lf 3178821)) (node (lf 55528894275589) (lf 14564335813) (lf 909419) (lf 12886237248)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 2056419) (lf 15033983072))) (node (node (lf 13758734477) (lf 105565532881064) (lf 68725718605909) (lf 3260675)) (node (lf 14564139157) (lf 869299194305118384) (lf 1153045214564942032) (lf 3342673)) (node (lf 6912598055) (lf 12175328519692063703106) (lf 16980484269) (lf 1925155)) (node (lf 11879702695) (lf 1712273) (lf 2056315) (lf 14227955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10ea306c5630c19 0x18e241ec33d096e 0x1754133483f8956 0x3640b5825d84ba) (w 0x210e300864a9083 0x492422c4030879 0x1082423c1df03c2 0x70a424c6230b82)) (q (w 0x192a16fc2df05c6 0xeb4040484b8b82 0x18ec2e78636909b 0x18ee13c82608c6f) (w 0x137c221484f856e 0x174429748518bf6 0x1ac40b145298a52 0x14be00786750cee))) (q (q (w 0x194a429c2110121 0x9c242ac5db0bc2 0x132c1c748578b86 0x172421e485989aa) (w 0x10d42e9842c90b7 0x10d62f0842e885b 0x18c242ec23d04e1 0x108a42fc5ef0c1e)) (q (w 0x17ec22348618806 0x31c092486381de 0x3b401048658222 0x176c225486781d2) (w 0x13341a38445888a 0x37c197843090d3 0x21b6103818e90d7 0x1eca35dc7290d75)))) (q (q (q (w 0x1e3a437c7bb0aee 0x70a438c27b04f2 0x1502439c2dd05c2 0x117c3d648758a0e) (w 0x183c331863490ef 0x21ee06b842e90f3 0x4da43ec7330de5 0x183c31a487f85ca)) (q (w 0x135c33484fc9103 0x118422f87f89107 0x118422c8806910b 0x222622f87c2910f) (w 0x1122445c34b0aa5 0x1804323488d8696 0x10ec2e08646911f 0x224e193842a9123))) (q (q (w 0x1f1a44ac4030849 0x118440f489788c2 0x226e30086489133 0x112a44ec60f0c65) (w 0x112e2fd84e3069a 0x70a44fc5f710f5 0x5440b2816d104a 0x228e1a684449143)) (q (w 0x1804452c2d30c95 0x22a60c281c2914f 0x982455c5571029 0x8a40e148ad8bba) (w 0x22c611e8254915f 0x7d60fc81f504dd 0xc22459c3270859 0xfec28148b5846e))))) (q (q (q (q (w 0x22e616582f8916f 0x1a7a45dc5770c6d 0x9f43c646838d06 0x201234fc8710f4e) (w 0x1be245ec7bd01ae 0x6c41bf86c90e26 0x23062cd81c2917f 0x2242461c24904c1)) (q (w 0x821e3c3c3078e 0x59412e4891869a 0x231e1728306918b 0x1b2e0d886870d95) (w 0x10ea464c0d10205 0xb9409f48cb9096 0x59416f8300919b 0x17c431a48cf8572))) (q (q (w 0x184c0e148d1858a 0x218e271886291a7 0x23563cb827b0f5d 0x1eb234dc72f0d35) (w 0xdaa46bc0cf01a2 0x1a8246cc3690746 0x75c0e146a18d0e 0x23762e9863491b7)) (q (w 0x15f431b48df8892 0xd3422448e1895a 0x9942f4843291c7 0x23962fb816d065a) (w 0x69a448c3171121 0x228a473c15102a6 0xb4c17c48e9898e 0x23b6268844491d7)))) (q (q (q (w 0x38408448ef869a 0x23ce303864a91e3 0x109247ac5770b65 0x1b240d848f78b92) (w 0x23e626b85008d93 0x169247dc1890351 0xea41c743d587aa 0x140428183d308e2)) (q (w 0x106408b847687a7 0x233626b88cc822f 0x219a47ec84b0879 0x23fe077876f0fb6) (w 0x219e3eb876b10cd 0xc22480c2370351 0x12a44594903857e 0x241e0368102920b))) (q (q (w 0x189a484c3370861 0x12c4452490b8c02 0x243e169826e921b 0x1b02488c0cd0215) (w 0x2fc0d886910e62 0x2456196852a9227 0x1c9230cc6190bd5 0x163c392c37f10fa)) (q (w 0x24663078652922f 0x1b1448dc72f0cf5 0xb0c0e1491d801e 0x246c37a491f8566) (w 0x94248dc37f001e 0x1cbc37a4921847a 0x249625c843a9247 0x11da493c14109e9)))))) (q (q (q (q (q (w 0x1492494c1150932 0x171c137492b8b06 0x24b611e826e8b8f 0x24be15a82c70385) (w 0xa441754931825a 0x1a12499c13f0272 0x92405a46858d0e 0x10842e2851a8d0f)) (q (w 0x108418e8524926b 0x230e06388c2926f 0x188a053c0a70219 0xb4c49649398c02) (w 0x24f627186529277 0xe3a49fc4030875 0x16ec2da83cb0b02 0x7742d94941862e))) (q (q (w 0x16cc2c389438b76 0x251e30b81c2928b 0xc2418382bb10e5 0x19f433d800e9293) (w 0x19f6089813a8cf7 0x188a4a5c6cb0e59 0x61c0e1494d8736 0x247648e81b0929f)) (q (w 0x188a362c6c50361 0x146a4a8c4230b82 0x1bd41bf49538b7e 0xb0415881c28deb) (w 0x189a4aac7cf0583 0x256621089578b82 0x185426e811508ed 0x25760ef826092b7)))) (q (q (q (w 0x243c4afc5c31149 0x258e039812c92c3 0x149a4b2c1130525 0x170c32549678b0a) (w 0x19dc33a800e92d3 0x19de2b589468ceb 0x19524a3c31d0841 0x100c492496b8c1e)) (q (w 0x25be11e827292db 0x10fa4b8c3370a55 0x44409449738b92 0x25de03b809e92eb) (w 0x25e612985c30c4d 0x1e92351c7310d45 0x19724bdc7970972 0x18c04e497d85ce))) (q (q (w 0x260603580a092ff 0x4a24c1c4ab085d 0x2dc2114985822a 0xdfc43e870c930f) (w 0x25fe039897e90fb 0x25f24c4c28f0591 0x824048497d8c2e 0x262e038810a8413)) (q (w 0x13ea4c0c2391301 0x1a41b6498d89a2 0x16ec1d385b4931f 0x15042df864e9323) (w 0x178c0eb825e8c9f 0x4f24c9c1dd0c66 0x21c0504995811e 0x266603b812c932f))))) (q (q (q (q (w 0x70a4cdc0b704c1 0x195a156c2ad0576 0x5e412f499d89ae 0x22fa4cfc1b7048e) (w 0x15124d0c58b0b1a 0x12c08449a38b8a 0x269e1f88502934b 0x1ee442c49a98942)) (q (w 0x8c443948598f56 0x14024d5c3030612 0x133428049ad89a2 0x1a448849af87da) (w 0x42401681049223 0x26ce23c842c9363 0x10fa4dac0cf04b9 0x129431a49a39346))) (q (q (w 0x26e618e851e936f 0x26ee016802f04b9 0x18ca4dec1130251 0x80446d49bf8aee) (w 0x2706026855291b7 0x984133824711b5 0x22c09f42678612 0x270e06b843091b7)) (q (w 0x97a4e2c0310a55 0x154a4e3c5d10bce 0x179c13149c98bf2 0x103c4e145e78ba2) (w 0x1a1400749cb8bee 0x27362fc854e8d0b 0x16f24e7c5fd0aa5 0x141c2a149d187f6)))) (q (q (q (w 0x27561a7836a93a7 0x15124aec95d04c5 0x19dc32a49d78a0e 0x10c4196817893b3) (w 0xfec1b549db84c6 0x15e4194852493bb 0xaf415781c293bf 0x278e1a789dc93c3)) (q (w 0x196c32b859b0ced 0xdfc49186e093cb 0xb9c32b46e1864a 0x18ca491c6770386) (w 0x98413385e30aca 0x196a133c2b90606 0x5e232cc6590bae 0x214a0bcc03303c2))) (q (q (w 0xd4426465b87ba 0x8260278208909b 0x16920bcc15102f1 0xc5c1ab45a58ace) (w 0xce618a833886af 0x62a429c45510d1 0x54c0c7418b82a6 0x6360a9818c831f)) (q (w 0x5da2c3c5650b0d 0x5440bd417782a2 0x21a60a9886c82f7 0x272a1eac56707a9) (w 0x33c427486d88a6 0x15d62ae8574909f 0x60a2b9c55d0ae5 0xc4420641838296))))))) (q (q (q (q (q (q (w 0xc961868324881b 0xd121a1c30f0685 0x5240b04345861e 0x16462af859082c3) (w 0x163a191c30d0645 0x1584284458f8abe 0x58e0a481628a13 0x23ea225c0f50895)) (q (w 0x1d7c4aa48fb80c2 0x24562f9891492ab 0x25c24b3c5ed12cd 0x17dc4e149718be6) (w 0x264e16189929387 0x25021e9c31507a5 0x6fc4cf49418372 0xf1e25f83c6933f))) (q (q (w 0x233a4d0c55f1341 0x52429748cf82a2 0x1a06340800e8a5f 0x3a33cc679001d) (w 0x1b040d8400f8cfe 0x1b0636181b08cff 0xdfa0d8c6c70361 0x1bcc1bf46c38de2)) (q (w 0x1bc637b837e8d8f 0xdfa379c6f906fd 0x1c0c206437f8df6 0x1036380840c8def) (w 0x142237cc71b0a11 0x1c5c28446fb8e32 0x1c0639a860c8a13 0x1832381c7390c19)))) (q (q (q (w 0x1cc433f460d8e6e 0x1b0e39886c28cff 0x1422206c7310819 0x1ccc33c45098e62) (w 0x1b0639986c08cf3 0x1a4a363c7330d8d 0x1cbc35946938e5e 0x1ae639786b88d67)) (q (w 0x1c9a375c72f0dd5 0x1ca437147178e52 0x3e394800e8dc7 0x1bc20d8c7290361) (w 0x1c4c34a46f18e52 0x1a9638986a48d2b 0x1bb2372c7130dc9 0x1c4c38846ed8e26))) (q (q (w 0x1a0638986808e23 0x1a9a379c7130de5 0x1b7435f46a78dba 0x1a5e36e86968d7f) (w 0x82357c6dd0d5d 0xe1401046dd8fda 0xc6618c8020870b 0x8218ac3150041)) (q (w 0xc2c01047138ec6 0xc5e18b80208617 0x8218dc31b0041 0xe2c01043838706) (w 0x1c663c980208717 0x8238dc7e30041 0x1f0401047278fae 0x1cbe3f880208e53))))) (q (q (q (q (w 0x82398c7f50041 0x1f9c01047338fb6 0x1cde3ef80208e6b 0x8239cc7ab0041) (w 0x7c1c740218e8a 0x1d163b3838e803f 0xe3a00ac015071d 0x1e0c3a2401b8036)) (q (w 0x1b763c186dc871f 0xc2a389c1470e25 0x55c18d430b8eca 0x1be60a786f88637) (w 0x142237dc14f0df5 0x1d5c38c4509829e 0x1c6e3bb871a8e33 0x1ca2393c76b0e4d))) (q (q (w 0x1e1c39747298ebe 0x1cc63c587308e5f 0x1cd2399c76f0e65 0x1dcc39b47358ef6) (w 0x1ce63ad87388e6f 0x264a010c73d0041 0x9dc467473d8be2 0x18a42b6852c8e8b)) (q (w 0x90411f891c8ec7 0xfec198836c8ecf 0x1324269801a8f27 0x1f0611e82528f57) (w 0x1f5e0b6824904c5 0x98a3edc5930b69 0xfb427c47df82d6 0x104c18a47e389a6)))) (q (q (q (w 0xc1a3f3c42d113e 0xdc12f42e385c6 0x70c3f6c99f048e 0xc24181873d0402) (w 0x5e4096473d84ce 0x101448d417984ba 0x56428f47f1880e 0x108405b85c504ba)) (q (w 0x23dc12947f58852 0x18d40ee88d2919f 0x183c32b41dd8c6e 0xae42f8873c91a7) (w 0x91c3f682608e7b 0x8bc11181c28fdb 0x8be16582fe8447 0x2592479c4b511e5))) (q (q (w 0x105449448f7848e 0x2d248dc61109b6 0x444124841701e6 0xe6c2144929818e) (w 0x264e122827092cb 0x13c24cfc0b70849 0x234a4e5c47b096a 0x234a4f3c5fb09c6)) (q (w 0x184c31a49e98bf6 0xaa40d886d293d7 0x138c17289e88553 0x114421749e98cc6) (w 0x192a4f7c0dd13db 0xebc31a49f18962 0x224e253889293e7 0x5400d801f0e51)))))) (q (q (q (q (q (w 0x27de2e1826e93eb 0x20e400a801b0e61 0x1cc03280a293f3 0x27ee33188d280cb) (w 0x1dd24fec2e50609 0x27fe0a4814f0a3a 0x20ca500c0f51145 0x280e2ae85630c4a)) (q (w 0x1b6a368c6d10549 0x281614182db0362 0x27ba503c5630c45 0x172a4f7c40f0bee) (w 0x13842224a098486 0x283630286269417 0x1922435c5f710d5 0x1082507c1ef03e2))) (q (q (w 0x1932508c311061a 0x15d2509c1ef03e2 0x28562ae86c30e3e 0x7bc0f689f7141d) (w 0x27f633389fc93ef 0x1bf2366c67f0d99 0x110a37ec3e70d86 0x1b9a50bc5fd0696)) (q (w 0xc3401383230d0a 0x103c22884468647 0x286e32f89189433 0x54c2b3820b123d) (w 0x7bc0f68274943b 0x281e2ae8a06943f 0x24d2510c1c90c51 0x2832511c56f063e)))) (q (q (q (w 0x10c2a24a258532 0x7c40f689d2944f 0x28ae283851c9453 0x108c214831f0fe1) (w 0xf142a04a2d9422 0x1045134a2f877e 0x273e1a589ce944f 0x146a518c5930b75)) (q (w 0x19b43df4a338a0e 0x2ac2064a358fde 0x27b2206c41d08ce 0x157c323441d881e) (w 0x182432549ed8ac6 0x19b43e942cf859e 0x107c1914a378cbe 0x1f44333883a8647))) (q (q (w 0xe7c28d4a37946e 0x28ee1a5854c9473 0x141c5134a3d8b26 0x28fe1ff8366944f) (w 0x12ec27983bd0c8d 0x144628885ca9483 0x254c312461d8c3a 0x290e01d831492a7)) (q (w 0x5400f801b0e35 0x291e1cd837e948b 0x1972510c1cb1441 0x11444464a498b26) (w 0x2dc0944a4b881e 0x290e0a88a42949b 0x192a4fac7cf13e9 0x158428d4a4f8976))))) (q (q (q (q (w 0x18243244a518aba 0x286650c87d494a7 0x227252ac5991231 0x295e2f882c30afe) (w 0x27a52cc3a90079 0x220252dc08907de 0x29762f888818cbe 0x212252fc01f062d)) (q (w 0xc12530c393072e 0x199c17289e50462 0x1bcc390857294c7 0x299e396858e94cb) (w 0x153a534c2a11239 0x197c52b4a6b8b26 0x5400d873294af 0x1972536c80f003e))) (q (q (w 0x25744ed4a6f8bbe 0x21ac2fb82490196 0x276e16788be92bb 0x18e2538c4050841) (w 0x257c1384a738c26 0x89416f89d892bf 0xf7a4ecc6670462 0x103c50b43df87d6)) (q (w 0xd2c1b54a7588a2 0x29e6309863294ef 0x29ee21085150c45 0x18ca53ec5970aa9) (w 0x29fe0e1891f0afe 0x1bca540c01b1485 0x27e2541c4bb096a 0x20124fcc839003e)))) (q (q (q (w 0x138c3f94a8589c6 0x2a2624184f0950f 0x70a545c3e509e9 0x97a546c231044a) (w 0x98a547c15502a2 0x2a341804a918bc6 0x2a5615b825c9527 0x297a54bc2b7151d)) (q (w 0x21aa52fc347069a 0xce41b44a99881e 0xb4c4af4a9b91b2 0x1534105818a92bf) (w 0xc41b1418b8aa6 0xce41b1420b86d6 0x2a7e0658430953b 0x2512550c4170631))) (q (q (w 0x129c42f4aa38b32 0x21c04f4aa58afa 0xba432a4aa7844e 0x1fb45494aa98b36) (w 0x5fc4a585908fdb 0xb4451482f89297 0x2a4e50887d49453 0x692555c4e30cb9)) (q (w 0x28bc2794aad82b2 0xc943728720945f 0x75401386e58ae6 0xc7c42447218846) (w 0x1b3410d48498ade 0xb440bf826e8d9b 0x2ac60c08272955f 0x2ace2a081810685)))))))) (q (q (q (q (q (q (q (w 0x2ad61de83b90a81 0x164c2db4a2f945e 0x2ae610c82fa956f 0xcfe19f81810a89) (w 0x6aa55dc4d90885 0x164c2a64abd82d6 0x28f62fd8a3c957f 0x982560c29f0c49)) (q (w 0x33c1304ac38572 0x13541f48500958b 0x4e41068090958f 0xf5c1ab4ac98276) (w 0x30c02f87189597 0x42a566c1050212 0x99a567c06901a6 0x3b438c42678be2))) (q (q (w 0x12c421d4ad181d2 0x2b562bb863095a7 0x276256bc1110e31 0x27024ecc5f90b26) (w 0x15e42de49c18096 0x2b6e075871895b3 0xc6256ec66312d5 0x92438c4adf80be)) (q (w 0x2b8e031871895c3 0x1c62572c0ed0211 0x12c45004ae781d2 0x2bae2fa826095d3) (w 0x2bb608280490215 0x29ea577c667118d 0x179c2954a7b8c02 0x2bce1f0836695e3)))) (q (q (q (w 0x2bd633a86df0649 0x149a57bc0770145 0x1c6257cc57b02e6 0x195a57dc0c1019a) (w 0x142c293465785d2 0xafc255887895fb 0xf261e383c895ff 0xab2580c40f0855)) (q (w 0xb941818659040a 0x288417d4b039292 0xfec2804b058542 0x52c0a6826e960f) (w 0x22d613b88b49613 0x10ba585c2d30fe5 0x2842586c42b0072 0x2c41854b0f8906))) (q (q (w 0x249432b87f29623 0x196232bc311061e 0x84409f4b138b36 0x2c4258bc659162b) (w 0x9f43c84b1181aa 0x2c6e58787d49633 0x164c3f285570a81 0x18043f986530b12)) (q (w 0xc4c188830f0b96 0x118427e4b1d8fc2 0xfec22a84f8963f 0x2c8e22f842e9643) (w 0xbd2592c1b10e01 0x18c414a865f1616 0xff427d4b0b8c72 0x2c9e13d879087fb))))) (q (q (q (q (w 0x15243f285f91491 0xc4c1ba830f0b22 0x1b2c39685498fe6 0x1fa43b08b051653) (w 0xb3416982d10596 0x18c22f81029657 0x2cae59581410e86 0x8640e180870e85)) (q (w 0x2ca43f58765038a 0x2cac275862105f6 0x44c088813f0616 0x9b425885cb0bfe) (w 0x10fc21d80e104d2 0x1fa43b08311061e 0xb4c16882cb0626 0x24c2594cb11059a))) (q (q (w 0x1fac3b28073010e 0x19742ed8b229263 0x196a591c5ef0c1e 0x38421f4b2b9262) (w 0x2c8c595813f165b 0xc3c08884ab0616 0x1fcc58882cb0622 0xd242a64b2385a6)) (q (w 0x1fba595c5f90b3e 0x2c8e3ea8b291646 0x12ac16289630615 0x2ca60a087430222) (w 0xc441878ad31645 0x1c0438b85489647 0x12c4134826d0b96 0x1fbc307893f087e)))) (q (q (q (w 0xb343f98b23161e 0xc3c16582d105a6 0x15261bd83130622 0x54174808f027d) (w 0x4b403d807d0386 0x44c08882950616 0x1fcc25880e105ea 0x24fc21f847909d6)) (q (w 0x225405b8a93124a 0x1fac3b2830f0faa 0x1c5e2a4830d0622 0x183c2f7865f0c69) (w 0x2c8e17a82950956 0x2cbe13d816d04b9 0x2cc62fc85930ca5 0x2cce188830f1249))) (q (q (w 0x2ccc3f98b230e2d 0x87c4974b358a92 0x40404d812d04fe 0x384031893100e6) (w 0x444255885d0616 0x50459487430f52 0x15243f58765166a 0x4543df87171622)) (q (w 0x28840f689128137 0xbcc129860509d6 0xa7c49685cb05ea 0x1fa43b08311047a) (w 0xe189800d0006 0xc2c0318b270201 0x2c440a087430222 0x1e4413d88409227)))))) (q (q (q (q (q (w 0xbd414a81110616 0x38400187a91226 0x26c3f7843f0876 0xc3c2a487170836) (w 0x26e3df81150622 0xa5c2e581ed1649 0x29743d4823d125a 0x18f45918a9308f2)) (q (w 0xc4c3f487610622 0xbd40e4829506f6 0x1b121bdc7ef05f2 0x217414b80e70d36) (w 0x3400487e90ec2 0x1fa43b082a88013 0xbe40e489f70012 0xa1c504400d85ea))) (q (q (w 0x9922a4c3130622 0x21b4494823b1486 0x1f5446b85cb0bee 0x2458786010f52) (w 0xc4c18889f7001a 0xbe40e482950fb2 0x218a006c2f50a92 0x1f5434dc40f08a6)) (q (w 0x1fcc1bd8b0f0e2f 0x40a006c7d9001a 0x334031837b88b2 0x5043a181110616) (w 0x1a4081491381de 0x218c05b84170632 0x1d9450c8459084a 0x17ec077830d0622)))) (q (q (q (w 0x3416987f3150e 0x1f643df87dd1226 0x52006c7dd0136 0x134442984fb07e2) (w 0x13ea04dc45701de 0xc2a489c4cd07d2 0x28ea04dc7eb0136 0x1c43c849318bfa)) (q (w 0x26c05880b30206 0xc3c21f409b88ae 0x22543ea4a098622 0x1a408180b701aa) (w 0x1e4250cc30d08c2 0x38450c4a2180ce 0x3404d87d91412 0x444185409b822a))) (q (q (w 0x6442a7409b8136 0x7c00a830a9433 0x2c8e33288f89527 0x36006849f0135) (w 0x1f54593c4791421 0x3604d800d1653 0x1f5204dc32d0861 0x412593cb27093e)) (q (w 0x40259ac0b308be 0xc441878b2d1442 0x2ca45888b350616 0x114c510810a965b) (w 0x2cd41858b2d0fb2 0x172a596cb291622 0x2c645964b358c02 0xafc31b4b2d801a))))) (q (q (q (q (w 0x12c43318b02966f 0x249421d87ef0fe6 0x11643ee87d9161e 0x1fac3b2830f08c2) (w 0x1e4413e87d50622 0x199c11b88c69673 0x2ce622f8b389677 0x41a59ec27d0209)) (q (w 0x2cf43c84b3f80e2 0x10b4197830b0166 0xc2a588cb391622 0x41408580b31442) (w 0x22362fe888c9443 0x3459c8b191441 0xc4458887d5133e 0x36596800d061a))) (q (q (w 0x28862cc84e50cb1 0x2a7241fc5ef107d 0x1acc0b14a9d8416 0xc442ff85ca9623) (w 0xac0814b198626 0x2aa2596c0cd025a 0x1ac0804b3d8c1e 0x10bc1d484309683)) (q (w 0x110c02a84469687 0x2d1e1a98444968b 0x11225a4c5770a4d 0xcb42924b4b80a6) (w 0x2d3e11c85ba969b 0x94a5a8c4b9114d 0x3840814b53816e 0x2d56068845f1412)))) (q (q (q (w 0x1f54587865f0fdd 0x17c59987f316aa 0x17cc04d4b55801a 0x2d5e270801a8137) (w 0x1144449c5ef1125 0x241544b59881e 0xbd44fb85490392 0xb4c3f4876105f2)) (q (w 0x17bc06889828013 0x152620784530553 0xdea004c61b0011 0x15243ea8425016e) (w 0x240a0874300b6 0xc3418882ed0ce6 0x1fcc3ec80f109d2 0xc444cf81028013))) (q (q (w 0x1d0e02f837b861a 0x2d5a4c1c0f108b2 0xd345ac844508ea 0x260c3ea845308eb) (w 0x172a4c1c0f10fd6 0xc4c188899f847a 0x114c06b810496af 0x21cc17f4b5b84f2)) (q (w 0x1ea45ad8b1a96bb 0x260c3f7860116ae 0x1f6407880090f7e 0x3c423a40098fe6) (w 0x1164543844488eb 0x2431e80f1069a 0x260068b550fb2 0x40c15f804d11bd))))))) (q (q (q (q (q (q (w 0x109423c80b71672 0x2c3c3f7860f1422 0x17ec078830d0622 0x11d43f747178e2e) (w 0x2d6c3d48b570c02 0x1fcc07887eb08a6 0x17c08144758e2e 0x109405b8b390e2f)) (q (w 0xc3418884750faa 0x11cc00d447581e2 0x17dc44f83531686 0x12c43d4844501ae) (w 0x1fac30088a716ae 0xd4e229840f01e2 0xd4e1a985490fdd 0x1efc1a9869b0fe5))) (q (q (w 0x17413f435388ea 0x34162837b020a 0xc441868425016e 0x146c2ab87e486f7) (w 0x17b422487e106aa 0x237e189830d0b9a 0x183c5a2890d0fe5 0x237c31a85d70bfe)) (q (w 0x237246fc6370ada 0x3c41bd88df0bc2 0x1efc5088479001a 0x1f5458787ef08b2) (w 0x24006847506a6 0x24bc1658b1286a7 0x10ec25884eb05ea 0xc3c59987f31422)))) (q (q (q (w 0xa5418887eb0eca 0xdec59c87be86f7 0x4b40f481c286f7 0x173425881130cae) (w 0x2dc30786350876 0x18dc59988950fe6 0x1fac3b2830f06f6 0x106c594830d0622)) (q (w 0xdec58787ee86f7 0x3843a1437b8fb2 0xdee3ec837b1412 0x232223ac05d0f21) (w 0x117c23a87d501da 0x341a9837b0faa 0x138450040098012 0xdee2f68ad486a7))) (q (q (w 0x23ba23ac66f09f9 0x1f5232bc45701e2 0x1d0e05b889501a2 0x232632b87d9061a) (w 0x118446480ed0205 0x3400487dd00be 0x361f884fa8013 0x23261f8832906c9)) (q (w 0x16f246ec0e10275 0x5b413148df846e 0x260e10285b291df 0x1efc3f788a70fe5) (w 0x12c4338866b0cca 0x2a1e1fd84fb0a06 0x2b5606b832d0859 0x1f9a543c461150d))))) (q (q (q (q (w 0x35c197810700aa 0x92420b80b49637 0x6a594c0eb0186 0x2a1a474c85311d2) (w 0x6c5494a87964e 0x29e62bb8a789527 0x16e2549c7eb1525 0x3c45a34b278402)) (q (w 0x1e4e03487929667 0x3c41a688c911d1 0x2dc08148c980be 0x2ce6209809a91d3) (w 0x13ea5a3c50b0a55 0x17b44df44d589aa 0x2d5616982f2937f 0x196257fc5ef15fd))) (q (q (w 0x2b225adc3cd079e 0x40c02383d1012e 0xc4459a40978272 0x1c41b543d18626) (w 0xd960348364966b 0x2d7e2fe834b0aa9 0x9c25b0c4a309f5 0x2d125b1c23d05a6)) (q (w 0x124c23b4b65882a 0x2da614f825096cf 0x9c25b5c4171119 0x1e40514b6d81c2) (w 0xb144df4b6f87f2 0xfac2dd4b718c1e 0x16d25bac59d16e7 0x2cf25bbc5bd079e)))) (q (q (q (w 0x2de62fd8b3d8cbe 0x1b363f487610d99 0xd8a5bdc4ab0855 0x2df61a383eb065a) (w 0x16d25bfc1590a51 0x3ac1854b818b3a 0xd341854b8381e2 0x245c18449016a)) (q (w 0x15040ae894a970b 0x172c28f860513ae 0xdd4187855707a2 0xc343f487610622) (w 0x1efa1bac23d0626 0x199c16580038006 0x1f742588b1d0cba 0x14342ff823d150e))) (q (q (w 0xdd43f285930bf2 0xf465ab86010fe6 0x252e21d869b0fb1 0x106c188830f07a2) (w 0x1fbc5ab86010fe6 0xc3c4a543d18956 0x354484494b8622 0x103c2fd84471706)) (q (w 0xa484c5f308a6 0x2a1c3ee82cb05ca 0x282407080038276 0x252c25889090fb2) (w 0x18043f9841b0012 0x1f8425587ef16ae 0x3bc08143d187a2 0xc402f830a9213)))))) (q (q (q (q (q (w 0x114c594886d1212 0xc44187843b0fb2 0xc2a018c0d70012 0x2ca44358b831146) (w 0xc42588009081e 0xc2c20986869147 0x4e4081804700d2 0x228c3ec8a0901c2)) (q (w 0xc425880d70012 0xc61e887a908be 0xf4602e80670615 0x11e401884210fa9) (w 0x69a018c30d0622 0x1f5c1e846878312 0x9ec0b685f50356 0xdac1e78a929147))) (q (q (w 0x176c2f284110a9a 0x10b444f8b1b064e 0x155c3f2807108be 0x35c13d80310eca) (w 0x69c454830a9213 0x7641e88971048e 0x228c3eb85e704c6 0x24243f0816d165e)) (q (w 0x2c3c3ea80d70bee 0x1f743f5876504f6 0x2b52451c7ef150e 0x228c3c848a988be) (w 0x22a601888a89147 0x1f72484c4830841 0x227a4a5ca87161e 0x9ec13185e908be)))) (q (q (q (w 0x5642fb80d70062 0x1f8418683130a3e 0x1e444a587d51152 0x2e12451c7ef1146) (w 0x10b4217832f0baa 0x1f52454c40f0062 0x1f743f78b0f08be 0x238c185494b950e)) (q (w 0x22a406a80c51706 0x2c3c3ea840f1296 0x22a654387dd0fde 0x1f9419683750fc1) (w 0x22a42e685fd0856 0x2c3c3ea8031081e 0x1f743f788a30f52 0xa1bac94b150e))) (q (q (w 0x282421d80e10962 0x1f645ab86010fe6 0x228c3d48b0f06ea 0x24188830f0fde) (w 0x4a2001ca870fba 0x4ec174892f0e86 0x2418687eb0eca 0x24943f980030062)) (q (w 0x10ec2588a0901c2 0xc4454387dd061e 0xc342ab851a86eb 0x243c3f947438626) (w 0x9f423b87bf09b2 0x15540d5841502fa 0xfac2d385af1526 0x1c422c834b14ee))))) (q (q (q (q (w 0x1f940ac85fd0afa 0x1d0c29085ff0f22 0xc4c18683110b96 0x1f6400180310012) (w 0x16be2b6823d06ea 0x197c31b8b79125d 0xc01887eb0eca 0x10923a1c3750fb2)) (q (w 0x241868311149a 0x152400147e58062 0x1f52451c3750fb2 0x1b323f2c8a30fca) (w 0x9440a086cd838e 0x24bc0f582f505e6 0x1fac3b28b570c12 0x8f40018a870fba))) (q (q (w 0x16bc3a187f305a6 0x2cda3f2c7e5052a 0xc43f287bf146a 0x16be2d780030c36) (w 0x41a3f2c0d70839 0x1e4413d83d101de 0x16bc3d480091652 0x2a6a451c3750fb2)) (q (w 0x228c069830b069a 0x1f943c883d108b2 0x16bc3d485f11652 0xc01880090fc2) (w 0x4a2185c3750fb2 0x1f5421280b7058a 0x2418683110fca 0x17b41ba87d90062)))) (q (q (q (w 0x1b32004c0030616 0x24ec0a082f303da 0x28d41288b0b05a6 0x18e43188609052a) (w 0x1d0c5ab8b190fe6 0x1f7400487a9047a 0x17b430d8031150e 0xe001830b0aee)) (q (w 0x111a004c32d1601 0x111a018c41509b6 0x1794292430b882a 0xf461fd836c86eb) (w 0x4222d7c0c51671 0xb2c17946cd80be 0x15dc32f86308e87 0x16423ecc5ed0c1e))) (q (q (w 0x5f42a247e183ee 0x228e03881088fcb 0xfec454c07106d9 0x35c2fb826291c7) (w 0x25c623c86389297 0x17d40b680c304c5 0x28d62698a549413 0xce2526c1e102ed)) (q (w 0xeae1b1820b0756 0x19941c083ed1545 0x2a1e42d827294ab 0x6c00a801f0e4d) (w 0xb9c47b4a939002 0x70c33b82c111ef 0x1c9a551c233044e 0x2a8256ac0c301a6))))))))) (q (q (q (q (q (q (q (q (w 0x17f4222844706aa 0x304066872686ab 0xb34052891c9543 0x24761378aaf04e6) (w 0x2c060b6824704bd 0x22ba585c33d12d9 0x8842da48af843a 0x2c3e31b892f0b2e)) (q (w 0x2c660c382210351 0x153258dc403087d 0x11941bf4b1d8bf2 0x17f45254b29873e) (w 0x164c2fc85549497 0xb5c16c88be9673 0x2de601d817696af 0x96c0d581ff034d))) (q (q (w 0x24bc539425b923e 0x2ec3424a738386 0x120c4ac4b838172 0x176c330899c970b) (w 0xfc400d4b878bc2 0xa340e14b8987d2 0x18d431881e71717 0x943428b28971b)) (q (w 0x94431382530c4a 0xcc01581a0971f 0x1d9e3b382528057 0x2aea004c5f30011) (w 0x42a55dc5fb082a 0x4025c8c07108be 0x107c3e04b9380da 0x2c4658886c4972b)))) (q (q (q (w 0x2e0c5cbc46d0e05 0x14f42e58253108a 0x7443144b998806 0xdfc36484871737) (w 0x2ec05c8b830d02 0xefc5cc825304a2 0x2c6c29e85cb08da 0x2c925ccc8450806)) (q (w 0x11b45cc829d053e 0x2c6c201853d0b96 0x2e6c1284b25908a 0x11421f4b998546) (w 0xd125cdc0e504e6 0x12e447e4b9d8772 0x5345b44b9f85a6 0x1bcc3064ba18292))) (q (q (w 0x2e9603887549747 0x37e2fb80df0fbd 0x1c4a3efc4511531 0x21aa54cc0c301a6) (w 0x12c421e4ba788be 0xfec2db4ba98cba 0x25c64b884209757 0x52c4874bad8806)) (q (w 0x9ec3aa4baf829a 0x2ece2f482629763 0x1d5403888f104e5 0x96a478c14d0296) (w 0x149c2f389c700e2 0x17c43bf81470aee 0x1c4a12dc77502da 0x2ed600a801b003e))))) (q (q (q (q (w 0x23c62308bb111e1 0x22d615c88b50ea9 0x2ede20784510135 0x2ee62c985f912d5) (w 0xffc27981410e75 0x15dc4ff473b87c2 0x10e439d85b30ada 0x52c2a185450b12)) (q (w 0x155c12d473b829e 0x279c3b687550e76 0x1e245d888f10ee2 0x5340a582730596) (w 0x26fc11b87ec84b7 0x1dfc0a382b90602 0x1d723f6cbb10be2 0x183c16587ed04b6))) (q (q (w 0x2c2212dcb090f12 0x96c3bc8bb90596 0x2ebc3ae425b8f12 0x18e212dc25b116a) (w 0x142c51d47ed852a 0x279e37886f6916b 0x96a51dcbaf0f11 0x197c51d4bbb8cda)) (q (w 0x96e12d8bbb0eba 0x28ee32e85e10899 0x1dfc26d84e11769 0x53420185ca976b) (w 0x12e43234bbb829e 0x120c4304bbd8c02 0x2dc06b8769177f 0x117c5d281029783)))) (q (q (q (w 0x2f0e13d8b40974b 0x3845e2c0710201 0x52c0a68273178f 0x2f043aa827b1793) (w 0x1dc25e0c25b0f0a 0x1e22478cbc111e2 0x1e1425884cf114e 0x2f06478876d04b6)) (q (w 0xd3422288d91769 0x6ac110818f01e2 0x9ec0b68071034e 0x155c3aa877508b2) (w 0x2ed63bc88f10eda 0xcec2fd84e31475 0x1e2407082cb0b12 0x9cc58485430a8a))) (q (q (w 0x52c3bc8bb5175e 0x23c43b6814f029a 0x13d41dd84c4976b 0x189c20282ef09e2) (w 0x120c52485ff0b96 0x138c35087690e2a 0x1e2416580e70d36 0x1dc45d782731612)) (q (w 0x2c003814d0296 0x17f412d8785029e 0x2e478876d176a 0x3bc1aa8bb11361) (w 0x1db422b8bb5028e 0x2e0058bc111e2 0x1c4a1aac18714f9 0x2a6408044c5818e)))))) (q (q (q (q (q (w 0x23ec13980e100e2 0x8dc13b814d0296 0x2572478c00b0eba 0x23c43aa495d8826) (w 0x17d41558b0091e3 0x271438942ab84ee 0x12c2fa87d70bce 0xaac45781a30356)) (q (w 0x1d7413b877f028e 0x1312389c16d0016 0x68c0258713005a 0x5b415588af0356) (w 0x1d743bf814704ee 0x172a005c7550016 0x1ba43638603080a 0x10dc43687690686))) (q (q (w 0x1df43b08007029a 0x147c18e89ff0ade 0xf0412d87850292 0x155c0a785450a86) (w 0x23c43bc800b0eea 0x1c942c840078296 0x1d840d686010c06 0x1e144ff856f0efa)) (q (w 0x15142a183c104b6 0x2c3ba8557029e 0xb60a588f10ef2 0x10043b4845f1385) (w 0x1db401685cb1776 0x155c28f831d000e 0x23c43bc800b0eea 0x1e0a78149029a)))) (q (q (q (w 0x2e0038ba10eb1 0x1d72016c59916e5 0x1c4080800b04fa 0x5244588755016e) (w 0x1c3ac827301c2 0x251a005c14d0296 0x118445b414788f2 0x22c212dc66b035b)) (q (w 0xd0e00387590292 0x96a262c4611315 0x2c3c28713894a 0x1d865e487548e4b) (w 0xce42f685770c71 0x11e40968035075a 0xd620d831d0842 0x1de43ba85570e75))) (q (q (w 0x1e2432f8bb9137e 0x2c24139893b0596 0xa543aa827d0eba 0x5240a5876104a2) (w 0x172c2ff800b0f0a 0x1c943b8814f029a 0x2e20180070eb2 0x2e00580b70685)) (q (w 0xc0a0a7c33b1249 0x87c4cb43ad84fa 0x1cee03881028e4b 0x3841a180b71749) (w 0x1da40a6814b04e6 0x117c154400b8016 0x181c2e543438bc2 0x12361ca848c8ebb))))) (q (q (q (q (w 0x1d861fd845b0a05 0x29041dc85c11249 0x1dc61f084f28ed3 0xda23bac33b06d1) (w 0x3841394779863a 0x42a0a5c14d0296 0x2daa0a6c27d00ce 0xf3c2d2477d81d6)) (q (w 0x18c23bfc5b50b7a 0x11644464785895a 0x1f5e15f88e08f13 0x2e00584590ed9) (w 0x22c40a580b70e75 0x1c3ac800b0292 0xc4c37d40078eaa 0x52618986f88017))) (q (q (w 0x2ee20a5c3130a11 0x35c56a43138cbe 0x2622880088a13 0x1df22d7c45f0b5d) (w 0x19b43eb46f988b2 0x1d5633287e28df7 0x289a3acc55713ad 0x1154489476d8aae)) (q (w 0x1f5e2f68a788efb 0x2dc23c9c4610f25 0x11445be47e38cbe 0x22de2ae8b2890db) (w 0x2822478c5f51601 0x155c515491384f6 0x257600e895c9317 0x2322424c4871091)))) (q (q (q (w 0xe2452a48c988b2 0x1d1633187449363 0x29fa3f3c0d70fcd 0x17642aa49c38be2) (w 0x92448945518aa2 0x244e2438a228aab 0x2a6a4e2c48714c1 0x1d3201cc3690072)) (q (w 0xdfa4ebc74b0aae 0x2a024ffc47b0902 0x57c12a4a09803e 0x289e0038af49447) (w 0x2342515c6611231 0x9ba520c6110932 0x150a524c283050a 0x171e0f881ef0b8e))) (q (q (w 0x18da522c8251489 0x13e2161c57f0586 0x2cda52ac3fb08b6 0x9ec5624a618cc6) (w 0x3c4075873094f3 0x1b1c38684c294fb 0xdfc23f842094ff 0x2a060038685144e)) (q (w 0x2a66071824504e5 0x2b16243894d0841 0x1084313802714d1 0x2f2534c0070846) (w 0x2b5600386750d22 0x42a57ac27b1789 0x168432e4b0188ba 0x3b407487369613))))))) (q (q (q (q (q (q (w 0x2dae0ce810a9653 0x117c5b580710351 0x2a525b5c0d704f2 0x42a54ac27901ae) (w 0x117c13c80d7032a 0x2a5654a8b6b152a 0x147c28d81d10ae9 0x39456a4b6b8b8a)) (q (w 0x129431c4b7181c6 0xfdc25184fe96e7 0x2676172899c96fb 0x26525d0c2a10c4d) (w 0x7945c5499585d2 0x4e40938129041a 0x10407341e58276 0x1112106c27104de))) (q (q (w 0x191a026c049009a 0x19225c5c607097a 0x1bbc1a24ba590ae 0x2ec623c8422975f) (w 0x12fc45f4bb589f6 0x10ca5dcc007097a 0x13c25ddc5d10bca 0x24d25e0c4f3072a)) (q (w 0x1c4d049358aae 0x19d600386749343 0x19e2007c007001d 0x1c3f84679800e) (w 0x1a1600386848fe3 0x1a0233dc0070cf5 0x1c3644681800e 0x1b2e00386ca8d93)))) (q (q (q (w 0x19fa362c0070d89 0x1c360467f800e 0x6c600381b08d83 0x276a516c0071459) (w 0x1c45f49db800e 0xc8e0038322917f 0x2c92502c0071409 0x1c48e4b25800e)) (q (w 0x2d5e0038b56923b 0x2e3a3b3c0070ecd 0x1c5c14b8f800e 0x1e0038b109707) (w 0x2c4610a83e10b79 0x60a5e4c0c90e31 0x1c225e5c6810d7a 0x1b22246c48d0de2))) (q (q (w 0x1ac40b14bcd8d02 0x1bf410c88be979f 0x2f4e5c1837e97a3 0x19322bac39b0ae9) (w 0x11a45d14bd5897e 0x19325d1c5cb145a 0x6c39b4bd78972 0x2f6640d801f002a)) (q (w 0x2f6e2be83f30b65 0x16f25eec68506fd 0x22fa5efc3fb0aee 0x18a430286030ade) (w 0x79c0964be18c4e 0x54c4a74be383d2 0x12225f2c551129f 0x14ba244c6c30e0a))))) (q (q (q (q (w 0x1b0e1288253004a 0x22fc44d81f71259 0xa6c243847f16ae 0x29456a47058546) (w 0x12dc25986f497cf 0x2fae22f842c97d3 0x1e825f6c32f01aa 0x18dc41a4bef846e)) (q (w 0x2fc62b284790906 0x15a42b285f31699 0x2fce0688104969b 0x22c25a6cb4d1049) (w 0x159c50c4bf5816e 0x1bac1a24a198ad2 0x30408246eb8dea 0x2fe606286dc97ef))) (q (q (w 0x2c02579c33b15e5 0x1952580c06901aa 0x1a145d74bfb8bf2 0x2ff641f8834975f) (w 0x2de62938b790a49 0x4025ffc40b0b95 0x38c21e4c01819a 0x30c06986dc9807)) (q (w 0x301e1a784c5180b 0x302602a8051027d 0x302e029804f027d 0x20024d2c0531349) (w 0x100420185eb0bee 0x24ca2f5c5690ad6 0x6f4606c05500a2 0x304625c8440981f)))) (q (q (q (w 0x40c06680c1062d 0x305616288349827 0x23aa60bc49f09fd 0x23ae5f787cf042a) (w 0x20e42fc88b90cb9 0x159c10a856b11d6 0x2f0a45ccbef0f9e 0x9d43dc80e1019e)) (q (w 0x153c165817d125a 0x159c2b585f90cba 0x24c440748eb8ad2 0x1d3c47588390972) (w 0x15a42b388b90282 0x206c3d08bef0f9e 0x209445085269173 0x15a42b281c1037a))) (q (q (w 0x117c49f88009143 0x203c60880e11826 0x15442fe833b181e 0x1d3c03587830a9e) (w 0xb4c45c82f90282 0x8542b485671072 0x1e845f787cf1036 0x24c64b4826e91d7)) (q (w 0x20e416988eb02fa 0x22e65f787cf1172 0x24b414a89b50f71 0xb2c0be819705e6) (w 0x17e432e8a190a9e 0x15a42b3856b1172 0x1e845f787cf042a 0xa54602825c9173)))))) (q (q (q (q (q (w 0x17e432e82cb05e6 0x1f3c10a85670ad6 0x6440cb818917de 0x36418b48eb8f42) (w 0x173409d854d0162 0x8ec070825d04be 0x2d544878275052a 0x23ac41c82eb05a6)) (q (w 0x5f40c481970322 0x7040de87830ace 0x1f3c3d082150ad2 0x9ec603478397de) (w 0x1e842b387830aa2 0x17345b947839172 0xa7c0be88350a9e 0x15ac179892d052a))) (q (q (w 0x8542b485650ace 0x1972475cbef0f9e 0xb2c16988390bf2 0x1ee250cc5670ad6) (w 0x286445c878311d6 0x232a3c1cbef0f9e 0x22e62fc883905a6 0x20e2465c5670aa1)) (q (w 0x232c0be8b1d12c2 0x2fbc3e785690ace 0x2fe2465c7830962 0x200422f810701aa) (w 0x12c4543893f01c2 0x65c0cc880f0676 0x1e0c1a5834f02fa 0x153a475c7a11196)))) (q (q (q (w 0xd2c40788eb1172 0x1e0c25888cb0676 0x2fbc3e785690ace 0x50411c874e8f07) (w 0x2fbc3e7881b1173 0x20d414f87b89197 0xa544658b7314f2 0x15ac1698b5505f2)) (q (w 0x2fbc3e782150aca 0x29e2465c5dd0b9a 0x16c41b348eb852a 0x56428f831d12c3) (w 0x12c40388659034e 0x159c21f843d0676 0x1e0c41685070aae 0x5644dc84329433))) (q (q (w 0x200423c894b01ae 0x176c50c840312ae 0x1774475827b0a0e 0x203c45085570596) (w 0x173446588390bf6 0x1b72219c783105a 0x67408080ed01d2 0x9ec4a580d701be)) (q (w 0x12c432f86588bb7 0x159c2198835108a 0x177416585db1002 0x232c41c85fb101e) (w 0x1c406781008867 0x9ec21980e10bb7 0x10cc47582f28867 0x1f3c2e685dd042a))))) (q (q (q (q (w 0xa7c5fe443397de 0x255e2b2856b052a 0x1c0426184eb17c1 0x10f42e5833d08da) (w 0x60433d840b087e 0x1b1428387eb04e6 0x156c360870d0362 0x394136891c9373)) (q (w 0xb340ae815f1372 0xbcc17d825104a6 0x2abc10a87eb0ab6 0x1f3c3c1882d047a) (w 0x2e433d491d97de 0x2e6c4308421004e 0x200431c840308f2 0xa5c4ab86c5106a))) (q (q (w 0x247414a829d053e 0x1fac2b2855b0ad6 0x1e0c416823d155e 0x20024dccbef0f9e) (w 0xa7c4ab8835175a 0x56418e8251052a 0x26e441285270a4a 0x203c21987b9047a)) (q (w 0x173446588390bf6 0x1f3c2b485650ad6 0x51c31c443397de 0x20042f684030a4a) (w 0xa5414f8957106a 0x51e2b485650ad6 0xd5a465c1591241 0x11841b5810300aa)))) (q (q (q (w 0x4b4426809900d6 0x2e1405b84791036 0x20d4164889512b2 0x17cc2f6831d1002) (w 0x51c46585270a52 0xe240e081b9086e 0x1e0c12685690aca 0x21320a3cbef0f9e)) (q (w 0x11e405b812d0472 0x20d41648959119e 0x17cc2f6831d1002 0x6e446585270a52) (w 0x2fbc2b485650382 0x3ac36e41b9849a 0x2dc22c810701e2 0x5bc18e84790852))) (q (q (w 0x149431c819b033a 0x20d440085ed0a4e 0x6e414a829f12ae 0x15942b58147101e) (w 0x51e5f787cf0ad2 0x116403885b106d9 0x159414f88350c66 0x2fbc3e7856b052a)) (q (w 0x93c21441b9863a 0x18e423c81b90a3e 0x141c2ab85650ad6 0xa543c1882d104a) (w 0x255c400829f106a 0x20e20dccbef0f9e 0x28bc1778a4f10c6 0x1e0c4168bef0f9e)))))))) (q (q (q (q (q (q (q (w 0x10143f58a148383 0x704335881a9197 0xe7c31b84591196 0x109421485c108f2) (w 0x159428f851b049e 0x1e0c41685070aae 0xa7c41a829d052a 0x2fbc3e789571002)) (q (w 0x129433586368383 0x26842a048cb8aca 0xd8c0a089cb0676 0x197c2d8874f1072) (w 0x1fac2b286370472 0x141c2ab8bef0f9e 0xc7c18e8783105a 0x1d3c1f089269373))) (q (q (w 0x15942b382390b66 0x18ac50ccbef0f9e 0x206c22c89b908f2 0x6e42e981c11196) (w 0xa5c4ab88351002 0x1f3c14a829d053e 0x18ae0a3882517de 0x15ac1698aab1071)) (q (w 0x20e2465c2cb0ace 0x232c17949b996aa 0x1f3c21982150c56 0xb4c3e7462b97de) (w 0x2ec5114a4f97de 0x1b145b9c67b1557 0x1db4071823d155e 0x156c2b3856b1752)))) (q (q (q (w 0x20b45f787cf0fd6 0x2dca5d6c4030f06 0x9c45cd86c501c6 0x2004201823d155e) (w 0xbcc14e829712ae 0x20b410a87eb0ab6 0x2dce5f787cf0f06 0xa5c4ab8bad1001)) (q (w 0x20e45f787cf053a 0x203c5b982cb149e 0x18ac2198147104a 0x203c5b98a4f123a) (w 0x51e0a388250c56 0x3b4074816b0db9 0x33c0358bc3034e 0x9ec17d81410e9e))) (q (q (w 0x206c5f787cf042a 0x159c2b5865d09ae 0x1d0c0a387b90866 0x26e45f787cf042a) (w 0x18ae5f787cf042a 0x1d0e41285f51141 0x229444d858d1771 0x1fac2ad860105a6)) (q (w 0x1e0c4168bef0f9e 0x1d6421c82749143 0x120c23f84c2923b 0x9ac21f8a69067a) (w 0x1fac2ad85cb048a 0x6040bf8bef0f9e 0x5824abc783105a 0x188449a851d0642))))) (q (q (q (q (w 0x1acc38689570c3e 0x24740bf86c50d82 0x20b42ab85070ab6 0x1f3c14c82a10f06) (w 0x9ec2ed416197de 0x10f430fc0e10bb7 0x206a0b0c7b902c2 0x197425884d71512)) (q (w 0x15ac0b082cb05de 0x20e45f787cf0ace 0xa8414c89131142 0x17dc2f588351002) (w 0x2fbc3e785d50be2 0x1e0c41685570f72 0x56413d81a682c3 0x13cc40d45eb8f72))) (q (q (w 0x20e432e84b109ae 0x15ac16582d305de 0x9640d3470d8ace 0x9c4070827b0202) (w 0x18ac0b088eb0476 0x51c3dc880f0e86 0x102421d42598866 0xd9c37984b10676)) (q (w 0x20e41f08ab50cba 0xb34169870d0d92 0xe6c0ea82590596 0x17ac28f851d063a) (w 0x1fac2ad85670ad6 0x23ac11d8aaf0a0e 0x1d0c2ab862b02c2 0x51c3dc8783105a)))) (q (q (q (w 0x203c5f787cf0866 0x26ec03086dc84b3 0x23ac1248259033e 0x1d0c3158161052a) (w 0x51c3dc8433101e 0x7340ea851c80c3 0x33c077810082c3 0x1840a387b904f6)) (q (w 0xbcc14a89b484b3 0x9640cf819d1196 0x10cc0a387b900c2 0x1865f787cf042a) (w 0x232c16985fb1071 0x6762ab8b4c828f 0x67e14b829d0d95 0x1b41b5425993fe))) (q (q (w 0x3944d1443388b2 0x1843d045eb8682 0x3040748b4080c3 0x4dc32881388c57) (w 0x3b404e8101023a 0x1acc362411d810a 0x180c23f86228ca3 0x108c07088e88e1b)) (q (w 0x1112450c403108a 0x6640c648cb81de 0x15c5a5418d8096 0x15940c885268333) (w 0x17cc2b4c0610ad2 0x1d6419d89dc91d3 0x6f40c6817d08b6 0x20943c1882d00c2)))))) (q (q (q (q (q (w 0x1cb2475c7a111d2 0x7ec2c8891d8d96 0xbec17c828302c2 0x8542ad874f0282) (w 0x1d644e983c10a0e 0x2fbc3e788eb1036 0x1e844748825033a 0x1840be8783105a)) (q (w 0xbda475c7a10472 0x19144d08a150532 0x13cc0e88465073e 0xf8428f851b09ea) (w 0x5041b4836b063a 0x63410a87eb08be 0xcec2c58507037a 0x274c11c874f0eb2))) (q (q (w 0x5f40ce8bef0f9e 0x23ac474882500c2 0x6763d08783105a 0x67440d845b13b9) (w 0x23a441287590676 0x1840c6817d0f42 0x6763c1882d037a 0xfec1b58057031d)) (q (w 0x1e0c0de8061031a 0xbde0c8852880af 0x15a474c4790259 0x2e1202bc81b08c2) (w 0x17b418e8835053e 0x1d0c2b482f70f72 0x1842b2850d0f42 0x1f3c02b819d1002)))) (q (q (q (w 0x225440742f797de 0x200428f81c1049e 0x20942ab8507033a 0x7063c1882d05ee) (w 0x20042d88bf11431 0xc741b38057033a 0x63414a81c10ad3 0x20943ac833b037a)) (q (w 0x1840be8783105a 0xbea0e0c2f70ba6 0x8540e085b19172 0x7065f787cf00ae) (w 0x1f3c02b82150b61 0x2fa427745b197de 0x2e41b3867b07c2 0x108c18e8321063e))) (q (q (w 0x100c1a084790842 0x6e441a880f0c72 0x7042d88295053e 0x1fac2b2855b0ad6) (w 0x67440081bd031a 0x1f3c02b87590676 0x20b417b882517de 0x1e84030817d0f06)) (q (w 0x2bd402986dc8373 0x26431580cf007a 0xd9c0cb81410e9e 0x15c3ac833b0322) (w 0xbdc4128bef0f9e 0x1840c6817d105a 0x26618e81bd0f06 0xcec0de818d0ad1))))) (q (q (q (q (w 0x20b417b88250eb2 0x706030817d0f06 0x70444a8459101d 0x20040de818d0072) (w 0x20943ac833b033a 0x5f43c1882d05ee 0x6e43dc825d016e 0x18603081970322)) (q (w 0xbec04c8b851829 0x200410a8061052a 0x2fbc3e78057033a 0x15e3d081b90f72) (w 0x1932030c6010c49 0x11f44d0409985a6 0x67625c84ee831b 0x6e625d858b0c8d))) (q (q (w 0x706268844f09f5 0x70217bc76d0d01 0x17bc20e41c1893e 0x113e33c86ce883b) (w 0x26322b4c1f70d95 0x119431145b188aa 0x1c2424546cf8c06 0x116c27d47438de2)) (q (w 0x20961cc87428f07 0x1ada144c289021d 0x4fa416c1830d82 0x1db458d48b98412) (w 0x23ae2018ac48edb 0x2f0c080805d0121 0x33c13d8389037a 0x4120dec1bd1266)))) (q (q (q (w 0x204096493588c2 0x19bc2528b3692af 0x268e13d84c4931b 0x15c2b285671755) (w 0x71c128481b9036 0x5043a749b58d86 0x206c1f083ff09e6 0x15c2b285670b6e)) (q (w 0x257c07081bc9373 0xe2427484e705da 0x20e425c8437071a 0x21120dec7a11036) (w 0x2a5440089bb8c3e 0x12e43d081bd0f9e 0x9420dec81b1072 0x1b0433c829d02b6))) (q (q (w 0x7dc29f81830d6e 0x394425864d124a 0x257c49d82d301c6 0xb3c3f5855b047a) (w 0x1ee441c881b0972 0x38445c415b837a 0x24b413983ff0596 0x1c4480817d0b6e)) (q (w 0x15c2b283890ace 0x13a4273823d04fa 0x206c21b838d0712 0x1f3c3d081bd0f72) (w 0x19c600415b82b6 0x3b455e86dc837b 0xe26315806b1786 0x206c02b81410e9e))))))) (q (q (q (q (q (q (w 0x197c2da438d84f6 0x139e02b85650ace 0xe2613d80570711 0x22fa400c4851515) (w 0xbd40f78219059a 0x8663f5855b05f6 0x1b2c10b82d105f1 0xdfc10c82990542)) (q (w 0x26e425b84b31002 0x33c1c683890e9e 0x1f3c3d084e7106a 0x56c40d87eb0ab6) (w 0x15c57742198f72 0x1ee410c82790713 0x39433d421982b6 0x139e16686c4871b))) (q (q (w 0x197c32985cd0c65 0x1f3c13e83888e9f 0xe263d0815b1372 0x58a2f5c1810bd5) (w 0x1b1424286b317c2 0x206c3f5855b117e 0x2e6427582fa8ab7 0x197c41a855b038e)) (q (w 0xb2c16682d10cb2 0x206c258823d0ace 0x38c227821a8ab7 0x7b40e3814101ca) (w 0xbcc17a892d04e2 0x94c12880250ab6 0x86411e815b0fd6 0x1f3c1c484b3096e)))) (q (q (q (w 0x1d3c41a421b9036 0x1f3c10d8295053e 0x56c2b285670ad6 0x8661c484b10432) (w 0x86417286670cb1 0x159c0ad83890962 0x834007869c82b7 0x86e22c8b3e8433)) (q (w 0x24b4458817d1559 0x1743e78057028e 0x2dc06680c10dba 0x1cea02bc15b101e) (w 0x19c080414788b2 0x113e22c88a28713 0x1e840ad827d101e 0x1596241890a8ab7))) (q (q (w 0x203c13d80cf0435 0x51a2b3c7a102b6 0x203c2b387b900ae 0x24b202bc7a102b6) (w 0x15ae165856782fa 0x203c077855b00ad 0x2ec33d405782b6 0x156e0ac88b082b7)) (q (w 0x10c5f3469d8356 0x19ac16289b68dbb 0xc7c51c84208e9f 0x1ee61e0888e8f43) (w 0x1db23e7c4bf0876 0x2141ab476d8682 0x1fae1b380a107ae 0x203e2c985f91231))))) (q (q (q (q (w 0x10ea1bbc3770915 0x180c313481b973a 0x11ec37a483588fe 0x10ec5e084f10772) (w 0x189241cc40309e6 0xc7c21048b98ae2 0xc5d749b786fe 0x124c25189f49373)) (q (w 0x286636b82da942b 0x28e631c85ff0c8d 0x1922527c6050c49 0xe645134a6985a6) (w 0xa9c0d886d29517 0x298c15d89e4854f 0x1804475837e8577 0x95a369c4bd097e))) (q (q (w 0x22e2531c29d02ba 0xfec1b148b98542 0x33c15b8178957b 0x183c1bd417984f2) (w 0x2d2e376800a95df 0x241a527c299149d 0x142c4e4490788c2 0x183c32f88d09393)) (q (w 0x158c2b085ca91a3 0xf04303837e969b 0x2af25b9c64d0c96 0xb643624bab88c2) (w 0x192a5d6c8430546 0x2c725e1c6090506 0xc925f0c5930a16 0xe6424587090dc6)))) (q (q (q (w 0x1b8e379800a8917 0x1b8436f833d0295 0x122c31085cb064a 0x11fc37a414b8732) (w 0x15dc294448b890e 0x1c2625287c68dbf 0x10921bbc36f06ed 0x1c0a545c4231516)) (q (w 0x14b2143c469050e 0x20a234c5ed0c5e 0x170c31141f983f2 0x1f4457787c88a5b) (w 0x1ecc3ec87ba97df 0x9c36e4bf18f7a 0x100c42284210876 0x9e412e46dd8006))) (q (q (w 0x246414688c097f3 0x5440ef85d913ca 0x15dc2f686df0a4a 0x230602b860f137e) (w 0x6b24f2c461160d 0x19ac4f24b07894a 0x19ac33687c697fb 0x29360198a4c9803)) (q (w 0x13f2602c66f103d 0x19843e34c07894a 0x30143e94c0f8cc6 0x1fb41294c05981e) (w 0x303e07180ac8fdb 0x1f1a5fdc59317f5 0x142c5354c1193ca 0x19ac3d84a6b8bf2)))))) (q (q (q (q (q (w 0x30662ef8524982b 0x264a60dc5d90a49 0x9c5d7499381c6 0x307e2858524983b) (w 0x70a16fc05705bd 0x15c1e941c380ae 0x21ce02b887287a7 0x25223a2c0570e89)) (q (w 0x15c497494980ae 0xb0602b82c0925f 0x2512156c0570559 0x15c4d5494580ae) (w 0x278602b89e09357 0x248a48fc057123d 0x15c00a492380ae 0x1cf602b873c802b))) (q (q (w 0x88a0eec05703b9 0x15c00d422380ae 0x7e02b801e8037 0x270a3d5c0570f55) (w 0x15c54649c380ae 0x276602b89d8951b 0x232252fc05714bd 0x15c58148c980ae)) (q (w 0x2e3602b8b8c9607 0x2c3a457c057115d 0x15c5514b0f80ae 0x2e2602b8b889547) (w 0x792539c05714e5 0x15c5ae41e580ae 0x282602b8a0896bb 0x253a5f2c05717c9)))) (q (q (q (w 0x3a4397405780ae 0x308600186e0929f 0x5439c4c23804e 0x309e1df8a7e984b) (w 0x1b22614c14505f5 0x19fc3684c2b85a2 0x30b65ab8a7e8da3 0x13f239eca8f0e79)) (q (w 0x7c3974c2f8cc2 0x301e2308c069863 0x5400f801b0e69 0xadc33889aa9867) (w 0x255412e4c3584ee 0x2e6c5e94955816e 0x30de05b886097a7 0x2c0e3ab86671605))) (q (q (w 0x19ec5cdc23d1735 0x2e6c5c14c3997d2 0x12c459d8b029877 0x8f44898bd29607) (w 0x2c0c13e869f0f46 0x12cc25b80030806 0x19a44f2491390c2 0x2c0c258827d0f32)) (q (w 0x88416049139226 0x1ca40b5825d0356 0x21c457a80e901da 0x1e3c03880b70ebe) (w 0x279461d87a693cb 0x24245df831f06fe 0xc20184b70966 0x199460849e58fa2))))) (q (q (q (q (w 0x244c4f287c70962 0x5ac61d87bc9227 0x3b439882370356 0xdfc038810101d2) (w 0x24245df831f016e 0xc20184b70966 0x13124f2c7a504fa 0x21843d2827d016e)) (q (w 0x20ec3e989e5103e 0x17d457849139226 0x6c61249e582da 0x8a416f4af1803e) (w 0x1492581c3030612 0x166c15689fd0b52 0xaec32c85cd0bb2 0x1d5c258866705ca))) (q (q (w 0x2f4e3cd8421063a 0x304648984030f4a 0x2ea259dc27d1675 0x38407685dd0cb6) (w 0x44c09d813d0526 0x8d411488af0cee 0xb9413e82ff043a 0x2ea659d8c108cb7)) (q (w 0x30f60b4857b0a51 0x18141cd8b99117d 0x189c31481eb0b86 0x30f45ae8295055a) (w 0x242418e89e50f7a 0xc20184b70966 0x8dc3c580b704fa 0x19c44a44c3f9052)))) (q (q (q (w 0x9f411b8c3f103e 0x244c608883b0f16 0xa543b14ba99752 0x2ea443047638bce) (w 0x17d43b1825c9753 0x3046438876382da 0x44c17388dd143d 0x7d40a181c3012a)) (q (w 0x1b1427a805903d6 0x1a2414d8393073a 0x19d4361837f0d5a 0x2e6c5cc8b830cf6) (w 0x1d7c3df8403047a 0x30443d380b9004e 0x1e3c3e480b7063a 0x12cc484831d187a))) (q (q (w 0x1e3c2588403096e 0x1f1a46ec7c90fa2 0xdc42614c3f898a 0x9c5138c4186de) (w 0x2e6c5c187150172 0xc7460887a70806 0x100c05b88dd0842 0x1f243e8878f0f7e)) (q (w 0x21845d487d31226 0x2e6c5c189b691bb 0x17c454b82669227 0x21cc45782fe84cf) (w 0x1e3434f8266936f 0xc7c1a0837f1706 0x1624210879d10ea 0xb944fd86590bf2)))))))))) (w 0x198c00184b10806 0x99e05b84b3096e 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,32040223829836485148057604),(4,125908847091925),(5,222108194734179),(6,1013431976714764493),(7,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,6789194545579405975685),(22,140754602811568),(24,1108005919353659542),(26,76473782349974640693780562),(28,8412688191692588884104),(38,999917878961578119),(43,1040433780048076967),(48,69827377856572),(50,114361021636741),(75,8191327261155854041236),(76,69826371108929),(77,1031443076219551892),(83,155035032051733),(111,7859141737249454235781),(139,1126021967399051411),(142,77682892686567403640914055),(163,118208842612884),(164,224307217989731),(165,9683563515261041362980149100702408300282771816452),(166,972883633726718085),(167,896286151345365074),(173,119989023840511190087385094),(176,468429893160902701),(177,1315106069726666756),(187,810742502202318980),(188,1026941674273022120),(189,1026919682631049348),(193,1324114368627269638),(197,9076838540037124849798),(198,21104030009139818081447655068085469228),(199,126455515504774),(204,9076770979996205637767),(206,572010485164728400),(207,15089914069593136472110),(214,17181712604),(216,1806001728584532012),(220,572024229798355023),(222,101166412382341),(224,123709488275664),(225,102266259734690),(238,633901773675207329297907171490),(242,8191345249715840270484),(250,3355828239),(252,1216014784571498502),(260,113260906021007),(261,118761216065669),(262,1252047979570151442),(268,25994340371182922812669956),(269,968375086297038996),(273,869296994543485073),(279,869298094524989503),(300,17614238568164229386743457245607403566),(301,16980386012),(302,846777897163456660),(307,190836765916813578926223756173622420086045250760998933),(323,15053110685878018875453),(324,155037179830299),(339,37480611406061045989883948),(340,139102718173394),(341,1031430430090764457),(342,106115557081250),(349,77380661402821426129911970),(352,103915996954786),(353,1153060607593193645),(359,69825297129531),(367,1148524020670759074),(369,9445881489759491457199),(379,122407539720160235898421252),(389,9076798003793396162710),(393,140204712976574),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(401,3431436709216217350150),(402,1459221259950268420),(412,1026937276964839556),(415,468430992672677895),(417,16980598997),(418,1468229558850871302),(425,118761685901447),(426,1108012515215138985),(427,1035945575865442438),(434,972891882010476677),(442,1099008066820137156),(443,1567320846489067599),(445,1153060609606852828),(447,15053020595190753755202),(449,923326993851793540),(450,932334193106534532),(452,828755250236260485),(453,986377388634980484),(454,14647106643978392584196),(455,119860593524899),(469,8744783630414852522182),(470,1153027620231151785),(483,69824827482127),(484,38387453479846891496267846),(488,123709555245192),(489,9445746394416664862917),(490,1144045712428294318),(495,1071978770998018190),(510,1013431976714764433),(518,1751951388109856789),(526,1139531666433941652),(534,990910679573102740),(537,118211460251793),(538,9261364524272049627284),(546,999917878962077846),(549,140202229817479),(551,118209849401494),(564,76473007717346079250292900),(570,9335065933273747882177),(580,262472305979671137239970709570),(581,119688268305299409180672066),(582,2515281262251981731508037960171586),(610,123707407540372),(618,1013430876934635727),(627,14610298723676822290476),(644,99515802632276),(648,4501496501875354517541),(660,129757741613220),(662,68726725247027),(663,30225580658762184805892100),(676,16980304085),(680,130857387475110),(682,125906229469331),(685,11073396756),(690,572025878663045180),(691,11207688245),(692,15089936610131060293671),(693,12819161141),(697,1639370194458083372),(698,1639378441399214124),(707,1135037413527748780),(711,1648378493358686254),(712,1648386740299874350),(722,1144045712428351662),(727,15369674899),(728,123709823836368),(739,468430989384081446),(749,12148088982),(755,1022418282630906004),(757,57181517570055),(774,14905536733288342437946),(780,74357940935341590908985522),(782,37782953708079925550268453),(783,12148088855),(789,101166412357777),(795,1153060608667254972),(797,9002880406064584867988),(807,38387453524891684802445374),(808,1319612968828518444),(811,15101255815),(812,1153061708313116862),(813,631416522539822534219187019858),(826,1751936540138848260),(827,1148555905367113890),(828,1769950938648330244),(829,1787965337157812228),(830,122058542899350),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,8523224517304988532871),(841,3252501),(842,3318037),(843,3350805),(845,17114521813),(846,6789194545577391988756),(847,12415664180),(848,3350807),(849,3186971),(850,3318043),(851,3350811),(855,3350817),(857,3252517),(860,3252519),(861,3285287),(863,3350823),(864,1769972931565568044),(865,247607957346947703477347958790),(866,1783483730447679532),(867,14499618272979467206722),(868,1819512527466643500),(869,1842030525603495980),(870,118759605059719),(871,68726725271643),(872,32038895677780574549164076),(873,1010197460063806521014512951362),(878,3468402264857574277141),(879,139103590449316),(880,262473514794756239832709087236),(881,262474119626695511910847709250),(882,4021840609817492029444),(885,262474119257666047147430658054),(886,3318087),(888,14794766178158820032578),(889,14942340130748496445506),(890,14610298737421724516418),(891,14757800630218742456338),(892,15503909011),(893,16980222145),(894,32039854998555396720312336),(896,14757962780698666025018),(897,15053110685878018850874),(898,2576175536713549185944262510354485),(900,1139532214645293120),(902,68726725238869),(904,3318111),(905,2072801),(907,118757323341959),(908,92368775725188),(909,1026900988382969956),(912,269901155104287026273338302525),(914,936844941103079560),(915,954843394345042004),(916,864771401797632064),(919,1134987379439861884),(920,1143994578694602878),(921,963850593599782998),(922,1035908187637710950),(923,1008886589873487968),(924,810728206269186100),(925,118758598426772),(926,5192923329947593612037681023721640),(929,307041169819187842248950251586),(930,77078355922228152618000549),(935,1139548161054613685),(938,1148541614803321039),(940,56631627399206),(942,572011034853392434),(944,140752589652181),(945,567035782147082346309694234716),(947,2150098844208105591415719610859524),(948,4685909891720273322016),(950,463926292795531271),(952,114905475432480),(954,118760410251335),(956,118760544469061),(958,123709823836367),(959,9445877009802451091630),(961,1013431976714739920),(962,9445872513900345131213),(964,127008023134358),(969,15369773189),(976,3837377684775725842509),(981,1148541615004549255),(988,572025878461669447),(992,4026966036),(999,572025877991931983),(1003,1153060608197230779),(1004,140204712960220),(1005,1153061708178972848),(1007,118211795656837),(1008,1648386740299874343),(1009,140204712960181),(1010,752158319288533062),(1011,66498890031610684440100996),(1013,69521130771161211678630024),(1014,626473226745202411854532853780),(1016,262468981064678267941168398340),(1018,465521072037195040879723323460),(1024,563003284902903825),(1031,1153061709319823582),(1037,98531217857769513719308294),(1042,307041169819187842248950194242),(1046,32040297616812779986280454),(1050,68725584339004),(1052,980480551227332701892322541600),(1054,463924093772251215),(1055,1139548160517644476),(1056,846777897163497605),(1057,69827377741886),(1058,51682885672982),(1059,95118830026900),(1060,68726255427661),(1061,69825297276990),(1062,108313439240333),(1063,134153372082354),(1064,9408812373322977894598),(1065,123709488226454),(1066,1153061708313116883),(1067,8254898198),(1068,1013432525396541492),(1069,51682885394454),(1070,4161183766),(1071,9445881522748330311893),(1072,50583374045204),(1073,140202229817554),(1074,103366240919692),(1075,116558367064148),(1076,126456656355462),(1077,972894631594729605),(1078,125908511531215),(1079,1067452076055625780),(1080,12416622656),(1081,106115691282594),(1082,495453140528439366),(1083,119309091897396),(1084,9408979022452780179644),(1085,9003002018649834406069),(1086,12950091770787864870978),(1087,1148524018187550862),(1088,1148557009576755388),(1089,1148541614803321025),(1090,14563410004),(1091,14563410006),(1092,119309897203776),(1093,1108012517094514854),(1094,1040450275608510614),(1095,69827377872990),(1096,968383332164452484),(1097,1139529467276443853),(1098,47834460618772),(1099,119309897302080),(1100,139652540383328),(1101,69827377872958),(1102,9445881522748867313852),(1103,990910679573217461),(1104,7969605981075069919317),(1105,118759605215382),(1106,69827176415297),(1107,69827377741889),(1108,118761216049321),(1109,1026943867390058592),(1110,9113790554088039424148),(1111,869296994543542434),(1112,3557064724),(1113,990910679573176468),(1114,1108016365720871127),(1115,15053034108739421585474),(1116,563017030409134125),(1117,1153060608197492924),(1118,1143996227424780340),(1119,262470492037476332793191841836),(1120,9445881522747860566212),(1121,1098981675520925843),(1122,6936804533563641110676),(1123,1153061705292906672),(1124,125909182636167),(1125,122060287959238),(1126,1148541612990840974),(1127,382843355748802580),(1128,140204712886453),(1129,9445881522749001416894),(1130,117660160016436),(1131,9999908916),(1132,118761014739080),(1133,999903582626168967),(1134,5111479213050492433111534594072640),(1135,1153051260939149481),(1136,140754468577468),(1137,123709555245225),(1138,69219120699700039325655188),(1139,101166412488840),(1140,103364026269789),(1141,563017029469773901),(1142,1013428677844189334),(1143,73752924434039987816964244),(1144,8449455565305607004329),(1145,69825498669118),(1146,1153060608801546448),(1147,1148555356550946997),(1148,1153061707440652496),(1149,1040432680804884615),(1150,572008835561537558),(1151,10134519894),(1152,869295894495019144),(1153,1153060605781278896),(1154,118761551667348),(1155,123705125666961),(1156,563003285440184388),(1157,69827377725500),(1158,122604070322241),(1159,69823350849574),(1160,14497022085),(1161,144296506944129232111664184016604722798613),(1162,125909249728676),(1163,274854729019115366590001463342),(1164,9445881522749001547998),(1165,16980336855),(1166,1652879341253935148),(1167,1139514621721690274),(1168,4026966052),(1169,77380661402821424854696098),(1170,572010484829143110),(1171,436899746759057425),(1172,14429888659),(1173,9335151505515361181892),(1174,4161183782),(1175,139100905914530),(1176,69825297104934),(1177,9371945894126522908814),(1178,123707407384724),(1179,73753182891143736221933650),(1180,69827377856604),(1181,69823350874150),(1182,9445881521099734106327),(1183,51682885673030),(1184,9445804942310728138925),(1185,140753461969069),(1186,9445868003702574022860),(1187,108308070047826),(1188,1153027619828400290),(1189,959367887847833764),(1190,563017029805252677),(1191,1134990128218931324),(1192,563009333223923732),(1193,4612172464368527114300),(1194,58035228558568526572945429),(1195,66498447197157975984832644),(1196,563000536661000252),(1197,140202498285778),(1198,7969952807730374049939),(1199,69825297129494),(1200,1157533969040154760),(1201,990895282047819909),(1202,490942942623146004),(1203,1139536614974136484),(1204,69825297104947),(1205,9445881522749001547966),(1206,572010484829167686),(1207,3557081110),(1208,626473226745202394264494555204),(1209,47833453846550),(1210,120958896734355),(1211,936845491127328910),(1212,563000534983155732),(1213,1144031964371361887),(1214,1148553160883421371),(1215,114358941237381),(1216,114360551874702),(1217,1153051260939018415),(1218,120960977436820),(1219,81919790981202),(1220,9298023808193998979227),(1221,59380540940324),(1222,139104060448961),(1223,118761216049285),(1224,140753461944496),(1225,5838979091),(1226,1148539964663128218),(1227,936845491261546632),(1228,990895283725566097),(1229,9002857885867424759829),(1230,9445881521099733999809),(1231,67076786634805),(1232,314470321470415540720478142508),(1233,123707206213780),(1234,118759605198983),(1235,1153045214430691533),(1236,1153060607929024717),(1237,1153027620096901282),(1238,1153045214162247888),(1239,1153045214162247887),(1240,1148556458747240655),(1241,972894630654935133),(1242,247607957346947703477683503110),(1243,58337607609948269775757474),(1244,3763487110841554223108),(1245,815244447595552853),(1246,120958897053844),(1247,1153060609606852796),(1248,1108012517093875847),(1249,77380587633839737786450082),(1250,68725181653069),(1251,1022420481855627428),(1252,1148544913942036646),(1253,572010485097603104),(1254,1148548762367180966),(1255,127008761372838),(1256,140753327890608),(1257,495453140528439334),(1258,1040450275138142343),(1259,1035953268285317136),(1260,1148544911525945506),(1261,21103644601263457654040081686669410348),(1262,123709555261576),(1263,134155788370125),(1264,1139516821281816738),(1265,1040455223477338247),(1266,8449491592453157101716),(1267,2150158273189152981948456065581074),(1268,140204712845505),(1269,9445872510600199241915),(1270,8523702366),(1271,120960709206197),(1272,122604070322238),(1273,77380587633871627382005948),(1274,981897982156210240),(1275,8523227183),(1276,1144034165945630846),(1278,140200686092464),(1279,123314344747336099095494722),(1280,122060287959175),(1281,16912310332),(1282,38085074315869460290191404),(1283,8389484636),(1284,981897982156251301),(1285,972895730905170070),(1286,68725651243067),(1287,69827176046639),(1288,6174711875),(1289,69825296998447),(1290,1013431426019229760),(1291,1040453574210543826),(1292,14462814842529937571886),(1293,1148557009711120606),(1294,1139542110049312935),(1295,3288719382),(1296,140754602811582),(1297,454892702778163205),(1298,68725651284027),(1299,30225949706249592599789572),(1300,3837386693622905561120),(1301,9408979023553500029150),(1302,262473817100029646078455365636),(1303,3837386691975785865248),(1304,1153061707843240112),(1305,486445941273698372),(1306,9445881522749001441487),(1307,141295700901952),(1308,626471413061253009550160543838),(1309,631423777755100336306609701014),(1310,140203236540631),(1311,108864805675144),(1312,140754468692149),(1313,108312969494662),(1314,1026940575633997924),(1315,123314455468331288261861442),(1316,4094124070),(1317,127008023158934),(1318,98967322140813),(1319,68726725025851),(1320,58830852235332),(1321,69826370846779),(1322,1153045214564942037),(1323,140204712566957),(1324,66800715437450194964250757),(1325,113811265822860),(1326,1148557007965880501),(1327,8043748802220791185540),(1328,1148557009039884481),(1329,454899300049461268),(1330,269902968788186869195566759980),(1331,1837529677708247086),(1332,69827176546369),(1333,140203236565158),(1334,981902380337037398),(1335,9408947493957323702462),(1336,50583642480708),(1337,76473561164703735578198178),(1338,127008492937429),(1339,1040450275608494216),(1340,1098981675319574697),(1341,38388006931716396070641746),(1342,1144032512986611838),(1343,311992929976338370547801489474),(1344,170158797759864816824706172686144343425028),(1345,122408425186410819356295234),(1346,1004420928631717972),(1347,51682885287958),(1348,563003286044188704),(1349,247613700556306142509884555268),(1350,106115355779234),(1351,1098981675520925859),(1352,9261364504478491115668),(1353,981901280825409620),(1354,117110941851817),(1356,5838782483),(1357,8412688191692588777604),(1358,8412688191693260423366),(1359,73752444949314404689027219),(1360,116558232862804),(1361,1148517422661386385),(1362,1153061709319676109),(1363,114360954527884),(1364,1153061709118619823),(1365,454910295165779973),(1366,792726454290939941),(1367,56629211316271),(1368,56628204453895),(1369,807170154911494033511581073447),(1370,468430992672694351),(1371,1148547662855405744),(1372,292766964148076561),(1373,1148538315999994054),(1374,123709555261636),(1375,1148553160413692102),(1376,563017030878896181),(1377,76473560971029160861778068),(1378,563017029335531597),(1379,140752589619407),(1380,8191282194922742087814),(1381,1035945575395221638),(1382,7969822201691040301188),(1383,118759605313669),(1384,11275526276),(1385,122601385640006),(1386,2435204416456364179460),(1387,92369379704964),(1388,1153047412648550576),(1389,968366288995926148),(1390,9408979023553499766974),(1391,950348591616041092),(1392,815249950120132740),(1393,756685011478978694),(1394,118759604945031),(1395,92369111269508),(1396,118761685311583),(1397,8449455563656138211476),(1398,118759605043335),(1399,1153061709319807196),(1400,981897982156111924),(1401,107761266991175),(1402,99517144940692),(1403,936845491127328904),(1404,1099004218327867565),(1405,11275509894),(1406,1099008066954502308),(1407,140204712829121),(1408,123709353820293),(1409,77380661164111953577451682),(1410,563000535318634528),(1411,17181941985),(1412,77078245480481981489201327),(1413,4685936918815998386255),(1414,9003002018649834406021),(1415,77380587570814084632092834),(1416,140753326710833),(1417,1153061707239112879),(1418,1076482369484349590),(1419,9445881505702812704918),(1420,1040432680737775752),(1421,47834460635158),(1422,1148548762367180998),(1423,140752589668572),(1424,1153045214564942039),(1425,140202833805520),(1426,94294077224445336403391048912892987858681093609930758),(1427,9445804952206936891567),(1428,123155436830816),(1429,140203236540623),(1430,990910677895004293),(1431,1031427680908943508),(1432,1153061709118496990),(1433,999917878962151559),(1434,118761216065705),(1435,1153060608667254977),(1436,140203236311206),(1437,17114341545),(1438,140204713099439),(1439,972878685924409492),(1440,828755250236260497),(1441,9002984002601856114836),(1442,9076798002144061571207),(1443,1099005318040944804),(1444,1139544861513105572),(1445,179776997064803),(1446,7181320242),(1447,1153052360450580625),(1448,572025878663061569),(1449,81917643235378),(1450,69823350931504),(1451,314468809833471633322033012780),(1452,139102651064525),(1453,1153061706366836926),(1454,7121289990348714901666),(1455,130857387614374),(1456,1013431976446263501),(1457,69823350874134),(1458,9076798003793396162695),(1459,9224385468831423414426),(1460,562985691106394148),(1461,110016824845891427021455428),(1462,10133946418),(1463,112711754195080),(1464,3210030734989714432004),(1465,1010197459362776192571587182654),(1466,140751381332143),(1467,140753327743152),(1468,73753182891143742128226472),(1469,9335151498367663227076),(1470,140752589668557),(1471,129757741613093),(1472,1153051260871901359),(1473,15089819494550180372486),(1474,563003285440069692),(1475,1148557008301613246),(1476,123709689569415),(1477,69826371084375),(1478,633901773896676362166604251298),(1479,170161456337575601869779096912309474443270),(1480,117110337773716),(1481,101165137297553),(1482,418881499220639797),(1483,15053110685878018891834),(1484,563000534513369133),(1485,47834259169287),(1486,1468229559052197894),(1487,572010484829003798),(1488,563017029805154349),(1489,772470550095933517331647990608296416822087462681416089604),(1490,69826370846742),(1491,117112082702469),(1493,15101116612),(1494,980486899120957393865433104437),(1495,30830486412040401280090116),(1496,121501739794452),(1497,9002961468658854166676),(1498,68010268680583492544380948),(1499,125908511531156),(1500,2576128491667288936085707345477676),(1501,1022438075987951764),(1502,572025879535558743),(1503,563003285574426644),(1504,53332622811168),(1505,69825297096763),(1506,101166412382356),(1507,101166412365847),(1508,959359089606967428),(1509,30830043577577798159613956),(1510,262463237744553761983627837444),(1511,1747451633954234372),(1512,17614096561584327188230061121174118446),(1513,631407756904896767018356351058),(1514,572017631654699070),(1515,572017632325853246),(1516,1008926177124515936),(1517,140754468847821),(1518,262470492037476332790507159556),(1519,1153060608197533872),(1520,140203236565190),(1521,130306893258900),(1522,8781690619463803961513),(1523,2435204417556077133828),(1524,119687567288493311217205314),(1525,120960574849172),(1526,14765695109),(1527,77380661285711338512613440),(1528,8117378109642684268596),(1529,118761551495318),(1530,9999654948),(1531,118759605059731),(1532,869298094323564692),(1533,1153061709118496958),(1534,16980386014),(1535,549493036447842323),(1536,141304223498304),(1537,51682885648403),(1538,1157564200911634496),(1539,140754468741342),(1540,122059146903687),(1541,122058542735495),(1542,9371945897976021762183),(1543,3210102791484442050579),(1545,7969889745238882320518),(1546,1157564204535513140),(1547,1153045214564884688),(1548,1130537662728151236),(1549,1112523264218669252),(1550,252563344687448504474666156038),(1551,1099008066954502340),(1552,32040223973969267557703684),(1553,32040223973969267557703701),(1554,65894058146388948185825332),(1555,311992929976338370547667230786),(1556,10625756967759084126224),(1557,14905446628856175214636),(1558,2150173131189928839054456693186604),(1559,9408979012007554154712),(1560,76170370343991457789018236),(1561,1035947774888738918),(1562,1013416031178530978),(1563,81919790997589),(1564,17614238573116594154413774794960027652),(1565,123615875171915711308537877),(1566,125907236135081),(1567,7084378479554569437248),(1568,1576329145255452749)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2705605,get4 s2705605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2705605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9843a28247115d 0x17c415c8a8f04ba 0x2c0c15788ae8e8b 0x198c3ad82af918e) (w 0x1d1448989fb84fa 0x100c05b826704fa 0x12cc25b88dd0006 0x7c38c426790c2)) (q (w 0x244e5c48745802a 0x26a4280849107d2 0x2a5e3cc846108ea 0x1dca157c663055d) (w 0x9f405b82af098a 0x100c1338a970846 0x99e25888dd0cc6 0xeb254bc40317a5))) (q (q (w 0x2c0e33182bf05ca 0x99e13388dd152e 0x924076816b0e61 0x2a5e1308af504ba) (w 0x9f42f882b9186e 0xc7c61c4ba98f4a 0x2ec00184030842 0x5a40d54bd38172)) (q (w 0x252608c27d16ba 0x8d4138875303f2 0x30441c980e1042a 0xe7402c80710202) (w 0x19e41bf86890d1a 0x8f45cd8b830cea 0xafc5e988290842 0x100c05b80bb0172)))) (q (q (q (w 0x1e9413e878b0006 0x2ea43de84b3096e 0xa4445741f990c2 0x129448183030252) (w 0x9f43c580b7057e 0x7e4211881f180a 0x237420182670f4a 0x99e554892283f3)) (q (w 0x247c346c2e91625 0x99c2ee82611207 0x28dc2f8860f14ae 0x295e3e9875f0c36) (w 0x1ca40be816f034d 0x38407480ed04e6 0xc7c3e480710202 0x2e6c5c1842106fe))) (q (q (w 0x2dc52b87a7047a 0x21843c787bf0806 0x2c4e17481c294af 0xc7c3e48a371181) (w 0x10845c1831d06fe 0x295c34f8b9b0846 0x12c420184b70966 0x1f4c3df88dd0c36)) (q (w 0x2cf44914a5783f2 0x98412e85dd02ca 0x169c51549238be2 0x183c31a86370b9a) (w 0xe9c3184a2b89fe 0x2d6c4ad85cd13ea 0x183c1748b8711a6 0x1c2427f8a2b125e))))) (q (q (q (q (w 0x1f4c52b8c050f8e 0x12c446e81f90ebe 0x1c262e688ac83f3 0x287a456c4031875) (w 0x264c17c867b01ca 0x2c1436448d385a2 0x287e46988dd944a 0x29405e4a578f46)) (q (w 0x1c41b3833b087e 0x295c013831d0806 0x2e1e349824d004e 0xe4c2768be90de6) (w 0x218425984b707c2 0x2ea620184211422 0x18c03983ff0145 0x2a8c07480ed0e32))) (q (q (w 0x18e3ab873f1726 0x18a25e9c06b147d 0x308c2e5860d0ae2 0xbbc0c1853d0d92) (w 0x264c54c82d1059a 0x1ae405e8005048a 0x12dc5f486f30d26 0x1d2a602c0270966)) (q (w 0x2f4e18e831f17a6 0x38421f833b180a 0x50403189e515ea 0x2dc1268ba909ea) (w 0x100c210831d1422 0x58a031c1f910c2 0x9445cc86b30a32 0x189c1cd85c317d2)))) (q (q (q (w 0x1e8c3c6829f0c52 0x234c46e87ba9753 0x10840138a11115a 0x1bcc46ec8610806) (w 0xe4c2768be906fe 0x108450884b3096e 0x301421f4c378806 0x30e64568c0596e2)) (q (w 0x284425984b706fe 0x30ee2018421004e 0x215a621c29f0c51 0x3116475862905de) (w 0x9c50887bb16e2 0x311e20184210736 0x8e408e8065062d 0xffc47383670c56))) (q (q (w 0x311c621875100e2 0x2ea418e8c3b0736 0x100c2108a11004e 0x18c61b84f50282) (w 0x295a031c1f910c2 0x12dc5f486f3180a 0x215a08ec0270966 0x13d431482ef16e2)) (q (w 0x4741c9839b11d6 0x93413d811d8f46 0x100c21080271422 0x1bcc61c88dc85df) (w 0x12cc25b8be906fe 0x2844430802705de 0x18ae0fc84030842 0x164c535897d00ad)))))) (q (q (q (q (q (w 0xffc11c87eb0bf2 0x209c3a88c3d00e2 0x13d40a08c471886 0x18ac18f83930736) (w 0x10dc03182ef1752 0x9c18e8a110962 0x7e443084030842 0x9c508811c80c7)) (q (w 0x7e443084030842 0x23766028a1e823b 0x284427a83e1170d 0x301443084030842) (w 0x12cc25b8be90de6 0x100c21080271422 0x295e12681f910c2 0x100c210839b1889))) (q (q (w 0x2e1e4f2882694d7 0x13d457a80e114d6 0x2dc52b831f0726 0x7e4210831d10c2) (w 0x476126811d0806 0x2c9252bc5c304a1 0x9cc60e82d1059a 0x384592c43f10ba)) (q (w 0x8f462187511682 0xe6c62380b91736 0x30dc27a81411876 0x4745d480b7096e) (w 0x10845088861004e 0x218208ec1f90806 0x2c925a0c1f905de 0x2c9611e80b90806)))) (q (q (q (w 0x30162dd85930fd5 0x1d44035823907fe 0x13d40a08c471886 0x2ea431583930736) (w 0xc7450884371682 0x21842018421004e 0x18e08e806303f2 0x12dc5f486f311b9)) (q (w 0x20a208ec0270966 0xbbc08e831f0ec6 0xc7450880b7049a 0x20ec3d284030842) (w 0x22b45238c42823b 0x18c41d811d0f7a 0x2844201842110c2 0x18e0fc84b70966))) (q (q (w 0xefc08ecb71087d 0x1084013824d05df 0x9d2315c8610806 0x1a44022867f05a2) (w 0x5223b1c0bd15aa 0x143c29e88dd8d96 0x264c54c85cb05a2 0x2dc421f87630152)) (q (w 0x29fc23686cf1742 0x7e4512862b0a1f 0x9c126800300c6 0x18ae43084030842) (w 0x18ac3d184c51039 0x1b3e43080b700c6 0x29ac3878711143d 0xdbc0138b710986))))) (q (q (q (q (w 0xdbe201842106e2 0x2dc1268003170e 0x100c210831f063a 0x1c3c1b787a28e1f) (w 0x7e4367824d0006 0xbba367c86100c6 0x21842018421004e 0xdbc31542ef8a1e)) (q (w 0x934001806303f2 0x9ec3d1450f90c2 0x143e367850f0c57 0x1b3e00a801b1861) (w 0x2e6412885190d85 0x2e6c11e8c43053e 0x100c21084230172 0xc03182ef0e1f))) (q (q (w 0x100c2118421004e 0xdba177c1f9144a 0x18c177839b1886 0x7e421084230006) (w 0x118439d42ef8806 0x1b0c0e382f286df 0x3841b7473b84a2 0x29fc1df8763887e)) (q (w 0x310440e87a30806 0x14f40c14a118e2a 0x9c413982d1143f 0xa743644a478872) (w 0x291c3b14a6b852e 0x1af4508846d0b96 0x22b45cd823d0d02 0x1e8c3dd881d0172)))) (q (q (q (w 0x2dc001806305de 0x143c2118421004e 0x189a031c40303f2 0x1c44ee42ef94ae) (w 0x18342e5450f88c2 0x264c21f8a47059a 0x2f45b880050152 0x18c30d80a98006)) (q (w 0x1bcc4308027049a 0x1ae434984b3096e 0x7e4210831f17d2 0x18a05ec0030806) (w 0x2f43cd87a50fc6 0x5044f28bd28c1b 0x2dc370839309ea 0x10fc19d827b063a))) (q (q (w 0x9c001824d16e2 0x183420188610842 0x7e425b84b3017a 0x23e45638912817b) (w 0x30bc24884a108c2 0x18363cc866108c2 0x2f403184b10f4a 0x226644c88a28fc7)) (q (w 0x2bd412480ed0e6d 0x17c41628a791082 0x98a47cc0b704f6 0x23e2489c15502a2) (w 0x18c05b827b098a 0x238a05ec7e3017a 0x2f443047e388c2 0x238e283851e817b))))))) (q (q (q (q (q (q (w 0x230247cc2e9162d 0x1dd421f48c18cbe 0x2c2207dc0e101f6 0x70a3bac5f905d2) (w 0x22b405449e582a2 0x1bcc1bf86930d72 0x12cc25b840317d2 0x8e432f8c049423)) (q (w 0x504038874b07fe 0xc7c1c9879b09ea 0xc30d84371422 0x108c2108027063a) (w 0x1d2e0fc80630806 0x2e4c5cd80e11649 0x100c13f878d0e7e 0x50405b800305da))) (q (q (w 0x10fc19d8a3e9613 0x28fe5b8874100e2 0x30f447c82b513c9 0x183c32f89bf0dbe) (w 0x28fc5cd8b2501c2 0xe4c27a81411612 0xc30d84b11422 0x108c2108027063a)) (q (w 0x18c05e84b70806 0x301a3a5c74b03f2 0x205a4f2c7b10cc2 0x203e070836f101e) (w 0xefc1e2843f10ea 0x10fa51fc65f0962 0x172c5238507101e 0x197c51f8a7f08da)))) (q (q (q (w 0x18c258860d0962 0x22b438a8c41016e 0x9c5cd86810d7a 0x108c05c80030842) (w 0x1d2c0fc823d0806 0x1b9c38a8c41064a 0xc25889e5115a 0x2f42118421004e)) (q (w 0x2f63a580630806 0x1c41b780fb0989 0x30f460d826688db 0x17b4307865f0aee) (w 0x152c29242678ee6 0x15dc1b387eb0b6e 0x1c43a983ff0472 0x20a427a85ed0282))) (q (q (w 0x10dc508831f0726 0xc7400180630c36 0x108c3d28421004e 0x7e605e840303f2) (w 0x7e440f84b117f9 0x6aa031c063017a 0x2a43e840bd842a 0x1cbc0118841056e)) (q (w 0x9ec57a80e901da 0x100c46880b70f46 0x1194379848308f2 0x27fc34b86bf0902) (w 0x2a625b80630006 0x4f410182090055 0x48c03982e9132a 0x5ac420803d0582))))) (q (q (q (q (w 0x3b4397801300ce 0x9ec0678af501d2 0xb345d1402b8f46 0x197c4818a5c8247) (w 0xc74468802a83f3 0x12c420180a9084a 0xae031848308f2 0x2a60e182e911b5)) (q (w 0x20722a5c0cf0989 0x2dc46887a31346 0x29fc2438399084a 0x18c23284790806) (w 0x1e62306c02b0006 0x1a438c469795ea 0x118427d81031712 0x6c00a87188d7f))) (q (q (w 0x44408a86be8e97 0x12c43ab86bf83ca 0xefc58d80e108f2 0x38406786971346) (w 0x18c30683bf1636 0x1184084402b8056 0xbd2407c05d0c1b 0x5b45a348db8532)) (q (w 0x2656613843e9207 0x120c3d884c50f19 0x3b439c49a380c6 0x17430680cd0182) (w 0x279606080cd0e72 0x120c3d8878d1346 0x26524d1c02b00c6 0x1ea4232840301c2)))) (q (q (q (w 0x26560318483090e 0x1ec451fc36f0f19 0xac4ca80630906 0x291e33284fc932b) (w 0x1ec44d1899501fe 0x18c23c84b10906 0x48c4c949958056 0x14f433d8123848a)) (q (w 0x2cc43da834113a6 0x109437085910cbe 0x1ce40118a1111a6 0x38407480ed087e) (w 0x13ac30784b10806 0x12dc379872b0dea 0x1e9c3d484650902 0x26543dd878d13f6))) (q (q (w 0x234e031802b0f62 0x1ed433d85070245 0x2fc432f8b310642 0x10943dd860f0f52) (w 0x1ce401f81238806 0x12c405b80c1019a 0x119424086f508f2 0x27ec3d387a9096e)) (q (w 0xac4ca87bb0f1a 0x1db43da49a380c6 0x183c091865f1662 0x284421286e10f76) (w 0x11e425884030046 0x12dc23284810dea 0x1e344fd87a70f52 0x1ec403189950f76)))))) (q (q (q (q (q (w 0x238c3da46e18056 0x2cc420f8a11004a 0x183c5f881230cbe 0x12043d484b70dea) (w 0x1e344fd87a708ca 0x1ce401f89950f76 0x234c0f281110dc2 0x1d6c4d184790962)) (q (w 0x48e01587b100c6 0x1b86330892f1455 0x1eec0918661163d 0x18c23c84b1132a) (w 0x1f7453f402b8056 0x18c2418465090e 0x22c1c487368247 0x4fc1568111023e))) (q (q (w 0x196c07082e50276 0x9f409183bf087e 0x1dcc3cc84b10806 0x70a08fc0630906) (w 0x15a1c4c221045a 0xb3440b86c9038a 0x5f4496854705a2 0x196e1c481a48a8f)) (q (w 0x1a0408980710a8e 0x2dc05d815903ca 0x8f407187c104a2 0x1f7423c84b11736) (w 0xf1414f87730f32 0xefc21f80e10906 0x47c3e381230806 0x47e01580630906)))) (q (q (q (w 0x19ec4c98289181d 0x22b412a84250052 0x1a9c2018b9b047a 0xc5f489ff0247) (w 0x18c23284b70902 0x44c0e142898056 0x24bc096812900ee 0x1c545c184248a8f)) (q (w 0x119453f84c30732 0x1c2c09187068987 0x2e6c23284c306ee 0xa2400184c38806) (w 0xae0158063023e 0xdba08fc8971145 0x11841fe4289816e 0x12c42308a4687fb))) (q (q (w 0xae015806308f2 0x252353c61d12a5 0x172a383c1cf038e 0x38444c4715943e) (w 0x29fc1df843f0edb 0x119420187d304fa 0x18c24184870f4a 0x152a44cc02b0fe6)) (q (w 0x120c40f87a504f6 0x1d8a2a5c02b00c6 0x29fc3e083bf016e 0x22642a587bd053e) (w 0x100c2418487103e 0x1fcc3d2806308ca 0x33c54b454b8056 0x1ef413d85f1058a))))) (q (q (q (q (w 0x12044ff8be90246 0x1e940318465096e 0xac2a5883b0fe6 0x29e42f1874e8247) (w 0x48c40f85f1058a 0xac3d2854b1076 0x1d3c26187bc8e9f 0xac3f9854b0246)) (q (w 0x1b74211402b80c6 0x1c41b340638806 0x48e1f0831d0676 0x130e43080b71789) (w 0x2422a5c49913e9 0x4ec46383db0406 0x1c64088866710fe 0x4045c9805f00d2))) (q (q (w 0x6c048474f85ca 0x44c43f813b07b6 0x1bec1828225151a 0x24c3d18a37057e) (w 0x8f42e581430c06 0x118c283874f0d3e 0xe4c37a8325175e 0x1d5c27884ef0772)) (q (w 0x2dc3c782e50876 0x1a14373867b0d5a 0x100c2118421004e 0x16a456e46f58006) (w 0x298418288790b9a 0x120c3d18663057e 0x39417286f508f2 0x1e3c42280e101c6)))) (q (q (q (w 0x38426146638056 0x1bd613e84c3908a 0x1a1428982870b95 0x10940148a8b0e9f) (w 0x2dc3b1c8b10f82 0x8f400180710202 0x39458185db0f76 0x100c42280e101c6)) (q (w 0x198c37a848304fa 0x48c27746f58056 0x100c210843b0247 0x137427289f490f3) (w 0x126408a81e490ff 0xfac1f989f510fe 0x22663af807106ce 0x21e6331802b10f1))) (q (q (w 0x24ba3b1c23d0ec5 0x1f2c01a85f906aa 0x22b44ff883d1132 0x1d7c3318763016e) (w 0x211407180e10c1e 0x100c5cd843b0676 0x120c3e888d10f4e 0xc43c802b08f2)) (q (w 0x288c3a740358dea 0xd56212825504a6 0xe4c1dc86ff07cd 0x108403181411706) (w 0xc278886109de 0x2114201843b0086 0x1e8c2ed87ba87cf 0x23443c6466381c2)))))))) (q (q (q (q (q (q (q (w 0x15b458787b48deb 0x9428f85230a0e 0x11e4001841f15aa 0xffc3a045238eb6) (w 0x1c441c83670282 0x109418e83210cf6 0xc5f8865f0a46 0x100c21d80430676)) (q (w 0x198c37a85db01c6 0x3841f384790906 0x148e01a802b108a 0xd9c28580790671) (w 0xffc2a680650146 0x1d442fc85930472 0x20e441e8141105e 0x2ec5c1867b13fe))) (q (q (w 0x1e8c03880e30ec6 0x10c241833b0836 0x148c201843b108a 0xc015803507ce) (w 0x1cfc0a088388cc7 0x2dc05d8b930cf6 0xbb4071876304fe 0x10c126848301c2)) (q (w 0x148c201843b108a 0xc015803507ce 0x4b410f892e8deb 0x1bfe1fa80790146) (w 0x15ae59c856b0625 0xce603283390fd5 0x1d3411c83ff0dfe 0x197c577856b0ef6)))) (q (q (q (w 0x20f40a0843700e2 0x2e0c33d89ff1072 0x38c3b180b70176 0x120c23c833b0836) (w 0x100c21d88450086 0xac01a83e70a46 0xd637a86630006 0x1472291c02b1089)) (q (w 0x384422466382b2 0x1d3608881e48deb 0x1e623a7c60308dd 0x33c49a45db8bb6) (w 0x135c35f476381c2 0x1d8c13d8757019e 0x11e442280e10bb6 0x44439c45db80c6))) (q (q (w 0x4040f2806700ba 0x203c39c41e58eb6 0x7960f280c1019a 0x3f407f87790849) (w 0x135c0f28a3f016e 0x11e42ed878d0f62 0x38421d833b00c6 0x2f62031c403108a)) (q (w 0x18a07ec4dd09ca 0x2a2a031c02b006a 0x79612a83550052 0x11fc2e585130295) (w 0x109421d80290c42 0x52e45882530846 0xabc5e2881d016e 0x1f1c13e86f5047a))))) (q (q (q (q (w 0x1dcc3cc87dd0806 0x189428c8a8a855f 0x10942e182410052 0x144e201825304ae) (w 0x73c0e380951851 0xee41e186c300b2 0x9445ca848b0d4e 0x1a2c355823d0e1e)) (q (w 0xf0e05d86790cf6 0x100c14f8513014a 0x108a2edc0430fba 0x1b220f2c42503ca) (w 0x2abc1bf85cb0c16 0x942305c33d0a0e 0x205a353c29d02ba 0xc7c353860b0ad6))) (q (q (w 0x2e0c11e833b0806 0x1afe3ee80bb0d02 0x99c1f584dd17b1 0x2054513839106ce) (w 0x1e643ee831d0d7e 0x99e05d881d0676 0x1a9c28387a10c15 0x1b22305c23d0806)) (q (w 0x205235fc6c3052e 0xddc5d7860b0fb2 0x1c4133842108f2 0x1a0440e87990806) (w 0x1f745c1870b0176 0x176c11e80e303ca 0xabc422843b0086 0xd401584030fba)))) (q (q (q (w 0x23e4370426780c6 0x128c00d42af894a 0x88c0ed8091025a 0x44c08a83050386) (w 0x4ec32c83dd055a 0x135c17288cd11f2 0xdbc3ab878f0cd2 0x2dc015884501c2)) (q (w 0x8f40a541db84ce 0x18c01a802b0806 0x7920a5c1db0006 0x2e6c422822381c6) (w 0x100c0ed814b047a 0x52e00180630056 0xf0a0edc0950289 0x100c14f85130172))) (q (q (w 0xaba1bbc0430006 0x1d5c3d1866109ae 0xddc07080b706de 0xac42284030876) (w 0xd403182670296 0xabe00d874484cf 0xa7429743c39352 0x22c412983550052)) (q (w 0x108c212823d01c6 0x10ec021837704ce 0x18c001814b108a 0xd60158403006a) (w 0x148a031c4830985 0x1ef40a5c7a50c3e 0x1db44224267806a 0x2e6c111435589d2)))))) (q (q (q (q (q (w 0x3845e280b7047a 0x100c40f8063108a 0x1e9413e87f30056 0xd5413380350fa6) (w 0x1e9401587d304fa 0xd40a54063806a 0x61c10f8aac8297 0x4a414a892f04a2)) (q (w 0x1d4c37f89f9022a 0xedc41e81411062 0x27fc41c84791076 0xdbc40f83e70906) (w 0x3843c587a500e2 0x2ec33d8b83016e 0x2e4201843b0086 0x18c422823d0fe6))) (q (q (w 0xd40a587bd0056 0x94c14f81e48447 0x10c3f9823d01c6 0x1ef442284030876) (w 0xac03180350296 0x120c36e402b8446 0x1e8c2f88ac2806b 0x17c38c8249006a)) (q (w 0x2114070810100d2 0xd605b878d0972 0x4145678aed15cd 0x2dc01a879908c2) (w 0x17c57040358f1a 0x33c080884f00d2 0x21143d180e10be2 0x202031c4b9177e)))) (q (q (q (w 0x5e412e812d02e6 0xff41f880cf056e 0x100c2118479176a 0x2b320a5c461159e) (w 0x52c258884501c2 0x18c3cc8461159e 0x60a01ac78d006a 0x2a644c9806383e6)) (q (w 0x1e3c34f80348297 0x15b428e40358056 0x44c4db417982b2 0x202111c12903cb) (w 0x49417f83b1046a 0x7960f288730446 0x9cc32182d90e29 0x14e4375422384e2))) (q (q (w 0x10c1e082690b96 0x109421d8647061a 0x2184422848708fe 0xac20186011086) (w 0x13145948696846b 0x12e415b825d02d6 0x6aa133c0cf0056 0xaae0b682ab115e)) (q (w 0x99e34f82670069 0x30fa1aac0e90e99 0x47a1bbc02b0972 0x30c069872901da) (w 0x1a7c01a826706ee 0x131208fc02b0972 0x12e401a87b10d3e 0x21ca133c11f0056))))) (q (q (q (q (w 0x8a61d683090452 0x47c3d889e504cd 0x1a7c01a802b0972 0x47c4dd8034823f) (w 0xdde37a8bc484cf 0xeb601a811f0d3e 0x8a21f3c86f0b69 0x1d6c34f82bf0cda)) (q (w 0x8d43dd80350f4e 0x99c08f83ad016e 0x1af43768344806b 0x7dc022811f8306) (w 0x10fc5d282750a7e 0xac16984bf0806 0x99e23c8354846b 0x10821d6c75710c2))) (q (q (w 0x100c1d6802704ce 0x118438b42678eae 0x8c1338719075b 0x12c43c886d30d0a) (w 0x99e01584b90f32 0x1a438c84a506a9 0x1d5c23083ad0206 0x1e6425882670f46)) (q (w 0x394067802b0972 0xb4c4c9823501c2 0x47a133c02b006a 0x47e1e0853f03ee) (w 0x10c169864d1262 0xac42284030876 0x99e01a826707fb 0x18321aac01d06a9)))) (q (q (q (w 0x2bd2261c73700e2 0xd411a826701c2 0x205c28287e4898b 0x5b4343852b034e) (w 0x17430688150bea 0xc8418e827b0986 0x10941cc837f0d0a 0x2dc06180d310c2)) (q (w 0x38421c80e5098a 0xc16982351326 0x100c25c84bd097e 0x99e133802b006a) (w 0xff2261c5070f41 0x5ea133c03504ce 0x69403280a303c2 0x2dc1fd8bb480cb))) (q (q (w 0x1ec4070846106de 0xff425884b9046a 0x100c01a82670f1a 0x2dc08040358056) (w 0x99e50782f2846b 0xc3425f84bd1049 0x122a262c02b0972 0x108405c80bb0cf6)) (q (w 0x17b460c4505884a 0xd12289c37b0aee 0x190c37685cb0a7a 0x88c13982710d7a) (w 0xbe2111c4bf0872 0xb4c4fb81f503b6 0x1cec14e86be83b7 0x76c0c184c30a47))))))) (q (q (q (q (q (q (w 0x1ab434486b700b2 0x19e434083950742 0x2ec3a1867b0cea 0x24ec00184250a0a) (w 0x2e520c1c23d05a6 0xc0c184c50e0a 0x10fc07184bf097a 0xac11e8b9b0446)) (q (w 0x2e3a0c1c403006a 0xc11e86010e0a 0xe640148bdc872b 0xa241d0c42504aa) (w 0x88c21f80e101c6 0x2e6c11e84bd097e 0xd401580030806 0x131614484248987))) (q (q (w 0x19ec36282d916e5 0x2f0c01481cd0d0a 0xe645ca82550a5f 0x38407184c5083e) (w 0x8f4261893f108a 0xac00184031736 0xf0428244c3806a 0x8d41d044c5911e)) (q (w 0x38c3e3807104fa 0x88c21f818301c2 0x8f425c84bd097e 0xac00184031736) (w 0x14ba11ac4c3006a 0x109412a82530732 0x2f121d0c003047a 0x252282c7c704fa)))) (q (q (q (w 0x9420e4c1d30392 0x1b140a181c90e0e 0xf1c16c82d709e6 0x12044ff8b730772) (w 0x1ab449f8003047a 0x1a2402c85050393 0x2ec456867b0cea 0x38407183a1016e)) (q (w 0x8d449f83fd108a 0xc2018b9b0986 0x148a0e9c0350056 0xc11e82d303b6) (w 0x8d61b7850483b7 0xe4c21f80e103b6 0x88c02c831f073a 0x12e425e84bf06fe))) (q (q (w 0x2dc210802b047a 0x19ec3568681115a 0x2e6c05d86750d12 0x74c21180b90006) (w 0x2eb20edc0350806 0xf1e421890b05ae 0x1d7211ac0b70469 0x2e74192837f0a0e)) (q (w 0xc9627783b90726 0xff442280e1046a 0x1b9c37781db127e 0x108421180bb115a) (w 0x100c5cd823d03a6 0x74e01a802b0006 0x11d407183950f45 0x88c3c78461087e))))) (q (q (q (q (w 0x2e6c11e84790306 0x12fc25880350806 0x74c01584b90f32 0x1b4c5fe87a28307) (w 0x1e640c18423115a 0xc20184b10972 0x60e0e980350056 0x11841d68b2d0e31)) (q (w 0x72409487990222 0x1a243d18059057e 0x107c33d8675098a 0xe8405b80bb115a) (w 0x24fc2018b9b08f2 0x1e3c42280e301c2 0xac001818307fa 0x255a0edc1d3006a))) (q (q (w 0x12944d48b2d17c6 0x1184483898d0cde 0xc943cc4223857e 0x1bbc1e387a30446) (w 0x2ec456867b0dce 0x76c2108423016e 0x21143c780e101c6 0x74c0c1893f07fa)) (q (w 0xc2018b9b047a 0xc12015c0350056 0x30d43e64035951a 0x192425c82d31032) (w 0x157c2b187810c8e 0xac3db802b0f3e 0x208c05b8aea8307 0x11b20e9ca51084a)))) (q (q (q (w 0xc7440c8403019e 0x1894241829503a6 0x1edc3cf855d0c46 0x100c2b185cb0476) (w 0x23ba0e9c02b0ac2 0x29442128823016e 0x98c3318a2683b7 0x7e2111c0b7004e)) (q (w 0x11e425888370f02 0x76c1118861064b 0x15740e988330be2 0x1edc3cf87e906e6) (w 0x172c122823b0306 0x100c01585610ac6 0x76c2fa882283a7 0x33c1b741db94a2))) (q (q (w 0x157431184831032 0x143c40c42238ac6 0x158c2ae86230906 0x266a1b9c02b0f3e) (w 0xc943ba8423123e 0xdcc419860f0be2 0x10fc19d83411056 0x20dc3c081d301ca)) (q (w 0x172c11d84b10306 0x1edc20185610ac6 0x9ec3db41838056 0x60e01581830f3e) (w 0x20cc41185f11205 0x20ac5d782230642 0x10ec0ed8543063a 0x3942e5823b04d6)))))) (q (q (q (q (q (w 0x100c42280e101c6 0x15842af83790ac6 0x1edc0c1827b0fd2 0x267a0c1c02b0f3e) (w 0xac2b085630806 0x874156402b8306 0x74e11e8b4c8307 0x7ec0edc1d50da1)) (q (w 0x9ae0b489668447 0xadc42088c503c9 0xd062cb854e864b 0xdce0e1867711ed) (w 0x8841bcc1850351 0x8842ce85b8872b 0x21121d0c91f0c5e 0x19ac1bd43ad8972))) (q (q (w 0xff62c281c2878f 0x23c44e389670385 0x69c0d581ff123e 0xdca236c16d00e2) (w 0x17439743738582 0xb0412e447580ce 0x16242a744c3819e 0x1145d744c58c92)) (q (w 0x148e0f581c28a0b 0x97412381650385 0x14be160826184c2 0x23ec1a785ab0aa1) (w 0x3a439c45398312 0x124c251801e8ac3 0x16760fb86488b0b 0x14a22d5c47911a1)))) (q (q (q (w 0x19622dcc5790652 0xe242cd81a9040e 0x9ec49182b3123e 0x182e17383888bb7) (w 0xf9a306c57f10e5 0xad449783890b36 0x2bc21f3c61b0eb6 0x99a317c4910942)) (q (w 0x3b44a7426785aa 0xdb41e5835685ab 0x16242a8466386d2 0x5bc19885288cdf) (w 0x1a5e01488ce8d0f 0x1ade2e685d90a55 0x1b4e07680e90e61 0x2e1412885191885))) (q (q (w 0x1b7611e8483053e 0x211413983bf0a09 0x13ba282c403087e 0x1b865f4893f173a) (w 0x69c373c1ff031d 0x5f413946f58356 0x1c2e4ff84208e0f 0x1c3e243847f117d)) (q (w 0x281238ac295045d 0x1d0e139871783e6 0xfec28783d30fc5 0x19f6173867c87a7) (w 0x8a23a2c81b09dd 0x49a0c1c8c70306 0xab4184474d822a 0x5440a981a28613))))) (q (q (q (q (w 0x1d8e0c08bcc8ebb 0x2682337c33b0cdd 0xa4212476d8902 0x1ac23bac2551516) (w 0x58c23d810f0d46 0x38c056829d052e 0x94c12a84230002 0x2b6201823d0eea)) (q (w 0x94c12a829d02c5 0x8ac10f81c28d47 0x8ae0708288843f 0x1bfa114c2bf0451) (w 0xb346154289895a 0x1684174896a8dff 0xe245c047798bf2 0xa9a3d0c2b5125e))) (q (q (w 0x268432741cd839a 0x1f962ee80b4854f 0x152a3f4c92f0c69 0x5445a4454b895a) (w 0x206e15c878c901f 0x1542412cac7055d 0x15fc16f48398b2a 0x1c9603787249083)) (q (w 0x1836319860d0601 0x402427c5950b75 0x21042da486f80be 0x21064ec85930626) (w 0x21ca43cc0530aa5 0x2e0c37742bd857a 0x226620184230e8a 0x16a42e685d10a99)))) (q (q (q (w 0xb2c2ff83050c6a 0x1bac1e08bd50c8e 0x11e4240847b0c6e 0x211419d80431132) (w 0x16a620184b9124a 0x1e6423084911049 0x77430986330afa 0x2742319c225151a)) (q (w 0xc143cc88730afe 0x1284563874a860b 0x46408d8461035a 0x184c2ea82930f32) (w 0xc1417e8a8d0c66 0xca45bb8a088233 0x149c2928611151a 0x1244563838e8237))) (q (q (w 0x1dcc23081ad0942 0xafc00185a90232 0xa4e2f68b488233 0xafc3ab81191355) (w 0xbf62bb817a8233 0x9f403888e70451 0x46a08cc119060b 0x17b44df87d70bbe)) (q (w 0x9f4114411b8aee 0x16a63bd879d0453 0x21043d241198232 0x12b415746338eae) (w 0x1c4473474b8932 0x16862d0854e9147 0x4642d483050c65 0x16a61e08c1c8233))))))))) (q (q (q (q (q (q (q (q (w 0x1a7c3c685f10e79 0x206c08c87570236 0x18ce11481198232 0x8dc319827d0eb9) (w 0x9f445141198232 0x46633681188c67 0x4643c082290f3d 0x46c3cd41198cda)) (q (w 0x155c33683050eae 0x46615f81190056 0x26fc23c85df126d 0x1cf62f685771176) (w 0x1e7201ac8730069 0x145c44a475d8aae 0x144a40dc02b1162 0x100c44a831d1762))) (q (q (w 0x1f5e3eb8a8c915f 0x1a2c0e4c0590391 0x22b433c867b1132 0x2c1c3e384b91736) (w 0x1efc20180bb0172 0x22ee08c87a70f9a 0x225e3e3889707a5 0x155c462c8bb1035)) (q (w 0xac201873d0f92 0x1d12466c1190f4e 0x1bbc25c868b0392 0x22b411a86790cf6) (w 0x100c5cd80bb0172 0x8d61a488388393 0xac2ab88c50f4d 0x251c289468b8232)))) (q (q (q (w 0x1e842a58b0b13fe 0x225c45788bb115a 0x1d7c3e687bf0806 0x15dc466878f0f4e) (w 0x144e08c868b0f92 0x2cc42c98bdb10fd 0x46428987d30c1e 0x1d7c3d0854a8d17)) (q (w 0x1f245f78577137e 0x186c34587cb0aae 0x144c3e9860f0f1e 0x1682289c1190056) (w 0x152e2fc81c300ae 0x25522d0c3291255 0x16ec0cb81870322 0x27d41f58595046a))) (q (q (w 0x213a11aca4111c2 0x15f42de459587d6 0xe242ca89f507e6 0x16563af86110c26) (w 0x8d431a847910c1 0x155c3e585950be2 0x46401585130f1e 0x196a11ac513058a)) (q (w 0x16d42de8a1d06c2 0x26fc48f82b30442 0x5b436f85270bbe 0x8d43e485770f1e) (w 0x144c2f881190ebe 0x15c2d1854e846b 0x184430989f50386 0x11b202bc75f0bae))))) (q (q (q (q (w 0xace3c7875f10e2 0x2e40e480e10a09 0x155c11e881b0176 0x1e9c3e687bf0056) (w 0x8d430d8a370f1e 0x100c21041c98232 0x16dc1ac8be486c3 0x24bc15a85970442)) (q (w 0x15c1b084790c72 0x9ac292831d0652 0x15dc2f6875f0a16 0x15e08c878f0f92) (w 0x28e423c81230841 0xac20189250a66 0x8d451b8c010972 0x1f242bb85ed0c36))) (q (q (w 0x72402b87cb0f1e 0x27fc4a341238232 0x20f40ac88ad0dbe 0x100c11e82510f82) (w 0x1f2c3e487cd0f7e 0x3004091829500ae 0x46411a87a70392 0x30c29c872880af)) (q (w 0x1c458c826101a6 0x1f2c3c7875f10e2 0xb1401587c90aae 0x46411a80570be2) (w 0x15e08c80570566 0x265a08cc2e70385 0xfac5784123844e 0x2274554892e8393)))) (q (q (q (w 0x8d62bb85ed0c1e 0x2c4a159c17d0cdd 0x1a0453542b585ce 0xd8630983fc86b3) (w 0xaba1fec5830f09 0x1374619446d89ba 0x18d41b086368a27 0xed21b0c4a5125e)) (q (w 0xca425683f500f2 0x3344b143f58b06 0x160e0688aa08a73 0xa1a2cac5fd1169) (w 0xe6419142878c42 0x165e3308a348647 0x203a2d1c6691339 0x19ac5ef462182ae))) (q (q (w 0xff62f683fc8cc3 0x289a345c3110fe1 0xc5f3430d861a 0x1e161228c0e8e8b) (w 0x14ba155c2770555 0x9f40c1452f9226 0xf4e23083d28307 0x9823d0c6671081)) (q (w 0x17b41b04261951e 0x1bae18786ea86c3 0x8d2192c2770649 0x5fc2e342358cbe) (w 0xaee17282ba8b8f 0xa220a5c0050295 0x197c1f3428980de 0x1fc61878b7287cf)))))) (q (q (q (q (q (w 0x2a0207bc0f701f5 0xc28240fb8d16 0x17c416288c28a0b 0x18862f686208d17) (w 0xd523c2c40b0f09 0x199c15d43558182 0xf9e16283e68577 0x1c223f8c9ed0fe1)) (q (w 0x270a384c2c5019e 0x1ddc174880f85ce 0x124427c48398c1e 0x5b414948418996) (w 0x210456383c2909f 0x83e1078b148787 0x1664016860b0cb1 0xc7460c8638805b))) (q (q (w 0x203c189460b88f2 0x196632f860f0ef2 0x4ea3bcc9f31139 0xffc3924841822a) (w 0x1bc14483388e4b 0x7c612428987fe 0x1eae26984c90f56 0x24ea130c91f04c1)) (q (w 0x1d743cd48619796 0x225430584228ebb 0x11ec375460b8806 0x10f402188990902) (w 0x132415748978806 0x24c4159864c915f 0xf0a159c4b9124a 0x17b44b843c388c2)))) (q (q (q (w 0x16a430548b58aee 0xb1432685ff116a 0x17b416988a501c6 0x10f449280430aee) (w 0x16a620180570972 0x16a62d485330131 0x1d1226ac3e909a9 0x10842118899004e)) (q (w 0x81c2e88b8d08f2 0xcec0218b39163a 0x100c21e843b061e 0x164c18985310eae) (w 0x183c32f8b310962 0x22ba103c02b0eba 0x2f6c10387990b2e 0x197c2c98b310bf2))) (q (q (w 0x81e015875d0c1e 0x1e642e8c2d30565 0x15c015875d0806 0x19ac1fd83c29133) (w 0x81e10387a51132 0x29402183930619 0x12c421e843b09de 0x1084013831d1182)) (q (w 0x1e943ec84790846 0x81c28684030f32 0x100c2e880568787 0x22be1e187991133) (w 0xf0429988970f69 0x249404c830f0056 0x22bc3cc84b913da 0x26620180570786))))) (q (q (q (q (w 0xf0618e82c51169 0x249418785a90131 0x100c1e187990972 0x26610380570056) (w 0x12442508599055d 0x1e941fd87d90b66 0x264103866b0aee 0x2bf40ef8b78861f)) (q (w 0xa3c09e43c38a16 0xbcc0e183d90596 0x76410285a507ba 0xfec33085b3042a) (w 0x15dc2f687570786 0xa3e14a863d0cd6 0x247c1fd89830cc1 0x19ac187873d051e))) (q (q (w 0x100c10385770132 0x174204cc75700ae 0xffc03242078806 0xbe40a087530472) (w 0x24b40be8bcb03da 0x1a9c34080710dfe 0x2e6c11e80b90176 0x20a441b87bd1036)) (q (w 0x152a032c0030806 0x1374147c3891282 0x164c59882e7163a 0xc3e307865f0626) (w 0x153a032c065103d 0x164c2fc830f02a6 0x14c404c805700ca 0x70c2bf87da8787)))) (q (q (q (w 0xc4c59e82e70712 0x26402b80650cbe 0xf0c0ab85d90a62 0x155c41840658e26) (w 0x155c3da43c39052 0x8e4144454b8f66 0xbe40a0828993ae 0x1bfc4968bcb03da)) (q (w 0x2e405d86a70d02 0x206c5cd823d016e 0x155c3bd882b102e 0x264201841b086e) (w 0x15c015854b0006 0xe4c04a82888b53 0x16418681c7039e 0x1a24210808304a2))) (q (q (w 0x27fc34786bf14d6 0x2e0c33d86810cea 0x2abc05b80b90176 0x20f45cd823d015a) (w 0x20844118777102a 0x100c20d84370b52 0x1942a580030132 0x205a032c0570056)) (q (w 0x1c4c03240839156 0x108445b852080cb 0x93c1bf85bf063e 0x2e2c3268bd50c92) (w 0x2f2c4fb81f716aa 0x2e6c4c980bb1706 0x2064169893b1036 0xc2988403040e))))))) (q (q (q (q (q (q (w 0x73e2e887b0815b 0x73c05685d11029 0x2b602b80650806 0xa2633583d30131) (w 0xc362d480ad815a 0x205449285371275 0xc3401584031042 0x19401580ad0a96)) (q (w 0x267a032c71300ae 0x10841288149050e 0x1fcc44a823d115a 0x2182056c5310806) (w 0x11e45398b9b03d6 0xc05c80bb0842 0x15c20180ad112a 0x56413585310a1a))) (q (q (w 0x15dc292831d15fa 0x142c310830f0bda 0x73c3de40ad8132 0x15c201830f015a) (w 0x19404c850b0c42 0x15dc2528b0e815b 0x264056866b0c42 0x22b44ff40ad80ca)) (q (w 0x1f6441b8831107a 0x100c44a842108f2 0x52600180ad00ca 0x94405c80bb06b1) (w 0x8f44588b9b155e 0xc20188371062 0x227414a8920839f 0x1b7c0ac81cf0cbe)))) (q (q (q (w 0x15dc2f68149063a 0x52602b80ad00ca 0x73e149815904a1 0xa540e785d90469) (w 0x197c44e81cf847a 0x15dc2f68149103e 0x22720a4c0650c42 0x5243de865f07ce)) (q (w 0x1942bb85ed0a1a 0x56436f41498132 0x109414a831d04ae 0x15dc2f684030c16) (w 0x9ae299843a846b 0x193429b81f71795 0x257c02182d31276 0xac20184b9124a))) (q (q (w 0x1cea143c0570006 0x8f45cd817f06b2 0x205c40c82d31276 0x8d405c80bb050e) (w 0x19428684030006 0x8d602b8149015a 0xb4c49885371249 0x8d43da87b10972)) (q (w 0x15c01584030292 0x8841b040ad815a 0x2b433586210cc2 0x14ba032c09900ca) (w 0x1c458c80ad819e 0x26403285f104f6 0x8d62f882608293 0x12c44eb806b0bb5))))) (q (q (q (q (w 0xf8427a84ef0282 0x8d4110859b0b76 0x108c05b827b1226 0xf0c32f80830b56) (w 0x15c01584030292 0x52603285f10132 0x23ec1a7896103b9 0x8d406980c30e6e)) (q (w 0x9ec0388b19123e 0x225418e842308f2 0x26420182070ee6 0x15c0a480650be2) (w 0x8d40388b1880af 0x22643b9827b0187 0x19404c8057016e 0x187c1d640578292))) (q (q (w 0xac0a480570106 0xf0202bc0650132 0x5b414986df0bbe 0x19404c840300ae) (w 0x247c4f581c280af 0x155c3bd40658be2 0x164c4e640998eee 0x34e0a981570f16)) (q (w 0xc6a02bc28900ad 0x52600d801f002a 0x1d9a0eec0ed0ac1 0x81e531825702be) (w 0x1bcc5ce84670875 0x184431842358dda 0x125425382ae84c3 0xa2601b842c850f)))) (q (q (q (w 0x4fa149c76909e5 0x1284549430d8112 0x8040e1430f8922 0x44c03d85228403) (w 0x1a04094812d14d6 0x81a1acc02301b6 0x181c237420794d6 0x94a1b0c4bd0812)) (q (w 0x32439c423f847e 0xeb606489748727 0xb4c25c884b0ba1 0x12e442582b28783) (w 0x9cc02284408567 0x12ac3f443e781ca 0x17fc26244258bde 0xc52237c5d70bbe))) (q (q (w 0xccc1c7801b003e 0x45c00f4333866e 0x12542538af0866f 0x1486204843c898b) (w 0x19d4291c691017d 0x94128452f8006 0x102c60145618a5e 0x5f433789248b53)) (q (w 0x12e4487884b0c9a 0x35439b45ab85a6 0x21404e45d1818a 0x25a42ff87ec8bb7) (w 0xf3c00d460b8c96 0x12740d6461f8746 0x6dc04041ad8cd6 0x19be3658a66836f)))))) (q (q (q (q (q (w 0x69441f81e105f9 0x1e641c4805d08de 0x4b41ac81130e6e 0xa542558129075a) (w 0x3443b988190006 0x2d8c07282d31326 0x1f020f0c93b02fa 0x78411e82fd8ac2)) (q (w 0xb4c5b1899301ca 0x15fc01a41e180ae 0xd631a86370c26 0x30043e382290f31) (w 0x6b440f877303c2 0x7840d687b083c3 0x8a638987f883c3 0x26a0f0c05703c2))) (q (q (w 0x17bc2bb832d06ea 0x1254208842a86b3 0x1a3421243758bde 0x1d7c3078aa510fe) (w 0x24022b0caff08df 0xd22bfc27d00e2 0xd615f85ef0956 0x9dc18042bf8f16)) (q (w 0x59412f4637846e 0x183443985e304ee 0xae411b82770c6e 0x9de1738a2084bf) (w 0xae630782e91719 0x154a173c61106f5 0x1324598437b8e0e 0x183606b863a8bc7)))) (q (q (q (w 0x288231bc4e50d19 0xfac1b5463b85ca 0x10bc14a8b528d1f 0xc6235fc5ef0c6a) (w 0xb0c032473d871e 0xb0e11289e080cb 0x4623b3c2d70d91 0x11b208cca210c6e)) (q (w 0x1394289446d89ca 0x270c13b8c328a27 0x144c0fc868d092a 0x2a94307877b0f6a) (w 0x7e626e81f884ef 0x20e45108a45092a 0x1fa60fb88be8fb7 0x10bc081841315bd))) (q (q (w 0x1e3c3ab80348fdb 0x117c5f687ec806b 0x3b407483148fdb 0x2fb422f87ed085a) (w 0x288420882ae8fe7 0x183c2f782b90d7e 0x12ac22f8757154a 0x203a15cc23d0f4a)) (q (w 0x18de3078a210c6e 0x18dc157828703f1 0x1d5c3d2878d154a 0x47c49241f98572) (w 0x212c326896904de 0x12e45cf82d301ca 0xd601a81f9023f 0x17bc06884ab0fe5))))) (q (q (q (q (w 0x1fb215cc77703f3 0xd43cc463781a2 0x203e11381c2806b 0x11a240dc5a90a5d) (w 0x54199801f0636 0xcce25384950036 0x1e3a04dc45f0135 0x13a401a84698cda)) (q (w 0x10f40708636894f 0x13cc3b4848d0812 0x15c30d8bc109e2 0x1e7c3ab87910bde) (w 0x197c4bd87a50956 0x123621b84e9006a 0x28231bcb550f49 0x1e402d801b07de))) (q (q (w 0x4b41d681150e32 0x14e606881290a72 0x2940af80430a5d 0x212c3058251124a) (w 0x1e34178896911fa 0xa5431682c50c6e 0x151c04382270a72 0x17bc02b81410e7e)) (q (w 0x25ec3d284ab0eae 0x10dc27480350cbe 0x129c3cd848d01a2 0x89e3ad87f2806b) (w 0x163a178c9ed106d 0x212c246c64703f6 0x10c37544a78b82 0x10b229cc43b087a)))) (q (q (q (w 0x117c255858f81a2 0xcb45f5460b865a 0x5da31bc0d10c5b 0x20fc06d80dd058e) (w 0x1b7c29285df1776 0x17bc2bb84ab065a 0x2bfc15f4035806a 0x19b418241778cda)) (q (w 0x1f4a163c035057f 0x294436443058ac2 0x71c16686810d86 0xbd4191802503de) (w 0x8f43e0825105f6 0xa541a186348647 0x8f41f383050646 0x11e42d480030bde))) (q (q (w 0xe543f3432389e2 0x9ec22f807117da 0x146c3d9406580ca 0x10ec20085c5113e) (w 0xdb41b5831d0676 0x217c2b6845f00e2 0x1ef43c580648687 0xb1c01a83230686)) (q (w 0x13c423c84f307c2 0x1ef40af867480cb 0x2dac44f851f0e3e 0x10ec07284010b8a) (w 0xdac18e833b0882 0x20a422f807106da 0xf8423c80650cbe 0x186c27984f11782)))))))) (q (q (q (q (q (q (w 0x1962d48003006a 0x15c31a829505f9 0x12ac307823d0bde 0x344392854685fb) (w 0x1e2c191c7530956 0xd4182814105fa 0xf9c03285a9058e 0x5041914343847a)) (q (w 0x186c32f8a370f16 0x89c13d8b908647 0x17bc02b84ab11ae 0xc8c1a18227806a) (w 0x7e2032c03500ca 0x19408f83238ebe 0x19b446f4065858e 0x222419688a88687))) (q (q (w 0xdb21a1c5770686 0x22a21cac32d08be 0xf8428dc32d08be 0xd431b847909de) (w 0x117c59f406580ca 0x11be32f846e8a3f 0x20b21c6c0e30719 0x217413982d1059a)) (q (w 0x13d458882fa8ac3 0x197c4df8479052a 0x17162bb860f0fb2 0xdea212c77b0849) (w 0x10921bdc33b0872 0x183c32f8b310d1a 0x197c0bb8304884b 0xae20bbc0650972)))) (q (q (q (w 0x172c38081b10d4e 0x74c21f82cd0a7a 0x102c0718a991326 0x12cc25c861b05fa) (w 0x197c2128aaf0bd6 0x5dc11e80650962 0x5dc25587d882ef 0x1e2c0fc4177844e)) (q (w 0x19425c81770363 0x5de32f802c80cb 0x12ac06e82c511c9 0x89e336825e83a7) (w 0x1f4c3de80dd0649 0x1bb435e425f8f16 0x1ca41ba801a8573 0xcb406a83eb07e6))) (q (q (w 0x1f241ac83430b5e 0xd402b82c71112 0x53a17ec0650aae 0x1c4395836b094e) (w 0x2f041f08889046a 0xa4c1f384f309e2 0x8f423787d30972 0xbf416387cd0f4e)) (q (w 0x53e001803500ae 0x16a41f389b505f5 0x11e44408295047a 0x8d62ab800309e2) (w 0xa4e24a84110d7d 0x26422f8177148a 0x2a942ab85310c1e 0x12c42e2823d0cbe))))) (q (q (q (q (w 0x19401a85ef046a 0x72428d4177829e 0x5dc2a58bf1092a 0x14c431e80350c36) (w 0x197c55280650aae 0xb41498c3282ef 0x1dec11e845f0a26 0x2a9430780350f6a)) (q (w 0x1dc42dd402d8cbe 0xb2c25882f9042a 0xb42c983131662 0xb6307814f0cbe) (w 0x8d61d383a30a49 0xf0a016c1770059 0x182c0bbc531023e 0xa4e0168065029e))) (q (q (w 0x6c2163c11f1061 0xb4163823d0b56 0x1ed20d8c14f0526 0x53c0d887bd0782) (w 0x89a016c293005a 0x17bc0e987c90eee 0x53e0328557006a 0x197c55287770fb5)) (q (w 0x16641e689188363 0x26fc19985d90742 0x5b442786210fb2 0xd40d8865f0c1e) (w 0x5da0d8c0650aae 0x53c032803503a6 0x1f2a0a7c02d0362 0x228c0614177952a)))) (q (q (q (w 0x21c40bb80c381ae 0x5de0a7802d006a 0x30a0d8c65f04ed 0x34c32c40c384f6) (w 0x6c6126863d0362 0x6c416380c30069 0xb60bb814f005a 0x30e3e585570f91)) (q (w 0x53e01a82bf0645 0x26041b580511595 0x275c22f807107fe 0x19401681410c16) (w 0xb60a78437006a 0x53c08f80d303f1 0x55c48a402d805a 0x117c2c7403582a2))) (q (q (w 0x196208895a80a3 0xb6016877303f1 0x1b14340838d1561 0xb208fc2cd0dfe) (w 0xfcc00a402d835a 0x294297414f87d6 0x6c616987a482ef 0x74e30482d70c95)) (q (w 0x1f32113c4830c4d 0x110a13bc7b71582 0x82c18a42938ba6 0x1e0128006857f) (w 0x242163c17f13a5 0x4ec09b83db008e 0x124427e404781f2 0x3e62fd85a28123)))))) (q (q (q (w 0xbf63d680570f5d 0x1c9a182c02d0f29 0x1e5a191c02d00ae 0x11544d7433380ae) (w 0xcce19987948687 0xd6653680571525 0xa4a048c4c70121 0x125c03242938b9a)) (q (w 0x167c1a88b1c80cb 0xa8414c8bb88743 0x1ebc01588d6884b 0x11be03687408873) (w 0x17842ff89f1088d 0x11f41bf44958bae 0x17742f48442894f 0x2adc33985bc8a27))) (q (q (w 0x163e01587c48a7b 0x168e02b802d0ff1 0xd2c0a981570aa5 0xafa2d5c76f0bfa) (w 0x1be422c83630332 0xbf20ccc34b0bfa 0xe3a15fc7af005a 0xa7c17942fd8926)) (q (w 0x4c00e87188b77 0x128c17e46098032 0x235c2fb826485fb 0x55414a829f0eb6) (w 0x74009872702a2 0x60b8032 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,32040223829836485148057621),(4,125908847091925),(5,222108194734179),(6,1013431976714764493),(7,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(21,6980034645),(22,16980287575),(24,1108005919353659542),(26,15369674915),(28,8412688191692588884104),(35,8006742707586993356937),(38,999917878961578119),(40,14765695172),(43,16979255381),(48,69827377856572),(49,1324114369768120326),(50,17114554581),(65,1035953273654026336),(72,9445872500154771898583),(75,8191327261155854041236),(76,126459139350633),(77,125908377288852),(83,155035032051733),(84,77077212192565436492202119),(86,1098979476296286377),(94,828755251175686193),(97,1035953271506542656),(105,15503483006),(111,7859141737249454235781),(123,882807241924337746),(124,1148555359034204353),(125,20771337617170997999964174930765987844),(126,1148541065248735328),(139,1126021967399051411),(140,1153061706232332450),(141,9445872502352050094242),(142,26297162157934534205808644),(143,144296839149656702550584550842952958754820),(145,114360954527880),(163,118208842612884),(164,124809201172684),(165,161635055099923),(166,972883633726718085),(167,14631444613),(173,119989023840511190087385094),(176,468429893160902701),(177,1315106069726666756),(187,378315014492176388),(188,1067443828376248418),(189,1026919682631049348),(193,1153061705292783778),(197,9076838540037124849798),(198,21104030009139818081447655068085469228),(199,126455515504774),(204,8523364151436378431650),(206,572010485164728400),(207,15089914069593136472110),(214,16980386005),(216,139649251549247),(219,918837137985609860),(220,572024229798355023),(222,101166412382341),(224,123709488275664),(225,102266259734690),(228,981899631423553588),(230,37480611406061045989883941),(231,9408979014204362342453),(233,8523595835),(237,32947139582506186584784942),(238,98966181019700),(240,9372085527155850346583),(242,477901681466855204862901256324),(250,3355828239),(252,16980287650),(256,860289795288826018),(259,8194355953691415560143200380420102),(260,113260906021007),(261,118761216065669),(262,1252047979570151442),(263,131406539120790),(268,25994340371182922812669956),(269,968375086297038996),(271,837766848812695697),(273,274855635860936928313903366196),(275,563017030140862524),(276,139102448779348),(277,123706399711253),(279,869298094524989503),(282,1099004218328096973),(287,32989308690452),(300,17614238568164229386743457245607403566),(301,16980386012),(302,846777897163456660),(303,9371905349082270924852),(304,9445872510601273245915),(307,572024227247915055),(309,4095650118955552137298),(315,7084360440965059412075),(323,1139532216055480488),(324,8117540287062857785477),(327,42540468468895521613713903614246068386),(329,1103503968993730758),(339,172880724449102892452884916941992057323564),(340,139102718173394),(341,8449478080004202184840),(342,106115557081250),(343,119860593524904),(345,1040401339421220926),(346,140200551743650),(348,2679079),(349,1148553159809441954),(350,1139516821416157346),(351,139102583685172),(352,103915996954786),(353,1139516821281841314),(355,495453140528439343),(359,69825297129531),(362,138548599619708),(367,1148524020670759074),(369,9445881489759491457199),(371,1153060608197492955),(375,563000534983155748),(376,17046528094),(379,122407539720160235898421252),(382,123709890871459),(386,139099495915604),(388,9445602261634255274146),(389,9076798003793396162710),(390,999912929481638033),(391,9335065932723455115348),(393,140204712976574),(394,887298196832829572),(395,896305396087570564),(396,950348591616016516),(397,124804368744580),(401,1139490979067232343),(402,869294245227544724),(409,139102583947432),(411,9224371956932157210771),(412,4665518774183152036644019984539784),(415,468430992672677895),(416,1108012517094187174),(417,140752589611215),(418,1468229558850871302),(425,118761685901447),(426,14899970195),(427,1035945575865442438),(428,9335034403677772824780),(432,572007736318550042),(434,972891882010476677),(439,123706400751764),(441,1148517422460141730),(442,1139531116745236676),(443,6789163008832310009941),(444,6789194548878142144647),(445,74357461319927496484380722),(447,15053020595190753755202),(449,923326993851793540),(450,932334193106534532),(452,102266461036706),(453,986377388634980484),(454,1787976885251268612),(455,119860593524899),(457,7859123705255805616180),(458,125908377272456),(464,1148544913740849359),(469,8744783630414852522182),(470,120960574783635),(480,1040401339421220929),(481,1144040764491153513),(483,1139548160047980764),(484,38387453479846891496267846),(488,123709555245192),(489,17181712553),(490,1144045712428294318),(495,1071978770998018190),(499,51682885386247),(506,139103590523025),(510,1153060609606852813),(518,1751951388109856789),(526,1139531666433941652),(530,21104029996757999467943174895263260718),(534,990910679573102740),(537,118211460251793),(538,9261364524272049627284),(540,963869286303858740),(546,999917878962077846),(549,140202229817479),(551,118209849401494),(564,141304224088128),(566,140202699489448),(567,98965240840208),(570,1135000024628928636),(580,262472305979671137239970709570),(581,119688268305299409180672066),(582,110621398517228527652814911),(586,9261238420729274294334),(595,1010196854899879905402200621122),(609,828761848916770978),(610,9335047913926496256052),(618,123709823844559),(627,14610298723676822290476),(642,30830818516475327010717700),(644,99515802632276),(647,15101116585),(648,4501496501875354517541),(649,999917878962077875),(653,125908377272489),(655,959367887042298004),(656,51683154124822),(657,1747442836317552644),(660,129757741613220),(662,68726725247027),(663,378313914779222020),(668,262474119405294048980687765580),(670,76171034539379102099964080),(675,9335043388883439091857),(676,16980304085),(677,1035953270701236276),(680,130857387475110),(682,125906229469331),(685,11073396756),(688,262474118335216239175805353990),(690,572025878663045180),(691,11207688245),(692,15089936610131060293671),(693,1148557008704159797),(697,1639370194458083372),(698,1639378441399214124),(703,12953395366),(705,10000318548),(706,123709890871443),(707,1135037413527748780),(711,963875880353570880),(712,1648386740299874350),(714,130857387729111),(715,1148557009711014095),(718,572024227046481959),(720,1139544861513105613),(721,139103254085719),(722,1144045712428351662),(724,6308945939),(725,15503482966),(727,15369674899),(728,123709823836368),(732,15369609380),(733,562985691710398512),(738,9408979014198187532320),(739,57181517258799),(744,1008923424519667808),(749,936828446482432135),(753,9445881521098727366875),(755,1022418282630906004),(757,57181517570055),(772,1376419),(773,734155464375803965),(774,9002970480806381134002),(780,74357940935341590908985522),(782,37782953708079925550268453),(783,1076480171736342663),(789,138550881722492),(790,125908847075476),(791,9335065932723052249140),(793,12953395363),(797,140754602811585),(807,38387453524891684802445374),(808,1319612968828518444),(811,15101255815),(812,1148557008704020642),(813,6862949995027451101320),(816,139103590686896),(817,8486475169086804394118),(823,33551602663459632861003820),(826,1751936540138848260),(827,1148555905367113890),(828,1769950938648330244),(829,1787965337157812228),(830,140202632241302),(831,1751958533056086060),(832,1823994134176776196),(833,3318039),(834,1842008532686258180),(835,129757741392005),(837,139100570427539),(838,140754602934447),(839,118761148956808),(841,3252501),(842,3318037),(843,3136216737647807332357),(845,17114521813),(846,6789194545577391988756),(847,12415664180),(848,3350807),(849,88255274473445787856699396),(850,3318043),(851,454899300049502253),(855,3350817),(857,3252517),(859,135805055565988),(860,3252519),(861,3285287),(864,1769972931565568044),(865,247607957346947703477347958790),(866,1783483730447679532),(867,14499618272979467206722),(868,1819512527466643500),(869,1842030525603495980),(870,118759605059719),(871,1135026966690889852),(872,32038895677780574549164076),(873,139648111247486),(878,4612140935321771057205),(880,539061437393782748522743209248337298997254),(881,262474119626695511910847709250),(882,4021840609817492029444),(883,126455716831366),(885,32040297760945562395926534),(886,3318087),(888,14794766178158820032578),(889,14942340130748496445506),(890,8486331029157569429638),(891,14757800630218742456338),(892,15503909011),(893,16980222145),(894,32039854998555396720312336),(895,1819512527936544812),(897,15053110685878018850874),(898,2576175536713549185944262510354485),(899,11207589910),(900,139104798310581),(901,1010191112170141293344006373442),(902,68726725238869),(903,2535563671855448907461402672087084),(904,3318111),(905,2072801),(906,869295894963937341),(907,38085074315869460290175015),(908,92368775725188),(909,1026900988382969956),(912,269901155104287026273338302525),(915,954843394345042004),(916,864771401797632064),(919,1134987379439861884),(920,1143994578694602878),(921,963850593599782998),(922,1035908187637710950),(923,1008886589873487968),(924,810728206269186100),(925,2028404388097684947838993942331398),(926,65894242622850078675615876),(929,311992928795602618697516417046),(930,234199826416320516),(933,139103053660328),(934,120960977109132),(935,4612109407376003186714),(938,1148541614803321039),(940,56631627399206),(942,126459139391593),(944,140752589652181),(945,2150190453584585906418744278794244),(947,14905541226988338266156),(950,21103746035596512793178755023663218732),(954,2028451434957260068077355105665030),(956,77380661434362020106969276),(958,123709823836367),(959,9445877009802451091630),(961,1013431976714739920),(962,47830500802579),(964,127008023134358),(969,15369773189),(976,1148557008704118946),(981,9408852910117267865652),(988,572025878461669447),(992,4026966036),(999,572025877991931983),(1003,77380587539267994372153506),(1004,140204712960220),(1007,118211795656837),(1008,1648386740299874343),(1009,15101100201),(1010,9113637413006729183379),(1012,2251609936497372893390938084573223),(1013,69521130771161211678630024),(1014,9003002016997143920788),(1016,15053115172981817532478),(1017,1098999269652971668),(1018,465521072037195040879723323460),(1024,563003284902903825),(1031,837766849014022289),(1037,3468379745205874638852),(1042,9445746395516713402536),(1046,32040297616812779986280454),(1050,68725584339004),(1054,463924093772251215),(1056,122060489080982),(1057,69827377741886),(1058,51682885672982),(1059,95118830026900),(1060,68726255427661),(1061,69825297276990),(1062,108313439240333),(1064,9408812373322977894598),(1065,123709488226454),(1066,1153061708313116883),(1067,8254898198),(1068,1013432525396541492),(1069,51682885394454),(1070,4161183766),(1073,140202229817554),(1074,103366240919692),(1075,116558367064148),(1076,126456656355462),(1077,972894631594729605),(1078,125908511531215),(1079,101165137297543),(1080,12416622656),(1082,495453140528439366),(1083,119309091897396),(1084,9076838540037124710535),(1085,9003002018649834406069),(1086,12950091770787864870978),(1089,1148541614803321025),(1090,14563410004),(1091,14563410006),(1092,119309897203776),(1093,1108012517094514854),(1094,1040450275608510614),(1095,69827377872990),(1096,968383332164452484),(1097,1139529467276443853),(1098,47834460618772),(1101,69827377872958),(1104,7969605981075069919317),(1105,12349415587),(1106,69827176415297),(1107,69827377741889),(1108,118761216049321),(1110,15089828512195668254741),(1112,3557064724),(1113,990910679573176468),(1116,563017030409134125),(1118,1143996227424780340),(1119,262470492037476332793191841836),(1123,1153061705292906672),(1124,125909182636167),(1125,122060287959238),(1128,140204712886453),(1130,117660160016436),(1131,9999908916),(1132,118761014739080),(1133,562985691710447648),(1134,32040297805993102333558828),(1136,140754468577468),(1137,468430992873914404),(1140,103364026269789),(1141,563017029469773901),(1142,1013428677844189334),(1145,69825498669118),(1146,1153060608801546448),(1151,10134519894),(1152,869295894495019144),(1154,118761551667348),(1156,563003285440184388),(1157,69827377725500),(1158,122604070322241),(1159,69823350849574),(1160,14497022085),(1162,125909249728676),(1163,274854729019115366590001463342),(1164,9445881522749001547998),(1165,16980336855),(1166,1652879341253935148),(1167,1139514621721690274),(1168,4026966052),(1170,572010484829143110),(1171,436899746759057425),(1172,14429888659),(1174,4161183782),(1175,139100905914530),(1176,69825297104934),(1177,9371945894126522908814),(1180,69827377856604),(1181,69823350874150),(1182,9445881521099734106327),(1183,51682885673030),(1185,140753461969069),(1186,9445868003702574022860),(1188,1153027619828400290),(1189,959367887847833764),(1190,563017029805252677),(1192,563009333223923732),(1193,4612172464368527114300),(1196,563000536661000252),(1198,7969952807730374049939),(1202,490942942623146004),(1204,69825297104947),(1206,572010484829167686),(1207,3557081110),(1209,47833453846550),(1211,936845491127328910),(1212,563000534983155732),(1213,1144031964371361887),(1214,1148553160883421371),(1215,114358941237381),(1218,120960977436820),(1219,81919790981202),(1220,9298023808193998979227),(1221,59380540940324),(1223,118761216049285),(1224,140753461944496),(1225,5838979091),(1228,990895283725566097),(1231,67076786634805),(1232,314470321470415540720478142508),(1234,118759605198983),(1235,1153045214430691533),(1237,1153027620096901282),(1238,1153045214162247888),(1240,1148556458747240655),(1241,972894630654935133),(1244,3763487110841554223108),(1246,120958897053844),(1247,1153060609606852796),(1248,1108012517093875847),(1250,68725181653069),(1252,1148544913942036646),(1253,572010485097603104),(1255,127008761372838),(1258,1040450275138142343),(1260,1148544911525945506),(1261,21103644601263457654040081686669410348),(1262,123709555261576),(1263,134155788370125),(1264,1139516821281816738),(1265,1040455223477338247),(1267,2150158273189152981948456065581074),(1268,140204712845505),(1270,8523702366),(1271,120960709206197),(1274,981897982156210240),(1275,8523227183),(1276,1144034165945630846),(1278,140200686092464),(1279,123314344747336099095494722),(1280,122060287959175),(1281,16912310332),(1282,38085074315869460290191404),(1283,8389484636),(1285,972895730905170070),(1286,68725651243067),(1289,69825296998447),(1290,1013431426019229760),(1291,1040453574210543826),(1292,14462814842529937571886),(1293,1148557009711120606),(1296,140754602811582),(1297,454892702778163205),(1298,68725651284027),(1300,3837386693622905561120),(1302,262473817100029646078455365636),(1303,3837386691975785865248),(1304,1153061707843240112),(1305,486445941273698372),(1309,631423777755100336306609701014),(1310,140203236540631),(1313,108312969494662),(1316,4094124070),(1317,127008023158934),(1318,98967322140813),(1319,68726725025851),(1321,69826370846779),(1322,1153045214564942037),(1323,67623992074276),(1324,66800715437450194964250757),(1325,113811265822860),(1327,8043748802220791185540),(1330,269902968788186869195566759980),(1332,69827176546369),(1333,14905446628856040955950),(1334,981902380337037398),(1335,9408947493957323702462),(1336,50583642480708),(1338,127008492937429),(1339,1040450275608494216),(1341,38388006931716396070641746),(1342,1144032512986611838),(1345,122408425186410819356295234),(1346,1004420928631717972),(1347,51682885287958),(1348,563003286044188704),(1350,106115355779234),(1352,9261364504478491115668),(1353,981901280825409620),(1354,117110941851817),(1356,5838782483),(1357,8412688191692588777604),(1358,8412688191693260423366),(1359,73752444949314404689027219),(1361,1148517422661386385),(1363,114360954527884),(1365,454910295165779973),(1367,56629211316271),(1369,807170154911494033511581073447),(1370,468430992672694351),(1372,292766964148076561),(1373,1148538315999994054),(1374,123709555261636),(1375,1148553160413692102),(1376,563017030878896181),(1378,563017029335531597),(1379,140752589619407),(1380,8191282194922742087814),(1384,11275526276),(1385,122601385640006),(1387,92369379704964),(1388,1153047412648550576),(1389,968366288995926148),(1391,950348591616041092),(1393,756685011478978694),(1394,118759604945031),(1396,118761685311583),(1400,981897982156111924),(1401,107761266991175),(1403,936845491127328904),(1404,1099004218327867565),(1405,11275509894),(1407,140204712829121),(1408,123709353820293),(1410,563000535318634528),(1414,9003002018649834406021),(1420,1040432680737775752),(1421,47834460635158),(1422,1148548762367180998),(1424,1153045214564942039),(1425,140202833805520),(1427,9445804952206936891567),(1428,123155436830816),(1429,140203236540623),(1431,1031427680908943508),(1432,1153061709118496990),(1433,999917878962151559),(1434,118761216065705),(1435,1153060608667254977),(1436,140203236311206),(1437,17114341545),(1438,140204713099439),(1441,9002984002601856114836),(1442,9076798002144061571207),(1445,179776997064803),(1446,7181320242),(1447,1153052360450580625),(1448,572025878663061569),(1450,69823350931504),(1451,314468809833471633322033012780),(1452,139102651064525),(1453,1153061706366836926),(1454,7121289990348714901666),(1455,130857387614374),(1456,1013431976446263501),(1457,69823350874134),(1458,9076798003793396162695),(1459,9224385468831423414426),(1460,562985691106394148),(1462,10133946418),(1463,112711754195080),(1464,3210030734989714432004),(1466,140751381332143),(1469,9335151498367663227076),(1470,140752589668557),(1471,129757741613093),(1473,15089819494550180372486),(1474,563003285440069692),(1477,69826371084375),(1479,170161456337575601869779096912309474443270),(1483,15053110685878018891834),(1484,563000534513369133),(1485,47834259169287),(1488,563017029805154349),(1490,69826370846742),(1491,117112082702469),(1493,15101116612),(1497,9002961468658854166676),(1499,125908511531156),(1500,2576128491667288936085707345477676),(1501,1022438075987951764),(1502,572025879535558743),(1503,563003285574426644),(1504,53332622811168),(1505,69825297096763),(1506,101166412382356),(1507,101166412365847),(1508,959359089606967428),(1509,30830043577577798159613956),(1511,1747451633954234372),(1512,17614096561584327188230061121174118446),(1515,572017632325853246),(1516,1008926177124515936),(1517,140754468847821),(1520,140203236565190),(1521,130306893258900),(1524,119687567288493311217205314),(1526,14765695109),(1529,118761551495318),(1530,9999654948),(1531,118759605059731),(1532,869298094323564692),(1533,1153061709118496958),(1535,549493036447842323),(1540,122059146903687),(1541,122058542735495),(1542,9371945897976021762183),(1544,69218124462923470450475144),(1545,7969889745238882320518),(1546,1157564204535513140),(1547,1153045214564884688),(1551,1099008066954502340),(1552,32040223973969267557703684),(1553,32040223973969267557703701),(1558,2150173131189928839054456693186604),(1561,1035947774888738918),(1568,1576329145255452749),(1569,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2705605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc2310c39f0911 0x21f426046358d36 0x18de13d87188983 0x1ce2323c2d31749) (w 0x69413d82150b76 0x743ab80711146 0x54c0a880190026 0x16ec16980d28b77)) (q (w 0x64009801d0e52 0x273c39945bb8ef6 0x54c2dd87870646 0x64009801d02ae) (w 0x11e431445bb8ef6 0x18dc4a546bd885a 0x640aac15102aa 0x1c6231bc013003a))) (q (q (w 0x117c21b866300e2 0x7400c85bb0a62 0x127c09646bf8026 0x8442681410ee6) (w 0x69410a823905f6 0x18dc164875700e2 0x182c0df8153036a 0x1e1c39486bf0836)) (q (w 0x4c00e81510646 0x23a45cc40218032 0xbcc05c8025023e 0x1f0411e8aaf1242) (w 0x1ce41648081053e 0x69413d82150472 0x1d5c2dc80711146 0x843b5802b0132)))) (q (q (q (w 0x6fc0a98151036a 0x16ec29887810eca 0x7439483230f0e 0x198a010c0190026) (w 0x1d5c03888a301fe 0x14c400c8895063a 0x1ce2040c0b7086e 0x20430585090f82)) (q (w 0x1e1c2dd8021016e 0x4c00e87290646 0x146435e40218032 0xcfc3784081863a) (w 0x119c05586f7001e 0x141c3c087650c3a 0x3c4858634801f 0x57c04089530ade))) (q (q (w 0x1c9c229823d1242 0x4c39985570c16 0x1f0405b8019003a 0x15243c3400f8c16) (w 0x1c9c39485bb001e 0x6400e80130e66 0x3c48a8776801f 0x74393815702a2)) (q (w 0x1d6a007c0190026 0x74393800f02aa 0x228a007c0190026 0x2063ad875704f6) (w 0x3fe26c84df071d 0x556307865f137d 0x320abc29f0ac9 0x2ec10c400d8946))))) (q (q (q (q (w 0x2620dac23d0172 0x26629881510b72 0x2a0c3f888f3054d 0x19ac3c5877305a6) (w 0x1e043b288e10cbe 0x1e1c53586cb0722 0xa5414f8297053a 0x26455787810f82)) (q (w 0x23fc0a34099847a 0x6400e80130e66 0x20404c80b70c12 0x7439485bb0042) (w 0x28ea04cc0190026 0x6fe2fd83d707ba 0x6fc1c784590615 0x3fe2fd80ff027e))) (q (q (w 0x2d54165873111fe 0x74009873305e6 0x6fc09f42198032 0xb4c07f8730837f) (w 0x64009801d0596 0x4140a3827e81ff 0x1d5c03881a4854f 0x86410a815302a2)) (q (w 0x7439480210132 0xe3a10cc0190026 0x12943be83239236 0x56e05c815a867f) (w 0x86414f83230f0d 0x8439980990102 0x64009801d0e52 0x451686a28647)))) (q (q (q (w 0x24b40c0820d036a 0x1b143598a6b0d06 0x1e04365876513fe 0x8f45578323076e) (w 0x1e1c19f87730b76 0x86414b829d053e 0x3c39980990102 0x4c00e87290042)) (q (w 0x23fc07f400f8032 0x843998099001e 0x64009801d0e52 0x2e42038422801f) (w 0x2b241eb81388043 0x18cc0074081888a 0x64009801d0e32 0x4e24d89a6801f))) (q (q (w 0x14200cc5bf0371 0x2acc2a1401d8952 0x3fe24784fc8133 0x4e622b80ef11d9) (w 0xda210cc4e30899 0x26ca191c317062a 0x12dc45f433f816e 0x2c721c7c48508fa)) (q (w 0x177c30a8617051e 0xa3e3328b310b26 0xf5e02e80670e65 0x13cc0f782cd071d) (w 0xe3e17d82f509ea 0xf7602b84831075 0x6cc0eb81e30efd 0xa2601d828883c7)))))) (q (q (q (q (q (w 0x5645fa80dd0f79 0x62a233c805176e 0x9ec10d450990f2 0x20c41e188e28437) (w 0x20a42078159111a 0x114401d8a7d063a 0x2eea01dc80508ce 0x1cc44458471015e)) (q (w 0xbc024819513f2 0xd8c1b483eb07e6 0x17f4525834b14ea 0x2a7a057c3c308a2) (w 0x9f433941958bee 0x5ec0eb81e30352 0x6560be8731032a 0x15140ca84970511))) (q (q (w 0x20c44fc850706ea 0xd1c1a5834d07e6 0xda41b683d10676 0x2bc414840f00e2) (w 0x201423387a50076 0xbea01dc80508a2 0x4b2057c1d50396 0xa8c019883b0956)) (q (w 0xc94490817b052a 0x1f4c0ac878b04be 0x9c41398717038a 0x65611e8b688067) (w 0x1ef20ebc0710f49 0x20ec0ac816b032a 0x201401d8813005a 0x9ec369810083c7)))) (q (q (q (w 0xb441d81950f7a 0x344409815903c6 0x1e94402803b03ae 0x49c4c4812c8077) (w 0xde01b814c83af 0x24820a6c74304e1 0x1b4c0b7823d0066 0x3440ac883701c2)) (q (w 0xce3e98a950f7a 0x211c490829503c9 0x1cc40ac878b0222 0xcc0de810100ba) (w 0x9f454a87bd01a2 0x1e9401d87d3100a 0xee263830a8067 0x1e8a0f1c49f0f05))) (q (q (w 0x199451841e588ea 0x120c4e284f484bf 0xc9607584488513 0xdd652f83470029) (w 0xe9457844679236 0x5ea2a4c471079a 0x334081417b8366 0x16ee26887ae8acb)) (q (w 0x3c4304c0eb0e71 0x185e038878c8c17 0x18ce03c83f9154d 0x18d632684eb05f1) (w 0xfb61f683f715e1 0x1b42171c2e30611 0x2bc2184c2d705b2 0x894156463787f2))))) (q (q (q (q (w 0xfcc56c46bd9356 0x8944f087d68d7f 0x1b4e2bc8c1e844b 0x21b41f9849715e1) (w 0x146e3c6851b0012 0x2bc236fc07114ed 0x1b7c1f983cd09b6 0x146c2a5878d14ea)) (q (w 0x116446543cd88a2 0xd2c0b7854a8a37 0x116422384430c16 0xfac24c8af08887) (w 0x10c3a246df874a 0x1bc621d8845004e 0x116450083ff0101 0xf840ce87af01de))) (q (q (w 0x11cc3d8854908f2 0x152636f83a5095e 0x1e9c33381830f19 0x1d6c1ff8741124e) (w 0x1ec42a487bd07c2 0x124c578418388f2 0x125c0c183a507d2 0x2cc20c1c3a50392)) (q (w 0x215442841c98cce 0xc2616983088a93 0xf3e1e783cb0a91 0xafa2a4c4b11195) (w 0x136c28d46df9236 0x19b44f0811a8a37 0x2a6c28d814e8237 0xf3422c807106d6)))) (q (q (q (w 0x152c15f834b0f1a 0xb9e1738af0879b 0x1afc2de8b750306 0x1d6c33682250236) (w 0xb9a112c3cd0aee 0x1afc2de818307d6 0x2bc2173c3cd0aee 0xfcc1f5851b8dbe)) (q (w 0x38422c84448def 0x1d6c1ba85890c8e 0x16dc36f8af107b2 0x197c3de85770dee) (w 0x1e9c1e682bf05ce 0x12c42214647844a 0x17943c682d30c9a 0x191c2d085b90bb2))) (q (q (w 0x1ef437b85b70b12 0x15dc2f682e70cbe 0x8943d382bf079a 0x136c2708af085cf) (w 0x15dc343878c8887 0x50417c45a1879a 0x305422a80908c8f 0x1ef2048c2bf0f62)) (q (w 0x50432382d30b8a 0x214c02686088dbf 0xdd4578836b07b2 0x128422a83fb0eb6) (w 0x2441fd83c70b66 0x184c2d087b1182a 0xf342bb878d0712 0x1b7c17382bf0eb6))))))) (q (q (q (q (q (q (w 0x8543c682390e82 0xf3411287a705ce 0xf1c429862e809b 0x1b7c3d84091857e) (w 0x1d0430987a70122 0x8e41c482370c16 0x15dc15f875b0d0e 0x21b42624091842a)) (q (w 0x1e32112c2bf0012 0xb4c3de40918122 0x19843d885c505f2 0xfd423342e78122) (w 0x5043a083ff0866 0x19843d882bf0eb6 0x3bc10743c78122 0xf8425885b707aa))) (q (q (w 0x83e15f84f509e2 0x1ce41f98329131d 0x12c448d835506ea 0xafc1a684590eb6) (w 0x2f4400c8ab4879b 0xf3416784f31426 0x1ed410784790902 0xafc3db87a90696)) (q (w 0x1342e287bd1396 0x19843d883c705ce 0x15dc11287ad0122 0xdac1f1846e8033) (w 0x13cc50983e117a2 0x642a482cf1782 0xafc3db87a908b2 0x17143de89cb05ce)))) (q (q (q (w 0x24433087b1078e 0x98200cc2250f5a 0x16f45ba8af10306 0x1e9c336811b0d7e) (w 0x1d6c2bb80910032 0x3d452140198bda 0x246292852701e6 0x111208dc06915bd)) (q (w 0x113a107c0ef0886 0x22457842258d3e 0xcac03e83b484c3 0x2f440b082fa85cf) (w 0x1ef423d82cf13b6 0x12c427184f109e6 0x28bc2a281f71592 0x16c43d8814110ea))) (q (q (w 0xcec02687b70f52 0xd2c3da8507068e 0xe443a080190f66 0x1bec3d38b590f5a) (w 0xb9c39c811101e6 0xdd41f9857d095a 0xafc1a6875b1236 0xb9e2fd8a1a859f)) (q (w 0x6921e3c3ff169d 0x8e403785b702f2 0x15142c4817d0f1a 0x141c19d804d10ea) (w 0x1ecc15f834b0f6a 0x6616783ff0032 0x1362228a010c11 0xfcc3c684591669))))) (q (q (q (q (w 0x83a037c019057e 0x1bc28d417988b2 0x640bc82be80df 0xb9a00cc06f0702) (w 0x192a037c59909be 0x16c2ed4179891a 0x188c111888e80b7 0x1804421890b0506)) (q (w 0x8dc1bc82ac841f 0x3042111c05d04fa 0x116421c854b046e 0xab44d281010eb6) (w 0x61402e827d0eb6 0x2402029c18900a6 0x14e029805d04fa 0xb3e280818309f9))) (q (q (w 0xb9e23580ab13cd 0x16dc2de86670b49 0xc9c254842a86f3 0x112422285cd0886) (w 0x3d42078451069a 0xe0646b810281eb 0x114c07786170836 0xf562fe8446879b)) (q (w 0x3d41c9c0db0725 0xfd6254844287b3 0x110a219c49b15e1 0x1f921fac3f51166) (w 0x182c1ba844708e6 0x3d41978739009a 0x1361fa840f0eb6 0x1734223832f0c15)))) (q (q (q (w 0xfd4207804d085e 0x3d6453820e809b 0x9c413a82430fd1 0x3d425a8b571136) (w 0x7542b780f50976 0x1ecc485893901c2 0x17cc23c84470f76 0x10c421685cd0bde)) (q (w 0x1edc3d487b1009a 0x13624f83f5081e 0xcbc23b80b30715 0x111c5a2840f06ea) (w 0x10b42e685cf0526 0x103c3ad804d085e 0xcd4305404d87ea 0xfd42e68447085a))) (q (q (w 0x12a4207804d1686 0x19c4009404d809a 0x131c2668af08167 0x1361ec804c81eb) (w 0x132149c4970e99 0x123c219404d88a2 0xa340ec820087b3 0x2f0c0fd891c8403)) (q (w 0x12f45c5884302f2 0x1d41da43f58c02 0x106430c4075866a 0x149c0f38264866b) (w 0x2be220cc5f502e6 0x29341da442d8bea 0x101423f874e876b 0xf1423289168863)))))) (q (q (q (q (q (w 0xbcc325864903e2 0x2b041cf861b1406 0x7c614f890b0c02 0x10ce247849b055d) (w 0x22fa21cc3f306d9 0xbd431481ef072e 0x110e5828a2505f6 0x18a0edc28303b5)) (q (w 0x21d215cc3450572 0x9ca224c7590fc2 0x1892031c27100c6 0x72e15082f30396) (w 0x113e42181fb111d 0xc3a233c6670c75 0x135c07e430f893a 0xe4e06e839281fb))) (q (q (w 0x1832235c461158d 0x19c41e9446f8bee 0xc9620b832487a7 0x6fa1e7c4df079d) (w 0x15740ed41bf89ca 0xae602282b883b7 0x66223dc55f0cdd 0x1164153415382a6)) (q (w 0x6d600181b48333 0x1f12153ca070885 0x209a221c81316aa 0x2dfa246c82f0aae) (w 0x107c62182ef0ada 0x75a20fc29f063a 0xc7407b448f909a 0x22541158b1a893b)))) (q (q (q (w 0x143c3f1833b063a 0x15e41da85b88457 0x15c11587a2876b 0x108c5038c22898b) (w 0x157413b44f38842 0x146e23084fa84ef 0xca436945278962 0xbc617885388a8b)) (q (w 0xfec27984790a4e 0x1804475863d0a62 0xfd2293c4030f9e 0xdf441a870d03aa) (w 0x100c26287cf0a4e 0x29c21bec5310a1a 0x11fc41a870d0e42 0x2f821b8c40306e2))) (q (q (w 0x7c00d8015062e 0x2cac3d243f593f2 0x34c115850b07ea 0x128c1da43f586fa) (w 0xfd419485450bea 0x178a1dac22b07f6 0x13ea1fac6650c2a 0x124c1fd84610996)) (q (w 0x124c26584fe8a4f 0xed41fa87a489ff 0x146a1bec22b06fa 0x9ac44743b588f2) (w 0xabc23c875484d7 0x1e9418e83290842 0x9ac19d850f1756 0x131429384030876))))) (q (q (q (q (w 0xed2287c02b08c2 0x1e921dac4b107f6 0x13cc56286011646 0xf4402f8357076e) (w 0x108418e87e31756 0x10dc1b8850f076a 0xdf428683fb0806 0x1e721abc461098a)) (q (w 0xd5e1be83570456 0x1c341b8851514e1 0x1d721b8c02b08fe 0xdf601583570456) (w 0x11e41daca7b09e5 0x23ac17884b109f6 0xac1b886010f9e 0xdf429883fb0806))) (q (q (w 0x13e2178c63d08c2 0xeac1d7833b15a6 0x164c33289450b66 0x11843d182f10f4a) (w 0x100c02b841b0456 0x8ae1be835707f6 0x177c33b81ff0a9d 0x4341b041ff8bf2)) (q (w 0x2d3437185ca821b 0x22b4382825285e3 0xd5e20187cf047a 0xa8c03081d11241) (w 0x180c232862683a3 0xdf602b87fa86c3 0x75c09681df0079 0x1f120efc3a50746)))) (q (q (q (w 0x14aa1d1c7c30456 0xa0c13843ab8662 0x142c4454283850a 0x14dc28244658bfa) (w 0x15c01687fc898b 0x14161f48c3289f3 0x134427cc4f91015 0x246c28284fa8a1f)) (q (w 0x30ca282c4f9094a 0x13e428284cd098e 0x1334287800c899b 0x3422a84f8801b) (w 0x13361df87b8801b 0xef61de83bb111d 0x1e8a282c29f05f5 0x13744204305860a))) (q (q (w 0xac22288108a1f 0x34439788031812 0x4ec0888103019a 0xac22f88028a37) (w 0x146a2a4c8110a4f 0x116440845278a4e 0x152228dc51b0a4e 0xe2429e45278332)) (q (w 0x149c257848d17c6 0xdbc198832b06be 0x1ec0b3803d08be 0x44c42087870386) (w 0x40413d827d0206 0xf609d811108ea 0x77c0eb83af0b6d 0x80c04786cf00fa)))))))) (q (q (q (q (q (q (q (w 0x4fc01e81b30422 0x40413d827d1082 0xf609d811108ea 0x115c401822b1021) (w 0x11d428d407d88ba 0x12320b3c13b0222 0x16041f981690a7a 0x59c3c383890cb6)) (q (w 0x13c00d81c300fa 0xf4397808d0116 0x1e1c080810304fa 0x11d40898841027e) (w 0x69201ec13b0222 0x11d43c383890ab6 0x44c09f804f016e 0x4ec08880cd0e5e))) (q (q (w 0xf601e80cf0f76 0x1592027c4cb01fd 0xea454e406980d2 0x4545b3407d86c6) (w 0x3fe1458b968117 0x70c367817114b1 0x4b43978113022a 0x1e1c1608865024a)) (q (w 0x4bc098803c82cf 0xe9411c80a28263 0x49c08082ed04fe 0x6d42ab802a82e3) (w 0x71c0208bcb0d86 0xbcc42e892d03da 0x200c01e80b90596 0x5c4367829308e2)))) (q (q (q (w 0xa543e08921004a 0x8f40988125024e 0x4040b387bb04fe 0x21404480870fde) (w 0x1ac3d1413185da 0x14dc49f41318262 0xb4c1e08931105e 0x207441d84b90056)) (q (w 0x9f44a441678456 0x1f443c387a3046e 0x3044246416782ce 0x1cbc0d481890446) (w 0x6f45e280c108ea 0x8dc13e884501c2 0x12e40b386730f46 0x8ac40e87871076))) (q (q (w 0x1a743dd41678056 0x2dc06080cf08ea 0x1a8c14e865082e3 0x145c01482fb05a2) (w 0x22c444a81410c8e 0xe243e887510502 0x20cc11e82370472 0xac115881d0f0e)) (q (w 0x33c3dd41b3842a 0x5c605b81710366 0x120433a8be90b51 0x1a8c21186b10d66) (w 0x8f45cd85170052 0x1f443dd88b1112a 0x2dc0b8827d04f6 0x207420187ef1066))))) (q (q (q (q (w 0x1dd20b8c02b0456 0x100c45888950a2e 0x2720d9c23d0056 0x1ac09881d7074a) (w 0x504367875100f2 0x143c01e82fb09ca 0x58c16581c5038e 0x1eec11e87d10e76)) (q (w 0xf63f786750d62 0x123437f85671671 0x8f4419850d0d4e 0x1eec127803c813b) (w 0x20bc0be89c8807b 0x29ac37f8aaf125a 0x209c01e8921053a 0x6cc05d8681013a))) (q (q (w 0x21142d4833b01c2 0xac3f788330876 0x100c5cd817102ce 0x9f43e8822b103a) (w 0x27613d87bb047a 0xc7c4cf8aaf0015 0xdfc38186c50842 0xa7433d868113fe)) (q (w 0x2e405d8b83052e 0x1fbc41988b11242 0x127401e400b847a 0x1a144ff84230842) (w 0x2c0b887ef1066 0x2e6c04e84b70966 0x9f43e8827b0f76 0x8ac40e81670c7a)))) (q (q (q (w 0xa444a403d8806 0x14dc15c41318176 0x38c54c89931636 0x145c38540e38056) (w 0x4c4071803d0d0a 0x27425b84b30016 0x9ec3e887bb1736 0x100c3f7883304fa)) (q (w 0x18f4015822b103a 0x2e6c005403d82ce 0x6ac0ac81650f76 0x12cc4be81c30712) (w 0x18f420187870962 0x164c2fc822b103a 0xf42468b1902ce 0xdda005c02b00e2))) (q (q (w 0x2f1a04ec03d02e2 0x2f12098c03d02e2 0x1bd20b8c03d02e2 0x3b4033816f17c2) (w 0x2c6c19d817105aa 0x27425b800b0262 0x20743e8803d02ce 0x199c171400b8456)) (q (w 0xf40058787046e 0x47a005c7a302ce 0x17a4435403d955e 0x117c28f82d501be) (w 0x1e8c13d800b1006 0x37e3338a30813b 0x17f426d85090899 0x25740f2411f882a)))))) (q (q (q (q (q (w 0x4c606b81070a3e 0x35c077809d1021 0x27622f862b0262 0x2c40880ef0435) (w 0x276067809d1006 0x2eca06bc5cf1521 0x116436641318ba6 0x2743d1416781e2)) (q (w 0x5c62ab8a32813b 0xdfc5ab86a10419 0x6ce2e48405080e 0x11e45f681dd0701) (w 0x6f63c680710f5a 0x774197814f1151 0x1c43d6838100ca 0xfec59141d78f1a))) (q (q (w 0x75e43b81d683bf 0x161a0f2c0d10215 0x1820f4c1e90766 0x83a0b0c57102c2) (w 0x113a101c4b908fa 0x15a4396420f8972 0x4c3d582ce8423 0x199452a40138cca)) (q (w 0x88e4b982708437 0x304a119c233101d 0xa4e222834d00da 0x189a15ccba114c9) (w 0x76e300893903b6 0xa4a16ac6710ec1 0xa9c27a429388b2 0xcae1978662854f)))) (q (q (q (w 0x121427783970c45 0xd8e168867e86bf 0x4240d5803703b9 0x1e3413e887700e2) (w 0x1ebc1e087a70836 0x1e9c11b87b1009a 0x1ec402687af0782 0xcb40bd40378f1a)) (q (w 0x6ac331818f065e 0x8dc13e80530afe 0xdc038841b10ee 0x1ebc5a887a70f1a) (w 0x1ec400c87bb009a 0x172c53d8b4a806f 0x210c0728269068a 0x25b4135843d0f9e))) (q (q (w 0x180401584030972 0x1ec401b87ad0906 0x76a026c0190f76 0x14e24182d305b2) (w 0x5ee3c680ef0449 0xf1c10a86470e81 0x5ec17686730b6a 0x226c2c489390ada)) (q (w 0x120c02687af00a6 0x643dd80370f5a 0xde3d8863d0f1a 0x982026c3ef0c6d) (w 0x1ac05180a100f2 0x21dc0de40538472 0xafc3dd87b10906 0x13402940a1886e))))) (q (q (q (q (w 0xffc4938740809b 0xcec08e405387c2 0xc74013805306ce 0x75c20184230842) (w 0x1ec401b87bd0f52 0x14e3c680710142 0x1e340298b3b0f4d 0x51a029c0370f7a)) (q (w 0x218c0778401130e 0x116401b87bd0f1a 0x1ec400c87bb0906 0x14c3d783cd0f5a) (w 0x6422e80128033 0x133c22b82ce8027 0x4c3d6822b0f5e 0x40a009c0190cca))) (q (q (w 0x444090873900ce 0x2ccc077804d0102 0x128c07a849315e2 0x125404540378032) (w 0x13ec1f6841501de 0x1ef4169801909a2 0x2162009c0370026 0x1eb41fd81e3120a)) (q (w 0x4c3d7822b11ae 0x1eba009c7a70032 0x117422b87ad0456 0x4c3c640378032) (w 0x185407c4013806e 0x8ac16a87ac806f 0x16ec026c0130032 0x2c843d740538032)))) (q (q (q (w 0x4c3388053009a 0x2b1c1ec404d8032 0x19c411587ad08b6 0x14e02680190026) (w 0x14c3d784551359 0x60c00c80130ce2 0x19ac47a4013809a 0x1361df85408033)) (q (w 0x14e24884a114d9 0x29b2040c3991299 0x10b2050c4c909a6 0x1b2c07f40f58a16) (w 0x139a07cc28b0c86 0x1a5405f899305a2 0x940b186b50d66 0x4861f3881a823b))) (q (q (w 0x26120a3c02d06f9 0x38442e417b892e 0x19241e28a648307 0x1f3c29c418f9086) (w 0x1af44a441bd8972 0x77602f8ae483af 0x896408800b1005 0x15ca130c4830845)) (q (w 0x1c8c354814307ca 0x22a134c6cb0cfe 0x171c0fe408b8996 0xb640fa858d02fe) (w 0x5fc4fb81fc8517 0x7f616c81f50b1a 0x283215fc29b0f81 0xe6c37242cf8536))))))) (q (q (q (q (q (q (w 0xbbc314851905ab 0x170405d84211732 0x8f4241822712f2 0xa428c86e4868b) (w 0xdbe45889510852 0x217413981f30ec5 0x13641854377847a 0x126c459430b8bf6)) (q (w 0xaae03882aa86fb 0xe0609d83db026d 0x161a120c24117fd 0x19c44d64389875e) (w 0x1e521cbc45507f6 0x8ac40243998456 0x8ac3b743a99026 0x8ac54943af8ed6))) (q (q (w 0x116c1be43b394da 0x202c11587fc86fb 0xf36266847a878f 0x201a1ecc3750899) (w 0x12140c643db8b46 0xcd619a801e831b 0x52150c2a10d95 0x26e21f2c4a30926)) (q (w 0x2efc00540438086 0x12cc29043ed80ae 0x10b614f87c08803 0x2fa227c2cd11b5) (w 0x94340414b8296 0x94c35386ff01ca 0x24b41398a9904a2 0x6d2238c23d0006)))) (q (q (q (w 0x24ec12a81b58082 0x11d611e82d316c6 0x8f413881b504dd 0x12460778a0a836b) (w 0x2e1224ac9c113a9 0x126e24187f5052a 0x4f604382e90279 0x4f4092807706e5)) (q (w 0xf942c28316893b 0xd3c4e0836887cb 0x132600a873c8943 0x134e3e180570f89) (w 0xcd2264c01b0991 0x136c5ec424b8496 0x11dc0588314866b 0x2422058c42b161a))) (q (q (w 0xb341b1442b8806 0xfc426382ae86c7 0xd0c22a850309fa 0xfc615b80128687) (w 0x13e02780b31049 0xcca059c479166d 0xaea23bcaff13d2 0x241215dc5fb0eae)) (q (w 0x138c15d44e781a2 0xc9c02842bb8f4a 0x11e40328467055e 0xa0e141862709fb) (w 0x1b1c35d833d00c5 0xa0c16d86d70db6 0x1140f985c106be 0x2a1c42d843d0f2a))))) (q (q (q (q (w 0x1e4442284010882 0xaec3cb82ed0f3e 0xa0e3d284770f46 0xabc38c81110701) (w 0x40c482806900be 0x26e2281c0d108be 0x27141dc80fb0aae 0xfb449f84ef004e)) (q (w 0x1e54241802b0856 0x384072850f0a06 0x3ee2d4879f0f22 0x3ec42d828304e1) (w 0x1e5c17284770f46 0x1e5207dc7a50576 0xadc138823b08de 0x1baa141c85d0026))) (q (q (w 0xa0c01588eb0a6e 0x215c13a8223008a 0x12dc23b87a30f3e 0x145427940458966) (w 0x88e20188eb0c46 0x88c2e184c504e5 0xfb40718b1b004e 0x38e241802b0856)) (q (w 0x88e1c88467055d 0x7cc16d86d70d8e 0xbb42e1860504e6 0x38c3ca8065008a) (w 0x1e8c07d84b70966 0x1e5c3c8879f08ee 0x27f2141c7a50576 0x8f400983730462)))) (q (q (q (w 0x28140f581f304e6 0x189c311829503aa 0x38c3ca828309fa 0xbb43ab879f008a) (w 0x12dc3d284770f46 0xaec3cb80fb0966 0xe341118be8808b 0x1e5421583ed004e)) (q (w 0x114070850f0a06 0x1e8c3cf879101f6 0xaec3cb82e508ee 0x139418640458f4a) (w 0x133c22a850081f7 0x1e9402287990cd2 0x1e6426b87a48447 0x1e943348c17008a))) (q (q (w 0x88c3cb822b0f2a 0xaba111c0450f32 0x13dc1d283cf006e 0x8ac3cb82230cd2) (w 0xd0c3d280450f32 0x1e64334822b0f2e 0x1e6201bc7a5008a 0xdc3ca804508b6)) (q (w 0x2d6c21988828463 0x1143cc866905ca 0xdc3ca82310446 0x116c02740378f4a) (w 0x19c43cb822b0f2a 0xcec1054045872e 0x88e0708ad10882 0x11042008533122d)))))) (q (q (q (q (q (w 0x8c407085028463 0x83c421835f0596 0x1e541828601177a 0xedc1c3879f0f22) (w 0xdc3cb863d12f6 0xed2118c0450f32 0x120c30088eb06e2 0x15c20187a30507)) (q (w 0x1e643cb8231056f 0x8c61db8037008a 0x2ccc222820b15b5 0xfac1188459068e) (w 0x140a15dc4e10463 0x117c42182230596 0xadc01b8795060a 0x8c425882bb0f2e))) (q (q (w 0xe1c01b80450f32 0x1242111c3eb076e 0x1e5c118c34708b2 0x1242111c2230056) (w 0x10244cf42b7868e 0x11ec45f85070406 0x180449c835f0ae2 0x242c5e1820f177a)) (q (w 0x13c41078bc304d2 0x242c49c81d5033a 0x2fb456885028407 0x210c165820308f2) (w 0xadc3cb897b060a 0x1e44111879508be 0x1e6431e82ed0f3e 0xedc1c38037008a)))) (q (q (q (w 0x280456d84448407 0xaba111c4510fbe 0x2cc2be82699236 0x412059c2ed08d2) (w 0x2dc0da869f08b2 0x215c07080b30846 0x210c325884b0f46 0x10dc01b820305da)) (q (w 0xc1c16183028167 0x9a637d82688577 0x101421880a704c1 0x75436488bf0d4a) (w 0x24e4113835f1786 0x190413487a30906 0x80c3cf87910166 0x16342c580450f32))) (q (q (w 0xa144d040a7806e 0xbfa059cac50b96 0xa6c546801310e2 0x1d5c3c889a10502) (w 0x75414a84b505da 0x120c49c863f044e 0x2db409d4281806e 0xa041c882af022a)) (q (w 0xa0601b86450962 0x2dc1bc8459012d 0x2041578429022a 0x24e42b682030722) (w 0xdc02287990906 0x2a3413881b301c2 0x1e7c14082dd05c2 0x14c421b82030eae))))) (q (q (q (q (w 0x172432284b10b16 0x120c49c81d50166 0x12d431f853b044e 0xdc0228799014e) (w 0x9a43d140978f22 0x1b4204bc203012e 0x89c0ea892d1492 0x9a43d184831272)) (q (w 0x29c322863f012e 0x80c176879f0b1a 0x25e01b80450f32 0xa944218a830da9) (w 0x3843c440a78612 0x2924053823d04e6 0x1794176879f0f22 0x5f42fe834b0a9a))) (q (q (w 0x2124300822716be 0x1e6424189390ae2 0x9a43d18037008a 0x1e742ca879b0406) (w 0x4ea04bc589012e 0x3bc0348a0115ae 0x226c25882cb08b2 0x25c13487a3111e)) (q (w 0xa0a04bc0370406 0x25b420187a3099a 0x25c3cb83330056 0xdc02287990836) (w 0xd7c5e188be812f 0x1e443cb897b041e 0x189c0ea863d0f3e 0x29e01b86010c46)))) (q (q (q (w 0xaba059cb571085 0xe4c0bd85f71686 0x2644d0829b0026 0x28043ce875d0a0e) (w 0x1ba405984b114ea 0x1e4453286c70a1a 0xa5410180370f3e 0x1144207843703aa)) (q (w 0x220bdc0970f2a 0x15bc157879b092e 0x80c053817b0722 0x188c31380970f2a) (w 0xdc30080450f32 0xabc193801c8013 0x25c3ca820308c6 0xef425d84ee803b))) (q (q (w 0x1143cc801d0012 0x2d438c4009806e 0x174c2ea805f022a 0xc9c3f68103055e) (w 0x2fb402880d115a2 0x11e400ec75708be 0x25c3ca82030012 0x136c50080b08013)) (q (w 0x2d6420e82af0c22 0x17bc3cb840f08a2 0x1d5c3d18305050e 0x80c04b80090f2a) (w 0x14622d83988013 0x5044e2883d0df9 0x1e4400483710f1e 0x15c3d184030f3e))))))))) (q (q (q (q (q (q (q (q (w 0x2c60288799014f 0x9c05283b90085 0x10ac130843b087a 0xccc05884030f46) (w 0x1443cc845f0f2a 0x3740094043886e 0x2c652d82ae80a3 0x2d62cd8b270ca9)) (q (w 0x25e2067c0cf0025 0xadc15740dd853e 0x75627082ae82f7 0x1c62101c2490025) (w 0x79c4bb8075010a 0x44c15682c903b2 0x49c09685470222 0x4da03ac0790eae))) (q (q (w 0x8cc089812b0402 0x2142ed809f0092 0x1d406d80c90e32 0x12603c8757154e) (w 0x1d6419802d0ffd 0x249203cc2790025 0x2165eb884b0a7e 0xbec56081c714ad)) (q (w 0x4a04fc29d015e 0x98c00940af82ca 0x49e132801281b7 0x4a0b2c25d0025) (w 0x31c00940d981b2 0x32e0658012818f 0x4a0ecc5f10025 0x17d400941e78bee)))) (q (q (q (w 0x92613d80128403 0x4a0b5c16b0025 0xac40094247848e 0x5b60b6801284bb) (w 0x4a0b9c1730025 0x93413f417582ea 0x996162801284c7 0x4a134c2c10025)) (q (w 0x179c0094279923e 0x9fe494801284f7 0x4a140c9ef0025 0x1f7c0094283965e) (w 0xa1e5d38012850b 0x4a152c5550025 0xdcc00942ad9546 0xb0646880128563))) (q (q (w 0x4a161c4c30025 0x1a2c00942c58e12 0xb7632c80128593 0x4a0f0c24d03c1) (w 0x9340cc42e197f2 0x9de12682768333 0x4a181c24d091d 0x35c00943078832)) (q (w 0x4c6098801281af 0x4a04ec09d0025 0xaac00940ad815a 0x3d607a80128557) (w 0x4a184c49b0025 0x21ec009430d893a 0x4e1118012864f 0x148a024c24d0091))))) (q (q (q (q (w 0x112111c40d0156 0x142c1d5404587a6 0x9f433881d6849b 0xf1426041d78ede) (w 0xcee30086491086 0x95a0ebc1d70f2d 0x52212bc0bb0d2e 0xac20a4c54f1322)) (q (w 0x29da1a1c2691332 0x974093434788aa 0xa64150425d848e 0xa8627188ca8533) (w 0x4f6186813d04d1 0x18820e0c3fb0381 0x9a6485806106c2 0x194a186c8e30ff5))) (q (q (w 0xdce2fd861509b2 0x36a005c0570015 0xdba1bcc5cd0bba 0x6621b7c95112ca) (w 0x1a3c4fa438781de 0x40a1c9c75f06ea 0x17e02f845901e2 0xe5e06680c10705)) (q (w 0x108c214839b0365 0x120c0eb88068367 0xaec15e89aa8757 0xd8c5e742bb8cda) (w 0xaf605d81b51242 0x37414f841f1709 0x7ec49643b58906 0x33c14141fb83ee)))) (q (q (q (w 0x2f2141c797052a 0x2f60b682a507ae 0x87e10f87070341 0x2b426b82050cb9) (w 0xb2c0be88070342 0xbcc22182730282 0x87c3a482ed05f6 0xf5c141876f01c2)) (q (w 0x8ec1bc80d7054a 0x80406780db048e 0x33c08080bd02da 0x2b63cb82a507ae) (w 0x1f143b782ab0f2d 0x34404d40ad815a 0xd408d83948137 0xf2c26440bd8b5e))) (q (q (w 0x17cc2928369074e 0x10442f2845f065a 0x2f42d780350236 0x104426440358136) (w 0x5cc294409b8826 0x176453740bd8af6 0xac208dc4e501af 0xb7c32a41738d1a)) (q (w 0x816004878e8343 0x78a10fc00b0609 0x19c402741e387f6 0x91e24f84d4809f) (w 0xabc1fb890d16c1 0x1e5c10f8601048e 0x13e027878f0382 0x13e02784cb03c5)))))) (q (q (q (q (q (w 0x13c3d284d70435 0x13e22d82470866 0xd0c03b84a90161 0x1d5c1588065055a) (w 0x13c423c87f28163 0x1440f387570282 0x7060278799040a 0x38407d8633055d)) (q (w 0x21c109817d150e 0xab405882e90b36 0x1fca043c0650eae 0x78e0f387570952) (w 0x1440e080870e7d 0x81410f8b510f4a 0x78a043c04f0f32 0x1cc52d41c180a2))) (q (q (w 0xa6455c41e3855a 0x2004227837f0d96 0x2b440f1873f0282 0x704157808f027e) (w 0x1d5c3cf81eb05d2 0x12dc25880650f22 0x85c14c408f8966 0xdfc37f82f505f2)) (q (w 0x1cfc0a088010de6 0x23c15880b1038a 0x1e9404384b70966 0x1e7c028820516a2) (w 0x1e6410f87910eae 0xe342004087809e 0x941f186c50de6 0x1f041c782cd0dfe)))) (q (q (q (w 0x14140f78801032a 0x27c14f814105ea 0x1e643c8879f0282 0x18f401b878f009e) (w 0x122047c21f010e 0x25da024c4a907f2 0x3ec33e82b50466 0x2241f7897f15a2)) (q (w 0x1cfc02482af08da 0x1940438757011e 0x22e4316879a8093 0x11e41af879f13b6) (w 0x180414f890b08fa 0x13c3cc820f010e 0x72044c791043e 0x242c23c8089076e))) (q (q (w 0x1e944bd8205053e 0x1e6410f84370092 0x760688087009e 0x1e9400e869b0f2d) (w 0x13e26d81d48093 0x9440af82230c39 0x17cc3cd841b047a 0x3442078479085e)) (q (w 0x1f0400e879708a6 0x812043c04900c2 0x21e0438089853e 0x180404380890c4d) (w 0xdd400940498092 0x1e5c3ab81c1009e 0xa02009c049003a 0x743cb8013092e))))) (q (q (q (q (w 0x12ac3d140138092 0x28045e440498026 0x12420e8b0d009e 0x1e8c2f784511126) (w 0x743cb840f0026 0x7614b823e8027 0x12631e81b11085 0xa5413281b504a5)) (q (w 0x192c4b485ff0c72 0x1e5400587a305a6 0x1e8c2f685770026 0x134459040498092) (w 0x25c3c7404f8cd6 0x4c3ca8049010f 0x16c57180a28093 0x1dc054871880b7))) (q (q (w 0x19f4119805b00e6 0x1d5c27180ef06aa 0x16c053879680b7 0x13c41f081410e7e) (w 0x1f643d1848309de 0x12401b878f0f4a 0xa4a02dc0130f2a 0x133c590407381de)) (q (w 0x1e6402487a50cca 0x8ac3cb404980b6 0x1e5402d87990092 0x71c49040498026) (w 0x10ac378826080b7 0x100c1158799076a 0x4c3ca87970016 0x5c0c540778f1e)))) (q (q (q (w 0x53c10540178bfa 0x128430f84948113 0x142c00b80890e32 0x11641a585950bfa) (w 0x1243ce800900ee 0x2403b834b023e 0x5e024879d0a16 0x1b042df86e90131)) (q (w 0x1cfa024ca530c92 0x1ce3ab814100e6 0x24e203bc3fb0b61 0x180424182890572) (w 0x18444ef83d88113 0x2442f685df0bc2 0x15dc2f685d70bbe 0xa540d882f4811f))) (q (q (w 0x17b42bb808f0c72 0x12ec03980890f46 0x1e3c03b8799096a 0x1e443ab879f0012) (w 0x12c428680130f2a 0xdd2044c63d002e 0xbc1b4836d046a 0x10542f285d30a56)) (q (w 0xc62017c7570662 0x1d5c20b802f1402 0x1e9443180170962 0x1faa017c4590112) (w 0x1cfc119806d07fe 0xa2415881410376 0x1d5c29884f3017a 0xed424184030a1a))))))) (q (q (q (q (q (q (w 0x8ac3cc842b063a 0x1e5c00987950016 0x14b41bd8b1a8113 0x17e4292856d16e2) (w 0x804044879d0a16 0xfb41da831d004e 0x120c01b878f0856 0x12e44bd84b70966)) (q (w 0x5c3c8822b0f32 0x1e5401787970016 0x5d409340178026 0x24b4020885c805f) (w 0x8f45cc82bc8083 0x2a044c29f01ba 0x17c38c408f96a2 0x116403480cf04fe))) (q (q (w 0x1d2c3d1409181de 0x5c15b809102ae 0x1e54047879708b2 0xbc38c408f8026) (w 0xabc19285131666 0x9942fd845906ea 0x1d5c1998499095a 0x33c10080170026)) (q (w 0x100c25984f2805f 0x1e8c14480910f2e 0x12c41dd84ed005e 0x1e9400b84790a1a) (w 0x25e0098795011e 0x2443cb80431141 0x13c40a0873f00da 0x1e5400b8479012e)))) (q (q (q (w 0xe4427940438026 0x100c25b84b3095e 0x4f43cb87a308e6 0x1cfc039802f019e) (w 0x13d427781410962 0x11e428687570086 0x23c3d284e9002e 0x2a017c0130f2a)) (q (w 0x4c3ca8797076a 0x12b41ba4043805e 0x3bc3d1830b088a 0x1d5c3cf808908b2) (w 0x1e9400b84790a1a 0xbc0098795011e 0xbe2588043086e 0xbc27884e300e5))) (q (q (w 0x1e9400b84790086 0x4c3ca8087011e 0x100c47584f2805f 0x4c1cc40438016) (w 0x1ce017879900db 0x5c2518493055d 0xd92043c02f0f32 0x214c07587190662)) (q (w 0x124c043837507d2 0x1e5c22a88c90946 0x5c017879900e6 0xfa403e40178eae) (w 0x128c24982af06ea 0x116400b80130eae 0x4e41ae85b0805f 0x116457d80ef0206))))) (q (q (q (q (w 0xb02017c657005e 0x1ce22c891104c6 0x98c0cc8167072d 0x55c3d1891b055e) (w 0x1e3c04880ef056e 0x1e6422c87570012 0x1f60098795005e 0x13645b281170e31)) (q (w 0x2d449740878bf6 0xabc1f9857d11c2 0x183c0378073010e 0x24436e87a30cbe) (w 0x1e9401b85fb0f1e 0x4c3ca875700fa 0x1e6422c80170f36 0x164404c4037805e))) (q (q (w 0x1264256817a80df 0xd1201bc03708b2 0xdc3d18091053e 0xbc3cc80090f1e) (w 0x13a017c0130f2a 0x1b43cb4037894a 0x12dc071404f805e 0x2c1f68b71108a)) (q (w 0x108436e832100db 0x120c00483710f1e 0x2c201804f0f32 0x1e6c3c8802f0f2e) (w 0x260098795002e 0x9f40044013843a 0xbe020882c802f 0x8f400280a50ac1)))) (q (q (q (w 0xb642ce892c800b 0x162c25f83c8809f 0x5a40044073877a 0x25e400382ee80fb) (w 0x22003c29f144a 0x7c2043c4cf051e 0x7443b3408f85a6 0xb44003409185b2)) (q (w 0x1e11e8b99125a 0x25e40280571025 0x4da035c06b0011 0x1d2204cc3810412) (w 0x96a02bc74700ae 0x19ac235405380a6 0x5ac004405380a6 0x2960d580088147))) (q (q (w 0x22053c0af0011 0x624004405d80ba 0x2c60b680088153 0x2f6063820301b5) (w 0x22071c5ab0645 0x10ac00540fb830e 0xab457b82b0822f 0x3b4437411f8246)) (q (w 0x2bc11b8b5c824f 0x24170815100f2 0x4de01a87f8815f 0x2be06783f1015d) (w 0x38a09ec1a70011 0x38e22c84370df2 0x137c1d085df0391 0x37c5ad8bd882a3)))))) (q (q (q (q (q (w 0x18543b989d91322 0x164c2fc82e50caa 0x138419a415f8cce 0x183c2fd893c82cf) (w 0x29a41e2847a82d3 0x5da0b5c5c312d2 0x2174020816d804a 0x15bc040817082eb)) (q (w 0x162c21282688103 0x180432488430b1a 0x444063812882ef 0x61e307877882f7) (w 0x62603884590645 0x220c5c00f0629 0x62400441a5834a 0x69e016872e8313))) (q (q (w 0x69c399845116f5 0xc64397818b0bde 0x6241ac41a7801e 0xe141c1838b034e) (w 0x8620d3c72f001e 0x1d20d5c5fb01de 0x190c07f40758016 0x28626780a081ff)) (q (w 0x9da0b3c4d102cd 0x11840ef41b18ac6 0x3e62b180f88377 0xf920e0c1e7064d) (w 0x2a2400541d585fa 0x78e475800a83bf 0x2a0f8c58d058d 0xc44173420586e2)))) (q (q (q (w 0x85e2af89168427 0x99a10cc5570891 0xcf4039421b8c02 0x876116800880e7) (w 0x2210fc2370011 0x64400442238472 0x88611080088323 0x220cbc1970011)) (q (w 0x19c004407180e2 0x6160c2800880cf 0x220b7c16f0011 0x64c004419b8336) (w 0x8b612480088327 0x220d1c1a30011 0x27b405940098352 0x63e2ae818e8167))) (q (q (w 0x14aa0d4c4551579 0x2d72119c2010162 0x1f41778295002e 0x8d610f81a702b2) (w 0xc5c0c581a90e6d 0x1ca411a85288353 0x8cc49c83b50ada 0x69c241831b0316)) (q (w 0x8d40d58730846b 0x1c9a11ac319062e 0x6a60d48235006a 0x116411ac07106d1) (w 0x1f2401a87c2846f 0xa5417f87288473 0x69c1a2819510d2 0x294004873702b2))))) (q (q (q (q (w 0x1c6c11980711756 0xc5c18d818b0aae 0x8fe3938531001e 0x8d2123c5f9157d) (w 0xac399423588be 0x1c6c2ab82498312 0x5c10f823e84b7 0x1ccc01583b50e52)) (q (w 0x1c9c0d3825b0352 0x6a60c58317046a 0x8fe01581ab0e65 0x6a4058871b0aae) (w 0xc640c582350e4e 0xc6c18b82470e6a 0xc5c18c823e8353 0x155c119871a847f))) (q (q (w 0x91c39a818b047e 0x682119c31b062e 0x173c2bd85ad0b4e 0x14a435b83670e52) (w 0x1c6c03883b50a56 0x1cd40c581a70aae 0x6a418d8317048e 0x1c9a0d0c2490466)) (q (w 0xc5c0c581a1046a 0x6a600b82e28343 0x150a055c0ab0a5d 0x8d2119c1fb02fe) (w 0x8d60c5800f062e 0x4e639b81390765 0xd9c39883e10339 0xc5c0c580710342)))) (q (q (q (w 0x62439981a70906 0x4e411a8727001e 0xc5c1c1838b070a 0x153209cc235001e) (w 0xc6c2c980d3062e 0x5aa069c5f90e62 0x9c413a824303ee 0xeec1b082a682d7)) (q (w 0x34c398418989ea 0x29a445c816a81a7 0x220b5c60105a6 0xfec1a3418b80e2) (w 0x11341ad8446833b 0x1e603c83008343 0x69e10e82210385 0x39c358800102c5))) (q (q (w 0xa5c14e86830cfe 0x604129825514d6 0x8f413781b504e2 0x39e2418c428003) (w 0xcaa0b1c0710205 0xdaa008c01108be 0x17409c418180e2 0x8fe14a8128846b)) (q (w 0x3b4074c0e90271 0xd3c0548550848f 0x5c03881088493 0x7742e8810a8213) (w 0x95619484388217 0x1dcc5ec83750d1d 0x364051816484b7 0x294373813c82cb)))))))) (q (q (q (q (q (q (w 0x3b4594816f04c3 0x5be10e80a481db 0x4dc40a808102ed 0x180440c87dd05a6) (w 0x10dc1ed881d0056 0x2214038810a8103 0x1f1c00b802b0ff2 0x33c08040818102)) (q (w 0xdfc0218357045a 0x1f7410281e300e6 0x1c42ab86011032 0x1fe421b83db103a) (w 0x14c40408083006a 0x2ca419880f680e7 0x100c038807301da 0x20404180350ff2))) (q (q (w 0x264c5c740738a62 0x18040e982d70536 0x11e44de4081847a 0x86c31181c3052a) (w 0x1b2c183818f03d6 0xbc41bf823b0486 0x22940e580cf097a 0x1f7405787c705a6)) (q (w 0x142c28688190ee6 0x18040f18073102e 0x207409b84030f9e 0x2372076c43707b6) (w 0x13c5cd899f0102 0x100c3e780ed03a2 0x20643ee850d026e 0xf6c40e80730c02)))) (q (q (q (w 0x3840844081886e 0x18e3e38063110a 0x180402786c50d72 0x1f7404781d11032) (w 0x10dc1ed881d047a 0x2ee40bc40ed80e6 0x1b2c39686010ade 0xbfc00981c28213)) (q (w 0xb2c00b811300f6 0xeb411f812d0e6e 0x3b401f804101a2 0x11e438782950ff2) (w 0x1dcc084862300c2 0x74404088151032 0x23c3e38601009e 0xf6c40e80730fba))) (q (q (w 0x3940314013886e 0x12fc26684030882 0x1b1435c80130f9e 0x13c11e81d11032) (w 0x20743ee808f0c02 0x4e039843707b6 0x12fc4c98041171d 0x4c0e982d70536)) (q (w 0x180440c87dd047a 0x4e21b83db103a 0x6bc527856f042d 0x11ea01fc60114d2) (w 0x18040e58a690436 0x72c23d406385a6 0x2f62076c4bf0c02 0x1ec03f8139011a))))) (q (q (q (q (w 0x4a408a81130386 0x1ee3b9817b025a 0x4e46058c0d0aa1 0x1fe4998111025e) (w 0x49417583b1036d 0x8c049807f0276 0xdfc3578685028a 0x1ec23c89390ade)) (q (w 0xbe407080e51266 0x3b40f589f702d6 0xfc0318295019e 0x12c425e84bf0b12) (w 0xb4c4528a691326 0x205400980af0f8e 0x180403988170102 0x207440c87dd0c7a))) (q (q (w 0x22c2009c43707b6 0x2862014c029004e 0xefc21e403f8d82 0x87c1714063887e) (w 0x4c40f87730cce 0x1c40d24073802e 0x2074116819502b2 0x1cc3e3843707b6)) (q (w 0x2ca4080407b8316 0x5640ca80cf0146 0x10dc1ed881d014a 0x1fe03880730f8e) (w 0x14a41db857917b1 0x24c181850f0916 0x11e4355814502da 0x19e41c681c5013e)))) (q (q (q (w 0x39440a86c3000e 0x2dc01282cb01c2 0x10b4496896f08e2 0x64c14f823d032a) (w 0x5f454c807f045a 0x207c40c87dd00f6 0x207403987c70026 0x262003c43707b6)) (q (w 0x44c15a896f01c2 0x4c40f87730586 0x1ee0cb819102fa 0x19c0238b290209) (w 0x56405b82b5027a 0xac40898195085a 0x1cc3e38013103e 0x1ec21b83db103a))) (q (q (w 0x1dcc0d382230442 0x30b2023c007043a 0x102c1b08c4100c6 0x207400987dd0b52) (w 0x1bfc388843707b6 0x1ee03987c71032 0x2fc34084031735 0x1bfc136869500f6)) (q (w 0x20643ee815d08e2 0x20740ca8025053e 0x1cc3e3843707b6 0x3f407b813a80f7) (w 0x256423c85b90606 0xad40cd8403083e 0x1ec40a80b70226 0xa7c11e825305e6)))))) (q (q (q (q (q (w 0x207403987c7042a 0x11c116843707b6 0x8743b981a70446 0x4dc009881f000e) (w 0x94c179807b102a 0x11c116829f047a 0x1cc3e38007042a 0x1e21b83db103a)) (q (w 0x4e2b8815d0a39 0x11e10f82e500f1 0x18c413c83a50169 0x764307857d030e) (w 0x1e62c9824880e7 0x12c0e180a70149 0xd4246404b830a 0x1fe07d834080f7))) (q (q (w 0x2062bd821d0b79 0x2363c988c90271 0x1d6443a82110431 0x97c4a181fe8127) (w 0x6c09c40998b26 0x68a00ac015003e 0x19c09c401b8096 0x1f0a025c05d003f)) (q (w 0x1c403405d8b1e 0x1b74241808880cf 0x2d605382c28113 0xb2c24c8a210029) (w 0x197c40480010fb2 0x143c00a40ed901a 0x6c441940f7837e 0x1ce039801481fb)))) (q (q (q (w 0x88400d801f0149 0x2f406782c304ba 0x6e058822d0402 0x2b200fc2f706ed) (w 0x2d415840ad845a 0x5c46340b5845a 0xc2c1cb8374817b 0x112c07782a102c6)) (q (w 0xdba082c459001e 0x58a084c23d1732 0x1994280410b81c2 0x44e22a84cf07f6) (w 0xaf208ac0b70331 0x2e400186ff003e 0x3b200fc1b5059a 0x183c32f880907fa))) (q (q (w 0x2abc00f82250d4e 0x95c11e87c10112 0x1ba044c02b101a 0x29ac0cf86ed0e5a) (w 0x1be2838a29145e 0x15c1ff82230671 0x2384404806f0282 0xa7c112865f02aa)) (q (w 0x18f40388089052a 0xac403880d1016 0x77c241818880af 0x203400f406f8016) (w 0x1bc3e08921038e 0x7e12b800305f6 0x6c441e839b1841 0x100c102811701ce))))) (q (q (q (w 0x2abc076406f8016 0x8f41118b6f044a 0x1bc4048749076a 0x7e12b801f0282) (w 0x2c11281551011 0x7a037c295053e 0x7e2ab806f00e2 0x20bc36e83b51041)) (q (w 0x15c033801f09f2 0x25200fc1bb020a 0x7d402c892d03de 0x1b14344814302fe) (w 0x2e6c0ad86750d5a 0xe742e186051732 0x2e40218289138a 0xfb441e80271842))) (q (w 0x1f340018205022e 0x155c11284830806 0x17426987c50f8e 0x41400f87cb0746) (w 0xffc091892e803f 0x26fc2e281410e8e 0x1c400787fb0cbe 0x21c8030c1e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2150190463861488566463151882018862),(1,67),(2,32040297648341825668423699),(3,15033172055),(4,101166882275464),(5,8322211925),(6,139103657795686),(7,163),(8,1035945576334688389),(9,4612154448320548741165),(10,14631420108),(11,1581241),(12,1139541562978214096),(13,15369257012),(14,35738087759892),(15,9408875422067284680757),(16,50583239565331),(20,4630945797),(21,6980034645),(22,16980287575),(23,262474118224558294381086736423),(24,1108005919353659542),(25,139649050722388),(26,1876181),(27,16980386007),(28,8412688191692588884104),(29,9076811514592278274198),(30,17614360247760827948069403178936975364),(31,38085074315869460088864812),(32,4161183751),(33,77076842978421198622982209),(34,1843393),(35,1153061705292939316),(36,21103725760616665366321801553984733228),(37,1196169),(38,4058752127208774164559),(39,69827176079407),(40,14295408692),(41,139103322161238),(45,32988906004525),(46,963886881375584320),(47,14429618311),(48,69827377856572),(49,47834259382294),(50,17114554581),(51,15034138720),(52,14496743557),(53,1187977),(54,29319771931447926460940292),(56,137),(57,633902378470275640024198561844),(58,8322375767),(59,15101296855),(60,17114652807),(61,1135033564229763177),(62,15369347237),(63,135255434215599),(64,140752857989293),(65,1035953273654026336),(66,38387195238944507204976679),(67,1148544913673740450),(69,137454054760658),(70,125909182636178),(71,4686036000755170156597),(72,14905541237436584550453),(73,2555846084784310768201623002365996),(75,1144053407936053374),(76,77380661425344374216720546),(77,117112150016204),(78,16912449588),(79,562985691106353184),(80,1148541615004549206),(81,11074052148),(82,101166882259080),(83,11611185204),(84,15503515783),(85,378347999841009668),(86,125908443381812),(87,1581108),(88,15369281588),(89,314474552378742799696000466988),(90,140199410810932),(94,140754602696880),(97,1035953271506542656),(99,10000425012),(101,117107988783156),(103,1220660),(105,1040411787265081470),(107,1148548762098712766),(108,10000310324),(109,9002839868169239298100),(110,563000535318700052),(111,1148544912532709552),(113,1040449720550473860),(115,4612172460519162650677),(116,10134536324),(122,127008962355252),(123,1148536116171227286),(124,4575346525265165926444),(125,15503581351),(126,138551350878261),(127,1837536825943253055),(130,2089175),(132,563000536660877332),(133,14496727063),(134,85233956170207278378991634),(137,17114603735),(138,968379483067686933),(139,53332153114692),(140,1153061706232332450),(141,1148548762098589886),(142,262473514684102790939224088597),(143,9408776315384538136628),(144,3468379745207820918788),(147,12349243527),(152,950360687451996212),(156,9798992004),(158,101166211170440),(163,139103522553943),(164,633899657833711630902858481830),(165,88866230803818928398311428),(166,38085074315868360040349718),(167,14631444613),(168,1148544913002586305),(169,1040449725517136039),(170,140204712960188),(171,4686035998007666155573),(173,14647097636781151133702),(175,1148544913606451296),(176,4686036001857030864941),(177,14496743572),(178,103366442131508),(179,122609976574048),(180,1153061709319880919),(182,378322711207911430),(183,101166680932488),(184,59380540940356),(185,9445881505701604638772),(186,378336457116655637),(192,14497218758),(193,10133946421),(194,11745419399),(198,2576175538225075449395465035399212),(202,68723839246372),(204,968379483068465205),(206,127008694263944),(207,15089914069593136472110),(208,9076798001593970106518),(210,96768164659336),(211,12483698850),(212,1153061705292841122),(213,140202162667718),(214,16980386005),(216,105561505751093),(217,21103705478203434309998731613725622292),(218,387356301359226901),(220,572024229798355023),(221,2089185),(222,2576175536713881281387383289954380),(224,990910679573217332),(225,102266259734690),(228,1148555359436914881),(230,37480611406061045989883941),(231,9408979014204362342453),(232,69827377405997),(233,8523595835),(234,1013431426019287174),(235,123709421002838),(237,38388006873149258003284014),(238,14497022087),(240,9372085527150213128245),(241,67076048461901),(242,118761551495304),(243,16443416628),(244,138554371768461),(248,572014334193737775),(252,16980287650),(253,7449518127),(254,69825900986415),(256,16443547700),(257,12013690932),(258,6107619413),(259,8194355953691415560143200380420102),(260,113260906021007),(261,118761216065669),(262,1252047979570151442),(263,572025878663061551),(265,262472003489934794403223273493),(270,1450157),(271,1581233),(272,1450159),(274,138552828133500),(275,563017030140862524),(276,139102448779348),(277,15100207189),(278,1515572),(279,869298094524989503),(280,1761487),(281,468430992672464943),(282,9799016580),(283,14430027972),(284,105559827841088),(288,549493036447866899),(291,1237124),(293,74357940935334443680751763),(294,1099005318040682629),(298,125908578574472),(300,17614238568164229386743457245607403566),(301,67707889651731101851385952),(304,1035929080371937414),(306,16980090932),(309,38388006931717495716503634),(317,1022418281489924148),(319,14429610036),(322,118211795263540),(323,117112082309172),(325,572014334193319983),(340,139102718173394),(344,1148513574035144756),(345,1040401339421220926),(346,140200551743650),(349,139101174431906),(351,68723436593172),(353,828757999954968628),(354,139104798310452),(356,139100570148916),(359,68725651234869),(362,490947339595644932),(366,1148557008703864884),(388,455599717226260582550557196340),(390,68916593605952107541200932),(391,1139534415615606868),(393,140204712976574),(411,9224371956932157210771),(413,2576175536713659888931101622157374),(415,972894630654484501),(418,563003285440004149),(425,118761685901447),(431,563017030140936269),(433,1751958533525987372),(441,1153061708313092311),(442,981902929958592674),(444,1112490274037334068),(446,123709353992340),(450,932334193106534532),(451,118210386100277),(452,1135037413527888044),(454,1787976885251268612),(457,65894427130823215504490560),(459,112710814703750),(464,1148544913740849359),(465,1013427578131185728),(468,1144038014773264510),(469,7896075727001489162325),(471,123709421158563),(474,8449171789044414685237),(480,1040401339421220929),(481,1144040764491153513),(483,1035951623716372582),(486,314474553005986137548154847276),(488,123709555245192),(490,8523395679932775022742),(493,139103255052384),(494,9371513496330056687701),(495,1071978770998018190),(499,51682885386247),(502,53332153114644),(504,12953559092),(506,140203236532443),(512,53332421566486),(534,68723839246356),(538,9261364524272049627284),(546,999917878962077846),(562,127008962699430),(570,4685860351023786663972),(580,262472305979671137239970709570),(595,1010196854899879905402200621122),(617,1139528367697559616),(618,123709823844559),(627,14497259725),(636,139103657705574),(639,140752589643984),(648,4501496501875354517541),(663,378313914779222020),(674,134155922612429),(675,9335043388883439091857),(693,1148557008704159797),(698,1639378441399214124),(705,10000318548),(715,1148557009711014095),(724,6308945939),(732,15369609380),(757,57181517570055),(794,38387453493360987906490416),(807,38387453524891684802445374),(811,15101255815),(828,1769950938648330244),(832,1823994134176776196),(838,140754602934447),(841,3252501),(850,3318043),(851,454899300049502253),(860,3252519),(866,1783483730447679532),(869,1842030525603495980),(878,4612140935321771057205),(880,539061437393782748522743209248337298997254),(889,14942340130748496445506),(895,1819512527936544812),(905,2072801),(906,869295894963937341),(920,1143994578694602878),(950,21103746035596512793178755023663218732),(962,47830500802579),(969,15369773189),(976,1148557008704118946),(992,4026966036),(1004,140204712960220),(1016,15053115172981817532478),(1037,3468379745205874638852),(1046,32040297616812779986280454),(1057,69827377741886),(1065,123709488226454),(1070,4161183766),(1075,116558367064148),(1090,14563410004),(1091,14563410006),(1092,119309897203776),(1095,69827377872990),(1096,968383332164452484),(1101,69827377872958),(1110,15089828512195668254741),(1112,3557064724),(1118,1143996227424780340),(1119,262470492037476332793191841836),(1124,125909182636167),(1130,117660160016436),(1132,118761014739080),(1145,69825498669118),(1151,10134519894),(1157,69827377725500),(1159,69823350849574),(1160,14497022085),(1164,9445881522749001547998),(1165,16980336855),(1168,4026966052),(1174,4161183782),(1176,69825297104934),(1180,69827377856604),(1181,69823350874150),(1183,51682885673030),(1185,140753461969069),(1196,563000536661000252),(1207,3557081110),(1214,1148553160883421371),(1221,59380540940324),(1224,140753461944496),(1232,314470321470415540720478142508),(1240,1148556458747240655),(1262,123709555261576),(1265,1040455223477338247),(1270,8523702366),(1280,122060287959175),(1281,16912310332),(1290,1013431426019229760),(1291,1040453574210543826),(1297,454892702778163205),(1298,68725651284027),(1303,3837386691975785865248),(1310,140203236540631),(1317,127008023158934),(1332,69827176546369),(1333,14905446628856040955950),(1334,981902380337037398),(1338,127008492937429),(1342,1144032512986611838),(1345,122408425186410819356295234),(1346,1004420928631717972),(1347,51682885287958),(1353,981901280825409620),(1357,8412688191692588777604),(1365,454910295165779973),(1367,56629211316271),(1373,1148538315999994054),(1396,118761685311583),(1401,107761266991175),(1408,123709353820293),(1410,563000535318634528),(1429,140203236540623),(1438,140204713099439),(1448,572025878663061569),(1450,69823350931504),(1454,7121289990348714901666),(1455,130857387614374),(1456,1013431976446263501),(1457,69823350874134),(1463,112711754195080),(1470,140752589668557),(1484,563000534513369133),(1485,47834259169287),(1502,572025879535558743),(1505,69825297096763),(1517,140754468847821),(1524,119687567288493311217205314),(1529,118761551495318),(1531,118759605059731),(1533,1153061709118496958),(1561,1035947774888738918),(1569,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2705605 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x206c29780f90481 0x1f04490802502ea 0x1e14200810e80af 0x8f45118681071a) (w 0x15d44c540598d4a 0x1c8c02c824f061a 0xa5c535819f0d8a 0x14343ea87ff00ae)) (q (w 0x1a9c2f58aaf0a0e 0x1fe43fe8043047a 0x27c2758b988087 0x1662b78c4280af) (w 0x15c45f811d090a 0x206c166840100c6 0x940ba816d0156 0x6542168aaf0bd6))) (q (q (w 0x1f543ff8043047a 0x4143e187f70ffa 0x10e0dd801f0ff2 0x18e00781cf02a9) (w 0x8f408e80570241 0x15e2168195004a 0x1ffc3fc80631006 0x18e3fd87c30fee)) (q (w 0x1f6400c8599061d 0x46427f80148033 0x3c0ca81590b72 0x64401866507f6) (w 0x18c1fd86650102 0x1ff402185570ff6 0x66082801f0f86 0x3ac13080a30271)))) (q (q (q (w 0x41a00fc22d01e2 0x1164116801f019e 0x29c0b7401f80e2 0x7e00c801e8087) (w 0x8b405a82c51679 0x47a031c02b0ede 0x1dbc0a0874907fe 0xc74579809280df)) (q (w 0xc2451284f5160a 0x28bc03182250906 0x2b4404850700de 0x6431e8071045a) (w 0x174403880d1016 0x44c031c02b003e 0x542cc89428113 0x1a345be84ff0562))) (q (q (w 0x19941fd83af09ae 0x18e00c80630112 0xb0c09e818504c1 0x2022044c071045a) (w 0x3c00d40938aae 0xfb4013806c8037 0x202a013c205022e 0xc04180270126)) (q (w 0x7c03180190036 0x24e3df80268107 0x2042dc80a102e5 0x20241fd86650162) (w 0x20c11583c70aae 0x64031800f003e 0x28c4338100803f 0x1c43b580cf0112))))) (q (q (q (q (w 0x6600f8019045a 0x2f200fc22b03ad 0x6600c8667043e 0x52023c667008d) (w 0xfc4023406389ba 0xd442f281aa808f 0xcc407140818742 0x2a41a58071046e)) (q (w 0x197c0b4408388ca 0x38c55d814e8113 0x1e4038845902a6 0x17941a5859316be) (w 0x18a04ac019147a 0x24645ed856b0692 0x164c2fc82250cbe 0xd1403340638032))) (q (q (w 0x18e04a8063053e 0x1c742ac831f0dc1 0x424456815b0dde 0x100c2418b9b0842) (w 0x17426987c50fa2 0x18c3df87cd0f8e 0x17600c8531012a 0x2644a182b50ca9)) (q (w 0x19942c985f907f6 0x3c00c805d00c7 0xdcc0a8801480bb 0x72204fc5930cce) (w 0x188c27785ff0962 0x15b404f82250906 0x16d44c887a107c2 0x199c2c9815f01be)))) (q (q (q (w 0x17400c800f043e 0x7c00780868143 0x7e00c805d0142 0x17611080fb0011) (w 0x7c00782dd0449 0x34a043c019012a 0x1fc59581c30496 0x2c41008545049a)) (q (w 0x17e431e850b01ea 0x17405a407f80f2 0x25f2050c22d00e2 0x17e403784f10962) (w 0x9a037c4830b26 0x1bc0e140278006 0x8b4038804300ba 0x25400f800f004e))) (q (q (w 0x1f12013c0870032 0x25400f80270126 0x11a013c09500ce 0x27a013c027003e) (w 0x87c33385931322 0x19942cb80728087 0x1be007807e808f 0x7a4148828d0255)) (q (w 0x16cc0d3838917f6 0xfdc4c889430132 0x11c03789b1002a 0x3c2c983f50cca) (w 0x9c00f80190bf2 0x5d41b18690803f 0x5740028025017e 0x1ac5b7400580ae)))))) (q (q (q (q (q (w 0x4fc0d3854f0412 0x2044be80d701ee 0x3bc0ba82cb150a 0x10b40ca800f0c7a) (w 0x17e42c980891006 0x64021801f0f86 0x8740be8148804f 0xad427284dd125a)) (q (w 0x197c18989190596 0x10b2021c5930bf2 0x200c002c195000a 0x64298800f0086) (w 0x9c3fb87f90ffe 0x199c0d44027803e 0x3c01387c3043e 0x3c00c8063003e))) (q (q (w 0x7e00780190142 0x9e12284070b95 0x10e5cc82d501cd 0x11e21681750329) (w 0x4e2031c0f30271 0x334398406b81aa 0x7343e0406f8182 0x5c15d40739162)) (q (w 0x157c534407f801e 0x44402540818ac6 0xb640fd864c810f 0x21e043813a8113) (w 0x1a6421480290cf1 0xc020820d036a 0x292010c021047a 0x1a409c402980fa)))) (q (q (q (w 0x3440b405f80be 0x12a424b8014801b 0xc6018801480fb 0x1154429803b0029) (w 0x24e00783848077 0x2d7204ac00f06e9 0x3c1614099801e 0x2860078546813f)) (q (w 0xe5a053c00f03f1 0x3c44840ab801e 0x22e0458014801f 0x10d2049c3530125) (w 0x117c0f240ad8b9e 0x1ae062806a8163 0x10a050c4ab0141 0x2ec14f89590dba))) (q (q (w 0x40a021c48301ba 0xd44134087810e 0x2e627c882e816b 0x2ee15f833f059d) (w 0x2f641881051015 0x2fe41d81051021 0x3163e981050f89 0x3364038105103d)) (q (w 0x2d52069c2d30369 0x5b202dc29d00b6 0x10b4490804101a6 0x34e14f82d316c6) (w 0x942006c00d105d 0xbc49d40d58a22 0x167c08d402f85a6 0x1d440640d79656))))) (q (q (q (q (w 0x19342df804c80eb 0xb4c0408a690092 0x13600f88048093 0x35e06b80650029) (w 0x1f1206ec485094d 0x26c04540df83ae 0x116c1be84d5015a 0x82c031408b893e)) (q (w 0x1dc2498095088a 0x1154268865716c2 0x16c024406387f6 0x278c197813880ef) (w 0x12e22d804b07a2 0x12e02580c90115 0x256015840304d5 0x23c409409b8016))) (q (q (w 0x1f141a4801507ea 0xc033804513ba 0x2b644384e700e2 0x2042064c16714e9) (w 0x32403381ad015a 0x37a056c88709ce 0x19c064c813011e 0x2442071c01f0006)) (q (w 0x33404787c7002e 0x38c1a5819d1536 0x2b444380710006 0x19c0298810815b) (w 0x10540b38a1680a7 0xd2c0ce88d904b6 0x221c03880ad00a6 0x38e001808e815b)))) (q (q (q (w 0x2f402287cb001a 0x14a006c0ad102e 0x20c00f80670192 0x2b60068003006a) (w 0x2f62eb81d5066d 0x3ac00a803b098e 0x234118825506d6 0x115c03883fb1192)) (q (w 0x3405688171016 0x340258006801b 0x38c0f082248077 0x2b631e800d086e) (w 0xec05680450745 0xee0068007086e 0xec115804b0099 0x154a01dc00d000e))) (q (q (w 0x2fca025c0a900aa 0x2dc0b14055848e 0x2e4123842d0153 0x4421b83c708ba) (w 0x1c21b803b078e 0x152056c071001a 0x2b43e580171602 0x1c01d83c708ba)) (q (w 0x292a01dc00d086e 0x1401d405581de 0x9440b68252800b 0x1d2406880a0815b) (w 0x114c20783d48143 0x32405088108193 0xbe432681410962 0xbc0f581ed03ee))))))) (q (q (q (q (q (q (w 0x10404080ad052e 0x2174070805b121e 0x8f420d85310076 0x14c4001808f05a6) (w 0x4d41a483de8143 0x1940b18a6d0266 0x1ac2c9845f01ae 0x117c409807909ce)) (q (w 0x60c0b1406580aa 0x139c06880d70596 0xb407e80051076 0xbb420d853100ca) (w 0xacc050806b88be 0x14c401d806b05a6 0x1a4c35c814a80d7 0x8f407280ac80f3))) (q (q (w 0x94401281208143 0xb3a064c23d04a6 0x3245f482db090a 0x28442e896f03e6) (w 0x280c01280790db2 0x8f4001825104a6 0x42c0a640258076 0x117c11e87cd01a2)) (q (w 0x106c01680250546 0x1e600b80b0804b 0x1f42012c071004a 0xb4038802500f2) (w 0x96035853100ca 0x2a1c070888902c5 0x34410781d1105a 0xf9c016841b0fa2)))) (q (q (q (w 0x12e40e989ed047a 0x87c17f40658076 0x210c06482cb052a 0x792050c0170972) (w 0x5c058c45f00e2 0x94035806501af 0x1543e240258a62 0x9606b802500d6)) (q (w 0x7c40280430fa5 0x78c0de4043847a 0x1f0c3e28403040a 0xc0218601011e) (w 0x7dc31a40558362 0x740d2802f042a 0x11d40da802102b2 0x243c159817d0fee))) (q (q (w 0x134c04b82d300b6 0x1c402a822500ea 0x9400f85310076 0xe41c34055847a) (w 0xd2c22c808300e2 0x24fa012c02500aa 0x2ef405081d3079a 0x13c0e8803b0972)) (q (w 0x1c54496403b8c02 0x240ac817d1242 0x1c400b821f014a 0xc2012c0250013) (w 0x236422c80ef0462 0xc622c80710696 0x1b2c37980dd00b1 0xb3437f84b70966))))) (q (q (q (q (w 0x1a9c14f80470192 0x8f40018aaf00ae 0x1f2c4158004808f 0xfa002c025105e) (w 0x91c42e832f0176 0x34422f816301c2 0x8e428382330026 0x3f401a841b0186)) (q (w 0x9407e8047005a 0x4e20d802d000a 0xfe03380d10115 0x3fc12040138026) (w 0xb3401e86cb0b52 0x384123885d0046 0x58c11e8aaf0006 0x1f4411e86a70a0e))) (q (q (w 0x1d405a802381a2 0x117c20d80050026 0x4e0388079005a 0x34400888ff02c5) (w 0x94009807108be 0x4e05388108023 0xe7c25f84bd0911 0x18448588430aba)) (q (w 0xf6169829f0006 0x63405986a50219 0x16a40e980910372 0x2ef4001800503a2) (w 0x1625c86010c96 0x106c25c80fd06be 0x4401f8601005a 0x8a01fc07100f2)))) (q (q (q (w 0xb405a807508be 0x1c401f80b900f2 0xf141094023804a 0x210c44d856f01aa) (w 0xd440480610f82 0x203420d823d05a6 0x8c008829f0c02 0x4406b87c48023)) (q (w 0x4601180130046 0x5c14a80290131 0xf0c0218345043e 0xea4015800b00ce) (w 0x940088019100a 0x23c3e5401380e2 0x26c00240238006 0x12e40d8835f0046))) (q (q (w 0x4c300861b004a 0x8ac01e83a2800b 0x4c008800500ce 0xa60428930800b) (w 0xf6a01ec2d30972 0x2e4269803d0e26 0x440128005044a 0xec00940058026)) (q (w 0x254050403b800a 0x4c002803b0972 0x4c02280668027 0x1fc1124013800a) (w 0x1600880050026 0x189c243847f0675 0xa7c0ab86010006 0x64409880d05a6)))))) (q (q (q (q (q (w 0x1400887f7004a 0x8410f822e8027 0x5c1d58227052a 0x4c06f87c500ce) (w 0x1440986010fee 0x4e01280110032 0x268454187f10c9d 0x741038481033e)) (q (w 0x6d400080210f82 0x20343fb800311e6 0x202c11e81fd00b6 0x1440982d30082) (w 0x14c01280110032 0x200bc0050026 0x1fdc0fe80170aae 0xb4c11e880b101a))) (q (q (w 0x4400c80051026 0x1fc2694005804a 0x440028013044a 0x140688386800b) (w 0x1dc00e876c8023 0x20bc0da802103fa 0x8f421b80031006 0x1416988f300b6)) (q (w 0xe444d04013804a 0x246c14b82311526 0x1f0200bc003015a 0x5c0da802104b2) (w 0xc0fe80770b16 0x16c21b823d0102 0xb4c479804116c6 0x2ba40444017800a)))) (q (q (q (w 0x664619802f0156 0x6d4118891b003a 0x38400980170ffa 0x1164169805b16c6) (w 0x10dc01280810022 0x3c46c4013800a 0xd3446c40178182 0x246c0cc801500de)) (q (w 0x4c05f80ef0462 0x1c422c8105086e 0xd144024013800a 0x10dc009829f01a6) (w 0x4e0088005020a 0x1cc50084b11785 0x5405b80ab0f82 0x1f3422c891b0332))) (q (q (w 0x1f2c3e9823d0516 0x3bc3e88025020a 0x6600280130462 0x6e407781150365) (w 0x120c30081d11272 0x1f2c3e687d30032 0x10dc00180130f86 0x440128005020a)) (q (w 0x604060800e8027 0x141fd819900d2 0x660028459103a 0xc7c213839f02e1) (w 0x101c0138607117e 0x45358aab0d02 0x6411487c1003a 0x12405b858b0a76))))) (q (q (q (q (w 0x20400880030332 0x8f4145893b00b6 0x3841698041001a 0x1421b801316c6) (w 0x1f1c01b87d0801b 0x360028013001a 0x3405f80370199 0x3600284370026)) (q (w 0x66002843701a5 0x4c00c80630f8d 0x21a00cc005001a 0x6d407784d10596) (w 0x3342168457016e 0x3400c8805018a 0x41421b80110026 0xaa403d400d800a))) (q (q (w 0x460028025081e 0x246c11882551525 0x4e22c88030ff6 0x4c0fe80810001) (w 0x155c22c80710022 0x1421b82d3047a 0x66400b8c328003 0x1164038823100d2)) (q (w 0x441780ef1236 0x60068005004a 0x1c412a891b0029 0x9411880c308b2) (w 0x3400087d1000a 0xb4c29a889a8003 0x34012893b0046 0x2f40d040118002)))) (q (q (q (w 0x3bc05440138302 0x5e22c84830212 0xfec2638a1509f5 0x9541c980170f8e) (w 0x116403882310472 0x443e580c30aae 0x3400280250002 0xed448d80be8003)) (q (w 0x4a008c005086e 0xfec1e884c714fa 0x3343c9808d1192 0x8c400a84150022) (w 0x1164038880504aa 0x406283c3006a 0x41421b8025001a 0x36a000c009000a))) (q (q (w 0x1600082030196 0x70413f809300f9 0x8b2004c001081e 0x400d400d8002) (w 0x33c13f805e8023 0x4e00080ef08b2 0x31a00ac00100a1 0x406c40178002)) (q (w 0x6e00081e68033 0x235200ec00104c9 0x413d40218002 0x9600082848047) (w 0x27a013c001050d 0x4164402f8002 0xde00088bc806b 0x4c201dc00103b5)))))))) (q (q (q (q (q (w 0x404e403d8002 0x10600080ce807f 0x2ba021c00106f1 0x403640458002) (w 0x12600080a2808f 0x4e2000c00102c9 0x774488824717ee 0x14600f8812809f)) (q (w 0x14e00f822b103d 0x2601284510011 0x41c01c834d0b05 0x44006845900e2) (w 0x15611a8100804b 0x2600480ef0049 0x243fb80210161 0x862fe80308013))) (q (q (w 0x5c00c800f0071 0x4422c8071020e 0x24077841b001a 0x447f8054801f) (w 0x104006801d006a 0x447f8100802f 0x1804113829500e2 0x106c0208017044a)) (q (w 0x3c0048807001a 0x51c5a8803e8003 0xa2004c0110f92 0x12e421b84d305a6) (w 0x401f802d0002 0x5840c6803a801f 0x210c44781f105ae 0xc00084b90186)))) (q (q (q (w 0x2d4400885070a62 0x260008009001e 0x10dc26983c10ff9 0xfc004802d0002) (w 0x3a2005c0010016 0xbc09381010092 0x1c402e80710082 0x2c0008b510f96)) (q (w 0x1c0228009001a 0x3405840018002 0x13a4443804e800f 0x13a004c00d0002) (w 0x2411584e9110a 0x7a000c00d0002 0x444148009800e 0xf4013400b8002))) (q (q (w 0x117c08388ff0092 0x3e006801500e2 0x4007801300a1 0xac003804c801f) (w 0x4007800b0aae 0x1c0108830800f 0x4e2005c0011026 0x117c01381070096)) (q (w 0xf4011800d00e2 0xdc00d80050086 0x1c418804d0066 0x11a002c001001a) (w 0xf7410284210642 0x20a420d840300a6 0x2c00280110002 0x90006))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  intro h20 h27 h28 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h116 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2705605 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4119,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1157 85),Z2064,(R u57 Z3106 57)⟩,⟨(R Z296 u69 69),Z1447,Z2340,Z3325⟩,⟨(R (R u76 Z612 76) u80 80),Z1654,(R Z2486 u80 80),Z3697⟩,⟨(R u27 Z956 27),(R u101 Z1889 101),(R u120 Z2795 120),Z4007⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4141,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u120 Z1215 120),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3168⟩,⟨(R Z404 u80 80),Z1515,Z2369,Z3430⟩,⟨(R u78 Z704 78),Z1732,(R (R Z2566 u58 58) u178 178),Z3816⟩,⟨Z1036,(R u37 Z1914 37),Z2850,(R Z4029 u20 20)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1245 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3226⟩,⟨(R u78 (R u76 Z486 76) 78),(R u78 Z1543 78),(R Z2404 u15 15),Z3517⟩,⟨Z797,Z1785,(R (R Z2615 u59 59) u179 179),Z3901⟩,⟨(R u85 Z1073 85),(R u37 Z1970 37),(R u57 Z2924 57),Z4066⟩⟩,⟨⟨(R u100 Z177 100),Z1337,(R u100 (R u76 Z2267 76) 100),Z3293⟩,⟨Z512,(R u79 Z1587 79),(R u79 Z2426 79),Z3635⟩,⟨(R Z904 u20 20),(R u100 Z1857 100),(R u37 (R u21 Z2719 21) 37),Z3989⟩,⟨(R u85 Z1108 85),Z2011,(R u121 Z2940 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4125,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u57 Z3118 57)⟩,⟨(R u79 Z335 79),(R u21 Z1461 21),(R Z2351 u14 14),Z3351⟩,⟨(R (R u76 Z616 76) u80 80),(R Z1658 u80 80),Z2511,Z3746⟩,⟨Z972,(R u101 Z1896 101),Z2806,Z4015⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4147,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R Z1525 u14 14),(R u78 Z2373 78),Z3469⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1750 100),(R Z2590 u116 116),Z3823⟩,⟨(R Z1040 u116 116),(R u101 Z1936 101),(R u120 Z2889 120),Z4036⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1271 121),Z2220,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z492 78),Z1548,Z2411,Z3524⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),(R (R Z2620 u59 59) u179 179),Z3908⟩,⟨(R u21 Z1078 21),(R Z1983 u167 167),(R u57 Z2928 57),Z4071⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u27 Z1353 27),(R u37 Z2284 37),Z3300⟩,⟨(R u79 (R u76 Z539 76) 79),(R u79 Z1599 79),Z2435,Z3644⟩,⟨Z922,(R (R u100 Z1868 100) u116 116),(R u101 (R u85 Z2745 85) 101),Z3995⟩,⟨(R u85 Z1112 85),(R u100 Z2042 100),(R u121 Z2944 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4131,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1171 85),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),Z2358,Z3412⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 (R u1 Z1677 1) 37),Z2548,Z3755⟩,⟨Z1016,Z1905,(R Z2830 u56 56),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4153,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1223 120),Z2167,Z3205⟩,⟨(R u65 Z437 65),(R u78 Z1532 78),Z2382,Z3488⟩,⟨(R u79 Z765 79),(R u100 Z1754 100),Z2594,Z3866⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1940 101),(R u120 Z2905 120),Z4041⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3247⟩,⟨(R u78 (R u76 Z498 76) 78),(R u27 Z1558 27),(R u79 Z2415 79),Z3598⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R Z2643 u116 116),Z3916⟩,⟨(R u21 Z1083 21),(R u101 Z1988 101),(R u121 Z2932 121),Z4077⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u101 Z2304 101),(R u120 Z3310 120)⟩,⟨(R u76 Z547 76),Z1614,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨Z926,(R u37 Z1875 37),Z2771,Z3999⟩,⟨(R u21 Z1133 21),(R u100 Z2048 100),(R u121 Z2979 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4135,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨Z395,Z1504,(R u78 Z2365 78),Z3424⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1703 65) 101),Z2560,Z3773⟩,⟨Z1021,(R u37 Z1910 37),(R u120 Z2840 120),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4161,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u120 Z1227 120),Z2188,Z3209⟩,⟨Z469,Z1539,Z2388,Z3501⟩,⟨(R (R u79 Z772 79) u80 80),Z1763,Z2606,Z3872⟩,⟨(R u85 Z1064 85),(R u37 Z1959 37),(R u120 Z2909 120),Z4045⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z1322,(R u100 (R u76 Z2258 76) 100),Z3261⟩,⟨(R u78 Z502 78),(R u27 Z1571 27),Z2420,Z3609⟩,⟨Z883,(R u100 Z1845 100),(R (R (R Z2670 u20 20) u36 36) u56 56),Z3983⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),(R u121 Z2936 121),Z4083⟩⟩,⟨⟨(R u78 Z288 78),(R u76 Z1432 76),Z2329,Z3319⟩,⟨(R u76 Z600 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2482,Z3668⟩,⟨Z932,(R u37 Z1880 37),(R u120 Z2791 120),Z4003⟩,⟨(R u21 Z1143 21),(R u120 Z2053 120),(R u121 Z3036 121),Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4122,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1158 85),(R u57 Z2067 57),(R u57 Z3111 57)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1449 21),Z2341,Z3326⟩,⟨(R (R u76 Z613 76) u80 80),(R Z1655 u80 80),(R Z2487 u80 80),Z3703⟩,⟨(R Z959 u20 20),(R u101 Z1890 101),Z2796,Z4008⟩⟩,⟨⟨⟨Z35,Z4142,Z35,Z35⟩,Z1216,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z405 u80 80),Z1518,(R u78 Z2370 78),Z3441⟩,⟨(R u78 Z705 78),(R Z1734 u36 36),(R (R Z2567 u58 58) u178 178),Z3817⟩,⟨(R Z1037 u116 116),(R u101 Z1932 101),Z2851,(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z103 1),(R u57 (R u27 Z1248 27) 57),Z2217,Z3227⟩,⟨(R u76 Z488 76),Z1544,(R Z2406 u15 15),Z3519⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R Z1787 u36 36),(R (R Z2616 u59 59) u179 179),Z3904⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1971 37),(R u57 Z2925 57),Z4068⟩⟩,⟨⟨(R u76 Z178 76),Z1338,Z2276,Z3294⟩,⟨(R u27 Z528 27),Z1588,(R u79 Z2427 79),Z3637⟩,⟨(R Z906 u20 20),(R (R u100 Z1865 100) u116 116),(R u37 (R u21 Z2720 21) 37),Z3990⟩,⟨(R u85 Z1109 85),Z2020,(R u121 Z2941 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4126,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u57 Z3124 57)⟩,⟨(R u79 Z343 79),(R u21 Z1462 21),(R Z2353 u14 14),Z3352⟩,⟨(R (R u76 Z617 76) u80 80),Z1659,(R u121 Z2516 121),Z3749⟩,⟨(R Z983 u91 91),(R u101 Z1898 101),Z2823,Z4016⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4148,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1220,Z2164,Z3196⟩,⟨(R u1 Z415 1),Z1527,(R u78 Z2374 78),Z3470⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1751 100),(R Z2591 u116 116),Z3824⟩,⟨(R Z1041 u116 116),(R u101 Z1937 101),(R u120 Z2894 120),Z4037⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1280 121),Z2221,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z495,Z1553,(R u79 Z2412 79),Z3525⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1799 100),Z2632,Z3910⟩,⟨(R u21 Z1080 21),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4072⟩⟩,⟨⟨(R u76 Z184 76),(R u27 Z1355 27),(R u37 Z2287 37),(R u120 Z3304 120)⟩,⟨(R u76 Z542 76),(R Z1601 u91 91),Z2439,Z3645⟩,⟨Z923,(R (R u100 Z1869 100) u116 116),(R u101 (R u85 Z2746 85) 101),Z3996⟩,⟨Z1129,(R u120 (R u100 Z2043 100) 120),(R u121 Z2945 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4132,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1180,(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨Z353,Z1496,(R u78 Z2359 78),Z3415⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 (R u1 Z1678 1) 37),Z2551,Z3756⟩,⟨Z1017,(R u37 Z1906 37),(R u120 Z2837 120),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u120 Z1224 120),Z2168,Z3206⟩,⟨(R u65 Z443 65),Z1533,Z2383,Z3491⟩,⟨(R u79 Z767 79),Z1755,Z2600,Z3868⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),(R u120 (R Z2906 u116 116) 120),Z4042⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u76 Z2253 76),Z3258⟩,⟨(R u76 Z499 76),(R u27 Z1560 27),Z2416,Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R Z2644 u116 116),Z3917⟩,⟨(R u21 Z1084 21),(R u101 Z1995 101),(R u121 Z2933 121),Z4078⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u101 Z2311 101),(R Z3313 u124 124)⟩,⟨(R u79 Z551 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z927,(R u37 Z1876 37),(R Z2776 u56 56),Z4000⟩,⟨(R u21 Z1140 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z2980 121),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1205 u20 20) u56 56),Z2117,Z3158⟩,⟨(R Z400 u80 80),Z1507,Z2366,Z3425⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3774⟩,⟨Z1026,(R u37 Z1911 37),(R u120 Z2841 120),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4167,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3210⟩,⟨Z479,(R u78 Z1540 78),Z2390,Z3503⟩,⟨(R (R u79 Z773 79) u80 80),Z1765,Z2607,Z3898⟩,⟨(R u85 Z1066 85),(R u37 Z1960 37),(R u120 (R Z2910 u116 116) 120),Z4048⟩⟩,⟨⟨(R u76 Z172 76),Z1331,(R u100 Z2260 100),Z3262⟩,⟨(R u78 Z503 78),(R Z1577 u15 15),(R u79 Z2421 79),Z3610⟩,⟨Z900,(R u100 Z1846 100),Z2700,Z3984⟩,⟨(R u85 Z1105 85),(R u101 Z1999 101),(R u121 Z2937 121),Z4084⟩⟩,⟨⟨(R u78 Z290 78),(R u76 Z1434 76),Z2330,Z3321⟩,⟨(R u76 Z601 76),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2483 u80 80),Z3670⟩,⟨Z934,(R u37 Z1882 37),(R u120 Z2792 120),Z4004⟩,⟨(R u21 Z1144 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z3037 121),Z4116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4123,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1159 85),(R u57 Z2070 57),(R u57 Z3112 57)⟩,⟨(R u79 Z331 79),(R u21 Z1452 21),Z2343,Z3327⟩,⟨(R (R u76 Z614 76) u80 80),(R Z1656 u80 80),Z2488,Z3742⟩,⟨Z968,(R u101 Z1894 101),Z2797,Z4013⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4143,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u120 Z1217 120),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),(R Z1521 u14 14),(R u78 Z2371 78),Z3447⟩,⟨(R (R u78 Z718 78) u80 80),(R Z1735 u36 36),(R Z2588 u116 116),Z3820⟩,⟨(R Z1038 u116 116),(R u101 Z1933 101),Z2858,(R Z4033 u20 20)⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1251 27) 57),Z2218,Z3231⟩,⟨(R u76 Z489 76),(R u78 Z1545 78),(R Z2408 u15 15),Z3521⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R Z1788 u36 36),(R (R Z2618 u59 59) u179 179),Z3905⟩,⟨Z1076,(R u37 Z1972 37),(R u57 Z2926 57),Z4069⟩⟩,⟨⟨(R u100 Z180 100),Z1339,(R u37 Z2278 37),(R u120 Z3298 120)⟩,⟨(R u27 Z532 27),(R u79 Z1589 79),(R u79 Z2428 79),Z3639⟩,⟨Z920,(R u100 Z1866 100),(R u101 (R u85 Z2736 85) 101),Z3991⟩,⟨(R u85 Z1110 85),Z2026,(R u121 Z2942 121),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1169 85),Z2086,Z3129⟩,⟨(R u79 Z344 79),(R u85 Z1475 85),(R Z2354 u14 14),Z3384⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1666 1) 37),Z2541,Z3752⟩,⟨Z985,(R u101 Z1901 101),Z2824,(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4149,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1221 120),Z2165,Z3199⟩,⟨(R Z429 u137 137),(R u78 Z1529 78),(R u78 Z2375 78),Z3471⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1752 100),Z2592,Z3825⟩,⟨(R u21 Z1049 21),(R u101 Z1938 101),(R u120 Z2899 120),Z4039⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2222,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z496 76) 78),(R u27 Z1554 27),Z2413,Z3545⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1800 100),(R Z2641 u116 116),Z3911⟩,⟨(R u21 Z1081 21),(R u101 Z1986 101),(R u121 Z2930 121),Z4073⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u27 Z1358 27),(R u37 Z2290 37),(R u120 Z3305 120)⟩,⟨(R u79 (R u76 Z543 76) 79),Z1606,Z2444,Z3649⟩,⟨Z924,(R (R u100 Z1870 100) u116 116),Z2753,Z3997⟩,⟨(R u21 Z1130 21),(R u120 Z2045 120),(R u121 Z2977 121),Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4133,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨(R Z376 u136 136),Z1500,Z2361,Z3418⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1692 65) 101),Z2553,Z3757⟩,⟨Z1018,(R u37 Z1907 37),(R u120 Z2838 120),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4159,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1225,Z2169,Z3207⟩,⟨Z455,(R u78 Z1536 78),Z2385,Z3495⟩,⟨(R u79 Z769 79),Z1756,Z2601,Z3870⟩,⟨(R u85 Z1061 85),Z1957,(R u120 (R Z2907 u116 116) 120),Z4043⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u100 Z2254 100),Z3259⟩,⟨(R u76 Z500 76),Z1562,(R u79 Z2417 79),Z3603⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R Z2645 u116 116),(R Z3981 u20 20)⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2934 121),Z4081⟩⟩,⟨⟨Z286,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3317⟩,⟨(R u79 Z556 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨Z929,(R u37 Z1878 37),(R Z2777 u56 56),Z4001⟩,⟨(R u21 Z1141 21),(R u100 Z2050 100),(R u121 Z2981 121),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1213,Z2124,Z3166⟩,⟨(R Z401 u80 80),Z1511,Z2367,Z3427⟩,⟨(R u78 Z702 78),Z1712,(R (R Z2563 u58 58) u178 178),Z3800⟩,⟨Z1027,(R u37 Z1912 37),(R u120 Z2842 120),(R Z4027 u20 20)⟩⟩,⟨⟨Z87,(R u57 (R u27 Z1239 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3211⟩,⟨(R (R Z480 u12 12) u14 14),Z1541,Z2394,Z3505⟩,⟨(R (R u79 Z774 79) u80 80),Z1782,Z2610,Z3899⟩,⟨(R u85 Z1068 85),(R u37 Z1961 37),(R u120 (R Z2911 u116 116) 120),Z4049⟩⟩,⟨⟨(R u76 Z175 76),Z1335,(R u76 Z2262 76),Z3263⟩,⟨(R u78 Z504 78),(R u79 Z1582 79),(R u79 Z2424 79),Z3613⟩,⟨Z901,(R u100 Z1851 100),(R u37 (R u21 Z2710 21) 37),Z3987⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2938 121),Z4085⟩⟩,⟨⟨(R u78 Z291 78),(R u76 Z1437 76),Z2332,Z3322⟩,⟨(R u76 Z605 76),Z1637,(R Z2484 u80 80),Z3689⟩,⟨Z936,(R u37 Z1885 37),(R u120 Z2793 120),Z4005⟩,⟨(R Z1154 u151 151),(R u100 Z2055 100),(R u121 Z3039 121),Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4124,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1166 85),(R u57 Z2074 57),(R u57 Z3117 57)⟩,⟨(R u79 Z334 79),(R u21 Z1456 21),Z2346,Z3328⟩,⟨(R u76 Z615 76),(R Z1657 u80 80),(R u57 Z2490 57),Z3745⟩,⟨Z969,(R u101 Z1895 101),Z2804,Z4014⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4146,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u120 Z1218 120),(R (R Z2142 u58 58) u170 170),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z411 1),(R Z1524 u14 14),Z2372,Z3449⟩,⟨(R (R u78 Z719 78) u80 80),(R u100 Z1749 100),(R Z2589 u116 116),Z3822⟩,⟨(R Z1039 u116 116),(R u101 Z1934 101),(R u120 Z2888 120),Z4035⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1268 121),Z2219,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z491 78),(R u78 Z1546 78),Z2409,Z3522⟩,⟨Z830,(R u100 Z1796 100),(R (R Z2619 u59 59) u179 179),Z3907⟩,⟨(R u21 Z1077 21),(R u37 Z1974 37),(R u57 Z2927 57),Z4070⟩⟩,⟨⟨(R u76 Z181 76),Z1340,(R u37 Z2281 37),(R u120 Z3299 120)⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1595 79),Z2429,Z3641⟩,⟨Z921,(R (R u100 Z1867 100) u116 116),(R u101 (R u85 Z2742 85) 101),Z3992⟩,⟨(R u85 Z1111 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2943 121),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4128,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1170 85),(R u121 Z2093 121),(R u121 Z3132 121)⟩,⟨(R u79 Z346 79),(R u85 Z1481 85),Z2356,Z3385⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),Z2547,Z3753⟩,⟨(R Z988 u91 91),(R u101 (R Z1904 u69 69) 101),(R Z2829 u56 56),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4152,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,Z2166,Z3204⟩,⟨(R u65 Z434 65),Z1530,Z2376,Z3475⟩,⟨(R u79 Z764 79),(R u100 Z1753 100),(R Z2593 u116 116),Z3854⟩,⟨(R u21 Z1050 21),(R u101 Z1939 101),(R u120 Z2901 120),Z4040⟩⟩,⟨⟨(R u65 Z126 65),Z1305,Z2250,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u78 (R u76 Z497 76) 78),Z1557,Z2414,Z3546⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1801 100),(R Z2642 u116 116),Z3913⟩,⟨(R u21 Z1082 21),(R u101 Z1987 101),(R u121 Z2931 121),Z4074⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3306⟩,⟨(R u79 (R u76 Z545 76) 79),Z1609,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨Z925,(R u37 Z1873 37),Z2770,Z3998⟩,⟨(R u21 Z1131 21),(R u120 Z2047 120),(R u121 Z2978 121),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨Z386,Z1501,(R u78 Z2362 78),Z3420⟩,⟨(R u78 Z651 78),(R u101 (R u65 Z1698 65) 101),Z2557,Z3765⟩,⟨Z1020,(R u37 Z1908 37),(R u120 Z2839 120),(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4160,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1226 120),Z2170,Z3208⟩,⟨Z459,(R u78 Z1538 78),Z2387,Z3500⟩,⟨(R (R u79 Z771 79) u80 80),Z1758,Z2604,Z3871⟩,⟨(R u85 Z1062 85),Z1958,(R u120 (R Z2908 u116 116) 120),Z4044⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u76 Z2256 76),Z3260⟩,⟨(R u76 Z501 76),(R u27 Z1566 27),(R u79 Z2418 79),Z3608⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,(R u60 Z2649 60),(R Z3982 u20 20)⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),(R u121 Z2935 121),Z4082⟩⟩,⟨⟨(R u78 Z287 78),Z1431,Z2325,Z3318⟩,⟨(R u76 Z599 76),(R (R Z1630 u64 64) u160 160),Z2472,Z3666⟩,⟨Z930,(R u37 Z1879 37),(R u120 Z2790 120),Z4002⟩,⟨(R u21 Z1142 21),(R u120 Z2051 120),(R u121 Z2982 121),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4140,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1214,Z2135,Z3167⟩,⟨(R Z403 u80 80),Z1513,(R u78 Z2368 78),Z3428⟩,⟨(R u78 Z703 78),Z1729,(R (R Z2565 u58 58) u178 178),Z3810⟩,⟨Z1032,(R u37 Z1913 37),Z2849,(R Z4028 u20 20)⟩⟩,⟨⟨Z88,(R u57 Z1242 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3225⟩,⟨(R (R Z481 u12 12) u14 14),(R u78 Z1542 78),Z2399,Z3506⟩,⟨(R (R u79 Z775 79) u80 80),Z1784,Z2613,(R Z3900 u20 20)⟩,⟨(R u85 Z1069 85),(R u37 Z1969 37),(R u57 Z2923 57),Z4065⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1336,(R u100 (R u76 Z2264 76) 100),(R u120 Z3292 120)⟩,⟨Z505,Z1583,Z2425,Z3632⟩,⟨Z903,(R u100 Z1855 100),(R u37 (R u21 Z2716 21) 37),Z3988⟩,⟨(R u85 Z1107 85),Z2009,(R u121 Z2939 121),Z4086⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1442 u91 91) u124 124),Z2335,Z3323⟩,⟨(R u76 Z607 76),(R Z1653 u80 80),(R Z2485 u80 80),Z3696⟩,⟨(R u27 Z954 27),(R u37 (R Z1888 u5 5) 37),(R u120 Z2794 120),Z4006⟩,⟨(R u85 Z1156 85),(R u120 (R u100 Z2056 100) 120),Z3105,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
