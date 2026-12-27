import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2735977 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244399) (lf 57349) (lf 57349)) (lf 6641602578041397330052) (lf 680003) (lf 1117020816129425576)) (node (node (lf 22541666164741) (lf 917539) (lf 22541666164741) (lf 22541666164741)) (lf 1925295) (lf 7315529805) (lf 2023603)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 14094467220) (lf 9445881521099734106334)) (node (lf 828746454143238280) (lf 16845889723) (lf 53332690051153) (lf 3260715))) (node (node (node (lf 873787397950718084) (lf 123154966773776) (lf 873787397950718084) (lf 873787397950718084)) (lf 100617059377319) (lf 15369543813) (lf 68726792429645)) (node (node (lf 92919001391241) (lf 15771959336) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 7449747535) (lf 16577781943)) (node (node (lf 1220755) (lf 138553498501216) (lf 1220755) (lf 1220755)) (lf 828761849185206420) (lf 1108003719927611542) (lf 1157564759124410592)) (node (lf 12684845197) (lf 1548461) (lf 106993846205060452603936802) (lf 3244351))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 127008023044231) (lf 69826572574799)) (node (node (lf 1216014783430656015) (lf 138550545711156) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12819243183) (lf 16040714383) (lf 8523833403)) (node (node (lf 47830433718279) (lf 1925232) (lf 47830433718279) (lf 47830433718279)) (lf 9076653869361651826838) (lf 1567320846489067610) (lf 3293453)) (node (lf 999903581216882830) (lf 1564859) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 9597689991) (lf 548899) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034107016) (lf 745551) (lf 62129722499121)) (node (node (lf 2951695242168969052172) (lf 15033172035) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 11216124826914795126800) (lf 14027432081) (lf 68726725247036)) (node (lf 118209782145171) (lf 136901614280857) (lf 15101321435) (lf 3211553)) (node (lf 29139809902597) (lf 12819308721) (lf 9076870068535266394310) (lf 3342685)))) (node (node (node (node (lf 286727) (lf 3187075) (lf 286727) (lf 286727)) (lf 1368103) (lf 1728707) (lf 876643)) (node (node (lf 84122371432583) (lf 16912769148) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 6241755149) (lf 1859795)) (node (node (lf 14161207443) (lf 14362173526) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 52232641470535) (lf 9445881518900173848766)) (node (lf 101165338640520) (lf 1548349) (lf 53332622934096) (lf 3211569))) (node (node (node (lf 4630585349) (lf 15771762704) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 56630687883271) (lf 110016824881924623630434348)) (node (node (lf 1155085) (lf 139649252048936) (lf 1155085) (lf 1155085)) (lf 1433647) (lf 7449862223) (lf 141303956299961)) (node (node (lf 1253525) (lf 15772450916) (lf 1253525) (lf 1253525)) (lf 34638307680295) (lf 6376104027) (lf 3227907)) (node (lf 12617728148) (lf 139100905971885) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 10201423896) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26391030841352) (lf 15638077639) (lf 110620845065368920025317422)) (node (node (lf 11745239183) (lf 117659958689846) (lf 11745239183) (lf 11745239183)) (lf 16040452263) (lf 53331750412305) (lf 16980598971)) (node (node (lf 10256632912558071889926) (lf 16913358972) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 101717107974297) (lf 53332690034775) (lf 3178773)) (node (lf 1335331) (lf 17114325175) (lf 61029808365639) (lf 3178833))) (node (node (node (lf 10134610055) (lf 14362001443) (lf 10134610055) (lf 10134610055)) (lf 876589) (lf 1679555) (lf 62129789599792)) (node (node (lf 792713258540826760) (lf 15435874371) (lf 792713258540826760) (lf 792713258540826760)) (lf 11879686313) (lf 6107619411) (lf 139105000063164)) (node (lf 118209782145159) (lf 136901614182553) (lf 140202833862863) (lf 3227941)) (node (lf 55528894275589) (lf 17248526521) (lf 9076870068535266164902) (lf 3162467)))) (node (node (node (node (lf 1204357) (lf 9663963152) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 1679557) (lf 1925347)) (node (node (lf 10268778631) (lf 100066832859176) (lf 10268778631) (lf 10268778631)) (lf 4094009381) (lf 14027432077) (lf 17114800375)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 32988906012708) (lf 51682885648454) (lf 17249067261)) (node (lf 155037179535378) (lf 1423205656064114732) (lf 140752589668560) (lf 3326257))) (node (node (node (lf 4630683653) (lf 139647641436176) (lf 4630683653) (lf 4630683653)) (lf 127005338427527) (lf 14430101703) (lf 130307497500845)) (node (node (lf 11611021453) (lf 117659824472116) (lf 11611021453) (lf 11611021453)) (lf 7449485359) (lf 14966989007) (lf 140754200477880)) (node (node (lf 12147925125) (lf 139653278580836) (lf 12147925125) (lf 12147925125)) (lf 30239925518358) (lf 8255168603) (lf 3326211)) (node (lf 12819062935) (lf 69823216705591) (lf 55531914428452) (lf 3342661))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (lf 92919941079177) (lf 127557309087940) (lf 140203773452463)) (node (node (lf 13892968591) (lf 12214689846) (lf 13892968591) (lf 13892968591)) (lf 1450033) (lf 62127843418129) (lf 2072701)) (node (node (lf 118207768879251) (lf 16912449648) (lf 118207768879251) (lf 118207768879251)) (lf 16711622839) (lf 69825498701903) (lf 3227927)) (node (lf 811043) (lf 12819325111) (lf 60480052543558) (lf 3162451))) (node (node (node (lf 13355901063) (lf 15301640227) (lf 13355901063) (lf 13355901063)) (lf 483363) (lf 1794255) (lf 1007667)) (node (node (lf 936845489248239752) (lf 1925315) (lf 936845489248239752) (lf 936845489248239752)) (lf 797232803100295312) (lf 1794259) (lf 69827243663423)) (node (lf 13745439023113) (lf 4094124083) (lf 14967070935) (lf 3211559)) (node (lf 95119098552453) (lf 1153025970829459632) (lf 128108608659625) (lf 3342691)))) (node (node (node (node (lf 1335431) (lf 100065222246416) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 15369543813) (lf 62129722662989)) (node (node (lf 9731907717) (lf 123156577386536) (lf 9731907717) (lf 9731907717)) (lf 12685025453) (lf 1062963875027648652) (lf 17114783975)) (node (node (lf 1243022085866012676) (lf 15033262176) (lf 1243022085866012676) (lf 1243022085866012676)) (lf 101716973740181) (lf 122609976631495) (lf 141304224751841)) (node (lf 1794203) (lf 16980091067) (lf 140752589668560) (lf 3309885))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 8486322024707295297670) (lf 14430036103) (lf 1957999)) (node (node (lf 13758734477) (lf 12080472116) (lf 13758734477) (lf 13758734477)) (lf 4228243471) (lf 16040714439) (lf 8523849851)) (node (node (lf 1237015) (lf 136354877866086) (lf 1237015) (lf 1237015)) (lf 7010591510958326464662) (lf 1126021967331868826) (lf 3293449)) (node (lf 104463940632718) (lf 1432213954964701238) (lf 130307766132901) (lf 3293511))) (node (node (node (lf 2617434119) (lf 12080021539) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034123428) (lf 127557309087880) (lf 1144045712696787118)) (node (node (lf 26940249612297) (lf 138550679928886) (lf 26940249612297) (lf 26940249612297)) (lf 26941055115281) (lf 15101206735) (lf 68726792364093)) (node (node (lf 100615582834823) (lf 139654889193596) (lf 100615582834823) (lf 100615582834823)) (lf 12416622761) (lf 12913288357932669026382) (lf 3277083)) (node (lf 1859747) (lf 140200551833775) (lf 131407277777095) (lf 3342675))) (node (node (node (lf 13745036271623) (lf 876579) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 1053962173398220994) (lf 67076786634802)) (node (node (lf 5570224147) (lf 16644595832) (lf 5570224147) (lf 5570224147)) (lf 3557187603) (lf 14698569875) (lf 69827176546366)) (node (lf 13745371906056) (lf 8254906427) (lf 17114587351) (lf 3326247)) (node (lf 125905424130181) (lf 140750106329264) (lf 16712016101) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 811075) (lf 1925227)) (node (node (lf 22541666230281) (lf 1335408) (lf 22541666230281) (lf 22541666230281)) (lf 1532067) (lf 6241755205) (lf 2056419)) (node (node (lf 14161191059) (lf 123159664394326) (lf 14161191059) (lf 14161191059)) (lf 12148170899) (lf 14094467220) (lf 9445881521099734106302)) (node (lf 84122707067016) (lf 12550824091) (lf 53332690051105) (lf 3309867))) (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 1630279) (lf 68726792429613)) (node (node (lf 10268844169) (lf 11275206696) (lf 10268844169) (lf 10268844169)) (lf 15906218149) (lf 6375989319) (lf 16577650871)) (node (node (lf 12147925139) (lf 139653010145376) (lf 12147925139) (lf 12147925139)) (lf 846776247694688404) (lf 1108007568553853078) (lf 3162371)) (node (lf 12684796045) (lf 16980091053) (lf 15504023779) (lf 3277119))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (lf 26940786647049) (lf 8486466157489704943750) (lf 69826572574767)) (node (node (lf 1216014783430647814) (lf 139650057355316) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040468655) (lf 8781650092566125265038) (lf 114248139091603012690067514)) (node (node (lf 47832447000599) (lf 16643981419) (lf 47832447000599) (lf 47832447000599)) (lf 9076653868811560468630) (lf 1567320846287716428) (lf 3162383)) (node (lf 53328528744465) (lf 17114325179) (lf 1062975421309026468) (lf 3260747))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 876623) (lf 62129789829200)) (node (node (lf 2951695242168969052168) (lf 15033983072) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 11879702697) (lf 123709085556881) (lf 140754468946156)) (node (lf 12282159239) (lf 12416524441) (lf 123710025162959) (lf 3293473)) (node (lf 55528894308389) (lf 17248542905) (lf 9076870068535266394278) (lf 3211615)))) (node (node (node (node (lf 286739) (lf 3219847) (lf 286739) (lf 286739)) (lf 30239724216359) (lf 1859779) (lf 1007723)) (node (node (lf 92918464454791) (lf 17046683683) (lf 92918464454791) (lf 92918464454791)) (lf 3288703013) (lf 3984911095072614285324) (lf 1859763)) (node (node (lf 12013756563) (lf 15772336214) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 52232641470487) (lf 9408965512754617893054)) (node (lf 101165338624136) (lf 68723570860085) (lf 53332622934048) (lf 3244337))) (node (node (node (lf 1409392645) (lf 9664593936) (lf 1409392645) (lf 1409392645)) (lf 127004935774343) (lf 12027736550504854511682) (lf 110016824868412175078228012)) (node (node (lf 1206988890464952324) (lf 100067638165556) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 3288719399) (lf 7449731087) (lf 141303956185273)) (node (node (lf 99516071190661) (lf 15301738596) (lf 99516071190661) (lf 99516071190661)) (lf 34638307581975) (lf 6241869907) (lf 3252619)) (node (lf 12617728140) (lf 16980091061) (lf 55531981545509) (lf 3178821))) (node (node (node (lf 1105927) (lf 15771828248) (lf 1105927) (lf 1105927)) (lf 26391030824968) (lf 15637995657) (lf 110621361578709332567638062)) (node (node (lf 13892722831) (lf 123157516910646) (lf 13892722831) (lf 13892722831)) (lf 16040583343) (lf 62127843434513) (lf 17114816731)) (node (node (lf 10256777044238822162438) (lf 17046683755) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 136901614297269) (lf 69825498701915) (lf 3227925)) (node (lf 303139) (lf 1564847) (lf 61029808365607) (lf 3211601))) (node (node (node (lf 11208351879) (lf 14362632278) (lf 11208351879) (lf 11208351879)) (lf 385059) (lf 1794253) (lf 62129655382064)) (node (node (lf 936828446616682632) (lf 15436636262) (lf 936828446616682632) (lf 936828446616682632)) (lf 97318390276241) (lf 5839151123) (lf 140754468831420)) (node (lf 7896026202252887867526) (lf 9150418326558640242840) (lf 15101321423) (lf 3309861)) (node (lf 88253503491431971867082756) (lf 17248526513) (lf 9076870067985174806694) (lf 3195235)))) (node (node (node (node (lf 1335429) (lf 10939924496) (lf 1335429) (lf 1335429)) (lf 56627600613383) (lf 15369609413) (lf 2056427)) (node (node (lf 11342520455) (lf 11274838056) (lf 11342520455) (lf 11342520455)) (lf 7315234853) (lf 15906480325) (lf 16712130791)) (node (node (lf 29138736029715) (lf 139652339056726) (lf 29138736029715) (lf 29138736029715)) (lf 32988906012692) (lf 51682885648406) (lf 141304358969569)) (node (lf 155037179789339) (lf 12685107381) (lf 15101313232) (lf 3178813))) (node (node (node (lf 4630814725) (lf 10200834072) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 15503843527) (lf 139104127393965)) (node (node (lf 13758505101) (lf 123157382692916) (lf 13758505101) (lf 13758505101)) (lf 4228243495) (lf 16040730831) (lf 136905708339384)) (node (node (lf 1220741) (lf 15435915366) (lf 1220741) (lf 1220741)) (lf 34088551759894) (lf 4501428942933745877018) (lf 3350935)) (node (lf 14966546583) (lf 69823216672815) (lf 486444291670442020) (lf 3162439))) (node (node (node (lf 4764803079) (lf 139648178307096) (lf 4764803079) (lf 4764803079)) (lf 128104984289447) (lf 114362498449544) (lf 131407143362735)) (node (node (lf 927837190414786694) (lf 15772074038) (lf 927837190414786694) (lf 927837190414786694)) (lf 26941189333009) (lf 62128917192721) (lf 68727732019293)) (node (node (lf 10268893319) (lf 17046683760) (lf 10268893319) (lf 10268893319)) (lf 101717107875993) (lf 69825364451415) (lf 3277079)) (node (lf 1351843) (lf 140200551866551) (lf 60480052543526) (lf 3227987))) (node (node (node (lf 13356032135) (lf 15302156388) (lf 13356032135) (lf 13356032135)) (lf 876603) (lf 1925327) (lf 811091)) (node (node (lf 1204243) (lf 917571) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 1728659) (lf 69827243532351)) (node (lf 18143619768329) (lf 8254890043) (lf 17114587355) (lf 3227943)) (node (lf 125905692598437) (lf 140750240579768) (lf 16712016103) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 9664225296) (lf 1597575) (lf 1597575)) (lf 88859811120685952419553314) (lf 15369609413) (lf 62129722662957)) (node (node (lf 92919001325701) (lf 125355600674856) (lf 92919001325701) (lf 92919001325701)) (lf 11879686285) (lf 1695823) (lf 17114783959)) (node (node (lf 10268876947) (lf 15772418144) (lf 10268876947) (lf 10268876947)) (lf 103915996881045) (lf 1108007568553951430) (lf 17249050873)) (node (lf 14698111123) (lf 12685058221) (lf 17181712592) (lf 3326269))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (lf 1384489) (lf 15503777927) (lf 69826572574823)) (node (node (lf 918828891648401540) (lf 15772057652) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449600047) (lf 13893165199) (lf 8389615707)) (node (node (lf 30238247673875) (lf 138553901154406) (lf 30238247673875) (lf 30238247673875)) (lf 9076653869361651925158) (lf 68725987057755) (lf 3326217)) (node (lf 122058542629014) (lf 1432213954964701230) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 4764917767) (lf 12080930868) (lf 4764917767) (lf 4764917767)) (lf 8560081976655523119240) (lf 127557309071496) (lf 62129856946257)) (node (node (lf 44533509529617) (lf 139650191573046) (lf 44533509529617) (lf 44533509529617)) (lf 62125695672361) (lf 14027448465) (lf 68727664902236)) (node (lf 118209782161559) (lf 12416622745) (lf 12913288357382577635406) (lf 3293467)) (node (lf 1351717) (lf 17114325175) (lf 128108608413863) (lf 3178845))) (node (node (node (lf 22541666164743) (lf 1925155) (lf 22541666164743) (lf 22541666164743)) (lf 1925293) (lf 1679437) (lf 2056439)) (node (node (lf 3025491222364862709779) (lf 16912449603) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 3959873587) (lf 14161584277) (lf 69827176415294)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 17114587343) (lf 3162411)) (node (lf 125906229502117) (lf 1597507) (lf 136904835899561) (lf 3342701))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (lf 8412526037914533249156) (lf 1614019) (lf 893035)) (node (node (lf 9739988966106397196292) (lf 16644333688) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1925307) (lf 7315497029) (lf 2056403)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 12550856883) (lf 1605780) (lf 9445881521099733975230)) (node (lf 101165338640532) (lf 16845856923) (lf 53332689952801) (lf 3326251))) (node (node (node (lf 1409359877) (lf 126453501706256) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 56630687948871) (lf 68726792233005)) (node (node (lf 11342585993) (lf 136350717116456) (lf 11342585993) (lf 11342585993)) (lf 15906349229) (lf 7449731143) (lf 2039929)) (node (node (lf 10268876933) (lf 126459138850916) (lf 10268876933) (lf 10268876933)) (lf 846777897163456660) (lf 9076798001593970114710) (lf 3187075)) (node (lf 103364428988556) (lf 2072765) (lf 8634112179769926238370) (lf 3309887))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (lf 26391030841380) (lf 14027382981) (lf 69826438291535)) (node (node (lf 9731956871) (lf 12214362166) (lf 9731956871) (lf 9731956871)) (lf 12819226791) (lf 1712209) (lf 17114833147)) (node (node (lf 47832446984211) (lf 16644923512) (lf 47832446984211) (lf 47832446984211)) (lf 12416639157) (lf 1567320846489067596) (lf 3211535)) (node (lf 158331889188880) (lf 12819292335) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 11208302727) (lf 1335363) (lf 11208302727) (lf 11208302727)) (lf 368675) (lf 12175328519692063703106) (lf 62129789829168)) (node (node (lf 2951695242168969035784) (lf 15301640259) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 97318524493969) (lf 15101206673) (lf 1153060609606910140)) (node (lf 14429642887) (lf 16711622825) (lf 140202833862871) (lf 3178789)) (node (lf 55528088969221) (lf 17248542897) (lf 8781695141208057757862) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 1613893) (lf 1941739)) (node (node (lf 9731907719) (lf 17046986878) (lf 9731907719) (lf 9731907719)) (lf 4094042157) (lf 14027432133) (lf 1728691)) (node (node (lf 14161240211) (lf 14362214486) (lf 14161240211) (lf 14161240211)) (lf 29140480991253) (lf 47834326425623) (lf 141304359002361)) (node (lf 1269787) (lf 68723570810925) (lf 53332622835744) (lf 3260721))) (node (node (node (lf 2483134469) (lf 136349106503696) (lf 2483134469) (lf 2483134469)) (lf 100617059360903) (lf 12027664488512300269574) (lf 139104127590605)) (node (node (lf 1207006484530044932) (lf 12080144436) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 4228259887) (lf 4058707078566841466894) (lf 140754200477928)) (node (node (lf 10268876933) (lf 136354743648356) (lf 10268876933) (lf 10268876933)) (lf 34088551858214) (lf 8255152219) (lf 3260675)) (node (lf 12617678988) (lf 16980091053) (lf 59380406698052) (lf 3195205))) (node (node (node (lf 1006706695) (lf 10201464856) (lf 1006706695) (lf 1006706695)) (lf 97318121824421) (lf 15638077637) (lf 110621361574202983892762670)) (node (node (lf 11745222791) (lf 125356540198966) (lf 11745222791) (lf 11745222791)) (lf 16040452239) (lf 62128917192781) (lf 17114816699)) (node (node (lf 10268893331) (lf 17047576702) (lf 10268893331) (lf 10268893331)) (lf 12416639145) (lf 53332690001999) (lf 3326229)) (node (lf 319523) (lf 17114325167) (lf 56631493189671) (lf 3293521))) (node (node (node (lf 13355835527) (lf 15033172003) (lf 13355835527) (lf 13355835527)) (lf 483375) (lf 1925325) (lf 1007715)) (node (node (lf 936845489248256140) (lf 1925187) (lf 936845489248256140) (lf 936845489248256140)) (lf 11879686289) (lf 12470404365078690807826) (lf 2089087)) (node (lf 1253401) (lf 1531963) (lf 17114603743) (lf 3326245)) (node (lf 88255274378863047984037892) (lf 17248493745) (lf 136904835916005) (lf 3228003)))) (node (node (node (node (lf 1597573) (lf 92368640737296) (lf 1597573) (lf 1597573)) (lf 56628540203047) (lf 1876165) (lf 1941613)) (node (node (lf 84122371432581) (lf 13087604776) (lf 84122371432581) (lf 84122371432581)) (lf 7315365933) (lf 13758931085) (lf 16712130775)) (node (node (lf 29138736029701) (lf 125359358771296) (lf 29138736029701) (lf 29138736029701)) (lf 29140413874196) (lf 47834259308566) (lf 17249067257)) (node (lf 1269907) (lf 1548475) (lf 17181712606) (lf 3244349))) (node (node (node (lf 9463472261) (lf 10939990040) (lf 9463472261) (lf 9463472261)) (lf 6715398561535624495238) (lf 13893165191) (lf 1067481769849749676)) (node (node (lf 11610988677) (lf 125356405981236) (lf 11610988677) (lf 11610988677)) (lf 3154436111) (lf 14027448463) (lf 140754200363192)) (node (node (lf 1482901) (lf 15772467302) (lf 1482901) (lf 1482901)) (lf 101717107859607) (lf 16846151899) (lf 3178761)) (node (lf 14966546575) (lf 1432179320012849198) (lf 59380406452260) (lf 3211591))) (node (node (node (lf 1543626759) (lf 11274616867) (lf 1543626759) (lf 1543626759)) (lf 128104984289445) (lf 1044949476048404616) (lf 1144045712696983726)) (node (node (lf 1187857) (lf 12214730806) (lf 1187857) (lf 1187857)) (lf 62125695688745) (lf 12396644407632502292496) (lf 68727732019261)) (node (node (lf 12282175639) (lf 138555109113976) (lf 12282175639) (lf 12282175639)) (lf 136901614297257) (lf 69825364418639) (lf 3326231)) (node (lf 1368227) (lf 17114325179) (lf 56631426072614) (lf 3277139))) (node (node (node (lf 7305658333200028598407) (lf 15435874339) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 10994736881380318609442) (lf 1794243) (lf 811059)) (node (node (lf 1543675923) (lf 1597552) (lf 1543675923) (lf 1543675923)) (lf 3691421747) (lf 14698602707) (lf 69826438225983)) (node (lf 18143619751945) (lf 4228341811) (lf 140202699579599) (lf 3260711)) (node (lf 99517145063557) (lf 140750240579760) (lf 136904835915945) (lf 3195245)))) (node (node (node (node (lf 1335443) (lf 13087408144) (lf 1335443) (lf 1335443)) (lf 88859811084653856798556166) (lf 13758931077) (lf 68727060930637)) (node (node (lf 10268778629) (lf 126455112319016) (lf 10268778629) (lf 10268778629)) (lf 15906250925) (lf 5436465223) (lf 17114783927)) (node (node (lf 99516071190675) (lf 15033303136) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 999917328870719638) (lf 17249050849)) (node (lf 10403094669) (lf 1548469) (lf 1859683) (lf 3162431))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (lf 26940786663461) (lf 127008023109831) (lf 62129856897103)) (node (node (lf 1171471) (lf 12080513076) (lf 1171471) (lf 1171471)) (lf 4058562945784431820814) (lf 16040845519) (lf 8389615675)) (node (node (lf 47830433718291) (lf 139653412798566) (lf 47830433718291) (lf 47830433718291)) (lf 9076653869361651925142) (lf 68725987057741) (lf 3178765)) (node (lf 122058542629006) (lf 1432213954964668462) (lf 1062977070778040516) (lf 3162443))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 8560118005452542083208) (lf 647245) (lf 62129856946225)) (node (node (lf 2951623176328392572936) (lf 14362001475) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 62125695639569) (lf 123709085573265) (lf 68727664902204)) (node (lf 12282159251) (lf 16711622837) (lf 123710025195735) (lf 3326235)) (node (lf 29140078370853) (lf 17114325167) (lf 131407143526599) (lf 3277149))) (node (node (node (lf 13745036271621) (lf 1335403) (lf 13745036271621) (lf 13745036271621)) (lf 1433763) (lf 5436448837) (lf 2023651)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 3691405331) (lf 1720516) (lf 69826371108926)) (node (lf 17593863929864) (lf 12685107379) (lf 9371954918371161194702) (lf 3195179)) (node (lf 125905692565637) (lf 565315) (lf 15638241449) (lf 3162479))))) (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 8412526040113556504708) (lf 1630403) (lf 909419)) (node (node (lf 9740061023700435124228) (lf 16912449571) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1053944579064430754) (lf 7315628109) (lf 2056371)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 12282388627) (lf 1761367) (lf 9445881521099197104318)) (node (lf 828746454143238280) (lf 9224227824150620029082) (lf 53332555735073) (lf 3178801))) (node (node (node (lf 2483101701) (lf 9664552976) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 47834057990151) (lf 110016382146554406048989228)) (node (node (lf 11342651529) (lf 138549740404776) (lf 11342651529) (lf 11342651529)) (lf 15906218125) (lf 5302181903) (lf 141303956300009)) (node (node (lf 12147957909) (lf 15301697636) (lf 12147957909) (lf 12147957909)) (lf 1499191) (lf 1794139) (lf 3195139)) (node (lf 10335977612) (lf 12685058221) (lf 1876069) (lf 3326271))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (lf 22542538801160) (lf 13356277897) (lf 69826438291503)) (node (node (lf 113809185431687) (lf 13087719478) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 62128917192783) (lf 16980599003)) (node (node (lf 47832446984199) (lf 16912449643) (lf 47832446984199) (lf 47832446984199)) (lf 101717107974313) (lf 1826911) (lf 3293455)) (node (lf 158336117121040) (lf 1564855) (lf 1892455) (lf 3342667))) (node (node (node (lf 13355786375) (lf 1597603) (lf 13355786375) (lf 13355786375)) (lf 483373) (lf 1695949) (lf 508967238280806448)) (node (node (lf 97316511015053) (lf 15302418532) (lf 97316511015053) (lf 97316511015053)) (lf 11879702673) (lf 1728595) (lf 140754468946108)) (node (lf 14429905047) (lf 16711622809) (lf 15101321431) (lf 3195173)) (node (lf 55528894341157) (lf 12685090993) (lf 9076843046387410583718) (lf 3342687)))) (node (node (node (node (lf 1106053) (lf 83572547584016) (lf 1106053) (lf 1106053)) (lf 30239321546759) (lf 1459208065340948484) (lf 1958123)) (node (node (lf 92919001325703) (lf 98967321215016) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 15906513101) (lf 1126035161941164210)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 52232641372183) (lf 141304359002337)) (node (lf 155035032051730) (lf 1423171021246464044) (lf 53332488618016) (lf 3309873))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 12027736546106338197510) (lf 139104127590573)) (node (node (lf 9731940485) (lf 13087703092) (lf 9731940485) (lf 9731940485)) (lf 3288719375) (lf 14027448519) (lf 1153058410315186360)) (node (node (lf 12147957909) (lf 138553766936676) (lf 12147957909) (lf 12147957909)) (lf 34088551858198) (lf 6376087635) (lf 3293443)) (node (lf 10403111055) (lf 1564735) (lf 59380406698020) (lf 3227973))) (node (node (node (lf 1543577607) (lf 136349643374616) (lf 1543577607) (lf 1543577607)) (lf 101716168335525) (lf 15637979273) (lf 140203773452495)) (node (node (lf 13892706439) (lf 126456051843126) (lf 13892706439) (lf 13892706439)) (lf 8781505959783715618958) (lf 53331750395921) (lf 9372081034554964132026)) (node (node (lf 100615582834835) (lf 16643981424) (lf 100615582834835) (lf 100615582834835)) (lf 12416639129) (lf 69825498701911) (lf 3211543)) (node (lf 417827) (lf 2089151) (lf 61029808136231) (lf 3342673))) (node (node (node (lf 11208417415) (lf 15033720928) (lf 11208417415) (lf 11208417415)) (lf 876591) (lf 1695939) (lf 1007699)) (node (node (lf 936845489248256136) (lf 1597547) (lf 936845489248256136) (lf 936845489248256136)) (lf 11879653521) (lf 1761491) (lf 69827243663455)) (node (lf 18143619768341) (lf 4228358203) (lf 140202699612375) (lf 3162407)) (node (lf 99517413531813) (lf 104466222612656) (lf 15638257893) (lf 3309923)))) (node (node (node (node (lf 1204359) (lf 98965710602256) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 1613957) (lf 68727060930661)) (node (node (lf 92918464454789) (lf 117659019165736) (lf 92918464454789) (lf 92918464454789)) (lf 11879686309) (lf 15906480269) (lf 16712130743)) (node (node (lf 1243006692703223812) (lf 126458870415456) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 32988905898004) (lf 51682885550102) (lf 17249067233)) (node (lf 1532059) (lf 16980091067) (lf 140752589668560) (lf 3277117))) (node (node (node (lf 10000343173) (lf 92369177608216) (lf 10000343173) (lf 10000343173)) (lf 8486285992611741450374) (lf 15503909063) (lf 1135037413930401964)) (node (node (lf 13758472325) (lf 126455917625396) (lf 13758472325) (lf 13758472325)) (lf 7449468967) (lf 14966972615) (lf 2056315)) (node (node (lf 12147925125) (lf 15435956326) (lf 12147925125) (lf 12147925125)) (lf 105015642841239) (lf 14967070875) (lf 3227913)) (node (lf 14966513807) (lf 11732696719070832541742) (lf 130307766132933) (lf 3227975))) (node (node (node (lf 2617368583) (lf 11275624488) (lf 2617368583) (lf 2617368583)) (lf 6789194545579406164104) (lf 127556637982856) (lf 1076488969238724782)) (node (node (lf 26940249612301) (lf 136351656640566) (lf 26940249612301) (lf 26940249612301)) (lf 62125695688721) (lf 12396716465226540220432) (lf 68727731888189)) (node (node (lf 14429659287) (lf 139654620758136) (lf 14429659287) (lf 14429659287)) (lf 136901614297241) (lf 12913153249393756520526) (lf 3244315)) (node (lf 1466531) (lf 12819292335) (lf 60480052314150) (lf 3293523))) (node (node (node (lf 1122313) (lf 15436374118) (lf 1122313) (lf 1122313)) (lf 1417379) (lf 1925339) (lf 679987)) (node (node (lf 5570207763) (lf 16643981379) (lf 5570207763) (lf 5570207763)) (lf 3959857203) (lf 14430134419) (lf 69827176546398)) (node (lf 17593863946260) (lf 4228341787) (lf 14967038159) (lf 3309863)) (node (lf 125906229469349) (lf 140750240546992) (lf 15638257833) (lf 3260781)))) (node (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 88859811120685952352403462) (lf 125907840311429) (lf 68727060930605)) (node (node (lf 11342520453) (lf 11275165736) (lf 11342520453) (lf 11342520453)) (lf 12684992677) (lf 6376005711) (lf 16577781975)) (node (node (lf 10268876947) (lf 136354475212896) (lf 10268876947) (lf 10268876947)) (lf 846777897163571348) (lf 1108007568553951382) (lf 17249018081)) (node (lf 12684845205) (lf 16980091061) (lf 6913040483) (lf 3211583))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 22542605918217) (lf 127007486173319) (lf 62129856897071)) (node (node (lf 1216014781417381894) (lf 136351522422836) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 11879702695) (lf 14966972559) (lf 8523833435)) (node (node (lf 30238247673863) (lf 917611) (lf 30238247673863) (lf 30238247673863)) (lf 9076626847213796245654) (lf 1567305453124927564) (lf 3195149)) (node (lf 122058542596238) (lf 12819325111) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 2582715319200744800263) (lf 12215148598) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 8560118009301034123400) (lf 745549) (lf 62129856716849)) (node (node (lf 2951695233922430500872) (lf 14362894422) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 11215841098488869093392) (lf 15101206733) (lf 68727664771132)) (node (lf 14429642899) (lf 136901614280873) (lf 140202833862875) (lf 3178785)) (node (lf 55528357437477) (lf 12819341489) (lf 127008828350631) (lf 3293533))) (node (node (node (lf 22541129293829) (lf 1925283) (lf 22541129293829) (lf 22541129293829)) (lf 1532079) (lf 6241787981) (lf 2023635)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 12282405043) (lf 1720468) (lf 140204578824383)) (node (lf 101715094462613) (lf 16845873339) (lf 1843297) (lf 3244331)) (node (lf 125906229436549) (lf 581699) (lf 16712016041) (lf 3211631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1442361c60b0d85 0xd024adc4250a9a 0xcf219cc3390d02 0x1ae437d434185fe) (w 0xa7c15081a492bb 0xf0c1e6828692bf 0x258633786fa8787 0x166a4b1c5f708a9)) (q (w 0x125405d49658e2e 0x25a61ad831e92cf 0x15d428d496b873a 0x19d4198496d8d36) (w 0x82c196496f8baa 0x7b413a83b312e3 0x1c9439587650efe 0x25ce00687230e52))) (q (q (w 0x25d6340868b0bc5 0xcba4bbc63b0df1 0x158423c49798ce2 0x19dc289497b8ad6) (w 0x114090802092fb 0x13fa4bfc4fd09fe 0x260e37189818d0a 0x1b8a4c2c2f5065d)) (q (w 0x1a6c28f49878d8a 0x54c010498982ae 0x19fc291498b829a 0x105c280451d8a3a) (w 0x1dd24c7c137131b 0x1c7c49047759006 0xf2c14349918e36 0x167c2e849938782)))) (q (q (q (w 0x265e1b18188932b 0x266636287110dcd 0x266e38a871b12b1 0x1efa4cec3670d69) (w 0xd8c452499f9016 0x200c3fb49a186ce 0x268e38b85948fef 0x1c3435649a58ada)) (q (w 0x25543888956934f 0xf6c19c49a99336 0x26b62ff86b49357 0x1a744d7c3db0679) (w 0x21142fc884e9363 0x26d62fe85bc9367 0x26de1a783631121 0x26dc41d834d106d))) (q (q (w 0x26e621b85e6936f 0x213a4ddc4370a41 0x26f64d0883706ca 0x14444dfc66f0ded) (w 0xd6c1ac88369383 0x271620884fc9387 0x148a4e3c6c50dc9 0x148e34d85790872)) (q (w 0x7bc0fb8929050d 0x10e428e49c983a6 0x5263a781489397 0xcb23a7c2e9050d) (w 0x141215ac2b9056a 0xbd418a49cd8822 0x274630a86e8939f 0x274e34886951225))))) (q (q (q (q (w 0x1a5c35949d58d62 0xd8c44749d78bfe 0x4bc45e49d986b6 0x1e0c3f287c493b7) (w 0x1ac24eec27508ca 0xc0c18f49df8d2a 0x48c01049e18246 0x129c25589c093c7)) (q (w 0x12ae2ff86b2894f 0xc924e0c4390041 0xe7c37349e583de 0x9d4399878493cf) (w 0x27a609481828f0b 0xcf24f5c4ef09fd 0x89c19c49ed8d3a 0xc1c19e49ef878e))) (q (q (w 0x27ce33a85b093e3 0x26224fac6c9050d 0x201c3a849898af2 0x1d5639987548ea3) (w 0x23e644288f90041 0x14124fbc4390a41 0x27ee20889f98242 0x27f609a83ab063d)) (q (w 0xa1a4ffc2210671 0x1a3428143d387a6 0x7dc20a83231403 0x270620389c09407) (w 0x28160e981d504b9 0x1bea503c6150dd5 0x1b1c29c4a098d7e 0x1e0e3c182749417)))) (q (q (q (w 0x1662506c6910d61 0x18ec37e4a0f8ada 0x17dc115825e9423 0x13e40cd85389427) (w 0x13e64b085128337 0x55c43588df1315 0x217c351833e9317 0x278a50ac1d503ae)) (q (w 0x185c37049e3826e 0x286617a8312942f 0x8420881330a09 0x25fc27884f308f2) (w 0x13c44e684789437 0x287e0518182943b 0x1b7a510c4ef0a3d 0x78c1884a238d72))) (q (q (w 0x289e092818a944b 0x12dc514c5370af9 0x1702515c1bf0372 0x4d450e4a2d882a) (w 0x19c436f4a1d92fe 0x28760ea8a1c945f 0x75420384331435 0x1442518c84b00e6)) (q (w 0x267c3ff4a338a9e 0x28de3248a3588ca 0x1ca251cc2f50659 0x28ee006877f100e) (w 0x16f42e082a30c6d 0xa741518260947b 0x78c1224a3f8c6e 0x290e29e85889483)))))) (q (q (q (q (q (w 0x19aa522c6870e15 0xbd41884a478c2e 0x292e40387c09493 0x1b72526c66d0b5d) (w 0xbfc1904a4f8712 0x294e0cc853894a3 0xa1a52ac62d0b79 0x16c21ccc399075a)) (q (w 0x1ccc39843ad83c6 0x1cce181810e8e63 0xc7c1e8829f050d 0x295e17f83410642) (w 0x5aa52cc3050d1d 0x1adc37d4a5b820a 0xc141434a5d875e 0x29860a1833294bf))) (q (q (w 0x145a531c6cd050d 0xbd41984a658286 0x29a62a78a6494cf 0x264a535c61f0db9) (w 0x29b61fc83f70742 0x32537c4d30b19 0xfc2394c72b0e52 0x6ea395c2c5057e)) (q (w 0xe2436f4a71832e 0x29d6041817a94e7 0xcf253bc4850db5 0x29e60ea822f14be) (w 0xa1a53dc2ff0639 0x65c0d54a7d844a 0x2a0617783ee94ff 0x9d251dca3b04e9)))) (q (q (q (w 0x19d4196477f8efe 0x2a1633685ac9507 0xa1a3e0c7c108c9 0x1c2a1d3c3a70726) (w 0x1a1c1914a878a8e 0x1b2c2b98a529513 0x2a3614f831e9517 0xd02085c10b0611)) (q (w 0x18bc2df4a8f8696 0x2a4e33886fa9523 0x1c8e39287230019 0xfba392c1950375) (w 0xe241f74a95878e 0x145254cc2d1152f 0xf243814a9b8286 0x2a7e09c8516953b))) (q (q (w 0x2a1a531c61314c5 0x151c2c54a878d6e 0x2a8e09f817a9543 0xe1a552c1e1048d) (w 0x1b143814aa7860a 0x2aae1a888c89553 0x176c556c6930d59 0x2ac608a817c955f)) (q (w 0x2aba559c11109fd 0x50c1984ab58e36 0x101c2198a1c956f 0xd2c3594a1d80e6) (w 0xd7c359434b846a 0xcc255cc5db0d26 0x50c55dc5150cee 0x2afe21085c0957b))))) (q (q (q (q (w 0x2ae41a582811439 0x176c03981d50d26 0x28761ed870a8697 0x1cc0ea840712fd) (w 0x29a446c497f89de 0x101c50d4ab99222 0x242c50dc07303aa 0xebc09c8a2a9583)) (q (w 0x6a2561c32d0662 0x12ec5614ac5832a 0x15fc17a8a691582 0x824518897f0dda) (w 0x42c3474ac18846 0x12dc0e081970d9e 0xebc50d84710976 0x145c4ae84e70272))) (q (q (w 0x234c464854f1466 0x1bb44bf8ab91582 0x177c0ea86930846 0x42e1a58ab51462) (w 0xc4a0e0ca2f0625 0x1c5446d45df85e6 0x2af4489497f8216 0x8242118a1b087a)) (q (w 0x25fc38a894d1462 0x153c2c4410b8216 0x28be2118a9e92ff 0x176c34983510d65) (w 0x1084282410b8216 0x225c2a788a89463 0x13cc183868e953f 0x2ae62748a32956b)))) (q (q (q (w 0x484560c195021d 0x2b1e27983071587 0x296e0de8a5b037d 0x10cc1a588bb1435) (w 0x176c34986ad0216 0xd2e04a80ea8217 0x6a2564c4f309fd 0xd9c3594acb8332)) (q (w 0x42e08585db0d26 0x1a3a566c6170db5 0x1b721c1c3850706 0x14521c2c61f071a) (w 0x267c3f14acf8272 0x156e2ad899f88ca 0x34a1a5c0af0695 0x29c0c54ad1858e))) (q (q (w 0x248a56ac36915a7 0x2b5e557810b0e3e 0x116a56cc40d0a09 0x246c50d4adb8072) (w 0x42c5578ad70e26 0x13bc28047138866 0xd5c0aa833c9437 0x2b5e33a85ae955f)) (q (w 0x19cc2e84add862a 0xe9a570c51515bf 0x2b8e1fb83f305ce 0xfcc1fc82ed0785) (w 0x1a1c14b831c95cb 0x3ba573c29d0dca 0x18ec37b4ae98192 0x2bb6328828695d7))))))) (q (q (q (q (q (q (w 0xfcc161829905e1 0x13dc2904aef87ee 0xe9a578c6a302c2 0xa1a579c39f1292) (w 0x1c1257ac3950742 0x167c2e94af78ada 0x1eb640587ac95f3 0xc9257dc5f90d65)) (q (w 0x12e432c4afd83b6 0x2c0633985d495ff 0x178a4f1c40713c5 0x8442eb4b038b46) (w 0x2c1e10485d2960b 0x2be2584c0650311 0x18ec2e94b0b8c76 0x62c01c8320961b))) (q (q (w 0xf1457a4b0f8256 0x1742588c3f707f2 0x4bc1904b138cda 0x2c5e26f859a962b) (w 0x25ea58cc6b90ded 0x289a4bdc8af1176 0x185c36e4b1b813a 0x18e421185ea963b)) (q (w 0x2c8609c833e963f 0x2c8e0c480370309 0x1aca592c03b0a09 0xfda593c6930bda) (w 0xe9c4c98b29857e 0xbb44c94b2b8736 0xb3a596c3f307f2 0x264c1738b2f8192)))) (q (q (q (w 0x2cb41cd83a71656 0x82421185e69657 0x2cce117833a9663 0x1b9a580cb010a29) (w 0xefc1434b358e3a 0x2ce60cb8386966f 0x2cee34e83c90675 0x2cf601b80390649)) (q (w 0x252259fc1970351 0x1c744f34b418dca 0x2d1603385e69687 0x2c625a3c12f0a01) (w 0x1a642f34b498c76 0x2d3634f85ea9697 0x1b6a398c7310019 0x2ca419d4b4f8d72))) (q (q (w 0xb744184b29878a 0x3140774b5192a6 0xf4e1ec83d296a7 0xcfa5aac1ff0641) (w 0xb1617f8341058a 0x1162599c6a11665 0x2a341904b578876 0x8241d78338951b)) (q (w 0x2d6e33f84fe96b3 0x2bf25aec63b0cc9 0xb1c0df4afd8712 0xce25afc3d70672) (w 0xfc0d64b61857e 0x2d962cf85d496c7 0x2d9e30a86b70dd1 0x2132162c2c514ad))))) (q (q (q (q (w 0xd0252bc80f05ba 0x130a1a0c3c90d3a 0x105410144c38196 0x25425b4c3210a02) (w 0x3a25b5c82f05ba 0x208a5b6c06500d6 0x2aa25b7c92b05ba 0x1c0a5b8c3990586)) (q (w 0x2d841fb4b738d0e 0xf1c19c4b61878a 0x2dde0aa818496eb 0x1be25bcc5b70dc5) (w 0x292c3d74b7b8d72 0x5544d84a4b88ca 0x1a0c2e14b7d85fe 0xa1c1ea870496ff))) (q (q (w 0x19ec3844b8194c6 0xa8410147078e0e 0x1044b34709807e 0x2b460358ad092cf) (w 0xc22384c1d30e11 0x184c367430983ae 0x110e20384428d9f 0x195232bc60f0cad)) (q (w 0x102c2d246558c1e 0x8d60ea82348b4b 0x8da11cc1d50471 0x183c32c423783aa) (w 0x18d630686348cb3 0x80a31bc60d0c6d 0x74c100420383a6 0x8160e982048403)))) (q (q (q (w 0x2a3a103c1d3040d 0x1a543594a8f8d2e 0xd061a283409707 0x2bfa5bec34916f9) (w 0x49c4b54aff8c1e 0x18ae302862a824f 0x189a314c6050c51 0x73410c46278c0a)) (q (w 0x87e0e6821e8433 0x87210dc1cd0435 0x1004276421d839a 0x10b61ff842c89db) (w 0x10ba215c3ff0855 0x72c0f5442f87fe 0x192e303864a83d7 0x1932207c3fd081d))) (q (q (w 0x181c324464d8c0e 0x168630485a08c93 0x27ba0f6c1cb03d9 0x594291496b82c6) (w 0x27be0498a128a47 0x275a509c697155d 0xea457349d786aa 0x29e63508a788753)) (q (w 0x129a51fc60d147d 0xfac5b844a78aaa 0x25ce0e58972955f 0x32397c72f0019) (w 0x1cb400647278e4e 0x1cb63bd8274801b 0x9d23bdc77d04e9 0x1ef423242758f02)))))) (q (q (q (q (q (w 0x1e063df84648efb 0x11923dec7c308c9 0x1f1c23247bf8f8a 0x1f0e3eb84ec88cb) (w 0x13b23e2c7d309d9 0x1f6427647c78faa 0x13b63e884ec8fa7 0x16823e8c7ed0b41)) (q (w 0x1fac2d047d58fe2 0x1f663f785a08faf 0x1b0a2d0c7e90b41 0x20243ce46c3901a) (w 0x1d0e40487428f3b 0x1eca3b7c8090edd 0x20243fe47b39012 0x1cb6404872c8fd3))) (q (q (w 0x13b23bec8090ef9 0x20242d044ed9012 0x1cfe405873e8b43 0x1fd23b3c80b0ecd) (w 0x202c39347eb9016 0x1dee405877a8e4f 0x1f5a3c0c80b0f01 0x201c39b47d79016)) (q (w 0x1d2e403874a8e6f 0x1dca3b4c8070ed1 0x201c3d74773900e 0x1ede40387b68f5f) (w 0x1f423e2c8070f89 0x200c3c647d1900e 0x36401800c8f1b 0x1ef213ac80304e9)))) (q (q (q (w 0x1f9439c47bd9006 0x1d063f287408e73 0x1d6a3a3c7e50e8d 0x1f943b1475b8fca) (w 0x1ee63f287b88ec7 0x1f7a3e6c7e50f99 0x1f9439747df8fca 0x1efe3f287be8e5f)) (q (w 0x1e9a3e1c7e50f85 0x1ea43b647a78f52 0x1d763d4875c8edb 0x1cea3bcc7a90ef1) (w 0x1ea43a6473b8f52 0x1e6e3d4879a8e9b 0x823c8c7a90f21 0x11bc01047a991e2))) (q (q (w 0x1026204802088df 0x82202c4050041 0x23bc01047e590c6 0xfee1fd80208fdb) (w 0x82203c4070041 0x11a4010440b8816 0x11d623a802088d3 0x823f7c8950041)) (q (w 0x23f401047f191ce 0x1ff648080208feb 0x82401c8f50041 0x231c010480791be) (w 0x202e47580209013 0x82406c83f0041 0x22bc010483f91c6 0x8640e802090c7))))) (q (q (q (q (w 0x11e200fc01f08f1 0x5423c481d90ce 0x6e00d8478802b 0x1ea223cc87f1039) (w 0x7642d247a990fe 0x1f960e487e48b4b 0xfea3f6c87d0fd9 0x76420543fb90ca)) (q (w 0x20761a6896a8817 0x1f623eac1d10fa9 0x7442d047d983a2 0x1f5e0e887d68b43) (w 0x1fba3e8c1d10fa1 0x21cc3f847ef90ae 0x1fd644487f48fe3 0x200a3fec88d0ff9))) (q (q (w 0x21ac40348039106 0x202642f8808900f 0x2032405c8771015 0x21bc41f480d906a) (w 0x218e42d8862907f 0xce2010c8130041 0xf7c557481394f2 0x22560f18adc90cf)) (q (w 0xc42457c1e30b69 0x1022463c1e313e6 0x13fc28284f3082e 0xbe417b8a3a91bf) (w 0xc5c18981e111c7 0x6c00f88f891cf 0x179a475c945002a 0x23c611488ef8d42)))) (q (q (q (w 0x18d447ac2a50dcd 0x1414249868511fb 0x81a480c98309fe 0x17dc4f7825d052e) (w 0xf4c4f6496b8456 0x22f431d88b693df 0x29e60fa832093e7 0x101247ec8fd0dc5)) (q (w 0x8a42f14aaf89e6 0xb74041824a95bb 0x219c1e683f695cf 0xbb459b43cd8732) (w 0x219e1fc83f305ce 0xb9c59bc3c507ed 0x3c25b8c8670732 0x10342814b8589c2))) (q (q (w 0xf361e683f2970f 0x2c745c4c6711449 0x2e36179832e9717 0x1b6a5c7c0430639) (w 0xc925c8c5af0cda 0x13342c74b93826a 0x1b9c14e89f4972b 0x84c51d49f58dd6)) (q (w 0x1b143824b97841a 0x10c15182029733 0x1b9c343831d063e 0x8241224b9b8dd6) (w 0xa1a5cfc1db173b 0x1ca25d0c2ed05ce 0x8442e94ba38276 0x28225d2c59f0c76)))))))) (q (q (q (q (q (q (q (w 0x13342324a098a96 0x1afc37b4ba7898e 0x1ba25d5cba71753 0x2cc19186350d0e) (w 0x2eb60d687090162 0x2ea25d7c6190cc5 0x84457c4ba98a96 0x27464e8866a9763)) (q (w 0x2ece36483011671 0x2ed60bd832b0491 0x2ede30286070cc9 0x2ee60e681cb0489) (w 0x1b1c2b884f514a5 0x13dc0af810e9777 0x2efe04688f8977b 0x22144a28ba11059))) (q (q (w 0x52c00687529783 0x2f0e06288088ea7 0x18aa5e2c4370bd5 0xcba5e3c7bf0ff2) (w 0x2f2e09d8bc985fa 0x11925e6c3c70679 0x1a6c5cc4bcf8952 0xee413683bc97a3)) (q (w 0xf1c1e788da8773 0x2f4e33b832e877b 0x2f425eac0770495 0x2f463888579079e) (w 0x13bc5ebc13509fd 0x1df43ed854297b3 0x17525eec52917b7 0x4dc1fd4bdf8422)))) (q (q (q (w 0xf3c3834be18246 0x2f9636286e697c7 0x23aa4b6c43112d9 0x17425f3c5770ae2) (w 0x2fae2cf8be98c76 0x198c5b3cb670ded 0x2fbe338832c97db 0x1ff25f8c20f0661)) (q (w 0x2fce4a680150036 0x2fd6057809901e1 0x2d4a5fbc7111731 0xf3c1fa4b53811a) (w 0x1e9c36083b497f3 0x2ff626d80f097f7 0x2ffe0578099002a 0x300606280b101d1))) (q (q (w 0x2a52601c3450679 0x181c3314c05868a 0x16bc4384c078c0a 0x2e8a604c1cb03a2) (w 0x59c5104ba3827e 0x30362bc8a209817 0x272a607c63b0cc5 0x185c2d649cb82ca)) (q (w 0x100c47288fb1823 0x1b744a34c1387fa 0x2c7260ac6050c16 0x1e4c1c74c178d72) (w 0x306e1b9872d1833 0xfe41f783c90e41 0x307e3be8c18983b 0xdbc1dd82750f45))))) (q (q (q (q (w 0x1b6c3058c1a9843 0x182c36d4c1b8dc2 0x27de0b289f69847 0x1b7a612c2fb0cf1) (w 0x1a3427f4c278d7a 0x6b438483231853 0x30ae11d8135073a 0x30b65fa8b5311f1)) (q (w 0x174a617c3cf0e15 0x23e2618c63f041a 0x1be2619c15f02ca 0x5f261ac2ad0562) (w 0x2041234c378222 0xaac5f78c349873 0x1cb43c34bef855a 0xc42da4c3b85c2))) (q (q (w 0x1f263be87c8987b 0x10dc28d4c3f89ae 0xa3c3144c418d3e 0x103c39887b09887) (w 0xc7a622c3fd0062 0x462623c2ff068a 0x2e62624c7230e92 0x1a8c6054c4b87b6)) (q (w 0x313e34d8a20989b 0xcca628c6090b5d 0xcb2629c2ad0556 0x18146114c55855a) (w 0x7340e582469847 0x316614686e098af 0x188423e8a850db5 0x31762d4867898b7)))) (q (q (q (w 0x175262fc69f1441 0x167c2d74c6180b6 0x128c25485d098c7 0x319e3d8840e98cb) (w 0x3182634c39f188d 0x2b406e4c6180b2 0x31b601885b098d7 0x310a637c47d081d)) (q (w 0x167c2d64c718902 0x30f60f28c3c98e7 0x31d61a2839f14f5 0x135e230845f09ad) (w 0x31de24184870b69 0xd0a63cc3b50df1 0x1eb42074c7b82ce 0xc8c34386e698fb))) (q (q (w 0x1e143fd4c7f873e 0x1bda621c6051886 0x254a640c60b0c0e 0x1782641c9510e22) (w 0x15e43854c85886e 0x322630a86e2990f 0x15442c684a10ded 0x31463028c509917)) (q (w 0x3236311828d0db9 0x1b72369c6d318b9 0xbfc6014c8f950a 0x324602384049807) (w 0x2a8a649c22f0685 0xbc1234aa380f6 0x7c00d87f0992b 0xa3c62c4c97802a)))))) (q (q (q (q (q (w 0x794040824a98b3 0x326e27789ba9933 0x2bca64ec23f0661 0x2572579c39f1112) (w 0x4d42814c9f8a8e 0xebc37d4ca189de 0x32460e98c909947 0x329630286090b59)) (q (w 0x101a653c6c10df1 0x1fe43134ca9803e 0x6c40346278f7e 0x32ae485801f002a) (w 0x1c2a656c135188d 0x2a345b44caf8d06 0x2da64c783030246 0x1a8c21c81690a41))) (q (q (w 0x32ce27785249963 0x1ba265ac209048d 0x2f9c28e4cb78d92 0x1a1427e4be79866) (w 0x32ee2cf85b09973 0x1b6a656c39d1959 0x13bc6204cbd8902 0x32fe31c86f69883)) (q (w 0x1efa0b4c169046d 0x1f02660c5510a96 0x2fca661c5510a96 0x19925f9c94d003e) (w 0xb2c1d34cc58c9a 0x2b8e5968b2b15c6 0xc72267c4cf0b1d 0x1482595c1d703a6)))) (q (q (q (w 0xc92663c1650882 0x2b8c4154cc9873a 0x10e46544ae39282 0x6c4014ca98862) (w 0x16b2665c941003e 0x4d4191447d88fa 0x333e35d86da999b 0x334621885770a35)) (q (w 0x8d2669c08d08b1 0x33562f385e10592 0x14022d2c6110b49 0x2e3c18f4cd78246) (w 0x33661088244971f 0x16bc57c823d0cc9 0x337627b840899b7 0x6b266fc1650ff9))) (q (q (w 0x18ec66d4ce18166 0x12cc32c4cdb8b3e 0x3196632858c99c7 0xcc2672c05d0859) (w 0x1cbc5d18ce7842e 0x1742674c7830efe 0x319663284a1093a 0x33ae1fe84030b59)) (q (w 0x3b2676c389191d 0x23aa01ac0ef006a 0x88419d4cef891a 0x33ce2b7851a99e3) (w 0x174a67ac15f0fe1 0x1c4c2f14cf78c72 0x105410147138bc2 0x33ee26c859899f3))))) (q (q (q (q (w 0x185c3324cfd8ad6 0x340604887ee99ff 0x340e04e812b0315 0xf361e4869d0799) (w 0x2d1a2dbc5b711f9 0x2c3c01d8d058d1a 0x341e30b8c8e961f 0x28325a2c0651689)) (q (w 0x1940c34a0d8e2a 0xf32685c33f1a13 0x1c4455443cd8e22 0x343e06481b89a1b) (w 0x195a688c71b0d61 0x19aa2ecc4b90bb2 0x2442044d1389a6 0x345e269858e9a2b))) (q (q (w 0x22468cc1530311 0x11c2dd82029a37 0x614031818a9a3b 0x33e620b8cf89a3f) (w 0x80a690c4c508a9 0xfba691c321151a 0x25d419d4d2585da 0x1abe34986ae9a4f)) (q (w 0x178a694c617169d 0x602085c5e10216 0x16f2695c125012a 0x1fba696c5ed0b46) (w 0x1412697c15d02c6 0x2dcc59d4d3199f2 0x8da5b9c22f0ca2 0x2e845364d3380de)))) (q (q (q (w 0xe944cc4d35872a 0x34e60a185129a6f 0xfc269dc6410ded 0x129c2564d3d853a) (w 0x34fe2cf8c10894f 0x13f26a0c5f30d65 0x13bc27e4d43881a 0x34d669a8b2c9a8b)) (q (w 0xfcc38382c315e9 0x2e626a3ca6d079e 0x2e841f74d498d22 0x353638a87049a97) (w 0xc826a7c41509f9 0x13143344d519a62 0x35560988b549aa7 0x162a6abc1b3034d))) (q (q (w 0xcb26acc53b0a92 0x2a6a6adc1cd039e 0x23ea6aec40107fe 0x1c5c38e88ff0d72) (w 0x1c7c2ca4d5f8b2a 0x13f402284fe9ac3 0xc7c1818c909ac7 0x357446e4d65864a)) (q (w 0x35a607f83fa9acf 0x100c20082f50cf1 0x35b654d883c9ad7 0x35be38382cd037d) (w 0x19e26b4c12d1ad1 0x357e20184011abe 0x4cc6b8c4170a09 0x35d61d286e69ae7))))))) (q (q (q (q (q (q (w 0x35de07f813307f5 0x2b3a6bcc61719d5 0x17826bdc40107fe 0x35f634c864f0866) (w 0x28ca6bfc5b111c9 0x30926c0c40107fe 0x13bc4c4437386e6 0x360e34f8c849313)) (q (w 0xffc28a4d858b46 0x9342f14d878802 0x362e25a81be9b13 0xc940ed81ff1afd) (w 0x100c1fe83fb073a 0x6126c6c35b1ad2 0xd6c6c68105820a 0x35ec0c24d8d9ad2))) (q (q (w 0x55c5914d7b9ad2 0x4141fd8d7b11ba 0x2740c141059ad2 0x1a7c2904d7b87f6) (w 0x100c1fe83ac9b1f 0x364e20a85009b23 0x224c4568d9111ca 0xd8c6c68d6909de)) (q (w 0xa8c1004d95820a 0x366620a85049b2f 0x4e46bd810d1b25 0xffc6c8851511ca) (w 0x36344568d690802 0xd8c4498d9511ba 0xe943754105820a 0x35ee1b181849ad3)))) (q (q (q (w 0x62a6c6c0a7030d 0x1a7c4dd4d95813a 0x100c1ff8bde9377 0x17042f788e89b37) (w 0x224c46284191b36 0xc0c44983fb1856 0xc9419183590d16 0xff42d84d9d873e)) (q (w 0x367e47281db0806 0x1a7c21b85ef19a9 0x23746cd88e90b46 0x367c50188931aba) (w 0x41441e839f1b3a 0x33e42804d9d918a 0x7dc1fd810d19f3 0x76c6bf81ff03f6))) (q (q (w 0x23ca086c40307fa 0xe741914d7f9826 0x35fc6c9868d1b3f 0x1c1a086cd9d021a) (w 0x2f840864d9d8ada 0x1adc3748d7e821b 0x23941fe85ad0c2a 0x368620084030cf2)) (q (w 0xbd46d083a51afd 0x43608688ad118a 0x18bc36283a30dc9 0x100435b86789aff) (w 0x1da40f64da18806 0x36962778d929b47 0x4346ae88dd1aee 0x4164628105107a))))) (q (q (q (q (w 0x1712086c5a31459 0x13bc6b34d77882a 0x2b3c0c14d6789fe 0x12aa567c40107fe) (w 0x12dc2904da786d2 0xd9c0c24da98a3e 0x36b634a851e9b57 0x2ab26a4c70d1a91)) (q (w 0x36044704daf8be6 0x36ce5d083f49b63 0x36d61b3871f0d69 0x2372556c5ed1559) (w 0x13bc28d4db78ace 0x146c038851e9b73 0x36f624986349b77 0x36fe34a84ef1b75))) (q (q (w 0x16b21afc35f1705 0x5942924dc18daa 0x370e31882008a4b 0x371620083ff0a21) (w 0x371e26285470b21 0x100c1ff8be911e5 0x37260a1832e97d3 0x60a6e5c4150b79)) (q (w 0x2b3c41e4dcd8272 0x357441e81291aba 0x2446b64acf918a 0x41420083ff159e) (w 0x13bc4e24acf918a 0x373e0e18a6e9adb 0x14dc2bb8d6d0035 0x237408289cb11da)))) (q (q (q (w 0x4a427f4105959e 0x23726e8c4ef159f 0x10546e9cd5d1a8a 0x375e2bb89ca9bab) (w 0x1a3a6eccbd91159 0x2440c14ddb85e6 0x377e38e85949bbb 0x20f26f0c5671395)) (q (w 0x54c0c14de38252 0x379e6c388dc9bcb 0x36626f4c4df0b25 0xa9c31b4deb825e) (w 0x37be2798d929bdb 0x23146f58dd51079 0x13642b585929be3 0x237c208801b1be7))) (q (q (w 0x23b443284f10a0a 0x15745054df589fe 0x23fc5f588e89417 0x6c2b1896d1882) (w 0x35e446e88fb1416 0x374c20884fb1aba 0x37d40978be1107a 0x231408288ed07fe)) (q (w 0x282e4798df111ca 0x357c2a385111b6d 0x231417a840107fe 0x1c1a505ca0b115a) (w 0x101a5f0c4b10966 0x36843744d5f9b76 0x368617a8a190712 0x123c27e86850dc5)))))) (q (q (q (q (q (w 0x10dc2f44db7891a 0xffc2e84dd38d3e 0x47c1fd4df18806 0x37d62fa86b287f7) (w 0xfea6f8c63b1be1 0x17fc1af43fb825a 0x37de05980f086bf 0x35123a5c74b0f29)) (q (w 0x37544624795882a 0x4446d08dd89bab 0x357446e8ceb0c2a 0x239447988c51826) (w 0x359c4624ceb9baa 0x35e447948c599d6 0x359e21d85e099d7 0x23926bcc8c51bc5))) (q (q (w 0x35e4282841519d6 0x4a40d44ceb91f6 0x21940dd83dd0732 0x231441e810511da) (w 0x4e451988ff19d6 0xffc28885471b0e 0x4162008a0b11c2 0x23744628dd11079)) (q (w 0x13d428f4105820a 0x17046cb85bc918b 0x4a40c24a0b8d12 0x35e6114825c99d7) (w 0x6226cbc11f1bdd 0x342a6d0c1590122 0xf6c1a14d0b82b2 0x4e40ad8de69bab)))) (q (q (q (w 0x378e35183429bb3 0xcf26f3c70d0d61 0x8a419f4def8d1a 0x37ee1a781049bf3) (w 0x6140c4809107f5 0x4bc63443fb9bf6 0x271e69e89c698d3 0xfee0828dd907f5)) (q (w 0x87a69ec5650e01 0xa841004dd98ee6 0x37f634e8a1c9bf7 0xc7a6eac69d1ba9) (w 0x7dc5284dff868e 0x29146ea4a51868e 0x17542e882090c72 0x17dc04f825c948b))) (q (q (w 0x380e04c84529c03 0x3372702c97d0661 0x1a7c28e851f0882 0x381e161865899bb) (w 0x38260fb83010639 0xcea3a7c2e30e9d 0x14a42324e0b8d42 0x1a7c64d4e0d890e)) (q (w 0x29663508a589937 0x383e1d883b313b9 0x862708c0470401 0x384e2e885d5056e) (w 0x130a70ac5a311e1 0x4d419044c389b6 0xa1c1cc8cb69c2f 0x6c00f880c996f))))) (q (q (q (q (w 0x6a70cc84b002a 0xcba70dc4d909be 0x332a70ec14312fa 0xc22665c941002a) (w 0x383218cc1010632 0xc4c36e802f0e62 0xce270fc3110dbe 0x2b441a78e2182aa)) (q (w 0x238e47183129c47 0x13d634d84f519e5 0x3852679c6310b85 0x2ce43a74e158be2) (w 0x3896345868307ea 0x1da40a38bf103d9 0x389e3c1877f0e5e 0x1b82298c5310d85))) (q (q (w 0x130432b46c38526 0x1b0c1884e29859a 0x1a1c59446c3871a 0xcc402e85149653) (w 0x12742174e2b828e 0x38be18187e49c5b 0x145a718c5790e0d 0xf146784e338846)) (q (w 0x2a3e1e38a8e99e3 0x38d60e881cd1619 0x38de43886171811 0x2204586cb0d10e9) (w 0x38e60e881cd0bde 0x31ba53cc13714f1 0xbfc4fe4a4b9496 0x33dc43a49fd868e)))) (q (q (q (w 0x38ee16e8bb899ef 0x29e271ec6171721 0x38fe1a38a7985fe 0x390638585470a25) (w 0x602581c22f1605 0x26fc2894e43825e 0x5a60b4833a937f 0xc82722c08302f9)) (q (w 0x7341984e478d1a 0x32b442e8e49839e 0x6c00f87e49c97 0xebc6ad47e5802a) (w 0x73c0e68ab69c9b 0x2172727c833156f 0x264a728ccad156e 0x7241fc83f30752))) (q (q (w 0xfd21d4c39f10f6 0xd6442a8bb905a2 0x21746ad83af073e 0x1a245164e53995a) (w 0x1c4472983a89cab 0xb2471c85e68753 0xd6432c88551856 0x394e34f83a91116)) (q (w 0x215228cc6890a32 0x394c2d183591856 0xc0418c84fe9ca7 0x146472985dd0d1e) (w 0x32b434f8c5f0aee 0x21741ad8e4e8633 0x151c37b4519995a 0x222c18c8c5f0d6e))))))))) (q (q (q (q (q (q (q (q (w 0xea431c851910d2 0x17762d18c848633 0x392c09c83191b09 0x14646158e3910d2) (w 0xea4445835910aa 0x7440e68881161a 0x1f1a18cc3a91116 0x2ecc3a743a98f7a)) (q (w 0xe7c43d81c907de 0x2c3616883ee8a33 0x317e42a8bb39772 0xe7c6ad83af0a32) (w 0xc66656885d0632 0x1c1a28ccbb910a9 0x38dc4434c858a8e 0x1a1428f4d858632))) (q (q (w 0x38e638a89de9c6f 0x21ec2b885770fc9 0x392e2a38aea8fcb 0x393e35c854f15d5) (w 0x394e35c854f0ded 0x313a72bc6990e09 0x2cf47174c4f8af2 0x8ac11283a7063a)) (q (w 0x21ec0e4825904c2 0xba431b4b3d86b2 0x16fc2e08b3d0826 0x22046c285a303ee) (w 0x338a59ec3190bee 0x204407781bf0af2 0x2ee471d83af05a2 0x1bc5a2806b1ab6)))) (q (q (q (w 0x179c2f08cd50592 0x22046c285a30bde 0x10dc656885d0d3e 0x61259ecb3d10aa) (w 0x50c419835b025e 0x73c0e683310272 0x2cf44348cad10ba 0x2da62798b68967b)) (q (w 0xe4e1ac83931c11 0x39346c2c39d07dd 0x1d3c1ac8cad10ba 0xe4e43d81c90726) (w 0x3a407784910fc9 0x20c40880c9037e 0x2ee462b82d100ee 0x39245d98139074e))) (q (q (w 0x3944434887b0392 0xe4c42a8cad10ba 0x1dc09c8e428923 0x32b442e8e4918ae) (w 0x12423f2c39310aa 0x21743f288331c9a 0x38d41704491995a 0x1eec3d387910776)) (q (w 0x175404184a5085a 0x356c5dc8c570ba6 0x9940e88009039a 0x20cc728827104d6) (w 0x32b442e849106b6 0x2cf443a839310aa 0x10b463e87b485c3 0x174c2ea8621094a))))) (q (q (q (q (w 0x140e68c090b62 0x221c0e881cb0012 0xb844388e510632 0x192a004cb3d10ea) (w 0x9ac35c86bb146a 0x185c310887910c2 0x129418c88871812 0x21c40e885d50ba6)) (q (w 0x73459e887505c2 0x19e42738b468633 0x20cc2d8840d0632 0x73c17088710012) (w 0x364a004c1d10396 0x5bc28b42e189ce 0x21c456c85b08633 0x4440e8867905c2))) (q (q (w 0x21640e581cf062a 0x1c5435642e18012 0x198c44043938d22 0x18e42118455098a) (w 0x5c420a8e410a2a 0xd3442a824700ee 0x2adc42e869d0792 0x356a248c1cb039a)) (q (w 0x1d2442e879d0776 0x192e4198117069e 0xc4436a8c090922 0x2c00281cf062a) (w 0x2164138826b0396 0x222c33786b70012 0x612248c2e10d72 0x2b4c28c47e58272)))) (q (q (q (w 0x21741e483ef05a2 0x73441987e50662 0xc5408886b91116 0x73c0e583110712) (w 0x1466170800910b2 0x174c43a8e1518bd 0x145472084230c72 0xf2434e81d1039a)) (q (w 0x21543a783ee8fcb 0x5c44f68c57060a 0x21741e487e50272 0x1b546048519156e) (w 0x73c18a83110712 0x21640e5887b0392 0x222c33786b70012 0x124428cc2e10d72))) (q (q (w 0x2c002864a8923 0x3902325c27104d6 0x91c0b885ef19ee 0x1a741e4834d10aa) (w 0x30243258ab710ba 0x146418a83110daa 0x19bc35c888b0922 0x73c0e682e10d6e)) (q (w 0x2442c81d10396 0xb8624785bc839b 0xcea248c1431c09 0xd543594519860a) (w 0xe24503464b8d2e 0x125c15386348fcb 0x72c0e783149023 0x140a419c00910b2)))))) (q (q (q (q (q (w 0x44456c48558d0a 0x21c61b183f290c3 0x2ba243ac0770305 0x1a1456742e585ca) (w 0xe443a5811690f3 0x9c4132800b000a 0x1afc33c4005839a 0x2e0e881cf09d2)) (q (w 0xc420e8c47f0a85 0x72c0e78833000a 0x6fa002c00910b2 0x36cc4b3474b82c6) (w 0x1a1415383c70a06 0x1b9c375819710ba 0xe940d681a9156e 0x21ec0e488330222))) (q (q (w 0x734443871d000a 0x1e741da89608393 0xe440b787930a26 0x20cc55b83110b16) (w 0x73c0e4886d0a9e 0x9c413582650396 0x140048859039a 0x5bc1da84f890bb)) (q (w 0x1e743ef81d10b1a 0x9941c887930f32 0x153c0e6827104d6 0x12743378a3284cb) (w 0x994188426b9916 0x73c419800b156e 0x1400488590396 0x1a84581400590ba)))) (q (q (q (w 0x140e4886c8013 0x2e1828b38800b 0x221c0028d371115 0xf246864005839a) (w 0x2c7c4df41c98d3a 0xcec09c868b0a2e 0x72e2a786a10672 0x62a0e6c3671a21)) (q (w 0x27aa0e7c3630136 0x21a441982658222 0x4444e74005800a 0xfee1fd883c84e3) (w 0x1f4227cc4030fb1 0x100c3ea479d8806 0x168620185a08fa3 0x37b23eac4030fad))) (q (q (w 0x198463847d7892e 0x20ce6ae83fa8fb3 0x35fa41ec4ef1b59 0x1a446f348598e22) (w 0x42e349810a90bb 0x3832434c6911a99 0x745b4486d8c0a 0x2206007896a90f7)) (q (w 0x2b8a443c605178d 0x1a845b9488b9106 0x281e38e8b7092d7 0x354251ac1d91c49) (w 0x19f42f44a8d951a 0x24c44045e58bca 0xf661ec896a8bd3 0x28d2440c47f18b5))))) (q (q (q (q (w 0x24c47c496b8c22 0x78c4e74a35914a 0x2b8e0f78c74956f 0x279a1d6c59f0759) (w 0x6b2581c1351302 0x2cf63758b1f9022 0xdbc07a8c611475 0x91418a8311055a)) (q (w 0x84417a8a390662 0xa341884a3b800a 0x84417a8a3b048a 0x28ec01283149477) (w 0x91c193810505ea 0x181c0f1859f0422 0x1ebc2074a3b9762 0x19e25a3c7c10f5f))) (q (q (w 0x7a418a4b698fa2 0x84c03d824696e3 0x2ece108833096e7 0x38125dcc4930dd5) (w 0x13942cd4bc78422 0x13ac09e85149813 0x8541b78ce898af 0x316e0028331065e)) (q (w 0xcb2625c69d1895 0x174a62fc36f06e2 0x2a0e15882ad1506 0x232c48b8bb11131) (w 0x31c60a181789763 0x31f636287111cad 0x3112645c929192d 0x140be817b01ea)))) (q (q (q (w 0x33de09e8512992f 0x1df4391854909d2 0x3536002840f0f56 0x15663c087e30ab1) (w 0xcc23f1c9e309fd 0x19324f1c14505fa 0x4740c24d51856e 0x7d4664415182a2)) (q (w 0x390a6adc35b025e 0x185c6314d5d86b6 0x36b6328870a9aff 0x2c726d9c1530301) (w 0x3322526c617149a 0x1012664c35b025e 0x1a3418185011a3e 0x356c1ad812f063e))) (q (q (w 0x33261ce8cc903a6 0x1a642f5860f15d9 0x5400f802095db 0xce26adc8290036) (w 0x16226f3c3c7069a 0x19a26f6c52b0a5e 0x34ea704c2ab056e 0xf3c57b4d3b8cde)) (q (w 0x383629787c695ef 0x14726ffc2ff1bfd 0x3372712c06300ce 0x74008856702be) (w 0x121430d89dc8023 0x337600285b10b5e 0x1bda701c4171c05 0x1be2717c6bf0aa6))))))) (q (q (q (q (q (q (w 0x1eec2174e3592f2 0x154c2aa89dc9c77 0x1a242814e43800a 0x163423f858a9c93) (w 0x239e00288e69c9b 0x1c8a5cbc005172d 0x140064723800a 0x1c9e0028726801b)) (q (w 0x1ca2398c0050e61 0x143974729800a 0x1e0e00287828e5f 0x1dfa3c2c0050f09) (w 0x14396477f800a 0x1dee002877a8e5b 0x306a13ac00504e9 0x143a94c1b800a))) (q (q (w 0x277600289dc8ea7 0x311261dc0051875 0x146244c45800a 0x310e0028c429893) (w 0x2e8a610c0051841 0x146744ba3800a 0x383e0028e0e99d3 0x387a471c00511c5)) (q (w 0x147134e1f800a 0x1acc34988ce800b 0x191449b464b8c96 0x49447c4e278c82) (w 0x1ddc10e4e518236 0x1ef43ee4e578e5e 0x43448347dd83a2 0x17bc2ee410d920a)))) (q (q (q (w 0x24140f188968bbb 0x1cd639187349cb3 0x1cbc3b54e5b810e 0x1dcc10c4e5d83da) (w 0x153c37e4e5f8efe 0x5400d883e9cc3 0x1192731c91b003e 0x19d42e94e658e62)) (q (w 0x28e2734c3311ccf 0x147a735c2150766 0x13de27b86a302c2 0x2772736c1e30629) (w 0x1b8435e86bb0c42 0xa940d64e6f8dbe 0x75453e42a7854e 0x1df43ed853e94fb))) (q (q (w 0xc4c0178e5c9ce3 0xa741fa4e5d8622 0x127c3314e73854a 0x52273ac6410dee) (w 0xd1c53d41498e4e 0x15342a487c09cef 0x27bc1108a5e9cf3 0xd245aa49ef8672)) (q (w 0x1a846fc4a5f8256 0x105c09685049bf3 0x1a0c34583869cf7 0x25de35c8976870f) (w 0x17aa6e4c2f51b91 0x184c3724e7d8452 0xe2c4ee4e7f8c1a 0x18342f78dca9d03))))) (q (q (q (q (w 0x153c4ae4e838c22 0xebc1e7894d1d0b 0x3a2609c8c9a9d0f 0x1ea2745c2f5065e) (w 0x3a2c4694e8d8242 0xebc7438cab078e 0x11dc23684731cc6 0xf941ef8e7f1292)) (q (w 0x212c09c8cea9d0f 0x234c17a8dc9065e 0xc22745c3af078e 0x147a184c2850022) (w 0xf2419b894d193e 0x1a7c277868f0612 0x11b43098e8b1956 0xebc308847708e6))) (q (q (w 0x25241f08e870616 0xc261f283df1cfe 0x31bc15b872d0f55 0x16d433586650052) (w 0xe341c58a410496 0xcde0f186171716 0x1a8456e4c9f9682 0xc7c6b28d0495bb)) (q (w 0x3622682c12f1a3e 0x956308860f04aa 0x324412a8d1d1acd 0x1a0434683030a02) (w 0x183c13d8325063e 0x183c6b342558c22 0x4d412a43038c22 0xc2445d83e107be)))) (q (q (q (w 0x1f043db842e8613 0x149622085249923 0x347617a82110659 0x1ea26b2ce7f1291) (w 0x24a26b3c14f02b2 0x25dc4a04d898b7e 0x25341848935075e 0x18343098b41079e)) (q (w 0x372a184c3df07ca 0x33fa1efc6110c1a 0x8441244b418c76 0x84419d88d29d0f) (w 0x10542e14e8b8412 0x914748c1db1d1f 0x2284749c6110c1a 0x3f40b187a89d2b))) (q (q (w 0xce413d8201188e 0x824450821111a6 0x1f263e484d49d2f 0x38bc2a785550902) (w 0x18ec5ae89bf0cd2 0x69274cc8ed0c06 0x253434e870b0366 0x4e430786131d32)) (q (w 0xfc0b3890b0672 0xce406a8e970086 0x824450821111a6 0x184430684150b86) (w 0xc241688e951282 0x24a4140827b05e2 0x2bea06ac3ed07d6 0xe241f941b38d2a)))))) (q (q (q (q (q (w 0x1ec2164e959446 0xd3c12485d71c32 0x27743db88d3041a 0x131c2a58cc31c1e) (w 0x1bdc30e861f06de 0x2d745118e530cd2 0x11b431d86b912ee 0x23b4301847708e6)) (q (w 0x18443068e8e9d2f 0x336666c88d29d37 0x183c30987030d3a 0x3a7e1d28e7e9d3b) (w 0x19a42c08e971d29 0x3a5635c863b0dee 0x1bdc6e3cdc70cd1 0x3a5e4a486b91282))) (q (q (w 0x252474b8e951cc5 0x3a744a6863b1d3e 0x11b41688e9b03b6 0x2504184847708e6) (w 0x35606a88a11252 0x299a74ac61f13b9 0x3a760a18e978422 0x1c0a750c5f90d69)) (q (w 0x2c52751c7150d22 0x78c45d8b1586b6 0x212c168824503b6 0x242c46982110922) (w 0x1a0434d869d0a8e 0xc2445087030e0e 0x3a9606a86130c1e 0x76c0f1831d1175)))) (q (q (q (w 0x1a744698211048a 0x8442484ea78d02 0x58c11b833a9d53 0x234c1a082ff1d57) (w 0xa040978e191d52 0x3a9c38585470b8e 0xb4423b846d08e6 0xfac0f188bb064a)) (q (w 0x185c4508c6303b6 0x183c18487111292 0xfb44a080d50c26 0xbfc0b44ead9d4a) (w 0x108c22c41698682 0x84412485d500ee 0x3ab4655816911a6 0x19ac0f184c51176))) (q (q (w 0x18042cf828118c6 0x252430b85a70b8e 0x11cc75389410e22 0xfac1f6847708da) (w 0x183c1848ea31d4a 0xb4445080d50c26 0xd060898c4482d3 0x3a2e35182ff1d15)) (q (w 0x2fac33484231a41 0x1dc4a086010c76 0x78c1d6840d0496 0x171c1688c2b1176) (w 0x5a44a688a10b4e 0x2902300c0d50d4a 0x234c45d8d218422 0x354168835106ba))))) (q (q (q (q (w 0x34cc19e4ea39142 0x59c19c4d338676 0x914104821111a6 0x35418482d103c6) (w 0x11cc23b8cab1142 0x18044a28ea308da 0x84474588d29d4b 0x3a2c58589409d17)) (q (w 0x11b423984771956 0x3a2c75288ba9d17 0x253406a88a10612 0x18044a28ea302d2) (w 0x318c30b89408c03 0x3aac601494581aa 0x1bd41994e8b85fe 0x3a965d289409d47))) (q (q (w 0x234c0b4894d01aa 0x19fc6b14ea79142 0x3aac1018e169d57 0x9ec75382ff1d16) (w 0x169c2e383090502 0x3a644a04e1781aa 0x253445082d10106 0x212a300c60102d2)) (q (w 0xce409c860102aa 0xb44122824b0412 0x228406a81e30612 0x78c66c8e171176) (w 0x3541688e171176 0x25146b246019142 0xf9c1f688a103c6 0x234a4a2c0d50c02)))) (q (q (q (w 0x251445d83451d4a 0x3540b4894d0c02 0x1c5c6ce40d59142 0x185c33584d31236) (w 0xe9437241698c1e 0x18340b489490e22 0xbbc6ad82d10c26 0x2504236847708e6)) (q (w 0x39fa0b4c30901aa 0xa044a48af30e22 0x25162fe83de8c03 0xe2c50c4cd99252) (w 0x39fe34d8c869c2f 0x364a745c60f0c26 0x336406a4e998222 0x134c334416982d2))) (q (q (w 0x3a9e38e8e631d4b 0x3a9c755ce9f1291 0x11cc1778d5b05a2 0x253431d846d08ee) (w 0x252406a894102d2 0x336630b8cd89ab7 0x25040b4894d16ba 0x3566ad82d101aa)) (q (w 0xcbc37a8d530b31 0x2a6c28b86770a8e 0x1a6438141698286 0xbbc0698a5a9aa7) (w 0xc242398281046a 0x1ac03781be9ab7 0x82470285471ab6 0x50c0b484230bca)))))))) (q (q (q (q (q (q (q (w 0x360c48582d111a6 0x24d46a9894d0c22 0x184c307830901aa 0x11cc23b8e191282) (w 0x3024178416988da 0x5a435085e30452 0x183c308828104f6 0x322a0b4c0d5126a)) (q (w 0x300c74188bb1482 0x108c45085170272 0x178c2f082090452 0x11cc23682d10d42) (w 0x354c4a6854f08ee 0x360c48586130612 0x35449a860f0c22 0x3ab621185e49d4f))) (q (q (w 0x50c70285170412 0x398c2a78ea711a6 0x18446c1890b02d2 0x11b423984771c32) (w 0x35449a8d53129a 0x5a6309860f0612 0xbc2753c54f0921 0x30ac45d4eaf8bee)) (q (w 0x22842f78c8b1482 0xb44758c20904a6 0x24d423b847308da 0x1cc471d4eb381aa) (w 0x9ec6048eae9c77 0x5a406a89350502 0x183c34f8bc49d5f 0x2f1606a89350c22)))) (q (q (q (w 0x322c3da8c990e4d 0x17dc2f7842f1142 0x26fc275805d094a 0x153c28985171c0a) (w 0x3acc5e2890b0286 0xb444698eaf1cc6 0x24d46a9894d11da 0x184c307830901aa)) (q (w 0x11b423984771c32 0xe2460b4eaf82d2 0xd1453d89491d67 0x29040ed88bb18ea) (w 0xcdc4a44eb5848a 0xf9c1a286e51176 0xb4475a82090396 0x354c4a6860d0c06))) (q (q (w 0x183c18480d5126a 0x28bc1a141cb8c26 0x28be35085eb0dcb 0x22844a081cb1915) (w 0x11cc23685f70bde 0x72e06a893508ee 0x2f1275bca411175 0xb440e58cab1d62)) (q (w 0x24d423b847308da 0x3ad464541cb81aa 0x94c45085ef1282 0x11cc23682d10412) (w 0x24d46a9894d08ee 0x184c307830901aa 0x246c224859a978b 0x18445e285eb0396))))) (q (q (q (q (w 0x183c06a89350d42 0x22ea0b4ceaf02d2 0x2e4c45d41cb94f6 0x11dc64581db03c6) (w 0x17aa53dc47308da 0x80c21d831d0d02 0x9ec09181370f52 0x17bc12a86110c1e)) (q (w 0xcdc374894884ab 0x184c16882551176 0x322c450860d0c06 0x11cc23684770bde) (w 0x17bc53d82450412 0x25041f683eb05a2 0x5a445080d5126a 0x95606a89350bee))) (q (q (w 0x1bd44a48cff1281 0x19dc48d832f0e3a 0x322c28b85150a9e 0x234c4a6814307be) (w 0x179435086990846 0x242c0b482d10bc6 0x183c30882551b06 0x11dc70c80d5126a)) (q (w 0x3ada1efc46d08e6 0xb446458203063a 0x11b4239847704f6 0x8240b483ed07d6) (w 0x1a8411a800f0d02 0xf7c14080d5126a 0x35449a8e831142 0x76c0f181ca863b)))) (q (q (q (w 0x8d47418c8b048a 0xf7c104831d0606 0xfac14082d11142 0x24d412a816907da) (w 0x11b4239847701aa 0xcc433b8a9a82d3 0x108c55e88d28397 0x178c2f082090452)) (q (w 0x183c3088d831216 0x38142a38d5a863b 0x234c0a182090456 0x38640b4831d0d42) (w 0x242c236847308ee 0x183c30882551b06 0x296a1efc0d5126a 0x10ec28b80d30a8e))) (q (q (w 0xa041ef85e50846 0x1a84469814305de 0x242c1848169063a 0x183c30882551b06) (w 0x11dc70c80d5126a 0x24a20b4c46d08e6 0x78c6c442559d06 0x183412583df83b6)) (q (w 0x38442de4a5b8c22 0x1844306827b0b7e 0x8241ef824494f7 0x2e4e741893487bf) (w 0x10c5694bc581aa 0xc2c13d825d040e 0x1ea26adc0a706c6 0x6e40c080ff024a)))))) (q (q (q (q (q (w 0x234c17a83310272 0x34c6ad82090452 0xd8c5e280a70bd2 0x5a4184828105de) (w 0xc2c23980d5126a 0x228430683de81a7 0x1dc0c543df8c22 0x2f141f68c9e978b)) (q (w 0x78c08883110712 0x234c64582f5156e 0xf7c2f186a114f6 0x250406988a114b6) (w 0x11b4307861305a2 0x1834301847708e6 0x5a406a89350c22 0xcdc6b240d38616))) (q (q (w 0x19e21efc8a10c06 0x1e7433c446d89d6 0x327e2f78928978b 0x2504168893507be) (w 0x34c06a83ed07ce 0x356e5208c9e87bf 0x4440c54d65926a 0x359403b823f139e)) (q (w 0x3540b480d307be 0x19e26b2c8a105a2 0x6340dd4d898de6 0x3a0e28980fb0a8e) (w 0x92c0f18c9f1269 0x359406a82d101a6 0x38844694c9f9142 0x5a418483df193e)))) (q (q (q (w 0x327e092818087bf 0x27c63d48d6713e1 0x359605784210091 0x22841ef82091ab5) (w 0x34c06a893505a2 0x356e0a2851287bf 0xf7a757c6991a19 0x35449a80d30bee)) (q (w 0x1a840aa8c0281a7 0x5a406a89350612 0x1ea2184c0d31176 0x6fa095c11d0256) (w 0x5340c243df80da 0xd6c6818407023a 0x22ea758c16910fe 0x22ea758ceb101a6))) (q (q (w 0x19c0b480d31aba 0x34226aeceb100e2 0x1784129823500de 0x1844140860f0bd6) (w 0xc246ae80d5126a 0x34c45d812f06b6 0x1a0409340d582d2 0x5a406988bb01aa)) (q (w 0x3560378b0881a7 0x183c30985471439 0x11407f8406824f 0x18443078adc808b) (w 0x94e549832c82d3 0xc260a18bd31535 0x39f250ec4ef1ac5 0x2b76308860f0d42))))) (q (q (q (q (w 0x1c2a584c3531c41 0x2f4e30786130aca 0x16ba2b6c56d0e15 0x34f2684c291052a) (w 0x34f630786130d36 0x6a26aec5810cd5 0x2e5a710c1ab007a 0x330a73ec2f705f2)) (q (w 0x1cd40424eb18e52 0x10a40a38b00810b 0x2c063b4877e8e6b 0x19e275ac7851009) (w 0x76c1884eb78a12 0x3aee31f89dc9d73 0x1ab275ecb831215 0xc0c11a4ebf8d2e))) (q (q (w 0x318a181c6930bc6 0x183c1814ec183c6 0x3b02181c6110502 0x29ec4948ec38c2e) (w 0x22ec4508303126a 0x3aac181c35d06ca 0x1b7253dcebf1282 0x29ec35a4eab8d72)) (q (w 0x1c6c727894894f7 0x42c49a8715129a 0x246c4a086110c1e 0x3af675e8a7b0e3e) (w 0x25244a083510605 0xc0e75e8a7b0e36 0x19aa53dc0331a99 0x1c6c74f4d4d974e)))) (q (q (q (w 0x3af62f983029d3f 0x22ea75fcdd11215 0x17fc4508c2b1d82 0x3af449a89410c2e) (w 0x3a7c4a485a70606 0x3af61ce83f89d3f 0xc0c74f85f91251 0x3a7e66086fa8607)) (q (w 0xe2c1f78783075e 0x4a42824ec58712 0x3b2635d89dc9d8f 0x3b2e30d861913b9) (w 0x183c309869d1539 0x4540898ce8953b 0x3b3e0ed85c29d9b 0x802768cba30efd))) (q (q (w 0x14ec2c44ed38086 0x3b5e1f481ac9dab 0x1ea23e9c7310fa5 0x2e5a76cc0f3018a) (w 0x8c089838b071a 0x80412383150622 0x23b4301827b03b6 0x399276dc8bb1142)) (q (w 0xbdc1884edd8226 0x154432286f69dbf 0x3b8e2b385929dc3 0x1ec0778ed90e61) (w 0x34c47680770102 0xc1c0ae8ac29db3 0x10a45b24ac389e6 0x151c2c942138426))))))) (q (q (q (q (q (q (w 0x1442773c4e51dcb 0x1ba2774c49d1a76 0x3bae30686130756 0x242c2eec69f0bb9) (w 0x184c38e86e29ddb 0x180c19b4eef8c1a 0x242a19bc9411142 0x32b44698ee31a72)) (q (w 0x39c429583371176 0x1b6c73a88ed0c06 0x19ac44084c50d72 0x246c77789490c2e) (w 0x39c269cc9411096 0x220469c8ef18a52 0x39d447686030cd6 0x252435c86170db6))) (q (q (w 0x34e64a0891b1dde 0x3bce3c18763038d 0x2c74301895d06de 0x246c77789490d72) (w 0x34e416d82d505ba 0x39c277ac9411142 0x234a77bc8ed0c06 0x19d445d832d195a)) (q (w 0x31dc60888af047a 0x198c37a8ef70906 0x185c36d85291cea 0x246c77789490d72) (w 0xdbc5bd4ef79282 0x3bdc440865f13ba 0xb5416d8ef50a52 0x2c7447686031a72)))) (q (q (q (w 0x1ae430b86db1cea 0x250448d8eef1292 0x8f46314d399142 0x34e412a4ef595f2) (w 0xfc76c4ef7926a 0x20a426a80f10f9e 0x76c12580770106 0x1874262849f1d36)) (q (w 0x18ec5ae8aeb0cd2 0x252435c80d31dee 0x22844a0891b1dde 0x3bde69c89291096) (w 0x3bb630785551dd9 0x2a325c9cb931251 0x30141a282ff0636 0x3bc45114a8d9176))) (q (q (w 0x175a77cc8ed0c06 0x1e7c1da8211085a 0x1e14721877b0f76 0x23b43018ef906de) (w 0x3be645081db16e6 0x3b6c469831b1809 0x19d412082111b26 0x242c2e885d709de)) (q (w 0x3a6c77c85550946 0x2bac4bb86630c3a 0x1ae40698b930c76 0x212c48d8eef1292) (w 0xb6c16a8d391252 0x2e4e4a088a11dee 0x1b6c69cc47f1de1 0x197c33086f71cea))))) (q (q (q (q (w 0x23b43018ef71726 0x246c77789490d72 0x20c26a4b939282 0x127c320866889ab) (w 0x250430b82549db7 0x1e4c19b838e9def 0x141219bc6030e5a 0x16d445d840d026a)) (q (w 0x228419b81df071a 0x3bdc36e836f04aa 0x2bac37b89350c86 0x3bbc4a486b912ba) (w 0x3bdc49a43379282 0x3be64a0863b1def 0x3bc647686031de1 0x1e7c1da84d51769))) (q (q (w 0x180c3c2877b0f9e 0x2ed60ed8e9a8f9f 0xdbc3e782b31d25 0x2dec3348ef11446) (w 0x187c30e89291df2 0x3b6c77789490c2e 0x212c48d8b93066e 0x19aa3e7c9411142)) (q (w 0x3b6c3e786db1a72 0x1ae44768603066e 0x250448d8eef1292 0x76c1888a8c866f) (w 0x383c1ba88d31d36 0x180c511852913ba 0xb6c16a80d311da 0x2dec30b89290c3a)))) (q (q (q (w 0x1ae419b865d0dee 0x228448d8eef1292 0xc2c1c747cf9282 0x1e4c1da832706d6) (w 0xe3e3bd872d0f3e 0x1f3c1c4836f07de 0xb6c16a80d30c06 0xcdc32e8b7b075e)) (q (w 0x250448d8eef1292 0x30da3e7c3031142 0x13bc2eb8d930482 0x128c776890b126a) (w 0x24a437b87cf0aaa 0x252435c86170cba 0x212c4a0891b1dde 0x1f3e4508b93066e))) (q (q (w 0x1ae436e836f071d 0x180c1818eef1292 0x34c4ae83af07de 0x1b741c482db05aa) (w 0x250477789490d72 0x20a43e78ee71142 0x2504450833705ba 0xacc12443379236)) (q (w 0x1dfc1078728871f 0x184c1d286e88f9f 0x24d2546c9490c1a 0x31344694b939882) (w 0x25045758ef6986f 0x383c61b4d398d72 0x23b43018ef916f6 0x151c4a0861d0c3e)))))) (q (q (q (q (q (w 0x153c48585510a96 0xebc1fa4c379a72 0x1c84069895d1a73 0xe242bf86ed0da2) (w 0xc0c35c8c370dba 0x198c31d8b929d27 0x151c2a785811216 0x1ae461b86db1d26)) (q (w 0xcde4a08337151a 0x2f4a2b6c3db0ad9 0x354c49a4b938d36 0x387470283af0422) (w 0x242c469814317a7 0x184c38b8d3d153a 0x253442588a10c1e 0x184c5e94c37866e))) (q (q (w 0x24d25e9c1430c1e 0x234a6a9c3330422 0x246a5e9c90b17a6 0x1c5c3834c37986e) (w 0x253430783af1d27 0x246c61b8547066e 0x1aec29486da9db7 0x1a640a18d529dcf)) (q (w 0x1c044858d5391a6 0x3b6c38b8d3d153a 0xcdc4a6860f0c26 0x22844258c370a8e) (w 0x1a6c5e947019236 0x183c3888d0d153a 0x22844258337129a 0x25f418a4bd3875e)))) (q (q (q (w 0x30de125817302ea 0x76c0f18e9b1251 0x32b445d8c371a7b 0x3a6e42588a1186f) (w 0x162c2c6853b174d 0xee43d38e9b1db7 0xcdc4768603064e 0x2f4c4a489410e02)) (q (w 0x844576893497a7 0x145c70284230412 0xa1443f827b0286 0x2f4c4694e9b8c22) (w 0x212c19b894d1d36 0x39fc4854bd39142 0x184c1d78bd31ddb 0x2f4e19b894d0c1e))) (q (q (w 0xdac1d283cf07e1 0x25243008711153a 0xc0c19b894d01a6 0x387461b88d28c03) (w 0x30de42588a117a6 0x3bc609e81410e61 0x3b6445d817b1562 0x2e9c4148bf5195a)) (q (w 0x163429d84c509a6 0x38744698c370b16 0x180406988ed0c06 0x212c45087011282) (w 0xf24643482997a6 0x30de1e78e8a97a7 0x25344148c879216 0xa4c3c14829866e))))) (q (q (q (q (w 0x2e9c2e9866b0576 0x1cbc398867505f6 0x1ec12289e30662 0x50c74382110102) (w 0x242c46989350a92 0x1c2c34d869d0d32 0x180c3078613075e 0x212c19b894d11da)) (q (w 0x151c4a087011142 0x1a746a94e8b9052 0x183c30983cf0e16 0x1a6c6174d538a8e) (w 0x3a2c6a98c2f9216 0x183c30988290a8e 0x22844258337129a 0x1ca421385169053))) (q (q (w 0xc4c0f0816f0226 0x163465688bb0622 0x1874330853b08ca 0xde41ba86dd0dbe) (w 0x1e7c3d087a70ef6 0x34344a48c210772 0x183c74d88d30d3a 0xcdc4a688ed0c06)) (q (w 0xb6c16a87011096 0xebc4a088a11052 0x183c30983af1dda 0x3a02213c337129a) (w 0x180c33186dd094a 0x2ed41884d0d91da 0x343430b86d91252 0x144c28b897d0cde)))) (q (q (q (w 0x14f429d82db05aa 0x228441486010b12 0x2a925dac7011282 0x1dc4394863d043e) (w 0x198c3bd877f13ba 0x5bc47386d90716 0x2ed409e814102e6 0x180c2c4853b0a7a)) (q (w 0x22ec16d82d511da 0x234c4148601195a 0x228442584271c3a 0x3b22552c9410e02) (w 0x19842c386db0d7a 0x180c55284cd098e 0xb6c16a870111da 0x250445088290c02))) (q (q (w 0x1b741c588ba954b 0x19844ee86bd195a 0x1634726853b098e 0x38744698aa50b16) (w 0x1c0442588ed0c06 0x109c30082db05aa 0x109e4a088a11052 0x198635e838b0db9)) (q (w 0x109c6434aa593ba 0x2772213c337129a 0x19c417d86df0a7a 0x24d40a182110662) (w 0x1c2c34e869911a6 0x15246a98c21075e 0x180c30786130a9a 0x30bc2a3894d11da)))))))))) (q (q (q (q (q (w 0xb6c21385470c02 0x2534380882905aa 0x183c30988a1066e 0x5a219bc9411096) (w 0x108c56e41698bee 0x3bbc48d4427926a 0x159c51046019292 0x2772380c6a302ce)) (q (w 0x184c2b64829851a 0x25342b6c69d0c1e 0xcdc0b489351692 0x2b764a086011236) (w 0x2bac49a85f70bc9 0x82419b89410c1e 0xcc62d4bb58cde 0x30442d78665051a))) (q (q (w 0x173c4948617163a 0x25345768935128a 0x19bc33984eb176a 0x144c4be82090846) (w 0x234c0a18e050a2e 0xa1443f827b15ba 0xcdc47686110c06 0x316e42589410c02)) (q (w 0x446dd8d630f51 0x24d434f856709de 0x242c48d86b915d6 0x2534300894118b6) (w 0x242c48d83af1726 0x17dc18e401198b6 0x4e46ed832e863b 0x184430984ef1442)))) (q (q (q (w 0x343634d8565190f 0x34344a64d5391a6 0x242c300891b12ba 0x4456e88d318b6) (w 0xcdc350831c8023 0x8246f346019096 0x19b44df85d30272 0x180449a8aeb0c76)) (q (w 0xcda56ec941066e 0x198a62dc84b063a 0x1de45d38669051e 0xacc02e8e5f0432) (w 0x1afc36085d30ba2 0x24d4575863b0cda 0x2b7448586a318b6 0xcdc11d88ed0c06))) (q (q (w 0x2b764a08011064e 0x16b42e8805d14f5 0x180c631859f15f2 0x1c4454e4a7b91da) (w 0xc7634f831c953b 0xc744854c5b926a 0x290c207431d926a 0x318c608803318de)) (q (w 0x251449486170b3e 0x24d41dc879f0f5a 0x444a0832702d2 0x1eb656e8337151a) (w 0x19bc189816f1c81 0x32b436e88bb0ce2 0x183c3098c1d0712 0x212c008857f01a6))))) (w 0xc0c34e8a8d0da2 0x290e1e48337069a 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(4,8781695141208258961583),(5,1126004373065261239),(6,1805979735667294212),(8,129202817597534),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(26,936845489248256133),(34,7342691439533838475398),(66,19948161548430509430849540),(105,1925297),(106,101166278189191),(130,1491011),(133,9187550532977523703905),(134,8560253110688288637014),(147,1148553160681775199),(149,1058445428503257222),(164,19949268380100378662846468),(168,968375087102369939),(180,129208119910569),(205,137453853434003),(217,136904567349432),(224,563000534983155732),(228,140204713033911),(229,3210048751038498021398),(230,139104933036185),(231,92919001415813),(232,1567320846287716433),(245,10773132750418941878276),(246,10773348923201055662084),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(265,463926292795170823),(268,10846928735012546469894),(269,10847144912193109426215),(270,10847144907794660253702),(271,10847144912193109417990),(282,819750800968704134),(283,1035923583082487942),(284,1035927981531652230),(297,572008833883758630),(298,15772475492),(306,1761301),(309,4685909891720273322016),(312,81917307691044),(314,1806001728584532012),(339,15906218132),(346,30239925592079),(354,609137228278080628430688403604),(368,8560320698774741164228),(370,936844941103079560),(385,2040043),(388,391851654649405465),(396,3468379737510098706453),(398,1058438828010422297),(411,15771959448),(412,855785096552431766),(416,2804215876716876439558),(421,936832844864536709),(431,136903627546793),(441,441397847553171511),(449,1108009767241474203),(450,563017031214342189),(451,1022421581635739802),(455,283753167957860360),(457,17114800360),(460,1139539361270186146),(467,1053946228801650850),(468,262470492332655769768214151186),(470,463926291520200745),(476,174830805049398),(478,12818825270),(481,1148546560659128482),(486,9408979016952806039714),(489,9408893424920318804130),(492,9445881510650212442287),(495,999908531435126919),(509,548888),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124804368744580),(519,178125984538628),(531,1058446529088241735),(533,1468229559387799623),(534,1468220762757849094),(535,1468229558850871302),(545,1035945575865442438),(562,15053020595190753755202),(564,923326993851793540),(566,549493036447842323),(567,932334193106534532),(570,986377388634980484),(572,119860593524899),(574,486444291670548557),(584,423386197419933721),(595,38387453479846891496267846),(597,136905707946153),(609,1071978770998018193),(615,436899746557460497),(618,831924723608170158328480210953),(619,1513271053555212304),(630,1751949738842415122),(634,140202431144134),(635,122060220588179),(636,222108194734179),(652,9076653871010986516646),(654,122060220711062),(657,17114521735),(658,9076838537839242788999),(664,15053110685878018891834),(684,311992929976338370547801489474),(685,311992929939422362203222278210),(694,140203504967863),(720,213861857525859),(722,15436906723),(731,77380587633867778822865093),(748,131407277514926),(750,130857387729111),(751,98410317651988),(754,1071984270166769830),(756,8523422683936004055175),(768,129208119910552),(787,2271899778577775274351287710793772),(788,13429788193594314162220),(789,13429788191944442740780),(794,130307430383788),(795,138554371571884),(804,13503521126143398363182),(805,9187523484987318648886),(806,13503584176538181550126),(810,139654017630382),(811,131407076245678),(812,139654017433774),(816,68726724976693),(855,1153058409375654072),(865,563000534513369133),(871,1144052860663316666),(873,37782953708079925550268453),(882,609126650398519927660924878935),(896,15101255863),(899,1153061708313116862),(900,125355601207437),(905,75264709141079201391853694),(913,1751936540138848260),(914,122058542596243),(915,1769950938648330244),(916,1787965337157812228),(917,1153024871049322663),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(921,7748447747163028619411),(922,463918594066268167),(923,3252489),(924,3318025),(925,3350793),(927,3219725),(928,3318029),(929,3186959),(931,3318031),(933,999903583162974343),(934,3350805),(935,1053944579265732770),(936,3252503),(937,25994340335139282386731012),(938,3350807),(941,3318043),(942,3350811),(945,3318049),(947,3219749),(948,3252517),(950,3350821),(951,3186983),(953,3252519),(954,3285287),(956,3350823),(957,1769972931565568044),(958,14352044320389790793794),(959,1783483730447679532),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(966,3285297),(968,3350833),(970,1876183),(973,3350845),(974,218259904036963),(979,3350847),(980,129202415255684),(982,1058446527947325503),(983,218258158952452),(985,3187015),(987,3252551),(988,3318087),(990,14794766178158820032578),(991,14942340130748496445506),(992,14610298737421724516418),(993,1824007332880343058),(994,1787978535861379090),(995,1801489334743490578),(996,262472305868950137102397882384),(998,3318097),(999,17613609726801645310645872814238875652),(1000,224307217989731),(1001,27204004155144888637243396),(1002,216060880781411),(1003,16913375373),(1004,1639378441399312433),(1006,307041169708493862060008505410),(1007,3318109),(1009,945865335302799494),(1010,140754467790909),(1012,3187055),(1013,3219821),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1018,1134987379439861884),(1019,3285357),(1022,1143994578694602878),(1025,80273342496880),(1027,963850593599782998),(1028,819735405523927094),(1029,1035908187637710950),(1030,684627416702812184),(1032,15906668685),(1033,70730683699002957085638806),(1038,12282306695),(1044,2150158270771006118243477641109550),(1049,5839020087),(1054,136904097587350),(1055,1008886589873487968),(1066,16845930644),(1068,140204712960173),(1070,140204713124024),(1072,565269),(1073,810728206269186100),(1075,77379886378340660549009553),(1076,1148555360644874430),(1078,15053034108739421585474),(1080,1153025970829336729),(1082,84122707066889),(1084,2056345),(1085,101167217836179),(1088,68726255394893),(1091,307042076661112988414421516332),(1093,1153022671824224272),(1098,486444288650321940),(1111,486444289657053225),(1122,1108007568822427798),(1123,454900949786730537),(1135,10872848518),(1137,2150098844208105591415719610859524),(1139,2150098844208105591415721020260358),(1141,1117012568181407864),(1143,8560329705973257527462),(1144,8560329705973257527465),(1146,1153060609606918317),(1148,1116972980930379896),(1150,1153060609606844620),(1152,140754468765844),(1186,15772459177),(1197,463924093772251215),(1198,69827377741886),(1199,95118830026900),(1200,69825297276990),(1201,8523332619641111781512),(1202,17114603728),(1203,108313439240333),(1204,846776247694598292),(1205,1153046311928823977),(1206,140202162667727),(1207,463909248217432086),(1208,279253416822562857),(1209,1416241616446957777358985134688689933623803908),(1210,1071984270166614182),(1211,572025879736934462),(1212,67624126308374),(1213,1013432525396541492),(1214,51682885394454),(1215,572010485164728400),(1216,2056340),(1217,140754468831380),(1218,34088551882774),(1219,140754603188460),(1220,17114521753),(1221,84122774044758),(1222,14094073989),(1223,14094344325),(1224,141303955292256),(1225,128655679652002),(1226,60480052568134),(1227,92919001432200),(1228,17114833084),(1229,141303955308668),(1230,140754200363161),(1231,12950091770787864870978),(1232,101715094208552),(1233,17114603742),(1234,2089185),(1235,1148557009912512744),(1236,141295700902008),(1237,1148519072331514006),(1238,140754199969961),(1239,9408947464267556602006),(1240,1148519072331612310),(1241,1049422284114919448),(1242,1062975421309026473),(1243,101708449775640),(1244,9076843046387410722982),(1245,127008023134358),(1246,101712878960664),(1247,572017632124526614),(1248,968383332164452484),(1249,101716972601368),(1250,1720525),(1251,77380661434329030999867565),(1252,6863004042621361627236),(1253,14899929223),(1254,1679508),(1255,30240126828564),(1256,9335178504565552709680),(1257,136905774579798),(1258,1153058406153568342),(1259,16711606441),(1260,101715093651496),(1261,84122639663156),(1262,262470492037476332793191841836),(1263,140754200223928),(1264,103366442524819),(1265,47832447107091),(1266,6936804533563641110676),(1267,140754468946101),(1268,10268885128),(1269,1761428),(1270,9408695262688423854230),(1271,5172593862300327173842513933123734),(1272,609137530730900965671031586948),(1273,1035926878865449012),(1274,77380587561783242991714466),(1275,135254360342663),(1276,1605779),(1277,1679507),(1278,139100503318697),(1279,7010591510958125162646),(1280,13154803860),(1281,1031427680908943508),(1282,1044936279962443912),(1283,76473192180262874880688273),(1284,69825498669118),(1285,70126147096801536703266948),(1286,17114800312),(1287,140754602959056),(1288,572019281996005438),(1289,1121500773102272665),(1290,968375085894385718),(1291,563012082607030332),(1292,32989040254996),(1293,14430011540),(1294,1761413),(1295,84122707067025),(1296,135254830145686),(1297,69827377725500),(1298,454896551270432809),(1299,101165338525829),(1300,9371954918370892693659),(1301,76775054650753708889129102),(1302,127558718603428),(1303,4827785482278566801817606686490711),(1304,15369142405),(1305,572010484829143110),(1306,9150242661430939549736),(1307,2271904730338006202848682145497134),(1308,34088551882790),(1309,463926290647785513),(1310,76170960756909156876255428),(1311,76171071437359852419358856),(1312,454892702644117542),(1313,631420451179639237163560394785),(1314,5172623582532897940802930366758982),(1315,563012082606932016),(1316,32989040255012),(1317,262470492148165809933000392708),(1318,563012082606768164),(1319,103912238432364),(1320,1031424932129874068),(1321,137453853434066),(1322,9335097462319832735940),(1323,684626311486185496),(1324,9224412492627606724791),(1325,8671014578897318912008),(1326,138001528119390),(1327,8449433044008532385925),(1328,391847256132993049),(1329,1148555905367113890),(1330,423386198426705945),(1331,30240126844950),(1332,4685909891719534927897),(1333,563017031214399533),(1334,1153050159816769698),(1335,508960090515308561),(1336,122058542899350),(1337,103912238432348),(1338,184665178586136593),(1339,563017029805252677),(1340,828762948898201733),(1341,39048303708664487502472382560011386905),(1342,8634116660276118233255),(1343,12617998476),(1344,855787295642820753),(1345,463901001477644326),(1346,67627213692996),(1347,9408947493954839863391),(1348,1130506872711053460),(1349,17114554578),(1350,1925244),(1351,136901480063126),(1352,9335097462319832473764),(1353,69825297104947),(1354,103366442541232),(1355,104465954111549),(1356,104465953169457),(1357,391858252256043033),(1358,140204713009335),(1359,9371909852130196578344),(1360,122602056810528),(1361,247720521641435143),(1362,20771378196846996932004104412875571244),(1363,9224227824150620070042),(1364,9445881522749001547966),(1365,1121513967375269942),(1366,140754200355045),(1367,950367834143244420),(1368,238708374114467845),(1369,1720341),(1370,1126035161940942995),(1371,454893802491289620),(1372,572010485097619526),(1373,391851654179504150),(1374,391851654179504153),(1375,1044961022799282309),(1376,945853788350218387),(1377,1499283),(1378,12617678995),(1379,12282151059),(1380,1212563),(1381,14698381460),(1382,563017031214735452),(1383,1720473),(1384,113260906021007),(1385,101166412406932),(1386,136900540309652),(1387,59380406312996),(1388,1212485),(1389,1044949475913932933),(1391,60480052420678),(1392,495452589698629654),(1393,1139511323186798761),(1394,77380661348759538299584657),(1395,508929300297359377),(1396,936845491261546632),(1397,572024230469492830),(1398,631419243840446821342454792354),(1399,9445809430516186022032),(1400,118210789040275),(1401,103915996954748),(1402,128655545450658),(1403,1153061709118619873),(1404,60480052568102),(1405,136905708314808),(1406,828761847171096613),(1407,139654017376430),(1408,1319612968828518444),(1409,17181941941),(1410,495452588557656105),(1411,91816603738210),(1412,855784545857093785),(1413,572019281996062758),(1414,104466222612529),(1415,828761847507263621),(1416,9445786909219447242914),(1417,67627347927110),(1418,99517749035161),(1419,17181712589),(1420,69827377872990),(1421,12349284485),(1422,563017031214735420),(1423,130307430252692),(1424,9076626847213796245527),(1425,101165338640517),(1426,9933234309),(1427,136904701681848),(1428,9445863504498040168623),(1429,103366442524835),(1430,9445786911418537492625),(1431,8781505959783715618961),(1432,9076843046387409543207),(1433,8523251547150365376687),(1434,139104999973052),(1435,1153022671958966447),(1436,1126004373065261234),(1437,1148519072331612326),(1438,1153060608130121876),(1439,12617998484),(1440,4686036006804967432240),(1441,139104999973045),(1442,9076843046387410083975),(1443,32039854985043497856811012),(1444,572025879736934494),(1445,9408884439714182512806),(1446,8781690634858913120422),(1447,69827377856604),(1448,1143993478645424169),(1449,114361021636743),(1450,8449437547608159715461),(1451,1044962121102721159),(1452,828762946816958503),(1453,2023572),(1454,572019282331623472),(1455,999900284628361366),(1456,1153022671958958230),(1457,103365167186053),(1458,56631627399206),(1459,9334899247853350002782),(1460,15053092659383337893938),(1461,1134986279256465449),(1462,792725353370058887),(1463,1026899886588960809),(1464,454892702778163205),(1465,463893304023654407),(1466,101167352037526),(1467,101167351931028),(1468,9445872513899606876357),(1469,69827377872958),(1470,140200014946457),(1471,1130533264211607716),(1472,633902378211967181993612247202),(1473,136904768676024),(1474,923334690366128264),(1475,14094073925),(1476,553998283530739753),(1477,4612194980714644938793),(1478,98410451886102),(1479,846777897163571333),(1480,563009333827960868),(1481,1148547112696996030),(1482,508960090381459488),(1483,2150190453584585897409895756611588),(1484,9445881522749001416894),(1485,77380587534761645697310888),(1486,91812442480676),(1487,91820294275113),(1488,1053944579265675409),(1489,14647012062339038109700),(1490,4685981958111746252841),(1491,123314603042287727034376258),(1492,69826371133531),(1493,8275537589216073184804686313168962),(1494,76472970652699153879171217),(1495,508967237811044429),(1496,69521499588933697965695072),(1497,463901001544704022),(1498,71031697497629621654020135),(1499,7584178224),(1500,1153060606586691772),(1501,16980336855),(1502,968371786755506323),(1503,9150242665829321703544),(1504,1116994974048518160),(1505,6715272448100063543350),(1506,14647264289761727758386),(1507,3800452665381587591190),(1508,34088551628819),(1509,34088551653395),(1510,1107986675685277846),(1511,123314529255310332684501058),(1512,17114833111),(1513,9408965512754617835703),(1514,75319768064036),(1515,1720501),(1516,1761461),(1517,37480611536681379444654146),(1518,37480611545690227966836802),(1519,463924642386993193),(1520,1153061706366836926),(1521,140754603065566),(1522,140754603188412),(1523,9150553446643296927864),(1524,8523669571),(1525,572019281996062790),(1526,76471494638416292557340752),(1527,69822679752751),(1528,247725470047715335),(1529,1144034165945630846),(1530,114361021636741),(1531,1148557009710989502),(1532,140754602655920),(1533,15090008677071282683950),(1534,932341889620869256),(1535,8634058123376835305605),(1536,792728651904909447),(1537,1107989974220185750),(1538,103366375415984),(1539,7584178256),(1540,17181712529),(1541,135254830145719),(1542,140204243083414),(1543,572019282331623504),(1544,563012082607079492),(1545,138553766846531),(1546,16912310332),(1547,572025879736918076),(1548,1747430194417139756),(1549,4612172457768168833068),(1550,76171477229691880917622960),(1551,2150158270771006118243477641134124),(1552,4649056922774018572332),(1553,8389484636),(1554,549493036112371767),(1555,68725651243067),(1556,1466516),(1557,15302303785),(1558,9150521906049252991096),(1559,9408965508356370055254),(1560,508963389318750249),(1561,1117010915222388856),(1562,69827176046639),(1563,17114685655),(1564,184668477859241989),(1565,33853833920188962826453008),(1566,486444287844851717),(1567,277330608654923736974124138512),(1568,15503966423),(1569,307042983687456031321362907180),(1570,342311506240749574),(1571,103366375415956),(1572,2435204416456364179460),(1573,1153061709319749815),(1574,14899929271),(1575,17114521750),(1576,7181475876),(1577,30239858483222),(1578,247725470584791078),(1579,47833453633555),(1580,68725651152941),(1581,1058464121274286105),(1582,4501496501875354517541),(1583,33539064520742),(1584,56631425687559),(1585,59380540940324),(1586,463924644199129120),(1587,224305472905220),(1588,139100503318681),(1589,5435883867156147364742822828769284),(1590,454917440850272261),(1591,178126320082948),(1592,391843405828882440),(1593,59380540940356),(1594,139100503318692),(1595,55531578957860),(1596,96114288681857373186736174),(1597,9076766462650871070886),(1598,1148557008704356542),(1599,1153060604975808660),(1600,8523702366),(1601,141295700902000),(1602,1153061708312854623),(1603,9076856552237751058487),(1604,140754468946029),(1605,1026940575633997924),(1606,563017030409003053),(1607,563009333827764284),(1608,262474119257666047147430658054),(1609,74357461157846294518423702),(1610,184668476852469765),(1611,2804215865172004241414),(1612,454889953395154949),(1613,15503909014),(1614,2029367050631890780169),(1615,828746454143139973),(1616,14430011573),(1617,105011884277854),(1618,7181475908),(1619,69826370846779),(1620,70730204196258027511496836),(1621,981902380337037398),(1622,1499317),(1623,9408947493957323702462),(1624,118211594346631),(1625,1108007568553853078),(1626,91811972677640),(1627,9335115479463631356066),(1628,2056388),(1629,56631627382820),(1630,563017029805285453),(1631,131400163344478),(1632,122408425186410819356295234),(1633,119688342092277903713206338),(1634,906210194089666827543604756526),(1635,1108012516356276359),(1636,12148088985),(1637,119860593524848),(1638,103366241173668),(1639,68726725247067),(1640,135254360342735),(1641,1044949476047986823),(1642,609136625549358428175966994566),(1643,115461875736723),(1644,1058438829554147437),(1645,4685981960860659916841),(1646,18777495625973433720823837405930176548),(1647,9371914346387263750270),(1648,112712559526033),(1649,139654017458350),(1650,1468220762757849127),(1651,463901001544548359),(1652,144296838723706290810476723457673614475268),(1653,12349284502),(1654,851249056298344516),(1655,9150566960191495512184),(1656,9076626847213796319401),(1657,8449626711987856973988),(1658,8412683654553561759844),(1659,423386199231766547),(1660,945850491023433876),(1661,140752589668559),(1662,17181712591),(1663,563012083211083824),(1664,6198795139782940852264),(1665,101167217713285),(1666,103366442524825),(1667,563012082606833724),(1668,55531914371117),(1669,74355727132375417971966087),(1671,855780146803818641),(1672,139104933036216),(1673,508966138030718993),(1674,7785255666367503343748),(1675,508960090381090833),(1676,101165338525831),(1677,101165338599559),(1678,463904850171043881),(1679,101165338624135),(1680,3800484172986658979881),(1681,68915560935102388437680260),(1682,855787295642853521),(1683,609138438975003851867372839078),(1684,572025879736918108),(1685,828746454143213701),(1686,1121526065091354820),(1687,824251100920053800),(1688,94569275629716),(1689,609136019573626447386241253544),(1690,1153050159816654993),(1691,2089213),(1692,140750106263615),(1693,572019281391935567),(1694,129196173369381),(1695,563012082741321796),(1696,136905708331192),(1697,1720389),(1698,1761476),(1699,9445881512302030028962),(1700,1148557009912316094),(1701,70729171056982813226320017),(1702,1010193228196248572405989523504),(1703,1876178),(1704,13503584176538181550119),(1705,9408897947213791412286),(1706,1031425481885761669),(1707,122605681148044),(1708,563003285842878496),(1709,423386199232012307),(1710,4169450602750804729904),(1711,609133602644441524198700105860),(1712,16711950558),(1713,1720453),(1714,8449347457471455756421),(1715,1058446528014901380),(1716,17181941996),(1717,67074706038837),(1718,1761485),(1719,9445881505702812704918),(1720,1212549),(1721,133),(1722,17181942010),(1723,129757943210148),(1724,70126220762173494038659208),(1725,92919001432212),(1726,1148545463832297679),(1727,563012082741321764),(1728,69825498636355),(1729,1071984270166999255),(1730,104465954152624),(1731,5839020054),(1732,4685914399718014181426),(1733,999914030134444182),(1734,828755250437603476),(1735,1040449725517054102),(1736,55529833930793),(1737,15369650324),(1738,101165338624133),(1739,15369183379),(1740,1876116),(1741,56629345574953),(1742,1153061708313141438),(1743,99517749035156),(1744,101167351931015),(1745,14647165178680061501444),(1746,15369691284),(1747,136905707823257),(1748,1108003719927685270),(1749,136899466543252),(1750,77078245480481981489201327),(1751,17181909223),(1752,123153825849411),(1753,828746454008922247),(1754,136904768757913),(1755,140754468610253),(1756,135254830145734),(1758,130307430326444),(1759,136904097587335),(1760,4612240016713468903485),(1761,71637304344289428509073540),(1762,6308945987),(1763,9445746337785238511664),(1764,391847256133115929),(1765,129757943210210),(1766,84122572750871),(1767,508960090515251217),(1768,1761433),(1769,1071984270166909094),(1770,1148518522240155798),(1771,14430101639),(1772,14647174191377277050886),(1774,84122707067015),(1775,16980386014),(1776,15101255815),(1777,7932955736241568268438),(1778,84122572750983),(1779,100616656699542),(1780,15101313229),(1781,15369412761),(1782,53332421533776),(1783,9076748448252428738710),(1784,69826572509251),(1785,1843407),(1786,1121531562649125033),(1787,936861434247258248),(1788,8523224525002509721750),(1789,810740302977540228),(1790,1148555359906676919),(1791,846777347407683732),(1792,8523224517305122979973),(1793,114362498031749),(1794,423386197419933718),(1795,139654017433777),(1796,62127776063527),(1797,8523251547150365376678),(1798,1801492083522560018),(1799,2576128490155799620174094440783916),(1800,887308094182588581),(1801,88859848212345678522023942),(1802,1040457421293019305),(1803,562982392705753108),(1804,981897982155882520),(1805,1053966022494265479),(1806,423386197889835033),(1807,170161456337575601869779096912309474443270),(1808,12617728133),(1809,7600914342913118437519),(1810,122060220211335),(1811,126452360929359),(1812,16040902799),(1813,391858251249369095),(1814,1468229559052197894),(1815,69826371084375),(1816,1153061708313059518),(1817,109407715909654),(1818,572017629976780822),(1819,1130538761300140182),(1820,140204444410040),(1821,30830486412040401280090116),(1822,563012082607030308),(1823,100617462030469),(1824,631424986976139899957829845014),(1825,2576128491667288936085707345477676),(1826,184665178586120209),(1827,950360688592978068),(1828,15235317908),(1829,1004372544080191591),(1830,53332622811168),(1831,4686036006804967399511),(1832,1116976830227726456),(1833,572025879535558743),(1834,127558718480548),(1835,252559716987521837668862312452),(1836,8412679160296561352741),(1837,19948751844240868136501252),(1838,2028404386586195586886435954900998),(1839,262460819745340580137078677510),(1840,572017632325853246),(1841,1008926177124515936),(1842,262470492037476332790507159556),(1843,60480052158502),(1844,495452587550883862),(1845,572013781216305199),(1846,454892702778335252),(1847,2535563674273558801107693089439788),(1848,32040076413534073967444034),(1849,140753394712749),(1850,572024230469533775),(1851,846777347407683748),(1852,119687567288493311217205314),(1853,1253509),(1854,2150190453584401461496005454520324),(1855,1148555359906619582),(1857,470462552856782844539892301843),(1858,572025878663061566),(1859,463901001410486280),(1860,15503908887),(1862,129202616582276),(1863,129757741858980),(1864,129757741858853),(1865,1148548761964495038),(1866,20771479616327491572077834781940203566),(1867,463901001746030614),(1868,15369650197),(1870,3800421122591875735577),(1871,1002769819717413776021634170942),(1872,140754200338616),(1873,4685972946511357853718),(1874,508967237542346769),(1875,4685909891718528155673),(1876,3800452665381587591193),(1877,69827377856572),(1878,1071984270166507591),(1879,1148557009174192318),(1880,2576128492272046993798198600974340),(1881,851250156950921317),(1882,1652879341253935148),(1883,4501446958981254275122),(1884,90713736257586),(1885,18777597050402363529304283675741339692),(1886,140749837869232),(1887,15771836502),(1888,486445391383273513),(1889,4612194981816908029993),(1890,16809231467767068312166153722441290707429560270892),(1891,1605785),(1893,2292182188181463838263381710028846),(1894,144296838723706290810587421937615168020501),(1895,1062975421309026341),(1896,2150098843603716468584700197396484),(1897,810742502202318997),(1898,563003286044237904),(1899,141299660521612),(1901,1010196855158174857030877593632),(1902,17614096554156082120614521895129235460),(1903,32989308690468),(1904,572024229798355023),(1905,15101255888),(1906,15101198431),(1907,68726725271643),(1908,4685981953163004616783),(1909,16980467893),(1911,16980467937),(1912,15089828501747556081668),(1913,32040076255883895471611920),(1914,4058770141607484596265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2735977,get4 s2735977 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2735977 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3934632853b1495 0xcc521858b0b1a 0x185c2cf8c631822 0x180449a89451252) (w 0xcdc47686031216 0x443d6895d129a 0x1a745e98a8d1282 0x184c3d6895d129a)) (q (w 0x29ea300ca8d0c1e 0x24a430b86db0a7a 0x24d44a285cf084a 0x19bc5da894d15da) (w 0x145c28982090846 0x21fc13d81431c0a 0x2a3419b8611050a 0x234c4a080111096))) (q (q (w 0xe2453540118c02 0xcdc5a48c5a8c03 0x242c4a0884b151a 0x39fc4a647ad8022) (w 0x183c30983af0f5a 0x25323d6c0111216 0x242c3d6895d186e 0xfda008ca8d0022)) (q (w 0x13142c947ad869a 0x1a7409349458cd2 0x72a093c54f129a 0x72e0a1805300a2) (w 0x2932521c5471899 0xc841c4892903b6 0xd1c17f8dff14a2 0xd1e4a08a8d066e)))) (q (q (q (w 0xfba525c77b0ee1 0x180c1d78e0f0c02 0x1ae44a080d311da 0x17410e4601951a) (w 0x25dc5bd83330c86 0x11943bc86010612 0xcdc11d88ed0c06 0x15544258941151a)) (q (w 0x2e32300c0110aa6 0x29361f7831f075e 0xfda1a3c135068d 0x154c4a683cf0e2e) (w 0x2932528c01101a6 0x187436e8389026a 0x2a3406986b90c02 0xd6442581431282))) (q (q (w 0x1c5c5f14601866e 0xd1c4698601129a 0x246c00885470c1e 0xe2458e89c8868f) (w 0x242c1a388ba8c03 0x272630e8e70868f 0xfbc1c48a230dba 0x253435c8555078e)) (q (w 0x180c1a68a510ada 0x4419b80d311da 0x2504546890b1236 0x1b6c23f8662949b) (w 0xe14707447f8c3a 0x15542a986f508fe 0x4447686030d72 0x212c6e48941151a))))) (q (q (q (q (w 0x2944749894c94a3 0x29344698dc9075e 0x246c00885470c1e 0xd1e1a3884b1216) (w 0x25dc643869f1269 0x292e525821c949b 0x198a528ca430021 0x4419b86f519b2)) (q (w 0x29342628941151a 0x151c52888d30b26 0x246c4a08a8d0022 0x15b46a94a4d868e) (w 0x29344a68b93075e 0xfc21a3c91b068e 0x34c1d78359073a 0x1b443768721066e))) (q (q (w 0x15b6181857f151a 0x242c2b6897718b5 0xd1c00883370a9e 0x15b64a08a8d1096) (w 0x29362c18a7307dd 0x44418f86010641 0xa141408a4d02ee 0x1c2c340884b01a6)) (q (w 0x15b44a683590c26 0x250430780110a8e 0x180619b8a8d068e 0x29365d3861d0cc5) (w 0xeec3cf87a70f02 0xcc454d82b30b9e 0x1804338866f0d7a 0xebc3858699126a)))) (q (q (q (w 0x23b4301860f0c26 0x25344a08a8d0a8e 0x50c2a4854d0ada 0x441a3812711a6) (w 0xf3c3004a519096 0x234c0a18a5112f2 0x212c1a38011024e 0x2534617856d129a)) (q (w 0x151c30786130ada 0x1eb446941278022 0x1c841c2847f1c1e 0x1ae42a585510dea) (w 0x34c47686030dda 0x2a343688011066e 0xebc2bf83031282 0x28640898e1e8adb))) (q (q (w 0x23b430183851842 0xcc410b82b30a9a 0x1a6c485814305ea 0x1a6449a869d11a6) (w 0x442a383af0e16 0x15b44a6860f0c26 0x2a3442581271176 0x1b0a300c3471282)) (q (w 0x1e7c3c0877b0a7a 0xacc30086bd0776 0x50c2a685490662 0x1a6c469890b05ea) (w 0x15b44a6870b0d3a 0x180c3078613075e 0xd1c008854711da 0x49c45d8a8d1096)))))) (q (q (q (q (q (w 0x153c4bb831c8adb 0x2a342b68011066e 0xc7642583471282 0xcde30786131bf9) (w 0xcdc4698dc9185d 0x22ec2b6831d129a 0x212c3078613024e 0x612008c0110a8e)) (q (w 0x441a48da10256 0x4ae7758948824f 0x250458e8a5f1251 0xfbc09383891ace) (w 0xd6c35c80d3078e 0x3612093c2ff0022 0x441ad80d3075e 0xcde0978010863b))) (q (q (w 0xcdc008835b0309 0x337457e8b1c868f 0x24a44a088ed0c06 0x19d417d82b716aa) (w 0xcbc19987a905e6 0xd1c09c814d02a6 0x1be42548553066e 0xd6c35c831d12ba)) (q (w 0x4ac09388d30022 0x2c8c71287a8824f 0x159c0ab80110312 0xd6c093890b02a2) (w 0x1c746b441278022 0x61406a8e8c8257 0x54600883391646 0x359c18ec1331461)))) (q (q (q (w 0x250458e892902a2 0x34c1e383ef0712 0xd3c77789490d72 0x366449441518022) (w 0x1ea219bc11103c6 0x347c0c5814d0136 0xcdc45083631af6 0x4450c83110222)) (q (w 0x234c09388bb05ea 0x2246f2412782a2 0x65402089670f52 0x4a428281a9035a) (w 0x49c1c4801104f6 0x112c22385c4824f 0x49e093891a82a3 0xcca19bc2090bad))) (q (q (w 0x1040d643478412 0x183c1e78d9c888f 0x49c4a6891b0e2e 0x34c3908ebc824f) (w 0xd6c093857f0606 0x174a225ceeb0022 0x18ec575856d8cda 0x5a410489350c03)) (q (w 0x44093854f1612 0x28442138a3282d3 0x153c0b483af12c2 0x34ac4f84169824e) (w 0x388c03582370d42 0xf1c0aa81bf0672 0x442398281069e 0xc440f182548503))))) (q (q (q (q (w 0x1e4c1c8425585ea 0x184c37444278e5a 0xfd439083890c1a 0x49c2bf80d30712) (w 0x278a181c3af0606 0x77449a80050422 0xc4412a802f03c6 0xbd447686031432)) (q (w 0x22ec18183b30762 0x337212ac94d0896 0x17bc4a0892903c6 0x12942f288ed0c06) (w 0x19b436089350846 0x3474104820b1466 0x258437e8a090df6 0xa0446982551472))) (q (q (w 0x11cc2bf857d0c1e 0x25342a7850708ee 0x228422588bb024e 0x5a60b4894084ab) (w 0xe2450c811115a5 0x441b180d307de 0x24d42fb825e8503 0xebc51c8a110412)) (q (w 0xd8c4a680d30502 0x234c4a08011014e 0x49c4a6854f02d2 0x5a612a844b1176) (w 0x604032803b13e1 0x24a408881db0b86 0x18345c583130622 0x95619c80110c22)))) (q (q (q (w 0x27c4140c09b193d 0xe2412a88a1103a 0x26c445d82f307de 0x5544a0894916fa) (w 0x1a741a783c9153a 0x9560b4801101a6 0x8241958e3315d9 0x1844142887f04f6)) (q (w 0xa1629e84ce84f7 0x3612181c2bb0cd1 0x441ad80d3079e 0x24d2225c8bb02d2) (w 0xc4213dc21104f6 0x1c441fa83891a7a 0x1ca2239c8a101a6 0x134c0424477828e))) (q (q (w 0x440b688ed0cd2 0x5b408b44cf824e 0x51c39187490022 0x183647689e31c0a) (w 0x8f449a85ef14b5 0x24a43068211047e 0x28641888b8b03c2 0x112c12a88d305ea)) (q (w 0x9140f084ce847b 0xb5415d81470492 0x9ec61089e31c0a 0x234c22586ed0c06) (w 0x92a13dc16904aa 0x7140f082dd00fe 0x1dec3c187610e5e 0xcb40a381450416))))))) (q (q (q (q (q (q (w 0xe2c1c6827b065e 0x5b44768603047a 0x234c22582f50022 0x308470f407f84aa) (w 0x175c33682bb038b 0x278c198850f0baa 0x24d468e82110e6a 0x160c38586c30d32)) (q (w 0x184c03f85470a9a 0x1bb447686030c1e 0x954469844b05ea 0x1e1203fc12702d2) (w 0xe2c1c6827b12e2 0x8f429d84c708ca 0x180c2c5858d1c9a 0x95446982f511da))) (q (q (w 0x71211ec1270896 0x175c33682bb070a 0x278c198850f0baa 0x24d468e82110e6a) (w 0x151c2a6870b0d32 0x11cc4a4807f047a 0x183c3098941079e 0xbd437688ed0c06)) (q (w 0x234c093844b1142 0x45a03fc16904aa 0x95a08bc7230e92 0x34c3068209014e) (w 0x76c03f801106c6 0xbd41898311005e 0x2a5c225825511a6 0x4406983cf06c6)))) (q (q (q (w 0x1cd20e2c07f02d2 0x39bc0f6423d842e 0x27743bf853d0ed2 0x9ee09388ed0c06) (w 0x1b7c0f6876d10d9 0x11ce4768b1d0dba 0x133e15982bb0ba5 0x11cc33686bd04f6)) (q (w 0x25042a4854d0476 0x24d438387111292 0x184c2a3870b0d32 0xc4c188802f0c1e) (w 0x34c0e283ef0712 0x441b18169079e 0x234c17a812700fe 0x1b0a301c44b04aa))) (q (q (w 0x1836149828b1aba 0x1af4196821504f5 0xbc30684730c06 0x252449a83130622) (w 0x1c4434c83891282 0xd8c383870b07de 0x151c2a68549079e 0xbd403f823b038a)) (q (w 0x5a412a88d30896 0x44069860f0c26 0xa54335407f824e 0x49e1b18cea81a7) (w 0x46008807f1d7d 0x1fe03d814102f1 0x19a20b4c05d0491 0x1e0a0e2c4a9093e))))) (q (q (q (q (w 0x10a428a42558522 0x19aa13dcef10e62 0x14b433c444b8c3a 0x180e2528b1888e7) (w 0x1442306c5550a22 0xaac10f460f9c5a 0x5e2308c2470496 0x174123461380f6)) (q (w 0x1d263cf83ba8e6b 0x1ea61cf871d1735 0x1bda3d6c3cf18f9 0x1b72425c6e90d6e) (w 0xe7c602487f8d7a 0x22ee331893e9143 0x230a469c1970371 0x1a7449e48ed9362))) (q (q (w 0x109a485c33f0d42 0xaec1da491b851a 0x24d626f8cca9253 0xfe24a0c5c90cf1) (w 0x2d2a4a4c39f0e3a 0x27724a6c5ef0b46 0x1dfa4b8c425041a 0x253449b49f19bb2)) (q (w 0xd3c4d7494d9256 0x28c635b8aea935f 0x29463008b591421 0xfca52dc2330bcd) (w 0xcf252ec6e714ba 0x297e33d86b71946 0xefc1e281d5050d 0x29ae008833d067e)))) (q (q (q (w 0x92a539c0251929 0x19e253dc025005e 0x198a546c60b0c12 0x1dfa54bc49d094a) (w 0x1afc2324a9d85a6 0x2bb61e383f295bb 0x78c17a81dd12e5 0x2bf6062807492e7)) (q (w 0x2c26360836f0df5 0xb5412482b70ccd 0x26be34e89ae8ccf 0x19e25a5c7bf09f1) (w 0x1a741a144f989f2 0x2d661a7818496ab 0x2df616d82d50efd 0x2a725c6c4870c55))) (q (q (w 0x2141234a9d85b2 0x1ca43bf8a9d0556 0xe2c76f4b9387f6 0x2e5c5c982449737) (w 0xae40614b9387f6 0x2f4e33886da976b 0x2fca617c35b0649 0x14c39a4c378d8e)) (q (w 0x16402782468e6b 0x37ea39ac7350a2a 0x316e2e18c4d807e 0x2fde34e83c917ed) (w 0x248a63ecb970ba5 0x75419d4c878e3a 0x1c446434c9583ae 0x327e03b8248990f)))))) (q (q (q (q (q (w 0xcbc10886f316d1 0xf243824b698662 0x18ec27c4cd98d3a 0x5145e444f98dde) (w 0x2f2631782008ddf 0xf0a66ec6151d9d 0x4414343c38022 0x264e0088992850f)) (q (w 0xb12409c0111025 0x4453642c58022 0xe66008839894db 0x28f21d3c011074d) (w 0x4457a4a3d8022 0x2c460088b1095eb 0x2cb21e9c01107a5 0x445c04b2d8022))) (q (q (w 0x5600880149703 0x2b92433c01110cd 0x444fa4ae58022 0x2e860088ba093eb) (w 0x7a00dc0110035 0x445ff401f8022 0xf3600883cc97ff 0x352a654c0111951)) (q (w 0x4469a4d0d8022 0x34d60088d469a57 0x1d3a503c011140d 0x4470d474f8022) (w 0x32de0088cb69a7b 0x27ba53ec01114f9 0x1eb445b40118022 0xca433c47ad9186)))) (q (q (q (w 0xfec07a81488653 0x27be0a687f48293 0x311a612c6bd1849 0x544314c47873a) (w 0x352e0b183389a8f 0x354e15b82b316f5 0x156260cc72d1831 0xa9c31a45599c1e)) (q (w 0x20226aec6e9092e 0x1fd26b3c015003e 0x34f400a8d85803e 0x6b26cec4df09b2) (w 0x6c4054d5d9aba 0x24726ddc015003e 0xbd47154dd98e2e 0xfe41cd83c29bb7))) (q (q (w 0xf0c1f9439b87ee 0xe6c17182e9074e 0x379635e8c188737 0x351e00f801b1a8d) (w 0xfcc1fc82e90785 0x461ed80109bf7 0x264c6ffc74f07dd 0x5400f87ee9c37)) (q (w 0x38ce3a783f69c4b 0xb8c4fa4e6f8786 0x25261cf89491cff 0xfe41f983bf0e9d) (w 0xe643a78b369d03 0xc4259bce81072e 0x6c6c24e8b8ce2 0x3a2c36f4d85802a))))) (q (q (q (q (w 0x1c1c71481be9d1b 0x2e04143869907aa 0x35be1ee8d6e9d27 0x1ba405880b30c69) (w 0x10cc4b14e9b835a 0xf746d6496389b6 0x136c07743dd8d32 0x35be6b78e929b5b)) (q (w 0x16d2749c6d90cc9 0xe847374ebd8c2e 0x37ee38b8dfb072a 0x5ea737c0c901d1) (w 0x49441f4ebf80f2 0x65c1434ec98236 0x6b40d480b11d9f 0x7dc73b4ed98732))) (q (q (w 0xf5c1e882869cef 0x37fe0cb8dfe87a3 0x88e11180cd00e9 0x218a76fc48f08a9) (w 0xef44f64eeb860e 0xc1c6fc49ed8272 0x389600d8e249bf3 0xa1a6b3c01b1acd)) (q (w 0x87259fc399167e 0x278c3778eed8566 0x3bde1148e0a9ddf 0x386a77cc0690375) (w 0xba470dc1a9032e 0x1c744a44efb87de 0x74c63a88889293 0x3bfe1d781be9dfb)))) (q (q (q (w 0x36ca780c71d166d 0xba44c94db3811e 0x2522438c87107f2 0x58c41f49499656) (w 0x190c37c4f0382ba 0x3c1e14983109e0b 0x19926ffcaf51bfd 0xe945764f098c86)) (q (w 0x3c2e0ea8de695db 0xc525fdc2b317f5 0x158470c4f0d83da 0x2c441718af49e1f) (w 0x57447c4e819d02 0x2bfc2f14f1182c6 0x17143eb80489e27 0x3c5e14a8c189e2b))) (q (q (w 0xf444ff4f198576 0x3c7671481bc9e37 0x2a42357c5f50d5d 0x18c0b54a9183e6) (w 0x5340a988f89e3f 0xe744f28e1a9e43 0x3c8e0a1817693cb 0x23aa792c56b11d5)) (q (w 0x22c6004f278ae6 0x2c4e31d8b129803 0x2022794c62f050d 0x2a145664f2b829a) (w 0x3cb60a687f0950b 0x23f4371848f0b35 0x3cc661a8f089e5f 0x18a639787f90c51)))))))) (q (q (q (q (q (q (q (w 0xa1a6fac6931be9 0xc7c192830103de 0xbae1758c009e67 0x30062a684250a2d) (w 0x174a79ac7151279 0x3ce631f8f37842a 0x218a74ac61d1d29 0xf3c4344f3b829a)) (q (w 0x19ac250866490d3 0x3cfe05a80489e7b 0x6a793c57b1e4d 0xc342d84f41886a) (w 0x3d1621185109e87 0x17924f7c15313dd 0x3bc42324f478c72 0x6fc714870a9e93))) (q (q (w 0x7e420c85c49e97 0x54c7954f4d8bfa 0x54c0a687fc9e57 0x3d4602885d49e9f) (w 0x98412e82bf0471 0x5740b187f48473 0x3bec0d881a8857f 0x35e62f88d788363)) (q (w 0x30827a9c2d10cd1 0x3d5e1988f558566 0x70c68b4f599b92 0x1d3c1f285189a2f) (w 0xf561ea8a7087cb 0xd0a307c60f0b11 0x6640d343d787ae 0x3d6e1b489ac94e3)))) (q (q (q (w 0x2ce27aec38d1ea9 0xa446104f5f872a 0x10a42128e649ec3 0x3d8e34585ea9ccb) (w 0x3ba7a3c4231e8d 0x2c040f64f658196 0x1c742a7891e9603 0x2a527b3c6d11352)) (q (w 0x264c7194a9585de 0xe5e43883a3072e 0x3bc2438c3890359 0x312c4ab4e3380fa) (w 0x109a625c5470a9e 0x3dae1b78f698522 0x2b8259bc34d166d 0x25ca7b6c1410852))) (q (q (w 0xb044fa497383c2 0x144c09c8a508583 0x3dbe2fc88cc94a3 0x1b1438184bd1731) (w 0x29d60e18a749733 0x3dc61fa82e713e9 0x2df2722c1c31c89 0x3dce308824b0ee6)) (q (w 0x359a7bac389062d 0x2c5c67e85950ac2 0x2c5c4bd8d609eef 0xd444554f798e36) (w 0x1f9444a4f7b86ba 0x17e43564f7d862e 0x3e0626d84549eff 0xa1a7c1c9730629))))) (q (q (q (q (w 0xe644cc4f85819a 0x21641e18eaf0ca2 0x8c42f34859910a 0x16f45e485c09f0f) (w 0x3e2603785e69793 0x2816502874f04bd 0x178a757c6511d5d 0x29f45024f8b8ca2)) (q (w 0x179a502c363014e 0x2e8405d4f8d9e26 0x2b8c1e88e0a9f1f 0x2b8e1ac82ff0452) (w 0xe641d183c31d5d 0x3e4602182049d5f 0x2cc47584db1859 0x6a40d68199032a))) (q (q (w 0x3e5603b84529f27 0x2baa780c34d1e01 0x39fc1fa4f978cda 0x32561e38c949cff) (w 0x1a641438a7d1f15 0x29562098a549f17 0x6b40cc80b911d5 0x2c1434f998352)) (q (w 0x3d1e1048f468017 0x2aa27cdc4db01d5 0xf444094aa98cae 0x1326264858c9f3b) (w 0x3e7e1ab81550311 0x208a1abc35716ed 0x1b247944fa1943e 0x18bc1e8800a9e53)))) (q (q (q (w 0x18b4371400b8dd2 0x3e962b08cca9f47 0x5ea7d3c481110d 0x2c5c4bd4fa980f6) (w 0x18547844fab8b2a 0x3ebe24788fc9f5b 0x2fcc14386530011 0x1b1c364862d0c5e)) (q (w 0x3ec644686e70dd6 0xe643738f290dd5 0x2aa65cc8aa89e53 0x1b8a7d9c13d172d) (w 0x8bc1eb4faf9f5e 0x3ed614f85c287af 0x3aea7dbc6510011 0x2cc24c4ebb8c7a))) (q (q (w 0x3ee6316841309c2 0x39427ddc1dd0621 0x1a841eb4fbd82a6 0x3cae0aa8f2a87af) (w 0x2bda7dfc4831889 0x2944b14af78e2e 0x310e1478c4292c7 0x38ea042c3fb0109)) (q (w 0xd641cd4e3b87fe 0x25261ac89488737 0xe5a740c34d1d01 0x17dc502439786c6) (w 0x2cae5958f32940b 0x2792648c3ff1921 0xfb41f249e586b2 0x3a563028e9487cb)))))) (q (q (q (q (q (w 0x3992765c6051d95 0x181c75d4e6587fe 0x2a0e10a8a829d77 0x27b252fc68714bd) (w 0x1c77749ed864e 0x3cce3888b369ddf 0x3ba24b8c3ff12e1 0x30a418f4ee9893e)) (q (w 0x1ad27e0c3ab026a 0x19fc27e84930b6e 0x1c64358867b0dc6 0x25261cf89489f87) (w 0x2a4f6c6ed13d9 0x2c5c787400b8732 0x3cba787c59519fa 0x1a1c1a14fc58d8e))) (q (q (w 0x15847924fc78cf6 0x179425a86589e4b 0x8ac03a822308b2 0x18ec71d4fc98876) (w 0xa543324fcb8c82 0x95639782549f9b 0x3f3e2bd864f0985 0x19327e8c43b15f9)) (q (w 0x6640dd4eb59d6a 0x3f560f083149fa7 0x11525d6c3ab1759 0x24da7ebc17b00ee) (w 0x39e42c54fd98422 0x2540c14fdb8e52 0x3e6e0658f9a9fbb 0x1c4e5f986530e25)))) (q (q (q (w 0x165a7cac4231f29 0x1a444d34fdf9e4a 0x3f8631a8cb6934f 0x1bf27f1c9670359) (w 0x153c51982531e8e 0x3f962b0859484a7 0xcf633e868b0679 0x427f3c43b080d)) (q (w 0xebc37e4fe986a6 0x179434586390686 0x144c21181390bce 0x3fae2a786a11466) (w 0x102a7f6c1630ff9 0x102e00d801f002a 0x3e2a7f7c6830dcd 0xf4c705868b060a))) (q (q (w 0x54c79d4f8b8452 0x3fc62af8cca9e77 0x32427f9ce6d1259 0xbdc6214ff5894a) (w 0x3df60f18f7c9fef 0x5da7fcc2f90629 0x14ac2884ffb827a 0x3ff63dc87bf1c5a)) (q (w 0x3f2a7ffc1410a25 0x574431500189d6 0x401636388fca007 0x1b2452c84f111d5) (w 0x242f082870866 0xa8c52a86a1110a 0x168c20a85bd145a 0x10c28250078bde))))) (q (q (q (q (w 0x10545168bc92013 0x164a805c5a30bde 0x484564500d89ba 0x403e0468afc9593) (w 0x4046119843b02c6 0x1a4c2f9871b0d59 0x34461a88d10a027 0x1eb280ac3c91731)) (q (w 0x2a7a3d6c5470a9e 0x214a80bc54717ee 0x40662a3854f17ee 0x3dc280dceaf1331) (w 0x134c4168f759eea 0x78c44283c70b1a 0x2bfa80ecc4b125a 0x131422a80eb059a))) (q (q (w 0x2f2401c803f0b1a 0x17bc20a9007145a 0x21646e7882d0b46 0x213c45288bf203a) (w 0x2f0242cc94f1896 0x1b9c1fa8bc18d92 0x21640e183c7074a 0x8cc7e84859909e)) (q (w 0x4cc0908f1111f2 0x3a6c5e08f929897 0x312a5e0c3a5105a 0x2f040998121177e) (w 0x2d8a5dfc8d7105a 0x28b45e48bc18086 0x312e2d185ef082a 0x3e4e2109009157d)))) (q (q (q (w 0x373c1d28c4b177d 0x213c42c8f67129e 0x24b242cd01311ae 0x3c942ca4bbf9efa) (w 0x3d9e48f871d162e 0x23aa7e8c3a51ee1 0x1b1c7ef85eb095e 0x1b9c316822f0586)) (q (w 0xe940958f2907ea 0x1c743508885078e 0x235c5df85a3123e 0x229442c891f0e3a) (w 0x297a42cd013117e 0x23d44c348858a9e 0x220c80d48f58d8a 0x2ba41cc4a5f92a6))) (q (q (w 0x220c4158f7107ce 0xe8c3734ae9878e 0xf1c5748813110a 0x2ba60648398910b) (w 0x153c2c684c51109 0x5dc03b813914be 0x2e9a442ce4502fa 0xc543988243176e)) (q (w 0x144433b840109d2 0x297e2c684c71c76 0x17bc7d88ae9037d 0x2fdc418888d1262) (w 0x171c7be8a5f0a8e 0x406c4614ae9878e 0x2ba6574885b177f 0x10042748731174d))))))) (q (q (q (q (q (q (w 0x16342638e3b1466 0x2ba47d8c54f1902 0x5dc0408139027a 0x2214722807f02fa) (w 0x9c7ba48858b8e 0x228c2698fb1102a 0x1634027901b1152 0xf1c7fd817d02ee)) (q (w 0x221442b888f202e 0x2cb2442c5c70a0e 0x3914574c819074a 0x2214448885f06d6) (w 0x28ba442c8590d4a 0xb0c11786870a9e 0xfd44fa86e71062 0xe9480d8fef1ee2))) (q (q (w 0xe9462588729eeb 0xf1c7ba885b1efa 0xf1c7e84f758386 0x70c7ba8857102a) (w 0x217c1b58ae89eeb 0x1a9444281c31eea 0x75419f488590b2 0x22544954ae983ae)) (q (w 0x13347ed4f75917a 0x153c4a588ff1906 0x3dd27e8c58b0b1e 0x22544984f759896) (w 0x3dd47d88c4b1186 0x23cc3144fdb8b8e 0x1ca473c8a5e8c53 0x297e7d888c311fe)))) (q (q (q (w 0x75465b82890c51 0x1a1c7e383d714be 0x181430a84870dd2 0x171c36883a51fb6) (w 0x9ac2c64629878e 0x4f43148fd084d7 0x5f40bb80810272 0x18a638886d100fe)) (q (w 0x2a4c494c9290ded 0xc5c18a8b090ce2 0x3ec47fe80270f4a 0x39342c6804f098e) (w 0x3fec0be81770b16 0x223c80b88a31152 0x1c443148893113e 0x18a644285c70a0e))) (q (q (w 0x23543888fb111b5 0x5f40bb8081027a 0x171c314889100fe 0x2c247b94629910a) (w 0x32d47e34a5f862e 0x185449586e903c6 0x32d645e8f751896 0x3dce7b982f70629)) (q (w 0x252c625893103c6 0x13a45d34f758b8e 0x239a307c5890c1e 0x19ac3338b7d1612) (w 0x1fcc3078587171a 0x1c8c39887290f6a 0x199e2a78c810e4e 0x7740f081e31b02))))) (q (q (q (q (w 0x3dd42a78c8114be 0x403a3f9c5c70da2 0x150a5c6c2330876 0x19cc27485ad0906) (w 0x1b443318fcb1466 0x150c7e58ab89eeb 0x3dd430a86191096 0x1ed43ed860f0b0e)) (q (w 0x1b4439387230e62 0x218c7bac0230c1f 0x230c6258b8d116a 0x22e445687ad102e) (w 0x2b1c2e38cb50fe6 0x32d617983428fe7 0x4e409e81730fe5 0xf1c03f87110386))) (q (q (w 0x1fce4428629074a 0x13ac7edc4a51c75 0x153c2898517137e 0x3f7e2e386d11906) (w 0xc5430c8e7912f9 0x252c49881e3112a 0x145c7e589be9ff7 0x312c7fd50078a9e)) (q (w 0x3fee6c38729200e 0x3fec27582f91d05 0x144c27590069d07 0x1ff2803c7ad1186) (w 0x153c0d58831015e 0x3ec0b18513031a 0x3a0c07984eb05f2 0x2047ef90071ff6)))) (q (q (q (w 0x70c1d287f302f2 0xf1c2e3807f0e22 0x199a079c8850c52 0x297c0ee81e103c6) (w 0x153c368813d02e6 0x26fc04090008ccf 0x199c0bc85130a2e 0x226c7ba87ee8ccf)) (q (w 0x224c2e38c4b171a 0x50456388a3113e 0x141c80b8139027a 0x1fce1d281c3102a) (w 0x9561b7802704a9 0x258418a83130c86 0x25f44df805309d6 0x1fcc0bc85130a2e))) (q (q (w 0x405c38888a31152 0x3cc449889f111e 0x3ce31488850a0e 0x236c2a7807f0ccd) (w 0x22ac46888d50e22 0x18a407981051122 0x32d2079c5c7110a 0xe6418983d1045e)) (q (w 0x18a635083890746 0xd0c317822f050d 0x1bec44a83af108a 0x1a1c35b86c90c2a) (w 0x20d441b86e70dd6 0x196c42547f38d42 0x40643f948858c2a 0x214a3f9c8350c52)))))) (q (q (q (q (q (w 0x20d431487f31332 0x1e4c15d872c8fe7 0xe44549884b14bf 0xc5430a861b1612) (w 0x1b440f18895062e 0x2b1c6258844958f 0x18a480c8849106e 0x214c41c88350272)) (q (w 0x4e43f98711109a 0x2e36079883b1072 0x1fcc19a85ef0bcd 0x1fce2d186a115da) (w 0x26fc31c85ef0bc1 0x168c3f9871110a6 0x108c18a81e3108a 0x40645c6851712fa))) (q (q (w 0x20e441b883b0d42 0x78430840f381e6 0x1d7c393876f0fe7 0x2ba47ce47618ec2) (w 0x4cc0d64aed8d42 0x128c71d4b8d815e 0x19dc17c897d0a2a 0x3a0e06581be996b)) (q (w 0x3dd61e3886f1ee1 0x186433a840f0b61 0x3e760f18895062a 0x13c407480cb0029) (w 0xfc5768d9307da 0x28b452a862f0086 0x10542f78bc90b7a 0x24747ce89150b46)))) (q (q (q (w 0x208477887b11eea 0x5f403b80830102 0x4e431488e11132 0x28b2576c8b310de) (w 0x3ba7bac5a30bde 0x3e7606581bf0962 0x22642e38761038d 0x3f1a3b0c8b311c2)) (q (w 0xfd437389f5045e 0x87c154800a93eb 0x245410487711f8e 0x7840f182490e4e) (w 0x1d8448e8f7305ba 0x4f41e38aed02e6 0x21bc47089190272 0x22cc2e3889900fe))) (q (q (w 0x3dd448a476181e6 0xc540ed81e315db 0x171c0bc8081196a 0x2264459876100fe) (w 0x7547e3476181e6 0xd0a4fac6e713ea 0x27d431481d703aa 0x4e41e386298d42)) (q (w 0x402c4114f738e3a 0x32d418a81e31812 0x3dcc0bc80830102 0x32d603f871d0b8e) (w 0x4e41e383a513e9 0x302440b49f58e3a 0x32d44fa81790106 0x1a146b149f58e3a))))) (q (q (q (q (w 0x19aa65ac71d0dce 0x32d27b9c2930516 0xf1c3148d2f074a 0x1d844fa888f0e3a) (w 0xfcc16083f88c53 0x1c743b0c3a50583 0x217c1b588cb13eb 0x3cc42c86a50c52)) (q (w 0x12dc25785968c53 0x386411786530bd6 0x2114317862d050e 0x185436486c7112a) (w 0x20e43758fef0dce 0x20d438e86a1106e 0x18a441d83a51086 0x381c12d40f381e6))) (q (q (w 0xd9438d86ae8b2f 0x168c0fc8abe8c53 0x17944ba86e48d5f 0x258437b83af0c72) (w 0x1a842a78feb0cde 0x76c25c85968dcb 0x1a2c4ba831511e2 0x101a2cbc22905e6)) (q (w 0x165c4788b45013e 0x1a840eb868b060e 0x21660298e3a8b2f 0x5e2478c1391bcd) (w 0x97c03b85971642 0x1a8459b871107ca 0x3cca2cbc34d0452 0x25d6350834d192a)))) (q (q (q (w 0x165c45986e51185 0x17dc4ba8f010452 0x3cc350834d192a 0x2c8680d88da8b2f) (w 0x3dda2d8c0290b61 0xaec12a4c958e3a 0x25840298313062a 0x145c4be89bf09d6)) (q (w 0x34dc46d854f0a26 0x956468810502f2 0x342437b8a5f0721 0x19c433a82f71526) (w 0x183c0f48b71062e 0x234408286d1119a 0x183e2a783a511aa 0x364c0dc81211785))) (q (q (w 0x258c6b384f10332 0x2a4420a8a551326 0x2e3446d860f0b46 0x70c40c83a51a6e) (w 0x4e42fb885f0b8e 0x232c12a8141027a 0x1e94494460f992a 0x3ff458486711526)) (q (w 0x9c2638317062a 0x3ec42c6858b1c9a 0x217c59049298a9e 0x5f449488d492c7) (w 0x4f40a089630c1e 0x234464a88cb04aa 0x171c2cb81051156 0x24c7e4425581e6))))))))) (q (q (q (q (q (q (q (q (w 0xc4a2cbc5f702c6 0x1a2c705460f85ee 0x108c31c83af0bd6 0x144c28b89bf12c2) (w 0x20d478049298d42 0x210c80c892892c7 0x214c1a6822912c6 0x20ec11488f112ea)) (q (w 0xc22079c0f304aa 0x50c71a86391d5a 0x395a12ac143068e 0x2a343bd434789d6) (w 0x87472b877109d6 0x9c0e5829106de 0xcc46388a190566 0x41417a89cf1b92))) (q (q (w 0x3eaa478c143064e 0x3d1c4df49298e3a 0x25d65348e0512c7 0x171c49488b30f5a) (w 0x1a146ba4a5f8286 0x2c8638e8a919a9e 0x297a5e1c12110c5 0x3cc11d88f10bee)) (q (w 0x23c442d8bbf0b8e 0x297e07985c70476 0xbd44e78c9d11e1 0x401c4594bbf8286) (w 0x72c37688bd1252 0x171c6388bbf0286 0x1c447578ae49253 0x20440b89291186)))) (q (q (q (w 0x2efc447885b0106 0x1a9452f836b18e2 0x24a607983270b8e 0x23e2562c1211589) (w 0xecc1a34bbf8242 0x41470e8e050a26 0x25d21a3c143064e 0x6f24bac54f0286)) (q (w 0x12cc25882cf1d9e 0x32762fb8974992b 0x350265acd3712ad 0x13ac7c14d418d26) (w 0x4142a783b10a26 0xbd4198820f064e 0xe946258ff29d5b 0xbd452f8929114a))) (q (q (w 0x32047564a5f81e6 0x297a756ce1d0a9e 0x404c45f4a5fa026 0x2112494c92914be) (w 0x20dc55b8a5f9eea 0x21145b88e569d5f 0x1be43178059056e 0x264c51c832f0dde)) (q (w 0x1adc11d8e7f075e 0xb0437386eb06d6 0xc9c0828a190712 0xb0641c82f5106a) (w 0x214a73fc71d1e1d 0x171c38e901b0582 0xb0649480f3106a 0x10cc53e86331c31))))) (q (q (q (q (w 0x1bdc31c85e10bc6 0x19ec35b86c90d8e 0x17dc37386eb1fde 0x76c75788430a9e) (w 0xb0450c8389139e 0x18ce07989291072 0x20d4319901b10a5 0x258412946339252)) (q (w 0x17428b42538a9e 0x29f60a383310d93 0x1dfc39787731ddd 0x17dc12983b30f06) (w 0x2dc453e8ab7106e 0x153c5848f75108a 0xa44319871110a6 0x210c4e781db1432))) (q (q (w 0xc9c08285c70582 0x24a441c82f51092 0x2ab4422425381e6 0x18a441b82f51cda) (w 0x94c38d883901e6 0x32fc51740f39252 0x94e34186870d6e 0x353a160c6b71946)) (q (w 0x7c20246298d0a 0x108420d84790036 0x38b455c81d08c67 0x2cf20e8c7bb0fc2) (w 0xe94314c6e70c52 0x5040b78fb09253 0x24a2517c113022a 0x3dc2494c0f30222)))) (q (q (q (w 0x6b4153896707a2 0x6c46f342a7874a 0x21bc0d8c229069a 0x2c7c4c086e89573) (w 0x2ae41d28ca39896 0x3cc08888cb074a 0x13fa55cc9290e3a 0x28bc65fc51309ce)) (q (w 0x38b62a781110b8e 0x163265fc54f197d 0x5bc7788fd103a2 0x38b44798cbf0282) (w 0x1bb408885c70da2 0x2ae42a78113022a 0x3ea20e8c92901e6 0x4440d849298282))) (q (q (w 0x215255cc3a510b6 0x1c7409586e7054e 0x8bc129412b874a 0x2c41e38e9b167e) (w 0x94e0d68c4b102e 0x22cc3d683a50386 0xa9e2e3885b0256 0x1eb41538a6f04a5)) (q (w 0xe9455c812b1166 0x3cc08885c7117a 0x7460e888ab10b6 0x294a095c1110255) (w 0xa9e363825389e2 0x140c5628417107d 0x145c2a38ddf074a 0x376c02e84e714d2)))))) (q (q (q (q (q (w 0x41411d8e570096 0xbd40a18331064e 0x1255ccdc90766 0xfca002c1e303ba) (w 0x34344104cbf8e3a 0x6a412581970106 0xfbc107897305a2 0x41444c891910de)) (q (w 0x3f6a65fccbf064e 0x153c53489bf14fa 0x2ae41b583a5197e 0x372419883af0762) (w 0xbd419381430222 0x18a265fc113022a 0x3b62314c3a50e3a 0x3a6e1f78e2d85ce))) (q (q (w 0x3cc0e885c7197d 0x38143648346997f 0x44431443478286 0x1b2464e88b28d93) (w 0x27d642d89f48d93 0xebc64ec3a51d35 0x1eb453a8e1d102e 0x1eb642d81430222)) (q (w 0x223c3d689f51165 0xc9c65f86c906d6 0x404c07985c703a2 0x41417a800483a3) (w 0x18a44914005864e 0x3cc0e881111a6e 0x22340d88ca28d93 0x139c4c647ad874a)))) (q (q (q (w 0x26360258ddb0ffa 0x29d41b58c9d1061 0x2b144c68e570476 0xebc1d288ff111a) (w 0x50c17a83310566 0x171c3d688db1b92 0x44c08a81d10222 0x2162364c6c901e6)) (q (w 0x1eb628985150a9a 0x2f6a364cd370d91 0x1c4c794449d893a 0x2cf436384970bda) (w 0x35a43738fef035a 0x1a4c368899b074a 0x3cc08886c9111a 0x1c346d7471383a2))) (q (q (w 0x230a364c6c90e26 0x74636481d11a6e 0x154c389c4e90a25 0x10446f9801a90b3) (w 0x237c27f850509e2 0x210c41a80f30222 0xfec08b48df83a2 0x45c0178310822f)) (q (w 0x8cc20b880c931b 0x1ba434282c10a06 0x6c45628c4b163e 0x20d40798111074a) (w 0x78c52f41b183a2 0x153c0d842c183b6 0x6c60e8885311be 0x88a4fac4eb1ab5))))) (q (q (q (q (w 0xa844df8b3f0272 0x24c2f2825b0c72 0x6b42fb874f0456 0x10ec1d281a9032e) (w 0x30f432e884a8447 0x312c53d8845163e 0x8c4068223106e 0x4441d28ac5022e)) (q (w 0x744426883501e6 0x20ec17a8a7d13ea 0x214c46f854f0362 0x144a079c1d11072) (w 0x52608b814909d6 0x28e20d8c0f5022d 0x406a111c3b30416 0x237e07981d1106a))) (q (q (w 0x53c6fc4a5f8252 0x28ac57e4c9d86a6 0x1d626080749947 0x2d84574839914b9) (w 0x377c38e834f0a8e 0x1d42f54a5d8ffa 0xd3c0c44075887e 0x104403a801a887f)) (q (w 0x1d635082330122 0x1a8403a8e7b14b9 0x13c427986890a0a 0x237c52f815509fe) (w 0x8cc7648b5880eb 0x1d40aa834f16ea 0x314075407591be 0x18a652f862894bb)))) (q (q (q (w 0x297e24684b30035 0x27d45b482b30f09 0x13ac0a289e30dde 0xa4417a8ab712e6) (w 0x2fc2574c9cf1432 0xbd45748b69828e 0x142c39784f895d3 0x2c2419786ef041e)) (q (w 0x2ba41d88c5f194e 0xbd44e78ab703c2 0x254564883e841f 0xc3c12582dd1042) (w 0x24640b683fb041e 0x60c03b8d7b1132 0x28940ed8aec812b 0x35ec44c80950622))) (q (q (w 0x25648e812905ea 0x2540a68e7b107d 0x2540a98ddc812b 0x22cc49188cb0252) (w 0x1d603a88df0c52 0xc5a04ac111170d 0x83e0f188c710c2 0x142e17a898d1431)) (q (w 0x2892314c1291679 0x13c427f486185ea 0x2bb634e9014931b 0x311259ec36710a5) (w 0x13f25c3c31705f2 0x47c4014bf189e2 0x19fc346833a997f 0x25604a88ae9ab7))))))) (q (q (q (q (q (q (w 0x3e740dc8a29037d 0x50c53a4a298192 0x377658188c29af7 0x22ba6fcc6c71995) (w 0x3b4c2814e9b881a 0x19422c4eaf8b86 0x25a609789689e53 0x248a400c7731001)) (q (w 0x84455e4f479a6e 0x3dde20284fc9ee3 0x47c6db84790036 0x166c7e28685025a) (w 0x23f26dbcf2f1202 0x4444804df99bf2 0x32e2797c92b1efa 0x22f41cf89e71772))) (q (q (w 0x279e4518df91e5e 0x35d261bcc3711f9 0x3ebc5074f2f8d8e 0x33f46db4a0f8d8a) (w 0x1a5c1a886b09b6f 0x26b61b289ac9f07 0x2de63638b7917e1 0x6c7d4c4790811)) (q (w 0x2b2418e86851f46 0x1e0a18ec63309fa 0x15cc6454fa38762 0x246c53d4fb18af6) (w 0x13cc68a491b822e 0x29ee73d84ff0306 0x14140a9814d0809 0x31927e2ce7b14f6)))) (q (q (q (w 0x4a47e24c658b3e 0x3f2620a8eae9f8b 0x22743148b0301e5 0x228c37386b715d6) (w 0x141c4cc8a9f1152 0x25604a8f7c8c53 0x24c430a86851bba 0x18a44cc86eb0dce)) (q (w 0x18d45dc84fc8c53 0x153c37d83af1ce6 0x1b9c35b86850dd6 0x114a314c3a50c52) (w 0x271405184e71e8a 0x39ce09485029333 0x3a7410889e3022d 0x286453982f516d2))) (q (q (w 0x27d408b4f458422 0x3f4620a8bf0822f 0x344c4184fdf9a8e 0x116a5a8c95316a2) (w 0xde41da4feb8146 0x2baa7f7ca1115d6 0x1194508860117f6 0x3fce0aa8b7497f7)) (q (w 0x2942644c6b71911 0x1b9a7fdcaeb0cde 0x10547394cb99972 0x18a654886289ce7) (w 0x22f44268c6911a9 0x2e9c3d38fee9523 0x401e1088600a003 0x22f446f8e9d126d))))) (q (q (q (q (w 0x844734500b909a 0x114c21a8e24a01f 0x28c4cc8bf10fde 0x131420a8d971cf6) (w 0x9d43d150158b1a 0x2bac6448b5ca02f 0x1a0c3428fc89913 0x3f265ae86150dc6)) (q (w 0x18a41d28be51245 0x3a8e751849097cb 0xb4469c501b8412 0x245c31d8fc90df2) (w 0x1b9c31786b700ea 0xe94314891d0dd6 0x403a373cbe50dda 0x1b9c48a4be58c76))) (q (q (w 0x18544598685012a 0x22646b48b031aea 0x55416240958c52 0x26fa162c12f0692) (w 0x18ec5f58a510a1a 0x14361f6818a8693 0x4a458f88790dd1 0x1dd43d14629874a)) (q (w 0xacc0a18fef0432 0x2be450889bf0852 0x1ba2373c63b17d6 0x6b458f87091512) (w 0x227446f8879826a 0xe9431488370dce 0x1c444548a9f1146 0x226c2bf80950a0e)))) (q (q (q (w 0x2fd45a987ee94a3 0x2c0e63b8bda9513 0x346c06283ed01dd 0x2d4e1ad8d04963f) (w 0x78c5128b87118d 0x2e1e3888930918f 0x2ac2682c0811de1 0xb9c7f04d1b8102)) (q (w 0x297407780b30162 0x2e343fe808d018a 0x162441884c5158a 0x34e61d2888d1a2e) (w 0x18f44cac4251329 0x2eb609a8bac9ad3 0x20c46b4893d11be 0x214c263858d0386))) (q (q (w 0x2d445d688c29f93 0x2f6c581861903c6 0x1c8a7f0c94b0da2 0x3f1c3c982091872) (w 0x186c17b86e90722 0x318c33c88c70c2a 0x230c49e81e30b3e 0x236c1de8cad01e6)) (q (w 0x16c09c8143027a 0x13a429685110a26 0x34e47e48fe108be 0x1b446418853074a) (w 0x1c446e28a510c52 0x30fa61cc57f012a 0x2f6c2c585890386 0x389c4ca4c3f9b8a)))))) (q (q (q (q (q (w 0x20ac5d680f3126e 0x2656426826b0386 0x78c1d6848518c5 0x2eb407988bd126e) (w 0x294472681c31056 0x29025d6c629109a 0x318c2e786791fee 0x22f449b81e30b3e)) (q (w 0x50c46a8cad01e6 0x38bc51985130576 0x30fc27486bf1412 0x1b444268995175a) (w 0x2543888a510c52 0x265661c8c810afe 0x336a43cc3a510f1 0x3cc423863b16ce))) (q (q (w 0x2d9e38883a510f2 0x2b1c457811518dd 0xe944428cdb116e 0x1eac43c8c8101e6) (w 0x1b445ed877d0b12 0x2d9c64087111b8a 0x29443148c39132a 0x1f6a442c57f012a)) (q (w 0xb5416d86c10e5a 0x162433486f70a86 0x1b4444284c70c82 0x265461c8c8114a2) (w 0xe945178ac68a87 0x38bc64080f313e6 0x1afc57584e90a26 0x26545b3871110f2)))) (q (q (q (w 0x25452886291872 0x4f47e548858afe 0x19cc519851300b6 0x2c0c24181e50b5a) (w 0x133430c85890cc6 0x2d9c442854308ba 0x1b4461c8c81132a 0x15fc04a8a510c52)) (q (w 0x83480045439b8a 0x3a743008e2f17da 0x3cc45a89250c76 0x1c441d288791262) (w 0x150c493892b108a 0x25452886291b8a 0x3143a545438afe 0x345c4188b8d0ffa))) (q (q (w 0x28ec58188db077a 0x3cc461893d03c6 0x252c1d28879158a 0x1b4438888ff10a6) (w 0x15242a6854f0a8e 0x153c6418a510c52 0x15fc04a86d10a86 0x2542a1854f170e)) (q (w 0x32044a545438afe 0x1cc427585148e97 0x153c13548859de2 0x28441598fee932b) (w 0x39ec5e44a2f8c02 0x237a528c4151bd6 0x50c44e8891195a 0x1afc41b851315d6))))) (q (q (q (q (w 0x20543ee901509d2 0x9ac537858b0b1a 0x227c44985430da2 0x141c3888a9f1152) (w 0x39342bf80951146 0x2542838711153e 0xcac4df4ac78afe 0x1bdc15d86489607)) (q (w 0x258633789610c93 0x2fc43fe8f4108a5 0x39ec6cb80a31332 0x32424ccc831082a) (w 0x2d9e288851300b6 0x12ec096850d0069 0x2c7c22987fd0886 0x20c420a8d970146))) (q (q (w 0x10547f544bb8e22 0x1c4425d88310bde 0x1436388894a8977 0x2e824ccc7111331) (w 0x23407781b9032e 0x2b145f987fd019e 0xe947dc83bd171a 0x214c44688310286)) (q (w 0x266458fc1390e22 0x1f7429384e90a26 0x320c28684c709a6 0x26662628dc50da2) (w 0x1c9a53dc12914f5 0xbdc1da879f1a36 0x22f449b85c90cf2 0x50c46a8cad1896)))) (q (q (q (w 0xe9453d884d027a 0x16c09c82bb1106 0x29ee20a8ec68b93 0x17bc0ed8bd508a9) (w 0x9225c3c4151eea 0x50c778821f0102 0x1eec53d8b87108e 0x197c7fe842f0eee)) (q (w 0x108c02d85c915d6 0x38bc28885130576 0x1f7427486bf1412 0x13144cc8c8104d6) (w 0x1b446e2858b0b1a 0x15fc04a8543158e 0x131426984ba8b93 0x5b41fd8bdb0b1e))) (q (q (w 0x320c2a4854d0a0e 0x12ee2a7850d0da2 0x2340888e2d01dd 0x2fcc3fe81770196) (w 0x13147dc8b8d163e 0x2f6c68b858f1062 0x23fc1d282a7158a 0x1b443888853111a)) (q (w 0x15242a6854f0a8e 0x153c641850d0976 0x15fc04a86d10b92 0x10d426144bb8a86) (w 0x2ffc5628bf30ffa 0x1c445a883a5054e 0xb4431c854f0a8e 0x163c243866b0cc6)))))))) (q (q (q (q (q (q (q (w 0x39342a78c83099a 0x25436884bb08f6 0x389225dcac70afe 0x2fca286c4e109b6) (w 0x2fea2e4c4e109b6 0x18ec803895b1c5e 0x266653d85428fbb 0x153c575866f0fb9)) (q (w 0x1f742668bec8fbb 0x3e723eec54f0c76 0xb9c289801b0272 0x3b6427384f10796) (w 0x2e845b64ac78a06 0x28ac57e819d032e 0xf1c515c1630372 0x2b1c09a900b11aa))) (q (q (w 0x3ee4401808d018a 0xe944158b8d158a 0x228c441854f0386 0x141c3688c83109a) (w 0x10542bf80950e22 0x236c1de8a2a963f 0x3cc461893d1d3a 0x2340628ac7026a)) (q (w 0x2e345628fb90ffa 0x214c0e183a51062 0x1c4428388a9111a 0x28ae20a857f012a) (w 0x8241d781391945 0x18ec3008a11137e 0x2b1c09a80f3113a 0x2e343f7808d018a)))) (q (q (q (w 0xe9440a8ac51f72 0x141c42b88370386 0x179a5a8c4150afe 0x140c21d82310cfe) (w 0x7ec09a880d167e 0x3dd42f788df03fe 0x20d44238ac50b46 0x50c7564231882a)) (q (w 0x23456381110cce 0x2e34562880b0096 0x21dc41288b71f72 0x1d2c6e2841501e6) (w 0x199e1d282310386 0x2cfc4048f87119d 0x16e40ff81430846 0x144c288862f03a6))) (q (q (w 0x139c27986e90646 0x392433f86850d1a 0x199c09a8cad0a06 0x2d441d287dd0462) (w 0x28ac3a58dc5082a 0x2543888543163e 0x8c625d89990afe 0x130c17385ef0ca9)) (q (w 0x23421a80ef08aa 0x2e345f987fd0196 0x20c456285c91f72 0x214c0e183a5054e) (w 0x105411885470a9e 0x150c2bf80950e22 0x3f5a118c9990976 0x38ba25dc4230a1e))))) (q (q (q (q (w 0x4b465f45438c76 0x199e0948ad28b73 0x105405385fd08b5 0x266653d86288fbb) (w 0x22ea23bc14508ed 0x295245dc6050c0e 0xb941cc4a2b8d12 0x198c2438bda85cb)) (q (w 0x45408987308733 0xeec1b78a19158f 0x2c7e19381050f4e 0x163a5a8c4db1ec9) (w 0xeac50143998732 0x250428843ab826a 0x2f6c274852d1c5e 0xc2c17a80f3108e))) (q (q (w 0x212419381050da2 0x153c726858b04d6 0x9ae4cc8d3710a6 0x14b641c89c31f81) (w 0x2664118823b04d6 0x3934274849c84d7 0x145c289858d0b16 0x172c2d6449d8e96)) (q (w 0xe6472e848310da 0x1334133836f0b1e 0x1e7c3e08c830776 0x1ca439883f50566) (w 0x1d3c19883af0e4e 0x24f417a8dc90226 0x6a407988c3032e 0x252c44683a513ca)))) (q (q (q (w 0x12742a7854d0a92 0x5ec08881cb004a 0x1b44135814302ee 0x4144cc82310476) (w 0x2842135cd37064e 0x2134300863b1606 0x153c18580f3108e 0x14b44cc8d3710a6)) (q (w 0xe664cc82310476 0x173c71d811511e1 0x254a24ec05d094a 0x8c411d849d137e) (w 0x14b60a1851713ea 0x25063688c831bb9 0x173c4b088010439 0x14b44a089bf094a))) (q (q (w 0x17428982310476 0x1192252c1430a2e 0x10942c48663090e 0x26fc58f893d174e) (w 0x414185849d01e6 0x144c274805d064e 0x381470e82b30a2e 0x12763a589f50286)) (q (w 0x230c296c13513c9 0x1ee43bb4801911a 0x2bac10e842f1283 0x129424e88011a76) (w 0x144c159805d0cde 0x8ec70e8e050a2e 0x50c69b89990462 0x1724077449d8732)))))) (q (q (q (q (q (w 0x2e343fe808b018a 0xe9456282a705de 0x12742a3854f1062 0x8c413583990386) (w 0x3ccc118426b9a6e 0x3fec4264399906a 0x21141a48a90893b 0x2b8c1cf88471cee)) (q (w 0x214c80c88351072 0x8c411d89b70732 0xd264cc826b1076 0xc2c079849d108d) (w 0x40641cc88530692 0x20ec118823b136e 0x1152079c26b1332 0x17421a4c5fd082a))) (q (q (w 0x200a1ccc6730a12 0xe945628efb0266 0x220c1a6881d078e 0x1276135823111aa) (w 0x18ec3cf8e2f0f01 0xe941f744a5945e 0x20c41a689c385de 0x129446d8a03877a)) (q (w 0x393424e84c709a6 0x8c46e2874b0b1a 0xfba548cd3704d6 0xbbc05283c705ca) (w 0x131449b8a6f104a 0x233c43b834d0b1a 0x237c13582311522 0x7a42d842e59332)))) (q (q (q (w 0x15345ed45b19562 0xe945864a6f8a92 0x163c53784870cd6 0xef447f894b0da2) (w 0x270c4184a6f8a9e 0xef44a98a6f09a6 0x8c469b88db069a 0xb96172854f04d6)) (q (w 0x8c44e1c3591f81 0x17f451642e585ca 0x2a460ae8fec94df 0x2b8e01380290b69) (w 0x237c467863b17d9 0xfbc262835911aa 0x22c062899301de 0x236c404854f05d6))) (q (q (w 0x34dc5c68ac505de 0x8c442f83a51032 0xb940e1826b1332 0xef454042eb81e6) (w 0xd341d28ffb1062 0x9ac1188d37093a 0xbac07982e50386 0x153c5fb8a02893b)) (q (w 0xd3454a485f8a8e 0x217c24e8825074a 0x9ac4cc823111be 0xbac07982e50386) (w 0x3ce11882eb13fa 0x365c20a8fe708ad 0x2ae2118c6af014e 0x9ae08881150226))))) (q (q (q (q (w 0x8c67ba81d30461 0x110c00d8a2b1389 0x1f745f88457095e 0x1022172c415014e) (w 0x93c1a142eb802a 0x93e345867d067a 0x12760e981d914dd 0xbcc3468e990629)) (q (w 0x8c40fb88de8d5f 0x3ed475741f79eea 0x27f629b8e6290bf 0x83436082db202d) (w 0x18045758c89145e 0x28ae0968a0a9407 0x1652517c8571f89 0x22a43738a958a8e))) (q (q (w 0x1c744518d371136 0xc7255cc0f31132 0x2ae420a8bf119fa 0x20dc07988990e3a) (w 0xdbc4634ab9945e 0x31a44b888b3194e 0x2be4717861b0c32 0x18ec66d8beb1762)) (q (w 0x84c48e8919190e 0x245455c80f3012a 0x29ec079884301e6 0x3ada581c0f31086) (w 0x12943608ca706ea 0x38bc30d861912e2 0x336c5f58ba515f2 0x35a42cf8c870c76)))) (q (q (q (w 0x238448c891d122a 0xdd604a80f31572 0xa4c3e584d50495 0x120477488870f02) (w 0x18ec7178b5d0cd2 0x6fc4fe81b8894b 0x20fc04680c51f3a 0x2b147dc8b8d1e06)) (q (w 0x3a7446583c7074a 0x2f9226ac0f305a2 0x22cc45088cb0286 0xb4416e882109aa) (w 0x23843688c87094a 0x13562d380f31232 0x2523e5c4f11515 0xdd4079891d09aa))) (q (q (w 0x36da04acab91606 0x36dc78743758e3a 0x4a442244d58e3a 0x135626a80949143) (w 0x6a4b8ccfd13cd 0x32e45dc89e799fa 0x1ff46ba839f0d8e 0x18ec6e38c8893fb)) (q (w 0x5e42878a029517 0x2a2c66d82410c0a 0x18ec5f58ba515f2 0x3eac091813713fa) (w 0x44455c8f7d1a6e 0x25426a89711202 0x12946048b6e8483 0x23944938d371262))))))) (w 0x3cc36889710482 0x1c7404a84d51572 0x241812a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,8781695141208258961583),(5,9335178527110239469730),(6,1805979735667294212),(8,77075810226505036154028182),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,657604719426961424),(26,936845489248256133),(34,7342691439533838475398),(58,9372085527155850346583),(63,391835709247488007),(66,885524789128048197636),(74,9335088452367905775703),(105,508950742452011053),(106,101166278189191),(121,16979337303),(130,1491011),(133,9187550532977523703905),(134,8560253110688288637014),(139,28412966742123786121822212),(147,11342651542),(149,1139534413065109525),(164,28412966737620186494451716),(168,1062975419496824969),(180,319781964573900807),(205,137453853434003),(216,108099036849946628),(217,136904567349432),(224,563000534983155732),(226,62128782958640),(228,140204713033911),(229,391843405828792327),(230,139104933036185),(231,92919001415813),(232,9335092931777203462169),(245,10773132750418941878276),(246,10773348923201055662084),(251,9335097463419545395287),(256,810742502202318980),(257,1026915284316102788),(258,1026919682362613892),(259,1026919682631049348),(263,55529364168745),(265,463926292795170823),(268,10846928735012546469894),(269,10847144912193109426215),(270,10847144907794660253702),(271,10847144912193109417990),(273,571987392802971689),(280,1044962122512277657),(282,819750800968704134),(283,1035923583082487942),(284,574473698252265855907775185030),(286,56630687752199),(288,9335088454566929031255),(295,8375677594009993519254),(297,16779034843),(298,70126220505415531538866201),(306,1761301),(309,5131868091844309376190491232772117),(312,81917307691044),(314,1806001728584532012),(317,1012666085185398941849200246788),(320,828755250437603461),(322,563003284902903825),(323,102266259734690),(339,16980361435),(346,30239925592079),(351,1135007721545826428),(352,8523080338336983064600),(354,1107986125795115161),(368,8560320698774741164228),(370,76473118415829319271391385),(373,65894242622850079749456006),(385,508950742586228783),(388,391851654649405465),(396,3468379737510098706453),(398,1153060608197476558),(404,4501446951832817950759),(411,91816603738182),(412,855785096552431766),(414,1022421581367271574),(416,2804215876716876439558),(419,314467601055266492132563820548),(420,1031438677166071944),(421,936832844864536709),(427,136901479833748),(431,136903627546793),(441,441397847553171511),(442,139103523578009),(449,1108009767241474203),(450,563017031214342189),(451,1022421581635739802),(455,283753167957860360),(457,17114800360),(459,1153060604170485913),(460,495452590235639891),(461,1153061704487477410),(467,103915996954786),(468,262470492332655769768214151186),(469,139103590326441),(470,463926291520200745),(476,174830805049398),(478,12818825270),(481,140200551743650),(486,1148557005549920418),(488,105015642783906),(489,1148522920622260386),(490,140202632241302),(491,1040432131183337622),(492,9445881510650212442287),(494,1148555359436914863),(495,999908531435126919),(498,77682560532580239504883874),(509,548888),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124809201172684),(519,178125984538628),(531,4575269945379467411500),(533,1468229559387799623),(534,1468220762757849094),(535,1468229558850871302),(543,100615582826632),(545,1035945575865442438),(547,108314513014917),(549,563012081197621296),(562,15053020595190753755202),(564,923326993851793540),(566,549493036447842323),(567,932334193106534532),(569,441403896880578610),(570,986377388634980484),(571,14647106643980540108804),(572,119860593524899),(574,486444291670548557),(575,563017031214809165),(584,423386197419933721),(590,15369314467),(595,38387453479846891496267846),(597,136905707946153),(605,574467049602587974962543591449),(609,1071978770998018193),(612,436900846203306001),(615,56631426015279),(619,1513271053555212304),(630,1751949738842415122),(634,140202431144134),(635,122060220588179),(636,1000293939306824141793743487026),(645,2213857015963320467462),(646,981899629007347752),(652,9076653871010986516646),(654,122060220711062),(657,17114521735),(658,9076838537839242788999),(662,12148088994),(664,15053110685878018891834),(673,572019281995980887),(684,17614218290707897049534109230584750124),(685,311992929939422362203222278210),(694,67627347927078),(715,1144041311227420807),(720,213861857525859),(722,15436906723),(728,3726683684792017559557),(731,77380587633867778822865093),(732,84122639843440),(740,1144034166146474110),(748,131407277514926),(750,130857387729111),(751,98410317651988),(754,1071984270166769830),(756,8523422683936004055175),(768,572019281996005414),(769,572025878461669447),(774,572025877991931983),(775,32989308690452),(776,88859811120683203371794438),(777,184661330094096391),(787,2271899778577775274351287710793772),(788,16980410521),(789,13429788191944442740780),(793,125908712800453),(794,130307430383788),(795,138554371571884),(804,906210496653181138927253831743),(805,9187523484987318648886),(806,13503584176538181550126),(810,139654017630382),(811,131407076245678),(812,139654017433774),(816,68726724976693),(819,12349415577),(855,125906094301220),(865,563000534513369133),(868,76473081297118850762317849),(871,1144052860663316666),(873,37782953708079925550268453),(882,70126220757660545743331415),(883,314470925933374897527980359705),(887,47832917008403),(896,15101255863),(899,1153061708313116862),(900,125355601207437),(905,51683154124822),(913,1751936540138848260),(914,122058542596243),(915,1769950938648330244),(916,1787965337157812228),(917,1153024871049322663),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(921,7748447747163028619411),(922,391858250309730311),(923,3252489),(924,3318025),(925,3350793),(927,3219725),(928,3318029),(929,3186959),(931,3318031),(932,1765480327390117934),(933,17046528094),(934,3350805),(935,102266461036706),(936,3252503),(937,25994340335139282386731012),(938,3350807),(941,3318043),(942,3350811),(944,140754468405410),(945,3318049),(947,3219749),(948,3252517),(950,3350821),(951,3186983),(953,3252519),(954,3285287),(956,3350823),(957,1769972931565568044),(958,14352044320389790793794),(959,1783483730447679532),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(966,3285297),(968,3350833),(970,1876183),(973,3350845),(974,218259904036963),(979,3350847),(980,9335079445719481229480),(982,252569087675446006927650267140),(983,218258158952452),(985,3187015),(987,3252551),(988,3318087),(990,14794766178158820032578),(991,14942340130748496445506),(992,14610298737421724516418),(993,1824007332880343058),(994,1787978535861379090),(995,1801489334743490578),(996,262472305868950137102397882384),(997,2089179),(998,3318097),(999,17613609726801645310645872814238875652),(1000,224307217989731),(1001,27204004155144888637243396),(1002,216060880781411),(1003,16913375373),(1004,1639378441399312433),(1006,125908041408665),(1007,3318109),(1009,945865335302799494),(1010,140754467790909),(1012,3187055),(1013,3219821),(1014,80273342496875),(1015,756685010740740136),(1016,1026900988382969956),(1017,727939572700690847966047551493),(1018,1134987379439861884),(1019,3285357),(1022,1143994578694602878),(1024,139649319157812),(1025,80273342496880),(1027,963850593599782998),(1028,819735405523927094),(1029,1035908187637710950),(1030,684627416702812184),(1032,15906668685),(1033,8523251547150365327510),(1038,12282306695),(1044,2150158270771006118243477641109550),(1049,5839020087),(1054,136904097587350),(1055,1008886589873487968),(1061,9335115454171709292638),(1066,16845930644),(1068,69825095983126),(1070,140204713124024),(1071,584376917884746612275928268968),(1072,454896551404675113),(1073,810728206269186100),(1075,9445579743636588085393),(1076,140204511797470),(1078,15053034108739421585474),(1080,9933258813),(1082,84122707066889),(1084,139103523217576),(1085,101167217836179),(1087,68726724984891),(1088,68726255394893),(1090,123615875104352918053109764),(1091,307042076661112988414421516332),(1093,1153022671824224272),(1098,486444288650321940),(1104,125354325606424),(1111,486444289657053225),(1117,876624),(1122,1108007568822427798),(1123,3726584609449915523078),(1129,104466155225230),(1135,1139537711398584407),(1137,2150098844208105591415719610859524),(1139,2150098844208105591415721020260358),(1141,1117012568181407864),(1142,55617340021349719261298740),(1143,8560329705973257527462),(1144,30830818381368988665061396),(1146,140754603188397),(1148,1116972980930379896),(1150,1153060609606844620),(1152,140754468765844),(1157,55617340012335922936791142),(1165,20605184021130399021559869065257959430),(1172,391835709717291015),(1178,1013429776953229424),(1184,2679079),(1186,1013431969533247536),(1188,139103321890985),(1190,9408731281585072816228),(1197,463924093772251215),(1198,69827377741886),(1199,95118830026900),(1200,110621398472192531379150926),(1201,574473998380395573308752715798),(1202,17114603728),(1203,108313439240333),(1204,103366241173657),(1205,1153046311928823977),(1206,140202162667727),(1207,463909248217432086),(1209,21103644531929143198848045331077283846),(1210,70126220505421030774726681),(1211,572025879736934462),(1212,67624126308374),(1213,1013432525396541492),(1214,51682885394454),(1215,572010485164728400),(1216,2056340),(1217,140754468831380),(1218,34088551882774),(1219,140754603188460),(1220,17114521753),(1221,84122774044758),(1222,1794196),(1223,14094344325),(1224,141303955292256),(1225,12819202210),(1226,572010484829118496),(1227,92919001432200),(1228,2072729),(1229,141303955308668),(1230,140754200363161),(1231,12950091770787864870978),(1232,101715094208552),(1233,17114603742),(1234,2089185),(1235,140204713124072),(1236,141295700902008),(1237,1148519072331514006),(1238,17181909161),(1239,1148518522240049302),(1240,1148519072331612310),(1241,1049422284114919448),(1242,1062975421309026473),(1243,101708449775640),(1244,9076843046387410722982),(1245,127008023134358),(1246,101712878960664),(1247,572017632124526614),(1248,968383332164452484),(1249,16980025513),(1250,1720525),(1251,77380661434329030999867565),(1252,2535581007852477025574502607208514),(1253,14899929223),(1254,1679508),(1255,30240126828564),(1256,9335178504565552709680),(1257,136905774579798),(1258,1153058406153568342),(1259,16711606441),(1260,101715093651496),(1261,84122639663156),(1262,262470492037476332793191841836),(1263,140754200223928),(1264,103366442524819),(1265,47832447107091),(1266,99517145038996),(1267,1153045214296375431),(1268,10268885128),(1269,1761428),(1270,1148519072331612183),(1271,1134991228871409788),(1272,262474118076966323544475885574),(1273,1035926878865449012),(1274,51682885427219),(1275,135254360342663),(1276,1605779),(1277,1679507),(1279,7010591510958125162646),(1280,13154803860),(1282,1040433780048076953),(1283,9335065912380543484049),(1284,69825498669118),(1285,70126147096801536703266948),(1286,17114800312),(1287,1153061709319799009),(1288,572019281996005438),(1289,1121500773102272665),(1290,968375085894385718),(1291,563012082607030332),(1292,32989040254996),(1293,14430011540),(1294,1761413),(1295,84122707067025),(1296,135254830145686),(1297,69827377725500),(1298,454896551270432809),(1299,101165338525829),(1300,5152286701149666042906178862850184),(1301,574473397016998188673163010197),(1302,127558718603428),(1303,11275542568),(1304,1130473333042503774),(1305,572010484829143110),(1306,9150242661430939549736),(1307,2271904730338006202848682145497134),(1308,34088551882790),(1309,463926290647785513),(1310,9298203974172413624516),(1311,76171071437359852419358856),(1312,454892702644117542),(1313,14429904991),(1314,5172623582532897940802930366758982),(1315,563012082606932016),(1316,32989040255012),(1317,262474118076930293647676858374),(1318,8275532637455916043283586448203842),(1319,103912238432364),(1320,9335097462319832432793),(1321,137453853434066),(1322,1139538264443338957),(1323,684626311486185496),(1324,9224412492627606724791),(1325,74357498236005667501957255),(1326,936828446482432135),(1327,1076480171736342663),(1328,391847256132993049),(1329,1148555905367113890),(1330,423386198426705945),(1331,30240126844950),(1332,4685909891719534927897),(1333,9076626847213796294806),(1334,140749837828258),(1335,125909249368228),(1336,14698053772),(1337,22542538678277),(1338,436871705521209361),(1339,563017029805252677),(1340,828762948898201733),(1341,1876121),(1342,423386197420032007),(1343,12617998476),(1344,855787295642820753),(1345,56628540219439),(1346,4612194984565687418948),(1347,9408947493954839863391),(1348,7674638260566366494760),(1350,7181320242),(1351,136901480063126),(1352,1144014920800567422),(1353,69825297104947),(1354,17181712479),(1355,62129655373895),(1356,104465953169457),(1357,391858252256043033),(1358,14610298719827592028177),(1359,9371909852130196578344),(1360,122602056810528),(1361,247720521641435143),(1362,20771378196846996932004104412875571244),(1363,9224227824150620070042),(1364,77380661434359820144066734),(1365,1121513967375269942),(1366,140754200355045),(1367,950367834143244420),(1368,238708374114467845),(1369,1720341),(1370,1126035161940942995),(1371,454893802491289620),(1373,391851654179504150),(1374,391851654179504153),(1375,1044961022799282309),(1376,945853788350218387),(1377,1499283),(1378,1540243),(1379,15089733919008555704326),(1380,147),(1381,14698381460),(1382,563017031214735452),(1383,1720473),(1384,113260906021007),(1385,101166412406932),(1386,136900540309652),(1387,59380406312996),(1388,1212485),(1389,1044949475913932933),(1390,123315119627687931564097602),(1391,60480052420678),(1392,495452589698629654),(1393,59380405968901),(1394,9445881487010712273041),(1395,508929300297359377),(1396,2576128489248662452534512252690452),(1397,572024230469492830),(1398,1153061709319626935),(1399,9445809430516186022032),(1400,118210789040275),(1401,103915996954748),(1402,12685000866),(1403,140204511772897),(1404,60480052568102),(1405,136905708314808),(1406,7305658333200229924999),(1407,139654017376430),(1408,262473513614020486333089488900),(1410,495452588557656105),(1411,91816603738210),(1412,69825297096763),(1413,572019281996062758),(1415,828761847507263621),(1416,1153022671958966434),(1417,572024780225306694),(1418,99517749035161),(1419,17181712589),(1420,69827377872990),(1421,12349284485),(1422,563017031214735420),(1424,16980418785),(1425,101165338640517),(1426,9933234309),(1427,136904701681848),(1428,9445863504498040168623),(1429,6936804533563708219540),(1430,1153024871049216145),(1431,8781505959783715618961),(1432,9076843046387409543207),(1433,8523251547150365376687),(1434,139104999973052),(1435,1153060605110067362),(1436,1126004373065261234),(1437,1148519072331612326),(1438,1144051206965936152),(1439,1139506374780403860),(1440,4686036006804967432240),(1441,139104999973045),(1442,9076843046387410083975),(1443,32039854985043497856811012),(1444,572025879736934494),(1445,262474119626695511910847709250),(1446,8781690634858913120422),(1447,69827377856604),(1448,113811265822856),(1449,12617949337),(1450,9408695262138332397718),(1451,1044962121102721159),(1452,100615582826644),(1453,2023572),(1454,572019282331623472),(1455,999900284628361366),(1456,1153022671958958230),(1457,103365167186053),(1458,56631627399206),(1459,262474119405294048980687765580),(1460,391843407506776071),(1461,1134986279256465449),(1462,792725353370058887),(1464,454892702778163205),(1465,463893304023654407),(1466,101167352037526),(1467,101167351931028),(1468,1153060608466002139),(1469,69827377872958),(1470,14610330271413866733609),(1471,1130533264211607716),(1472,77380661402821424854696098),(1473,136904768676024),(1474,923334690366128264),(1476,553998283530739753),(1477,4612194980714644938793),(1478,12617654405),(1479,846777897163571333),(1480,563009333827960868),(1481,17614360175953655691944139750933315588),(1482,508960090381459488),(1483,2150190453584585897409895756611588),(1484,9445881522749001294014),(1485,68723436593188),(1486,91812442480676),(1487,91820294275113),(1488,102266460979345),(1489,14647012062339038109700),(1491,123314603042287727034376258),(1492,69826371133531),(1493,8275537589216073184804686313168962),(1495,508967237811044429),(1497,463901001544704022),(1498,1216014784571498502),(1499,7584178224),(1500,1153060606586691772),(1501,16980336855),(1502,968371786755506323),(1503,1116974630197821560),(1504,12617818245),(1505,810729855536627764),(1506,14647264289761727758386),(1507,3800452665381587591190),(1509,34088551653395),(1510,1107986675685277846),(1511,123314529255310332684501058),(1512,17114833111),(1513,68726725247027),(1515,1720501),(1516,1761461),(1517,37480611536681379444654146),(1518,37480611545690227966836802),(1519,463924642386993193),(1520,1153061706366836926),(1521,140754603065566),(1522,4685981958108659130390),(1523,9150553446643296927864),(1524,8523669571),(1525,572019281996062790),(1527,69822679752751),(1528,1794244),(1529,1144034165945630846),(1530,114361021636741),(1531,140204712902839),(1532,140754602655920),(1534,932341889620869256),(1535,981896880765149317),(1536,463924093772226582),(1537,1107989974220185750),(1538,103366375415984),(1539,7584178256),(1540,17181712529),(1541,135254830145719),(1542,140204243083414),(1543,572019282331623504),(1544,563012082607079492),(1545,138553766846531),(1546,16912310332),(1547,572025879736918076),(1548,3910984495093021786156),(1549,4612172457768168833068),(1550,76171477229691880917622960),(1551,2150158270771006118243477641134124),(1552,4649056922774018572332),(1553,8389484636),(1554,563003834994483255),(1555,68725651243067),(1556,1466516),(1557,15302303785),(1558,9150521906049252991096),(1559,846776246755074196),(1560,508963389318750249),(1561,1117010915222388856),(1562,69827176046639),(1563,77380624540861775509815422),(1565,33853833920188962826453008),(1566,486444287844851717),(1568,15503966423),(1569,37480832969660160073408558),(1570,342311506240749574),(1571,12282405012),(1572,2435204416456364179460),(1574,98967322140813),(1575,17114521750),(1576,7181475876),(1577,30239858483222),(1578,247725470584791078),(1579,47833453633555),(1580,68725651152941),(1581,71335072983970160288530573),(1582,4501496501875354517541),(1583,33539064520742),(1584,56631425687559),(1585,59380540940324),(1586,463926293466570784),(1587,224305472905220),(1589,5435883867156147364742822828769284),(1590,454917440850272261),(1592,391843405828882440),(1593,59380540940356),(1594,139100503318692),(1595,55531578957860),(1596,96114288681857373186736174),(1597,9076766462650871070886),(1598,18279035132505849540092631231546671108),(1599,1153060604975808660),(1600,8523702366),(1601,141295700902000),(1602,1153061708312854623),(1603,141304223744096),(1605,1026940575633997924),(1606,563017030409003053),(1607,563009333827764284),(1608,32040297760945562395926534),(1609,74357461157846294518423702),(1610,517521505343009488080813179022),(1611,2804215865172004241414),(1612,454889953395154949),(1613,15503909014),(1614,1040432130579177619),(1615,75319768064038),(1616,14430011573),(1618,7181475908),(1619,69826370846779),(1620,8043748802220791185540),(1621,981902380337037398),(1622,1499317),(1623,9408947493957323702462),(1624,118211594346631),(1625,1108007568553853078),(1626,139104864944248),(1627,1139540459775164578),(1628,140754468503740),(1629,56631627382820),(1630,563017029805285453),(1632,122408425186410819356295234),(1633,119688342092277903713206338),(1634,906210194089666827543604756526),(1635,1108012516356276359),(1636,12148088985),(1637,119860593524848),(1638,103366241173668),(1639,68726725247067),(1640,135254360342735),(1641,1044949476047986823),(1642,609136625549358428175966994566),(1643,115461875736723),(1644,1153061709118423223),(1645,4685981960860659916841),(1646,1031448572636012581),(1647,9371914346387263750270),(1648,112712559526033),(1649,139654017458350),(1650,1468220762757849127),(1651,463901001544548359),(1652,144296838723706290810476723457673614475268),(1653,12349284502),(1654,851249056298344516),(1655,9150566960191495512184),(1656,9076626847213796319401),(1657,8449626711987856973988),(1658,8412683654553561759844),(1659,423386199231766547),(1660,945850491023433876),(1661,140752589668559),(1662,17181712591),(1663,563012083211083824),(1664,6198795139782940852264),(1665,101167217713285),(1666,123615875086324775648419849),(1667,563012082606833724),(1668,55531914371117),(1669,74355727132375417971966087),(1670,7010609527006506008721),(1671,855780146803818641),(1672,139104933036215),(1673,508966138030718993),(1674,7785255666367503343748),(1675,508960090381033489),(1676,101165338525831),(1678,463904850171043881),(1679,101165338624135),(1680,3800484172986658979881),(1681,68915560935102388437680260),(1682,855787295642853521),(1683,609138438975003851867372839078),(1684,572025879736918108),(1685,140749837713553),(1686,1121526065091354820),(1687,824251100920053800),(1688,94569275629716),(1689,609136019573626447386241253544),(1690,1153061707239063714),(1691,2089213),(1694,123709689569415),(1695,563012082741321796),(1696,16711999672),(1697,1720389),(1698,1761476),(1699,981897982156111924),(1700,1148557009912316094),(1701,855785096552431751),(1702,1010193228196248572405989523504),(1703,1876178),(1704,13503584176538181550119),(1705,69827377356839),(1706,1031425481885761669),(1707,122605681148044),(1708,563003285842878496),(1709,950363987329343654),(1710,1139548159980568724),(1711,609133602644441524198700105860),(1712,16711950558),(1713,1720453),(1714,8449347457471455756421),(1715,981897982156128310),(1716,508963389520404559),(1717,67074706038837),(1718,1761485),(1719,9445881505701604638870),(1720,1212549),(1721,133),(1723,129757943210148),(1724,69823915520293541906776200),(1725,3579060193706555678737),(1726,1148545463832297679),(1727,563012082741321764),(1728,69825498636355),(1729,1071984270166999255),(1730,1135026966690889852),(1731,5839020054),(1732,4685914399718014181426),(1733,999914030134444182),(1734,828755250437603476),(1735,1040449725517054102),(1736,55529833930793),(1737,15369650324),(1738,101165338624133),(1739,15369183379),(1740,1876116),(1741,56629345574953),(1742,1135030815786934396),(1743,99517749035156),(1744,101167351931015),(1745,14647165178680061501444),(1746,15369691284),(1747,136905707823257),(1748,1108003719927685270),(1749,136899466543252),(1750,932341889620885640),(1751,17181909223),(1752,123153825849411),(1753,828755250437587079),(1754,136904768757913),(1756,135254830145734),(1757,1035947774888738918),(1758,130307430326444),(1759,136904097587335),(1760,4612240016713468903485),(1761,71637304344289428509073540),(1762,6308945987),(1764,391847256133115929),(1765,129757943210210),(1766,84122572750871),(1767,508960090515251217),(1768,1761433),(1769,1071984270166909094),(1770,1148518522240155798),(1771,14430101639),(1772,141304357847136),(1773,391858251249393671),(1775,16980386014),(1776,15101255815),(1777,7932955736241568268438),(1778,37783470239414393355223084),(1779,100616656699542),(1780,15101313229),(1782,53332421533776),(1783,9076748448252428738710),(1784,69826572509251),(1785,1843407),(1786,136904701313193),(1787,936861434247258248),(1788,9445872501803166826608),(1789,1148541612387016866),(1790,1148555359906676919),(1791,7010591506009920127131),(1792,8523224517305122979973),(1793,114362498031749),(1794,423386197419933718),(1795,139654017433777),(1796,62127776063527),(1797,8523251547150365376678),(1798,1801492083522560018),(1799,2576128490155799620174094440783916),(1800,887308094182588581),(1801,88859848212345678522023942),(1802,1040457421293019305),(1803,562982392705753108),(1804,981897982155882520),(1805,6936804528615570292884),(1806,423386197889835033),(1807,170161456337575601869779096912309474443270),(1808,12617728133),(1809,7600914342913118437519),(1810,981897982156013608),(1812,16040902799),(1813,391858251249369095),(1815,69826371084375),(1816,1153061708313059518),(1817,123615875086315979421130761),(1818,572017629976780822),(1819,1130538761300140182),(1820,140204444410040),(1821,3763487110841554223108),(1822,563012082607030308),(1823,100617462030469),(1824,631424986976139899957829845014),(1825,2576128491667288936085707345477676),(1826,436871705521192977),(1827,950360688592978068),(1828,15235317908),(1829,1004372544080191591),(1830,53332622811168),(1831,4686036006804967399511),(1832,1116976830227726456),(1833,572025879535558743),(1834,127558718480548),(1835,252559716987521837668862312452),(1836,8412679160296561352741),(1837,19948751844240868136501252),(1838,2028404386586195586886435954900998),(1839,262460819745340580137078677510),(1840,572017632325853246),(1841,1008926177124515936),(1842,262474421489161483201370275844),(1843,60480052158502),(1844,495452587550883862),(1845,572013781216305199),(1846,454892702778335252),(1847,792729751416569992),(1848,32040076413534073967444034),(1849,15369650329),(1850,572024230469533775),(1852,119687567288493311217205314),(1853,1253509),(1854,2150190453584401461496005454520324),(1855,139103321653272),(1856,140749770662050),(1857,999912929481638033),(1858,572025878663061566),(1859,463901001410486280),(1860,15503908887),(1861,67623992074276),(1862,563000534983155748),(1863,129757741858980),(1864,129757741858853),(1865,4612194985664661921840),(1866,309519165997544756919495245870),(1867,463901001746030614),(1869,887268506998317097),(1870,3800421122591875735577),(1871,1002769819717413776021634170942),(1872,140754200338616),(1873,38387490341792246518718486),(1874,508967237542346769),(1875,4685909891718528155673),(1876,3800452665381587591193),(1877,69827377856572),(1880,2576128492272046993798198600974340),(1881,851250156950921317),(1882,311994441502579288907440308268),(1884,90713736257586),(1885,279808000370424893023302664236),(1886,563012082606833700),(1887,144128933447737351),(1888,486445391383273513),(1889,4612194981816908029993),(1890,16809231467767068312166153722441290707429560270892),(1891,1605785),(1892,1008890439170834528),(1893,279807395833728110513388732462),(1894,144296838723706290810587421937615168020501),(1895,95669055668379),(1896,2150098843603716468584700197396484),(1897,810742502202318997),(1898,563003286044237904),(1899,141299660521612),(1900,1139506374109200529),(1901,1010196855158174857030877593632),(1902,17614096554156082120614521895129235460),(1903,8744801638765108428936),(1904,572024229798355023),(1905,15101255888),(1906,15101198431),(1907,68726725271643),(1908,572019280922157135),(1909,6752319077325906935860),(1910,10847144917140509089798),(1911,10847144930335655264275),(1912,15089828501747556081668),(1913,32040076255883895471611920),(1914,4058770141607484596265),(1915,8523251547150365376681),(1916,999903581216825479),(1917,7010609525905987747988),(1918,100617461981308),(1919,122055858176063),(1920,1139534413065167010),(1921,1008906931979452512),(1922,572024230469156911),(1923,490925348289396781),(1924,572019282331172911),(1925,100616656674966),(1926,722987208043732522256977526788),(1928,1116993323036344440),(1929,628947897455209185316324098214),(1930,623991905946860888497117528197),(1931,4021867623168180912174),(1932,33551713361930227492012084),(1933,55617339998828423864926358),(1934,1076486769678467226),(1935,7896026202252887867529),(1936,1116976830361927800),(1937,391843406298685460),(1938,1117016417612955768),(1939,1148554259388268664),(1940,1044949476048167047),(1941,84122774044726),(1942,8412404431376664789092),(1943,17181941979),(1944,572024230469533743),(1946,1157562008867946598),(1947,495452590436704303),(1948,508963389318815791),(1949,810732055700734004),(1950,62129655373872),(1951,7231902889799566033029),(1953,3726683693039764267029),(1954,3800421125340789121065),(1955,139103254331488),(1956,2150158273491163044391430960373764),(1957,77078245480481431733387414),(1958,129757741392005),(1959,1143998428126150782),(1960,463924642386616327),(1961,97314363261008),(1962,4649056922774018555943),(1963,311992928758700120052307689494),(1964,20937491084450417059085756914458632214),(1965,140754199847065),(1966,38085775481295445602770983),(1967,137451705688242),(1968,4649056922774018572325),(1969,9076870067983295602854),(1971,139104864895072),(1972,4575269945379467411493),(1973,4575269946479180365861),(1974,495452589698260999),(1975,1121524412534521910),(1976,3800421130838347161625),(1977,62127776047141),(1978,15504023716),(1979,945844991988646020),(1980,1139547610023362612),(1981,136901613240372),(1982,9445872431973909471252),(1983,140754200477925),(1984,8560221604188903317640),(1985,17181909175),(1986,837764099563708551),(1988,74357498236005667501695111),(1989,631419546256306113692793381026),(1990,76775866388575340004229286),(1991,61662079786373210780573828),(1992,1026919682362613909),(1993,127558718603397),(1994,114362363207689),(1995,572019281996046430),(1996,9150512905448879980664),(1997,113809185407112),(1999,136901479833736),(2000,8412404430827848237072),(2001,122106193731488467680346156),(2002,1013432525530955888),(2003,307042076661112990063823175724),(2004,65894242622850078675615876),(2006,1067422938258866223),(2007,1153060609606844625),(2008,1148543264271990884),(2009,144296839149656700434263349706304727998468),(2011,9408884439714383716527),(2013,270245118056177705),(2014,1116976830362067064),(2015,418872699906048006),(2017,139104932864184),(2018,1327257),(2019,1130507972356915350),(2022,508967235126427693),(2023,1148544912465641617),(2024,1876187),(2025,122060489080982),(2026,238718270792957957),(2028,1035889490637692967),(2029,4095636590559383044100),(2030,689133216293068933),(2031,1031437578057187380),(2033,887312492228935824),(2034,17181712603),(2036,77075773283475643096572054),(2040,9408852910117402280048),(2041,101167352037529),(2042,33551602663466231138934790),(2044,29139474219027),(2045,55617339782623201728381015),(2047,423386199231766535),(2049,6752319061932744146996),(2050,1153060608130375884),(2051,4685981958111276490793),(2052,13154689157),(2054,123709957988497),(2056,127005875118215),(2057,16980582631),(2059,1436706559140151340),(2061,50477338941852881355218966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2735977 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e22d806708a1 0x902252c1630685 0x202a04ac0951642 0x32e45dc86c713ce) (w 0xe7c5a181370246 0x24040888f7d116e 0x245c492889d0e3a 0x36ea120c0f3012a)) (q (w 0x1c74371862d19fa 0x353c342841517e2 0x3cc04a89170482 0x62c68c8ec8812b) (w 0x210c05380f306c6 0x198a120c09501e6 0xdd412044d589a2 0x3622120c2411cfe))) (q (q (w 0x248c31d86e70732 0x3cc17a8dc91a6e 0x1bcc19443758b3e 0x38d457c85090653) (w 0x248c31d86e717d6 0x50c1ba88b30736 0x167c079886f0476 0xdd459b88ca86eb)) (q (w 0x245448e886f012a 0x38d21bac24101e6 0xbe439343298652 0x1bcc10c86790ee2) (w 0xe9477d4219899e 0x3eb21cdc86f0222 0xfbc3748e5f05a2 0xe6c18983891a12)))) (q (q (q (w 0xf1c1a689190476 0x1be433886b71196 0x38fc4598219194e 0x232c6f38f030046) (w 0x142421482090652 0x1b9c5f58af90a1e 0x167c1ba8c870c76 0x3cc4708915123a)) (q (w 0x86612080950476 0x37e42a386e7186d 0x8ec58b859519fa 0x322a1bac71d1a6e) (w 0xdd467e8fe5162e 0x90404a82190e3a 0x9061458b5c8433 0xdd60a084290a2d))) (q (q (w 0x3d1a1cdc4eb19ed 0x17f417246e781e6 0x3cc283884305cb 0x175a480c0950432) (w 0xb924b8cae10656 0xb9604a82190a0e 0x1a2452a8df31c31 0x10542fe8d4f17e2)) (q (w 0x86404a890105ca 0x353c3448a6e85cb 0x17342848d889203 0x248c31d8971137e) (w 0x372417a83311a6e 0x379a4f3c0f30286 0x27f609c850f066e 0x16f42e28f03049d))))) (q (q (q (q (w 0x2082127c5fd1e9a 0xd2425d80a501b6 0x18545ae8663098a 0x27f45708423049e) (w 0x3fec1e384150bfa 0x232c1a686e70c76 0x93e079891d13ce 0x3cc12783ab1165)) (q (w 0x17341cc8328849f 0x93e590824e8653 0x2b841d5c6f50a2d 0xb9225dc1430612) (w 0x86604a8219049e 0x283a127c5691fe1 0x21dc7e242e58e1e 0x23c2373c219108e))) (q (q (w 0x233a135c23b04d6 0x9ae43b826b1e02 0x24f41358949116d 0x3cc48b80951a6e) (w 0x210a04ac6e70432 0x74210cc0f30c52 0x25410c816d10f2 0xefe1df8aa684d7)) (q (w 0x8640b689c303a1 0x1d20e8c09504d6 0x74404a80f305ca 0x18d45dc850280eb) (w 0x2d0c37582a30d0a 0x86638e839f18fe 0x86210fc2b7043d 0x1d60e88075026a)))) (q (q (q (w 0x237a0e8c2330949 0x17bc0fb85a314a2 0x294210cc075012a 0x2542f781f70b46) (w 0x10ec7c0426b80ea 0x13c42048b451cc6 0x364a172c67f09e6 0x208417284a5826a)) (q (w 0x226448e884315ce 0x7dc0ed81d301e6 0x168c2f7841514aa 0x2547ba821903fe) (w 0x1142079c26b00ea 0x48c2048d3d0876 0x3cc6988d4f17e2 0x7dc317821903fe))) (q (q (w 0x10542f781d30b7a 0x25403a85a31eea 0x256396878680eb 0x1bea079c1290315) (w 0x11420fbc6c10762 0x249a10ccca5081a 0x10dc10c826b8f2a 0x86648488bb098a)) (q (w 0x16bc0f18c2b1171 0x17dc2f7889f124e 0x24cc30486050432 0x249c0f18c508433) (w 0x10dc2fb85e685cb 0x1b9e1a88a0c8c53 0x1c3e484816711a1 0x181c1e48b070671)))))) (q (q (q (q (q (w 0x2344387894b0c12 0xd3444f470f8432 0x103465088b903c6 0x9ac3028c63194a) (w 0x86446889090e1e 0x1c3e6f7851e84d7 0x21e630486070ba5 0x1c3a4a4c35113bd)) (q (w 0x290c3a5470f82ce 0x2344484826b0dda 0x1d2e1a88bcc84d7 0x1f3a4e1c5f30bc1) (w 0x277e51c87cf8416 0x279e17a80050621 0x27f62828a2b09f9 0x164a501c56b2019))) (q (q (w 0x31f2507c56b1b16 0x2e8c1984a2b9d76 0xbd408981150f9e 0x294610a8af89487) (w 0x2a2e33d86811671 0x13c43638d4f1f5d 0xd344ff45918b22 0x75c0ec868e954f)) (q (w 0xf4464982869573 0x2c1e2af8cd89607 0x2cd2586c71d1e5d 0xbc4395833b0cf6) (w 0x1c740fd83d107e2 0x281c63a82ff073e 0x1ea43688efd068a 0x33f423c439f868a)))) (q (q (q (w 0x21ac6a283a51772 0x2bc4202472b8e3a 0x28746b68cb11952 0x1ea658684ef1a8a) (w 0x225c482812b1ef9 0x1cac38e87a91162 0x4ae5868075073e 0x357a3d4c56319f5)) (q (w 0xc742b18db909ee 0x158e35184ef143a 0x217a503c71d19f9 0x1b8c37586830d0a) (w 0x281c3198cab0c5a 0xe7c395812b0ac6 0x4ae03a8b0d0e3a 0x1d4586872b1e01))) (q (q (w 0x15b437c412b8256 0x6a401e80ba873f 0x15742c8403d8356 0x3ddc3d4801a8357) (w 0x11e22b1c71d0356 0x13bc2b145918f52 0x35b438e81ab0b22 0x6ac00f80150ac7)) (q (w 0x1c743d441ab8e3a 0x190437e41ab8356 0x17f42e245918aa2 0x185c72e45c5882a) (w 0x940bb46e38c3e 0x10a455e472b82f6 0x2edc49f485f842e 0x2c360518816957b))))) (q (q (q (q (w 0x52258fc38d1f75 0x14ec2324117822e 0x2c862aa8e708293 0x2cd63708de50db5) (w 0x2cde3c287fb0c55 0x17025a1c4cd175d 0x2bd40d64b6f8bda 0x1af435d8e94970f)) (q (w 0x2eb675d8662974b 0x22c25d7caf507e5 0xa3c1224bb180ea 0x2d325e4c1df18c6) (w 0x2ae25a6c1d903aa 0x2f563628ab989de 0x155a5f6c4871ce1 0x10dc5a6499f933e))) (q (q (w 0x2fee2bb8478969b 0xe425eac69b17a9 0x15c45fd479b8f36 0x30de675883497f7) (w 0x108c582863b1005 0x30e600c8013003a 0x15c42bb863309f9 0xd8c3f78c390a3a)) (q (w 0x262444684ef186e 0x6400e8013106a 0x28ec09388569313 0x4c41a89890fe2) (w 0x201c4c58019003a 0x20d400c8013003a 0x215c09388349313 0x2a0c0024c379476)))) (q (q (q (w 0x3a1c4f18c5f03c2 0x21d41088f45048e 0x21cc094849d0fde 0x64009801d186e) (w 0x215a43ac83510fa 0xcc4094821115a6 0x262443a813905ea 0x2ecc3f74c37906a)) (q (w 0x4c00e8c3706c6 0x21d409c82f50032 0x11e243ac8351312 0x16542b4855f162e) (w 0x3cac19c49898e2e 0x21d4404834f078e 0x75400c8013003a 0x2c5442d4875906a))) (q (q (w 0x74c0eb8875162b 0x333442d4875906a 0x25604a82de986f 0x2ee638d83a51771) (w 0x14f44ee8661186d 0x75c36e86db0712 0x30de43e886503a6 0x310261cc3b1194d)) (q (w 0x2f6a5a6cb4d097a 0x198c3f8854b0c32 0x70c24e858d0b1e 0x2f94010885709a6) (w 0x1a8c09c88090986 0x18ec5fd851b0a3a 0x2d34405865510ea 0x219413e849b0862))))))) (q (q (q (q (q (q (w 0x13bc6b686d110fa 0x1d44038bd5111a 0x127600c801d0026 0xe245798a1910c5) (w 0x18d435186e91012 0x27ac3ca8ab90222 0x35b424e84790d8e 0x201c368827d04ee)) (q (w 0x6400e801300ea 0x174c67285d0893b 0x18d62068ec68987 0x21dc50287ef115e) (w 0xa0c41a827710ea 0x185c00e80190026 0x2bce0e98f749573 0xe246178ab910c5))) (q (q (w 0x44424e888903a6 0x21dc41a8af30fe2 0x64009801d10ea 0x2ae45c58b149573) (w 0x28143f78af30fe2 0x9dc41a887510ee 0x4c14181d303ae 0x12744448019003a)) (q (w 0x74c0eb8d9e9573 0x2f5642d8111169b 0x323a5f2cad90b69 0x2f545f2830f15b2) (w 0x44424e88890c2e 0x2f9629d8cce97ab 0x139c4ad827b08ca 0x185431b847b1b26)))) (q (q (q (w 0x1054435880b0b86 0x4540898da51eea 0x64009801d04ee 0x21f443281d903a6) (w 0x216a4adc1111112 0x2f54439895b169a 0x256e24e81111572 0x390255cc1351699)) (q (w 0xef46ea869d0272 0x1b6c44686b70cde 0x20240ea81d7169e 0x2d3600e80190026) (w 0x1b5e33886d70625 0x199426382d5186d 0x1b5c1c28ebb0cc6 0x21ac74e8b4d0a76))) (q (q (w 0x11ec32b87950cc2 0x170c30a863708ce 0x29bc20a880b0fde 0x7640e982771eea) (w 0x1274444886504fa 0x4c55c886312b6 0x9f64398019003a 0x9f443a8af310ed)) (q (w 0x225458a427d90e6 0x21d443b8a050fde 0x75c00e8277106a 0xa0c0e980190026) (w 0x225455c885a8507 0x256c13e86170fde 0x74009849d1112 0x3ce43c146378032))))) (q (q (q (q (w 0x167c0f3838b0daf 0x202440589cf1432 0xd641a685f710c6 0xbbc39c825704b6) (w 0x7540e98021010e 0x256c24e888910fa 0x6400e801304fa 0x20d603b86370476)) (q (w 0x4e409d8f0b1011 0x21d600c8013003a 0x1c41a81c302ed 0x185c141863710ea) (w 0x1274444895b04fa 0x185c141887502f2 0x1274444895b04fa 0x17dc43b48758c6e))) (q (q (w 0x144029825b16ca 0x1dc0108e5b05de 0x740bb81790386 0x7540e980190026) (w 0x2f3a502c23b10ca 0x345c2c686630a76 0x1cc441a84d3050a 0x21f4432804f02e6)) (q (w 0xa0c31b8875140a 0x9f424e88890c2e 0x79c36b483592b6 0x202c33089cf0b3e) (w 0x1cbc1ac85f710c6 0xbbc09f825704b6 0x3c2c0108809014a 0x4e441a817d0386)))) (q (q (q (w 0x21940ea81d3140a 0x9f430b828310fa 0x4c24e888912b6 0x21d431b8019003a) (w 0x218c17a8b708daf 0x294177825706b2 0x70c78580211012 0x2b8c0bc817d0272)) (q (w 0x185c14186370dae 0x1274444895b04fa 0x74c00c8013003a 0x2b5c5b8427d83aa) (w 0x1c6c4d6428383d2 0x18de38f89ac893b 0x18a236bc7e70aad 0x1f7c29f46298d3e))) (q (q (w 0x13a42a98ffe9017 0x454089853f0e5e 0x185474747df8fbe 0x74c58e86dd10e6) (w 0x222444686b903b2 0xb5477941d380ea 0x5e4187824b15ce 0x218c13e887d02f6)) (q (w 0x7400980191572 0xfb40db80ee906b 0x842728c090b26 0x1fbc41a80770106) (w 0xd3c1a68139101a 0xf1c3508e0b0686 0xe2c1c681d503ae 0x222455c886303a6)))))) (q (q (q (q (q (w 0x6400e801300ea 0x11e2010c27d10de 0x141424a89671406 0x4440d681a90332) (w 0x21f4432827715d2 0x1414050896683ab 0xd8c094818b035a 0x1bd423f40a184ee)) (q (w 0xecc08a83471c86 0x2844068dc911e2 0x8440481d510ae 0x223435c887d10ca) (w 0x74c1c5838d0712 0x1d44448ab910c6 0x21bc009801d0032 0x2512010c87704fa))) (q (q (w 0x11fc2a38e43186a 0xe2c010863b1692 0x223435c81d3071a 0x9f4437887d10ca) (w 0x1d44448ab910c6 0x8600c801d0026 0x28613e898910dd 0x1e5440340218042)) (q (w 0x6400e80130042 0x18ec620887683a7 0x74c3f886170cc6 0x21bc77184c50ace) (w 0x84403888d04fa 0x28400c801d0026 0x2842b188888143 0x84403827d10de)))) (q (q (q (w 0x4e00c801d0026 0x18543eb88710db9 0x4c2048f768033 0x178416486588043) (w 0x59c64d40a18bce 0x7560648af483a7 0x75e4e78f611431 0x19aa13bc1110a09)) (q (w 0x225213ec4d305ba 0x79c74544798c2e 0x34ca24ac385071a 0x14421c0c27f0702) (w 0x170a2b1c4e91dce 0xac459a45e79d72 0x1b54331866b18b2 0x1f5e33785148dab))) (q (q (w 0x1144170c2e11479 0x80401c8454901b 0x28f42de82a3091e 0x53c0ac8806906b) (w 0x23c04d880682b3 0x21c6089872690cb 0x4143778dc91891 0x540104875864e)) (q (w 0x34f400f88779996 0x23452e487d89be 0x13742718bf2928b 0x124c2db86ac92b7) (w 0x14144c1867f0d0a 0x14f42c7449389fe 0x260e65d893c8b6f 0x8124c4cd7f12b1))))) (q (q (q (q (w 0x812501c0470b76 0x44418a4a05882a 0x13f46b18a0494bb 0x17e47c88504940b) (w 0x11c8044a039406 0x2b5e20a8a0a9573 0x2ae41028a051406 0x280e1738af4840b)) (q (w 0x1aca502cad71b25 0x57c66f4ad79516 0x11c021850095c7 0x297427f4af389de) (w 0x29ac182828694bb 0x32c409087fc962b 0x44427789cf11b6 0x2cd409a88c2966b))) (q (q (w 0x369459ac04303b6 0x178425e851a969b 0x3e2466a4bcf8d3e 0x76c4dd898297ab) (w 0x2b8c206893109de 0x260c4984047808e 0x11e5a680469307 0x14024c4c98912a5)) (q (w 0x11e02384ef166a 0x2924103838916c5 0x76c446880113ca 0xcbc1988f550512) (w 0x278411387fc9003 0x2cd62d188ee93c3 0x1c477b81070ff9 0x7cc1a68e1507a2)))) (q (q (q (w 0x10c0d64107911a 0x2f065e08a90969b 0xf9433f8fe30a05 0x3a041f782ef049a) (w 0x3efa126c34d07a2 0x24f44c18e8d0852 0xc5c0fc834d1dee 0x76c18882f905e6)) (q (w 0x3a3443686dc87cb 0x22a439a87311307 0x25f428a84a307ca 0xc44338867705f2) (w 0x1d44ac81db11fe 0xe2446181391226 0x32b45e0829f07a2 0xf960238023111a))) (q (q (w 0x145413d84a31305 0x19dc17c897d022a 0x1cd618883170ce2 0x81c1008107127a) (w 0x2f041c4829f07ca 0x23fc09c8cad1186 0x244c03a895903b6 0xa841264107808e)) (q (w 0x2624498424d835a 0xce448583d103e6 0xc543fe82f3044e 0x93408880430242) (w 0x244c03a88c3111a 0x2bd2126c34d03b6 0xd34126829f1e36 0x5c439a424d911a)))))))) (q (q (q (q (q (q (q (w 0x2c0c104893d048e 0x444281867f0686 0xc5c1e88e1105e6 0xe2414f83950622) (w 0x256446188ff111a 0xf9645481db00ea 0x1cd66268b4d0401 0x242e4548ae712a5)) (q (w 0x14dc258895b0af9 0x3140df81b901da 0x1ff44858831077a 0xa5c0d680430242) (w 0x93462683e50e6a 0x936193891303b6 0x301414f831b19f1 0x19fc104824505a2))) (q (q (w 0x76c1de8c030672 0x22a41268345064e 0xce41d389e0852f 0x7bc0fa83d113fe) (w 0x41c1268345052e 0x2caa083c047111a 0xd641f7813505c6 0xe740f7888d1326)) (q (w 0x9362798cd683eb 0x37241988f5d1491 0x252c0fa88c305ea 0x50c03a895903b6) (w 0x41c46d80471226 0x4541c587ce83eb 0x273c5248b1f0226 0x230c14bc2f50662)))) (q (q (q (w 0x25640ed88ff1296 0xc6e454814300ea 0xe740d68d990e11 0x236c0fa831b026a) (w 0x11e0238913020e 0xcba083c043039d 0x200452441f59eae 0x7e40aa88db05ea)) (q (w 0x76c4a581391e9e 0xc6e66488c30252 0x257c52483891c35 0x22346f3819511b6) (w 0x94404787fd03b6 0x4a418d82810302 0x214c1b18cc91186 0xe745a9408f808e))) (q (q (w 0x94602388531186 0x3134100829f0359 0x9440948ab90616 0x11e0238853011e) (w 0x2dba047c55d1189 0x15c431942518b46 0xa7e3368dc08503 0xc6e279812309fd)) (q (w 0xa2e146828b062d 0x62c27f803b155d 0x22240948ec71a3e 0x10c400a403b9f86) (w 0x171445a43e59952 0x124459885168863 0x106c28245c58286 0xb4452783f88837))))) (q (q (q (q (w 0x1cd635c86171682 0x137627184dd1a8d 0x60a400c4831ce1 0x2bbc381488d824a) (w 0x242e0368442918b 0xf0a4adcbeb116d 0x1c3442d88f591ea 0x35b46a3495f9182)) (q (w 0x257c6a48b990ade 0x257e460870d0d22 0x7347bd8ea91071 0x17cc45b885d0d22) (w 0x23044d385ff111e 0x35242a3895f1162 0x1c3442d88f51182 0x1afc57541cd9182))) (q (q (w 0x1ed43db87811986 0x15c41f285208e1b 0x21762778d6d1442 0x358c01048f582ce) (w 0x21744fb895f82be 0x216c34a84ef117a 0x3de475388b290bb 0x22dc10881cd1186)) (q (w 0x2304447871b1b5e 0x20e47bd885d1162 0x153c803498386ce 0x22ac45888bd1313) (w 0x230c38d8f8310ba 0x3f0c459888f039a 0x260c6a088b71182 0x18062a78600839b)))) (q (q (q (w 0x736460849d0399 0x2d2224ec8b71692 0x22dc45e871f152a 0x185c66d485d839a) (w 0x278652783f49307 0x82194c3291cd1 0x2c8c0c28091023e 0x10dc4ad49ff8312)) (q (w 0x283445f495b8846 0x36bc5e388b6949f 0x22fc38a8a958286 0xd9c41c8365111e) (w 0x22d2557c8bf1ef6 0x22dc2fc821115f2 0x18e438a8daf0726 0x2abc2a383cf0e0e))) (q (q (w 0x22c41b2888f0e2a 0x293e45f8a4f1ef6 0x38c22cccbe10b31 0x2abe45f8a4f0e2a) (w 0x1a1435685d90a35 0xb0c2bc86910e0a 0x22fc5278715155e 0x17641f08e388bb3)) (q (w 0x27aa1f0c8bf149e 0x2bd416681bd033e 0xf3c2bc870707ea 0x22fc527871510b6) (w 0x2a5444742cd87c2 0xb34461854f06ca 0x22fc1b388391ef6 0x2f1c4ba88b687c3)))))) (q (q (q (q (q (w 0xd9444783e10d56 0x50c16688c30a9e 0x22fc1b388391ef6 0x108c5b288b487c3) (w 0x5942b885210c66 0x176627782110aee 0x36fc2ec8cc7116d 0x13f46b1812110c6)) (q (w 0x176634a84ef13d6 0xd9444783e11162 0x22c21f0c8bf1ef6 0x22fc45e85d91312) (w 0x22da2ecc2cd1186 0x22fc1f085d91a82 0x151c1e3870e8bb3 0x176c5a488b68e1f))) (q (q (w 0xce434686b30a42 0x1c3c0b383c70e96 0xf8416688c3039a 0x22fc2ec88ab0d2e) (w 0x17cc2a7849c8a43 0x22fc34b83e10d66 0xb3446185211162 0x127645e85d91156)) (q (w 0x22c2290c70d0985 0x37d44f98b831ca6 0x230c24e888f07c2 0x17fc45f81cd059a) (w 0xf8624e888f117e 0x2c6224ec1990379 0x280c43345d98c72 0x131433545db9622)))) (q (q (q (w 0x22d445e86170b36 0x217438f81cd155a 0x22cc45f82cd1186 0xb444f0470f87c2) (w 0x185c4ae83af0e1e 0x1ae455688b5117a 0x22cc42e871f039a 0xb3446188bf07c2)) (q (w 0x7342a38d60839b 0x73645f83e11166 0x40428f85350d1d 0x1a7c27784ff01fa) (w 0x7e453741018b46 0xf8678e870a859b 0x1f406e802b02f9 0x1c2e34a8db88057))) (q (q (w 0x10c630a86170861 0x339a387c1291071 0x15dc6a3485d98c2 0x1e545d848678ae2) (w 0x22d44ad8bb0917f 0x27468a495b917e 0x2640578f9a9313 0x280e2778bb093c3)) (q (w 0x22fc668867b11f9 0x40145018bb11a8e 0x22fe5d88d6d117e 0x230a527c11f10c5) (w 0x22fe45f871112b6 0x219c28e89cb12bd 0x280c5d888bf1ada 0x256e6928812917f))))) (q (q (q (q (w 0x22f24afc20916c9 0x192437d48bf917e 0x1b6c78c8b188c93 0x1ae44ae8a2306de) (w 0xd8c0948db29407 0x14bc07b83a8952b 0xea62208d8e81ef 0x1a8c1838161067d)) (q (w 0x27e620a89f8955f 0x10e428e89c510cd 0x2c92433c16509de 0x47c4f54aef825a) (w 0x2c0e433809d10c6 0x3bfa588c9d90311 0x19d4431832d00da 0x60c2ea812d023e))) (q (q (w 0x2c462118b110422 0x55e0ab8b0313d1 0x2f0a4f4c5471691 0x219e4338b038266) (w 0x36fc41e80fd080d 0x5941d4470b8e16 0xaec58483b4907b 0x1e9435c86fb1632)) (q (w 0x219c4f54b258f7e 0x13f4022853890cf 0x2cae20e8a1a808b 0x3b2598c0af10c5) (w 0x2bd453f4b4d818a 0x286a53fc2e71742 0x22fc4604b658842 0x358c38589ea96df)))) (q (q (q (w 0xb2c32c470b89de 0x2d7454c8eaa9733 0x21c608a88709533 0x2ac408a8027139d) (w 0x2f0e27089449783 0xf065d083c111a5 0x65c1a18ad10371 0x316c24c48d3860a)) (q (w 0x108c19b8c7a8933 0x59c28f851d0d1a 0x147e014840e866f 0x2fce6f985611b09) (w 0x15062a2845f0a81 0x296a2a2c07511f5 0x1cca52dc6a10876 0xcd617f831f066a))) (q (q (w 0x8bc00482cb0685 0x3c4c47740098d42 0xbfc279868f14c6 0x9fc00e86a10b46) (w 0x48c19a427984f2 0x1a3c1c1837f04f2 0xbfc2d186a109e6 0xa94091832284f3)) (q (w 0x8bc14381fb0b7e 0x9e400e82ff0b46 0x1a3c37f8b98845f 0xbfc07e81030686) (w 0x8bc2f188ef0972 0xc8a081c6a10b46 0xa960fd85bf054a 0xa1c00481090fc5))))))) (q (q (q (q (q (q (w 0x8bc4778103054a 0x168c00b801d04f2 0x4c441401785fe 0x170455f84048027) (w 0x8cc20381ff003b 0x5c2d185e30bc2 0x200a081c6a10026 0x740ff81098042)) (q (w 0xa9427d85c0803b 0x1bfc1e9868f03f6 0x1c4004834315fe 0x168c00e823311de) (w 0x1a84009801705fe 0xf1c70540098206 0x262f78008802f 0xfba00ec6a103a1))) (q (q (w 0x16f2081c34f0792 0x370c12841d18c66 0x17b42d1863303a2 0x2bfc13f86ce83a3) (w 0x47c096846e83f7 0x1b7c1b78f1683ff 0x144c159866f0db6 0x8be0a18e1d0922)) (q (w 0x94602980511575 0x9e621789411dd9 0x22d445e8c111181 0x119c235857c854b) (w 0x1cac02e88748597 0x50c1848f230666 0xcbc7768330866b 0x11be1a68cf08707)))) (q (q (q (w 0x12e64ae82bb1631 0x10fa27dc1970379 0x29fc078443f82aa 0x17863888aec8afb) (w 0x562347c6971a21 0x4d4581415982b6 0x1bfe1e28aa682b7 0x2c1a118c5fd0461)) (q (w 0x1a5c3a547338d96 0x200e34989c28e97 0x359243ac605166d 0x10f45e748838266) (w 0xe061828380887b 0x35ba13cc05d04f1 0x44c7fc48ef8026 0x12d625a8c949283))) (q (q (w 0x1b524e1cc811649 0x2fcc2c946d5980e 0xf4e1e98518954f 0x14665468b4b0cf1) (w 0x201423285530c91 0xa4c5244a8d95ba 0x2d3a55dc38d1d56 0x1df43ed8e950a7e)) (q (w 0x2b767388b4e8fb7 0x2bb635d85290dbd 0x10cc3298ce308a1 0x166a228c5f30216) (w 0x912226c4fd089a 0xdbc1974b0398aa 0x17bc4dc4b0786e2 0x2f0a4dcc69f0b46))))) (q (q (q (q (w 0x153413c4b258166 0x2cde0a18a9b0a26 0x241a5a5c6a3119d 0x16542b38b9980ea) (w 0x128c3014bc38e3a 0x128424f8b188c07 0xa5430e8c1e893f 0x2f3e36f86db160e)) (q (w 0x175a5fdc075114d 0x3f4a602c2b30576 0xd843584c1f8ae6 0x119442f8730985f) (w 0x30fe38088d8986f 0x312e2cd8fe51b39 0x312a446c09d1119 0x1d2a625c57f1322))) (q (q (w 0x10341d6474b8272 0x25be108896e989b 0x26fa628c1c3105d 0x12ec2a78c558b9e) (w 0xde42984c5b8286 0x50c2a78bc68a63 0x1b2c0cc83e0978f 0x231459482f087c3)) (q (w 0xf241fb83f30532 0x23161e38a1285e3 0x27ba509c1e10e61 0x27be0c2818b161e) (w 0x3b4a128c04f04a1 0x36623f1cd930fc6 0x1f8c27987f50086 0x3dd420a85bd0546)))) (q (q (q (w 0x10e2d188890876 0x168c7ba84151069 0x104c76f85bc8fc7 0x10c20a880c8827) (w 0x4bc4f740438b46 0xe8c4e347f586b6 0x5dc682817c901b 0x11945d385b6906b)) (q (w 0x16de76d854d0a92 0x271e0aa834f19d5 0x27be3118d091d55 0x280e2a7853b1405) (w 0x22c2587c54f0971 0x2e7c2f14b2982ae 0x2e7e2f785a31eea 0x1cc43a6811900fd))) (q (q (w 0x2f9464c866b174e 0x46645688b90c2e 0x3664339840d0549 0x14ec0948b671d8e) (w 0x131c26688c11172 0x1aec5b342a5917a 0x131c15286db0cde 0x22f445c866b099a)) (q (w 0x13847ef42a59182 0x1054051845309b6 0x1aec5a3829e8e9b 0x2e4456686e103ca) (w 0x10ec669429f8c2e 0x90c624817c96cf 0x1ec428f4c6183ca 0x24a46228c97106a)))))) (q (q (q (q (q (w 0x31840e285108a3f 0x147c2d68ebd0ce6 0x219c458892918ae 0x185c456845d152e) (w 0x31843354c6996de 0x158c39884651102 0x185c45688b918ae 0x31865b7892903ca)) (q (w 0x90c3c088810cd5 0x4f41cd817b1dce 0x31842178e3b0f6a 0x185c45688b91252) (w 0x31860f28c6916de 0x315c1cd8ee71921 0x2e4475e8c770a3e 0x22e4634892918c2))) (q (q (w 0x22c45b78617115a 0x4044455451f90ce 0x2e341b781091c3a 0x22e41c48c19158a) (w 0x1442630c8671162 0x2c744ee866f152e 0x14f42c18c6110fe 0x22e416a82db1836)) (q (w 0x185c5f288b7115a 0x22c40e1881716de 0xe6a630c51f10ce 0x318433581190b0a) (w 0x147c43388b10c2e 0x1ddc10f411996de 0x5cc0a1872f0492 0x14ac2b1851300b6)))) (q (q (q (w 0x2204250829f1ce2 0x22e464c8cff0cd6 0xe6c08c8617115a 0x147c43388b116de) (w 0x2b941e4836a843f 0x1adc57b451f87ea 0x1c5c28f8389163a 0x734352885b0d32)) (q (w 0x305c5848c188a3f 0x205c28f88c30ac7 0xb4416e82d505b6 0x22dc11d88b9043e) (w 0x20e408c88b316de 0x13962728592843f 0xb7440b85471166 0x87c41c81190a3f))) (q (q (w 0x2204738829e95cb 0x3b9c572866b038a 0x22e441c8119043e 0x4665b78617115a) (w 0xa7a10fc5931165 0x22e42a3821f0b02 0x2dbc44084c5115a 0x77c2068ebc843f)) (q (w 0x3c245848c191d8e 0x22cc4b288c3182e 0x1284262821f054a 0x1b4445c8cff0cd6) (w 0x2ca408c8b6f0c2e 0x2b642d6421f8232 0x2dbc09486170cda 0x824597429f8232))))) (q (q (q (q (w 0x22ac1e1832d0ca2 0x2c22081c85b0206 0xa1c08188c30a9e 0xdb41b783710162) (w 0x2c741c48c19035a 0x22e442d8129053e 0xb6c16a82d1116e 0x22c410f82dd102e)) (q (w 0x40e5b7811902ae 0x25944d1855f09b9 0x230c28f856282af 0x205c08188b302ae) (w 0x87c16e82d505b6 0x31ca081cb6f1172 0x2dbc08186170c6a 0x185c77a8cfe82af))) (q (q (w 0x15a44e28d46843f 0x1ccc38187070d0a 0xa7e1e4869d0e2e 0x2f8a1b8c53d1835) (w 0x2d1a250c7170aca 0x22e41b8861717ca 0x3aa21b8c617115a 0x22ac45883cf190a)) (q (w 0x22cc38b829f0942 0x79431c863d06e2 0x318c618821f03be 0x185c63989831186) (w 0x55c41c81030b3e 0x219c458410396de 0x77e20e850482af 0x234c0f2c22d050d)))) (q (q (q (w 0x87e0b183d10686 0x39520e6c6a50399 0x218a102c4fd040a 0x7c470043719586) (w 0x271455c8a0a883b 0x3dd420a85ef147a 0x223c08c88b50b46 0x22f42cb81198b8e)) (q (w 0x35cc1b8816d11be 0x8cc431437182ae 0x2ddc5918339023e 0x12861a78155078e) (w 0x26ac1b8c3711072 0xa740a844dd8452 0x3e2c0f982591af2 0x5461148e150be2))) (q (q (w 0x17a47c5841d2005 0x216c26e81510bee 0x5461a6822906e2 0x4621b8c1031179) (w 0x54408cc8bd1762 0x18cc6798d4682a3 0xa1c5318a58883b 0x17bc20a89fc89bb)) (q (w 0x54625081508a3f 0x298c20ec1fd0839 0x542250c85b0d96 0x314431415190ce) (w 0x4960928fdc8ac7 0x30422b2c9f31ca5 0x1a7452245979a86 0x14f465e85888bd3))))))))) (q (q (q (q (q (q (q (q (w 0x36345918a4e8c6b 0x260e58e88b491a7 0x1ac163834d046d 0x3d2c3438fc711da) (w 0xf1c0a888c30d3a 0x55a476c1af036a 0x23040a888ed0aca 0x32c25048ed917e)) (q (w 0x40c53a88b5102e 0x318a250c683111e 0x7c40f588b50862 0xa24250823b059a) (w 0x22fc460885b14c6 0x223a0f5c0230d06 0x11bc40b82cd94ea 0x1a1c43181eb0192))) (q (q (w 0x37f409c815d02c6 0x38a41e388b70376 0x158a0f5c69d02a2 0x134c01188171586) (w 0xdd41cd858d0e62 0x230c3b681eb0a8e 0x219c45885650b6e 0x230445688b911da)) (q (w 0x54445b88bd117e 0x2cc53f80ec83d7 0x15cc2bd88171a8e 0x163446184c509a6) (w 0x22dc42d85471692 0x22f445f88c102a2 0x128605780e88863 0x2e0418283ed1a65)))) (q (q (q (w 0xbb41738ba105de 0x218c42d80990942 0x230c34e815d02c6 0x6fc0b388b10aca) (w 0x22fc46083c70862 0x280423744a182a2 0x56c166834d1bfe 0x230c34e84a1102e)) (q (w 0x22c44318565082e 0x4e40b3815d02c6 0x7ac21881bf037a 0x22fc46083c710b6) (w 0x2cc4074415b82a2 0x2bd400880c902ba 0x29454087210742 0x20741a68e8105de))) (q (q (w 0x22fc1e381cd10b6 0x216c53f80e883d7 0x6dc5318dfc81d3 0x7f40748e290192) (w 0x2bc04c88831186 0x58c45888630aca 0x230442d816702ba 0x40c45a8151117e)) (q (w 0x70c40b81eb111e 0x3a645e857f02b6 0x1a2c182841d050d 0x216c6fe8b550ae6) (w 0x3d4a166c3c71f8e 0x2d2431d83f50b0a 0xf1c2bf88c30e42 0x73445e88bf1182))))) (q (q (q (q (w 0x3baa0e6c151116e 0x8dc0e68b55059a 0x31406480cb15ea 0x5441e3885b1c52) (w 0x7ac4478103116a 0x15fc0ad81c3102e 0x3b20e6c0e9117a 0x15ec6a384e10166)) (q (w 0x151c29b8b491186 0x7340df81b90782 0x56c0e1881701d2 0xf1c0a888b710b6) (w 0x3a645e88bf1182 0x5541a789ff1179 0xbc2074c0e91072 0x56e38b8dfb0bb6))) (q (q (w 0x15a46a384df12c9 0x1ccc0e6c7170b2a 0x7ae07488b30e2e 0x164a11bcde91a8d) (w 0x22d47e8823709b2 0x151c1a6888f0206 0x22f40f588c31692 0x4ac4608151116e)) (q (w 0x165a0f5c0e91166 0x23040a888b70b3e 0x22cc6a788b50256 0x8da166c8bd01d2) (w 0xa7c4618ffb0a8e 0x22f445b846f0cae 0x219c45881eb02a2 0x22cc16684f10d1a)))) (q (q (q (w 0x2a64461423781d2 0x185431883d1039a 0x223c08188b50932 0x4ac46088b710b6) (w 0x1a240f58151117a 0x13c46a3841109be 0x7ae07488b3059a 0xb340f5867f046d)) (q (w 0x164c4f488c283d7 0x23040a888b7039a 0x136423888bd0256 0x3a607488b303d6) (w 0x1e020a8c6d50dc1 0x3a543cf86db0a7a 0x19c417d863f0776 0xcc473483330a92))) (q (q (w 0x50c10884250922 0x7ae2f787e2839b 0x22e421181cd116e 0x22d445e86d1115a) (w 0x223c45588671162 0x46445b41cd81d2 0x22c441c81cd1ee2 0x3a444788ab10ce)) (q (w 0x8de3448e72839b 0xb743358cdd0489 0x151c588429f89a6 0x2f7c09c86730a22) (w 0x2c343a6842312de 0x84411b829f102e 0x22f40e6851f116e 0x223c45588b5082a)))))) (q (q (q (q (q (w 0xdc443388b101d2 0x28da0e6c88f1166 0x153c5348ea90c06 0x2f2211bce53161e) (w 0xa7e7078a370422 0xa7c30684e7159d 0x22e408182371072 0x25747298b0f115a)) (q (w 0x219c458854f0c6a 0x8de35c80e91156 0x22d42b2851f0231 0x219c4588a03046e) (w 0x22cc0e688b9111e 0x20e208cc8bf1182 0x73607488ab12ea 0x62413081071e75))) (q (q (w 0x4640e68363014e 0x8de45988671162 0xa7e0a18c5b1c09 0xb4445a86170549) (w 0x153c0e682370462 0x15942fb85c7117a 0x22c445988bf1182 0x199a0e6c11910ce)) (q (w 0x260a118c11906c6 0x17141dd85a3160e 0x17dc34c87a1117a 0x19bc1c188b70ee6) (w 0x25f4159805d084a 0x387424885170a26 0x153411888390286 0x46411d80e91156)))) (q (q (q (w 0x2ec446081cd1186 0x19a2118c8b30a0e 0x8bc133858705be 0x1cac2e781c30776) (w 0x1ddc3d287311dda 0x1df43df84650f0e 0x17433784e90c6a 0x27d428b85130566)) (q (w 0x22b445c8e051c3a 0x8c40e681190476 0x22ac45988390286 0x141c5d888c101d2) (w 0x198c5d28678839b 0x315c2e785cd0566 0x13ac77789e305fa 0x1cac3bb82511892))) (q (q (w 0x1efc19a817b02ee 0x22e429e85830b02 0x8c408c823b115a 0x3a445588390286) (w 0x15242838bb11182 0x542117c8b3039a 0x25e419882b3174a 0x22b445c8bcf0ce2)) (q (w 0x22ac41c81430462 0x141c5d888c101d2 0x8bc45981cd0a92 0x1cec128808682a3) (w 0x16145d3817b0e56 0x15241178d1702a2 0x8ec45688b9039a 0x22cc41c81430232))))) (q (q (q (q (w 0x54645e80e91156 0x2a5411d89d911a5 0x2b4a0e6c1510232 0x27640e68f3b025a) (w 0x55c0a881190476 0x54646189a50233 0x198c334828f0129 0x40c093888e812b)) (q (w 0x4a420d4103917a 0x50c41c8103116a 0x1f6c27485130272 0x151c4bd81f708f6) (w 0x190c2bf88ad1172 0x3a445581190c82 0x2dbc45e88671162 0x2a540f5412782a2))) (q (q (w 0x7aa0e6cb6f0da2 0x365c431812d039e 0x7365b786d1039a 0x406c31c85ef0bc9) (w 0x22c40e688390286 0x54407488ab10ce 0x73e0a18ea2839b 0x4e40a181031071)) (q (w 0x19ac6468c19160e 0x305c30b8593098a 0x22e409381cd116a 0x2dbc35c80e91156) (w 0x22c445e81510c86 0x2b72093c11910ce 0x390c71785550c3e 0x2c640e6c8671162)))) (q (q (q (w 0x2dec23f83b10766 0x22ac45688b9024e 0x22f408c857f01d2 0x49e0a88b6f0d72) (w 0x15fc45688b90399 0x1ae423f81cd8232 0x2c645bd83b30762 0x22ac0a889f3117a)) (q (w 0x49e5b7812701d2 0x111412a870f0a09 0x3a445585930892 0x22c408c812702a2) (w 0x219c0a8895d0a8e 0x353c08188b48233 0x4e40a184e71072 0x10dc45885170a22))) (q (q (w 0x46437a81270846 0x40e0a880e91156 0x54445e81cd1631 0x2dec23f83b10766) (w 0x3a445586b90206 0x40e5b788bd02a2 0x19b437c897102ad 0x40c45b89f30ba2)) (q (w 0x22ac0a881270846 0x65c68640e981d2 0x12bc6554103834a 0x17f44da8457091e) (w 0x2c0a08cc4150fba 0x120c53b41278416 0x55e4358af482a3 0xcc20e6ccad11b1))))))) (q (q (q (q (q (q (w 0x84453083bb05f6 0x50c28987ad0a9e 0x17bc021422f8102 0x8c66d289108087) (w 0x312211bc17b0286 0x24ec791821113c6 0x2046d280431222 0x229c47d8aa3046e)) (q (w 0x1ca43d0822e846f 0x12444f182bb0a12 0x8447b88a611cd2 0x369402189111276) (w 0x23ec03d808102e6 0x29cc624422f914e 0xa96108885f13c6 0x31c415280431275))) (q (q (w 0xc2c11b822f11f6 0x73409a8921114e 0x4d411887f510a2 0x7360188b468087) (w 0x10e45380431855 0x6646ce89cd154d 0xe7402181350352 0x8be6d28c2a8087)) (q (w 0xde437987850a61 0x8de53e81168463 0xa9657a8a7f1cdd 0x43a166c1531e59) (w 0xa1c3f884f106fa 0x32c06480c51916 0xa1a087c8730372 0x324645825306fe)))) (q (q (q (w 0x2c443980cb036e 0x58c3f841b78166 0x82424842fd9586 0x2bd41ca8ba1059e) (w 0x1f2c498433390e6 0x18e425e8e531916 0x322c25e833286e3 0xb3442284ff09e2)) (q (w 0x6f42a382fd119a 0x2bc0d1810f036e 0x6de05981a10162 0xcce2b0856b1915) (w 0x6dc482816519e9 0x2bc05980b1021e 0x322a087c1a10346 0x43a0d1c5770ae2))) (q (q (w 0x43e05888731326 0x8d45e385eb1249 0x233417781b79136 0x21140db88cc846b) (w 0x245411a80ef014a 0x21141c3827f120a 0x24945e3889a836f 0x1bc07785eb05de)) (q (w 0x211446681b700c6 0xe1c0dc82cd05fa 0x241448a81971516 0xb342488844836f) (w 0x2b0c0ca88cd0372 0xb3c10480650fe2 0x6dc1438ba101de 0x12c425b8931120a))))) (q (q (q (q (w 0x3ec419981a3097a 0x322c06580af0a8e 0x264c059810f1596 0x3ba0dbc8730162) (w 0x1fc4031806f096a 0x6f40df8ba1032a 0x32c4c981b709f6 0x2c44398acb1916)) (q (w 0x6de08780af0166 0x20443748371125d 0x68c4828333122a 0x8d62588c8b0a6a) (w 0x32dc44d83650e41 0x24c44398811178e 0xe1c2f58925122a 0x8d416782871516))) (q (q (w 0x21cc07783f507de 0x1c403180b1021e 0x2334094884500de 0x6e47d8833305fa) (w 0x3140de81a3120a 0x67405781210fe2 0x226a038c0b3036e 0x2e84177836d15d2)) (q (w 0x24c448288cd00e2 0x6e47d881a305fa 0x23944398927037a 0x3a40ce81110166) (w 0x4843f880c5026a 0x21cc4c980af036e 0x39c1e040718162 0x6846878af4821f)))) (q (q (q (w 0x27747828626833b 0x6de4ae86f90952 0x6540388121034d 0x8d61e58af4834f) (w 0x2e84176899309f5 0xb365898aea84ff 0xe241f883af1471 0x84469082d110c2)) (q (w 0xcce1b38a0c85fb 0x24ac45182fd126d 0x1ad47508f5b0be6 0x188476242fd86ce) (w 0x218473582d1051e 0xa3e35c8d211d82 0xd9c1478d41126d 0x247449f816d07f6))) (q (q (w 0xbf438d89510e3e 0x4a456a42fd91aa 0xccc4a982fd1146 0xcce0488d1885fb) (w 0x42408d814d1581 0x19fc3408b1b0666 0xd9c17e892b15f6 0xccc0a681088237)) (q (w 0xdc61b3833285fb 0x42408e82fd0309 0x46c0748d0306e2 0xc1c462411b86ce) (w 0x46c6d08b230212 0x16e40c5411d86ce 0x4740a78109013a 0x46e1b3811b1b42)))))) (q (q (q (q (q (w 0x48c09b81630211 0x228a08eca8f188e 0x48e1af81b31856 0x4c754852d1145) (w 0x24dc091890d0a9e 0xd7450689531a82 0x1ad433f844c8247 0x48c48e871f0d62)) (q (w 0xd7408e884d11aa 0x24da08ec11b01d2 0x213474e81239b5e 0xd7e7c188d48367) (w 0x1c7c08d811d0366 0x3e0a0d9c6371146 0x157449a43718e3e 0x24343d485950b36))) (q (q (w 0x21a20d9c71f0366 0xcc409c85791c6e 0xd7c34a82f50422 0x20c61d435f9146) (w 0x317c14a82470446 0x84476088611a42 0xd7c4a9894911aa 0x48c45181e3127e)) (q (w 0x1a547bf892b135a 0xbd45d988a286bf 0x3e0c46a81230286 0x26b4426835f121a) (w 0x25d47ec84908247 0x4221afc8a30a9e 0x13bc4fb8d63158a 0x1aa446a835f121a)))) (q (q (q (w 0x254c1f486ab06a2 0x484084435f8e2a 0x2b2423a437d8266 0xdfe1c086cf1ae6) (w 0xdfc55a8a1d0211 0x169400984ef1962 0xdfe6a0869715f6 0x25f21c0cc4d0a01)) (q (w 0x44473682f30e96 0x24ac6a089370702 0x153c451869715f6 0xe064a9837f121a) (w 0x1a34273874b0a25 0xdfc486854f0702 0x1054102437f92a6 0x2354147892b0bf2))) (q (q (w 0x23cc49f830b06fe 0x1c6c451895112a6 0xd7c6a089370e2a 0x21340d9891d0246) (w 0x1d3a1afc11d0236 0x28641c483ef15ae 0xdfe2ff83650026 0xdfc0888b5b0955)) (q (w 0x25442a7895d075e 0x1c544a983650e36 0xdfc5c1890c86ff 0x275c2ff836511aa) (w 0x6cc48e812306be 0x303208dc11d0236 0x243434d8e970272 0x5c4123411d9d3a))))) (q (q (q (q (w 0x4fc4b989cf0247 0x28e474b83b10276 0x4744a981b38422 0x24dc479893f1146) (w 0x36640ed8270823b 0x378448642719202 0x33a456284eb0212 0xc4c5b883890716)) (q (w 0xbd46b988f3127e 0xdfe2b08a5286bf 0x19e42738ab306bd 0xbd4138892b0b3e) (w 0x257431a8e0e84e3 0x2ef21afc6b91576 0x4840ca8a210d02 0x358c084438182be))) (q (q (w 0x13bc4e58381070f 0xa7e2a7829e8703 0x16242c581c309ad 0xd7c3c1853b0f9a) (w 0x24341c0854703ee 0x9c448e8ee1053e 0x39ac55d88f3127e 0x254c49b89510d72)) (q (w 0x85454182bc84e3 0xa7e1d982b50c8e 0x4444f580751219 0xc4a1f8c9cf072b) (w 0x24321cac2f5072a 0xdbc2a38dc90702 0x1b4449f8f691612 0xfc417a8937053e)))) (q (q (q (w 0x2fbc15e441b872a 0x254c20d8270883b 0x2f44486411d823a 0x42220dc07504e3) (w 0x10c66b989fb0a46 0x1b2c2b7819b1381 0x10c4665819b89ea 0x4c277896d1ae6)) (q (w 0x165426f824e888b 0x2474127cdd90b36 0x45470b83ba8893 0x18d43df8e650f4a) (w 0x145c33784e9084a 0x8546e485130736 0x113617a81430662 0x14f4237c38b184d))) (q (q (w 0x1ca43cf87c10776 0x75c089811510e2 0x85c22685490a9a 0x11246e48331042a) (w 0x2544222890d0286 0x24dc08e86ed0836 0x47617a88f3127e 0x160c36f86c31841)) (q (w 0x395c53e81cb02f6 0x2cdc08981150cde 0x50c19882b311e2 0x24aa0ebcdc905ea) (w 0xa5c0ed81e31eea 0x23cc49f814303ae 0xa5a0ebc9510b8e 0x15bc665429783c6)))))))) (q (q (q (q (q (q (w 0x17943278c410862 0x253414b88a30bee 0x23cc49f83310412 0x10dc4a882f50b8e) (w 0x1bb40eb890d1d12 0x75c364827083af 0x112408e816d0616 0x137c7f28cca83af)) (q (w 0x145a138c59b19fa 0xec43c28a8d0c06 0x257423d8abb0766 0x15844868ccb0286) (w 0x1c744a885670ad6 0x106e2a388f3127e 0x13f456480690809 0x13c40cc81bb037a))) (q (q (w 0x35cc6f48df31996 0x24340a1832f075e 0x4c138841b1882 0x6f64a985c705ea) (w 0xcbc58382b31ed1 0x243474482718662 0x1b4436483f1072a 0x5b417a830b127e)) (q (w 0x50c64d890c872b 0x18a448643f18272 0xdac2fb896b12ea 0x5b4185832707e6) (w 0xcbc1d783310412 0x29f220dc2f507e2 0x1cbc36987c31c86 0x290c0f6853b0a7a)))) (q (q (q (w 0x1b7c7558113022a 0x106c1c48a191492 0xec43c1877f0ed2 0xfc4198832f0566) (w 0x254439086b91576 0x254c0de891d072a 0x23cc49f811d03ae 0x141208ec2f50236)) (q (w 0x3f120dec6d91d36 0x47608e884d0026 0x332443d8d1f0211 0x75e1ad8d0313b6) (w 0x4dc6b8439581d2 0xfc418d810887e3 0x93a18dc11d01d2 0x34f4772424f8afe))) (q (q (w 0x2f5c27384f10a26 0xc6c6f0890d0286 0x4741ca884d01d2 0x3140468dac8637) (w 0x2cc0848ba11996 0x6b45c68ac5032e 0x4c1ce8acb0352 0xe5608e882b01d2)) (q (w 0xe546bd89e51145 0x213408e80e90026 0x4d418d891d121a 0x3a40eb811d01d2) (w 0x4d411741d7823a 0x4c29680e8845f 0x75c074822f1146 0x2c94415411d823a))))) (q (q (q (q (w 0x8be0888da483af 0x42218dc3070211 0x16e45ac43959ae6 0x23d21f8c1551b42) (w 0x10c6009841b8d46 0x4c3908b61175d 0x75c084444580ea 0x140c08881331c8a)) (q (w 0x15cc2bd8ccb0822 0x2bd44ad8ad083af 0x2d7c0df8f4b0c9e 0x1a3418381d71bfa) (w 0x111434e89b10d0e 0x21340098431121a 0x228c1e38339123a 0x2bd460e41d787e2))) (q (q (w 0x4c1e6801105d2 0xe8c39040118dfe 0x2c5417483ef07ee 0x44222890d0d46) (w 0xf1c0eb86ff0026 0x1c24737401191aa 0x2e3c19083a707d6 0x222c04c81371aaa)) (q (w 0x29e44518a751056 0x75e426801305fe 0x40c57a83eb1cdd 0xbfe6958099015e) (w 0x1ca42328e790991 0x5ec08980790e62 0x70c1428d5902ee 0x3a409982ff1056)))) (q (q (q (w 0x23cc49f801303ae 0x2544011884d078e 0x574486810900ea 0x4409c816702c6) (w 0x4648e88d507e2 0x32c40ebcac30729 0x2354218890c85ff 0x66466543a3823a)) (q (w 0xe9e0628b250372 0x162c46386d9115d 0x1ca46c98e791256 0x3d45588c970222) (w 0x29d404182851c8a 0x12c1d3882b0386 0x254445188f3127e 0xd341e3838700ea))) (q (q (w 0xe8c42680e91586 0x2354008834f068a 0x3d608d891d023a 0x2e3404c80af0549) (w 0x58c53a81091056 0xd1656180130272 0xb240df87030595 0xb1e1f48af5058e)) (q (w 0x391408483a71055 0x422164c1110266 0x6b405b80b903ca 0x332c1638b390592) (w 0x1a1434684f10686 0x4c1a280f50cfe 0x141c1a688a3078e 0xd3c1d1884d1586)))))) (q (q (q (w 0x247408e88d50022 0xa6c7c740b98236 0x6fc2bd872107ea 0x119c0098109019e) (w 0x1aec274853281eb 0x6fc23285470a76 0x29d414280d11de2 0x2d441582870386)) (q (w 0x65c07a8023171a 0x23cc49f8013031a 0x126c48e807512a2 0x6ec25f81b881eb) (w 0x2bf453f8b6c83cb 0x4244158435011a 0x6b408881331c8a 0x79448e801301ea))) (q (q (w 0x14ec0118f4881eb 0x18d436f810914ea 0x3b435c822d1056 0x12f42588953059e) (w 0x3440df85470af6 0x6841c48af507ce 0x228c479893f0026 0x213403a8951069a)) (w 0xf1c0f2849b069e 0xd3445183c701ea 0x24741a7884d1586 0x1eb))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17614035657403322253988199937570127876),(4,127008962437301),(5,9335178527110239469730),(6,1805979735667294212),(8,1117015865239142454),(9,163),(10,119860593524869),(11,1040432681274720422),(12,1135037408158392442),(13,119860593524871),(14,1040435979809603719),(15,119860593524883),(16,80273342496881),(21,2951623180726640427013),(26,936845489248256133),(29,1121520014622662780),(30,918837689620578448),(33,138550613180540),(34,619037123106298518987569537158),(35,17047003262),(51,127557309071495),(56,125354057506916),(58,2072663),(63,391835709247488007),(66,885524789128048197636),(71,1108009218089869462),(74,279807698249605407915045617680),(80,76775866388575340004491462),(92,15034073200),(105,508950742452011053),(106,101166278189191),(116,1474612),(121,12349284488),(122,614085966969232348645948260439),(123,262472003489930288054682533909),(128,1040457422702567571),(129,57430913236218002401271948),(130,1491011),(131,92919806763141),(132,9798992004),(133,9187550532977523703905),(134,8560253110688288637014),(135,797226204553945229),(139,3468379712220525805572),(140,567044850345256671828792901718),(141,2039920),(142,917559),(145,1512804170622910521365),(146,84122707042437),(147,247725470450524196),(149,16980385975),(164,1010196854899879905402200621122),(168,68727664648261),(171,117660429172822),(172,824242854582845526),(173,9408947486807612121250),(180,319781964573900807),(205,1148538315932450948),(206,7010614017409712005261),(209,1026943325017047140),(211,125354191757412),(213,139103322169548),(216,108099036849946628),(217,314468810313032924497208221721),(219,1416267481563093019559529686223381894827294764),(222,44734867466674400601219113),(224,563000534983155732),(226,62128782958640),(228,140204713033911),(229,391843405828792327),(230,32039854985043497856811029),(231,4685972942113311342617),(232,5050891988826462662457761843183748),(233,15503909047),(234,103914721648783),(235,1499270),(239,13758529669),(242,113812205420694),(245,9298199470570907009192),(246,10773348923201055662084),(250,38085074302354262623354902),(251,69825297080375),(253,9372081034555299676359),(255,932334193576419462),(256,810742502202318980),(257,1026915284316102788),(258,9187523509728142852264),(259,1026919682631049348),(263,55529364168745),(265,463926292795170823),(268,7181484118),(269,10847144912193109426215),(270,10847144907794660253702),(271,609128765760427314933107130503),(273,571987392802971689),(279,15369691157),(280,37481238784529428497416236),(282,12819341474),(283,28412966742138079974432772),(284,574473698252265855907775185030),(286,56630687752199),(288,4685981960860659458085),(294,13154820243),(295,17114603632),(296,47832446869511),(297,16779034843),(298,70126220505415531538866201),(306,1761301),(309,7181353014),(312,37480611392546948035944470),(314,1806001728584532012),(315,1605653),(316,3763487110844574400551),(317,1012666085185398941849200246788),(318,508966138030661649),(319,999896434928132238),(320,1031446924644434117),(321,486444288650149893),(322,563003284902903825),(323,102266259734690),(325,29140346839060),(327,250468926083807469526879896883590387376169),(331,2535563674272599466825920662413334),(335,572013781216280623),(338,851269399746805896),(339,16980361435),(346,30239925592079),(351,1135007721545826428),(352,8523080338336983064600),(354,1107986125795115161),(358,572019281996005446),(368,9298203974172413665476),(370,125351506649129),(373,65894242622850079749456006),(376,77380661402800534737715344),(382,101165338648708),(383,14430126263),(385,508950742586228783),(388,391851654649405465),(396,3468379737510098706453),(397,100617327526020),(398,1153060608197476558),(404,314470019238983161108970790934),(409,12349284487),(410,391847256132943897),(411,74357129229046807056466023),(412,855785096552431766),(414,1022421581367271574),(416,2804215876716876439558),(419,314467601055266492132563820548),(420,1031438677166071944),(421,936832844864536709),(427,136901479833748),(431,21104029996758604189170456233704349749),(440,16711950519),(441,441397847553171511),(442,463922444504342535),(446,1220742),(447,137454054760658),(448,1818839),(449,88859811125191751070040070),(450,563017031214342189),(455,283753167957860360),(457,17114800360),(458,1196166),(459,1153060604170485913),(460,495452590235639891),(461,51682885181459),(463,572017632728301606),(465,917590),(467,7600914324770639634544),(468,1040449725516660871),(469,4685972942114318180374),(470,463926291520200745),(476,174830805049398),(478,12818825270),(479,1126003273486491802),(480,797226204553945230),(481,140200551743650),(488,105015642783906),(489,631423775873361286408464285858),(490,140202632241302),(491,1040432131183337622),(492,9445881510650212442287),(494,1148555359436914863),(495,999908531435126919),(496,9408947489558941622462),(498,981902929958592674),(504,101167351930992),(509,548888),(514,887298196832829572),(515,896305396087570564),(516,950348591616016516),(517,124809201172684),(519,178125984538628),(521,8560320698774472671368),(525,14429905058),(526,38387453335714109019439118),(531,4575269945379467411500),(533,1468229559387799623),(534,1468220762757849094),(535,1468229558850871302),(536,1761463),(542,8560329705974398599375),(543,12282175624),(545,1035945575865442438),(547,108314513014917),(549,563012081197621296),(550,171523084265777587851144282796035953565721),(552,76775977064533432580210785),(562,15053020595190753755202),(564,923326993851793540),(566,549493036447842323),(567,68725651234869),(569,441403896880578610),(571,14647106643980540108804),(572,4612194980714175078420),(574,486444291670548557),(575,563017031214809165),(584,423386197419933721),(585,140754468937876),(586,563012082606710829),(588,584376917884737610024945615016),(590,122060489080974),(591,69827377635407),(594,15369650357),(595,38387453479846891496267846),(604,69827377741871),(605,4685936913317299150873),(609,12027772588649064611918),(615,56631426015279),(618,508967238280781841),(622,631419243840500862888850063522),(626,15101313169),(630,1751949738842415122),(635,122060220588179),(636,1000293939306824141793743487026),(637,122058542899342),(645,2213857015963320467462),(646,981899629007347752),(652,2474706541639984282934696663859250),(654,122060220711062),(656,172882219972604732199567167914137377931330),(658,9076838537839242788999),(672,191323345518685),(673,572019281995980887),(674,8322211907),(684,17614218290707897049534109230584750124),(685,311992929939422362203222278210),(694,67627347927078),(702,936837792666845320),(712,572019281593229374),(716,9445881507354227892414),(720,213861857525859),(728,3726683684792017559557),(731,1010196855158174857030407831584),(740,1144034166146474110),(748,131400163369054),(750,130857387729111),(751,98410317651988),(752,140204712779959),(754,1071984270166769830),(755,71335072983970152234524722),(756,631416522429119541329473060934),(768,4685981958111478079526),(769,69827377619015),(774,572025877991931983),(775,32989308690452),(776,88859811120683203371794438),(777,184661330094096391),(789,13429788191944442740780),(793,125908712800453),(794,563017030140936269),(804,110621398517234025747955790),(805,9187523484987318648886),(806,13503584176538181550126),(810,139654017630382),(812,139654017433774),(816,68726724976693),(839,16980582583),(855,125906094301220),(865,563000534513369133),(868,76473081297118850762317849),(875,15052975561944064507982),(881,20771479616315401206964439781539463174),(882,70126220757660545743331415),(883,17114800311),(887,47832917008403),(896,15101255863),(899,1153061708313116862),(901,136904097587362),(902,6632662411320140293001569326694466),(905,51683154124822),(913,1751936540138848260),(914,122058542596243),(915,1769950938648330244),(916,1787965337157812228),(917,17593863946245),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(921,1153061707440677047),(922,77378041429181272033124453),(923,3252489),(924,3318025),(927,3219725),(928,3318029),(929,3186959),(931,3318031),(932,1765480327390117934),(936,3252503),(937,25994340335139282386731012),(938,3350807),(941,3318043),(942,3350811),(944,140754468405410),(945,3318049),(947,3219749),(948,3252517),(950,3350821),(951,3186983),(953,3252519),(954,3285287),(956,3350823),(957,1769972931565568044),(958,14352044320389790793794),(959,1783483730447679532),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(966,3285297),(968,3350833),(970,1876183),(973,1842040421409570860),(974,218259904036963),(979,3350847),(982,252569087675446006927650267140),(983,218258158952452),(985,3187015),(987,3252551),(988,3318087),(990,14794766178158820032578),(991,14942340130748496445506),(992,14610298737421724516418),(993,1824007332880343058),(994,1787978535861379090),(995,1801489334743490578),(996,262472305868950137102397882384),(997,2089179),(999,2150098843603716459575852614696964),(1000,224307217989731),(1001,27204004155144888637243396),(1002,216060880781411),(1003,67625804152854),(1004,1639378441399312433),(1005,172884213875445636268416117091897860112430),(1007,67294743390343628106073905321132367893),(1010,140754467790909),(1012,3187055),(1013,3219821),(1014,80273342496875),(1015,756685010740740136),(1017,727939572700690847966047551493),(1019,3285357),(1022,1143994578694602878),(1024,32040076413534073967386690),(1025,1121527164602958022),(1027,963850593599782998),(1028,819735405523927094),(1029,1824010631885045836),(1030,9445881522745243009197),(1032,15906668685),(1033,8523251547150365327510),(1038,12282306695),(1044,2150158270771006118243477641109550),(1049,5839020087),(1050,123615875086324776118198292),(1054,127008023134343),(1055,1008886589873487968),(1061,9335115454171709292638),(1066,16845930644),(1068,69825095983126),(1070,463924641380319239),(1071,463918594066161671),(1072,454896551404675113),(1074,7895967656007152246870),(1076,140204511797470),(1078,15053034108739421585474),(1080,14499438108649850052614),(1082,37480722248663321169739820),(1083,981897982155833478),(1084,7181492262),(1086,123709689569486),(1087,68726724984891),(1088,68726255394893),(1089,1031414484353220741),(1090,123615875104352918053109764),(1091,307042076661112988414421516332),(1094,10268885125),(1098,486444288650321940),(1104,125354325606424),(1117,876624),(1135,1139537711398584407),(1137,2150098844208105591415719610859524),(1139,2150098844208105591415721020260358),(1141,1117012568181407864),(1143,1153061707238965398),(1144,30830818381368988665061396),(1148,1116972980930379896),(1150,1153060609606844620),(1157,1035945575865442447),(1165,20605184021130399021559869065257959430),(1172,391835709717291015),(1184,29139474259987),(1186,114358941220999),(1198,69827377741886),(1199,91816133959750),(1200,110621398472192531379150926),(1201,574473998380395573308752715798),(1202,17114603728),(1203,108313439240333),(1204,103366241173657),(1210,70126220505421030774726681),(1211,572025879736934462),(1212,67624126308374),(1214,51682885394454),(1215,572010485164728400),(1216,2056340),(1218,34088551882774),(1219,140754603188460),(1220,950348592085876873),(1221,84122774044758),(1222,1794196),(1223,14094344325),(1224,141303955292256),(1225,12819202210),(1226,572010484829118496),(1227,92919001432200),(1228,2072729),(1229,141303955308668),(1230,140754200363161),(1231,262472306053458114634320543810),(1232,101715094208552),(1234,2089185),(1235,140204713124072),(1236,141295700902008),(1237,1148519072331514006),(1239,1148518522240049302),(1240,1148519072331612310),(1241,1049422284114919448),(1242,1062975421309026473),(1243,101708449775640),(1244,127008962699430),(1245,127008023134358),(1246,101712878960664),(1247,572017632124526614),(1248,968383332164452484),(1249,2576175533086661015109635825705014),(1250,1720525),(1251,1499289),(1252,2535581007852477025574502607208514),(1253,14899929223),(1254,1679508),(1255,30240126828564),(1256,9335178504565552709680),(1257,136905774579798),(1258,1153058406153568342),(1262,262470492037476332793191841836),(1263,17613609736706072651375553358132822020),(1264,13892722821),(1265,47832447107091),(1267,17614035662355989179312936250324959236),(1269,1761428),(1270,1148519072331612183),(1271,572025878931587117),(1272,262474118076966323544475885574),(1274,51682885427219),(1275,135254360342663),(1276,1876115),(1277,1679507),(1280,13154803860),(1282,8560320673483221794948),(1283,16980385999),(1284,69825498669118),(1286,17114800312),(1287,123708951216278),(1288,572019281996005438),(1289,123615100264526885496700934),(1290,968375085894385718),(1291,563012082607030332),(1292,32989040254996),(1293,14430011540),(1295,84122707067025),(1297,69827377725500),(1298,454896551270432809),(1299,101165338525829),(1300,5152286701149666042906178862850184),(1301,1260136400556353030129405377748824362762518532),(1302,127558718603428),(1303,11275542568),(1304,1130473333042503774),(1305,572010484829143110),(1306,9150242661430939549736),(1307,2271904730338006202848682145497134),(1308,34088551882790),(1309,463926290647785513),(1310,9298203974172413624516),(1311,76171071437359852419358856),(1312,454892702644117542),(1313,65965089389670053909351535265074847765),(1315,563012082606932016),(1316,32989040255012),(1317,262474118076930293647676858374),(1318,8275532637455916043283586448203842),(1320,495452590638030895),(1322,1139538264443338957),(1323,684626311486185496),(1325,1044962122311065735),(1326,115452278095908),(1327,1076480171736342663),(1329,1148555905367113890),(1330,423386198426705945),(1331,30240126844950),(1332,4685909891719534927897),(1333,9076626847213796294806),(1334,140749837828258),(1335,125909249368228),(1336,14698053772),(1337,22542538678277),(1338,436871705521209361),(1341,1876121),(1342,423386197420032007),(1343,97317651882124),(1345,56628540219439),(1346,4612194984565687418948),(1347,9408947493954839863391),(1348,7674638260566366494760),(1349,135802438254779),(1350,8275537588913694137928542201675842),(1352,1144014920800567422),(1353,69825297104947),(1355,62129655373895),(1357,391858252256043033),(1358,14610298719827592028177),(1359,9371909852130196578344),(1360,122602056810528),(1362,20771378196846996932004104412875571244),(1364,77380661434359820144066734),(1365,1121513967375269942),(1366,140754200355045),(1367,968375087236694163),(1370,1126035161940942995),(1371,454893802491289620),(1372,1351813),(1373,572025875844210733),(1374,876592),(1375,1044961022799282309),(1377,1499283),(1378,1540243),(1379,15089733919008555704326),(1380,147),(1381,14698381460),(1382,563017031214735452),(1389,1044949475913932933),(1391,60480052420678),(1392,495452589698629654),(1393,1144032512986611838),(1395,508929300297359377),(1397,572024230469492830),(1398,68725852823612),(1399,10268778629),(1400,118210789040275),(1401,14429757573),(1402,12685000866),(1403,140204511772897),(1404,60480052568102),(1405,136905708314808),(1406,7305658333200229924999),(1407,139654017376430),(1408,262473513614020486333089488900),(1410,495452588557656105),(1411,33539064520726),(1412,69825297096763),(1413,572019281996062758),(1415,572025878663061551),(1418,74355727132373220223893654),(1419,17181712589),(1420,69827377872990),(1421,12349284485),(1422,563017031214735420),(1423,562979093835259945),(1424,2576128491969815615468933743214658),(1425,101165338640517),(1426,13758505095),(1427,136904701681848),(1429,118211258515589),(1430,1153024871049216145),(1433,8523251547150365376687),(1434,8560329707622524969126),(1437,1148519072331612326),(1438,1144051206965936152),(1439,1139506374780403860),(1440,4686036006804967432240),(1441,508967237811183693),(1442,9076843046387410083975),(1443,32039854985043497856811012),(1444,572025879736934494),(1445,1112515566226948150),(1446,936845489248239751),(1447,69827377856604),(1448,113811265822856),(1449,12617949337),(1451,1044962121102721159),(1452,100615582826644),(1454,572019282331623472),(1457,103365167186053),(1458,125908510998661),(1459,1044962121102794887),(1460,391843407506776071),(1461,1134986279256465449),(1464,454892702778163205),(1465,463893304023654407),(1466,101167352037526),(1467,101167351931028),(1468,1153060608466002139),(1469,69827377872958),(1470,14610330271413866733609),(1471,1130533264211607716),(1474,923334690366128264),(1475,95668384465036),(1476,553998283530739753),(1477,4612194980714644938793),(1478,12617654405),(1480,563009333827960868),(1481,17614360175953655691944139750933315588),(1482,508960090381459488),(1483,2150190453584585897409895756611588),(1484,139103657705574),(1485,68723436593188),(1486,91812442480676),(1487,9076870067985374904361),(1488,102266460979345),(1489,14647012062339038109700),(1491,123314603042287727034376258),(1492,69826371133531),(1493,8275537589216073184804686313168962),(1494,2292179711394285029385142635282476),(1498,1216014784571498502),(1499,7584178224),(1500,139104932700357),(1501,16980336855),(1503,1116974630197821560),(1504,247727118711201797),(1505,139103657795686),(1506,14647264289761727758386),(1507,38387195238940656766623769),(1509,34088551653395),(1510,1107986675685277846),(1511,170161456479579708008330961684668638199830),(1513,68726725247027),(1514,609136625549358428175966994583),(1516,1761461),(1517,37480611536681379444654146),(1518,37480611545690227966836802),(1520,1153061706366836926),(1522,68726725288027),(1523,9150553446643296927864),(1524,8523669571),(1525,572019281996062790),(1526,32947139726638968994381890),(1527,69822679752751),(1528,1794244),(1529,1135030816122437756),(1530,114361021636741),(1531,140204712902839),(1532,140754602655920),(1533,92367298945064),(1534,932341889620869256),(1535,981896880765149317),(1536,463924093772226582),(1537,1107989974220185750),(1538,56629546967087),(1539,7584178256),(1540,17181712529),(1541,135254830145719),(1543,572019282331623504),(1545,138553766846531),(1546,16912310332),(1547,572025879736918076),(1551,140202430939286),(1552,4649056922774018572332),(1553,8389484636),(1554,563003834994483255),(1556,1466516),(1558,9150521906049252991096),(1559,1153058410314768537),(1560,508963389318750249),(1561,1117010915222388856),(1562,69827176046639),(1563,144296839210555928772678149242342307151876),(1564,69826370822199),(1566,486444287844851717),(1567,1135030815584911414),(1568,15503966423),(1569,37480832969660160073408558),(1570,342311506240749574),(1573,138555177050236),(1574,887265758219247657),(1575,17114521750),(1576,9297807599672186118169),(1577,30239858483222),(1578,38387195225429858958237718),(1579,47833453633555),(1580,68725651152941),(1582,4501496501875354517541),(1583,33539064520742),(1585,59380540940324),(1586,463926293466570784),(1587,224305472905220),(1589,5435883867156147364742822828769284),(1590,454917440850272261),(1592,391843405828882440),(1593,59380540940356),(1595,55531578957860),(1596,96114288681857373186736174),(1600,8523702366),(1601,141295700902000),(1608,32040297760945562395926534),(1612,454889953395154949),(1613,15503909014),(1614,1040432130579177619),(1615,75319768064038),(1619,69826370846779),(1621,981902380337037398),(1622,1499317),(1623,9408947493957323702462),(1624,118211594346631),(1625,1108007568553853078),(1626,139104864944248),(1628,140754468503740),(1629,56631627382820),(1632,122408425186410819356295234),(1633,119688342092277903713206338),(1634,906210194089666827543604756526),(1637,119860593524848),(1640,135254360342735),(1642,609136625549358428175966994566),(1648,112712559526033),(1651,463901001544548359),(1652,144296838723706290810476723457673614475268),(1653,12349284502),(1654,851249056298344516),(1655,9150566960191495512184),(1662,17181712591),(1663,563012083211083824),(1664,6198795139782940852264),(1667,563012082606833724),(1669,74355727132375417971966087),(1670,7010609527006506008721),(1673,508966138030718993),(1675,508960090381033489),(1678,463904850171043881),(1680,3800484172986658979881),(1681,68915560935102388437680260),(1683,609138438975003851867372839078),(1684,572025879736918108),(1685,140749837713553),(1686,1121526065091354820),(1687,824251100920053800),(1690,1153061707239063714),(1691,2089213),(1694,123709689569415),(1695,563012082741321796),(1696,16711999672),(1698,1761476),(1701,855785096552431751),(1702,1010193228196248572405989523504),(1703,1876178),(1704,13503584176538181550119),(1705,69827377356839),(1707,122605681148044),(1709,950363987329343654),(1710,1139548159980568724),(1713,1720453),(1715,981897982156128310),(1716,508963389520404559),(1717,67074706038837),(1718,1761485),(1721,133),(1723,129757943210148),(1726,1148545463832297679),(1727,563012082741321764),(1728,69825498636355),(1729,1071984270166999255),(1731,5839020054),(1736,55529833930793),(1737,15369650324),(1738,101165338624133),(1739,15369183379),(1740,1876116),(1741,56629345574953),(1744,101167351931015),(1745,14647165178680061501444),(1746,15369691284),(1747,136905707823257),(1748,1108003719927685270),(1749,136899466543252),(1751,17181909223),(1752,123153825849411),(1754,136904768757913),(1758,130307430326444),(1762,6308945987),(1764,391847256133115929),(1765,129757943210210),(1766,84122572750871),(1767,508960090515251217),(1768,1761433),(1769,1071984270166909094),(1771,14430101639),(1773,391858251249393671),(1775,16980386014),(1776,15101255815),(1777,7932955736241568268438),(1782,53332421533776),(1783,9076748448252428738710),(1784,69826572509251),(1785,1843407),(1787,936861434247258248),(1793,114362498031749),(1794,423386197419933718),(1795,139654017433777),(1796,62127776063527),(1797,8523251547150365376678),(1798,1801492083522560018),(1799,2576128490155799620174094440783916),(1801,88859848212345678522023942),(1807,170161456337575601869779096912309474443270),(1808,12617728133),(1809,7600914342913118437519),(1810,981897982156013608),(1812,16040902799),(1813,391858251249369095),(1815,69826371084375),(1817,123615875086315979421130761),(1822,563012082607030308),(1825,2576128491667288936085707345477676),(1826,436871705521192977),(1827,950360688592978068),(1828,15235317908),(1829,1004372544080191591),(1830,53332622811168),(1831,4686036006804967399511),(1832,1116976830227726456),(1833,572025879535558743),(1835,252559716987521837668862312452),(1836,8412679160296561352741),(1837,19948751844240868136501252),(1838,2028404386586195586886435954900998),(1839,262460819745340580137078677510),(1840,572017632325853246),(1841,1008926177124515936),(1842,262474421489161483201370275844),(1843,60480052158502),(1845,572013781216305199),(1846,454892702778335252),(1848,32040076413534073967444034),(1850,572024230469533775),(1852,119687567288493311217205314),(1853,1253509),(1854,2150190453584401461496005454520324),(1857,999912929481638033),(1858,572025878663061566),(1859,463901001410486280),(1862,563000534983155748),(1864,129757741858853),(1865,4612194985664661921840),(1866,309519165997544756919495245870),(1867,463901001746030614),(1870,3800421122591875735577),(1871,1002769819717413776021634170942),(1872,140754200338616),(1874,508967237542346769),(1877,69827377856572),(1880,2576128492272046993798198600974340),(1881,851250156950921317),(1882,311994441502579288907440308268),(1885,279808000370424893023302664236),(1886,563012082606833700),(1887,144128933447737351),(1888,486445391383273513),(1889,4612194981816908029993),(1891,1605785),(1892,1008890439170834528),(1893,279807395833728110513388732462),(1894,144296838723706290810587421937615168020501),(1895,95669055668379),(1896,2150098843603716468584700197396484),(1898,563003286044237904),(1899,141299660521612),(1900,1139506374109200529),(1902,17614096554156082120614521895129235460),(1904,572024229798355023),(1907,68726725271643),(1908,572019280922157135),(1912,15089828501747556081668),(1915,8523251547150365376681),(1916,999903581216825479),(1921,1008906931979452512),(1922,572024230469156911),(1923,490925348289396781),(1926,722987208043732522256977526788),(1928,1116993323036344440),(1930,623991905946860888497117528197),(1935,7896026202252887867529),(1936,1116976830361927800),(1937,391843406298685460),(1938,1117016417612955768),(1939,1148554259388268664),(1940,1044949476048167047),(1943,17181941979),(1944,572024230469533743),(1946,1157562008867946598),(1947,495452590436704303),(1948,508963389318815791),(1950,62129655373872),(1951,7231902889799566033029),(1953,3726683693039764267029),(1958,129757741392005),(1960,463924642386616327),(1962,4649056922774018555943),(1964,20937491084450417059085756914458632214),(1967,137451705688242),(1969,9076870067983295602854),(1971,139104864895072),(1972,4575269945379467411493),(1973,4575269946479180365861),(1974,495452589698260999),(1975,1121524412534521910),(1977,62127776047141),(1978,15504023716),(1981,136901613240372),(1983,140754200477925),(1986,837764099563708551),(1990,76775866388575340004229286),(1993,127558718603397),(1994,114362363207689),(1995,572019281996046430),(1996,9150512905448879980664),(1999,136901479833736),(2000,8412404430827848237072),(2001,122106193731488467680346156),(2002,1013432525530955888),(2003,307042076661112990063823175724),(2004,65894242622850078675615876),(2007,1153060609606844625),(2009,144296839149656700434263349706304727998468),(2011,9408884439714383716527),(2014,1116976830362067064),(2015,418872699906048006),(2019,1130507972356915350),(2022,508967235126427693),(2023,1148544912465641617),(2024,1876187),(2026,238718270792957957),(2029,4095636590559383044100),(2034,17181712603),(2036,77075773283475643096572054),(2041,101167352037529),(2042,33551602663466231138934790),(2045,55617339782623201728381015),(2050,1153060608130375884),(2056,127005875118215),(2057,16980582631),(2059,1436706559140151340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2735977 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29d408489e11055 0x2e407a813902c6 0x228c42683a31586 0x2474008834d069e) (w 0x4608e88d50236 0x1a2424c8631043d 0x332c69e867f0d1a 0x4c7e884151a9e)) (q (w 0x3d617c846c8173 0xed40a88e4312b9 0x1dec308879f075a 0x2a7416c82d30ee6) (w 0x24ac0f18b9b0496 0xe9c41580830172 0x37cc084804b02c6 0x23cc49f83c71586))) (q (q (w 0x254c35c80e90476 0x23540958951049e 0x1cc03284528173 0x35cc65680b880cb) (w 0x257c495407391aa 0x25741d787951bc6 0x151c2118953126e 0x13dc5788c4f1376)) (q (w 0x13bc4a8830702c2 0x4ac2778cb1072a 0x1ce46a8073121a 0x2e627980ff09fd) (w 0x2e40f28fa50375 0x89c08484f3138a 0x2e61e3834d0672 0x2e40b1815d0211)))) (q (q (q (w 0x23540398d731146 0x2e61a783f080e7 0x4405c80731099 0xf92008c11d11aa) (w 0x1a8c0b08af1011e 0x23e1c485de80e7 0x3a205cc2c501d1 0x1e7c1da411d995a)) (q (w 0x586149831682bb 0x2f6a0d0c38d1d56 0x1d4481421f9c9a 0x93e2428340845b) (w 0x57214dc0751209 0xd94593415d8ef6 0x1c5472988da858b 0x42c31c88d9155a))) (q (q (w 0x232446585ed0b46 0xea2085caad0e3e 0x742163c44117aa 0x4046b38633049a) (w 0x13bc163843d1012 0x1a4c2d185ed058a 0x4045798abe8203 0x40608585ed0b46)) (q (w 0x29542288bf11acd 0x17b44d385a3082a 0x2ab408087191196 0x42e08a8edc8203) (w 0x7462f685a31f25 0x93618981131cb9 0x404162c3511a81 0xa8c0e882008203))))) (q (q (q (q (w 0x312c49041d19a5a 0x2e345628020858f 0x171c1b2864a8593 0x4440de42cb8bea) (w 0x6f60f18b91112a 0xb3e6b98ac90041 0x2244169c1bd1715 0x3dec08088cd0c2e)) (q (w 0x2362080c8d50596 0x4066a081012026 0x402165c61705a5 0x1cc42db4101858a) (w 0xb4e1e4880c858b 0x1fba16cc3c71a95 0xd9435943419586 0x2ada1a2c6930be6))) (q (q (w 0x2343fe43878222 0x13c452e43a38132 0x20c41678b670b92 0x3a417a81e315ce) (w 0x4041ae811b167a 0x24c434985f30d66 0xd1445480471eea 0x4940448408874f)) (q (w 0x152438940898306 0xea630b8a84824b 0x11621e6c1df0029 0xf9e22b85e514be) (w 0x27ac56481330041 0x8ec35289bc87e3 0xe1455244099a82 0x21046da8902886b)))) (q (q (q (w 0x11161b38d40887b 0x3dd2224c13501d1 0xb2c422841503a2 0x21446a0835d01d2) (w 0x111441b811b2026 0x10cc7e741d18812 0x11165a28b568813 0x1632097c12f01d1)) (q (w 0x34f4175445197ba 0x115a175c4df09b2 0x3ea222bc43b168a 0x1bc1f34015802a) (w 0xb74125406380c6 0x4dc55c8e4687cf 0x6c43b4137931e 0x152476a401f803e))) (q (q (w 0x5600d801488b3 0x358a236c6411d29 0x28421d840709e2 0x1a4c38a8013003e) (w 0x2865648daf0be6 0xd14259844519a9 0x1a4c05084331006 0x2862f98101064e)) (q (w 0x102a1a2c69319a1 0x10dc28d83450ae2 0xe9a1a2c6890d26 0x1bc3e585e50bb2) (w 0x102c2a3843b0be6 0x17642f2406f8142 0x6e2203c43b0be6 0x101c03586fb075e)))))) (q (q (q (q (q (w 0xe9a035c5470d72 0x14dc037806b0e2a 0x94c050840b1b5e 0x1ae050840b0d06) (w 0x358c29c80ff0809 0x2b24202406f89fa 0x76403584fd1ac6 0x1792035c0a10d12)) (q (w 0x6fc25e84b11e52 0xb3c03183e3019e 0x17cc34986b31b5e 0x46c035843308e2) (w 0x4044ba899a80d7 0xb1c6d785f303a2 0xd1403589112026 0x115a035d0130142))) (q (q (w 0x104427e82cf0d12 0x46c03585f30d26 0x2865d1898480d7 0x138c07fc55f003d) (w 0x1b72080c59b0b2a 0x1dfa0e8c38d1e0e 0x2c7c50c81d99486 0xd1617a8327020a)) (q (w 0x1cd21d3cb4911b5 0x13cc17544058e3e 0x3f446a7845b05d7 0x14f42904407882a) (w 0x1ae42cf8ee11a52 0x2cc712440b8c76 0x1b1c02284fe888b 0x115e1ce80e8808b)))) (q (q (q (w 0x389222dc35d01d1 0x1c7c67e8fe5162e 0x11d6235900488e3 0x198c335863f05bd) (w 0x126e2fc889a8933 0x1ab445186db0c2e 0x2a8443444a18d22 0x11c444c84a10d6e)) (q (w 0x300461b44a18e2a 0x44c4f588970286 0xc44189802f0222 0x1ac44e889f1126) (w 0x131c33144ab85ea 0xe2c75d8f3713ba 0x224c25586d9071a 0x14ec035889d113e))) (q (q (w 0x167c24d44ab8a7a 0x1284255806b113a 0x26f445184711132 0x1a4438a86ad0d4a) (w 0xd7407486e71122 0x1384076435d941a 0x29fc1fa8af50192 0x3c7c077449b8166)) (q (w 0x2f8438581bf04fe 0x126c712857b0196 0x1c5437388571592 0x1f2c1e78a0d06ce) (w 0x26f41ae81c3102a 0x11c444c86a5141a 0x126e725870a86bb 0x1ac44e8a9f15d5))))) (q (q (q (q (w 0x22a423888991146 0x1ac44e88570936 0x228c1ae88a90d72 0x11d46688e2486bb) (w 0x1c6c34a84ef1ada 0x351224dc35d114e 0x5941f844a18c66 0x13bc5bc84a11b52)) (q (w 0x126c34a88a30d5a 0xfc61ae88a70e36 0x389420883a51971 0xd74453871b1e5e) (w 0x3dfc51888fc8937 0x228c035889d0a9e 0x353c47e44a1914e 0x128433d867f0957))) (q (q (w 0x1c6c2388899114e 0xd7445383f1112e 0x22a21f8c49b08ce 0xd7445383f11a6e) (w 0xfc609489cc86bb 0xf3c2bc815f0e49 0x1fbc0998b2a88e3 0x32ca24dc8a908e2)) (q (w 0x15e40b281bf00da 0x22a434d849b079e 0x126e2ba838080db 0x22a403687cb1c4a) (w 0x3a4252889a80db 0x21fc45186e3163a 0xe0a250c893160e 0x1e8c3c08775084a)))) (q (q (q (w 0x18d425083bb0f3e 0x174159866f09ce 0x145c702897d0a26 0x27d444f8893024a) (w 0x34dc453806d112e 0x6540f244a19152 0x22340488e250fde 0x2460948183139a)) (q (w 0x4e40a18c1f106e 0x25f4250832e8307 0x1b444b83cf0306 0x2f3c45141e59152) (w 0x20dc19a85830943 0x153444f889312d2 0xcbc17989790a92 0x229c4c280e9073a))) (q (q (w 0x199445142f39a6e 0x1dec29e862518b2 0xeec2e7879f0f02 0x1f5c19882b304f2) (w 0x152417986710d7a 0x34dc45381e50a9a 0x1b444b8893113e 0xbd425042799152)) (q (w 0xa5461082b30662 0x227c44986df0db6 0xc0e6298302852b 0x4128805718d5) (w 0x19a4198838305be 0xeec326826705f6 0x3092128c8a30606 0x1ca42758c570b9a))))))) (q (q (q (q (q (q (w 0x226c53d88370e56 0x2c1c17d8b1d0662 0x8f444983030776 0x1ffc39e82511146) (w 0x1df43b987890f3e 0x16042c18e790f02 0x152417982950a7a 0x1b444b81e50a9a)) (q (w 0x227c4548d37114e 0xf3c0c182791126 0x1b6454806d112e 0x2054711802b106d) (w 0x6fc05e80c5019e 0xae01187ef1a5e 0x29fa067c075112d 0x2fe40b1810f821e))) (q (q (w 0x34bc0ce41838592 0xfac06480ed006a 0x111201ac85715ea 0x6fc1e080ed0af6) (w 0xd41648163018a 0xd63e583c910ae 0x33c2b78d6d1c49 0x33b2064c5e117ee)) (q (w 0x14dc44d81a90c2e 0x1414712840d082a 0x2a22067c8a3139a 0x389428680b314fe) (w 0x224442b87cb1586 0x20dc09480ce833b 0x228c0ce88151b9e 0x224406488a70a8e)))) (q (q (q (w 0x373c40a40cf8af6 0x6fc3f78837018a 0xf243e58ac30122 0x22440678d2f1146) (w 0xbe408980fa833b 0x12c3988ef109d6 0x1fbc0158837031a 0x1f2c56180910376)) (q (w 0x6742c085830b6e 0xf2444f88931a5e 0x225c4518cad01d2 0x229c34e80cf1816) (w 0x15f2015c8910192 0x20542868091815e 0x1dc089873100f2 0x3bc43e5817b02ee))) (q (q (w 0x227c44985830b6e 0x39ec41b802310ae 0x143404c8090831b 0x6346e788150f96) (w 0x225c0158e7b106e 0x215c45180cf1816 0x229c65680e90d3a 0x3402015c8910192)) (q (w 0x26bc0c08b23060e 0x20dc4db812902aa 0x15ec74140919122 0x3b40ea81828193) (w 0x215c0598a7f006a 0x2ffc697403589c2 0x15ec06580c904fe 0x345c40a80351c4a))))) (q (q (q (q (w 0xac04887cb1146 0x215c03688910792 0x269444c402b9152 0x270a015c8a90056) (w 0x2ea01ac95d1c1e 0x11ac5658a710742 0x15c44e5806e80db 0x35b44f58e250d8e)) (q (w 0x229c5fd889709de 0x4d41b5406f90ae 0xe2444d8b2d1b4a 0x345c36f8d29102a) (w 0x15fc39086b910ae 0xac45186ed0da2 0x2461ae8a2f106e 0x151c0748e7506bd))) (q (q (w 0x226c1c08bd90c2e 0x224c048853b0f2a 0x228c44886b9113e 0x1747fa40918056) (w 0x394c5a48635024a 0x2a7c0a1849114d2 0x228c376889f112e 0x2244048802b0d72)) (q (w 0xcda048ca2f106e 0x2bac31d8547078e 0x228c35181d3113a 0x35cc3f740bb8056) (w 0x205444e8ac32022 0x2ec54f8dcf1692 0x20dc35c88a30dda 0x246048802b145e)))) (q (q (q (w 0x10ec00e82331ec5 0x2c8469440bb8d42 0x226c7178b1908fe 0x10ec05d81eb0c72) (w 0xf1c69783411806 0x1b44451889f1126 0x35cc35080910d72 0x39c469440bb8056)) (q (w 0x353c1758592819f 0x33c44d81359fa2 0x151c2aa855308fe 0x2ec44e8aeb0c76) (w 0x228c42b889f1126 0x24444c802b0d72 0x1fbc4fd80728177 0x225c2778cb11ae6))) (q (q (w 0x24444c88570176 0x35cc56487ee80e7 0x2446f088988177 0xca425d40bb8176) (w 0x33e0a1863b15d6 0x11fc2aa83b30fb5 0x38bc58c8b7b1872 0xeac18441838d72)) (q (w 0x8743bb87b9085e 0x60c3218641039e 0x6360a186b9019e 0x1741a386f50611) (w 0x60c0c681cf0002 0x225c5178837019e 0x24403988910176 0xac44f88930d72)))))) (q (q (q (q (q (w 0x1be037802b9146 0xac5fd8dd7112d 0xae451806f059e 0x391c35985bb1a45) (w 0x1a3433f8505026e 0x4b40ef406f89fe 0x24623f846480e7 0x2ee3218c350cd1)) (q (w 0xe2c17b8c170499 0x251a067c6b9070a 0xd6c074413780ea 0x6761498b5c831b) (w 0x262c50783e30309 0x165424680411956 0x4a476381ad0b26 0x74e5a980e8839f))) (q (q (w 0x24445768389039d 0x377c2a985470a4e 0x7bc07441cf8a8e 0x77e1b080e883ab) (w 0x3a20f2c32101d1 0xc8c07441eb863e 0x94619280e883df 0x3a2098c13101d1)) (q (w 0xc04074427986b2 0xbae185836a852b 0x81a100c30b0401 0xc2c36442078616) (w 0xbee18588de85e7 0x812004c00901d1 0xc2c50242058616 0x10e02180e88603)))) (q (q (q (w 0x3a2181cc2f01d1 0x4fc309406f80de 0x167c31d84c281d3 0x2574254899e8613) (w 0x5e2185c6b90df2 0x47c432431f9746 0xfe41e581568643 0x39242e1415787ee)) (q (w 0xcc41118ed08647 0x299c22d432585ea 0x1ac4838aab0422 0x812194c365112e) (w 0x116c1b285f9082a 0xcd608a8fd4840b 0x1ac48382110245 0xbd418a8365112e))) (q (q (w 0x48e1948aab08b6 0xd9409182051cb1 0xec4192412388b6 0x8160f081dd1472) (w 0xc9620a840b1209 0x33a2194cea11209 0x1c5c2cc43379872 0x7fa1a0c5690792)) (q (w 0xd3c5ac833901aa 0x35458d815881ab 0xf1c06ac34f10d6 0x327443280f283ff) (w 0x4431d8907069e 0x32ac094898c81e7 0x237448487db08f6 0x1b7a1acc6430c82))))) (q (q (q (q (w 0xd641c586611392 0x190446e890903fe 0x1ae431d89070012 0x240c09589110022) (w 0x13f40ac8dee8013 0x35400f863300e6 0x149c0e7895d075e 0x4ac488834f0012)) (q (w 0x4431d89070d42 0x6f408e40099206 0x244828617182e 0x244400880f3112e) (w 0x20a2004c9030256 0x1994773836f186a 0x2c645bd8eab1cea 0x201a06ac6b908fe))) (q (q (w 0x6fc591811f00c2 0xd3c0aa843f16ee 0x2dec58c83af0a8e 0x240c09589110012) (w 0x5647f482f08013 0xa6400f80730202 0xd041f983f70e66 0xd3c34e83c90e2e)) (q (w 0x184004891280c3 0x2132004c86b1206 0x3e32030c8451a0e 0x23e2079c5f70452) (w 0x21f2080c08d1c06 0x654234411d89b2 0x6fc0dd88eb018a 0xf6c78883e10192)))) (q (q (q (w 0x32ca0acc0130d3a 0x79c6bf41cf8d36 0xa666b98bbe83ff 0xbc66b9812108d1) (w 0x4846b98de10211 0x145a1a0c4ef09fe 0x1bd41acce0512c6 0x60a12ac14304aa)) (q (w 0x39343e041839ca6 0xd6e08a816f0e52 0xd764908c3f1221 0xd8609583411191) (w 0x21bc481841b1195 0x3e9a1aec35d06c2 0x38bc33286691dd2 0x15145fd80431482))) (q (q (w 0x3ca021c35d00ea 0x24ec3508ef70d16 0x3ba4240888715f2 0xd3471786650cd2) (w 0x23642a286ed0086 0xaec008835d00ea 0x98c1d982ad0566 0x792021c3af0552)) (q (w 0x1c4416940f38d02 0x48c1b3884083cb 0x7ac3468d928247 0x4be22b818d025e) (w 0xc042f78e97120d 0x4644648139112e 0x13c44c48d0b030e 0x201c33f868d0d12)))))))) (q (q (q (q (q (q (q (w 0x4bc4358d971b26 0x3cc18141199b2a 0x4e474b40f383be 0x1c7c6d588c901e6) (w 0xe404d88970012 0x1ac4838903006e 0xe61b48a26806f 0x26e17a8dcd0661)) (q (w 0x26a079c1df0315 0x1ac48388c90422 0x3e7c0798039112e 0xde2bf8037025a) (w 0x241c48684050075 0x243c091890500d6 0x243c091871f13aa 0xb4464f81888073))) (q (q (w 0x1be41d783f71316 0x1c7c09180370d72 0x15fc00488c90422 0x1ac483863b112e) (w 0x2834489890d0076 0x10f2004c90f0246 0x15fc01c80090bf6 0x243a004c90f02da)) (q (w 0x1c6c1cb40379b4e 0x267201cc90f10d6 0xda439a89050bf6 0x241c48680391222) (w 0x243c01b89d300d6 0x265c19081848073 0x8e201dc90f06d2 0x262c0a98865020e)))) (q (q (q (w 0xda4035803b029a 0x243c01c86a70d2e 0x3aec2b64037806e 0x243c09483568073) (w 0xdc094806e8077 0x55a037c90f03be 0xca204dc90f0246 0x241c44b81231a42)) (q (w 0xb4401b890f00d6 0x4a408c409b8136 0xa3c482890f0246 0x1c5438d89131222) (w 0x240c46e89090136 0xdc44b81230012 0x1bc487806b120e 0x28e2004c03b1192))) (q (q (w 0x19a401bc2b70576 0x93c65d403b85aa 0x1be2cf85af139e 0x214204dc6710db9) (w 0x13c400a40f398a2 0x31541a3401589e6 0x153c0a1849114d2 0x19f46574107822a)) (q (w 0x235a097c57b0233 0x3b4416414d9492 0x54e519895681db 0x24e20abcf2311ad) (w 0x17bc0c2c6b915d6 0x23e44b2806712ae 0x164c6b98ac90a8e 0x3f4408e894f082a))))) (q (q (q (q (w 0x61e7b38955123e 0x9fc25b810108a5 0x40626d80cb185a 0x13f41678b250029) (w 0x105400989f90202 0x61c0e1882d129e 0x26fa080ca7b109e 0x27e4084418d8c76)) (q (w 0x29ec0be884e83bf 0x8e603b81110202 0x1412127c6150645 0x366211cc4150472) (w 0x24a4563428f8892 0xf745c342bb906a 0x2bd41eb814c85a7 0xb4c0d68d570712))) (q (q (w 0xb4e15d85b6829b 0x1a34273814d02a5 0x4240998d930d0a 0x125c211843b13f2) (w 0x28f42de81db0826 0x4c2d185ef1eea 0x243c1478239082a 0xb4a0a6c1870f2a)) (q (w 0x2554080894311ee 0x61c3ca890f129e 0xa3c53d88a5109e 0x109456f851082a7) (w 0x55a180c54d0c7a 0x27e40998109103a 0x243c53d884f0202 0x392408881530f2a)))) (q (q (q (w 0x54c0ed8a6f082a 0x123c221834882af 0xc0e2fe8a3f08ce 0x26d47a68f110679) (w 0x10541e3834d0606 0x54c0a687950472 0xb120a9c153103a 0x50c4a082398e56)) (q (w 0x235c17a814319ce 0x23dc4a7815702a6 0xa3c4aa81011286 0x24e453d884f030e) (w 0x5363ca890f029a 0x5da0a9c3750471 0x213c1478101022a 0x207446b415794f6))) (q (q (w 0x29ec42781570286 0x55e01189f911f2 0x55c452808102f9 0x213c14781150202) (w 0x1e54487410194f6 0x153c4df41018202 0x6362a7818c82af 0xbcc49c8139196a)) (q (w 0x253c0c38795121e 0x5341478a7b109e 0x7c068800a8473 0x18b415381bf11ae) (w 0x212c35b83af0286 0x18ec5758e61137e 0x34dc1d289570a9e 0x24e40c38013129e)))))) (q (q (q (q (q (w 0x213c0a6828f05e6 0x8e43ca890f14f6 0x50c26783b48017 0x39844df866d0d82) (w 0x243c4ab863b15d6 0x1e8469b8547129e 0x23dc1ba839b0e52 0xbcc49c81870202)) (q (w 0x29ec427814d051e 0x2c2a38795121e 0x144c0a183b48017 0x28dc54684e90f4e) (w 0x40601b86f881a3 0x2e320c3c6751e85 0x2e9c3314239874a 0xb16386842c854f))) (q (q (w 0x15b2179c05d1cbd 0xc0e31d80bb1c12 0xc8661a82ab0ad9 0xc8e51c80591309) (w 0x166a18ecfd10639 0xc7438e8475023a 0xaa18ec71d140e 0xc8c72b433d86c6)) (q (w 0xd263988c66868f 0x129a080c3b30201 0xd5e24f86450aaa 0x21344078a571d49) (w 0x4ec09f872286bb 0xecc55d8fa286c3 0x1c6c435876086c7 0xb7475243698246)))) (q (q (q (w 0x984015436b903e 0x94622b825084c3 0x24520e9c45703a5 0x1c54491438394f6) (w 0x15542ac43978e3e 0xe8653d88cc873b 0xd9c6758b1b05f9 0x97612e802a85fb)) (q (w 0x398a1b3c36f194d 0xf921b7c5770ae2 0x10e42778d6d008a 0xeae0578ed6808b) (w 0x303a1ebc0431e09 0xbc0d843dd8c3a 0x10b21f0c3230363 0xd0449143eb898e))) (q (q (w 0xfe603a88c887ef 0x3cd2010c0210235 0x159c1b7411b80d6 0x8c6305823086df) (w 0x4d21e6c1330799 0x181c75a41358026 0x102e3238a50880b 0x28da07bc40101ed)) (q (w 0xff45a344018c0e 0x7361fe81cc8827 0xc821fec013080d 0x190c23642b18562) (w 0xd5e21283568643 0x62002c1e10009 0x6f410740198da2 0x83e174802a837b))))) (q (q (q (q (w 0xaa0f8c1f10055 0xb8c01541d583aa 0xba6177802a85c7 0xaa177c5ff0055) (w 0x17f401544078be2 0x10be2fb802a8847 0xaa1aac3550055 0xd34015436586ca)) (q (w 0x9e613c802a869b 0xaa052c0a50055 0x25c01540a7814e 0x22e045802a812f) (w 0xaa049c0930055 0x884015435386a6 0x896112802a8443 0xaa115c22b0055))) (q (q (w 0x7cc01542298452 0x7e60fc802a83e7 0xaa04fc09f0055 0x9640154227844e) (w 0x95e12b802a84b3 0xaa12fc25f0055 0x8ec101402b84b6 0x80611d82008407)) (q (w 0xd211dc23b05d5 0x18140db40359902 0x17041518200836f 0xdc79b42018b7a) (w 0x8a41a6833884b7 0xfbc1108af48547 0x59c1e38a150672 0x572175c327069a)))) (q (q (q (w 0x8447c43398342 0x69e0d388228043 0xc5221ccaf9125d 0x10f608a8179004e) (w 0x97470581f107a1 0x8a412b41f1869a 0x29ac71082be84af 0xa1c1828a8b032e)) (q (w 0xf1c1f7820f05c6 0x10fe1c48889069a 0x15442c080bb13b9 0x211a221c6b90a7a) (w 0x3c52222c06b05fa 0x2cea20cc1f90832 0xcea229c229069a 0xfc2e1445b869a))) (q (q (w 0x1124128403f892e 0x2a6c2e68a6684a3 0x2d62234c6730286 0x214208fc14f023e) (w 0xbc0f6414f80ea 0x232c437841a88d7 0x31dc3ef87828837 0x305c1c584791e62)) (q (w 0x1ae430b84951a52 0x106c481822d1242 0x24740f1891911c2 0xd2664c834888db) (w 0x11d6029805b02f1 0x398a0cdcd730335 0x1236437819b0936 0x62a247c3890351))))))) (q (q (q (q (q (q (w 0x124609480a7067a 0x124424dc2cb1239 0x8b44908a7b122a 0x123609489cd091a) (w 0x127e2e585cf0bd1 0x10ee21d822b0bc9 0x101c2d181f9157d 0xbbc1b286b28943)) (q (w 0x62c24d833c894b 0x126e0e98a7b122a 0x81c143830503e1 0x97c12e820f05c6) (w 0x1aca0f8c42f0452 0xd561aa825f85de 0x82253c6890401 0x26c44d58307044e))) (q (q (w 0x65c7c28020895f 0x860dd81bf032a 0x126a05cc86f0171 0x248405383331d92) (w 0xcce19e8507045a 0x8c6d0811f0211 0x27bc07a8b9b1726 0x24542cf821303c6)) (q (w 0x1ae40b6891914f6 0xccc283822d1242 0xe0a08fc34f03a6 0xccc08f88cb1476) (w 0xd4c7f9411f83a6 0xd4e08f89170452 0x47c48b86a10171 0x3b2403b81808173)))) (q (q (q (w 0x2dd41048233048e 0x78c08f891702aa 0x140a05cc3530172 0xc1c41f8ec90842) (w 0x8cc05c89150d1a 0x47c48b815516ea 0x245c3508155179a 0x45a05cc34f023e)) (q (w 0x78c61e8c771c86 0x5b436d8333156e 0x2aec48c86b90202 0x248453d891511c2) (w 0x2e44658507045a 0x185c7218648822f 0x1e1440286b90c42 0xfbc171828682ab))) (q (q (w 0xebc19e8197016a 0x2b1424781ad107e 0x12c1918b690252 0x5547558389022e) (w 0x29ec48a891910de 0x1ae408082f51576 0x8b4490811f11c2 0x2d605c88cb0a0e)) (q (w 0x11dc5b881e918d9 0x155430186730a2e 0x24643bf80b50c1a 0xbd455d8a7b122a) (w 0x232c47086b90202 0x141c11689210172 0x1bbc1918e1e816b 0x7dc1d8838b0aaa))))) (q (q (q (q (w 0x246447082f5016a 0x248405c88cb0d72 0x2d60e98507045a 0x2d4491848d03a5) (w 0x33fc15b8a40816b 0xc44e740b985aa 0x1dec3a440338066 0x185c24a8661022f)) (q (w 0x28641c58004823f 0xe2c3074155939e 0x145425185128303 0x2e6c509846483a7) (w 0x178a116ce950c3a 0x1a741e942b7885e 0x8a42038b348667 0x1c08988e2867b))) (q (q (w 0xd5634b835486a7 0x17e420a84a709f9 0x188c0f385ae8707 0xdd62a7837487a7) (w 0x1b34328820f050d 0x1086382870707ea 0x18c40fe841f16fd 0x114c3438af6883f)) (q (w 0x15a407f448d8d32 0x16fa07fcb170b2a 0x240a247c62f03e6 0xa3406940b5816a) (w 0x11ce295847281a7 0x7a1dbd017076d 0x2d3407780b3018e 0x3be1a6815a818f)))) (q (q (q (w 0x14ec29e86d91759 0x126e064801e82b7 0x108c20c44a3983e 0x129e01184128833) (w 0xe2441282e907dd 0xba405282608963 0x3aec54186648967 0x4541c686d919d2)) (q (w 0x273c4a08b9b0622 0x38cc0be44b585ea 0xe3458044b782ee 0x12ee50c89cf0302) (w 0x47c3308bcb19d1 0x210a25fc2f50c2e 0x79426e44c9816a 0x114c1ec8d5b0d16))) (q (q (w 0x1c441e4834d0452 0x24c04f810883cb 0x22c0b28afc87b3 0x912045c4410456) (w 0x5967aa8c2105aa 0x3082115c23f139d 0x17bc52a44d781a6 0x2d8c0f744d98b46)) (q (w 0x2e742f541318262 0x138e29e8b9489bf 0x1994278c4cd0c55 0x2bd436683be89e7) (w 0x3ac1738ba1035e 0x78404240f181e2 0x2e9c6488884810b 0x23620d7c4c7099a)))))) (q (q (q (q (q (w 0xbd458f42e787b6 0xc7e18f877e877f 0x9820dac1b50349 0x98604f842303f2) (w 0xf92228c4510b1d 0x35cc0cd89c113f6 0x299a0cdc51b0026 0x1a6c0cd44f59746)) (q (w 0x18cc50d419b89de 0x66e2bc819a89ef 0x326c03182f109fd 0x18e00984ef086e) (w 0xbc64e78f691431 0x14061d980370df9 0xc52281c367084d 0x82284c3131ed6))) (q (q (w 0x4c05780b10786 0x2c61f28be68043 0x4221e1c4070b7d 0x1a5409083e593ee) (w 0x13bc4f58d6309de 0x14360098b148243 0x236a140c5770501 0x1ad228ac931156e)) (q (w 0x1f94430451b86ca 0xb5c334451f9d82 0x148e1e583f48a43 0x14b61be8b650211) (w 0xdf408484471435 0x3c6b680b0888f 0xe945dd8ac5088e 0x6ea007c1210026)))) (q (q (q (w 0x30cc0ca8ac5046a 0x1a7c29284a10a5a 0xe02058c01309de 0xdf427b42358a8e) (w 0x2c404585770ae2 0x253c6e7882d030a 0x22c75982c88163 0x20b4058892d030a)) (q (w 0x255411a894f1b9e 0x373c695882c8117 0x4c42783270476 0x3340cf81b88163) (w 0x286c32c8e070a46 0x11042bb82810bd6 0x24e429285a30466 0x1bb4277852d1692))) (q (q (w 0xf1c56186a3129e 0x3141e040cd82ce 0xe2441683f50592 0x24b40f18b8b15ce) (w 0x253c1e38167019a 0x8d405888d70026 0x1c84045894f12aa 0x247c427800f0dda)) (q (w 0x25c152400f8242 0x22e0098b8d015e 0x30cc08483df039d 0x35cc2bc83cf08e2) (w 0x3e090800f12ae 0xf1c0b3820f1025 0x3a04bc34d05d6 0x4c077400f8682))))) (q (q (q (q (w 0x3e6e8800e8163 0xecc15a8e090839 0x83c171850c819b 0xd3435182eb02ce) (w 0x4c767803c81df 0xe2c1c6877e807b 0x43a0b3cba30243 0x7e478a410f8026)) (q (w 0x67e04f8418830b 0x264a0e7c013050d 0x4c53641f98026 0xa060098a62846b) (w 0x2e82143c01315e9 0x4c68642a58026 0xece0098d3485d7 0x2cfa1e0c01307a1))) (q (q (w 0x4c76c43d18026 0x1066009857c87bf 0x40a20ec01309b9 0x4c04441038026) (w 0x9fe009827e8113 0x1082022c0130089 0x4c0f844218026 0x79600981e483e3)) (q (w 0x3c2199c0130665 0xdfc00f40138026 0xdfe430892c81e3 0x8d410781f907e5) (w 0x83415882488883 0x245c38088ce888f 0x33045d383dc88e3 0xd4446c43dd8a96)))) (q (q (q (w 0x6e6eb801a89bb 0xfd201ccb970071 0x13de4ae83af1d66 0x143646b834d1ff5) (w 0x121c291c4830b59 0x150c4ab452597b6 0x1492296c00f121e 0x14962cf894311ee)) (q (w 0x1492212c42517d5 0x243c4ab84250a5a 0x24e4005892d001e 0x3c487895505f6) (w 0x20b417484f68a4b 0x1c84005892d1b9e 0x3c487857f0a9e 0x13de4a789570da2))) (q (q (w 0x2d02296c6d10299 0x1ae421a8b0b0556 0x148c4a188f70c2e 0x150c4ab86170b3e) (w 0x243c296892d084a 0xa6221ac957001e 0x1b40cc849d1df2 0x37cc79288eb09ca)) (q (w 0x243c0a18985075e 0xb3a24ecd73001e 0x235c1a681f10126 0x23dc738847b093a) (w 0x24e48f894f1286 0x27c51a8307002d 0x5e1a6822903e2 0x148e32085551631))))))))) (q (q (q (q (q (q (q (q (w 0x3c487852d0126 0x13dc21a893912ae 0x24e427894f0a4a 0x10444e680670531) (w 0x2c00b88d7093a 0x10bc0498527023a 0x13dc48f84351272 0x5e4a78525109e)) (q (w 0xb8c59982610635 0x168c52d8f8d078a 0x24e3508229085e 0x24b2130c197039d) (w 0x149400b852d0596 0x50c0c64017929e 0x247c2a7850d0533 0x243c18dc955063a))) (q (q (w 0x153c5758b89001e 0x243c4aa831d123e 0xacc52043c5801e 0x28441b383b505aa) (w 0xc6c5e3854f0c76 0x23dc3de87a3078a 0x2c49684251286 0x243c4aa831d123e)) (q (w 0x150c4a7431b801e 0x2c4968b430636 0x18ec427831d123e 0x243c4aa82fb1272) (w 0xc6e4ab894f001e 0x24b21e2c07f11cd 0x1ae4368814d159a 0xc6c4a7801712ae)))) (q (q (q (w 0x257425c815c802f 0x34dc4aa431b8aa6 0x1c1c3288286884b 0x108634c87170842) (w 0x10d60a182f51eb1 0x13de4a1849d871a 0x1436648805d0661 0x198a24ec49d142d)) (q (w 0x1e043ff83311aa2 0x50c17a853d0b02 0x12742a685490c2e 0x235c376894311ee) (w 0x5ea198c00f121e 0x1bb427b405380a6 0x1276007890f11ae 0x1432198c331129d))) (q (q (w 0x2a5c29e853b05ea 0x243c46b81430c2e 0x235c5328943001e 0x285a27bc00f121e) (w 0x24b419884f7093a 0xcc64aa894f029a 0xcc424ec9a5123d 0x24e417d8017109e)) (q (w 0xb22198c00f121e 0x143641684f7a022 0xd34292c3d903e1 0x114e22983070a4f) (w 0x2e2c1c48ae70a19 0x534496845303c6 0xbec4aa8017109e 0x3c48783311272))))) (q (q (q (q (w 0x107c1004331929e 0x2b1c0bb42818502 0x50c2a6858308ca 0x107e42f853d0a76) (w 0x198c36e838b1d75 0x5dc28985870cde 0x14f429d86170286 0x16b2286c1ff083e)) (q (w 0x217c28681131f7e 0x24b424e859f0c2e 0x253c4a188f7029a 0x243c19884250da2) (w 0x14364278017001e 0x185c4a184350dc1 0x24b4007890f03fe 0x1622296c6d1029a))) (q (q (w 0x1bb4296453189a6 0x5c198894f084a 0x3b2212c50d109e 0x185424b866309a6) (w 0x247c31c8e290586 0x261c00588fd1f5e 0x1b1418e81c91552 0x1bb44a789551352)) (q (w 0x104a076c69d0792 0x185c69f81cd0506 0x53449689430a9a 0x14ec4a7890f0da2) (w 0x109446b80ed0a7a 0x3c00b83310b8e 0x22c78884ae8393 0x20b444a82c3869a)))) (q (q (q (w 0x125e30b81770386 0x4540898e650a2d 0x14f429d8943092e 0x280224bc00f121e) (w 0x12bc4f684170266 0x125c7618139069a 0x724368814d125a 0x109446b80ed129e)) (q (w 0x213c00b83310b8e 0x5dc0898152829b 0x5c0a6849c82a7 0x34fc2538158829b) (w 0x250c0bb81c3105a 0x15342a485470b8e 0x7264a7800f121e 0x70c41689e102b1))) (q (q (w 0x11ec26688eb0b1e 0x253c2a385c70392 0x250c0e683a88393 0x3c487854d0a92) (w 0x2bc00943a9929e 0x56426d80c90132 0x23ac27181c3105a 0xf240e483a908f6)) (q (w 0x24b43e585470b8e 0x17a2009c94f0016 0x151c2cf81390a1e 0x3b40a683c90026) (w 0xcc42e3842511ae 0x213c005892d002e 0xb0a009c00f121e 0x24b4298882d1d86)))))) (q (q (q (q (q (w 0x171c076894f0016 0x109446b814d0026 0x5c24e80170662 0x121c2418c728027) (w 0x3262d183c2802f 0x168c11484070bc5 0x5360f9841c81db 0x3afa0acc0f519d1)) (q (w 0x8a437241c98386 0xb0e03e872e83e7 0x38144fa81f70f9d 0x6247de818a8663) (w 0x62e005837e8313 0x8d422082e3050d 0xdfe10781ce846b 0x4a053c0a70311))) (q (q (w 0x27479083a999d6 0x4a04ec0130312 0x29e00989a1014e 0x4c1a788d70316) (w 0xbb41f688ee8317 0x2760c5809c85db 0x35720c5c0d3084d 0x6b4250804110aa)) (q (w 0x39c7288102869f 0xbac13f83d500d2 0x24b2034c3cf07de 0x134c16e800b148e) (w 0x841768b848017 0x8605183cf0946 0x2fe40d281970549 0x5fc79083ab015e)))) (q (q (q (w 0x4a010c0690042 0x8d2034c9551332 0xd2c79040e79342 0x23ac50f80cb09b6) (w 0xfc40058acb105a 0x15fc39080e70252 0x1b44009894f0712 0x1a2065c09d00d2)) (q (w 0x2e4a780a70016 0x2c940758e510369 0x8479380b309c2 0x32c005882d0146) (w 0x2e04e83890026 0x3f942cd8cfd19dd 0x2b1404489668043 0x283c27f8f99035a))) (q (q (w 0x4a401083e307d2 0x2c48f80131d8e 0x3b5c0c440218752 0x3b1c2ca8aef0082) (w 0x4c039812d1e4a 0x4c790800b123e 0x50c467400b8042 0x12aa009c06b088a)) (q (w 0x1ab433d867f138a 0x10617e88528043 0x2112034c2fd10a1 0x29ec497407385fa) (w 0x1374506408990a2 0x28e2fc8392813b 0x146a053cec300e5 0x2442040b385de))))) (q (q (q (q (w 0x32e17e884c8013 0xca2073c71f0165 0x241c091871f1d86 0x3ae005806b001e) (w 0x82081c3691221 0x4b6035893b0e36 0x266c034829911b1 0xd5405989910e36)) (q (w 0x2c08182ef025a 0xe1c492417f801e 0x1a3c2fc8493119e 0x1ac49d812d0e36) (w 0x2f1c40c412d8016 0x147c48a418984fa 0x14545fe81891196 0x444408801f053a))) (q (q (w 0x18545dc844f1b7a 0x32e424980210706 0x34dc6b9868f0dd6 0x2c1d2871b1e5e) (w 0x236426e8ffa8313 0xb1c4ac8bc70a9e 0x69474e809c834b 0x40c0bf812d0312)) (q (w 0x26ca04ec00f0016 0x1a3c010883b0a3e 0x4b404e80690e36 0x44005817f05fa) (w 0x1a626d801e8043 0x162a04ecd730705 0xc746254103843e 0xc92010c00b0042)))) (q (q (q (w 0x13f2096c90911ba 0x274c096817f8cfe 0x240c483812304be 0x2c010806b001e) (w 0x42411382d88313 0x14ec23741a59586 0x10f40928e64836b 0xe6c17a814314d2)) (q (w 0x22c0d2421f8a9e 0x70c25886dc8117 0x4444928f230c2e 0x1ae427e84ff082a) (w 0xd940358355119e 0x26141d784a50cfe 0x1ac48b88cf0026 0x34fc48a401386aa))) (q (q (w 0x19fc27e840d082a 0x840098e4f094a 0x2ca009c1890016 0x107c68b411b8236) (w 0x252c02384b31062 0xbbc1b2839311b6 0x54a113c355020a 0x50c25988310386)) (q (w 0xe4c46d894b008e 0xd5408282ef06ca 0x84009811b044e 0x2ca08dc1890016) (w 0x2c009811b072e 0x2ce27d81ce8027 0xeca009c0130021 0x5fc57d411b8e2a))))))) (q (q (q (q (q (q (w 0xb2c48241538246 0x84096815302ff 0x2834489806b120e 0x48e007800b0246) (w 0x1f5c19a81410e51 0x1dfc74a86db17a6 0x1524169858308de 0xb2c04e8924825b)) (q (w 0xe4c46d415380d6 0x2bec49841899ede 0x62434b83510dce 0x153c0c4ce9d1d86) (w 0x2c010812302a6 0x6245a48152844f 0x4c0918153044e 0x2452091c00b0042))) (q (q (w 0x1ac48b809d1d86 0x4c00580210246 0x46c02040138022 0x151c2a7800b137a) (w 0x3c00980090992 0x48e5a480408237 0x26f4222825f0d22 0x46c00580210026)) (q (w 0x10405180a68237 0x48a020c4450a9e 0x111476180730146 0x1324004811b0082) (w 0x2c0108013001e 0x2600580130196 0x3e0358371119d 0x4e00580e70011)))) (q (q (q (w 0x78c6048ae71049 0x27403589250e3e 0x4c01080eb1d3a 0xe9a009c00b0012) (w 0x16541b880ff0a8e 0x84009800f0e3e 0x29a007c00b0012 0x8422280e7013a)) (q (w 0x4400780090016 0x160c1cd8e648013 0xc3c370400b8a7a 0x151c24f400f9722) (w 0x41c47840138272 0x9b410e8c5e8043 0x1e4c39383910ee2 0x41413883610276))) (q (q (w 0x13d2020c291064e 0xc9c082877f1496 0xbd401b80cc80d7 0x14ec73a87be80e7) (w 0x34a430b87830a7a 0x1d5a04ec6b90716 0x152c4c281911746 0x1b040fb83b106f6)) (q (w 0x29240178327020a 0x28e17a83130226 0x44c67482930481 0xbd45248313005e) (w 0x3f32053c327020a 0xf745a440cb851a 0x19e46f684ec819b 0x39e0f687650b42))))) (q (q (q (q (w 0x3ae32085510ded 0x16ba07fc6a101d9 0x1e443dd41078c36 0x28c1a2411b85be) (w 0x76346801c8247 0x54e16a838f1e09 0x20940c4c34d0115 0x9061e68108844f)) (q (w 0x60212fcb991275 0x741be427784ee 0x244200ec50509fa 0x9fe0cd827d9a6e) (w 0x1b0c3bf81170141 0x2d2a050c2f508de 0x3dcc18b428d8d3e 0x3bc46740d381a6))) (q (q (w 0xa660c0831e8527 0x676145819d062d 0x19c417b815d0df1 0x174a14ec5030626) (w 0xbdc163c5d105e6 0xb6628183130cea 0x672176c31d1221 0x140c473419d8196)) (q (w 0x67631d819c85df 0x2c217ec9eb05d9 0x1fcc39440b18d3a 0xb8c1bf431f8ee6) (w 0xf1c19d83ef060a 0x23c19d4325869a 0x8a41a683c7064a 0x572047c8db0d42)))) (q (q (q (w 0x6044bb81a1180a 0xc6c0a080ce8653 0xcee35c838510b2 0x32646780c91199) (w 0x24ea04dc09b0625 0x66c483434b9786 0x66c46d4351927a 0x66c48843559192)) (q (w 0x7cc46c436192b2 0xd96283825f0042 0x39a1a5c34b122d 0x288c08a81130b0e) (w 0xbd435c8a191492 0x11844b043699576 0xc2a1b8c7c51c1a 0xec40fb86210a52))) (q (q (w 0x241a185c66108de 0x354c12442938526 0x24621bfc6b9186a 0x11ba1c1c6071ca6) (w 0xcb21c3c66117da 0x248a196cc211496 0xdca1c7c9030336 0xe4e5e58a090fa6)) (q (w 0x3b321cbc38b0145 0x3bc46543a785ea 0x24240cd894a8753 0x23740cd88fe8757) (w 0xf0e03a89208767 0x28621e6c3f911b1 0xbd40a189cf04e2 0xe340b0809a87ab)))))) (q (q (q (q (q (w 0x84443c81b282c3 0x3a1c54181168367 0x383433c43dd9a3a 0x286414889ce87d3) (w 0x2e6c1f0832e8523 0xf4a197c2f50762 0x354c52043d38b3e 0x28621f0c6b9186a)) (q (w 0x23321f6ca4908d6 0xfe646788c90bba 0x574203c42707d9 0xb7c3358ba71412) (w 0x1e0c43a8cc11b9e 0x1da43bd87890f0a 0x21b468b440d8efe 0x107604a86fd0cc6))) (q (q (w 0x3b420fc0971209 0x18e4076c3f90d42 0x574149841d084b 0x1174266842707da) (w 0x1e143bf8769081a 0x1f543e18372881b 0xc8c10e87710eee 0x28c2a58bcb1472)) (q (w 0x17a1b9c1f70762 0x162c20ec17502de 0x330410d842b08e6 0x1ecc2d08ba70182) (w 0x134c26687430ede 0x39c3b2876b0eda 0x934017811303da 0x3ac17b83110626)))) (q (q (q (w 0x1094149424d8d82 0x10341b9824d0a06 0x1dfc3b48406849b 0x2454095892e86e7) (w 0x277435f8c78880f 0x198c33282df0996 0x1dec3cf878910ea 0xed42ab86fc881b)) (q (w 0x232c0d588c8884b 0x4ac48b41ab91b2 0xfe420380ff1276 0x117422f842487f3) (w 0xdcc1fc8639081a 0x1e143bd87e70f3e 0x1f541f44373849a 0xc8c10e87710eea))) (q (q (w 0x7dc1d88bcb1472 0xcf21f4c6c105ee 0x240c48a88cb086e 0xc4c08882fd0696) (w 0xfa41fc863906ce 0x936126837305ee 0x154433284cd110d 0x14045f780730d7e)) (q (w 0x1d4a1b3c6430202 0xc4c18b82f9004e 0x7e40594373809e 0x233421785a3091e) (w 0xcf420f40b391b2 0x2bfc25e84c10166 0xd9c14980ed0cb2 0x2ce12682a90dda))))) (q (q (q (q (w 0x19940e28481133d 0x1ce3218bef00e6 0x101a0e2c14b0879 0x2bfc23381ab067a) (w 0x1cc1fc86550cb2 0xf5c02186bf0dfa 0x93415486430166 0xc8c02040b38dda)) (q (w 0x273c50c8b710a12 0xd1c51c424d85ea 0xd9e7658d4c868f 0xfa66f68c5d0cd5) (w 0x161c2d686730a65 0x117c20783e90cb6 0x1bc46e782df06ce 0x1e143d886410dea))) (q (q (w 0x2eaa1f4c77b0f12 0x7245a180951982 0x299c028817b07d2 0x1d6c5d18a49031e) (w 0x1e0c3bf806b084e 0x44c1a383b10f0a 0xfa617a824d022a 0x16b416f84831a2d)) (q (w 0x1e144ee8ecb06ce 0x28221fcc77b0f12 0x19d41fc83b5876a 0x1dec213879f0626) (w 0x21c269845087f3 0x2dc40bb817d009e 0x3e40438178880f 0x1e33c87c7000e)))) (q (q (q (w 0x161416f866b0b52 0x1cdc3c384070386 0x2dc43e0877d0f7a 0x10bc6c14407862a) (w 0xd3412b440d9192 0x120c2d6859d081a 0x95e0be858f00ee 0x2ac24585ab000d)) (q (w 0x1e3c3c6873f0e72 0x70c2c182df0f12 0x186433582d104ae 0x76c5048407099a) (w 0xc5428482931612 0xbdc3608b710626 0x18e405983e907f2 0x15406e40078c82))) (q (q (w 0x345c03c81c90912 0x2e9c1b382df0386 0x1dec3c4878513ba 0x1dec397879f076a) (w 0xc3c1bd40ab8f06 0x1d6432d81910b6a 0xbdc3de841308a2 0x8a4217825881bb)) (q (w 0x16b42ce840d069a 0x31dc24182d103b6 0x133430c858f0cd6 0x17a06ec63901ba) (w 0x30610d842b0182 0x1dcc3db87290e8a 0x3020c8c7c10f02 0x3063a1876f0f66)))))))) (q (q (q (q (q (q (w 0xb7c3c4878710e2 0x64410dc6190cd6 0x5d40b781c30b0a 0xa4c36086fb01ba) (w 0x1c08a81130156 0x37605983e90c82 0x5bc0c884cd0435 0x1bd46e7810302ea)) (q (w 0x1c08a811301ba 0x37605983e90c82 0x103411486a1056d 0x1eaa0c8c4730b3a) (w 0x16b42078c450182 0x5d40b7865b0ce6 0x6442c585890a66 0x152c5048dcf06ee))) (q (q (w 0x1b0414980dd08be 0x45408980ab05ee 0xfa431c8641000e 0x3ac1fc40078166) (w 0x306189867105ee 0x345c16f85a90cc9 0x3dc5ed878f0cf2 0xc4437b854b1982)) (q (w 0x2d0c05582f70d82 0x140c0608113022a 0x373c1bc80948157 0x1544263859101d6) (w 0x2cc1f480070156 0x35c2d5848a800f 0x1f0c268866b0cf2 0x2563c189dd1d96)))) (q (q (q (w 0x2ae32d865d01bd 0x2b420786730b5a 0x1bc404a845f0a66 0x1e143d886410dea) (w 0x135204ac7830e82 0x1992060c9dd1d96 0x19e206bc66301b6 0x30435f86f701ee)) (q (w 0x12b411886788183 0x30423084cb0f86 0x17406b86190b52 0x1440bd81c7012a) (w 0x15040c78a6700ae 0x1d6c3b18ba31492 0x1dfc03584270fc2 0xd1c1d887850f06))) (q (q (w 0xbd412681150226 0x256027817c80af 0x7a417b8427062d 0x1e1436b40c196e2) (w 0x25604a817681af 0x1e40bc805501bd 0x196c32e8095038e 0x117c056840f0b5a)) (q (w 0x238c33a8a9301ae 0x1ec43a087630626 0x19043c28783084e 0x10bc6e940798182) (w 0x8a421f812b1206 0xc4c4cf847b0356 0x8a43508324815b 0x19e42ce840d0183))))) (q (q (q (q (w 0x1bec1c480ad0a5e 0x1e417b86c10626 0x57203cc6410c72 0x1e603c850905ee) (w 0x2b617e80971205 0x2b605682fd1195 0x240a06bcc5d0621 0x44405640db85da)) (q (w 0x2cc02b834b00f2 0x99414e4079800e 0x1c02b80db00f2 0x134c29040078166) (w 0x1e6001814a80af 0x19c43cc83910625 0x16447828a090f7e 0x16142d840ad84da))) (q (q (w 0x2dc433886750dee 0x5f404a808681bb 0x21e66185850e6e 0x1afc189879b174d) (w 0x37404386f70ce2 0x9b405682ad0cd2 0x37632180571686 0x15602c80550579)) (q (w 0x5ec028804d0579 0x13622887d900aa 0x382433482af00bd 0x1340ba816f0b0a) (w 0x1fe456387b70856 0x1efc23287c10b5a 0x282437e81cd0cda 0x190c5a185911e0a)))) (q (q (q (w 0x1bcc20e8102809b 0x61c1c8842b01ae 0x1e6456387b70f8a 0x1efc23287c1039a) (w 0x19a42638ba90226 0xacc15c82ad0cca 0x9b45a180dd009a 0x3104238404d8c86)) (q (w 0x198a02ac54701b6 0x15202cc61908fa 0x10c35f86fd00e6 0x1c321804d07ae) (w 0x28e407640078166 0xc540f68001043a 0x201417b87670ef2 0xd4432684050ffe))) (q (q (w 0xb7c79e404d8c72 0x1dcc3f5878b0c56 0x28e4191821d0ee2 0x11742548dcf01da) (w 0x13631c8351009a 0x142417b82f5076d 0x26e4498404d809a 0x1560f282291226)) (q (w 0x17e33284f10cd1 0x70c3f5878b05be 0x8745e087710ee6 0x142462f813f068e) (w 0x273c50c82710276 0xd5417a804d05e2 0x1361a8836100aa 0x1e2c16f862b1989)))))) (q (q (q (q (q (w 0x131c26687e90ff6 0x1d943b6876909a6 0xde41f68a4901ce 0x44c1a381171842) (w 0xd5417a804d022a 0x1361b0835100aa 0x244c039caaf0a4d 0x2ce1a681e50452)) (q (w 0x9fc06bc9eb1225 0xd5412680df8222 0xd4402685a70166 0xc74491404d86c2) (w 0x39e1b080db0336 0x3b60be8bc11cb5 0x3de70482ab09e5 0x3dc51c82ad00bd))) (q (q (w 0x28641c887970fee 0xd4402a8355006e 0x39c026826d06c2 0x7d409f8040809b) (w 0xbd44e78a1916e2 0x1342d380b306aa 0x1c06f836106a2 0x24c40cd8904800f)) (q (w 0x13600181c48083 0xaa02ac4a103bd 0x35b41b7405f814a 0x1c00840b39882) (w 0x24340cd8952800f 0x1e10c800681bf 0x414474809711b9 0x8244dc81a2812f)))) (q (q (q (w 0x18c00f40e794ce 0x18e62085770ae2 0x3de2d18a5b00a9 0x1a081cab50211) (w 0x1b408e4007812e 0x151c27285931ae6 0x23c40a183590222 0x97c21783650786)) (q (w 0xafc151406d8a0e 0x24c0f883c7013e 0x1bb403683cd069a 0x17a036c50704be) (w 0xf0c0ed80f305d2 0x151c21a84211492 0x72c02e817b0a2e 0xebc10482b31cae))) (q (q (w 0x372408a811314ce 0x151409b88f10286 0x97c0368959085e 0x17e00380750a0e) (w 0x168c7db814d1ee9 0x8a41a684531ab6 0x10bc02f83cd05ce 0x141c12f806d12b2)) (q (w 0x3da003c00700ea 0x193c097405f885e 0x26941e140f79afa 0x4be21888ce8257) (w 0x18a0a5c2650522 0x1c0a5814d885e 0x61e1e0845a8297 0x81c32984d9003d))))) (q (q (q (q (w 0xf64084802b0876 0xd3c56282e3044a 0xa241d283d11596 0x76c086402b885e) (w 0x244a0d1ca490323 0x44401541ab84fa 0x52c12f80070522 0x24c18385248057)) (q (w 0x1a84114834d030e 0xbec14486ed1192 0x61c0f28912830f 0x1c17d802b1192) (w 0x42015c14b04be 0x15449781e7020e 0x395c0258e2b0ce6 0x50c08a811314ce))) (q (q (w 0x23ec13182f511e2 0x73a083c91104be 0xd3422983331f6e 0x41c1e68229085e) (w 0xac488806d12b2 0x1c144814b04be 0x7dc3e384f8800f 0xbbc397800d1412)) (q (w 0x4ec1958011084e 0x8fc18e8179122e 0x88c10280e90626 0x99455b89cf03c2) (w 0xbd4283893306a2 0x2892006c327020a 0x39c64081f7084e 0x31046b681390a8e)))) (q (q (w 0x3411182f51936 0x358c571402b800e 0x3401584ef1936 0xa42006c19b000e) (w 0x4bc006c00d04ca 0x206411c83e48057 0x27ac07e843109de 0x2cc64d813914ea)) (q (w 0x1a6270806880db 0xa34003806d0055 0x15c4120400d801a 0x310441e8cd102be) (w 0x24ec34f84ef1936 0x76c7ba400d801a 0x2adc4e789050057 0xdb))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,2150150837085366486082543937691666),(3,5608368700840147746841),(4,983093),(5,170158797820741759521592808424928622878724),(6,7932784567015033970713),(7,4612172462718655569941),(8,112),(9,631406850763983922251910406167),(10,14161658060),(11,56631627587661),(12,130302061027450),(13,119861197504647),(14,127006747902135),(15,14631420108),(16,314467601165946956575693668377),(21,15504023589),(25,37936842579973),(26,2576175533086661015109635825705004),(27,61026586763311),(28,1371649654953841842581422654292121643663900676),(29,4169324478868675223593),(30,918837689754943632),(31,8449626711987856711813),(32,125352782102614),(33,572025328839942191),(34,139103120842951),(35,17047003262),(38,688320655740280225601519927301),(41,319773167407251463),(42,127008962035752),(43,508967237542338577),(44,508967237811191885),(47,127008962437160),(48,8412399913478956482584),(49,15571149015),(50,114362363994247),(51,127557309071495),(52,14631444625),(53,144296672407940112621933042039261132537860),(54,69823361676548190608105492),(55,31133566345106709557747718),(56,125354057506916),(57,571997214854492435509351456808),(58,2072663),(60,10256777044238822064133),(63,391835709247488007),(66,131234037019068516830590083078),(67,1416241615949085525769736838750315568093593604),(68,138546787418136),(69,101167351865384),(71,76775312508774249826418708),(72,8275532640176109835900290660417602),(73,9371986446864805716008),(74,17593863929863),(75,56080864927784),(77,563009331076177940),(78,172884213875445637779831591975773524049964),(79,9195003944),(80,20937876497283977514607654204770295812),(81,38386973711363192876605465),(82,9731907624),(83,21103786607845172503332065964869402649),(85,34156250072199343877750792),(86,1416266118938182971028659373135591579278737428),(88,140202833535016),(90,123159664861280),(92,4612194980714175127593),(93,572024230469304367),(96,127006210973736),(99,8043717261626612711559),(100,71333338710752372277559336),(101,62129789444141),(102,8276225888109709658741089422286914),(103,2576175538828173128982547298197510),(104,95042914215101602865291598805677765901195661822771225),(105,508950741915115540),(106,38388006967750141965844546),(107,139647909871702),(109,117656066457686),(110,11602052046341594979848409480651365468212113383444),(111,8456634454),(116,247720521171632135),(117,572024230469443663),(118,10967246628987491396480402481607737350),(119,14429904936),(120,1126023615995297996),(121,9297843639466133823521),(122,549493036447866899),(123,1148545463832142014),(127,1071983720276615208),(128,572024226576769071),(129,9224480046620204908676),(130,1491011),(132,9798992004),(133,2150158270771006118239077379776518),(134,8560253110688288637014),(135,11879497873),(139,4649056922773817245740),(140,1148548762098712766),(141,12064391325879508467728),(142,15101280465),(143,311998673001220384184714305582),(144,14610384314609596538926),(145,21104029996758602934634219489259233305),(146,53332421566486),(147,247725470450524196),(149,140196054827095),(150,766332336755203908679526040898670439923364960672009101330),(152,103366039478324),(154,15369773278),(155,8322375767),(164,1010196854899879905402200621122),(166,15503908904),(167,83571205922840),(168,68727664648261),(169,4686022496002326732808),(170,2535563670040953260794049395326994),(171,572017632325853206),(172,91300921871206619983361405282044152583069686500106244),(173,20771479601469491128248604711125991468),(174,3910993502292410744876),(176,68723033874452),(178,311995045965313446489771810852),(179,20771337532983820924986807285862031364),(180,319781964573900807),(191,68916667487509492246421545),(192,68723436593172),(193,314474553079809161883411824695),(194,623991905946860879700219174952),(196,12282109992),(197,37480869849639707835056174),(198,4685981958111478079510),(200,8560253076603293843493),(205,2089175),(206,4685981958108524945428),(207,1135033010111946792),(208,572025875709927444),(209,574468859523352028496552976437),(210,101167351758888),(211,125354191388688),(213,117656200904790),(215,153825244188254302764894084644495278784516),(216,166646381895917574),(217,38387195099311475997876249),(218,563003285842649141),(219,172884214057994751550442673791004609822764),(222,563009333827641385),(224,563000534983155732),(228,436862909226819591),(229,391843405828792327),(231,12483674284),(232,563017027187785773),(233,47834259382294),(234,95118829191208),(235,1499270),(236,17613609726801645568909298694829056021),(245,846777896961998900),(246,10773348923201055662084),(247,846774597487591476),(248,69823878626805392272171048),(249,70126220757639103253241896),(250,38085074302354262623354902),(251,69825297080375),(252,1564844),(253,9372081034555299676359),(255,4612194981816908029997),(256,70126147164355527891656745),(257,1026915284114505769),(258,2576128482901396048662391750434841),(263,11879686184),(265,463926292795170823),(270,10847144907794660253702),(271,2576128494085509559741533143867417),(272,100617059360808),(273,571987392802971689),(275,1035928526454587408),(276,127005875298344),(277,2029380561430907093001),(278,1393950400650893811371717242802259910490996742),(279,15369691157),(282,17181376552),(283,28412966742138079974432772),(285,9150418326556760252457),(286,56630687752199),(295,1031432077814431853),(296,12349374516),(297,16779034843),(298,70126220505428727356121113),(301,463924641380343855),(302,8560118003803140194344),(303,126458199507046),(304,11678351515),(309,7181353014),(314,1806001728584532012),(315,107760528613429),(316,12415565864),(317,1012666085185398941849200246788),(320,42374233824928107588526312884099522601),(321,486444288650149893),(322,563003284902903825),(323,1548462),(325,29140346839060),(327,1876020),(328,30240126902292),(329,1035883995160035368),(330,12550823988),(331,2535563674272599466825920662413334),(332,170158797070188605132299327490936994332676),(333,139103523487844),(335,572013781216280623),(337,1040435979809374248),(338,12483698833),(339,1010193228270044560848354754626),(344,69825900978223),(346,30239925592079),(349,123615875086331373792002073),(351,1135007721545826428),(352,8523080338336983064600),(353,122406174318798821029650438),(354,172882219891467664330893237083095238721542),(355,2231327530823467925406092865404968),(356,103363824894065),(357,563012082606710825),(358,572019281996005446),(359,1097841),(361,20771479608897131142536899933054959641),(364,172884047661098936457268898989982704009236),(368,9298203974172413665476),(369,11879702568),(370,125351506649129),(372,11879456808),(373,855787295777161361),(375,172884047661098925274668142540218314162182),(376,37480611379036149355233300),(377,262464748901864310168371920935),(381,1139537709519003701),(383,14430126263),(384,508963389251969103),(385,572019281995890735),(388,98532140280550389485060174),(389,21104029996759813188759026161668251701),(396,3468379737510098706453),(397,314474552821469166011251343404),(399,8052369172366995886597801643147270),(400,314474553079813667132507963450),(401,34088551882759),(402,1107988874708434984),(404,2576175538829649066676174455218196),(406,171519927268053961509573728690821390467078),(407,38388006724525521826414613),(408,21103644601262550516858925257345646596),(410,238718270792998917),(411,1416247061962499978175463193741045631824314372),(412,2576175536712442259689454986182676),(413,172884213875445634757148108053878105505817),(414,1040457421293019176),(416,1843415),(418,2535563661880814667870792604524569),(420,2048711557711195665385863751286790),(422,12416639016),(424,126452293746774),(425,2150098844208105591415719946510340),(426,100064014549046),(427,572025879065714767),(429,1182071540700742911100902374766373612128714758),(430,5608458777233694466072),(431,21104029996758604189170456233704349749),(432,138546921832534),(433,122106193817080500637327413),(436,1416267478239840466123654084525325405519093785),(437,64682844520643126740303913),(439,122609976574048),(440,8113946876473259233709701261320210),(441,212945636246961561027658022921),(442,4685936918815997894663),(446,1220742),(447,572025875307241480),(448,1818839),(449,1008876143908839511),(450,563017031214342189),(451,309517049897745085401991176245),(455,123153758814294),(457,1416230726913161476910040542417146925998456836),(458,1196166),(459,38388006895664506824204313),(460,495452590235639891),(461,51682885181459),(462,172881056614127447336775876077895608098860),(463,572017632728301606),(464,100065826603062),(465,1143994579432841342),(467,17614360195764928077464282705336410133),(468,1008924520473870376),(469,8456593494),(470,463926291520200745),(473,8456421443),(476,174830805049398),(478,12818825270),(479,562980193548214313),(481,123153624596567),(482,17614035677211874039828804271960432660),(486,117659959001142),(489,563006585048571949),(490,37480611509640538548805652),(492,9799016488),(494,2555846084480418899152003349684232),(495,139099899068561),(496,4686036000204541780009),(499,508929300297293832),(501,98531623699649384388550662),(502,88255274450928889432997928),(504,1679513),(507,139652406165600),(509,548888),(510,127558718595208),(512,277332120254960645426268094510),(516,140203236384913),(517,572013784303329327),(521,3911115110478942609412),(524,114358941221000),(525,123159731503158),(529,15638241320),(534,1468220762757849094),(535,15638257704),(536,1761463),(538,311992929644143835590567493657),(540,9298185902041758228518),(541,1071984270166253608),(542,238718269719232517),(545,172884213875445636570832106997983241257004),(547,572013780679335944),(548,1220660),(549,563012081197621296),(550,171523084265777587851144282796035953565721),(552,307041169856022777004009472032),(553,9408879934462400831528),(555,1548340),(556,563003285842878544),(562,15053020595190753755202),(564,3800475183379724541977),(566,554635524721297805775032623129),(567,68725651234869),(569,53882311630898),(570,39034340671495),(571,14647106643980540108804),(572,4612194980714175078420),(575,563017031214809165),(582,1148544913673478184),(584,1253416),(586,563012082606710829),(588,752701700024875955079153516560),(589,9408821374473576038545),(592,127008962027560),(602,1393950400152372473154830217616619176005500953),(603,123615875086319827846070289),(604,69827377741871),(605,2535563673969962174541594146013188),(607,11510719344381012853346972674157171992750448648196),(609,12027772588649064611918),(615,56631426015279),(619,38085332759447022556651566),(623,609138438938087850110735425572),(635,1040434880297705585),(641,38387970060748993486766124),(644,37480611401553047779131412),(645,2213857015963320467462),(652,2474706541639984282934696663859250),(654,122060220711062),(657,572025879736803407),(673,572019281995980887),(685,311992929939422362203222278210),(694,67627347927078),(731,1010196855158174857030407831584),(755,71335072983970152234524722),(768,4685981958111478079526),(769,69827377619015),(774,572025877991931983),(794,563017030140936269),(816,68726724976693),(855,125906094301220),(887,47832917008403),(902,6632662411320140293001569326694466),(916,1787965337157812228),(918,1751958533056086060),(919,1823994134176776196),(920,1842008532686258180),(931,3318031),(936,3252503),(937,25994340335139282386731012),(938,3350807),(941,3318043),(942,3350811),(945,3318049),(947,3219749),(948,3252517),(953,3252519),(956,3350823),(957,1769972931565568044),(959,1783483730447679532),(961,1819512527466643500),(962,1842030525603495980),(970,1876183),(974,218259904036963),(982,252569087675446006927650267140),(983,218258158952452),(987,3252551),(988,3318087),(990,14794766178158820032578),(992,14610298737421724516418),(994,1787978535861379090),(996,262472305868950137102397882384),(997,2089179),(999,2150098843603716459575852614696964),(1000,224307217989731),(1014,80273342496875),(1024,32040076413534073967386690),(1029,1824010631885045836),(1049,5839020087),(1066,16845930644),(1070,463924641380319239),(1072,454896551404675113),(1078,15053034108739421585474),(1080,14499438108649850052614),(1088,68726255394893),(1089,1031414484353220741),(1098,486444288650321940),(1104,125354325606424),(1117,876624),(1139,2150098844208105591415721020260358),(1144,30830818381368988665061396),(1157,1035945575865442447),(1165,20605184021130399021559869065257959430),(1172,391835709717291015),(1184,29139474259987),(1186,114358941220999),(1198,69827377741886),(1211,572025879736934462),(1214,51682885394454),(1215,572010485164728400),(1216,2056340),(1218,34088551882774),(1226,572010484829118496),(1228,2072729),(1234,2089185),(1243,101708449775640),(1244,127008962699430),(1250,1720525),(1251,1499289),(1253,14899929223),(1254,1679508),(1255,30240126828564),(1256,9335178504565552709680),(1262,262470492037476332793191841836),(1263,17613609736706072651375553358132822020),(1265,47832447107091),(1267,17614035662355989179312936250324959236),(1269,1761428),(1272,262474118076966323544475885574),(1274,51682885427219),(1276,1876115),(1284,69825498669118),(1288,572019281996005438),(1292,32989040254996),(1297,69827377725500),(1300,5152286701149666042906178862850184),(1301,1260136400556353030129405377748824362762518532),(1302,127558718603428),(1308,34088551882790),(1309,463926290647785513),(1310,9298203974172413624516),(1313,65965089389670053909351535265074847765),(1316,32989040255012),(1318,8275532637455916043283586448203842),(1323,684626311486185496),(1325,1044962122311065735),(1331,30240126844950),(1332,4685909891719534927897),(1336,14698053772),(1337,22542538678277),(1341,1876121),(1342,423386197420032007),(1345,56628540219439),(1347,9408947493954839863391),(1352,1144014920800567422),(1371,454893802491289620),(1373,572025875844210733),(1374,876592),(1377,1499283),(1378,1540243),(1379,15089733919008555704326),(1381,14698381460),(1389,1044949475913932933),(1392,495452589698629654),(1395,508929300297359377),(1397,572024230469492830),(1410,495452588557656105),(1411,33539064520726),(1415,572025878663061551),(1420,69827377872990),(1422,563017031214735420),(1423,562979093835259945),(1426,13758505095),(1444,572025879736934494),(1447,69827377856604),(1448,113811265822856),(1460,391843407506776071),(1461,1134986279256465449),(1464,454892702778163205),(1465,463893304023654407),(1469,69827377872958),(1470,14610330271413866733609),(1477,4612194980714644938793),(1483,2150190453584585897409895756611588),(1485,68723436593188),(1487,9076870067985374904361),(1489,14647012062339038109700),(1491,123314603042287727034376258),(1498,1216014784571498502),(1499,7584178224),(1501,16980336855),(1504,247727118711201797),(1506,14647264289761727758386),(1522,68726725288027),(1524,8523669571),(1529,1135030816122437756),(1530,114361021636741),(1538,56629546967087),(1539,7584178256),(1545,138553766846531),(1546,16912310332),(1547,572025879736918076),(1553,8389484636),(1556,1466516),(1560,508963389318750249),(1564,69826370822199),(1566,486444287844851717),(1569,37480832969660160073408558),(1570,342311506240749574),(1574,887265758219247657),(1585,59380540940324),(1586,463926293466570784),(1592,391843405828882440),(1593,59380540940356),(1600,8523702366),(1601,141295700902000),(1613,15503909014),(1624,118211594346631),(1632,122408425186410819356295234),(1633,119688342092277903713206338),(1648,112712559526033),(1652,144296838723706290810476723457673614475268),(1673,508966138030718993),(1675,508960090381033489),(1678,463904850171043881),(1683,609138438975003851867372839078),(1684,572025879736918108),(1691,2089213),(1695,563012082741321796),(1702,1010193228196248572405989523504),(1703,1876178),(1716,508963389520404559),(1717,67074706038837),(1718,1761485),(1721,133),(1723,129757943210148),(1728,69825498636355),(1731,5839020054),(1736,55529833930793),(1740,1876116),(1741,56629345574953),(1745,14647165178680061501444),(1746,15369691284),(1752,123153825849411),(1762,6308945987),(1764,391847256133115929),(1765,129757943210210),(1767,508960090515251217),(1768,1761433),(1773,391858251249393671),(1782,53332421533776),(1784,69826572509251),(1785,1843407),(1787,936861434247258248),(1796,62127776063527),(1798,1801492083522560018),(1801,88859848212345678522023942),(1808,12617728133),(1812,16040902799),(1813,391858251249369095),(1822,563012082607030308),(1826,436871705521192977),(1828,15235317908),(1831,4686036006804967399511),(1833,572025879535558743),(1835,252559716987521837668862312452),(1837,19948751844240868136501252),(1842,262474421489161483201370275844),(1843,60480052158502),(1845,572013781216305199),(1846,454892702778335252),(1848,32040076413534073967444034),(1850,572024230469533775),(1852,119687567288493311217205314),(1854,2150190453584401461496005454520324),(1858,572025878663061566),(1862,563000534983155748),(1864,129757741858853),(1865,4612194985664661921840),(1866,309519165997544756919495245870),(1867,463901001746030614),(1870,3800421122591875735577),(1871,1002769819717413776021634170942),(1877,69827377856572),(1880,2576128492272046993798198600974340),(1885,279808000370424893023302664236),(1886,563012082606833700),(1889,4612194981816908029993),(1904,572024229798355023),(1912,15089828501747556081668),(1921,1008906931979452512),(1926,722987208043732522256977526788),(1937,391843406298685460),(1944,572024230469533743),(1948,508963389318815791),(1951,7231902889799566033029),(1960,463924642386616327),(1967,137451705688242),(1974,495452589698260999),(1977,62127776047141),(1978,15504023716),(1994,114362363207689),(1995,572019281996046430),(2000,8412404430827848237072),(2009,144296839149656700434263349706304727998468),(2011,9408884439714383716527),(2015,418872699906048006),(2019,1130507972356915350),(2024,1876187),(2029,4095636590559383044100),(2056,127005875118215)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2735977 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x70c16e84d301c9 0xf2c17540b38106 0x65c059881f07be 0x6b40d480110152) (w 0x8ec0368111074a 0xbec00486a5064e 0x97c17d800701b6 0xe9427b406d801a)) (q (w 0x3964648e45103e 0x207c0d680a90165 0x4441d280b389ee 0x4406d88c901ca) (w 0x1b4006825f05f6 0x34dc489406d800e 0xcd47ed815681cb 0xbd45b4814314d2))) (q (q (w 0x1062073c54f0736 0x2bc04c8a7100d2 0x4044561837d0212 0x25446e7882f015f) (w 0x1c2a780e7079a 0x1b4006891104be 0x299c1158c7081cf 0x2b2c00f40fd8286)) (q (w 0x27344f383891be6 0xec407e81110226 0xbd46e48223066a 0x41e48883c3128e) (w 0x4be00f8bf304a5 0x7411984111f8e 0xf1c0eb82bf1be6 0x97c08383cd1ae6)))) (q (q (q (w 0x244407383c3000e 0x24ba00ec06d001a 0x292443081db1eea 0x41e0d7818a81cf) (w 0x2c1c0838c8307e5 0xebc10580e70712 0x8ec19a8a67024a 0xbd45b481431b92)) (q (w 0x97c00386a5064e 0x34488894711f6 0x39e036801d0012 0x344c15d854d10d9) (w 0x3cc5b58dcf1a2e 0x1b448888fb105e 0x97c0578007001a 0x39c1e68951001a))) (q (q (w 0x2444095806d001a 0x1b400e8959001a 0x29c0658502800f 0xbd414f863b1872) (w 0xdf45dd801a801b 0x35b40cd800d01ae 0x130c269811a8037 0x181c30488bb157a)) (q (w 0x6c231826904de 0xbc428483928037 0xc9c08282f51432 0xe9c18780a2803b) (w 0x1bc0f381e9003a 0xc9c082859f10ba 0x4200ec2f5053e 0x37416c401b8036))))) (q (q (q (q (w 0x444658819d119a 0x18ec27f8795059e 0x1c00d826b09de 0x1b60038be90022) (w 0x6c03682ff06a9 0x7a00dc00709de 0x67416c406d96a2 0x11d4216406f8c76)) (q (w 0x131c056870d180a 0x6740378303099a 0x34008406f84d6 0x2742051c1ab1212) (w 0x105c26982d110aa 0xf1c0d2881f07de 0x1bc08883a50116 0x23241a688dd0022))) (q (q (w 0x6ac00d80070146 0x10200dc0750036 0x366c0d989130f2a 0x2332045c0751476) (w 0x1e5427e8cb1189a 0x34dc04584ff06fa 0x28e27780070036 0x2d440dc8199003d)) (q (w 0x58c04680c5021e 0x2b61e382c9164a 0x4431d83a506d6 0x22c05189131192) (w 0x6c00380751a6e 0x22e09b89088037 0x272c28e815f0729 0x1166b6836f008a)))) (q (q (q (w 0x116022807501b5 0x4040844705dd 0xe7a051c19d0c76 0x10e323820d0086) (w 0xff2062c22f1229 0x4f416140d78846 0x36e0bb817d012a 0xfda00dc01b0089)) (q (w 0x3403740458336 0x23ec6d280110222 0x2362037c507128e 0x1bc497801d0862) (w 0x6c2838007128e 0x32c41be8da4803b 0xc22037c4ef11b2 0xbdc7708c430e1a))) (q (q (w 0x31141588e6d0ce2 0x250463184850692 0x24bc0f183ad16e6 0x141c00e81b300de) (w 0x6c003894711f6 0x133c0ce82f2803b 0xb347cb835b0d82 0x150c0068aeb1422)) (q (w 0x44300818d0602 0xe6c1ba894711f6 0x6c00e89110a9e 0x39f4284400d800e) (w 0x2844051819d041a 0x251c4a8854f0c02 0x150c1ad406f91f6 0xe6c1ba818d0602)))))) (q (q (q (q (q (w 0x3403789510a9e 0x251c47d801d1222 0x692006c0070036 0x32c053401d869a) (w 0xf5461c829f074e 0x18ec00e88d905ea 0x251c47d8d730022 0x1be49083411222)) (q (w 0x28e31d819d05dd 0x4444e68981025d 0x18ec7b68df30146 0x23ec02189470022) (w 0x24841a0891100de 0x3600d800d000e 0x31cc24c8fbf1a2d 0x135c13383ed0c32))) (q (q (w 0x2e9c23281130776 0x11a46e484cf0602 0x1e7c3c48ac7024a 0x10f4397876b10e2) (w 0x44c11e82f50286 0x251c47d83d512a2 0x5c228404386c2 0x20bc07984d31a2e)) (q (w 0x67c0c48301125e 0x7411a81331906 0x23ec02188d9069a 0x1c0068361128e) (w 0x269449040178036 0x344ac80170087 0xe2405640178036 0x1be4a388fb11ce)))) (q (q (q (w 0x173c3948e790a21 0x133406586770102 0xc5c18a824b048a 0x77414580d31282) (w 0x23644a388fb00de 0x3914417807f1d3a 0x91430a8e9080df 0xb5433284390b3a)) (q (w 0x1bc106863f1862 0x134c071406f8022 0x28e04181c305ba 0x2fd4084808d018d) (w 0x20bc03482a5011b 0x1e0c061836d0146 0x23ec438872f0e8a 0x29e0898115128e))) (q (q (w 0x76c49780991105 0x2dcc109810901e6 0x19aa025c04b1252 0x2e9c3e0858f090e) (w 0x92c0ba8171024a 0xc0405381dd05b6 0x44c3948ac7128e 0x2fa04cc8fb022a)) (q (w 0x18fc16a82bd00ae 0x441808099041a 0x21c43a2879f0772 0x1bc3e58ac30096) (w 0x3a744ac88d911f6 0x341b08007002e 0x344ac80430036 0x196c5a740078036))))) (q (q (q (q (w 0x383429d8ded1632 0x1e7400186790f8a 0x9d404e876903da 0xbd40d081810242) (w 0x1ae40808a19139e 0x24cc0a68908801b 0x2e8c0288a66802f 0x4840c0806b0532)) (q (w 0xdc45e2401b9432 0x1ffc00d800316e2 0x4843bd8275001a 0x286417a81a10302) (w 0x25c00b86b90202 0xd3411a400d800e 0x1c8421780631192 0x15fc36880438d4a))) (q (q (w 0x2400682930dda 0x110c5a7400d800e 0x2dec4ae8a090642 0x5dc3a880788097) (w 0x16146618087012a 0x2ec23f8b1900ae 0x1ae4025815d0c86 0x18e13581a10302)) (q (w 0xfd41c48c1706d1 0x15fc36886a50e42 0x207c17480090dda 0x5ec19183af0392) (w 0x27ac09f8a6700a2 0x2aec00b806b0022 0x45435c8101072e 0x36003800d0222)))) (q (q (q (w 0x5e14980430011 0x1c2bf86d1001a 0x60419c400d8dda 0x305c6d18b9a8087) (w 0xcec01a815d0f82 0x18d46c0838501d6 0x257402181150d72 0x15fc1c18b0f0a9e)) (q (w 0x180c18c8994806b 0x6d406840518a9e 0x10c01a80510802 0x2c3c729895d0c6a) (w 0x36041c180210a9e 0x1c35c857f001a 0xdc39882a6801b 0x43430b8b7117ca))) (q (q (w 0xd4421783ab012e 0x76c00382f5001a 0xcb40a6890d139e 0xa440fa813f0276) (w 0xeac1a881811432 0x86006800705ea 0xd608b832300d5 0x2e6c35e8b1d0321)) (q (w 0x12540d140518716 0xb5c070406f871a 0x207c05481c309a6 0xad41438ce1035a) (w 0x14403780350552 0xf3c07b801f0756 0x1f2c1a8842f05ea 0x4540a6890d1226))))))) (q (q (q (q (q (q (w 0xd4400380210222 0x26e40394021801a 0x114a01ac34d0452 0xd4489805180be) (w 0x341a8802106aa 0x160c61180a08043 0x395c0e58a7d02f6 0x4540898a670566)) (q (w 0x23c44198dc90286 0x724563403585ea 0x70c2db8ef1096e 0x740118011044e) (w 0xd449988e9119e 0x2940348df680bf 0x12dc2db406f85d2 0x4403788190386))) (q (q (w 0xf3c3e580f7003e 0x1ce217810511b6 0x144023834d04b9 0x1e61148ac307b2) (w 0x1cc2039c42f00e6 0x70c2db8ef10392 0x7c03780111032 0x236c3e583bd01ee)) (q (w 0x44c03c842f020a 0x1ce2178073022a 0x1cc46880511295 0x34010805f006a) (w 0x1f2c00f400d800e 0x334008402181ee 0xc9c08287850f06 0xe5c55d82f5053e)))) (q (q (q (w 0x2b144e587ec806b 0x32041c485471ae6 0x1b4401a8909182a 0x7c0378830806b) (w 0x151c2bb85711b9e 0x15a02fc19b0702 0x2f040768ce9006e 0xa44193810505ea)) (q (w 0x207c037849a80e7 0xf3c3e580730386 0x441d5805f1226 0x7d409c813f0276) (w 0xbd450c82910302 0x372a02fc0350756 0x199402086150846 0xdc541859d0b3e))) (q (q (w 0x2174398407384b6 0x7447b9866d174e 0x1e6193810505ea 0x1854043c4231aed) (w 0xe9c25f86610082 0x14ec25a81db00f2 0x41403980a10a7a 0x44c08a83ab064e)) (q (w 0xd601a805f0022 0x4401a8df100c5 0x14a02fc007001a 0xc0c602858500b6) (w 0x1ca40f68b9b02ba 0x330466186170ed6 0xe146f8847f01aa 0x1ae431d897715d6))))) (q (q (q (q (w 0x17c08a81130022 0x1c006803504d6 0x14ec632855a80a7 0xa1468b8dcf0082) (w 0x207c099819f0386 0x3bc4868189034a 0xd541a683b30da2 0x1c01a826b00a6)) (q (w 0x14ec5114035801a 0x2b1c39484650242 0x18d410f8043022a 0x2c3c2a7839b12ba) (w 0xdd46c08ee10706 0x1e82029c57f0d72 0x9cc07a83bb0e52 0x42c791405b8c16))) (q (q (w 0x2842a685830a7a 0x3724419805b089a 0xbd421e812508d2 0x50c5338215042e) (w 0xaac749405b80a6 0x18fc28785d30b16 0xe3433a87851c26 0x3bc40138317062a)) (q (w 0x5dc0be80950ef2 0x52202fc1810b6e 0xe6c0c740638a7a 0x152427486bb0a66) (w 0x1cc74a8d4c80e7 0x1d6c3c382df00c6 0x1e63c287830e5a 0x56c7048e670625)))) (q (q (q (w 0x25631f81810b0e 0x10f40bc80fb1cb5 0x175c2e9850f0cea 0x70c2c283991c12) (w 0x1b204cc63f1eda 0x1f2c17480a500de 0x8c00e88db1032 0x2641cd80238e52)) (q (w 0x1ef43e087590326 0x18fc7b681c30602 0xe6c011875680db 0x14c036854900e6) (w 0x1e404a863f1eda 0x17c18081810386 0x1334331402380b6 0x1e431f80230c3a))) (q (q (w 0x17c0e181810602 0x1c006803500b6 0xe3430f809a8047 0x3d42011c0070046) (w 0x9ec0bd84290ce6 0x4542db8ef1158e 0x2c28b405f8226 0x3992005c1250b06)) (q (w 0x3db45708ac7149a 0x5bc0928113022a 0xe34370406d80be 0x1b431f80791d2a) (w 0x5bc092800b08de 0x8c08a805f0386 0x3401a8301000e 0x17541ed80128047)))))) (q (q (q (q (q (w 0x23fc6e28d870ba2 0x8c1ff81050806 0x1c006803500a6 0x83c13040138022) (w 0x741f782211c42 0xd341c4869d064a 0x3054468894b077a 0x16c02986d10026)) (q (w 0x36003800d006a 0x2322009ca1906e5 0x10ec1498c9b03ae 0x1ac31c8293085e) (w 0x4c36c8f3101aa 0x33c09c81610d72 0x4e0038097009e 0x58435c81010035))) (q (q (w 0x326c06b89048037 0x5da011c293002e 0x8a009c17d0026 0xc5436c86750b66) (w 0x2f040138029062e 0x4e437686d10026 0x1c0be807702ee 0x10bc64d81908027)) (q (w 0x6c3a982931282 0x207a011c139012e 0xa4c64d88c90312 0x34a40118bc100fa) (w 0x5f409c804f0026 0x244a009c00702ee 0x8e0228903134a 0x3401180130021)))) (q (q (q (w 0x2ed40558b4e8027 0x3834230852b1632 0x19e40e38a390f8a 0x1d1c3b18773043a) (w 0x4013802d0fa2 0x1e0c3bf82750006 0x40400d8b710f0a 0x58435c82f5139e)) (q (w 0x7446440038302 0x5c1a0801b9ae6 0x1bb404b86d10006 0x1c00680130046) (w 0x53448140038022 0x540784013922e 0x564e68df31302 0xc088800d0026))) (q (q (w 0x175c301842c8007 0x421e87b90656 0xbd414f84bb06c6 0x1d5402681ec8003) (w 0x1ed43dd83150ece 0x11d4267842d0cea 0x419480430c06 0x35430b897702c2)) (q (w 0x440118df10c76 0xbd473583368003 0x5e1a080c48027 0x6a014cd730039) (w 0x35430b8013002e 0x1ae431d8df1070a 0x340008113022a 0xe9a009c003000e))))) (q (q (q (q (w 0xea41e9840b0616 0x24341a088e1018a 0xc00080230026 0x3c0a000c00d000e) (w 0xa8c04981f1013e 0x245c46583c7069a 0x21c15189248007 0x9c0bc81390192)) (q (w 0x1f041d7876903da 0x18540ed86b9036e 0x6e01488ce8027 0x19dc30e860d0025) (w 0x23c418983171d56 0xff2009c18102c2 0x3044668ac507b2 0x6c0098389085e))) (q (q (w 0x4f4394401391e2 0x36c06c81790282 0x22043c3866b05be 0x39c43c1877f0e5a) (w 0x34a41418e751e62 0x1ae40c081610c2e 0x604478831b0026 0xa4082401382c2)) (q (w 0x23c437680030026 0x248c02888ca8027 0x26940474027922e 0x23c400980270036) (w 0x9540c140138022 0x245c4708003085e 0x4c08880150dda 0xe003800d0002)))) (q (q (q (w 0x7b430e880b0ed5 0xe1421a8a490dba 0x284715852b0cde 0x299c1598e57023e) (w 0xbd44198dc90286 0x6c00a80268037 0x44c08a81110006 0x1c00680010026)) (q (w 0x10f40ac40038022 0x11a47358abb0762 0xbd44198dc90286 0x10f478640138d72) (w 0xca4267850f0cea 0x33c3b48ac70f0a 0x3db430b87c108ca 0xe145f480d508fe))) (q (q (w 0x25dc2a1863b1692 0x4400983570d72 0x58421a8a188027 0x14fc22e83868037) (w 0x2b1c3cf87e10776 0x284239801b10e2 0x10f45338217042a 0x20cc6e4814308d2)) (q (w 0x88401e401b85ea 0x12479f8325016e 0x318c04d81db0712 0x4cc0cf89150c2e) (w 0x740c4809f082e 0x1b4449188cb0d3a 0x236a013c0130036 0x9c014802d934a)))))))) (q (q (q (q (q (q (q (w 0x9e00880130036 0x3c18684731001 0x35a430b8d3f18c6 0x740cf89150b3e) (w 0x44436888e11196 0x9c0088111002a 0x400180130036 0x22ea000c00d000e)) (q (w 0x32042a38593098a 0x448c89a51296 0x2b1c0484001801a 0x3608880148007) (w 0x241a009c9a512a5 0x151c0338aeb0bde 0x3f4408e8593059e 0x441658905082a))) (q (q (w 0xd0400380010d72 0x9e52181208037 0xa614c823f0409 0x1ec23f82c50bad) (w 0xdfc32182b3120e 0x12c40f815d015e 0x240c4648e4501d6 0x58413586b911ba)) (q (w 0x146201ac0110302 0x10b417c80f90652 0x16143db872902ee 0x2c6423f854b1986) (w 0x190c05d808100f6 0x9ac025815d06fe 0x3ac23c818102c2 0x10c4082403d8d72)))) (q (q (q (w 0x4401a841b007a 0x1e0c3108e9e806b 0xf840de8b9b02ba 0x1ae421888cd03c6) (w 0x2e2c05c809c807b 0x12a022c6b9070a 0x76c127404982ba 0x3ac2025cb9b0cc2)) (q (w 0x190c03d8b1908fe 0x1054025804906fe 0x23744818045120a 0x13635c838504d6) (w 0x369420d8c130079 0x44c0088385009a 0x9ac01a8111022a 0x218201ac6b90da2))) (q (q (w 0xbd419a829702ce 0x48c1cb8026807b 0x35ac01489ce804f 0xcd455d82230d72) (w 0x5c481402985ea 0x35ac01e8029004e 0x5e55d82230d72 0x5c17287951211)) (q (w 0x1c00d8001006a 0x2aec0138028802f 0x20418f401b8446 0x25dc3e880f50e5e) (w 0x10c3c187850efe 0x1ae41c2807f0302 0x20c23f87c8804f 0x54c32180bb0aaa))))) (q (q (q (q (w 0x60418d80270972 0x34013c6b9070a 0x362bf80110596 0x168c2f78adb0401) (w 0x37c447480299eea 0x10547e888f3023a 0x76201acd9111ca 0x3f41118abb0762)) (q (w 0x3601a800d1b92 0x32042a3813505c9 0x11e4013400d801a 0x2b9c0e3402781fa) (w 0x1ca47558929061e 0x1cb43bf8e950ebe 0x45429186b9070a 0x1ec00140358226))) (q (q (w 0xc6c01a81530c86 0x400680168007 0x12c001400d800e 0xe142368915082a) (w 0xe0c08885230d72 0x1bd419840039b62 0xc6e481430306 0xe141c18027022a)) (q (w 0xe35c8db10022 0x145c116865d02d1 0x5bc0ba8661024a 0x3a1402180490736) (w 0x2c3c729854f0036 0xe141c1800305a6 0x36c400885230d72 0x40038017001a)))) (q (q (q (w 0x362bf80230007 0x45400bc4830f5d 0x11e475e8121001e 0x2e2c0f180b90c2e) (w 0x3dd45158350801f 0x187429d867505f2 0x70418981db03c2 0xc5c0b081810136)) (q (w 0x2ca00dc3b30756 0x27ac2f78fb7050e 0x6433a85e68047 0x2e5c75d856d0ba6) (w 0x14ec724802306a2 0x10541d983ab0a7a 0xd4200cc9eb1226 0x18740ed8f750072))) (q (q (w 0x1b7c3708e8d0d76 0x4541d983ab0032 0x6c088804b0226 0x19c41c24019882a) (w 0x5c41244023963e 0xd143e782d514ce 0x44c025801906aa 0xeac00d8111022a)) (q (w 0x6620a80230766 0xd5421880ad103d 0xec1f58b048037 0x1dfc1a887bb006e) (w 0x4ec5d18f750e62 0x3a40fa833503b6 0x391400d82f5139e 0x9e1c483b30756)))))) (q (q (q (q (q (w 0x2b9c0b289df0035 0x9c08a8113061e 0x10400c83890716 0x8c1d983ab001e) (w 0x1c006838f01be 0x24c2006c0030002 0xc0094019934a 0xcfc1f183428027)) (q (w 0x166c2a385130272 0x19407e802d0b26 0x19fc34684e70222 0x4746a78d99059e) (w 0xb2c00c84151fa2 0x1c001800d0002 0x12c5cb40138026 0x83418983530222))) (q (q (w 0x7847ba89171cfa 0xb74573824903b6 0x105447080230106 0x6e034808c8033) (w 0xa9436683051ebd 0x1f2c1e78ac30036 0x29240158916804f 0x208401388cb1d3a)) (q (w 0x3ecc48b40198032 0x7841878f7502f2 0xb74573824903b6 0x232c01388210106) (w 0x245400c838b086a 0x6601188e11246 0x43c514828707e9 0x2b0c1d188831522)))) (q (q (q (w 0x20c402d83bd11b6 0xb4c7ba81c3127a 0x23fc02387211262 0x6428386d10d4a) (w 0x25f2004c009001e 0xc44746816f0b06 0x1974370402b862e 0xf140b7806d0016)) (q (w 0xac0f0802305aa 0x2541e2400b85a6 0xb616980230382 0x43a01acb970491) (w 0x1a400d894502d6 0x208c3e5802700e2 0xa1c0564039834e 0xf1401682a9104a))) (q (q (w 0xf616981c30046 0x784011800b0069 0x2092005c2d30056 0x5d4025800b004e) (w 0x70c01e81110226 0xac0ed8f75082a 0xb4467403585a6 0x1f3c533402d81fa)) (q (w 0x5d4025800b119e 0xb4088811302de 0xe420a8f75006a 0x70c01581db03c2) (w 0x24011850705a6 0x4c008800f0032 0x1c000800d0006 0x6fc05e80a28017))))) (q (q (q (q (w 0x9c2a381391036 0x4146e28d870792 0x3c00c800b0057 0x3400980110012) (w 0x2e00380010006 0x1d6436d80731d29 0x30c43c2827500c6 0xc0401186710cea)) (q (w 0x2e5c5be8248805b 0x1fc0bc813d0e52 0x11945d3844a806b 0x64c27580fa807b) (w 0x49401e875d0e62 0xc5401a824302e6 0xb6180802d066a 0x17428b854d0259))) (q (q (w 0x91c16a8b9713e2 0xc3c0b781750496 0x2df201ac1150226 0x1eb201ec24b063e) (w 0x19dc01e808102e6 0xf603f8941062a 0x3dd44128027119d 0xb40e1803d03b6)) (q (w 0xd4169802300fe 0x141c16981c30072 0x8c21a838b0012 0x4400780190016) (w 0x400680030026 0x64004802b000e 0x340018013001e 0x1e00380010022)))) (q (q (q (w 0x27e441387cb0035 0x2edc17284d305a2 0x1c48c894b180e 0x400880030026) (w 0x7a001c84d0003 0xe042bb8571138a 0x1e000884109de 0x3f4452d81fb0205)) (q (w 0x168c07f833d0942 0x349a004c6a1085e 0x185c06a8639136e 0xfec3768009108a) (w 0xf1c19380751092 0x10bc4268007029e 0x2611486a10002 0x4004848d10a5))) (q (q (w 0x167426782c68013 0x108c20a85bd04ee 0x35430a8617108a 0x25dc35c863b070a) (w 0x53c426884907f6 0x40048847064e 0x2c44294009800e 0x152004c0010012)) (q (w 0x3f4408e800b80ce 0xdf2006c42f082a 0x35431c80150876 0x211430b89a510a6) (w 0x21241fd842f001a 0x4003814f109a 0x2aec23f839c801b 0x1ae431d8b490a86))))))) (q (q (q (q (q (q (w 0x53c42483fb12ee 0x2694429400f8002 0x211c007c00f0027 0x210c004883b001a) (w 0x260008007109a 0x168c20a82e10015 0x214a005c42f0da2 0x1c21781f308a6)) (q (w 0x3600480010016 0xfec2a7852306bd 0x203a00cc0011092 0xcb4037803700ae) (w 0x213442480210f96 0xf3c2e382f5085e 0x6e000800910a6 0x104c6ed81b103a5))) (q (q (w 0x184018866f0a7a 0x28645248b1d0dc2 0x213430b8be51092 0x6a010c001108a) (w 0xbd442481f5028e 0x640108001000e 0x19845f2800d1076 0x2c4228617092a)) (q (w 0x1c0048001109a 0x162431c8a868017 0x14f4266805902a2 0x16bc5f281e90826) (w 0x21242cf86171a7e 0x3634e8001078e 0x7404f81330309 0x344228423082a)))) (q (q (q (w 0x393c42983010da2 0x2134004800b108e 0x7d2006c001000e 0x3ce4019812108ee) (w 0x167c0ff8d3f0042 0x393c42483fb0b4e 0x6617a8001109a 0x4440ed8e491459)) (q (w 0x10542118a191492 0x3441d8019108a 0x1c00588470012 0x119c485401b8002) (w 0xf641708a3d08aa 0x6ec71481950232 0x277200ec423037e 0x1162010cebb00ae))) (q (q (w 0x1bc407802109a6 0x742bd801f08f6 0x141c0fa87cb0272 0x393c42983cf0da2) (w 0x105400d838d0716 0x20ec17a8019108a 0x2c4238301001a 0x2124003884d0012)) (q (w 0x1c0a7800107f6 0xd0442140098002 0x1054014400b8002 0xb2c4228fd1023a) (w 0x21040a78009109a 0x3600088430016 0x5740a98f951809 0x8c42486b912ee))))) (q (q (q (q (w 0x105413b8fd1023a 0x53c42682cb108a 0x210c00580091082 0x4c000800d108e) (w 0x211c00780011086 0x2c420884d001a 0x25fa005c0011086 0x18e40318b9f0cbe)) (q (w 0x2c3c72988450f0a 0x21241fd80450a46 0xb045cd80230016 0x1c0a780090006) (w 0x30f400b400d8002 0x2e471e8121112a 0x21245c586171d7a 0xc0038001029e))) (q (q (w 0x1abc7af400f8012 0x8040fe8281039e 0x10547ba8fb7147a 0x3c42285ef0b46) (w 0x1a84160800d10a6 0x53c1e380090da2 0x12a006c001000e 0x10540a781810222)) (q (w 0x3a52009c001000e 0x134c689863f08b2 0xfec52b880f06ba 0x393c0138852802f) (w 0x3b0c4228013002e 0x53c00688470602 0x240058003000e 0xfc0d6400d8002)))) (q (q (q (w 0x168c20a8a3d0402 0x4441c488450bde 0xb044e78a49001e 0x53c006883b0da2) (w 0x3e00080070012 0xdc09380570109 0x278c00983dd022e 0x8447278d1d108a)) (q (w 0x2da400788471d86 0x8c006883b05ea 0x2c0018007029e 0x600088490012) (w 0x6c418940038252 0x1e000816d0622 0x8da004c2f5028e 0xc44017800102da))) (q (q (w 0x2005c2f50626 0xc00a400d8922 0x28ec4974003816a 0x2007c00d1276) (w 0x28ec14d40139ba2 0x4c006800f04be 0x292448d89ce801f 0x153c0fb89f5000a)) (q (w 0x22c000816d16d2 0x3411182f50026 0x24444cc8000800b 0x137a002c013000a) (w 0x15ec2198b6b0232 0x7c34c84090c9e 0x2241f8800f03c6 0x34000816d14f6)))))) (q (q (q (q (w 0x144ac83cf0f96 0x392007c013079a 0xf34002800f00ea 0xc00040058026) (w 0x602001c0050026 0x16000816d065e 0x340008a7b02fd 0xc8c003400f8026)) (q (w 0x2432003c2f5130a 0xd7a007c013001e 0xcac09285170c06 0x1dfc0aa872914e6) (w 0x153c1c1800513ea 0x5b41fd82231d0a 0x2da42bf83bf0002 0x3e82002c00d05ea))) (q (q (w 0x44401283e714f6 0x4e40a281e102aa 0xfec09081f508ee 0x3400883bf05ea) (w 0x3c000800502da 0x11bc29e8518802f 0x45c275854d0d7a 0x142c0058e97024a)) (q (w 0xfec00b8009000e 0x2da41df800102da 0x3c002800d05ea 0x134c4f18084800f) (w 0xec10581270492 0x2da4000816d05aa 0x3efa004c00d05ea 0x3af471e811f0dde)))) (q (q (q (w 0x2400381e3156e 0x3417a8b690022 0xb92002c00f000a 0x34000800514f6) (w 0x29ec4508014800b 0x2d400682cb02da 0x1400880010026 0x1e46a80058006)) (q (w 0xb2c00283a10001 0xe0068003000e 0x600189c70001 0xe000827904a1) (w 0x7aa002c001051d 0x40f740078002 0x2e00084488013 0x115a006c0010529))) (q (q (w 0x413c400f8002 0x4e00081d48023 0xfba000c0010261 0x73c171800f03f2) (w 0x3c0098007001a 0xe008800b0006 0x400482a10405 0x30a4002800b035a)) (w 0x1800f0016 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h44 h52 h58 h59 h64 h78 h79 h96 h100 h106 h108 h110 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2735977 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3821,(R u1 Z3 1),(R u1 Z3 1)⟩,Z930,(R u37 (R u1 Z1677 1) 37),(R Z2695 u120 120)⟩,⟨⟨Z155,(R Z4009 u120 120),Z155,Z155⟩,(R u85 Z1068 85),(R u37 Z1908 37),(R u121 Z2938 121)⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1268 121),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3258⟩,⟨(R Z612 u80 80),(R u85 Z1488 85),Z2437,Z3522⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z967,(R u106 Z1758 106),Z2770⟩,⟨⟨Z184,Z4029,Z184,Z184⟩,(R u85 Z1108 85),(R u37 Z1961 37),(R u121 Z3040 121)⟩,⟨⟨(R u106 (R u78 Z492 78) 106),Z4139,(R u106 (R u78 Z492 78) 106),(R u106 (R u78 Z492 78) 106)⟩,(R Z1338 u122 122),(R Z2220 u108 108),(R Z3311 u120 120)⟩,⟨(R u78 Z705 78),(R u96 (R u78 Z1540 78) 96),Z2511,Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,Z995,Z1811,Z2814⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4048,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1157 85),(R u101 Z2000 101),(R u57 Z3118 57)⟩,⟨⟨Z521,(R Z4155 u120 120),Z521,Z521⟩,Z1392,(R (R Z2352 u14 14) u42 42),Z3378⟩,⟨(R u79 Z776 79),(R u96 (R u79 Z1582 79) 96),(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3989,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1041,(R u37 Z1879 37),Z2875⟩,⟨⟨(R Z377 u136 136),Z4085,(R Z377 u136 136),(R Z377 u136 136)⟩,(R Z1206 u32 32),(R u100 Z2050 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z554,Z1436,(R u79 Z2412 79),Z3470⟩,⟨Z897,(R u96 Z1637 96),Z2641,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3866,(R u1 Z10 1),(R u1 Z10 1)⟩,Z936,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z172,Z4014,Z172,Z172⟩,Z1076,(R u37 Z1914 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z447 65),Z4127,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1282,Z2181,Z3262⟩,⟨(R (R Z616 u80 80) u108 108),Z1500,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3913,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,Z1785,Z2777⟩,⟨⟨Z247,Z4033,Z247,Z247⟩,Z1129,(R u37 Z1972 37),Z3085⟩,⟨⟨(R u106 (R u78 Z498 78) 106),Z4143,(R u106 (R u78 Z498 78) 106),(R u106 (R u78 Z498 78) 106)⟩,Z1352,(R u37 Z2278 37),Z3321⟩,⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z1544,Z2548,Z3613⟩⟩,⟨⟨⟨Z87,Z3934,Z87,Z87⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u100 Z1850 100),Z2829⟩,⟨⟨(R u79 Z334 79),Z4055,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u85 Z1168 85),Z2020,(R u121 Z3138 121)⟩,⟨⟨(R Z533 u15 15),Z4159,(R Z533 u15 15),(R Z533 u15 15)⟩,Z1423,Z2383,Z3412⟩,⟨Z830,(R u96 Z1586 96),Z2606,Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1048 21),(R u101 Z1890 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z400 u80 80),Z4089,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1219 96),(R u57 Z2076 57),(R (R Z3209 u110 110) u122 122)⟩,⟨Z558,Z1440,Z2416,Z3491⟩,⟨Z903,(R u96 Z1645 96),Z2645,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3898,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u106 (R u100 Z1749 100) 106),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u100 Z176 100),Z4018,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1081 21),(R u101 Z1935 101),(R u121 Z3026 121)⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u96 Z3294 96)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R Z1524 u14 14) u32 32),(R (R Z2482 u108 108) u110 110),Z3551⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3917,(R u1 Z44 1),(R u1 Z44 1)⟩,Z981,(R u100 Z1796 100),Z2798⟩,⟨⟨(R u78 Z287 78),Z4040,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u21 Z1133 21),(R u101 Z1986 101),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R u78 Z502 78),Z4147,(R u78 Z502 78),(R u78 Z502 78)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3327⟩,⟨(R u79 Z762 79),Z1566,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1018,(R (R u100 Z1865 100) u108 108),Z2850⟩,⟨⟨(R u79 Z346 79),Z4059,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1182,Z2027,Z3158⟩,⟨⟨Z542,(R Z4163 u120 120),Z542,Z542⟩,(R u96 Z1427 96),Z2390,Z3425⟩,⟨(R u21 (R u1 Z849 1) 21),(R u79 Z1591 79),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4001,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1053 21),(R u101 Z1895 101),(R u57 Z2925 57)⟩,⟨⟨(R Z405 u80 80),Z4094,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1231 u120 120),(R u121 (R u106 Z2096 106) 121),Z3226⟩,⟨Z567,(R u21 Z1452 21),(R u79 Z2421 79),Z3500⟩,⟨Z921,(R u96 Z1654 96),Z2677,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3902,(R u65 Z26 65),(R u65 Z26 65)⟩,Z957,(R u100 Z1754 100),Z2765⟩,⟨⟨(R u100 Z180 100),Z4025,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1104 85),(R Z1957 u110 110),(R u121 Z3036 121)⟩,⟨⟨(R (R Z484 u14 14) u42 42),Z4135,(R (R Z484 u14 14) u42 42),(R (R Z484 u14 14) u42 42)⟩,Z1317,Z2207,Z3302⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1536 78),(R (R Z2486 u80 80) u108 108),Z3603⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3923,(R u65 Z64 65),(R u65 Z64 65)⟩,Z988,(R u100 Z1800 100),Z2806⟩,⟨⟨(R u78 Z293 78),Z4044,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u21 Z1143 21),(R u101 Z1996 101),(R u57 Z3106 57)⟩,⟨⟨Z512,Z4151,Z512,Z512⟩,Z1388,(R Z2325 u110 110),Z3357⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1576 u15 15) u32 32),Z2580,Z3649⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3983,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,(R (R u100 Z1869 100) u108 108),(R Z2856 u120 120)⟩,⟨⟨Z370,Z4063,Z370,Z370⟩,Z1194,(R u100 Z2042 100),Z3178⟩,⟨⟨Z546,Z4167,Z546,Z546⟩,(R u96 Z1431 96),(R Z2406 u15 15),Z3446⟩,⟨(R u85 (R u65 Z875 65) 85),Z1597,Z2626,Z3706⟩⟩,⟨⟨⟨Z146,Z4005,Z146,Z146⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u1 Z421 1),Z4098,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u57 Z1245 57),(R u121 Z2109 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1462 21),(R u79 Z2427 79),Z3506⟩,⟨Z925,(R u96 (R Z1658 u80 80) 96),(R u100 Z2687 100),Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,Z932,(R u37 (R u1 Z1678 1) 37),Z2700⟩,⟨⟨Z158,(R Z4010 u120 120),Z158,Z158⟩,(R u85 Z1069 85),(R u37 Z1910 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1271 121),(R (R (R u106 Z2168 106) u110 110) u122 122),Z3259⟩,⟨(R (R Z613 u80 80) u108 108),(R u85 Z1490 85),Z2439,Z3524⟩⟩,⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z968,Z1765,Z2771⟩,⟨⟨(R u100 Z185 100),(R Z4030 u120 120),(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1109 85),(R u37 Z1969 37),(R u121 Z3041 121)⟩,⟨⟨(R u106 Z495 106),Z4140,(R u106 Z495 106),(R u106 Z495 106)⟩,(R Z1339 u122 122),(R Z2221 u108 108),Z3317⟩,⟨(R u78 Z714 78),(R u96 Z1541 96),(R u121 Z2516 121),Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3931,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1001,Z1817,Z2815⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4049,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1159 85),Z2009,Z3129⟩,⟨⟨Z522,Z4156,Z522,Z522⟩,Z1393,(R (R Z2354 u14 14) u42 42),Z3382⟩,⟨Z795,(R u96 Z1583 96),(R Z2592 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),(R u37 Z1880 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z378 u136 136),Z4086,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u96 Z1213 96),Z2052,(R (R Z3205 u110 110) u122 122)⟩,⟨(R u79 Z555 79),(R u96 Z1437 96),Z2413,Z3473⟩,⟨Z898,(R u96 Z1639 96),Z2642,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3868,(R u1 Z15 1),(R u1 Z15 1)⟩,Z941,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z173,Z4015,Z173,Z173⟩,(R u21 Z1077 21),(R Z1931 u166 166),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z449 65),Z4128,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1288,Z2183,Z3263⟩,⟨(R (R Z617 u80 80) u108 108),Z1507,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3547⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3914 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,Z972,(R Z1786 u36 36),Z2778⟩,⟨⟨(R (R Z268 u5 5) u14 14),Z4034,(R (R Z268 u5 5) u14 14),(R (R Z268 u5 5) u14 14)⟩,(R u21 Z1130 21),(R u37 Z1974 37),Z3096⟩,⟨⟨Z499,(R Z4144 u120 120),Z499,Z499⟩,Z1358,(R u37 Z2281 37),Z3322⟩,⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R u78 Z1545 78),Z2551,Z3632⟩⟩,⟨⟨⟨Z88,Z3935,Z88,Z88⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u100 Z1854 100),Z2830⟩,⟨⟨(R u79 Z335 79),Z4056,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1170 85),Z2021,(R u121 Z3143 121)⟩,⟨⟨(R Z538 u15 15),Z4160,(R Z538 u15 15),(R Z538 u15 15)⟩,Z1424,Z2385,Z3415⟩,⟨(R u21 (R u1 Z836 1) 21),(R u96 (R u79 Z1587 79) 96),Z2607,Z3690⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1049 21),(R u101 Z1891 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z401 u80 80),Z4090,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1220,(R u57 Z2080 57),(R (R Z3210 u110 110) u122 122)⟩,⟨Z562,Z1444,(R u79 Z2417 79),Z3495⟩,⟨Z904,(R u96 Z1647 96),Z2646,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3899,(R u65 Z22 65),(R u65 Z22 65)⟩,Z946,(R u100 Z1750 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u100 Z177 100),Z4020,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1083 21),(R u101 Z1937 101),(R u121 Z3027 121)⟩,⟨⟨Z462,Z4132,Z462,Z462⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3296⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 Z1527 96),(R (R (R Z2483 u80 80) u108 108) u110 110),Z3598⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3920,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u100 Z1797 100),Z2799⟩,⟨⟨(R u78 Z288 78),Z4041,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u21 Z1140 21),(R u101 Z1987 101),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R u106 (R u78 Z503 78) 106),Z4148,(R u106 (R u78 Z503 78) 106),(R u106 (R u78 Z503 78) 106)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3328⟩,⟨(R u79 Z763 79),Z1571,(R (R Z2566 u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3939,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1022,(R (R u100 Z1866 100) u108 108),Z2851⟩,⟨⟨(R Z349 u69 69),Z4060,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1188,Z2031,Z3166⟩,⟨⟨(R u79 Z543 79),(R Z4164 u120 120),(R u79 Z543 79),(R u79 Z543 79)⟩,Z1428,Z2394,Z3427⟩,⟨(R u85 (R u65 Z862 65) 85),Z1592,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3701⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4002,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1057 21),(R u101 Z1896 101),(R u57 Z2926 57)⟩,⟨⟨Z406,(R Z4095 u120 120),Z406,Z406⟩,Z1235,(R u121 (R u106 Z2100 106) 121),Z3227⟩,⟨Z570,(R u21 Z1456 21),(R u79 Z2424 79),Z3501⟩,⟨Z922,(R u96 (R Z1655 u80 80) 96),(R u100 Z2681 100),Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3904,(R u65 Z27 65),(R u65 Z27 65)⟩,Z958,(R u106 Z1755 106),Z2766⟩,⟨⟨Z181,Z4026,Z181,Z181⟩,(R u85 Z1105 85),Z1958,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z486 78),Z4136,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1331,(R Z2217 u108 108),(R u96 Z3303 96)⟩,⟨(R u78 Z651 78),(R u96 Z1537 96),(R (R (R Z2487 u80 80) u108 108) u110 110),Z3604⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3924,(R u65 Z65 65),(R u65 Z65 65)⟩,Z989,(R u100 Z1801 100),Z2811⟩,⟨⟨(R Z296 u69 69),Z4045,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1144 21),(R u101 Z1997 101),(R u57 Z3111 57)⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,Z1389,Z2332,Z3359⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1577 u15 15) u32 32),Z2583,Z3651⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3984,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1038,(R (R u100 Z1870 100) u108 108),Z2862⟩,⟨⟨Z373,Z4064,Z373,Z373⟩,Z1195,(R u100 Z2044 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z548,(R u96 Z1432 96),(R Z2408 u15 15),Z3447⟩,⟨Z883,(R u79 Z1598 79),Z2630,Z3742⟩⟩,⟨⟨⟨Z149,Z4006,Z149,Z149⟩,(R u85 Z1064 85),Z1905,(R u121 Z2935 121)⟩,⟨⟨(R Z429 u137 137),Z4099,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u57 Z1248 57),(R u106 Z2152 106),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u79 Z2428 79),Z3517⟩,⟨Z927,Z1659,Z2688,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,Z933,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z163 u36 36),Z4012,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1073 85),(R u37 Z1911 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z443 65),Z4125,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 Z1274 121),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),Z3260⟩,⟨(R (R Z614 u80 80) u108 108),(R u85 Z1493 85),Z2444,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3911,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,Z1782,Z2773⟩,⟨⟨(R u100 Z186 100),Z4031,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1111 85),(R u37 Z1970 37),Z3052⟩,⟨⟨(R u78 Z496 78),Z4141,(R u78 Z496 78),(R u78 Z496 78)⟩,(R Z1340 u122 122),Z2222,Z3318⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 (R u78 Z1542 78) 96),Z2537,Z3611⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3932,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u100 Z1845 100),Z2823⟩,⟨⟨(R u79 Z331 79),Z4051,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u85 Z1166 85),Z2011,(R u121 Z3132 121)⟩,⟨⟨Z528,Z4157,Z528,Z528⟩,(R u96 Z1421 96),(R (R Z2355 u14 14) u42 42),Z3384⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u96 Z1584 96),(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3991,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1045 21),(R u37 (R Z1888 u5 5) 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z379 u136 136),Z4087,(R Z379 u136 136),(R Z379 u136 136)⟩,Z1214,(R u100 Z2055 100),(R Z3206 u122 122)⟩,⟨(R u79 Z556 79),(R u96 Z1438 96),Z2414,Z3488⟩,⟨Z899,(R u96 Z1641 96),Z2643,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3872,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z1712,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u100 Z174 100),Z4016,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1078 21),(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z450 65),(R Z4129 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1296,Z2185,Z3291⟩,⟨Z618,Z1518,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3548⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3915,(R u1 Z41 1),(R u1 Z41 1)⟩,Z979,(R Z1787 u36 36),Z2796⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4036,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 Z1131 21),(R Z1983 u167 167),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R u106 Z500 106),Z4145,(R u106 Z500 106),(R u106 Z500 106)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3323⟩,⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R u78 Z1546 78),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3633⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3936 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1016,(R u100 Z1856 100),Z2832⟩,⟨⟨(R u79 Z343 79),Z4057,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1171 85),Z2025,(R u121 Z3144 121)⟩,⟨⟨(R u79 Z539 79),Z4161,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u96 Z1425 96),Z2387,Z3420⟩,⟨(R u21 (R u1 Z842 1) 21),(R u96 Z1588 96),Z2610,Z3694⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3999,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1050 21),(R u101 Z1892 101),(R u57 Z2923 57)⟩,⟨⟨(R Z403 u80 80),Z4092,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1222 96),(R Z2086 u42 42),Z3211⟩,⟨Z565,Z1447,(R u79 Z2418 79),Z3496⟩,⟨Z906,(R u96 Z1650 96),Z2675,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3900,(R u65 Z23 65),(R u65 Z23 65)⟩,Z954,(R u106 (R u100 Z1752 100) 106),Z2753⟩,⟨⟨Z178,Z4021,Z178,Z178⟩,(R u21 Z1085 21),(R u101 Z1938 101),(R u121 Z3028 121)⟩,⟨⟨Z473,Z4133,Z473,Z473⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u96 Z3297 96)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u96 (R u78 Z1529 78) 96),(R (R (R Z2484 u80 80) u108 108) u110 110),Z3601⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3921,(R u65 Z62 65),(R u65 Z62 65)⟩,Z983,(R u100 Z1798 100),(R Z2802 u120 120)⟩,⟨⟨(R u78 Z290 78),Z4042,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u21 Z1141 21),(R u101 Z1988 101),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨(R u106 (R u78 Z504 78) 106),Z4149,(R u106 (R u78 Z504 78) 106),(R u106 (R u78 Z504 78) 106)⟩,Z1375,(R u101 Z2316 101),Z3351⟩,⟨(R u79 Z765 79),(R (R Z1574 u15 15) u32 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3981,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1028,(R u100 Z1867 100),(R Z2854 u120 120)⟩,⟨⟨Z353,(R Z4061 u120 120),Z353,Z353⟩,Z1189,(R Z2033 u36 36),Z3167⟩,⟨⟨(R u79 Z544 79),Z4165,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1429,Z2399,Z3430⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1595 79),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3703⟩⟩,⟨⟨⟨Z139,Z4003,Z139,Z139⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1898 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),(R Z4096 u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1239 57),(R u121 Z2102 121),Z3231⟩,⟨Z576,(R u21 Z1458 21),Z2425,Z3503⟩,⟨Z923,(R u96 (R Z1656 u80 80) 96),Z2682,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3905,(R u65 Z31 65),(R u65 Z31 65)⟩,Z959,(R u106 Z1756 106),Z2767⟩,⟨⟨(R u100 Z182 100),Z4027,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1106 85),(R u37 Z1959 37),(R u121 Z3038 121)⟩,⟨⟨Z488,(R Z4137 u120 120),Z488,Z488⟩,(R Z1336 u122 122),(R Z2218 u108 108),(R u96 Z3306 96)⟩,⟨(R u78 Z702 78),(R u96 (R u78 Z1538 78) 96),Z2488,Z3606⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,Z990,Z1808,Z2812⟩,⟨⟨Z300,(R Z4046 u120 120),Z300,Z300⟩,(R Z1154 u151 151),(R u101 Z1998 101),(R u57 Z3112 57)⟩,⟨⟨Z516,Z4153,Z516,Z516⟩,Z1390,Z2343,Z3372⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1578 u15 15) u32 32),(R Z2588 u122 122),Z3661⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1039,(R u37 Z1873 37),Z2863⟩,⟨⟨(R Z375 u136 136),Z4083,(R Z375 u136 136),(R Z375 u136 136)⟩,Z1201,Z2046,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z550 79),(R u96 Z1433 96),Z2409,Z3449⟩,⟨Z894,(R u79 Z1599 79),Z2632,Z3746⟩⟩,⟨⟨⟨Z152,Z4007,Z152,Z152⟩,(R u85 Z1065 85),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1251 57),(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1478 85),Z2429,Z3519⟩,⟨Z928,(R u37 (R u1 Z1666 1) 37),(R u100 Z2689 100),Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z934,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z164 u36 36),Z4013,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1913 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z446 65),Z4126,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1277 121),Z2170,Z3261⟩,⟨(R Z615 u108 108),Z1496,Z2450,Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3912,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,Z1783,Z2776⟩,⟨⟨(R u100 Z187 100),Z4032,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1112 85),(R u37 Z1971 37),Z3083⟩,⟨⟨(R u78 Z497 78),Z4142,(R u78 Z497 78),(R u78 Z497 78)⟩,Z1341,Z2276,Z3319⟩,⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R u78 Z1543 78),Z2541,Z3612⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3933,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z1848 100),Z2824⟩,⟨⟨Z333,Z4052,Z333,Z333⟩,(R u85 Z1167 85),Z2019,(R u121 Z3137 121)⟩,⟨⟨Z532,Z4158,Z532,Z532⟩,Z1422,Z2382,Z3388⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u96 (R u79 Z1585 79) 96),Z2594,Z3670⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3992,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1046 21),(R u101 Z1889 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z382,Z4088,Z382,Z382⟩,(R u96 Z1216 96),Z2064,(R (R Z3207 u110 110) u122 122)⟩,⟨(R u79 Z557 79),(R u96 Z1439 96),(R u79 Z2415 79),Z3489⟩,⟨Z901,(R u96 Z1643 96),Z2644,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3895,(R u65 Z19 65),(R u65 Z19 65)⟩,Z944,(R (R Z1734 u36 36) u42 42),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z175,Z4017,Z175,Z175⟩,(R u21 Z1080 21),(R u101 Z1934 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,Z1305,Z2188,Z3293⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1521 u14 14) u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3916,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,(R Z1788 u36 36),Z2797⟩,⟨⟨(R u78 Z284 78),Z4037,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u21 Z1132 21),(R u101 Z1985 101),(R Z3100 u122 122)⟩,⟨⟨(R u106 Z501 106),Z4146,(R u106 Z501 106),(R u106 Z501 106)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3325⟩,⟨(R u79 Z761 79),Z1553,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3937,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1017,(R u100 Z1860 100),Z2849⟩,⟨⟨(R u79 Z344 79),Z4058,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1180,Z2026,Z3155⟩,⟨⟨Z541,(R Z4162 u120 120),Z541,Z541⟩,(R u96 Z1426 96),Z2388,Z3424⟩,⟨(R u21 (R u1 Z847 1) 21),(R u96 (R u79 Z1589 79) 96),Z2613,Z3696⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4000,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1052 21),(R u101 Z1894 101),(R u57 Z2924 57)⟩,⟨⟨(R Z404 u80 80),Z4093,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1225 96),(R u121 (R u106 Z2093 106) 121),Z3225⟩,⟨Z566,(R u21 Z1449 21),Z2420,Z3498⟩,⟨Z920,(R u96 (R Z1653 u80 80) 96),(R u100 Z2676 100),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3901,(R u65 Z25 65),(R u65 Z25 65)⟩,Z956,(R u106 (R u100 Z1753 100) 106),Z2764⟩,⟨⟨Z179,Z4024,Z179,Z179⟩,(R u85 Z1103 85),(R u101 Z1941 101),(R u121 Z3029 121)⟩,⟨⟨(R (R Z481 u14 14) u42 42),Z4134,(R (R Z481 u14 14) u42 42),(R (R Z481 u14 14) u42 42)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u96 Z3300 96)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u96 Z1530 96),(R (R Z2485 u80 80) u110 110),Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3922,(R u65 Z63 65),(R u65 Z63 65)⟩,Z985,(R u100 Z1799 100),(R Z2803 u120 120)⟩,⟨⟨(R u78 Z291 78),Z4043,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u21 Z1142 21),(R u101 Z1995 101),Z3105⟩,⟨⟨(R u106 Z505 106),(R Z4150 u120 120),(R u106 Z505 106),(R u106 Z505 106)⟩,Z1379,(R u101 Z2317 101),Z3353⟩,⟨(R u79 Z768 79),(R Z1575 u32 32),Z2579,Z3645⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3982,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1036,(R (R u100 Z1868 100) u108 108),(R Z2855 u120 120)⟩,⟨⟨Z367,Z4062,Z367,Z367⟩,Z1192,(R Z2034 u36 36),Z3168⟩,⟨⟨(R u79 Z545 79),Z4166,(R u79 Z545 79),(R u79 Z545 79)⟩,Z1430,(R Z2404 u15 15),Z3445⟩,⟨(R u85 (R u65 Z873 65) 85),(R u79 Z1596 79),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3704⟩⟩,⟨⟨⟨Z141,Z4004,Z141,Z141⟩,(R u85 Z1061 85),(R u101 Z1901 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z415 1),Z4097,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 Z1242 57),(R u121 Z2106 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1461 21),(R u79 Z2426 79),Z3505⟩,⟨Z924,(R u96 (R Z1657 u80 80) 96),(R u100 Z2683 100),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,Z962,Z1757,Z2768⟩,⟨⟨(R u100 Z183 100),Z4028,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1107 85),(R u37 Z1960 37),(R u121 Z3039 121)⟩,⟨⟨(R u106 Z489 106),Z4138,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1337 u122 122),(R Z2219 u108 108),(R u96 Z3309 96)⟩,⟨(R u78 Z703 78),(R u96 Z1539 96),(R u57 Z2490 57),Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,Z1810,Z2813⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4047,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u85 Z1156 85),(R u101 Z1999 101),(R u57 Z3117 57)⟩,⟨⟨Z520,(R Z4154 u120 120),Z520,Z520⟩,Z1391,(R (R Z2351 u14 14) u42 42),Z3373⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 Z1580 96),(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨(R Z113 u131 131),Z3986,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1040,(R u37 Z1875 37),Z2869⟩,⟨⟨(R Z376 u136 136),Z4084,(R Z376 u136 136),(R Z376 u136 136)⟩,(R Z1203 u32 32),(R u100 Z2048 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z551 79),Z1435,Z2411,Z3469⟩,⟨Z896,(R u96 Z1634 96),Z2636,Z3747⟩⟩,⟨⟨⟨Z153,Z4008,Z153,Z153⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1265 121),(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3252⟩,⟨Z594,(R u85 Z1482 85),Z2435,Z3521⟩,⟨Z929,(R u37 (R u1 Z1672 1) 37),(R u100 Z2693 100),Z3820⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
