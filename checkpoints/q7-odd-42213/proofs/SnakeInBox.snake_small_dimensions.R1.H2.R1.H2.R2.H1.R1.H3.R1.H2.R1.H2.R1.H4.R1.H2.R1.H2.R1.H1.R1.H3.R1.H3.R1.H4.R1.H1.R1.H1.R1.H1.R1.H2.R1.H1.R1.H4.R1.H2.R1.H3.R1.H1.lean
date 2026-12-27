import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2544077 : Store4 := (node (node (node (node (node (lf 286725) (lf 4228243471) (lf 69825498701855) (lf 86871082516496)) (node (lf 92919001391241) (lf 1531963) (lf 2056427) (lf 11275624488)) (node (lf 100615582834823) (lf 1646789) (lf 1153061709118423230) (lf 139650191573046)) (node (lf 1466531) (lf 53331750412305) (lf 3473719) (lf 1466531))) (node (node (lf 2483200005) (lf 97318524493969) (lf 140202699579599) (lf 10939990040)) (node (lf 1187857) (lf 4094009373) (lf 140203907735759) (lf 1335403)) (node (lf 88520954929289) (lf 127008023060679) (lf 3187075) (lf 16912449603)) (node (lf 56628540137479) (lf 8855446076609906933904) (lf 3375433) (lf 56628540137479))) (node (node (lf 9597689991) (lf 103916265447589) (lf 1941669) (lf 86871887822876)) (node (lf 15944596496389) (lf 8523341879) (lf 1859795) (lf 123156577386536)) (node (lf 981886983952629915) (lf 1679555) (lf 3522833) (lf 15772336214)) (node (lf 101716705222823) (lf 122609976631447) (lf 3375457) (lf 101716705222823))) (node (node (lf 22541666230281) (lf 855785096552530086) (lf 16175128745) (lf 92369580261406)) (node (lf 30238247673875) (lf 175926021685296) (lf 2072701) (lf 15772057652)) (node (lf 8191210140077751713934) (lf 5436465223) (lf 3375401) (lf 138553901154406)) (node (lf 1053944579064430754) (lf 2072801) (lf 3375481) (lf 1053944579064430754)))) (node (node (node (lf 1204357) (lf 12819226791) (lf 123710025195735) (lf 109960827043856)) (node (lf 95117487743109) (lf 16845873339) (lf 139104396091597) (lf 12215148598)) (node (lf 118208171532435) (lf 1613957) (lf 141304359002353) (lf 14362894422)) (node (lf 99517413531813) (lf 12396644407632502292496) (lf 3375425) (lf 99517413531813))) (node (node (lf 10000343173) (lf 132503030800529) (lf 8265145767599913156766) (lf 10201096216)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 140203773452463) (lf 16643981347)) (node (lf 720660063086346376) (lf 127007486173319) (lf 3260675) (lf 117661166649416)) (node (lf 100617059360903) (lf 1728659) (lf 3539273) (lf 100617059360903))) (node (node (lf 11208351879) (lf 846777897163571348) (lf 196819964190790) (lf 13087506460)) (node (lf 10268876947) (lf 69823216672815) (lf 1024121) (lf 16107503656)) (node (lf 1279055281468424212) (lf 1925327) (lf 3408153) (lf 139652339056726)) (node (lf 6789194545579406164104) (lf 122060220711062) (lf 3539297) (lf 6789194545579406164104))) (node (node (lf 79791760533807327459983364) (lf 855784546461073558) (lf 1974441) (lf 13087522846)) (node (lf 47830836387863) (lf 21475328048) (lf 17249050813) (lf 139650057355316)) (node (lf 123705863954585) (lf 14027448519) (lf 3506473) (lf 16643981419)) (node (lf 11879686309) (lf 2072733) (lf 3506553) (lf 11879686309)))) (node (node (node (lf 1335431) (lf 16040452239) (lf 140202833862871) (lf 15771762704)) (node (lf 918828892453707908) (lf 9224227824150620029082) (lf 15906480301) (lf 13422362659)) (node (lf 118209782210711) (lf 56630687899719) (lf 141304358904033) (lf 15436636262)) (node (lf 11611185285) (lf 132506252353743) (lf 3506497) (lf 11611185285))) (node (node (lf 11074183301) (lf 12282405043) (lf 193520556818512) (lf 123155503644696)) (node (lf 1204243) (lf 851282596235411612) (lf 9372026984762365821102) (lf 17046683683)) (node (lf 828750302635262088) (lf 1646665) (lf 3449251) (lf 15772221512)) (node (lf 8486322024707362447522) (lf 1613973) (lf 3293515) (lf 8486322024707362447522))) (node (node (lf 13356032135) (lf 1499191) (lf 16040911015) (lf 126454307012636)) (node (lf 10537345173) (lf 140200551866527) (lf 3080313) (lf 100067638165556)) (node (lf 10537312397) (lf 5436448837) (lf 3522841) (lf 16107962464)) (node (lf 1417379) (lf 2056411) (lf 3539303) (lf 1417379))) (node (node (lf 92919001325703) (lf 101717107875993) (lf 16712081609) (lf 126454441230366)) (node (lf 47832447049751) (lf 1614019) (lf 210015244632158) (lf 117659958689846)) (node (lf 1008894837821505688) (lf 16040714439) (lf 3309867) (lf 17046683755)) (node (lf 12684992677) (lf 53332690034775) (lf 3375485) (lf 12684992677)))) (node (node (node (lf 873787397950718084) (lf 3288703017) (lf 140202833862815) (lf 139647641436176)) (node (lf 96217938927759) (lf 8389107771) (lf 69826438291503) (lf 15033720928)) (node (lf 13745439023113) (lf 56630687883271) (lf 1157564759124345056) (lf 1966147)) (node (lf 56628003282983) (lf 132505178579089) (lf 3227973) (lf 56628003282983))) (node (node (lf 1543577607) (lf 12282388627) (lf 17248821409) (lf 16107372568)) (node (lf 12013723795) (lf 4228341791) (lf 9445818464107209818288) (lf 11274838056)) (node (lf 102815008776339) (lf 1477224663142154248) (lf 3383707) (lf 139651399532616)) (node (lf 1333091880732508196) (lf 188022797295686) (lf 3424599) (lf 1333091880732508196))) (node (node (lf 40134925950983) (lf 170427993604118) (lf 2040039) (lf 138548935098396)) (node (lf 12147990677) (lf 140200551768223) (lf 16980598971) (lf 117659824472116)) (node (lf 105014031999119) (lf 1679557) (lf 3522845) (lf 15435915366)) (node (lf 1532079) (lf 1843419) (lf 3285391) (lf 1532079))) (node (node (lf 92918464454789) (lf 136901614182553) (lf 909419) (lf 136350046027806)) (node (lf 118207768879251) (lf 1613893) (lf 141304358756543) (lf 15772074038)) (node (lf 303139) (lf 16040714383) (lf 3391797) (lf 17047617662)) (node (lf 1433647) (lf 69825498701911) (lf 3383707) (lf 1433647))))) (node (node (node (node (lf 286727) (lf 7449600047) (lf 69825364451415) (lf 10939924496)) (node (lf 110511187435657) (lf 4228358203) (lf 1639370194860736556) (lf 12080021539)) (node (lf 118207768879239) (lf 13490495621) (lf 1153061708313116862) (lf 13422362691)) (node (lf 1859747) (lf 53331750395977) (lf 3506487) (lf 1859747))) (node (node (lf 4630683653) (lf 132503030849681) (lf 122609976598687) (lf 92369177608216)) (node (lf 10035389090457605750792) (lf 8389107757) (lf 140203907735727) (lf 1925283)) (node (lf 101715631349911) (lf 118210990497927) (lf 3195139) (lf 16913031292)) (node (lf 100617059377319) (lf 8855446076609772716176) (lf 3424585) (lf 100617059377319))) (node (node (lf 10134560903) (lf 103916265447573) (lf 1613989) (lf 10940022812)) (node (lf 29139004497941) (lf 4228243487) (lf 1859763) (lf 126455112319016)) (node (lf 981886983818403986) (lf 1794253) (lf 3277077) (lf 16107880534)) (node (lf 97318121824393) (lf 122060220809414) (lf 3440993) (lf 97318121824393))) (node (node (lf 40133852274697) (lf 855785096552530070) (lf 16711999689) (lf 98966650126366)) (node (lf 47830433718291) (lf 21475344444) (lf 208915598770236) (lf 16107601972)) (node (lf 88521357631641) (lf 7449747535) (lf 3408169) (lf 139653412798566)) (node (lf 3288703013) (lf 1843357) (lf 3424633) (lf 3288703013)))) (node (node (node (lf 1335429) (lf 11745419407) (lf 140202833862875) (lf 117657408552976)) (node (lf 112709673787525) (lf 16845889723) (lf 139104396091565) (lf 1597475)) (node (lf 118209782145171) (lf 1630279) (lf 141304359002337) (lf 15033172035)) (node (lf 99517145063557) (lf 123709085573321) (lf 3408193) (lf 99517145063557))) (node (node (lf 11074084997) (lf 797232803100295312) (lf 1843297) (lf 13087473688)) (node (lf 7674638256168252850316) (lf 103915996946589) (lf 131407143362735) (lf 16644333688)) (node (lf 828750302635278484) (lf 127008023044231) (lf 3293443) (lf 123158724870216)) (node (lf 127005875364007) (lf 14698602707) (lf 3162443) (lf 127005875364007))) (node (node (lf 13355835527) (lf 828761849185206420) (lf 196819964190758) (lf 109961632350236)) (node (lf 99516339626131) (lf 69823216672799) (lf 991285) (lf 136350717116456)) (node (lf 103914654638235) (lf 1794243) (lf 3424537) (lf 126458870415456)) (node (lf 385059) (lf 999917328870719638) (lf 3359079) (lf 385059))) (node (node (lf 79791760605864921497911300) (lf 101717107974313) (lf 2040009) (lf 109961766567966)) (node (lf 30238247673863) (lf 1597507) (lf 16980484285) (lf 12214362166)) (node (lf 123705863954577) (lf 14966989007) (lf 3522857) (lf 16644923512)) (node (lf 12685025453) (lf 16980222109) (lf 3539321) (lf 12685025453)))) (node (node (node (lf 1597575) (lf 8781505959783715618958) (lf 123710025162911) (lf 16107307024)) (node (lf 9961593105864873598982) (lf 1548349) (lf 9298240007368015970476) (lf 13423108168)) (node (lf 118209782145159) (lf 47833655336967) (lf 141304224751857) (lf 1925187)) (node (lf 12148056197) (lf 132505178595473) (lf 3522881) (lf 12148056197))) (node (node (lf 13221798021) (lf 12550840499) (lf 23623114832) (lf 126454038577176)) (node (lf 1543675923) (lf 1135011022429847708) (lf 9372022478413690945710) (lf 17046986878)) (node (lf 1269787) (lf 44535120453641) (lf 3482023) (lf 16107765832)) (node (lf 8486285992611741450374) (lf 14094467220) (lf 3342667) (lf 8486285992611741450374))) (node (node (lf 1122313) (lf 34638307581975) (lf 15503777959) (lf 15771861020)) (node (lf 99516071190661) (lf 105015642808479) (lf 17181909176) (lf 12080144436)) (node (lf 12684861581) (lf 7315529805) (lf 3375389) (lf 136354475212896)) (node (lf 1532077) (lf 1794203) (lf 3178861) (lf 1532077))) (node (node (lf 110511187370119) (lf 136901614297241) (lf 16174882985) (lf 10604077086)) (node (lf 84023517546408279781031942) (lf 1630403) (lf 210015244632126) (lf 123157516910646)) (node (lf 1008894837821505680) (lf 13893165199) (lf 3326251) (lf 17047576702)) (node (lf 12684992653) (lf 69825498701915) (lf 3391869) (lf 12684992653)))) (node (node (node (lf 872488965) (lf 3288702993) (lf 140202699612375) (lf 85772107743256)) (node (lf 113810124972175) (lf 4094074925) (lf 13503516619794991923246) (lf 15435874339)) (node (lf 153933305790484) (lf 98531217785703672605851654) (lf 1157564758855909600) (lf 1966275)) (node (lf 56628540153895) (lf 132506252353737) (lf 3293509) (lf 56628540153895))) (node (node (lf 2617319431) (lf 1482805) (lf 1153045214564843680) (lf 136349643374616)) (node (lf 7748434236364146507923) (lf 8523341883) (lf 2056419) (lf 13087604776)) (node (lf 120407194820755) (lf 936859236700815496) (lf 3211529) (lf 123159664394326)) (node (lf 1333088032240467976) (lf 188022797295638) (lf 3473751) (lf 1333088032240467976))) (node (node (lf 13745036271621) (lf 1396149973036613654) (lf 1892553) (lf 139648446742556)) (node (lf 12147925125) (lf 860289795624386718) (lf 17114816731) (lf 123157382692916)) (node (lf 7010483411371519295630) (lf 1941709) (lf 3178789) (lf 15772467302)) (node (lf 1925295) (lf 2072795) (lf 3342703) (lf 1925295))) (node (node (lf 110510650499205) (lf 1116994424628740264) (lf 1941739) (lf 138549069316126)) (node (lf 87421443301511) (lf 42336097181701) (lf 140204578824415) (lf 16107618358)) (node (lf 319523) (lf 8781650092566125265038) (lf 3424565) (lf 138555109113976)) (node (lf 3288719399) (lf 53332690001951) (lf 3441023) (lf 3288719399))))) (node (node (node (node (lf 9518817198302440767492) (lf 11879702695) (lf 69825364418639) (lf 92368640737296)) (node (lf 7379454317793297612932) (lf 12819341499) (lf 16980517101) (lf 12080930868)) (node (lf 118209782161559) (lf 1679557) (lf 1148555359906676926) (lf 13423370312)) (node (lf 1351717) (lf 53331750395921) (lf 3522871) (lf 1351717))) (node (node (lf 4630814725) (lf 97318390276241) (lf 140202699579551) (lf 98966247473176)) (node (lf 6493974569610265067656) (lf 8389107741) (lf 132507191861423) (lf 1966115)) (node (lf 101715094462601) (lf 127008023109831) (lf 3227907) (lf 17046683715)) (node (lf 100616656707719) (lf 1761491) (lf 3457353) (lf 100616656707719))) (node (node (lf 11208302727) (lf 101716973625493) (lf 129757540286628) (lf 92369446043676)) (node (lf 10182836931262867980292) (lf 8523341871) (lf 1728691) (lf 11275165736)) (node (lf 1286173) (lf 1695939) (lf 3277079) (lf 136353804124246)) (node (lf 11879653543) (lf 122060220809366) (lf 3490145) (lf 11879653543))) (node (node (lf 40134926016521) (lf 828762948696850582) (lf 2040049) (lf 100066161770526)) (node (lf 17044108140551) (lf 175926021685296) (lf 16980599021) (lf 136351522422836)) (node (lf 88521357631633) (lf 6375989319) (lf 3424553) (lf 1966187)) (node (lf 4094042157) (lf 2072781) (lf 3449251) (lf 4094042157)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 123710025195679) (lf 123154966773776)) (node (lf 95118293082253) (lf 12550824091) (lf 16980484301) (lf 1335363)) (node (lf 100615985488007) (lf 47834058006599) (lf 141304358969585) (lf 15033983072)) (node (lf 12148088997) (lf 132505178595529) (lf 3440961) (lf 12148088997))) (node (node (lf 13221568645) (lf 1080961229026328744) (lf 193520556818512) (lf 109961363914776)) (node (lf 7674638256168252850312) (lf 139100905971885) (lf 140203773255855) (lf 16912449571)) (node (lf 828746454143238280) (lf 8486430125394151096454) (lf 3326211) (lf 126457259802696)) (node (lf 127005338427527) (lf 14430134419) (lf 3195211) (lf 127005338427527))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 196819494158374) (lf 117658213859356)) (node (lf 10537312403) (lf 105015911309471) (lf 1024053) (lf 138549740404776)) (node (lf 103914386186381) (lf 1053962173398220994) (lf 3473689) (lf 15033262176)) (node (lf 10994736881380318609442) (lf 1827035) (lf 3424615) (lf 10994736881380318609442))) (node (node (lf 84122371432583) (lf 101717107974297) (lf 2039977) (lf 117658348077086)) (node (lf 47830433718279) (lf 565315) (lf 1153060609606910140) (lf 13087719478)) (node (lf 88521223381137) (lf 16040730831) (lf 3162411) (lf 16912449643)) (node (lf 11879686285) (lf 1135030266031079580) (lf 3187075) (lf 11879686285)))) (node (node (node (lf 1335443) (lf 1450033) (lf 140202833862863) (lf 136349106503696)) (node (lf 87420906365063) (lf 4094124085) (lf 1957999) (lf 14362001443)) (node (lf 6715326495144419672198) (lf 56629748359175) (lf 141304224686305) (lf 1597547)) (node (lf 6641602578041397330052) (lf 123709085556937) (lf 3547567) (lf 6641602578041397330052))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 15101321377) (lf 10201423896)) (node (lf 1812127763) (lf 1564735) (lf 17248952497) (lf 98967321215016)) (node (lf 87421711769747) (lf 1477224663142154308) (lf 3514795) (lf 136352864600136)) (node (lf 8486322024707295297670) (lf 1761367) (lf 3178833) (lf 8486322024707295297670))) (node (node (lf 22541666164743) (lf 170428463505446) (lf 1071983720075411622) (lf 16107405340)) (node (lf 10268876933) (lf 140200551833775) (lf 17114833147) (lf 13087703092)) (node (lf 1302559) (lf 7315497029) (lf 3391773) (lf 138553498501216)) (node (lf 1925293) (lf 14967070931) (lf 3309933) (lf 1925293))) (node (node (lf 110512261111943) (lf 101716973658265) (lf 1925227) (lf 15771877406)) (node (lf 87421443301523) (lf 1728707) (lf 210015244501054) (lf 126456051843126)) (node (lf 1008894837687255184) (lf 16040845519) (lf 3178801) (lf 16644964472)) (node (lf 15906349229) (lf 53332690034719) (lf 3416479) (lf 15906349229)))) (node (node (node (lf 1409359877) (lf 3288670225) (lf 122610245099679) (lf 86871619387416)) (node (lf 113811198713999) (lf 4094074909) (lf 13503584176538449985582) (lf 15436374118)) (node (lf 153933305790472) (lf 118211393167559) (lf 1157563659344281824) (lf 16643981379)) (node (lf 56627600613383) (lf 132505178546321) (lf 3342661) (lf 56627600613383))) (node (node (lf 2617434119) (lf 1387141674136010772) (lf 1892579) (lf 138548666662936)) (node (lf 1220629) (lf 4228309039) (lf 2056403) (lf 109962437656616)) (node (lf 120409073901723) (lf 12175328519692063703106) (lf 3326217) (lf 126458199326806)) (node (lf 1333091880732508168) (lf 188022327394326) (lf 3490135) (lf 1333091880732508168))) (node (node (lf 22541666164741) (lf 101717107859607) (lf 1892521) (lf 10603487262)) (node (lf 1237015) (lf 1144019321196298414) (lf 17114816699) (lf 126455917625396)) (node (lf 8191210140627843104918) (lf 1679501) (lf 3309861) (lf 16108011622)) (node (lf 1532067) (lf 1794205) (lf 3482023) (lf 1532067))) (node (node (lf 92919001325701) (lf 1116994424628641944) (lf 1958123) (lf 139648580960286)) (node (lf 100615985504407) (lf 1459208065340948484) (lf 1153061709118554334) (lf 136351656640566)) (node (lf 1351843) (lf 1712209) (lf 3359031) (lf 139654620758136)) (node (lf 4228259887) (lf 69825498701903) (lf 3539327) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 12819243183) (lf 69825364418591) (lf 13087408144)) (node (lf 86321394720901) (lf 12685107355) (lf 16175177901) (lf 12214255651)) (node (lf 100615985488019) (lf 13758931077) (lf 141304359002361) (lf 14362001475)) (node (lf 10773132750418740527108) (lf 53331750363153) (lf 3350935) (lf 10773132750418740527108))) (node (node (lf 9463472261) (lf 132503030833297) (lf 140202699514015) (lf 100065759117336)) (node (lf 7674566190327676371080) (lf 103916399665309) (lf 140203773452495) (lf 1966243)) (node (lf 6789122479188201341064) (lf 118211393151111) (lf 3252619) (lf 17047249022)) (node (lf 127005875314855) (lf 1794259) (lf 3490121) (lf 127005875314855))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 1892455) (lf 100066027552796)) (node (lf 99516071190675) (lf 8523341855) (lf 137454121795762) (lf 15771959336)) (node (lf 10478020865789331144716) (lf 1794255) (lf 3375385) (lf 138552827412566)) (node (lf 12416589993) (lf 118211594469526) (lf 3514795) (lf 12416589993))) (node (node (lf 40134926082057) (lf 855785096552431766) (lf 1974473) (lf 10603749406)) (node (lf 30238650343447) (lf 21475344432) (lf 139105067180221) (lf 138550545711156)) (node (lf 88521357598865) (lf 7449862223) (lf 3457321) (lf 1966315)) (node (lf 7315267629) (lf 1679517) (lf 3473785) (lf 7315267629)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 123710025162959) (lf 126453501706256)) (node (lf 112710479126669) (lf 16845856923) (lf 16980484269) (lf 1597603)) (node (lf 118208171532423) (lf 56630151028807) (lf 141304358969569) (lf 15435874371)) (node (lf 12148121765) (lf 114912858284177) (lf 3473729) (lf 12148121765))) (node (node (lf 10000375941) (lf 1080961229026328720) (lf 23623114846) (lf 117657945423896)) (node (lf 7674638256168252833928) (lf 139100905971869) (lf 8855513644349823500462) (lf 16912769148)) (node (lf 828750302635278472) (lf 8486466157489704943750) (lf 3350935) (lf 13422649416)) (node (lf 127005875298439) (lf 1728661) (lf 3244363) (lf 127005875298439))) (node (node (lf 13355901063) (lf 846777897163456660) (lf 1612349146650951718) (lf 123155772080156)) (node (lf 12147925139) (lf 140200551866551) (lf 2039929) (lf 139649252048936)) (node (lf 12684894365) (lf 1679437) (lf 3490073) (lf 15772418144)) (node (lf 1433773) (lf 1794259) (lf 3457383) (lf 1433773))) (node (node (lf 110510650499207) (lf 136901614297269) (lf 1646761) (lf 123155906297886)) (node (lf 47832447000599) (lf 581699) (lf 2089087) (lf 109963377180726)) (node (lf 123705863905425) (lf 14966972615) (lf 3244331) (lf 16913358972)) (node (lf 15906250925) (lf 1826911) (lf 3219847) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 3288719401) (lf 123710025097375) (lf 138548129792016)) (node (lf 96216999387271) (lf 4094124061) (lf 69826438291535) (lf 14362632278)) (node (lf 1253401) (lf 56630687948871) (lf 1157564759124410592) (lf 1925315)) (node (lf 1368103) (lf 132505178579145) (lf 3178821) (lf 1368103))) (node (node (lf 1105927) (lf 12550856883) (lf 15101206689) (lf 15771828248)) (node (lf 10134659219) (lf 4228341815) (lf 16174948529) (lf 100066832859176)) (node (lf 102815008792731) (lf 1477220814650114056) (lf 3547567) (lf 138551887888456)) (node (lf 1384489) (lf 52232641372183) (lf 3359063) (lf 1384489))) (node (node (lf 40133852209159) (lf 170428463505430) (lf 1974503) (lf 136349911810076)) (node (lf 12147957909) (lf 140200551833759) (lf 16980599003) (lf 109963242962996)) (node (lf 105014166282391) (lf 1712333) (lf 3440925) (lf 139653010145376)) (node (lf 1433763) (lf 16846119067) (lf 3211631) (lf 1433763))) (node (node (lf 84122371432581) (lf 136901614280857) (lf 893035) (lf 16107421726)) (node (lf 100615582834835) (lf 1859779) (lf 1720444884026638398) (lf 12214689846)) (node (lf 1335331) (lf 14966972559) (lf 3211569) (lf 16913399932)) (node (lf 15906218125) (lf 53332690001999) (lf 3359103) (lf 15906218125)))) (node (node (node (lf 4630585349) (lf 11215841098488869093392) (lf 140202699612319) (lf 10200834072)) (node (lf 927837191354310790) (lf 8389107765) (lf 140203907735783) (lf 1925155)) (node (lf 153933305774088) (lf 113812943986823) (lf 3162371) (lf 16644595832)) (node (lf 56628540203047) (lf 132506252353681) (lf 3342663) (lf 56628540203047))) (node (node (lf 4764917767) (lf 103915996995749) (lf 1941701) (lf 139648178307096)) (node (lf 15944596496403) (lf 4228309023) (lf 2056371) (lf 117659019165736)) (node (lf 981871590655615122) (lf 1695949) (lf 3293455) (lf 14362173526)) (node (lf 1333091880732491784) (lf 1540282755446259734) (lf 3318163) (lf 1333091880732491784))) (node (node (lf 40133852209157) (lf 100617327796375) (lf 16175128777) (lf 10940039198)) (node (lf 17044108140563) (lf 1144019321196232862) (lf 9372081034554964132026) (lf 12080472116)) (node (lf 8191210140627843072142) (lf 1695823) (lf 3326245) (lf 136354877866086)) (node (lf 1925307) (lf 1843405) (lf 3252619) (lf 1925307))) (node (node (lf 110511187370117) (lf 1116994424494424216) (lf 1925347) (lf 11274616867)) (node (lf 118208171548823) (lf 13758963909) (lf 1153061709118554302) (lf 138550679928886)) (node (lf 1368227) (lf 53331750412361) (lf 3424567) (lf 139654889193596)) (node (lf 7449485359) (lf 53332689936415) (lf 85771570872336) (lf 7449485359))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xee23c0c2bf05c5 0xfa432b47838622 0x9a41e084288f0b 0x170a1e0c4c507aa) (w 0x10bc1eac54b0bca 0x1e1e11882628853 0xefa3c4c2cb09e9 0x4742a385390b6e)) (q (w 0xefa3c6c3fb0f17 0x10841e1478f87f6 0x1e4e2fc85b68f23 0x173c22647958b42) (w 0xefc299c5bb0a66 0x15f22ddc3110336 0x1e662a387978bf2 0x1e223cdc11b04ae))) (q (q (w 0x17d42f9479d8802 0x1e7e25e84fc8be7 0x1e861dd87930a8d 0x16e429885fb09e9) (w 0x1e8e07882568a63 0x17da3d2c0ff0789 0x3ec00c47a78bf2 0xc0c1d947a981ea)) (q (w 0x8dc0a147ab81b6 0x3a43c742378472 0x15562fa85548f1f 0x17dc3d6c5f90b81) (w 0x15ee2f2857a8bef 0x16da3d7c2d704c5 0x171c2e247ad8f5a 0x13b23d8c5910b8b)))) (q (q (q (w 0xb0427a47b389aa 0x1ede3cb85888f6b 0x1b8a3dcc0d70dd1 0x16fc2d847bb81ae) (w 0x1ef60e6833d0ae2 0x9223dfc1a504c9 0x1f0e06787c1846a 0x623e2c0cf0031)) (q (w 0x14bc2b947c78646 0xad41734573839a 0x1e9621287a48f93 0x622bcc5f50af1) (w 0xf1a2fac6ab0e3e 0x68c133471f8646 0xb3e16781e08f97 0x178a3e3c2f30f8d))) (q (q (w 0x1f362c685e38bca 0x7322e5c5f90b95 0x106421d45718ae2 0x19a400c47cf82d2) (w 0x40c07c86698cbe 0x1ea433647d181fe 0x1ea63e886970e12 0x1f123e8c7b705c5)) (q (w 0xc041d947c581b6 0x1f5604181288fa7 0xf123ebc3090765 0xb0412a47d9874a) (w 0x1f463e882548fb7 0x17942c647dd8582 0x170421747df8aca 0xee429cc5b70a72))))) (q (q (q (q (w 0x14d42de83b88b6f 0xb041fc82550b06 0x160e15282e88a6b 0x17ec2dcc5e50b71) (w 0x1f8616382e68b7b 0x170c2d1c5e50b45 0x1f8e21885c38672 0x15fa3f2c4d509f9)) (q (w 0x9542bfc5fb0bca 0xab40f047e789ea 0x15962f285648fd3 0x92a3f4c2a90fd1) (w 0xfe41dc47eb8462 0x1fbe16082e68fdb 0x2ea296c52f0a59 0x7c40f0452f846a))) (q (q (w 0x1e1c1258249059a 0x32c3e047f18462 0x10bc3d882e28f83 0x14e629c878e8fe7) (w 0x1e323c7c4dd03c1 0x171c2d3478d81d2 0x6f419c85690b4f 0x154629b85508feb)) (q (w 0x10ca3fbc0dd0239 0x149400247f986fa 0x10a408f45258a4e 0x149e09b815c8853) (w 0x91a3fdc0dd0235 0x14dc2b547fd8462 0x14de29b85848ad7 0xcda2b7c56f0399)))) (q (q (q (w 0x16bc19e458580ce 0xaac15381e08b5f 0x141c28687768fff 0x1dfc28987788a1b) (w 0x7c4124450d8a1a 0x16962ee85a49003 0x9bc3fe48038a9a 0x19c0318604900b)) (q (w 0x20261ea8432900f 0x96a405c26f0f0d 0x1e6408e480d81ce 0x148428f80048f33) (w 0x1486165880c8a3f 0x15342b3c5dd0acd 0x14e61fd8538901f 0x4723c7c4810f1d))) (q (q (w 0x17942a5481181d6 0x135427f454b8b1a 0x205607486649027 0x47240bc05f023d) (w 0x206603382e90a96 0xaca40dc0670239 0x141240ec1f50512 0xfbc1e2481f85ae)) (q (w 0x208e04680aa9043 0x10c23e8c29f0fa1 0x4723d6c3bf0f5a 0x3a433548039006) (w 0x209e11380aa904b 0x1b3a414c40109e9 0x131a415c6bf07f2 0x2ea416c3a90472)))))) (q (q (q (q (q (w 0x336066882f826a 0x1582418c7b10865 0xfb22bec57d0bf2 0x1d022fcc33f068e) (w 0xa3426348338fb2 0x3741de428d851e 0x20d610e82e8851f 0xeca0f8c1f10565)) (q (w 0xb1c27a4837874a 0x1e644064839880e 0x20ee160880d81ce 0x6f241ec80f023d) (w 0x264056483f80ce 0x17962f285fa9083 0xf0a421c4a903c1 0xeb41e34845881e))) (q (q (w 0xf1a424c10b108f 0x42c2fa484b874a 0x213e20c8500909b 0x2146027805104c9) (w 0x92a3e2c2f30f89 0x214e06981310056 0x92a3c4c4070f11 0x17942e6485581ae)) (q (w 0x173e2ee85ce8b9b 0x92c124828503e1 0x177606b824883e3 0x11322f2c7930bc1) (w 0x4dc14848578616 0xa4015824e90b3 0x217624284ec90b7 0x217e3a183110e65)))) (q (q (q (w 0x92a430c0d70765 0xe9443048638986 0x14b6296800490cb 0x19da0f7c1ef0889) (w 0x57a433c6fb01e2 0xa1416f48698132 0x128c24f81b285bf 0xb3a435c4ff04c2)) (q (w 0x76415942cf85aa 0x21be0c9824a90db 0x13fc438c20d04c1 0x992439c4d505aa) (w 0x21d611887870412 0x92a16fc78705be 0x125428248019002 0x8743094877856a))) (q (q (w 0x21ee21c813090f3 0x1e1a2c9c5950b25 0xc44226487d859e 0x20e42de83ba90ff) (w 0x1fc416f45bd880e 0xb7e118824910ea 0x21ce11888730fd1 0xb9a440c04d04c1)) (q (w 0xa9432348838f9a 0x128c3c748858dfe 0x1942443c5030a02 0x192a444c761054a) (w 0x1eba445c737054a 0x1112446c23101fa 0xb44280488f8976 0x6c2448c78f03c2))))) (q (q (q (q (w 0x120426f41b182fe 0x12ce23e84b289bf 0x12ba197c2f3065d 0xbcc19644af88fa) (w 0x6d60bf81b4865b 0x12c20d9c17f0365 0x11ec24944b188fa 0x6560be81948927)) (q (w 0x2232273c4e71039 0x11dc241481d84da 0xbf617682fc8907 0x127218dc2ef0635) (w 0x11e424d449d88f2 0x61e0bc81868937 0x123f8c8750fe1 0x148c002452b8a56))) (q (q (w 0x1629480048a47 0xcf20e6c56d0399 0x16b419e45298b56 0x16ae2d8833c8adb) (w 0x153a19ec5b30679 0x16542ac454f8b8e 0x15062ca85408ab3 0x14a20e6c5ed0399)) (q (w 0x17bc29145298bda 0x15b62f7856c8a47 0x122cac5df0b31 0x16fc29f40058bb2) (w 0x16662df859a8a7f 0x16aa295c5bf0a55 0x161c2af459b8b7e 0x14f62c3853c8abf)))) (q (q (q (w 0x622c3c7170031 0xbd400c4345868a 0xbc6178801885eb 0x622d5c68b0031) (w 0xbac00c45ad8e2a 0xbce179801885d7 0x6217bc2f70031 0xd2c00c43418682)) (q (w 0x16c635d80188697 0x622d9c7050031 0x1c9c00c45bf8e46 0x176638d80188b8f) (w 0x622efc7090031 0x1c4400c45ed8dda 0x18ae31580188bdf 0x62345c70d0031))) (q (q (w 0x181c00c46bb8daa 0x6632480188c0f 0xd3200bc0170699 0x341a646498d1e) (w 0x4e009834c801b 0x161a1a6c6a30c91 0x5dc2d545878d46 0x16b635085ac8b57)) (q (w 0xbda175c68d05d5 0x1a042d842f78306 0x16ce34985b28b63 0x171a2dfc6af0b7d) (w 0x1a9c2ec45c78d66 0x177e34b85de8bb3 0x17ba2f6c6890bd9 0x188431545ef8d3a))))))) (q (q (q (q (q (q (w 0x192634c868a8c57 0x181a344c6850d75 0x190c00c46038c06 0xa7414f86588033) (w 0x4c00b85f48c0f 0x17d2321c76b001a 0x1e8a345c10101ee 0x14dc12b468f857e)) (q (w 0xb2c3c4869d8bfa 0xacc12446a381e2 0x1aee25f84dd1002 0x1b560c682350495) (w 0xb6a376c2cf04c5 0x13543f28501041e 0x1c260c5824a8e0b 0x3741e3470d8462))) (q (q (w 0x1c5601882468e23 0x149238bc4d50a01 0xfcc27a471b81c2 0x1c9e060811e8e47) (w 0x21623c4c3f5085d 0x94c0de47a38466 0x5e40dc4253823a 0x42405d485982f6)) (q (w 0x32c09a8235075a 0x15ac2a882528197 0x3cc002854484a7 0x15162fb842e81e7) (w 0x179a446c0e104ad 0xfcc21745e78ace 0x225621287169127 0x150a44bc41b0c85)))) (q (q (q (w 0xc841e14005800a 0x150e0cd844c8643 0x1e4244cc31f0675 0x1074321489b863a) (w 0x2fc295489d8846 0x3400985c6913f 0x3ac38d48a18ee6 0x228e07382568e37)) (q (w 0x1c7a452c7a709e9 0x108c1e4471f821e 0x42408785f4914f 0x2136089884c9153) (w 0x7f60fe81ff09e5 0x93c126823104f9 0x16d629485b49157 0x1c5a456c5090fc9))) (q (q (w 0x4443ec48af85ae 0x22ce06e87d89163 0x1fa245ac5090e2d 0x22de0bf847d041a) (w 0x22e6089810b0b7d 0x1132002c0050189 0xd9c224403f807e 0xf401f40c586ca)) (q (w 0xfe2a885ea807b 0x13c21b3c0670375 0xfc26848bb88f2 0x22f60338338807f) (w 0x1245fc2bb05c5 0xcc17848c18166 0xa6415c82e28067 0x204602a88109187))))) (q (q (q (q (w 0x1472462c0210375 0x231e2808505093e 0x46a464c0db0b7d 0x179c0df48cb807e) (w 0x169c2f445e789a2 0xce0be8032919b 0xba43e6c7cd09a1 0x23460888268919f)) (q (w 0x234e06e83ef0791 0xfb246ac0e704b1 0x1eca46bc3b306b2 0x236e15688d98916) (w 0x237604d83930155 0x237e06e819704d1 0x120a470c01705e5 0x126a2eac59b0baa))) (q (q (w 0xf5408e48e38bb6 0x22fe14c88be91cb 0x239e10b82190ae1 0x177a474c50911b5) (w 0x1d0400b800d0026 0x2296452858891d7 0x23b617387df0379 0xf1a477c0cf0fa5)) (q (w 0x1402478c3230226 0x135428488db059e 0x23d62c982e291e7 0x10ca47bc3a50795) (w 0x229417145c38b86 0x23e63d387b4914b 0x13da47dc54b023d 0x1e5c12b44f78f4e)))) (q (q (q (w 0x23fe2e2843291fb 0x6ea480c3e50c85 0x1e6412d49038336 0xc861d283208f33) (w 0x1e72482c31d0785 0x1486290879d8afe 0x13d2483c4d909d9 0x83c44845458a8a)) (q (w 0x236e46d87170fca 0x7843f4848b09d9 0x242e16082569213 0x166a486c5370ba1) (w 0x16ba487c3fd07e6 0x2282488c3fd07e6 0x1702450c773002e 0xc2c38844f789ee))) (q (q (w 0x203615f880c8e23 0x1eca3d8c7b1085d 0x203c08e49138a0e 0xe14219480f837a) (w 0x6040be8246922b 0x37418583ca922f 0x246e1ea84309233 0x6248ec32b078d)) (q (w 0x238248fc0d901b6 0x1762470c31d0646 0x24863b380170026 0x1eaa491c8fd0b11) (w 0x33c48f4925874a 0x23f616088fc923f 0x23b2493c0cf0765 0x1c5412449298336)))))) (q (q (q (q (q (w 0x24ae10784ae8e2b 0x137a496c35b1225 0xeb417a492f87a2 0x10bc2fb84f09263) (w 0x24ce43a87e88bef 0x93249ac51309a5 0x39c33649378762 0xcd41b284309273)) (q (w 0xafc12b436586fe 0x314218493b81ce 0xd8c1b08448818b 0x2aa062c0c506c3) (w 0xba21b1c0ad004e 0xffc218421b8436 0x24f60d1826087ff 0xf0a49fc3a5098d))) (q (q (w 0x17142f449418836 0x120e2e984829287 0x2422e9c3870861 0x9e05580ad004e) (w 0x10ea4a2c0dd04cd 0x134a4a3c4170716 0x54404849498a1e 0x2b40f6802f06ba)) (q (w 0x1314430402f814e 0x546429802d014f 0x4b20f6c3110fc5 0xf12429c265008a) (w 0x1dc098494b820a 0x253e03982f4929b 0xf144a8c36f0659 0x4ba4a9c3ad078e)))) (q (q (q (w 0x4be036816701f6 0x255609580430261 0x1ad24abc08d015d 0x83c43849598996) (w 0x8c4440880a90e3 0x22061be84b89017 0x1e3a4adc19704cd 0xb3c281850110e2)) (q (w 0x257e3c983bc92bb 0x9524b0c1131095 0x3bc1de496382f6 0x259e3cb85e092cb) (w 0x93c12482350065 0xfe4160853092d3 0x25ae25185028a63 0x13424b6c4cb0e39))) (q (q (w 0x14122f2c9650bca 0x64c126496f89aa 0x9d40c6824e92e3 0x25d62f084d092e7) (w 0x25de2f485c5085d 0xe943d2497989a2 0x25ee46683368f4b 0x25f625084150a05)) (q (w 0x25fe17682ef066d 0x13424c0c2ef0a85 0x2336033897f119a 0x25fe25084270a05) (w 0xf1a2f1c5e309a1 0x1f521b7c3c506de 0x141c38b47d582ce 0x26161ac83b29307))))) (q (q (q (q (w 0xb8a4c3c3250f21 0x87417349239246 0x228e16588a29313 0xf0a4c5c16b0875) (w 0x13c1e2498d874a 0xc9c1e4498f8786 0xe944c74991821e 0x265608783ca9327)) (q (w 0x14024cbc04d078d 0x1ed2495c4fd1256 0xc0441b499987f2 0x267619383ca9337) (w 0x1e044cfc7b70d1d 0x241e24289069343 0x1f4a4d1c2070971 0xdb428149a58752))) (q (q (w 0xe9442249a786d6 0x26ae13b84d29353 0x124a4d6c4650e31 0xeac4c749af83ea) (w 0x26ce2e5844c9363 0x1e0a4dac2c109e5 0x66c29a49b787f2 0xe6404780ae8a6b)) (q (w 0x1354157885c811f 0x1f363e682e29373 0x10ba46dc50911b5 0xfc08f49bb87de) (w 0x17842e58980937b 0x115c26886b90e1e 0x26b438e86eb08d2 0x1c3e14e88ce8dd7)))) (q (q (q (w 0x13f2375c6eb0e31 0xdac19d498186e2 0x27061fd842e937f 0x12e24e1c32d0785) (w 0xeac1e249a7934e 0x271e08287d8938b 0x9b4139896d0da5 0x272614e82e292db)) (q (w 0x214a4d2c0c91349 0x24cc12448538202 0x1c84369823101ae 0x1c4c34684c90996) (w 0x1a364d6871d0dd6 0x1b4c06a823110dd 0x3dc17586eb0996 0x1c74375868d0202))) (q (q (w 0x1a36375896d135a 0x92a369c50709a5 0x9a2499c18d018e 0x9ac124496d85ae) (w 0x9ac0c687ea935b 0x1a3446686289397 0x1ee03d833a919b 0x1ffc3d1c2d10f45)) (q (w 0x89c11181e10f1e 0xf141958930939b 0x5c31549318792 0x273e31b800d0026) (w 0x27461d480cf0a5d 0xe2e1c583950025 0x95a1cac2cf1025 0xfa432a49d381de)))))))) (q (q (q (q (q (q (q (w 0x24824ebc0c313ab 0x2502490c767001a 0x124422249418756 0x276e1fc83ba93b3) (w 0x20e24eec4650d49 0x34c43749df8f4e 0x8c408080f70b56 0x278e13784d293c3)) (q (w 0x279603383110f19 0x1a9243fc17b10fd 0x5ec1b349e788ce 0x11a4352436782f2) (w 0x279c34883670cfe 0x1c221b3c5eb0ad6 0x44c3df470981b6 0x277426486a88f7f))) (q (q (w 0x197407e82de93cf 0x17ac2c982e3058e 0x35c124829309a2 0x8c434f817709de) (w 0x187c13689dd0d52 0x4040c7887c93d3 0x92412380c70b56 0x8c434f81770e2a)) (q (w 0x278443e424784da 0x27a43588247055a 0x1a7c0bb861f04da 0x13420bbc9e70d5a) (w 0x2774354817706ce 0x91e07485bc82ef 0xd9e13582310e11 0x16ae1cf816f0159)))) (q (q (q (w 0x47a2dec3f909e1 0x15f43ed406180c2 0x16042e7844a8afb 0x187e262824a8b9f) (w 0x1f6c34fc79712e9 0x27a624f881293c3 0x8742ed853d00d1 0xc5c0dd8859093a)) (q (w 0x5ec43f844b089a 0x72c0bc80030002 0x17842e585eb0ad6 0x21fc23986908003) (w 0x433f85e10b96 0x197444a869501de 0x96415a86b1057e 0x5dc34385eb0a6e))) (q (q (w 0x277435484d102f6 0x13444b389628003 0x277435480010007 0xa000c1770d0e) (w 0x434d89e9056a 0x1a1c4ee86a90d62 0x5ec3ed400182ee 0x5dc34380010d3e)) (q (w 0x635289dd0d52 0x142435489e10d61 0x1a1c0bd86a50a26 0x140a000c00102ee) (w 0x15fc279400387de 0x141425e83ca80d3 0x5e61c3843282ef 0x1ab20bdc3a911dd))))) (q (q (q (q (w 0x1aa2000c00113ce 0xc2c14741cb8996 0x3bc29889da851f 0x8861108840862f) (w 0x10ba24ec2c705c5 0x27740e5453187f2 0x10ea000c0010d06 0x204a0e5c16f073e)) (q (w 0x1a34314443b8946 0x15fe137880a8a7b 0x1c32314c50913d1 0x14244dc465d84d6) (w 0x1a0e13a89328cff 0x254a343c4d50d75 0xcfc1d0468d801e 0x8d434143a18746))) (q (q (w 0x1a0e05b88468747 0x1a4600080c1113d 0x1a560ce80550375 0x96234dc50b0fc9) (w 0x38c1de469f8336 0x7fc22546a58622 0x1aa618884488897 0x171a356c4d5098d)) (q (w 0xef2358c10301f2 0xeac1e546bb8622 0x202e0f181868e1b 0x1daa423c0d31299) (w 0xfec3a448598992 0xfe433e487f8802 0x1d5233ec87f0cda 0x13243a3487f8992)))) (q (q (q (w 0x115423e8842912b 0x227e11889ac9087 0xf2236ac0cf0da9 0x96a477c04d00a2) (w 0x1ea165c2cb01e2 0x167c18d407b8606 0x167e074811c8637 0x148a28fc0010a3d)) (q (w 0x429645238002 0x149600085248a5b 0x15c2295c0010a55 0x42b945718002) (w 0x15be000856e8ae7 0x3ca0e6c0010399 0x43de40f38002 0x239e00088e68f7b))) (q (q (w 0x2302002c0010009 0x438d48c18002 0x1c6e16388288003 0x20a639b83870c2d) (w 0x1c6c47ac8f50bf9 0x4c324471b858e 0x24ce3a78017001a 0x239a4a6c52d0679)) (q (w 0x254e17182e9056e 0xf124b1c3db139d 0xcea4b3c3ad0216 0x261401489ad86ae) (w 0xcb41e449b985fe 0x101418683b8939f 0x278613587fc93bb 0x279e1fb83f10b5d)))))) (q (q (q (q (q (w 0x27a6069826d10dd 0x13b24f5c7b70f01 0x1dba276c47b0902 0x13b627689ed8992) (w 0x25541248969014d 0xcac4ca40a781ae 0x27be26586e0932b 0x270a4f8c19b04a9)) (q (w 0x6f24f9c993074a 0x120449f49f58336 0xc6a23fc23108fe 0x8c44f7431b8a5a) (w 0x194e1f48652927f 0x115c3ad49f78ede 0x27ee184844493f3 0x2152441c88309a1))) (q (q (w 0x8b24fec23104da 0x27fe0ed81d508ae 0x27de14f829d13ed 0x1d9a4ffc45d13fd) (w 0x15ca114c6110452 0x1e0a14ac2950536 0x28062c486118f26 0x1f6a501c06711d9)) (q (w 0x28162f585370336 0xa64503c2a30f79 0x2cc01080f28533 0x6fc08e811f033a) (w 0x8603389f5037a 0x134a3e4c2150f91 0x11941164a0984e6 0x76c0ea81b71417)))) (q (q (q (w 0x17ac2c987c8941b 0x120427f47c989a2 0x1dac3e4c7c908fa 0x11b43b54a0d941a) (w 0x1f2650686c70f92 0x1d9a4fbc9f7119d 0x213a3e4c7c9096a 0x3a43c5484f85ae)) (q (w 0x76c0ea8a0a941b 0x8544414a0b88da 0x1dac3e487730582 0x11fc3704a0f9416) (w 0x1dac50786f90996 0xad4441447f9416 0x282c3b5821504c2 0xfe44c5874e9107))) (q (q (w 0x262e06e83bb07de 0xad4170829309d9 0x8ac10a898b04d2 0x71c11684b7096a) (w 0x91c33a81db03aa 0x17843c985eb0b26 0x220c136863709a2 0x282c3b5847f0e82)) (q (w 0x25120e3c7c90ee6 0x71c4f742e1856a 0x8b20e3ca0b0ed6 0x76c11780a10452) (w 0x1342050c46903aa 0x2843638229940a 0x27fc3ad81c70df2 0x1f243b98a0b0ed6))))) (q (q (q (q (w 0x281449f86f88143 0x27fc3ad86c709a2 0x1f243b98a0b0ed6 0x2863b384690142) (w 0x70e02281c30365 0x6cc0d8805112c1 0x71e02889968363 0x97c38489f70dc1)) (q (w 0xcb442483c70b0e 0x6c40e381c1036a 0x28410a834903b6 0x26ca0d8c3a513fe) (w 0x1d6c18880a1032e 0x6c43a0897513fe 0xc0419d41b18e62 0x8b4115839d0386))) (q (q (w 0x6c40d9805103aa 0x7144ff80a103b6 0x14419640a18142 0x284505876a8363) (w 0x6d63c986ba8143 0x16f42fd85b90f05 0x11943b341c187f2 0x7163d882e88387)) (q (w 0xba20e3c95f0a8d 0x1a743da41d591f6 0x8be1608928845b 0xba412fc7df037d) (w 0xe76025832c8693 0x216223fc0230009 0x125c27844b78386 0x8c460449787fa)))) (q (q (q (w 0x161e18588bc89db 0xee618884030771 0x3321c4c5b50711 0x3361d48239020e) (w 0x16d63b384670e61 0xaec17182970ca5 0x17ee1c184328b7b 0x100448788e70041)) (q (w 0x16f4217871308ea 0x164c2848773136e 0x15442f087930ad6 0x17a42e285fb0bd6) (w 0x1dac2da86c709a2 0x14543a786370386 0x27e43b384b70ede 0xf843b740218ece))) (q (q (w 0x23fc2f44475896e 0x11d43a784b789a2 0x11f401084b906fa 0x1dac3b380a108f6) (w 0x148c2bb40218386 0x11d610f805f00ae 0x8601084690ecd 0x1dac4f683e10e9d)) (q (w 0x1dac4bc85778386 0x3b429645b58386 0x104c3ec45bd81c6 0xec12c44138222) (w 0xad4171403b81de 0xb1415d85708c6f 0xb601681308ca7 0x1a762f485c50a61))))))) (q (q (q (q (q (q (w 0x15dc3b986c789a2 0x12e2370c1c30ed6 0x1d9c28486f98ff2 0x1b84050847b08fa) (w 0x1dac26885e90b8a 0x1dac4f685770386 0xad400140a18386 0x70e1be833a8007)) (q (w 0xfbc23e84810a09 0x284419447b8b6a 0x1dca23ec5b507de 0x19d416d840108f6) (w 0x16d42bb81df03b6 0x1d0423e80ff020a 0x1c5a010c0210142 0xc641de40a18a16))) (q (q (w 0x140a0edc5bd0a5a 0xb5c31441df8a22 0x6ec40581bc8633 0x1ce03985be88f7) (w 0x11f637d881d0ced 0x1bfa240c01d1189 0x15ba285c63d04da 0xb8a296c2b90586)) (q (w 0x8040494577852e 0x6040bf82608127 0x16d608085be8403 0x20040be887d01ee) (w 0x142c11887eb10de 0x1b9c31e86ff0efe 0x840f046758042 0x1b8601087f083c3)))) (q (q (q (w 0xb3a384c0210ffd 0x843f442cf8042 0x1cc601088908e27 0x21ca16fc02105bd) (w 0x8443e47418042 0x1bb601086ec8e9f 0x4a006c0210019 0x8400b40138042)) (q (w 0x1d6e01088f2802f 0x24223b3c02111b5 0x84470476b8042 0x1dce010895c8edf) (w 0x27321cac0210729 0x841c547b18042 0xe2e07a85be8043 0x1a223dac95b0375))) (q (q (w 0x5c2df47c9801a 0x5c00987c88fd3 0x1fc606e812a8f93 0x1fe600680170b61) (w 0x7823ffc2d912d5 0x4c3f4483385b2 0x5f412547e9801a 0x59c2ff48598302)) (q (w 0x5b430045ff82c6 0x24f22ffc5ff0c82 0x6344f04873859e 0xb4c16681e090fb) (w 0x10c402981c2859b 0x4c00c41c3823e 0x180a169c00d002e 0x1c4040807d0746))))) (q (q (q (q (w 0x16d62da86fe9107 0x19223fcc0130ff1 0x782448c107021a 0x4aa293c2cd0a4e) (w 0x17d2462c0fd02d2 0x1d3a46dc10d020e 0x1e3c3d148e18d16 0x14cc4b247a383c2)) (q (w 0x23ce077811a8a67 0x190a47fc4170c85 0x10640ef4909883e 0x1f403885be83bf) (w 0x8cc0c481e09253 0x141249ec249049e 0x169419c44ad895a 0x6d60da8546927f))) (q (q (w 0x102e20584150c85 0x1de2484c4271211 0x17624a2c7511292 0x3ec1c5494981ea) (w 0x214642882f28717 0x256e083810d0b7d 0x14b24aec3910c85 0x23ec171452d8a4a)) (q (w 0x259624787b291f7 0x46a4b5c3870671 0xdd438b497581d2 0x1cc24c5c4d509fe) (w 0x1c5c16c871312ca 0x259607486788e63 0x16ca12cc5cf04b1 0x173e00b800d0026)))) (q (q (q (w 0x21024cbc2d103c1 0x242445748418446 0x20ce16888329213 0x57a29ac3110a69) (w 0x12bc40949b3859a 0x26de02a811c895f 0x752257c98b095d 0x1640de41d580ce)) (q (w 0x1c3620d870c80b3 0x1d9a4e6c23113d1 0xbbc18d49e1884a 0x1c2638487a28637) (w 0x1b823d1c9171279 0x216416f46e190b2 0x67e0cf844a927b 0x251a168c2d10ed5))) (q (q (w 0x5fc389444b82d2 0x251e031811e8ed7 0x23fa4f4c4bf04d1 0x21a4293440d881a) (w 0x24342264527859a 0xd6c3d9486984aa 0x24360cd875c91ff 0xb6621382d90959)) (q (w 0x8c44e6880111c1 0x1e8a256c6ab04da 0x4342e347a38e26 0x1e863d0811a91c3) (w 0xea441749ed81c6 0x15442e48530905f 0x1dd24f7c067023e 0xf843a949f788ae)))))) (q (q (q (q (q (w 0x27fe22c89f693f3 0x28161ed83e50ff1 0x1b8a505c3e90c8d 0x270222fc4cb08be) (w 0x1b5a1eac97507aa 0xc6422f86e913de 0x132c37183d50cc6 0xf5603389bc8633)) (q (w 0x256418c84cb0da1 0x2724374431993fe 0x1ba222fc2b505ae 0xbbc3f649598996) (w 0x25d626586e285df 0x18924e4c1ab03c1 0xc664ff83190996 0x145628a85090ead))) (q (q (w 0x1b6a4f7c4cb13fd 0xc6618c89ef07c2 0x105e20b809b02bd 0x27be24683050889) (w 0x2402507c4cb0db5 0x117418c490187b6 0x284610381e08633 0xb4a49fc93f0a99)) (q (w 0xb4e1f483db07ca 0xfa432785310cb5 0x28561f287c89427 0x15c20a6c14d0149) (w 0x23ca50bc2970542 0xba201fc319007e 0x78e14d823d03c6 0xad43be86290ee9)))) (q (q (q (w 0x151c3cb89d31216 0xc6422c80ef0236 0x262c480403f807e 0xa6e4cc863e847b) (w 0xfc31284cb0c75 0x8740df403f88b2 0x4c00b82f08633 0x18a61848305069a)) (q (w 0xfc06184cb0f09 0x15c189878a807f 0x26de07689b691e7 0x276a479c0ed11e5) (w 0x23f42f049d381de 0x2866253862891fb 0x196a40ac0ef1029 0x246c08e4a1b87d2))) (q (q (w 0xfe22c803e9237 0x17d250ac3db1429 0x15cc4714a1d8996 0x287e06485d891c7) (w 0x1e82216c8810859 0x220607787a18186 0x111209fc13f0521 0x1e5c3474291926e)) (q (w 0x18540318734926f 0x288e1d384c69443 0xdac24581eb0971 0x73c0e982da86d7) (w 0x24fe49f811e8917 0x95a401c8030671 0xdd425c4a25856a 0xe541b587e4944f))))) (q (q (q (q (w 0x19c2cf436b8942 0x1ede3db89f08b3f 0x18323ffc4270ffd 0x85410e84b90726) (w 0x28a61f289328c1b 0x66c2994a2b87b6 0x66c1888532945b 0x6b419484548a67)) (q (w 0xd3417a41ad8956 0x101e2038a0c8653 0x265e4bf87ff132d 0x9a506c59b11cd) (w 0x254a517c1cf0446 0x85c1734953942e 0x254e4a982bd1463 0x15da18cc0650631))) (q (q (w 0x1ffc16845778576 0x2702168c4d512fe 0x28c2519c9370b82 0x7cc0134a31858a) (w 0x171421640278156 0x134446785e9042a 0x85415a89a6885b 0x1f2425088cf0f9a)) (q (w 0x269e14984850dd2 0x128c3e680030859 0x1214450834d0e26 0x1acc38940038526) (w 0x1be2216c4a50942 0x233c2f482150b8a 0xc21686f989a2 0xf941ed8485134e)))) (q (q (q (w 0x1ce2001c4cb0526 0xfc43de838308ce 0xa5c2e2842f0866 0x134437c85e90542) (w 0x7e425287250ee2 0xa441af818f03c2 0x1acc32d88a10dd2 0x241c3d984bb097e)) (q (w 0xfa4242800310ba 0x1b1c26583e507b6 0xb444d0866e8007 0x1a641b586f30526) (w 0x12143d98a2b141e 0x88c0f0442d8006 0x129430688ce8d67 0xa4c5158a0f0e26))) (q (q (w 0xc3608699090a 0x1bcc44882688d8f 0x65c17382b50582 0x183441c81b90cde) (w 0x12942c9856b0f4e 0x13440f085eb0bc2 0xa440c28193031e 0x12fc51584cb0db6)) (q (w 0x1b1c42e89070976 0x1a64360842d0eae 0x962001c4850006 0x1cc44ba41b98336) (w 0x2704217867707de 0x1a9c26885e90b8a 0x171400185310ef2 0xb7a12cc4d10bd2))))))))) (q (q (q (q (q (q (q (q (w 0xa4606b826d01fa 0xe12c80030ea1 0x966284869d0d9d 0x30408f801b028d) (w 0x49a00dc5590aa2 0x1742de414780da 0x17602e872685bf 0x28ba216c47d0dc5)) (q (w 0x86417444a58132 0xfe430844bb8542 0x13c4101849a8a63 0x1540ed831a8407) (w 0xef408d811d017e 0x1742f087930b7a 0x15619e85eb0aa2 0x286a0edc51f0b2d))) (q (q (w 0x17144e0431b87f2 0x13c6268849b8bd2 0x1bec22f80fd02bd 0x26c0b3895308fa) (w 0x19dc49086130b36 0x14f428486c90eca 0x85c50b445f822e 0x57c15a87cd05ce)) (q (w 0x59c4a9870101fa 0x228430c859b0136 0x117c415867d0ee2 0xdfc1f783f907e2) (w 0xf94219842f070e 0xed42fd84f107b6 0x17ac2c9842b0006 0x14f426885e90b8a)))) (q (q (q (w 0xfc4217447d822e 0x1ce4284873289e3 0xc23e897907f2 0x1c3c216447d8856) (w 0x117c2cd821d12a6 0x1d9436481170a7a 0xa3c3ea442d8a12 0x59c04d802f0676)) (q (w 0x10b41c286130106 0xf94219892106fa 0x10ac00185090cee 0x17843c985eb0b26) (w 0xf6c2f485c509e2 0xfdc1fc83ef0602 0x134423e897707f6 0xbc233851a805f))) (q (q (w 0x10ac00184cf08fa 0xa3e28489d4805f 0x10b6017842b0006 0xbc216831b12f1) (w 0xfe41478a1a805f 0xcf42de811c851f 0xc6e2fd806700ba 0x1ce4392863f0ee2)) (q (w 0x17ac2a8850904b2 0xfe42f485c509e2 0xc6c31c425987ee 0x1ccc38c86c90eca) (w 0x13c42f5855104b2 0x9661fb85e90b8a 0x15218dc4d108ce 0x15626887650e32))))) (q (q (q (q (w 0xedc08e80530675 0x18e418085510616 0x58411b896c876f 0x257c22780dd032e) (w 0x1bec16b881f092a 0x248404d83b7145a 0x17842e585eb07b6 0xfec33b83ef028a)) (q (w 0xd3c267851b09aa 0x10cc1c2861306fa 0xcc4364863900aa 0x17a42e284f107ee) (w 0x25e426882590636 0x1562158003005e 0xc6c02a845b0eb9 0x10ac001897904b2))) (q (q (w 0x25e2017c4d1005e 0x10ac001802f051e 0x15603b85b2805f 0x287a11bc01305e9) (w 0x59c110425981aa 0x1eec13a87a28443 0xba147c6a70dc6 0x7c17e431b88d2)) (q (w 0x88200fc339066a 0x1b8c14786131106 0x19dc25b837d070e 0xfec01784cb08d2) (w 0x11cc335422192f2 0x1a4c3b386d6869f 0x24821a7c34f08e6 0xa3c1ed83e505b2)))) (q (q (q (w 0xbc1a7867709aa 0x8844bc83fb07de 0x11cc3bc428f8996 0xfe4017828f0e72) (w 0xefa110c22112f2 0x17ec4f384310666 0x10bc48a89e6851f 0x148c29d828f00d6)) (q (w 0x1ae00e80bf0a4a 0x14241f282d112c5 0x187431286390c42 0x88426885e1126e) (w 0x11a43b2428f8996 0x1e4c01781b700d6 0x4742f485c50bc2 0xb4626885eb0aa2))) (q (q (w 0x198c33b867f0c81 0x14244bf82d2869f 0x223415a834f13aa 0x24dc37582d1000a) (w 0x178429b803b003a 0x17ac2a8811b023a 0x132c14780ef09a2 0x1e9c14d800584a2)) (q (w 0x7611084d10bc2 0x1dc401d806b1425 0x3bc08d89d3023a 0x15443c985c5003a) (w 0x17ac2f085e90a6e 0x944375800509a2 0x1601781b70856 0x9ac15688730e25)))))) (q (q (q (q (q (w 0xc6c31c401d8462 0x1424371403b8442 0x1b443748663115e 0xfe41f780050996) (w 0x99a035c97907f6 0x1f3415a87cb0ed6 0x88643e826b0526 0xa3e002831b0df5)) (q (w 0x743e682b50401 0x1bb200ec26b0526 0x245c05e81890ff6 0x8c400e889f0ffa) (w 0x17ac2a8828f04d6 0xec017806b09a2 0x88408388e0803b 0x7433e870106ce))) (q (q (w 0xbc1da897907f2 0x4a002c06b000a 0x24dc2f0401d87b6 0x5c00982f6805f) (w 0x1ecc1f283db06d6 0x145201dc4850a12 0xc36086f30452 0x1612035c0050e96)) (q (w 0xf8403542018622 0x8860028a0e80d7 0xc28486990521 0x1744a6428f800a) (w 0x1e0c35d840301da 0xcdc1a88a1313ba 0x18c403386a5117a 0x169c2e2866f051e)))) (q (q (q (w 0x17a42a8879313be 0x134418885eb0bc2 0x1b043a6870b0e56 0x1400185150a12) (w 0x143a584670442 0x1672001c3e100d6 0x47417e806b8b7a 0x1a4450b422180ba)) (q (w 0xc0028750851f 0xa6e3dc863e8007 0x6a4168c10d04d1 0xe1f0800285a7) (w 0xbde1c683970019 0x1d4218dc023066d 0xe002800308d2 0xa1a7c5cd0d51))) (q (q (w 0x205c295400387c2 0x6bc16843678d22 0xc22b875085a3 0x64c4fd4003800a) (w 0xe1f08002800b 0xe5e10f81cd0ae9 0x25221dbc2bb0f79 0x964098812b00ee)) (q (w 0x1f6212cc167025e 0x13243b643bf8822 0x117e06d886e885b 0x1d0440284411225) (w 0x3400b85ac88e7 0x11943b2447d8026 0x145421687688a2b 0x108420d800c8a37))))) (q (q (q (q (w 0x1d941f2875b0076 0x1b7c1d282310d5a 0x14543b486a10996 0x1cfc3b8851b0dee) (w 0x1f1443785ac8077 0x26344c9823104de 0x1da44b384cd0dbe 0x1a841f0876d085a)) (q (w 0x11f2216c6f70e7e 0x10b4207840907be 0x22c4339442d8e7e 0x17da23ec3ef0802) (w 0x10b43a6847d08f2 0xee37b873f0076 0x169c08e89190671 0x10b62f585e90aa2))) (q (q (w 0x11f60c08183098d 0x1a5a28ac05104d1 0xdc425c451b8006 0x14ee20789048a47) (w 0x10f422a817f1391 0x44c08582f082ff 0x86415183488ab3 0x161616089228693)) (q (w 0xfb2050c4110141 0x180a1e7c3b3079e 0x20c03f860101ea 0x182407a80548107) (w 0x4ac4aa80830cd6 0x42c05d40558262 0x952041c3ad0472 0x108c0ae40bb83f6)))) (q (q (q (w 0xf6c16e8143069a 0x75c0e882b30f4a 0x3fc1ac82f103ba 0x75e26485be83a3) (w 0x1f320e8c1d1055e 0x87446741dd857e 0xa4c0e881670c06 0x177c14981dd0cd2)) (q (w 0x1c6a0e8c5ed0b62 0xa7c38d4255853a 0x17361c387e28b7b 0x47c06e80bd0dc1) (w 0x6d408d45ed823a 0xc36c41b58186 0xb0403489f08bef 0x13541d2847c80d3))) (q (q (w 0x1a9c23286aa8c07 0x12be28384ae8c13 0x183600184c90d5d 0x5f40c0827510a9) (w 0x183630686088c33 0x4144e38951078d 0x9b40e84663874a 0x21544308619049a)) (q (w 0xe94265868501ae 0x542ef817d0302 0x11120e8c0110016 0x142442e4619891a) (w 0x1214222467389aa 0x5da0c1c18302fa 0x5de0af837306f2 0x1884304860d03a1))))))) (q (q (q (q (q (q (w 0x68418a844e83a3 0x18261b4832c8343 0x1836281896f0a39 0x177a310c90f0ca5) (w 0x13242fa467d8c06 0x1a1448f824c8d3b 0x604149829f054a 0x149a0bec17d0022)) (q (w 0xc0eb429f8222 0x1a86438817e83af 0x263a0f4c1e903dd 0x10244c741ef881e) (w 0x131c1eb80168d53 0x26ba356c43d064a 0x64c00288ab08ae 0x111235dc43d1396))) (q (q (w 0xa32273c24109ce 0x288a146c9d10752 0x132431e46c789b6 0x3541d946d98006) (w 0x3dc08085de8dbf 0x1c403e85de8dc3 0x1c2e22183b28df3 0x19c48d470f849e)) (q (w 0x1cc61d2870a8e4f 0x1d0612484c50e1d 0x1d9e3be84650ef1 0x20d23b5c41d1389) (w 0x21ea3b8c3871062 0x1eb2015c0d50056 0x22823c1c3f706fe 0xe941ef83d90a76)))) (q (q (q (w 0x1eee26887668f47 0x70e0e188d30235 0x266c3b384cb0535 0x171c19181c28537) (w 0x1d5c26586e9019e 0x15442e2829b0f46 0x1d9c3dd85eb0bd2 0x266c01880bd0602)) (q (w 0x1ce41ea87668063 0x2f40c686cf0062 0xc63b3863f12b2 0x1d9c01884cb0f71) (w 0x13243bf40318e62 0xa6e03389028387 0x15c02f80b10a49 0xc8e033842c8163))) (q (q (w 0x1ba61f383dd0019 0x249a398c3251089 0x1a444a947a38752 0x1eee34888e68f73) (w 0xc43a480030385 0xd4417e40318ece 0x1d9e20489c48387 0x1e003845b065d)) (q (w 0xb61d984390059 0xbc405c870b10a9 0x218421c812b12aa 0xbd421c89548173) (w 0xb205cc0b90752 0xb605c802b0c3e 0x3205cc0f9078d 0xf0c1ed876f063a))))) (q (q (q (q (w 0x23b221cc3a507ca 0x1194371476f80ca 0x27e108809e8f97 0x84620783df0f91) (w 0x1a2608180f90d11 0x16223eac32f1359 0x20244a347fb91f2 0xc2c4014805870e)) (q (w 0xe943ec83c301ba 0x1c9c38887e29013 0x1f72388c80907de 0x132437347278336) (w 0x1c36185870c9013 0x20222fbc5f71011 0x115c3714809942a 0x25044d8832c902f))) (q (q (w 0x156434f86d0903f 0xc2c1e4868501ba 0x17a429b85a7066e 0x19c17c84d10bd6) (w 0x1a161b788088ab3 0x27a34fc1110795 0x15c292409f86f2 0xe9436f405780be)) (q (w 0x1b921bcc6890612 0x165400f46898f96 0xd1c20489f2803f 0x1b4603f894e8b2b) (w 0x1b7e25084211159 0xa7a101c20309e9 0x11a4371429f82ca 0x1b8e200842e89eb)))) (q (q (q (w 0x202611c810b04c9 0x1ef2415c309106d 0xf94373483187ea 0xe9434248458992) (w 0xe1c25b437986f2 0xde61bc86888d0b 0x264c3ec80b705e5 0x10042a240b7931a)) (q (w 0x1f2c4bc86e48a8b 0x84436d468987de 0x1ad2108c3cd0d12 0x1b7436b855909ea) (w 0x189440b83010612 0x8443e586e506f2 0x1b92108c3a50766 0x232a27ac7cb108a))) (q (q (w 0x1b9405e86251166 0x8461bc82110f96 0x13442f485c51376 0x1f221bcc7cb0dca) (w 0x1b6c1088409081e 0x1f32108c4f506f2 0x79417343798582 0x13d647e84d083cb)) (q (w 0x24aa2acc911085d 0xb0c503462589b6 0x1a2646182e705d2 0x26221ffc37f07fd) (w 0x83c25846b58582 0xa140f58a108db7 0xafc33a46dd8392 0x35c11d8117058e)))))) (q (q (q (q (q (w 0x1a3c41c86748f93 0x19d62c487970f4e 0x14b2347c0030eed 0x47410c80df01ca) (w 0x17ac2c9855105d2 0x9a206fc4d10f9a 0x115c353420f841e 0x205e0c985d88a5b)) (q (w 0x2116033897b09a1 0x124424682cf09bd 0x1862145c3430516 0xc1e0c9800d060e) (w 0x9a4027810705e5 0x8c40c9818f059a 0x12462648776891b 0x115c22c87750006))) (q (q (w 0x1b3230cc4570e86 0x21be001885d8992 0x141e8835b0019 0xf9c246814087a3) (w 0xf5c182828b088a 0x274414682690d5a 0x131c1e882f30216 0x18641958325074a)) (q (w 0x1a9c118843d08a6 0xa2e424814188ae 0x934272835b135d 0x1b6a195c193000a) (w 0x1154134837509f6 0xdd608981af0796 0x1762195c0db0655 0x131c1ba832b0516)))) (q (q (q (w 0x115c118843d074a 0xab4126428b8282 0x6ac107432b831e 0x1a9c11881e102fe) (w 0x1dd20d5c14108ae 0x20d4309420f8922 0xcac10743758d92 0x115c118828d0356)) (q (w 0x83e21e80cf08b2 0x1dd2146c59306e9 0xa3614685eb09a2 0x7821bac6d90c5d) (w 0x20041e8c2890d42 0x115c35382310f86 0x10f441680cf0282 0x135c4f7801687af))) (q (q (w 0x78442184ab125e 0x50412e84550d4e 0x20b41448457041e 0x114e1eb8241087a) (w 0x2a4052843702e1 0x114c15581eb03e6 0x115404f8009010a 0x50421e83d704ba)) (q (w 0x3dc083828d001e 0x115c22c845d041e 0x1c2c126400988b6 0xea41188009013f) (w 0xa4c04f4009819e 0x33c1d482310012 0x83e26e88428013 0x97626f83470961))))) (q (q (q (q (w 0x115412e84db1431 0x139c00282f1035e 0x63c12682ab03ea 0x8c421e81cf03a6) (w 0x240a084570d4e 0x8c449784c684bb 0xa2404f428d887a 0x115c353820f051a)) (q (w 0x10f411884c70282 0xa2440b824c841f 0x83c22881af02fe 0x240a0845704ba) (w 0x83e21e8231098e 0x78425583e511d5 0x1364195800302fe 0x115c353820f09ae))) (q (q (w 0x8c4263828b0282 0x922107c9ff087a 0x131c107880107a2 0x115c3538231087a) (w 0xf9c4d7420f8282 0x27bc11b425d8566 0x904222825d060e 0x8de1d386290d4e)) (q (w 0x13243a382470c79 0x27fc1f2867704bb 0xc417a810d0026 0x9b411b824d0326) (w 0x78425488710956 0x8c421e817f0356 0xa2c0a084570d4e 0x5fe10783a70012)))) (q (q (q (w 0x19b400184c90cf5 0x1b242cf8732846f 0xd6c22242898e86 0x17ac2a88288851b) (w 0x117422d837509a2 0xa2c11b828b08ae 0x10f4146428993fe 0xb4417a8193060a)) (q (w 0x1a9c10780090462 0x63c4ec430788ae 0xb44080828886eb 0x115425882cf04d2) (w 0x115c3538231035e 0x5fc0ec833f0282 0xf4621e830506ea 0x273414482cd060d))) (q (q (w 0x1a9c10783d105ea 0xc141ba800908ae 0x90c09f420f887a 0x1374167826105a2) (w 0x1a9c11881d90962 0x97431f413f835e 0x1df2121c8cb0c3a 0x1d1431d8679048e)) (q (w 0x21c412289ef0486 0x6ac0f080dd021a 0x6bc22a813f1086 0x36c06b80d90682) (w 0x1164118820f017a 0xa2c0a084570d4e 0xdd41a1833f0012 0x1b6a086c43d060a)))))))) (q (q (q (q (q (q (q (w 0x1de209fc0130d8e 0x13442f087a709e6 0x4fc25387750357 0x43422b8231056a) (w 0x10f40d78455092a 0x8da09fc4590282 0x1dd43bc81ab058e 0x10f422a8457092a)) (q (w 0xb4422c828b0282 0x4fe11881af027e 0x4fc25386c70025 0x4340a081af08aa) (w 0x5fa09fc43d0462 0x1aec126848f0552 0x36c4e68193000a 0x10f4086813f0bb2))) (q (q (w 0x2422c84570462 0x2004376893c8013 0x13343bd410d8462 0x50628789e2827f) (w 0x9a4133823104fd 0x32406a834482ff 0x6be10e85828357 0x1492107c81d0521)) (q (w 0x51a11bc05d136e 0x5f43e6414781f6 0x90e23386a682fb 0x2c00a80030cf9) (w 0x5f435742458022 0x190a0bec2b5048a 0x1a9a122c3d907be 0x41437041838306)))) (q (q (q (w 0x9760b58416848f 0x1aa213fc50911b1 0xeb405c42898756 0xa2e284836a8173) (w 0x5da148c50708e5 0x11e44714177884e 0xb460b285268553 0x432183c30d0f05)) (q (w 0xb2405d410d90b2 0x37e03380de8177 0x221a110c2ed0441 0xa8c10d42c9859e) (w 0x5f60be82ce8437 0xd0e37780090dad 0x1f3a1b5c1cf10d9 0xa0c12b43d18a22))) (q (q (w 0x1a4c06b802c8507 0x1b5c4d586d704ee 0xf5e208898e805b 0x70e19c81c3066d) (w 0x25fc1ef83d30fd1 0x10640b4851102ba 0xf4e4d587ca8673 0x1dda0edc1db0385)) (q (w 0x1b54494441788ca 0x10de0b48130884f 0x4c2228c1930dcd 0xa4c41a861702ce) (w 0x164c3668451049e 0x34e069823b0bd6 0x216c30b82931069 0x164c36680d300ee))))) (q (q (q (q (w 0x1fc03940d38bd6 0x8ec28683d280e7 0x136c20f850080ff 0x3de07b85b4883f) (w 0x782228c4690eed 0x1f0c400828706d6 0xa1e1d482350a5e 0x1bfa229c1510715)) (q (w 0x1a8c3bf40f781ee 0xa4c0ee867a88ab 0x4ac053838b01ee 0x12da053c4170ef6) (w 0x16fc036845d9052 0x1f32239c6af050e 0xa4c09a867b0f92 0x16fc1d487c10a5e))) (q (q (w 0x1176239845d00da 0x11ce03b806d0b7d 0x123608180f90b7d 0x16243c082930e81) (w 0x123e15f825b0f2e 0x1dec017c02f09a1 0x66c3b084590957 0xe2c33d80dd091e)) (q (w 0x12343a384510d9a 0x9dc255448f81ee 0x19ec2468747091e 0x932247c0f70716) (w 0x11cc11a87a30886 0xa4c30b816f0252 0xafc33a87811312 0x45c285823b0d9a)))) (q (q (q (w 0x129416e825c8887 0x14bc1ef87e90272 0x11cc1e883d90752 0x5a4094826d073e) (w 0xb0419c877e8273 0xf8c09c42dd856a 0x16344c4413981ae 0x4e430b83398bc6)) (q (w 0x1b3408b850b05ba 0xb7613b877b04ea 0xb043bf849f03bd 0x27d43b08989056a) (w 0x45c2858065043a 0x17ac2b585930d9a 0x9dc3bd873709a2 0x242c3bf41df84ea))) (q (q (w 0x77c30b839f07a2 0x37426885eb0a6e 0x1dec08b850b05ba 0x12d42d541df84ee) (w 0x1ec3f483730896 0xe2c09281df07be 0x1ee1cf813907b2 0xf443bf82c10671)) (q (w 0x1ec30b81df0736 0x9d436681170a16 0x1ee3bb82770ef6 0x8aa09cc48f0885) (w 0x1e7c3eb41df840e 0x115428884150942 0x10fc25c42078cf6 0x1e7c24583b303be)))))) (q (q (q (q (q (w 0x105425081cb0a06 0x4e20efc3910a22 0x1fa406b868f040e 0x45c28583d907be) (w 0x19ec20b877b04ea 0x21a209cc75500f6 0x20ac24642078336 0x1d84103830b0792)) (q (w 0xe94398840f0457 0x19ec15f81390e8e 0x142c13a807b0d9a 0xf7c3f480d7022e) (w 0x1dda03dc75507b2 0x1fa406b825103be 0x4e60aa83d907be 0x2154347802b10d5))) (q (q (w 0x1d1c07b810103e2 0x1bfc4e3810d0462 0x105c3bd86af0272 0xf641ef87e9082a) (w 0x1d541f180d70d0e 0x114c095402b80f6 0x1d5406b8169086e 0xac33d410180f6)) (q (w 0x544053402b8202 0x1ec053c0d70262 0x1cc411586fe80f7 0x19d43a389c7074a) (w 0x10d430b82c71312 0xac3bf807b02de 0x35c11d81170d9a 0x1d541ec83df0fd2)))) (q (q (q (w 0x4c2015c1010cf6 0x1144015407b884e 0x35c13a807a8057 0xf1406e828280f7) (w 0xe0c1f783f50f7a 0xbe4219842f06ca 0x86410b8865074a 0x77401782e70e8e)) (q (w 0x142c390876d057e 0x17ac29b8593022e 0x13442f485c50b4e 0x1dec015807b0d9a) (w 0xe2a080c0a704ee 0x13144b841398612 0xe2c06b81390766 0x4e639b81010cf6))) (q (q (w 0xe9c0a9808b07d9 0x185c18483b3006a 0x4e41498241106a 0x10ac06b81250716) (w 0x1b3426885eb0b26 0x9dc3bd802b00f6 0x1cdc080867b014e 0x4ec09a88d680f7)) (q (w 0x10ca045c3a90a5e 0x4a404584731052 0x1714080867b00f6 0x35c39b84d10bd2) (w 0x9dc3bd802b0856 0x22c039407b814e 0xac21580d70252 0xdb43cf408b80f6))))) (q (q (q (q (w 0xbdc1ab851d0fd2 0x1dfc18583ef0676 0x1e4c4ed83bd0776 0x1d1c26883a70bc2) (w 0xe2c07f83030f56 0x10ac04580dd024a 0x29c13b877b0056 0x266c3a3408b80f6)) (q (w 0x1ec045867b005e 0x29c28582770ef6 0x1ca03dc0d7022e 0x1ce06b812d02f6) (w 0xe942e28821085d 0xbc26887470bd2 0x19ec01582770ef6 0xa4c3e18472805f))) (q (q (w 0x22e4c482e30c2e 0x29e3e1814f050d 0x1d1c1d2814f0e1d 0x29c2398173126e) (w 0x1abc15f808b0b12 0x19ec03d802b0856 0x35c017812d0d9a 0x1b54494812c805f)) (q (w 0x432045c0d704ea 0x22c01786ff0a16 0x3da017c0d7022e 0x22e01786ff139a) (w 0x29e43283090919 0xbc0538a330e8d 0xbe045867b0056 0x254c051853f0125)))) (q (q (q (w 0x17242c985411312 0x8743d684310626 0x1432045c065060e 0x1cdc414808b07f2) (w 0x22e30b86590eda 0x118c2fc87d5079d 0x10ac4d5808b0606 0x3740b381550056)) (q (w 0x1bfc1c5812101f6 0x1d1c22886cd01fa 0xbc0b180d701fe 0x34c268408b80f6) (w 0xe2c228808b0ef6 0x22e03d802f0246 0x114426880d308b9 0x1cc06b812d005e))) (q (q (w 0x1fa049c02b0116 0x1dec22c87610a6a 0xac03987370126 0x1ce22886cd0116) (w 0xe141c084f10f79 0x17144c482bd096e 0xa5c2f585e90b26 0x1dec46784d10542)) (q (w 0x1c843b6807304ee 0x1b3410e86590056 0x59c30b816308a2 0x1bfa039c07b005e) (w 0xbc3578073041e 0x1fe3b588d680e7 0x22c0398747074a 0x35c03d802f02c6))))))) (q (q (q (q (q (q (w 0x51a015c02b0856 0x8c4132402f82ce 0x1a4407088ca80e7 0x1742c989530a56) (w 0x1ee26885eb0aa2 0x15d44de805b043d 0x285c0e6852b0d22 0x164c29b87ef0176)) (q (w 0xa5c15080eb01c2 0x13441bc84f50bd6 0x1bac27a80eb00f6 0x19c214405b84a2) (w 0x46c16f811e80f7 0x24e11386b28117 0x1ad2051c2c70a89 0x29e4cc85fd0b26))) (q (q (w 0x1f8a069c2c105c5 0x16da07bc37f061a 0x234413410187e2 0x4d64f485048247) (w 0x4e63e585f70dc9 0x1a5209dc37f0861 0x84409c4147830e 0x7ec0ff844e8273)) (q (w 0x12540cb813482a7 0x73209ac449089a 0xd1c312416f857a 0x61e1b9839c82f7) (w 0x7364e682470f0d 0x4a0efc0cf1191 0x15620f7c28903de 0x13442f485c50bf6)))) (q (q (q (w 0x1544000881a83e3 0x13441ea85eb0182 0xc39441f183e2 0x7fe210889683f7) (w 0x542107c1031239 0x13343bb41218242 0x5ee20d817a82a3 0x228a108c4cd082d)) (q (w 0x25a441b421f8f3a 0x906211869e8457 0x56e0ae837702b5 0x11602880450675) (w 0x146089810b0bb1 0x1fa2123c31d1351 0x132439b42838992 0x6a404b8212850f))) (q (q (w 0x6a6015863c812f 0x1cea109c0030e79 0x19c38842898006 0x138c0f382e885bb) (w 0x15242a785f30b22 0x252409541e78546 0x24c408185d88547 0x8ae115813885bf)) (q (w 0xb7e16f80f91261 0xa8a17bc0ff114d 0x4be0b3812f108e 0x193206bc0d70271) (w 0x3bc49c42a387d2 0xc1e00683288607 0x27a189c2a50c99 0x27e27e879f097e))))) (q (q (q (q (w 0xc1a06cc0d90271 0x3ac1b343078026 0x164c31b4329942e 0xd9627b842e8673) (w 0xdb649683cd1241 0xdde1ed83e51241 0xf121bcc9811255 0x5ba1c0c3ad0212)) (q (w 0x24c1b1416f856e 0x1814403896a870b 0xe461f788808717 0x10843c883710fc9) (w 0xe7638a81388737 0xe121d6c4bd0765 0x59414f85b103a6 0x285a0e9c681019a))) (q (q (w 0x54e17182e702a6 0x7640e180b10285 0x285c0d981330036 0xad4162817f02c2) (w 0x166c2d7859702a6 0x1ae42fd88930a52 0xd1c26781170d8a 0x172c2f5859306be)) (q (w 0x17a42e285a70bc2 0x74c32286c309a2 0xc9c1b483730716 0x44434f830b064a) (w 0x108c26885e90b4e 0x11c304401b874a 0x61c0468823014a 0x15b42eb8202811b)))) (q (q (q (w 0x4ce20089768163 0x16c20a1c3e90d99 0xe944c289b90d06 0x54c02189ac82a7) (w 0x226c3fc884b05fe 0x843604161874a 0x1adc311833b043e 0x23c408180430cc2)) (q (w 0x26fc3fc40218e3e 0x842d881530052 0xe941e188370d06 0xec44cd40219096) (w 0xe941e183cd0042 0x25040b040218d9e 0xf8442e40218042 0x128c4d184fe8087))) (q (q (w 0x58623286c882a7 0x5e20bfc3f70275 0x106c40f41d38b8a 0x8d409c4327868e) (w 0xd1e18885b6846b 0x1db21b9c27310a5 0xc442f2438b8006 0x78e06181e28763)) (q (w 0x4e2155c2ab0271 0x9dc09c41898312 0x92e125813884ef 0x4e2124c2490271) (w 0x93409c426f84de 0x93e1278138849b 0x4e2063c0c70271 0x36c09c40cf819e)))))) (q (q (q (q (q (w 0x9d613a813881b7 0x4e20c5c18b0271 0x9b409c426b84d6 0x8c6118813884db) (w 0x4e2158c23b0561 0x8cc09c423f847e 0xa9e15381388467 0x4e20c6c18d0271)) (q (w 0x64c09c418f831e 0x9ee11d827a8327 0x4e20cac23b0329 0xab409c42af855e) (w 0xece3fe8138855b 0x4e21ddc8610271 0x200409c43bd90ca 0xf3e38981388787))) (q (q (w 0x4e21f8c74f0271 0x218c09c441590ea 0x32e0658138884f 0x4e2214c65d0271) (w 0x23a409c44358eb6 0x10fe4f08138886f 0x4e2221c8ab0271 0x15fc09c444b916e)) (q (w 0x113e4b98138889b 0x4e2228c67f0271 0x249409c445390aa 0x11763f5813888ab) (w 0x4e21d1c3a30271 0x1f1409c44638f62 0x12364e6813888e7 0x4e2247c93d0271)))) (q (q (q (w 0x21f409c44ab8e12 0x12b625681388963 0x4e201fc23b007d 0x17b409c4005800a) (w 0xa4614881388477 0x4e225ac9e30271 0x1e8c09c44bd8bba 0x13663e1813889af)) (q (w 0x4e2004c0090271 0x43409c41418282 0xdd61ba8138821b 0x4e2195c32b0271) (w 0x1cc09c445f88be 0xae015813880e7 0x4e226fc61f0271 0x27f409c41cd839a))) (q (q (w 0x6a60d4813889cb 0x4e2090c1210271 0x4bc09c41df83be 0x27e04f8138825f) (w 0x248209cc98b06ed 0x105a273c3dd07ce 0x8cc26344f187c2 0xa9c12644c789ba)) (q (w 0x172c2a142a78466 0xc1411f828c89bb 0xa361d2889a847f 0x77a27ac0bf13d9) (w 0x14ec49044f78992 0x13ee1ef83d9074a 0x11c412382830489 0xf841ec83df09f6))))) (q (q (q (q (w 0x136c20d84fc848f 0x1d1c20986fe8507 0x1d1a209c7550cf6 0xa74491447187d2) (w 0x11c6264847089b7 0x10bc1c183f50b35 0x144c1e943f58866 0x1d0c23287448867)) (q (w 0x13fe232874289f7 0xb8c51884bb076d 0x140626484fa876f 0x13ea285c235105d) (w 0xad40e6447188e2 0x13ec0ee87cd0de2 0x87403285e6839b 0x1f4c01787290c16))) (q (q (w 0x6140c984c50bbe 0x35c127824909b2 0x87412f44d989f6 0x59c029860b106a) (w 0xa4c06b812b025a 0x6140c987a909b2 0x1a1439d425f8cda 0xbc305812b02d2)) (q (w 0x1ca433687a90bbe 0x13ac44a402f89f6 0x1f4c11a802f000a 0x97c21384df0496) (w 0x19b406b84fb09b2 0x97e2758492805f 0x8fc002846903ea 0x7d60c684270496)))) (q (q (q (w 0x1be40fa87a90259 0xbc35f844f0746 0x7360e6802f81ae 0x250c1fa41f58526) (w 0x1cec314835f09a2 0x285c3a383e107b6 0x1c1c39f864d0626 0x1f4c39484fb0776)) (q (w 0x7e40e6847101ae 0x63c262823303c2 0xbc0fa824f0492 0x1d1a017c69701ae) (w 0x73614983130ce6 0x64422281f70069 0x119c2658774806b 0x97c126419188d6))) (q (q (w 0xd40c88193000a 0xcfc18f81ab05e6 0x119c19d84c1098a 0xc044d282430da2) (w 0xac2648774800b 0xc1c233846b07ca 0xd64d28005074e 0x13343a387ed0ea9)) (q (w 0xc417185890f26 0x5cc13482d7056a 0x7a4054860704f6 0x4a40968445032a) (w 0xf9c1f283df06b6 0xc2c23584c5075e 0x12c0278045000e 0xcec22d83a5065e)))))))))) (q (q (q (q (q (w 0xd7412186d10602 0xe9c0028307006a 0x1623784c1134a 0xaa003c35707d9) (w 0x1dd43a180030992 0xd5c2358307071a 0xe9c1d280050322 0xe3c44c4005934a)) (q (w 0x1426583ba806b 0x11ac3ba40058602 0xa22002c467000a 0xc0c378404587c2) (w 0xa2443f404b902a 0x13e02785148253 0xd20b9c3e30ea5 0xfa409f403580de))) (q (q (w 0x646233877480df 0x17620cac3e1027d 0x119c4cd8455019e 0x8dc05f808a8357) (w 0x6560ca87528117 0x25f20f4c26f0521 0x63c12641f58a22 0x118c04388dc83ef)) (q (w 0x50e2648142810f 0x7e636486df1409 0x1324366886f0d7e 0x198400d8a04846f) (w 0x134402d81330d6e 0x1b1411b86cf0d92 0x1324366886f0d7e 0x191402186c10d7a)))) (q (q (q (w 0xdbc502401b8286 0x3fc26486cd074a 0x1b0426881330cc2 0x1afc00d86230086) (w 0x7e4367401b90de 0x1b3443786bf0036 0xc74010401b8992 0x1b3443786bf140a)) (q (w 0x1b2a00dc01b0992 0xdda00dc01b02c2 0x3c426d40218736 0xb1c47a4043857e) (w 0x7943e640f19072 0x50e22c859481ff 0x8f20b0c65305c5 0x1b7413041e58a12))) (q (q (w 0x16bc1c4801e83f3 0x8de233862c803f 0x18ea0b0ca1702c1 0x12c400d423d8992) (w 0x10bc1ff8830847f 0x384075851e84bf 0xa4625482da84f7 0xb6e033883d0535)) (q (w 0x17ec02f80010ab1 0x153c2e2811f0236 0x24841f582b085e7 0x107c0e781d906da) (w 0x1164257898b1306 0xb1c3e641d98a0e 0xc0e26182488563 0x9220c6c18d0035))))) (q (q (q (q (w 0x8d41254307898a 0x40c2fa40c7818e 0xc1c1e3431381f2 0x11e081812d008e) (w 0x210423189570955 0xc76236801a860f 0x1fd2038c0710035 0x3e4346431f8336)) (q (w 0x1437740f988b2 0xd7624384b8865f 0xfc200ec3e50039 0x15ca1b6c10504da) (w 0xb8c17482bb0432 0x23aa10cca31052a 0x7e214ac3cd06b6 0xe7401483cf0346))) (q (q (w 0x62c13582310852 0x7e626481a88053 0xf0c0c282cd0f69 0x123a1adc23108ba) (w 0x9bc49a438d84da 0xf54233866a871f 0x206c01e80f28747 0x17405f84670cd6)) (q (w 0x15442e583e90c82 0x134433885eb0bc2 0xc33382510012 0xe8c1c786790036) (w 0x19dc1c786790036 0xf3c258403d8cf6 0xa4334810b082a 0x19b401e826b0f7e)))) (q (q (q (w 0x19dc1c786790006 0xa6118867b0cbe 0xa5201ec2b10e91 0x142421a87b31316) (w 0x11214ac51b02fa 0xa52022c7490146 0x1160018045086e 0xa560be85090875)) (q (w 0xf3c14a80030079 0x146c0228293055a 0xf5406080de807b 0xec2338739008b) (w 0x1c941498251076a 0x6c15882af0cb6 0x37e1498469007a 0x112c1e783c108f9))) (q (q (w 0x22d440982950142 0x1b7c26a817d0a12 0xf601e82ad01be 0xf5405e80310885) (w 0x237c0dd40a18e72 0x15442b58185023a 0x134405e85eb0886 0x119c395806707aa)) (q (w 0x6c26781170462 0xa56466870281bf 0x45c26881330141 0x19cc233801b099e) (w 0xa4234803d01be 0x28600186f0807b 0x37e20d84211241 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012062339038109700),(1,16979533911),(2,1646745),(3,1135030266031120540),(4,15503646772),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1376296),(14,16980230279),(15,54500498000311229117889759024435970064),(16,9445881522748598706386),(19,515044718533180521813973803150),(20,6752219967892031258649),(21,138548733771828),(22,9187491968584946090036),(23,963871485595402292),(24,17047003262),(25,108312969494662),(26,932355636938809479),(29,7181353014),(30,42041723982067012861657095506193973273),(31,9335092916379678318617),(33,391843407708020765),(34,2454434027395512070339127830355993),(35,64986699608804486940778548),(37,963870386418819095),(39,896320791733747847),(40,1080982120351064196),(42,55616491349508640773226512),(43,14647043593583743614985),(44,10920801280799883444231),(45,4686017988554945437721),(46,1261030437598470149),(48,1261030437329993745),(52,572017632728244265),(53,11990775497364351410180),(55,136349978918965),(56,84121834545192),(57,828762947891413044),(61,3579091728799551922196),(63,623989487578775872821441773716),(65,968374535534575763),(67,42374030938914817164897109873012023348),(69,1012754948353606347544638758937),(70,569512871704852527901645709457),(71,72845344589573134576918664),(73,1085469776657268881),(75,71938096854073946101915783),(79,77380661366792628775059508),(80,1139528365683712054),(81,8523620383),(83,4685909891718528180241),(88,7748194937405214367504232478244930),(91,999917325649092740),(92,118210788794515),(93,1396185707164606511),(98,1612482187558133839),(99,828752501658509364),(101,968361341596360756),(102,100615985537171),(103,10000425012),(105,175930383761463),(107,10268876852),(108,10537312308),(109,10000310324),(111,1148549861341847756),(120,69824827326495),(121,212945636025492529259076435972),(123,3579091736498683846664),(124,1121514518138265747),(127,175929981124653),(128,53332421566534),(134,828762946817654836),(144,6789090952890425581620),(145,72845455256526777952116878),(148,123159664599136),(151,72542338294853338922098740),(153,207266465456159),(154,886442145340542862709282889798),(156,1153061709319897278),(157,1585320401457242185),(159,138555109081141),(160,1148554809278128180),(161,1121520016971981000),(163,6004316230795595622210219781709828),(166,467994533489602041545992814728),(168,16913399861),(169,77380661420846272885686447),(173,7637807818416556556438),(176,122113314269300150638051357),(183,1751958533391704108),(185,136349978919008),(187,77076954032733892203765910),(188,193520556646417),(189,9445881515601102069975),(190,1148522920622260345),(191,1585320400987480137),(193,16980148387),(195,126457260597391),(196,95119098552372),(197,92919806599220),(198,11073388584),(199,11611185204),(200,16644644984),(201,11074052148),(202,136347495694389),(207,1612345295138857007),(208,13208364209364797939719),(212,138546787024920),(213,118210989965364),(214,1040455772629491847),(215,1441220602986995729),(216,1035941177416278183),(217,1035923583082487942),(218,31133049917337438513209366),(220,495452587550908438),(224,4685968447312595968073),(225,12102523318769606000644),(226,53332622671920),(227,154487222747158),(229,9445818456959444263057),(230,9408924962760281473085),(232,1335320),(233,235851754315793),(234,2693494877130267500564),(235,657599221734514775),(236,77078356174462168283209781),(237,812110731250258845107149127684),(238,66524480462879),(239,1134989028707237940),(240,102266259734690),(241,11807303344999421419545),(242,9408979024653212696696),(243,18858614829),(244,9408979025199075967028),(246,31133418946813199999639560),(247,1013428127752880263),(248,21103948867120188807617410311779491865),(250,1148550411231813822),(251,846774598091571252),(252,138546585698328),(253,1139528366891671624),(254,210015244132399),(255,9408956492909435781240),(256,99135717629532080812924953),(257,14094960859603549274190),(259,463909248687333417),(263,1040449725516685447),(264,16913473589),(265,1139537163924217958),(268,15090877874001274118185),(269,175930249420817),(271,572010482681241625),(272,693272718940605442248134565896),(276,572023680042197033),(277,7932946729590055813172),(278,572008833883758614),(279,4685936895723636596744),(280,12282388532),(281,12550823988),(282,12013690932),(283,132501352284184),(285,84631596599089313817501704),(286,136349643415576),(287,103366374359080),(288,7933045821429597528223),(289,1646755),(290,136354543026296),(291,15101255881),(292,846777896961998900),(293,828760198978109492),(294,846774597487591476),(295,846777896022474804),(297,130868544510761266101559304),(298,572010482547023901),(300,1080965076310237329),(302,8301967182756440096913),(303,58488181990137625390290804571646558239),(309,101717107875892),(310,101717107744820),(311,136901614297140),(314,101716168220724),(315,136901614051380),(317,14351864157159685283844),(319,1148557009375166637),(321,1153061708313092311),(323,138551887863880),(324,1139533865389334624),(325,77078356138415229255475362),(326,140202162643145),(327,262463237855234218180017823750),(328,77077839584536372819968158),(330,109959283499049),(332,309517049676330112222436499502),(333,89464311009554755215458329),(335,549710363957796167558068674705),(337,139102582915100),(339,842263300809064500),(340,4095636594410358423596),(341,103915459944500),(342,139100905906228),(343,139100905775156),(356,77380661380303427321823394),(357,11437553330685045162015),(358,860288145685758111),(359,1148522920622260386),(360,549700692145365843257385468049),(361,7010587004609718640775),(364,1148555357825917087),(365,31132533327431984753090580),(366,64987510873690425371467801),(367,72544072572557129944342660),(368,828762947890700311),(373,80273342496835),(375,1540300898059345987),(376,887298196832829572),(377,8701468188776658315400228334936084),(378,950348591616016516),(379,968387732626989209),(382,178125984538628),(385,1022420481855356980),(387,42374030941390697243467870422810296372),(393,9150553418602596302968),(395,572010484828921881),(396,1333105624627838993),(397,12101392913610580230149),(398,2039848),(399,255039829302720546188015509512),(400,127008492937417),(401,933473892937211090795355250713),(403,1148544363515273416),(404,381133864703174556804201245064295560175634),(405,1139508573870653492),(406,1035941177416278150),(407,100065826373686),(412,29059702844),(414,15053020595190753755202),(416,923326993851793540),(417,1040441469917642804),(418,932334193106534532),(419,463924094242054217),(420,562974695184695304),(421,986377388634980484),(422,119860593524899),(423,1724939137335353417),(429,49185168260543980945682677370357882888),(430,9445818464105330507949),(432,196819494248527),(433,7674638256168252850309),(434,572017632325910590),(435,1002816059322052934992117514246),(437,138551150108828),(438,77076953924637605676392500),(439,118211594543254),(441,9187302805305969246343),(442,1017926228882333748),(443,16980508878),(444,77380661420845722727334087),(448,122060220391571),(450,596749969941091719748711989381),(452,262472305868950137102397882384),(453,68177841971287),(454,9371770232298968088628),(456,8227639700282168025113),(458,77380661434355418943291554),(459,32038674262801896899411984),(461,9445881522746920943823),(462,846777896961876020),(464,1080987069898621072),(470,16845930644),(472,4464575984432985858073),(473,846777897297674292),(475,53171695959886790715772456505453125661),(476,12618144960200965808201),(477,115461875507252),(478,118210654576692),(479,140202833797270),(481,828760199582089268),(487,1139514621251829812),(488,9408924968811085684889),(489,140754199715892),(490,544975689837912084),(491,1148541614467727495),(511,1585320400450560031),(515,4685864846374794895368),(517,9408956494009484279928),(518,9150598493085333971064),(521,9297717512285737893918),(523,16913473660),(527,1153061707037786271),(534,933473892937211090795355119624),(537,1139547611096883252),(538,77078356138423475189858356),(539,1148557009375043636),(540,1139532765945471138),(543,77078356138419625489850420),(550,1121500773101920308),(552,1148557009374912564),(553,828760198978150452),(554,118210989957172),(558,828762947757178932),(559,101167016222772),(561,631422264347052794260856381492),(569,896305396288897076),(570,12130544221903226470881691335905116169),(573,89471283784231328468238340),(575,20856405592772658119983110),(576,1333088032240345093),(577,213312571277356),(581,105015575683230),(582,100615582687284),(584,16913399929),(587,1720444883556900943),(589,207264452108319),(590,175930383761439),(594,596749970605233053198351302801),(597,77075441242078467832651828),(598,77078171409736024206540852),(601,1144045712428351662),(602,140754199961652),(603,8120967248),(605,175924880678941),(606,846777896962039860),(611,1148542163887808564),(619,13154541620),(622,1860043275650916393),(623,950360687451996212),(626,100616321048628),(627,16107815069),(630,20856405592772658254225414),(632,16711950460),(634,423386195674996755),(635,1134989028707213364),(637,14362280022),(639,16711860310),(640,14362320982),(645,5866771763054439981108),(653,139102583545977),(655,1751936540138848260),(656,4685909874125201203225),(657,77380144848943670346965168),(661,1823994134176776196),(662,1892515),(664,15237582618668124790857),(665,3800421132487614603289),(666,38387195238940657974698025),(667,3547447),(668,436896997308620825),(670,548888),(677,2629913),(679,3514649),(680,3547417),(682,3416349),(687,3350821),(690,3449129),(691,3481897),(693,3547433),(695,1783483730447679532),(696,1819512527466643500),(699,175930383753245),(700,3416373),(701,3449141),(702,163286000001062),(706,69823015346198),(707,12101960372664676982809),(713,3547457),(716,3318085),(717,14942340130748496445506),(719,10330568534579856269337),(721,3449161),(722,3481929),(723,3514697),(726,80273342496875),(727,14610298737421724516418),(729,900800198816596040),(731,53332622893126),(732,3449175),(733,31133308234815862091358230),(734,572025878662783007),(735,1134987379439861884),(737,436893149219569672),(738,3514721),(739,1143994578694602878),(741,3383655),(742,3579091728801498013704),(743,981897982156275784),(745,1585320401457192977),(746,32947139699609123953328172),(748,131951194325124),(751,963850593599782998),(759,1035908187637710950),(761,3416445),(762,1116972980930379896),(764,138553499181212),(765,193520556679241),(767,725163654659670032),(769,140204712845475),(772,1035942826683719814),(774,77078171666487937311948990),(776,1860043277261791305),(784,314468810091802611547632033836),(788,14631420101),(789,684627416702812184),(801,1117012568181407864),(804,1008886589873487968),(809,1819524075560099884),(817,8486470657789723353222),(825,140204713058492),(836,6490680590218210865775342847918111),(837,9150409303414520447096),(842,10920936384940078211079),(845,1148557009174143198),(846,1116972980930379901),(847,8191322758108935544991),(850,12618036865012607426579),(856,9371914347487110922366),(873,140204713124024),(879,1148557009375387855),(881,193522570108959),(884,13825712261),(885,1491011),(886,77075810226508334890238102),(898,77380661434346623051677854),(901,14094213268),(902,1148538315932352583),(907,1153061709319749822),(909,69825498415135),(913,1720444883154198590),(915,572013781551865897),(920,1040455223410835663),(947,123709756727446),(951,2693503884329522348049),(952,436889300056219665),(953,633902377326298265033976938658),(962,139104864895004),(964,193520556793887),(965,3468379737509561810952),(966,3579060201952221798408),(967,1148555905367113890),(969,3383639),(970,2810185),(971,3383607),(972,2287643984011888607240),(973,279253415144636436),(976,3468379728163981434902),(978,140202162249881),(979,3383679),(983,9408668240540568117398),(987,1445712109395959849),(988,6490633536406168386434417777876998),(989,2150098843603495085129571208699910),(990,262470492037476332793191841836),(995,7933005284632488460420),(998,8120680508),(1000,562984041973194790),(1004,14899929238),(1005,170432825581606),(1006,69823015346214),(1007,2629929),(1008,175930383663135),(1010,1153061709319880926),(1011,572008833883758630),(1014,1540300898059345990),(1015,175930383720496),(1016,828750302635261975),(1017,53332622688316),(1019,153941761531912),(1021,176480139853879),(1023,9445881516149314019487),(1025,2951807853050911178760),(1026,436889297707237393),(1028,968375087236694163),(1029,1315079681783144452),(1030,247718872306884616),(1031,1771072099553237975048),(1032,1261038134985170951),(1036,2693494877130267500566),(1037,1261048030589820950),(1042,7379409246058533036055),(1045,14429618309),(1049,1148522919883980959),(1051,14430011540),(1053,4685720713594532995080),(1055,10920801280799883444249),(1058,4464440867097980248089),(1062,9150553435095270719608),(1063,9445881521098324369567),(1064,60150848751903525773131908),(1067,196825936879654),(1071,1080981571735707719),(1075,1080963976730959895),(1083,1148555358832025663),(1084,131951059410985),(1087,138553498476640),(1090,1135007172124975158),(1092,1135033560404377661),(1093,1135017067729715261),(1094,1396149973036507155),(1095,138004548583588),(1097,193522570109019),(1102,9150589481488032718968),(1106,69825297104956),(1108,9150553421901131186296),(1111,9445881522747390484639),(1116,9298127387684947132540),(1117,210015244607582),(1118,12101424440460527869977),(1119,175930384293947),(1120,19949194611138482535448580),(1121,175930249535519),(1122,8301863596116719902868),(1123,631425591586668718407550746814),(1125,66522131382292),(1128,7932955736241568268447),(1130,1396146123605008409),(1131,9298167939327006572692),(1133,9150409306713055330424),(1138,194065480204296),(1139,1819512527466668073),(1143,122060220457095),(1144,968389382095954055),(1145,423386198627786759),(1147,122060220711062),(1149,279256163923689480),(1151,1153061709319610556),(1152,139104865599608),(1155,1153060609002537147),(1156,633902378470284639525328380024),(1158,1080990358097436711),(1159,122408425186410819356295234),(1160,119688342092277903713206338),(1168,131956026753228),(1169,34088887443478),(1177,1008926177124515936),(1181,170427993546777),(1183,2951807853050911162376),(1186,1121528260959649888),(1189,999917328870596761),(1193,14906410421715883859997),(1197,9297983259302731743356),(1198,74962293160180313788874872),(1200,118210789040263),(1202,9150296695277598482455),(1212,8120967262),(1215,9445881516149314142367),(1217,1148557009912316094),(1218,14094540948),(1219,1148544913002610895),(1220,175926021529617),(1222,14899929286),(1223,122060220809351),(1224,999917328669073543),(1225,14899929223),(1226,8523395679382683246727),(1227,77380661380295180246335647),(1228,1720444883154165815),(1229,14430052500),(1230,8191322758109539254407),(1231,176477455179807),(1240,122060489285767),(1241,549700692145365843807275499662),(1242,210015244632119),(1243,1261055727171215367),(1245,23624147041),(1246,66522131365896),(1249,69521425950599287018160262),(1251,122060220588185),(1255,69521425950597087591841926),(1258,16980508700),(1259,1139542650677043221),(1266,31133418915280303409061913),(1269,170978085101599),(1273,1035949974515990728),(1275,16644890744),(1276,139104864895072),(1280,1445712111543705673),(1281,2693503884329522348057),(1284,140754199961753),(1285,139100435169308),(1286,262470492037476332793191866409),(1291,1819512527667970077),(1294,1116972980930379829),(1296,9150485859658302169097),(1298,170437120548886),(1299,77380144848951916751347888),(1300,1139533865658466400),(1304,175930383654953),(1305,53332152868895)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2544077,get4 s2544077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2544077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac6204840f0699 0xac4422830b1319 0x11a400d82f9060a 0x11942fa82f103a2) (w 0xac612385b30bb2 0x1aac1a6c4650bb1 0xbc415885df03ae 0x6444983b683af)) (q (w 0x9342fd8293055e 0xc3c05e85930b8a 0x21141ea85eb0bd2 0x6c30185c709a2) (w 0x11a428d81d10bde 0x132426586af0a5a 0xd342fa82430b66 0xbc40c081d70c92))) (q (q (w 0x16b42ec82f90066 0x16fc0c1801985d6 0x17642328a1c8067 0xbd400c83bb0303) (w 0xd3432141838066 0xd2c1a085bf0006 0x173a0e8c033068a 0x6a0ebc3d508ce)) (q (w 0x2f40eb824388d2 0xd041a58345106e 0x60c31584650bea 0x177c00c85d90066) (w 0x45c01f401983a2 0xfe21189908067 0x4820c1c45913e5 0x1a9c16f4121824a)))) (q (q (q (w 0x7460058384824b 0x17520ebc459118d 0xfdc07b42b188ee 0xb7e22c860c81ef) (w 0x6a043c00b010d 0x89400d427984f2 0x6260c4801a844b 0x6a175c46f0035)) (q (w 0x20400d42f188c2 0x1f603e801a8103 0x6a03cc0790035 0x62c00d407580ea) (w 0x9c6138801a8317 0x6a135c26b0035 0x69c00d41a38346 0x6960d2801a834f))) (q (q (w 0x6a13ac2750035 0x6dc0d9401b8392 0x7260db827c8367 0x23da042c1b70109) (w 0x119434e41b7884a 0x12f200cc0190bb2 0x176213ec23104da 0x7f41cb42f585e2)) (q (w 0xf54276811c861f 0x8860338221136e 0xd063b484590eb1 0x6fc0ce802503b5) (w 0x16e42b286a5107e 0x168c10080670622 0x10644b2878a804b 0xcc09f41bf87de))))) (q (q (q (q (w 0x10405540338c76 0x20943164041815e 0x2be1ec89208157 0x3d607d80f50031) (w 0x6c413384f909a5 0x4144a58273078e 0x6ca07dc36f08b2 0xc7416a84f911de)) (q (w 0x9cc504826504c6 0x620d8c459020a 0x76e26283a906e6 0xef2010c3a50041) (w 0x76c38542658612 0x76e24680d709ca 0x9ce42889610031 0x92a16ac8f10355))) (q (q (w 0xd2e13a8235031a 0x202413182090365 0x1d42104c2390216 0x63422e423988ca) (w 0x1d4c1da812884c7 0x33c00c41298472 0xb1424c84f2869b 0xda61b48522858b)) (q (w 0x28a21b9ca270795 0x1bca1c2c2890dbe 0xa0c16484950372 0xa2434c83850836) (w 0xa0c1c2438f886e 0xa241c7874b093e 0x1bcc0be803c870b 0x19bc21b838501ce)))) (q (q (q (w 0x1d541448699087e 0xf3c1ab8152807b 0x39e26a848911fe 0x1c1438b8285120d) (w 0xdb407389330836 0x10fc21b803d0c62 0x1d5414486df0d32 0xda41b9403d8996)) (q (w 0x4c00b801882a7 0xf5c4e1400d801a 0x14cc37f40138822 0xdc400940178ec2) (w 0x10441d2898d0a06 0x11cc4c280ae850b 0xa261ef800c815f 0x1f6038807d0301))) (q (q (w 0x92a0c0c1890765 0x44c03941898316 0x6021abc26b034a 0x1cea0c0c26b055a) (w 0x23441942ad8252 0xdce047800c86db 0x321c2c275005d 0xe3e28881f5083e)) (q (w 0x5400580110031 0xe740d183ce8017 0x1bb40be805104c2 0x46118826b0302) (w 0x142407382830019 0x67402c40158dbe 0xf2418584dc80b3 0x82c0d940e781ba)))))) (q (q (q (q (q (w 0x96c43b81b88303 0x66c26885eb0a6e 0x68e26381e0833b 0x8cc0eb829109f9) (w 0xaac0fb41b9897e 0x39e073819c83af 0x11ea0cec5fb04bd 0x120413d81190ab6)) (q (w 0x126024818083ef 0xf601e85090ea9 0x19cc00a84a3079d 0x21c03b8372802b) (w 0x13a4023822a80ef 0x374512404781ae 0x132c13a80468303 0x7e2115c4cf0a3a))) (q (q (w 0xef41ac89210736 0xc9c08b83a50996 0x37c21c422b8456 0x8aa12fc6a707ca) (w 0x43c4ce422b800a 0xccc3fb88f684c3 0x12dc224827b8616 0x135415a8505092a)) (q (w 0x1d742f085cb0aa2 0x11d2141c4d10bd6 0xa3c23f429180c6 0xc2c14889bd066e) (w 0x95c06e80eb0796 0x1f3417380ff033e 0x18e43ae8283111a 0x1bec26586eb074a)))) (q (q (q (w 0x14dc2c984cf0a3a 0x169c2f085cb0bd6 0x8ac26887650bd2 0x24ec33b42838e66) (w 0xa0c21282918c72 0x13442f585370df6 0x18e2141c7510456 0x67c50b42ab8456)) (q (w 0x1f3417381a106ce 0xad424a8655111a 0x164c38b87e507d2 0x172c2f585510a6e) (w 0x109424884d10bc2 0xaac3ae86fb0522 0x17ac29b82830dd6 0x1ccc11584d10eca))) (q (q (w 0x176403a833a833f 0x135c27380070f8e 0x248417f86a708aa 0x97c28e817b0996) (w 0x1e267819f051a 0x4635384cb0021 0x13dc1e14075800e 0x8c413583570ee6)) (q (w 0x133c03a851d0996 0x17144dd80070d4e 0x21fa03ac4d10bd2 0x1e03a80070022) (w 0x1b7c008c3db0019 0x9ec18d407587ca 0x4744de842d1182 0x169c2f58551074a))))) (q (q (q (q (w 0x9ac0c4417b8bd2 0x1242028c0510462 0x4c4c683710d36 0x6aa003c3a5000e) (w 0xe94003898f0996 0xe944c38376800f 0x67e0c584528313 0x686265837703f1)) (q (w 0x9d409281b9033d 0x4960c4851d0f4a 0x14dc16f81810795 0x6842f584a7064a) (w 0x133c092862709a2 0x4962658007074a 0x14dc08b82910df5 0x49609284d10bd6))) (q (q (w 0x2920c0c3770921 0xe8403c8089044a 0x20cc084837b05ea 0x129c130815702b2) (w 0x49400583250796 0xc840c084a705be 0x14203cc3a5000e 0x2024039801901b6)) (q (w 0x1460d3826b06ae 0xf5c4c68731015d 0x14403c800b074a 0x22e2003c0070996) (w 0x77c086824b0316 0x1461ab826b0462 0x1a7a003c243000d 0x39c3ae4073811a)))) (q (q (q (w 0x1c26885e10df6 0x1e626581a909aa 0x206c1ea890d03ed 0x13442f5856b0aa2) (w 0x132c03c86fb000e 0x6240d440798dd6 0x1ee40bd40898996 0x15442c983d51022)) (q (w 0x1c03384d10bd6 0x1e404486fb011b 0x1e637584cb0eca 0x6a43b6808d0dfd) (w 0x1bac265807900ea 0x1cdc03a873280f3 0x5f409a407980f2 0x2f413d80dd0656))) (q (q (w 0x1d741ea8323023a 0x17842a885cb0eee 0x19c00484d10bd6 0x8c44e383a50c72) (w 0x202c34a4089800e 0x167428f855f00b2 0x211401182fd0b2e 0x15ac08e827b0166)) (q (w 0xc8c2f583830aa2 0x24268876107aa 0x1d40d4872100ce 0x16600383a50112) (w 0x16439b84350e65 0x16600584cb00f2 0xe9402c898f0355 0xdd40d140598996))))))) (q (q (q (q (q (q (w 0x264314800d087a 0xf2c0af8177030e 0x1ba203cc00b074a 0x1e2043c165010e) (w 0x265408783cb06da 0x118c0b280870032 0x2c1ee80cb074a 0x166264805880f3)) (q (w 0x21fc02c80750ea1 0x21140fc405980b2 0xf84185883705f2 0x26341eb84cb08e6) (w 0x2c0038059074a 0x1641f08247050e 0x16606a8018800f 0x108420d83e50019))) (q (q (w 0x90c3bb4087800e 0x23a043c0870113 0x1324043408d82da 0xe9406b8984810f) (w 0x1c1f78978811f 0x1d44264803c8133 0x1c2088099010e 0xf61c9800c800f)) (q (w 0x21e23c89b50075 0x26c09184231365 0x2c0b281110726 0xe0c10c833c8133) (w 0x4dc0ad40a587e6 0x17242e880c4815f 0x17043d38496818b 0x3561bf83fd0862)))) (q (q (q (w 0x39e06982f30b21 0xa74084c7fb01a5 0x6c426280fa821b 0x82207dc46b020a) (w 0xa7a007c459001e 0x5941d5841d00e6 0x28842e640738016 0xdba087c7350c2a)) (q (w 0xf7400641258626 0xf9c006413587ce 0x566037865682af 0x1df403ac075027d) (w 0x1c743b480e702ef 0x18ec32b80c3053a 0x5f636f890082f7 0xb8c21785fb0c41))) (q (q (w 0x15e42c885c903c6 0xa742a4854f0aa2 0xba415d830e8303 0x15ec2c581e305c6) (w 0x154c2ab85550f4e 0x17c07980b50292 0x60408d811f0072 0x30c402829d04aa)) (q (w 0x1c743b483b502ee 0x1d4c31d865702f6 0x17ea01cc7350eea 0x42c889110b8a) (w 0xb0449182e30fe6 0x17e1f4877a8003 0x1dd4233806f0071 0x1d40c0877c8073))))) (q (q (q (q (w 0x1da439a8067023e 0x1d4c3ba80390e3a 0x195c0c8863b0186 0x2394371403980de) (w 0x1314024826880df 0x782024c1870d3e 0x2c3c740758016 0x46e00582ce816b)) (q (w 0xd120a4c00b079d 0x2c1ca41778016 0x606005846282f7 0x12aa0c4c00b0599) (w 0x2c168418b8016 0x686005828a833f 0x2da0d1c00b03d1 0x2c16440b78016))) (q (q (w 0x24e0058092834f 0x265a0d4c00b060d 0x2c1ad41b18016 0x78600582728373) (w 0xe2005c00b0029 0xdda00ac13f07c2 0x57a01cc3a506de 0x90c3ba415f8092)) (q (w 0x78c393877c83c7 0x1dd4266877b02fa 0x5f63af8657053a 0xe941b7801d027d) (w 0x1bf400a8663020a 0xfa40c889f702fa 0xafc3e84015827e 0x4440af401d8336)))) (q (q (q (w 0x6640fe81bc82bf 0xdfc2a580a482fb 0x1942052c07b023e 0xc7400a419987d2) (w 0x7a601f8176837b 0xb72010c5070041 0x1d9438c8067014a 0x844eb8779074a)) (q (w 0x540de863902a2 0xf843a840a58e66 0x826207828883f3 0x5405281f90421) (w 0x8461f08210814b 0x40e0bb810306dd 0x34a0bbc2110029 0x1e5c2c489d5053a))) (q (q (w 0x13340cd87770fb6 0x1462108c4590eba 0x1bec0828a090072 0x2940bb87790422) (w 0x19da01cc1bd002a 0x1ddc3ae801d0f4a 0x3ec37d84590042 0x6f400a80a50072)) (q (w 0x67a00ec01508d6 0xe620e8073044e 0x5600a84650039 0x56c04b813700e9) (w 0x48c1b188db0bea 0xd1a00ec3930136 0xf94484407387f2 0x1dd4039877d0a12)))))) (q (q (q (q (q (w 0x1cd40da80ef0dfa 0x4fc00a87450c76 0x2963af875302b2 0xc4405285390cf1) (w 0x5439a87450ebe 0x1d14019863b0ea6 0xc241d64033802a 0x1dec1f08032814b)) (q (w 0x49a019c191099a 0xfe4086407d80fa 0x3ec02f865681f7 0x13343be80150e8a) (w 0xfe450082e281f7 0x1660648058821b 0x2040568127012a 0x85430a837d02ce))) (q (q (w 0x170417285d30862 0x1df41fc86110b12 0x16409340958e6a 0x174c30a81670102) (w 0x99c0d286110b82 0xbc43af8095056a 0xa7412a867901fa 0x1d1439a877d07f2)) (q (w 0x1bf41388775002a 0x1f202cc03301f6 0x9c407e8163019a 0x16f402f407d81a2) (w 0x1bf43be807d0cf2 0x16432b803301f6 0x1941c381ec80b3 0x1d14298873480bf)))) (q (q (q (w 0xcf203ec77d002a 0x8642fd889302fe 0x2c2040c5890b82 0xfe42fd889302fe) (w 0x1fb204ac0810f4e 0x176c1fc8203061a 0x164c3c987a70432 0x20403e80950b92)) (q (w 0x1cd402c871d0ed2 0x64400a87450efa 0x25fc19c85c880b3 0x1f6284890102f2) (w 0x26c113802704fd 0x24040b381b10726 0x14241f2807d0c2a 0x1640198775027e))) (q (q (w 0xce39a829d028a 0x684250827f02f5 0x1fca03ec5091202 0x13343bd81e5056a) (w 0xcc33c83fb0eea 0x543a28059053a 0x6540c8813f0f0a 0xf7c1ec895c8067)) (q (w 0xc4418f405987a2 0xf7c20581ca8103 0x3bc0da40958a22 0x2c622c875c815b) (w 0x13fc3bc873300e6 0x541568033002a 0x18e405686fa80e7 0xcc27f84590eba))))) (q (q (q (q (w 0xb5c09c40ad802a 0x6d407486770193 0x1164056875d0c72 0xcc27f80730a0e) (w 0x260a056c655002a 0x3bc3cd82b50722 0x22bc33540c38186 0x2aa068c3ef07f6)) (q (w 0x1bbc06887a10192 0x2b4316864b0186 0x5427f80730a0e 0x2c401940ab8066) (w 0x2c63db82e2815b 0x9e433b81d9056a 0x1bec369829d0086 0x13fc0558073015a))) (q (q (w 0x282432a8033002a 0xcc03985070156 0x560a88015055a 0xca021c32f0c4d) (w 0x18ca00ac01508d6 0x1431c4073800a 0xcc27880148157 0xd40064015899a)) (q (w 0xfa43bb403587b6 0xe0c2e14015802a 0x562668014815b 0x52012c0250b19) (w 0x80200ac03308ca 0xce17682ef0f2a 0x30e23c834f1175 0x3262e983ef0859)))) (q (q (q (w 0x1db2068c2130ec1 0xf843a340ef87c2 0x46403581c281f7 0x3261c380c880d7) (w 0x3f63bf80070e8d 0x17a42e280630191 0x15c18a81c280c7 0x15c42b785990a56)) (q (w 0x15e26885e90b4e 0x166a050c0a10dfd 0x17ec449890f0276 0x4660f780188193) (w 0xe0c19a835509c5 0x461f28010826f 0x34207dc0fb0e75 0x1de209cc72d1336))) (q (q (w 0x234209dc743000e 0xdbc008413f8312 0xee1c5803a82a3 0x1d320acc38b0e7d) (w 0x1c39c40ef81de 0x1c326415b8e52 0x132c00a41778cb6 0x5e6002866a802b)) (q (w 0x48c0c480af00e9 0x1942057c09b0726 0x1f9a091c6470452 0xc2c17b81790802) (w 0x4e4160819b040e 0xac00880d7065e 0x285c1db4139802a 0x21c44981798192)))))))) (q (q (q (q (q (q (q (w 0x164c3d385c51462 0x17ac2f085e90706 0x48c09c84d1096e 0xfa41da81170a7a) (w 0x54015801106be 0x48c358836e8247 0x1c0158011074a 0x99422b8243002a)) (q (w 0xd2c0814139802a 0x5413283a501ae 0x1d5c114874a8207 0xf8422b81390de6) (w 0xac0088103000e 0x2e400c4139802a 0x1de205cc20f064a 0x4e43a880070246))) (q (q (w 0x4405c810307c2 0x541d282650056 0x416082838c8173 0x5406b80070172) (w 0x48e00a84328173 0x541e98277008d 0x99400880b9024a 0x11e00a802b074a)) (q (w 0x8a405cc45701a1 0xe14017826d0142 0x54023802b0006 0x443ff866c824b) (w 0x73433981dd0292 0x4943a484510a12 0xc017826d0142 0xbe00a80470056)))) (q (q (q (w 0xac01780030e85 0x1dd2017c015008e 0x1cd2092c243063a 0x28c209cc0150866) (w 0xa5c2e482a90b26 0xd94217835f0542 0xfa432b80110fe6 0x4e429a82c107f2)) (q (w 0x6e20bdc125000a 0x1844093856100a6 0x434163867902ce 0x1854246868b04da) (w 0xfe4004875f00be 0x9f41498053802a 0x4e4091817b0dfa 0x54092800501ae))) (q (q (w 0x1d72086c77500bf 0x76a093c7330a6a 0x49c37d8139802a 0x1402f810d08b2) (w 0x1ffc33c405f824a 0x1bf40a480111466 0x1df425685090ce6 0x5402f80d70246)) (q (w 0x93a086c4fb0eea 0xf4c369803109d2 0x35c02f810d04ee 0xab202fc01509f6) (w 0x11c017805f07c2 0x1bfa015c0150056 0x364478865900b6 0xac31e899b0356))))) (q (q (q (q (w 0x1d1c1d280fd0eda 0x6b43b0402f802a 0xa6c00c8075026a 0x6140c781930466) (w 0x15ac12782490606 0x19642f582930196 0x7c426880bd0f9a 0x19ec12183d50392)) (q (w 0x133c128821f0582 0xac31e876d0e42 0xbc39b80fd0e8e 0xe40ab4047802a) (w 0x5408880090132 0x3cc2ae81468073 0x196402e84bb0192 0x185c08e80b30072))) (q (q (w 0x15442b585c50052 0x17a409980630b26 0x134403383d50bd6 0x1bfc004876100a2) (w 0x18f43b68721008e 0x1d1c1d280fd0056 0x1ddc00a802f0e6e 0x134429885e0805f)) (q (w 0x11e1da80d10e6e 0x11c02fc4670eed 0x18f418b80a10012 0x5401783b50056) (w 0x18f41d880b8808f 0x1cdc01783b50056 0x117c4ad406388ce 0x26600a82310f5e)))) (q (q (q (w 0x9ac42285fb0441 0x15442e2867b0132 0x13442f585e90936 0x28400480d10622) (w 0x1c84233873700c6 0xbc1da802b0c7a 0x1ddc00a80470efe 0x95c4468328805f)) (q (w 0x14dc2a887ef0176 0x13443e685eb0b26 0x2fc02b40478582 0x7f414b805d07aa) (w 0x127407f876100a2 0x1e9c00482c70fc2 0x1bfc20985930aa2 0x134402385eb0bc2))) (q (q (w 0xf8c12386590e6e 0x1c8431e874701fa 0xbc3aa802b0eda 0x115c00b402f802a) (w 0x18f401784670e6e 0x1ddc04482510056 0x232c0d282e0802f 0xa4c05e81df05c6)) (q (w 0x164c135823f04c6 0x5c05084d10bd6 0xac31e802f076a 0x8c0354051802a) (w 0x8041ea8311023a 0x169c2f5855100ce 0x1cda011c4d10bd2 0x344028802300be)))))) (q (q (q (q (q (w 0xed400b80a10012 0x1c84015863d005e 0x90c31c4017802a 0x16c32540238056) (w 0xc0ad802f87d2 0x8c00b82eb0e5e 0x21c02389d480a3 0xc26885e10f4e)) (q (w 0x4ea023c2510dd6 0x5c12180470006 0xd32011c02300a2 0x9ac1ab826308be) (w 0x90c37d80150462 0x90c3a140238046 0x8e01180170006 0x11e01582370c71))) (q (q (w 0x1802017c72f005d 0x4401a803f00c2 0xf9418081ab017a 0x56a01ac0151336) (w 0x154449d8035005e 0xc26885eb0a6e 0xbe0118017008e 0xe9431682d50085)) (q (w 0x23c437d4035802a 0x541d284670356 0x4442b82408087 0xe94195813f032e) (w 0x13442f085cb0462 0xfc0084047802a 0x5406780db0032 0x4cc0148047007f)))) (q (q (q (w 0x1cb4395800302b6 0xd0c1f084d10dde 0xbc01580350086 0x18ca017c015002e) (w 0x1c31f84570452 0x12ec0b040358c72 0x11c06c861b0192 0x14f40998a310c3a)) (q (w 0x164c003863f0c6a 0x13442f485c50bd6 0xd431380090c66 0x8c0178017002a) (w 0xf8431840358056 0xd600b802b006a 0xfa40fb819b0ca1 0x21c1ea881b03e2))) (q (q (w 0x154419882950006 0x17843d385eb0ad6 0x206a021c01509a2 0xcc414a83d503ee) (w 0x13442f5856b0aa2 0x10c3b1819b002a 0x5c02380288087 0xbc01a83d5017a)) (q (w 0x1f32014c0150046 0x32425d8a170ca6 0x17a42e28331052a 0x13442f585931462) (w 0x282c0148198808f 0xec2688133008e 0xbc01a84570086 0x14600b8023000e))))) (q (q (q (q (w 0xa4c157804502ed 0xa41ea80bd049a 0xc438087630462 0x115c021803b00a2) (w 0xa5400380170006 0x8c01780350662 0x11c4ea4029802a 0xc014813b0eca)) (q (w 0xa6011802f002e 0x17425d857700ad 0x47405983e90c9e 0xcc414a806707aa) (w 0x13442f585510b26 0x115c3a580070eae 0x1d5c3a582c507c2 0xa407783e108ae))) (q (q (w 0xd426885e10f4e 0x5c0038023005e 0x5c01481f8800f 0x11c1514007800e) (w 0x7ec0ac80230006 0xa60038467002e 0x206c0d081b10095 0x142433984370022)) (q (w 0x17ac2a880290e92 0x8c23381fb09a2 0x5c00180070c5e 0xc3a180150056) (w 0x1c07d8007002e 0x1dea001c0170006 0x782003c003082e 0x36c415400f801e)))) (q (q (q (w 0x8e0018124802f 0x18e2010c4650041 0xc015863b08ca 0xb6c14787dc8053) (w 0x8bc10b824f030a 0xb040cd879901d6 0xbe01f801500ce 0x39c06987df03ed)) (q (w 0x19e432b802f0526 0x72441d879907d2 0xac128819b0582 0xa4033871d0ed2) (w 0x115c3af800b0efa 0xc0c88735000e 0x1a017c0150046 0x394147403187d2))) (q (q (w 0x1fcc037807b0932 0x19e420082c706ca 0x8c033871d0ed2 0x1df40c887350052) (w 0x195c22b875f0016 0x5400380030062 0x5d411180a8806b 0x12430480850366)) (q (w 0x244120826102be 0x6241f28011113a 0x64c4268035027e 0xe94015824d0656) (w 0x115c21581910046 0xbc37e8231000e 0xd600a80310006 0x5f444985fb02f1))))))) (q (q (q (q (q (q (w 0x159c2c885c9018a 0x15342a785510f4e 0xda4120403b8a8e 0x4fc102801109d2) (w 0xa4c0a4871b0cf2 0x47c05e832b006a 0x8c401886570076 0x1df43af802f0dfa)) (q (w 0xe94242800b08ae 0x19c38e8769000e 0x64439a80290046 0xc3ba80150006) (w 0x2e003800313f2 0x1194008c46b0e65 0x206c06e8150805f 0x1de43b2875d0076))) (q (q (w 0xbc03387190caa 0x119401083a507d2 0x2c23281f908b2 0x2e01180070052) (w 0x78a010c9f70ebd 0x194c45240318006 0x28c408f8367051e 0x17242c985510976)) (q (w 0xfe447984f5085e 0xd6033871d0ed2 0x14cc01fc4570ebd 0x1df403e86fd0087) (w 0x1cd41f48657006a 0xac31d87750322 0xc3bd800b0e8a 0xc3bd89f90062)))) (q (q (q (w 0x195401d823a8007 0x1bec33b826f07d2 0x14cc4f280330186 0x1d7400a83f900ce) (w 0x1194008875108b2 0x2c27f80290046 0x46003800307c2 0x1bea011c5330639)) (q (w 0x119401187790346 0x1c0148011005e 0x54001800b09fe 0xc22c84650eba) (w 0x641e689b08007 0x40c13280c7001a 0xe14317400784ea 0x634003400b802a))) (q (q (w 0x8f400a808f002a 0x422003c0030016 0x9d4127829307f2 0x8f400a818d01ae) (w 0x4b2005c0070006 0x64038801b009a 0x8cc159830903d6 0x92c1f180c70776)) (q (w 0x35c13a824f09be 0x540c6800309c2 0xc00582ad047a 0x4d2003c007076a) (w 0x1c9a005c3a506de 0x2c32b400d854a 0xc4c22b875f001a 0x132400a800304ca))))) (q (q (q (q (w 0x1324001400b8006 0x2c00dc7750023 0x2e00180070a02 0x1d7c1f1800d0cad) (w 0xa600a850a8047 0x132439a85350041 0x8a015c003000a 0x4a4008800308ae)) (q (w 0x2c00887750056 0x1e001823d000e 0xf2005c2430035 0x6403681a9011a) (w 0x60403b80f50052 0x541ee816301ae 0x7fc18983c48037 0x13ec1d2808f04ca))) (q (q (w 0x28cc1564023802a 0x2543ba402b876a 0xafc4cf89890c2a 0x202015c02b0efa) (w 0xbe1c38065043a 0x1ef2018c31109b9 0x17c42d084bb026e 0xaf415b80310b12)) (q (w 0x16dc08083f70162 0x185400d8657054a 0x9443758311005e 0xc01f877d0ed2) (w 0xab401586790e6a 0x163ba8005076a 0x19e400280590ee9 0x443be80230056)))) (q (q (q (w 0xc11e80070016 0x8d4067824a800b 0x5e00a8016800f 0x1c8c17185fb0531) (w 0x1e9c2c885c9058a 0x3542a3854f0aa2 0x39c06080008037 0x8e4f588d48003)) (q (w 0xae3af87310489 0x822003c015000d 0x7da018c7d90ece 0x6c3cc811f0afa) (w 0x19c12886eb0336 0xfc00dc0150582 0x1d4c39a87690006 0x2c008819107c6))) (q (q (w 0x161c1e54033800a 0x280c12980dd0b52 0x18541c3821d101e 0x203433c842500f2) (w 0x2c39a80670336 0xf8c3a98191074a 0x44019877d000a 0x195c008803f002a)) (q (w 0xce00887750022 0x16242a3836712a5 0x3ac07082510dd6 0x3740db830b09ba) (w 0x138c2fd8482807b 0x79c2f985c902de 0x4743cc85490aa2 0x20343be8679007a)))))) (q (q (q (q (q (w 0x19c3b482a5001a 0xcc001819b0e6a 0x2c0088191000a 0x8600887450042) (w 0xa6c0c281c9000d 0xad412d85810ace 0x66c08b825103ea 0x37445481150eea)) (q (w 0x1df41df83d70026 0x9440018447001a 0x1cd40058005022e 0x5c01983a50322) (w 0x443a280210ea6 0xe9401087530056 0x2a003c0110e8a 0x1400387350086))) (q (q (w 0x443ba80110322 0x5406b8104800b 0x42c0898018800f 0xb4a009c031002e) (w 0x1cd2010c0150462 0x9b4131819100a6 0x1d1413e82930efa 0x1bf406b84ad000e)) (q (w 0xae00a8011000a 0x19e401588c50559 0x9f4149826d01e2 0x12b400387450efa) (w 0x18ec00286fd01ae 0x1852003c0150022 0x1c6c33c80390ee2 0x2c39a824d0526)))) (q (q (q (w 0x8c400987530322 0x36400280110dfa 0x74c2b4402b802a 0x19e401c86150632) (w 0x195c01581850146 0x4c3a987350016 0x440c880050dfa 0xd740a984b28057)) (q (w 0x6cc09f8487044e 0xce00a82310012 0x93410684410971 0x73c1b58223027e) (w 0xc542e1837d0066 0x2fc07980dd006e 0x206c33c8615017a 0x1c6c3b8811f00ba))) (q (q (w 0xac0a282a50076 0x1da427084ef0a2e 0x2c03382310e3a 0xe94004875f0e6a) (w 0x4c3a98191000e 0x4400286fd0e8a 0x742015c0150006 0x4d40a78393013a)) (q (w 0x82c0a5814c8067 0x17d404282690106 0x24c04b8033109a 0xa4c25187710c2a) (w 0x1cd4153824d00ea 0x4c3a9800b022e 0x75c08d8191000e 0x4437e80d90462))))) (q (q (q (q (w 0x1a22019c015000a 0x1e241ff88c3141a 0x159c2e2858f0bf6 0x9a40cb81bb0ad2) (w 0xcc0c28193109a 0x2c033871d0ed2 0x1d4c0c880070e6a 0x75c08d80030026)) (q (w 0x4437e80d90462 0x170a019c015000a 0x6dc30a830b070e 0xcc33c81110072) (w 0x1c39a800b00ce 0x1bf400987530322 0x712019c011000a 0x23dc1f7807b0f76))) (q (q (w 0x46c159804f0502 0x5408980370462 0x170c3868642806f 0x1041be83930732) (w 0x44c01b822703e6 0x195c033871d0ed2 0x67201bc7710c2a 0x79c10b80398b92)) (q (w 0x37440d88190aa2 0x46c15982690502 0xf600a823109c2 0x61c304833f004d) (w 0x1fcc1f783cb139e 0x541188269056a 0xfc00b884c807f 0xdc0d9803d044e)))) (q (q (q (w 0x1c743b484e106d6 0x1dc430a83a50012 0x1cd40018657054a 0x5c40c887530016) (w 0x1bf4009803302aa 0x1c08b80050022 0xae401c4037802a 0x23ec2a881e70586)) (q (w 0x93201cc2a5023e 0xe405e8231006e 0x4c3a980330cae 0x2c03380050dfa) (w 0x1c740c88735000e 0x5400180110ed2 0x1e241ff82b0806f 0x17cc2e284e30bf6))) (q (q (w 0x65c0dd85630ad2 0xd2408d884d04d2 0xdc0c2818f0326 0x2c03382310e3a) (w 0xa940c880070e6a 0xc3ba80330cae 0x1437e80130ea6 0xcb201bc0150022)) (q (w 0xb5c0db804f0bf2 0x64400184e10222 0x1bf400982310012 0x4e00a80050022) (w 0xcc00980370cf1 0x1d143ba802b0efa 0x88c00e40138022 0xa409a8189015e))))))))) (q (q (q (q (q (q (w 0x3740b280d903ae 0x1e2c08784950cae 0x8c41fc81c1006a 0x1d7c188878d0cf2) (w 0x4c00286fd0012 0x64439a800b00ce 0x7600a8011000e 0x8416c80a50be9)) (q (w 0xf74066818b0c86 0x8c406c81d707ce 0x1400886fd05ae 0xac42714021802a) (w 0x22c2a481e70be6 0x1df40108657054a 0x16bc3c68679003a 0xc440568101067a))) (q (q (w 0xc07b87690e3a 0x2c03380090ebe 0x64439a8013000e 0x5400280110dfa) (w 0x5cc00ec0110eea 0x4f432140218022 0x87401281ae8053 0x57412e8028804b)) (q (w 0x138a014c40d02d6 0x100c1c485f306a6 0x1e2c4018549080a 0xa403a402b823a) (w 0x26c12240298312 0x63c113824d004e 0x8c41ef84a50052 0xe7c00280110dfa)))) (q (q (q (w 0x802013c01502d6 0xee41b0801f05f6 0x1e4c2e585a50a56 0x151c2a682bb11ce) (w 0x47c47d81d5127e 0x38c0768027017a 0x9430a802b01ba 0x19e40108657054a)) (q (w 0x1c743b48003080e 0xc44003800b00ce 0x1d7c0c887350026 0x1d4c00286fd0012) (w 0x7e00a8011003a 0xc4407481c70b3d 0x223c182838e8043 0x8433c884f05ae))) (q (q (w 0x14440d3818f090e 0x19c00f877d037e 0x4c18880070016 0x243af81910e6a) (w 0x743a980050dfa 0x443ba80150022 0x18fc28c83d2800b 0x37c4c94007802a)) (q (w 0x5407c808f0032 0x2e23280048013 0x3e404781190a31 0x13bc005863907a6) (w 0xe9400b800309c2 0x4600a800508d6 0x138400380090c71 0x119423580170006))))) (q (q (q (q (w 0x18e2003c0050022 0x8244c9801901f2 0x11ac23280070286 0x1426784fb002e) (w 0x32c0f48134800f 0x222c3934009802a 0x66c290866b0012 0x46270872d0e56)) (q (w 0x4e00d847900d1 0x6e00480a30ce1 0x6c32888890001 0x627080130682) (w 0x20ec32780090cdd 0x43a5819b001a 0x1992000c01100ce 0x1fa008c0090146))) (q (q (w 0x206c08f80dd017a 0x191c38d803b0cca 0x1bcc0338011110a 0x437b86f50dde) (w 0x1bac267845909c2 0x5c18e846b074a 0x1952000c003000a 0x37437d8585054a)) (q (w 0x423283e30062 0x235a000c0050006 0x19dc2128009016e 0x11643bc880d064e) (w 0x1ccc033819b074a 0x11643ae86fb09c2 0x19dc15280228013 0x460cd83e30caa)))) (q (q (q (w 0x122c04f836b0169 0xf8c287828506f2 0x60c4c6837108b2 0x443b14013802a) (w 0x641c080130e02 0x50c1048993016e 0x5c000800b0012 0xc270846b063a)) (q (w 0x12000c00508b2 0x11ac0024009863a 0x400587428023 0x17fc02a4001800e) (w 0x14d4165862d04ee 0x8b2003c0150336 0x183c13b816d0fe2 0x51406c80070c66))) (q (q (w 0xfe405382c108b2 0x544cc85fd0a6e 0x14d4006864a800f 0x3444480d2801b) (w 0x26642fe8593000e 0x2ac003c45909c2 0x1dba006c0050006 0x19dc12c861310f2)) (q (w 0xf8c32a82a501e2 0x4431c802d04ee 0x140cd800d055a 0xc0048001076a) (w 0x3600a800b0582 0x4ac098812101e9 0x2224078867102d2 0x35c11c827707c6)))))) (q (q (q (q (w 0x340398633000e 0x1422c800309c2 0x1e00a80090002 0x14cc006c0110e65) (w 0x1c00284590eba 0x1e00480010016 0x219c33b83fb0b75 0x9dc00a8613025e)) (q (w 0x18e400a802f01ae 0x1400080110e66 0x2512009c00b0012 0x18e400a800504ee) (w 0x1d74003800b0026 0x1e00284590016 0x1c299800b0019 0x11643ae80010012))) (q (q (w 0x1bea000c00b000a 0x62000c0010016 0x8c40074007889a 0x1d0c006c01504de) (w 0x8c422f80090016 0x54000800504de 0x1ebc0838006801f 0x54137823105ae)) (q (w 0x1d744f28676800f 0x14643998639000e 0x117c22c84e1096a 0x3c21580090462) (w 0x4e4137800b0022 0x540018001000a 0xe2410d87bc800f 0xcdc45f836106a2)))) (q (q (w 0x16441dc82c5117a 0x1e4c2e587a70b4a 0x8ec2a3854d0a9e 0x5043bc84070cee) (w 0x1ccc3a8885f00ce 0x18e43ae87650e32 0xc00a845904de 0x2c00880070272)) (q (w 0x8c422f8009001a 0x3c002800104de 0x2a 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h56 h58 h59 h64 h96 h106 h108 h110 h114 h116 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2544077 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R u21 Z1143 21),Z2392,Z3897⟩,⟨Z184,Z1447,(R u101 (R u85 Z2746 85) 101),Z3982⟩,⟨Z546,(R u114 (R u106 Z1752 106) 114),(R Z3260 u123 123),Z4064⟩,⟨(R u85 (R u65 Z873 65) 85),Z2020,Z3577,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u1 Z43 1),Z1214,Z2425,Z3921⟩,⟨Z353,(R u32 Z1514 32),Z2840,Z4007⟩,⟨Z596,Z1799,Z3318,Z4099⟩,⟨Z956,Z2062,Z3652,Z956⟩⟩,⟨⟨(R u65 Z115 65),Z1325,(R u116 (R u114 Z2580 114) 116),Z3940⟩,⟨Z470,(R u32 Z1560 32),(R u121 Z2942 121),Z4025⟩,⟨(R Z668 u69 69),(R u101 Z1890 101),Z3399,Z4128⟩,⟨Z1020,Z2209,Z3758,Z1020⟩⟩,⟨⟨Z158,(R Z1389 u123 123),(R u116 Z2680 116),Z3963⟩,⟨Z515,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3158,Z4045⟩,⟨Z776,(R u37 Z1959 37),Z3508,Z4152⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u110 (R u106 Z2367 106) 110),Z3858,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1166 85),Z2409,Z3906⟩,⟨Z285,(R u85 Z1482 85),Z2793,Z3986⟩,⟨Z551,(R u114 (R u106 Z1758 106) 114),Z3292,Z4084⟩,⟨Z920,(R Z2035 u56 56),Z3614,Z920⟩⟩,⟨⟨(R u65 Z63 65),Z1227,Z2430,Z3926⟩,⟨Z402,Z1533,Z2850,Z4011⟩,⟨(R Z613 u108 108),Z1810,Z3323,Z4104⟩,⟨Z979,(R u121 (R u106 Z2100 106) 121),Z3660,Z979⟩⟩,⟨⟨(R u65 Z126 65),(R Z1337 u122 122),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3948⟩,⟨(R u106 Z489 106),Z1571,(R u58 (R u57 Z2947 57) 58),(R Z4030 u56 56)⟩,⟨(R (R Z694 u16 16) u46 46),(R u101 Z1896 101),Z3433,Z4132⟩,⟨Z1036,(R (R Z2221 u108 108) u123 123),Z3764,Z1036⟩⟩,⟨⟨Z163,(R Z1393 u123 123),(R u116 (R u114 Z2686 114) 116),Z3968⟩,⟨Z519,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R u110 Z3200 110),Z4049⟩,⟨Z810,(R u101 Z1985 101),Z3514,Z4156⟩,⟨(R u85 Z1103 85),(R u110 (R u106 Z2374 106) 110),Z3863,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1171 85),Z2414,Z3913⟩,⟨(R Z298 u69 69),Z1496,(R u114 Z2798 114),Z3993⟩,⟨Z557,Z1773,Z3298,Z4090⟩,⟨(R u114 Z928 114),Z2045,Z3618,(R u114 Z928 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1265 121),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3931⟩,⟨Z406,(R Z1547 u96 96),Z2856,Z4015⟩,⟨(R Z617 u108 108),Z1818,Z3333,Z4109⟩,⟨Z984,(R u110 (R u106 Z2161 106) 110),Z3668,Z984⟩⟩,⟨⟨(R u65 Z130 65),Z1341,(R u116 Z2627 116),Z3954⟩,⟨(R u106 Z498 106),Z1595,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4034⟩,⟨(R u110 Z715 110),(R u37 Z1906 37),Z3439,(R Z4137 u56 56)⟩,⟨(R u85 Z1061 85),(R u110 (R u101 Z2310 101) 110),Z3792,(R u85 Z1061 85)⟩⟩,⟨⟨Z175,Z1428,(R u116 Z2690 116),Z3974⟩,⟨Z531,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4055⟩,⟨(R Z826 u96 96),(R u101 Z1996 101),Z3524,Z4160⟩,⟨(R u85 Z1107 85),Z2383,Z3873,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1193 32),Z2418,Z3917⟩,⟨Z334,(R u32 Z1504 32),Z2824,Z4000⟩,⟨Z567,Z1785,(R Z3314 u96 96),(R Z4095 u56 56)⟩,⟨Z943,Z2053,Z3635,Z943⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1277 121),(R u110 Z2477 110),(R Z3936 u56 56)⟩,⟨(R u65 Z446 65),(R u32 Z1556 32),Z2909,Z4020⟩,⟨Z656,(R (R Z1843 u44 44) u52 52),Z3341,Z4113⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3719,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨Z151,(R (R (R Z1365 u25 25) u28 28) u59 59),(R u116 (R u114 Z2675 114) 116),Z3959⟩,⟨(R u106 Z504 106),Z1599,(R u121 Z3138 121),Z4040⟩,⟨Z767,(R u110 (R u101 Z1936 101) 110),Z3458,Z4148⟩,⟨(R u85 Z1066 85),(R u110 (R u106 Z2356 106) 110),Z3823,(R u85 Z1066 85)⟩⟩,⟨⟨Z179,Z1440,(R u37 (R u21 Z2716 21) 37),Z3978⟩,⟨Z542,Z1712,Z3247,Z4060⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z2000 101),Z3564,(R Z4164 u56 56)⟩,⟨Z1129,Z2388,Z3881,Z1129⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1144 21),Z2394,Z3899⟩,⟨Z185,(R u21 Z1449 21),(R (R Z2776 u50 50) u56 56),Z3983⟩,⟨Z547,(R u106 Z1753 106),(R Z3262 u123 123),Z4079⟩,⟨(R u85 (R u65 Z875 65) 85),Z2022,Z3578,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1218,Z2426,Z3922⟩,⟨(R Z378 u16 16),(R u32 Z1515 32),Z2841,Z4008⟩,⟨Z597,Z1800,Z3319,Z4100⟩,⟨Z967,Z2063,Z3654,Z967⟩⟩,⟨⟨(R u65 Z116 65),Z1326,(R u116 (R u114 Z2583 114) 116),Z3942⟩,⟨Z471,(R u32 Z1561 32),(R u121 Z2943 121),Z4027⟩,⟨(R Z669 u69 69),(R u101 Z1891 101),Z3417,(R Z4129 u56 56)⟩,⟨Z1021,(R (R Z2217 u108 108) u123 123),Z3760,Z1021⟩⟩,⟨⟨Z159,(R Z1390 u123 123),(R u116 Z2681 116),Z3964⟩,⟨Z516,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z4046 u56 56)⟩,⟨Z804,(R u37 Z1961 37),Z3509,Z4153⟩,⟨(R u21 Z1077 21),(R u110 (R u106 Z2368 106) 110),Z3860,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1167 85),Z2411,Z3908⟩,⟨Z286,(R u85 Z1488 85),Z2794,Z3990⟩,⟨Z554,Z1765,Z3293,Z4085⟩,⟨Z923,Z2042,Z3615,Z923⟩⟩,⟨⟨(R u65 Z64 65),(R Z1229 u96 96),Z2435,Z3927⟩,⟨Z403,Z1543,Z2851,Z4012⟩,⟨(R Z614 u108 108),Z1811,Z3325,Z4105⟩,⟨Z980,(R u121 Z2102 121),Z3661,Z980⟩⟩,⟨⟨(R u65 Z127 65),(R Z1338 u122 122),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3949⟩,⟨Z491,Z1572,(R u58 (R u57 Z2950 57) 58),Z4031⟩,⟨Z700,(R u101 Z1898 101),Z3434,Z4134⟩,⟨(R u21 Z1049 21),(R Z2222 u123 123),Z3784,(R u21 Z1049 21)⟩⟩,⟨⟨Z164,Z1422,(R u116 (R u114 Z2687 114) 116),Z3969⟩,⟨Z520,Z1659,(R u110 Z3204 110),Z4051⟩,⟨Z812,(R u101 Z1986 101),Z3515,Z4157⟩,⟨(R u85 Z1104 85),(R u110 Z2375 110),Z3864,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1180,Z2415,(R Z3914 u56 56)⟩,⟨(R Z326 u5 5),Z1500,Z2803,Z3994⟩,⟨Z558,Z1774,Z3301,Z4092⟩,⟨(R u114 Z929 114),Z2047,Z3619,(R u114 Z929 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3933⟩,⟨(R u1 Z408 1),(R Z1550 u96 96),Z2858,Z4016⟩,⟨Z618,Z1825,Z3335,(R Z4110 u56 56)⟩,⟨Z985,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3670,Z985⟩⟩,⟨⟨Z141,Z1358,(R u116 Z2630 116),Z3956⟩,⟨Z499,Z1596,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4036⟩,⟨(R u110 Z717 110),(R u37 Z1908 37),Z3451,Z4138⟩,⟨(R u85 Z1062 85),(R u110 (R u101 Z2311 101) 110),Z3810,(R u85 Z1062 85)⟩⟩,⟨⟨Z176,Z1430,(R u116 Z2692 116),Z3975⟩,⟨Z538,(R u101 (R u65 Z1698 65) 101),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4056⟩,⟨(R Z827 u96 96),(R u101 Z1997 101),Z3525,Z4161⟩,⟨(R u85 Z1110 85),Z2385,Z3874,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1196 32),Z2420,Z3918⟩,⟨Z335,(R u32 Z1511 32),(R Z2829 u56 56),Z4003⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1788,(R Z3315 u96 96),(R Z4096 u56 56)⟩,⟨Z945,Z2054,Z3639,Z945⟩⟩,⟨⟨(R u1 Z91 1),Z1288,(R Z2486 u108 108),Z3937⟩,⟨Z455,(R u32 Z1557 32),(R u121 Z2939 121),Z4021⟩,⟨Z657,(R Z1866 u108 108),Z3352,Z4124⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3721,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨Z152,(R (R Z1366 u28 28) u59 59),(R u116 (R u114 Z2676 114) 116),Z3960⟩,⟨(R u106 Z505 106),(R Z1600 u96 96),(R u121 Z3143 121),Z4041⟩,⟨Z771,(R u110 (R u101 Z1939 101) 110),Z3488,Z4149⟩,⟨(R u85 Z1068 85),(R u110 (R u106 Z2361 106) 110),Z3825,(R u85 Z1068 85)⟩⟩,⟨⟨Z180,(R Z1442 u96 96),(R u101 (R u85 Z2736 85) 101),Z3979⟩,⟨Z543,Z1725,Z3251,(R Z4061 u56 56)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2009,Z3566,Z4165⟩,⟨(R u21 Z1130 21),Z2389,Z3883,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1156 85),Z2399,Z3900⟩,⟨Z191,(R u85 Z1475 85),(R u114 Z2790 114),Z3984⟩,⟨Z548,(R u114 (R u106 Z1755 106) 114),(R Z3263 u123 123),Z4080⟩,⟨Z883,Z2026,Z3579,Z883⟩⟩,⟨⟨(R u1 Z45 1),Z1220,Z2427,Z3923⟩,⟨Z400,(R u32 Z1516 32),Z2842,(R Z4009 u56 56)⟩,⟨Z599,Z1808,Z3321,Z4101⟩,⟨Z970,(R u121 (R u106 Z2093 106) 121),Z3656,Z970⟩⟩,⟨⟨(R u65 Z117 65),Z1328,(R (R u114 Z2592 114) u122 122),Z3943⟩,⟨(R Z484 u42 42),(R u32 Z1562 32),(R u121 Z2944 121),Z4028⟩,⟨Z671,(R u101 Z1894 101),Z3427,Z4130⟩,⟨(R u116 Z1022 116),(R (R Z2219 u108 108) u123 123),Z3762,(R u116 Z1022 116)⟩⟩,⟨⟨Z160,(R Z1391 u123 123),(R u116 (R u114 Z2684 114) 116),Z3965⟩,⟨Z517,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u110 Z3192 110),Z4047⟩,⟨Z805,(R u37 Z1969 37),Z3510,(R Z4154 u56 56)⟩,⟨(R u21 Z1078 21),(R u110 (R u106 Z2372 106) 110),Z3861,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1168 85),Z2412,Z3909⟩,⟨Z287,(R u85 Z1490 85),(R u114 Z2796 114),Z3991⟩,⟨Z555,Z1770,Z3295,Z4086⟩,⟨(R u114 Z924 114),Z2043,Z3616,(R u114 Z924 114)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1230 u96 96),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3928⟩,⟨Z404,Z1544,Z2852,Z4013⟩,⟨(R Z615 u108 108),Z1814,Z3327,Z4107⟩,⟨Z981,(R u121 Z2106 121),Z3663,Z981⟩⟩,⟨⟨(R u65 Z128 65),(R Z1339 u122 122),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3951⟩,⟨(R u106 Z492 106),Z1591,(R u58 (R u57 Z2953 57) 58),Z4032⟩,⟨Z705,(R u101 (R Z1904 u69 69) 101),Z3436,Z4135⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u110 (R u101 Z2304 101) 110),Z3787,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z172,Z1423,(R u116 (R u114 Z2688 114) 116),Z3971⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),(R Z3206 u122 122),Z4052⟩,⟨Z814,(R u101 Z1987 101),Z3517,Z4158⟩,⟨(R u85 Z1105 85),(R u110 Z2379 110),Z3866,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1182,Z2416,Z3915⟩,⟨Z331,(R u32 Z1501 32),Z2806,Z3997⟩,⟨Z559,Z1775,Z3304,Z4093⟩,⟨Z930,Z2048,Z3620,Z930⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R u110 Z2465 110),Z3934⟩,⟨(R u1 Z417 1),Z1553,(R u116 Z2903 116),Z4017⟩,⟨Z645,(R (R Z1839 u44 44) u52 52),Z3337,Z4111⟩,⟨Z988,Z2170,Z3689,Z988⟩⟩,⟨⟨Z149,(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z2646 u123 123),(R Z3957 u56 56)⟩,⟨(R u106 Z500 106),Z1597,(R u121 Z3132 121),Z4037⟩,⟨Z724,(R u37 Z1911 37),Z3452,Z4139⟩,⟨(R u85 Z1064 85),(R u101 Z2313 101),Z3816,(R u85 Z1064 85)⟩⟩,⟨⟨Z177,Z1434,Z2700,Z3976⟩,⟨Z539,(R u101 (R u65 Z1703 65) 101),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4058⟩,⟨(R Z829 u96 96),(R u101 Z1998 101),Z3545,(R Z4162 u56 56)⟩,⟨(R u85 Z1111 85),Z2386,Z3875,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 Z1199 32),Z2421,Z3919⟩,⟨Z336,(R u32 Z1512 32),(R Z2830 u56 56),Z4004⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1796,(R Z3316 u96 96),Z4097⟩,⟨Z946,Z2056,Z3641,Z946⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1309 u25 25) u28 28),(R u121 (R u114 Z2516 114) 121),Z3938⟩,⟨Z459,(R u32 Z1558 32),(R u121 Z2940 121),Z4022⟩,⟨Z660,(R u37 (R Z1888 u5 5) 37),Z3359,Z4126⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3722,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨Z155,Z1375,(R u116 (R u114 Z2677 114) 116),Z3961⟩,⟨Z512,(R Z1601 u96 96),(R u121 Z3144 121),Z4043⟩,⟨Z773,(R u110 (R u101 Z1940 101) 110),Z3495,(R Z4150 u56 56)⟩,⟨(R u85 Z1069 85),(R u110 (R u106 Z2362 106) 110),Z3830,(R u85 Z1069 85)⟩⟩,⟨⟨Z181,(R Z1445 u96 96),(R u101 (R u85 Z2742 85) 101),Z3980⟩,⟨Z544,(R (R Z1737 u42 42) u50 50),(R Z3258 u123 123),Z4062⟩,⟨(R u85 (R u65 Z862 65) 85),Z2011,Z3572,Z4166⟩,⟨(R u21 Z1131 21),Z2390,Z3886,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1157 85),Z2401,Z3905⟩,⟨Z284,(R u85 Z1481 85),(R u114 Z2792 114),Z3985⟩,⟨Z550,(R u114 Z1757 114),Z3291,Z4083⟩,⟨(R Z908 u50 50),Z2029,Z3613,(R Z908 u50 50)⟩⟩,⟨⟨(R u65 Z62 65),Z1224,Z2428,Z3924⟩,⟨Z401,Z1532,Z2849,(R Z4010 u56 56)⟩,⟨Z612,Z1809,Z3322,Z4102⟩,⟨Z971,(R u121 (R u106 Z2096 106) 121),Z3658,Z971⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),Z2594,Z3945⟩,⟨Z488,(R u32 Z1563 32),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4029⟩,⟨(R Z692 u16 16),(R u101 Z1895 101),Z3432,Z4131⟩,⟨(R u116 Z1033 116),(R (R Z2220 u108 108) u123 123),Z3763,(R u116 Z1033 116)⟩⟩,⟨⟨Z161,(R Z1392 u123 123),(R u116 (R u114 Z2685 114) 116),Z3967⟩,⟨Z518,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z3193,Z4048⟩,⟨Z808,(R u37 Z1972 37),Z3512,(R Z4155 u56 56)⟩,⟨(R u21 Z1080 21),(R u110 (R u106 Z2373 106) 110),Z3862,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),Z2413,Z3911⟩,⟨Z288,(R u85 Z1493 85),(R u114 Z2797 114),Z3992⟩,⟨Z556,Z1771,Z3296,Z4089⟩,⟨(R u114 Z927 114),Z2044,Z3617,(R u114 Z927 114)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1232 u96 96),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3930⟩,⟨Z405,Z1545,Z2855,Z4014⟩,⟨(R Z616 u108 108),Z1817,Z3328,Z4108⟩,⟨Z982,(R u110 (R u106 Z2150 106) 110),Z3665,Z982⟩⟩,⟨⟨(R u65 Z129 65),(R Z1340 u122 122),(R (R Z2619 u52 52) u59 59),Z3952⟩,⟨(R u106 Z495 106),Z1592,Z3052,Z4033⟩,⟨(R u110 Z713 110),Z1905,Z3437,Z4136⟩,⟨(R u85 Z1060 85),(R u110 (R u101 Z2307 101) 110),Z3789,(R u85 Z1060 85)⟩⟩,⟨⟨Z174,Z1424,(R u116 (R u114 Z2689 114) 116),Z3972⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),Z3211,Z4053⟩,⟨Z821,(R u101 Z1995 101),Z3521,Z4159⟩,⟨(R u85 Z1106 85),Z2382,Z3868,(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1187 32),Z2417,Z3916⟩,⟨Z332,(R u32 Z1503 32),Z2823,Z3998⟩,⟨Z565,Z1782,(R Z3313 u96 96),Z4094⟩,⟨Z936,Z2049,Z3632,Z936⟩⟩,⟨⟨Z88,(R u121 Z1274 121),(R u110 Z2476 110),Z3935⟩,⟨(R u65 Z434 65),(R u32 Z1554 32),(R u116 Z2904 116),Z4018⟩,⟨Z647,(R (R Z1842 u44 44) u52 52),Z3339,Z4112⟩,⟨Z989,Z2188,Z3716,Z989⟩⟩,⟨⟨Z150,(R (R (R Z1364 u25 25) u28 28) u59 59),(R u116 (R u114 Z2674 114) 116),Z3958⟩,⟨(R u106 Z501 106),Z1598,(R u121 Z3137 121),Z4038⟩,⟨Z756,(R u110 (R u101 Z1933 101) 110),Z3454,Z4140⟩,⟨(R u85 Z1065 85),(R u101 Z2322 101),Z3820,(R u85 Z1065 85)⟩⟩,⟨⟨Z178,Z1436,(R u37 (R u21 Z2710 21) 37),(R Z3977 u56 56)⟩,⟨Z541,(R u101 (R u65 Z1704 65) 101),(R (R Z3236 u59 59) u64 64),Z4059⟩,⟨Z830,(R u101 Z1999 101),Z3546,(R Z4163 u56 56)⟩,⟨(R u85 Z1112 85),Z2387,Z3880,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1205 u56 56),Z2424,Z3920⟩,⟨(R Z352 u69 69),(R u32 Z1513 32),Z2837,Z4006⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1798,Z3317,Z4098⟩,⟨Z954,Z2057,Z3651,Z954⟩⟩,⟨⟨(R u1 Z103 1),Z1319,(R u116 (R u114 Z2579 114) 116),Z3939⟩,⟨Z460,(R u32 Z1559 32),(R u121 Z2941 121),Z4024⟩,⟨(R Z666 u69 69),(R u101 Z1889 101),Z3388,Z4127⟩,⟨(R (R Z1015 u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3756,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨Z156,Z1381,(R u116 Z2679 116),Z3962⟩,⟨Z513,(R Z1603 u96 96),Z3155,Z4044⟩,⟨Z775,Z1958,Z3496,Z4151⟩,⟨(R u85 Z1073 85),(R u110 (R u106 Z2366 106) 110),Z3854,(R u85 Z1073 85)⟩⟩,⟨⟨Z182,(R Z1446 u96 96),(R u101 (R u85 Z2745 85) 101),Z3981⟩,⟨Z545,(R u106 Z1749 106),(R Z3259 u123 123),Z4063⟩,⟨(R u85 (R u65 Z868 65) 85),Z2016,Z3575,Z4167⟩,⟨(R u21 Z1133 21),Z2391,Z3896,(R u21 Z1133 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
