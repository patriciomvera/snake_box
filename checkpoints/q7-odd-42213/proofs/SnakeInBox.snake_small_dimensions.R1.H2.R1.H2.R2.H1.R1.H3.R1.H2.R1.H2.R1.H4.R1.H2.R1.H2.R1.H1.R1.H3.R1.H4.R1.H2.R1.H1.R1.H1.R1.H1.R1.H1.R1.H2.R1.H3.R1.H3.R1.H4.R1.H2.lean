import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s2693848 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387141674136125476) (lf 136354006221012) (lf 3522871)) (node (lf 113811198713999) (lf 516127) (lf 141302345490653) (lf 3457393)) (node (lf 811043) (lf 127007486173319) (lf 892973) (lf 12886237248)) (node (lf 1532079) (lf 663629) (lf 208914457788476) (lf 16644595832))) (node (node (lf 2483200005) (lf 20804255794) (lf 53332555817045) (lf 3457353)) (node (lf 14161240211) (lf 106115557171377) (lf 15504023779) (lf 3539321)) (node (lf 99517145063557) (lf 1925325) (lf 131407344681134) (lf 16644333688)) (node (lf 11611185293) (lf 14698586323) (lf 3252619) (lf 15033262176))) (node (node (lf 9597689991) (lf 12550824091) (lf 123709890978005) (lf 3408215)) (node (lf 116558232961156) (lf 1614019) (lf 1612349146651181126) (lf 3539327)) (node (lf 127005338443943) (lf 14832771277) (lf 2023603) (lf 116560312827956)) (node (lf 16040452263) (lf 117112149942421) (lf 3522847) (lf 16040452263))) (node (node (lf 73733) (lf 499757) (lf 123710025195735) (lf 3309923)) (node (lf 1288081174635470874) (lf 125907840311429) (lf 128108541542568) (lf 98966650126366)) (node (lf 101716705222823) (lf 7449731087) (lf 141303956300009) (lf 15772155968)) (node (lf 106114751783057) (lf 119311441748167) (lf 3195179) (lf 106114751783057)))) (node (node (node (lf 1204357) (lf 101716973740181) (lf 6376104027) (lf 3440961)) (node (lf 7674566190327676371080) (lf 105565935583406) (lf 141302345474257) (lf 3359091)) (node (lf 1859747) (lf 5436399685) (lf 130307497500845) (lf 14228414548)) (node (lf 1053944579064430754) (lf 6510223377) (lf 25636487262) (lf 126458065109076))) (node (node (lf 10000343173) (lf 106115288703145) (lf 6241869909) (lf 3195211)) (node (lf 3556941843) (lf 141300197695665) (lf 1603340847750594596) (lf 3391869)) (node (lf 125906229436549) (lf 1794243) (lf 7315529777) (lf 13087604776)) (node (lf 15906218125) (lf 8043744303020015894674) (lf 3416479) (lf 15301697636))) (node (node (lf 10134610055) (lf 4362575931) (lf 53332690034775) (lf 3539287)) (node (lf 117657878806662) (lf 1613893) (lf 128108608413863) (lf 105562780467216)) (node (lf 1035923583015338118) (lf 15906480325) (lf 1728691) (lf 126455917625396)) (node (lf 1450033) (lf 990910679573217476) (lf 3326245) (lf 1450033))) (node (node (lf 2751602697) (lf 103916332548268) (lf 123710025097375) (lf 3457381)) (node (lf 8191210140627843104918) (lf 1630279) (lf 893035) (lf 117658348077086)) (node (lf 128105521160357) (lf 16040730831) (lf 141303956054201) (lf 14362001475)) (node (lf 864788446912544936) (lf 118211661586583) (lf 3178801) (lf 864788446912544936)))) (node (node (node (lf 1335431) (lf 103915996881045) (lf 14967087323) (lf 3547567)) (node (lf 7674638256168252833928) (lf 175926223028284) (lf 8302034753247350751392) (lf 3539315)) (node (lf 29139809902597) (lf 1477224662940811272) (lf 7449927759) (lf 15033720928)) (node (lf 7315267629) (lf 114912791199888) (lf 210014103650366) (lf 123159664394326))) (node (node (lf 13221601413) (lf 105565532881064) (lf 6510321749) (lf 3359055)) (node (lf 696341) (lf 9445602264933595480224) (lf 1062977070778040516) (lf 3506557)) (node (lf 3154452519) (lf 5436448837) (lf 202317522141232) (lf 125355600674856)) (node (lf 7449485359) (lf 46734814781461) (lf 3383707) (lf 15772467302))) (node (node (lf 13355901063) (lf 35738221977645) (lf 6510338127) (lf 3318163)) (node (lf 18790645768) (lf 6778691653) (lf 8781695141208057757862) (lf 123154966773776)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 16577781975) (lf 12885450816)) (node (lf 3288703017) (lf 990910679573102740) (lf 3326247) (lf 3288703017))) (node (node (lf 92368171745412) (lf 4362592303) (lf 1008928926708908190) (lf 3408231)) (node (lf 106113677910161) (lf 6912925767) (lf 1958123) (lf 10604077086)) (node (lf 8560118009301034123400) (lf 16040845519) (lf 1153058410315055288) (lf 15301640259)) (node (lf 1466419) (lf 9076770979996205891734) (lf 3424565) (lf 1466419)))) (node (node (node (lf 873787397950718084) (lf 846776247694688404) (lf 14967070875) (lf 3342663)) (node (lf 14161191059) (lf 106115691421873) (lf 9445746396616225063072) (lf 3424633)) (node (lf 88255274378863047984037892) (lf 12175328519692063703106) (lf 7449927759) (lf 15436374118)) (node (lf 12685025453) (lf 5704933395) (lf 3162371) (lf 15772336214))) (node (node (lf 1105927) (lf 12685107355) (lf 6241820749) (lf 3473749)) (node (lf 5704687637) (lf 565315) (lf 1062977070777794724) (lf 3408255)) (node (lf 6912598055) (lf 6241755205) (lf 679987) (lf 136350717116456)) (node (lf 11879702695) (lf 1531270608053633044) (lf 3473689) (lf 11879702695))) (node (node (lf 2751537159) (lf 4362575917) (lf 6376054863) (lf 3473761)) (node (lf 4093861909) (lf 55531042021381) (lf 136904835916005) (lf 15771762704)) (node (lf 1333091880732491784) (lf 7449747535) (lf 3080313) (lf 123158187999296)) (node (lf 4362477585) (lf 188022797295698) (lf 3457321) (lf 4362477585))) (node (node (lf 96216999387271) (lf 4362592287) (lf 193520556818524) (lf 3539303)) (node (lf 105563922088080) (lf 56630687883271) (lf 893029) (lf 11275624488)) (node (lf 1417379) (lf 6510223439) (lf 7315628093) (lf 1925187)) (node (lf 12550840499) (lf 136903762043093) (lf 3408183) (lf 12550840499))))) (node (node (node (node (lf 155655) (lf 1387141674136125460) (lf 136354476007638) (lf 3350935)) (node (lf 96217938911367) (lf 4228243487) (lf 141302345490649) (lf 3482023)) (node (lf 1351843) (lf 127008023044231) (lf 7315497005) (lf 1335363)) (node (lf 1925295) (lf 6510223437) (lf 208914457788476) (lf 117661971955796))) (node (node (lf 4630683653) (lf 20804157478) (lf 6510321755) (lf 3490121)) (node (lf 7748434236364146507923) (lf 106115557105825) (lf 1876069) (lf 3187075)) (node (lf 125906229469349) (lf 1695939) (lf 7449976913) (lf 98967321215016)) (node (lf 15906218149) (lf 14295916691) (lf 3293443) (lf 15772418144))) (node (node (lf 10134560903) (lf 16845856923) (lf 123709890928845) (lf 3424599)) (node (lf 118208171532435) (lf 1630403) (lf 1612349146651181094) (lf 10939924496)) (node (lf 127004935774343) (lf 15906513101) (lf 2056371) (lf 117659824472116)) (node (lf 16040583343) (lf 121510599237829) (lf 3178789) (lf 16040583343))) (node (node (lf 2751537157) (lf 106115557187765) (lf 123710025195679) (lf 3375461)) (node (lf 122606352326807) (lf 125908377182341) (lf 136355080093864) (lf 105563719991326)) (node (lf 128104984289447) (lf 100949364644900102929432590) (lf 141303956299961) (lf 136352327729216)) (node (lf 106114751766697) (lf 122610110881991) (lf 3244331) (lf 106114751766697)))) (node (node (node (lf 1335429) (lf 103915996995749) (lf 6241869907) (lf 3473729)) (node (lf 7674638247921714299016) (lf 1581121) (lf 141302345474209) (lf 3391859)) (node (lf 1351717) (lf 4765294601) (lf 130307833036972) (lf 14362001443)) (node (lf 1417261) (lf 123709085573265) (lf 25636487230) (lf 14227955796))) (node (node (lf 11074084997) (lf 136902151184565) (lf 761947) (lf 3244363)) (node (lf 5704425491) (lf 7121298999747529801888) (lf 1603336999258325028) (lf 3416479)) (node (lf 6641602578041397330052) (lf 1925339) (lf 202317522370640) (lf 116559507521576)) (node (lf 1433647) (lf 1744981) (lf 3449251) (lf 15772450916))) (node (node (lf 11208351879) (lf 4362575931) (lf 6510338139) (lf 3391835)) (node (lf 18790645768) (lf 5704884293) (lf 127008828350631) (lf 13087408144)) (node (lf 1384489) (lf 13758931085) (lf 1126035161941164210) (lf 12080472116)) (node (lf 3288719401) (lf 990910679573217428) (lf 3211559) (lf 3288719401))) (node (node (lf 335881) (lf 1564735) (lf 122610245099679) (lf 3506533)) (node (lf 8191210140627843104910) (lf 5839118407) (lf 909419) (lf 123155906297886)) (node (lf 128104447385737) (lf 14966972615) (lf 136904835801273) (lf 14362894422)) (node (lf 797232803100295312) (lf 9076798002144061571270) (lf 3211569) (lf 797232803100295312)))) (node (node (node (lf 1597575) (lf 846777897163571364) (lf 14832853203) (lf 3178821)) (node (lf 10134659219) (lf 1441187619047702576) (lf 9445746397716005191840) (lf 3252619)) (node (lf 55528894308389) (lf 180324605132808) (lf 7449927727) (lf 15301640227)) (node (lf 4094009381) (lf 1728595) (lf 141303956119745) (lf 125358687682646))) (node (node (lf 11074183301) (lf 1531963) (lf 6510321741) (lf 3375445)) (node (lf 3556941829) (lf 9445602264933327044768) (lf 1062977070778040484) (lf 3539325)) (node (lf 56628003282983) (lf 6241787981) (lf 202317387923504) (lf 126455112319016)) (node (lf 4228243495) (lf 51132995510293) (lf 3375385) (lf 136354877866086))) (node (node (lf 13356032135) (lf 4362575925) (lf 6510338079) (lf 3375457)) (node (lf 2293768) (lf 5704818693) (lf 9076843046387410583718) (lf 125353990062096)) (node (lf 1333091880732508196) (lf 1695823) (lf 2039929) (lf 13087801408)) (node (lf 4362477613) (lf 1761367) (lf 3375401) (lf 4362477613))) (node (node (lf 94567664820356) (lf 4362592287) (lf 1004422578034032798) (lf 3424615)) (node (lf 123705863954577) (lf 5839052807) (lf 1925347) (lf 15771877406)) (node (lf 8560118009301034107016) (lf 16040714383) (lf 1121531562716496056) (lf 15302418532)) (node (lf 434227) (lf 9076798002144061472918) (lf 3506485) (lf 434227)))) (node (node (node (lf 1089541) (lf 846777897163456660) (lf 14698569883) (lf 3375433)) (node (lf 10403111059) (lf 141300197744829) (lf 1859683) (lf 3449251)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 7449927727) (lf 1335403)) (node (lf 11879686285) (lf 6107619411) (lf 3187075) (lf 136353804124246))) (node (node (lf 2617319431) (lf 16845873339) (lf 6241820749) (lf 3490133)) (node (lf 117110136283283) (lf 581699) (lf 1892455) (lf 3441023)) (node (lf 6912532487) (lf 7315497029) (lf 203416228479026) (lf 105565196386356)) (node (lf 16040468655) (lf 1531274456545656852) (lf 3490073) (lf 16040468655))) (node (node (lf 73735) (lf 532541) (lf 6376054815) (lf 3490145)) (node (lf 6241624091) (lf 97926681115943859833552900) (lf 128108608659625) (lf 136349106503696)) (node (lf 97318121824421) (lf 6375989319) (lf 3080313) (lf 125357211287616)) (node (lf 91880723694654925561987088) (lf 188022327492678) (lf 3506473) (lf 91880723694654925561987088))) (node (node (lf 113809185431687) (lf 516155) (lf 1585320401457348688) (lf 3375473)) (node (lf 303139) (lf 98531217821735768159698950) (lf 7315693645) (lf 12080021539)) (node (lf 1532077) (lf 663631) (lf 25502253148) (lf 1597547)) (node (lf 12148170899) (lf 136904298930391) (lf 3424567) (lf 12148170899))))) (node (node (node (node (lf 9518817198302440767492) (lf 1387137825643986964) (lf 136354476007636) (lf 3375425)) (node (lf 113811198828687) (lf 106115691405471) (lf 123710025179297) (lf 3506545)) (node (lf 1368227) (lf 963883583311200390) (lf 7315693645) (lf 1597603)) (node (lf 1532067) (lf 794705) (lf 208914457788476) (lf 123159530176596))) (node (node (lf 4630814725) (lf 20804255782) (lf 6510321755) (lf 3539273)) (node (lf 1220629) (lf 141300197728433) (lf 59930162274341) (lf 3219847)) (node (lf 125905424130181) (lf 1794255) (lf 7449976881) (lf 105564391079976)) (node (lf 12684992653) (lf 14698602707) (lf 3326211) (lf 136354475212896))) (node (node (lf 11208302727) (lf 1548349) (lf 123160135155916) (lf 3473751)) (node (lf 118208171532423) (lf 1728707) (lf 1612345298024710182) (lf 92368640737296)) (node (lf 127005338427527) (lf 14027432077) (lf 1859795) (lf 123157382692916)) (node (lf 16040452239) (lf 119311307415701) (lf 3227941) (lf 16040452239))) (node (node (lf 2751602697) (lf 106115557138605) (lf 123710025162959) (lf 3391845)) (node (lf 7010483411371519295630) (lf 954875284410613892) (lf 136355080077480) (lf 13087522846)) (node (lf 128105521160359) (lf 14027448519) (lf 141303956185305) (lf 14227767363)) (node (lf 106114751766673) (lf 119311441649815) (lf 3309867) (lf 106114751766673)))) (node (node (node (lf 1597573) (lf 103916265447573) (lf 6376087635) (lf 3506497)) (node (lf 7674638256168252850316) (lf 35738356260913) (lf 141302345441441) (lf 3424627)) (node (lf 29140078370853) (lf 180325276237892) (lf 1957999) (lf 14362632278)) (node (lf 3288703013) (lf 123709085556881) (lf 25636356158) (lf 15772319828))) (node (node (lf 13221568645) (lf 136901614280873) (lf 53332555767885) (lf 3293515)) (node (lf 172037) (lf 9445602264933595545776) (lf 1603340847750348836) (lf 3441021)) (node (lf 8412490009117514285188) (lf 1053962173398220994) (lf 202317522370608) (lf 117659019165736)) (node (lf 3288719399) (lf 51132995625029) (lf 3514795) (lf 136354743648356))) (node (node (lf 13355835527) (lf 4094124085) (lf 53332690001999) (lf 3211615)) (node (lf 18790645768) (lf 6778626117) (lf 9076870068535266394310) (lf 116557896908816)) (node (lf 26940786663461) (lf 15906611405) (lf 16712130791) (lf 15772057652)) (node (lf 4362477615) (lf 972894631594852500) (lf 3227943) (lf 4362477615))) (node (node (lf 92918464454791) (lf 4362592315) (lf 122609976598687) (lf 3539301)) (node (lf 8191210140627843072142) (lf 6912860231) (lf 876643) (lf 125354929586206)) (node (lf 6789194545579406164104) (lf 16040714439) (lf 1153058410315186392) (lf 15033172035)) (node (lf 864788446912512144) (lf 8191327264458147414166) (lf 3375413) (lf 864788446912512144)))) (node (node (node (lf 1335443) (lf 846777897163571348) (lf 16846135515) (lf 3211591)) (node (lf 10403094675) (lf 175926223028272) (lf 9445746397716005126304) (lf 3375481)) (node (lf 55528088969221) (lf 180325276237832) (lf 909391) (lf 15302156388)) (node (lf 7315234853) (lf 5839167571) (lf 17249009888) (lf 126458199326806))) (node (node (lf 13221666949) (lf 4228358203) (lf 6510321741) (lf 3391829)) (node (lf 5704425477) (lf 9445602263833815416992) (lf 1044961022799544484) (lf 3359103)) (node (lf 2751782919) (lf 7315529805) (lf 811091) (lf 11275165736)) (node (lf 7449468967) (lf 1531274456545771588) (lf 3408153) (lf 16643981419))) (node (node (lf 1122313) (lf 4362575925) (lf 6376087639) (lf 3408225)) (node (lf 18790645768) (lf 6778560517) (lf 9076870068535266164902) (lf 126453501706256)) (node (lf 1333088032240467976) (lf 5436465223) (lf 3080313) (lf 116561118134336)) (node (lf 4362477609) (lf 52232641470535) (lf 3408169) (lf 4362477609))) (node (node (lf 112161729912964) (lf 532543) (lf 1843297) (lf 3457383)) (node (lf 123708011454623) (lf 6912794631) (lf 2056427) (lf 136350046027806)) (node (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 1153058409375531192) (lf 15435874371)) (node (lf 483379) (lf 9076798001593970114710) (lf 3522869) (lf 483379)))) (node (node (node (lf 2483101701) (lf 4228276263) (lf 16846119067) (lf 3408201)) (node (lf 12013723795) (lf 106115691389105) (lf 6913040483) (lf 3473785)) (node (lf 99517413531813) (lf 1679555) (lf 131407143362735) (lf 1925283)) (node (lf 15906250925) (lf 5839151123) (lf 3195139) (lf 125359358771296))) (node (node (lf 4764803079) (lf 12819325083) (lf 761941) (lf 3539285)) (node (lf 117110136283269) (lf 680003) (lf 56631493189671) (lf 3473791)) (node (lf 88859811084653856798556166) (lf 7315628109) (lf 2023651) (lf 12080144436)) (node (lf 12819226791) (lf 121510330785989) (lf 3522841) (lf 12819226791))) (node (node (lf 2751537159) (lf 4094074925) (lf 6375989279) (lf 3514795)) (node (lf 1279072875734794252) (lf 125908377247941) (lf 136904835915945) (lf 10940039198)) (node (lf 101716168335525) (lf 7449731143) (lf 3080313) (lf 126456722931776)) (node (lf 106114751783081) (lf 188022797295686) (lf 3522857) (lf 106114751783081))) (node (node (lf 96217938927759) (lf 4228341791) (lf 193520556818512) (lf 3408241)) (node (lf 319523) (lf 127008023109831) (lf 7315693613) (lf 12080930868)) (node (lf 1925293) (lf 6510223439) (lf 25502253116) (lf 1925315)) (node (lf 837768498751226002) (lf 136904298930389) (lf 3473719) (lf 837768498751226002))))) (node (node (node (node (lf 1106053) (lf 101716973740197) (lf 1794139) (lf 3408193)) (node (lf 927837190414786694) (lf 106115691307167) (lf 141302345490593) (lf 3539313)) (node (lf 1466531) (lf 1035941177349128326) (lf 7315693613) (lf 14227767331)) (node (lf 1925307) (lf 663569) (lf 7449862207) (lf 125358553464916))) (node (node (lf 9463472261) (lf 170428463464486) (lf 6241869909) (lf 3162443)) (node (lf 172051) (lf 141300197728417) (lf 1603340847750594628) (lf 3375485)) (node (lf 125906229502117) (lf 1925327) (lf 7449747505) (lf 11274838056)) (node (lf 15906349229) (lf 14430134419) (lf 3350935) (lf 126459138850916))) (node (node (lf 13355786375) (lf 35738222026805) (lf 1826911) (lf 3490135)) (node (lf 86871553228934) (lf 1859779) (lf 1612349146650951718) (lf 98965710602256)) (node (lf 783718705347707014) (lf 14832738501) (lf 1859763) (lf 125356405981236)) (node (lf 8781505959783715618958) (lf 121510330671253) (lf 3309861) (lf 8781505959783715618958))) (node (node (lf 139273) (lf 105565801365676) (lf 123710025162911) (lf 3424613)) (node (lf 8191075032088930599054) (lf 1026932878448541828) (lf 1925227) (lf 116558836432926)) (node (lf 128104984289445) (lf 14966989007) (lf 141303956185273) (lf 14228676692)) (node (lf 106114751733905) (lf 135804250415255) (lf 3326251) (lf 106114751733905)))) (node (node (node (lf 1204359) (lf 101716973625493) (lf 12765570287955625000986) (lf 3522881)) (node (lf 7674638256168252850312) (lf 1441187619047702576) (lf 9445746397716005191888) (lf 3506547)) (node (lf 55528357437477) (lf 1477224662940811272) (lf 909415) (lf 15033172003)) (node (lf 4094042157) (lf 123159329751244) (lf 210014103650366) (lf 136353669906516))) (node (node (lf 11074117765) (lf 136902151184553) (lf 6510321749) (lf 3342667)) (node (lf 434197) (lf 9445602264933595545760) (lf 128108474179749) (lf 3473789)) (node (lf 1368103) (lf 1679437) (lf 1657385143260282928) (lf 123156577386536)) (node (lf 4228259887) (lf 51132995624981) (lf 3547567) (lf 15435915366))) (node (node (lf 11208417415) (lf 499771) (lf 6510338135) (lf 3293535)) (node (lf 2293780) (lf 5167947781) (lf 9076870068535266394278) (lf 117657408552976)) (node (lf 26940786663433) (lf 15906480269) (lf 16712130775) (lf 136351522422836)) (node (lf 35737416605737) (lf 990909030104334484) (lf 3309863) (lf 35737416605737))) (node (node (lf 92918464454789) (lf 4362592315) (lf 1008928926708973774) (lf 3359079)) (node (lf 8191210140077751713934) (lf 5302181895) (lf 1941739) (lf 126454441230366)) (node (lf 8560118009301034123428) (lf 13893165199) (lf 1153058410315186360) (lf 15033983072)) (node (lf 864788446778294416) (lf 9076798002144061571222) (lf 3391797) (lf 864788446778294416)))) (node (node (node (lf 1597587) (lf 828761849185206420) (lf 16846151899) (lf 3227975)) (node (lf 12013707411) (lf 175926223011888) (lf 9445746397715736690848) (lf 3408249)) (node (lf 88253503491431971867082756) (lf 180325276221448) (lf 909359) (lf 15435874339)) (node (lf 7315365933) (lf 6107603027) (lf 17248813248) (lf 14362173526))) (node (node (lf 13221798021) (lf 4094124083) (lf 794717) (lf 3424597)) (node (lf 5704687637) (lf 1597507) (lf 1062975421309026468) (lf 3383707)) (node (lf 6912548903) (lf 5436448781) (lf 811059) (lf 15771959336)) (node (lf 7449600047) (lf 1531274456545771540) (lf 3424537) (lf 16644923512))) (node (node (lf 1140924423) (lf 4362575917) (lf 6376087583) (lf 3440993)) (node (lf 119859250946194) (lf 55531042086981) (lf 9076870067985174806694) (lf 9664552976)) (node (lf 1333091880732508168) (lf 6376005711) (lf 3080313) (lf 117660629778496)) (node (lf 3288670225) (lf 1540282755446358086) (lf 3424553) (lf 3288670225))) (node (node (lf 87420906365063) (lf 4362592303) (lf 1585320401457348688) (lf 3506535)) (node (lf 123708011454609) (lf 56630687948871) (lf 1941613) (lf 11274616867)) (node (lf 1433773) (lf 1712209) (lf 138004414546106) (lf 15436636262)) (node (lf 417811) (lf 123709622509781) (lf 3359031) (lf 417811)))) (node (node (node (lf 4630585349) (lf 170428463464486) (lf 1810525) (lf 3424585)) (node (lf 12013756563) (lf 141300197744817) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 125905692598437) (lf 1794253) (lf 131407344877742) (lf 16643981347)) (node (lf 12684992677) (lf 14430150867) (lf 3227907) (lf 126458870415456))) (node (node (lf 4765048839) (lf 16845889723) (lf 761933) (lf 3359063)) (node (lf 98966046916740) (lf 811075) (lf 61029808136231) (lf 3506559)) (node (lf 96218610196615) (lf 14027432133) (lf 2023635) (lf 13087703092)) (node (lf 11745419407) (lf 121510330785941) (lf 3391773) (lf 11745419407))) (node (node (lf 2751537157) (lf 499765) (lf 105784551419033653416149022) (lf 3539297)) (node (lf 1302559) (lf 117111747289221) (lf 136904835899561) (lf 92369580261406)) (node (lf 128104447402149) (lf 7449862223) (lf 3080313) (lf 12885778496)) (node (lf 97318524493969) (lf 1540282755446358086) (lf 3162411) (lf 97318524493969))) (node (node (lf 113810124972175) (lf 516143) (lf 193520556802128) (lf 3441009)) (node (lf 417827) (lf 118211393151111) (lf 893005) (lf 12885426211)) (node (lf 1433763) (lf 6510223437) (lf 25502122044) (lf 16643981379)) (node (lf 1482805) (lf 123159866687700) (lf 3506487) (lf 1482805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195a3dcc2730521 0x16323ddc5b70d36 0xe541ec47bd8502 0x16ac356857a8f7f) (w 0xb4425687c18cce 0x1aac33247c389f2 0xf723e3c67d0f8b 0x34c2d985b10c7e)) (q (w 0x7cc05b82028f93 0x1f3635b863e8f97 0x1adc2fb47cf8c36 0x8843e9c5b30fa3) (w 0x1f5605b81f3019e 0x1aa23ebc4530f79 0x1f6e32a87d98d56 0x1f7e23c87dd8af6))) (q (q (w 0x1f8602c805f0009 0x1f8e2a08547099d 0x22a3f2c50f0b15 0x1ee196807500f6) (w 0xf643f3c7cd0b65 0x1fae03380d30fd3 0x1fb62d586bb0b19 0x118c19647ef8c86)) (q (w 0x14e41ec47f188d2 0x1fd60f982208fe7 0xc1a3fbc395076d 0x1fe61f683ef0aa2) (w 0x1a9c3fdc6b70d69 0x1ffe3f783d88ffb 0xfb61f6853f07e5 0x19f21f9c0b10195)))) (q (q (q (w 0x14ac2bd88018fb2 0x201605782029007 0x201e14282870311 0x16fa404c49d0981) (w 0x1adc34a45bf8d56 0x156a405c5590d6a 0x195c406c5ab0d32 0x18fc35b8632901f)) (q (w 0x1bd407a87629023 0x1aac30348138f4a 0x205e3528628902b 0x1ad440cc6b70ca5) (w 0x14ea40ec47d1037 0x1632344c5b10d12 0x181440fc5b10d6a 0x208e34d85f09043))) (q (q (w 0x209633a86830c89 0x18fa413c6ab0c69 0x197432d48199032 0x17ba414c60d0cb7) (w 0x196c23d482b902a 0x1a6c31b482d8d7e 0x20c623383ee905f 0x18d42d4865508fd)) (q (w 0x16a434b855a9067 0x48c3d58188906b 0x163241bc103023a 0x2034304483984ea) (w 0xa5241ec2951077 0x1ad42d8883f8c0a 0x210e35b86a69083 0x622422c7d10c09))))) (q (q (q (q (w 0x113c23d4847823a 0x21260f1818888f7 0x7cc10288350bdd 0x212e13a8294906b) (w 0x7cc102483b9076 0x213e35b867a909b 0x18b2428c1230425 0x5d418c85e50ca2)) (q (w 0x21562a7857090a7 0x215e05d81fb0429 0x162242cc0bb0031 0x169c2f3436186c2) (w 0x1aac34b45e782ea 0x143c2c7485b8bde 0x217e304884a90bb 0x62430c6ab0bdd))) (q (q (w 0x18e23c0c7210f02 0x200a431c6690d06 0x219e27c88658a1e 0x18ea419c8330775) (w 0x8b42b7463b8cba 0x21ae34d869890d3 0x209c34b486d8c12 0x21c635b866e90df)) (q (w 0x17940ba48738cc6 0x213e42786b48bcb 0x213c2c548758a62 0x5c60a1817090ef) (w 0x21e620883470659 0x5ca43dc50d0b1d 0x1f9243ec1e3023a 0x1b9400c48419082)))) (q (q (q (w 0x6040fe46dd8dba 0x414117822b028e 0x21fe42282908dcb 0x15fc10188230d59) (w 0x7cc057843704be 0x220634d86ac9047 0xa4242cc0bd10b1 0x1ab42bf488384ea)) (q (w 0x21e41e548858b56 0x105c2bb4879879a 0x892443c1830302 0x1814444c5b10bee) (w 0x9d410f488b852a 0x223e3028290911b 0x15f421784f90f0d 0x21e43fc48918afe))) (q (q (w 0x9d443f821e8ff3 0x21fe12981f310f3 0xa4440ac8150d51 0x225635585d49127) (w 0x225e2eb869b0c11 0x11ba44cc3490a15 0x3b4072836b0832 0x226e22783d68833)) (q (w 0xfbc01a80930031 0x105420b83c90796 0x25c3fc4417873e 0xe7c11886e5013a) (w 0x51c0c08576812f 0xc323fcc105013b 0x1fb42fd489d8592 0x9d422787ed843e)))))) (q (q (q (q (q (w 0x228620f83c8913f 0x1aec451c69b0c85 0x20e4453c3d7114b 0x227e227889f0a72) (w 0x195c454c69b0c3d 0x17ea455c47d062a 0x22b635d85fb8d36 0x187c18a48af843e)) (q (w 0x1a4c2cf48b18b56 0x12d40d1850a9167 0x68c0b948b58962 0x175a0d1c50b033a) (w 0x22de33f85d78d36 0xf3a45cc53302a6 0x22cc31548bb883e 0x11da459c319000a))) (q (q (w 0x22fe21988bd8fba 0x11fc460c7db0afd 0x211e42382169187 0x802462c2e31169) (w 0x1aa42be48c783e6 0x18d4355861c9193 0x2336218847e9197 0x87a467c1f90311)) (q (w 0x7cc10f48d18a6e 0x235640d858c91a7 0x3b4073823d0511 0xa262d385a4847b) (w 0x5cc25a819d1131 0x67611681230966 0xed42d2c535094d 0x169e2d486350cca)))) (q (q (q (w 0x15da332c25b051d 0x15cc372854b083a 0x3b404d83e507d2 0x20b244cc05301d6) (w 0x191a46bc7d708a6 0x236e2ff88d98cba 0x11e246ec09b0191 0x237e31f85b10ca6)) (q (w 0x2386217839507ae 0x1fb2471c27511a5 0x12b2472c4530502 0xe1423e48e78226) (w 0x23ae3ed847e91d3 0xb443ad48ed8af6 0x23c61ca83d691df 0x954101882b0521))) (q (q (w 0x1d1c3ad80b703e6 0x23ce1c2847e9057 0x23d635485a90caa 0x13dc27c84b31055) (w 0x20ae21788f50af6 0x15b2460c8c108f1 0x75414a48f787f2 0x6e40b0814691f3)) (q (w 0x23f640a857c91f7 0x8bc3a1887f0ead 0x4bc0828147045a 0x1e4c089874291ff) (w 0x42c3ab84b30456 0x176c0ab815503aa 0xe1418a86230b5a 0x504396850b00d6))))) (q (q (q (q (w 0xc1418d88ff02ee 0x4bc17482c30f32 0x16b626484cb00a6 0xba41c2806b1155) (w 0x23fe46d82229157 0x113c480c1f307ba 0x113c455490385d2 0x8ac4818723120b)) (q (w 0x22ac3924903825e 0x113c09782e9113e 0x241e280857c9157 0x2322484c65311d1) (w 0x240c45548c98b52 0x1f642da49038b5a 0x243632e86229217 0x243e0ab83150bb6))) (q (q (w 0x15f2488c1d5070a 0x240439d49138a4a 0x8b4117844f113e 0x4bc17485ad1206) (w 0x1d0443f87548b5b 0x2406097822d045e 0x16f2481c1f110f1 0x245606a85bd8b5e)) (q (w 0x1ac09782e91221 0x1d02480c9010e56 0x1d5411589179046 0x15342d688f71202) (w 0x1ac18a45ad8992 0x24661c4847c9203 0x132448dc54d0add 0xb441dd45ad8b5a)))) (q (q (q (w 0x247e16883b4923b 0x20aa490c0b11239 0x8bc0ae873b04ea 0x132c264854d0ade) (w 0x248e41786ac9057 0xb24492c57b0776 0x249e25984b509ee 0x1ab42d586371239)) (q (w 0x13e42bd4929885e 0x249c3ad89291257 0x10bc265812f10fe 0x17c243fc4c9016e) (w 0x21fc41545f1910a 0x15bc0ae822f10d2 0x12415c4c90a9a 0xeda43fc5a10b3e))) (q (q (w 0x1ab429c85ab0c6e 0x17c62f8857f0406 0x24a61dd88cb061d 0x18d2496c5b501a9) (w 0xb441dd8155112a 0x24be0978154912b 0x2dc217825f0be1 0x24aa499c5ad1263)) (q (w 0x24d631b85ab0d5a 0x249c39882d10776 0x107405149378216 0x4a42a580190aee) (w 0x60c0c08207041e 0x15dc18f88b48147 0xdc372854b1273 0x28c118812b0012))))))) (q (q (q (q (q (q (w 0x51c0bb81810306 0xf841f2856f020a 0xb0c493856d07fe 0x132402984750a9a) (w 0x20ac21783ab0996 0x1ac44a40a38b5a 0x2442118c7230e8e 0x1cc43ad86e580d6)) (q (w 0x8c411587c3112b 0x153417480a30ade 0x20ac21784c9025e 0x249a051c9330b5a) (w 0x1ac4964231885e 0x1d1c11588949223 0x244449b4895825e 0xb441dd86350b52))) (q (q (w 0x42c118856f112a 0x13242a682e90146 0x16b4415842f0996 0x28e2d680b11266) (w 0xc4a118c27511f1 0xb443a345ad80d6 0x225619d857a9057 0x1cc247cc25b0521)) (q (w 0x187c186491185a2 0x1772496c6570b56 0x16bc30045dd8b5e 0x24de0fd80189267) (w 0x1cc249dc4f90e8d 0x9ac2c5493d89f2 0x24fe0e485250556 0x187c2d5865708fd)))) (q (q (q (w 0xe144a1c3151283 0x251e217806b128b 0x252603583850629 0x15ea426c0b71099) (w 0x12c427b894b91ea 0x14e4111494d885e 0x17dc31a83b5129f 0x194c32a85b10b52)) (q (w 0xb24217812f11e6 0x16bc2fa494d929a 0x17d61c288328b5f 0xe142d4861d0619) (w 0x24ec415857b0d52 0x1324174894d1046 0xb924a6c42f0996 0x12cc25a802d0692))) (q (q (w 0x152a4a8c123033a 0xe9c0fd831f013a 0x12cc01b801905ca 0x14c08282c30962) (w 0x51c0c08938813b 0xe9c0fd854b020a 0x153425a81290032 0x5dc2854939820a)) (q (w 0x254449c8349028e 0x14c08282c309de 0x25341d584cb0992 0xb94190809c9273) (w 0x12c425980370246 0x1534161894d1272 0x2761d584cb0992 0x5d249cc3850619))))) (q (q (q (q (w 0x248c1db45e38bc6 0x252449e49538af6 0x16ac30e86ad0af6 0x10bc31a86370b52) (w 0x18ae315831892ab 0x25541dd89471221 0x3c40434911885e 0x25414280ef0556)) (q (w 0x84c10a883702b6 0x21f40c4409583f6 0x84c10d81f90052 0x91404a80190242) (w 0x19542d486a91122 0xe1446b86ed08fe 0x10bc1d582d10f56 0x41423a85970456))) (q (q (w 0x25613181888053 0x24440a080290be9 0x8ac2b983e307ca 0xba4161894d0b2e) (w 0x132402984750a9a 0x274051842f05fa 0x48449b40298162 0x211a04ec21b042a)) (q (w 0x8ee27a85430476 0xa162d486a90afd 0x19641f2c6830d01 0x17d623f85330a87) (w 0x16d2340c2d10619 0x18722f7c5ef0d56 0x1f142ea46a98f8a 0xae0158070908f)))) (q (q (q (w 0x18820cfc19f0429 0x21f62dc86218d06 0x195c448c3851199 0x2c406a85b70b56) (w 0x27e04f81fc9223 0x20e20fec87d01a9 0xa5249bc5b10d6a 0x19c36249478c12)) (q (w 0x1eec23f494d80d6 0x10c423c495581aa 0x8943e980d292af 0x256641385b48fa7) (w 0x257606a895b8772 0x16662cd85990009 0x8922cdc0f11131 0x17dc11148998502))) (q (q (w 0x2dc06a495f8b62 0x18d41db496180d6 0x33a2d4c5b50b52 0x1a0c2ec49638162) (w 0xf6a4b2c5b90bb3 0xe5406789678fce 0x23fe47f83da92d3 0x2386174844f11c1)) (q (w 0xedc4b5c959019d 0x25be23a859692db 0x25bc11583ff0ae5 0xeac26484750a9a) (w 0x28c47089310e86 0xa1430340298052 0x34a498c88311c3 0x167e2d0859f0fc2)))))) (q (q (q (q (q (w 0x16da2d0c0f10555 0x29406745b78d36 0x9ce13982248fc3 0x1d5a47dc10511f5) (w 0x25c63aa83f91156 0x1cb24b9c2c30609 0xba417e86e58dca 0x3542f7820492eb)) (q (w 0x25e603080d492ef 0x14c4bdc105028d 0x25fe0f9822292fb 0x2606052841f0795) (w 0x11f2372c6e50ead 0x62496c385125a 0x15240fd83cf005a 0x4740cc821702e6))) (q (q (w 0x624c1c859013a 0x85c2a581210746 0x11144c188cf10b2 0xc1418d8325064e) (w 0x2742b9823b07f2 0x13242a68141045a 0x41402988590996 0x24f42be409d8586)) (q (w 0x18fc09485b10d4e 0xe4c1d1889b0032 0x15dc17482c30a96 0x1cdc1618859042e) (w 0xa9c076423b848a 0x1f5c41c86df0e4a 0xf7432185ab0d76 0x8ec0fd80c9089e)))) (q (q (q (w 0xdac1b7832505d2 0x8ee39682c3060a 0xf3c1ee841f11bd 0x7ec00c8037089e) (w 0x8ec10a821b0a92 0x1cb44be8181037a 0x1534174857307f2 0x14c42c84cb0992)) (q (w 0x27405182c3020a 0x253c1ed423b88ea 0xba444f872c8b57 0x1054481854a8c87) (w 0xf341a3825b065a 0xb0c17e839f0796 0x190c39b84cb025e 0x8ec2b4822b0e4a))) (q (q (w 0x2164097854d0146 0x274161810500a6 0xb8c25a40a388ea 0x8ac45586e48477) (w 0x11d404e812f05d2 0x239448286e88c87 0x165c15380d701d6 0x11d410b81f103f6)) (q (w 0xc141b5832510b2 0x235a372c56f0586 0x1ba444dc385086e 0xa9c06b80eb120a) (w 0xc942a583a30b2e 0x15bc161830506d6 0x6f432186e50416 0x11d40518181037e))))) (q (q (q (q (w 0x4bc02984c90996 0x16aa051c54d020a 0x28a105c5f70c7e 0xc1419281810aee) (w 0x28e02981830586 0xfe42b9822b04cd 0x5dc264854d0146 0x8ac2cb40a38302)) (q (w 0x153447b83f90ae6 0x25d231fc4c908ea 0xa409789711156 0x190e02982c3060a) (w 0xe8c10c80370031 0x21641e583d10a92 0xb0c08280530c86 0x18fc0518475013a))) (q (q (w 0xc9418d8475088a 0x14c161863f060a 0xdc22283ce8c87 0x86c2a481fb0032) (w 0xc94321822b042a 0x28c31f83050636 0xb0c082805310b2 0x1ac06940a388ea)) (q (w 0x51a321c5b30c7f 0x41423a809d0146 0x10dc498409d80a6 0x186c4a440a384b6) (w 0x2740a0872b05d2 0x75c48746e58052 0x166c366838500d6 0x4bc174878307c6)))) (q (q (q (w 0x8ac2b9878d0996 0x6043aa84c90a9a 0x50439581bd037e 0x16c435a87d70dce) (w 0xa404e80a30dca 0xba437285b10416 0x10dc476420b825e 0x25443c384f907c7)) (q (w 0xb0c0a383850f1a 0x13242658053020a 0x2761058029013a 0x245a0a3c4370af5) (w 0x1fe2014c09d0052 0x8bc04b854b082e 0xf7440c847c812f 0x34a20bc44f0417))) (q (q (w 0x1ac06a459b90fa 0x1b96227872c8b63 0x1fe607588dd01d9 0x208c3a18385082d) (w 0x105e17e809d05d2 0x29440cc9150cbd 0x227e12d893090b3 0x1d3405180970e75)) (q (w 0xe7c1fc85731046 0x132c1618105060a 0x13240148417013a 0x174a014c54d00a6) (w 0x2762fb80978d6e 0x152a182c39f07dd 0x15f2121c2430482 0x193220bc50104ba)))))))) (q (q (q (q (q (q (q (w 0xf6a264c319102e 0x252265c22711b6 0x604133409584ca 0x10dc45e45f782ee) (w 0xe14455c4f9102f 0x1624427852c919f 0x236e1a484b291af 0xb241e848dd896a)) (q (w 0x23b6058896891bf 0xf32481c8b702ad 0x1adc3314905873e 0x97c21e85f0921f) (w 0x253e29b84a8922f 0x248c2bf4951840a 0x25d621e87f712e3 0x15ca4c1c25f0172))) (q (q (w 0x259406a498587f2 0x55a4c3c06b02ae 0x21dc296498980d6 0x262e1f5874290ef) (w 0xf6c4c6c5350981 0xabc0f08094931f 0x10f43fb49918566 0xfec42a49938162)) (q (w 0x26563f380cc90ab 0x3324cbc3870629 0x25c41db4999814a 0x1f40474971887a) (w 0x267628785889337 0x1ad24cfc43d076d 0x21d42c446b5921e 0x243e4ac80cc90eb)))) (q (q (q (w 0x15c24d0c69b0d75 0x128426949a387fa 0xc5a4d2c54d09b2 0x2c44ae49a79196) (w 0x26a62c9885492bb 0xfaa4d5c8810ccd 0xfdc48249ad88ca 0xe9423083ea935f)) (q (w 0xfd424283f09363 0x25c60588970890b 0x12da4d9c65d0ced 0x210c33749b58592) (w 0x127427c84c30afa 0x26de41283da9087 0x26cc31149b9898e 0x7f60fe83149367))) (q (q (w 0x14824ddc10b0435 0x1aa418949bd86da 0x146428d8852937f 0x270e21e857e9383) (w 0x1a6c33f49c5849e 0x2726339852d138f 0x9ec13f845510a5 0x16241ab83350a02)) (q (w 0x1aec298852d0b16 0x19cc35b869b0cf6 0x143c09b84c70cde 0x13e44e484c29397) (w 0x210e28788429393 0x1fdc408c81107b5 0x27223fbc39505e2 0x1ef24e4c49d0a1e))))) (q (q (q (q (w 0x14e41ef49cd88b6 0x273e2fe8645044e 0x19cc34d86bb0b21 0x27463e3852c8b23) (w 0x14dc32e86770989 0x143c26046478c8e 0x2756287852c93a7 0x132e1ed86470995)) (q (w 0x191e140845b139d 0x184429b8601044d 0x89e2c886c10986 0x1646140845b139a) (w 0x19aa300c69b0ccd 0x268433946678cba 0x1d343f886e09343 0x1a0c33a47f18e7e))) (q (q (w 0x273e23384968ceb 0x15f204bc0970cdd 0xba426b466f89f2 0x19a6341866893af) (w 0x1a0e2a684d90ae5 0x14cc30fc9c70c3d 0x27660348387062e 0x25440381b90565)) (q (w 0x79440341b984ca 0x71a4edc2af056a 0x201c0f089dd80fa 0x276c13280950372) (w 0x4bc17484d28373 0x15fc440869893bf 0x1f3434a48818aaa 0xbc42aa83dd13c3)))) (q (q (q (w 0x279621e888093c7 0x279e2aa89e107b1 0x16324f4c8a50f7d 0xfdc18249eb9016) (w 0x27b628684cc860b 0xeda4ddc0a51375 0x1e22437c55510de 0xe543ca49ef8a1e)) (q (w 0x143c26149f18f12 0x116c4f489cc93e7 0x27d6052899e93d3 0x15524fbc04709a5) (w 0x188e311865d0d3e 0x1a5c3558635133d 0x155231ac3950aaa 0x200429949e193c2))) (q (q (w 0xa944cd49f98af6 0x27ee2a382129337 0xe1c18b49fd8966 0x28062a3821693ff) (w 0xc5a144c2890009 0x9ac1574a0380d2 0x143c2c84a05848a 0x281e09482168b23)) (q (w 0x1552504c49d0985 0x67c10b4a0b8d2a 0x1a664e38698833f 0x183a4e3c4f911f9) (w 0xa4e149860f8c22 0xe1c2994a0d8d82 0x96c21e8884941f 0x26e231bc9f50c6e)))))) (q (q (q (q (q (w 0x1b52442c50f05e2 0x199c2dd49b983ae 0x2846058897493eb 0x14d42dd86670955) (w 0xaca066c95d019a 0x19ca333c0f5100e 0x128426646738d36 0x284e0eb86c892bb)) (q (w 0x4b22e0c6110b81 0xbe081802f0342 0x147a0d0c4f50aed 0xb0c183451f89e2) (w 0xea616283a8860f 0xb9a172c2c105c9 0x4140a442e78582 0x148627885208293))) (q (q (w 0x4b2285c4ef0a15 0x40c095412d8206 0x15de2a788f68257 0x261204fc241013d) (w 0x13c44de42418a9e 0x4f607e813c8c23 0xbea16dc2b905b5 0x3ec08b42fb8576)) (q (w 0x127e276849e822f 0x46a08cc0fb0231 0x13bc0d1411b81f6 0x2e605c89168347) (w 0xd8247bc0f113b5 0x75c4ec436188b2 0x261627589c0922f 0x1ea0dcc0f10371)))) (q (q (q (w 0x2c4066407b8026 0x168e2d18004819b 0x5d2002c59d0009 0x17840ba459d8bbe) (w 0x177e313831882eb 0xc622f0c6290631 0x18bc18c46278c5a 0xd8e31883628633)) (q (w 0x127a207c64b081d 0x1a2c29d449f8cc2 0x18b6346853a8c53 0x14ea317c6910a75) (w 0x1adc1b1453b8d1e 0x103e355840e86c7 0x18b2314c6ab0c51 0x19742dd462d8d36))) (q (q (w 0x1676351859c8b77 0x122efc6a30bbd 0x1a940ba40058d4a 0x178635285e082eb) (w 0x17322e2c6930b89 0x1a4c30b45cd8d26 0x18c6328864e8c2f 0x189a2d1c6510b45)) (q (w 0x180c2e446278ca2 0x174630185d08b93 0x62301c77d0031 0xb1400c43238646) (w 0xb061608018858b 0x62325c77b0031 0xb0c00c42b7856e 0xb1e16380188587))))) (q (q (q (q (w 0x6218ec31d0031 0x1ca400c43298652 0x19463b980188c9f 0x6232ec7670031) (w 0x1dac00c46618ea6 0x1a363bb80188d17 0x62347c76f0031 0x1b2c00c46918e7e)) (q (w 0x5e00b832c8033 0xcb2349c7050659 0x4c196400d801a 0xcb638e86928027) (w 0x27a301c71d0c05 0x1c6c325409f820e 0xade38182b68c97 0x127a163c109058d))) (q (q (w 0x1be4327449f8202 0x194638a86508c9f 0x198232ec7090cb9 0x1c3434546618e02) (w 0x1a3638c868c8d17 0x1a42347c7110d1d 0x1b0c00c46918dfa 0x67626f819c8033)) (q (w 0x254203dc00700f5 0x5c3c046938226 0x1a6e3db800d0026 0x16bc300894f0401) (w 0x13e42be86b30d5a 0x24cc11042018226 0x15ea352c6c10d47 0x1f64070866f01b6)))) (q (q (q (w 0x273436086b90b82 0x1aae27c845b0502 0x80a35bc2810fe9 0x1b0e0f9855710b6) (w 0x1b2e2ac886d0521 0x1c160ec84f9141d 0xf741ce82f310fd 0x143c3a4471d87b2)) (q (w 0x1cfe09082168e53 0x14ca3a9c7ef0f7d 0x1a661c385550d32 0x1d9e0ac88b70a65) (w 0x1960eb80650712 0x8823b5c50d0b15 0xcc109476f83e2 0x1dde3ec857a8ee7))) (q (q (w 0x1dee1cc83971165 0x1ac3bec385062d 0x10c4058883290b7 0x21b64ac83ba9067) (w 0x250418b48b381aa 0x153c1fc85709283 0x8c63078230929f 0x6224a8c55f0d42)) (q (w 0xaaa0f2c1e503c2 0x4dc26149bd84d6 0x18fa4e0c49d0a1e 0x157c35089d98b7a) (w 0x276e225858c8abf 0x283e1be83830631 0x162250ac4fb0a55 0x285e2938a0f0896))))))) (q (q (q (q (q (q (w 0x112c2c38a150631 0x179c50b847d08a2 0x149c2c54a1584f6 0x286e0fa82209433) (w 0x30250ec1371411 0x139426740c1806a 0x4bc0a684a90936 0x154428685250296)) (q (w 0x8943c381370f12 0x14c42c3847c943f 0x288e0ea82969443 0x289627484eb0a59) (w 0x289e07e80fb02a5 0x34a514c5bd0d0d 0x2c41dc4a2b8b7a 0x197c3438a20945b))) (q (q (w 0x2ac0674a219456 0x17c02c8288945f 0xc62517ca2f01a6 0x11fc23e842d08a2) (w 0x28ce5178a31941e 0x11e251ac1f70441 0x28e62108a378896 0x88251dc8d508f1)) (q (w 0x28e45184a3d8a72 0x28fe03b80ec9463 0x2822212c425146d 0x4dc2624a378a1e) (w 0x290e03581589483 0x168a522c0bd0795 0x12744e94a47814e 0x4c00b866093a7)))) (q (q (q (w 0x12942994a49801a 0x1ac1c2831702b2 0xc5a526c90d1497 0x88a527c06b05a2) (w 0x13dc2954a51826a 0x28fe0628a3e94a7 0x1c4c25583ad0c51 0x1f1407f80fb0202)) (q (w 0x13ac29543ad8d2e 0xeb45198a5589d2 0xf9435085bd08fe 0x1a7c32d8a390d3a) (w 0x12a438943ad8aba 0x34a52bc0fb0202 0x13b43d484a902a2 0xeb42948a571466))) (q (q (w 0x1f1435085bd1472 0x157434f865b0d2e 0xb2405288ba82a3 0xe1418b80d508fe) (w 0x9ec2f343ad80d6 0xeb245dca171432 0x1a7c486865b073e 0xeb62ae86a10b7a)) (q (w 0x285e32f85bd12c5 0x27044a4813505f5 0x1f444388621043e 0x1ac06985b30b72) (w 0x185c2f281f504f6 0x10d4228862b0c4e 0x1ed438f847f08fa 0x34a519c4250efe))))) (q (q (q (q (w 0x7d413d821f029e 0x1b042f389330b7a 0x7440e588bb141e 0x7440e584251466) (w 0x22ee3bf87b50e3e 0x382507c9d90cbd 0x129a070c6c10b82 0xafc3b885c189f2)) (q (w 0x287c2954a338572 0x1e2c27c8a151432 0x24cc0a887870e0e 0x196c34a87fb0d42) (w 0x28cc34e83e50d3e 0x72c2ae86970f8a 0x13a42be415183a2 0x28663378786942b))) (q (q (w 0x196c2de8a2f1461 0x1a5c3e28a330d3e 0x289435085dd144e 0x5442ae869d07ca) (w 0x287c5258786943f 0x1a7c48686a10bba 0x157434e83e502a2 0x15ec294847e82a3)) (q (w 0xeb40a84529886e 0x1774526869e82a3 0x157434e83e50d42 0x46c2d185c6875b) (w 0x28be280857a943f 0x5443c985290759 0x1a5c34f87d90cb6 0x1f7445d41518aba)))) (q (q (q (w 0xeb60a887ad09f2 0xeb2294c55107d5 0xe142fa43ad886e 0x30c06287808fbb) (w 0x1eb427c87dc9177 0x54621b83ad02a2 0x6c60d781b10b15 0xeb615e82b90769)) (q (w 0x8923eec0230959 0x15ea0d6c1af035a 0x3ec0aa4a3189d2 0x63c2c24a3981fa) (w 0x141416b85a69497 0x2936125857e85af 0x296602f80b501a9 0x130252dc6690d39))) (q (q (w 0x1a8252ec35b06be 0x156c0698a5f8b7a 0x298e29b822094c3 0x1f72532c49d094d) (w 0xde431547dd822a 0xce419e84ac94cf 0x18ac053887e94d3 0x29b629b84a694d7)) (q (w 0xf3a537ca5f0ab9 0x63c2be4a71873e 0x9bc1484a738a0e 0x29de01b82c094eb) (w 0x194253cc05901a5 0x29ee00680170026 0x562525c1911495 0x290a02fc11500be)))))) (q (q (q (q (q (w 0x183c4254a7d821e 0x2a062dd80ce94ff 0x294537ca6f019d 0x3544b281589507) (w 0x29de0818a76950b 0x129a524c7611491 0x1112276c4e909da 0x1a72543c3cd068e)) (q (w 0x29d2544c55b0cea 0x4c3454a758496 0x2a2e3cc8017001a 0x225e14a889702ad) (w 0xa42460c25b1181 0x20841484a8d8c1e 0x2a461cb83b4951f 0x2a4e2db86090521))) (q (q (w 0x16f43158a350b3d 0x250432f82cd1266 0xfca2cfc06b08fe 0x2a5e32f8a958b7a) (w 0x2a6614a89370c09 0x11fa54dc59b062d 0xb541894a9d8cb6 0x185c53c82fa953f)) (q (w 0x18ac2de8871143a 0xb3432f86530b0e 0x250c4a0847f0b3e 0x167e225845100d6) (w 0x129a30bc13702a9 0xcc42bd8a1d9356 0xd1c17343318a0a 0x2ec550c3cb079a)))) (q (q (q (w 0xc942224aa38012 0x224e449857e954b 0xfbc1f58051018d 0x2aa61648312954f) (w 0xf341a3800d05cd 0x24cc33c4aab8796 0x23f647e8290955b 0x2abe228844b0c4d)) (q (w 0x2ac6228844b0c55 0x16b2559c4311475 0xfe41e54ab58c42 0x18844a44ab7873e) (w 0xfac17480d30b72 0x2ae62a7839f07f2 0x55c4b2c96501a5 0x2af6515865e9577))) (q (q (w 0x25255fc38508fa 0x23dc0dc89910386 0x40c10941b981e2 0x185417d48f7820e) (w 0x26462da80d28c2b 0x11f255cc06b1571 0x22f23ddc0d50f76 0x1e2c38384370b3e)) (q (w 0x1e1c27c83850eca 0x2af655e847e8b3f 0x167c488c06b1221 0x200a0a8c1511572) (w 0xe1428784f9086e 0x2ae61c28abc8b3f 0x111c55ec06b157d 0x13e42d3415182a2))))) (q (q (q (q (w 0x6e43664abf885e 0x1b36384878d0dce 0x1b4e3d581b90da5 0x2b0630287d10441) (w 0x25ea561c0bb0585 0x2b1626984cd0382 0x2a624a3c5b7128d 0x1dcc10a4a9984ea)) (q (w 0x2b1e09b89c88ee7 0x14b2564c4150341 0xf942548a09029a 0x2b361d382c49597) (w 0x2b3e23c881b0b11 0xf8a568c1d5158d 0x1e4c1f1c4f9070a 0x1f0a0a8c15115a7))) (q (q (w 0x186417d4ad5885e 0x2ae60358ab895af 0x129a56cc0b1133d 0x45a282c2cd0a0a) (w 0xba41f54adb8b8a 0xc3402d82fa95bb 0x4ec11142fb862e 0xc3256fc5e50b46)) (q (w 0x232570c2bb0572 0x45a571c08f004e 0x203c23c4ae5832a 0x24c00682c2901f) (w 0xf241e684430882 0x196c34f4ae780a2 0x2bae21b87de95d3 0x234047802700e9)))) (q (q (q (w 0x235e28788d6804f 0x35a43bc4f910ed 0x1144fb4aed8472 0x194c3e683d893ef) (w 0x10dc4074aef88f2 0x144417684c0901f 0x14c42a1847e95e3 0xdc257812c8a87)) (q (w 0x2bd617484cc95e7 0x4b2475c8eb0b09 0xf3a0cfc217033e 0xa42674af78742) (w 0x12842584029899a 0x2bee27b8af989b2 0x193a57ec39f07e1 0xf7257fc0bd0176))) (q (q (w 0x12840144b0185e2 0x15ba581c54d09b2 0x1622582c54d09b2 0x1c743154b078a2a) (w 0xbac1b083629613 0x13021b0c7fb0a2a 0x2c2e1ee8363904a 0x13122e0c49d0b81)) (q (w 0x213c2954825904a 0x2c36287899d109f 0x27fa587c4f91005 0x21c44c74b1180ce) (w 0x186c18a498f8f9a 0x2c564d0858a9627 0xee2442c3951109 0x127425445a58b4a))))))))) (q (q (q (q (q (q (q (q (w 0x11241cd8aee962f 0x292c14b4b198846 0x162a58dc2591497 0x10341db480b9016) (w 0x27841ed440d8812 0x2c7615e82bb13c3 0x2c7e5198a5b0aa9 0x2c8634b88271459)) (q (w 0x1f4434a4b238ab2 0x2c9e1108559164b 0x80a594c4a10a95 0x9d41104b2b83e6) (w 0x2cbe54085f2965b 0x7cc12980af0406 0x25ae4b583b89663 0x2cce05782b9057a))) (q (q (w 0xf2a59ac5930925 0x131259bc3c9006a 0x16e259cc5fd0cea 0x21b40674ab5956a) (w 0x24c2436c0b10862 0x2cf612d8b3b887a 0x29da1d6c42f0759 0x2cfe10d821503f6)) (q (w 0xc4a5a0c0af019d 0x1fba5a1c2b90576 0x24e25a2c44f04ea 0x162a49cc2b90576) (w 0x1ae4353828f1226 0x95431486890c0e 0x9d415f82bd03e6 0x2d1e2868b029227)))) (q (q (q (w 0x2d2615e82bb07b5 0x1da24abc44f12ad 0x2d025a5c3f7163a 0x2d362ac86a10b7a) (w 0x243449c4b4f8e7a 0x24e63b685590d3e 0x1564350860f1105 0x155c52d84a696a3)) (q (w 0x2d4e255877094b7 0xfc20adc15b099d 0xaec5204b558aa2 0x8a410d4a41857e) (w 0x188c5a14b578246 0x96c5a8462380d6 0xfdc59187649687 0x125a591c2b9057a))) (q (q (w 0xdac1f84b518716 0xfe41f74b5987de 0x1ad42534b5b8a9e 0x20c61fd883096bb) (w 0xf325afc54d0ad9 0xf2a5b0c3cb068e 0x29043934a87950e 0x2b041484b638eea)) (q (w 0x2d9e4d084c096cb 0xafc15d850f0fca 0x1dd43418a3296d3 0x9ac1594b6b96d2) (w 0x2d9e5b3899c96db 0xf6c32088271325 0xff43b4876516df 0x2dc615e82bb07f6))))) (q (q (q (q (w 0x2dac148860f0cd9 0x2d225b5c27504b6 0x1da43ba850f06c6 0xaec2b888550a9a) (w 0x2dac3a84363857e 0xd8e5b883630b26 0x1dd45a4c4d916bd 0x19c43318a411466)) (q (w 0x1cf40f986290d12 0x8bc2c9822b0e4e 0xa525b5c2bf057a 0x28cc3368b738c1e) (w 0x15342b684d916eb 0x175c4c44b7783aa 0x133c09786650c12 0x29fc360858b0a1a))) (q (q (w 0x2ddc2b38b750942 0x8b42a6872703aa 0x244c5b4873d0eea 0xd8c5b5875104ea) (w 0xaec1ef436396e2 0x7cc29d43df857a 0xf4229dc2bf057a 0x3cc24b46658886)) (q (w 0xfac02883ee9227 0x153c1cf83f914ff 0x1d4412a87ca96d3 0x15bc434822f0e7a) (w 0x42c0918b528f97 0x1cf40f882450426 0x15a429d86890afe 0xafc15c82bd0f96)))) (q (q (q (w 0x19a431e85af085e 0x1c9c31d86b10c72 0xeb431988711482 0x14ee29d873c8ad3) (w 0x13340a283710a41 0x3141fa47cb89a6 0xfec3e583ec87eb 0x153c18184d3009e)) (q (w 0x2d4e02783f09483 0x2dae25387c70a55 0xaec11789490e4d 0x14ee115853a96e3) (w 0x1f3e18987cf07b5 0x1aa45194b7580d6 0x1aa615c82bb061a 0x34a5bbc9330445))) (q (q (w 0x113c4ce4b7980ce 0x2df60f8854a96f7 0x202a47cc60f11f1 0x2c8c2004b7f8a1e) (w 0x10062a98b4b0efe 0x2c8615c82bd1641 0x142a591c5bd16f1 0x128425a4b4b8352)) (q (w 0x96c5ab87509703 0xf2c20f8881048a 0x2c843b24b57873e 0x2c7c3b4872716ae) (w 0x10042ad8b1d0c46 0x14a2200cb4f1506 0x14a617e839f08ca 0x241a311c33f0931)))))) (q (q (q (q (q (w 0x4bc1124b1d84b2 0x128426c84cf163f 0x1dd428687710a9a 0x1f643f2858b0cde) (w 0x181430387fb0fa2 0x1dc613a825b0522 0x238612d88e1052d 0x4dc1114b2183aa)) (q (w 0x2d5e1c38530969f 0x69c2854b8383b2 0x2e1e12d8970970b 0x2b825c4c4dd0ae5) (w 0xaec2608677121a 0x2e2e3ba850f057e 0x1dfa5c6c8a90c11 0x14c21b1c40106c6))) (q (q (w 0x2c0c519440183aa 0x2dec2c487750a1a 0x190446c87c50d7e 0x113c15e82bb07ae) (w 0x2d8a5bdc3630eda 0x21c451984df09b2 0x2b8430e861b0f8a 0x14ec4868b709467)) (q (w 0x1c9a29dc3630eda 0x25242508055033a 0x18843ba873d061e 0x1aa431c85691666) (w 0x9042b98765075a 0x28cc3b887510a76 0x1db415c87790576 0x2dec3b4854f06c6)))) (q (q (q (w 0xc3e1b1876d070a 0x2c0a1d6c22b0add 0xd8c49c453b8ed6 0xfaa187c30f0efe) (w 0xe941f74363860e 0x1aa612f88808ad3 0x12d2238c31f08e1 0x2dc06743c5878a)) (q (w 0x1dc63f982228ed7 0xfb41f783031599 0x6ec29049398aa2 0x21260ee88488377) (w 0x133c268855112e5 0xcf420483189467 0x9ec13f8852959b 0x2cce21787de95c3))) (q (q (w 0x296a095c0370255 0x142425b4a5b89f2 0x171452881188a13 0x4662f285e30b46) (w 0x294613a844f0b19 0x18ba5b1c39507b5 0x3fc07e82231266 0x255a317c3950202)) (q (w 0x113c3df87cd0ca6 0x230621b88c092af 0x1c5a47cc8f90d81 0x2a4c0674b718a1e) (w 0x137c3e187129527 0x25c2614b7b81f6 0x19a43578146812f 0x13125c7c4f914ae))))) (q (q (q (q (w 0x2e4608080fd05e2 0x13e4513884714ad 0x136437b871303aa 0x2e3c389484789ba) (w 0x13e43e08a56944f 0x2f439f47c18e26 0x295e0588a6e8e7f 0x297e2ac8a5f01a9)) (q (w 0x27ca5c7c44707b1 0x96c2be49f390e2 0x3fc07e888c9727 0x2e5e2a48216972b) (w 0x3f42ad8b250445 0x8a44284b9981fe 0x1f4407f888c90a3 0x3f403581550ba6))) (q (q (w 0x257c2e94b9b81f6 0x3f40358155173b 0x1c5a5cfc0fb01fe 0x27cc38b4ba19722) (w 0x54451c84d90ba6 0xcec18649f380d6 0x20fe3e8883e8677 0x14c238fcb990e3d)) (q (w 0x2e6c37b48b7916e 0x2e6611586ff045a 0x9d45cdc8ad0b15 0x2e8e07f80fd111a) (w 0xb45d2c34905c9 0x153c2cb8570974f 0x1c1a5d4c4751732 0xa2c5d483f91122)))) (q (q (q (w 0x3fc44685ff0cb6 0x211c5b8489181fa 0x224438783fb0ae6 0x22465cc854f1746) (w 0x130a5b8c42f16f5 0x27cc37b4b7b90e2 0x27ce08080fd16e2 0x2dc60358b9d1471)) (q (w 0x15ec12284f713f9 0x29449349fd8afe 0x48c47a89fc924f 0x1f0c3898b9f0dee) (w 0xfe4383842f13e6 0x23d65cc83d301f6 0x1ac28780971471 0x137c26c86f70e2e))) (q (q (w 0x267204bc10101fa 0x25c3e049f3888e 0x2e6447a8573086e 0x26a438740978a9e) (w 0x2e6444886ff012e 0x268c2a68ba0812f 0x21c434483950e0e 0x12a23e0c10101fe)) (q (w 0x3ec27c87c10cc6 0x221438341018202 0x15d42a683fd0e2e 0x1f062c980fd0ade) (w 0x1c5c5c88b770cf1 0x1f0407f80fd09b2 0x1c4a3e0c0970e16 0x25c38587c10202))))))) (q (q (q (q (q (q (w 0x2e5437f41018b26 0x211c5d047138202 0xff431787068f83 0x143c38b854d0ae6) (w 0x1b043e082750b16 0x1c4c2fe89330cea 0x25c38581010dfe 0x8b45b886f68203)) (q (w 0x40607f80fd0202 0x18be07f80fd0445 0x1bde0808a270e1d 0x3fc07e8b770d81) (w 0x1bfe227858881fb 0x1c2c080870f01fa 0x3f62878097812e 0x3f438b8b030ded))) (q (q (w 0x40438780970a1a 0x3f621b847e812f 0x25ca04bc0970e3d 0x1bde267810186da) (w 0x812383c50d0a55 0x1bec43080fb015e 0x18bc2fc80ff012e 0x3ee05288de812f)) (q (w 0xb9207fc3670931 0x9141574367806e 0x1bee1a6850a8c5f 0x127a385c9a11339) (w 0xd3c5a542bf857e 0x1c3e1cf8b5a893f 0x20c2014c54d0051 0x153459447138a9e)))) (q (q (q (w 0x1c7e2748acc8e2f 0xcc216bc43905ad 0x1c5436943318666 0x1f0618d8aa48da7) (w 0x7ba1b0c45906c1 0x13520f6c1ed02ee 0x2a8a0f7c4d10a7a 0xdec1b044d18746)) (q (w 0x1356089883486c3 0x1086210842d0631 0x10b604b80ad148d 0x20c609b81f316ed) (w 0x20d609b81f31739 0x20c4336830b0955 0x4dc262883502aa 0xed2262c113093a))) (q (q (w 0xe541688831934e 0x1f443e68770906b 0x33c3f387be8ee3 0x8d411b821e8fcf) (w 0x224646884c2908f 0x234601b84af05cd 0x23d61c284f911d5 0x12744fec2f10981)) (q (w 0x28e63d58a7a944f 0x252a437c53510dd 0x2ba423f494b89f2 0xbc41ed4a478aaa) (w 0x2a8e29a850494f7 0xa5a552c0bd1585 0x7dc1114ac3938e 0x10e444a83b4959b))))) (q (q (q (q (w 0x46a594c7d9104e 0x2ac50f4b4b831a 0x3440c680b5016e 0x25c035815702aa) (w 0x1a6627c8698943f 0x12c25adc7fb1399 0xc5a1e1c3c30df6 0x2c2403080d10046)) (q (w 0x1a842de83dd05d6 0x1a7c48686950f9a 0x5c00c46fb812e 0x2dc636c8013001a) (w 0x1dea07fc0ff0925 0x13fc1db83bb05a6 0x26722bcc0970af2 0x2b04147481d903a))) (q (q (w 0xfb2560c27503e6 0xfb25c8c04f00a6 0x24e25cac043008e 0x5400484670186) (w 0x2e6622a85888013 0x214a5cfc45b0b11 0x2e8604b845508b2 0x11e2149c2930d65)) (q (w 0x272a5d1c47d0666 0x25c4c249cb812e 0x166604b8598930b 0x1dea002c0970009) (w 0x25c144477b812e 0x21fe04b887e8513 0x17922d1c0970b45 0x25c2f345e5812e)))) (q (q (q (w 0x178e04b85e28bcf 0x5d22cec0970b39 0x25c38e4175812e 0x214e04b88528e3b) (w 0x2b7a535c09714d5 0x25c5844adf812e 0x2b8604b8ae09613 0x1e9a04bc0970231)) (q (w 0x129a08cc4dd09be 0x4f25d4c853059a 0x17922e7c5a30b9e 0x2a343604bab8b46) (w 0x2eb622c858e951b 0x1f9a5d7c3850a61 0x4c3474bb18162 0x2ece3d18017001a))) (q (q (w 0x130a5dac2890631 0x2ede43882230a6e 0x2ee635086951266 0x146c13f8b9b11a5) (w 0x26fc2534bbb8272 0x24e418383ec937f 0x202c0da88d2977b 0x10e42138ae110a6)) (q (w 0x14aa5dfc25d049a 0x14542c48bc186ae 0x1a741f286950ff6 0x211642287b89787) (w 0xf3a5e2c2cb1769 0x44c56a4bc7817a 0x54c2eb86ba9793 0x2f2e28781370b16)))))) (q (q (q (q (q (w 0x24924ebc12f13ad 0x11da492c2d1087a 0x113c1c2843711aa 0x268c3cc8bb311ab) (w 0xc84492878d129e 0xa74135832b064e 0x2c1451c84f9053e 0xa7c19383210656)) (q (w 0xa6410d80a50a9a 0x2b545d94925853a 0x25cc1fc83fb0f1a 0x4b4003897b09ae) (w 0x60c278817d0216 0xcac51c854d09e6 0x2eca096c3270642 0xf4c1fd8ad582a2))) (q (q (w 0x2f3619583270642 0x15c426e812d1249 0xa7c14e83ad160a 0x24cc3fa412d8a9a) (w 0x1eaa492c26b0c7a 0xee416482d115f2 0xe5427780b7124a 0x13745e48736924b)) (q (w 0x13c458180291472 0x13cc19583270642 0xfec49287989793 0x1d9a492cbc90f46) (w 0xe1427c806b0226 0x2ecc51c84dd0e6e 0x1e344d18b051236 0xc9c19081c9124a)))) (q (q (q (w 0x153414f829d0656 0x15342b8812d0e9a 0x135a096c29f053a 0xd9c259429f92f6) (w 0x13cc27783210962 0x24044eb898886cf 0x1fd23b3c4f309e2 0x1574350893304d6)) (q (w 0x11da492c12d0f6e 0x11c4b949d7870a 0x2f3e23984949793 0x1cda5e8c76f0425) (w 0x3440f7806b02ce 0x8541ed80a505d2 0x8940f88539025e 0x1f345e884f10442))) (q (q (w 0x1a8434a89330b7a 0x2f461fb87990aaa 0x1eac41b84db0965 0x1d9c299873709f2) (w 0x7242018551070a 0x13cc27781870306 0x9ac14e8bd11766 0x17741958321064e)) (q (w 0xf9434f890d0d42 0x24943a685550d3a 0x2f4609687b70532 0x13cc278816702b5) (w 0x133c02984cc82b7 0x29dc0ad8af317a7 0x15042a481fb079a 0x13c40be821b042a))))) (q (q (q (q (w 0x13c45e9415b89e6 0x1ac52f4af389e6 0x4b453787b697ab 0xa645e8815b014a) (w 0x56e492874d053a 0xc0c3cc839513c1 0x84a4f0c78d05d2 0x1a842ee81530216)) (q (w 0x4bc0b187370ab6 0x13c40e489e109ae 0x1d343db8af309e6 0x152c04c860293c3) (w 0x13cc27a8773042a 0x2f460b1897a8133 0x2dc231ac0a50c69 0xc840e481e70d32))) (q (q (w 0x26234cc32b064e 0x4b414c829d13c2 0x2660ad89250e9a 0x154410a86350f31) (w 0x1edc14c829d0132 0x1e34492874d025a 0xc0c1fa409982b6 0x7c41358b2682b7)) (q (w 0x26604c812d0f6e 0x2eba096c13711a5 0x4dc11242998a1e 0x1ec41358b7e853b) (w 0x1fec3f243f58132 0x234e28788768c6b 0x1ec413589258392 0x2e6c3fa49e18132)))) (q (q (q (w 0x20dc3a68b278a1e 0x61c0c184df0966 0x1ec413584f309de 0x1edc4f087ab0132) (w 0x22242e943f587ea 0x9ac09b89e19312 0x2643d883f50e6e 0x42c4da40998392)) (q (w 0x24340ac831707eb 0x156c350869f0bba 0x1cda5cdc4f309de 0x72409b8bd79312) (w 0xa645d94bd98e6e 0x1a1c2ae87b70b26 0x2f642ec85dd0d3a 0xcac19383210392))) (q (q (w 0x2f6e120836697b3 0x153c5b4839f06c5 0x12ec271836686c7 0xf9414c4bdd8f56) (w 0x138c1e142998d3a 0x111c1bb8497092a 0x1fec1f285890a62 0x3dc2ab86950d3a)) (q (w 0xf0e3db84f302fa 0xf0c5d982990aad 0x7243db8bdd0a1e 0x12ec19583270642) (w 0x1eac0c1817d03d6 0xe1443a429997b2 0x7244a78799089e 0x15fc078862e8787)))))))) (q (q (q (q (q (q (q (w 0x19f422987d90de6 0xe142178baf10ea 0x2640e483c30f1a 0x18be28088528787) (w 0x9ec1ad844b0706 0x131c2c485310a5a 0x21c43fd8687025a 0x26242e985dd0fa2)) (q (w 0x8ac3a681371776 0x1de427381c90786 0x1cdc0c1817d03d6 0xf0e287829917b2) (w 0x4dc0f98b9d1311 0x2e7642a822b0e9a 0x2e743cc82f11395 0x139c0e483c30f46))) (q (q (w 0xa645ec87370ef2 0xf0e29b89fc8533 0x2e762d788710406 0xa6439b81c9158d) (w 0x2b1e2c382248533 0x2d5a5a0c5bb1681 0x2d5e2ab869d07ca 0x72411787b70a1e)) (q (w 0xcac19381e716e2 0x21fa5ddc2990642 0x10244294bd9807e 0x15ec2548193046a) (w 0x14143378af10366 0x139c24e89c909f2 0xbc41864bdd8ef2 0x12c45ed82c90f32)))) (q (q (q (w 0x2f7e27984ef09be 0x162c5ef8bdd1471 0x1f6443887fb1152 0x19f433d867f0f8a) (w 0xc841c388750a62 0x21d6287832b064e 0x72443a8b570f6d 0xcac19381e716e2)) (q (w 0xa642878bbb0642 0x21d647d85748533 0x107c05288df0f19 0x1ddc349884d095a) (w 0x5642ea88610f8a 0x8ac3a6811309f2 0x22a43b346938392 0x14cc343867f0bba))) (q (q (w 0x15c42c98bb3070a 0x15340e4869309f2 0xc8419584d91472 0x137439b806b064e) (w 0x1e8a349c2990f62 0x9141c282af01ee 0x72427c866f0a66 0x1a1c2ea87d90132)) (q (w 0x2d6c37947678bba 0x2bb433780e50d4e 0x26419582450546 0x1f242278bb281cb) (w 0x13407282af01ee 0x1e644b9800f00a2 0x4bc26b82e9179a 0x15ac2b2876702ae))))) (q (q (q (q (w 0x1cdc0f5806b0d26 0x72426c84dd1472 0xc9c190818302fa 0x1ec42a684f30656) (w 0x39627880990532 0x1e8c2c983fb10e9 0x1334579802912e6 0xc9c27880e5099e)) (q (w 0xa643d8854d09e6 0x79c04387f881cb 0x264193818312f6 0x12c02780ec810f) (w 0x111c37980f5010e 0x7ae17481ee810f 0x15443cc844f0ee1 0x13c40f784cd025e))) (q (q (w 0x79c36c42a389e6 0x240418a873700ce 0x1a4c17482a28d27 0xe1434a869f121a) (w 0xc9c1908bb30aaa 0x1edc14c87b10656 0x1d4044476781ca 0x28cc0038047009a)) (q (w 0x3dc39b8989025e 0xddc1c386d903ce 0x1a7c2ee890d0d26 0x7243b3855b0d42) (w 0x13cc193832102fa 0x1edc27882990f62 0x1e8a3b3c2e901ca 0xa8c3b88899010e)))) (q (q (q (w 0x156c35086951266 0x133409785510f32 0x1ec4279876703de 0x1edc27880990532) (w 0x3d4076408781ca 0x1bcc223804f0096 0x58c44c877112f6 0x26604c8183025e)) (q (w 0x150410c82a1042d 0x2a413d80968547 0x1fd4089810d012f 0x84151874d03e6) (w 0x564068810b014a 0x79c39b813100d6 0x24cc3bc84e70392 0x156c35085dd0b7a))) (q (q (w 0x2dc2010c0e50f6e 0xc9c19582a396f2 0x845eb47678642 0x26426b876703ce) (w 0x24cc34a84f30392 0x156c35085dd0b7a 0x21c27882990f62 0x2f5a010c0e50f6e)) (q (w 0x135c04cc12f02c6 0x7240108a8b0aa2 0x156c35085dd09e6 0x21c27882990f62) (w 0xc9c19580e50f6e 0x72404c40218642 0x135c2a884028133 0x177427980210132)))))) (q (q (q (q (q (w 0xa643d8855b0d42 0x3943db808709e2 0x5641fa83128043 0x1cdc0b1c4e500d6) (w 0x100e1c386d903ce 0x72401082e90d26 0x1a842ee84f309de 0x21c2ad869f121a)) (q (w 0x100a010c0e50f6e 0x177427984ef0392 0x1a7c48686930d42 0x3943db80870ab6) (w 0x1d9e20f857a8807 0x22623fcc2e90805 0x119c26b86f3025e 0x213627984f10aa2))) (q (q (w 0x65c43ac4ff15c1 0x12643b3841f1102 0x207c1ec80f50736 0xcac193844708e6) (w 0x1a5c3ec877909ce 0xf4c2ad86950f9a 0xc8407b82a28ecf 0x125a151c32b064e)) (q (w 0x1a842de82a30ece 0x1ac5cd42a38ab6 0xe440f3873709ca 0x72417582a306ee) (w 0x3943db83270642 0x135c5c88bd08547 0xa8c5458551109a 0x13cc0c187f90806)))) (q (q (q (w 0x1ec42ad86a11266 0x1edc04384f10532 0xc84193832b01ca 0xe1434940218042) (w 0x13c42a884d705d2 0xa8e14c87b109e6 0xe1423b84330df5 0x1a7c32d877909ce)) (q (w 0x113c4f3839b0ab6 0xa8c3cc80e50f6e 0x24340108bb30132 0x156c350869f0bba) (w 0xc9c19580e50f6e 0x19ba010c0870642 0x13bc0b14099848a 0x13520b1c73709e6))) (q (q (w 0x44404b42a3815e 0x1fd406881f3021a 0x135c2a082130e9a 0x564085816305d2) (w 0x1ac251812f0262 0x72439b84e51312 0x1de427984e709e2 0x16f449982a9054a)) (q (w 0x1a7c48686a10bba 0x8414c87b10aba 0x28e2010c0e50f6e 0x1edc01084db0d32) (w 0xc84193832b01ca 0x8604382990f62 0x12ca043c4f90a59 0x22ac51c40978216))))) (q (q (q (q (w 0x39619383210656 0x436259812b0961 0x44627984ef02fa 0x4ae3b081c91075) (w 0xf720b1caf312f5 0x7a214cc44f168a 0x5f6010818302fa 0x1a741f284f90a65)) (q (w 0x1edc3d583850aaa 0x5f40e484dd09b6 0x20ec3db43218f46 0x13cc27883210052) (w 0x1e8c01087610392 0x1eac41b84b28643 0x13cc27781870306 0xe4651e83da8657))) (q (q (w 0x1a543e686a11266 0x4ae010812a8807 0x15cc26ac3fb12e5 0x133c57984cd02c2) (w 0x4ac3db854d09ba 0x5f4279832709e2 0xe7c59b41618642 0xf5e1cd83d68643)) (q (w 0x1a4e0c981970951 0x7243a682531581 0xcaa129c0210ec2 0x72413a825311a6) (w 0x840b087b10ec2 0x17142f1425382fa 0x1a66213857a8657 0x1bee5d78b730d0d)))) (q (q (q (w 0x5f426f89250f55 0x9d40b087b104a6 0x1eda010c0210ec2 0x84a010c0210256) (w 0x14c5a9412b8a82 0x13cc27784b282c3 0x15340b184ce82fb 0x2c5c43984c482c7)) (q (w 0x13c40b142538226 0x94a0b1c4f30306 0x1ec408887ab09f2 0x8bc3a6873702c6) (w 0x2cc43a642538456 0x94c3b084c5845a 0x1eac085817c8ecf 0x1ec409b89c91796))) (q (q (w 0x1d9c39b816303aa 0x1d9e129876104ea 0x2c023fcc5b3019d 0x113c37f86bb1146) (w 0x1e64426c50f1077 0xa43d8856f0a9e 0x22ae3b384f109e6 0x1ec446fc2f111d9)) (q (w 0x1e641fe878d1236 0x15d445587a307f6 0x196c47447678ece 0x22ae28786ff0d7e) (w 0x13c4014884d0f61 0x1d9c2c987a309e6 0xe1458787aa924b 0xa43d8850f17b6))))))) (q (q (q (q (q (q (w 0x1e3421784f309e2 0x1d9c2c987a30482 0x90612989250f32 0x20ca129c3851039) (w 0x42c0b7483385a2 0x28ce13a8b26924b 0x13c4267812f11c5 0xff42cb48e389e6)) (q (w 0x1d9a560c2410ece 0x1332580c24112de 0xc9c2788af309aa 0x21cc2534af389e6) (w 0x1ec4287849d144e 0x1e6427c82d115e6 0x1e3458087a307f6 0xd9a439c5731582))) (q (q (w 0x15cc43987ab1582 0x1cdc49284a886cf 0x127427c88d303aa 0x1f9435c87c50042) (w 0x1cdc091817c90e7 0x28cc09b87ab0e9a 0x24cc112812f10e6 0x1ec413a87e50d82)) (q (w 0x9043b083670a9a 0x1ec40ea88d286cf 0x8b40b1873704ea 0x21ce1b382410ec2) (w 0x238c492ca330f61 0x95433786b31266 0x9043b088730e9a 0x9563b383670ac6)))) (q (q (q (w 0x9d43d881d51795 0x1d8411681630e6e 0x5f408583670482 0x24920b1c2550f56) (w 0x1d34088815d099e 0x9543d5817d02c6 0x9043b083670ac6 0x44627984f10ece)) (q (w 0x128c0a8844f102d 0xe1427c84dd0e6e 0x97c100415d8222 0x128c22780e482c7) (w 0xb9c1e440e5870a 0x13e41c28b0c82fb 0xe144324241889e 0x10bc1b3c4f904ab))) (q (q (w 0x9043cc83f90f1a 0x9060ae87b10ae2 0x19cc58b814d0985 0xd8c3c6414d8f8a) (w 0xd9c586842f088e 0x13e43d88327070a 0x21c43008aca8ac7 0x127435386ad0d5e)) (q (w 0x3942b187988ecf 0x1f92072c1110aca 0x394120456384d6 0x91450840e582ba) (w 0x245c36c80f7056a 0x8426e873709f2 0xb4442a87990222 0x5762c989a30f1a))))) (q (q (q (q (w 0x129c33187cd16c5 0x90624e82f109f2 0x1e64168815d0f62 0x164c4d1878d10aa) (w 0x274a072c0e50f46 0x1fec2b1415d85e2 0x18d433145638cc6 0x6341bd8ae090e7)) (q (w 0x14ac29687e51732 0x19ec35e8505162e 0x19c443886750f8a 0x127427c850f144e) (w 0x15342a787b10f32 0x3963bc84e701ca 0x1bfc35d88a91291 0x137c39b82f10a1e))) (q (q (w 0x3943d584d90f62 0x177450f48e38222 0x250c32f82f50b7a 0xe14035877911e6) (w 0x2e43a64925826e 0x1e3421789248173 0x1cdc471879907f2 0x44426c87b109be)) (q (w 0x238e07287ab0ae2 0x1e644a1c1371109 0x1e8c4d188550f1a 0x1ec426f873711c6) (w 0x44407287ab09b2 0x1f940788b6c91c7 0x19d40eb86bd0db2 0x164426389cb0de6)))) (q (q (q (w 0x1e64287813705e2 0x1de427388e30a9e 0x1ec426f87370042 0x44407287ab09b2) (w 0x1b044998b4e8db3 0x152c22381f1133a 0xc9c27a839f06c6 0x158426f873709e6)) (q (w 0x143c41d87990aca 0x1ec436c85930f46 0x44407287ab09b2 0x137c49287368ac3) (w 0x1e3426c87b1085e 0x1b642c987a30ac2 0x39608880e50f56 0x1f9223dc38508f5))) (q (q (w 0x1af4337852d051a 0x21c433a87d90cf6 0xa3628784f90ce2 0x21b22b0c2750b1d) (w 0xc2429546d985a2 0x1af43e283e5094e 0x274c13a87e50d72 0x127428784f9051a)) (q (w 0x137426f87b10f56 0x3943b081110e6e 0x238e0f8821e90db 0x249627e84fb10a5) (w 0x28d402f8a790b45 0x1f442eb85b70bca 0x21dc30286090a2e 0x92c12c8275052a)))))) (q (q (q (q (q (w 0x1de427389cb9586 0x21b4072876103aa 0x9d44204a1f8f56 0x3943b08a2783aa) (w 0x287c26c87b110da 0x1fcc35240e58222 0x9d441c87ef10db 0x2b06491891e943f)) (q (w 0x229c4ce4acb8af6 0xa3614689d2914f 0x1aec29a867313f9 0xbc4287899d114e) (w 0x8bc0b1873695e7 0x58e072822b0e9a 0x1f9240cc81911e5 0x2c3e0968b01915a))) (q (q (w 0x39411588230e99 0x88c55684c69047 0x2dc2f84b2785e2 0xd8c59a878d083e) (w 0x914593879908ce 0xa0437980f50562 0x208c3d18b0f04d6 0x13643d8850f026e)) (q (w 0x1cdc0f981630f56 0xc9c115822f0e9a 0x3942b585670042 0x131407241638222) (w 0x19ba072c1630ec2 0x272c3d542938526 0x4443bc84e709b2 0x1d84072873703aa)))) (q (q (q (w 0x28343f2411182c6 0x44451387b0864f 0x58c3b080e50e6e 0x446026830681cb) (w 0xf720b1c2d10771 0x2b9425344c5889e 0x14642c4456b8956 0x108c23c451988a2)) (q (w 0x17c62138a9088f3 0x73c0ac482385a2 0x2ac06841cf821e 0x157454a86a09397) (w 0xce423f4a0d80d6 0x162a54ac37f062e 0x2c42064ae584de 0x2c9e1ad8900961f))) (q (q (w 0x270a5a9c4390af5 0x3641db4b578fb2 0xd5c28a853081b3 0x2d8e215885296b7) (w 0x3943db855f0e6d 0x2db613088528e6f 0x214a5b8c06b062d 0x6cc0ab4b73849e)) (q (w 0x178c09a887e9737 0x2f2e13d858a9777 0x178a5e6c4090af5 0x63c4294bd18a2e) (w 0x178455187aa97af 0x4f40f785cb09b6 0x13c44ce8b070f62 0x1cdc0a5877909ce))))) (q (q (q (q (w 0xfc174839b025e 0x1dc41ee83d90366 0x1a543e287cd0ff6 0x3943db85590d2e) (w 0x3944f587b689e3 0x2b82278c4f10bc3 0x15f421c84270a02 0x1edc3bc84e71102)) (q (w 0x13fc18c4bdb81ca 0xedc2bd85e7072e 0x1d3405b8bbf04ba 0x2f6c12282ab0452) (w 0x1cdc010877909ce 0x209c350893304d6 0x1edc2ac86970fb2 0x2efe13d827f01ca))) (q (q (w 0x1edc440841f166d 0x97c3a64bdb81ca 0x2f6c12282ab0452 0xfdc0048a7f0c06) (w 0x845df878d073e 0x1d8407a826b0e6e 0x14542a8846704ea 0x26742c486f30f62)) (q (w 0x13c43cc87a30f7a 0x1edc2ac86950ff6 0x2df4110400981ca 0x13c627984f5073e) (w 0x13d63d58837096d 0x180e12c81d3051d 0x1edc40780090bc1 0x914483400981ca)))) (q (q (w 0x241e179887e8bc3 0x16aa5becae10441 0x13d22d5c03d0076 0x2f3454884f90592) (w 0x13bc0c381830812 0x13d6004873709e6 0x7d42e5c1750b95 0x145c01f8bbf827a)) (q (w 0x1f9440582250442 0x139c13a8b1d0806 0x3943db87370296 0x1a5c3ec86a11266) (w 0x5edc6950ff6 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1769950938648330244),(4,1925214),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(16,1925297),(19,62871669684270893737582734),(20,9187550532977523703905),(21,92370050818182),(23,125355601207437),(47,1333121018260430853),(50,486442088821719057),(61,4746623651983288989274405549965447),(67,202317522313264),(74,8633945525140149616802),(75,1062977070778040357),(76,25502916709),(78,2548009),(79,12081062043),(81,794689),(92,15772057685),(96,116561454211218),(102,454910296172298248),(108,12544200348022960791579),(112,1724930338490408986),(114,2040043),(125,990910679572062229),(126,23623114832),(127,9445746396616225054880),(128,131406002446470),(134,71335183677961894102401192),(136,126457663250575),(139,10773132750418941878276),(140,1121524411662123108),(141,10773348927599370608644),(149,1112492474403037348),(150,1396172513494868009),(158,10847144907794660253702),(163,25502253153),(164,126455515504774),(166,8539926918379562255679575762018345),(168,125350835830825),(173,74357461301979076927676551),(174,196819494412375),(176,9076770979996205637767),(177,1531279404348096532),(184,70126220762169645747732615),(186,1769972931565568044),(190,68916889258320926755881092),(206,75264266378685733825486984),(207,68915560935102388437680260),(208,16846110906),(209,8744801638214412869768),(214,20804149295),(216,25635987503),(220,633896029395834130855070261393),(221,16040706225),(231,10920927390935567114248),(242,8633945523490613641361),(245,1071984270166507591),(246,105564995911824),(247,1071984270166769830),(254,43985162895368),(256,55529364168745),(261,436900846740570182),(275,14130701413051684864038),(280,29058670633),(285,8560320698775009263749),(286,67102467322050530428240014),(288,463926292795531332),(289,1108009767241474203),(297,6913007710),(298,59380540907612),(313,170428664692767),(322,27985150012),(324,1842008532686258180),(326,56631627399233),(329,454899300653563952),(332,53332152991809),(334,170431215026217),(335,609138438938087850119192182918),(337,66527231909929),(347,80273342496835),(351,222108194734179),(352,887298196832829572),(353,896305396087570564),(354,950348591616016516),(355,124804368744580),(363,229254953082957),(365,11953940565911115702276),(370,116561924366468),(371,125358017388676),(381,99143944944950097314693188),(386,9076811516241478590614),(387,126457663250566),(391,67),(396,15053020595190753755202),(398,923326993851793540),(400,990910679707459717),(401,932334193106534532),(403,463906499908304944),(404,986377388634980484),(405,1319612968828518444),(406,119860593524899),(408,55531914534989),(413,1477240606530576454),(432,27716673615),(433,75264118773202451481403598),(435,56631627620444),(456,1540401502702059582),(468,981902380739747986),(470,9445854497302006735029),(481,1612349146651090995),(482,70126147164367078200475797),(491,1540282755714834502),(495,188022797295683),(497,827489),(498,3481969),(502,999917878962077846),(505,18791178248),(506,1062975421307985957),(512,1657385141381111849),(513,207263780880446),(518,1531276106215890964),(519,15385007946422381330458),(523,25501802541),(524,554661822473859659052858130574),(528,123314344747336099095494722),(530,23623114843),(534,222655533981702),(568,1008928925903593630),(572,193520556818523),(573,193520556802135),(578,74357239909522245437104278),(591,1941645),(610,188022998622278),(612,12950091770787864870978),(613,3800421137436423733286),(616,1026939476591943827),(618,9187491977934352736390),(630,195720251220036),(632,11438089340415301558334),(634,14021056849097328910421),(642,195719848542285),(644,8449626711987856973988),(645,15906472108),(652,210013633912911),(655,16040902830),(656,16040706222),(660,8523409190731657158863),(669,14094433995630274420798),(673,495449291499372592),(687,991273),(688,210014103650369),(689,23959429223),(692,9076798003793396162710),(693,881501563282706316697627066372),(699,1153058409375523029),(700,6896289168209802674639256112234502),(712,56630687612959),(716,1751936540138848260),(717,2695176),(718,1751958533056086060),(719,6913040481),(720,58337681405931764137058449),(721,1823994134176776196),(722,107606942218116409841975316),(723,15385071001765033975876),(724,1265562078530912276),(725,1540401502701559815),(726,180324605132841),(727,3547445),(728,18790817812),(731,3449113),(733,3514649),(734,3547417),(735,3416349),(736,195719982784580),(738,3252517),(740,3350821),(741,1328620168083259436),(742,3252519),(743,252559716987521837668862312452),(744,3350823),(747,3449129),(748,3481897),(750,3547433),(751,14352044320389790793794),(752,25502916653),(753,1783483730447679532),(754,1819512527466643500),(755,1842030525603495980),(759,2531609),(760,186923084324932),(762,486442092244631600),(763,12886450351),(765,3449143),(768,3449189),(769,175926223028269),(775,3547457),(776,16040648878),(778,14462706768234515324934),(779,1333122117302255624),(783,3023177),(784,3481929),(785,77379554481080115515662496),(787,14942340130748496445506),(788,229254751731762),(789,14610298737421724516418),(790,231453774987314),(791,269902968419197943425664499758),(792,3318111),(794,27716804670),(795,81919321194561),(797,3514709),(799,2293801),(801,3375145),(803,1909574075458830367),(805,80273342496875),(807,756685010740740136),(808,1026900988382969956),(813,3514721),(814,954843394345042004),(816,864771401797632064),(818,8302007727800557535380),(819,5192876282482411811793592086970527),(820,3481957),(823,25502195772),(825,3449191),(826,3481959),(832,1477236208819634246),(833,1121523316177961144),(836,227055728476210),(837,963850593599782998),(838,1035908187637710950),(839,1008886589873487968),(840,810728206269186100),(841,1603336999258267693),(844,208914457780309),(845,1117012568181407864),(849,29058646066),(850,25703202866),(852,8120926261),(853,6778707999),(858,3137893),(859,20804182047),(865,66524480446484),(869,66524816064572),(870,633889380303826250389373829136),(873,633894216007104708911106392080),(876,6778789973),(878,711649014467035166),(882,963862685744357416),(891,609136625549358436973200851078),(893,495449289687285808),(895,210014103674967),(898,202316918038545),(899,202326179414096),(901,24092926046),(903,1121518367436087446),(905,9187491976835109216406),(907,9224493560170953719986),(910,14648255077280830210052),(911,15053034108739421585474),(916,126455917699124),(923,1925288),(927,7859141737249454235781),(937,51682885673022),(947,14056914439506230026281),(949,18791178293),(951,20805214270),(952,227055460081702),(953,846777897163571333),(955,27985281116),(957,262468981064678267941168398340),(958,180326417072136),(960,1116972980930379896),(988,175926223011871),(989,436900846270316552),(990,25636356127),(991,188022797295701),(992,15034196175),(993,55531511914532),(994,3416421),(995,3023205),(996,51682885550088),(997,74357498236005669179801735),(998,3383639),(999,391858252256149512),(1000,3383607),(1001,4161060872),(1002,5704761397),(1003,25636380703),(1004,3416445),(1005,3121505),(1006,13134568224769045602309),(1007,59380138229852),(1008,2293909),(1009,1071984270166614182),(1010,25636429886),(1011,51682885672980),(1012,154487692648530),(1013,51682885648401),(1014,51681207664678),(1015,23019110462),(1016,8302039248048467902494),(1017,188022797295667),(1018,20804255797),(1019,463921344993206292),(1020,3375124),(1021,3383679),(1022,3137917),(1023,51682885648446),(1024,3121521),(1025,60480388038736),(1026,169328817643570),(1027,8633945526239057166495),(1028,1612349146651205702),(1029,8121073726),(1030,3448953),(1031,8120967262),(1032,187472571678790),(1033,9150310206077084893214),(1034,3121473),(1035,59380138229840),(1036,53332488126472),(1037,3137889),(1038,56631359160400),(1039,27716730942),(1040,21542715454),(1041,186923755462741),(1042,1544791303614152742),(1043,3416405),(1044,2892097),(1045,1026919676791791668),(1046,1724931989905834064),(1047,3449173),(1048,3394583760616229994504),(1049,55531847458896),(1050,3726656681889508229128),(1051,6863004042621361627236),(1052,25636356161),(1053,60480052535383),(1054,66524816064560),(1055,170978420703280),(1056,56629211414576),(1057,56631627317286),(1058,170978420686879),(1059,170428396429350),(1060,8633945523490613698722),(1061,21475369008),(1062,6913007703),(1063,210563859578960),(1064,8449478083853298319529),(1065,262470492037476332793191841836),(1066,1153058408905760952),(1067,959370087072440467),(1068,23690649608),(1069,180326417072169),(1070,210013633888318),(1071,28186255408),(1072,3416373),(1073,2924885),(1074,59380540866640),(1075,56631627579472),(1076,9445854497302006636713),(1077,3449209),(1078,1725066680080195646),(1079,544989986912116756),(1080,3383655),(1081,23958708286),(1082,32947139699609123282214956),(1083,60479918030896),(1084,35738154844198),(1085,210022760693822),(1086,2695449),(1087,1787965337157812228),(1088,8120926268),(1089,21475369020),(1090,56630687997990),(1091,16846151855),(1092,27716468774),(1093,35738289045542),(1094,170428664791078),(1095,226503757905980),(1096,13209264933140576059430),(1097,50581897461820),(1098,208913383923781),(1099,2398355979150169522184),(1100,20804059167),(1101,794655),(1102,180333128056902),(1103,753729),(1104,972894631594852445),(1105,3449175),(1106,3137879),(1107,463922444504809542),(1108,3449161),(1109,56631359160407),(1110,3137847),(1111,210560637878310),(1112,231452566929416),(1113,414377899525832712),(1114,8634121187518869766340),(1115,163284859355184),(1116,3984857034282483630116),(1117,9150553421901131186296),(1118,486442092378947664),(1119,486442092378849357),(1120,6510329921),(1121,53332488618044),(1122,70730720768154581729902725),(1123,169328817643556),(1124,27985281084),(1125,2793801),(1126,193520556744784),(1127,6778789982),(1128,128106796458149),(1129,56631627333680),(1130,6510272574),(1131,59380540882992),(1132,3514711),(1133,8560320698774472663204),(1134,1044961022799618212),(1135,6912925781),(1136,6174548016),(1137,170436315299878),(1138,53329669701663),(1139,13134568224770857803817),(1140,23623114846),(1141,486442092244631612),(1142,5839167558),(1143,1026926273861558336),(1144,1540282755446382662),(1145,23623114844),(1146,55531847516220),(1147,103366442524835),(1148,25703227454),(1149,101716705206406),(1150,59377990484028),(1151,391858252256002086),(1152,180325276237865),(1153,1661854653530554376),(1154,972895731307806868),(1155,14647106646730057334788),(1156,27649646686),(1157,3121433),(1158,3514697),(1159,22884286472),(1160,6510256169),(1161,77379554490087314971418769),(1162,29058301960),(1163,59378191638545),(1164,193520556818449),(1165,1153058409375654072),(1166,1531279404817883156),(1167,1531279404817883218),(1168,186923755470933),(1169,3121493),(1170,269902968825080357342314709038),(1171,70126147164337936846782549),(1172,27808430157955459302195208),(1173,25502195804),(1174,53332622753860),(1175,1333157301674344456),(1176,6174548028),(1177,3547447),(1178,22884950108),(1179,27716730945),(1180,69823657410009289765077124),(1181,125356406054964),(1182,125355600748584),(1183,115459537063187433825083441),(1184,436899746759081992),(1185,56630687997993),(1186,53332488536072),(1187,154485746286640),(1188,180326417088553),(1189,6778789980),(1190,11275468809),(1191,1153058408234655928),(1192,8120705065),(1193,486439342995816468),(1194,436899746758688776),(1195,6510272597),(1196,2793753),(1197,1265558230038773780),(1198,9076870068535266418886),(1199,27716370470),(1200,153937332576297),(1201,2293845),(1202,2433032),(1203,154487222845510),(1204,47834460635156),(1205,46734747664404),(1206,50583239802900),(1207,17248551009),(1208,5704925244),(1209,117661570228358),(1210,47834460553236),(1211,238718270457413640),(1212,18790645765),(1213,95668787273862),(1214,109413085282471),(1215,20804182054),(1216,972894631594008597),(1217,5839167541),(1218,33551491928950896100589612),(1219,26391030841364),(1220,162730942472230),(1221,609133602681335011797570863156),(1222,1612349146651058246),(1223,1860047126156468294),(1224,3407880),(1225,22817726549),(1226,23018504200),(1227,180324604715016),(1228,18791702536),(1229,5213094309532466471032427897823368),(1230,25636429918),(1231,186922681647124),(1232,3137895),(1233,9445854497301537136824),(1234,1121523316177813670),(1235,187472101801992),(1236,1121520016703365304),(1237,3121509),(1238,74357239914028594649227462),(1239,1013428127954141332),(1240,9076811514592278274246),(1241,2941257),(1242,1062975421308764229),(1243,197368176328774),(1244,1035907085977919529),(1245,846777897162416149),(1246,7121289990348714803263),(1247,3984951637364395507720),(1248,196819494412329),(1249,25502064700),(1250,25502064699),(1251,21542772796),(1252,56631627218982),(1253,153937332297736),(1254,25636298783),(1255,77379554463065167451390111),(1256,196270208417840),(1257,196819494412358),(1258,202317388111920),(1259,193520556818524),(1260,3547177),(1261,210013231210558),(1262,71938096822548198350643345),(1263,9076843046387409543207),(1264,34088082022438),(1265,66527366463575),(1266,8120868924),(1267,66526762426450),(1268,5839167519),(1269,8120942654),(1270,9076843046387410583663),(1271,126458065182804),(1272,1035945576267300947),(1273,25637412967),(1274,2924825),(1275,9076843046387410083975),(1276,59379802570800),(1277,1022420481855627428),(1278,1612349146651181143),(1279,180324470497288),(1280,1022418282630906004),(1281,1477224662806372369),(1282,9445602261633180622909),(1283,8449437547608159715461),(1284,1612349146651205670),(1285,3375225),(1286,8120868905),(1287,2891817),(1288,5839167548),(1289,864770297587703849),(1290,25502244924),(1291,2891861),(1292,1711493216954122300),(1293,20804255803),(1294,1715930838434857028),(1295,6308945985),(1296,436893148548300808),(1297,175926223011881),(1298,24696938544),(1299,6912745513),(1300,3023129),(1301,3547144),(1302,186922681647172),(1303,25502122029),(1304,25502244956),(1305,6912745525),(1306,20804255763),(1307,196819494412326),(1308,1026940575633997924),(1309,53332622934078),(1310,20804427838),(1311,67103315944335515105501319),(1312,75264192600716641195188359),(1313,162730942472228),(1314,8117540287063797440645),(1315,66526963794000),(1316,981897982156210240),(1317,14020966698481915232301),(1318,208913383825467),(1319,1477236208819634217),(1320,210013231177793),(1321,202326045212752),(1322,24696938576),(1323,991317),(1324,153937332477957),(1325,66527232278596),(1326,1612345298024915023),(1327,8120336392),(1328,991240),(1329,20804558910),(1330,1603340847884836932),(1331,119687567288490562035482690),(1332,1603336998922854436),(1333,262470492037476332790708486148),(1334,1603340847750348851),(1335,991252),(1336,990910129817288852),(1337,208913987674157),(1338,21475369019),(1339,108312969494662),(1340,18790817799),(1341,188023401275474),(1342,1333121018260463657),(1343,9076798002144061571207),(1344,3514388),(1345,1220729),(1346,216195324518236168),(1347,8265123248502197600404),(1348,2941049),(1349,981902380337037398),(1350,210560839303228),(1351,51681409089596),(1352,1531274456948449348),(1353,35738289143828),(1354,1585447395251560456),(1355,23690125320),(1356,6308765744),(1357,5369266184),(1358,235851754471504),(1359,1477236207812411397),(1360,8412688192243149996164),(1361,195719848419405),(1362,7859209291242790887558),(1363,74357129233564152391516306),(1364,180333127974920),(1365,579424855201029313284707827860),(1366,2941239),(1367,14942340134597927993410),(1368,14610298741271156064322),(1369,53332622876734),(1370,154486081880105),(1371,1121517267924459668),(1372,6510313513),(1373,26391030841352),(1374,6510329897),(1375,1878056576460955716),(1376,1715926989540073554),(1377,55529699770416),(1378,74357498236005667501834374),(1379,170431752167462),(1380,16846135482),(1381,486444291267928146),(1382,20804059155),(1383,60479649857628),(1384,56631627358249),(1385,125358687658070),(1386,68917036841276866992717865),(1387,15053002578593220976646),(1388,22817710162),(1389,14646949005897947717636),(1390,9076798002144061571143),(1391,51509735027119074660946957828498800644),(1392,32039854985043497655459884),(1393,7674638256168252850309),(1394,210014103412795),(1395,38884482953724090928020864300525830295),(1396,3088737),(1397,7248552030),(1398,119859452272786),(1399,436900847076171858),(1400,196819494387791),(1401,6912983127),(1402,9076870068535266394183),(1403,990912328840544404),(1404,1121526065091354820),(1405,1121523316177797229),(1406,9076770979996407218326),(1407,7859128219301800099880),(1408,20871700542),(1409,1121527164602982497),(1410,1153058409308528824),(1411,25636356175),(1412,6936846556150277352341345514569732),(1413,4058747620860099223622),(1414,59380540883024),(1415,186923352809557),(1416,22012264465),(1417,226504764604424),(1418,24092983358),(1419,1603340847884836900),(1420,6510305367),(1421,1711543786435780653),(1422,25501900845),(1423,20805115966),(1424,6174548009),(1425,3547153),(1426,3088695),(1427,1477232909949198377),(1428,229253879316557),(1429,169328817643540),(1430,20804280370),(1431,2531348),(1432,532533),(1433,59380138229845),(1434,75263934305763913476087968),(1435,990910679573217413),(1436,1400676115538296870),(1437,5704785980),(1438,696385),(1439,7268863942938726662278),(1440,3514421),(1441,991297),(1442,188572754436161),(1443,1121523316177100897),(1444,1153058409308528856),(1445,10773348927599706152964),(1446,991285),(1447,170431214927913),(1448,77379554490087314904318097),(1449,208914457731149),(1450,8523368657784919343254),(1451,27985092668),(1452,9076770979996205965462),(1453,202316515500080),(1454,1724938037689598020),(1455,1153058409375654104),(1456,972894631594926228),(1457,262471398731841043765072871468),(1458,35738289143858),(1459,495452590437023814),(1460,1121518367436087431),(1461,4058770140507771895876),(1462,262470492037476332793393266734),(1463,47834460733510),(1464,180325276221481),(1465,262470492037476332793393168428),(1466,391858252256149545),(1467,29058547750),(1468,2293777),(1469,1860047126156558374),(1470,767554864211920813935112372268),(1471,8121016382),(1472,1044962122512498852),(1473,202317522018321),(1474,15906472125),(1475,5704925249),(1476,9187586561223779877033),(1477,15435694147),(1478,2695489),(1479,188031454339154),(1480,999917878961823879),(1481,25502253121),(1482,999917878961578119),(1483,950360688592978068),(1484,210014103625815),(1485,10920756244804012417032),(1486,1072180899670762143335433281556),(1487,210014103592991),(1488,262472003526792244406432153644),(1489,193520556818509),(1490,130306356584580),(1491,130306356584585),(1492,484580037223544979833145699940831188074540),(1493,262463237744553761983627837444),(1494,1720435536634175550),(1495,202317522280496),(1496,6308946005),(1497,1008926177124515936),(1498,262470492037476332790507159556),(1499,1860157077789138982),(1500,207265324654630),(1501,2150098843603384418182525842767876),(1502,549710667369995814319500083332),(1503,262474117818675876615743135750),(1504,1657385143260405839),(1505,25300926543),(1506,2150158272886700103058918511525892),(1507,8117526774614708363397),(1508,117661570228361),(1509,25636487227),(1510,208914457813083),(1511,5192853998051469872759626200776862),(1512,1783486482448072748),(1513,9076870068535266394247),(1514,8120508436),(1515,2150158270771006118243477641109550),(1516,14647034586385428398084),(1517,207273713131585)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693848,get4 s2693848 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693848 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ac57085e10555 0x1786010877909ce 0x89428b803f0279 0x178420187e51016) (w 0x1de427383190ba2 0x3943db87370296 0x1a5c3ec86a11266 0x115422c86950ff6)) (q (w 0x9ac3b745e18012 0x15723b7c2ab042a 0x2f6e07287b717b6 0x178412284ff0af9) (w 0x116c37980f50ede 0x1a8449980090042 0x1cdc11486970fb2 0x2f6c3b080cf014a))) (q (q (w 0x1a842de87a30e9a 0x3943db87990aba 0x15ec199852a8bc3 0xf9434b87d909fe) (w 0x105c570476f8d3a 0x116422a85870ede 0x1f64004877909ce 0x1a8449987f50d2e)) (q (w 0x1edc3cc855d0bc2 0xd6c18645e181ca 0x13c42a887b08f33 0x2d4c4294bdb8fca) (w 0x13d441e81cd0a4a 0x1edc58e877909ce 0x13c43c644f581ca 0x14543d8855109ea)))) (q (q (q (w 0x29d413a858b0fca 0x13d61ab879889e3 0x12dc42987998592 0x1eac41b85010812) (w 0x914337857d0afe 0x1dbc37980f50556 0x9fc13d85870502 0x139c0c3818304d6)) (q (w 0x843bc84f309de 0x243434b87d90012 0x2f6c39b82290d3e 0x13c43b089630f1a) (w 0x16f441387d90ff6 0x1a5c34a860f1266 0x3943db85570d42 0x14aa004c5e10f46))) (q (q (w 0x172c09e402189f2 0x15fc4c082028307 0x2e600480b8830f 0xe7c0f9825f030d) (w 0x1f6405c878d07ee 0x155c35086970b5e 0x17843d180e50f6e 0x23ca004c0090e9a)) (q (w 0x1a7c32d80b9886e 0x1edc00481878aba 0x9bc2f2400981ca 0xe5459440e584ee) (w 0x6cc0db84c28407 0x130e12d89c284df 0x139e1ad835d0b11 0x162a02cc05901a1))))) (q (q (q (q (w 0x63c29944ef84ea 0x5545a5815689e3 0xf6c18580d089e7 0x16c22e5c3950772) (w 0x80c18c45e18b7a 0x1792101c45508b2 0x92c2be46f383ea 0xb4c1758bb48e6f)) (q (w 0xd541ae852a8e9b 0x1d8613d858c86bb 0x178a3bcc2350b19 0x18aa3c6c1d10396) (w 0x1d323d1c439084e 0x131a3a6c2cb05e6 0x240c447ab826e 0x1ee004807a8313))) (q (q (w 0x23123d8c009100d 0x240ce47b78012 0x201e00488b4833b 0x199a04ac0090129) (w 0x2400646678012 0x79600481e4801b 0x5a009c0090025 0x2455540178012)) (q (w 0x6e600481b8906f 0x212245ac00915cd 0x17143c640098012 0x231610e86889093) (w 0xaaa0cac1950235 0x3434849638392 0x270e0ea85329303 0x1a3253ac43d1461)))) (q (q (q (w 0x2aae00680170026 0x260600b80131301 0x193a02bc0570629 0x2e02573c00d002e) (w 0x9442f24b2989b6 0xbcc1ed4247848e 0x41c081821684a3 0x2d4e27c84ac9697)) (q (w 0x12a2594c1231651 0x4c5734bdb8216 0x144e289853095cf 0x2b3451a81b30279) (w 0x2f7616983128367 0x2f125efc0930d21 0x2d41444bc585a6 0x2f8e1dc8be18156))) (q (q (w 0x2e025f2c5170b15 0x145c2964b818246 0x2fa6135896297cf 0x134a5f5c3330619) (w 0x2fb626e86f78dee 0x247a5f7c611099d 0x137448d4935926a 0x16245a3874897e3)) (q (w 0x20043374b47933a 0x10f4560857e97e7 0xee41288be09583 0x17fc413820311b2) (w 0x2e1a101c3950bf2 0x2c44a94b87872a 0x10f449a4bf5887a 0xe3434d4bf7872a)))))) (q (q (q (q (q (w 0xe544b54bf98716 0x209641283da92d7 0x8925fdc4690d35 0x1f4413a8a3517b2) (w 0xd6c16c85b30c56 0x23b45d8896b019e 0xc3c21d84290162 0x10a6058896c85b3)) (q (w 0x172a577c44f15dd 0x17fc41385bb11b2 0xbac58945cb8bf2 0x7ec0604bd986c2) (w 0x86c4fd8213096e 0x254c2bf84f7048a 0x267c31d86b10756 0x48c1ca80b1087a))) (q (q (w 0x3065fb8a570f5a 0x1e724a9c6350d4d 0x2e942594bfd92ae 0x30064f486ee97ff) (w 0x1f92601c60f0d0d 0x1aca602ca09043a 0x1d7433782750d46 0xbc44db89d28d47)) (q (w 0x9140f886a3136f 0x882351c21b042e 0x18e4101866914da 0x13e413a83b9143e) (w 0x29b61ca875d05a2 0xb4417888110771 0x29b65368811872a 0xe542c986a3014a)))) (q (q (q (w 0x26dc6004c07861e 0x1a8c13280090cce 0x2d2c10d821703f2 0x18844ff4009872a) (w 0xee436a863900ce 0x1c6460082d10372 0x2945368811072a 0x3041878c070012)) (q (w 0x1a8e1788b6e8013 0x261ca80090f4e 0x77e0a081df02dd 0x204612283951581) (w 0x2bd41894a6d8436 0x45c2c5801d0a1a 0x17140c9849b15c2 0x19bc2538439084e))) (q (q (w 0x13e45a9892b0f46 0x19a4358836105a2 0x18e431d87fb0c42 0xe5416883b90c66) (w 0x30426e830f0296 0x760048a6d014a 0x80c3ec83b30afd 0x7c411085f90b96)) (q (w 0x18dc10d8217048a 0x743ad8275143e 0x2426e891b0b26 0x26060830f072a) (w 0xe544ab89b70f3d 0xffc2b984dd17fa 0x3041e983ab0012 0x24408812a8013))))) (q (q (q (q (w 0x80e21e87f6803b 0x85c00e80a50f4e 0x30400485410a9a 0x9445f183188013) (w 0x109c3e683610c76 0x1f0c331866b0872 0x76168839516a6 0x21fa31bc1b117cd)) (q (w 0xc3c00e47f784a2 0x173a004c0090216 0x762c580610a2e 0x1f343fd80d104a2) (w 0x204631e86330b7a 0x2f141ed805b1329 0x28d440883b90e9a 0x172c22c8455044a))) (q (q (w 0x164c3ad8275143e 0xe5408c87a71236 0x2405882030296 0x2ff208cc0c1061e) (w 0x25aa004c1190012 0x15345c441198162 0x2d41798a6a8407 0x6360c6852c9023)) (q (w 0x2e040ce8ba70965 0x67609184df0942 0x246e0d383490a15 0x280410d84b50966) (w 0x2e924cac12309be 0xd625a84b3006a 0x27ec12280a512e9 0x48c26f8995006a)))) (q (q (q (w 0xd410b49758756 0x224cac53d0a82 0x132a004c0c112ea 0x622060c2f90276) (w 0x85410d81f9023a 0x25d601f87d28997 0x462317c4ff0c5d 0x1d124dbc0091056)) (q (w 0x24cc51a4a6d92ae 0x29ec0608649178a 0x148426640c1872a 0x2fb44b98ac18282) (w 0x172c0d94af58a9a 0x2bd401c8bc517c2 0x1d2425088070636 0x18ac18c85cd0182))) (q (q (w 0x115408c82c90596 0xf4c13a8a1f08b2 0x1d3c26f830f0296 0xe600489b714ae) (w 0x164c5f886a30e91 0x1d3c1ca80390e76 0x24536800914ae 0x2be42868a528013)) (q (w 0xb643b140399606 0x8b452b87ad0452 0x3061ca84290012 0x46629983590a59) (w 0xb664b5874d12d1 0x1f9a351c1ef0f65 0xa441228219014a 0x24cc307822103e2))))))) (q (q (q (q (q (q (w 0x34a3a6c7bf0c92 0x28d416c47bf928e 0x2c43a984090b96 0x172e1ca842885b3) (w 0x179c3a9c1cd0529 0x16ec12482570c1a 0x33c549835b0632 0x2c420488ed0876)) (q (w 0x48c1ca874d0852 0x8b43b180c104ea 0x295c004830f0452 0x1d362238a1e8183) (w 0x10a61ca843d0851 0xb623f3c2e5100d 0x8bc39d8275061e 0x295c060874f0012))) (q (q (w 0xf0c11040098b96 0x192432289330cea 0x229447840c194f6 0xb6622c82eb1072) (w 0x3421e1c1cd17cd 0x14340f745cb80b6 0x116417b8b0a8c93 0x23b629e84b4914b)) (q (w 0x1a02478c60117b5 0x20a414b49478c3a 0x2c54504482988fe 0xbc44c78b1292d3) (w 0x109c429496b8a1e 0x137c2b949b78872 0x14ac1648afa94a7 0x29ee1c4847e94db)))) (q (q (q (w 0x15d24b6c43d12d9 0x137c2b74af589ba 0x2c4e2a68bec95f7 0x2ed258ac4df0ae9) (w 0x192217cc2f905ee 0xf94299464985d2 0x2dbe4b984d69697 0x23fa5c0c6111605)) (q (w 0x133c266812f05d2 0xdc41b9823c9713 0x14dc2604ba58a3a 0x4060808ac4974f) (w 0x26925edc3e5175d 0x2f125f1c2e9025e 0x1ac48742b98572 0x2f1602784d2921f))) (q (q (w 0x26725f3c6c11339 0x2fbc2694bed8ff6 0x300613a8a8e97fb 0x2c5a324c12f0c91) (w 0x22b442e49d193a2 0x1ac3dd412d825a 0x22b600381008f77 0xa3a3ddc3850f75)) (q (w 0x106c1d44c079806 0x7145b740a18142 0x1dea041c0850106 0xfe41b142bd857a) (w 0x106e47b84ca86c7 0x2492265c4e90c5d 0xaec17c462f89d2 0x20e0df80828577))))) (q (q (q (q (w 0x2f62001c0030365 0x13a42bc41b386f6 0x143c113885c85f3 0x15e62318bfa844f) (w 0x23fa3bdc95f0b65 0x34a412c8250a6e 0x1f443e685b70b56 0x25da492c6050c12)) (q (w 0x33a4afc06b0226 0x2cbc10247e98fd2 0x25de1748aa8840b 0x8ec554c03307a1) (w 0x1fc0764b2f85c6 0x2d2c2dc4b6f88d2 0x2f660e980e49697 0x92612482570bc9))) (q (q (w 0x95e1488bd9052d 0x1c741cd8aa30c55 0xcfc1734bd987b2 0x14340f5840297f7) (w 0x2c7c3fd858b0ab2 0x173a0f5ca0b0fa2 0x19242c44a0b873a 0x2c7e26287710c93)) (q (w 0x282a5f7cbef1349 0x207c3b883d904fe 0x2c7a505c30f0f9a 0x2c7e22787cd0ff6) (w 0xf725f8c22f17e1 0x5c1604c09807e 0xb8c16e832d0026 0xb6e30982da9817)))) (q (q (q (w 0x282a309c0f50dc1 0x282e3e687711812 0x1a842de863f0e45 0x75c4c44c098ab2) (w 0x303e2d980d2981b 0x23ca608c05b0b9d 0x222574c55515d2 0xb9c609c031005a)) (q (w 0x15e1c38056982b 0x305e22a839b07b1 0x14cc298850317a1 0x140e315878d0702) (w 0x299a5e8c39d07b1 0x299e5d1847d084a 0x2e8e0ea81d90d89 0x22260cc45b0dc5))) (q (q (w 0x13dc4da4c1b80ee 0x30761d083c8936b 0x17be06785ef1655 0x84a595cbb90ab5) (w 0x1b6a5dcc229023a 0x8bc57d4c1f80ce 0x308e05f83ce9843 0x1fe24afc0af12bd)) (q (w 0x166c18a47f98ee2 0x88c29a8b388b37 0x2096412853911fe 0x216042846901dd) (w 0x23fe08a82d50955 0x209259cc1f51755 0x309e09b8c2585e2 0x14740a2830109ad)))))) (q (q (q (q (q (w 0x2ed61cd8bb48a3b 0x303a614c093017d 0xbc43cf481f903e 0xcb619682c49857) (w 0xe4240fc45b103d 0x7bc3e887cd05d2 0x1f4c069812f0b66 0x30b605680ce8fa7)) (q (w 0xdfe1bf843508fd 0x21b63f7886d0b19 0x6940134c2f8502 0x73412441a5811a) (w 0x6660cc81e89863 0x1bf2619c4f70961 0x4dc59548f791ee 0x30de22d8c2e986b))) (q (q (w 0x1df261ac50f1869 0x2b8261cc06305aa 0x1df4012815903a2 0xe742c6828900c6) (w 0x128427140638632 0x13dc08584b70972 0x280c29981590592 0x1d4a034c1d700d2)) (q (w 0x9c612b824904e2 0xbac5ec44b98c4e 0x2f6612482569407 0x91e313824704ad) (w 0x294261dc37f0971 0xf542604a518ff6 0x2a243d54c3d8a6a 0x30fe2238af29513)))) (q (q (q (w 0x31063fd88c50b15 0x2f6254fc061153d 0xf725ecc0cf085a 0x100c3e6898f0b0e) (w 0xbc4621c55d0d2a 0x9d45f28bd8988b 0x1ebc3ba80d300b6 0x1a5430785bd0ff6)) (q (w 0x2b123bac55d0d42 0x3aa5ecc5410a8e 0x9ac26b837306e2 0x88c11080d7025e) (w 0x7c42a381fb03f2 0x79c2d04c478a82 0x280e50183dc8b43 0x168a624cb790d89))) (q (q (w 0x7f24bcc42d12f2 0x309c39141fd870e 0x17a62ce85e89897 0x14e461e8aad0441) (w 0x270c2528158955b 0x17641c281d50efa 0x1efa252c3e50c42 0x1efe03581d504ea)) (q (w 0x295255fc2d1157d 0x2f45034c4d870a 0x58c4318a64940f 0xfdc1f5486385a2) (w 0xb442764c4f873e 0x314e2c9857098a3 0x15f2599c4f91665 0x1d2262ac1f50996))))) (q (q (q (q (w 0x4c45dd453b8a76 0x118c22084909777 0xfc4236830698af 0x10dc47a4c5987de) (w 0x316e353866e91eb 0x2a40598bbb0445 0x97412680d103e6 0x25a2054c06b0402)) (q (w 0x1332059c27f0272 0x297a126c4cf12fa 0x3cc364425d80ce 0x41c084854a92d3) (w 0x297e3e28a6492fb 0x29924dfc2d1137d 0x2dbc3634c5d85a2 0x31861418be498bf))) (q (q (w 0x318e1b28013060d 0x31a5a8c46516a1 0x163a632c3f108ce 0xeea633c4510a2a) (w 0x16f405a80d5003e 0x7e32a88270cbe 0x31a612c824b1741 0x16dc51a8c2d0511)) (q (w 0xa2630286090fa2 0x31ae58d8a4d0bc5 0x1332636c0f7011d 0x31be2a684a109b2) (w 0x235c35c814d0d75 0x13e424e899d0a1e 0xf342098444829b 0x110c1e4441387a2)))) (q (q (q (w 0x280411d48d79816 0x102c1ec4c718252 0x1d8428a81b70996 0x1fec3e685890b1a) (w 0x2f9450d85e4836f 0x11642048ae10c4e 0x1fec3508933036e 0x140419e85590d2a)) (q (w 0x102e55283ca836f 0xccc3b0c19310a5 0x214a0a9c53302a6 0x54c0e88a1b887e) (w 0x31ce211831882a7 0x20f42ac8b250359 0x7d401d8baa907b 0x8841128c2d01a6))) (q (q (w 0x24cc51a85bd107a 0xfaa01dc5590d42 0xfaa41ec5410a92 0x15f2592c2c3058a) (w 0x1a2406c80d0d5a 0x136425a4069870e 0x68e01681a29757 0x106e11480950835)) (q (w 0x134a63ac1510e59 0x269263bc1050212 0x2e060bf81051702 0x2fba63cc1d50c9d) (w 0x4437b4bef89b2 0x2faa37bc109020a 0x132422f4beb8672 0x31ee1c684908993)))))))) (q (q (q (q (q (q (q (w 0x131a63ec1d51585 0x214a09dc13b05ea 0x1c0c29a839704de 0x111c56e426f8e36) (w 0x31fe265852a95bb 0x2372640c365060d 0x1a1a46ec1090206 0x28ae03584011456)) (q (w 0x1af432c89db1875 0x9d438d87030c16 0x1bf411688f69907 0x1c8419e8409048e) (w 0x1554479847d048a 0x183c435865b0522 0x1f9436086bb0d7e 0x1c0c64183e50a56))) (q (q (w 0x28ac37c82750e36 0x2072123c3850a1e 0x1bec0e6824708a2 0x91e1c282750a1e) (w 0x237625988dd0a15 0x7544a48b8d0529 0x1c0c31382489457 0x73422884350e36)) (q (w 0x1a84204860f052a 0x1b2c2ae880f15d2 0x1b2e63c86fa8493 0x5400582470d19) (w 0x28ac32742478022 0x133c26b84dd05d2 0x414008800b002a 0x13743654a2b8212)))) (q (q (q (w 0x1b2e008800b002a 0x1434365861118ed 0x1a2c2a782471456 0x440058015089e) (w 0x91e124872102fe 0x1b2e2a6887b1455 0x1fec365885d0d19 0x54123847d0ca6)) (q (w 0x1c841c280110016 0x18d430242478492 0x91e13a82468493 0x135a365c453101d) (w 0x424082854d0e0e 0x15543c0487b870a 0x1c6427d887b1457 0xbac33e86970c56))) (q (q (w 0x1f141cd82e905e2 0x280c1ec83dd0e3a 0x1c0c008800b002a 0x1f3448444fb8e36) (w 0x1f1433e887a971b 0x13e452d84a70e42 0xba417882d50e32 0xf641ee84fb0a6a)) (q (w 0x94c34644fb971a 0x4400580151702 0x237243dc4fb0e2a 0x2376084810302f2) (w 0x237426d80630c9d 0x11dc17582f30866 0x196c38c839b07ba 0x17743e687fb121a))))) (q (q (q (q (w 0x1a5434f89e313ce 0x1c6c38185550d42 0x2c43d8781070a 0x13ec38a8011002a) (w 0xba444e84b680c7 0x17a62f481da89f7 0x137c164885b0c9d 0x13e438a88dd096e)) (q (w 0x1f64454858109ee 0x10dc23b86550cae 0x1bf411588f7048a 0x40c008800b002a) (w 0x91c38083850212 0x1a32123c80f0e42 0x5446e84d9133a 0x194c3fd80110016))) (q (q (w 0x203c390838508ee 0x10c455b865c8e03 0x18c345841f017e 0x1c8400880150016) (w 0x1c0412381ff101e 0xe1441987088e03 0x2c00a87010ca2 0x2fc55b485b8022)) (q (w 0x2fe005801503fe 0x195443dc7d91255 0x216c05f841f08ee 0x1a2c4078721070a) (w 0x1c04328824700c6 0x18e008800b002a 0x68418f841502f9 0x1a2c1cf854f12fa)))) (q (q (q (w 0x440058015089e 0x1c3205fc063030a 0x18c05f83f9089e 0x51e27c8146817f) (w 0x4400580150ca2 0x1e042aa86970fb2 0x440058015017e 0x5f6613864e817f)) (q (w 0xd8c4be83250341 0x91e1cf81850a9e 0x9ec13f83e518fd 0x1e042aa880b0d3a) (w 0x54346850f048e 0x105638180110016 0x148428584fb09ad 0x1a7c192831f121a))) (q (q (w 0x1e044be85550342 0xe7c20a8b810aa2 0x112c22784510d16 0x2c00a8179017e) (w 0x42408281030022 0x111c1c2818502fe 0x9fc317406380c6 0x2fe2c5852b04f6)) (q (w 0x1c2420ac8330ca1 0xe1400880150016 0x10bc38444fb80c6 0x18be1c28a4700c6) (w 0x15ea380c7f50d21 0x18bc3c047f589fe 0x18be008800b002a 0x237426f806b0c9d)))))) (q (q (q (q (q (w 0x4400580150c5e 0x13dc432485b89f6 0x4400580150d1a 0x63c423826e913b) (w 0x21c4578821f1312 0x14d449985dd050a 0x189430e861b0a72 0xb943be8831065e)) (q (w 0x4dc44e84b70592 0x137c26c864f0d1a 0x216c31788dd085e 0x54031870909f6) (w 0x42408180110016 0x1b0c3484063870a 0x15743bb869684df 0x13ee41f8220850b))) (q (q (w 0x26fa317c59716bd 0xff4386870905e2 0x1384035857507f6 0x5432884bb093a) (w 0x1b0e0a580110016 0x239c05282170df9 0x18e42da866901a2 0x40c083891f0b4e)) (q (w 0xe5421e806b05a2 0x1c2427c83fb0e1a 0x18c38885931346 0x1b0c38c854d0ae2) (w 0x18c38884f90b26 0x4400580150ca2 0x1f940c98ae08b4f 0x1af42828b170afa)))) (q (q (q (w 0x229422a87c50fb2 0x127458586710cea 0x1a34178815d0a1e 0x268c4a7854d0e1a) (w 0x1c0c008800b002a 0x18c38884f90e36 0x2dc431868c8d87 0xf4c1ca80091626)) (q (w 0x2c38d8109020a 0x1a2a38cc0150022 0x1c2427c871910aa 0x18c38885930d86) (w 0x1be400a80110016 0x2c00a86510b4e 0x97c46345a78022 0x2a2089c1130d87))) (q (q (w 0x1f442dd871b0e06 0x193c08985ed0be6 0x169c1158691045e 0x4400a800b0ca2) (w 0x44e1178b148153 0x61412384610341 0x1a2c2a7839f12fa 0x1a34089864f184e)) (q (w 0x1c442c983fd1692 0x4400580a900c6 0x3d44e74113802a 0xfac0638c81048f) (w 0x2ddc31e40c787de 0xe4c4cf81f3026e 0x237426f864f018e 0x1a4405b83fb0a9e))))) (q (q (q (q (w 0x1c442c988550456 0x44c38480a900c6 0x4400580150d1a 0x1b74140812c818f) (w 0x1a44063844708ce 0x1c442c988550456 0x137c327868d00c6 0x4400580a911ba)) (q (w 0x309c38640c7802a 0x237426f864f018e 0x4400580a90d1a 0xbf426a40c7802a) (w 0x13644d28b490dee 0x164c05480c70a9a 0x18c38881050022 0x31e2a68bee8153))) (q (q (w 0x5fc084810517f9 0xd0424941138a9a 0x5412d8660825b 0x9d414980110016) (w 0x54054866103aa 0x137432780110016 0x5fc06386510226 0x2c00a81050212)) (q (w 0x200404341058022 0x5e413388f68213 0x2b443274113830a 0x4143468113045a) (w 0x2c00a80a90cc2 0x14b2089c1ff0022 0x5e627c850f17e6 0x19840828a330d19)))) (q (q (q (w 0x4400580150152 0x2c00a81130d22 0x289c32741138022 0x44c38a88dd09be) (w 0x41434680a90cc2 0x2a6008800b002a 0x91405488810f01 0x540088709087a)) (q (w 0x2f5432741058016 0x19bc38a88dd09b6 0x2942aa86970fb2 0x914440841f0796) (w 0x1e04031871107ee 0x4400a800b0152 0x124a089c105073e 0x1e641e4417f8882))) (q (q (w 0x9ec20f842b0996 0x2674440857d04fe 0xfdc12287030fca 0x1fec34b87d9073e) (w 0x155c34f890d0d2a 0x18c38881130d1a 0x2c0548781020a 0x6da031c011002a)) (q (w 0x15f4440871b0e06 0x155434b87d9048a 0x2a43c080630e1a 0x18e00a80110016) (w 0x40c08387e10431 0x18c2ab86a10b7a 0x5400580a90f02 0xdec15e40638022))))))) (q (q (q (q (q (q (w 0x41627c880c8207 0x15f2083c2810441 0x1a42089c57f036e 0x2a43c08063169a) (w 0x2e00880150016 0x462a783fb07d5 0x143c09784d70d19 0xb1c2c582250a1a)) (q (w 0x15fa00ac00b0586 0x9640724063884e 0xc2425340a984ae 0x274c24e8b0d01cb) (w 0x61626f865109f2 0x8940698c2d1821 0x1fec2db87e517ca 0x181430481f70fa2))) (q (q (w 0x6de13a829509f6 0x28d4110805b1671 0x16dc2fd80d3185a 0x182432b8c3a84af) (w 0x6dc0e981cd04ae 0x445d9844b08a2 0xca415b864b088e 0xb1418e83230586)) (q (w 0x6de3df82750016 0x143434684dd0999 0xb0c163858f10ba 0x95c35d42678016) (w 0x2a640e981cd04ce 0x9d43df864f036e 0x6de15b864b0a9e 0x74c01d42679456)))) (q (q (q (w 0x1a84307803b852a 0x192c13a82670527 0x6de0db8781056e 0x76a133c4390fe9) (w 0x17ac38f814b14f6 0x12c40ba85e709c6 0x14ac51c84f70322 0xb1c1c28baf017e)) (q (w 0xb0419482b70c96 0x143c005831d0646 0x1a7c32d86950ff6 0x1a342ae869d07ca) (w 0x2fe228844b0f02 0x154413f827b036e 0x19c0ed43418a9e 0xd6c2f58901062a))) (q (q (w 0xcf40c88ae102ea 0x9fc13d852b0a62 0xf9434f890d0a1e 0x13ee204855d0d3a) (w 0x13ec1c0837b0991 0x193a27dc2810812 0xc243488a890836 0x103454880a5016e)) (q (w 0xdec00c807d0992 0xadc3258381070e 0xc8c0db8a4907a6 0x1b74005831d0652) (w 0x163e2ae8697104e 0x169e05580b50b45 0x10344378af108bd 0x6442f286310b4e))))) (q (q (q (q (w 0x13ec2c7852b0a62 0x3d432e80ed0276 0xf941a08bb307ee 0x1a5434e882710e2) (w 0x192c1f3855d0d2e 0x6dc52483d3056e 0x2c18e83290646 0x1e0413f827b04d6)) (q (w 0x1544346850f0a9e 0xd0622382810dba 0x21bc068830b0981 0x28e2185c0b10776) (w 0x13e4614824510a2 0x19741e688810af6 0x209c3ec88710616 0x1a5427d864f0b7a))) (q (q (w 0x2fc61a86a10d2e 0xb0415b864b0aaa 0x6dc52483d3058a 0x150418e83290646) (w 0x153c3c0827f04f6 0xfb42a8868d0a1e 0x111c00582c30682 0x15545f68694817f)) (q (w 0x15443c0868d017e 0x114438f40bf8a9e 0x76a1a0c91914f6 0x179c2f58341186a) (w 0x2ebc295819102ea 0xf9434f865b070a 0xf9e28785550d3a 0x197418584fb1339)))) (q (q (q (w 0xf9c5d98467189e 0xb0c15b864b0a1e 0xca419181b707a6 0x21c405f800b063a) (w 0x209c35085bd0ff6 0x9fc13d85550d2e 0x134a185c2810dba 0x1d8425643e79582)) (q (w 0x208c16882d71786 0x136c32884f9020a 0xadc32582c707ce 0x209c00583230586) (w 0x4162aa86970f8a 0x414327806b07e5 0x2ecc2338c4f0cba 0xc7419483230586))) (q (q (w 0x1a842de80bf0016 0x1b7413f827b0aaa 0x157c3c041058502 0xf9e1fb83cc85af) (w 0x136426d82d70c9d 0x13340e0852085af 0x4427241c189a6 0xa0436e8ad508ce)) (q (w 0xc7419481410c9e 0x70416b83d3058a 0x2c1618323017e 0x25410d43f3858e) (w 0x2924052897f0d22 0xc741948323036e 0x97400c44ad8016 0x25413744fb8b42)))))) (q (q (q (q (q (w 0x24cc25684fb048a 0x1b743c085550d42 0xa0426e815f02ca 0xca40db8a4912f6) (w 0x2fc0e0826b063a 0xb1c00582c30646 0xf320afc3f3025e 0xd040ed416587f2)) (q (w 0x6440ba85e70bd6 0xe145d781db8a56 0xadc325814b020a 0x14840d5850d036e) (w 0x196c13d815f09ae 0x155c34e83e50d3e 0x2c1618323017e 0xa8c327426f858e))) (q (q (w 0xb5c328878104de 0xb0c19180bf0382 0x193a137c2c70016 0x7cc13784dd12be) (w 0xb0c0e082d70ca2 0x2c19182c7017e 0x193c4d48ad484df 0xa8e1e984dd0456)) (q (w 0xe145d7827b03b5 0x1a7432d83e502a2 0xadc32585570d3e 0x14840d5850d07a6) (w 0x1a44151878109ae 0x70416b815f04de 0x292405f82c70586 0xca4191831d036e)))) (q (q (q (w 0x4143c0415f8016 0xb5c13786910546 0x2fc16382c30382 0xc8c18e81b71492) (w 0x4160af800b0652 0x138c0afc22b1351 0xca419181b71492 0x76e082800b063a)) (q (w 0x9be2aa830b0d29 0xeb2151c1050d1a 0x76c151869b0b26 0xca419181b71492) (w 0x76e05f800b063a 0x8a44d4826f0f01 0xc8c0db8a4903b6 0x1a34005831d0652))) (q (q (w 0x64457041db820a 0x14c4204833d08a2 0xf9453d89190a56 0x157434f869d0cb6) (w 0x1972137c3890a1e 0x2bec4a786511066 0x641c4826f0d36 0x8a414086dd0372)) (q (w 0x6dc52482b70c96 0x2ecc082868d017e 0xca418e832303b6 0x75c510426f8016) (w 0x6e400c806b070a 0x2ecc0db8a490456 0xca418e832303b6 0x1b74137864f0016))))) (q (q (q (q (w 0x30d43c042d78502 0x1a34137864f05ae 0x154c2ca426f820a 0x194216bc26f03b6) (w 0xfe4403865d0f86 0xc7416082c70aca 0x7245ed430b8016 0x38c4ce82ab0d7a)) (q (w 0x143c1f583f1088e 0x42c18582630456 0x68421b82630426 0x152c16b869b0456) (w 0x292416282c3058e 0x1a3405f826b036e 0xc8c0ed8bb3020a 0x9bc0058329063a))) (q (q (w 0x193a071c2810dba 0x1f143398185169e 0x1b0435c86bb1266 0xfac2b98447133a) (w 0x2fc00582c50586 0x19420c2c1050d1a 0x6142b2880706ce 0xb04163822b086e)) (q (w 0x41434681b71492 0xc7419181db1766 0x7c4137800b0652 0x76c137859501c6) (w 0x6163b5865c81c7 0x1fec08289f30d19 0x9be26f880683b7 0x4dc1c2864f082a)))) (q (q (q (w 0xfe45d982230cba 0x1f440ed8b250022 0xb1416182c1058e 0x1a6c082868d017e) (w 0xc7419483230546 0x38c34881f30016 0x2c941fc818483b7 0x111c48441858016)) (q (w 0x8bc4d48bb3030a 0x1a4405f81b71492 0xc8c151869b01c6 0x16cc005831d0652) (w 0x24cc5f3418583b6 0xfe44b0865c85af 0x111c16b430b964a 0x193c09b897f0616))) (q (q (w 0x2fc0ed85b3030a 0x38c34881050d1a 0xca419182a30d36 0x197205fc00b063a) (w 0xfec63240e39566 0x2c16282c30022 0x8ac38041058a9e 0x1a3414e864e830b)) (q (w 0x24ac51c868309be 0x1f640c284370ae6 0x163436086b91266 0x153c05f81b71492) (w 0xc7419181051766 0x38a0c2c00b0652 0x2ecc05f818507f2 0xca418e8323020a))))))))) (q (q (q (q (q (q (q (q (w 0x219c32840e38016 0xb1c0e088070d1a 0xc7419182c30582 0x19c54b41858016) (w 0x15940dc801914f6 0xe1432e842f030a 0xca418e83231766 0x1f54348822b0016)) (q (w 0x2c9436e83f90cba 0x2ecc071844708a6 0x6dc524854f020a 0x2c18e83290646) (w 0xfdc1e44019817e 0x1a543fd858a81c7 0x15445bf868c820b 0x61600c8781017e))) (q (q (w 0x1a5449987fb0029 0x2fc0c2855d0d42 0x314a00ac0190f02 0x13740e040198456) (w 0xb0c16380bf8a9a 0x28e20c2c00b0646 0xf2420f892b04de 0x2ecc4c783fd0d4e)) (q (w 0xbc4163884d0a1e 0x2432e81850d1a 0xb0416281ff0c96 0xc7419180151516) (w 0x19420c2c00b0652 0x16c426c85b510f6 0x5f4346854d158a 0xf241e6841f014a)))) (q (q (q (w 0x193c16182c707fa 0x2a2c16082c5030a 0xca418e8323002a 0x21641e7417d8016) (w 0x1ac21b844511e6 0xb0416281850c9e 0xc74191817d1766 0x28e20bec00b0652)) (q (w 0x6de27b84f915f2 0xe542d8895902c5 0xe5421e8aca83b7 0x2b1426c86510547) (w 0x61416182c70a9a 0x5f432e82c1036e 0xc7419180151516 0x1a3216bc00b0652))) (q (q (w 0x5f432e82d71286 0x5454581850c9e 0x2c194831d0646 0x5f44c1869082fb) (w 0xc7419180151516 0x251a0c2c00b0652 0x1a3216bc385157e 0x97c62d40bf817e)) (q (w 0x54545815d10e2 0x2c194831d0646 0x9bc328817d0d22 0xb1c00582c1063a) (w 0xc8c16182c7017e 0x2e7435340bf8016 0x1a34287857f0d66 0x80451c880709b2))))) (q (q (q (q (w 0xf3420f80a504be 0xb0416383fd0792 0xc8c00a8a8b058a 0x1a440058329063a) (w 0x193c0c2865d02fa 0x2943dd415d817e 0x6dc45e841f079e 0xb04426844f0d1a)) (q (w 0x193c0c2865d058a 0xe1400a8a8b017e 0xc74191815d1766 0x1aa205fc00b0652) (w 0x143c4fe415d883e 0x7fc0ae8c2282fb 0x295c32e82c50582 0x57605f87810016))) (q (q (w 0x2a2c05f8c450f01 0xca418e8323002a 0x18dc42941858016 0x10fc215824f04c2) (w 0x24ac27c81b78cde 0x6143468b290ca2 0xb0415b864b06c2 0x1a543fd86970fb2)) (q (w 0x2a2c2aa869d07ca 0xca418e8323002a 0x1a4405f87810016 0x1e042af864f02ba) (w 0x119453f4015817e 0x5762308a7e817f 0x15f20c2cb5b160d 0x179c265820184c2)))) (q (q (q (w 0x24ac400852e84df 0x2f0c0db42b789f2 0x1a5c3ec84f90af6 0x1a741f286950ff6) (w 0x160440a8a22836f 0x23441e642c584b6 0xc2e10d82c796c2 0x93c130842b1435)) (q (w 0x5c603681708653 0x1f220acc96502b1 0x2aa21a0c44d05d6 0xde41054367806e) (w 0xcc0b2420b889a 0x318a019c39f006e 0x124c24b84410886 0x5960358616806f))) (q (q (w 0x2b121c4c05b01a5 0xbf44d643ad978a 0x16c53043f38aa2 0x11162208af6882b) (w 0x2eaa256c4610ad1 0xe745da44fb8942 0x1f142558629022a 0xe8c05d83ca873b)) (q (w 0x14be507847c8957 0x1f343b889df07b9 0x1ae43ec8b928ad3 0xb74332458189f2) (w 0x17ae13a83268b1f 0x234a2f6c4411301 0x15f20bcc179140a 0xacc122826b12a6)))))) (q (q (q (q (q (w 0x13e40bc81c9056a 0xe341c5898082f3 0x20e42048152856b 0x17641f286c11256) (w 0x17e42fe89330fb2 0x2b0c12584f9044a 0x75443b85150a2e 0x4dc3a445fb84ea)) (q (w 0x1ff4495461782ae 0x14d456546298f7a 0x24ac3568601094e 0x2600487408c63) (w 0x20e2325c8350e81 0x9644db45818b02 0x21dc56185150496 0x1d22327c27503aa))) (q (q (w 0x18d4329428d851a 0x2c92328c38508fe 0x197649c80c50186 0x153c1f582e90b35) (w 0x14ba332c39f07f2 0x1ac1c28665088e 0x24cc33988908d17 0x1aa61c38a9a8d1b)) (q (w 0x124c24c84610569 0x1bde3ec866e8dbb 0x96c380c9c71105 0x1c263a3873b0e07) (w 0x119c1bb89130d8d 0xf9437084011706 0x212c193860b04f2 0x1c8c39481d504b6)))) (q (q (q (w 0x2d242b6874909be 0xc9e39d854f0e12 0x1b022b6c9210e81 0x111c37087bd122a) (w 0x29461483ef0e26 0x1d041cf8ab7166e 0x1ac20f854f087a 0x17745a486168c17)) (q (w 0x14c415b86870e8e 0x24a45a4882a856f 0x1d0417483070162 0xe940ae84410022) (w 0x2d4436e8497056a 0xadc0eb86c701ee 0xade03585930a9e 0xe1c24b80f70d8d))) (q (q (w 0x110415a461786ee 0x3dc3a086dd092e 0x75c41786c71242 0x13e449589f90d5a) (w 0xadc3948b490e8e 0x164c30b822f0e46 0x107c220864a856f 0x3dc24b8b35056a)) (q (w 0x187e30f89c28c97 0x30843a386170041 0x24cc1f2829d0e46 0x164c3f286c10d7a) (w 0x1d2439483fb0a9e 0x182c39140218502 0x845f889a9056e 0x2bd2010c3fb0b26))))) (q (q (q (q (w 0x182c314429d845e 0x2d243a3829d0e46 0x1b8422383fb0b26 0xa0437046dd88ce) (w 0xadc2238467044e 0xfec4d4860b026e 0x26a411787230e92 0x89c6258742844f)) (q (w 0x116c309460b8e92 0x137c3a38af302f2 0x164c3a4860b045e 0x22305c2270e86) (w 0x1d2c117857507fa 0x182c11387430b26 0x1d2411387431896 0x89e25e8c408013))) (q (q (w 0x1324141827d04dd 0xdbc088427d8632 0x180407288088223 0x127435386ad10e2) (w 0x12d41a481a281cb 0x2d1a0d1c1250966 0x11dc3a386530ff6 0x12f61c2842f1666)) (q (w 0x1fec4958b470e8d 0x182e32a86530fb2 0x18418b447b88f6 0x1c2604983ce8c27) (w 0x131e4a489b3098d 0x1872386c43708f5 0x2c2416a8c39073a 0xf6409a82eb0a6a)))) (q (q (q (w 0x1f343b883dd0fe6 0x1c4648387a2873b 0x1d02389c1f51775 0x111c32f8665119a) (w 0x1ac31f852f0b7a 0x29e409a877a8ccb 0x51c3a347158a72 0x113c46c86bf168e)) (q (w 0x51c0118b08828f 0x10cc2118b710b62 0x6cc35385b30c36 0x159c58f847b070a) (w 0x1ac227874b0e7a 0x8bc3918c270e92 0x3ec3be41478e9e 0xe742d9861b0b62))) (q (q (w 0x11ec20f84330846 0x1d240a38b490e8e 0x255c613806b0e82 0x8bc391874b0e7a) (w 0x275a07dc74f089e 0xe763a781478c16 0x11ee49589d90d65 0x11ec3a382e309f5)) (q (w 0x13dc086447b8066 0x14841c2880302ee 0x2c0c562850d06da 0x197400384d90942) (w 0x153c22986e1088e 0x1d0c21b839d0dfa 0x182e3a7822f01f6 0x1c66174882b0b59))))))) (q (q (q (q (q (q (w 0x1c641f58393123d 0x24ac356882f1152 0x11ec3a0860b0e8e 0x114c37084470cba) (w 0x10dc1ce86fd0a9e 0x8bc39180fb0e86 0x1a3435d40fb8e9e 0x14b223dc58b0d82)) (q (w 0x1abc57083e503a2 0x132c432857b0706 0x1ca423d827b04fe 0x114407d8749026e) (w 0x1c8c21b839d0896 0x1d3c3a5873d045e 0x1144265825481f7 0x9fc13d873d0896))) (q (q (w 0x10dc09b814708f6 0xe0e41d874284ab 0xaf212ac2550e9d 0x1ca412a439d91fe) (w 0x228449542558976 0x17e43a187d9073e 0x7d43f6821f089e 0x43c3a08ae110a6)) (q (w 0x129c25482c91056 0x14143a5873d09f2 0x211c0a9460b8e8e 0x19f4357892b0cde) (w 0x1f1433489330bba 0x1d2c39e860b0cda 0x54e28a874709f2 0x182e08781d11171)))) (q (q (q (w 0x1a362c388bf15c1 0x24ac3a0841f0641 0x1d0c3ec8abf0cba 0x87c223844f0bf2) (w 0x2394370868d0fda 0x1d2c39e81530a6e 0x14543a4854d0dfa 0x13e41c2860b0a2e)) (q (w 0x112c45e41538e8e 0x1d1c27c81530846 0x9543a48683070a 0x22c20a9c74f01f6) (w 0x15ec4fc86ad029e 0x1a0c3a384f9086e 0x9543a4838502a6 0x53e174874f01f6))) (q (q (w 0x205c223844f1315 0x4bc0a784d70a8a 0x143427c8153070a 0x1d2434187470a9a) (w 0x53e3a780fb04aa 0x14aa0a9c6831275 0xe144014321870a 0x1d240a78153086e)) (q (w 0x53e07d874f04aa 0x1d020a9c3850cc9 0x113c3864255897a 0x39440144bd8e86) (w 0x13e421780e59256 0xc8e06183228c17 0xfbc1b186e1166e 0x107c2a7839f16d2))))) (q (q (q (q (w 0x200c3a1844708a6 0x1d041c2883b161a 0x80c3a487290c16 0x1d3c37e874709f2) (w 0x182e0a7872301f6 0x1d24394854f0705 0x182c26f86830ae6 0x53c39180fb0e9e)) (q (w 0x53e58f864281f7 0x14ca1c1c7e50a75 0xfe425e453b83a2 0x200a25ec74f01f6) (w 0x1d0412a842f0b0e 0x1cf42658385097a 0x95613d874f04fe 0x1d3c211844b028d))) (q (q (w 0x1d0c17584c4828f 0x11dc217874107f2 0x1aec35f88a30cb6 0x14541be84510b12) (w 0x51c12a437d8e9e 0x1d0a0a3c0fb06fa 0x1d1a12ac3f911aa 0x1fec35883831256)) (q (w 0x28721bec6330c76 0x13e448f892b0a6a 0x1afa25ec7471056 0xe1425e8383153a) (w 0x9543a0842f06fa 0x3ee3a7814701f6 0x1334267805311f5 0x1b1c5918686828f)))) (q (q (q (w 0x118c1bb82b50a66 0x185a12ac4930932 0x107c22189f90fe2 0x2d243a384f904aa) (w 0x30bc37080f507fa 0x242c98bb10e82 0x95607d87450e9e 0x18042d887dd0e39)) (q (w 0x1a9c35685bd0f9a 0xac4122857d0d66 0x3d412a81c90f1a 0x30bc135827b0dc2) (w 0x1c8c3a384f910da 0x1d041fe829d1692 0x164c3a5873d1762 0x1d3c07d87450012))) (q (q (w 0x268c417856c84ab 0x107c49582b70d5a 0x8437080f5166a 0xfec5a487470dba) (w 0x1d14004854d0b26 0x1d02010c74f01f6 0x1d0c2a689a30546 0x2c143a384f90042)) (q (w 0x3ec3a285930012 0x241c3e7429d8e9e 0xb443d180ab016a 0x1ac27c8acb03b6) (w 0x184412642a3872a 0x3a407583ad0106 0xdcc1d680e68563 0xa1c12685210c22)))))) (q (q (q (q (q (w 0x10740d040e78562 0x28404f82430a96 0x1d1c26c84a101ce 0x1d2c39e83ab0546) (w 0x1b8407a8459088e 0x843a1825508b6 0x153414e822f0e46 0x1d3c07d87450012)) (q (w 0x2860eb89f8813f 0x192c20f84f90d8e 0x2d2430b8b350e8e 0x1ac04f874107fa) (w 0x116c37080f5088e 0x1c8c010874304aa 0x242c9829d045e 0x263a780fb0e8a))) (q (q (w 0x86058890f1325 0x2f7a04fc8d71301 0x12b40ae83cb166e 0xe7c1f9809f0882) (w 0x21fa073c3f70aa2 0xae207dc06100b6 0xfaa117c2f505da 0x9562a783f9073e)) (q (w 0x1a4214ec41f113d 0x1f40d242a38186 0x13020d2c1e101e2 0xe4c29a83eb05d2) (w 0xad618d84708563 0xade228837908ed 0x2d521bec45b0c51 0x297c33e43838606)))) (q (q (q (w 0x154c0048326883b 0x13741468746864f 0x15dc0a9872309be 0xba42a980090e76) (w 0x54e193874504aa 0x1ac23e84a50cb1 0x2d243918747070a 0x111c129874909ba)) (q (w 0x15dc193874502a6 0x54e2a980090e76 0x1d1c39d84470b01 0x154c004859701ce) (w 0x24c18e425382a6 0xe7c59b8ab705ce 0xa341a385ec851b 0x445b4870f116a))) (q (q (w 0x1bf407383f304a6 0x154c0048597073e 0x2e9c11040e782a6 0x1b0435d89330ce6) (w 0x44174827509de 0x242cb873b073e 0x1d2439481530aa6 0x1f142e0401181ce)) (q (w 0xf2435c87470592 0x1194240899d013e 0x1d24008844708c2 0x241cf859701ce) (w 0xd8a008c1530aa6 0x24c161409f8f82 0x24e12a8b690e1e 0xa8a073c2b505cd))))) (q (q (q (q (w 0x107c5744153818a 0xf2c3a280110e9e 0x54c62f4253873e 0xf9c16482e31622) (w 0x24ac3f2874704d6 0x1f641f9874901ea 0x243434a87fb0d2e 0x1d3c1cf85550d3e)) (q (w 0x6d42f241538022 0x29bc44c880b085a 0x1d2c39e8281082a 0x1d3c2aa86a11266) (w 0x1cec0a986e10022 0x220412d824f04c2 0x11044c080110e9e 0xe7c1e58253083e))) (q (q (w 0x1d3a0a9c39f16c2 0x294008825394de 0x6dc2ab401182a6 0x441fc825282a7) (w 0xee13a803a84a7 0x21fc146cab114cd 0x34c02d80a706fe 0x16f43a5873d185a)) (q (w 0x157434f865b0d42 0x1d3c1fb874504a6 0x21fa008c01107f2 0x94e056828d0712) (w 0x2ada146c0770119 0xe7c1fc8b370126 0xb0e0e185208547 0xc76287841d0a59)))) (q (q (q (w 0x209c16884f90b49 0x253406843278f8a 0x12cc0d38218868f 0x295c3c241a7824e) (w 0x12d411d82c087cf 0xb0409480148583 0x107621e857a8583 0x284a238c1270a11)) (q (w 0x1296035815703aa 0x1d3a25ecc0b0961 0x6040d044c194ae 0x2f3442945098c22) (w 0x103a2b6c8390786 0x2b9a207c397084e 0x214a2bbc4410886 0xa442c281af066a))) (q (q (w 0x160658d8a4d052e 0x11ba2c2c0f716a1 0x58a2d2c31b063e 0x171c2cc85a70732) (w 0x166602d80610b86 0x96414781910af9 0x15ec19a833a8bdb 0x243434b87d917d6)) (q (w 0x1a6a19dc5550d3e 0x25ea305c4410886 0x7bc1ba804b037e 0x190e1328bb88c2f) (w 0x31c2325c0f316dd 0xe940ae4665817a 0xe962a8865c82bb 0x82a063c4a1018d)))))))) (q (q (q (q (q (q (w 0xf7c38e420b85d6 0x1a365188c6a8cbb 0x311a1efc3df1405 0x28c42c04691864a) (w 0x1a60a580688b03 0x1b1e3138be50bc9 0x2ffa36ec00d0029 0x1bf62508b290246)) (q (w 0x15fa137c26f0631 0x2f84067470d8812 0x1d5238cc0d300b6 0x201238dc76314ae) (w 0x8d4110471d84be 0x2a342774237846e 0x8b4101471f84ea 0x119c09689ce8407))) (q (q (w 0x193e327892a825b 0x3b41ba81c30a3d 0x124217fc0c505fe 0x162228fc38b08ca) (w 0x7a21acc35906ae 0x5fa3a4c17b0302 0x119c151417f88c6 0x9d455680c088c7)) (q (w 0x1dae287876195e6 0x9d429c86a509dd 0x187e30f8a4e8ef7 0xc423ccc06b1535) (w 0x73c5dd4311870e 0x8840fa81d500be 0x26c07547bb946a 0x143c23d409b81da)))) (q (q (q (w 0x15c23e1c13701d7 0x1fc60947c98456 0x1f764b981c08fab 0x2b1225fc4bf0b11) (w 0x1fc62a2853f09b2 0x10621bcc37908f9 0x20c0e1897300a2 0x1f9a041c61106da)) (q (w 0x704562831b000e 0xe6415c41c38942 0x10661dd83b7072e 0x30ea308c42d14dd) (w 0x1fec32d89db18ce 0x1a8434a869f0c1e 0x1fd618782750aba 0x14d438a83550739))) (q (q (w 0x18840b18a4f0b5a 0x16e421d88270f8a 0xb4406a88b30b6a 0x1abc337435580d6) (w 0x2c41aa439d8cd2 0x2b5a400c79706ab 0x196c23c480597c2 0x212a23cc44f0d3e)) (q (w 0x13e416241d983b2 0x92c4db83b4858b 0x129c335839d0c76 0x6d426b82bd0936) (w 0x4bc174803f0a1a 0x26240e785ad010e 0x175430e867d00be 0x17e03581d509f2))))) (q (q (q (q (w 0x287a043c41f10f5 0x7d45b241cf889e 0x1f341c8439d8496 0xb7c1e843918fa2) (w 0x26944bb84fa8b5b 0x55c521812f0216 0x55e03588a90bae 0x2494144843f0631)) (q (w 0x115412d82911262 0x1d2c13a8a1f08b2 0x154c004873b0e7a 0x175621e88e08513) (w 0x154c0048b3d0e75 0xa243a180110e82 0xa262298a3a8013 0x168c34680a90ea5))) (q (q (w 0x34c055805b01f6 0x183c2de87d9019e 0x2a6479865f0caa 0x2a82144c2790511) (w 0x23d2049c39f0126 0x10dc414466b84b6 0x55c33f468d84b6 0xe14581850d0802)) (q (w 0x7c054440183aa 0x6dc3a3401f91e6 0x1e8c0c98ada8153 0x19bc5a980b51786) (w 0x1d2c19384f91256 0x1a5c3ec87c50e7a 0xb44004874f0ab6 0x166429a856a8ab7)))) (q (q (q (w 0x19fe06a816300c2 0x10dc12d858108fd 0xf7461682ba8b03 0x11dc19a857a8577) (w 0x49427143358866 0x14ea23bc4b1096e 0x145457084b18a02 0x2ba43a7453b870a)) (q (w 0x1d0421887450012 0x15f239dc7450022 0xcd42658ae109e2 0x1f641b0865b07ca) (w 0x1a7423c827b04fe 0x27ac34b86950d3e 0x1cf43a583850aaa 0x1d0c004874f089e))) (q (q (w 0x52219ac7450e76 0x2b845f24149808a 0x99c363447990a6 0x117422b87d90ff6) (w 0x1a5c34a824f04c2 0x1d2c2aa888113d6 0x10f4004874f0e7a 0x63c29644f18502)) (q (w 0x28343a7418f8afa 0x6442f4473b8012 0x1d1a2f4c52b0a62 0x1d160a584db0ab6) (w 0x1cee008873b0e81 0x156c3a2895d0e8d 0x1544286873b0e46 0x30222adc0110e82)))))) (q (q (q (q (q (w 0x1d3c28681ef09b6 0x2b1c3b847238012 0x1d0c391812f0e77 0x1a8449986950ab6) (w 0x156e004874f0aae 0x1a84499873b0d29 0x155c2ad80a88e47 0x243a7873d0e96)) (q (w 0x130600484c08153 0x8022adcb0f0991 0x443a18ba10a02 0x1624260873b8e82) (w 0x9ec13f87d90ff6 0x202c3b786970d2a 0x1cf43a580a90aae 0x1cea054c0090e9e))) (q (q (w 0x1dbc260c73d0e96 0x1f64405827f04f6 0x1a543fd85890d2e 0x243a787290aae) (w 0x243a780a914ae 0xba41c887428153 0x1d3c2ab86950152 0x8dc2f147298012)) (q (w 0x148c18a8a3501f6 0x132434c870d0a02 0x11d439e874b01be 0x24cc28a8517066a) (w 0x243434b87d90d42 0xf4c4f585570d3e 0x1d04004874f0676 0x37e05482e90022)))) (q (q (q (w 0x1d0406f84f10dc1 0x220206fc7290022 0x26dc1cb840f01b2 0x1cf43a585010996) (w 0x1a5c41385150a2e 0x1074004874f0aae 0x1d3c2ab86970fb2 0xf5c3a140d98012)) (q (w 0x3643a0826f0022 0xba439e874b0676 0x1f6428a85170152 0x155c34a87cd0d2e) (w 0x161c13d80090e9e 0x13042c4401181be 0x3664138b0e8153 0x1f643fd8a570151))) (q (q (w 0x1a5c34a827b04fe 0x442ab880b0ede 0x252004c0090e9e 0x25400440119336) (w 0x37e19c88948153 0x129a19ac8010f05 0x2fc00943d785aa 0x21fc28140bf82ba)) (q (w 0x110c31183c8881f 0x13062278abc883b 0xf164fd83c50435 0x2d1422787f316c9) (w 0x162c1af86c689e3 0x73442946238b1a 0x16b622185ac8d8f 0x19820fbc1f70e25))))) (q (q (q (q (w 0x1c72370c4ab166e 0x1c360f985b510c2 0x28f2389c44f1475 0x2ec00a47299266) (w 0x16be2d786c28e77 0x13ec25982dd0a15 0x932361c4d90942 0x1cf628581770a42)) (q (w 0xb9425981290219 0x25cc18d88070a16 0x133c2668177028a 0x1bf2086c4a1049a) (w 0x232c1dd414589b2 0xe14536877c85cb 0x136425080290a1a 0xb8c1a68af88053))) (q (q (w 0x13642508b2f0f6e 0x1bf61f28028869b 0x1d0635d86bd1152 0x682170c2e10019) (w 0x13520bdc71702f6 0x27a43ab44d586da 0x15ea3a1c7550dc6 0xe5449a47459246)) (q (w 0xe4c1f54747885e 0x2ccc49a82e9088e 0xeb216bc42f05ae 0x11941f983ed0a8a) (w 0x11243ef42fd85fa 0xe0e06283828e97 0x98412781cb10a5 0x1d2c2fa82cd05d6)))) (w 0x10dc4a0894511d6 0x17d627c806b070a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1396277519539568659),(2,1769950938648330244),(4,1474612),(5,163),(6,119860593524869),(8,42705668583689965552067585973433802888),(9,119860593524871),(10,9798992004),(11,119860593524883),(12,9187586557925245067445),(14,7748133028312515919595877559246854),(15,3911146643373519552577),(16,5839167529),(19,62871669684270893737582734),(20,111233277590181553715814408),(21,92370050818182),(23,125355601207437),(25,1121514519010779269),(26,8560320698774942154901),(27,633894821650777292974023303328),(28,111230362923552012587769936),(29,1441218408326119489),(43,180324604715015),(44,153934379515911),(47,4638889877527028380684490755834952185176137769),(49,208913316880444),(50,486442088821719057),(52,111233277801860082050605073),(61,539804728798110070748749037703),(65,4990064567660894356052554785489055),(66,68009715161149553970987158),(67,27986206821),(73,616563056527164675221070561412),(74,869298644079460514),(75,1062977070778040357),(76,25502916709),(77,8191210140627843047566),(78,2548009),(79,75264118782212949673697493),(80,486439342659936273),(81,794689),(84,869298643609600052),(89,60480052568111),(92,2883681),(95,74357239914028594649202823),(96,495452589698727998),(99,1121523316177617062),(102,454910296172298248),(108,229254550478933),(111,25501999173),(112,1724930338490408986),(113,8302025743299115630788),(114,495455339551694940),(115,8412724226536854765700),(117,6912720934),(125,218257487446025),(126,23623114832),(127,9445746396616225054880),(128,609138741206458775317888958598),(129,32039670540123508146487300),(130,25300942910),(131,20804157471),(132,209464347893808),(134,609138438975003873309863084200),(136,15436669071),(137,14020070489854126342204),(139,10773132750418941878276),(140,202317387915312),(141,10773348927599370608644),(149,1112492474403037348),(150,77379554463065167250063519),(157,196819964190727),(158,10847144907794660253702),(162,75264155698213594986782852),(163,74357719601440902302081201),(164,126455515504777),(166,56631627595817),(167,1044962113653235753),(168,125350835830825),(169,66527567847490),(171,15533280033379619045417),(172,26391030824968),(173,74357461301979076927676551),(174,9076811514592278274183),(175,1121520016703365301),(176,9076770979996205637767),(177,1531279404348096532),(178,162734633459748),(184,70126220762169645747806343),(186,1769972931565568044),(188,9445602261633180950629),(189,75264155698216895467897005),(190,196819494387799),(191,77379554476576516424859807),(193,262474118076930293647676858374),(194,210031417614384),(195,991329),(196,102266259734690),(198,1657385143259996197),(199,1711570175923159085),(202,10773389486384832880644),(204,864795044183654568),(206,9187519006129589231785),(207,68915560935102388437680260),(208,16846110906),(209,8560320698773063147653),(210,62871669760841434258464913),(211,70126147164347284642439316),(214,20804149295),(216,25635987503),(217,5839118344),(219,207265056202818),(220,77378373727310567179542673),(221,16040706225),(224,9076843046387410649286),(225,74357498236007317709045928),(231,6510272577),(236,21475368977),(237,454911396824817684),(239,70126220762169095992148113),(242,869296994543485073),(245,1044962115263848510),(246,105564995911824),(247,1071984270166769830),(251,32038969419713175794016260),(254,38484249288712),(256,25502253101),(257,1121523315305259177),(258,29140413874196),(261,6510272591),(275,15237506057473452728359),(279,32040334654437557770166290),(280,29058670633),(283,20804247611),(285,8560320698775009263749),(286,67102467322050530428240014),(288,463926292795531332),(289,1108009767241474203),(291,77379554463065167451660447),(292,21542789182),(294,74357719601440902301991080),(296,188022327492615),(297,871594416375427372147363979282),(298,1121518367436087494),(299,15532635927911988576300),(302,8120336401),(307,25502064717),(311,940866469711874052420989829166),(312,222122824515649),(313,170428664692767),(318,63140479972914693891805919717211258943),(322,8121057372),(324,53332488495135),(326,62870636594538024132509831),(329,13909390025410459738174),(332,53332152991809),(334,1810497),(335,609138438938087850119192182918),(337,9187478468785342161058),(344,886439425257565840973453123667),(346,123160269267102),(347,193520556802127),(348,32039855016569794759639046),(349,6937277362911205770398609581899794),(350,32039670540121858879045636),(351,222108194734179),(352,574473397570477072627467960454),(353,16040706239),(354,55531511750697),(355,8597155632980245651604),(363,9076770979988890198101),(364,47834460708929),(365,14315123807345938309124),(368,1031444175261311109),(370,1481734860644581396),(371,125358017388676),(380,841832173078940895165951410182),(381,99143944944950097314693188),(382,609136625549353934474159186088),(383,4665503919204764488503998788255879),(386,9076811516241478590614),(387,126457663250566),(389,576945348160505232766885339284),(391,67),(392,1477219165248036872),(396,15053020595190753755202),(398,486445391383396400),(400,202317522370657),(401,64987400486003394837790852),(403,229254953082900),(404,3911128621277153566766),(405,1319612968828518444),(406,65894242622850078675615876),(408,55531914534989),(410,963886875268530217),(413,8120803398),(416,53332153065480),(419,153942903357460),(422,9187519006129857929349),(426,58280894963753),(428,25636249679),(430,202317387915335),(432,27716673615),(433,9187514498681872752846),(435,990910679572848773),(444,193520556818511),(446,55531511930911),(447,23623114829),(449,8523368657784919023751),(452,2293767),(456,227054990180414),(462,4362584123),(466,69823657410009289765150852),(468,981902380739747986),(470,74357498236005667501834391),(481,202317387800623),(482,574473397238435683150463410340),(491,1603340847750594565),(495,107607015996085506029576196),(497,827489),(498,3481969),(499,123159530381408),(502,999917878962077846),(505,8523409190731657134287),(506,1062975421307985957),(512,9187519006121870762025),(513,207263780880446),(517,544758907139085351666620579974),(518,1531276106215890964),(519,61146637964376900790722446981525979140),(521,8265114239653071323284),(522,991239),(523,25501802541),(524,102762605791365006471888902),(525,7121258459653295325332),(526,77379554463064068074348704),(528,123314344747336099095494722),(530,23623114843),(532,712789),(534,222655533981702),(546,1013430326977396884),(561,75263934296753965240696991),(568,8449626711987857039533),(571,74962108715263623284949125),(572,945818229869015573520586326060),(573,60480052248614),(578,74357239909522245437104278),(591,1941645),(594,1333171052481945638),(597,990910679572979859),(598,9076811514592278274198),(600,202315508588585),(604,96717976684280812919078977),(606,71335183677961896652873934),(607,1720431688813174823),(608,6510272553),(609,25502064705),(610,188022998622278),(611,4058747620308732420134),(612,2150173131189928875084353894891550),(613,4021795574920528740398),(616,1026939476591943827),(618,9187555032727920631942),(627,25636233287),(630,195720251220036),(631,25636487233),(632,436896996973330492),(633,732948758531360015135107252228),(634,180326282944580),(637,1121523316177797284),(641,980559736200540834082450784297),(642,195719848542285),(644,138004750090439),(645,15906472108),(649,1657381293090275375),(652,210013633912911),(654,9076838540037728886919),(655,68010194893611054184792209),(656,16040706222),(660,8523409190731657158863),(663,53332622835753),(669,7464201588872649363937341196460073),(673,495449291499372592),(685,56494339993990114379708428226505752606),(687,991273),(688,210014103650369),(689,23959429223),(692,124830667718256849698144343),(693,881501563282706316697627066372),(694,520014602449187916907711943316103573749804),(699,8302030245798761267240),(700,9150598493085333971064),(704,940940827135368202111934808129),(706,77379554463065167384551569),(711,8449622214436684669076),(712,56630687612959),(716,12545105580344356651017),(717,5369282568),(718,1751958533056086060),(719,6913040481),(720,58337681405931763667296401),(721,1823994134176776196),(722,123160269340877),(723,1824004582758588422),(724,1265562078530912276),(725,1540401502701559815),(726,8302007727800557142149),(727,29058572324),(728,18790817812),(731,3449113),(733,3514649),(734,3547417),(735,3416349),(736,195719982784580),(738,3252517),(740,3350821),(741,18790645767),(742,3252519),(743,252559716987521837668862312452),(744,3350823),(746,5704785968),(747,3449129),(748,3481897),(750,3547433),(751,14352044320389790793794),(752,29058474004),(753,1783483730447679532),(754,1819512527466643500),(755,1842030525603495980),(756,7464199112991943486774798014808080),(757,56629211398192),(758,1711543784623816749),(759,4026966036),(760,186923084324932),(762,3911164660520942321705),(763,12886450351),(765,3911164643477035491366),(768,3449189),(769,175926223028269),(773,9150598491986426708088),(775,3547457),(776,222659225337862),(777,180325276221445),(778,14462706768234515324934),(779,589329584920774334878307631272),(783,3984951630218240991273),(784,3481929),(785,945818229869006560823505010732),(787,14942340130748496445506),(788,55531646189599),(789,14610298737421724516418),(790,231453774987314),(791,9187523510829533823168),(792,486444291267928132),(794,27716804670),(795,210031417851951),(797,3514709),(799,2293801),(801,869294245831614633),(803,1909574075458830367),(804,14094357434427549212711),(805,8301967182756440096913),(807,940866470117733941742366212137),(808,56631359143998),(813,3514721),(814,1788117074863382532),(816,864771401797632064),(818,8560320691626237665413),(819,633893309312739995191319216287),(820,3481957),(821,6778789953),(823,25502195772),(825,3449191),(826,3481959),(831,59157542524970948425174553170742149140),(832,1477236208819634246),(833,1121523316177961144),(836,227055728476210),(837,1121514519010222121),(838,53331683188784),(839,1008886589873487968),(840,767592647460862374032086139039),(841,1603336999258267693),(844,208914457780309),(845,1117012568181407864),(849,74962182511230070920511590),(850,25703202866),(852,4563542024),(853,6778707999),(858,3137893),(859,20804182047),(865,9187519006129656266916),(867,2150158270771006118245676664365100),(869,8120967199),(870,633889380303826250389373829136),(873,633894216007104708911106392080),(876,6778789973),(878,981897982155833478),(880,544758907139085347818329653312),(882,963862685744357416),(889,1819512526996881452),(891,27985223740),(893,495449289687285808),(894,128460470519690019455377416),(895,210014103674967),(896,6778527804),(897,827457),(898,202316918038545),(899,202326179414096),(900,8117526774614708117651),(901,24092926046),(902,2302005),(903,1121518367436087446),(904,2150165701131657020100063074074628),(905,53332488675390),(906,5570371591),(907,9224493560170953719986),(908,224868919058498),(909,136353670496320),(910,20669964338),(911,7382507580),(913,207265391632422),(916,29058818110),(923,208914457567291),(925,959366236432547972),(926,609138136743548968002765029544),(927,7859141737249454235781),(928,14131327483777693523976),(929,963886881376026688),(930,22885007452),(931,55531847475285),(932,105565667074216),(934,14965989441),(944,60480052453441),(947,14056914439506230026281),(949,6912925761),(951,25300942925),(952,227055460081702),(953,846777897163571333),(954,126451958202433),(955,27985281116),(956,210013029638203),(957,7382655041),(960,1116972980930379896),(966,1783483730447704105),(972,5369266217),(977,14610298739071461736514),(981,1612349146650951721),(984,869299742987010207),(988,175926223011871),(989,51513588692381987110176885430571819016),(990,25636356127),(991,532521),(992,15034196175),(993,6912720937),(994,3416421),(995,3023205),(996,9445854497300932993205),(997,74357498236005669179801735),(998,3383639),(999,391858252256149512),(1000,3383607),(1001,8781695141198728511496),(1002,62871780459304331032797317),(1003,25636380703),(1004,3416445),(1005,3121505),(1006,74357498236005668575887494),(1008,2293909),(1009,1071984270166614182),(1010,25636429886),(1011,8560320698774942482564),(1012,51682885648404),(1013,51682885648401),(1014,51681207664678),(1015,23019110462),(1016,75264155698213046371811462),(1018,66527567814721),(1019,119998505561556614910197764),(1020,51682885287956),(1021,3383679),(1022,3137917),(1023,51682885648446),(1024,963825851366547497),(1025,60480388038736),(1026,252565763055637102945328340998),(1027,1044961022799610052),(1029,8121073726),(1030,8121057340),(1031,8120967262),(1032,2150158273491421307821162794336277),(1033,9150310206077084893214),(1036,53332488126472),(1037,3137889),(1038,56631359160400),(1039,47832916811784),(1040,21542715454),(1042,56630687875110),(1043,3416405),(1046,1724931989905834064),(1047,3449173),(1048,3394583760616229994504),(1051,68916815471344631917691028),(1052,25636356161),(1054,999917878962077875),(1056,56629211414576),(1057,56631627317286),(1058,170978420686879),(1060,1319612968828543017),(1061,21475369008),(1063,210563859578960),(1065,262470492037476332793191841836),(1067,959370087072440467),(1071,28186255408),(1074,59380540866640),(1076,9445854497302006636713),(1077,3449209),(1080,3383655),(1081,23958708286),(1082,32947139699609123282214956),(1083,60479918030896),(1084,35738154844198),(1085,27985223772),(1086,2695449),(1087,1787965337157812228),(1088,8120926268),(1090,56630687997990),(1091,16846151855),(1092,27716468774),(1093,35738289045542),(1094,170428664791078),(1095,226503757905980),(1097,50581897461820),(1099,2398355979150169522184),(1100,20804059167),(1101,794655),(1103,753729),(1105,3449175),(1107,463922444504809542),(1108,3449161),(1109,56631359160407),(1110,609138741206458775317888958597),(1111,210560637878310),(1113,414377899525832712),(1115,163284859355184),(1117,9150553421901131186296),(1118,486442092378947664),(1120,6510329921),(1121,53332488618044),(1122,1860040527677218855),(1124,27985281084),(1126,193520556744784),(1127,6778789982),(1131,567044548113810799563835556045),(1132,3514711),(1133,8560320698774472663204),(1135,6912925781),(1137,170436315299878),(1138,53329669701663),(1140,23623114846),(1142,1112516666678870180),(1143,1026926273861558336),(1144,1896106160080855138),(1145,23623114844),(1148,25703227454),(1150,59377990484028),(1151,1603336999258103813),(1152,180325276237865),(1153,1661854653530554376),(1154,972895731307806868),(1157,3121433),(1158,3514697),(1160,6510256169),(1162,29058301960),(1163,59378191638545),(1165,15906414781),(1166,1531279404817883156),(1168,186923755470933),(1171,70126147164337936846782549),(1173,25502195804),(1174,53332622753860),(1175,1333157301674344456),(1176,6174548028),(1177,3547447),(1178,55531511914578),(1179,27716730945),(1182,125355600748584),(1183,115459537063187433825083441),(1184,436899746759081992),(1185,56630687997993),(1186,53332488536072),(1189,6778789980),(1192,8120705065),(1194,436899746758688776),(1197,1265558230038773780),(1201,7121298999747529670705),(1203,154487222845510),(1204,8301899612819110232080),(1205,56630687957000),(1206,5704925204),(1207,17248551009),(1208,5704925244),(1210,39036823601159),(1212,1824111785142272006),(1213,95668787273862),(1218,33551491928950896100589612),(1219,26391030841364),(1220,162730942472230),(1222,1612349146651058246),(1223,1860047126156468294),(1224,3407880),(1226,74659729681894428019957924),(1227,180324604715016),(1228,18791702536),(1230,25636429918),(1231,186922681647124),(1232,3137895),(1233,9445854497301537136824),(1234,1121523316177813670),(1235,187472101801992),(1237,3121509),(1239,1013428127954141332),(1240,9076811514592278274246),(1242,1031448570488528965),(1243,262471398990104467996261335084),(1244,1035907085977919529),(1245,846777897162416149),(1246,7121289990348714803263),(1248,196819494412329),(1250,25502064699),(1252,56631627218982),(1253,153937332297736),(1254,25636298783),(1256,4058770141607484588068),(1257,196819494412358),(1258,202317388111920),(1262,71938096822548198350643345),(1264,34088082022438),(1266,8120868924),(1270,9076843046387410583663),(1271,126458065182804),(1272,1035945576267300947),(1273,25637412967),(1274,2924825),(1275,9076843046387410083975),(1277,1022420481855627428),(1279,180324470497288),(1280,1022418282630906004),(1283,8449568153646822473861),(1284,1612349146651205670),(1285,15237470023728966729732),(1288,5839167548),(1290,25502244924),(1291,2891861),(1292,1711493216954122300),(1295,6308945985),(1298,24696938544),(1299,6912745513),(1300,3023129),(1302,186922681647172),(1303,25502122029),(1306,20804255763),(1307,196819494412326),(1311,67103315944335515105501319),(1312,75264192600716641195188359),(1313,162730942472228),(1314,8117540287063797440645),(1316,981897982156210240),(1317,14020966698481915232301),(1320,227055661408321),(1321,9187586560124268249257),(1322,24696938576),(1323,991317),(1324,153937332477957),(1326,1612345298024915023),(1328,991240),(1329,20804558910),(1330,1603340847884836932),(1332,1603336998922854436),(1333,262470492037476332790708486148),(1335,991252),(1336,990910129817288852),(1337,208913987674157),(1338,25502244949),(1339,108312969494662),(1340,18790817799),(1341,193520556802065),(1342,1333121018260463657),(1343,9076798002144061571207),(1344,3514388),(1345,1220729),(1346,216195324518236168),(1347,8265123248502197600404),(1350,210560839303228),(1351,51681409089596),(1353,35738289143828),(1354,1585447395251560456),(1356,6308765744),(1357,5369266184),(1359,180326685523973),(1360,8412688192243149996164),(1361,195719848419405),(1362,7859209291242790887558),(1363,74357129233564152391516306),(1365,1035947774888738918),(1367,14942340134597927993410),(1370,154486081880105),(1371,1121517267924459668),(1372,6510313513),(1373,26391030841352),(1377,55529699770416),(1380,16846135482),(1382,20804059155),(1383,60479649857628),(1385,125358687658070),(1388,22817710162),(1390,9076770979996205047879),(1391,51509735027119074660946957828498800644),(1392,32039854985043497655459884),(1393,7674638256168252850309),(1394,210014103412795),(1395,981897982156013608),(1397,7248552030),(1398,119859452272786),(1399,53332488675410),(1400,196819494387791),(1401,6912983127),(1406,9076770979996407218326),(1407,7859128219301800099880),(1408,20871700542),(1409,1121527164602982497),(1410,1153058409308528824),(1411,25636356175),(1416,22012264465),(1417,75264155684703894810968198),(1419,1603340847884836900),(1420,6510305367),(1422,25501900845),(1424,6174548009),(1427,1477232909949198377),(1429,66527836299302),(1430,20804280370),(1432,532533),(1435,990910679573217413),(1437,5704785980),(1438,696385),(1439,7268863942938726662278),(1440,3514421),(1441,991297),(1442,188572754436161),(1444,1153058409308528856),(1445,154488632115248),(1446,991285),(1449,195719848296484),(1451,27985092668),(1452,9076770979996205965462),(1454,1724938037689598020),(1455,1153058409375654104),(1456,972894631594926228),(1457,262471398731841043765072871468),(1459,495452590437023814),(1460,1121518367436087431),(1461,4058770140507771895876),(1462,262470492037476332793393266734),(1464,180325276221481),(1465,262470492037476332793393168428),(1466,391858252256149545),(1468,2293777),(1469,1860047126156558374),(1470,767554864211920813935112372268),(1471,8121016382),(1473,202317522018321),(1474,15906472125),(1475,5839167553),(1476,609138438975003871652071751730),(1477,15435694147),(1479,188031454339154),(1480,999917878961823879),(1482,999917878961578119),(1483,950360688592978068),(1484,210014103625815),(1485,10920756244804012417032),(1487,210014103592991),(1488,262472003526792244406432153644),(1489,92368640942129),(1490,72241841050086833722220694),(1492,484580037223544979833145699940831188074540),(1494,1720435536634175550),(1495,202317522280496),(1499,1860157077789138982),(1501,262463237744544753136515039236),(1502,549710667369995814319500083332),(1503,262474117818675876615743135750),(1504,1657385143260405839),(1505,25300926543),(1507,8117526774614708363397),(1508,117661570228361),(1509,25636487227),(1510,208914457813083),(1511,5192853998051469872759626200776862),(1512,188022797295635),(1513,9076870068535266394247),(1515,2150158270771006118243477641109550),(1516,8560329690578819547270),(1518,1477227411719389189),(1520,1842018981268070406),(1521,1121523316176773159),(1522,25636093999),(1524,7121289990347640266801),(1528,1153058409308233897),(1530,7248453714),(1531,6778708053),(1532,9150598490336890331256),(1533,125358352932996),(1534,9076843046387410387110),(1536,6308765756),(1537,3023169),(1538,14094924821460748640307),(1539,1661864000788856880),(1541,1031444175731146949),(1542,162730472685585),(1543,3375112),(1545,7674732831760427630725),(1546,68916446482411162749247630),(1547,22951977047),(1548,864777996249784384),(1549,62870046294216368882516103),(1550,990912329042010308),(1551,136349106503689),(1554,6912925734),(1555,6912925737),(1557,1035951066040688711),(1558,2293765),(1560,1819512527936528433),(1561,1044961022799544429),(1562,8121016361),(1563,712735),(1566,13208364209366274596947),(1567,14966120535),(1569,66527366406214),(1570,8121016407),(1572,153942903357480),(1574,24696938593),(1576,195720251220053),(1578,114851273628640098161942574),(1579,68010158000121807321170079),(1580,609136020532996765649718132870),(1582,1603340847884836949),(1584,25635971103),(1585,1035947775090065607),(1588,262472003526792244406902038574),(1590,68009752068149049088393352),(1591,1121527164602982598),(1593,123314344747336098625716290),(1594,1026938374059728982),(1597,68010268698602297154076817),(1598,55529699770409),(1600,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693848 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24823a5c2590bcd 0x1d1627c843d0e8a 0x2b9a3a7c75b0eaa 0x197c2c04753871a) (w 0x166a2c0c7d90c1a 0xe14035852f15ba 0x11f43ed866e8efb 0x17d23dbc3850dca)) (q (w 0x17d63a8875b0ebe 0x1d4605889150d65 0x187c3e7837b1021 0x10e427c830f00d6) (w 0x1f6e1ca8935084e 0x1f7e0fd80bb0431 0x1fce22083f3106d 0x20261cf83f90791))) (q (q (w 0x13ec16e8b850789 0x48c408c4a10966 0x1f643068a4a902b 0x205e12c85b50b76) (w 0x5121cec26d0739 0x51626e84a10346 0x18520d1c2f307b9 0x1fec2774005800a)) (q (w 0x21dc28b864e8c2b 0x193e0ea830f04ea 0xc3c11081f70449 0x1b2427c891683ef) (w 0x76460187049047 0x1a4e3498ba883b3 0xb44318c4f90c61 0x20a647286e28e0b)))) (q (q (q (w 0x1caa415c8db09f5 0x1140f7483385a2 0x20ee0988c68906b 0x1f641108be518a9) (w 0x181430387d10ff6 0xa3e13a830f051e 0x1cb43cb85fb0f25 0x222a2fdc30f0eae)) (q (w 0x25ea41fc2751746 0x211e0f783750102 0x1d6a426c25b0e3d 0x2146371875706fa) (w 0x107c2458ba5109a 0x21343ab48558a1a 0xcb6006832c90b3 0x1e4242dc2750e25))) (q (q (w 0x1d6a42ec72f16ea 0xa6432088618dee 0x8ac42e8c75098a 0x2e5c16482e3048a) (w 0xe4c1cf83d10432 0x291405e83670a92 0x12ac10182e9002a 0x1ede3db87308533)) (q (w 0xf643208b4510c1 0x1ede3db8151089e 0x1d643978c7d0f39 0x2e5c122822b0f6e) (w 0xe4c1cf87f10432 0x291405e83670a92 0x12ac00a82990406 0x31d422787e88533))))) (q (q (q (q (w 0x1fa63df872e8f6f 0x2943db87f18eb2 0x1c10182e707a2 0x15c411584d90532) (w 0x21861cf83930a9a 0x278450f883b1585 0x1e443ce827503aa 0xc3c3ac87a10e5e)) (q (w 0x108c29d483b89b2 0x1d7c3ad892b0dfe 0x1fbc3ec83e50d7e 0x190432288d9168a) (w 0xc3c0a8844f07b2 0x9d437287fe8847 0x20ec21187250e5a 0xe4c1cf8861065e))) (q (q (w 0x15c411584d90406 0x14e441444238a9a 0x3bc04587b7107e 0x11402585a51076) (w 0x135c0978161009e 0x1d24121823f0a42 0xcbc18f81a10302 0xcfc1a5854b0636)) (q (w 0xf24052820905ce 0x1c10184231542 0x15c411584d90532 0x17d43ab404b8a9a) (w 0xd042c0404f8e4a 0x16d42dd85bd00d6 0xc3c0a88b19019e 0x8fe335873081df)))) (q (q (q (w 0xe143cc40ef81de 0x1fc4077804e8487 0xf441648242867f 0x13c11f80ef014a) (w 0xe0c073880881df 0x39e003839f04aa 0x113c260893d15d5 0x13641018c750487)) (q (w 0x2a842a4819e8a43 0x93c13084788a77 0x15ec337842b087e 0x16d42d987d90ff6) (w 0x1ac27c81b301a2 0x1e8439787910f3a 0x14ec052830f0a42 0xa6400384d90ace))) (q (q (w 0x39e07384798406 0x12e26c82990096 0xad211fc23f0e49 0xa62290c2550706) (w 0xcfa073c4d901ce 0x39c2b8822b0a42 0x2a841e480a505ce 0x153426c804b0a8a)) (q (w 0x12e14c80070406 0x39e101814f18e9 0x8ac07381cf0e49 0x80c63a854d0ae6) (w 0x15cc115862e81cf 0x83c27d414f8a9a 0x12c0a741cf87a2 0x1a0c60581ce8097)))))) (q (q (q (q (q (w 0xb24073885c867f 0xc0c18083a1067e 0xe4c02582e90532 0x159c21145218406) (w 0x80c1e0819f0a42 0xe8419f8549000e 0x108e14c804b0602 0x15c411580ef0fe1)) (q (w 0xc0c101854d08f2 0x12c18083a1067e 0x259c2d845218532 0x1484073872f0f22) (w 0xcfc21183d1014a 0xba410183930742 0xa6402583030602 0x1cbc55a85b0867f))) (q (q (w 0x11e43e480ee8847 0x80c2a6842301ce 0xa64025830305d2 0xf2c05283c90592) (w 0x13640a7404b867e 0x83c361404b8096 0x31c1d081770796 0xb0418080531816)) (q (w 0x73c00584ab0942 0x1b0a029c4d90d06 0xf2c107820902f6 0x75c0ac40e78d06) (w 0x1c94364806b01df 0x1b0c085807b107e 0xf040d3807b83d2 0xda409780e70a92)))) (q (q (q (w 0x31bc4d283250a3a 0x27dc11580530382 0xb0434181cf05ba 0x12ac2a684a109b2) (w 0x1b22029c00b0406 0x1b3a073ca1f0fd6 0x39c3c9875703b2 0xc6c223847301e6)) (q (w 0x2d743de414f863e 0x2a643ad86e309f2 0x7240dd84d70936 0x3e402180490116) (w 0xc0c1c1848502c2 0x111c18d814f073e 0x4bc3fc85fa8093 0x2941b5837109ae))) (q (q (w 0x30741e885450026 0x12417383c91012 0x15342478499088e 0x24025820300a6) (w 0xc0c0f74049800e 0x21dc3ab812f0a1a 0x3e614086ab13c2 0x306c0dd8bc91069)) (q (w 0x3e4371846308d2 0x1c9400581c903da 0x1d5c14680e681f3 0x26620a7c00b08c6) (w 0x1d5c3608ab70b7a 0x53c37186ab0f7a 0x1c94035844701f2 0x9d447c40f98eb6))))) (q (q (q (q (w 0x3e40b0c839029f 0x1f4a07cc447090e 0x1bdc398879300d6 0x1c7c148850d0c0e) (w 0x1b8a0bdc27504b6 0x13e4355891712d2 0x5ec392875b0eae 0x159c07c80930922)) (q (w 0x8ac029800b0092 0x24003804b0406 0x20241a580be8093 0xd2c1e440bf873e) (w 0x1f2c23480130a8a 0x12642488c570ace 0xba437186c901e6 0x1d5c3e78c37122e))) (q (q (w 0x1c943ad806b09f2 0x2fc101822b00a6 0x5ea07cc54d0096 0x1cb20bdc48f0ace) (w 0x20e450f86c10462 0x2fc07c817b088e 0x80c029854d0092 0x5ea024c0090096)) (q (w 0x53c2c684470126 0x19b205fc00b04ea 0x1d6c27c84a70bc2 0xf2c05280bf0e4a) (w 0x14c02483930a6a 0x1c02582030456 0x2b840fb40498012 0xf7c337845504c2)))) (q (q (q (w 0x1f143ec87d10f9a 0x16c42da85b30366 0x1d5c03582d5059a 0xc3c392875f0eb6) (w 0x123c2b38bd2817f 0x20e427784470a1a 0x151405280bf029e 0xb241e4880907a2)) (q (w 0x8ac029854d0092 0x126004804b0406 0x3e613a825b1525 0x2fc2d8887d16e1) (w 0xf4405280f90e4a 0x1241bb8bfb1012 0x80c1158053000e 0x17dc4bd40498012))) (q (q (w 0xd941b480f989ae 0x2411582030a9a 0x80c3a6817a829f 0x6ee63e879282f7) (w 0x914101817b0e5a 0x1b2407987d482f7 0x13e461b89170dc6 0x5ec392875b0eae)) (q (w 0x864164832d029e 0xe841cf83d10b5a 0x2f41b385490a8a 0x12ac0248015148a) (w 0x12c101822b00a6 0xd9c5cb40498012 0x16c20a7ca45017a 0x5ee3ad866f1216))))))) (q (q (q (q (q (q (w 0x70639287010e61 0xa3a0ddc1bb0ead 0x115422c81cf83aa 0x6ec0bd81d9943e) (w 0x2d4a0f4c1c102f7 0x1d6c05f85b113ea 0x1c920f6c25b017f 0x96c3ab420984b6)) (q (w 0x42c0f682088463 0xe7c0f482450426 0x76405f41e98a92 0x2df205fc1ed0376) (w 0x16cc43d87d10856 0x1ac2d881b30b6a 0x96c187875f0eb6 0x8c40c9821303e2))) (q (q (w 0x2fc085817b048a 0x24dc3de86e2817f 0x1ac06585b30ff6 0x2fc0498383088e) (w 0x14ec05281e90016 0x153410185710b26 0x702049c2e7065e 0xf2404980bf8412)) (q (w 0x5429d80a503d2 0x1242b88593029e 0x1534255804b00a6 0x16d2024c0090406) (w 0x96c3ad85b110f6 0x12e10180bf083e 0x4bc111809d0949 0x159c10c81f10fc6)))) (q (q (q (w 0x14e59f8a77182a 0x1764323883f0dc5 0x6f406b84a5010a 0x133c0458181025e) (w 0xbc015824d028e 0x15143b982190ace 0xdbc02983cd0a92 0x34101854d05d2)) (q (w 0x185a015c4d1002a 0xbe2a487730ace 0x29dc2b38bd90431 0xac01783cd167e) (w 0x122411880c910aa 0x80c05f84810916 0x3402580a5048a 0x110422184d1002a))) (q (q (w 0x2161cf87f280a7 0x2f4c045c3ad10a9 0x2a8418085670a8a 0x14c00380130a76) (w 0x153402580a5010a 0x12e22184410406 0x14742b3808b0499 0x15242a283bf033e)) (q (w 0x12045b480070a9a 0x110422180130602 0x16d443d875a80a7 0x29403580cb1262) (w 0x107c00380531542 0x14e0258203017e 0x22e49888230eb5 0x2042b381990615))))) (q (q (q (q (w 0x304c101836f108e 0xb4018808b0122 0x5405e83cd0592 0x17dc0cc403189a2) (w 0x2fc1ba8ae30056 0x5400680bd0406 0x20414f408b89a2 0x80c2a6808b06de)) (q (w 0x2062688015001a 0x15142a680f9005d 0x24c460c80e6805f 0xdbc01585f7047a) (w 0xe4c2a28081005e 0x6ec06488550062 0x5405e800d010a 0x134405f804b00a6))) (q (q (w 0x110c2208203083e 0x36240848b0912 0x93438b81811591 0x153400a810103f6) (w 0x1ea015c4d90942 0x153426c84a113ee 0x1b044e686e2805f 0x21641118933107e)) (q (w 0x12cc0f881a90112 0x2e940178127034e 0x14341b983ad025e 0x2f4c4fb8301018e) (w 0x302c1f9802b0a3a 0xd3440383bd078e 0x122c00684a109b2 0x1104101854d0912)))) (q (q (q (w 0x13e4050400d8886 0x2c84015c75b0d92 0x1d2017c3770716 0xc604780890336) (w 0xaa025c16110a1 0xae59086c9070e 0xac079889f10a1 0x80c05f802f092e)) (q (w 0x11a4025402b9692 0x2d2420f802b088e 0x4c36e402b801a 0x4c294802a8027) (w 0x11040068b4909a2 0x362a680190886 0x1baa00ccc750f21 0x2bbc015c79d06fa))) (q (q (w 0x2bb406480e90032 0x11bc00382a70536 0xe7c1df819f042a 0x107c2a483930742) (w 0x69404a402f8f82 0x1b445b0830b071e 0x16f42d88b79014a 0x1e74015892b0d66)) (q (w 0x1a0c10182430e5e 0x153411585730016 0xba418886d08057 0xb4153883d0022) (w 0x85c1c784110592 0x2d8454384130616 0xe0c34780bd0066 0xbc01580190016)))))) (q (q (q (q (q (w 0x15cc3e0857109a2 0x22a4397806b0a9a 0x107c101892b0d5a 0x8ac341800d0f3a) (w 0x7c41638216805b 0xa040658221014a 0x24cc2de802d0dd6 0x1e74035892b0d66)) (q (w 0x15cc017841f0e5e 0x1a0c2a6857109a2 0xb6101800d0456 0xb40a8894b0e61) (w 0x13443e0802f0056 0x153411586830ae2 0xae006841f0406 0x1d62016c23f0e5d))) (q (q (w 0xb455c879d058a 0x80c015800d083e 0xb42cb8b48805b 0x24024802b001a) (w 0x1cac16b8730801b 0x1e72015c3d302a2 0x1e143d0872f06aa 0x1e740a88730805b)) (q (w 0xce1bd8804805f 0x1cbc39587470e61 0x31443e38a248093 0xb440ed81d50fb6) (w 0x1d7c3d189348097 0xbac179887f0096 0xb4405a80ab0f9e 0xe54035830f03b6)))) (q (q (q (w 0x290c0ca86988097 0xe042ee86b10632 0xed4418863d0c76 0x169c43f85c70f46) (w 0x1ac05a80ab17c2 0x14c4ad85b080a7 0xc3c3e782eb05e6 0x1e4a029c39500d6)) (q (w 0x5c0094075866a 0x193c3ec805e8027 0x187c27585150702 0x9d418784f910ee) (w 0x1eea00bc1d505a2 0x181430487d10bae 0x1ac187884b112e 0x7543c3878b04ea))) (q (q (w 0x1ee035899080bf 0x2a6c08a87150205 0x248406683b90876 0x1ac03d88270162) (w 0x1d7c3aa875b11de 0x1364006807b8f7e 0x136419387308103 0x2410180810e56)) (q (w 0xd741864085801a 0x22633e861d06f6 0xc6421383971269 0x13e404482fb0702) (w 0x33a045c6190c3a 0x1cac05880850b6a 0x241018081001a 0x43445687e68103))))) (q (q (q (q (w 0x2e1c39640858942 0x7a049c72b011f 0x24c392401f885e 0x24c3df87548127) (w 0x276004800d0406 0x55c28686bb09dd 0x2860ea854d021a 0x1ea402982cb1741)) (q (w 0x96412581310142 0x7540e7801713c2 0x80c049830f0a9a 0x287c22a82d904ea) (w 0x204004809d001a 0x12e025875a802f 0xea427d82070e2d 0x1f3c00785090592))) (q (q (w 0x2141748101063e 0x12c25081c3021a 0x15342b98395002e 0x34040809300d6) (w 0x5e04e80090406 0x5c03a80a10ead 0x24101800d0126 0xb8427d40178102)) (q (w 0x1424126404b8252 0x7ec1d38717110e 0x12b40258015177a 0x153410182fd0016) (w 0x932029c4a11482 0x1c5c28481a10302 0x543f381fb063e 0x24e2a681c30942)))) (q (q (q (w 0x12c259831f0e79 0x14c1f480930252 0x165c0e182fd1482 0x2d7c101854d0942) (w 0x80c03d80be8097 0x24040800d0096 0x1d143c24017802e 0x80c015879d0097)) (q (w 0x8ac2b885930d06 0x1c44318402b8a9a 0x6cc05a80ab10ba 0x1ac0ed82d1072a) (w 0xc3c3ce87850f42 0xac00c80490486 0x8ac34185710b26 0x24101854d002e))) (q (q (w 0x2f8c1ed400d801a 0x1aec49988a3044a 0x5e13a84ef0d82 0x13bc00b87290d81) (w 0x1284415401784ea 0x14240e1401989b2 0xea400c82070e2e 0x4040078085063e)) (q (w 0x153426c84a1045a 0x2426c822d021a 0x5c3a1400f8a9a 0x143416180ed10b2) (w 0x1354028836d009a 0x120c0a281c3021a 0xffc0078b05091a 0x136400680090a9a)))))))) (q (q (q (q (q (q (q (w 0x7540ab885e801f 0xfec0ce87590e5e 0x3e0068009001e 0x5e00683fb005a) (w 0xae13a805b12e9 0xb618b803301a1 0x15ac24d89ed09dd 0x1b0401680610b32)) (q (w 0x17fc49987c50b76 0xc3c25d82250bf2 0xf4c174827505a2 0x14343bd8a2c8067) (w 0x1534019812f03de 0xba426e814b05a2 0x7401640338056 0x1fec51a830f044a))) (q (q (w 0x18f431989330b7a 0xb441e984bb0066 0x7601582750296 0x16f416880b10cfd) (w 0x18743e288270c4a 0x30c2015c14b061e 0xa541488a3512f2 0x18f430789330b7a)) (q (w 0x1e8418780b102c6 0x16c1c0837b057a 0x741898681153e 0x1e8400b82750056) (w 0x1e743c282d10eb2 0x5e007800d07f6 0xc9c5a982451375 0x7616887c50dee)))) (q (q (q (w 0x742da87190115 0x2004168872d045a 0xc3c25d8bf70f2e 0x2f945df402b8012) (w 0x180c112822104a2 0x181c2fc86410d72 0x2e1c3c9402d84ea 0x5c007802b0eb6)) (q (w 0x172458e81168057 0x12a401683190fb2 0xc3c29b85390a0a 0x14dc27c83d709f2) (w 0xb629c802d0f8a 0x1434551849b1711 0xf0c277856d0d26 0x1b0450c8b1d0e6e))) (q (q (w 0x24cc3e287d907ca 0xb411085f90bfa 0x287c27c845908aa 0x17c39584dd04ea) (w 0x1d543c587830f0e 0x12ec00780170056 0x1d5a007c30f0a9a 0x23fa00bc75907f6)) (q (w 0xae11081f70a6e 0x153426e859710d1 0x3400783fd0012 0x3c1fe87590fd2) (w 0x2d2c5bc400f801a 0x6e4368838703ae 0x1e7427c86ab0dd6 0x137426c85650e5e))))) (q (q (q (q (w 0x24007800b0456 0x10fc5d0402d801a 0xf7c13f827b0067 0x1f443e6802b0af6) (w 0x16d42d987c50fb2 0x43c06984f9061e 0x42c408879d022a 0xb403587a10456)) (q (w 0x1260068009001e 0x7dc33680ad0bc1 0x20c267402b8056 0x1fdc281404d89a6) (w 0x16c413d8539015a 0x8941118acd08aa 0x1f342b485bb0d0e 0x174c2ed85dd0fa2))) (q (q (w 0xc3c026812f02aa 0x14603581b307a6 0x13e425489f501a5 0x14424d84a10f3a) (w 0x12407786d101e2 0x30dc37587a100d6 0x126007802d0a9a 0x19bc0ef88f10d59)) (q (w 0x13e42d08245012a 0x93c0d6869280a3 0xf7c3378bcd0a66 0x1f643e887cd07ca) (w 0x16cc2dc82d50f8a 0x2de40d98a9b0b6a 0x1443688067070e 0x151c24d86430f62)))) (q (q (q (w 0x30dc37587a1061e 0x1c1c266405189f2 0x166c2dc82e907ca 0x14e033838716f2) (w 0x50420d80bd0e75 0x1b440f381711626 0x8ac27c805100a6 0xb42a683d30016)) (q (w 0x1243978009001e 0x14440a879c80a3 0x8ac00680490e5e 0xb6007802d0012) (w 0x2411588150019 0xb41ff800c8093 0xfe4025402d87a6 0x146006802d0f22))) (q (q (w 0x642598b850435 0xc0c0498129006a 0x67400cc1c307c2 0x1443ce84a109b2) (w 0x1534016879107f2 0x24007822b001a 0x1e4c0108730805b 0x2c145f8815f0f0e)) (q (w 0x29f2028c22b0b26 0x264157405383a2 0x242c9822b00a2 0x3401683fd001e) (w 0x3d435586e680b7 0x14c015826b00b6 0x16e43ec87d10bb2 0x1e2c02885b50b66)))))) (q (q (q (q (q (w 0x242c98bf10e56 0x3401683fd001e 0xff4395806b01a6 0x3c2c98bf1001a) (w 0x1cb2015c429005a 0x2fc4582802b00ea 0xb42c9815f07fa 0x34004800f0456)) (q (w 0x153400c83fe801f 0x12840078475001a 0x66004822b09b2 0x3c42ee892f0099) (w 0x19429586cf0d0e 0x1ba4228844b0996 0x1f5c5e5858904fe 0x42c3a083850b16))) (q (q (w 0x143400c83f91022 0x1ac25084d91606 0xc3c2a6814b02a2 0x8ac0078475001a) (w 0x1b64017402b8012 0x1cb41fc80190e56 0xac0078475001a 0xae50b88cc8033)) (q (w 0xf8c3c3402d870a 0x3c1158145005a 0x124569404d8012 0x6426e804d07f2) (w 0x22f200cc00f001a 0x1c4c13f827b0996 0xe1421b8b190416 0x3c00c830f089e)))) (q (q (q (w 0x7e187801e8033 0x2a5402784490971 0xe14014852f189a 0x18840358341061e) (w 0x16ec30685b907ca 0x6431f85bd0cbe 0x29440074029801e 0x3ea024c0190e4a)) (q (w 0x16cc06780d3014e 0x1cd4187862b0092 0x12421a885a8093 0xa4392820b1632) (w 0x1cb2014c00f0032 0xa463a87570802 0x542014c019001e 0x3c01483d30802))) (q (q (w 0x16e431086fc8093 0x1243aa80b101aa 0x3c00c806b02a2 0x3401483f907a6) (w 0xbc16480388093 0x209c1f2891d0776 0xe1447986550cb2 0x3c21883d308ea)) (q (w 0xfe4024872b0162 0x3a006c00d0052 0x24434801912de 0x3600684dd0a9a) (w 0x24b2007ca2f03ed 0x16a41a3401985d2 0xbe07a812c8053 0x7cc38e8b410be5))))) (q (q (q (q (w 0xb6a006c00d0073 0x8b400440498bbe 0x13e3fe866e809b 0x9243dc4051933a) (w 0x30c1f7405384f2 0xa04580405b874e 0x314330405f8d6e 0x153c4d840658186)) (q (w 0x119c579872c80eb 0x8ac004407b888e 0x3446f87328103 0x15dc1c58c488107) (w 0x263c24984970b66 0xff417880f500f6 0x164c00687330a1e 0xf2203dc0830e56))) (q (q (w 0xdc12a40859816 0xa201bc3fb001a 0xfac57383930b0a 0x164c1fd80b700ea) (w 0xa60af80090a9e 0xa4631815d1901 0x124c20f80370e56 0xfec1238467005e)) (q (w 0x3403d872d0a9e 0x1cca014c0f50b26 0xa436f800d00be 0x2bca017c15f0012) (w 0xbc396803788b6 0x3439980290dbe 0xbe416899c8053 0x17e09382650425)))) (q (q (q (w 0xb6014802d0e5d 0x111c372809f0545 0x1cbc37c8437159e 0x1cac00687330a1e) (w 0x23a2014c029005a 0x2dfc399402d8dca 0x2caa03dc0290e72 0x26746218c3d044e)) (q (w 0x22e3fd88710a1e 0x1dbc22c827f04dd 0x2e642c4880b1796 0x1a543fd86970fb2) (w 0x63425440938ab2 0xe24535409589fa 0x1c9c1bf8a6f015a 0x196c35085bd0e6a))) (q (q (w 0xa439c85550d3e 0x1caa04cc44b08a2 0x26423e409d94ae 0x82459d4099870a) (w 0x156439c40a18e4a 0x16cc4c28614816f 0x24c438c82590496 0x230422584510632)) (q (w 0x1cd4393872b085e 0xa4392800d0e66 0xd8c22388c0817f 0x34197831b017e) (w 0xb205fc0290e4a 0x23a2016c60d0cb6 0x205c429865f089a 0x9b43f08b190b7a))))))) (q (q (q (q (q (q (w 0xb41488297035e 0x1cd43938209086e 0xb639680290e4a 0x16f43e68bd10575) (w 0x1cd4474865f0ca6 0x34399832f1632 0x2fe05f86e50e5a 0x2082063c0290141)) (q (w 0x11ac36f87b904f2 0x1c3c5ac844715ce 0xe7c2a780290e4a 0x9e422988208193) (w 0x2cc400440cd8f72 0x33436f80c515fe 0xa410487250192 0x31e05f80c70e56))) (q (q (w 0x37423f83370059 0xa40528209086e 0x16f432f85b50b7e 0x1caa016c0a5019e) (w 0x31c1fc80290142 0x1cd400f402d805a 0x7e39580290e4a 0x27c208846d15cd)) (q (w 0x1c9400682890dbe 0x107c05f84750052 0x7e016801f156e 0x14c2016c1fb0011) (w 0x9ba04fc5170362 0x132c2bd843f0a2e 0x1f643c587650736 0x1de428b83610d2e)))) (q (q (q (w 0x2862aa86950ff6 0x2fe06f8381062d 0x22063c11d0011 0x85c00440c98426) (w 0x33e10a8008819b 0x2206bc2630011 0x86400440dd84ca 0x39e10d800881bf)) (q (w 0x2205dc0bb0011 0x2f400440ef841a 0x3c61078008817b 0x2207cc2290011) (w 0x7fc13441018242 0x4360fc80088207 0x22087c1230011 0x4a40044115824e))) (q (q (w 0x4861088008823b 0x22091c9fb0011 0x134400441279402 0x4b636680088253) (w 0x220a2c1b90011 0x1cfc00441478da6 0x586552800882af 0x220b1cbc70011)) (q (w 0x2654004412b8256 0x5ee348800882e3 0x220c0c6650011 0x57c004418d8816) (w 0x64e42b800882bf 0x220ccc2c10011 0x69c004419b88e2 0x67e5038008833b))))) (q (q (q (q (w 0x220d0c6e10011 0xf1400440118022 0x6a63ef8008834f 0x220a7c14f0011) (w 0x17c004401d803a 0x17e537879a8013 0x6b63c7800d0f11 0x1e0c2a980b100bd)) (q (w 0x6be1af84c880bf 0x6120dcc58b0b1a 0x1a741f286950ff6 0xd642738314830b) (w 0x6f620684c88377 0x2f3411a81b117ad 0x1f644068bc30a5a 0x202c34e83e50d2e))) (q (q (w 0x1dbc34a87fb0b12 0x117413e41c18aae 0xe7c04241c388ae 0x694054408587ee) (w 0x73e125874a834b 0x13e4280832b0329 0x29944d58582832b 0x76627c81c083af)) (q (w 0xf720edc8730b81 0x1fec3e687710c92 0x1a540f5858703bf 0x298c34941e98ab2) (w 0x7ae11b84550b0e 0x13e40f580a107b1 0x7a426d87871432 0x1d943c585170a2a)))) (q (q (q (w 0x1f643e286a11266 0x156434a87cd0d2e 0x2842af872a8143 0x1e243c587650126) (w 0x1e0c2ac86950116 0x345a687628117 0x7ae54183ca8143 0xfcc2308a490886)) (q (w 0x343b1839f07ee 0x110c2208a4883db 0x7e405081a083f3 0xfdc1f981ed14fe) (w 0x332050c551073e 0x13c3f241a18a82 0x4dc13a847a809f 0x7e613a865083db))) (q (q (w 0x282a0fdc1cb0a25 0x113c3b884c5097e 0x1a8a0ffc7fb0f9a 0x1622101c12f026e) (w 0x113c40742078ff6 0x1c9c39a81128417 0x44e2ac86970fb2 0x1b141bb80f30921)) (q (w 0xe7c2bb81ea841b 0xbfc19141eb87ee 0x70c36f864b00fe 0x143c4ce826b0ede) (w 0x1be439a80f700f6 0x1f641e984750e4e 0x119434a87fb0d2e 0x15fa03dc38b0e66)))))) (q (q (q (q (q (w 0x1ec36241c38412 0x26bc16482e31622 0x107c0e1892b0e62 0x243434b87d90796) (w 0x7ac1f9855d0d3e 0x1ee541839f07ee 0x145c39182610305 0x24cc11b8c450126)) (q (w 0x1c9c39a85590d42 0x8020e1c07b0e5a 0x115422c8ae1032e 0xbcc0d1833b0806) (w 0x1f6439387350386 0x156434a87cd0d2e 0x1cb4089807b0e5a 0x196c04c407b80f6))) (q (q (w 0x1ec39785590d3e 0x2643fa87248133 0x1ee03d872f0e6a 0x82420f89310e49) (w 0x1ce401486f90546 0x824546409980f6 0x119c36f82790b1a 0xa43928099088e)) (q (w 0x1ec39c801f0e5e 0xa43b08724803f 0x1ccc287801f0e5a 0x7e03d8739001a) (w 0xa42029c20900a5 0x2d5c35c407b8412 0x82400f872b133a 0x26401480b68133)))) (q (q (q (w 0x2664ce86bb10d6 0x2202089c50f0ac1 0x7c04e41a3936e 0x15f428081a2813b) (w 0x70e04e87388347 0x26439981eb801a 0x8061bd852a8133 0xc82107c3b30625)) (q (w 0x2dc34e83e50996 0x2de399850f0e4e 0x1cd42f3842103f1 0x1c9400f872b0e4e) (w 0x301c5d741f98052 0x143c0fc81d3032e 0x19ea0cbc0290e4a 0x9d40cb852b0c2a))) (q (q (w 0x143c05b80290e4a 0x114405bc3850e66 0x1c9c26541978896 0x143c39387350382) (w 0x26406c869683f3 0x7c39587390aaa 0x1ccc39c81f901b3 0x30cc29541f983d6)) (q (w 0x29741bd82c90936 0x24341f281f909ea 0x1a5434f869d10e2 0x26439c84e30aaa) (w 0x7e60f587330a1e 0xfec03a815d060d 0x9d431a40758a9e 0x1b140798c7a8423))))) (q (q (q (q (w 0x2b9c108867b1706 0xd4c22e86df00ea 0xfec399850f088e 0x1d4a108c0290e4a) (w 0x3cc20384910a3e 0xf4c22386df08be 0x115c26542138e5e 0x6440ba864d0426)) (q (w 0x2e0c298852b0d8a 0x1cbc1fd87270e6a 0x19ea0bac0290e4a 0xa439282750c6a) (w 0x3cc02986de8427 0x5d436283770922 0x1c9410882131706 0x1cbc0fc802907f6))) (q (q (w 0x143c04c8447032e 0x1c92029c1eb0e66 0x155439c802900f6 0x1b0435d860f10d6) (w 0x9ec399850f0b16 0x9dc0e686fa80f7 0x5d628780290e4a 0x1a743fd83e5013d)) (q (w 0x1ce42ac809f8d2a 0x65e399838502ea 0xd5c1c080d90991 0x1cd439c8555013e) (w 0x14c0cb83d30e4e 0x27e04c81eb00f6 0x7345c1820d0a61 0xa41fd87250426)))) (q (q (q (w 0x143c22386df013e 0x14c0cb872f0e66 0x26604c81eb00f6 0xa439281cd1081) (w 0x1ce204fc1eb0e66 0x1ccc287809f1016 0x1ec02980990506 0x117418c405383d6)) (q (w 0x20c39c407b88ae 0x1cac029872d013a 0xc9403a4053803e 0x21c41584075801a) (w 0x82426189710d4e 0x1ccc1fd854f0a1e 0x7c39580290e4a 0xa4392808f001a))) (q (q (w 0x1cb2041c01f0e56 0x23e0068733187e 0x1b7c13c82091125 0x14c20f808f08ce) (w 0x20e04180290e4a 0xd642f180fb0629 0x188c570827f09ce 0xeec1cc83970596)) (q (w 0x209c3fd890d133e 0x1a5434f8261049e 0x1cd42ac88810d2e 0x1ce4029841f0e4e) (w 0x2c400f872b0106 0x2da041c01f0e56 0x143c2258ae502ea 0xa439987250226))))))))) (q (q (q (q (q (q (q (q (w 0x21ac2aa8739001a 0x23e32986570ff6 0x23c3fd84510225 0x14c20f88f30ca6) (w 0xa4392800d0e66 0x14e041872f0386 0x20e28789f30561 0x75a047c1cf00f5)) (q (w 0x20cc104843d09f2 0x7c39580530e62 0x70c014800d0e66 0x1a6c0068aaa803f) (w 0x155413a82928053 0x26638589d280a7 0x7c037806d0f01 0x55c0cf84e4813b))) (q (q (w 0x3416f81630a92 0x29c418d80070fba 0xb7c0b185450a7e 0x213c2c54007817a) (w 0x2de070858c813f 0x7a06cc173003d 0x4dc2c840e1821e 0x294c00f410f8dda)) (q (w 0x55e44d86f48227 0x143c4ce89a10f55 0xa646b802882c7 0x21920b9c4371185) (w 0x1e520bac4ff0866 0x341b14197801a 0x2ce28d80b28387 0x13c20ccc00b0331)))) (q (q (q (w 0x13a40ca41cf84ea 0x461538010832b 0x9020c8c1910d8d 0x78c00f41d785a2) (w 0x31e063801e83c7 0x7a0eec1dd003d 0x137c00f41e783ce 0x7e626d801e83d7)) (q (w 0x7a07cc0f9003d 0x1bc00f416782ce 0x1b6036801e80df 0x7a080c101003d) (w 0x4fc00f416982d2 0x5060a0801e827f 0x7a0a1c143003d 0x49400f411f823e))) (q (q (w 0x5ae0b5801e824b 0x7a026c04d003d 0x5b400f416f82de 0x5b60a584e4803f) (w 0x1c2104c14b09c1 0x38425a40718296 0x38e1cf80e28297 0x19e20f9c1f30409)) (q (w 0x126c3cd817d0b5e 0x105c570858a840b 0x19c433a87d90d7a 0x5f4287845908aa) (w 0x1ecc3bf87b515e6 0x307c4cb417d8936 0x81425e420d8db6 0x38c3d9831f0636))))) (q (q (q (q (w 0xff41a7844305ba 0xb7407182048423 0x166a102c3fd0886 0x84e36d8c1f070e) (w 0x199c10980f7179d 0x12dc0b48167023e 0x1c8418f831b040a 0x38c3cd87b305e2)) (q (w 0xd3c1a2844305ba 0x1c22102c21107fa 0x8e400a80e90746 0x110c636810300ee) (w 0xaac039834505ba 0x59c0b5811f0f62 0x1c8425b847702d2 0x1bd424684830422))) (q (q (w 0x1ecc1a78af308b6 0x110c16e80e30f36 0x1b6a074c3fd040a 0x5f40744103870e) (w 0xb74071879b065e 0x12da074c3fd0886 0xd3c074810b02fa 0xb74071879b065e)) (q (w 0x17ba074c3fd0886 0xe8c1e780a504be 0x244037806d002a 0xb7407b81e7071a) (w 0x25ac3d9411f8886 0x5a660f86db070e 0x5403c806d18d9 0x2a405d81dd00e6)))) (q (q (q (w 0x48c0938009033e 0x38407c84b70a8e 0xb74221835101d2 0x5a2039c3fd0e42) (w 0x1e6c18f807317f2 0xff422182dd01c6 0xe8c05d83ce80e7 0x244037806d002a)) (q (w 0x5a407b81e7023e 0x1e6c0398343093e 0xff422182dd01c6 0xb74071879b184e) (w 0x1ce1fe87b30886 0x1ecc039876b0ec5 0x110c16e80e30f36 0x1444100407387fa))) (q (q (w 0x7e4598814a81d3 0x1efc16e80730942 0x8840f289bc823f 0x1bd2093c1f1021a) (w 0xaac3d88169939a 0x32408581590392 0x1fec3e88721024e 0x5ae07b80d30b66)) (q (w 0x135c2868bcb1741 0xe4c1ed83d905d2 0x7440bec12f0a7e 0x4840ac8155079e) (w 0x1f343bf87b50216 0x16e42ec85b30ff6 0x1c038412181a6 0x127c048808d00f2)))))) (q (q (q (q (q (w 0x7940d58121096e 0xcbc0b580d70152 0x3dc250819b0e42 0x1b6c1c6811f0ec6) (w 0x18842ec83e500d2 0x1e6c03980d30b72 0x1ac22182dd01c6 0x6fc26b400787fa)) (q (w 0x23429f8bc9038a 0x2a415083cf0122 0x1f40b4407181de 0x23203cc1e1011a) (w 0x15f2020c0910082 0x111c1ec839b16da 0x2aec08c84950262 0x5402081c90552))) (q (q (w 0x8cc08680df017a 0x1dfc39087b50312 0x16cc3e685b50fb2 0x3dc06985b907ca) (w 0x127c03880790352 0xcbc18d84b709ee 0x1fec250819b0e42 0x47c3b180f70b66)) (q (w 0xf9403486db071a 0x34c2dc86210bb2 0xb74071879b00e6 0x1c1fe806b0886) (w 0x7440e5817c8083 0x3c40ac8155079e 0xcbc00380410216 0x1f34250877f0f6a)))) (q (q (q (w 0x16e42ec85b30ff6 0x38c3cd807301a6 0xff4035844305ba 0x1ac38680d2800f) (w 0x2bc0f94007800e 0x1060a584b50216 0x128416e800703f2 0x1234156400780e6)) (q (w 0x295c04540718556 0x1e621f857a80e7 0x15f42bf842b0995 0x2361408b7e8117) (w 0x342048c0a10eb9 0x49411d403d807a 0x58a050c1f90942 0x31422383f105d2))) (q (q (w 0x2be1cf854f16d2 0x412077c2e31209 0x1a22078c5570502 0x20e43887fb0106) (w 0x4161f6811101d9 0x362088c1b50305 0x4fc0228189018e 0xc3c01d404582de)) (q (w 0x466097816e8077 0x39a08fc4f70eed 0x12d401a8349170a 0x12840fc80e10966) (w 0xbcc02b412181f2 0x1734001887e80af 0x17417783148007 0x26d434c405d86f6))))) (q (q (q (q (w 0x4963ec88270be2 0x12c209fc1230069 0x1bc00a416386f6 0x30c00a406d80da) (w 0x38437b879c80df 0xb40c980cd048a 0x1e8401d40c38176 0x13ac277403b8c1e)) (q (w 0x161c4b1853082d3 0x7e4259416b84d6 0x60e0f5856e82fb 0x17a204fc50f013d) (w 0x14aa033c31500ce 0x15440ad419b9452 0x1184232808482b7 0x67e1698612810b))) (q (q (w 0x8ba0d5c45d10a5 0x67a0dfc399072e 0x6220e2c2d305ca 0x2c3d841898016) (w 0x2a600580a883c3 0x7920f9c00b0ccd 0x2c0b041e58016 0x636005818c82c3)) (q (w 0xa8a100c00b0749 0x2c00842058016 0x51600581448023 0x49a0d2c00b0349) (w 0x2c02241278016 0x4dc4818bae8017 0x79c00f40458a1e 0x146440d82b68423)))) (q (q (q (w 0x72c09989028427 0x269c1dd413383f6 0x21c44c683b683f7 0xc242da85b3104e) (w 0x240210ac8b301aa 0x209c31083b7037e 0x1ac0fd85b50b72 0x143c27c80e4837f)) (q (w 0x7ee3ad875d01cb 0x85e3d387050f11 0x119404284430025 0x8540df80d4810b) (w 0x111c5b341bf80d6 0x143c1f883ef05d2 0x5bc0a480d8842b 0x32e60f80ca8293))) (q (q (w 0x86617b8459114d 0x86e19c833316d5 0x26617b84590131 0x1a6a10dc33d0435) (w 0x2782014c029000e 0x89e0e5827f0262 0x5f2114c0070b1d 0x78c0c4417d8942)) (q (w 0x12cc0f1850a8313 0x196c53d422b81b2 0x8be287898e845b 0x8c628a84510b11) (w 0x8ce0e58b9b17c9 0x1b5a0c4c1dd0311 0x189a11aca55070e 0xdfc2128aaf06f2))))))) (q (q (q (q (q (q (w 0x8e62198c72846f 0x6ea11dc459160d 0x1a7c48686950ff6 0x8f630885e48377) (w 0x8ac0c989f70029 0x2840a58349170a 0x154425081f902fa 0x28601c80f901c2)) (q (w 0x44e01c804d0225 0x3ba11fc3f90a9e 0x30b40ff40ef817a 0x11f432f86530b7a) (w 0x60a0ffc44f070a 0x24a0c1c039009a 0x12d2120c30f0a1e 0x3840fc817d1236))) (q (q (w 0x77405442438072 0x2e545c8812b003e 0x1bca123c03914fe 0x92611282210262) (w 0xb601680bb0199 0x1794368842d04b9 0x1d6428080f9028a 0x9fc09d81c10dd6)) (q (w 0x143c046827504f6 0x1a54438830f16fe 0x33601c87a10ab2 0x28401dc03b0eb1) (w 0x1a840c380cd0f3e 0x2e43c840cd8ab2 0x1a7c32d8595019a 0x92e10580cd8ab2)))) (q (q (q (w 0x92c2ac803b0d41 0x4bc612879e8077 0x1b406c801f03f2 0x30c5bc86d103ce) (w 0x334125803b01f2 0x156435086970b7a 0x68201dc03901c2 0xfdc18283ed02c2)) (q (w 0xe4077406d8072 0x7d417981108187 0xe442f6822509d6 0x311413a84ef165a) (w 0x1f6435089330c1e 0x156434a87fb0d2e 0xe409380c8819b 0x704280823c81b3))) (q (q (w 0x446187875f01df 0x9fc13d830f01dd 0x91407a80d881df 0x28543788235024f) (w 0x4ec08880f901de 0x2dfc287827b04fe 0x1a8449980e1011a 0x1a5443886970fb2)) (q (w 0x2d0c2aa869d07ca 0x2443ab408d8072 0x28d420a85ce8223 0xa0444c8c61185a) (w 0x1a842de8933061e 0x6862aa86950ff6 0x119c123806f00d9 0xe7c1fb80c30dde))))) (q (q (q (q (w 0xe407c80e10f2a 0x18dc5e1832880db 0x1e5c27b857b0afa 0x68403680a102fa) (w 0x1f64187808d0222 0xf9434a87fb0d2e 0x3845a185550d3a 0x236066806d8072)) (q (w 0x24c066c1f903d1 0x30dc18786f10dde 0xa6c4ee80a88223 0x3d40f3814501b2) (w 0xe43ae86d501f2 0x1434391812f019a 0x1564350893301c2 0x3e409340cd8072))) (q (q (w 0x24c3af8a15046a 0x31145bc8111019a 0x16f449980e1061e 0xf9434b87d90d42) (w 0x23403685590d3a 0x9ca01dc03b0072 0x28c3d2406d908a 0x112c43a408d8076)) (q (w 0x207428c87e50a56 0xf94517830f0a1e 0x194c32c87d90ff6 0x1ecc21b80fd0caa) (w 0xe1404687630142 0x23601d87b50f4a 0x2f4c266860b0319 0x12840fc855107e6)))) (q (q (q (w 0x1c7c286850f0f66 0xe412d83f7073e 0x24e01d879b011a 0x204c23388bb0209) (w 0x11d413582810dea 0x2bc4122808a819b 0x7c429b81f50192 0x24cc3ec86730442)) (q (w 0x1b0435c86bb0272 0x143c06687e508f6 0x1d8c07c80a10f66 0x2341fb80c30126) (w 0xec070830f0f36 0xe4016408b8072 0x2361c8888e805b 0x22c049c2f104b6))) (q (q (w 0x96c47e40a184ea 0x2843d9817d09ee 0xe401d80e104ea 0x83402a82108143) (w 0x3e42d9861b01a6 0x2094097822f0072 0x8aa02ac7b305e2 0x6641a4812b13ee)) (q (w 0x7e40be82430296 0x38407c802d0942 0x2843b180550072 0xe4070803b0116) (w 0x21202ac55f0077 0x22e1fb8305095a 0x13ca03cc4ff00f1 0x8c21685dd0b8e)))))) (q (q (q (q (q (w 0x25544a0865f05ea 0x4dc1c288f3128a 0xec035830f0946 0x12011c039086e) (w 0x16f43fd8a790462 0x197c32980a7015a 0xc3c47989451032 0x8c21b803b00d6)) (q (w 0x10240c888fc800b 0x225c0fa835f087e 0x21e40f689311802 0x4dc187825b04ea) (w 0x8c06680ea8047 0x12ec1fb806b0f6a 0xfdc061803b026e 0x1543cd80050f4a))) (q (q (w 0x5740b089b08143 0xfcc30580290796 0xfdc05087b30aa2 0x1e6c1cf80050f4a) (w 0x207a002c03900aa 0x2b8412440a18502 0x56206cc30f0c4e 0x62c0e8850b012e)) (q (w 0x1f443e68c1701b2 0x34c54d85b30702 0x201c164806b0366 0x309c3d987b50942) (w 0x1426087a50452 0x9a04bc0550076 0x79403b8ae10316 0x7c408687810442)))) (q (q (q (w 0xb8c25780df0352 0x204c0d987b5061e 0x1f3460b87d1012e 0xddc0d283810b66) (w 0x1d8c03580a10dea 0xf9403486db0f7e 0x8a42dc85d90c42 0xec00284c10f4a)) (q (w 0x9a04bc03900aa 0x42c08a81590392 0x4c03f817b01be 0xba40d28097088a) (w 0x1ecc54d831306ee 0x204c37a8763184e 0x1e9411487bf0142 0x1b6c2d987d10982))) (q (q (w 0x176431083e500d2 0xec03580d30b72 0x9e01c8055000a 0x14342c588750a55) (w 0x166c25882e906ea 0xf942d987fb061e 0x25e03580d30b72 0x9406c81d11509)) (q (w 0x25c1c08049015a 0x11145fc801300fe 0x1a436d80270592 0x176431083e5182e) (w 0x16cc2dc87d10f9a 0xc3c1d584a301a6 0x8a42bc81b30f6a 0x1e9403580a10dea))))) (q (q (q (q (w 0x15401d80050982 0x7dc16780d8804f 0xe4c5c74049982e 0x110c1c680290922) (w 0x1e18d831f000e 0xb3c29585870cb9 0x9ec57084cb0a06 0xc3c5b884b10092)) (q (w 0x305c03581b3044e 0x7840c582488053 0x189c02180ed04d6 0xa41bb83810062) (w 0x1b6c03b80070af2 0x18841f28c1700d2 0x16e43e887cd0bb2 0x2f42d887810b66))) (q (q (w 0x204c01380a50176 0x6cc37a84c10f4a 0x1ac3da830f0142 0xec3df8763184e) (w 0x1601c8055000a 0x1e057806f18b1 0x28c3cf87a10045 0x1411f800d00d6)) (q (w 0x21414e8204804f 0x9e002802700ea 0x23b425982dd1709 0x7ac089812b0a7a) (w 0xe400280e1009a 0x1e5c03580228053 0xa4002800d0f2a 0x7240a44023804e)))) (q (q (q (w 0x69c1c285f70d1a 0x34070804d03d6 0x8c1fe87910516 0x289c01c8027000a) (w 0x1400680270f2a 0xa9406b800a8047 0x1342b985750256 0x77400540278072)) (q (w 0x69c005c0d70152 0x1d5c0c08015004e 0x8fc02681eb005a 0x9e01c800501c2) (w 0x1baa018c68b0009 0x143c23d8281000e 0x153c1cf81370062 0x1400683f90186))) (q (q (w 0x1c3be879e800f 0xfe4006854f073e 0xa0423d4007800a 0x4dc28786e30063) (w 0x57c045809100ca 0xfe4061854f000e 0x8c0138039000a 0x8e42168954800f)) (q (w 0xbd40e885e50bce 0xe14263804505da 0x9fc13d806b0f2e 0xee09b850f08f6) (w 0x7241c388b71819 0x3d40a282b30d9e 0x1ba401d87910b26 0x143c23d826b0502)))))))) (q (q (q (q (q (q (w 0x343ca8081026e 0x1c3ab8039000a 0x1e1878023004e 0x9d40e78c2b0119) (w 0xff41228007001a 0x7ac01480e1034e 0x1efc01c8005009a 0x9e3e88bb68047)) (q (w 0x1c26081ff000d 0x5400587588077 0xb40d3818107fa 0x38402681eb0052) (w 0x1a005c039000a 0x8c01d800b184e 0x56428583f48053 0x1b544dc841d0d52))) (q (q (w 0x1bbc004814501ea 0x30dc29e853f0a82 0xff42c9857100d6 0xa43ae879f0102) (w 0x14006803b0016 0x1601c8023000e 0x295c002878b0fe9 0x1a7c21b822c800f)) (q (w 0x11d42ca8559025a 0x14365803901f2 0x1400387550abe 0x48c493400794ae) (w 0x1062004c03901ce 0x47c259400b97c2 0x14015878e8047 0x238a003c007070a)))) (q (q (q (w 0xe401180df0bf2 0x39a011c005006a 0x7ac0044029827e 0xa2004c03901c2) (w 0x1340f58039000a 0x5ca014c03901c2 0xae0148385048a 0x179c11c842d1031)) (q (w 0xbb417a827b0bca 0x114263847b03a2 0x4cc09b878b13de 0x6b4015806b070a) (w 0xb62a9800d000a 0xb2015c02b000d 0x1c187802b1222 0xae01c80c8800f))) (q (q (w 0x202016c039019d 0xe406e403b8072 0x11601c80e68087 0x2f2024c0390175) (w 0xe408b40558072 0x1a601c810c80cb 0x472037c0390235 0xe405440758072)) (q (w 0x1fe01c812280ef 0x51a040c0390251 0xe409540858072 0x23601c84f28117) (w 0x57a048c03902e1 0xe40c940978072 0x28e01c819c8143 0x512008c0390021))))) (q (q (q (q (w 0xe40a740a98072 0x7601c801c815f 0x13205dc0390329 0xe4070404d8072) (w 0x30e01c80f8817b 0x31a064c0390201 0xe409040c78072 0x33e18780528073)) (q (w 0x2f72069cb3d0f1d 0x178c17685a301f6 0x44a06bc9b70bca 0x33a06cc54f07f6) (w 0x103a067c0070f42 0x28d409a835f03ea 0x884078845714b2 0x24cc14088990f7a))) (q (q (w 0x1a543fd86a10b7a 0x3762aa869d07ca 0x2dfc06fc13b01dd 0xe43cf850f01c3) (w 0x1a5443880cf0eb2 0x1c3d080050ab2 0x4bc5bd86a6819f 0x25c40b7857f0a6a)) (q (w 0x165c28782a5087a 0x1342b7879f048a 0x342a7802903d6 0x1e1405e80cf0f4a) (w 0x802067c005000e 0x6e4223812500ea 0x143c2830f0b1a 0x1bac25083d30f42)))) (q (q (q (w 0x16417c4075800e 0x68c058843d050a 0x8cc0dd807504f6 0x101403580dd04ce) (w 0x1f643fd8c350f3e 0x1a542de85dd104e 0x154c2ac86a10d2e 0x1c3c287a1061e)) (q (w 0x2b7a02cc0cf000a 0x28bc29c839905a6 0x209c3ec8ad90776 0x10f40df4075887a) (w 0x343cf850f0162 0x1e1406780590f4a 0x16600387a1000a 0x33e003800507cd))) (q (q (w 0x10f450882450011 0x1e1406787a5009a 0x1402c80070f22 0x344a1879e8013) (w 0x1e440048a570f4a 0x1c002878500b2 0x21c43c580de8013 0x1a543fd87e50a1e)) (q (w 0x1d202cc0050aba 0x1a84499813b0b4e 0x157434a88710d2e 0x24fc0c240758bca) (w 0x7042808074819f 0x1f9413f850f1796 0x29d42ae86950ff6 0x1a5c3ec830f00b2)))))) (q (q (w 0x1d63ba80598aba 0x18c092824500fd 0x6840dc40638fb2 0x9840d140dd8f5e) (w 0x9fc13d851515c2 0x139c1ac806681bf 0x9fc06f85890992 0x18c06e827b0502)) (q (w 0x1d43ae80c304ce 0xf9402c87890f5e 0x1a743ec87fb121a 0x157434b86950d3e) (w 0xf4c003830f000a 0x59817a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,119997325037481094071500804),(2,1876181),(3,1876065),(4,1876192),(5,1012737714741232429873955880966),(6,2040039),(7,114859390322147613716324356),(8,77681158625073230251171976),(9,14631420108),(10,9798992004),(11,9187455935386055524416),(12,109407917293636),(14,229260523249749),(15,6789194543930004275240),(16,5839167529),(17,574473397570364473286236553254),(19,227056533954598),(20,136904567128104),(21,103366442500260),(22,103366442500244),(23,463924094242095184),(24,60480052051999),(25,262472003748202712886847848492),(26,8560320698774942154901),(27,6912925727),(28,1040457422232625192),(29,16711688377),(30,153936392781831),(32,1044961022799544360),(33,12953559213),(34,103366442385556),(36,14295408787),(37,123159530217568),(38,16711622696),(39,56631627333692),(40,56631627595836),(41,66527567560769),(42,14295408773),(43,180325745565703),(44,1035953822805991464),(45,9076798002144061153427),(46,180325208891399),(47,117661972242518),(49,15385615982954510245973),(50,1315075283132653572),(51,61151140708834976030271966577963679784),(52,1532083),(54,35738154745887),(55,1315106069726666756),(56,68010084109550075327742128),(57,14363033721),(59,12953559214),(60,3113037),(61,15053020597939398524959),(63,124807187726500),(64,125358822826131),(65,124830667646190451312836658),(66,77379665039929772560121872),(67,27986206821),(68,228705666981956),(69,135802304004260),(70,89471284000404110582022148),(71,262472003120918838238993825823),(72,9113736533434378420388),(73,56630687834174),(74,13578406980197492211757),(75,136904298913985),(76,56631627538511),(77,8191210140627843047566),(78,9150242665829321605160),(79,59380540768318),(80,117110606332051),(81,8560320698772660527252),(84,1153027619828261009),(87,990910679573004421),(89,6913040431),(91,51681207509018),(92,2883681),(93,490924248307900420),(94,15369281576),(95,208929221615624),(96,495452589698727998),(97,12953526312),(99,11611185192),(100,11074052136),(101,1261144244770242580),(102,5030607102133732855174601225273407),(103,945900138393819199170287607887),(105,136353669906497),(107,446468079760533885914801493054396458745862),(108,1121522216397889576),(112,1612355194434961511),(113,1013430876867567812),(114,6913040476),(116,202317388111951),(125,218257487446025),(127,9445746396616225054880),(129,136349106503761),(131,20804157471),(132,209464347893808),(135,8412426922984240504873),(137,1121531562515169320),(140,8560118009300697546791),(146,15385616006044254429269),(157,196819964190727),(158,10847144907794660253702),(160,127005338427432),(161,127004801294376),(166,56631627595817),(168,125350835830825),(169,66527567847490),(171,136350046027873),(173,8523395679382683246727),(177,202315441479721),(178,162734633459748),(179,128104984256552),(180,25636462657),(181,911182206521640810196968800319),(182,136355080077353),(185,6510215228),(186,56631359045709),(188,9445602261633180950629),(191,77379554476576516424859807),(193,1153058410315161640),(195,991329),(196,106115355779112),(199,1711570175923159085),(203,136903559790678),(205,154488766562384),(207,180325611864069),(208,66527298912287),(213,2150170653798176430888464083681311),(214,116556286443604),(215,2251609938311388875172779078991902),(216,25635987503),(217,5839118344),(219,207265056202818),(220,7748142940900807074601850343243806),(222,462801633230767016998571444031535125348372),(225,1121518367436087502),(226,414377900331139077),(235,56631627538517),(236,544996035165724738),(237,56631627382846),(239,1860114204955754583),(240,106115691282591),(241,106114751766568),(243,106114751537192),(245,136904835899432),(247,1071984270166769830),(249,77379554359465331444252831),(251,11437458741348236861444),(252,128108608659496),(253,1035953271506436160),(254,38484249288712),(256,8523395679932774604932),(257,74962182511230067832856615),(258,1121518367771648213),(259,27716862046),(260,128108541542441),(261,8120967255),(263,12101482993852753289224),(265,56631359144015),(266,74356907868128915443474530),(267,1035953272848695388),(268,56630687973455),(269,495451490925387853),(275,385065),(278,235851754471441),(279,227056064061510),(283,1824151370245873730),(285,25636298831),(288,66527567863895),(297,871594416375427372147363979282),(299,15532635927911988576300),(307,25502064717),(312,222122824515649),(322,8121057372),(346,123160269267102),(348,32039855016569794759639046),(351,222108194734179),(371,125358017388676),(380,841832173078940895165951410182),(391,67),(396,15053020595190753755202),(398,486445391383396400),(408,55531914534989),(447,23623114829),(456,227054990180414),(462,532539),(495,107607015996085506029576196),(498,3481969),(505,8523409190731657134287),(526,77379554463064068074348704),(573,60480052248614),(594,1333171052481945638),(613,4021795574920528740398),(630,195720251220036),(645,15906472108),(673,495449291499372592),(685,56494339993990114379708428226505752606),(687,991273),(689,23959429223),(718,1751958533056086060),(719,6913040481),(721,1823994134176776196),(723,1824004582758588422),(725,1540401502701559815),(731,3449113),(734,3547417),(736,195719982784580),(738,3252517),(741,18790645767),(744,3350823),(746,5704785968),(748,3481897),(750,3547433),(751,14352044320389790793794),(754,1819512527466643500),(755,1842030525603495980),(757,56629211398192),(760,186923084324932),(768,3449189),(784,3481929),(787,14942340130748496445506),(788,55531646189599),(789,14610298737421724516418),(790,231453774987314),(797,3514709),(813,3514721),(820,3481957),(823,25502195772),(825,3449191),(836,227055728476210),(844,208914457780309),(850,25703202866),(853,6778707999),(858,3137893),(897,827457),(909,136353670496320),(911,7382507580),(930,827477),(935,125358554218560),(936,25569173512),(947,14056914439506230026281),(949,6912925761),(966,1783483730447704105),(977,14610298739071461736514),(990,25636356127),(992,15034196175),(993,6912720937),(994,3416421),(998,3383639),(1000,3383607),(1004,3416445),(1010,25636429886),(1014,51681207664678),(1018,66527567814721),(1021,3383679),(1025,60480388038736),(1028,1121517267924459716),(1030,8121057340),(1033,9150310206077084893214),(1043,3416405),(1047,3449173),(1051,68916815471344631917691028),(1057,56631627317286),(1060,1319612968828543017),(1061,21475369008),(1062,901185),(1074,59380540866640),(1080,3383655),(1083,60479918030896),(1085,27985223772),(1087,1787965337157812228),(1090,56630687997990),(1092,27716468774),(1094,170428664791078),(1100,20804059167),(1108,3449161),(1109,56631359160407),(1111,210560637878310),(1122,1860040527677218855),(1124,27985281084),(1127,6778789982),(1150,59377990484028),(1152,180325276237865),(1158,3514697),(1173,25502195804),(1176,6174548028),(1177,3547447),(1192,8120705065),(1206,5704925204),(1219,26391030841364),(1220,162730942472230),(1230,25636429918),(1231,186922681647124),(1233,9445854497301537136824),(1242,1031448570488528965),(1243,262471398990104467996261335084),(1248,196819494412329),(1250,25502064699),(1252,56631627218982),(1253,153937332297736),(1254,25636298783),(1256,4058770141607484588068),(1258,202317388111920),(1266,8120868924),(1272,1035945576267300947),(1279,180324470497288),(1284,1612349146651205670),(1288,5839167548),(1298,24696938544),(1299,6912745513),(1303,25502122029),(1306,20804255763),(1307,196819494412326),(1311,67103315944335515105501319),(1324,153937332477957),(1328,991240),(1332,1603336998922854436),(1333,262470492037476332790708486148),(1337,208913987674157),(1344,3514388),(1351,51681409089596),(1363,74357129233564152391516306),(1371,1121517267924459668),(1392,32039854985043497655459884),(1400,196819494387791),(1401,6912983127),(1406,9076770979996407218326),(1419,1603340847884836900),(1427,1477232909949198377),(1435,990910679573217413),(1441,991297),(1457,262471398731841043765072871468),(1464,180325276221481),(1465,262470492037476332793393168428),(1468,2293777),(1471,8121016382),(1474,15906472125),(1477,15435694147),(1487,210014103592991),(1488,262472003526792244406432153644),(1494,1720435536634175550),(1501,262463237744544753136515039236),(1504,1657385143260405839),(1505,25300926543),(1509,25636487227),(1510,208914457813083),(1520,1842018981268070406),(1522,25636093999),(1524,7121289990347640266801),(1530,7248453714),(1534,9076843046387410387110),(1538,14094924821460748640307),(1542,162730472685585),(1543,3375112),(1547,22951977047),(1551,136349106503689),(1555,6912925737),(1566,13208364209366274596947),(1582,1603340847884836949),(1584,25635971103)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693848 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3a4186849b1369 0x22a41bd82ed15e2 0x1af41f286bb0ce6 0x37600280d280eb) (w 0xaac0b581e70205 0xf94358857f048a 0x9ac06186390c76 0x243433d806681bf)) (q (w 0xbb4578867710e2 0x14d416581bd06f6 0x10f406f899f0776 0xa0413f88130162) (w 0xc3c5e5858b133a 0x143c3da83d3000e 0x143c780dd0ec6 0x16400480d90f66))) (q (q (w 0x26dc265818e80cf 0xc6421e800a81bf 0x18c33982670276 0x1aec03a88270fb2) (w 0x1d8c06180670d72 0x1ed43d9850f01ba 0xc3c00280590f1e 0x2e00480d9017a)) (q (w 0x24cc5e18ae1043d 0x1d5421c84270d42 0x2d0c14285590ebe 0x23a02cc30f000a) (w 0x1b040dc857d17ca 0x24cc21c84270fb2 0x223401187ed0bf2 0x1e3c3da876304ea)))) (q (q (q (w 0x2ff40f8812f00b2 0x2e140bb818b0146 0x10427b83490a16 0x7e401a80390966) (w 0x36400584a10aa2 0x1c1878005017a 0x2544005c3d30012 0xc609b80308047)) (q (w 0xd60e881cb0bc9 0x289c01185d50359 0x8e005800503aa 0x1e3a020c55f0015) (w 0x1eca02cc755012e 0x9a031c75d012e 0x35c1dd4067826e 0x1bc00082d3016a))) (q (q (w 0x26240e8878d0b8a 0x186c31989cb02ca 0x1ac03385b30ba6 0x16418784a30f6a) (w 0x9ec2878137000a 0x10403187c304fe 0x600580090046 0x171400a801b00dd)) (q (w 0x7443c680f3147e 0x174c0b28989094a 0x1b8c233805b004e 0x153c1fd80970ebe) (w 0x9ac13d82810002 0x18c09b850f0f86 0x10401180090946 0x132c5fa40018016))))) (q (q (q (q (w 0x14e40fa845d08ae 0x1fec11087bd17ca 0x1e8a00dc2810fa2 0x24cc00781f702c6) (w 0x21fc03d87bd0d82 0x177a007c28117c2 0x17e408585c3024a 0x1741128155011a)) (q (w 0x296405f800f026a 0x186c33d89cb01a2 0x6c35385b30ba6 0x128418784a30502) (w 0x1400480590f6a 0x4006802300d6 0x2eea007c00b0082 0x15ec5178523038a))) (q (q (w 0x1ed418780b1087a 0xb2c2ad401b801a 0x1ab441788a90626 0x1ac3da8007061e) (w 0x1764e2801a80b7 0x145426b82e900b6 0x28d42c5858d0a1a 0x14004805907a6)) (q (w 0x3c01185510942 0x1f440208001001a 0x16e005812f0ff6 0x6c058839912d9) (w 0x2401180590016 0x16c13d8041000a 0xafc316401b8002 0x34418985a70762)))) (q (q (q (w 0x1acc35685bd1152 0x143426b82e90036 0x128425d830f0946 0x1400480590aa2) (w 0x104000802300d6 0x8740058135025e 0xdec593401b80b6 0x209c3108267037a)) (q (w 0x1ac06885b50b72 0x1a241d7857a80cf 0x169c5dd82bf0a02 0x4d403380b50156) (w 0x87400d85890ea2 0xc3c251805b04f6 0x1ed425d83d3000e 0x1ac002800900b2))) (q (q (w 0x104000800d0046 0x6e3fd800f0016 0x21fc2f287a3145d 0x6c444405b8b46) (w 0x26240e889b680df 0x16e441385d9076e 0x2c403580d10b6a 0x1ed418782230a72)) (q (w 0x23e424808c80eb 0x1402c851500e9 0x400680230016 0x6c3e880090082) (w 0x28e037827f04f6 0xf4c18780b500cd 0x2c00280590f6a 0x340078023000e)))))) (q (q (q (q (q (w 0x162400480410002 0x14aa007c7fb0146 0x177434281550176 0xd6c18a8625121a) (w 0x164007807506f6 0x8c03580050012 0x104000800d0016 0x9fc13d801b0fa2)) (q (w 0x1fec051858900de 0x171452c808c801f 0x16f42ee89890f1a 0x1bc13d800f0d66) (w 0x1643da84a30036 0x8c03580050012 0x2c0208001001a 0x17c41bd80de801f))) (q (q (w 0xb4c05a819f0776 0x2eec0b1805a8037 0x16e09881350036 0x7d413d86a50b15) (w 0x1ed4187805d00b6 0x16cc4e5867b0c66 0x16400786a70c36 0x8c03580050012)) (q (w 0x2c0208001001a 0xae41d9803c80b7 0x1a642bd8b711202 0xf628a85250a4e) (w 0x72c035801b011d 0x22bc5e5401b9312 0xf400d81f504f6 0x19ec4e5805b1312)))) (q (q (q (w 0x16cc2e9861b0c66 0x1ed4035800f0d4e 0x10402c8001001a 0x14251800b0046) (w 0x462000c009061e 0xec2ba400b8392 0x65c3cd400f8b26 0xba428682028037)) (q (w 0x1fec1c882250b16 0x174c60640238fa2 0x402f4027804e 0x14039403d800a) (w 0x37c2bd40418002 0x9ec353867b0996 0x30422a822f0272 0x86457982f1110a))) (q (q (w 0x1c6c01c87b30a1e 0x1e3c3da839501a6 0xc3c00280410f36 0x2c23d40398002) (w 0x5c28785eb04ea 0x2e02685530036 0x28440d6876b0ea9 0x60c08985930016)) (q (w 0x1340148091048a 0x2f401c855303d6 0x40048007000a 0x401e879a800f) (w 0x1cc010878e8017 0x1c00080050016 0x72405889868017 0x164c01d80f50566))))) (q (q (q (q (w 0x11ec3ab86e904d6 0x4dc2878a270062 0xa62a987830036 0xa461380210f11) (w 0x14003800b001a 0x1fd2000c0010012 0x156434a87fb02d2 0x2a041bf8252800b)) (q (w 0x16dc51a80078cb6 0x1814304860d0fa2 0x2a0405380068013 0x1a7c35085bd0ebe) (w 0x15400a40078ab2 0x95c32b400b8092 0x9c40e981cd046e 0x1ed413a80091096))) (q (q (w 0x14a002c30f000a 0xc3c00287a50f42 0x1d8c0038758800b 0x7a002c30f000a) (w 0x1e06181e3018e 0x5402a80c90089 0x1e840a940098142 0x40c3879d0eda)) (q (w 0x98412785e6802b 0x1b6c11686b0803f 0x55c21b80a91256 0x30c3d287ad0b2a) (w 0x543d281510002 0xad2002c001000a 0x70a010c2e7018a 0x2bf2014c2050f82)))) (q (q (q (w 0xb9c15a80c50032 0x2cdc404800b0592 0xfe41cf854f156e 0x660008029088e) (w 0x111c00c841f005d 0x1e9a00cc3850052 0xa42238019119e 0x660008005001a)) (q (w 0x150c00f87fb0361 0xc6405c81730ca6 0x84c0ba844b09d2 0xe14287802f10ca) (w 0x10dc1c28b8b042e 0x4002800d0032 0x854010800a8033 0x2adc59b8809040a))) (q (q (w 0x42a7839f07f2 0x1274072841f0096 0x3400c879d0f3e 0x1e4200cc001000a) (w 0x6400d87930b3e 0x1600080050aa6 0x662ae875f036d 0x233c000820b0f59)) (q (w 0x1e9a010c005089e 0x4006844f1156 0x14010844f119e 0x1f941ea88c48043) (w 0x1fec11782071412 0x1e7c287849d10e2 0x1e7400a87a5001a 0xa600080050042))))))) (q (q (q (q (q (q (w 0x25410d842b16e5 0x198c33d892b0cde 0x1db405980290d4e 0x127400280990f42) (w 0x1e94006879f0a1e 0x4010879d002a 0x2cdc2208836800b 0x56c10083f30016)) (q (w 0x41fb839f08ce 0x141c0da81aa8017 0x1c7c547843f0856 0x96c49888fd00da) (w 0x6ba00ac281073a 0x1c7c547843f0856 0x11d412d82751262 0x863bf87b5000a))) (q (q (w 0xa62758b9f0de1 0xbe37381d70ddd 0x1ed418780150041 0x565a180010f5a) (w 0x2132010c6b50b81 0x1c0c00087a70a1e 0x19200ac015001a 0x762018c59d0b86)) (q (w 0x4287875b0ebe 0x1a5443880e08073 0x428787a90aae 0x22c10e8082807b) (w 0x9140e4810b00e2 0x19bc51b89d5162e 0x30c01e84f9093a 0x1f6443883e50072)))) (q (q (q (w 0x1a5c34a869d0f8a 0x145bf826b0aae 0x1d6a01cc30f002a 0x418780150032) (w 0x2c0d086ec8033 0xf600087a7000a 0x4f406a803f041d 0x132c2e880fb050a)) (q (w 0x1ec51a81f50c56 0x1ef4630845708ba 0x24cc14081071132 0x1a543fd86a10b7a) (w 0x1f64133869f121a 0xbe201fc5590d2e 0xa142e58245019e 0x3d421e80b113ca))) (q (q (w 0x1ea4061803f0dda 0x1a5c41386a10b7a 0x142ac86950ff6 0xc3c000803d0f0e) (w 0x54c00cc0190072 0xb240714039861e 0x1401c84ed0f16 0x1f1427c8285083e)) (q (w 0x10f400c85570d2e 0x157c00c84f9050a 0x1eb404b875a8033 0x844ce40398002) (w 0x81407184470592 0x30140414021800a 0x317433188710ff6 0x39420f802100b2))))) (q (q (q (q (w 0x153c031850f093a 0x11d43b1800d002e 0x1400a803909f2 0xb2406681da802f) (w 0x39420f80e3015e 0x1401c84bb07ee 0x1abc5e580de8043 0x19a4044867d0d72)) (q (w 0x3174168801d084e 0x2cc010805901ca 0x5401c84f90a1e 0x1404b87b50186) (w 0x1ae406d88c8803b 0xa0431487bd016e 0x2c55386f5088e 0x141cf83f70102))) (q (q (w 0x2e000855109f2 0x18c005874500b1 0x5c04b801d0017 0x5400c8039061e) (w 0x2f045704017800a 0x24ac539867b087e 0x1d9c4e48bcd10e2 0x1f0c09b814d1382)) (q (w 0x34031801d8a1e 0x13e4187875f0ec6 0x72010c0050072 0x1ed4005801d89f2) (w 0xe400b8021012e 0x54002830f0032 0x1e5c3b481528017 0x5e000800b0f26)))) (q (q (q (w 0x13e41c38281013d 0x3d437480f70d9e 0x6c3c9859302f2 0x1d5c00b879b0076) (w 0x40058005002a 0x5601280308017 0x5e00585151759 0x18ac2d580610005)) (q (w 0x1ea4120807914c2 0x1a5c3ec86a11266 0x1f343fd823b182e 0x400585590d2a) (w 0x3d45f44003861e 0xa4512858b0186 0x2c00284eb0ebe 0x1a743fd83e5036e))) (q (q (w 0x20342ab82450d2a 0xc3c5a1800309f2 0x1aac00540038abe 0x9d404987a68033) (w 0xc00587ad001a 0x274200dc7030002 0x56287831d002a 0x1ae41988b6310f5)) (q (w 0xaac13587e5013e 0x98440980150392 0x11d41228019049e 0x30c3da830f000a) (w 0x2c04c84f90ec6 0x6c3d680b3093a 0x18b200ac0010006 0x1ab410e8871187a)))))) (q (q (q (q (q (w 0x13c02888430d4e 0x127400a80218cde 0xc3d6800b0a1e 0x14340cd40158002) (w 0x135c36d83870196 0x22c023809d014a 0x31c003804500fe 0x1e0a180c30006)) (q (w 0x7bc1748c1f03f9 0x9600186db0286 0x1fec5348ba10b11 0x19f433d87c510f6) (w 0x143443b852d04fe 0x2940858167004a 0x624034802d0056 0x78415581c903ce))) (q (q (w 0x30c00587b5000e 0x400187ad09f2 0x2405088130dea 0x91400c824f04c2) (w 0x1ecc3d6830f08ea 0x6c3b180c3002a 0x960008003000a 0x284155800703c1)) (q (w 0x29aa003c0c30012 0x32c02b82cd05aa 0x1f436d8c1f13fe 0x5c2868455038e) (w 0x1ed4005858b0b1a 0x40a080030f5a 0x1f405680ca8013 0x14342c381c707be)))) (q (q (q (w 0x2c00187ad0f6a 0x26c04e40178002 0xe1c36d801100fa 0x1624295844706ee) (w 0xa1c0f98009002e 0x1c03b80430282 0x1406187ad09f2 0x14ca003c0010006)) (q (w 0x1c0e481e70206 0x400187ad09f2 0xf944e688130dea 0x1f343fd88a90c02) (w 0x1a9c35686af0b7a 0x1ecc012866f0d66 0xc3c0028475002a 0xc3b1800b0f5a))) (q (q (w 0x2fd2003c0010036 0x1c3c78009872a 0xc00587ad09f2 0x8400540078002) (w 0x2bca008c49d0a1e 0x93c13081fb0066 0x1d6c3af80b30022 0x1c006830f0016)) (q (w 0x2de200ac0010036 0x1bb411780850b66 0x4005803705e2 0x2c5c2b182ac802f) (w 0x914045810b02ce 0x268c00b84f90022 0x13400a8593001e 0x46003800507fa))))) (q (q (q (q (w 0x2de407f80870b69 0x5fc20e86d50026 0x6437780f50152 0x1d742c989a30a7e) (w 0x3400d80110f4e 0x1400383fd009a 0x43a740118002 0x3d400c802e8027)) (q (w 0x2c002801702f2 0x1e9c3a28788802b 0x140098593002a 0x44000804d001a) (w 0x200a003c01b000e 0x19ba008c43f0702 0x189c00f80350212 0x9ec2c380110632))) (q (q (w 0x1f3401181df182e 0x89c03581b3181e 0x743d984f902da 0x1eb4003800b0f6a) (w 0xe0008003061e 0x1d6c3af801d0eb9 0x34003801b061e 0x1e9a008c0010006)) (q (w 0x4e000800b021e 0x1c1fe8209001d 0x140018011001a 0x9c042400f8002) (w 0x1e9c009850f026e 0x2437340018002 0x13e4007800b0032 0xec00285930002)))) (q (w 0x1c001800d0022 0x1e244f88bf48013 0x13e400480f502f2 0x1c00583d30002) (w 0x442c9803b001a 0x780050006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h52 h56 h58 h59 h62 h63 h64 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693848 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1310 u28 28) u58 58),(R (R Z2273 u76 76) u100 100),Z3579⟩,⟨Z336,(R u63 (R u27 Z1572 27) 63),Z2464,Z3829⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R u62 (R u56 Z2768 56) 62),Z3988⟩,⟨(R u85 Z1066 85),(R u56 (R u36 Z2023 36) 56),(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4098⟩⟩,⟨⟨(R u1 Z43 1),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2330,Z3656⟩,⟨(R u65 Z450 65),Z1643,(R u121 Z2516 121),Z3864⟩,⟨Z923,(R u101 Z1892 101),(R (R Z2856 u120 120) u127 127),Z4012⟩,⟨(R u85 Z1108 85),(R u121 Z2096 121),Z3322,Z4135⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1490 85),Z2356,Z3718⟩,⟨(R (R Z507 u76 76) u78 78),(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u59 59),Z3886⟩,⟨Z969,(R u101 Z1933 101),(R u121 Z2938 121),Z4039⟩,⟨(R u85 Z1168 85),Z2152,Z3467,(R u85 Z1168 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u62 (R u14 Z1520 14) 62),Z2409,Z3773⟩,⟨(R (R Z747 u11 11) u16 16),Z1757,(R (R Z2696 u100 100) u120 120),Z3964⟩,⟨Z1020,(R u37 Z1974 37),Z3083,Z4074⟩,⟨Z1216,Z2198,Z3519,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1317,(R u37 Z2278 37),Z3616⟩,⟨Z401,(R (R Z1601 u91 91) u127 127),Z2475,Z3833⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1819 36),Z2798,Z3996⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u56 Z2031 56),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4117⟩⟩,⟨⟨(R u65 Z63 65),Z1431,(R u14 Z2336 14),Z3663⟩,⟨(R u12 Z462 12),Z1650,(R (R Z2563 u52 52) u58 58),Z3874⟩,⟨Z929,(R u101 Z1898 101),(R u56 Z2875 56),Z4021⟩,⟨(R u85 Z1112 85),Z2112,Z3331,Z4142⟩⟩,⟨⟨(R u65 Z125 65),(R u14 Z1503 14),Z2383,Z3724⟩,⟨(R (R Z562 u76 76) u91 91),Z1712,Z2630,Z3903⟩,⟨(R Z988 u91 91),(R u101 Z1937 101),(R u121 Z2944 121),Z4043⟩,⟨Z1182,(R Z2164 u122 122),Z3496,Z1182⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1551 u78 78) u126 126),Z2417,Z3780⟩,⟨Z773,Z1765,(R u37 (R u21 Z2710 21) 37),Z3971⟩,⟨Z1030,(R u101 Z1987 101),Z3097,Z4083⟩,⟨(R Z1230 u120 120),Z2211,Z3545,(R Z1230 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1331,(R u101 Z2304 101),Z3620⟩,⟨Z405,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2483,Z3841⟩,⟨Z897,(R (R u36 Z1841 36) u52 52),(R u56 Z2812 56),Z4000⟩,⟨(R u21 Z1080 21),(R (R Z2060 u100 100) u120 120),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4124⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1441 u76 76) u91 91),(R u14 Z2342 14),Z3680⟩,⟨(R u14 (R u12 Z472 12) 14),Z1656,(R Z2588 u122 122),Z3878⟩,⟨(R u27 Z941 27),(R u37 Z1906 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z4026⟩,⟨(R u21 Z1133 21),Z2126,Z3341,Z4149⟩⟩,⟨⟨(R u65 Z129 65),Z1511,(R u63 Z2390 63),Z3756⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u36 Z1726 36),Z2643,Z3909⟩,⟨Z1001,Z1957,(R u121 Z3039 121),Z4065⟩,⟨(R u56 Z1195 56),(R Z2169 u122 122),Z3506,(R u56 Z1195 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u27 Z1558 27),(R Z2432 u127 127),Z3786⟩,⟨Z811,(R u36 Z1773 36),(R u101 (R u85 Z2742 85) 101),Z3975⟩,⟨Z1040,(R u101 Z1998 101),(R Z3101 u122 122),Z4087⟩,⟨Z1235,Z2220,Z3566,Z1235⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1339 u122 122),(R u101 Z2317 101),Z3651⟩,⟨(R u65 Z441 65),Z1634,Z2487,Z3860⟩,⟨Z906,(R u37 (R Z1888 u5 5) 37),(R u63 Z2823 63),Z4004⟩,⟨(R u85 Z1104 85),(R u57 Z2074 57),Z3317,Z4128⟩⟩,⟨⟨Z88,(R u85 Z1481 85),(R u62 Z2346 62),Z3712⟩,⟨(R u14 Z478 14),(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3882⟩,⟨(R u27 Z954 27),(R u37 Z1910 37),(R u57 Z2928 57),Z4031⟩,⟨(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),Z3436,(R u85 Z1156 85)⟩⟩,⟨⟨(R u12 Z149 12),(R u62 Z1515 62),(R u63 Z2399 63),Z3761⟩,⟨(R u14 Z677 14),Z1732,Z2675,Z3913⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1961 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4070⟩,⟨(R u56 Z1202 56),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3512,(R u56 Z1202 56)⟩⟩,⟨⟨Z332,(R u63 Z1563 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3792⟩,⟨(R (R Z824 u76 76) u78 78),Z1785,(R u62 (R u56 Z2764 56) 62),Z3982⟩,⟨(R u85 Z1061 85),(R u36 Z2016 36),(R u62 Z3178 62),Z4092⟩,⟨(R u121 Z1268 121),Z2252,Z3574,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1311 u28 28) u58 58),(R (R Z2274 u76 76) u100 100),Z3613⟩,⟨Z343,(R u63 Z1573 63),Z2467,Z3830⟩,⟨(R u85 (R u65 Z862 65) 85),Z1811,(R u56 Z2769 56),Z3991⟩,⟨(R u85 Z1068 85),(R u56 Z2025 56),(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4114⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),(R u62 Z2332 62),Z3658⟩,⟨Z455,Z1646,Z2541,Z3866⟩,⟨Z924,(R u101 Z1894 101),(R u56 Z2862 56),Z4017⟩,⟨(R u85 Z1109 85),(R u121 Z2100 121),Z3325,Z4136⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1493 85),Z2366,Z3719⟩,⟨Z551,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u59 59),Z3899⟩,⟨Z972,(R u101 Z1934 101),(R u121 Z2941 121),Z4040⟩,⟨(R u85 Z1170 85),Z2154,Z3488,(R u85 Z1170 85)⟩⟩,⟨⟨(R u36 Z157 36),Z1527,Z2412,Z3775⟩,⟨Z757,Z1758,(R (R Z2698 u100 100) u120 120),Z3966⟩,⟨Z1022,Z1983,Z3085,Z4076⟩,⟨Z1219,Z2201,Z3521,Z1219⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1319,(R u37 Z2281 37),Z3617⟩,⟨Z402,Z1606,Z2477,Z3835⟩,⟨Z883,(R u36 Z1822 36),(R (R Z2803 u120 120) u126 126),Z3997⟩,⟨Z1076,Z2046,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4118⟩⟩,⟨⟨(R u65 Z64 65),Z1433,(R u62 (R u14 Z2339 14) 62),Z3665⟩,⟨(R u12 Z463 12),Z1653,(R (R Z2565 u52 52) u58 58),Z3875⟩,⟨Z930,(R u101 Z1901 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z4023⟩,⟨Z1129,Z2117,Z3333,Z4143⟩⟩,⟨⟨(R u65 Z126 65),(R u62 Z1504 62),(R u63 Z2385 63),Z3735⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R u36 Z1723 36),Z2636,Z3905⟩,⟨Z989,(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122),Z4044⟩,⟨(R u56 Z1189 56),(R Z2166 u122 122),Z3500,(R u56 Z1189 56)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1553,Z2421,Z3782⟩,⟨Z774,(R u36 Z1770 36),(R u37 (R u21 Z2716 21) 37),Z3972⟩,⟨Z1031,(R u101 Z1995 101),Z3098,Z4084⟩,⟨(R Z1231 u120 120),Z2217,Z3546,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1336 u122 122),(R u101 Z2307 101),Z3632⟩,⟨(R u65 Z434 65),(R (R Z1630 u16 16) u64 64),Z2484,Z3854⟩,⟨Z898,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2813 56),Z4001⟩,⟨(R u21 Z1081 21),Z2064,Z3309,Z4125⟩⟩,⟨⟨(R u65 Z69 65),Z1447,(R u62 Z2343 62),Z3707⟩,⟨(R u12 Z473 12),Z1657,(R Z2589 u122 122),Z3879⟩,⟨Z943,(R u37 Z1907 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z4027⟩,⟨(R u21 Z1140 21),Z2135,Z3432,Z4151⟩⟩,⟨⟨(R u65 Z130 65),(R u14 Z1512 14),(R u63 Z2392 63),Z3758⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R u36 Z1727 36),Z2644,Z3910⟩,⟨(R (R Z1011 u28 28) u52 52),Z1958,Z3052,Z4066⟩,⟨(R u56 Z1197 56),Z2170,Z3508,(R u56 Z1197 56)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u27 Z1559 27),(R Z2434 u127 127),Z3787⟩,⟨Z812,(R u36 Z1774 36),(R u101 (R u85 Z2745 85) 101),Z3976⟩,⟨Z1041,(R u101 Z2000 101),(R Z3102 u122 122),Z4088⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2221,Z3569,(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨Z35,(R Z1340 u122 122),(R u101 Z2320 101),Z3652⟩,⟨(R u65 Z443 65),Z1636,Z2488,Z3861⟩,⟨Z908,(R u101 Z1889 101),(R u63 Z2824 63),Z4007⟩,⟨(R u85 Z1105 85),(R u57 Z2076 57),Z3318,Z4130⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1482 85),(R u14 Z2347 14),Z3713⟩,⟨Z495,(R u37 (R u1 Z1672 1) 37),Z2594,Z3883⟩,⟨(R u27 Z956 27),(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4035⟩,⟨(R u85 Z1159 85),(R (R Z2143 u44 44) u58 58),Z3437,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u62 (R u14 Z1516 14) 62),(R u63 Z2401 63),Z3762⟩,⟨(R u14 Z681 14),Z1737,Z2677,Z3915⟩,⟨Z1016,(R u37 Z1969 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4071⟩,⟨Z1203,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3514,Z1203⟩⟩,⟨⟨Z333,(R u63 (R u27 Z1566 27) 63),(R (R Z2459 u16 16) u64 64),Z3826⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u56 Z2765 56),Z3983⟩,⟨(R u85 Z1062 85),(R u56 (R u36 Z2017 36) 56),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4093⟩,⟨(R u121 Z1271 121),Z2255,Z3575,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1312 u28 28) u58 58),(R (R Z2275 u76 76) u100 100),Z3614⟩,⟨Z346,Z1582,Z2468,Z3831⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1813 u100 100),(R u62 Z2770 62),Z3992⟩,⟨(R u85 Z1069 85),(R u56 (R u36 Z2028 36) 56),(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4115⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),(R u14 Z2333 14),Z3660⟩,⟨Z459,Z1647,Z2560,Z3868⟩,⟨Z925,(R u101 Z1895 101),(R u56 Z2863 56),Z4019⟩,⟨(R u85 Z1110 85),(R u121 Z2102 121),Z3327,Z4138⟩⟩,⟨⟨(R u65 Z117 65),Z1500,(R (R Z2379 u78 78) u126 126),Z3721⟩,⟨Z556,(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u59 59),Z3900⟩,⟨Z981,(R u101 Z1935 101),(R u121 Z2942 121),Z4041⟩,⟨(R u85 Z1171 85),Z2158,Z3491,(R u85 Z1171 85)⟩⟩,⟨⟨(R u12 Z158 12),Z1537,Z2413,Z3776⟩,⟨Z771,(R Z1760 u100 100),(R (R Z2699 u100 100) u120 120),Z3968⟩,⟨Z1024,(R u101 Z1985 101),Z3095,Z4081⟩,⟨Z1222,Z2205,Z3524,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1326,(R u37 Z2287 37),Z3618⟩,⟨Z403,Z1608,Z2480,Z3837⟩,⟨Z894,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2806,Z3998⟩,⟨(R u21 Z1077 21),Z2052,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4119⟩⟩,⟨⟨(R u65 Z65 65),Z1435,Z2340,Z3668⟩,⟨(R u14 (R u12 Z470 12) 14),Z1654,(R (R Z2567 u52 52) u58 58),Z3876⟩,⟨Z932,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4024⟩,⟨(R u21 Z1130 21),Z2122,Z3337,Z4145⟩⟩,⟨⟨(R u65 Z127 65),(R u62 Z1507 62),Z2387,Z3752⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R u36 Z1724 36),Z2641,Z3907⟩,⟨Z990,(R u101 Z1939 101),(R u121 Z3027 121),Z4045⟩,⟨(R u56 Z1191 56),(R Z2167 u122 122),Z3501,(R u56 Z1191 56)⟩⟩,⟨⟨Z173,(R u27 Z1554 27),Z2426,Z3783⟩,⟨Z775,(R u36 Z1771 36),(R u37 (R u21 Z2719 21) 37),Z3973⟩,⟨Z1036,(R u101 Z1996 101),(R Z3099 u122 122),Z4085⟩,⟨(R Z1233 u120 120),Z2218,Z3563,(R Z1233 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1337 u122 122),(R u101 Z2310 101),Z3644⟩,⟨(R u65 Z437 65),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2485,Z3858⟩,⟨Z899,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u63 (R u56 Z2814 56) 63),Z4002⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R (R (R Z3311 u120 120) u126 126) u127 127),Z4126⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1449 21),(R u14 Z2344 14),Z3708⟩,⟨(R u12 Z474 12),Z1658,(R Z2591 u122 122),Z3880⟩,⟨(R u27 Z944 27),(R u37 Z1908 37),(R u57 Z2926 57),Z4028⟩,⟨(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),Z3433,Z4156⟩⟩,⟨⟨Z141,(R u62 Z1513 62),(R u63 Z2394 63),Z3759⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R u36 Z1728 36),Z2645,Z3911⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1959 37),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4068⟩,⟨(R u56 Z1200 56),Z2181,Z3509,(R u56 Z1200 56)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u63 (R u27 Z1560 27) 63),Z2435,Z3789⟩,⟨Z813,(R u36 Z1775 36),(R u101 (R u85 Z2746 85) 101),Z3978⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2009,(R Z3104 u122 122),Z4089⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2222,Z3570,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u27 Z1352 27),(R u101 Z2322 101),Z3653⟩,⟨(R u65 Z446 65),Z1637,(R u57 Z2490 57),Z3862⟩,⟨Z920,(R u101 Z1890 101),Z2851,Z4008⟩,⟨(R u85 Z1106 85),(R u57 Z2080 57),Z3319,Z4133⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1487 85),(R u62 (R u14 Z2348 14) 62),Z3715⟩,⟨Z505,(R u37 (R u1 Z1677 1) 37),Z2610,Z3884⟩,⟨Z959,(R u37 Z1913 37),(R u121 Z2936 121),Z4036⟩,⟨(R u85 Z1166 85),Z2148,Z3439,(R u85 Z1166 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u62 Z1518 62),(R u63 Z2402 63),Z3763⟩,⟨(R (R u14 Z697 14) u16 16),Z1755,Z2682,Z3962⟩,⟨Z1017,(R u37 Z1970 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4072⟩,⟨Z1213,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3515,Z1213⟩⟩,⟨⟨Z334,(R u63 Z1569 63),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3827⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,(R u56 Z2766 56),Z3984⟩,⟨(R u85 Z1064 85),(R u56 Z2019 56),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4094⟩,⟨(R Z1282 u91 91),Z2261,Z3577,(R Z1282 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1316,Z2276,Z3615⟩,⟨(R Z349 u69 69),Z1587,Z2471,Z3832⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1814 u100 100),(R u62 Z2771 62),Z3995⟩,⟨(R u85 Z1073 85),(R u56 (R u36 Z2030 36) 56),(R u63 Z3231 63),Z4116⟩⟩,⟨⟨(R u65 Z62 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),(R u62 Z2335 62),Z3661⟩,⟨(R u14 (R u12 Z460 12) 14),Z1648,(R (R Z2562 u52 52) u58 58),Z3873⟩,⟨Z927,(R u101 Z1896 101),(R u56 Z2869 56),Z4020⟩,⟨(R u85 Z1111 85),(R u121 Z2106 121),Z3328,Z4141⟩⟩,⟨⟨(R u65 Z118 65),Z1501,Z2382,Z3722⟩,⟨(R (R Z559 u76 76) u91 91),(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u59 59),Z3901⟩,⟨(R Z983 u91 91),(R u101 Z1936 101),(R u121 Z2943 121),Z4042⟩,⟨Z1180,Z2161,Z3495,Z1180⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z1550 u78 78) u126 126),Z2415,Z3778⟩,⟨Z772,(R Z1761 u100 100),Z2700,Z3970⟩,⟨Z1028,(R u101 Z1986 101),Z3096,Z4082⟩,⟨Z1225,Z2206,Z3525,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1328,(R Z2299 u61 61),Z3619⟩,⟨Z404,(R (R Z1628 u28 28) u64 64),Z2482,Z3840⟩,⟨Z896,(R (R u36 Z1840 36) u44 44),(R u63 (R u56 Z2811 56) 63),Z3999⟩,⟨(R u21 Z1078 21),(R (R Z2058 u100 100) u120 120),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4121⟩⟩,⟨⟨(R u65 Z67 65),Z1438,(R u62 Z2341 62),Z3670⟩,⟨(R u14 (R u12 Z471 12) 14),Z1655,Z2583,Z3877⟩,⟨Z936,Z1905,(R (R u56 Z2883 56) u64 64),Z4025⟩,⟨(R u21 Z1131 21),Z2124,Z3339,Z4148⟩⟩,⟨⟨(R u65 Z128 65),(R u62 (R u14 Z1510 14) 62),(R u63 Z2388 63),Z3755⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R u36 Z1725 36),Z2642,Z3908⟩,⟨Z995,(R u101 Z1941 101),(R u121 Z3028 121),Z4047⟩,⟨Z1193,(R Z2168 u122 122),Z3505,Z1193⟩⟩,⟨⟨Z179,(R u63 Z1557 63),(R Z2429 u127 127),Z3784⟩,⟨Z776,(R u36 Z1772 36),(R u101 (R u85 Z2736 85) 101),Z3974⟩,⟨Z1037,(R u101 Z1997 101),(R Z3100 u122 122),Z4086⟩,⟨(R Z1234 u120 120),Z2219,Z3564,(R Z1234 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1338 u122 122),(R u101 Z2316 101),Z3645⟩,⟨(R u65 Z440 65),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2486,Z3859⟩,⟨Z904,(R (R (R u36 Z1844 36) u44 44) u52 52),(R u63 (R u56 Z2815 56) 63),Z4003⟩,⟨(R u21 Z1085 21),(R u57 Z2070 57),(R (R (R Z3314 u120 120) u126 126) u127 127),Z4127⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1452 21),(R u62 (R u14 Z2345 14) 62),Z3710⟩,⟨(R u12 Z475 12),Z1659,(R Z2592 u122 122),Z3881⟩,⟨(R u27 Z945 27),(R u37 Z1909 37),(R u57 Z2927 57),Z4029⟩,⟨(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),Z3434,Z4157⟩⟩,⟨⟨(R u36 Z148 36),(R u14 Z1514 14),(R u63 Z2398 63),Z3760⟩,⟨(R (R Z669 u69 69) u78 78),Z1729,Z2646,Z3912⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1960 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4069⟩,⟨(R u56 Z1201 56),(R (R Z2191 u44 44) u59 59),Z3510,(R u56 Z1201 56)⟩⟩,⟨⟨Z331,(R u63 Z1562 63),(R (R Z2456 u44 44) u64 64),Z3791⟩,⟨Z823,Z1782,Z2753,Z3981⟩,⟨(R u85 Z1060 85),Z2011,(R (R Z3155 u126 126) u127 127),Z4090⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2250,Z3572,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2329,Z3654⟩,⟨(R u65 Z449 65),Z1641,Z2511,Z3863⟩,⟨Z922,(R u101 Z1891 101),(R (R Z2854 u120 120) u127 127),Z4011⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3321,Z4134⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1488 85),(R u62 (R u14 Z2349 14) 62),Z3716⟩,⟨(R (R Z506 u76 76) u78 78),(R u37 (R u1 Z1678 1) 37),Z2613,Z3885⟩,⟨Z968,(R u101 Z1932 101),(R u121 Z2937 121),Z4037⟩,⟨(R u85 Z1167 85),Z2150,Z3452,(R u85 Z1167 85)⟩⟩,⟨⟨(R u12 Z155 12),(R u62 (R u14 Z1519 14) 62),Z2404,Z3764⟩,⟨Z724,Z1756,Z2688,Z3963⟩,⟨Z1019,(R u37 Z1972 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4073⟩,⟨Z1214,(R (R Z2196 u11 11) u59 59),Z3517,Z1214⟩⟩,⟨⟨Z335,(R u63 (R u27 Z1571 27) 63),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3828⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u62 (R u56 Z2767 56) 62),Z3987⟩,⟨(R u85 Z1065 85),(R u36 Z2022 36),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4097⟩,⟨Z1288,(R (R Z2271 u76 76) u100 100),Z3578,Z1288⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
