import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s2695797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563585773596) (lf 57349) (lf 57349)) (lf 1532077) (lf 14027366537) (lf 1007667)) (node (node (lf 112711552966797) (lf 138549740404776) (lf 112711552966797) (lf 112711552966797)) (lf 132503030833321) (lf 132505178579089) (lf 9445872513900345000124)) (node (node (lf 32437673631771) (lf 131956831289446) (lf 32437673631771) (lf 32437673631771)) (lf 1531963) (lf 1008927827197264028) (lf 3490077)) (node (lf 811043) (lf 12819226783) (lf 909419) (lf 3408225))) (node (node (node (lf 872488965) (lf 13087522846) (lf 872488965) (lf 872488965)) (lf 7315365933) (lf 1679437) (lf 1859763)) (node (node (lf 79724190736521) (lf 123158187999296) (lf 79724190736521) (lf 79724190736521)) (lf 1482931) (lf 186923151409220) (lf 141303956250817)) (node (lf 981886983952621714) (lf 35738222026781) (lf 23623114832) (lf 3309875)) (node (lf 95119098552453) (lf 141300197744801) (lf 132507057823949) (lf 3482023))) (node (node (node (lf 1543577607) (lf 1335363) (lf 1543577607) (lf 1543577607)) (lf 4228243495) (lf 8707854109071898083468) (lf 2039929)) (node (node (lf 12013723795) (lf 1925187) (lf 12013723795) (lf 12013723795)) (lf 134702322458773) (lf 16644833494) (lf 3326211)) (node (lf 1302559) (lf 106115557187741) (lf 1099008066820260036) (lf 3440961)) (node (lf 127005338443943) (lf 811075) (lf 7449927759) (lf 3416479))) (node (node (node (lf 2751602697) (lf 16643981347) (lf 2751602697) (lf 2751602697)) (lf 62126769446959) (lf 8781650092566125265038) (lf 1711436586065690716)) (node (node (lf 10256777031044682629126) (lf 138552827412566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1107989974287270054) (lf 68725718605853) (lf 3277079)) (node (lf 88521357631633) (lf 9298023808194401632412) (lf 1108016365720617126) (lf 3178833)) (node (lf 101716705222823) (lf 56630687948871) (lf 7583965233) (lf 105562780467216)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354795368476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 647245) (lf 2056437)) (node (node (lf 113809185431687) (lf 117659824472116) (lf 113809185431687) (lf 113809185431687)) (lf 106114751733905) (lf 132506252353681) (lf 25636585582)) (node (node (lf 10404369013426366930962) (lf 16108052592) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228341811) (lf 122610245099679) (lf 3227941)) (node (lf 1859747) (lf 1441187619047702576) (lf 1958123) (lf 3514795))) (node (node (node (lf 9463472261) (lf 126454441230366) (lf 9463472261) (lf 9463472261)) (lf 15906250925) (lf 5436448781) (lf 16712114405)) (node (node (lf 7674638256168252850316) (lf 15772155968) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466515) (lf 22817767492) (lf 1157563659344150720)) (node (lf 1279072875734867994) (lf 35738221977629) (lf 15101304993) (lf 3473717)) (node (lf 125905424130181) (lf 141300197695665) (lf 132507057627309) (lf 3424627))) (node (node (node (lf 11208302727) (lf 15033172003) (lf 11208302727) (lf 11208302727)) (lf 11879702671) (lf 5436465167) (lf 1153058410315284664)) (node (node (lf 99516339626131) (lf 16107724912) (lf 99516339626131) (lf 99516339626131)) (lf 9002839869819446395028) (lf 14967087323) (lf 3482023)) (node (lf 1288063580369010702) (lf 139100906021021) (lf 9003074083391570215076) (lf 3178821)) (node (lf 11745419399) (lf 1859779) (lf 132507192058063) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 98967321215016) (lf 92918464454789) (lf 92918464454789)) (lf 35737416572945) (lf 62128917192781) (lf 1711436585126035516)) (node (node (lf 10671546503) (lf 15772418144) (lf 10671546503) (lf 10671546503)) (lf 1107989973884518550) (lf 68725987057741) (lf 3408153)) (node (lf 123705863954577) (lf 35738356146207) (lf 6913040425) (lf 3424597)) (node (lf 828759099802173604) (lf 15503843527) (lf 132507192107185) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 131951865233436) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 1794253) (lf 2056439)) (node (node (lf 113811198828687) (lf 12080472116) (lf 113811198828687) (lf 113811198828687)) (lf 7084346957107568115856) (lf 679955) (lf 25636487230)) (node (node (lf 120407194837147) (lf 16913358972) (lf 120407194837147) (lf 120407194837147)) (lf 16845873339) (lf 1008928926708908190) (lf 3522857)) (node (lf 29139809902597) (lf 175926223028272) (lf 68727060930661) (lf 3228009))) (node (node (node (lf 10000375941) (lf 11274616867) (lf 10000375941) (lf 10000375941)) (lf 12684992653) (lf 7315628109) (lf 16443547829)) (node (node (lf 1812127763) (lf 14362001475) (lf 1812127763) (lf 1812127763)) (lf 1387141674136125476) (lf 1540278906820018198) (lf 3187075)) (node (lf 88521223348365) (lf 68723839311901) (lf 15504023779) (lf 3277117)) (node (lf 125906229436549) (lf 9445602264933595545760) (lf 139104127393965) (lf 3424633))) (node (node (node (lf 13355901063) (lf 15435874339) (lf 13355901063) (lf 13355901063)) (lf 16040452263) (lf 14966989007) (lf 1007707)) (node (node (lf 98966046916740) (lf 16913031292) (lf 98966046916740) (lf 98966046916740)) (lf 12819308711) (lf 14967070875) (lf 3178761)) (node (lf 88521357582479) (lf 106115557073053) (lf 7449927751) (lf 3227975)) (node (lf 8486285992611741450374) (lf 6778560517) (lf 1080995317913796814) (lf 3506559))) (node (node (node (lf 15944059559941) (lf 117659019165736) (lf 15944059559941) (lf 15944059559941)) (lf 106114751783081) (lf 16174948559) (lf 139105067180253)) (node (node (lf 963857191810515078) (lf 126459138850916) (lf 963857191810515078) (lf 963857191810515078)) (lf 12953526441) (lf 8389369885) (lf 3522841)) (node (lf 123708011454621) (lf 4228243487) (lf 8121098341) (lf 3408215)) (node (lf 828759099802157192) (lf 127008023109831) (lf 1153054011731837136) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 10940039198) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 1925327) (lf 2056419)) (node (node (lf 927837191354310790) (lf 138550545711156) (lf 927837191354310790) (lf 927837191354310790)) (lf 1466419) (lf 14430134419) (lf 141304224686305)) (node (lf 102815008776339) (lf 16845856923) (lf 193520556802128) (lf 3260715)) (node (lf 55528894275589) (lf 106115691389105) (lf 68726792429613) (lf 3342701))) (node (node (node (lf 13221666949) (lf 12885426211) (lf 13221666949) (lf 13221666949)) (lf 1433647) (lf 15906480325) (lf 2040055)) (node (node (lf 10403094675) (lf 15301640259) (lf 10403094675) (lf 10403094675)) (lf 169328817643556) (lf 1843415) (lf 3252619)) (node (lf 8117414157133615939732) (lf 95507501207548606221221916) (lf 7315693605) (lf 3309887)) (node (lf 8412526040113556504708) (lf 1597507) (lf 1957999) (lf 3187075))) (node (node (node (lf 1140924423) (lf 1335403) (lf 1140924423) (lf 1140924423)) (lf 8781505959783715618958) (lf 16040714439) (lf 16846119099)) (node (node (lf 5838659603) (lf 14362173526) (lf 5838659603) (lf 5838659603)) (lf 16577405079) (lf 6510321755) (lf 3244301)) (node (lf 7010483411371519295630) (lf 139100905971885) (lf 131407143297191) (lf 3244363)) (node (lf 3288670217) (lf 15369543813) (lf 7584211053) (lf 9663963152))) (node (node (node (lf 95118293082253) (lf 11275165736) (lf 95118293082253) (lf 95118293082253)) (lf 132504104607919) (lf 15101206733) (lf 139104664527069)) (node (node (lf 18790662152) (lf 136354743648356) (lf 18790662152) (lf 18790662152)) (lf 136902151184565) (lf 139103322218701) (lf 3293467)) (node (lf 1335331) (lf 12953575599) (lf 1621361844068073572) (lf 3539287)) (node (lf 876603) (lf 1712327) (lf 1153054011731607728) (lf 10469269532))))) (node (node (node (node (node (lf 155653) (lf 10469531676) (lf 155653) (lf 155653)) (lf 1925293) (lf 1613961) (lf 679987)) (node (node (lf 918828891648401540) (lf 105565196386356) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 16175079633) (lf 9445872513899808129212)) (node (node (lf 50029859676187) (lf 136354877866086) (lf 50029859676187) (lf 50029859676187)) (lf 4228358203) (lf 123710025195679) (lf 3522845)) (node (lf 1351843) (lf 864796144299262110) (lf 876643) (lf 3440993))) (node (node (node (lf 2483101701) (lf 117658348077086) (lf 2483101701) (lf 2483101701)) (lf 7315234829) (lf 5436448837) (lf 1728691)) (node (node (lf 6493974569610265067656) (lf 125357211287616) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 22817767506) (lf 141303956119745)) (node (lf 1286173) (lf 68723839311931) (lf 193520556802128) (lf 3375413)) (node (lf 125905692598437) (lf 106115557171377) (lf 132507057823917) (lf 3539313))) (node (node (node (lf 4764803079) (lf 1597603) (lf 4764803079) (lf 4764803079)) (lf 7449600047) (lf 1695823) (lf 3080313)) (node (node (lf 14161207443) (lf 1597547) (lf 14161207443) (lf 14161207443)) (lf 6936804533563976614036) (lf 1794139) (lf 3350935)) (node (lf 34636696870935) (lf 139101174472891) (lf 1099008066820260004) (lf 3506497)) (node (lf 11342766215) (lf 1614019) (lf 7449927727) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 16644333688) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416605737) (lf 1712209) (lf 1711436586065690684)) (node (node (lf 10671546515) (lf 125359358771296) (lf 10671546515) (lf 10671546515)) (lf 1107989974287270038) (lf 6510321741) (lf 3293463)) (node (lf 106113677910173) (lf 1564735) (lf 9076870067985174806694) (lf 3293521)) (node (lf 101716705222821) (lf 56630687883271) (lf 13577312605488510795824) (lf 13087408144)))) (node (node (node (node (lf 1106053) (lf 126454307012636) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 12175328519692063703106) (lf 2007267)) (node (node (lf 96217938927759) (lf 123157382692916) (lf 96217938927759) (lf 96217938927759)) (lf 132504104607913) (lf 1728595) (lf 210014909087806)) (node (node (lf 10404369013426501148690) (lf 16643981419) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228341787) (lf 122609976598687) (lf 3309861)) (node (lf 1351717) (lf 1441187619047702576) (lf 1925347) (lf 3539297))) (node (node (node (lf 10000343173) (lf 131951999451166) (lf 10000343173) (lf 10000343173)) (lf 12684992677) (lf 6241755205) (lf 16712114357)) (node (node (lf 7674638256168252850312) (lf 131954281152576) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12550824083) (lf 1761367) (lf 1157563658807279808)) (node (lf 1279072875734867980) (lf 68723839311925) (lf 9445746397716005126304) (lf 3506485)) (node (lf 99517413499013) (lf 141300197695649) (lf 139104127590605) (lf 3252619))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 16040468655) (lf 7449731143) (lf 2056315)) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (lf 9002857884217955877012) (lf 14832853203) (lf 3514795)) (node (lf 1288063580368977934) (lf 106115557138605) (lf 1099008066820014244) (lf 3227973)) (node (lf 15503581351) (lf 1613893) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 9731907717) (lf 105564391079976) (lf 9731907717) (lf 9731907717)) (lf 62126769446953) (lf 53331750395921) (lf 141304224768237)) (node (node (lf 118208171532423) (lf 131956428636256) (lf 118208171532423) (lf 118208171532423)) (lf 12953526453) (lf 68725987057693) (lf 3424537)) (node (lf 123708011454623) (lf 4362592303) (lf 8121098343) (lf 3490133)) (node (lf 792726454291169416) (lf 15503909063) (lf 141303419363537) (lf 126453501706256)))) (node (node (node (node (lf 1204359) (lf 136349911810076) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 1925325) (lf 2023651)) (node (node (lf 927828394321764486) (lf 15772057652) (lf 927828394321764486) (lf 927828394321764486)) (lf 8855301943827497320616) (lf 6107619411) (lf 141304224751857)) (node (node (lf 102814874558611) (lf 136355548954736) (lf 102814874558611) (lf 102814874558611)) (lf 12819325083) (lf 1008928926440472734) (lf 3162411)) (node (lf 55528894308389) (lf 175926223011888) (lf 68727060930637) (lf 3342697))) (node (node (node (lf 11074117765) (lf 11275624488) (lf 11074117765) (lf 11074117765)) (lf 15906349229) (lf 7315496973) (lf 1135043461982748852)) (node (node (lf 5570224147) (lf 14362894422) (lf 5570224147) (lf 5570224147)) (lf 1387141674136125476) (lf 188022327394326) (lf 3195139)) (node (lf 121506840682645) (lf 33538661785629) (lf 8634112179769926238370) (lf 3326269)) (node (lf 6641602578041397330052) (lf 9445602264933595480224) (lf 8855504637150434525356) (lf 3449251))) (node (node (node (lf 13356032135) (lf 15436374118) (lf 13356032135) (lf 13356032135)) (lf 12819226767) (lf 16040730831) (lf 1007675)) (node (node (lf 98966516703364) (lf 123159664394326) (lf 98966516703364) (lf 98966516703364)) (lf 12819308695) (lf 14698569883) (lf 3293449)) (node (lf 122606218076311) (lf 139101174472877) (lf 61029808365639) (lf 3342663)) (node (lf 1384489) (lf 11953940561512599404548) (lf 1080995317913600174) (lf 3539327))) (node (node (node (lf 42333143965709) (lf 123156577386536) (lf 42333143965709) (lf 42333143965709)) (lf 97318524493969) (lf 14027448465) (lf 139105067049149)) (node (node (lf 18790662152) (lf 15301697636) (lf 18790662152) (lf 18790662152)) (lf 16711688377) (lf 139103322218715) (lf 3162395)) (node (lf 123708011454609) (lf 11732417495893935505438) (lf 7584129065) (lf 3424599)) (node (lf 385069) (lf 127008023044231) (lf 1153054011731837104) (lf 136349106503696)))) (node (node (node (node (lf 1597587) (lf 92369580261406) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 1794243) (lf 2056403)) (node (node (lf 1187857) (lf 12885450816) (lf 1187857) (lf 1187857)) (lf 3959857203) (lf 14698569875) (lf 141304224686273)) (node (lf 120407194820755) (lf 9224227824150620029082) (lf 193520556802128) (lf 3309867)) (node (lf 88255274378863047984037892) (lf 141300197744825) (lf 110016382146554406048989228) (lf 3285391))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (lf 4228259887) (lf 13758931085) (lf 16577781975)) (node (node (lf 12013707411) (lf 15302418532) (lf 12013707411) (lf 12013707411)) (lf 103915996995733) (lf 16711950551) (lf 3260675)) (node (lf 8117414157133615939724) (lf 95509714830349899919622172) (lf 6778560549) (lf 3350935)) (node (lf 1368103) (lf 565315) (lf 7584211047) (lf 3219847))) (node (node (node (lf 2751537159) (lf 1925283) (lf 2751537159) (lf 2751537159)) (lf 1450033) (lf 16040845519) (lf 1135045110511911098)) (node (node (lf 2080563207) (lf 15772336214) (lf 2080563207) (lf 2080563207)) (lf 12819161239) (lf 68725987057755) (lf 3293453)) (node (lf 8191210140627843104918) (lf 139100905971869) (lf 1108016365720846534) (lf 3293515)) (node (lf 10920688686960707141640) (lf 125907840311429) (lf 62129856946257) (lf 10939924496))) (node (node (node (lf 112710479126669) (lf 15771959336) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849681) (lf 16174948557) (lf 139104127525053)) (node (node (lf 2293768) (lf 138553766936676) (lf 2293768) (lf 2293768)) (lf 136901614280873) (lf 123709890863261) (lf 3326235)) (node (lf 303139) (lf 12953575583) (lf 1621361844068073512) (lf 3359067)) (node (lf 10994736881380318609442) (lf 14027382921) (lf 1153054011597390000) (lf 10940022812))))) (node (node (node (node (node (lf 286725) (lf 117658213859356) (lf 286725) (lf 286725)) (lf 1433763) (lf 1712265) (lf 1666398938913718322)) (node (node (lf 918828892453707908) (lf 12080144436) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607917) (lf 15101206673) (lf 9335178535360133824700)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 4094124083) (lf 123710025162911) (lf 3522847)) (node (lf 1368227) (lf 1581121) (lf 1007723) (lf 3473761))) (node (node (node (lf 4630585349) (lf 123155906297886) (lf 4630585349) (lf 4630585349)) (lf 11879686309) (lf 6241787981) (lf 9224480056518695862450)) (node (node (lf 7674566190327676371080) (lf 126456722931776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 22817685572) (lf 141303419248833)) (node (lf 51131384569883) (lf 68723570860085) (lf 15101321437) (lf 3391797)) (node (lf 99517145063557) (lf 106115557105825) (lf 139104396091597) (lf 3359091))) (node (node (node (lf 4764917767) (lf 14362001443) (lf 4764917767) (lf 4764917767)) (lf 11879702695) (lf 5436465223) (lf 17249018101)) (node (node (lf 14161240211) (lf 1925315) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759972) (lf 6241869851) (lf 3416479)) (node (lf 34636696838159) (lf 103916399665309) (lf 1062975421309026468) (lf 3522881)) (node (lf 15503532199) (lf 1630403) (lf 7449731119) (lf 3506557))) (node (node (node (lf 9731907719) (lf 16912449571) (lf 9731907719) (lf 9731907719)) (lf 35737416605713) (lf 62128917192783) (lf 1711436586065559612)) (node (node (lf 118208171532435) (lf 126458870415456) (lf 118208171532435) (lf 118208171532435)) (lf 1107986675349635222) (lf 8389402717) (lf 3326231)) (node (lf 123705863954589) (lf 35738356244511) (lf 7584145509) (lf 3375445)) (node (lf 101716168319113) (lf 12027736546106338197510) (lf 141303419363565) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 10469859356) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 1695949) (lf 2007251)) (node (node (lf 113810124972175) (lf 125356405981236) (lf 113810124972175) (lf 113810124972175)) (lf 132503030800529) (lf 712787) (lf 25636585534)) (node (node (lf 87421711769747) (lf 16644923512) (lf 87421711769747) (lf 87421711769747)) (lf 12819341499) (lf 1008928926708973774) (lf 3457321)) (node (lf 29140078370853) (lf 175926223028284) (lf 2056427) (lf 3228003))) (node (node (node (lf 11074084997) (lf 136350046027806) (lf 11074084997) (lf 11074084997)) (lf 11611185293) (lf 7315497029) (lf 16980549861)) (node (node (lf 7674638256168252833928) (lf 136352327729216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 188022327492678) (lf 1157561459784024256)) (node (lf 121506840682651) (lf 35738221912093) (lf 6913040483) (lf 3522869)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 139104127590573) (lf 3375481))) (node (node (node (lf 11208351879) (lf 15301640227) (lf 11208351879) (lf 11208351879)) (lf 12819226791) (lf 7449731087) (lf 1024123)) (node (node (lf 85771907383428) (lf 16644595832) (lf 85771907383428) (lf 85771907383428)) (lf 9002857885867424645268) (lf 14832853147) (lf 3547567)) (node (lf 88521357615255) (lf 106115557138589) (lf 1892455) (lf 3293509)) (node (lf 127005338427527) (lf 6778626117) (lf 132507191861423) (lf 3408255))) (node (node (node (lf 11342520453) (lf 11274838056) (lf 11342520453) (lf 11342520453)) (lf 62126769446929) (lf 62128917192721) (lf 141304224768221)) (node (node (lf 14429708439) (lf 136354475212896) (lf 14429708439) (lf 14429708439)) (lf 12416622761) (lf 8389369933) (lf 3473689)) (node (lf 106113677893777) (lf 4362592287) (lf 7584145449) (lf 3539285)) (node (lf 828755251310133384) (lf 14430036103) (lf 141303419363505) (lf 9664552976)))) (node (node (node (node (lf 1335431) (lf 138548935098396) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 1695939) (lf 2023635)) (node (node (lf 927837190414786694) (lf 131953475846196) (lf 927837190414786694) (lf 927837190414786694)) (lf 8855234388183685070992) (lf 5839151123) (lf 141304224751841)) (node (node (lf 120407060603027) (lf 138554572243056) (lf 120407060603027) (lf 120407060603027)) (lf 16845889723) (lf 1004422578034032798) (lf 3195179)) (node (lf 29140078338053) (lf 106115691421857) (lf 68727060930605) (lf 3178861))) (node (node (node (lf 13221601413) (lf 12080021539) (lf 13221601413) (lf 13221601413)) (lf 15906218125) (lf 15906513101) (lf 16712130791)) (node (node (lf 10109185075051814371347) (lf 15033172035) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 169328817643570) (lf 14430036119) (lf 3219847)) (node (lf 121506840682637) (lf 68723570810925) (lf 1876069) (lf 3162431)) (node (lf 8412490009117514285188) (lf 9445602264933327044768) (lf 9298240007368015970476) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 876579) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040583343) (lf 14027448463) (lf 16980599003)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 16577454265) (lf 9224371956933029675162) (lf 3326217)) (node (lf 122606218076303) (lf 139101174472861) (lf 13208364209366475784230) (lf 3162443)) (node (lf 26940786647049) (lf 15369609413) (lf 1076488969238724782) (lf 85771570872336))) (node (node (node (lf 9887797121270329483268) (lf 125355600674856) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 132503030849705) (lf 132506252353743) (lf 141304224653533)) (node (node (lf 2293782) (lf 15772450916) (lf 2293782) (lf 2293782)) (lf 16711622825) (lf 123709890977949) (lf 3195163)) (node (lf 1008894837821505680) (lf 12953575611) (lf 8120999977) (lf 3473751)) (node (lf 876589) (lf 14027382981) (lf 1085498367919390896) (lf 138548129792016)))) (node (node (node (node (lf 873787397950718084) (lf 98966650126366) (lf 873787397950718084) (lf 873787397950718084)) (lf 3020201997) (lf 1925339) (lf 2056371)) (node (node (lf 26939175837705) (lf 13087801408) (lf 26939175837705) (lf 26939175837705)) (lf 3557187603) (lf 981902380672499858) (lf 141304224555201)) (node (lf 120409073901723) (lf 1548349) (lf 23623114844) (lf 3326251)) (node (lf 88255274414894044026257412) (lf 106115691323553) (lf 110016824868412175078228012) (lf 3342703))) (node (node (node (lf 7231862348606289805445) (lf 548899) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3288719375) (lf 15906611405) (lf 2023655)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 103916265447589) (lf 2040023) (lf 3293443)) (node (lf 8117414155484147122316) (lf 95509714816837451367415836) (lf 59930162274341) (lf 3375425)) (node (lf 11745435815) (lf 581699) (lf 7584211023) (lf 3375485))) (node (node (node (lf 1140924421) (lf 16107044899) (lf 1140924421) (lf 1140924421)) (lf 35737416622121) (lf 14966972559) (lf 2072701)) (node (node (lf 5838725143) (lf 131955757547606) (lf 5838725143) (lf 5838725143)) (lf 16577257623) (lf 8389369947) (lf 3522835)) (node (lf 8191210140627843072142) (lf 139100905906333) (lf 1108016365720846502) (lf 3342667)) (node (lf 97318121824421) (lf 1026932878448541828) (lf 7584211025) (lf 92368640737296))) (node (node (node (lf 95118293049477) (lf 131952670539816) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 14027432081) (lf 9445872513900345131228)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 139103322218653) (lf 3391773)) (node (lf 319523) (lf 106115691307167) (lf 1925227) (lf 3318163)) (node (lf 1433773) (lf 1630345) (lf 1007715) (lf 92369446043676))))) (node (node (node (node (node (lf 286727) (lf 123155772080156) (lf 286727) (lf 286727)) (lf 1532079) (lf 114362498449544) (lf 2023669)) (node (node (lf 87420906365063) (lf 13087703092) (lf 87420906365063) (lf 87420906365063)) (lf 132503030833297) (lf 16174948497) (lf 9445872510601273245884)) (node (node (lf 10404369013426501156891) (lf 16107044971) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4094124059) (lf 123710025097375) (lf 3178789)) (node (lf 1466531) (lf 35738356260913) (lf 1941739) (lf 3490145))) (node (node (node (lf 4630814725) (lf 125354929586206) (lf 4630814725) (lf 4630814725)) (lf 12685025453) (lf 7315529805) (lf 16980582645)) (node (node (lf 7674638247921714299016) (lf 12885778496) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532083) (lf 186923151409220) (lf 1157563659344281824)) (node (lf 1279055281468424204) (lf 35738221977645) (lf 15101305041) (lf 3424565)) (node (lf 125906229469349) (lf 106115288670369) (lf 139104396091565) (lf 3391859))) (node (node (node (lf 10134560903) (lf 14362632278) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 7449747535) (lf 17249018041)) (node (node (lf 7748434236364146507923) (lf 16107044931) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857885867424759956) (lf 12765696388745191374874) (lf 3449251)) (node (lf 1288063580369010710) (lf 139100906021045) (lf 1099004218327990436) (lf 3547567)) (node (lf 127004935774343) (lf 1728707) (lf 110620845065368920025317422) (lf 3539325))) (node (node (node (lf 11342520455) (lf 16912769148) (lf 11342520455) (lf 11342520455)) (lf 62126769446957) (lf 53331750412305) (lf 14020088513050138345532)) (node (node (lf 14429642899) (lf 15033262176) (lf 14429642899) (lf 14429642899)) (lf 1107989974287171734) (lf 6510321693) (lf 3375385)) (node (lf 106113677910161) (lf 4362592315) (lf 8121016421) (lf 3391829)) (node (lf 6789194545579406164104) (lf 14430101703) (lf 132507192107217) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 15771861020) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 1679555) (lf 2007219)) (node (node (lf 96217938911367) (lf 126455917625396) (lf 96217938911367) (lf 96217938911367)) (lf 132504104607889) (lf 745555) (lf 210014909087806)) (node (node (lf 102815008792731) (lf 16912449643) (lf 102815008792731) (lf 102815008792731)) (lf 12685107355) (lf 1008928926708973726) (lf 3506473)) (node (lf 55528357437477) (lf 1441187619047702576) (lf 1941613) (lf 3457383))) (node (node (node (lf 13221568645) (lf 138549069316126) (lf 13221568645) (lf 13221568645)) (lf 15906218149) (lf 5167947789) (lf 16980549813)) (node (node (lf 1204243) (lf 138551351017536) (lf 1204243) (lf 1204243)) (lf 33538661834789) (lf 188022327492630) (lf 3162371)) (node (lf 103914386186381) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3178813)) (node (lf 125905692565637) (lf 9445602264933595545776) (lf 130307497500845) (lf 3408249))) (node (node (node (lf 11208417415) (lf 15302156388) (lf 11208417415) (lf 11208417415)) (lf 11745419407) (lf 12322920481182758518798) (lf 8389615675)) (node (node (lf 98966516703378) (lf 16912449603) (lf 98966516703378) (lf 98966516703378)) (lf 12416606375) (lf 14967070931) (lf 3383707)) (node (lf 122606352326811) (lf 139101174472885) (lf 6913024071) (lf 3342661)) (node (lf 15503515783) (lf 5167947781) (lf 131407143362735) (lf 3441023))) (node (node (node (lf 11342585993) (lf 13087604776) (lf 11342585993) (lf 11342585993)) (lf 91882494582086001678942224) (lf 12396716465226540220432) (lf 141304224768189)) (node (node (lf 14429642887) (lf 138553498501216) (lf 14429642887) (lf 14429642887)) (lf 16711622837) (lf 6241755165) (lf 3490073)) (node (lf 123705863938193) (lf 4228341791) (lf 8121016361) (lf 3359063)) (node (lf 828759099802173576) (lf 15503777927) (lf 141303419347121) (lf 15771762704)))) (node (node (node (node (lf 1597575) (lf 10603487262) (lf 1597575) (lf 1597575)) (lf 3288702989) (lf 1794255) (lf 2023603)) (node (node (lf 927837191354318991) (lf 136351522422836) (lf 927837191354318991) (lf 927837191354318991)) (lf 8855301943827497320592) (lf 14698602707) (lf 141304224751809)) (node (node (lf 120409073885339) (lf 138555109113976) (lf 120409073885339) (lf 120409073885339)) (lf 12550824091) (lf 1843297) (lf 3244331)) (node (lf 55528894341157) (lf 141300197744829) (lf 68726792429645) (lf 3309933))) (node (node (node (lf 11074183301) (lf 12080930868) (lf 11074183301) (lf 11074183301)) (lf 8707709976289488437388) (lf 14832738501) (lf 16712130775)) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (lf 169328347856932) (lf 9076798001593970114710) (lf 3227907)) (node (lf 6936696433977169445004) (lf 68723570810909) (lf 7315693637) (lf 3211583)) (node (lf 8412526037914533249156) (lf 9445602263833815416992) (lf 9298226494919463764140) (lf 3539321))) (node (node (node (lf 1122313) (lf 1925155) (lf 1122313) (lf 1122313)) (lf 16040452239) (lf 14966972615) (lf 16980598971)) (node (node (lf 2080563219) (lf 126458199326806) (lf 2080563219) (lf 2080563219)) (lf 12416508055) (lf 1810525) (lf 3178765)) (node (lf 122608365592719) (lf 103915996946589) (lf 127008828350631) (lf 3195211)) (node (lf 2751766537) (lf 13758931077) (lf 1974385) (lf 86871082516496))) (node (node (node (lf 86321394720901) (lf 126455112319016) (lf 86321394720901) (lf 86321394720901)) (lf 106114751783057) (lf 132505178595473) (lf 141304224653501)) (node (node (lf 18790662152) (lf 131956697071716) (lf 18790662152) (lf 18790662152)) (lf 106115288703145) (lf 139103053766813) (lf 3244315)) (node (lf 1008911880453079184) (lf 106115691405471) (lf 8121098281) (lf 3490135)) (node (lf 876591) (lf 1630405) (lf 9445818464107209818288) (lf 86871887822876)))) (node (node (node (node (lf 1089541) (lf 105563719991326) (lf 1089541) (lf 1089541)) (lf 7315234853) (lf 1053962173398220994) (lf 1859795)) (node (node (lf 44533509398537) (lf 117660629778496) (lf 44533509398537) (lf 44533509398537)) (lf 11289668610479358230546) (lf 186923151409220) (lf 141303956250849)) (node (lf 981886983818403986) (lf 35738222026805) (lf 193520556802128) (lf 3178801)) (node (lf 99517413531813) (lf 141300197744817) (lf 139104396091621) (lf 3457393))) (node (node (node (lf 1105927) (lf 1597475) (lf 1105927) (lf 1105927)) (lf 7449485359) (lf 15906480269) (lf 2023639)) (node (node (lf 10403111059) (lf 15436636262) (lf 10403111059) (lf 10403111059)) (lf 101716973625493) (lf 2040033) (lf 3318163)) (node (lf 8117414157133615890572) (lf 106115557187765) (lf 125909316706469) (lf 3408193)) (node (lf 96218610196615) (lf 680003) (lf 7584210991) (lf 3391869))) (node (node (node (lf 2751537157) (lf 16107462768) (lf 2751537157) (lf 2751537157)) (lf 35737416622097) (lf 16040714383) (lf 68726792364093)) (node (node (lf 5838659591) (lf 136353804124246) (lf 5838659591) (lf 5838659591)) (lf 855785096216887446) (lf 6241869853) (lf 3211543)) (node (lf 8191210140077751713934) (lf 7084401006900703232156) (lf 1108012517094375590) (lf 3359055)) (node (lf 101716168335525) (lf 1630279) (lf 7584210993) (lf 98965710602256))) (node (node (node (lf 112710479093893) (lf 136350717116456) (lf 112710479093893) (lf 112710479093893)) (lf 97318390276241) (lf 132506252353741) (lf 9445872513900345131196)) (node (node (lf 17044376608787) (lf 15772467302) (lf 17044376608787) (lf 17044376608787)) (lf 1116998273120764072) (lf 139103053652125) (lf 3440925)) (node (lf 417827) (lf 12819325087) (lf 893035) (lf 3375457)) (node (lf 1417379) (lf 1712325) (lf 1007699) (lf 98966515908636))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb9a48cc3e10959 0x1e0a16fc2df0c2e 0x1474173c6eb0f66 0x139448ec0f51237) (w 0xb0c30782cc923f 0x32c0d583570587 0x248615082e28357 0x248e06581a50585)) (q (w 0x12ba492c64d0d19 0x8b409b4927891a 0x17fc24f49298456 0x17fc346492b8cc2) (w 0x1b3c3b784b2925b 0x20a497c0f90dce 0x182434140838876 0x1f2c3b7443b8d0e))) (q (q (w 0x1a1e3e087be8d07 0x147433089318f02 0x24d62cb84e91267 0x24de02d805f0011) (w 0x15162a2860b0a95 0x152e30b86210ab9 0x29a49cc5bb0d15 0x21620f80850112)) (q (w 0x128a044c603095d 0x1f2c3e4493b891a 0x199434687bd127b 0xa9c08f493f8c9a) (w 0x374259411f8552 0x1b3c3e486909283 0x22642cf888c9287 0x18bc48b4945912a)))) (q (q (q (w 0x1a5445049478c56 0x1a8c45749498d2e 0x19f24a5c94911de 0x5ac417494d8c22) (w 0x83a4a7c8ef115e 0x1bf21bec37706fa 0x1f2c3d646fd8f82 0x1cf24a8c6430f92)) (q (w 0x1d924a9c3891286 0x255e3b789558f96 0x23b4416816b1159 0x1c9c3d986fe92b3) (w 0x1cfa158c2b10256 0x1f2c3bf495b8f82 0x14844afc7c912bb 0x12b44ab84a492c3))) (q (q (w 0x1e943024963891a 0x1f2434647a58d9e 0x1c9a4b2c73d0d9e 0xfb402a49678f66) (w 0x1b3c3e4868892d3 0x25b63e0876692d7 0x1ec4321496f8f02 0x25743b749718d8e)) (q (w 0x25ce4a1877e92bb 0xfac31d81c50abd 0x25d644f886b114a 0x1e1a4bbc3eb0abd) (w 0x14843a189798f12 0x25f64ad872492f7 0x25fe3628725056d 0x1da24c0c64d0d11))))) (q (q (q (q (w 0x129c37f89838f66 0x1cac15b44a78256 0x1a224c2c76b0d96 0x1b2c3e849878bfe) (w 0x1b143c085229313 0x25c43c1498b8ece 0x263e4b0868c931b 0x12824c8c64d0d15)) (q (w 0x1cfc1c944a1891a 0x23d410749938d8a 0x26560c1819f034e 0x190a4cbc7cb0e79) (w 0x266e36289998f5e 0x25c43a0499d8ece 0x238a4cfc39112e3 0x1eec37a49a18ace))) (q (q (w 0x1b3c39e83908deb 0x131428f49a38f92 0x1d044b382b8898b 0x269e30b82c6934b) (w 0x1c924d4c27d041d 0x1804344499b9336 0x18ac31388989357 0x26be2cf843a935b)) (q (w 0x19fa35fc6bf0dc5 0x1c02371c60f0c3a 0x263429047018d96 0x1c6c3be875a9363) (w 0x225a4d9c1fb0816 0xb924dac62f0c4e 0xa9416349b78386 0x26ee14583ae9373)))) (q (q (q (w 0xb8a4dec3ed0039 0xd3c34049bf86c6 0x1c724e1c62f1383 0xb8a38ec1fb0d86) (w 0x18bc34049c58552 0x195c10749c786b6 0x5144bd83909393 0x25ee2dd8690828b)) (q (w 0x83a372c6c30dc9 0x1f0439249cb844a 0x218c466801c939b 0x273e2d2843a919b) (w 0x1e2439549d189fe 0x261425249d38ed6 0x2756154801c930b 0x7144ebc63d0ac1))) (q (q (w 0x276e1ad82c693b3 0x1f224eec1bd05bd 0x268c3484997932e 0xe4a4f0c5bb13bf) (w 0x262c25449e392fa 0x9f40cf81f093cb 0x27a63c4876a93cf 0x26f24f5c2fb0c91)) (q (w 0xa2c0f849bd878a 0x60c0c281ec93db 0x27c63d987b093df 0x25b43d749f38e82) (w 0x12344fac643094a 0x27e6328868c93ef 0x185630a862305c9 0x17ca4fdc6010d19)))))) (q (q (q (q (q (w 0x13dc20f49fd8b3e 0x280630184a493ff 0x7ba38dc71b03f5 0x11642ea4a03838e) (w 0xfbc4ea82e4940b 0x19f2503c1c50c7a 0x45426a4a098c1e 0xa042fd41158936)) (q (w 0x208400e4a0b8b4e 0x18fc17248219032 0x283e0c28187141b 0x28460f8822f0be5) (w 0x276e150862f13b5 0x1f0a509c28b03dd 0x1ecc3e14a1592ce 0x9ac4f182b8942f))) (q (q (w 0x13ac33249e38326 0x286e2fa86aa9433 0x199250ec7c30cc9 0x19343314a1f8c9a) (w 0x256e4ad87be9443 0x13442864a23871a 0x115e0ae815908ae 0x12b2512c6590c49)) (q (w 0xad2513c6cf0ede 0x1ecc3b94a298c06 0x12b4516c7cf1457 0x28c61b68390945f) (w 0x1c5c519c7ab0d6d 0x8bc2da4a358012 0x7c251bc5410a8e 0x28e62da8229045e)))) (q (q (q (w 0x28ee1a38359041d 0x102c0048a330eb1 0x24c649886649467 0xb2251ec7ab0eb1) (w 0x289c3b24a3f8542 0x44427b84d4944f 0x290e2d585409483 0x1892522c5ab0a85)) (q (w 0x83a155c2ab0cae 0x27fa1a4c34906ba 0xe422049ff89fe 0x107c107801d0b62) (w 0x4ec088810f0172 0x291e4ff8349027e 0x107c00e86550229 0x27fc523807b00ee))) (q (q (w 0x257c346411582c2 0x263e1b6898e9493 0x31a360c6c30d81 0x8ac10746c3854a) (w 0x248416482c706fe 0x32400e4a4b8542 0x293e1538624949b 0x1ef2528c3cb0a81)) (q (w 0x1e243bb4a538d06 0x26e606489b894ab 0x83a52bc0c913b5 0x32c4ed4a59854e) (w 0x1b3c3bf851c94b7 0x123452ec4ad0ede 0x19343304a5f89ca 0x298e32a862494c3))))) (q (q (q (q (w 0x128a267c50d099e 0x16c41074a6589ce 0x1a0432a8657083e 0x27fe4ff83490876) (w 0x12b2533c3750761 0x288c3324a69891a 0xad44be838c94d7 0x24c6498851c94db)) (q (w 0x29be2fc82290be1 0xe4c538c95b0cc5 0x3744974a738656 0x29d612d8392925f) (w 0x3ec378c6cd0de1 0x29e61fc85f094ef 0xedc1da835106f9 0x35407c4a7b82c6))) (q (q (w 0x29fe236852094fb 0x27aa540c0990155 0x260c3e149eb8c56 0xf2c33084a91507) (w 0x2a162a185470b1e 0x1994543c5ff0945 0x1b1c36587c30ed6 0x22544c7270e56)) (q (w 0x2a12545c6b90d6e 0x1da42514a858c52 0xad43e186030d8e 0x1502546ca890cca) (w 0x164446a4a8f8c52 0x29e432488dd0c52 0x163c256889f05e6 0x1b1c3b787c30cc2)))) (q (q (q (w 0x128c3b287690d9e 0x193427283df0c06 0x151425688d49523 0xadc2c785910316) (w 0x1dbc3e1872b0cc2 0x1dac36786c70d96 0x139425187650ed2 0x2a3c46a47698c9a)) (q (w 0x2352549c58f0b22 0x2a560c58193150a 0x1f0c3638727056e 0x1da42468a930cc2) (w 0x128a3b4c64d09ca 0x2372513c48d144e 0x163c1e58a790ed2 0x1f0c3b586610952))) (q (q (w 0x1c9c39586c70d96 0xfac5488a95056e 0x289c2ab85590c6a 0x1934546832b07be) (w 0x9141d7472789ca 0x180c251476b849a 0x1d9c548c2b714f3 0x9141d94a958e4a)) (q (w 0x118c2f84a97849a 0x1c9c1f588709533 0x71427283df144e 0x17e421a85b68e4f) (w 0x43c0ad4a9b8be6 0x127c29b8660953b 0x1dbc36787650f7a 0x1934444848d095a))))))) (q (q (q (q (q (q (w 0x18ac314888d07d6 0x222254fc4e507be 0x2a861ef83eb14be 0x2a82549ca9311b9) (w 0x1c9c54f864905de 0x1e0428e47278c6a 0x2892550c6c5153f 0xcac5464a25892e)) (q (w 0x2a9638e879c9547 0x1982553c0d501e9 0x29641714aa9885a 0xb12555c1850396) (w 0xc543124aad8542 0x83c55582a7155f 0x1c42558c1cb030a 0x70410747118d9a))) (q (q (w 0x2ad6087813a9567 0x1cb255bc10f041d 0x28d40fd46cd8d9a 0x28d62c786608e5b) (w 0x28fa55cc1ad1559 0xf2c2a34a3f85de 0x2a542548abb8316 0x2a2415a4abd8ece)) (q (w 0x2a8c1958a898c02 0x2afe43588691547 0x128a38bc71703f5 0x180c560c6611506) (w 0x1d642054ac38c02 0x2b1e19f820e958b 0xd161ab8345041d 0x127c564c5ff0cc9)))) (q (q (q (w 0x2b2e36287670f7e 0x293a3cfc7a10f3d 0x29bc122820f0cae 0x3ea566c1850bf2) (w 0x12641554acf80ae 0x1c943e086e895a3 0xada56ac0fb15a7 0x1c943b38ad79402)) (q (w 0x2b256dc6c515b3 0xf2c5474add82c2 0x2b8601b82c695bf 0x1892571c22b058d) (w 0x8da337c2c50cde 0x1d9c2544ae580f2 0xbbc5564ae78d8a 0x2bae177892095d3))) (q (q (w 0x1292576c5ad0a85 0x25b43744aef8796 0x22579c4a515e3 0x23ea57ac6b10d5e) (w 0x2bde31489ad0326 0x2be636287670945 0x139c5134afb8dd2 0x1b3c37380f495fb)) (q (w 0xdc5264aff8ede 0xbbc1a28ae9058e 0xf7c5134a4d8542 0x72c526881509ce) (w 0xf140c280531222 0x3e2580c3eb11c2 0x2c0e3b786cf0dce 0x1c32582c6830e45))))) (q (q (q (q (w 0x76c3768b078f42 0xf7c2564b0981f6 0x16dc21f8ab49617 0x191c53785f1041e) (w 0x14d42b98915090e 0x1abc358874907a6 0x243fa882f02c2 0x36406e831d102a)) (q (w 0x138c012805b00c2 0x3d415c8a6509ae 0x1d9454a8ad901f6 0x1b3c36286e70e46) (w 0x2204585876f0ee2 0x15640c281c50396 0x123446788651222 0x1ddc4c4868895b3))) (q (q (w 0x180425684470eef 0x102c0c982b70a42 0x1ae43a4875907a6 0x2435786b70d62) (w 0x129402d805f01b2 0x1d943bf80fb01ea 0x138c24686e70e46 0x151c47d498989b2)) (q (w 0x29a2585c18b0326 0x262454a4b0d87be 0x1dbc3b886cf0d8a 0x7144408b0b161a) (w 0xf7c580889907ee 0x243c1f588e10aae 0x1472580c8cf10ca 0xd8c3464b0b89ce)))) (q (q (q (w 0x3d406a8b0d85c6 0x1c8c3e782b70c02 0x1dcc36786c70dce 0x2bdc56c84ad0ede) (w 0x183c4d681c51102 0xf7c470848d1602 0x12ca56cc3eb0c6a 0xf7c52f4af781aa)) (q (w 0x1f1c36682b69603 0x19342c886611586 0x64c44f86a111ba 0x222443888d51546) (w 0x18ac27281c51602 0x2bc407a4b0f8c52 0x5fc15b4b118946 0x2b0c3b44b1382f6))) (q (q (w 0x71443883f71526 0x1a8446e855707be 0x2c042728aa3113e 0x2a023b4c3eb0e4e) (w 0x2a061bd83a1073e 0x2a0444f83310719 0x18457587e506c6 0x1cfc07a80fb01aa)) (q (w 0x1a8444f4a818dd2 0x19843328a930662 0x1d9c3df84a30bfe 0xfa41fb8a810d8a) (w 0x21c440283f907fa 0xf140e281cb149a 0x155c02981850c6a 0x222446d8b0f09ca)))))) (q (q (q (q (q (w 0x2b643938b010ed2 0x72c526472787d6 0x1efc50f4767830a 0x151c45147698d8a) (w 0x24ba526c18b0326 0x1cdc35b8373126e 0x1d5c3ac87bb0d72 0x1a342de85bf0816)) (q (w 0x180414e829b0d12 0x12941e58a4d056e 0x136440087671106 0x14c1e284e709c6) (w 0x229c44d88390aae 0x1b3c3b287231152 0x1dcc36387cf0ede 0x21ac1ef848d095a))) (q (q (w 0x1b3c3bf851d038a 0x22ac24684ad0ede 0xfac31383df113e 0x1d5e39386930d2e) (w 0x2af454a819311a9 0x7144388aa1125f 0xf7c51386270aae 0x26242b98906949b)) (q (w 0x1abc358874907a6 0x37c3918b130012 0x138c1dd80f501b2 0x129437380fb004a) (w 0x102a4c4c48d0eca 0x18c2368467120e 0x1ae436887591312 0x2435786b70d62)))) (q (q (q (w 0x36406f80250776 0x3ec58984a50a42 0x1c8c3b2877f01ea 0x12b43b786cf0dce) (w 0x138c34983df091a 0x12924c4ca4d09b2 0x1b7c1e980e10166 0x1c5435886b50e92)) (q (w 0xdb419381fb0e26 0xe441c9836706d6 0x1cf43b280f50ae6 0x17c02d826b0dce) (w 0x11f4088841e9503 0xd240b08a470276 0x2a4e3d986ea948f 0x2af607a8aa18e82))) (q (q (w 0xdb406b8ac38722 0x7403b8a471046 0x38256cc8db015e 0x1b1c37580f5028a) (w 0x119422785210f06 0x1b7c3ac840b0b7a 0x1acc35b86b50d72 0x1b3c3af8ad9126e)) (q (w 0x16c03087e51502 0x22c442288d9078a 0xc6a0a2c3df04d6 0x83c088844f854e) (w 0x2914576866b083e 0x62c46a88230a86 0x76c2b9836306da 0x1b243a0870d0722))))) (q (q (q (q (w 0x3ec37586ed0d8e 0xd2413583e9028a 0x20140e281cb10e2 0x13644c488db11ba) (w 0x293426b84e709c6 0x14c0dd8185078a 0x51634986270aae 0x45403b89d5099d)) (q (w 0x20743ff87df148e 0x139c231846d07d2 0x1474290836d09ae 0x1cf43bf826b0722) (w 0x7140e586cf10d2 0x225424684ad0ede 0xf7c1e288891126 0x155c02981850a2e))) (q (q (w 0x295c52d801c822b 0xd8c5538aea899f 0x1b3c373873d0722 0x204413584ad0ede) (w 0x71417784cf0ffa 0x61431a83df078a 0x15c53e44cf80a6 0x51426781148d6b)) (q (w 0x1c9c31386930eae 0x133e246863507d6 0x123426784e714b9 0x2be439f44cf87be) (w 0x21c41b1826b0722 0x51408a81c515d6 0x237431a86270eae 0x1c9c34983eb099e)))) (q (q (q (w 0x110420f46c989ce 0x8b41fc83f707d2 0x19bc32a866b0cda 0xa841778ab10c4a) (w 0x155c1e286c90916 0x189c3ab8145022a 0xfac26788db0c6a 0x2472336c7270d26)) (q (w 0x19b6273866d01aa 0x236c33687671009 0x1d5c0a28115099e 0x14c31a83c50d26) (w 0x5161f587270c4e 0x24ba267ca6911b9 0x201427383291326 0x236c43889ff04d6))) (q (q (w 0xf14267811514d2 0x4562ab818507be 0x64c27386c51529 0x222446a88050e7e) (w 0xc74534839310e2 0x107c30d84cb0d02 0x16942cf89ff159a 0x17e42f8825b0b0e)) (q (w 0x7140e582ef022a 0x15640c283df078a 0xfa41fc86490aae 0x18d43938627028a) (w 0x297208ac76f07d6 0x236c33e848d09ae 0xada265c5870b1a 0x102c0c984471356)))))))) (q (q (q (q (q (q (q (w 0x1f3c3a4875907a6 0x1adc36386b10d72 0x148427184d90d5e 0x17c49b84a50ee6) (w 0x12345348a5d01b2 0x1fe4401880d0ffa 0x3ec58588050ffe 0xbbc26589ff01ea)) (q (w 0xf7c1e281c50396 0x5141f48649030a 0xfac31a87270c4e 0x1dfc3b287230dce) (w 0x227a08ac1150d9e 0x299440044cb85e6 0x61445481cb13fe 0x1b3c3b282f30c4e))) (q (q (w 0x132c2468a690ede 0x18d43138649078a 0x5141f4811507be 0x2a9208ac3eb0e4e) (w 0x1a3412185c706ce 0x2b4c15b41458d12 0x15c07c44cf81f6 0x1b2c3c3851c8aaf)) (q (w 0x19be31485428cdb 0x1efc15a86010cc9 0xe32357c6c50e4a 0x1ee437946b18e7e) (w 0x12cc4ae85208d6f 0x1b1614380a88d73 0x17e2363c1c510d5 0xcdc49846c98d26)))) (q (q (q (w 0xc6418b86248d97 0x165419a8662862f 0x1b3e12780948633 0x12b236fc2690725) (w 0xd2c56346f38bfe 0x1c9611583608e1b 0x1272393c5d70d55 0xbbc32447578186)) (q (w 0x10e42a147598c56 0x2af41c9475f8a8e 0x38c08c815e8ecf 0xdb4346476f86fe) (w 0xcdc2788a8c8ee7 0x1efe54186648f0f 0x1892401c24f0131 0x10742c588c50eae))) (q (q (w 0x5407847578b1a 0x13c449d480d8032 0x24be05b80cc923b 0x19fc30e82250589) (w 0x1ecc50e49378452 0x13c43df84a29313 0x2aa4c9c64d0f7f 0x16ec34449ab8116)) (q (w 0x27fe27884a293ab 0x40e08081031365 0x28760fe82010705 0x291631a85310abd) (w 0x291e006800b01e1 0x2ba2526c30d06c1 0x233252ec2a115c2 0x255c2514a8181ce))))) (q (q (q (q (w 0x3744174a95924e 0xd041a8820e954b 0xa8c0da82c48683 0x14c1724aa78402) (w 0xdc4664ab180a2 0xa841638aad016e 0x2b1e22c85d2957b 0x2b362e085c31365)) (q (w 0xd0256cc5310ab9 0x2b861da83b706f2 0x9e4107834114cd 0x199a533cae1050a) (w 0x25543e44a839506 0xedc142837c8f93 0x1e843c749558762 0xcdc278893e8f1f))) (q (q (w 0x24fe2c886628f43 0x16e4580c3df0ac5 0xb1c1868724961f 0x35417147258592) (w 0x83a58bc363162b 0xedc1ba8379050a 0xf7c2af4b198762 0x2c760e582e09637)) (q (w 0x19943d8ca170f61 0x2c7e34187ac942f 0x1a7434084fd0199 0x83a590c00b0026) (w 0x43c18d4b2386ea 0x2c9e5168926964b 0x2ca6015802d0585 0x19fa595c5b90ab5)))) (q (q (q (w 0x91c4e54b2d8b3e 0xb1c16682a31397 0xbc2a342cd876e 0x182c31082c4965f) (w 0x182c31082c89663 0x2cd624185f89667 0x157a360c6c10011 0x2ce62988b378c76)) (q (w 0x23da59dc2790e19 0xb9259ec5770aea 0xde43864b3f839e 0x5725a0c3b7076a) (w 0x21c0554b438116 0x2d1e1868382968b 0x2d2631881b10591 0xb925a5c25105c1))) (q (q (w 0x2d361508921049a 0x83a4a9c5bb12a5 0x2d3e3088657169a 0x24825a8c63d1639) (w 0x2d345a34b538c7a 0x2b8c1644b479242 0x254e1b6895295c7 0xb823a2c7470e89)) (q (w 0x91416f4b5586c6 0x1dcc51684ae96af 0xa4a5adc64d16b3 0x292c5a34b5d844a) (w 0x2d1e15082c7169a 0x1baa5afc08d08c1 0x2f431246eb9312 0x2d8624689929313)))))) (q (q (q (q (q (w 0x2d8e0b5837d0769 0x2d96009800b0199 0x15025b3c04f05c1 0x83a5b4c5a107aa) (w 0x2caa5b5c3530686 0x2db63448b2b87be 0x156a5b7c56d1205 0x2d5c1da4b718a62)) (q (w 0x123454a4b5786f2 0x1c163a38704952b 0x267a3b9c64d0ee5 0x28f43a54b7386da) (w 0x268a3a5c3d30816 0x2c624d1c77306da 0xeda51ecb411676 0x152259dc34b050a))) (q (q (w 0x2dd633e8b418c32 0xb3430e85870cfd 0xb361a783b1058e 0x2dde40889ff1229) (w 0x2de6019822d0369 0x200a01ac0350105 0x1343674083809a 0x200e0c18b788d9f)) (q (w 0x175232dc58d0cb5 0x16242e845d58b12 0x14ce1e485328ba3 0xf7224ec3c70939) (w 0x6140e843dd8786 0x174e2c485d283a3 0x16d22d9c5870b65 0x161c2db45b58b0e)))) (q (q (q (w 0x6d60c181b48b6f 0x6da0d9c1830365 0x60c0dc41b78306 0x28162c48a048373) (w 0x2baa574c62b15d1 0x18ac51f4aeb8c72 0x1d6631c8758947f 0x2b1a4e5c1831395)) (q (w 0x15fc2ce4ac78b12 0x166e2bf859a8b3b 0xf4a14fc17f053d 0xef41f243d38776) (w 0x171e2c085c687cb 0x66a297c5830a5d 0x5ec0ce419b82f6 0x280e0338a02833b))) (q (q (w 0x2bb24f3c2f713cd 0xbbc52e4aed8c5a 0x2dd63168b7494bb 0x284249bc359126d) (w 0x18f45554a118502 0x28e62c38a389557 0x281a553c20b154d 0x13ac3654a07878a)) (q (w 0x2b362c08acc8d97 0x212525cb4d1495 0x1af40044085802e 0x1ace35980088d7b) (w 0x2d2004c6bb0011 0x1c4c0fd40b58dba 0x1b7638a81fa8d77 0xa7a0fdc71903f5))))) (q (q (q (q (w 0x1d54205429f8e42 0x1c563ad840a8e27 0x131a205c75d0815 0x1e3429744c78ef6) (w 0x1c663d386048a5f 0x131a302c7a90c09 0x1f0438c44c78f96 0x18163d986048e33)) (q (w 0x1c0a377c7890ddd 0x1d1c05a47038e8e 0x1c863dc8734816b 0x1c4a35dc7b90d75) (w 0x1eec35947138f72 0x1b763dd86dc8d67 0x1d42384c7ab0e11 0x1eac3c847358f56))) (q (q (w 0x14be3d5852e8e8f 0x7ea004c79b0011 0x1df436941fb8f36 0x1b6e3be86da8da7) (w 0x1d3237cc77d0df1 0x1df43b1474d8efa 0x1af63be86bc8ea3 0x1bea38ac77d0e29)) (q (w 0x1cec36a46fb8e76 0x1cce39d87328dab 0x7239dc8c50039 0xf1c00e4415882a) (w 0xf0e1e1801c878f 0x723aac83f0039 0xee400e475b9186 0xf161e2801c8773)))) (q (q (q (w 0x721e4c3c90039 0x106c00e440f881e 0x1d76437801c8837 0x723b1c8bb0039) (w 0x234400e477b913a 0x1e26464801c8efb 0x723c6c8b30039 0x22dc00e4791917e)) (q (w 0x1e9e443801c8f37 0x107a00ec7e30039 0x210c20f401b8036 0x46008841e8f53) (w 0x1ea200bc017083d 0x216c39d441f90b6 0x14ce0c485328e77 0x1d6a3aac1790ea9))) (q (q (w 0x21041dc475b90b2 0xf260c483c88773 0x14ba3d4c62b14b9 0x20cc3ae452f8302) (w 0x1d8e42787628ebb 0x1df23bdc83b0ef5 0x217c3c4477d90ce 0x1e36423878c8f13)) (q (w 0x1e6a3c8c8530f21 0x20dc3d3479b9096 0x763ed801c8f4f 0xb7a3d5c62f126d) (w 0x2c04247b39556 0xa7414d872c810b 0xae415a81910f73 0x5c00d88cc8f77))))))) (q (q (q (q (q (q (w 0x157a3e0c90d0022 0x1f6e0e287cb8c7a 0x17ec32b828106bd 0x18b42cf843b0cfa) (w 0x168423f85f08fc7 0x7b411281b8907f 0xb22420c1c71406 0xe32421c1a7054a)) (q (w 0x216e1b6864313e6 0xa84437c1a50591 0x15c444648878c5e 0x15c448a489d912a) (w 0x15c448048b391f6 0x70c1e348b78ace 0x1c425346158c2a 0x7142ae407187a2))) (q (q (w 0x9dc1418b229177 0xed245fc3b70762 0x2dac13b88c386f2 0x135c28f48c5917e) (w 0x232601b82c48a3f 0x83c468caa70546 0xedc1d887ab048e 0x123c51942cd859a)) (q (w 0x2bc425447ab8922 0x16ca4f9c0fb126f 0x1a04162843d045e 0x297630886170cfe) (w 0x27344b68a010569 0x1a0411489c8954f 0x2a245464aab8876 0xd3c31782cc9513)))) (q (q (q (w 0xdc11781b4859b 0x1a0430e82c5058e 0x23441634a8d8876 0x9dc10748d18546) (w 0xd8c1d64b238506 0x1194234840a96f3 0x2df6135839296f7 0x43415286550635)) (q (w 0x22c46687c1041e 0x1ec03c8087011a 0x218c05680ab00ee 0x125c5204b7f921a) (w 0x1f02520c6550a12 0x15c5bf847308fa 0x2e0637887a296ff 0xa9424c80e5018d))) (q (q (w 0x1fca5c1c0c9021a 0x2e16431890d1646 0x2607080090dc1 0x27e4370c95f0a39) (w 0xdec1714b8789b2 0xa8417580ed1713 0x2e364168b8b8c7e 0x2e3e2bb857311f1)) (q (w 0x14725c8c4d9093d 0x35c07a4b9389b2 0x2e5e1758aac972b 0x25b449e892d0945) (w 0x2e6628e87810efe 0x1cc25cdc6570d01 0x20025cec33d03f6 0x1f025cfc7e102c2))))) (q (q (q (q (w 0x1dea5d0c50b0a12 0x2e8e00880170036 0x2a25d2c0770159 0x1ac056415582aa) (w 0x1945a24ba780ee 0x4423980ac968b 0xb8a5d4c07700d6 0x11a42914bab85d6)) (q (w 0x2ebe1b7868c975b 0x2ec602d80db01f1 0x1f5e0b681630fad 0x24fa5d9c4e50a45) (w 0x1cbc19c4bb58c9a 0x193e32786648673 0x1cbe5d38b451199 0x29825a2c68714c1))) (q (q (w 0x3ac4664bb78b22 0x3bc54040e581ca 0x8ec11f868a81d7 0x8ec11f86909503) (w 0x2ee615082ca847f 0x1d8623787130ec1 0x2eee15082eb058d 0x6142c482511475)) (q (w 0x3bc073877c977b 0x2f0610a8668977f 0x3ea5e1c3230c9d 0xd3440a4bc580be) (w 0xd3c5dd4bc7869e 0xfac59b4bc98c5e 0x2f2e0848148966f 0xbac317834f1559)))) (q (q (q (w 0x4ac2148074979b 0x2f462d3837c979f 0xb2c5e9c61d0d01 0x1a225eac62f069e) (w 0x1a325ebc5850b02 0x156a5ecc3670ca6 0xc1c0a44bdb87d6 0x2a2c38b8365071a)) (q (w 0x111c3444bdd9762 0xd9c1c64bdf8a42 0x2eae1508baa97c3 0xf0a5f1c4490a41) (w 0xd941c64be58076 0x8f45e54be78646 0x2fa60e582e89797 0x1d8a5f5c0b30945))) (q (q (w 0x2fb6008801b002e 0xe425e0c2191781 0x1bbc07a4bef86d6 0x2fce31f8baa97e3) (w 0x4fc00681630241 0x195440181b5027a 0x271c5ea85a70cae 0x2f92090c69b0876)) (q (w 0x3b41744bd58306 0x2e8e4548ba297cb 0x1a2a5fac3690721 0xfc42304bf78ca6) (w 0x142c04684770b92 0x2fee00d83c497f3 0x1cb22e3c79d0b8d 0x2f9c5e28bb1172a)))))) (q (q (q (q (q (w 0x98c12e87450de2 0x1e743c5851c8f3b 0x29dc3db479d89ca 0x2ffe0ec8bfd8c86) (w 0x2e541b4832f0e59 0xe4c5f38bc51762 0x1e2c3a286f10722 0x26ca396c4e50a3a)) (q (w 0x2f7c3308523084e 0x2e4c32684e5065e 0x300e32b8b249803 0x20245ce8211041e) (w 0x213447988f5109e 0x22602c8fb063a 0x3ec07a805b17d6 0x72c6008c0509ce))) (q (q (w 0x2f1415080ed05d2 0x1a1c49e89790726 0xdac3a286f112da 0x1eb43da836306ce) (w 0x267c41387b70f5e 0xab45ff8b730c86 0x18ec45c884d11e6 0x15d4451856f11e2)) (q (w 0x300633687b497ff 0x301e26b8c058c86 0x1d8c2af81cd041d 0x32430c86570b4e) (w 0x4844e3843b0196 0x23ec5e388090d36 0x23d442784e509ce 0xfac31d81d3180a)))) (q (q (q (w 0xecc5e885fa8243 0x2ffc6038120839b 0x15d42b788f1167a 0x271e1918be08243) (w 0x2f1e12e82630e35 0x2f462e581cb0ab9 0x6c00880170f19 0xde41d74be191b6)) (q (w 0xdec1d74bff85d6 0x15d446a4c0985d6 0x1cba090c1211817 0x303e5c18c0d82c2) (w 0x256c5f34c11905a 0xa1c55b4c139786 0x218c0b0872f02b6 0x256c4e34ab7921a))) (q (q (w 0xc7450f4bc39786 0x17ec24387f2982b 0x4fa60bc25b04d2 0x5842038ba1086e) (w 0x1fcc2438077156e 0x233402b80610196 0x6ec0e581cf03b6 0x20b40768b8305d2)) (q (w 0x305c1c8836306da 0xcc42c785391026 0x287c3548661063a 0x1d1438886870c9a) (w 0xa8428e878b0f02 0x18ec456865d0a2e 0x13942b4890307d6 0x163c54c453991f2))))) (q (q (q (q (w 0x14e446f4a998b72 0x14e60908b8f1226 0xe3260bc7450719 0x2f644d9496592ca) (w 0x2a4c3a0838c9833 0x2adc1bf820e9837 0x584397828704f6 0x1cbe4868863090e)) (q (w 0x1cba55bca9301f5 0x3ea397c0ed1706 0x2fdc5ce4c1d9542 0x2e545ee838d089a) (w 0x1c14378874506da 0x9743bf893d0f16 0xab412d8c1104c6 0x204c465890b10c2))) (q (q (w 0x27264e4868497ef 0x2dfc2d28c1f84f6 0x29040b082111742 0xdac4168b9d0e5e) (w 0xe4c1b1836d06ce 0x1e2c3a28bf70722 0x242c4308863055a 0x121c02f8947121a)) (q (w 0x204c1ad80610fe6 0x1c145ee4c21922e 0x194c34787d30e8a 0x17c5ca8a8b0e2e) (w 0xdb4131825d00b6 0x1a3c4a186e68d1f 0x218412d8c1106da 0x1843f988cb1216)))) (q (q (q (w 0x16941438c1e8d1f 0x29040b08ba116fe 0xd8c1b6882d0e5e 0x1843f9890d10c6) (w 0x1a3c4ef472f86b6 0x308429084470892 0x1cbc03087f3090e 0x251c26b84e71026)) (q (w 0x98c60c468f922e 0x1d1449e839104ba 0x1d84290878b0efe 0x139c409872f0d1e) (w 0x218426b84d909c6 0x245c48988cb1216 0x22347c061128e 0x128c07a836d0922))) (q (q (w 0x25b43c586f11732 0x1f02397c51d0f02 0x1cba4a1c4ff09ee 0x218402f805b0d1e) (w 0x2e3c45685391196 0x2f12347c12111be 0x1e2c5fb8b7f8de2 0x2f725fbc2690fe6)) (q (w 0x1bc43828bc5172a 0xdb434887d30e8a 0x111c2248c0f105a 0x1fcc2438bf70a42) (w 0x96c134825d04c6 0x204c465890b10c2 0x6ec0c781da8893 0xdac06a82e9173a))))))))) (q (q (q (q (q (q (q (q (w 0xe4c07c836306ce 0x1d1437887110722 0x2fde32b868497bb 0x9ec55585ef1391) (w 0xdb44168c0f050e 0x111c23389df0fe6 0x2f743c5852108c6 0x139c409835b0892)) (q (w 0x218443182ad09ae 0x251c48b890d1216 0x1e2a224c2a10c7e 0x11242f7c51d14ee) (w 0x1d844b08c188893 0x2726134825d04c6 0x1c740dd818f1611 0xd8c1b3836b05d2))) (q (q (w 0x3b4416418f8816 0xe441b6818f14ef 0x138c4e48ab70e82 0x232c485886109b2) (w 0x11242f782a10c7e 0x244c29c88f90d1e 0x48445688df171e 0xa3c0b383b2831f)) (q (w 0x121c0b381cc8893 0xb0a0e6c69b051e 0xf7438680390076 0x17ec2fc84390b96) (w 0xdbc1b8871a8a73 0x198434686bd0b32 0x1bc4343893d172a 0x14743c587810efe)))) (q (q (q (w 0x1a6c48b864d09ca 0x2e34465890b10c2 0xfac20385390bdf 0xa3c24385691206) (w 0x17c02d80610fe6 0x23e4486886300ae 0x17ba29cc2eb1226 0x1e2c3788bb1178a)) (q (w 0x1a6c48b84e50a3a 0x122c24f468f971a 0x198406a8537096e 0x1bc44b6868701f2) (w 0x139428e878b0f02 0x118c28f49c98c9a 0x2a4c2fd843b0f06 0x6d407d82850b4e))) (q (q (w 0xd3c5e48bcd006e 0xfac34789c9122e 0x18fc29c85691206 0x147e48988f903a6) (w 0x245a29cc5b90d11 0x139428e49c989ca 0x156c128820e956f 0x169c30c86570abe)) (q (w 0x1f025eec43b0d02 0x147c46f4c0f8b92 0x147e0c78b8f0242 0x2e6418e8363075d) (w 0x262608c64d1262 0x29c066845d0026 0x2f345ff8803006e 0x304448b834f1792))))) (q (q (q (q (w 0x28f40b6881309ce 0xa3c175890d10c6 0x1843f984870bde 0x74c02b805f00b6) (w 0x24b204ccb8b11f2 0x14dc5d5849f06c6 0x24f407c866101aa 0x1dfc378896d0d0e)) (q (w 0x139455b878b0f02 0x14422f7c63f0c9a 0x13240998501081a 0x251c1a78bc917ba) (w 0x28f41f585ef122e 0x2642b4868f1206 0x145c31f82eb1716 0x26647c890d10c6))) (q (q (w 0x17be238847b0f81 0x147a347c5691205 0x2e3c489818f0132 0x1cb204cc12111be) (w 0x288c50f41218f3a 0x147e32b867e831f 0x6d2370c6e11249 0xbbc3158aad0f52)) (q (w 0x1e762e585608e5b 0xe4225ac637096a 0x169c33f4a23983a 0x2a2a5ffc20f1476) (w 0x2ec65d88b95178a 0x2f52608c64d1261 0xcc45354c1f802e 0x139c5cc4a6b89d6)))) (q (q (q (w 0x2e462478b909843 0x308e284850b1745 0x148a612c4e51731 0x13ac28e446b88d6) (w 0xa1413c820e984f 0x61c0c182c49853 0x3ec17385209857 0x12dc30f855e985b)) (q (w 0x30c617c8648985f 0x2fee1f383ed17f5 0x242400d80170f11 0x30d62b489009867) (w 0x107a4adc95b0725 0xf241e2818714c6 0x20242b98810986f 0x14ce2c585329873))) (q (q (w 0x277a61dc5731869 0x25bc2514c3d86da 0x33261fc51d12df 0x18ac51f8aad06b6) (w 0x232646482c69883 0x262621c22f0d09 0x257c3444c45897a 0x311e2dd895f8a3a)) (q (w 0x312613d808b0151 0x29f258ec3811639 0xd8c3e38aeb0de2 0xcc42758a6b143e) (w 0xc743b34a6b8c9a 0x16c272872e94fb 0x227c458884500be 0x3e2625cc4511c2)))))) (q (q (q (q (q (w 0xb1c06a831d0dd6 0x1cba375c2a11496 0x27cc3c683d1007e 0x208c37580cb0192) (w 0x211c46d84e50242 0x193446c88b1108a 0x23846258a6b100a 0x18e444f88d50c56)) (q (w 0xfe04c8c4505de 0x1a4c090c57311b9 0xfc04c88d50eb2 0x15a446b403f988a) (w 0x235431586490c6a 0x26401f82f9188a 0xfe04c803f0d42 0x48204cc4530ba5))) (q (q (w 0xfe62288d5007e 0x1e5a090c25f17e9 0x1bae2cd83d30e9a 0x25b42cb83cd1255) (w 0x1dc3bd45978d0e 0x1cbe05580ad010e 0xa605580290151 0xb82495c2650725)) (q (w 0x6940f84a6b837a 0x311628b86a897eb 0x1272625c32b0cc5 0x167c33e4c4d8186) (w 0x2dac61488c2989f 0x2cfa58ccb190686 0x16842fd4b3f8c7a 0x314e34184ae98a3)))) (q (q (q (w 0x21f262ac51d0efe 0x1b2a62bc8750ae2 0x15640e846cb8c9a 0x2c6262cc05304a2) (w 0xd8c5cc4b198d36 0x31761b6897a98b7 0xf4a62fcb330a8d 0x6d2630caf50e92)) (q (w 0x26ca631c2c915c6 0x1a3422585bf0ca6 0x1a0c49e84ad0d22 0x168c0d6854298cb) (w 0x31a631a864898cf 0x1572635c683124d 0x150a08ac55b022a 0x14c45474c6d8a62))) (q (q (w 0x2d2e12a8b4a98df 0x2baa638c0c90eb9 0x2d9e150863916ce 0x314a639c6930c91) (w 0x14844c7877f0bfe 0x314e02781d0931f 0xb8405b804f0eb9 0x292428e4c7585c6)) (q (w 0x18d429881149493 0x31e62de868898ef 0x18a42cf894d18e5 0x59c59183ac929b) (w 0x31f624185fa98f7 0x2312092c125028d 0xd5c55c48c582e6 0x2d260658b489573))))) (q (q (q (q (w 0xe4a638c0cb18e1 0x1a2a5e0c32f1782 0x190a63fc64d12a2 0xefc4fa4b1f963e) (w 0x2fc43954c818776 0x320e326871897e3 0x24de273893701e9 0x12a2642c6f101e9)) (q (w 0x16e463b4c8789ce 0x270634b89c09913 0x572645c9d30569 0x12e44584c8d84ae) (w 0x63e278818e991f 0xfa42ad4c918662 0x2f6e31d8bda9927 0x1da43d74c958a62))) (q (q (w 0x325e32687a48ed3 0x190a421c6311085 0x2c7c2584c998f6a 0x327611781b29937) (w 0x22e23b4c7690c85 0x5b40554c9f8ace 0x328e3418a689943 0x18443244ca58eca)) (q (w 0x1e9439182b4994f 0x32ae0b8852a9953 0x150a656c45b0ba5 0xefc2524caf8b3e) (w 0x12fc45a4cb18776 0x32d615e85429967 0x32de1df83bd0959 0x313a64fcc9f1179)))) (q (q (q (w 0x1bbc64c4c4f8c5a 0xe4a65cc0f91933 0x167c28f497192e2 0x32ee11a85b48a3f) (w 0x2cb265ec5310a8d 0x273415a4b2d8c5a 0x18ec1f58560997f 0x1e1e32687868ac3)) (q (w 0x178a660c64d1581 0x25843484cc38f3e 0x120403d80ac998b 0x30c63158c30998f) (w 0x33262e684710bf1 0x332e2fd84530be5 0x1512666c5310a81 0x17342f94ccf8316))) (q (q (w 0x334e0e381ec99a3 0xba266ac62918e5 0x32742a04cd786c6 0x3276306861f0a8e) (w 0x278266cc1c503d9 0x6a42a349e184d6 0x1a644d74cdb8a62 0x337e31f82e899bb)) (q (w 0xb92639c62718e5 0xa6415a4ce1838a 0x339626b868499c7 0x339e15086310591) (w 0x1552674c22d0365 0xbb416345558376 0xbb40d38ce699d7 0x33be03681ec99db))))))) (q (q (q (q (q (q (w 0xd84303830d05c1 0xb2411383450e1a 0x174a678c2a10586 0xa8c1624cf38496) (w 0x9c44d44cf5834e 0x33de31e82e09353 0x293a64dc48d1935 0x19344994a4f8c7a)) (q (w 0xec0d94cf989ca 0x150c547822b0077 0x167c4d7867d0c32 0xd6c4004cfb8d26) (w 0x33fe29887da99fb 0x257a5afc47316bd 0x2fda680c4e50c9a 0x2b2a5fbc20f0692))) (q (q (w 0x446194acb89ca 0x1ee415a4c339212 0x193419b8a188f73 0x18641aa867e9433) (w 0x87c3344d038c16 0x1a1c4e683350566 0x341622283e48cd3 0x2c7c25789511259)) (q (w 0x33b44264d0786da 0x34262b785671062 0x2a5257fcaff124d 0x12f44224d0b89ae) (w 0x18143e7868c9a1b 0x310411786850c96 0x219452d8a5706b6 0x308426b84e50ff2)))) (q (q (q (w 0xd8c1bf820f1732 0x3745758b4d102e 0x5fc2468aff01aa 0x18ac0c0885702f2) (w 0x181668682ef0c72 0x310627583311261 0x181625f86051091 0x29aa60dcc1b01e9)) (q (w 0x9a45114a6b86f2 0x4c40534a2380c2 0x3bc4db41318156 0x343e0e18754936f) (w 0x69c688c5671099 0x2aba68ac1ed1a27 0x67c0d3820f0a66 0xb0642b81790582))) (q (q (w 0xb143178c9110c9 0xa841ba830d1072 0x3442557c36305da 0x345e30288610c62) (w 0x7c468cc05717f9 0x83c68b82c5044e 0x3243fc82c1155e 0x2d3442b8179017a)) (q (w 0xb940e288511242 0x181443082ed0542 0x89c68b88c88583 0x1fe40f88aaf041e) (w 0x1d540d280cb0056 0x70c0e288510582 0x5e41728b4d1242 0xb0617682a110ae))))) (q (q (q (q (w 0x2abe0d2802b03d9 0x35464ccc9901e9 0x181443082c11a2f 0x1d540238d148583) (w 0xbb405b82dd155e 0x2184160863d10a2 0x344c43042dd8c0a 0xb0431e88510c0a)) (q (w 0x1c341bc89dc9a2b 0x215c0bc8d15058a 0xb0430382ed0542 0x15c0f842dd85ba) (w 0xe4c07d825b1a2b 0x190c3db87450de2 0x181443082dd1072 0xb0430382c5063a))) (q (q (w 0x341a16ec2ed0542 0x344c16e4d0781ba 0x2184160863d10a2 0x123464142c18c0a) (w 0x6040bf862f10ca 0x1fe42788a1e85bb 0x5e451d834510ca 0x344e18e868710ae)) (q (w 0xb7c07180e90ea9 0x69468981bd0702 0x1ebc16e82c70592 0xb0417682a10c86) (w 0x205a16ec60510c2 0x181443082dd1a0e 0x1d540d281e885bb 0x2d3417080e7048e)))) (q (q (q (w 0x18fc17689b7037a 0x33c40f44d138542 0x39c3aa81a5110e 0xb0442b817905ca) (w 0xa8431f82ed136e 0x342442847559a26 0xb744228755038a 0xb76160860510c2)) (q (w 0x248417080bf1a1d 0x67c10783750636 0xb0c3038609034a 0x215c0bc870d058e) (w 0x20e416082ed0542 0x3444428475585ba 0x1d541bc81bd19ee 0xb0467682dd1072))) (q (q (w 0x181443082a105da 0xb7624185f48583 0x20c23aac1cb15b1 0x181443082c10ade) (w 0x21342e5875495b3 0x18f42bb857510ba 0x18144308ad910a2 0x2ce256cc2c11062)) (q (w 0x15d44268b3987d6 0x1264531801a99e3 0x150c2a08bd507aa 0x26044324d098b3e) (w 0x156c2dc85c91a12 0x215c67883eb039e 0x15d442685310c7a 0x15dc42e856f10a2)))))) (q (q (q (q (q (w 0x34262dc898099e3 0x5fc325848d0e31 0x122c6414d0f8302 0x6040bf8d0f0c4a) (w 0x15bc42885310c7a 0x21343188cf1108a 0x218416088310aea 0x127a641c2a10c0a)) (q (w 0x83c32b848d19ca 0x150c2a081ad0796 0x320c4328a3b0b3e 0x25b449e8cf1108a) (w 0x5e432187af0f5a 0x18c456c82a110ae 0x21442ba884d0a62 0x20c42bb885d0ade))) (q (q (w 0xb0630288610582 0x3ea302c987095d 0x6b4576484580c2 0x2b6605c831a930f) (w 0x2b1a641c19f03d1 0x19344ea4ce58496 0x343e272893a99e3 0x2ada0e0c1c10f39)) (q (w 0x25ac3d6479d931a 0x344e3268d118c86 0x33d268dc55b0b72 0x347617b8631067e) (w 0x3ea68fc1a103e1 0x34861c981d983b2 0x1922691c2a705c1 0x1c8c5894d258c52)))) (q (q (q (w 0x5fc64b82c1106a 0x2c4a64bc48d0302 0x266e16088351336 0x349e21f82350b65) (w 0x21825d6c4e31759 0xbcc32448619336 0x189c694c6391337 0x34ae64b886510c2)) (q (w 0x34b631c82f50c91 0x217424381611355 0x96c13588170fb2 0xd2406e805700c2) (w 0x1fe407a80fb0726 0x5e425f884914ca 0x27a4377848d10ae 0x2c4c4e6873f0e56))) (q (q (w 0x1a0418e82c1106a 0x27a432584a309ae 0x2c4c391872b0f4a 0x20c4246818102fe) (w 0x325c43286271a5a 0x20d4695883910c2 0x2c4c41a41798582 0x2bbc20347d98582)) (q (w 0x31dc52281cb0132 0x15b4426805710a2 0x29a42b981db07be 0x1cac3418b0713d2) (w 0x9ac3ec87230e52 0x2174246817b02fa 0x18c36a8b7a82fb 0x194407d8a7f0a42))))) (q (q (q (q (w 0x1cac3d286ef12f2 0x140bf82b70e46 0x20f40c0817b000e 0xb0441a848d10aa) (w 0x1a5c41c817d10ba 0x219434986951092 0x164308179192e 0x1bca003c36d0719)) (q (w 0x1d520bccbdf088a 0xa9c592417b8c7a 0x12cc587860482fb 0xb7c17080d50c42) (w 0x14686417f8c7a 0x6062728a88800b 0x1752160c32b1441 0x1b562f985fb08a6))) (q (q (w 0x1bce2d2847f0bf5 0x2742002c00510c1 0xf04297472986aa 0x10fe21f8cba8783) (w 0x1ca2297c2ef16cd 0xbb444347298d36 0x45631a81148eab 0x2ae23ecc63d1639)) (q (w 0x18b428f47f98c62 0x205e349894c8a3f 0x26da418c62b1381 0x18c467a48358c7e) (w 0x165e27685969073 0x210241ec2eb1479 0x181c52e48418016 0x21363178a8c9093)))) (q (q (q (w 0x33ea428c69d1189 0x18bc5ff48558c52 0x1cbe0b0872e90af 0x33e067800d01a5) (w 0x34e28784170a25 0x23c2287c0671081 0x1fca289c56f0aea 0x2332420c87f00de)) (q (w 0x2f3242ec87f00ce 0x138c2054861833e 0x6c60f486589b2 0x23160cc82b6910f) (w 0x17ea4a6c00518c1 0xae24dbc5a7050e 0xc7425189c193a6 0x274e33e867f09ae))) (q (q (w 0x1e5a51ec4bd113d 0x10e421d47518ea2 0x297634987588f2f 0x2fb2546c4830a55) (w 0x3642574ab991ea 0x3641f08a3295df 0x28ce0028927095a 0x253420584dd093d)) (q (w 0x127a587c0050d82 0x1a1c4b684ed1552 0x2c762758c109627 0x5c008801b0039) (w 0x13f4342401d8fde 0xdec17882de8fdf 0x2fb62ff8c7896cf 0x33aa4b0c96113a9)))))))) (q (q (q (q (q (q (q (w 0x285c3214bff8542 0x307e1978664942f 0x1812328c6510d11 0x3742574c6181ba) (w 0x325e3a983e498f3 0xad265dc99d0945 0x109428e4ceb8536 0x140a244258a42)) (q (w 0x40e0028102828b 0x1eea566c0051599 0x1457a47bb800a 0x1ace00286b295eb) (w 0x1b023d5c0050f55 0x1454546c1800a 0x1af600286bc9517 0x1c7238dc0050e35))) (q (q (w 0x1438b471d800a 0x1aee00286ba8e2f 0x7ea36ec0050db9 0x1400441fb800a) (w 0x30660028c188013 0x2f1a4d9c0051365 0x145ce4bc7800a 0x2ec60028bb0973b)) (q (w 0x1ee2632c00518c9 0x17044804005800a 0x1a4c69647b98b7a 0xdb44fd8a6c99eb) (w 0x1d8413289b299f7 0x34ae29888ba9a1b 0x34be46a819310e1 0xdb467d8c170fa5)))) (q (q (q (w 0xb940de820e982f 0x33ee308861d0cae 0x34c611782250be9 0x1b460318af50da1) (w 0x34ce15b88c50326 0x8c0cd86bd0e15 0x75615b8d3303aa 0x2a2c38d86f71795)) (q (w 0x189c67a4bcb8d7a 0x34ce26c8c3e99eb 0x6c00880170f35 0x11ec2f84d3591d2) (w 0x1b042054d378b4a 0x120c2cf85fa9a73 0x1e5e21b87969a77 0x19fc21d86550a01))) (q (q (w 0x34fe0c982b69a7b 0x35060f7802d03d1 0x4fa504c61d1411 0x2aca6a1c2350466) (w 0x37457f4ab3830a 0x7f4103835e9a8b 0x35261768aac9a8f 0x18ec0e383f30abd)) (q (w 0xb8c0de8a589a97 0x296617a863905be 0x33826a6c3290569 0x162408a4ce18c7a) (w 0x12fc4744d4f8b16 0x2a426a7cd4f1aa3 0x1edc3d786cd12da 0x354e31e8d2a9523))))) (q (q (q (q (w 0x1cea6aac63d1175 0x23241638625017a 0xf9239dc58b0b1a 0x2ae21f2cac50e6a) (w 0x107420c84130ace 0xa2c2b589088e6b 0x24326abc56f10f6 0x189c33f4d598ade)) (q (w 0x1a2e566868a9ab7 0x24e26aecd571219 0x16346ad49398c9a 0xffc5474d5b8b0e) (w 0x161c2c486a10be2 0x24226afcd5d0b16 0x21ec47a8d5f0ada 0x356a6afc87b0ad2))) (q (q (w 0x314c1714d5b8d2e 0x15944844c5385c2 0x104c25f85009ac3 0x356c33e8355083a) (w 0x355c48686270d2e 0x355e2c3858d1222 0x104c25f8d011a69 0x35742dd841d0832)) (q (w 0x355c6af828b1212 0x106608a8d508827 0x353e2098d4f11fd 0xf7c3218ca30f59) (w 0x243431e855b1947 0x162c5ed88db1a9e 0x104e20988ff0b12 0x2bda64bc6c1192d)))) (q (q (q (w 0x22ea57bc2e907be 0x150245dc5890b16 0x1a126a7c5430076 0x12242f84d578a02) (w 0x4546adc8e90d3e 0x35762c585870b12 0x156a6afc3eb11b5 0x358e2c4858b0c7a)) (q (w 0x24346b18ca31abd 0x80c14882931aba 0x150a651c4130412 0x83410488f5132a) (w 0x3552106c58b0b0e 0x24324cac58b0b12 0x26546514d55897e 0x104c53a88a89947))) (q (q (w 0x23a426b851c9abb 0x203c48887ef0d0a 0x161c2c683290656 0x159c106480f863a) (w 0x25e46ae880f1126 0x22a43db87b50e8a 0x181c65188ff0826 0xa64170480f8c86)) (q (w 0x78e0c581e30566 0x78c2a283cb154d 0x96c2c3838b06c6 0x12a20f1c4131152) (w 0x150434283cb09ae 0xc7419589110c5a 0x162c2c3858d03c6 0x1edc3668745101e)))))) (q (q (q (q (q (w 0x22a432187af12da 0x328c47f87350826 0x203e15082e083c7 0x357647a86310419) (w 0x23fc0f188930ace 0x1d5c17241e39946 0x1d5e31c862b0542 0x236a6aac1e31aa9)) (q (w 0xc9c38e4d5f897a 0x17044328d63863e 0x277c5cc8a6d0b86 0xb7c17283630532) (w 0x1d5c4498aff01aa 0x23042be84bd11b6 0x23a465188ff04b6 0x18e417a84131152))) (q (q (w 0x78e0f1890d1aaa 0xc609d80310271 0x35822bec97d0715 0x35824bec8e90d3e) (w 0x183c1704d558d26 0x35962728aa29ac3 0x121c2f84d6791d2 0x161c2c486471ad3)) (q (w 0x104c10182930522 0x2a8c4494d6b8412 0x1a4c488875709ca 0x162425e84870be2) (w 0xa4c14888a90b0e 0x35ac10484130406 0x161c2c48d5b03c6 0x80c0f182930522)))) (q (q (q (w 0x1d4a6adc2090826 0xf2c4fb47538d82 0x23fc6ad8d589ad7 0x78e0f1887b1946) (w 0xd8c6acc0d505d1 0x35b638487169ab7 0x35be30386170589 0x150a6b8c0770149)) (q (w 0x78c2c5858703ba 0x35d60ee85449ae7 0x35d425c8d6b11b5 0x15bc2b3887b11ea) (w 0x78c65188ff0b0e 0xcac5654d7791d2 0x224c31683cb1222 0x21ec6ae8d731aea))) (q (q (w 0x14d432187af0ade 0x328c47f81e30b0e 0x1cd420988a91aee 0x127239acca311fe) (w 0x189405e8acb897a 0x163431c82a1147e 0x18ac0ee858b083a 0x35760f18735121a)) (q (w 0x359e48884bf1acd 0x243420988a90c4e 0x34b46ae88930e6a 0x24326aec735121a) (w 0x30fa6bac735097a 0x35d446d8d77891a 0x13946aa89109aeb 0x19146b988f51aea))))) (q (q (q (q (w 0x23fc6ae8735121a 0x35cc47a897d1946 0x243465188ff0c8a 0x35a24becd5d0e6a) (w 0xa4c14885870b12 0x80c4be82090826 0x23a46b289109aab 0x22a46aa869f0d26)) (q (w 0x25f41498735121a 0x80e10484130406 0x18ac1508acb0c49 0x10742c682031126) (w 0x18e40e880130b16 0x328c0f1820912fa 0x19ba0f1c735121a 0x23fa101c58b0b0e))) (q (q (w 0x162c20c887b0ada 0x78c2f9890905ea 0x23fa209c5870b12 0x15cc43d89950aca) (w 0x242431488f50833 0x161c2c481e30be6 0x104e20986390c92 0x16ec34b8d011221)) (q (w 0x1a8c474811511fe 0x1a84484858b0b12 0x1594106466f8826 0x189424e801303a2) (w 0x8242c682a10eae 0x1a4c4848627083a 0x1a54474811511fe 0x18e42c585890826)))) (q (q (q (w 0xadc30089d48413 0x1db43b286cd127a 0x80c1e5818b094a 0x224c2b288f5151e) (w 0x161c255848d0412 0x162c2c4811511fe 0x1a5447486931212 0x104c3238d5f0826)) (q (w 0x8260c581e88407 0x1cea106cb870d15 0x8341b182a10a5e 0x24f450f8bc1063a) (w 0x1dfc3a286870b2e 0x118c291878b0f02 0x1aac47f8bc30bea 0x162428b811509ca))) (q (q (w 0x78c460858b0b0e 0x193433788a90826 0x8366a882031222 0x2a3c25f83ff1435) (w 0x161c2c4820d11ea 0x19bc20981e30b16 0x80c6b3420d8406 0x834449866f1152)) (q (w 0x1064484420d8c72 0x23d46b288e90d3e 0x83431586291126 0x244433788a90826) (w 0x80e20986470406 0x2752106c18b0571 0x64c1594413945e 0x24e44cb838a8833))))))) (q (q (q (q (q (q (w 0x161c2c485f2883b 0x7ba2c6c90903c6 0x26c4486466f80ae 0x78c2fa84630406) (w 0x1a9447485870b12 0x1a22345c9091152 0x1a2c2c647358b82 0x19741c28c448b1b)) (q (w 0x1cee35d87948d17 0x23a2345c2030d15 0x161c2c4868b05ba 0x17cc2c6890903c6) (w 0x24240f185870b12 0x17d423189b085bb 0x23a40f185870b12 0x242416e89110d32))) (q (q (w 0x16242f98203121a 0x78e48481e30b0e 0x78a16ecbeb0011 0x80c486887b0aee) (w 0x36406f86c08b1b 0x1d5e23289b28d17 0x16242b58bdb11fd 0x1626101890d0b16)) (q (w 0xed243dcb7b0a41 0xd8c1c6489385e2 0xdac1b3871a9153 0x224e1bd88929183) (w 0x22ec4fb860714a1 0x23fc47a858911b6 0x162c2c3856b0ae2 0x80c48681e30b1a)))) (q (q (q (w 0x80e2468b1283c7 0x161e15c818d0f75 0x11aa2c4c4471365 0x1194432446b89d2) (w 0x163623389b28b17 0x22ee6a6860314c9 0x236e02d80df01ed 0x23a606580c90ec5)) (q (w 0x341247ac6bd1181 0xf8c25847538ea6 0xe2a47fc68b0d82 0xc1614f8309060a) (w 0xc26256844b1301 0x2b3c20384830981 0x198a484c4ab07be 0xd3c67e45998b32))) (q (q (w 0x244631e8baa921b 0x2f245e680370199 0x2656345886492fb 0x1cbe3bd80650e5d) (w 0x1a1450dc64b0d11 0x58c0b8882494a3 0x2f06012894c9597 0x5625e1c02501f5)) (q (w 0x197c15c4c45821e 0x161462588a69947 0xca415c4cfd8afe 0xcec0fd87309a0b) (w 0xcee121837283f7 0x2532398c6bd053d 0x35461de80df01b2 0x355619381970571))))) (q (q (q (q (w 0x18445558a9705d1 0x18b434e86810766 0xcbc2cc4a9783c6 0x357622583e48b33) (w 0x157a5a7c1e3169d 0x192c5864d5f839e 0x6141074b0d8c22 0xb8c172837506f2)) (q (w 0x160c3d24d6783c6 0xc9c15c45838b0a 0x194c5d74d69831a 0x16ec328874a975f) (w 0x18b45e9465187c2 0x21c02a4a97952e 0x194c181868c97a7 0x35d622285209ae7))) (q (q (w 0x2b122cec4310b39 0x15126bcc4ed09ba 0xda438b4d7b8b3e 0x10ac4a6436586ca) (w 0x2dd21b4c4a3094a 0x167c4d7831d041a 0x1a6434d88a096eb 0xce0198ce89afb)) (q (w 0x33a60c3818505c1 0x35fe0c683330571 0x36061e9874d0e15 0x6ca6c1c6190a81) (w 0x18b46664d858b5a 0x2516446888f128a 0x212107c1e3041d 0x78c1be408583c6)))) (q (q (q (w 0x1ece0f187b286fb 0x29ea525c1e31495 0x78c54d4a7b83c6 0xd260f183489537) (w 0x28da1a2c1e30689 0x78c3864a3783c6 0xd060f183408e1b 0x2552570c1e315c1)) (q (w 0x78c41e495583c6 0x272e0f189ca907b 0x2daa5b1c1e316c5 0x78c51d4b6b83c6) (w 0x2d1e0f18b469477 0xb32008c1e30021 0x78c45f42cd83c6 0x2aae0f18aaa917f))) (q (q (w 0x5a591c1e31645 0x78c00d401783c6 0x7360f181cc8037 0x215a5eec1e317b9) (w 0x78c5d4485783c6 0x30a60f18c289753 0x299a58cc1e31631 0x78c5fd4a6783c6)) (q (w 0x31ee0f18c7a97f7 0x26a2428c1e310a1 0x78c5fb49a983c6 0x221e0f1888697ef) (w 0x2aca52cc1e314b1 0x78c67d4ab383c6 0x33ee211852283c7 0x361e403834d1775)))))) (q (q (q (q (q (w 0x1e9a6c4c6a51079 0x3a416f4d8b8022 0xce635d83389b1b 0x1e426c7c01b0ef9) (w 0x3646008801b002e 0x364e45581631021 0x2e7c0b381630fa9 0x2e7e14588928fab)) (q (w 0x2d8a07fc0ff0169 0x3656352828b1676 0x2b2c403816b0fed 0x2b2e0de870c8fef) (w 0x362e00d80171b15 0x26a26cbc9a90759 0x6c3ae4d998686 0xdd44d44d9b8022))) (q (q (w 0x230a6cec3b70762 0x36741a18b6b1352 0x269e30389a69187 0x363a6cfc0770079) (w 0x1c6a6c7c011002e 0x1ff26d0c31f064e 0xa6438c4da38662 0x61c0c182c89b4b)) (q (w 0x36a60df81ec9b4f 0x1a1403c807b0b65 0xfa42034dab827e 0xa340f74dad88e6) (w 0x36c60d38cbc9b5f 0x20341724db38c62 0xa04107480d830a 0x36de0f58db584ea)))) (q (q (q (w 0x4e403c810f041d 0x35226dcc349027e 0x83a6ddc631034e 0x224a6dec38106fe) (w 0x43c6cb48939b32 0x36663078b249b2f 0x35226dfc4f71745 0x350c3424dc1833e)) (q (w 0x3716115843a9b87 0xda262fc1a718bd 0x33fc4714dc7804e 0xa7407f4dc991ca) (w 0x372e5b583ae81ff 0x37362d6835d0d09 0x83a6cdc0171b35 0xa846704dcf86ea))) (q (q (w 0x338431087da9ba3 0x37563ed87909ba7 0x219a6ebc1c519ed 0x36326ecc183179a) (w 0x224c6ce4ddb8386 0x28ec6de89dc9127 0x9d43374ddd86b2 0x7ba337c0f3037a)) (q (w 0x5ac4494ddf9b6a 0x26a40f848938d3a 0xdf26f0c1a71a3a 0x26a45b14de384fa) (w 0x373a6f2c3530686 0x3a43cd4dcf86f2 0xf246ea4de781c6 0x33fc5638d2a9bab))))) (q (q (q (q (w 0xa9c6ef4d2b8c7a 0x7146e98ce107fa 0xace10f82b29bbf 0x37a634c84750a55) (w 0x83a6f5c6a514cd 0x365a54ecdbd153a 0x1a644574d978682 0x2a041c54ded8d4a)) (q (w 0x36f41a48dc29bdf 0x182c31082e90702 0xe046464dc38c32 0x32363ed855d158e) (w 0x37c60c38ce110a5 0x313c2cf862d1b05 0x1bcc1258d369be7 0x37b45cf4df58692))) (q (q (w 0x145c48a882f129e 0x35040dc81e8929f 0x281e5038dd2973f 0x37b615a821b0335) (w 0xd026fbcc290765 0x37e66ce8ae104e2 0x27fc27883371505 0x3a407188cc9507)) (q (w 0x37f6563855c9bf7 0xf26ffc3cb080d 0x954563403d887e 0x33842a582df1c03) (w 0x2d1a6e9c1c51ba6 0x380e1508ae31ace 0x1c3219cc2210671 0x3745ad4e0594d6)))) (q (q (q (w 0x36f41a28dc096b7 0x139c4b74dc18702 0x381e246896f9616 0x1efe32683310f7d) (w 0x13bc1e68073094d 0xb1c51d872480e7 0x38161508e04879b 0x2576493895d14fd)) (q (w 0x1f6c12a8ddf158d 0xb9431082df0a96 0x2dc16f4ddf8c72 0x7a40f6824710ba) (w 0x69c67681d3155e 0x23e46dd8a3b037a 0x2bb2704c863122e 0x1bc6d74e0b8346))) (q (q (w 0x9b442081ee9b5f 0x1572706c1d304b6 0x6fc0f74e0f8b96 0x141c3e041bf84ea) (w 0x37a62838de89c23 0x1a44133844d0205 0x1f441c7814b028e 0x1de452a87450e0a)) (q (w 0x1a646274103924e 0x11362d6820e828f 0x20e45988aed041d 0x7b40f882451476) (w 0x384e0b683ac9073 0x20e270ac7450f45 0x36a241cc1a713de 0x19c6694da980ce)))))))))) (q (q (q (q (w 0x10341ee840699a7 0x275c1258cf30132 0x19c0e38a0307de 0xa8c0cf820e9c2f) (w 0xd14151c2c70586 0x386e2728b109c33 0x387606580c90ef9 0x248c4dc8e170f35)) (q (w 0x329c4184e1f86b6 0x1dea418c62b0d2e 0x229449189b91c2e 0x24344188a5d1002) (w 0x20c631584d709ce 0x369c62f88430785 0x1f042e68b349087 0x19542d28db5041e))) (q (q (w 0x218c340843b0cae 0x248e34c84831416 0x1fca4dcc1110f81 0x5c46fc4c5f88da) (w 0x3746ee882c994f 0x3776176886301aa 0x251c1ad84fd1245 0xf542a24947922e)) (q (w 0x13242804e218b42 0x388e27888068993 0x249a712c4e71621 0xdac6f74e278ee2) (w 0x35540cc80051bdf 0x1f343b686cd0572 0x38a62528aa70e7e 0x377a715c5b913ad)))) (q (q (q (w 0xf642a24e2d838a 0xf6401e8e2f8352 0x31ac391403d8352 0x29666de8a5898d7) (w 0x151a718c027154d 0xae2719c6070c26 0x2ac41e24bf197e2 0x38c074877c9563)) (q (w 0x38de2de89b29c6b 0x38e627684dd1365 0x56414485070d9d 0xd046cb83ad02b6) (w 0x5c41bd8b6713ba 0x1cec2cd4b6785e2 0x26042ed8ac08e77 0x1464272848d0c9a))) (w 0x1d944b6893d0f02 0x176e272848d0946 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6247244621162532862840330510188548),(3,175926223011871),(4,25994340227052891329839108),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982155816976),(20,7674638256168252850309),(24,8117414157133615939717),(25,98967322140813),(26,108313439240333),(29,887308094182588581),(30,76171182104294251924881541),(31,1026920227353051177),(56,30528771515507105958338565),(57,3726611640393998245905),(65,113260906135695),(66,4422080338314117699579800034803847),(68,188022327238678),(76,131957436063918),(90,15975249690491451785235),(103,12080873621),(105,123160269340830),(114,9150553421901131186296),(117,1117010915222388856),(127,130869245478019521155612691),(129,1260136397897450766123846715924745685704089622),(138,1121527164602957921),(143,119858781192347),(144,1441187618040832017),(146,86441627476100410050322454),(152,62870636581021727692275848),(162,945823066384076886364528320556),(163,9335178533710396661980),(170,552184128157874140629813043340),(188,115465403821309382422569039),(189,130857387729071),(190,9224227824150619873437),(191,115465034386579483394359383),(192,68725986787381),(199,562985691710455837),(205,10773348923201055662084),(206,10773348927599370608644),(213,828761848849604741),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(220,1026919682631049348),(223,8892159402078049992839),(224,9076883578782177681577),(230,76473450290566916352499857),(232,1035923583082487942),(234,51176616607989859662019131847187963910),(236,18790883369),(241,76473819184907198273962134),(253,307041168638452088749129302044),(257,1878069772278227021),(260,828759099802173477),(262,169335864131637),(263,102266259734690),(287,25635987503),(335,1819486138784964626),(337,604171565474004528048507207828),(341,76473634987712128386293907),(344,27807507699143586621923340),(345,11363685274753373192237),(352,1711436585125814325),(353,846777897163456660),(358,5192923325110599020957758645354656),(366,841827035181046958150090014724),(367,104465954029718),(371,2892057),(386,122113313990047287262707730),(388,14094852772111974023247),(395,9076897086833086128283),(396,14020088513050473570349),(412,269902967459890680502558244892),(413,11732629165626513375262),(416,869298643609600157),(418,851279847053607069),(420,1139514621251829917),(434,14610298723676822274079),(436,102762384385389676296454148),(446,869299742987010207),(476,80273342496835),(480,218259904036963),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,40545348567032547517528142249213526164),(489,1459221259950268420),(494,125358017388676),(498,262474119257666047147430658054),(517,15053020595190753755202),(519,923326993851793540),(521,4501514517373711433798),(522,932334193106534532),(524,11363649245956354228265),(525,986377388634980484),(526,37783101291024319976538160),(527,119860593524899),(530,23623114829),(541,1153060608667254972),(543,138554573168781),(548,77380144655278989489987729),(550,9335119980315284979874),(551,1126004373065261210),(555,554661822473859659052858130574),(565,1585335794821341201),(590,119861130453138),(592,186923151450180),(595,3394570242119423991820),(602,75264524642103917297320087),(610,1585320401255923739),(611,15237560094622271291418),(612,1008928926910218396),(613,1121513967375269952),(615,29140413874184),(647,8523422683936004055175),(649,126459139006505),(655,9445872508951535780027),(663,136901949825159),(665,15436906723),(668,25637544058),(674,129757741613220),(677,130857387319462),(682,13208620918393862373446),(683,18791604246),(688,130857387614374),(702,1391648023146627120),(705,227056332455986),(707,762603103169254499858438758406),(708,2251609936497483573855380341899308),(709,123314603042287727235702850),(710,17614238560735380151424580822902341649),(715,229256563826765),(716,14020088513049668362285),(717,13429734148748914294828),(718,13429788191944442880044),(729,1080994217999302828),(730,1135039063399170220),(731,1135037413527748780),(739,15053047628335000698926),(744,131957436235982),(745,131957436039342),(746,131407076245678),(749,68727060832343),(759,1117025213370474616),(770,1720563081526566934),(778,63777626147688221615734916),(807,1711436584052031547),(808,519970234150824897970266585852669946511364),(813,138555311210682),(820,15385147558008279416877),(822,28790497372),(823,10331262149954360385558),(833,3383639),(835,3416445),(837,1842020080779714564),(839,1117019159478968361),(855,1878069770264739893),(856,228702781161532),(857,1769950938648330244),(858,18791719049),(859,3186971),(860,436896997980028950),(861,1751958533056086060),(862,1823994134176776196),(863,3318039),(864,1842008532686258180),(865,7748447747163028619411),(866,72845455256526777146785932),(867,1040437078246555688),(868,9335174030111373131952),(869,68725986730013),(870,3547445),(871,113260906021007),(872,19948751844240868136501252),(873,3318025),(874,9445818463007295275182),(877,3318029),(878,1769972931565568044),(879,1441187618913329169),(880,68725987049534),(881,1153060608666992819),(882,3350807),(885,33853944789819434383802372),(887,3514649),(888,3547417),(889,9445872508951267483824),(890,3219739),(892,3318043),(893,3350811),(894,3416349),(896,3514653),(897,3547421),(898,3547423),(900,3252517),(902,869298644079460514),(904,3547433),(905,14352044320389790793794),(906,14942340130748496445506),(907,1783483730447679532),(908,1878068121400131634),(909,1819512527466643500),(910,1842030525603495980),(912,3187007),(914,5111771392894879038909064716451988),(915,1157563657733275761),(916,1139543210634780829),(918,9187505472788638302376),(919,4219216619733235869011128433541184),(920,19949416080169151068422148),(921,3350845),(922,210014909030479),(925,277331515939669825596911108140),(930,3547457),(931,3252585),(933,262473514794756239832709087236),(934,3318085),(936,2990417),(937,30830597092504843537399812),(938,1139510222869659781),(939,18777495616067495222851165422361100332),(940,17181909173),(941,80273342496875),(942,756685010740740136),(943,1099004218328064164),(944,277330608654923736974124138512),(945,1026900988382969956),(947,35738154827798),(948,68727597662268),(949,9445602263833815408807),(951,999901932284960910),(953,210015110045727),(955,23019339886),(957,864771401797632064),(958,1134987379439861884),(963,8389042205),(964,1080944183911415920),(966,963850593599782998),(967,3481959),(968,1035908187637710950),(971,1153060606586691772),(973,1008886589873487968),(974,8389599329),(975,3481969),(976,68723637919773),(978,1860053722890649650),(979,810728206269186100),(980,136901815607429),(981,32039596730626465721270276),(984,3121529),(985,1040435979876663446),(988,131956831281231),(989,6247244621162532862840330510475270),(991,68724980195357),(992,1117012568181407864),(996,3137877),(997,127008761233574),(1002,725166955476254736),(1003,869283249304879120),(1004,1040432680939151519),(1005,127008761233577),(1009,42540427911503349861769561325069213852),(1015,76473782561670216627486877),(1019,869283245211238428),(1020,1031425481885720733),(1025,125355601207437),(1030,9076761955752373149854),(1031,1107989974287294630),(1035,9335174030110769250488),(1040,711649014467035166),(1048,42041886251245548926836658544459882560),(1050,968375086901174407),(1052,9335083926778918805640),(1054,9445818439364506828960),(1055,9445818464106740195533),(1056,1116968032187777040),(1057,604183956963655575247359361156),(1058,18790817809),(1060,633901773785977887723682726069),(1062,633901773084911518939671339176),(1064,9335065917328412917905),(1066,76473745654667421699965096),(1067,633901773896662832675353378978),(1069,66524816048159),(1070,9150242661430939549736),(1072,1139516820744937641),(1074,15053020599040051101762),(1079,73751264213560905203613829),(1085,123323420617485105863802946),(1091,981897982156251301),(1097,76472859994754359093379231),(1102,1080989266975072308),(1108,175934678769724),(1113,1135039062794535033),(1115,131956831363173),(1117,12545173132138401669149),(1119,77378373745326614956474513),(1120,1819512527936544812),(1121,77380587377133458709299360),(1122,1387164214124494853),(1124,9002857885867424759941),(1126,1116972980930379896),(1128,73752887558569537844977832),(1133,153937466695687),(1140,8412530535465772695652),(1146,262463238002884740209226858500),(1151,1012738319093439253098075930628),(1156,10331293706489241985095),(1158,1139514621720789020),(1160,1040437629546832022),(1164,1540287703248683087),(1165,18858385500),(1166,186925366042653),(1167,8389402646),(1168,1107989974287294614),(1169,5132063721736725506441787257200760),(1170,25636610110),(1171,22951944214),(1172,6383316631413488566420),(1173,1441187618913361937),(1174,25636266046),(1175,85772041625732),(1176,563017030140919868),(1177,563017030879158364),(1178,563017030409396301),(1179,53330877587478),(1180,1720443784716410942),(1181,22817767511),(1182,3383679),(1183,14020088513050473963580),(1184,188022327394335),(1185,9335169515514481582200),(1186,626456903884949910397247062068),(1187,614091105568030475378863603832),(1188,1157564209166024768),(1189,1157562001754161216),(1190,30225949706249592599789572),(1191,623989788998389370406386008094),(1192,3137657),(1193,4169428067158132654111),(1194,633898145016036472503902929055),(1195,2810197),(1196,9150310206077084893214),(1197,209461327659056),(1198,508960090045464593),(1199,67077592064092),(1200,549501283859177552),(1201,5839044676),(1202,67074571878460),(1203,3449141),(1204,7932847631706153353351),(1205,27716960366),(1206,3416405),(1207,6510231581),(1208,66524816048176),(1209,23690330174),(1210,8338793068526037368872),(1211,1108012517094514854),(1212,3514721),(1213,210014305050686),(1214,1139516820744798354),(1215,229251731570724),(1216,25636610158),(1217,3449173),(1218,369332556396904484),(1219,1139536614974202029),(1220,75566940623001154357469331),(1221,187473242849360),(1222,2891897),(1223,3579060207452061687830),(1224,210015110414398),(1225,68724980154397),(1226,262472608211112526799041650692),(1227,3137857),(1228,3407993),(1229,1153058410315284673),(1230,2793593),(1231,66524816064560),(1232,1026943868463800416),(1233,68723839205407),(1234,176475643224100),(1235,1112492474403037332),(1236,869296994543542434),(1237,62870636662092569238446216),(1238,136905640345652),(1239,9445872508951536042172),(1240,8120967248),(1241,262470492037476332793191841836),(1242,139104663568436),(1243,9445872508950126370961),(1244,74961001793487122862399608),(1245,77380144655278989490192553),(1246,968383332164452484),(1247,1107986675349504063),(1248,187470759501860),(1249,9445872513898734166197),(1250,1107989974287040659),(1251,175930249584699),(1252,1135043453593067613),(1253,105015844151461),(1254,3416373),(1255,9445872508950931939516),(1256,9445872508949925167261),(1257,633901773896676370955381415972),(1258,210014909112423),(1259,130857387475110),(1260,130857387475113),(1261,1139511872942481556),(1262,855785096015585430),(1263,60477502111792),(1264,508963387104280617),(1265,4169419059958877954089),(1266,53332488618052),(1267,869294245496037512),(1268,3514709),(1269,1153058410314768553),(1270,8892199939422498881672),(1271,101166412488840),(1272,3449209),(1273,6174572552),(1274,8120844356),(1275,8120885316),(1276,25636331582),(1277,25636094003),(1278,9445872508952140095664),(1279,186925366001693),(1280,22817570867),(1281,1040432680804884615),(1282,131407076188334),(1283,8523224517304854429828),(1284,1153060608667254963),(1285,9445872508950126370985),(1286,968375086901149846),(1287,118209849352342),(1288,77380144857937673180225672),(1289,8892199939422498898056),(1290,3121461),(1291,563017031751532604),(1292,1711436584387518493),(1293,25637642350),(1294,105565935476894),(1295,208915598639164),(1296,208915598770236),(1297,35738288988177),(1298,74357940935341591244529842),(1299,6174728262),(1300,169330361204789),(1301,3449175),(1302,3137879),(1303,210562315862086),(1304,175926222913567),(1305,56826647010265992777535161802048978948),(1306,1711498158918287452),(1307,76171329727819428086251716),(1308,76171182140342292813521032),(1309,1139514621721690274),(1310,136902083264576),(1311,136901345706132),(1312,1139531116677685405),(1313,9335151505515361181892),(1314,1121523316177813670),(1315,117658348609669),(1316,67076719607870),(1317,609140250592620647358808637588),(1318,9298023809294114586780),(1319,9224471042172615540923),(1320,115461750924706449433526382),(1321,3121495),(1322,3514711),(1323,1139511872942481555),(1324,9187253260762869915798),(1325,1139511872942481541),(1326,139104932995253),(1327,68725987008582),(1328,208915598770268),(1329,76473634987712128990462130),(1330,186923486953501),(1331,77380144655275689210282141),(1332,22951944262),(1333,9076667380160198467753),(1334,292768064666509362),(1335,1153054011731607725),(1336,1445724208050831420),(1337,4612235516959917514800),(1338,175933739245628),(1339,1117010915222290462),(1340,22817767475),(1341,77378373727307818400473245),(1342,103908211294230),(1343,193521630584849),(1344,210014908588079),(1345,4612235516961058365469),(1346,75264081897700109228916828),(1347,22818021468),(1348,68725651243061),(1349,1787965337157812228),(1350,9445818456959444811936),(1351,1121526064957112516),(1352,207264116285476),(1353,3449113),(1354,6174728214),(1355,348491185207636623302928506920387826942102),(1356,1153054003207970897),(1357,77380550699847784177467564),(1358,549697972062271710891632468118),(1359,27918082140),(1360,2629913),(1361,68725651284021),(1362,1134993975838171159),(1363,229252738285621),(1364,14020088513049064480837),(1365,633901773675207329297907171490),(1366,1098981675520925860),(1367,6789217063577542893701),(1368,74356280539201229489848452),(1369,1040433780048076967),(1370,66497856896837421320347788),(1371,23623344225),(1372,1026940575633997924),(1373,1099004218326949925),(1374,614092010897349642291787120760),(1375,7084360464604760604712),(1376,563017030879117394),(1377,35738289045526),(1378,14610298737421724516418),(1379,131957435981998),(1380,1711436584052219964),(1381,7121294492298605027490),(1382,33551491928950896100589612),(1383,2293897),(1384,76473634987712128721838227),(1385,2531609),(1386,2531336),(1387,1531393202660483108),(1388,75564874335441879278198931),(1389,229252738228260),(1390,62870636590033324993511560),(1391,1121526064957112389),(1392,77378373727307818400481437),(1393,9002839869819446468756),(1394,71333560125763489279221905),(1395,27985150020),(1396,136901815607460),(1397,136901949825174),(1398,1139536614974136484),(1399,188022327492627),(1400,2793753),(1401,18858262596),(1402,1751936540138848260),(1403,103372234271455850934878295),(1404,27985150034),(1405,18858344530),(1406,53332152991773),(1407,712726),(1408,9076870067985174544455),(1409,23018520584),(1410,2810165),(1411,3481897),(1412,216195324652584968),(1413,23623114781),(1414,1720513058714304662),(1415,462804790350093480401495065571163652538372),(1416,6174687254),(1417,1878069772278186061),(1418,1107989974287269911),(1419,1107986675348791319),(1420,9335137974922450845856),(1421,1108012517094113351),(1422,68725986787357),(1423,2809977),(1424,626473226745152857424285311111),(1425,869296994543485073),(1426,75564874335441879278280861),(1427,25703407638),(1428,846777897163235461),(1429,1108012517093662791),(1430,9445872513900143747260),(1431,9003042556540749947013),(1432,1022420481855627428),(1433,1022418282630906004),(1434,1153054011731746992),(1435,127008761372838),(1436,127008962699430),(1437,77380144655275690485457056),(1438,131956697145385),(1439,1040432680938946695),(1440,9261364533069014925476),(1441,67102393539577835217404049),(1442,229256563884124),(1443,609140250887782073782605365396),(1444,8449437547608159789189),(1445,1108016912322150575),(1446,1107986675551035542),(1447,76473819184912146277613718),(1448,1040435979876712623),(1449,1040435979876737174),(1450,1107986675349635135),(1451,9445602261634188050582),(1452,4501397412237050896406),(1453,562997787680579615),(1454,8855301943827497287845),(1455,8781650092015765151889),(1456,68725315698717),(1457,633893309312739995191319216287),(1458,10470203527),(1459,68009198557732751103205526),(1460,1099010815599329485),(1461,1139516821281816738),(1462,14094420484831191187527),(1463,1117019159479066665),(1464,1108016365720871110),(1465,66524815949855),(1466,762648444787387580321118060597),(1467,12544921009180457697362),(1468,7121289990348714803263),(1469,123314603042287727034376258),(1470,1441214007528095785),(1471,29058473989),(1472,3023129),(1473,968373436358566035),(1474,9150454357554480742416),(1475,6510305342),(1476,9076667380160198336662),(1477,118210453479583),(1478,9150553440594842026014),(1479,136354743590953),(1480,186923487027268),(1481,23623114843),(1482,18790735891),(1483,1098984424568430756),(1484,6510313534),(1485,9445872510600199241915),(1486,307041168527758110209454997532),(1487,68915560930597689567289510),(1488,9150589481488032718968),(1489,981897982156210240),(1490,62870636594536924620849285),(1491,7674638256169058181253),(1492,65893984233300869403254917),(1493,1107991623957389462),(1494,193521630584909),(1495,25636069407),(1496,1788082988123496479),(1497,193522435891280),(1498,1711436585461653564),(1499,1711436585461653596),(1500,1098981675319459988),(1501,1098984424568430740),(1502,1139542110049312935),(1503,1135025313731870844),(1504,30225949706249592599814150),(1505,18791047173),(1506,18790817797),(1507,14905446628855839596585),(1508,139101174407316),(1509,26125523829298031266073451462563738204488008253444),(1510,139101174407332),(1511,5760867891106413858144946105745412),(1512,1108018014988288175),(1513,59847953106111429574983815),(1514,108312969494662),(1515,3129451),(1516,25636118587),(1517,130857387704535),(1518,42540427923887284501313768215067197602),(1519,1720568579890094159),(1520,981902380337037398),(1521,193520556695567),(1522,9076766462650535428255),(1523,1441220604597854239),(1524,9076838520244573429910),(1525,186923150925843),(1526,210014304886863),(1527,175926222913583),(1528,32988905898006),(1529,968380035508904086),(1530,6789217067426034811013),(1531,626471413061253001856599474333),(1532,8892371093253319286929),(1533,8043748802220791185540),(1534,991240),(1535,1098981675319500948),(1536,25300836444),(1537,76471568700152851159310493),(1538,8120967260),(1539,14832050273),(1540,9445602263833614090399),(1541,1026938370905522217),(1542,614081130122138649675026276472),(1543,74962293223237856001622136),(1544,68725987049532),(1545,563000535318749215),(1546,208919893876828),(1547,35738154868767),(1548,7748142939086975578280643652861996),(1549,35738289143830),(1550,2629640),(1551,14020088513049064382509),(1552,6510067741),(1553,8228216242957416915008),(1554,8389402686),(1555,193522435891229),(1556,1085473625552068770),(1557,1098981675520925859),(1558,6510215176),(1559,74357461301979076122427542),(1560,1153058410314866869),(1561,1080983771162443888),(1562,1080990361923133481),(1563,42041825443638678169279933591151755396),(1564,1080989265363804188),(1565,131956831199273),(1566,60477501997087),(1567,6510313554),(1568,563017030140698653),(1569,76473782561661418051313829),(1570,57430876234641815261855886),(1571,549501283859177564),(1572,72845455265533977341075596),(1573,14020088513050138124341),(1574,119861130453143),(1575,9445872513900143747292),(1576,9445818459157528420528),(1577,74357424264358696855126184),(1578,436899747228958742),(1579,1080989266169765928),(1580,131404995559591),(1581,12818587740),(1582,1720437186975244319),(1583,9150233644884560715857),(1584,1720563081526566943),(1585,604183654732200676539210301572),(1586,68623687457151986946961698742191243308),(1587,9003096601389706944685),(1588,1153058410180960440),(1589,20737351702),(1590,1099008066954502308),(1591,1121526065091354820),(1592,6678478045741919027240),(1593,1139547611433148600),(1594,609123930094042342363931639848),(1595,1121527164602982497),(1596,188022327492639),(1597,477902286077402023408285507729),(1598,1153054011597529264),(1599,68727597809726),(1600,991299),(1601,6789217067426303516838),(1602,3547158),(1603,186923486838813),(1604,1121523316177100897),(1605,187470759501874),(1606,40878629220687650142463296329965887638),(1607,15100198979),(1608,68723839320093),(1609,1108016365720846543),(1610,130857387729111),(1611,30830486412040401280090116),(1612,991254),(1613,66526292525078),(1614,8449559153044570308740),(1615,126459139006531),(1616,62871263855893024783581320),(1617,11363757359288130379812),(1618,22884835398),(1619,77379554359465330974408861),(1620,4501446951832616607794),(1621,77379554490089513994952861),(1622,131957436178606),(1623,9335151512112632447140),(1624,2785347),(1625,16710893635),(1626,73753182891143742732312757),(1627,22951944259),(1628,8120352776),(1629,8120926290),(1630,1099005318040944804),(1631,229252201357362),(1632,68726725247058),(1633,15680241429891399680048),(1634,60479649742910),(1635,72845344589573134576918664),(1636,1153054009650970799),(1637,1153054011597381808),(1638,1099008066954502340),(1639,129757741613093),(1640,9445818463005751771311),(1641,1040432680335081607),(1642,9335174032860353700024),(1643,1107983376009314367),(1644,1040432680335081608),(1645,9003051565391419875461),(1646,9335137994716412084412),(1647,968378385436033174),(1648,1040432680939102358),(1649,169336803655733),(1650,131957435982001),(1651,1031425481885646996),(1652,135252682408099),(1653,169328817692725),(1654,125906229469332),(1655,828755251310133381),(1656,210015110439015),(1657,131957436039345),(1658,139104932995241),(1659,1040435979876712614),(1660,8389492833),(1661,1585320401323008069),(1662,1711473419906539573),(1663,127008962560169),(1664,8389509217),(1665,9445872506202622533789),(1666,1387144422915080221),(1667,66526292484127),(1668,25637544061),(1669,14831771670),(1670,152464114477142015958780054190553332850734),(1671,186925366124631),(1672,8188272750),(1673,8389599342),(1674,828759099802157065),(1675,1237113),(1676,1122425),(1677,9076838540037124497529),(1678,1031430430090764457),(1679,6789194547778630516869),(1680,1441305816749015081),(1681,1107989974488645798),(1682,1153058410315161784),(1683,131957302001805),(1684,140754200461505),(1685,1080990919531282601),(1686,140754200461481),(1687,8412679160296561352741),(1688,1085498366040055973),(1689,6510305362),(1690,1008926177124515936),(1691,1153060609002946765),(1692,262470492037476332790507159556),(1693,9445872508951536083120),(1694,633901773675279406684966453404),(1695,1387164214124494889),(1696,828759099802173573),(1697,8744747577974843482260),(1698,712735),(1699,864795044384989340),(1700,1098981675319500964),(1701,1040455773166313607),(1702,1387144422915194909),(1703,73753182891143742128226472),(1704,30226355566147163803279364),(1705,130857387729065),(1706,1387164214929825837),(1707,5132068673496698176017451693080732),(1708,1107989973884518423),(1709,1107983376008601623),(1710,274854729019115365490154291206),(1711,1108012517094375559),(1712,1108020211259736230),(1713,15089914069593136472110),(1714,68725986828341),(1715,9076667380160198443158),(1716,1387144422915153961),(1717,13221437527),(1718,1319612968828518444),(1719,1112492474403037348),(1720,62870046285209169761992837),(1721,25636085819),(1722,193520556695623),(1723,6510313559),(1724,14610384314611744227394),(1725,1139543212245418148),(1726,1157564208629153856),(1727,1387137825308483613),(1728,1319609671501783044),(1729,1130537662728151236),(1730,76473302878739515617616004),(1731,73752740007131645353918492),(1732,8892344059559182352544),(1733,981897982156111924),(1734,855785095411523719),(1735,1135026966690889852),(1736,1035947774888738918),(1737,8855162322339282550812),(1738,4888617845835191006764427119952031),(1740,75566903486297736943493277),(1741,981897982156013608),(1742,77378373745326615426252960),(1743,59243416400319521383055493),(1744,14905446628856040955950),(1745,6198808639032118452264),(1746,1878099459092267090),(1747,1098979476296196244),(1748,828758550046343303),(1749,344407298648360227072717044857660658319505),(1750,1040445326530584712),(1751,1085468676608802961),(1752,9003051565391419973801),(1753,1040457421158785193),(1754,1085469776657326242),(1755,72844643581776435227148424),(1756,5131994375935408803559223275454609),(1757,125906699329705),(1758,105014904504479),(1759,76472712479359561232523328),(1760,73751522467972988865339549),(1761,344406633689511835010640628095389443211412),(1762,9445872506202152607909),(1763,841829452885125765409794048006),(1764,8265033150663676952672),(1765,633901771793504323591621427362),(1766,76473782561666368001122461),(1767,106115691282594),(1768,1040432681140428950),(1769,1080990916511342742),(1770,7305671841799350550630),(1771,1040435979876712617),(1772,106115020120188),(1773,855785095612850311),(1774,626472620252903030419339534359),(1775,75264155495527971248423062),(1776,69218124444911820720062600),(1777,7121303497298836471967),(1778,5192923324203904678766434235728031),(1779,1008893737839919200),(1780,76473450434699699634307231),(1781,72846082535910471099482269),(1782,762659319474213650280250384388),(1783,14094753691269427855407),(1784,828755251108692070),(1785,9445872508951536042180),(1786,633901773564549392200440758429),(1787,633898145016045481903791554720),(1788,77378373727303970109784221),(1789,1116980128896811128),(1790,74357793383910846921818278),(1791,114362497957957),(1792,131957435982015),(1793,74357940746169512616968340),(1794,74356059200793642922221730),(1795,6510272541),(1796,74960190033170583555866724),(1797,1139536614974136489),(1798,614073876308998049722255548465),(1799,9076883578784056729766),(1800,74961702855362755492569208),(1801,58337681405931764137042065),(1802,3023169),(1803,72544072599561685747949700),(1804,604170356437472921030434726036),(1805,68725986967574),(1806,9297974251003831173244),(1807,344406301646211467050646104411365103083616),(1808,132506520756388),(1809,1008892086827352157),(1810,53331817111574),(1811,27918000150),(1812,20272877121226627562851378843676483590),(1813,127006881923183),(1814,9187518981387691770006),(1815,129757741392005),(1816,1878034033519403013),(1817,135805055565988),(1818,1134994527406293116),(1819,2292187139941215088357867306467372),(1820,309517049787010571166598676524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695797,get4 s2695797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x348a6cbc46d0a45 0xba2691c9a9073e 0x7146958e3b8702 0x262e4c584a29c7b) (w 0x27fa71fc4f11621 0x17ea720c72b13d2 0xbc46534e4388f6 0x307660e838c994f)) (q (w 0x34b2722c4d715f1 0x6140f44e478c52 0xff40f74e498306 0x34e2725c1c50fb6) (w 0x38aa69cc3e307c2 0x95416f4e2b87be 0x39360e28d531a56 0xadc1b480270949))) (q (q (w 0xe42727c9cd12da 0xc9c0cd4e5184da 0x83a729c2b5056e 0x21ea72ac27f04e6) (w 0x1234193871d1a66 0x66e6b6819a9caf 0x26526b6c63d1c79 0x123425284a307a2)) (q (w 0x10ac5e080fa9c7b 0x1bbc4f484a50946 0x3966465848d0e56 0x1e0446289950a39) (w 0x38f43b6896d0d9a 0x39766ba8a689cb7 0x397e25585170981 0x398606f80d91781)))) (q (q (q (w 0x32ba731c45f02b9 0x399631681470c32 0x2742733c31d027d 0x2a3428187c11bea) (w 0x59427e88631bd2 0x39a66a2882c9beb 0x230438e825f0711 0x27343a18d5519d6)) (q (w 0x39ae19486e90dde 0x36f431e81c505d1 0x351c69b8a0b0baa 0x11fc2d2843b1412) (w 0x2a346f485030f82 0x282c6de4a0990c6 0x1c0c09480fd02b6 0x1f043b6850708ea))) (q (q (w 0x135c27984f90946 0x204c431848d1412 0x39ac02e80fa81fb 0x1cc20587150d16) (w 0xe22039c48d0652 0x3554095809d1182 0x1bc4366870301f6 0x1c43b686bd0e8a)) (q (w 0x83a038c3290946 0xba431082a71c1e 0x221a504c63d1b7a 0x37cc32a847508fe) (w 0x51e0a38e650fc6 0x25b45538dc70571 0xe4c39f847f939a 0xf546c1867c8fc7))))) (q (q (q (q (w 0x30fa546c62d0b56 0x1744a64d4789ae 0x25b407984a500b2 0x1de43b886f101fe) (w 0x123454a892709de 0x86c0fd40ff81ba 0x373c1d741fb8606 0xbc414585a71b07)) (q (w 0x399603781f09b8f 0x395a716c2f51c59 0x12fc4754e6b86d6 0x3d2737ccf51cdb) (w 0x13fc6df4e7181ba 0x60c657885e9b7f 0x378e6f183b09ce7 0x45253dc16314f6))) (q (q (w 0x378c1db4e758a72 0x115c5224de382d6 0x14a44264a4584ae 0x1a02166c34f059a) (w 0x295426b87d11436 0x2112294c927152a 0x39de53f8a1b85ce 0x138c1b489571465)) (q (w 0x12346998c3f178a 0x2c0e581892692af 0x35fc3dd4e7981ba 0x37c3b686cd1aff) (w 0x22ac4ea88a49cf7 0x21543e88c770c96 0x135c52a85b90d02 0x123454a84af0a52)))) (q (q (q (w 0x2b7273ec2ad0c4e 0xec69e822d044a 0x150c1ff8403086e 0x1bc442287e1151e) (w 0x135c33884a30eda 0xab44358627091a 0x18646a2881f0a2e 0x434014872e886f)) (q (w 0x1f540ae815908a2 0x25bc3f082451002 0x2e8c73b82e90122 0x16ac4558dbd041e) (w 0x10dc21d88550b5a 0x123430e86550cae 0x207c156883b10d6 0xa673e80d51a8a))) (q (q (w 0x2c0c635805b0b0d 0x20045e7851a886f 0x1eec36c82390692 0x1c0c3c08a8b108a) (w 0x6340c886f10d9a 0x1db44b680df01b2 0x19ec2518a9513a6 0x20ec44d848d09ae)) (q (w 0x16e408a4451863a 0x192c4ea8689114a 0x1adc08345878c32 0x2d43a482b5060e) (w 0x12941b483d3053a 0x1dc402f805b12da 0x31ac27184d90ef2 0x123454a84af1606)))))) (q (q (q (q (q (w 0x2b7c25240b59a8a 0x19ac2c387cd12da 0x1a4c455848d0c32 0xc1e36682b8820f) (w 0x27543448c891149 0x161e4938a550fa2 0x19ee1f485c913ad 0x1ade31386971335)) (q (w 0x135c08a86190d01 0x189c2948a950b72 0x2e8c32a86808a53 0x2c9410746d99b7e) (w 0xb4412286710e5f 0x17c43648a6f059e 0x11c42e48bdd13ae 0x20ec4e886d907d2))) (q (q (w 0x146a36cc6270c92 0x1bc43c08bc50ea6 0x299457e876d12da 0x36436c880109ce) (w 0x226c246852901be 0x21ac6a2881f114a 0x14a60e58a088a37 0x121c4db86d98692)) (q (w 0x299406a87e11002 0x1bbc4f484af108a 0xae4391872b0d06 0x15cc455851b063a) (w 0x229441d848d0326 0x1d4e4358d45103e 0x146c228c67308a1 0x21ac31382ad10aa)))) (q (q (q (w 0x146e35b87531146 0x173c339c45b1539 0x1a0433f8dbf0b5a 0x351440f883b0052) (w 0x291256ecc770c4e 0xd241c08a458396 0x200405a80d515ba 0x22ac73b896f0faa)) (q (w 0x1d4c4518c770a36 0x145c24684ab10d6 0x207c452883b1136 0x189c69686b71a8a) (w 0x2d7411680a88a37 0x173c22f84730076 0x19d46df8c6f0a86 0x19d629886930c4e))) (q (q (w 0x36f452286730ba5 0x41c33a8dcd0ce7 0x1f843ea8c7701aa 0x39dc45180b5103e) (w 0x12ac43585731a8a 0x20ec44d85170c4e 0x200434988ab055a 0x1292083c48d12de)) (q (w 0x35457f46758a76 0x20ec522ce2d0ea7 0x1adc452851b020e 0x15a4696886a820f) (w 0x11440148b2c8a37 0x21ac2b688ab10aa 0x41c28d88a3055a 0x189c69686b70c4e))))) (q (q (q (q (w 0x19442aa81ec8053 0xadc252818b0046 0x17f44b6878f0fa2 0x295402b84e30c02) (w 0x31ac2c387710eea 0x12344938b03152a 0x114645185bb1136 0x129428dc7c90d21)) (q (w 0x151417183cb06c6 0x382c0d185ad0c42 0xbd422880d514b2 0x20ec2468d45103e) (w 0x228c2b6886b0b76 0xa434988ab0aca 0x3152014c6b7020e 0xbec24685351062))) (q (q (w 0x195c6268a4e820f 0x36f410784171242 0x14c463b81ad0ba6 0x1f6451d8ae90c4e) (w 0x41a228c2ef0542 0x15cc4358dd101aa 0x351440f84511146 0x22ac41d84ab05de)) (q (w 0x2294014888314ba 0x19dc59841078d6e 0x20e420185470a8a 0x228c4f582fb034e) (w 0x41c2b6856510d6 0xa44418a5d1156 0x21ca014c6b70c4e 0x12fc4454107897e)))) (q (q (q (w 0xa44a4899a88a3 0x12fc45045558c4e 0xa601485550b0f 0xa22aac4bf11c9) (w 0x18e432440298c72 0x229c34b8d288bfb 0x17e2014c6270052 0x17242f846518b92)) (q (w 0x19e43e085ef0d6f 0x23c107467989ee 0x115e12b8456811f 0x151a3bac24513ad) (w 0x1e3e31685411b0a 0x1f261ec81b10a8d 0x20c66e782a919ed 0x138c26c8d7507c9))) (q (q (w 0x12b449380451276 0x1ed44b6868312f2 0x123432187af0f5a 0xf5466588869277) (w 0x150c2a086551852 0x20242e589fc910f 0x1ff43fd857516d6 0x267453247fb86aa)) (q (w 0x21cc2ba88e29293 0x17cc241859f1337 0x18b465749eb8bf2 0x20cc2ba884f13fb) (w 0x315a56ec1830312 0x15dc4084adf967a 0x8342a34afd8ffa 0x8363db83cb0d9a))))))) (q (q (q (q (q (q (w 0x7ba59ec2a719ed 0x221a5aec9ef1352 0x18b4596851f0c32 0x252447248878b3e) (w 0xd54614880b18fa 0x24042cf88870686 0x214c43b85130aee 0x22342ba8868979f)) (q (w 0x22542bb886898af 0x15dc44389009913 0x1eba665c8530a26 0x190c273848d15f2) (w 0x21dc2bb89009a53 0x336e1ec8cda9a7b 0x241a58fcb1f124d 0x15d42bb88f3110e))) (q (q (w 0x172c59a4d8590b2 0x252448388e71852 0x216642c88790aee 0x15a4489888711f1) (w 0x1e3a6e6c8630ada 0x221c43a4e7d8c32 0x209a73fc83310fa 0x34ec4394e81910e)) (q (w 0xdec7344e8390ea 0x3a1e0b18e689d0b 0x2e140878657089d 0x3a266a28e77105a) (w 0x23b2745c24b02f5 0x398a746ce8909fa 0x141c2af855b05ae 0x13e427987c107d2)))) (q (q (q (w 0x3514703882d11da 0x3a2c5558e8d1026 0x18f44318399074e 0x2562746c5310c5a) (w 0x3a1c4098d451c0e 0x3a466fe855e9d1f 0x3a4e1d9837905a2 0x6ec29581531411)) (q (w 0x29940ed84d711da 0x1bb44b68b070946 0x204c2f780fb0dd2 0x39e4416810f023a) (w 0xa9c3f9831b00c2 0xa14614828f0cae 0x123412d8399074e 0x218c44388f90326))) (q (q (w 0xe66378884482a7 0x59c53287f30eda 0x204c6a2882d12b2 0xeca1d3c48d1d0e) (w 0x3a4a0a9c1531d0a 0x244c5c785311d1a 0x240c31e83a702a6 0x18473c41538052)) (q (w 0x22fc1bd87f3105a 0x54c43183a70762 0xdd45ae41538052 0x3c4060805719ee) (w 0x1bc42878dd301e6 0x10ec3bc85351b8e 0x1fcc685892701fe 0x378c0b980dd1026))))) (q (q (q (q (w 0x714476895902e2 0x12ac1788e5f1186 0xab401488631196 0xa4481815310fe) (w 0x54e5c7891281ff 0xa407f82eb112d 0x2d4c1bd882c8ddb 0x135c58880d501ba)) (q (w 0x2c1e014848d109a 0x2f244be80b70f65 0x342e01483b11d0e 0x261c685837d1cd1) (w 0xa44318b070a62 0x3fc44b89030dda 0x33da376c1d30052 0xa840e288611b9e))) (q (q (w 0xa44318b0785ee 0x3fc44b86ed10fe 0x12b207fc0291206 0x1bb617486211636) (w 0x27343418e2701aa 0x23e40c982b90e46 0x240c0e5863d091a 0x232c48584369637)) (q (w 0x564281811e886f 0x10dc06a82e902ba 0x5ec12b8e0711da 0x35144168239112e) (w 0x2c6c0e5863d1026 0x225c5b5831d1206 0xd546a2882d06fa 0xe9c4318353069e)))) (q (q (q (w 0x217208fc02901fe 0xbc45ae8d411062 0x47c43f8ab31352 0x218c07f83530686) (w 0x2e3a07fc0291206 0x72c397411f8052 0x157a1d3c63d05d2 0xb3c2a5820f08ae)) (q (w 0x19ac1d382cf854e 0x10de298863d1a9e 0xadc256860116d9 0x1d943668683127a) (w 0x62c1e584a50eda 0x10dc2d68aed0a82 0x14d429880b501aa 0x218c46584ab023e))) (q (q (w 0x204c48181d30c7a 0x3514416848d12de 0x47e01488ed112e 0xa408f862d171d) (w 0x244c1cd83ab05d6 0x3fc014869d0d36 0xdec74483ac823f 0x3a3c6a28813105a)) (q (w 0x1a6c489848d12de 0x47c014869d11da 0x3546e9411f81fe 0x21fc1788aff0737) (w 0x204a1d5c0290d36 0x47c1aa84379c0e 0x3fc34e88ed0756 0x373207fc0291206)))))) (q (q (q (q (q (w 0x18b447c411f8052 0x230c6a289588757 0xa44318e5f05e2 0x1cbe178889288af) (w 0x21fa418c8611b9d 0x47e014811f08ae 0x23b222bc56d1225 0x47c34e88939cbe)) (q (w 0x23e208fc02901fe 0x39ec5324b1b8aca 0x34ea5b6c48d1c4a 0x15a448988f91852) (w 0x2db447688630ada 0x225c4318b6b0472 0xc741a783551026 0x47c1a1890b1196))) (q (q (w 0x224a07fc02901fe 0x3514178882d1bca 0x27725b6c02910c6 0x2db443f4d0b8ea6) (w 0x3fe014811f01fe 0x3fc34e896f11d9 0x123408f83551026 0xa741b440ff8052)) (q (w 0x25b415b811f9962 0x17c02d81d70d9a 0x249c58187790ee2 0x1a225b6c575091a) (w 0x12b41e784d91aba 0x24f41b484a30c02 0x1eb44b68e4f0d06 0x320432189f70f5e)))) (q (q (q (w 0x221c47143cf891a 0x2bc41b44dcd91d6 0x73c3b1801f01f6 0xa9c18d81191412) (w 0x30a414280610cae 0xdec0e683b30fd2 0x7364438e8102d6 0xfa42838e630ab5)) (q (w 0x2a5c27c84f31866 0x20ac298816b06f6 0x332c31e81cd11ee 0x7362b785770aea) (w 0x258e1de83bb12c5 0x217a0e6c1cd1b99 0x2a5e2bb81d315ba 0x36144b183cf0399))) (q (q (w 0x35406f80d901ba 0x15dc2ba848d16da 0x315a0e6ca970ade 0x15dc0e98895110e) (w 0xbac5864af1952e 0x135c06a89c30c3a 0x1a0c49e84a3124e 0x190c3d787ad12da)) (q (w 0x7360e68af1091a 0x20444058c290ff5 0x27aa3fdc3550686 0x32f24e1cc290b96) (w 0x270c47b89eb8c5a 0xda41e5801f0366 0x35fc39589e9094a 0x2f3c42c80df01b2))))) (q (q (q (q (w 0x15d40e9848d16da 0x34a411c8a970aee 0x225242cc56f12c6 0x34a442c888f1386) (w 0x2a5c2b7857703a6 0xd0c1a78b6b0ff6 0x2a5c0e6831d06a6 0x7360e985770ade)) (q (w 0x24ec2b38dc71cfd 0xbc453d47fb9902 0x1fec43e88111056 0x128c5eb84d70876) (w 0x1ebc3d6896d127a 0x12344a48d450c86 0x1a0c64b84ac8ff7 0x128c6cd87650886))) (q (q (w 0x216624684d709f2 0x10ec6f485a51b35 0x73c3ae801f10b2 0xc6c08c811d1412) (w 0x30a41428657054e 0x206c0b5837b0766 0x35406f80d901ba 0x21cc2b3887715fe)) (q (w 0x4664b181cd1cfe 0xebc63e837b1049 0x2bfc06e82f11b8e 0x371c63e411d8516) (w 0x47408c48598516 0x1cbc6a2882a8233 0x73408c887d11d6 0x35da08cc1cd0ff6)))) (q (q (q (w 0xbc4724411d89ae 0x464419885f0516 0x7c4a64119839a 0x1e3c21580df01b2) (w 0x1a0c1e584a3124e 0x1ebc3d689f712da 0x21d469e86430a62 0x2f0a397c48d10da)) (q (w 0x27dc3db894d0de2 0x37c06c87fb8c86 0x30fc2718aff14f7 0x2bc62b88963091a) (w 0x1fec3d784ef15f1 0x3743fb848d0c86 0x230c57f80df01b2 0x1cbc4b18af105e2))) (q (q (w 0x1fee2b8856b0bae 0x1f244c38dcf18e9 0x18f41758bc90542 0x18bc43a8d3d0a62) (w 0x36ec58388f095e3 0x15ac2eb87fb15e2 0x34ac42747fb8ae2 0x1fec102883310a6)) (q (w 0x4642eb856b0ae2 0xdec6744119839a 0x214c31e82f10ff7 0x46608c80fe979f) (w 0x2b7c43b89491385 0x270e2b385350ffa 0x2e7e17881bd173d 0x12344e189a90a6a)))))))) (q (q (q (q (q (q (q (w 0x31d66148e829387 0x27dc32185310419 0x31d443e856b10ee 0x21d43fe862d1292) (w 0x37ca106c48d10d2 0x190c1e587af1c8a 0x342a4a4c48d13ee 0xae263ac2f11b9e)) (q (w 0x31d41064ad395a6 0xd4c18e8b6b1386 0x8361a783550686 0x214a4e1c567179d) (w 0x39cc657856b1a56 0x20644e1884f0c5a 0x62410288331a8a 0x4640e6820d0306))) (q (q (w 0x3641e7411981fe 0x1edc3788b6d11b6 0x3224321890711d6 0x74c2ba85770ade) (w 0x14d42b5872e839b 0x7360e68adf10fa 0x714341893d02fd 0x20ac3d6837b05e2)) (q (w 0x15c445b8d450c86 0xf1415482e082ff 0x18f40e2837907de 0x223c66d8d2b19fe) (w 0x8362b5862d05e2 0x1a242a883cf1b91 0x3641ef8e4f0c02 0x249c2568bd701be)))) (q (q (q (w 0x1a0c3d78c81091a 0xf3e32187ad127a 0xf3c44e820d1129 0xf3c41b420d839a) (w 0x3fc0e6817f041a 0x5fe08c869d0d36 0x249c1bd80d51221 0x1eb46a286831056)) (q (w 0x15dc2b786431202 0x2b7c42f8b06839b 0x3fc29a8571116e 0x8360bf81190d36) (w 0x20cc43e856b15e1 0x23dc2b588f08e5f 0x30ac6dd8b071223 0x734106872f05ee))) (q (q (w 0x1a6c07f817f0c5e 0x3fe0bf834f0232 0x2bea08cc4d716e9 0x147c614417f89ae) (w 0x19542e48ba2839b 0x8943cb8b2d0be6 0x150c6a785410456 0x2294316859f0a62)) (q (w 0x15dc2b788a31156 0x27ea106c1d30aea 0x249c397c2991ab6 0x1b34341893d056e) (w 0x27dc3db87ad0a76 0x22943cbc63d0c86 0xa407f88ad0ace 0x220c2b388a50d8e))))) (q (q (q (q (w 0x3fc01488ad041a 0x270c4a488a29387 0x252607f8029115a 0x95449382a91ab1) (w 0x18f434183ef078a 0x33fc6a98d2b19b6 0x229431686c70f5a 0x15c42b588a30c86)) (q (w 0x21ac41d89491156 0x3fc01488ad041a 0x2a9c29d82b8841b 0x25263bc87710d9a) (w 0x290a3cbc6c70f2d 0x11c432849c387aa 0x11ec2d285fa8ca3 0x195c6da86511746))) (q (q (w 0x32ea521c83b0caa 0x18bc34084d7091a 0x21ac2b388a51486 0xa4456820d0aea) (w 0x34a44504a4381fe 0x24342e58275166a 0x83441d8a431476 0x159c452857510d6)) (q (w 0x243607f8029115a 0x2e8c2e584710be1 0x2cb428f8655041e 0x1dd2521c59f1076) (w 0x172c2f885f307ea 0x15041ea8a431476 0x15bc4528531130e 0xfd62cf862f1076)))) (q (q (q (w 0x17ec5de84011b6d 0x28ec1a382750be6 0x35ec2a18619165a 0x167c1fa886b034e) (w 0x22b441d890d1146 0x834317802901fe 0x36c41e589f484eb 0x15ac43588a3114a)) (q (w 0x9d445585770ae2 0x22b4246820d0c5e 0x1e5a106c02901fe 0x22b42b388a50aea) (w 0x9d607f88830052 0x138c0228d5d14a1 0x2e44256892709ae 0x24f41e5835d093e))) (q (q (w 0x15046a7896d0d06 0x14c43d787ad1002 0x15bc45286431a52 0x229c44d848d03a6) (w 0x167c3168029115a 0x35f407f82751146 0x382c0f143f5841a 0xf3c45641e38c32)) (q (w 0x9d434c88830052 0x3fc1fa886b041a 0xfd606a8c9a879f 0x1dec154840185d2) (w 0x18f41ef83ef04aa 0x1b1c67f8d531a56 0x21ac2b588a519b6 0xf3c45688ab0aee)))))) (q (q (q (q (q (w 0x3fc13a88a30c5a 0x35ac2a042758052 0x22ac452859f0a62 0x15d42bb856f1146) (w 0x18bc01480ff115a 0x12ac26043cf84ea 0x83434c8029093f 0x150c33b8dba8983)) (q (w 0x228c45281a70a62 0x130445585710ad6 0x9d431783cf10d6 0xa407f88ad041a) (w 0x1f041f48bdc8053 0x184443186550ce2 0x172420f820e81ff 0x195432b81150b96))) (q (q (w 0x8362d285a70c32 0x12341068d470d01 0x4542dc895e841b 0x19fc26b86190c96) (w 0x19ea106c20d0876 0x13dc1d38d3505ae 0xae414c8329100e 0x128c3b686cd056e)) (q (w 0x36f42d284d70ce2 0x34d213ac84b0b4e 0x1a045ee865507d2 0x9d642585a504ea) (w 0x274469a84710d6d 0x1b3415c8329100e 0x135c32a84a30eda 0x209413a843b0cfe)))) (q (q (q (w 0x83444581931a8a 0x123431a8c69097e 0x3fc34042758052 0x204c26b89d10876) (w 0xf3e246896f187e 0x1ecc26b80d51621 0x169407f8dbd0d02 0x303a07fc8630b4e)) (q (w 0x10ec2f884f909e6 0xf3c476848301fe 0x9d417f8d45105a 0x3fe0148385091a) (w 0x83a13acdbd074d 0x2f4421d83a78b4e 0xf3e34086190cae 0x23e425f820d11c5))) (q (q (w 0x35d471e40ff81fe 0x25e42568bd71962 0x1cac341893d13d2 0x64c15c8aff0e46) (w 0x35436c420d891a 0x381c57f881d0ffe 0x1ffa20fc8371a8a 0x834703841f06ba)) (q (w 0x1564203441f863a 0x3ec06a80571412 0x209442585e71c4e 0x1b22260c5a71a8a) (w 0x1843f3848714ea 0x1cfc39586ef01f6 0x156618e82b9139a 0xd7c23d82310881))))) (q (q (q (q (w 0x274c32a86571a6a 0x172c2e484c10692 0x128c1e584d70ab2 0x273437789e9094a) (w 0x212c0c982b90e56 0xe14246841f1116 0x8c625f831d0052 0x107e1e589090959)) (q (w 0x1a0c37789e9094a 0x123415c87230e56 0x9ec4d544c18326 0x8c426088968ab3) (w 0xd742944231863a 0x202441380d50692 0x238c7038d4515fe 0x8c447c884f097e))) (q (q (w 0x1a6444940ff81fe 0x3fe07f86930463 0x1834304811709a9 0x19c62e48c9289ab) (w 0x135418d837f01a5 0x10ec2d3820f022e 0x204c4e886790f82 0x182425585171c0e)) (q (w 0x19c431388630c1e 0x34e303860b17a2 0x83c416850309a9 0x10ec3e085a71a8a) (w 0x189c43184fd13a2 0x204c19484c089ab 0x2f4406988ed09aa 0x189c33889b50052)))) (q (q (q (w 0x17ca069c6070c16 0xc7426044d5848a 0x8c431389b501a6 0x34e07f862711f2) (w 0x7207fc17d041d 0x11c424385211436 0x9142fc401d88c6 0x83c6de82e904a2)) (q (w 0x8c62b4885282fb 0x8c40be85691051 0x351457f80d5003a 0x11c40be8826803b) (w 0x2d455c8d4501aa 0x195c00e884f1172 0x169c2d2861d0caa 0x381c08e843b0d02))) (q (q (w 0x7634986390c4e 0x12fc471856911c9 0x76069801d0463 0x13064468569111d) (w 0x135200ec0d3003a 0xc7410644d584a2 0x11fc37489568cf3 0x22e405a80df01b2)) (q (w 0x381c33c88f111e6 0x34c118831d091a 0x265c4fd401d803a 0x34c00e84c08463) (w 0x7434788f8803b 0x8942fd401d81a6 0x353c2a183ff01a7 0x130608e885487ff))))))) (q (q (q (q (q (q (w 0xe221ffc3ff151d 0xc743dd825d06d6 0x239c1ff8619165a 0x1a4c2cf84bf116a) (w 0x130446d8d690c5a 0x1db43a286f10d9a 0x215426b848d0946 0x222a260c01d0052)) (q (w 0x215426084bf023a 0x34c2a1411d803a 0x13dc30c85ef1a9e 0x167c316843b0cfe) (w 0x36f417f82e081a7 0x135441686130c42 0xd741a48c171a9e 0x381c40980d3063a))) (q (q (w 0x167c3168029070a 0x150a069c89710c6 0x314a260cd4f044a 0x89c1af830d05fe) (w 0x14c46278b2d09fa 0x130430986190c42 0x34ec24185f10496 0x34c2cf862d11da)) (q (w 0x7408e8029070a 0x195427b868481a7 0x1a646a388ec86bf 0x16e44b587648cf3) (w 0x150c1e58d31094a 0x18643258d4f0a82 0xd7c2f786790d0a 0x2c5233cc59f0c5a)))) (q (q (q (w 0x36f41c28aff05fe 0x353c41686130c42 0x19e418e835d182e 0x218c2cf862d091a) (w 0x23b40148e071026 0x17d233cc8970d32 0x19e406946b7848a 0x5f200ec01d023a)) (q (w 0x195432b8d9b08e2 0x16942d388330c3a 0xad4582891881a7 0x28ca08ec48d1cb6) (w 0x180471483d11292 0x2bfc06f8d33023a 0x12340148c3f09c6 0x4742948876823b))) (q (q (w 0x34c340831d0692 0x21b441988790b4e 0x351440d8e070ffa 0x30fc26b8aff01aa) (w 0x47443b40d3891a 0x186418e834917a2 0x135c069867d0876 0x18e47038c3f0ffa)) (q (w 0x21b44198879091a 0x21d443486930c4e 0x34c6a3885481a7 0x7443f84bf10e6) (w 0xd9c566401d891a 0x83a069c68d0d12 0x47630c865717a2 0x238a0becdbd02b9))))) (q (q (q (q (w 0x14a647584718ae6 0x35dc33cc57311d5 0x1b2661f88e28cfb 0x23c233ec48d0cfa) (w 0x239236cc8f70ada 0x11cc05247758ada 0x7426b867c8f2f 0x1b2624686c8914f)) (q (w 0x110c1f28ca51c79 0x153448388c71866 0x36f45f4490981be 0x20ac48485b1041e) (w 0x2bfc06a857310be 0x138c26c86351a8a 0x187432a86570cf2 0x2426313843b0d02))) (q (q (w 0x242418e820d0cf1 0x25b45e283688cf3 0x24263e987cd0de2 0x243630c864b1ce9) (w 0x2434340831d0fc5 0x2d406f80d91212 0x22e447b88e304d6 0x74246867d0cf2)) (q (w 0x229c09180290c4e 0x19f461d86d88cfb 0x1b34682467d803a 0x128c6bb876d100e) (w 0x135c33c46d9891a 0x19e601481930db2 0x238c40484e70d91 0x19f400e86790d93)))) (q (q (q (w 0x19e461d86c88cf3 0x19e625f867d003a 0x25246de81cb0dd9 0x123418e835d0692) (w 0x1b2623285208cfb 0x1f444b689791c7a 0x19f4340890d0f9a 0x2bfc40d84d701aa)) (q (w 0x123431a8d45187e 0x21b441988790c4e 0x1bb62b288768db3 0x1b6643e88750db2) (w 0x41c36c8e070ff9 0xa4a33cc01d0cf2 0x92605680a50492 0x30cc00f84431329))) (q (q (w 0x4ec05c811101a2 0x135c2d98d43046a 0x1eca36cc8c7120e 0x16c436c48a79b7a) (w 0x25b42218e3c8db3 0x243408a87cd0ba6 0x7f436c86850c32 0x241c47b84d70c4e)) (q (w 0x188416746d9918e 0x2fda167c8a71b7a 0x9d4174866b0396 0x1b646de896b859e) (w 0x135c34a86270956 0x1b6642f863501aa 0x1e2c4d984670a41 0x211451186f106d6)))))) (q (q (q (q (q (w 0xc7c36c81610fe2 0x20ac106831d064e 0x351447b8907118e 0x30fc2718d3315fe) (w 0x342106c48d0052 0x4ec05c81111752 0x5842d88229046a 0x2e416782748173)) (q (w 0x2e60b08dab0d0a 0x24343f18827063a 0x213c45c89090fd2 0x8341358e770ae6) (w 0x1a5431384ab0c6a 0x123461f84d71a8a 0x2bfc06c80df01aa 0x30d447b41118052))) (q (q (w 0x1ba43008e4e841b 0x23c4484895713aa 0x8342b988f31172 0x2bfc06c80df091a) (w 0x1b346aa41118222 0x1a540888528841b 0x14a47038c388223 0x19e434a801d0222)) (q (w 0xb3e2df8e368223 0x277c3c5820d1181 0x21945bd85bd0a42 0x34cc61f868b0d7a) (w 0x2bfc06c80df091a 0xe4c1b38e6a841b 0x25b43a287810722 0x8341e884a50eda)))) (q (q (q (w 0x24f4486420d891a 0x14843ee877f0172 0x19f410685e104da 0x159426b80d510ee) (w 0x351461f8aff1036 0x20cc43c8627091a 0x12ac43a887d10da 0xa44398e070ffa)) (q (w 0x19e434a81110c72 0x8e44d940b9803a 0x1cfa088c20f0886 0x1f8c1c983bb154e) (w 0x113632b844c8b7f 0x16fa33cc6e91089 0x12343b380df01b2 0x16b46de80fe8b7f))) (q (q (w 0x163c2f140ff8d0a 0x243406989008cfb 0xc7419386810c96 0x12b236cc8c70c4e) (w 0x1dc43c08c191aea 0x16fc23f825d04c6 0x241c46389090db2 0x30fc27184d71a66)) (q (w 0x2bfc06c80df091a 0x1c5446046d98052 0x2434344868d0f72 0x1ee6325890917ae) (w 0x16fc18e83270d02 0x138c06f80d904d6 0x2bfc36c8d3309ae 0xa4313848d187e))))) (q (q (q (q (w 0x366a36cc53512c6 0x195432b85ad0222 0xc9c18f86810876 0x4464198879063a) (w 0xe3429083670ead 0x984133873f0f02 0x2a3408885bf08fe 0x135c27180df01b2)) (q (w 0x123461f8aff1a66 0x21e44b180290a6a 0x44631386d910fa 0xe4436ccbc511e9) (w 0x1d5e378874504d6 0x1f8e47388b50eda 0xf2c00f8e7d0d01 0x128c252836909ae))) (q (q (w 0x14d4014848d0fc6 0x2c0a3f4c8b5063a 0x1fa2478c0df00b6 0x1fa64788627097e) (w 0x1fa447ac0d915fd 0x14d42df8029064e 0x444736802904d6 0x444083801d0172)) (q (w 0x2f7a088c0b9003a 0x1bc4727878b0c02 0x368435e8bc50dd2 0x1ee407f82391832) (w 0x217c313831d064e 0x30fc27184d7120e 0xe323dcc5351212 0x98c39f86e90db2)))) (q (q (q (w 0x3643dc85bf08fe 0x23c405a8d331056 0x258c29a848d1a8a 0xa47038811120e) (w 0x11942b683e4816b 0x1de43c584ad0a42 0xc9c4848bd70eae 0x2bfc2df84e301b2)) (q (w 0x123461f88f11a66 0x330a36cc26b12c6 0x2dec2cec7850b3a 0x395c6998c3f0f2a) (w 0x12341b586bb0e3a 0xc7c19389630cba 0x1b6405a47578052 0x129205ac0290a6a))) (q (q (w 0x1b9c3b280fb1cc2 0x29b23dccaff091a 0x24f463289fb064e 0xe1c71b87568fd3) (w 0xdac1b38963064e 0x1c7443d47578052 0x16fc23f82670f02 0x1fa41b3836b0eae)) (q (w 0x138c06f80d90f72 0x123461f8d3315fe 0x21f43abc9630052 0x2d629a80b510f2) (w 0xda41e5801f0f1d 0xa424687e3094a 0x21cc47888b50a6a 0xda4298877486d3))))))))) (q (q (q (q (q (q (q (q (w 0x23d40148873064e 0xa413585350b7e 0x1a5405a88eb10e6 0x2d600e80b90222) (w 0x1474290868b0b15 0x2a4c4bc80f5178a 0x19ca05cc7410e86 0x10ec3ff85ad02c2)) (q (w 0x31dc61f84d709ce 0x145c41b848d0956 0xda62b6888e8223 0xc742b9888d0222) (w 0x20743ef80d50726 0x351473b8aff0172 0x225413588851122 0x21a400e84510052))) (q (q (w 0x8444b54111816a 0x139c3ff8b9d02c2 0x224441b865d09ae 0x12ac61f831d1116) (w 0x1a544458627091a 0xd9c1b583690c72 0x3541c8839306c6 0x2bfc05c881d0fbe)) (q (w 0x22144488d451cee 0x222c44a802904d6 0x2d443481110d2a 0xa6c4d940b5803a) (w 0x1a04226843a8173 0x72c71d41118692 0x16b46e28aec86d3 0x162e1308da0889b)))) (q (q (q (w 0x1102339c4fd0221 0xf5427f847d00f6 0x15cc36c47758b56 0x244a36cc0291226) (w 0x7443f878f8ae6 0x18745a547b9816a 0x18b4339868102f6 0x3423f1c63d09fa)) (q (w 0x4fc09d87e9821a 0x21ee57681af045a 0x2d2c0c58299056d 0xf6407f854702f6) (w 0x3546fd866b18d6 0x1f8c43d88a71a9e 0x218c1c282ff0c7a 0x1ee447c85310c5a))) (q (q (w 0x204c0b284fd063a 0xa436c88ed0652 0x2d400e889710fe 0x1f8e1ae887a8db3) (w 0xa4489826b0b7d 0x1ee400e889710fe 0x29b236cc6d9016a 0x1b6473442318462)) (q (w 0x244c43f8b6f016a 0xda200ec01d016a 0x134c24e43698c7a 0xa9c527831b018a) (w 0xc6e1768dd0818b 0x36b2269c6990de5 0x62473946d980de 0x1ee631887c88de7))))) (q (q (q (q (w 0x2f423e4c6991a75 0xefc3d5487b8c7a 0x22162498c788f57 0x30ba448c3bb1299) (w 0x19744a249098c76 0x25161de8c96921b 0x20324a6c3bd1781 0xbdc702480d830e)) (q (w 0x25ae17b8de092af 0x37aa4cac2f11b39 0xbc46fc49ab82e2 0x27466d38e18936b) (w 0x230a01ec06d0079 0x30ac15148c385e2 0x44631681108547 0x292a339c62d0ce5))) (q (q (w 0xeec3a549d39b4e 0xf961de83e48e97 0x38224a7c385129d 0xbdc6ca49f585da) (w 0xea61d48d229437 0x34e2421c6311085 0x1a6c6e343bd877a 0x290e6d38b469467)) (q (w 0x2c32525c4931a65 0x369c1e64a4f8c3a 0xb3634e82cc879b 0x3fa1ffc62907fd) (w 0x2f5c0a240ff8c5a 0x29d63098dc2828b 0x1bca578c7ab161d 0x10c4a646f38c5a)))) (q (q (q (w 0x286e0b58a1a929b 0x3fa57dc0dd18a9 0x62453a40ff8692 0x2c0e31a8c7294eb) (w 0x29a429084451289 0x1bc45158979178a 0x2c163e987cf0fa2 0x31dc26b8c430e59)) (q (w 0x1a4452785b9187e 0x61451d8aad160a 0x2d345a982e506c6 0x23c457f80d501b2) (w 0x18e41778627091a 0x14a2583c54d0542 0xbbc58187590d2a 0x1ee46f388a68a53))) (q (q (w 0x261c34a884b104a 0x351429485310eb2 0x14a605a8b0705de 0xef423180a70fd9) (w 0x2f1453484250a42 0x2c143788a2b12f2 0x293c3e987cf0fa2 0x8bc1af849d0c4a)) (q (w 0x14cc3968803044a 0x2e1c02680490956 0x28ec5568aeb06c6 0x290c00980cd030a) (w 0x2c3138029070a 0x2d3415082e503a2 0x20aa582c63905de 0x6b46de882913c2)))))) (q (q (q (q (q (w 0x288c5568b0519aa 0x2bac0c283631476 0x35406c8b4d05ca 0x189c6a288f115fe) (w 0xa4150863905de 0x12fc2b688ea91e3 0x155431c82ef18e6 0x14a605a852911e2)) (q (w 0x23c64728e071015 0x21dc3fe81cf18e1 0x6b443a85651c0e 0x2bac51d8dbd155a) (w 0x3545a68a4305ca 0xa8425f887315fe 0xe1431382ef0c72 0x206c52e887d1066))) (q (q (w 0x2d429480291a8a 0x1a2430081d4816b 0x1bc4366893d01f6 0x177c290878b0efe) (w 0x83413682670bc2 0x2bfc06f80d90eae 0x195c1d341d58052 0xd24106c6810876)) (q (w 0xaa44c4813c874f 0x70c0368789021a 0x8bc11a81e903e2 0x14a61ae86850452) (w 0x25b451589191c79 0x14a452787cd0f9e 0x240424685350a66 0x3fa294c0d51ba6)))) (q (q (q (w 0x7f429488f703c6 0x75442f882b14b2 0x33d44b18d450c4e 0x123461f84d70c72) (w 0x37fa294caff01aa 0x25b43f684a500de 0x1f34231846d07be 0x2f5c48389610826)) (q (w 0x177e246858511fa 0x177c29481d51021 0x2bfc67a80d51ba6 0x33ca0eace0712c6) (w 0xa9c2a5820f0b9e 0x35040d08dbd19ee 0x7146e98de719de 0xd8c28d45299096))) (q (q (w 0x188426b82e30946 0x78c0fe8e0b01fe 0x123457f80d514b2 0x382c10741e38c72) (w 0x146e07f86190cae 0x238c2dd884b03c5 0x33d429488e50aca 0x78e7378d45104a)) (q (w 0x6a40d18de714b1 0x9b43f3806f03e2 0x201c19485bf04b6 0x23942b288e303c6) (w 0x209467a8e6f0a52 0xa46a281d51096 0x189c34a8d2c83ab 0x1a441538b5483c7))))) (q (q (q (q (w 0x9fc13985dd041e 0x1dfc3e881ef0a42 0x1f7c3418a5500de 0x374c06a895d124e) (w 0x9ce44a8837038a 0x38c3d381a919dd 0xe040de8a591bb6 0x16fe41b851b03fa)) (q (w 0x177e62e80dd164d 0x139c40e85bf0ffd 0x30fc44684d70bbe 0x2254139888f0aca) (w 0x7544458cf50c72 0xa417a81e3091a 0x19d415b41d5816a 0x1dc4366896d1c9e))) (q (q (w 0x385c07842738ef2 0x374c52d8a571b82 0x20441ad8dbb0b7f 0xb8406a8c5509ce) (w 0x217c15081c51ba6 0x123425586351606 0x31322f0c2fb0c4e 0x2fdc31285b30822)) (q (w 0x272c12384d70cae 0x14bc0f782e5187e 0x14cc2d9c0670386 0x35246dd8789033e) (w 0x12ac52d835b14ae 0x217c17d8627091a 0x204234ac2a10c72 0x12342f0869512de)))) (q (q (q (w 0x177434845e199ea 0x29543bf87d10a42 0x3541b189270d06 0xa840e28dd305c2) (w 0x177667a82fb0c6a 0x123425585b30f21 0x295c52d82a10c72 0x35240cf82fb1856)) (q (w 0xd6c6dd85330c4e 0x23a40748a588b67 0x16cc2ef8565104e 0x35246158dbb033e) (w 0xbec313835b13b6 0x139c40445b38052 0x12344788565187e 0x19dc20185448bbf))) (q (q (w 0x1a566dd8839034e 0x189c69685b30bbe 0x33d42f085dd05f6 0x49411c81028b67) (w 0x13bc05b8705079a 0x249c54a80f10ef2 0x354170836d1c2e 0x7144128a47100e)) (q (w 0x15542948e1f1c5a 0x39bc34a88e30aca 0x212c67a86390542 0x16cc45a8d2d11ce) (w 0x78c1c286270956 0x2d40ea802905f6 0x29640fe851a816b 0x23b405a8e5e8207))))))) (q (q (q (q (q (q (w 0x1d4c5044125816a 0x282c4318d45105a 0x49434c81c50906 0x137c03941d5816a) (w 0x3f40b487f300e2 0x35406c80df07c2 0x12344a48aff095a 0x240c48583851196)) (q (w 0x20b46fa88130652 0xa400e86991a8a 0x57a038c0b5112e 0x117c22d851f061e) (w 0x17c46da87c11bf6 0x1f2427984f91c5e 0x1c447c81470b3e 0x35144168df51b7a))) (q (q (w 0x120c505838510c6 0x7409280290d32 0x1c600e81d5016a 0x1ce0e2863d1919) (w 0x7ac09d806d0fd1 0x9d4114822f046a 0x18643108a750fde 0x59427e81c500e6)) (q (w 0xda414c827280e7 0x15741ef85d3095a 0x71431e848d0fb6 0x1fbc2d8827481fb) (w 0x1f0407e86190c42 0x37c03985030a0e 0x232c57f80d501b2 0x1c400e812510c6)))) (q (q (q (w 0x204c18e8d45105a 0x2d444b80290652 0x1f341e88aa680e7 0xd8c2218691128a) (w 0x16e41b482e90ba6 0xf7c3ed89d70c42 0x12b406a80d901be 0x18f42a6848d124e)) (q (w 0x740398949038a 0x225c6a2882d00e2 0xaa41e24073816a 0x34ac1f78dfb06d2) (w 0x1cc47c8cff19b6 0x744318d45105a 0xba2039c071016a 0x384207ec6110c3a))) (q (q (w 0x2444dc41478a06 0x16ac0a3815d02b6 0x6f41c080fd0fde 0x204c27e81650a36) (w 0x246431831d0652 0x27543008e590569 0x37c048847f0f9a 0x123457f88f501aa)) (q (w 0x20b42b288f91196 0x244c05a80291a8a 0x4940398903016a 0x2d40388897003a) (w 0x2b1c3a9836880e7 0x240c0e287db0aba 0x39a405a89130aca 0x182c307862d11f2))))) (q (q (q (q (w 0x7403880730c0e 0x1864342401d816a 0x2d7c148407189ae 0x17241f4865114de) (w 0x13e427985250f82 0x18f41b48a3b079e 0x1a64150862f10c6 0x21fc1c2868f0906)) (q (w 0x35144168aff01aa 0x2d400e81250052 0x215c56c80cc80e7 0x2d3c4ee8bff1192) (w 0x18bc43180d51bba 0x28ea048c2ed0542 0x1de449186f10cde 0x123454a84af09ae))) (q (q (w 0xbb431780b510c6 0x36f441640cd803a 0x282c06680dd0122 0x218c32e8073128e) (w 0x4942418699003a 0x18644c34073816a 0x28ec28f8b2d041e 0x167c048c5f10496)) (q (w 0x120c03988f90f92 0x1a6400e80b510c6 0x21fc3c78073824a 0xcb416740cd816a) (w 0x1f441c786910642 0x295427784df0e8a 0x12342578a950ef2 0x33dc1b185bf1026)))) (q (q (q (w 0x240c1cd81c51c1a 0x12ac06682ed0aca 0xa443188cb1216 0x244c00e82a10c5e) (w 0x33629a80b500e6 0x36f410786570189 0x14c41b489871476 0x2a7207ec2a10c5e)) (q (w 0x37ea092cdbd1686 0x240c29880fd0f72 0x21fc6a2882d0ada 0x218c32e84ab13ea) (w 0x23e40398913003a 0xada00ec0b5019a 0x2443e440738322 0x2d6118838c8123))) (q (q (w 0x281a066cb2b0d21 0x11c443941d599b6 0x8a602b840683c7 0x14aa118c08d0f2d) (w 0x3745ac423582ca 0x7bc1538e548497 0x98438e427385c2 0x28ec151427584ce)) (q (w 0x206c2ba88268523 0xc3e2b388768547 0x2392190c51310ea 0x127a1cdc8730ade) (w 0x21f21e6c01d0c82 0x23aa238c56b0ade 0x100226fc8730aee 0x275c2fc83df048e)))))) (q (q (q (q (q (w 0x100631e81cb0b96 0x1002277c4d70945 0x13bc1e78a3b0906 0x18f432187af12da) (w 0xa84317848d0642 0xf3e34c801d15ba 0xf3c2cf84830121 0xe1417f8add0d32)) (q (w 0xf3400e86410052 0x3a41e2855e8123 0x18f407e82d701c6 0x206a1e6c5310f72) (w 0x20ca1e7c82b0aee 0xf341e74401952e 0x2b7c2388d071a7a 0x190425582ff0122))) (q (q (w 0x742008029070a 0x24f45eb893a8123 0xae21e6c6430f5a 0x1b3419489f71576) (w 0x27da277c6430f6e 0x1bc4320848d083e 0x190c3d686830f6e 0x108c448441f803a)) (q (w 0x184c31082e28847 0x31b41158d4e8a0f 0x32041e645138a62 0xf7c1fa87b2879b) (w 0x72c0bd855f04aa 0x11341fac5310c7a 0x13f404884010ce6 0x13bc57e83cd09be)))) (q (q (q (w 0x32242388d3d0a62 0x107c0148adf0c5a 0x334256444d803a 0xfd407f40cd86da) (w 0x24420085ad0cd6 0x2bf41e684df09fa 0x11343168c8909de 0x24f431e80cd079e)) (q (w 0x14c432187ad0d06 0xa42388d3d15be 0x3fe00e841f091a 0x59407f87e31a9d) (w 0x123431e80cd079e 0x190c3d6893d0d06 0x2bf41e684df09fa 0x11c469e853109de))) (q (q (w 0xa456f862d1912 0xf3a07fc01d083e 0x35431e80fd019a 0x100424684ab095e) (w 0x2b7c2388d3d0a62 0x24f434180ff083e 0x7401486430f5a 0x3361ef8c9a8053)) (q (w 0x3f64468567111d 0x1a4207fc9a111c9 0x16e417483cd86c6 0x3542af89d70c42) (w 0x24f425684af07be 0x12b21e7c63d0d06 0x18bc14843f58aa2 0x25342228e3c8523))))) (q (q (q (q (w 0x3ec2568bd70a42 0x25b4341893d12f2 0x1ed406c84e30de2 0x30fc3db87af0f5a) (w 0x123432189f715fe 0x2e6c107444d92c6 0x214a26fc62f1476 0x2442277c84f0ace)) (q (w 0x182c3404525916e 0x29ec49345298c32 0x128c21583bb0aab 0x1eb4341848d094a) (w 0x1cbc25745ab8c86 0x24f42d5853b056e 0x1edc3d686cd0d06 0x14940e2863d0c86))) (q (q (w 0x107c4ce84a50052 0x8a22d5c01d091a 0x275c07b82550132 0x326c3db83df0de2) (w 0xc6c67b80d50c86 0x16ac44e82ed0542 0x7144ce84a50796 0x107c2928029091a)) (q (w 0x15c44084029803a 0x15c4427441f9012 0x95469545ab90be 0x22542b5888e8b63) (w 0xa429a85548b67 0x10ac3d686831902 0x190c3d7896d0946 0x7600e89f7091a)))) (q (q (q (w 0x3482014cd6b1b65 0x1cac4e686ef0e7e 0x356c07a45558572 0x64c26745bf871a) (w 0x1776563855e899f 0x355415c81990009 0x177e460838c8333 0x14c4349859f07fd)) (q (w 0x3a40328bd287ff 0x3d22f0c1cf07de 0x1a5c634466f85ce 0x1a3e2e585f88ce7) (w 0x1a560c3818505c9 0x22aa0bcc1790a41 0x162c1c8472f8aee 0x229a2c5c8c1071a))) (q (q (w 0x5723a9c63d0d2a 0x22415a4757811a 0xbd46f88dde8f1f 0x12b23cbc1c50a9a) (w 0x91c10747778eee 0x24f42dc86048fbf 0xf7c3bf89d70d06 0x17ea35cc6b90a42)) (q (w 0x19ca3f1c28b1466 0x99c460467385fa 0xca467185be84cf 0x275c2a58af68b7f) (w 0x24b434483630b72 0x1a0c31e83cf0bfe 0xf143ed43cf927a 0x68466c47e98792)))))))) (q (q (q (q (q (w 0x38c3f482d31b7a 0x16c46a942d381d2 0x1fb6115820e8b63 0xe4a3f7c5711145) (w 0x2032133c38d04ce 0x7cc6d047fb8ff6 0x33da133c58b04ce 0x16e41b185630c42)) (q (w 0x12cc302892d07be 0x18f4341893d095e 0x16e458084ac8ac7 0xe4a2c5c691125a) (w 0x181619382b90426 0xe9e0c281cb074d 0xe4c1c68367178d 0x215e24984ae901b))) (q (q (w 0x1af2446c1611b71 0x15d44514895853a 0x1cbe397886a914f 0x171a052c0870149) (w 0x373c3d945c78e3a 0x23a63168c6c916f 0x1e3a20cc57d0831 0x1ba437389cd0d06)) (q (w 0x167c289457d81ea 0x1e3e66487c08a27 0x23c614582f7075d 0x23f617b819f0589) (w 0x31ca488c2fd1a49 0x2b4c07d492385e6 0x1954627493b8652 0x8365b5820c928b)))) (q (q (q (w 0x382c6da8cd1041d 0x251e2cf86190cae 0x61c1a782f70589 0x186465a41878306) (w 0x313c40b89af10aa 0x18e449148178b3e 0xdac12e839090ab 0x252613d820e9247)) (q (w 0x20da4aec1cf19ed 0x17c34549619856 0x24f4341817892c7 0x12bc02283e482f3) (w 0x73c4eb496f895a 0x26861b886909313 0x26e6033806d0f11 0xd3c418869b11e1))) (q (q (w 0x23c60d38bcc9063 0x228a4edc4d51425 0x20424f0c8a50ace 0x22924fac80b0ad6) (w 0x2cf2505c8ab0ad6 0x22aa519cb5d06ea 0x3a417447ef8fde 0x297624a8aee949f)) (q (w 0x293a227c375089d 0x18f44074a4f839e 0x22b2407c1c505da 0x1c7a537c6930d36) (w 0x472137c26f0d76 0xd041d7411d8c22 0x29d625c88d88e3f 0x32aa53dc5c916e1))))) (q (q (q (q (w 0x24f45eb4a978d4a 0x236254ec6430f5a 0x2a744854abb897a 0xbcc5c44a9d9576) (w 0x2b4e51484a29577 0x1c7e0de828b0e3d 0x245256cc58f1895 0x1d256ec8ef0d3e)) (q (w 0x18246cc4aef8866 0x184430b8b2495ef 0xad450a86668c2f 0x30a2333c33709e2) (w 0x2cec4aa8b63067e 0x255664589fe867f 0x1b0250ace150bc5 0x2bf620580d701b6))) (q (q (w 0x11fa580c2f113b9 0xba2582c603053a 0xd4c21d405380a6 0x744444b078b4e) (w 0x2c3e3038d60961b 0x17f258ac56f11ad 0x7442345fd8c4e 0x2cee6058870964b)) (q (w 0x359a59ec4bf11bd 0xbac41888611092 0x17f2424c2a1069e 0x1e322fec2f10d3a) (w 0x184431f80b71642 0xa543b582e105be 0x6b46e783af039a 0xdc150834f0d3a)))) (q (q (q (w 0xbac4288bc9179a 0xbac166865d1bb2 0x23542ba88de852b 0x27745b542cd90e2) (w 0x21221cac2f1072a 0x2f24478897d016e 0x15c442c88dc8c23 0x17f446f88470d3a)) (q (w 0x15ac46b476b803a 0x3d406a81d51093 0x237432187b70de2 0x1dac46a862d110e) (w 0x211c17885fd11be 0x75625c801d0d3a 0x1ba44e682090571 0xe540de80d501ea))) (q (q (w 0x75418e83a516d6 0x329c46186111112 0x1a7417884b9108e 0x18bc14a41d5803a) (w 0x82600e81d5108e 0x23543168513110d 0x15bc2ba88dd11ae 0x7443888470aee)) (q (w 0x75434e84bf11be 0x75625c801d0412 0x1e42104c01d17c1 0x9425442958ad6) (w 0x25b43c586f101f6 0x38ac25643958f02 0x3a59302 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6247244621162532862840330510188548),(3,175926223011871),(4,25994340227052891329839108),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,2072663),(20,8523427185885625393239),(24,8117414157133615939717),(25,98967322140813),(26,108313439240333),(29,887308094182588581),(30,9298240002965606924421),(31,1026920227353051177),(41,9076694405056497369223),(56,9335151509363718848605),(57,1387137825644027909),(65,113260906135695),(66,4422080338314117699579800034803847),(68,188022327238678),(71,6862963503626974257287),(72,139100637429847),(76,131957436063918),(82,62870046294216368882516103),(90,35738289143861),(92,2150158270771006118239079124811820),(98,619043772641100323059314163899),(102,109409527848982),(103,12080873621),(105,945823066051963421149261996076),(114,9150553421901131186296),(117,1117010915222388856),(126,1035953270701367348),(127,1035953273654157408),(129,5132066193082557238162914932924566),(131,136900472733736),(136,77380587539282836839481501),(138,1121527164602957921),(140,762648444787387580319506604085),(142,9335183037310157815970),(143,102762384385382531685466116),(144,1441187618040832017),(146,549697367230418014353709252753),(152,62870636581021727692275848),(162,115456917283210309908570156),(163,9150598493085333971064),(169,1117024664285020201),(170,552184128157874140629813043340),(188,1860180166660776015),(189,130857387729071),(190,67101729398244386517729422),(191,18859401298),(192,68725986787381),(195,9335151485721131688099),(199,562985691710455837),(204,6247244631740855199448113017634822),(205,262473513614020486333089488900),(206,10773348927599370608644),(213,828761848849604741),(217,810742502202318980),(218,1026915284316102788),(219,1026919682362613892),(220,1026919682631049348),(223,8892159402078049992839),(224,9076883578782177681577),(230,633901773564567400001813487778),(232,1035923583082487942),(234,16980385985),(236,18790883369),(241,1026943871617998944),(253,307041168638461097597651427356),(257,1878069772278227021),(260,1139530566855147724),(262,633901773675301922483341738146),(263,102266259734690),(276,114362498449417),(280,7637672709877039988872),(282,77379554490089513994674333),(287,25635987503),(292,4868293345967529398097962876371080),(293,549486988798468127),(307,14906410425567597305909),(311,277330607474187983474303238160),(313,609123930094001808868646199432),(314,15089945617330784911409),(328,76471347307691621823561876),(330,8486159873128128258161),(335,1819486138784964626),(337,1026913084621398046),(341,76473634987712128386293907),(344,27807507699143586621923340),(345,11363685274753373192237),(352,1711436585125814325),(353,846777897163456660),(358,1117018066276122710),(359,279808000481105357465559973932),(361,69822513500178400027009160),(366,841827035181046958150090014724),(367,104465954029718),(371,2892057),(386,122113313990047287262707730),(387,238048294379556),(388,14094852772111974023247),(391,1035920281392947240),(395,9076897086833086128283),(396,14020088513050473570349),(397,127005741097110),(400,126459139391609),(412,269902967459890680502558244892),(413,11732629165626513375262),(415,5192893613642961807120188782674079),(416,869298643609600157),(418,851279847053607069),(420,1139514621251829917),(431,9335151509363181977757),(434,14610298723676822274079),(436,1040429382202810518),(446,869299742987010207),(458,23690182661),(460,29058474001),(461,1035951070872805472),(466,115465034386566285294755922),(467,633901773675301928532467572893),(468,77682560577616235778588834),(469,1139547061609234532),(476,80273342496835),(478,262474421489161483201370275844),(480,218259904036963),(481,887298196832829572),(482,896305396087570564),(483,950348591616016516),(484,124804368744580),(486,25637150830),(487,227064654643287),(489,1459221259950268420),(494,125358017388676),(498,32040297760945562395926534),(506,1540292102368976978),(511,76473745654668521815572648),(512,139099496538233),(517,15053020595190753755202),(519,923326993851793540),(521,4501514517373711433798),(522,932334193106534532),(524,250083535267882063511752671273),(525,986377388634980484),(526,37783101291024319976538160),(527,1080989265364459548),(529,3689713644246086500356),(530,23623114829),(539,1116978477548707927),(541,1153060608667254972),(543,138554573168781),(548,77380144655278989489987729),(550,8120967255),(551,1126006022332702874),(552,136901278040116),(555,1117024657037123625),(565,1585335794821341201),(568,131952670613607),(575,1032472218935060813647915925510),(590,119861130453138),(591,16644833367),(592,186923151450180),(595,3394570242119423991820),(602,75264524642103917297320087),(608,73753182891143742128267432),(610,1585320401255923739),(611,15237560094622271291418),(612,1008928926910218396),(613,1121513967375269952),(615,454892702778335240),(617,1139543211977056432),(618,1153054011597119655),(623,77380587498728999716487330),(631,126459139350649),(643,124807321944214),(647,8523422683936004055175),(653,626466878998926468306179448989),(655,9445872508951535780027),(658,131956832239737),(660,1153060608063275196),(663,136901949825159),(665,15436906723),(668,25637544058),(674,129757741613220),(677,130857387319462),(682,292766964685021220),(683,18791604246),(684,72845455265533977341075592),(688,130857387614374),(689,15238051037564222758934),(702,47832782774294),(705,227056332455986),(707,136902083346496),(708,2251609936497483573855380341899308),(709,945889562248446120852344987710),(710,17614238560735380151424580822902341649),(715,229256563826765),(716,14020088513049668362285),(717,13429734148748914294828),(718,60487033805847047212695403383126097964),(725,131956697489529),(728,1080990919531421865),(729,1080990366486700084),(730,1135039063399170220),(731,1135037413527748780),(735,792374722762038360431401541661),(739,277332120402588641210264829996),(744,131957436235982),(745,131957436039342),(746,131407076245678),(749,68727060832343),(750,74357793419942394531791014),(751,14906410421716555104300),(752,127004264505479),(759,1117025213370474616),(770,1441321209911746605),(778,63777626147688221615734916),(779,9113547359708362563741),(807,1711436584052031547),(808,1153054011261837488),(813,138555311210682),(819,4612235516959112183837),(820,15385147558008279416877),(822,28790497372),(823,2891798),(824,1108018014988288207),(825,9335174031760170688681),(826,186923755388965),(828,27917623313),(829,132506654990502),(830,13577871053491706396720),(833,3383639),(835,3416445),(837,1842020080779714564),(839,9445818460257039810735),(842,135252279582870),(855,1878069770264739893),(856,228702781161532),(857,1769950938648330244),(858,18791719049),(859,8892402629995650212007),(860,8523143412924109422614),(861,1751958533056086060),(862,1823994134176776196),(863,3318039),(864,1842008532686258180),(865,7748447747163028619411),(866,72845455256526777146785932),(867,1040437078246555688),(868,193521630584911),(869,68725986730013),(870,3547445),(871,113260906021007),(872,19948751844240868136501252),(873,3318025),(874,9445818463007295275182),(876,1040445326530781329),(877,3318029),(878,1769972931565568044),(879,1441187618913329169),(880,68725987049534),(881,1153060608666992819),(882,3350807),(885,33853944789819434383802372),(886,1035920280856076328),(887,3514649),(888,3547417),(889,139103590178928),(890,3219739),(892,3318043),(893,3350811),(894,3416349),(896,3514653),(897,3547421),(898,3547423),(900,3252517),(902,869298644079460514),(904,3547433),(905,14352044320389790793794),(906,14942340130748496445506),(907,1783483730447679532),(908,1878068121400131634),(909,1819512527466643500),(910,1842030525603495980),(911,5192893603971444569732116393509021),(912,3187007),(914,5111771392894879038909064716451988),(915,1157563657733275761),(916,1139543210634780829),(918,9187505472788638302376),(919,1080969474960465984),(920,19949416080169151068422148),(921,3350845),(922,210014909030479),(925,277331515939669825596911108140),(930,3547457),(931,3252585),(933,32040223973969267557703684),(934,3318085),(936,2990417),(937,1040432680536367254),(938,1139510222869659781),(939,67103020796430335752716433),(940,17181909173),(941,80273342496875),(942,756685010740740136),(943,1099004218328064164),(944,277330608654923736974124138512),(945,1026900988382969956),(947,35738154827798),(948,68727597662268),(951,999901932284960910),(953,210015110045727),(954,1139536613564719249),(955,549499633517871174),(957,864771401797632064),(958,1134987379439861884),(963,8389042205),(964,1080944183911415920),(966,963850593599782998),(967,633900262407243348165952659576),(968,1035908187637710950),(971,136904701190294),(973,1008886589873487968),(974,8389599329),(975,3481969),(976,68723637919773),(978,1860053722890649650),(979,810728206269186100),(980,136901815607429),(981,3911083585281550499844),(984,3121529),(985,1040435979876663446),(988,125909249466501),(989,6247244621162532862840330510475270),(991,68724980195357),(992,1117012568181407864),(996,1139543212245655728),(997,127008761233574),(1002,725166955476254736),(1003,869283249304879120),(1004,1040432680939151519),(1005,127008761233577),(1007,860289795288826018),(1009,633901773564472824409638641826),(1012,8523156959461079302276),(1014,851282595832701090),(1015,1080989267780378688),(1019,869283245211238428),(1020,1031425481885720733),(1021,1108003169030832291),(1025,125355601207437),(1030,14906410421716555104297),(1031,127006345175209),(1035,633901773859782885566607753384),(1040,711649014467035166),(1048,9335137974922249576610),(1050,968375086901174407),(1052,9335083926778918805640),(1054,9445818439364506828960),(1055,9445818464106740195533),(1056,1116968032187777040),(1057,69217792390001096586739844),(1058,18790817809),(1060,1035945570160484438),(1062,633901773084911518939671339176),(1066,139104932995265),(1067,188022595969046),(1069,66524816048159),(1070,9150242661430939549736),(1074,15053020599040051101762),(1079,73751264213560905203613829),(1085,132506655146159),(1090,188022595969055),(1091,77380587593330981445533858),(1094,626464157218677831915835392145),(1096,3689691126247949647876),(1097,136354475212887),(1098,14942159966420623998980),(1102,1080989266975072308),(1107,1026926276277436457),(1108,175934678769724),(1113,1135039062794535033),(1115,8523265057948509159574),(1117,12545173132138401669149),(1119,77378373745326614956474513),(1120,1819512527936544812),(1121,9445872482559229968544),(1122,1387164214124494853),(1124,9002857885867424759941),(1126,1116972980930379896),(1128,73752887558569537844977832),(1133,153937466695687),(1140,1139540463600836772),(1146,712723),(1150,73751596286481079238762665),(1151,1012738319093439253098075930628),(1156,8523395679381877997718),(1158,76471790025011701868167220),(1160,9445854497301805408425),(1164,1540287703248683087),(1165,18858385500),(1166,186925366042653),(1167,8389402646),(1168,1107989974287294614),(1169,175926222905385),(1170,25636610110),(1171,22951944214),(1172,6383316631413488566420),(1173,1441187618913361937),(1174,25636266046),(1175,85772041625732),(1176,563017030140919868),(1177,563017030879158364),(1178,563017030409396301),(1179,53330877587478),(1180,1720443784716410942),(1181,292763115253374984),(1182,3383679),(1183,14020088513050473963580),(1184,188022327394335),(1185,9335169515514481582200),(1186,9445872508951536042203),(1187,633901773933556344464017268898),(1188,8892168410377017901201),(1189,1157562001754161216),(1190,3689691127350883926025),(1191,76170628539842452442185758),(1192,3137657),(1193,4169428067158132654111),(1194,4612055346585738297373),(1195,9076667382909178814626),(1196,9150310206077084893214),(1197,209461327659056),(1198,1040435979876712583),(1199,67077592064092),(1200,1098981675520778292),(1201,15089828501748629823497),(1202,67074571878460),(1203,3449141),(1204,7932847631706153353351),(1205,8449478080004202184840),(1206,3416405),(1207,846783027168961058541601931340),(1208,66524816048176),(1209,23690330174),(1210,8338793068526037368872),(1211,1108012517094514854),(1212,3514721),(1213,210014305050686),(1215,229251731570724),(1216,25636610158),(1217,3449173),(1218,369332556396904484),(1219,1139536614974202029),(1220,130857387475079),(1221,53332488634448),(1222,2891897),(1223,3579060207452061687830),(1224,210015110414398),(1225,68724980154397),(1226,9445602263832808669344),(1227,3137857),(1228,3407993),(1229,1026943871618064480),(1230,2793593),(1231,66524816064560),(1232,210014103265311),(1233,68723839205407),(1234,176475643224100),(1235,1112492474403037332),(1236,869296994543542434),(1237,8892344059559383679133),(1238,136905640345652),(1239,9445872508951536042172),(1240,8120967248),(1241,262470492037476332793191841836),(1242,9445602253386978427037),(1243,9445872508950126370961),(1244,1080956829100482672),(1245,77380144655278989490192553),(1246,968383332164452484),(1247,1107986675349504063),(1248,187470759501860),(1249,1139544861513105613),(1250,1107989974287040659),(1251,175930249584699),(1252,1135043453593067613),(1253,105015844151461),(1254,3416373),(1255,9445872508950931939516),(1256,73751264213558706180432020),(1257,74357940746169512415641748),(1258,210014909112423),(1259,130857387475110),(1260,130857387475113),(1261,633898146602478980841933709448),(1263,60477502111792),(1264,1035953271506673728),(1265,4169419059958877954089),(1266,53332488618052),(1267,869294245496037512),(1268,3514709),(1269,1139537714687279268),(1270,8892199939422498881672),(1271,101166412488840),(1272,3449209),(1273,6174572552),(1274,1080990364876087324),(1275,8120885316),(1276,25636331582),(1277,25636094003),(1278,1139543212245663908),(1279,186925366001693),(1280,22817570867),(1281,1040432680804884615),(1282,131407076188334),(1283,8523224517304854429828),(1284,72846303802253867834663062),(1285,1080990367292006464),(1286,968375086901149846),(1287,118209849352342),(1288,77380144857937673180225672),(1289,8892199939422498898056),(1290,11843318662559812943920),(1291,563017031751532604),(1292,1711436584387518493),(1293,72846082535908822301819039),(1294,105565935476894),(1295,208915598639164),(1296,208915598770236),(1297,35738288988177),(1298,74357940935341591244529842),(1299,6174728262),(1300,169330361204789),(1301,3449175),(1302,3137879),(1303,210562315862086),(1304,175926222913567),(1305,8523265057948307865736),(1306,1711498158918287452),(1307,76171329727819428086251716),(1308,76171182140342292813521032),(1309,1139514621721690274),(1310,136902083264576),(1311,136901345706132),(1312,1139531116677685405),(1313,74357940782199960178442388),(1314,1121523312150986839),(1315,117658348609669),(1316,67076719607870),(1317,6510305367),(1318,9298023809294114586780),(1319,9076838520244573298823),(1320,115461750924706449433526382),(1321,3121495),(1322,3514711),(1323,1139511872942481555),(1324,9187253260762869915798),(1325,1139511872942481541),(1326,22951944211),(1327,68725987008582),(1328,208915598770268),(1329,76473634987712128990462130),(1330,186923486953501),(1331,77380144655275689210282141),(1332,22951944262),(1333,9076667380160198467753),(1334,292768064666509362),(1335,1157564208629350464),(1336,1445724208050831420),(1337,4612235516959917514800),(1338,15100371030),(1339,1117010915222290462),(1340,22817767475),(1341,9076883578784258318534),(1342,103908211294230),(1343,193521630584849),(1344,210014908588079),(1345,4612235516961058365469),(1346,75264081897700109228916828),(1347,22818021468),(1348,68725651243061),(1349,1787965337157812228),(1350,1153060608197492941),(1351,1121526064957112516),(1352,207264116285476),(1353,3449113),(1354,6174728214),(1355,72846082666534654589804701),(1356,1153054003207970897),(1357,77380550699847784177467564),(1358,876630),(1359,27918082140),(1360,2629913),(1361,68725651284021),(1362,1134993975838171159),(1363,229252738285621),(1364,14020088513049064480837),(1365,633901773675207329297907171490),(1366,1098981675520925860),(1367,6789217063577542893701),(1368,74356280539201229489848452),(1369,1040433780048076967),(1370,66497856896837421320347788),(1371,23623344225),(1372,1026940575633997924),(1373,9187586540330508607638),(1374,614092010897349642291787120760),(1375,7084360464604760604712),(1376,563017030879117394),(1377,35738289045526),(1378,14610298737421724516418),(1379,131957435981998),(1380,1711436584052219964),(1381,7121294492298605027490),(1382,33551491928950896100589612),(1383,2293897),(1384,76473634987712128721838227),(1385,1531393204271153205),(1386,2531336),(1387,1531393202660483108),(1388,14020592917858610585653),(1389,229252738228260),(1390,9482761497890326970464),(1391,131956697530489),(1392,77378373727307818400481437),(1393,9002839869819446468756),(1394,71333560125763489279221905),(1395,27985150020),(1396,136901815607460),(1397,136901949825174),(1398,1139536614974136484),(1399,9887945740058032709636),(1400,56494725384532895409240162831769321476),(1401,18858262596),(1402,1751936540138848260),(1403,9039760383413524357277),(1404,27985150034),(1405,436899747228958751),(1406,262470492037476332791379714052),(1407,712726),(1408,869299193432580246),(1409,1139547611097522360),(1410,126034206340910397685915654),(1411,9445872508950931841197),(1412,216195324652584968),(1413,23623114781),(1414,139102583685172),(1415,134702926594214),(1416,6174687254),(1417,1878069772278186061),(1418,1035945570160263209),(1419,1107986675348791319),(1420,9335137974922450845856),(1421,1117018059967438951),(1422,68725986787357),(1423,8120885270),(1425,869296994543485073),(1426,16980295843),(1427,25703407638),(1428,846777897163235461),(1429,1108012517093662791),(1430,9445872513900143747260),(1431,9003042556540749947013),(1432,1022420481855627428),(1433,1022418282630906004),(1434,1153054011731746992),(1435,127008761372838),(1436,127008962699430),(1437,1026938374059925590),(1438,123709420404822),(1439,1040432680938946695),(1440,9261364533069014925476),(1442,229256563884124),(1444,8449437547608159789189),(1445,1108016912322150575),(1446,1107986675551035542),(1448,1040435979876712623),(1449,1040435979876737174),(1451,9445602261634188050582),(1453,562997787680579615),(1454,7121280983148990349448),(1456,68725315698717),(1457,633893309312739995191319216287),(1458,10470203527),(1459,68009198557732751103205526),(1460,1099010815599329485),(1461,1139516821281816738),(1463,1117019159479066665),(1465,66524815949855),(1467,12544921009180457697362),(1468,7121289990348714803263),(1469,123314603042287727034376258),(1470,1441214007528095785),(1471,29058473989),(1472,3023129),(1473,968373436358566035),(1474,9150454357554480742416),(1475,6510305342),(1477,118210453479583),(1478,9150553440594842026014),(1479,136354743590953),(1481,23623114843),(1482,18790735891),(1483,1098984424568430756),(1484,6510313534),(1486,307041168527758110209454997532),(1487,68915892971991016540569769),(1488,9150589481488032718968),(1489,981897982156210240),(1490,62870636594536924620849285),(1491,7674638256169058181253),(1493,1107991623957389462),(1494,193521630584909),(1495,25636069407),(1496,1788082988123496479),(1497,193522435891280),(1498,1711436585461653564),(1499,1711436585461653596),(1500,1098981675319459988),(1501,1098984424568430740),(1503,1135025313731870844),(1505,18791047173),(1506,18790817797),(1508,139101174407316),(1509,26125523829298031266073451462563738204488008253444),(1510,139101174407332),(1514,108312969494662),(1515,3129451),(1516,25636118587),(1517,130857387704535),(1519,1720568579890094159),(1520,981902380337037398),(1521,193520556695567),(1522,9076766462650535428255),(1523,1441220604597854239),(1525,186923150925843),(1526,210014304886863),(1527,175926222913583),(1528,32988905898006),(1529,968380035508904086),(1530,6789217067426034811013),(1531,626471413061253001856599474333),(1532,8892371093253319286929),(1533,8043748802220791185540),(1534,991240),(1535,1098981675319500948),(1536,25300836444),(1537,76471568700152851159310493),(1538,8120967260),(1539,14832050273),(1540,9445602263833614090399),(1542,614081130122138649675026276472),(1544,68725987049532),(1545,563000535318749215),(1546,208919893876828),(1547,35738154868767),(1549,35738289143830),(1550,35738289143816),(1551,14020088513049064382509),(1552,6510067741),(1553,8228216242957416915008),(1554,8389402686),(1555,193522435891229),(1556,1085473625552068770),(1558,6510215176),(1560,1153058410314866869),(1561,1080983771162443888),(1563,42041825443638678169279933591151755396),(1566,60477501997087),(1567,6510313554),(1568,563017030140698653),(1570,57430876234641815261855886),(1571,549501283859177564),(1572,72845455265533977341075596),(1573,14020088513050138124341),(1574,119861130453143),(1575,9445872513900143747292),(1576,9445818459157528420528),(1578,436899747228958742),(1579,1026919682362253364),(1580,131404995559591),(1581,12818587740),(1582,1720437186975244319),(1583,9150233644884560715857),(1584,1720563081526566943),(1585,604183654732200676539210301572),(1587,9003096601389706944685),(1588,1153058410180960440),(1591,1121526065091354820),(1592,6678478045741919027240),(1593,1139547611433148600),(1596,188022327492639),(1597,477902286077402023408285507729),(1598,1153054011597529264),(1599,68727597809726),(1600,991299),(1601,6789217067426303516838),(1602,3547158),(1603,186923486838813),(1604,1080962877890699316),(1607,15100198979),(1608,68723839320093),(1610,130857387729111),(1612,991254),(1613,66526292525078),(1614,8449559153044570308740),(1615,126459139006531),(1616,62871263855893024783581320),(1617,11363757359288130379812),(1619,9445746381769663594653),(1620,4501446951832616607794),(1622,131957436178606),(1624,2785347),(1625,16710893635),(1627,22951944259),(1628,8120352776),(1630,1099005318040944804),(1631,229252201357362),(1632,68726725247058),(1634,60479649742910),(1635,72845344589573134576918664),(1636,1153054009650970799),(1638,1099008066954502340),(1639,129757741613093),(1641,1040432680335081607),(1643,1107983376009314367),(1644,1040432680335081608),(1645,1099005318040723589),(1646,9335137994716412084412),(1647,968378385436033174),(1648,1040432680939102358),(1650,131957435982001),(1651,1031425481885646996),(1653,169328817692725),(1654,125906229469332),(1655,828755251310133381),(1656,210015110439015),(1657,131957436039345),(1658,139104932995241),(1659,1040435979876712614),(1660,8389492833),(1661,1585320401323008069),(1662,1711473419906539573),(1663,127008962560169),(1664,8389509217),(1665,9445872506202622533789),(1667,66526292484127),(1668,25637544061),(1670,152464114477142015958780054190553332850734),(1671,186925366124631),(1672,8188272750),(1673,8389599342),(1674,828759099802157065),(1675,1237113),(1676,1122425),(1677,9076838540037124497529),(1678,1031430430090764457),(1679,6789194547778630516869),(1682,1153058410315161784),(1683,131957302001805),(1685,1080990919531282601),(1686,140754200461481),(1687,8412679160296561352741),(1690,1008926177124515936),(1691,1153060609002946765),(1694,1080990365681393766),(1695,1387164214124494889),(1696,828759099802173573),(1698,712735),(1701,1040455773166313607),(1702,1387144422915194909),(1703,73753182891143742128226472),(1704,30226355566147163803279364),(1705,130857387729065),(1706,1387164214929825837),(1707,5132068673496698176017451693080732),(1709,1107983376008601623),(1711,1108012517094375559),(1713,15089914069593136472110),(1714,68725986828341),(1715,9076667380160198443158),(1716,1387144422915153961),(1717,13221437527),(1718,72544072604061986840633494),(1719,1112492474403037348),(1720,62870046285209169761992837),(1721,25636085819),(1723,6510313559),(1724,14610384314611744227394),(1725,1139543212245418148),(1728,1319609671501783044),(1729,77378373745326615896096930),(1731,73752740007131645353918492),(1732,8892344059559182352544),(1733,981897982156111924),(1734,855785095411523719),(1735,1135026966690889852),(1736,1035947774888738918),(1737,8855162322339282550812),(1739,1585329197751697425),(1741,981897982156013608),(1743,59243416400319521383055493),(1744,14905446628856040955950),(1745,6198808639032118452264),(1746,1878099459092267090),(1747,1098979476296196244),(1748,828758550046343303),(1751,1085468676608802961),(1754,1085469776657326242),(1757,125906699329705),(1758,105014904504479),(1759,9335047910077265846336),(1765,633901771793504323591621427362),(1767,106115691282594),(1769,1080990916511342742),(1770,7305671841799350550630),(1771,1040435979876712617),(1773,855785095612850311),(1779,1008893737839919200),(1780,76473450434699699634307231),(1782,762659319474213650280250384388),(1783,14094753691269427855407),(1787,633898145016045481903791554720),(1789,1116980128896811128),(1790,74357793383910846921818278),(1791,114362497957957),(1792,131957435982015),(1793,74357940746169512616968340),(1795,6510272541),(1797,1139536614974136489),(1799,9076883578784056729766),(1801,58337681405931764137042065),(1805,68725986967574),(1806,9297974251003831173244),(1808,132506520756388),(1809,1008892086827352157),(1813,127004733988935),(1814,1121523312150986902),(1815,129757741392005),(1816,1878034033519403013),(1817,135805055565988),(1818,1134994527406293116),(1820,309517049787010571166598676524),(1823,68724979900438),(1824,169882935771165),(1825,1153054011597365424),(1827,140754200338601),(1828,101166882300067),(1829,1040455771085996201),(1830,8855477612800938156182),(1831,1032472218935060809799423901702),(1832,1441214007528112145),(1833,762659319474267695125717385220),(1838,1585455091833036879),(1842,828759099802157201),(1843,8117288054694178029629),(1844,136350046027863),(1848,18791194655),(1851,62128916865041),(1861,127008962388143),(1864,9076879075184429351078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695797 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25e0ab845d012d 0x3b466f81e105c5 0x29ea0abc63f1b7a 0x1d820f0c63b07d2) (w 0x31a289c25f04c2 0x31e24c82a901ce 0x305a2fec6a11079 0xcac1c546118652)) (q (w 0x5c41a083b08d3b 0x20f605b80f08ed7 0x28e2428c2f519b1 0x2b642a2402f805e) (w 0xae415a818b0c02 0x13c454a48598656 0x6140c4855e90c3 0x211c31d83eb11e3))) (q (q (w 0x27761458e4892fb 0x1d7256cc97d10a5 0x167c4744b218ada 0x18b42cf854891d3) (w 0x128a2a4c1890306 0x18bc4b04b438922 0x1d8a4b0c837069e 0x60c3af4b478aca)) (q (w 0x7fc2a185b50312 0x196a0ffc1890306 0x18a40ff475f882e 0x742b58ad8969f) (w 0x5400c800f119a 0x190c5a287ae95b3 0x12a41e58544968b 0x60c3d7896d16ab)))) (q (q (q (w 0x213c2728b450b1e 0x5400c800f119a 0x23343218ad910ce 0x213e00a8019001e) (w 0x213a56cc4e51689 0x3c00c88cd0ae2 0x12f43c6484f802a 0x3c00c801d16b3)) (q (w 0x4525a7cb4f002a 0x159442986350bba 0x175c4278b4f0ec6 0x61400a800f0032) (w 0x212a2eec2050312 0x16aa2eec5dd097e 0x163c53041ff83fe 0x213e13683928b57))) (q (q (w 0x6142b58b3710a5 0x3c2ee88cd0312 0x23c259bc0150032 0x7fc42986071bfa) (w 0x6240c285d70ad6 0x3c2ee88cd040a 0x62600e80150032 0x163c21f8e670cc5)) (q (w 0x3b41bd82e883ff 0x2cdc3c645dd8c7e 0x6400780150312 0x214e07681248313) (w 0x18dc31d82951199 0x2cde51b8ab88c6f 0x1d745a7c56b1ba9 0x6241e2899f04d6))))) (q (q (q (q (w 0x15ac1b4879096bf 0x99c3d382a109be 0x135c4d987150422 0x14745c9877d08ca) (w 0x25e455b8bad0a42 0x190c3db87b50e8a 0x12dc2828d350d5a 0xd9c1b6882101da)) (q (w 0x1d6c2eb8b5f06d6 0x10541e2841b0772 0xe140c483c7081e 0xf1e31f84bd119a) (w 0x157c2ad82510ba5 0xf141e485d709bf 0x141631b8189082a 0x18a45a34295852a))) (q (q (w 0x105420d82950f82 0x14143c88189081e 0x244434b8a368eb7 0xf0c1e485d7168e) (w 0x1e4431b83c71746 0xa543e0875b0a0a 0x624207841b082a 0xa5628287911642)) (q (w 0xf1e2eb8571166d 0x15c41e386311571 0x18de03c81368a0b 0x23323adc629146d) (w 0x15cc3b149118aee 0xf242eb82090eb6 0x103c20a82950786 0x244648881890836)))) (q (q (q (w 0x2ae43ad8b4f1199 0xf141e183c90bae 0xa5410489110eba 0x62420a840f0836) (w 0x233431983c69223 0xa5410483c30792 0x62420a840f0836 0x34d42728cc0878f)) (q (w 0x14d42c883c7097e 0x2f8424682ad1222 0x106c14a82090efa 0xf1e0c48415081e) (w 0x15943c8863509bd 0x175c104875b0ec6 0xa541e283c30792 0x62420784150836))) (q (q (w 0x233400e85048c67 0x2f841e183c90c66 0x103c20a841b052a 0xf1e1e387a70312) (w 0x101a282c47d080d 0x10d40d98633805a 0x10d651b8541045e 0x25523b1c0650149)) (q (w 0xa443554911866e 0x89411786d48523 0x1a84692495583fa 0x2cde31c82f31643) (w 0x83a5a3c2770681 0x25c25a7cd67054e 0x1f2a110c2210432 0xa9c6eb4b5f8a62)))))) (q (q (q (q (q (w 0x2db617881c516ba 0x4de05b80bf026d 0x4625b8c3370571 0x46625284a30796) (w 0x21625bac6291979 0x1edc3d786cd0d0e 0x18043018a8290b3 0x24442ff86669507)) (q (w 0x10bc44846679506 0x4ac2548beb00b6 0x27a407a8bc501f6 0xae2380c6ef0e02) (w 0xeaa109c2150426 0x25b468743ab8c4e 0x2c4e3268b129713 0x390a5c8c98d0a45))) (q (q (w 0xf9c0084b9b8b52 0x2b4455943e797f6 0x18ec70589770f4e 0x18b42988cdb1a96) (w 0x25de44e8c890b66 0x2c344bb84bd112d 0x9541074ab38bae 0x226425e8b0c95a3)) (q (w 0x12062408c489747 0x2b425d4c2150719 0xc342fd85f90466 0x151c21c802e95a3) (w 0x35da017c1a90a86 0xd041d94bbd89ca 0x13942468afa9783 0x12f45de888895f7)))) (q (q (q (w 0x30425e3c8971746 0x172c54d4bcf863a 0x1f321a8c34106a2 0x114254dccf115f2) (w 0x31a2228c897178e 0x2d1c45f4bc78c52 0x2cac25648bf95c2 0x11ec6284b2b9302)) (q (w 0x9e45b581cc968f 0x16862d08ccc839b 0x12da337c66f0a45 0x2e425e8c0ed0c7e) (w 0x2e4644584d708c6 0x2e425e9c99d1239 0x32143e345278a4e 0x149c2284b918cca))) (q (q (w 0x2e8c4d888968a4f 0x2dac44349b18cba 0xd241af4bdd8d36 0x1ebc4b68c870ffe) (w 0x24342e583cb0c86 0x14d4316859f192a 0x25dc559854d106e 0x225c58684b91116)) (q (w 0x222a486c65d1746 0x1ed44bc84b91616 0x7041a487ff0c86 0x3f41f58c570c76) (w 0x2e8c44b8b0d12ee 0x1a023ffc8370cba 0x225a559c6850bca 0x2fa632e8ba3180a))))) (q (q (q (q (w 0x71430c8ab313ad 0x2fa426b87db0c16 0x1ffc1f58c5712ee 0x2e8c44b80fd161a) (w 0x12e444547ff8cba 0x362a3ffcb0d0ffe 0x17ec6648527128a 0x1a6c0e68bdd168e)) (q (w 0x25dc3ff859f106e 0x19745d18897161a 0x222c23189b08a4f 0x2c343ff89770f92) (w 0x251632e8ba3112e 0x2f4408d83ed186d 0x105c28480ed02be 0x1a4208dc63f092e))) (q (q (w 0x46c40e49b186da 0x190c3d6893d1362 0x95c12a88691c5e 0x243444785d50ade) (w 0x149c441862d082e 0x167c4a285f50b72 0x225c58689770ffe 0x25a208dc65d1746)) (q (w 0x27f43d381df03ca 0x2f4430f84990c2a 0x167c717883701da 0x2e8c44b8b0d12ee) (w 0x26c20efc7ff0cba 0x21a40ef881d12a2 0x78422f888f0ade 0x46c1f38d8b08b6)))) (q (q (q (w 0x16e42938883106e 0x1ffc2cf89450bea 0x2e8c44b8b0d12ee 0x2f9440e411b8cba) (w 0x190c3d6893d1362 0x14c42ea825104aa 0x10344e186130c42 0x25142fa85b90236)) (q (w 0x25dc3ff859f0c5a 0x19745d18897161a 0x223a08dc5271106 0x21a4260856f0a62) (w 0x2e8c5b9889683bf 0xa9c0ab881d0cba 0x96c0ef82811b6a 0x167c29388830236))) (q (q (w 0x20dc4bb87ff0c5a 0x19745d18897161a 0x55e34d81cc8237 0xfac29882510abd) (w 0x7362e885d30c76 0x1fe1eb807f0881 0x214a0efcbaf1599 0x1a45d2425782c2)) (q (w 0xaa407382e487af 0xd041d644c18c7e 0x2c8c1a08ab48a4f 0x28a453245d184ee) (w 0x25b43c586cd0f4f 0x9542e947ff8f02 0x1c8c49e8980906f 0xc3411387de90a7))))))) (q (q (q (q (q (q (w 0x28fa3efc1e7044f 0x6940e282ed155e 0x1d8e23e876290d3 0x58459183771889) (w 0xba4367815886ef 0x2a2a367c2a7021e 0x2242441c0d701b6 0x223e25284a30856)) (q (w 0x243631e83ef1abd 0xb1c16888370ab9 0x2516150863d018a 0xa8416382d70d85) (w 0x5ec12a82e88d87 0x25124a8c63d0396 0x1164186801b16d2 0x14c431e87cb05d2))) (q (q (w 0x126430d86310542 0x251624d80c3017a 0xa8418682d1058d 0x16d4338801a85a3) (w 0x25a62a385430872 0x3145a98347057a 0x80431885310c7a 0x126c06184990c36)) (q (w 0xb444a2855c818b 0x14c431e80bd018a 0x2da400d40c58c62 0x1f2c2ae8459158e) (w 0xa8406286250cb2 0x81c318863d0a62 0x2d4c15f896885a3 0xc5416886c3016e)))) (q (q (q (w 0xc5c32b83110cb2 0x18f410080c50c4a 0x31631882a10a62 0x18943af83f709bd) (w 0x8cc2d182cb017a 0x6b44c385470a86 0x14c431e81cb041e 0x31400c86310542)) (q (w 0x150c2d18836817b 0xba4172820f057e 0x18c415080b712a2 0x1f2c22c80c50032) (w 0x18f429880bd0aba 0x150c11982ca857f 0x6a168c631035a 0x28da188c9c30caa))) (q (q (w 0xc4432d841107ee 0x383c4a880c30c4a 0x116415f82d1041e 0x31405e87cb0aba) (w 0xa84298863d0032 0x73c20a40bd8c62 0x1ee4558855f09be 0x2f415085310c7a)) (q (w 0x316298890c8187 0x2f406280910f19 0x24629887b905da 0x60c0c488e910bd) (w 0x167c1e18540857f 0x2443dc80c3018a 0x2f43188531057e 0x30e15f88668123))))) (q (q (q (q (w 0x6140e787b90789 0x14c431e855d0ab6 0x24341e14311817a 0x6b416885470072) (w 0x2f431882a10a62 0x1d6468888cc85a3 0x137c2a0864d0bca 0xf1420a83c30efa)) (q (w 0x18c4298863d018a 0x24418885b9017a 0x326a048c5310f72 0x1d644318c7f1ab6) (w 0x30c2a185e507be 0x62442f884711e2 0x16e40488183030a 0xa84298863d0622))) (q (q (w 0x18c463340918c62 0x3161e387888187 0xc4631e83f31abd 0x441a385c90b69) (w 0x2f541ed82cb0a86 0x18c429883c30072 0x12e456c879a8073 0x1df43ac88cd062b)) (q (w 0xa543c4859f0bca 0x151c2a081b10b1e 0xb441078a250072 0x157c2ad88f10396) (w 0x2f431882a10c7a 0xfac29880910622 0x62442f40398122 0x2f624b8a628123)))) (q (q (q (w 0x18c40d683590595 0x196c20b85d2852b 0xd1e31e8a4e85a3 0x373c38681ad172d) (w 0x3bc59f43db8c62 0x32406580c487e7 0x126e00e887088b3 0x204446e848d1221)) (q (w 0x7446f465b922a 0xb7c15082fe8d87 0xa9c4e5475f85d2 0xc0e18183388f13) (w 0x6c416382a5078d 0x1bca19cc2c30c62 0xbc453541898312 0xe2c10c86628de7))) (q (q (w 0x90c4c0438b865e 0x27042524837924a 0x23a62e880ac90bf 0x24204bc253012d) (w 0x11c469e42538a92 0x61e317818688e3 0x2bba2a4c6270ce5 0x277404842238446)) (q (w 0x23c61bc8b008ce7 0x23f24a2c62d1385 0x61c41848fd8696 0x20c617e89ec830f) (w 0x2f924a8c6391575 0xde41ed49698c7e 0x253e0ea894e87b7 0x251a443c69b110d)))))) (q (q (q (q (q (w 0x1a6c10649478312 0x205e3148816841b 0xc0a4bbc22715a1 0x16042e343038afe) (w 0x261e6d38e028b8f 0x2e7a092c1610249 0x1a9419f49c183fa 0x17460b685d0867f)) (q (w 0x1f8a139c9ef04e5 0x62408147e38d36 0x146e0c4851a8207 0x144a38fc2f10e3d) (w 0x23ea0fbcd0d03ee 0x2cd2289c9050ace 0x26a464149c38d4a 0x71440783751b9e))) (q (q (w 0x2c9c49249cb8ce6 0x22042bb891493bb 0x2646ff89f693db 0x275c13880c500ce) (w 0x14941f781c71406 0x244062806712d6 0x272c29241c785ee 0x2892514c2f7144b)) (q (w 0x71c00982f71086 0x22cc5e9841e8027 0x15ac4824843803a 0x23f4478820e949f) (w 0x32442186311a3a 0x71c1528013016e 0x25ac51440138122 0x4e048801300da)))) (q (q (q (w 0x2dc1d48d410189 0x71431e8dd3194e 0x71e04885250a1e 0x11e434580cd080d) (w 0x38bc1e98a390e9e 0xf2c00e801f00da 0x326a066c5350776 0x1edc37880f7129a)) (q (w 0x1ebc4b684a30856 0xa964fb848d0c86 0x2d9c414856b1055 0xeee06e80911c9a) (w 0x34405780b7054a 0x25b4251842b019a 0x27dc24686430f5e 0x4c06781c70a6a))) (q (q (w 0x30467b40cd85e2 0x7142d8890d078a 0x2442988cff1c9a 0xbc406a83ba819f) (w 0x190c3d68683124e 0x15ac4ff890481a3 0x740688b7713ea 0xbc406740d1891a)) (q (w 0x4e2068c96d01a2 0x33dc0b88ca7072e 0x107c06280bf0182 0x24742878a07038a) (w 0x24406888b30a4a 0x33425184d705e2 0x12344b6801d0026 0x2db40d08dce8027))))) (q (q (q (q (w 0x1b401e852519b2 0x24400e82f10026 0x2caa009c999019a 0x190c3d68683127a) (w 0x11c44f685310c7a 0x123400e801315be 0x190c6b588588027 0xf401c8c88807b)) (q (w 0x2b7c238801d13da 0x2452060c0130e5e 0x22cc01c80cd949e 0xa646b640d1803a) (w 0x37c06c8e4f038f 0x33fc1ef84b101aa 0x34444c8e71105e 0x233c45980cd0a6a))) (q (q (w 0x1edc37887af091a 0x7432187ad0d06 0x393c0e3881e81a3 0x35406f80d901ba) (w 0x1ebc246803d163e 0x34429a8c810c86 0x282a0e3c0130182 0x30406881c7007a)) (q (w 0x37c58f403d8026 0xad44fb853b160a 0xf43f7832b0572 0x1ebc3db86cd1902) (w 0x4c06080d10c86 0x149406a831a8027 0x1eb4341889d124e 0xf600980c10c86)))) (q (q (q (w 0x33b41a28da908b1 0x16cc0d38dbb05da 0xa40e3c09113ea 0x1ebc4b680d1123a) (w 0xf406080130c86 0xaa466d80c48053 0x24346b6860f054b 0x71c2988029103a)) (q (w 0x247458f80d501ba 0x34432187af12da 0x4e01e80130182 0xa66e782f11bad) (w 0xf614582f103d1 0x19641a08117089d 0x3461ea85a08183 0x45e001874b13ed))) (q (q (w 0x128a0e3cbd712dd 0x1ebc4b6848d09ba 0x2a0c48843978c86 0x13d428182348777) (w 0x24f41fa8980846b 0x37458843f58d06 0x22bc6a2894e883f 0x224223cc01d0bae)) (q (w 0x36406f842b004a 0x3d425184a501f6 0x1ebc378896d091a 0x143e29a86430f6e) (w 0x2cd2292c32f1255 0x329c40545a19a12 0x13bc3d7896d123a 0x4c352801d0a26)))))))) (q (q (q (q (q (q (q (w 0x16ce321850f0642 0x3f450d841f104d 0x13bc24684f10cce 0x17ec2c7801d0a26) (w 0x1a9428783210516 0x16cc2b380130906 0x3f4653880881fb 0x4c35285b30ace)) (q (w 0x3f6287832109de 0x3dc114c3cb0451 0x190c3db86f113ee 0x102a20fcc9b07be) (w 0x36434587310b06 0x16140fc8c4b01be 0x7e6345840b0afe 0x1edc3788bc313ed))) (q (q (w 0xc240fc45838c86 0x123458f85831626 0x24f434187af0d0e 0xe5c64f86430f5a) (w 0x143c28980fd13c2 0x15d444040fd803a 0xdf428a41f991f6 0x5c41a88a970766)) (q (w 0x17ec21e85a90822 0x4c48e847886a3 0xdf632187af12da 0x205223cc2331329) (w 0x11e42db83511302 0x17ec287801d0956 0x1fdc07e86510906 0x16e4630838506fa)))) (q (q (q (w 0x4c352828b166a 0x190c3d6893d0d06 0xe9443343518a2e 0x123400e8351030a) (w 0x1eb449e868301fa 0x80c0e341858c86 0x7e41cb864d0612 0x123400e818506a3)) (q (w 0x1ebc07e854d0a1e 0x190c3d6893d0d06 0x312c191829e830b 0xc1214fc64d1442) (w 0x166c10c821f0572 0x1c6408b829f0cbe 0x1c4c38a83c10f2a 0x1d1445188f31af2))) (q (q (w 0x2be434387b70d9a 0x1a0c184864d0406 0x1ebc1cb87ad127a 0xd4208bc48d0c86) (w 0x1534287848d003a 0x24f434187af01fa 0x274214fc6430f5a 0x1f6c0e0860b05da)) (q (w 0x165c0e341c18c7a 0x153424683970612 0x24f434187af01fa 0x27ea0e3c6430f5a) (w 0x226410882b71182 0x37c18d8a090d7a 0xf4429d80d501b2 0x1edc36689f7083e))))) (q (q (q (q (w 0x233c4878867127a 0x1eb40e28d07105e 0x71c457801d0c86 0x3f40098483003a) (w 0x45a0e3c29f030a 0x6140e388fb1172 0x143c00985d7003a 0x312009c0fd0a9a)) (q (w 0x139450b40fd8022 0x71e3508c30822f 0x20604085a90881 0xa7e1758dcf05c1) (w 0xc164568013113d 0x151a1a8c3370569 0x1ec3b1437d87b2 0x107e1798a66874b))) (q (q (w 0x235a220c05f01ed 0x145625c8479803a 0x337a29dc4471301 0xa24732458381de) (w 0x16a64a8882e8b0b 0x291c16982f51bad 0x36f43fc8b6485a7 0xb9441781d113a6)) (q (w 0x35406e8921169a 0x16ce01c82a110ce 0x16a606a80dd0b51 0x1d6c00684110939) (w 0x21ba208c61f193a 0x7a224ec2a105da 0xbdc0d38d1d1352 0xbc44e5851285ef)))) (q (q (q (w 0x197e3508d2c8cb3 0x2382333c06d1a3d 0x2382397c927097a 0x35425e8951154a) (w 0x1cbe32f860f0e5e 0x1fd41b182891c25 0x205453f897b0682 0x2954273877f0fa2)) (q (w 0x16a44938a950d06 0x18e417a88670de6 0x2d72379c4bf11de 0xbc3be81c300ce) (w 0x1bcc31082a9054e 0x23ec25e862911c2 0xbe48a82f50aca 0x188415389a91c95))) (q (q (w 0x11b435c46f385ea 0x2efc470806f0fea 0x9f406a8b5d1a82 0x375c0148ce106ea) (w 0xbc48281c50de6 0x12fc4778867122a 0x25540dc402f85ea 0xf6145803d1a82)) (q (w 0x373c07989551a29 0x139c37888150e3e 0x219c3978a950ef2 0x23842d484bf11de) (w 0x182c725803d097a 0x71c32f860f0516 0xbc35086391642 0x28ac48c402f85ea)))))) (q (q (q (q (q (w 0x331434881f70f9e 0x38b44828acd13be 0x23bc43388cf121e 0x5e2079c48d097e) (w 0x71e37386f10f16 0x16a63bc878b1cb9 0x1b445758d3f1131 0x190c0128917111e)) (q (w 0x1a443008363094a 0x29a452a87d117be 0x111c23387650f5a 0x233c2908179088a) (w 0x5e62d486cd091a 0x38b444c8d3f1101 0x190c4a6891715d6 0x1a241b18601094a))) (q (q (w 0x11142258905198a 0x24f44f88a691232 0x1dfc3c1896d0d06 0x16a436681790f02) (w 0x245a0bcc48d10ce 0x127c2d4c4bf0026 0x1ae65bc86908cbf 0x2242379c1a903e1)) (q (w 0x3d446d8bc501b2 0x1d044b68a93094a 0x29a2397c48d0e7e 0x1ba43b88bc5077a) (w 0x26cc0e38bc4877b 0x11fc6b4888f063e 0x248c1de89cd12da 0x23d427180df0e5e)))) (q (q (q (w 0x123461f8a4b15fe 0x23bc467890f1132 0x16cc57f43bd8b52 0x2cdc45783bd05de) (w 0x15a448a88fb0c52 0x197c31c88810ada 0x71c0bc80fa877b 0x2bfc06f80d511ea)) (q (w 0x1de20bcc5a911de 0x102c4b7868b16fe 0x292c57f84e302f2 0x1234467890f187e) (w 0xef444085a911de 0xef61ea8504838f 0x31ea23fce071029 0x1aac6964505863a))) (q (q (w 0x23ec31481c70b52 0x71c32f802f0cbe 0x159452289048b67 0x197c43389150b66) (w 0xc7c07945b3838e 0x84438a88c1016a 0x3542718a5902f2 0x351457f8c3f105e)) (q (w 0x219c467890f1496 0x197c2d488ef091a 0x3ce2d985d7038e 0x71c079802f115d) (w 0xbc32f40f38cbe 0x7dc1c7402f838e 0x92c3a284670ca6 0x1364271898f06da))))) (q (q (q (q (w 0x249c62a882f0ef2 0x2ffc06a8e35063a 0x175c24688cf130e 0x1b447788af0b66) (w 0xbc31c806f0fea 0x243c2d48ba305f6 0x71c32f80f3135a 0x5e4064847e82f3)) (q (w 0x2e8c03680670efa 0x23bc32f80f3038e 0x387440a41798b52 0xd8c0e18b9909ce) (w 0x16a4477892105ca 0xa8431c81c705f6 0x11fe32f80f31746 0xc4c01a81770275))) (q (q (w 0xe0c2038daf068a 0x14bc0e181bf143a 0x1df471a8ab108c6 0x20543bf80cb0a42) (w 0x249c26b84e70d06 0x11fc06a80b718aa 0xbec2d9848d10ce 0x2e8c150863902f2)) (q (w 0x3cc2d488ef005e 0x7da01ac1c70cbe 0x26c45d7838f088e 0x1d143e8898f06da) (w 0x295441784d909c6 0x249c71a8c550ef2 0x2ffc24e80d5063a 0x12344678035130e)))) (q (q (q (w 0x16cc2eb802f115e 0x18e42d488ef05f6 0x3cc4d6890f1746 0x2f42017c1c70cbe) (w 0x328201ac4970a12 0x20c4d888af051e 0x321c40a8035105e 0x101c1de83cb1b1e)) (q (w 0x78459c83eb090e 0x12e44778c950b72 0x1bc44b6893d159e 0x190c3db87af0f5a) (w 0x27b4320865f11c2 0x7e4440856f120a 0x190c1cc87b6806b 0x220401a87f50107))) (q (q (w 0x3ce1508a0c806b 0x3ea0bbc1c51465 0xd920bcc0f512c6 0x190422841bf9762) (w 0x12b41ef84de83f3 0xd9614389488627 0x30fa1c1c36d1491 0xc8c1978acd091e)) (q (w 0xe6632689311a02 0x16621c1c64d0705 0x1146197826312b6 0x11fe4918997106d) (w 0x33ba24bc4e50941 0x884510449d8342 0x12862a582e88443 0x2b122a5c0790d89))))))) (q (q (q (q (q (q (w 0xdac35d45999762 0x13ae27585228b53 0x1982291c60f0d09 0x14662748519084e) (w 0x30022d9c69b1bed 0x1b4379465389ca 0x7e43ce88968d77 0x46e445811b1132)) (q (w 0x46c00984b91111 0x30a208dc1f9112e 0xd3c317815711a2 0x26bc42641578516) (w 0x1b161b186e083f3 0x109429082150b11 0x26c411f89f9175e 0x1d1449e8979000e))) (q (q (w 0x267c3db87ad0f6a 0x1c3408d458986da 0x13cc27c8be08de7 0x1cbe1a7811a89e7) (w 0xe92398c42b1551 0x16c467b43a582c2 0xc244b745b1838a 0xbc2728a948eb7)) (q (w 0x1d8e47588dd003a 0x35406e89511055 0x17f446e87631013 0xbe425f84bd0ff6) (w 0x238217cc2a10c72 0x55c1db45fd805e 0xbe408d4763869e 0x26d450c881085f3)))) (q (q (q (w 0x2024430481d8122 0x22fc408865b0532 0x237400e802f0122 0x21f442287f105e6) (w 0x27a437887c5103a 0x123427284a30eda 0x12f446e801d005e 0x1394251465b91d6)) (q (w 0x12f45de88dc9013 0x1a5c40ec91511d6 0x196e17c84bf0cb6 0x1fb2421c4bd11b9) (w 0x10145098831049a 0xed41db830d12ee 0x1a8417e828b0ce6 0x16e41b18cc4849b))) (q (q (w 0x118c6e782330be6 0x1a841da83b712ee 0xd0c0c085fc876f 0x30a41ba83b1063a) (w 0xd0e25e86a1076e 0x12f41a186390ff5 0xd0e17c865b05e6 0x12344038e4116e1)) (q (w 0x21cc0c988d3083e 0x23bc47184bd1096 0x1a8442a8b37097e 0xbe432d8343049a) (w 0x3744a8881a849b 0x21c42468e1b01aa 0x35443042f990e6 0xd0e41287f712a2))))) (q (q (q (q (w 0x273434180891a7d 0x37407a86e90dce 0xd0e5de88e30686 0x386c374860312fd) (w 0x316c17143b781ea 0x234c27283b701aa 0x18e417983431a5e 0x12f430785fd05f2)) (q (w 0xbcc31c84bf0c92 0x2cdc12688550d42 0x1bc42ab883085f3 0x249c6e7877912aa) (w 0x1fdc40380dd0e3e 0xab401e8673177a 0x12fc59b86a105fa 0x1394362871e8687))) (q (q (w 0x12fc1a188d3100a 0xab401e84bd0ce6 0xf659b86a105fa 0x10142f38a110b6d) (w 0xdec0ba434388f6 0x8cc4aa83af0b0a 0x17e42ea840d0b6e 0xf409186d50686)) (q (w 0x197435082fd097e 0x2cdc156828b1382 0xf43058e4a807b 0x1a8417e828b1a5a) (w 0x1b5420289da807b 0x17f2119c28b0bf6 0x12f4126803d19ea 0x1a843ac403d85f2)))) (q (q (q (w 0x245201ec03d0236 0xbe601e801d177a 0x20ac48a80dd10c1 0x5c40b581d51022) (w 0xf412682f911d6 0x244a126c03d1086 0x10b437542f988e2 0xede2218c328687)) (q (w 0x244c25c801311b9 0x107e2488422880b 0x108e3da89791615 0xe417c442d8c86) (w 0x36ec56582f685f3 0xbe604882f905ef 0x934489811b1452 0x244c08d82f915be))) (q (q (w 0x2e4c56242f9849a 0x1bc44bc8bb1084a 0x190c22187b70f6a 0x7446e83eb09be) (w 0x14c448988c7120e 0x20c3f845858c7a 0x21f43c3881102da 0x2b7c2388585122a)) (q (w 0x934489887d11d6 0xaa4062458585f2 0x138c0ef86908b6f 0x2e1c3d68b99127a) (w 0x240410883630c86 0x39c5038d6705c6 0x231c048800d0552 0x77e31f891305e2)))))) (q (q (q (q (q (w 0x15416f8097096d 0x31430a81c307da 0x199a02ac63f0122 0xbc40488dcf073a) (w 0x26a4333820e812f 0x15404b82e3054e 0x18fc178809111e2 0x345c0b681df1372)) (q (w 0x190c48940559226 0x36c01186d0812f 0x1bc407a8b9501f6 0x26c04b87b71522) (w 0x154408817509ce 0x16140e98141118e 0x156475824d05f2 0x190c3db86f11ce1))) (q (q (w 0x244c02a88dd012f 0x194c48a4055849a 0x934489864311d6 0x17fc69f8e4e8137) (w 0x2ec45628bdf0c02 0x36c5c98425172a 0x2b3435c41df81ea 0x24045a7821104fa)) (q (w 0x21f417888f11ba6 0x10945c980d503be 0x24f44bc80f5175e 0x1eb43da86f10d9a) (w 0xd5432187b70f5e 0x18fc46389070122 0x934489801d11ba 0x77c216881083bf)))) (q (q (q (w 0x23ac04d824d1226 0x289456f405580aa 0x15417c409b85d6 0xb8c31e847080ab) (w 0x267468741df86f6 0xbe6489801d0cbe 0x211415a85050fe1 0x190c3db86f10d9a)) (q (w 0xa6443e837b0122 0x46c48981df054e 0x77e48981df0542 0xec461383411021) (w 0x245404886a716ae 0x26a1cec8eb003a 0x24408d870d1b76 0x240598a648763))) (q (q (w 0x3d43658915003a 0x231c5fe805d00b2 0xe146c981670fe2 0x25b43db86f11056) (w 0x244c1d886430f5e 0xd4c35343b191e2 0x2d3c13e83ad076a 0x25e41ce88dd0c7e)) (q (w 0x23c404886430f6a 0x23ac0ef83b11226 0x244a0efc82b06f6 0x35407688dd163e) (w 0x1baa0efc82b03be 0x12a469f81910e62 0x17fc33486611522 0x1b3440484e50c06))))) (q (q (q (q (w 0x1ebc343896d0f6e 0x90c3908372873b 0x1a343a486891ae6 0xec62548cfb07a6) (w 0x30cc1f3850b17a1 0x139c4088a410eea 0xad40c888f70762 0x17fc24582b71a7e)) (q (w 0xec641580910c06 0x23dc3a58775076d 0x1fc42ba83b7920e 0xcea282c82b1482) (w 0x1a343448d730e72 0x64407082b90d7e 0x141400180010882 0x1364271884511ba))) (q (q (w 0x34fc0c883b68003 0x29040008601056e 0x129440884e309b2 0x24541d88a650946) (w 0xe1442287f1073a 0x24f43db86cd0de2 0x25b43da89790f5a 0x46c43e86430f5e)) (q (w 0x77c17588dd05e2 0x244c47580551056 0x11740ac4001849a 0xbe4000405582b6) (w 0x46a000c24d11d6 0x39c06241df85d6 0x101400042f981de 0xa145cd4001849a)))) (q (q (q (w 0x21c404187e48677 0x5ce0b980130107 0x1edc378884510e1 0xf2c667439d8c86) (w 0xede00988468763 0x46a202c0131009 0x13c42d544418f0e 0x36240b9828b18fa)) (q (w 0xedc35284050882 0x17f432187af0d0e 0xa3c2d0417383aa 0x1eb449e839d0fca) (w 0x329c0ea85fd0c86 0x4c1db86a502e6 0x12402382de82e7 0x12e40b98000873b))) (q (q (w 0xede178867282e7 0x7e2220c01311ad 0x1a6c1758187069e 0x117617889ba83f3) (w 0x288410fc21f0571 0x1d442cd4505866a 0x20a2237c42708de 0x206c151856f0072)) (q (w 0xbdc32c42a38236 0x46c3ce8867006a 0x16164e580fe806b 0x168617586311336) (w 0x255c3868b510735 0x179e42582a105d6 0x18c44cd828b17e9 0x1e6c2f388c91652))))))))) (q (q (q (q (q (q (q (q (w 0x13c24f88d301ce 0xa841758dcf053e 0x2dc3cd449f9096 0x67c33380670586) (w 0x179e1a5828513ce 0xbac05b85a1058d 0xf6c4cd45a18542 0xbac3cd804f05c2)) (q (w 0x266a027c84b0542 0x168402788c90c62 0xbac24f834b0bce 0xbdc07f404f8542) (w 0x46c42582f78736 0x13e08d804f0c7a 0xbde425863d05ed 0x2eac1ed82eb0b09))) (q (q (w 0x2eac1ed899b1096 0xd4027884b05ee 0x46c0b98001049a 0x5d424389b6806b) (w 0x221c6048133036a 0x1d8c0ab81f91192 0x61c1a78bcd1792 0xd44b0869b0c5e)) (q (w 0x408d82eb0542 0xf9c25b403582e6 0x55e602899a809f 0x41bc8bdd02e6) (w 0x373c2d3843b09ae 0x5d20c3c0010d36 0x7141fd87cb1a06 0x1f8c36a848702ee)))) (q (q (q (w 0x169c0c382f11186 0x1a6c0b98dcf1852 0xde41bd83750002 0x61e1db840082ef) (w 0xde40c38b6b02ed 0x5dc22e832082ef 0x6d600088870d36 0x10ec29485e90ab5)) (q (w 0x5d4078812d07d6 0x113c05f895d029a 0xa1461487b3054e 0x1a6c58c83af051e) (w 0x2f6c166414d8c7a 0x14420fcc01d0bd2 0xb5c25b84d1029e 0xecc16683eb0abe))) (q (q (w 0x14a4306867103f2 0x1a6c22e820d0876 0x53400e863d110e 0x11744438156829b) (w 0x113c0a684d70d36 0x57c0768082829b 0x14042648175099a 0x8dc00881b6829f)) (q (w 0x2540a7813509ee 0x17ec3058487121a 0x169c19d843b0cfe 0x30a42d9820f0ca2) (w 0x221c156801d029a 0x2ae204ac69b08ba 0x19c419d8d9b0aea 0x25430c8655023a))))) (q (q (q (q (w 0x5cc12681b50c7a 0x1a6c0bb845d006a 0x24a04ac001110e 0xba40a8804b090e) (w 0x194431082590bf2 0x18f443d85cb0396 0x9e42d983210127 0x11744438095040e)) (q (w 0x2560bb80010d36 0x275c1f5801d1675 0x2dac19085cb0396 0x20a0a6c001012a) (w 0x62c5f8414f803a 0x39c1e483d91af6 0xba406a814f0b06 0x17ec3098621090e))) (q (q (w 0x18b42cf8d4f09aa 0x1a6c01a82ad029a 0x9e41a9831d02ee 0x536000809516d6) (w 0x2704049859f0465 0x9e40a682f11186 0xd4156809516d6 0x61c0bb80010d36)) (q (w 0x1b7439b83728127 0x2df43808742812b 0x53e5178980829b 0x1f320a8ca150725) (w 0x57e4c081579712 0x20320bbc31f19d5 0x17f20c3c9231b42 0x17b472541b5897a)))) (q (q (q (w 0x14c417a8e47036f 0x20140b0882283f3 0xe46b2811a840f 0x16d46a741b5836a) (w 0x8ce6b28914841b 0x178a12cc64d14e5 0x9ac23688451702 0xe440df882284f3)) (q (w 0x20143a286f102c2 0x178c19483270f46 0x1f9413588b102a2 0x2ec4103415184f2) (w 0x1d1437886cd0b7e 0x16c56a41bf9162 0x129430187ab056e 0x1d2c56281bf0eda))) (q (q (w 0x9240a8846908ca 0x31641fc80110986 0x22c400f838507d2 0x5462dc82790fca) (w 0x101c0e584730ba5 0x9e43f281510abe 0xb42c784bd0936 0x31bc0c58033035e)) (q (w 0x14d431a83d906fa 0x7408a85b90c52 0x46c29881b5128a 0x24ec40241518072) (w 0x29c054805702c2 0x29c73b87e4814f 0x2bb40c58033044a 0x116c22f876f041e)))))) (q (q (q (q (q (w 0x38c1b485d30132 0x126c1358c3d1046 0x7415f85b90a62 0x12f415480390236) (w 0x6d408a8151018a 0x33a019c531121a 0x18a401982f519b6 0x6d400e8a9d1086)) (q (w 0xcc67a83fe8067 0x227a019c039036a 0x57c457409982be 0x14c408a85b9003a) (w 0x17f2019c033147a 0x2f1c34b85b91a02 0x12f4298811505e6 0xdc09e40338066))) (q (q (w 0x16bc10781b3062e 0x28dc208843d087e 0xd041fb8c6f16ea 0x18a431a817b0ab6) (w 0x2cdc04880390a62 0x29e1798bc70d2e 0x12c40b18a5303fd 0xf7c06a8a47006e)) (q (w 0x16bc21a88b70366 0x31bc5ba8a37087a 0x2cdc04885310c52 0xe41798bc70d2e) (w 0x20946268950806f 0x24f41688c610c4a 0x80420b82a90d06 0x137c062876503fa)))) (q (q (q (w 0xfdc1ec84a5041a 0x16e401b83cb07aa 0x12344868807014e 0x14c431486350f0e) (w 0x252c3268697166e 0x234c01c811b070a 0x12f41798bc70d46 0x1cfc3008cbe806f)) (q (w 0xcac1358b7d14e6 0x2a63008c4a814f 0x1f142a182b50b1e 0x1db44f4818b0d9a) (w 0xcac24684a510be 0x31bc2c780a6819f 0x21cc47588a107ee 0xe408d8037097e))) (q (q (w 0x29e29886350ab6 0x29ca0a8c4bf11dd 0x2b1c0fe8d4f0b1e 0x9ac08d85310c52) (w 0x193445088eb10e6 0xf2c067415f82a2 0x57c26f840d146e 0x18d405384bf1142)) (q (w 0xdc0a885310c52 0x29e01980390236 0x29c0afc4bf11a5 0x57a053c033097a) (w 0xcc25e80a7003a 0x57e01c83fe814f 0x193462583070f8d 0x12fc08d88a10656))))) (q (q (q (q (w 0x31bc5ba858f0316 0x57c0a880370072 0x18a406788d282f7 0xdc25f88a10a62) (w 0x57c0a8817b0796 0x29c25e80390236 0x243415240338066 0xbd46a981f90b62)) (q (w 0xce31485310066 0x1f6c2ae8ce51c95 0xde0e282f50c6a 0x287466980e30791) (w 0x375c0e2849d044a 0xf7436c40a78c42 0x29c6de8297148e 0x10340e280910752))) (q (q (w 0x18845a58dd70ba6 0xa414881b8814f 0x25cc28e40298122 0x201a0afc4e5019f) (w 0x46c2fe815f0f42 0x67c2a483a1026e 0xa450e822d0456 0x280c1e480e3016e)) (q (w 0x2d2c0538d4103d2 0x12fc31a81c50b72 0xd8c25e87971a5a 0xbd401b86211bae) (w 0x8941238028814f 0x1fa442881ef016e 0x27641f783fd05a6 0xdc3108dd7014e)))) (q (q (q (w 0x34b425f84bd0f2e 0xa60e282f50122 0x2c3c3ed8e010ab9 0xbd431a80290c16) (w 0x12345ad4029838a 0xa60198028806f 0xad2048c32f0e39 0x293439640a78152)) (q (w 0x14bc59f80e9143a 0x2ed2054c2a105de 0x7440241378f8e 0x5ee00088aa82bf) (w 0x6be00e84bf1039 0xfc08d41b59086 0xc7c1b38418807f 0x176c47d41bf8536))) (q (q (w 0x12f42b988d5003a 0x22020fcc033036a 0x7e4438849b0bb6 0x7e625e81b50052) (w 0x278a0ffc48d1581 0x7e40f142018652 0xcc01484bf036a 0x6d64d286de8053)) (q (w 0x1b343e385370581 0x123419582b910be 0x234c0e9801d038e 0xcc4718193097a) (w 0x71c01e88a0838f 0x234a0e3c0290bae 0x12f471680d515fe 0x71e0e388731096))))))) (q (q (q (q (q (q (w 0x6de0e281b70ab9 0x27645ff80b71561 0x203c15085ed044e 0x28ac25941e38636) (w 0x7043b983df0f9e 0x2dc073872511a6 0x78c0f780470792 0x379c06a8825036e)) (q (w 0x71440788690636 0x175c56e82a11096 0xbbc31a862b1606 0x6de3ac86a11142) (w 0x288c2f581310fcd 0x2a4023804b13ae 0x1e6c558836d039e 0x318c6f380b7104a))) (q (q (w 0x2c0c150884b0066 0x228417786350c56 0x6dc43987590d42 0x12e01481c70236) (w 0x32c40384f11721 0x49c52e810a8153 0x3b411184e111a6 0x1b6c37c8a1f0cc6)) (q (w 0x1bf43438683104a 0x1b9c1b688c104d2 0x3d460d87670dd2 0x114406a864d11ce) (w 0x201c1b083010c9a 0x1d6456e86a11142 0x6dc4398b030bae 0xa841778ae3063a)))) (q (q (q (w 0x12d4078410b8c56 0x42c1a281cb0fb2 0x7c3d4831d0152 0x354025800d0016) (w 0xcc47182a11096 0x175c3ac8add0c9a 0x71c08d82ef1606 0x63c403400b8052)) (q (w 0x363d480cb063a 0x1e6c0648c91100d 0x290c59f8363001a 0xbbc31586351242) (w 0x2622006c8a10542 0x318c05b879b1562 0x42a025c2a11096 0x89c0548b51068a))) (q (q (w 0x12c00f87a9063a 0x3406a800b0bda 0x1a8456e864d036e 0xbbc15087591606) (w 0x238c0e3811b0c56 0x175c01986351096 0x13d4008400b8052 0x12fc005400d89f6)) (q (w 0x214416981b88017 0xfac1fe828113de 0x183c2af8e4b19c2 0xbd40e28d2d0c16) (w 0xa43ac80330c6a 0x2666b280988097 0x1d6408d85d7049a 0x2c30581150b72))))) (q (q (q (q (w 0x12f401486270bfa 0x2f7c38e88648153 0x1e2c6b484a31246 0x27344b6893d0e86) (w 0x1ba437386ef0de2 0x3ec30086030536 0x225469f40f1899e 0x42e3a1872b030e)) (q (w 0x25dc1d385cb0941 0x139c340815f0692 0x3d406a851d09ae 0x47408586ef12f2) (w 0x1843f28487136e 0x132c078805f00b6 0x211c54e88d51162 0x12f42fe801d0936))) (q (q (w 0x46c00580330c6a 0x2a4634804b0eb2 0x359426540338052 0xcc0548c690016) (w 0x12e25e87590236 0x2644c58a9919f1 0x3c625584e5091a 0x31a417980330096)) (q (w 0x2c3ac811b0152 0xfc44eb40338052 0x24f441b404b8b92 0x112c2e387650153) (w 0x343c04c8181064a 0x55c492410b94be 0x42c08d892106c6 0x42e2a687530422)))) (q (q (q (w 0x123427280d518a9 0x227c34988af0016 0x42c01480330d42 0x18d457d881f0c8e) (w 0x2c34988af0bae 0xcc35084bd113e 0x3104005410b8052 0x1a4c2fe864d0216)) (q (w 0x309208ac0290066 0x18d4005892106c6 0xcc34984bd0bfa 0x201208ec2ef0052) (w 0x2dc54a878d0196 0xb1a05bc4e501aa 0x49e27282a1179e 0x49c05b8c5b12b9))) (q (q (w 0x45408e82a109ca 0x2c17784bd0bfa 0x2de01480330d26 0x2c25e8d650bf9) (w 0x42c01480330d26 0xcc32280b70236 0xa636681368017 0x2512019c327059d)) (q (w 0xcc45b040b78a62 0x4566d188808217 0x47644f83311009 0x3f600d801701f9) (w 0x234a093c01d113d 0x12f44384131897a 0x13dc27f80fc826f 0x55e18f8a6c81fb)))))) (q (q (q (q (q (w 0x57e42282e71b2d 0x63e19a82b30cc5 0x23920dbc2fb0235 0x159446b41c18aca) (w 0x19342728c46838f 0x7e624487dc83c7 0xf2103c34d0235 0x78c43b420d8bae)) (q (w 0x21f425f88730016 0x7409b4223841a 0x88e1118881044b 0x8ae0d6834b0589) (w 0x46a123c5ff12bd 0x61443842499192 0x61625c822310fe 0x25e455b80931101))) (q (q (w 0x88c43f86430f6a 0x6160c288730bae 0x1d7213cc53d0951 0x20cc17c804f0932) (w 0xf6468c8406850b 0x103420b8311050a 0x14c40e6845b08a6 0x11c41f5863b192a)) (q (w 0x88c43f818515be 0x88611088c0850b 0xa4625f801310fd 0xad214bcaeb0235) (w 0xe4c11d86050172 0x139444040b9871a 0x14741018780854b 0x21dc436864d0732)))) (q (q (q (w 0x21c4111886b0016 0x80e44084bd054a 0x2d02111c7a90235 0x1a6c58342a58c12) (w 0x1ec62483488567 0xb061ab811a857f 0x46a0cfc19f0235 0x6ac08d42c58592)) (q (w 0xb1e490811a8357 0x46a164c2ef0235 0xb2c08d42cd8696 0xb0e161811a8597) (w 0x46a065c0cb0235 0x18bc08d40c98192 0xb46318811a859f 0x46a0d2c1a50235))) (q (q (w 0xa8408d42d385da 0xaee15d811a8543 0x46a0d3c1a70235 0x6c408d41ad835a) (w 0xb9e15682fe8363 0x6e20d9c2ad0365 0xaf408d41b9855a 0xbae1ad811a857b)) (q (w 0x46a176c3590235 0x2ba408d42ef955a 0xbde1568abe85e7 0x46a17dc9d30235) (w 0xd1408d42ff94b6 0xc5e51f811a8603 0x46a190c7590235 0x2af408d43319476))))) (q (q (q (q (w 0xd165a6811a8677 0x46a1a5cb310235 0x2e3408d434d9666 0xd4e5c1811a869f) (w 0x46a1abc7550235 0x2fcc08d43599756 0xd865e4811a86b7 0x46a1bacbcd0235)) (q (w 0x2eec08d439b9772 0xe9e5c5811a8743 0x46a1d4c52f0235 0x1fe408d43b798e2) (w 0xfbe5a4811a87d3 0xea1fccce70235 0x35bc08d403b855a 0xc6e18d811a855b))) (q (q (w 0x46a1fdcdbb0235 0x269c08d43ff9b0e 0x104641c811a8803 0x46a20cca570235) (w 0xcfc08d44358f72 0xf6e1ed811a867f 0x46a061c0c30235 0x116408d4295852a)) (q (w 0xce619c811a8877 0x46a01cc0390235 0x3cc08d429f853e 0x26e04d811a81e7) (w 0x231208dc22b0235 0x2b5a115c3d11402 0xdf221ec0250046 0x15c40b9437d8a62)))) (q (q (q (w 0x1ebc71882b8887f 0x7ba225c7b70d9a 0x190c3db86f10aae 0x9c447881bd01aa) (w 0x11760c682b888b3 0x10fc46a8d2b1091 0x15dc43882f108b2 0x38c3c6443f8bae)) (q (w 0x10fc0b9445981d2 0x11a62b688dc887f 0x2cb42cf8619151d 0x12762b288d488e3) (w 0x24224fc01d1045 0x1cbc45640918646 0x273434380a68943 0x12c62b28902814f))) (q (q (w 0x2b12259cc171059 0x7401744b5884a 0x13262bb8092805f 0x3252265c4b91141) (w 0x101440944cd839a 0x27344b68ad2880b 0x22c07e888c89a3 0xf5c03480a308aa)) (q (w 0x18da034c16100ee 0x11640868a5906ba 0x58442380690f1a 0x1de2b488d480d3) (w 0x26ca051c56f11bd 0x69c24e43d797be 0x71e00581c688ab 0x162432144d591ba)))))))) (q (q (q (q (q (q (w 0x5ae0b5833e89bf 0x101c024804705d1 0x1460288052867f 0x14e2d181ad0a89) (w 0xd6a028c051067d 0x2dbc489433f85f2 0x1386356811086b7 0x29a227acd13005d)) (q (w 0x1eb434184f50aa2 0x1a1c11044f58c86 0x1edc3a2838d0f5e 0x6b416542218c86) (w 0x8644e383d689ef 0x37bc4b884e909b6 0x19341958a1f1896 0x1eb449e87b70e8a))) (q (q (w 0x86632187b512f2 0x21ca1ebc4db0a39 0x12f443f45018972 0x41e10181068a23) (w 0x14be32e856b10fe 0xbc438856b0a21 0x1a4c40b45118a5e 0x190c43f81070a5f)) (q (w 0x41e288887d13e2 0x163c29281f90be1 0xc8417b8c4b1c72 0x16e42e088730d3e) (w 0x19344c083670406 0xbc41b892510fe 0x21e4438849b09ea 0x21ca0fcc38510da)))) (q (q (q (w 0x1e0c44084b9156e 0x1d043e187cf03f2 0xbde288887d020e 0x2b3410886b717ed) (w 0x167c31688330b72 0x1ff42128b9317b2 0x1e0c29084631616 0x137c40d80ed0ebe)) (q (w 0xd8c43c886d10fe 0x1f0c3e781f90c7e 0x14bc1c281070e82 0x13d6288887d05ee) (w 0x180418e82b505d5 0x267a2a4c68914a2 0x152456684f51752 0x2c2c5c984250ffa))) (q (q (w 0x18b43c1874110da 0x41c3e78bd90b3e 0x21fc32187b70d9a 0x144443e82f70a5e) (w 0x1f0c3e781f90a02 0x144443e81070e82 0x14440c2887c820f 0x14aa083c10710d6)) (q (w 0x301443f41f98d32 0x13d6272800b05ef 0x1a22288c2850935 0x1eb45a2893d0bb2) (w 0x4c439864309ca 0x2204326828510e2 0x21fc0c2887d0a22 0x13d443942858016))))) (q (q (q (q (w 0x21fc438802f0026 0x2c35645118016 0x325412888330222 0x21dc14285111672) (w 0xd7c6cd4285820e 0xd2414281e10bca 0x21cc58587fd0222 0x2ce464a82511066)) (q (w 0x14c44a2862d0a22 0x22044c6810710ee 0x21cc005887f09ea 0x41c43b85110972) (w 0x1b346518a90820f 0x62c56b41e18f6e 0xa162a085430796 0x4666a686030231))) (q (q (w 0x186c32a8b69009d 0xba27ac62d0c32 0x39c25b45118216 0x41a295c63f0932) (w 0x8941014107980e 0x21ca083c10710fe 0x21c2112c1070522 0x21cc11285518972)) (q (w 0x89656f8107820e 0x267a2abc00b0dd9 0x21fa2adc8c103ee 0xbda2b9c4bd180e) (w 0xda443b42f7897a 0x8441508567041e 0x21944b88733067a 0x43c3ee8467013e)))) (q (q (q (w 0x200c09f813d02c2 0x21b441988790736 0x2f64091810710ea 0x21fc32187ad127a) (w 0x220416782eb10d6 0xd1c187409f89ca 0x7dc4cf83630542 0x41c43a886d10f2)) (q (w 0x16942a4413d89c6 0x4f422184471b36 0x3ec06a809f076e 0x1bc42eb82cf01ea) (w 0x25e45c987b70d9a 0x2f6427288810f6a 0x21fc32187ad127a 0x1c542ad409f90d6))) (q (q (w 0x18c36988c0827b 0x4f422384670d22 0x2ff46aa822b0082 0x21e45ec809f01ea) (w 0x175c083887510da 0x25b43db86cd0de2 0x2e4c3d6893d0f5e 0x21fc32187b512f2)) (q (w 0x290429084e310d6 0x25e417b84e51102 0x21fc0c286430f6a 0x137c40d8573097a) (w 0x21b443c84bd10fe 0x27e280818510d6 0x155c43f413d844a 0x41c43a813d027f)))))) (q (q (q (q (w 0x4fa04fc09f10fa 0x21f4083887515be 0x27c1488870827b 0x1a0c49e875a827f) (w 0x1ebc3d683970b2e 0x80c43f86430ace 0xbc246813f10e6 0x21e404f88710936)) (q (w 0x264a04fc10710ea 0xbc246801d022a 0x21aa083c09f0ffa 0x41e09e8107030a) (w 0x41c2a84115826e 0x27c21187fc820f 0x21fc321810710e6 0x13e44e7409f822a))) (q (q (w 0x456693813a820f 0x4de5e286bd030d 0x337a09ec7df05c1 0x4fe07781c90702) (w 0x27220c2c3fb013d 0x139c40a41c98016 0x186433f420389ca 0x8962cf86930a86)) (q (w 0x89423889550075 0x1dc34986270016 0x74c00588d7063a 0x75c4f9403b8aaa) (w 0x14bc2a284d70796 0xec0c58d2f0b3e 0xee349832103a6 0xee01d8cf5013d)))) (q (q (q (w 0x175c01d803d113d 0xf6106889e8077 0x2c46b803b08d1 0x91c61f4077813e) (w 0x1dc3138d2c844b 0x314071883c848f 0x151a148c3a9052e 0x69c208834b0806)) (q (w 0xec31384d511aa 0x235a17bc077036e 0x1272187c00b08aa 0x2c46b834d0a86) (w 0x11c41e433d836e 0xa441a2813d1b7a 0xaec0db8639037a 0x11c015813c808f))) (q (q (w 0xcf415d8639037a 0x19dc1768331061e 0x211c0db824705ee 0x1dc01d88dd0c4e) (w 0x16ec2738224808f 0x34b20dbc00b11ae 0x91e03b86270d2e 0x31403480bb05c5)) (q (w 0x1f9435d8ddb08b2 0xd8c12d8823100a 0xe4c60b81b7109e 0x235417a8639071a) (w 0x227c25f88d30aca 0x237403b8047048e 0x1a600588d70076 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16107708528),(2,6247244621162532862840330510188548),(3,175926223011871),(4,25994340227052891329839108),(5,2040039),(6,1013431426018943109),(8,119860593524869),(9,15100485719),(11,119860593524871),(13,119860593524883),(14,2072663),(20,1391681011918348348),(23,1015895),(24,8117414157133615939717),(25,18777597050398434003827652823878156341),(26,106110993170484),(27,68725315739679),(28,15504023604),(29,1139547611097382998),(30,1121528812728401984),(31,1026874047126208553),(35,1139547609284395060),(37,1085494518219399334),(39,609133602755144512689226924182),(40,9076734940752484122759),(41,1085493417432424500),(42,7637807818416556556438),(52,11807055754783397429308),(56,9335151509363718848605),(57,1387137825644027909),(59,1139547609285066838),(63,8707854109071897763973),(64,72845898136035275568423069),(65,963862688898687062),(66,4422080338314117699579800034803847),(68,188022327238678),(71,6862963503626974257287),(72,15089999660526313381934),(73,139101173915760),(74,32038895686787773401235486),(75,8120885279),(76,7896071223403002732597),(77,1080989267847487540),(79,1376296),(81,1117010362244972585),(82,62870046294216368882516103),(83,15385147566805177827381),(84,27716984879),(90,35738289143861),(91,139103724937421),(92,53175367076025051668119190958271594549),(94,76473634987712128990503090),(96,8080543201828881580189),(97,1085493419445690420),(98,131951194325124),(99,118207835963539),(100,86321663205428),(101,86321663090740),(102,1135039062928752761),(103,60479649841214),(104,1099010815733571789),(105,945823066051963421149261996076),(114,9150553421901131186296),(117,1117010915222388856),(120,77380144650739649627217973),(121,968375086095712308),(126,1139542661952815261),(127,1035953273654157408),(129,626472923960273100361482608790),(131,9445872508951267483836),(133,68725315739677),(136,77380587539282836839481501),(138,594282856124500891624589729946),(139,563017031751573564),(140,6896781913686355331722376152260637),(141,73752924474574033730773044),(142,7896071240446439505981),(143,102762384385382531685466116),(144,1441187618040832017),(146,67101729398243836627697809),(147,139102583783488),(152,136904230830166),(155,6491064351629503831385582300446726),(158,4989940759450316302397725820076168),(159,968371788164882567),(162,115456917283210309908570156),(163,9150598493085333971064),(166,34155844167294919968628765),(167,563010432399982662),(168,138555176222816),(169,1117024664285020201),(170,552184128157874140629813043340),(171,292768064599400498),(175,508960090381164561),(181,72846082535910471099473972),(185,123708011126896),(187,169329153237045),(188,1842126185061433385),(189,16107044928),(190,67101729398244386517729422),(191,18859401298),(192,68725986787381),(194,125906698272808),(195,14906410421716555046953),(196,16980418723),(199,114859316620756203868667949),(204,6247244631740855199448113017634822),(205,262473513614020486333089488900),(206,10773348927599370608644),(207,95119098552372),(210,92919806599220),(211,125905424130100),(213,828757449729155124),(214,125905692565556),(215,136905304703063),(216,125905155432500),(217,774711505958502453),(218,2398346974699693834257),(220,1026915284114505781),(223,3726535069304258691113),(224,1035951067181654112),(227,1121513962543554646),(228,1135034107744231517),(230,1080995317578129614),(232,1035923583082487942),(234,16980385985),(236,18790883369),(239,12953526324),(240,1697925786310713380),(241,68727060881505),(251,18611342099260499994968268333807779889),(252,76473450434700800018743456),(253,307041168638461097597651427356),(255,563017030879117399),(256,4169419059958408093725),(257,138548934877277),(259,106115556941876),(260,1139530566855147724),(262,16712081601),(263,102266259734690),(265,169328347848749),(268,940872213253341466814000406581),(271,1387168612640792621),(272,14905532228038306570300),(273,136901815214132),(274,7382769756),(275,105016045478050),(276,114362497409033),(277,1531393204875075589),(280,7637672709877039988872),(281,9298239938639344181301),(282,9445746396065931976861),(287,25635987503),(291,1139547609285271638),(292,9002857885867223064628),(293,549486988798468127),(294,16711688304),(297,139103590449315),(299,67103315863271821324558481),(300,563009331411722288),(307,14906410425567597305909),(311,277330607474187983474303238160),(313,74355948497802955184021640),(314,15089945617330784911409),(316,1531283803468431397),(322,102770058960600951754080309),(328,75264487672040830572462132),(330,9335083923479846879284),(331,136901949571124),(335,74356059151247448944689204),(336,1466420),(337,756691606937436190),(338,1130533264211607716),(341,76473634987712128386293907),(342,1112492474402897972),(344,27807507699143586621923340),(345,1139543211641413805),(350,103916265316404),(351,42041723942457465297727444645611544721),(352,103915459944500),(353,846777896022474804),(354,9002839868169239298100),(355,1107989974287040564),(356,16711622708),(357,9002857882567748780084),(358,106115557072948),(359,16980549684),(360,16443547700),(361,12416524340),(366,841827035181046958150090014724),(367,104465954029718),(371,1116998273120665653),(373,139100905775156),(374,139100905906228),(375,1098981675520786484),(377,136901815468084),(380,131955824976004),(381,74357940746157417183739956),(383,1139511871331672116),(384,851275997957562420),(385,32945590051500394952376348),(386,1117016417008877632),(387,238048294379556),(388,14094852772111974023247),(392,127008761372807),(393,846825344664584018878391836754),(394,64985149857110767554207852),(395,136900204724276),(396,14020088513050473570349),(397,127004935634996),(400,17181909044),(408,1139514621251829812),(412,69217939977452939333476404),(413,614092010897349625797971738676),(415,8855405535416093278260),(416,869298643609600157),(417,4132561619850535206916),(418,1107986675148177460),(420,1139514621251829917),(423,9150553440590747828254),(424,1387177408264028189),(425,968361341596360756),(427,1139503624390484020),(428,1107991623957135412),(429,1117024664419237929),(431,9335151509363181977757),(432,139101174136884),(434,1085469776657268881),(436,1040429382202810518),(442,139101174267956),(443,477898356109135971996419629198),(446,1099005318040682629),(449,563003285909807135),(453,114859759342613973703311405),(458,23690182661),(460,37782732329136092367831105),(462,104465953792135),(464,1098984424568160308),(466,923325345322639495),(467,118210453299252),(468,136901949448244),(469,139104663568484),(472,129757740572709),(476,80273342496835),(477,563009332552572957),(478,1031437027898433672),(480,218259904036963),(481,887298196832829572),(482,896305396087570564),(483,80273342496881),(484,124804368744580),(486,25637150830),(487,227064654643287),(489,1459221259950268420),(491,193522435891291),(493,1031430430359044148),(494,125358017388676),(498,32040297760945562395926534),(499,981902929958592674),(500,1031425481348718644),(503,8449437545957482864692),(505,1040449723772059783),(506,1860055372493676626),(508,1031425480744665140),(509,125906699231284),(511,73752740007113499922038812),(512,1112492474402766900),(514,1117016417008582684),(517,15053020595190753755202),(519,923326993851793540),(521,4501514517373711433798),(522,932334193106534532),(524,1139511871331786804),(525,986377388634980484),(526,37783101291024319976538160),(527,3689722658045833560068),(530,23623114829),(534,8120967197),(538,125909249073204),(539,1116978477548707927),(541,1080950232232017972),(542,1531393201653489669),(543,1013427576855535702),(544,1035951623715627110),(548,77380144655278989489987729),(549,207261968801797),(550,8120967255),(551,1126006022332702874),(552,4612235513111626752041),(555,1117024657037123625),(556,963857741566214230),(558,1387141674136084521),(565,1585335794821341201),(567,33853944789822183766851600),(572,139103657705574),(575,68723839197225),(576,72845344585069535083765900),(587,1531292599292977220),(591,139102583504926),(592,9335169497916523413556),(595,3394570242119423991820),(600,1117019159479066725),(601,9150296695276122374197),(602,119696643127111072675905602),(608,118209849376915),(610,1585320401255923739),(611,15237560094622271291418),(612,139101173915689),(613,118210385674304),(614,1080990919531618510),(615,454892702778335240),(616,229254348898357),(617,1139543211977056432),(623,4464589500728956428319),(624,42041865998560108220135749176211554461),(629,1585335794821365789),(631,126459139350649),(633,9335065932723589333078),(634,5132071149981424146546251072290966),(635,73752924452052736723288116),(642,1711537191580508205),(643,124807321944214),(647,15368921175),(648,5839003677),(649,1135033565236396153),(650,139103657795686),(652,14021110831815758454861),(653,76473007690298641150632093),(655,9445872508951535780027),(657,9335178530961013309619),(658,1441220604597739537),(659,477902285929783029324777259165),(660,1153060608063275196),(661,122060220711059),(665,15436906723),(668,25637544058),(669,210015110176847),(674,129757741613220),(676,945879286637292365832632115310),(677,72845455256526777952116878),(684,72845455265533977341075592),(688,130857387614374),(689,15238051037564222758934),(702,47832782774294),(707,136902083346496),(708,113945723088179528672485407),(709,945889562248446120852344987710),(710,17614238560735380151424580822902341649),(715,229256563826765),(716,693278461854797997441164845087),(717,13429734148748914294828),(718,60487033805847047212695403383126097964),(724,14352044306644888666156),(725,208923115102300),(731,131953408917636),(744,544751954487240799467821211788),(745,131957436039342),(746,131407076245678),(749,68727060832343),(750,968380034703474847),(751,14906410421716555104300),(752,127004264505479),(759,1117025213370474616),(766,16913186940),(770,1441321209911746605),(776,35737684926493),(779,9113547359708362563741),(793,936857587298902149),(807,1711436584052031547),(822,28790497372),(823,53332488618006),(824,1108018014988288207),(826,186923755388965),(828,27917623313),(829,132506654990502),(830,13577871053491706396720),(833,3383639),(835,3416445),(837,1842020080779714564),(839,9445818460257039810735),(842,135252279582870),(846,11806479192865823432752),(855,1878069770264739893),(856,228702781161532),(857,1769950938648330244),(858,18791719049),(862,1823994134176776196),(863,3318039),(864,1842008532686258180),(865,139104865665144),(867,1040437078246555688),(868,193521630584911),(869,68725986730013),(870,3547445),(871,4989982851225372735606097517396112),(872,19948751844240868136501252),(873,3318025),(879,1441187618913329169),(880,68725987049534),(881,1153060608666992819),(882,3350807),(887,3514649),(888,3547417),(889,869298643609600052),(890,3219739),(893,3350811),(897,3547421),(898,3547423),(900,3252517),(904,3547433),(905,14352044320389790793794),(906,14942340130748496445506),(907,1783483730447679532),(908,1878068121400131634),(909,1819512527466643500),(910,1842030525603495980),(915,1157563657733275761),(916,1139543210634780829),(919,139101174472756),(920,1711436586065436741),(922,210014909030479),(925,277331515939669825596911108140),(930,3547457),(931,3252585),(933,32040223973969267557703684),(934,3318085),(937,1040432680536367254),(939,67103020796430335752716433),(944,277330608654923736974124138512),(948,68727597662268),(949,633893309312767021187264168093),(953,210015110045727),(954,1139536613564719249),(955,549499633517871174),(957,864771401797632064),(958,1134987379439861884),(963,8389042205),(964,105015374389413),(966,963850593599782998),(967,633900262407243348165952659576),(968,1035908187637710950),(973,1008886589873487968),(974,8389599329),(975,3481969),(978,1860053722890649650),(979,12545173132138066124829),(981,3911083585281550499844),(984,3121529),(989,6247244621162532862840330510475270),(991,68724980195357),(992,1117012568181407864),(996,1139543212245655728),(997,127008761233574),(1002,725166955476254736),(1003,869283249304879120),(1015,1080989267780378688),(1023,1589823998802698269),(1028,186925366124626),(1040,711649014467035166),(1050,968375086901174407),(1051,25636610095),(1054,963857191810539654),(1055,9445818464106740195533),(1056,1116968032187777040),(1058,18790817809),(1060,1035945570160484438),(1065,20737663086),(1067,188022595969046),(1069,66524816048159),(1070,9150242661430939549736),(1071,369332556866691108),(1072,68725315444758),(1074,15053020599040051101762),(1085,132506655146159),(1089,1787965338030366724),(1090,188022595969055),(1091,9335137994714264338594),(1097,136354475212887),(1107,1026926276277436457),(1108,175934678769724),(1113,1135039062794535033),(1117,12545173132138401669149),(1120,1819512527936544812),(1126,1116972980930379896),(1133,153937466695687),(1140,36557989103176568615828316027817656456),(1146,712723),(1151,1012738319093439253098075930628),(1156,8523395679381877997718),(1158,15503999111),(1164,1540287703248683087),(1165,18858385500),(1166,186925366042653),(1167,8389402646),(1169,175926222905385),(1170,25636610110),(1171,22951944214),(1172,6383316631413488566420),(1173,1441187618913361937),(1174,25636266046),(1175,85772041625732),(1176,563017030140919868),(1177,563017030879158364),(1178,563017030409396301),(1179,53330877587478),(1180,1720443784716410942),(1182,3383679),(1183,14020088513050473963580),(1184,188022327394335),(1185,9335169515514481582200),(1187,77380587638373577205080233),(1192,1121502422034014358),(1193,4169428067158132654111),(1196,9150310206077084893214),(1197,209461327659056),(1199,67077592064092),(1202,67074571878460),(1203,3449141),(1204,968378385436033183),(1206,3416405),(1207,846783027168961058541601931340),(1208,66524816048176),(1210,8338793068526037368872),(1212,3514721),(1214,15503482966),(1216,25636610158),(1217,3449173),(1218,369332556396904484),(1221,53332488634448),(1224,210015110414398),(1227,3137857),(1228,3407993),(1230,2793593),(1231,66524816064560),(1232,210014103265311),(1233,68723839205407),(1237,8892344059559383679133),(1239,9445872508951536042172),(1240,210014103412767),(1241,262470492037476332793191841836),(1243,9445872508950126370961),(1246,968383332164452484),(1247,1107986675349504063),(1249,1085498367181070512),(1250,1107989974287040659),(1252,1135043453593067613),(1254,3416373),(1258,210014909112423),(1259,130857387475110),(1262,68725315715094),(1263,60477502111792),(1264,1035953271506673728),(1266,53332488618052),(1268,3514709),(1269,1139537714687279268),(1277,25636094003),(1278,1139543212245663908),(1282,131407076188334),(1285,1080990367292006464),(1287,118209849352342),(1289,8892199939422498898056),(1295,208915598639164),(1296,208915598770236),(1297,35738288988177),(1299,6174728262),(1301,3449175),(1302,3137879),(1304,175926222913567),(1306,1711498158918287452),(1310,136902083264576),(1312,1139531116677685405),(1322,3514711),(1326,22951944211),(1327,68725987008582),(1328,208915598770268),(1335,1157564208629350464),(1336,1445724208050831420),(1338,15100371030),(1339,1117010915222290462),(1340,22817767475),(1341,9076883578784258318534),(1342,103908211294230),(1343,193521630584849),(1344,210014908588079),(1346,75264081897700109228916828),(1347,22818021468),(1348,68725651243061),(1349,1787965337157812228),(1350,1153060608197492941),(1352,207264116285476),(1353,3449113),(1354,6174728214),(1357,563012082741248082),(1358,876630),(1359,27918082140),(1360,2629913),(1361,68725651284021),(1363,229252738285621),(1365,633901773675207329297907171490),(1369,76473782561672966346342588),(1371,23623344225),(1376,563017030879117394),(1377,35738289045526),(1378,14610298737421724516418),(1380,1711436584052219964),(1382,33551491928950896100589612),(1388,68727597793377),(1389,229252738228260),(1392,77378373727307818400481437),(1394,71333560125763489279221905),(1395,27985150020),(1400,56494725384532895409240162831769321476),(1401,18858262596),(1402,1751936540138848260),(1403,9039760383413524357277),(1405,68725987008543),(1406,262470492037476332791379714052),(1407,712726),(1410,126034206340910397685915654),(1412,216195324652584968),(1413,23623114781),(1415,134702926594214),(1416,6174687254),(1418,1035945570160263209),(1419,1107986675348791319),(1420,9335137974922450845856),(1421,1117018059967438951),(1422,68725986787357),(1425,869296994543485073),(1426,16980295843),(1430,9445872513900143747260),(1431,9003042556540749947013),(1435,136905372770497),(1436,127008962699430),(1438,123709420404822),(1441,22817767443),(1443,1153054011127603376),(1445,1108016912322150575),(1447,74356059178270146623193238),(1448,1040435979876712623),(1450,1531353631047319644),(1452,1121476580557750358),(1455,127008962560166),(1456,68725315698717),(1457,633893309312739995191319216287),(1458,10470203527),(1460,1099010815599329485),(1461,1139516821281816738),(1463,1117019159479066665),(1464,1387177408263913501),(1469,123314603042287727034376258),(1474,9150454357554480742416),(1475,6510305342),(1479,136354743590953),(1481,23623114843),(1482,18790735891),(1484,6510313534),(1486,307041168527758110209454997532),(1488,9150589481488032718968),(1491,7674638256169058181253),(1494,193521630584909),(1495,25636069407),(1496,1788082988123496479),(1497,193522435891280),(1498,1711436585461653564),(1499,1711436585461653596),(1502,8389402711),(1503,1135025313731870844),(1504,633883637795466583818462560413),(1506,18790817797),(1509,26125523829298031266073451462563738204488008253444),(1511,103912238227548),(1514,108312969494662),(1515,3129451),(1516,25636118587),(1519,1720568579890094159),(1520,981902380337037398),(1521,193520556695567),(1523,1441220604597854239),(1525,186923150925843),(1526,210014304886863),(1527,175926222913583),(1531,626471413061253001856599474333),(1532,8892371093253319286929),(1534,991240),(1537,76471568700152851159310493),(1538,8120967260),(1542,614081130122138649675026276472),(1544,68725987049532),(1545,563000535318749215),(1546,208919893876828),(1547,35738154868767),(1550,35738289143816),(1551,14020088513049064382509),(1552,6510067741),(1553,8228216242957416915008),(1554,8389402686),(1556,1085473625552068770),(1558,6510215176),(1566,60477501997087),(1567,6510313554),(1575,9445872513900143747292),(1582,1720437186975244319),(1583,9150233644884560715857),(1593,1139547611433148600),(1596,188022327492639),(1598,1153054011597529264),(1599,68727597809726),(1600,991299),(1607,15100198979),(1610,130857387729111),(1612,991254),(1613,66526292525078),(1620,4501446951832616607794),(1622,131957436178606),(1624,2785347),(1625,16710893635),(1627,22951944259),(1628,8120352776),(1634,60479649742910),(1635,72845344589573134576918664),(1643,1107983376009314367),(1646,9335137994716412084412),(1647,968378385436033174),(1653,169328817692725),(1656,210015110439015),(1657,131957436039345),(1659,1040435979876712614),(1660,8389492833),(1662,1711473419906539573),(1664,8389509217),(1671,186925366124631),(1676,1122425),(1677,9076838540037124497529),(1682,1153058410315161784),(1690,1008926177124515936),(1691,1153060609002946765),(1695,1387164214124494889),(1704,30226355566147163803279364),(1706,1387164214929825837),(1707,5132068673496698176017451693080732),(1713,15089914069593136472110),(1714,68725986828341),(1715,9076667380160198443158),(1716,1387144422915153961),(1720,62870046285209169761992837),(1721,25636085819),(1724,14610384314611744227394),(1728,1319609671501783044),(1729,77378373745326615896096930),(1734,855785095411523719),(1736,1035947774888738918),(1739,1585329197751697425),(1743,59243416400319521383055493),(1746,1878099459092267090),(1754,1085469776657326242),(1758,105014904504479),(1759,9335047910077265846336),(1765,633901771793504323591621427362),(1767,106115691282594),(1779,1008893737839919200),(1780,76473450434699699634307231),(1782,762659319474213650280250384388),(1783,14094753691269427855407),(1789,1116980128896811128),(1801,58337681405931764137042065),(1808,132506520756388),(1809,1008892086827352157),(1813,127004733988935),(1817,135805055565988),(1820,309517049787010571166598676524),(1823,68724979900438),(1832,1441214007528112145),(1833,762659319474267695125717385220),(1844,136350046027863),(1851,62128916865041),(1861,127008962388143),(1864,9076879075184429351078)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695797 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f428d84d70449 0x1bc17a863904e6 0x68c13f81f08177 0x6dc6de80ba836f) (w 0x2dea05dc2f500de 0x33145c382611ac6 0x2364411836d187a 0x167429041b79162)) (q (w 0xdac6b18799044a 0x1f94236826d1ca2 0xc9c40281b70176 0x211c32e80690652) (w 0x234c2b288d50b76 0x11c123889f097e 0x235c01d88dd00ee 0x2faa034c8d90016))) (q (q (w 0x10f4081800909ae 0x208c40280d50082 0x317445d80f501f6 0x24f44e6896d1526) (w 0x1a439e873f0e82 0x12fc469856511aa 0x237400588d71162 0x91c44f80770076)) (q (w 0x20fc5f0403b808e 0xdb42dc88231bd2 0x192c32a868d0d12 0x190c3d6893d189e) (w 0x237c0ea889f0d32 0x173419840478076 0x1b344b685f70232 0x25c43db87af04b6)))) (q (q (q (w 0x13cc40284750c86 0x75444f884709fa 0x237c18e86990b3e 0x11e02380698076) (w 0x75444f831d10b5 0x2f8203bc03b11be 0x20c4a38db509a6 0x195c03b882302d2)) (q (w 0x11c0348c4f0caa 0xec46f8699108e 0x20c1b287c8808f 0x13cc4a3851f108e) (w 0x11c34c8b2d19ba 0x2fba023c03b11be 0x102c11080911502 0x193423583d70e2a))) (q (q (w 0x1eb449e87b70e8a 0x1a632187b512f2 0xcfa03bc1f1013d 0x69c04f408387b6) (w 0x2ee24b802e8123 0x27a081c1ed013d 0x172c2b041199426 0xd9c131871c82d3)) (q (w 0x248c6b1838d0726 0x181411d8004834f 0x1043a286cd071a 0x2ff464c89710f6e) (w 0x235a002c3290c86 0x6f409e41b78016 0xd5c124802b0662 0x69416982a1059e))))) (q (q (q (q (w 0x1f9400987f2827b 0x7c625f886283db 0xe740a3807b0149 0x21c2a58dbd024a) (w 0x2a2a052c48910c6 0x32409c422194ba 0xa8c4164139821a 0x20a401c88268477)) (q (w 0x20a2123c56b0ae2 0x12f441642618ada 0x91e417849f048e 0x8ec31c82c918e5) (w 0x8ee41782471056 0x67c29982ab041d 0xc6c19882ef07f6 0x20840738499068a))) (q (q (w 0x8ec1698835027a 0xb3c00e88230c7e 0x4f6150882f1032 0x1a12083c699020d) (w 0x25f4277423b854a 0x9ce2ea85f0848f 0x12e43c6801303e1 0x81413941f18786)) (q (w 0x8161e1800b018a 0x1a4c3be84e50731 0x9343c8883b040a 0xf0c1dc83c70016) (w 0x31423d81f10f36 0xf7421c8421081a 0x233412383c2840b 0x267405d4273840a)))) (q (q (q (w 0x23340f8879b0796 0x2a1205dc273040a 0x7c43cd84e50c9a 0x2f5405d89fd0efa) (w 0x1eba102c0c50792 0x814466864315ce 0x7c43cd83cb09ca 0x2f5405d89fd0efa)) (q (w 0x335a05dc0c50792 0x91c46640c58c7e 0x12ac05d8253097a 0x12fc3cd41f18efa) (w 0x1df40f88b24840b 0x1484231840683e3 0x1ed44bc8bfd00ae 0x233405d83c50c86))) (q (q (w 0x1df420d8209097a 0x94e0f88415081e 0x94c139c4b90f35 0x103c20a877d0412) (w 0x1e6a0f8c1f10836 0x3b422c42098976 0xa8e48e802e84a7 0x302152c189110d)) (q (w 0x343c01740c18416 0xaae5de802e8417 0xba08dc2d10235 0x2d8401742bb94be) (w 0xa7e150829e85ef 0x2d3a187c5db005d 0x15fc39d431b8d2a 0xcfe430802e867b)))))) (q (q (q (q (q (w 0x23a2053c32b014d 0xdfc367434782ce 0xd363268dee8697 0x27a0c4c18909e9) (w 0x9fc04f427d84fa 0xa06140809e84ff 0x27a0d0c1a1013d 0x9c404f419f833e)) (q (w 0xa26144809e84e3 0x27a145c28b013d 0xbf404f42f585ea 0xbc6178809e85fb) (w 0x27a146c28d013d 0x1bc04f41dd83ba 0x19e033809e80df 0x27a0d2c1a5013d))) (q (q (w 0x6f404f42d385a6 0x7160e2809e837b 0x27a0d1c1a3013d 0x1b404f41a98352) (w 0x7960f2809e80db 0x27a0e1c1c3013d 0x79c04f41e983d2 0x7be0f7809e83cf)) (q (w 0x74204fc1eb013d 0x74c0d941d183a6 0x7ae0e982928367 0xd620e9c1d305cd) (w 0x2442a3429387b6 0x62c54842e785a2 0xd5c2d5854486af 0xb9c32187af0d0e)))) (q (q (q (w 0x7c427283c90176 0x18ec68d427384e6 0xf24139856f0f22 0x2332139c3c503e2) (w 0x6ca139c273097a 0x8be2a38541045e 0x7c21abc1c50abd 0x106c25c8d350f3a)) (q (w 0x149a1b2c40f082a 0x18f41ab437f9b9e 0x23342c7831486af 0x7c41e485470c52) (w 0x2ec13981830a8a 0x12ac12383648307 0x1dea0c1c183048f 0x7c41e38d65049a))) (q (q (w 0x60e0c188cd0412 0xeb4104c1bd0681 0x3b41bd8a0f05be 0x1ec410c427385e2) (w 0xbc41da42198c86 0x14942ef43158516 0xe5e1e3824c86cb 0xe5c3bd8d650409)) (q (w 0x11343cd420583e2 0x60c3c683978026 0xe6410288cc8733 0x12fc155879a840b) (w 0xe664668b59119a 0xf2405d82e7048d 0x1e743cd4247840a 0x7c60f883990972))))) (q (q (q (q (w 0x7c43c683970731 0x3dc01182b685cf 0x79426081f0872f 0x12e4477402d805a) (w 0x466178811883cb 0xf4a08fc603023d 0x2d0c0f8c4a50856 0x1c2c57a874d0922)) (q (w 0x10408f8e530e0e 0x25b45fe8c99087a 0x190c3db87af0d9a 0xe6e08c88af119e) (w 0xe6c16980910205 0x2ce4482856f1a32 0x17f21cdc5350bfa 0x3361cd80cd1672))) (q (q (w 0x137c41783cd12d1 0x1eb449e84b911de 0x233c08c88af0c86 0x158431085b9121e) (w 0x17f431e83eb0abe 0x22cc28985751a32 0x373a066c0cd11f6 0xbc40818cf70342)) (q (w 0x1edc01183068737 0xca4321800517fa 0x3360e280cc800b 0x12da183cb430d79) (w 0x184c5d083b787ee 0xee62a2854307aa 0xee45d08607076d 0x15141ea83d901ca)))) (q (q (q (w 0x8c003800881cb 0xad407d829d0082 0xbac45680f50572 0x1d1400e831d06aa) (w 0x27921dbc6cd0de2 0x138c0958429085e 0x7400443b9863a 0x4a4058812b0042)) (q (w 0x204c273831d0e06 0xedc07a80fb0082 0xe2445643c38de2 0x1d411c809d16d6) (w 0x218c485831d0e36 0xae425040758042 0x1d410b821d0712 0xf0c0a181010772))) (q (q (w 0x2c457a86bd0dae 0x139c09581290042 0x204c07d80f50082 0x1bc43668703076e) (w 0x2203ac31d0e8a 0x134437480fb0082 0x180c253409d8162 0x8c01280210562)) (q (w 0x260c4b387a68043 0x8404e81290dfe 0x8626886e901f6 0x2e9c29580bb045d) (w 0x734229845b121a 0xfac2988c950c5a 0x2ee53789ae813b 0x40648b832b0965))))))) (q (q (q (q (q (q (w 0x3d406d80d71795 0x25e4518822b1726 0x1bc438286cd12da 0x1f4c3e687d10e8a) (w 0xc7c1b688cb1216 0x35e3088c17064e 0x7420a1c2f105c1 0x254c4164217810e)) (q (w 0xb7c0f38dfb04b6 0xb9a10ec1c3073a 0x1e41bf422f8552 0xa240f380ad037a) (w 0x83c08982e68563 0x162a089c1cb039e 0xb7c17283630c42 0x18f40e2856301aa))) (q (q (w 0x7a20e5c93d0d06 0x3bc16f41cf8352 0xa7415b437f8386 0x83c153839a8713) (w 0x40c13e82710372 0x7ba0dcc1c503de 0xe6e16f82e50f12 0x434087808f0731)) (q (w 0x214a047c15b02ba 0x2441fc43b78b76 0xf0e0e281ee8773 0xcf21e2c32519d5) (w 0x7145af43c78862 0x379c6de82c68793 0xf3642581a5033e 0x40a085c10b100d)))) (q (q (q (w 0xe6e0e180670736 0xf5e170822703d1 0xf761b585c31321 0xb3437981bd053d) (w 0x168c14085fa853f 0xb360b88bc08503 0x6c00b801105cd 0x5e04582168023)) (q (w 0x68c03c827f046d 0x16b40d185428037 0x67c17741a38c5a 0x70c07780f2842f) (w 0xbb410b42ef85a6 0x102a10bc2cf05a6 0x234008427584ea 0x1b44090871685db))) (q (q (w 0x4865ca80db1106 0x360472943f7887a 0x128c25284e3004e 0x5dc65883f687f3) (w 0xcf405343f78c0a 0x16b400d43fb878a 0x100e1ec8d9e8037 0x64007801505cd)) (q (w 0x5602b8076801f 0x25b43438ac91011 0x89c0f3401989ca 0x2e4c57e41e785b6) (w 0x1edc37880f50d92 0x239216dc7b512f2 0xa24709440d8ad6 0x104621e82da881f))))) (q (q (q (q (w 0x1bc207820903dd 0x10fa0f7c2f10512 0x9c43b542098026 0xfe21dac171076a) (w 0x9fc05643f98cea 0x12a213fc16100f2 0x1edc36682b70762 0x14aa1d8c7af12da)) (q (w 0x1ac032818307fa 0x1b245c9859880cb 0xb0427b4183975a 0x10ec19c43fd85a2) (w 0x6b42d68ae48673 0x1ac201441585d6 0x81c19c406b8362 0x34fc27183d28673))) (q (q (w 0xf4c2524403894a 0x13602681d08837 0x15d4472803911c5 0x9e456c44238ade) (w 0x1bc45d8427989ca 0x1c145f181488853 0x10ae3da89790f6e 0x193a217cbb10e2d)) (q (w 0x1fc0d94439864a 0x1b40d480768367 0xbe44e28204889b 0x2b41168dce840b) (w 0x2b614482b1081e 0x52c0a480b10211 0x331c17680aa8163 0x52e146814982c2)))) (q (q (q (w 0x2daa116cd7319d5 0x14c41424289837a 0x27ea146c62d0b3e 0x42062c299018a) (w 0x564285812f0902 0xd741c0808b04ae 0x29040b080ed0692 0x142c0be408b801e)) (q (w 0x3b423b808d0a96 0x26ca097c00f02c2 0xada0becacd1342 0x55a0fdc2b503f6) (w 0xfdc07a41578536 0x1d1437886cd12da 0x1484616878b0f02 0x277c232827484af))) (q (q (w 0x55c05a8033198a 0xac6013874a8067 0xbb63a286cd0c09 0x1bbc4e687430171) (w 0x1c1405840b98dd2 0x5f44ef87d3047a 0x148a058c1f30b86 0x3554158423d8c3a)) (q (w 0xac64e68aa70572 0xbe642081490fe5 0x1cfc1c9892b04b6 0x21944d98d630562) (w 0x232c48584e309b2 0x2bc17343938bde 0xac4358440f8386 0x136443289b31ac6)))))) (q (q (q (q (q (w 0xbe222ac15709c6 0x97e2f7825b04be 0xf9c4de85a500fd 0x2bc25283cb080e) (w 0x10421e80e10f56 0x25b454980fb00ae 0x2b0c39f8741139a 0x29042f7825f0722)) (q (w 0x3c48584ab0282 0x7142dc8560815f 0x2c40fb8903187a 0x1b94057882d04ae) (w 0x48c26b88650df6 0x242c2eb84e309b2 0x97a057c1571196 0x2c606b882d1482))) (q (q (w 0x1a145fb86190345 0xd2447c83ab0b3e 0xc9c13741a3801e 0x331405a89df08ce) (w 0x55e0ab84550b82 0x17bc420814b0fe5 0x2420789688297 0x1bc403a80f5047a)) (q (w 0x30b43c5805900ba 0x1fc0a584670a42 0xe4c22187c10b4a 0xdb44168a410bde) (w 0x232c255836306ce 0x358c3c9407589ae 0x1d40ab857b016a 0x1d62eb88cb1216)))) (q (q (q (w 0x171434880b113bd 0x8e41b580af0346 0xca03ac4d700ea 0x337a019c4e309b2) (w 0x6f45d0804f0c46 0x290431f8111151a 0x337a027c00f01da 0xfac0e283570c42)) (q (w 0x13c47c85651206 0xd8c1b6882d01da 0xe1426b86ad0066 0x244c465890b0a2e) (w 0x204a019c4bd00ea 0x272425e803309ce 0xa9c1714033897a 0x13e0078dbd041e))) (q (q (w 0x138203ac0810365 0x2e3c64a8b3904a2 0x204c28b83851226 0x139448b890309ce) (w 0x20600784d70066 0xe62057c229099d 0xe9403f813b021a 0x5843e085a500f6)) (q (w 0x261203fc4871482 0x35c49689fb015e 0x42057c36d0326 0xeac2cf80d106be) (w 0x121c05788f914f6 0xdb418e8a230fe6 0x2be1f5863b182e 0xc9c616836b0b19))))) (q (q (q (q (w 0x6d40308a23037e 0x42058c19304d2 0x2fe403f8161057e 0x3460078a410bde) (w 0x15e423387471589 0x1fcc03080b1185a 0x242c057882d01a2 0x20448185d71196)) (q (w 0x139c40984e309b2 0x135c01984e5122e 0x20422b80328103 0x1f4c2148716815f) (w 0x2b3461e89b104ba 0x2c660b8327063e 0x1d61ea80751c41 0x8b46b48acd0a91))) (q (q (w 0x1cf439f893d139a 0x1f042218865034e 0x23e41d5859f00ea 0x29042f784d70ad2) (w 0x136427180b1105a 0x139c409890b1196 0xcc27289170102 0x2392019c4bd015e)) (q (w 0x12e447140758a2a 0x6e1ae801a8103 0x2be4228aa10dbd 0x12f401984b911d9) (w 0x6a4597809e8067 0xc4474883991d16 0x71431f862d0a62 0x228427288ae813f)))) (q (q (q (w 0x34627289148163 0x1bc406bc9790305 0x7ea088c7d30fa2 0xcd422e41578d9a) (w 0x27c0e284c08347 0x8ec3cf867c813f 0xf640d4878504b6 0x8142368a7f089a)) (q (w 0xd540f7837f0fe6 0x240c2dd863f0c5a 0x3c48982f1013e 0x331400d8c5e834f) (w 0x16ec0d383631b9e 0x135c178809f1206 0x139c4098033115a 0x3c25e88ed1226))) (q (q (w 0x2bdc08a86848037 0x12c204fc657021e 0x244c61680570372 0x45600782f111f2) (w 0x1fcc420816d0159 0x244c08a846308da 0x204c1aa800f05e2 0xcc45688ed09ce)) (q (w 0x1304036885c815b 0x45600781c50372 0x69e47c89130962 0x6e25e801b0159) (w 0x25b408f81d7056d 0x1e0402f805b0d9a 0x2b62908c2d0f16 0x3b45d087570f81)))))))) (q (q (q (q (q (q (q (w 0x6a60b68a4106f6 0x113c08980651ae1 0x2aac22d845f0cd6 0x173c1428b230506) (w 0x14c459c809d039a 0x25b42b68903192a 0x20b45d886e9139a 0x118c2328ac50352)) (q (w 0x232c4858775015a 0x39dc3f9816d06aa 0x3c31685351226 0x434606409d91da) (w 0x27c03d8b850276 0x5b41aa837b0352 0x2740a9409f8fe6 0xcc45684d70036))) (q (q (w 0x139c40984e309b2 0x360a00dc4bd11da 0xacc1aa828b05e2 0x3043e0409d801e) (w 0x240c43d8671041e 0x23e404e863f0ad2 0xacc39480bb0a52 0xd5426b801b14de)) (q (w 0x22b447684e71026 0x27240078033097a 0x9ca00dc4bd11da 0x12e400d403382c6) (w 0xb9c67981ce8037 0xc44260855d07e2 0x18fc29881c506ae 0x2b8413e8dce813b)))) (q (q (q (w 0x15b445540ad801e 0x30636589168177 0x13a089c5bb0449 0xcc076827d04e2) (w 0x240a019c2f10c7e 0x2742ff893d13aa 0x14740d38c3f0efe 0x23b417889130036)) (q (w 0xb7c14483ae813b 0x3c17880ed06f6 0x6f46e78dca82a7 0x121c0378119136e) (w 0x5d400782f10516 0xe145378b1902a6 0x30400782f10516 0x1be04e881311da))) (q (q (w 0xb9c060c1c305c9 0x8dc06381a101d6 0x4cc09a812d0dc6 0xebc6e782b30b4e) (w 0x29bc31f82f11632 0x274145838506aa 0x8da063c00f00de 0xc6c173807d0342)) (q (w 0xb7c17181bd0552 0x1f6178863f06fe 0x16e426185ef0be9 0x240c39a895f02fa) (w 0x242c47c8115126a 0xc94178828b1196 0x24cc2c78c11066a 0x1f208ac01b0c9a))))) (q (q (q (q (w 0x11340758b9906c6 0x24f4178828b022a 0x24cc2c7851d0efe 0x20b4608831d0c9a) (w 0x31c48b801b0066 0x1be476809d00de 0x18c4b687811b2d 0x1afc070800317d6)) (q (w 0xb72001c0410da6 0x1cfc4e6896d087a 0x3d4020800304ce 0x2e62001c91b01f6) (w 0xe001807d86da 0x1e041ca896d05b9 0x31e1fb80fa813b 0x6c25580031225))) (q (q (w 0x1bc45688cb1216 0x1ffc28e400391da 0x22b408ac3290036 0x27604e851c825b) (w 0x246c07a80fb00b2 0x12ac0a08a410296 0x359448b88cb0036 0x1f603e882c80b3)) (q (w 0x204c456801b00b2 0x1bc4768003025a 0x8437480f48007 0x27ac5b7402189a2) (w 0x34fc15b88f90316 0x128c25486030796 0x1e1c48b89cd12da 0x34fa02cc01b153e)))) (q (q (q (w 0x1be4e6896d14f2 0x16647680591225 0x13fc23e8775013d 0x55a04fc7f30352) (w 0x30fc3c583710c06 0x27c416851d1732 0x244c00d815f1216 0x22b402c881311da)) (q (w 0x74204fc65d0006 0x21c2e985dd192a 0xddc13b82a7011a 0x3b41bd83b31646) (w 0x2bc2043c00f02da 0x164c24880db12da 0x247c3c0839517da 0x14740888933187e))) (q (q (w 0x2e3c29a8087105a 0x1a9c0c0864d063a 0x232c485809f122e 0x244c00d815f0fe6) (w 0x22b402c881311da 0x8040a640598006 0x9540f540878652 0x8c40ae80ab00f2)) (q (w 0xf9c046847308c2 0x3c0b087c11742 0x27e3ba8b8e811b 0x27c03e8a410119) (w 0x3d407d80d500ae 0x359448b83851236 0x21c409815f0fe6 0xc00d891311da)))))) (q (q (q (q (q (w 0xdec224405980b2 0x1fcc0378678810f 0xc74152808711f2 0x232c25581410042) (w 0x245c53788ad0036 0x16400188ed0f0e 0x1bc4199842e8043 0x1e2c3ff836f06e2)) (q (w 0x84416851d1842 0x23b4465890b0036 0x8647681150006 0x198430180730685) (w 0x25b434384a30952 0x1bc54f4073939a 0x6c1aa82a511f2 0x1e040378072810f))) (q (q (w 0x60419a851d0c9a 0x25b45438072811b 0x21c046891680e7 0x175c001801b115a) (w 0x8440988ed00b2 0x4bc4a1807e810f 0x1fcc045c08b00ff 0x62c072408d815e)) (q (w 0x128c301848b056e 0x27e00d89cd12da 0x1ba4422807f0fe5 0x359448b808d063a) (w 0x23e42cf809e80ff 0x359448b807f00de 0x204c043807d0036 0x23b400d80590042)))) (q (q (q (w 0x83a001c4b90006 0x3c1a4401b801e 0x16600783008043 0xd0203ec00f0de5) (w 0x3c5b1407f801e 0x2360078330810f 0x2fda04fc00f1851 0x3c6e740ab801e)) (q (w 0x36e0078dbc815f 0x492088c00f1355 0x3c1ed4115801e 0x4b600785d0824b) (w 0x89a099c00f068d 0x3c0b54135801e 0x54e0078292829b 0x20a047c00f011d))) (q (q (w 0x3c1da4083801e 0x57e00782cc82af 0x6e20b5c00f03cd 0x3c14f4175801e) (w 0x3e00783d682fb 0x68614c89bf13f5 0x23e41d5859f06bd 0x5c40568156834f)) (q (w 0xe25e8002815b 0x24120abc4b911d5 0xa41a841a99aca 0x5c0ae4029866e) (w 0x1b0c48b401785ae 0x237a0dac0030367 0x6e64898003061e 0xeb417181dd1c65))))) (q (q (q (q (w 0x35418e837b05be 0xa6458283cb105a 0x1c642528c79095e 0x153c1f187651456) (w 0x104c1fa87cd0f9e 0x193446582f119e2 0xc46f848d0a6a 0x22b4278881302e2)) (q (w 0xf8420941bf91da 0x6fe0df8b1a839b 0xde45a88da50ee1 0x71431e8e9112de) (w 0x232c56283c105e2 0x14c429a864d1216 0xc46f848d1206 0x12b41ef8356839f))) (q (q (w 0x16f44c087cf1456 0x14c424684ed039e 0x240c489800311be 0x5d435a82e4839f) (w 0xbc40e2863d0de2 0xa45da82990f8e 0x7a2014c8f9066e 0xe7c41e80bf1252)) (q (w 0x33dc172837b015e 0x1b442e82a900ce 0x714056863d02ea 0x204c0b8800305e2) (w 0x240c47681cf0052 0x6d445681b9037e 0xa60da84dd1226 0x9c45a8844d0b6d)))) (q (q (q (w 0x14c44868e9106f2 0x33c2056c63d038a 0x2fe2468c79145a 0xf140d188371c71) (w 0x1de452a86cd0fa2 0x153448588cb12de 0x13b400188df091a 0x18f4189417189ba)) (q (w 0x16f44c087cf1456 0x14c424681710886 0x2e3c489800311be 0x244c0da802906b6) (w 0x5c60e283ce8053 0xac40ca877111fd 0x9d414e841d1182 0xedc0bb82b50572))) (q (q (w 0x102c38a848d0656 0x29c3b8896e8373 0xc46f848d1216 0x24944cb869c837f) (w 0x2304654829b04ea 0x6fc2c885950782 0x13746bc87150372 0x242c465848d09da)) (q (w 0xc46f832b0c9a 0x6fe4898029036a 0xae425680271aa1 0x24fc2468927154e) (w 0x1f343e786871456 0x10242de88531302 0x6d4195864d037e 0xc46f89130052))))))) (q (q (q (q (q (q (w 0x76c02f86c08053 0xabc74881c511b6 0x9043d2863d053a 0x249411c8a810782) (w 0x19944d98ac50816 0x1f1429883090872 0x1bc43888683127a 0x1db43b289e911f2)) (q (w 0x2b0425185910b2a 0x237c48588cb091a 0x193448980290006 0x7fa0dfc903036a) (w 0xc46f81bf0b26 0x6d432689130052 0x4140ca8b70837f 0x25439b86f50d66))) (q (q (w 0x20dc18580df06e6 0x215c4428a5d124a 0x1b34341893d098e 0x242c46587c70f7a) (w 0xc46f84930c9a 0x249441b8094820b 0x656341893d110a 0x41632681050cc9)) (q (w 0xcd425181950ec9 0x6fc2498105064a 0xa400188df1216 0x123454d4105836a) (w 0x237c01481b5020a 0x6d455189130006 0x1dc425740298052 0x416017848d014e)))) (q (q (q (w 0x27c08780550695 0x6fe0b1837b051e 0x73e001843711bd 0x73c0b18c150759) (w 0x139410589e90f8a 0x237c14582f1005e 0x22b41bd80290006 0x4a4262840a82c7)) (q (w 0x5e4095846f0866 0x13941dd8569066e 0x21144b687810e06 0x1db436681a30de2) (w 0x1d943418919005e 0x2b32094c48d0416 0x19344c084c30a32 0x43402a815b0a1a))) (q (q (w 0x204c5d38c0d1bf6 0x121c14781670252 0x21140d183c50fe6 0x1b3449e87810f8a) (w 0x1d944b689e90de2 0x58c017820b0eda 0x175c48588cb1206 0x145c456837b0052)) (q (w 0xf9202ac00311be 0xcd42228427032a 0x2b043b28045064a 0xaec54a81811316) (w 0x19340e4848d0416 0x1542a6801d122e 0x11600188df1216 0x31f414788450fe5))))) (q (q (q (q (w 0xeec3b6858f0de2 0x245c01486a50546 0xc46f848d03aa 0x23e45a3878e80ab) (w 0x4a6352815f0ad2 0x37ec07b817f0061 0x185c03081bf01aa 0x27c1d187f3021e)) (q (w 0x44411a8129051e 0xc5424180551026 0xa4246837b0d4a 0x57a07bc00311be) (w 0x32094c6a50d1e 0x37ec16b80310cf6 0x27c0df83a3021e 0x15440981110252))) (q (q (w 0xc5407b89030c7a 0x23b44ac84830d4a 0xa40a0837b008a 0xc46f8e69115a) (w 0x18140cc83c6801b 0x273435780a70e86 0xcac07d86e90dde 0x11628181148063)) (q (w 0x307437482b11181 0xcac05c405581f6 0x8c012885e813f 0x15404f80f50d16) (w 0x102c38a848d0656 0x1b0a011caa309da 0x1e1c48b40258006 0x32012c813004a)))) (q (q (q (w 0x87a02ac1b51aca 0x99439f8259139a 0x2a2c35e871706ca 0x11202ec32b00ba) (w 0x1fcc241814b04fe 0x1c5c1088752808b 0xb7c0528a8b03a2 0x156402281d300be)) (q (w 0xc402b805d0fe6 0x15f447a80d501be 0xe142eb890b1196 0xc46f80290906) (w 0x9432e810102ca 0xdac1b1805511da 0x6d419580b506ce 0x70c16f400d801a))) (q (q (w 0xa625f800c804b 0xbc018c03b11c1 0x116001800d0077 0x156036806705cd) (w 0x239202ecd6511a5 0x78c02240678352 0x34001800b11ae 0xc3c036c00311a6)) (q (w 0x25441cd822e813f 0x12bc34580d5003e 0x1f3c1f08a2b0816 0x13b426e8cf10826) (w 0xbf424688e7116a 0x2fc412864d0c72 0x239454d800b11ca 0x22842b6848d0016)))))) (q (q (q (q (q (w 0x2c036809f11ca 0x6e2036c045001a 0x13b4246864d039a 0x22d44738aa309ba) (w 0xc02e8067013e 0x1b432e800d0016 0x8cc0bd806d808a 0x1b4022865d11d6)) (q (w 0x14f415c40458052 0x1f3442980a7154e 0x137427680d3159a 0x14b4654829b1512) (w 0x1b6246864d0656 0x3402280030079 0xf425f805c807b 0xf6001800d0062))) (q (q (w 0x176006820d0089 0xbc02280f11141 0xa6014805d007a 0x1e9431c82f50341) (w 0x1d9406a8553127a 0x128c54a8a270132 0x2c445088a50c9a 0x1234014869f0d42)) (q (w 0x2c001801d005e 0xa601e8045001a 0x1b425682ed0ef1 0x239c471802307c2) (w 0x740058067116a 0xbd46928d65091a 0x2a8c26e800d0c72 0x17601e802f0052)))) (q (q (q (w 0x1ba41c68b1701e9 0x12fc02e406d8e7e 0xc2fe405d801a 0x34022805d0d26) (w 0x26600580668007 0x27e0148d650005 0x8c2e083e1029d 0x239c551848d09ba)) (q (w 0xa404c809f116a 0x3402e869f0d26 0xe001803d008a 0x1eea011c24d0b0d) (w 0xaac01e4029869a 0x1142eb802280bb 0x19a011c05d001a 0x74006800b097e))) (q (q (w 0x1dda033c03d0046 0x166a04cc5c107c2 0x1a2c42f8105031a 0x1e54205848d0e96) (w 0x2a2426e84ed0e26 0x1c8a04fc02f0656 0x27c0c882b907ea 0x193404c85690bae)) (q (w 0x114017832b091a 0xf401180670006 0x8e25f88e68007 0x340118cb30005) (w 0x11e4482400380ba 0x8e0ea889e801b 0xae2019c0331051 0x238201ecceb0336))))) (q (q (q (q (w 0x1400140238046 0xc4431083f2800b 0xbc408c81e9005a 0x32016c1c50516) (w 0x190c3d684ab02e2 0xcc45240458006 0x2492019c8d71016 0x17628283c5012a)) (q (w 0x1ebc34387b70d9a 0xc32187ad127a 0x2562c0898080cf 0x2662e1837118fd) (w 0x18fc07382a91acd 0x238c0ea88fa813f 0x1d603a8904814b 0x227a011c02311a5))) (q (q (w 0x24c45240b58126 0xb445040b9920a 0x18841b48cac81a7 0x1f2c07689d71212) (w 0x237441583eb038a 0x172c01040e79202 0x3c634c81071a6e 0xa07bcc810005)) (q (w 0x104407d4101885a 0x3dc0808033175a 0x25b43db86cd0de2 0x190c3da89790f5e) (w 0x22940ea88e50006 0x41648280030172 0xa741c480b307f1 0x3ec020843d0012)))) (q (q (q (w 0x43e2c4810781ea 0x1bc407b810500ea 0x1ebc4b687b70d9a 0xf22082c0030c86) (w 0x130402a411587d6 0x714178811982ea 0xc2eb81150fde 0x4a60498002822b)) (q (w 0x182c6df80211565 0x275c02581690c32 0x4a440086c712ea 0x861f5817b0202) (w 0x5ec010802d115d 0x3dc0878105022a 0x25b43db86cd0de2 0x8600186430f5e))) (q (q (w 0x15c41e480a50fdd 0xb61f580030bae 0xb40bd84b901a5 0x1c1c2d48390805b) (w 0x18c08f8e5304da 0x3ec3698041087a 0x1bc43a2826701ea 0x1b340bb87af12da)) (q (w 0x12e00186430f6e 0x3d2031c0030ae2 0x19d2063c0e7018e 0x48400483890166) (w 0x5dc07a80fb0082 0xa3404080098456 0x18c06680f7018e 0x1d140828021005a))))))))) (q (q (q (q (q (q (q (q (w 0x25b43db86cd0de2 0x2a7400186430f5e 0x15c405688d48043 0x227c05a82f10bae) (w 0xc01088e111ae 0x1bc4366896d021e 0x3dc32187b70f5e 0xb6001802111b2)) (q (w 0x14d4023804b11b9 0x2446a404791b2 0x1bc4366896d008e 0x190c3db87af0e8a) (w 0x234c00188d901ee 0x84470802d0046 0x2eb416d4009808a 0x91c00f81010066))) (q (q (w 0xbc4472837f013e 0x229405c81d5015e 0x1ed44bc890501ee 0x7e00184ab0c86) (w 0x84c00f832712e1 0x84432187b70d9a 0x228a00fc00303ea 0x2a9c1e589eb014a)) (q (w 0xae40c581970202 0x1edc36687af0666 0x25a2010c0030c86 0x2bc0a1402381b6) (w 0x16e40fd8690805b 0x3540e289d7018a 0x1b340fa81f31932 0x190c3d6893d0f6e)))) (q (q (q (w 0x7c1f580210006 0x190c17687b68043 0x33400480210006 0x7e0048003003e) (w 0x2b4154805502e9 0x2d4178802d0bae 0x18f40e28003113e 0x23540c589ea8043)) (q (w 0x2a9c6aa82b90796 0x190c3db87af0d9a 0x84401083270006 0x7c0068009003a) (w 0x2402288e08013 0x142c3ab4009803e 0x4b40aa8064803f 0x11f403d81330276))) (q (q (w 0x290400f80fd0022 0x1f5c1aa80ed06f6 0x4040c1880b1052 0x175c47288450fd6) (w 0x2445280b903aa 0x1edc37884ab153a 0xc32187b512f2 0x2cc201401f917a)) (q (w 0x1040708307053a 0x32645fe86bf0e9a 0x1d42c48187178a 0x2a7400488bd003e) (w 0x1b3437887450956 0x190c3d7896d0f6e 0x15dc001401f8006 0x111c4d087168043))))) (q (q (q (q (w 0x1324001402d8ec2 0x308c03282308067 0x2dc45340458022 0x1f543a98079008a) (w 0x200400180ed1482 0x109401640458fc2 0x14845c981831762 0x2114022881f175e)) (q (w 0x1904080803303a6 0x1edc37884ab153a 0x1ed44bc87ad127a 0x190c3d7896d1962) (w 0x18cc1be402d8006 0x116c29582e707b2 0x3254266890d08a6 0x15d447185310c5a))) (q (q (w 0xc0ea80930bae 0xb601684cb07d6 0x2cc69f84250835 0x2ff40208137053a) (w 0x1ebc4b686cd1932 0x1bc45e287b512f2 0x1edc3a281870e9a 0x2a74019c0030c86)) (q (w 0x240168cb10956 0x190c3d7896d003e 0x68469f40458006 0x3b40ab828d0102) (w 0x1ebc4b687b70d9a 0xc32187ad127a 0x12e491842e808f 0x11c02584b91049)))) (q (q (q (w 0x1d1431f81770042 0x32c42558a9d0d9a 0x1edc37887af12da 0x74c02280030c86) (w 0x190400f802d070a 0x228a016c0030012 0x5ec14685750126 0x116001896d0042)) (q (w 0x114193826312e1 0x7c3db87af0d9a 0xb400480030c86 0x23ec0c58e20803f) (w 0x4ec26b806f1522 0x440a480a100fe 0xaa4284815906d2 0x2fe4173852b021a))) (q (q (w 0x1ebc1f5837b0bc2 0x2e9c5df80030c86 0xb60b6828f090e 0x2b1408483710855) (w 0x2e4c21286f70e2e 0x20bc5ca8bb1175e 0x1fd40108915005a 0x233c0808845102a)) (q (w 0x24f43db86f1121e 0x190c3da89790f5a 0x5ca016c8af0006 0xc01688ef0aee) (w 0x7c4578009120a 0x23ec29c8c94805b 0x63415b86010aea 0x24f43db86cd005a)))))) (q (q (q (q (q (w 0x241400186430f5a 0x792016c01f0012 0x233c487802d0066 0x2d200fc009003e) (w 0x7c001801d0aee 0x2364019402d8012 0x140c00840339162 0x208c0fc8de901e2)) (q (w 0x12c242816f11ba 0x21146b487e50042 0xcc46984fd02ee 0x1b340168005100a) (w 0x190c3db87450de2 0x7446c88b10012 0x16001801f001a 0x16002801f0bf9))) (q (q (w 0x14004c56b0005 0xa1418e8070801b 0x18b42cf82b50762 0x1042b389e1023e) (w 0x4a407a80fb087a 0x1bc42a6800d02f6 0x1ebc4b687b70d9a 0x3600180050c86)) (q (w 0x41a00fc02f1539 0x32c426f802f1962 0x25b43db86cd0de2 0xc00686430f5e) (w 0x15bc002400d803e 0xada006c003001a 0x7c200fc11f1bda 0x2bd43a683070166)))) (q (q (q (w 0x10400f87070e16 0x25b407a80fb087a 0x1edc3d786f10d9a 0x1400185670c86) (w 0xbc64788b4803f 0x842b7801e8043 0x360018005001a 0x15bc00688cf003d)) (q (w 0xd0a002c003000a 0x1cc4013874b17da 0x78424784a904f2 0x2a7440484e515b2) (w 0x1edc366864d0a0a 0x24f43d7868712da 0xc00286430f5a 0x25441b805c801b))) (q (q (w 0x1ebc34387ad127a 0xc32187b70d9a 0xc002800d012e 0x33f407b8218801b) (w 0x1ebc343800d070a 0x3600180050c86 0x1a1c3db86cd0a09 0x2241cb401f8f5e)) (q (w 0x235417880ac8043 0x190c05487ac804f 0xb600280670006 0xb4473801314e9) (w 0x462016c00d0006 0xfac0e282f116be 0xce47288a111a6 0x12e444f802711ad))))) (q (q (q (q (w 0x9e2eb80030ae2 0xca020c4b9113d 0x102013c00d004e 0x9c019804182e6) (w 0xf4a013c00d0006 0x2a4456d856709da 0x15c21e80770316 0x25b43db86cd0006)) (q (w 0x1c743a78bfd0f5e 0x1b34178801f078a 0x190c04c828b0f6e 0xc004817b1142) (w 0xc01380090082 0x2a74016800d000a 0x1af402180f88013 0x2504010818f0e36))) (q (q (w 0x12541b7837117ae 0x31e44928603077e 0x1a1c36680dd0c9a 0x1edc378893d0f5e) (w 0xc32187ad0d06 0x26002802d0012 0x2ed418c844b0079 0x1d14195864d069a)) (q (w 0x1eb449e87b70d9a 0x190c3d7868719fa 0x512006c003070a 0x7c15a86030612) (w 0x24f432686830d9a 0xcac32187b70f5a 0x14004800d0006 0x7c2b3833c8043)))) (q (q (q (w 0x24f41ee86cd02ee 0x288421887ad0f6e 0x1da432187af0d0e 0x8400680030656) (w 0xf2006c0050012 0x24f415c853d069a 0x1d1436680a7154e 0x1ebc3d6801f153a)) (q (w 0xcac321844b0f6e 0x3400280090006 0x64c2bb83fa8013 0x1b3449e82b9069a) (w 0x1ebc3d6801f0e8a 0x190c55184ed0f6e 0x227a006c32b0006 0x2400684b9087e))) (q (q (w 0xa006c003000a 0x21143b040218aea 0x2b3464a88e4804f 0x137427689810b72) (w 0xb632187ad127a 0x6442478bed0e95 0x128c25480730b26 0x238c0168a611522)) (q (w 0x234c010801f078a 0x24f434387b70d9a 0x1ebc4b68cb10f5a 0x8654e80030c86) (w 0x13a426d853b004d 0x8460285210aee 0x1bc40048cb1153a 0x24f43d7896d0f6e))))))) (q (q (q (q (q (q (w 0x190c3da89790f5a 0x360018005001a 0x236c00f832b0051 0x1edc36686f10e8a) (w 0xc32187ad127a 0x7c41b8066803f 0x190c3d6893d012a 0x123463c401f8006)) (q (w 0x190c3d68683003e 0x1eb43418cb70006 0x1400680030c86 0x108419e40038012) (w 0xdd40d88082800b 0x88c14840098006 0x1cbc59b8361024a 0x4d41ce400d8006))) (q (q (w 0x70c16981e90206 0x15bc452401f8006 0x1a1c51a8b548043 0x187c072402792da) (w 0x35a014c59f13fa 0xc035402d8dde 0xf600182c08067 0x6aa020c0030589)) (q (w 0xc16340438006 0x11e00181de808b 0xb0a02ac0030595 0xc167405d8006) (w 0x19600182d080c7 0x672033c0030541 0xc0d6406b8006 0x1c600181b080df)))) (q (q (q (w 0x1cba039c0030579 0xc17540758006 0x1ee00182f280f3 0xbea03fc003052d) (w 0xc17f40818006 0x16600180588113 0x88a049c003062d 0xc03e40958006)) (q (w 0x25e001832080fb 0xcea046c0030119 0xc1a240998006 0x286001834e813f) (w 0xd62052c00306a5 0xc1b040a78006 0x2b600183748153 0x2e72057c0030741))) (q (q (w 0xc01f40b38006 0x2d600183a8807f 0xfa205bc0030491 0xc1f740b98006) (w 0x31e00182ac818b 0x1002066c00307fd 0xc20c40d38006 0x386001843481af)) (q (w 0xc0a072c0030249 0xc06140e78006 0x3c600182948187 0x3ca01cc0030071) (w 0xc04d40f38006 0xd600180348137 0x46a064c0030191 0xc1d340f58006))))) (q (q (q (q (w 0x3e600182c881ef 0x10ea07ec003040d 0xc06541018006 0x40e001814c8197) (w 0x242029c00300a5 0xc0a940918006 0x41e001813c820b 0x4e2084c0030349)) (q (w 0xc169410d8006 0x456001819e821f 0xee208cc0030309 0xc041411b8006) (w 0x47e00182168107 0xbba090c0030799 0xc0be41258006 0x4ae00184228253))) (q (q (w 0x1052096c0030671 0xc1fe41338006 0x4de2b788ac8007 0xb9a013c64d004d) (w 0xbc408141398196 0xe2c5f3804a8277 0x1edc378874506da 0x193432187af0d0e)) (q (w 0x17f401d86c2827b 0x5160db88de8287 0x1012086c10d05cd 0x237c24681431c7e) (w 0x2340de800e8293 0x24403389170297 0xb8a0a6c119021e 0x1edc06a87451152)))) (q (q (q (w 0xc7403386431932 0x5320a7c10f0232 0x53631f814f097a 0x17f44fe8613029d) (w 0xbc0a688dd0286 0x45c711414d8122 0x53a08bc64d0ed2 0x3b402741538c7e)) (q (w 0x1bc400a80fa809f 0x190c4b887b704b6 0x43c08c831d0122 0x20b4140804e802b) (w 0x19741c283830d52 0x43c048800f037a 0x23b431f80670232 0x643c084eb08c6))) (q (q (w 0xc74476881309ca 0x6f402c8015029a 0x19c0878091001e 0x13e25e81190c7e) (w 0x13c48986ab012d 0x540a6865d070a 0x3b43b9882c809f 0x14c00d830d05c6)) (q (w 0x1f344c184a90796 0xc7450f80270f86 0x6f402c881309e2 0x19c0878091001e) (w 0x12ec48981190c7e 0x13e00a814d009e 0x24c2029c89311bd 0x193408c831d09ca)))))) (q (q (q (q (q (w 0x42c4694155829a 0x3c0de805902aa 0x5402780530c72 0x19c0878091029a) (w 0x324173410b8232 0x43c08d8067018a 0x5543df840482ab 0x24446f848d003e)) (q (w 0x13c085814d0232 0x5608584bf002a 0xa2c03e81bd03d1 0x4a40a588ae809f) (w 0x464087809100ce 0x2b444f407d802a 0xbc03e863f0bfa 0x2f3a03ec0150122))) (q (q (w 0x228403e880109e2 0x46431f812902aa 0x1f625c8015024a 0x2282027c10f009d) (w 0x13c44f810b8556 0x1f400a81190122 0xc120a5c01502f6 0x46404884bf009e)) (q (w 0x13e0a5807d002a 0x4c09486391225 0x52c02788dd1156 0x5608c801500fa) (w 0x3c0de808d0d55 0xac0b5400f812e 0x6f404f82e101d6 0x19c0a98917011a)))) (q (q (q (w 0x43c08d81190122 0xdb453b402b8c7e 0x4d41c7804f85c6 0x365c420807704b6) (w 0x139c00c873f0f02 0xac0a788ed1026 0x46418e809100ce 0x55431f8015021e)) (q (w 0x244033800f024a 0x542eb810f0232 0x13a007c63f070a 0x24f449c804f86c6) (w 0x18fc0338a1f0f7a 0x53c481881309e2 0x55400784bb0056 0xc7401c863f024a))) (q (q (w 0x3e00a810f0232 0xe401788490285 0x2662015c00f002a 0xc7401c840d0032) (w 0x14c01580150232 0x15ac2204019801e 0x6400780150072 0x4041c0821c80a7)) (q (w 0x101441680c500b2 0x2440338511017e 0x46418e810f0236 0x6401580150bae) (w 0x3c46f80391206 0x1c9c00a400f80a6 0x25c015865d070a 0x3e00784bf001e))))) (q (q (q (q (w 0x4a425e8a0b1159 0x175c08c80390c7e 0x49a00cc00f002a 0x640078091015a) (w 0x235c2b588de8057 0x15ac0f188ec80a7 0x1dc2ed88e480ef 0x17f400a803900a6)) (q (w 0x204a00ac0190056 0x82407e88df05ee 0x46418e8015060a 0x200200ac019001e) (w 0x7c44f815505ee 0x6400a86390252 0x24408c831d001e 0x3a00ac56f001f))) (q (q (w 0x2c2c05940198ada 0x2f64025402b975e 0x28c4131802b116a 0x1bc42558a9d000e) (w 0x1ed44bc87ad127a 0x190c3db87451246 0x124420d404b801e 0x1d3418386bd09c6)) (q (w 0x1bc40ec899e80a7 0x1de00786430f6e 0x3ea03ec1d9001d 0x14d4460805300b6) (w 0x3c5e284ab153a 0x4bc3ba8d9080a7 0x76c52080610fd6 0x14c196821b1016)))) (q (q (q (w 0x25a40dd807d12e2 0x1bc4033807706c6 0x1edc3d7896d0e22 0x239445e800f0c86) (w 0x544808039120a 0x5601c804b020e 0x4426b85cd0155 0x16e43ba8133019e)) (q (w 0x96c13485f50fe6 0xdb42cf800f00ca 0x14d403c81a70bde 0x25e45d884b48023) (w 0x1d043a185c11526 0xdb45c38a31187a 0x4461088128097 0x2a74007836d0096))) (q (q (w 0xe448188cb0956 0x105c07880848023 0x17545b28049077a 0x17d412881d1140a) (w 0x9a43f984870116 0x3c01c806704b6 0x300c00d40498b3e 0x19c05282e7027e)) (q (w 0x14e273809c8037 0x24dc588841f0cdd 0x14d402d805f00a6 0x355a029c4e7001e) (w 0x14fc5d080bd0312 0x167c0328407077a 0x19c17180730036 0x1c406d80ed0c7e)))))))) (q (q (q (q (q (q (w 0x6e243802900de 0x74413d82510be9 0x1fcc243801b07da 0x3c01c805700c2) (w 0xa403780230b3e 0x6ec0248b0900ce 0xa40c5806f0046 0x3c0338011105a)) (q (w 0x54489891711da 0x15dc00740118972 0x5400c8902802b 0x3a008c0110072) (w 0x1ed44bc8ab70256 0x4425c80158c86 0x23b461280108033 0xe1c498401b8032))) (q (q (w 0x44272801b0c9a 0x1c3a011c01911da 0x256c60f40298cda 0x1ba45e24049865e) (w 0x14d40c5806b004e 0x584409405b801e 0x1843f9801700a6 0xa4384805b03b6)) (q (w 0x232c2558a9d0e2e 0xd9c1b58023001e 0x6ec31f80ed05c6 0x13941c1882d12d2) (w 0xd8c01c801111da 0x5e03380190036 0x5c5d0800519f1 0xdac1b3882d0092)))) (q (q (q (w 0x6c01184e50706 0x44326853511da 0x3c2b684b90032 0x1601c80191206) (w 0x139438b891b1761 0x1394609826304ba 0x1c406580548023 0x74405c8b64802f)) (q (w 0x1200cc09f01b6 0x15bc3614005897a 0x3c01c85fd08f2 0x4f446f401b800a) (w 0x22c40078005153a 0x6e00d8037000a 0x1a7c46980110095 0x237445888d71a4a))) (q (q (w 0x18e40078039153a 0x6c002803b01f2 0x6c002803b006e 0x9ac4d1803a8023) (w 0x6c00780050022 0xe405188d68023 0x20200dc00f000a 0x19403f82e50032)) (q (w 0x18e4007803900ce 0xc74036401981f2 0x94c0388095004e 0x1a7c46984e50032) (w 0x18e407c80311a4a 0x19c46e88230036 0x204a00dc011000a 0x5401740238f7e))))) (q (q (q (q (w 0x5600d88930036 0x23a013c165011d 0x3845b480c3028e 0x19430982d505b2) (w 0x144086402982ca 0x59403383d509f6 0x19c0328016806f 0x1fcc1438c0c802f)) (q (w 0x36c0018a230192 0x20b4007806706c6 0x51c0ae40038022 0x1cc02c8e21049e) (w 0x163c53886de8077 0x5c2a281ed063a 0x1c41ec80cb0066 0x141c5b481468067))) (q (q (w 0x7f40264049804e 0xdc0a3802702ba 0x5940078039002e 0xba401d806705d2) (w 0xa4241816500ce 0x14019800e802f 0x5c05c8048800b 0x120c00180051bf6)) (q (w 0x4c41689130046 0x44032864d002a 0xe00d848d005e 0x379c19f80c5100d) (w 0xaac412801901aa 0x440338d250d3e 0x6c00180f90c72 0xe00d8003035e)))) (q (q (q (w 0xc01c857716dd 0x29f404a4005801e 0x4401c8260802b 0xb9a008c003001e) (w 0x35407480e3002a 0x3c13580110032 0x2292001c003000a 0x17042a44005826e)) (q (w 0x135c5d88801158a 0x2e4c2cf8b0b084a 0x228445588af0a3a 0xc032889b103e) (w 0x24f43db86cd0de2 0x190c3da89790f5a 0xc01c88a5001e 0x2282008ca9d006a))) (q (q (w 0xc00880350f3a 0x208c01688d28023 0xb445040159162 0xc007889b103e) (w 0x20bc467802c802f 0xc7408b401991de 0x20c06280b70032 0x5400b80470012)) (q (w 0x190c3da80110bae 0x2a74007806700ca 0x561018c108023 0x31418e8075122e) (w 0x29c07780eb0132 0x23b407280470c7e 0x19400888ad11be 0x82008c00300ce)))))) (q (q (q (w 0x3c0018039006a 0x22b200bc00f0aee 0x91422b80031386 0xb8407781d11696) (w 0x394023863f014e 0x5c456890311be 0x3c01c80670022 0x2bec47640118006)) (q (w 0x12ac00b882d0286 0x44448940178022 0x20b405f80dd0292 0x11c2fe850f1206) (w 0x12ac00b8305003a 0x4600180390022 0x3c00180390041 0x5c07b8b14802f))) (w 0x5e008800f0072 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16107708528),(1,1876033),(2,1117019164310503465),(3,175926223011871),(4,1139542662489759937),(5,2040039),(6,1139547610292076737),(7,1876008),(8,16644874398),(9,15100485719),(10,1134992876393734204),(11,136354810765398),(15,103914855784488),(17,9150287690829337870401),(18,855785094337585192),(21,7748752015863206564341211862499359),(23,1015895),(24,136903559970902),(26,12953002096),(28,1892581),(30,12684992669),(31,125350835830825),(32,1098979476094877844),(33,101166680875141),(34,135252682408086),(35,1581241),(39,614092616356383627935341879359),(44,12685000861),(46,103366442385556),(49,2072821),(50,2007269),(51,179),(52,309521583738535046932978999313),(58,16980123837),(61,16711647396),(63,16711663766),(67,77379554359465331444252831),(68,139100570230917),(73,16711450772),(74,16711647365),(77,131956697735289),(80,1117010918040862750),(82,118208171581587),(84,16980123796),(87,134153372139668),(88,1135030264285339712),(90,16711663751),(91,1098981675520901253),(93,1080969470597922857),(96,9076626844463137873960),(98,1031425481684263045),(99,135802304004260),(100,10537312403),(102,9003020020399597158428),(104,1135039055009685597),(105,135802304004244),(107,139100570230931),(109,12819202207),(114,15369511103),(115,4021678473083544256540),(121,118209849376918),(122,1031430429889413293),(124,2039993),(126,12953559197),(127,1035953273654157408),(129,1085491218207932575),(130,135255299727510),(131,10604216350),(132,11074052136),(133,123158187925568),(135,1515560),(137,62129319977052),(138,11611185192),(142,7896071240446439505981),(143,16979959848),(144,74357202876397767940112424),(146,14429511720),(149,123153423269929),(150,72543998654959403146461297),(152,136904230830166),(156,86321663197318),(157,1085491218207727656),(162,117655798071382),(168,138555176222816),(185,123708011126896),(217,136353804157048),(222,11745419304),(224,1035951067181654112),(225,11208286248),(226,15503515688),(227,1121513962543554646),(229,1860113652045766696),(232,1035923583015108649),(241,68727060881505),(257,138548934877277),(272,14648255073431129735172),(287,25635987503),(293,549486988798468127),(294,16711688304),(297,87421308928086),(341,794711),(367,104465954029718),(371,9798992004),(376,12953526312),(378,16711622696),(379,5838962717),(449,563003285909807135),(481,1040432680804614184),(552,4612235513111626752041),(555,1117024657037123625),(575,68723839197225),(623,4464589500728956428319),(715,229256563826765),(749,68727060832343),(766,16913186940),(835,3416445),(862,1823994134176776196),(880,68725987049534),(888,3547417),(907,1783483730447679532),(930,3547457),(944,277330608654923736974124138512),(991,68724980195357),(1054,963857191810539654),(1097,136354475212887),(1120,1819512527936544812),(1133,153937466695687),(1170,25636610110),(1175,85772041625732),(1177,563017030879158364),(1182,3383679),(1202,67074571878460),(1212,3514721),(1231,66524816064560),(1262,68725315715094),(1264,1035953271506673728),(1301,3449175),(1304,175926222913567),(1310,136902083264576),(1354,6174728214),(1358,876630),(1371,23623344225),(1395,27985150020),(1401,18858262596),(1407,712726),(1413,23623114781),(1415,134702926594214),(1422,68725986787357),(1435,136905372770497),(1438,123709420404822),(1479,136354743590953),(1481,23623114843),(1497,193522435891280),(1499,1711436585461653596),(1506,18790817797),(1519,1720568579890094159),(1544,68725987049532),(1552,6510067741),(1554,8389402686),(1599,68727597809726),(1612,991254),(1613,66526292525078),(1628,8120352776),(1659,1040435979876712614),(1660,8389492833),(1664,8389509217),(1682,1153058410315161784),(1715,9076667380160198443158),(1734,855785095411523719),(1789,1116980128896811128),(1813,127004733988935),(1844,136350046027863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695797 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xc45680a111bd 0x5e00b80110282 0xc00780390009 0x3c2bb8034800b) (w 0x40c4494019800a 0x1402380170022 0x240c00784570032 0x28f4002c0190072)) (q (w 0x1a7c08540118006 0x1407c86391a4a 0x3c05d80030022 0xe01c8003114a) (w 0x140018b370001 0x241410181128003 0xe4018800902a2 0x3e459b8001025a))) (q (q (w 0x1400180e5016a 0x4632e80148013 0x234a00ac4bd0009 0xe400a88d703c6) (w 0x1425f80010012 0x2cdc00888ea8003 0x20f405780fd063a 0x18e408280e5016a)) (q (w 0x1400685fd00ca 0x2600084ab0006 0xbdc06681e31015 0x342fe80390012) (w 0x20f405780fd063a 0x39405a80010956 0x1940028639020a 0x2600284bf0006)))) (q (q (q (w 0x2cdc47580d11529 0x4255800d01aa 0x140018639020a 0xbdc2ed88068023) (w 0x12ac00685fd0022 0x25418e80c50002 0x41400480e305ce 0xc07280b50c72)) (q (w 0x600280f900ce 0x2400086a3010d 0xb840e8824501ea 0xe4033863901f2) (w 0xc07280b5001e 0x4240204001800a 0xb9c02180da8007 0x19c07680a505c6))) (q (q (w 0x16092810f0c7e 0x1c11f82150055 0x1d1455b81071462 0x25e43d6893d0f6e) (w 0x1472003c6430f6a 0xb8c06d811f0406 0x25e400380ed000a 0xfc321810f0f6a)) (q (w 0x454e863f00ce 0x35c04482e6800f 0x3cc0e280fe8013 0x40878c9901aa) (w 0x39a003c0070256 0x340467c86e10486 0x2405888af1822 0x49408788a10246))))) (q (q (q (q (w 0x27840e282e0801b 0x43c0338c2106c6 0xfc00688010002 0x431f80071142) (w 0x245c1b68c24800f 0x43c0028009105a 0x19c0274005824a 0x144098c210c7e)) (q (w 0x22b4476803f021e 0x92002c001000e 0x22400480db04a6 0x1d82003c10f023e) (w 0x2edc5d98bdf00d2 0x17f432684e50b2e 0xfc5858805000e 0x1a1c49e89791726))) (q (q (w 0x1ebc3d687b51046 0x2364469864309be 0x227c45888df11aa 0x24ba002c001000a) (w 0x47c05b8d670012 0x19c31f81250152 0x2b9a003c07505e2 0x147449987810a6e)) (q (w 0xd42eb809a8013 0x32409c400d8002 0x1e0318006801f 0x22006c00d0009) (w 0x245c47c864d09ca 0x26006800111da 0x24006800711bd 0x34476803f000a)))) (q (q (q (w 0x1e25e80058002 0x45412980db00fd 0xb82004c07b012a 0x2402c81bd0702) (w 0x18e427283831046 0x1c44f803100ce 0x2c72004c00505ea 0x1c0188805023a)) (q (w 0x12004c0050012 0x1412680090262 0x1c0a288d50aca 0xfc00080050c82) (w 0x16000800711a6 0x43c0de838105bd 0x43c0e18d8c800f 0x3615580048013))) (q (q (w 0x46476800b0381 0x35464d8e2b18fd 0x18f467b82e506c6 0x4ac07f810f038a) (w 0x340338005005e 0x3c40340158002 0x24c03d801f0f7e 0x23b431c80f90242)) (q (w 0x22841258825002a 0x14017848d0c9a 0x2c4728569001a 0x34471801511da) (w 0x54476824d0002 0x15c40084005801a 0x4002800d11c6 0x2354005c4b9000b)))))) (q (q (q (q (w 0x4c002400d8002 0x12006c00d0023 0x3447c8013897e 0x96c1e140158002) (w 0x35465c899f00ae 0x714170836305ca 0x235c033810f0c7a 0x227c00a85670aea)) (q (w 0x5e00281730016 0x5c002800b1679 0x662b38014802f 0x6ca008c011002d) (w 0x4246fd401b8956 0x3c069805d008a 0x2c3c001401d8012 0x16400381bd1bf6))) (q (q (w 0x19c004801d001e 0x37ec060800e8007 0xf402180c700ba 0x19c00180db022a) (w 0x12341258023105a 0x44087801b0c9a 0x4ec7344003802e 0x140088003115a)) (q (w 0x15d400a4003802e 0x260238102800f 0x39a4007c0070005 0x236c1104011802e) (w 0x1bc45158717178a 0x25943e987cf0646 0xbc326847f124a 0x2445688cb1216)))) (q (q (q (w 0x2bcc5e2401d800a 0x37c06c86bd07a2 0x11444608aff091a 0x5400b802f0c9a) (w 0xbc3268451003a 0x232c0088009115a 0x14001800f1216 0x1425f8017002a)) (q (w 0x640e589008007 0x1c32187ad021e 0x4c00180171226 0xc2b588f88007) (w 0x159400140058002 0x15c446f4005800a 0x400588d50006 0x2c46a8003038e))) (q (w 0x15c400640078002 0x1c00d80098006 0x2c4ee80068017 0xb841b182e501aa) (w 0x18f4033810f038a 0x2e3c00480051206 0x980010006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h12 h16 h28 h42 h44 h47 h52 h58 h59 h63 h64 h91 h100 h108
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2695797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3946,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1062 85),(R u100 Z1857 100),(R u57 Z2925 57)⟩,⟨⟨Z293,Z4032,Z293,Z293⟩,Z1221,Z2053,Z3207⟩,⟨⟨Z621,Z4150,Z621,Z621⟩,Z1447,(R Z2377 u106 106),Z3456⟩,⟨(R u21 (R u1 Z849 1) 21),(R u91 Z1596 91),(R u37 (R u21 Z2716 21) 37),Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3968,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1085 21),Z1905,(R u121 Z2943 121)⟩,⟨⟨Z380,Z4070,Z380,Z380⟩,(R u121 (R u91 Z1265 91) 121),(R (R u42 (R Z2139 u10 10) 42) u44 44),Z3308⟩,⟨(R Z670 u69 69),Z1503,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3560⟩,⟨Z921,Z1642,Z2791,Z3830⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3991,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1140 21),Z1957,Z3052⟩,⟨⟨(R u65 Z446 65),Z4092,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1334,(R u108 (R (R Z2272 u76 76) u106 106) 108),Z3327⟩,⟨Z724,Z1529,(R Z2588 u116 116),Z3616⟩,⟨Z969,(R u37 (R u1 Z1678 1) 37),(R u63 Z2823 63),Z3875⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4011,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1191,Z2009,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z538 u27 27),Z4131,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u91 Z1389 91),Z2339,Z3427⟩,⟨Z805,Z1550,(R Z2645 u116 116),Z3689⟩,⟨Z1020,Z1782,(R u52 Z2878 52),Z3903⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3953,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u37 Z1873 37),(R u121 Z2931 121)⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,Z1225,Z2057,(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64)⟩,⟨⟨(R Z643 u5 5),Z4155,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1458 21),Z2421,Z3491⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z1627 u16 16) u28 28),(R u101 (R u85 Z2742 85) 101),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3974,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1106 85),(R u37 Z1909 37),(R u121 Z2974 121)⟩,⟨⟨Z403,Z4074,Z403,Z403⟩,(R u121 (R u91 Z1277 91) 121),(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),(R Z3313 u127 127)⟩,⟨(R (R Z694 u10 10) u16 16),Z1512,(R u108 Z2474 108),Z3568⟩,⟨Z925,Z1650,Z2795,Z3837⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3999,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1158 85),(R u37 Z1962 37),(R Z3100 u116 116)⟩,⟨⟨Z491,Z4096,Z491,Z491⟩,Z1338,(R u101 Z2304 101),Z3335⟩,⟨(R (R Z748 u16 16) u47 47),Z1536,Z2592,Z3632⟩,⟨(R u91 Z979 91),(R u101 (R u65 Z1704 65) 101),Z2838,Z3880⟩⟩,⟨⟨⟨Z179,Z4017,Z179,Z179⟩,Z1199,Z2025,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u91 Z555 91),Z4136,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u91 Z1393 91),Z2343,Z3433⟩,⟨Z812,Z1561,(R u52 Z2651 52),Z3710⟩,⟨(R Z1037 u116 116),(R u100 Z1797 100),Z2889,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3957,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u101 Z1891 101),(R u121 Z2935 121)⟩,⟨⟨Z346,Z4044,Z346,Z346⟩,Z1229,(R u57 (R u42 Z2074 42) 57),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z648,Z4159,Z648,Z648⟩,(R u85 Z1482 85),(R Z2432 u127 127),Z3515⟩,⟨Z897,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2764,Z3795⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3981,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u85 Z1110 85),(R u37 Z1913 37),(R u121 Z2981 121)⟩,⟨⟨(R u1 Z417 1),Z4083,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1309 u10 10) u28 28),(R (R Z2194 u44 44) u59 59),Z3318⟩,⟨Z708,Z1516,(R u121 Z2516 121),Z3602⟩,⟨Z929,Z1655,Z2799,Z3860⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4003,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1168 85),(R u101 Z1986 101),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4100,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u91 Z1372 91),(R u101 Z2317 101),Z3351⟩,⟨Z755,Z1540,(R u52 Z2600 52),Z3645⟩,⟨Z985,(R u42 Z1732 42),(R Z2853 u127 127),Z3885⟩⟩,⟨⟨⟨Z258,Z4024,Z258,Z258⟩,Z1213,(R u100 Z2043 100),Z3192⟩,⟨⟨(R Z560 u76 76),Z4141,(R Z560 u76 76),(R Z560 u76 76)⟩,(R u91 Z1425 91),(R u42 Z2348 42),Z3439⟩,⟨Z819,(R u63 Z1573 63),(R u52 Z2658 52),Z3718⟩,⟨(R Z1041 u116 116),Z1808,(R Z2906 u116 116),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3962,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),(R u101 Z1896 101),(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z4048,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1235,(R u121 Z2106 121),Z3304⟩,⟨Z656,(R u85 Z1493 85),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3522⟩,⟨Z903,Z1637,Z2771,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3987,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1129,(R u101 Z1937 101),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u65 Z437 65),Z4087,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u108 (R u100 Z2254 100) 108),Z3322⟩,⟨Z720,Z1521,(R u52 Z2554 52),Z3611⟩,⟨Z934,Z1659,Z2806,Z3866⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4007,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1180,(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨⟨(R u12 Z516 12),Z4127,(R u12 Z516 12),(R u12 Z516 12)⟩,(R u91 Z1377 91),(R u42 Z2330 42),Z3375⟩,⟨Z771,Z1544,Z2639,Z3665⟩,⟨(R u52 Z1008 52),(R u100 Z1754 100),(R u52 Z2860 52),Z3898⟩⟩,⟨⟨⟨Z287,Z4028,Z287,Z287⟩,Z1217,(R u100 Z2048 100),Z3201⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4145,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,Z1433,Z2369,Z3447⟩,⟨Z830,(R u91 Z1584 91),(R u52 (R Z2668 u36 36) 52),Z3724⟩,⟨(R u21 Z1057 21),(R u108 (R u100 Z1849 100) 108),(R Z2910 u116 116),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3947,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1064 85),(R u108 (R u100 Z1859 100) 108),(R u57 Z2928 57)⟩,⟨⟨(R Z296 u69 69),Z4035,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,(R u100 Z2054 100),Z3208⟩,⟨⟨Z622,Z4151,Z622,Z622⟩,(R u21 Z1449 21),Z2412,Z3458⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1603 u127 127),(R u37 (R u21 Z2719 21) 37),Z3760⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3971,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1086 21),(R u37 Z1906 37),(R u121 Z2944 121)⟩,⟨⟨Z400,Z4071,Z400,Z400⟩,(R u121 Z1268 121),(R (R (R u42 (R Z2140 u10 10) 42) u44 44) u58 58),Z3309⟩,⟨Z671,Z1504,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3563⟩,⟨Z922,Z1643,Z2792,Z3832⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1144 21),Z1958,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4093,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1335,Z2276,Z3328⟩,⟨Z736,Z1530,(R Z2589 u116 116),Z3618⟩,⟨(R u91 Z970 91),(R u101 (R u65 Z1692 65) 101),(R u63 Z2824 63),Z3876⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4012,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1193,Z2011,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u91 Z550 91),Z4133,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1390 91),(R u42 Z2340 42),Z3428⟩,⟨Z806,Z1553,Z2646,Z3694⟩,⟨Z1026,Z1785,(R Z2883 u64 64),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3954,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2932 121)⟩,⟨⟨Z334,Z4041,Z334,Z334⟩,Z1226,Z2064,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R Z644 u5 5),Z4156,(R Z644 u5 5),(R Z644 u5 5)⟩,(R u21 Z1461 21),Z2426,Z3495⟩,⟨Z883,(R (R Z1628 u28 28) u64 64),(R u101 (R u85 Z2745 85) 101),Z3764⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3977,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1107 85),(R u37 Z1910 37),(R u121 Z2976 121)⟩,⟨⟨Z404,Z4075,Z404,Z404⟩,(R u121 Z1280 121),Z2170,(R Z3314 u127 127)⟩,⟨(R (R Z697 u10 10) u16 16),Z1513,Z2485,Z3569⟩,⟨Z926,Z1651,Z2796,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1159 85),(R u37 Z1970 37),Z3105⟩,⟨⟨Z502,Z4097,Z502,Z502⟩,Z1339,(R u101 Z2307 101),Z3337⟩,⟨(R (R Z749 u16 16) u47 47),Z1537,(R Z2593 u116 116),Z3635⟩,⟨(R u91 Z980 91),Z1712,Z2839,Z3881⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4019,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1200,Z2026,Z3186⟩,⟨⟨Z556,Z4137,Z556,Z556⟩,(R u91 Z1421 91),Z2345,Z3434⟩,⟨Z813,(R u63 Z1562 63),(R u52 Z2652 52),Z3713⟩,⟨(R Z1038 u116 116),(R u100 Z1799 100),Z2893,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u101 Z1892 101),(R u121 Z2936 121)⟩,⟨⟨(R Z348 u69 69),Z4045,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1230,(R u57 Z2076 57),Z3301⟩,⟨⟨Z650,Z4162,Z650,Z650⟩,(R u85 Z1487 85),(R Z2433 u127 127),Z3517⟩,⟨Z898,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2767,Z3800⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3982,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1111 85),(R u37 Z1915 37),(R Z2998 u106 106)⟩,⟨⟨(R u1 Z421 1),Z4084,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1310 u28 28) u58 58),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3319⟩,⟨Z710,Z1517,Z2537,Z3604⟩,⟨Z930,Z1656,Z2802,Z3861⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4004,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1169 85),(R u101 Z1987 101),(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4124,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,(R u91 Z1373 91),(R u101 Z2320 101),Z3357⟩,⟨Z763,Z1541,Z2606,Z3651⟩,⟨Z989,(R Z1735 u36 36),(R Z2856 u127 127),Z3886⟩⟩,⟨⟨⟨Z262,Z4025,Z262,Z262⟩,Z1214,(R u100 Z2044 100),Z3194⟩,⟨⟨(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),Z4142,(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u10 10) 12) u16 16) u44 44)⟩,(R u91 Z1427 91),Z2358,Z3441⟩,⟨Z823,(R Z1574 u27 27),(R u52 Z2660 52),Z3719⟩,⟨(R u21 Z1044 21),Z1811,(R Z2907 u116 116),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3963,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1081 21),(R u101 Z1898 101),(R u121 Z2940 121)⟩,⟨⟨Z353,Z4065,Z353,Z353⟩,(R u57 Z1242 57),(R u121 Z2109 121),Z3305⟩,⟨Z657,Z1496,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3524⟩,⟨Z906,Z1639,Z2776,Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3988,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1131 21),(R u101 Z1938 101),(R u121 Z3039 121)⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1320,(R u108 Z2255 108),Z3323⟩,⟨Z721,Z1524,(R u52 Z2557 52),Z3613⟩,⟨Z936,(R u37 (R u1 Z1666 1) 37),(R u63 Z2811 63),Z3868⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4008,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1182,(R u101 Z1998 101),(R Z3155 u127 127)⟩,⟨⟨(R u12 Z517 12),Z4128,(R u12 Z517 12),(R u12 Z517 12)⟩,(R u91 Z1384 91),Z2332,Z3378⟩,⟨Z773,Z1545,(R Z2641 u116 116),Z3668⟩,⟨(R Z1010 u28 28),Z1757,Z2862,Z3899⟩⟩,⟨⟨⟨Z288,Z4029,Z288,Z288⟩,Z1218,(R u100 Z2049 100),Z3204⟩,⟨⟨(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),Z4146,(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z591 u10 10) 12) u16 16) u28 28) u44 44)⟩,Z1435,Z2370,Z3449⟩,⟨(R u21 (R u1 Z836 1) 21),(R u91 Z1585 91),(R u52 (R Z2672 u36 36) 52),Z3733⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z1851 100),(R Z2911 u116 116),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3951,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1065 85),(R u108 (R u100 Z1862 100) 108),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z298 u69 69),Z4036,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1223,(R u100 Z2055 100),Z3209⟩,⟨⟨(R Z639 u5 5),Z4152,(R Z639 u5 5),(R Z639 u5 5)⟩,(R u21 Z1452 21),Z2415,Z3467⟩,⟨(R u85 (R u65 Z868 65) 85),Z1606,(R u37 (R u21 Z2720 21) 37),Z3761⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1103 85),(R u37 Z1907 37),(R u121 Z2945 121)⟩,⟨⟨Z401,Z4072,Z401,Z401⟩,(R u121 Z1271 121),(R (R (R u42 (R Z2141 u10 10) 42) u44 44) u58 58),Z3310⟩,⟨Z681,Z1507,(R u108 Z2462 108),Z3564⟩,⟨Z923,Z1646,Z2793,Z3833⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3997,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R u108 Z3090 108)⟩,⟨⟨(R u65 Z450 65),Z4094,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1336,(R u37 Z2285 37),Z3331⟩,⟨Z741,Z1532,(R Z2590 u116 116),Z3619⟩,⟨(R u91 Z971 91),(R u101 (R u65 Z1698 65) 101),(R u63 Z2826 63),Z3878⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4013,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1196,Z2019,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,(R u91 Z1391 91),(R u42 Z2341 42),Z3430⟩,⟨Z807,Z1556,(R u52 Z2648 52),Z3707⟩,⟨Z1029,(R Z1788 u36 36),Z2887,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3955,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),(R u101 Z1889 101),(R u121 Z2933 121)⟩,⟨⟨Z335,Z4042,Z335,Z335⟩,Z1227,(R u57 (R u42 Z2067 42) 57),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z645,Z4157,Z645,Z645⟩,(R u85 Z1475 85),(R Z2429 u127 127),Z3512⟩,⟨Z894,(R (R (R Z1629 u16 16) u28 28) u64 64),(R u101 (R u85 Z2746 85) 101),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3978,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1108 85),(R u37 Z1911 37),(R u121 Z2977 121)⟩,⟨⟨Z405,Z4076,Z405,Z405⟩,Z1288,(R (R (R Z2191 u44 44) u47 47) u59 59),(R Z3315 u127 127)⟩,⟨Z701,Z1514,(R u57 Z2490 57),Z3570⟩,⟨Z927,Z1653,Z2797,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4001,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1166 85),(R u37 Z1974 37),(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4098,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1340,(R u101 Z2311 101),Z3339⟩,⟨Z751,Z1538,Z2594,Z3639⟩,⟨Z981,(R u42 Z1729 42),Z2842,Z3882⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4020,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1202,Z2031,Z3187⟩,⟨⟨(R u91 Z557 91),Z4138,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u91 Z1422 91),(R u42 Z2346 42),Z3436⟩,⟨Z817,(R u63 Z1563 63),(R u52 Z2654 52),Z3715⟩,⟨(R Z1039 u116 116),(R u100 Z1800 100),Z2894,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨(R Z349 u69 69),Z4046,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1231,(R u57 Z2080 57),Z3302⟩,⟨⟨Z651,Z4163,Z651,Z651⟩,(R u85 Z1488 85),(R Z2434 u127 127),Z3519⟩,⟨Z900,Z1635,Z2768,Z3810⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3983,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R u121 Z3027 121)⟩,⟨⟨(R Z429 u10 10),Z4085,(R Z429 u10 10),(R Z429 u10 10)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R u108 Z2205 108),Z3320⟩,⟨Z712,Z1518,Z2541,Z3606⟩,⟨Z932,Z1657,Z2803,Z3863⟩⟩,⟨⟨⟨Z139,Z4005,Z139,Z139⟩,(R u85 Z1170 85),(R u101 Z1988 101),(R u121 Z3137 121)⟩,⟨⟨Z512,Z4125,Z512,Z512⟩,(R u91 Z1374 91),Z2325,Z3359⟩,⟨Z765,Z1542,(R Z2620 u59 59),Z3661⟩,⟨Z1001,(R u100 Z1750 100),(R Z2858 u127 127),Z3896⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4026,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1215,Z2045,Z3198⟩,⟨⟨(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),Z4143,(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u10 10) 12) u16 16) u28 28) u44 44)⟩,(R u91 Z1429 91),Z2359,Z3443⟩,⟨(R Z825 u76 76),(R u91 Z1580 91),(R u52 Z2662 52),Z3721⟩,⟨(R u21 Z1048 21),(R u100 Z1845 100),(R Z2908 u116 116),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3964,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1082 21),(R u101 Z1901 101),(R u121 Z2941 121)⟩,⟨⟨Z365,Z4066,Z365,Z365⟩,(R u57 Z1245 57),(R Z2112 u106 106),Z3306⟩,⟨Z660,Z1500,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3525⟩,⟨Z908,Z1640,Z2778,Z3825⟩⟩,⟨⟨⟨Z87,Z3989,Z87,Z87⟩,(R u21 Z1132 21),(R u101 Z1939 101),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u65 Z441 65),Z4089,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1325,(R u108 (R u100 Z2257 100) 108),Z3325⟩,⟨Z722,Z1525,Z2560,Z3614⟩,⟨(R u91 Z967 91),(R u37 (R u1 Z1672 1) 37),(R u63 Z2814 63),Z3873⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4009,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1187,(R u101 Z1999 101),Z3158⟩,⟨⟨(R u12 Z519 12),Z4129,(R u12 Z519 12),(R u12 Z519 12)⟩,(R u91 Z1387 91),(R u42 Z2335 42),Z3410⟩,⟨Z775,Z1546,(R Z2642 u116 116),Z3670⟩,⟨Z1016,(R Z1763 u106 106),(R u52 Z2865 52),Z3900⟩⟩,⟨⟨⟨Z290,Z4030,Z290,Z290⟩,Z1219,(R u100 Z2050 100),Z3205⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,Z1438,Z2371,Z3452⟩,⟨(R u21 (R u1 Z842 1) 21),Z1587,Z2700,Z3756⟩,⟨(R u85 Z1060 85),(R u108 (R u100 Z1853 100) 108),(R u57 Z2923 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3952,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),(R (R u100 Z1867 100) u116 116),(R u121 Z2930 121)⟩,⟨⟨Z331,Z4037,Z331,Z331⟩,Z1224,(R u100 Z2056 100),Z3210⟩,⟨⟨(R Z642 u5 5),Z4154,(R Z642 u5 5),(R Z642 u5 5)⟩,(R u21 Z1455 21),Z2417,Z3488⟩,⟨(R u85 (R u65 Z873 65) 85),Z1608,(R u101 (R u85 Z2736 85) 101),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3973,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1104 85),(R u37 Z1908 37),(R u121 Z2973 121)⟩,⟨⟨Z402,Z4073,Z402,Z402⟩,(R u121 (R u91 Z1274 91) 121),(R (R u42 (R Z2142 u10 10) 42) u58 58),(R Z3311 u127 127)⟩,⟨(R (R Z692 u10 10) u16 16),Z1511,(R u108 Z2472 108),Z3566⟩,⟨Z924,Z1649,Z2794,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3998,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),(R u37 Z1961 37),(R u108 Z3097 108)⟩,⟨⟨Z455,Z4095,Z455,Z455⟩,Z1337,(R Z2299 u47 47),Z3333⟩,⟨(R (R Z747 u16 16) u47 47),Z1533,(R Z2591 u116 116),Z3620⟩,⟨Z972,(R u101 (R u65 Z1703 65) 101),Z2829,Z3879⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4014,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1197,Z2020,(R Z3183 u58 58)⟩,⟨⟨(R u91 Z554 91),Z4135,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1392 91),(R u42 Z2342 42),Z3432⟩,⟨Z811,(R u63 Z1557 63),(R u52 Z2649 52),Z3708⟩,⟨Z1036,(R u100 Z1796 100),Z2888,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3956,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R u121 Z2934 121)⟩,⟨⟨Z343,Z4043,Z343,Z343⟩,Z1228,(R u57 (R u42 Z2070 42) 57),(R (R u63 (R Z3235 u47 47) 63) u64 64)⟩,⟨⟨Z647,Z4158,Z647,Z647⟩,(R u85 Z1481 85),(R Z2431 u127 127),Z3514⟩,⟨Z896,(R (R Z1630 u16 16) u64 64),Z2753,Z3789⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3979,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1109 85),(R u37 Z1912 37),(R u121 Z2979 121)⟩,⟨⟨Z406,Z4077,Z406,Z406⟩,Z1293,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3317⟩,⟨Z705,Z1515,Z2511,Z3598⟩,⟨Z928,Z1654,Z2798,Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4002,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1167 85),(R Z1983 u47 47),(R u57 Z3112 57)⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4099,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,(R u91 Z1369 91),(R u101 Z2313 101),Z3341⟩,⟨Z754,Z1539,(R u52 Z2597 52),Z3641⟩,⟨(R u91 Z982 91),(R u42 Z1730 42),Z2851,Z3883⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4021,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1205,(R Z2034 u36 36),Z3188⟩,⟨⟨(R u91 Z558 91),Z4139,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1424 91),(R u42 Z2347 42),Z3437⟩,⟨Z818,(R u63 Z1569 63),(R u52 Z2656 52),Z3716⟩,⟨(R Z1040 u116 116),(R u100 Z1801 100),Z2900,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1079 21),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨(R Z350 u69 69),Z4047,(R Z350 u69 69),(R Z350 u69 69)⟩,Z1232,(R u121 Z2102 121),Z3303⟩,⟨⟨Z654,Z4165,Z654,Z654⟩,(R u85 Z1490 85),Z2435,Z3521⟩,⟨Z901,Z1636,Z2770,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1128,(R u101 Z1936 101),(R u121 Z3028 121)⟩,⟨⟨(R u65 Z434 65),Z4086,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),Z2222,Z3321⟩,⟨Z718,Z1519,(R u52 Z2553 52),Z3608⟩,⟨Z933,Z1658,Z2804,Z3864⟩⟩,⟨⟨⟨Z141,Z4006,Z141,Z141⟩,(R u85 Z1171 85),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨⟨(R u12 Z513 12),Z4126,(R u12 Z513 12),(R u12 Z513 12)⟩,(R u91 Z1375 91),Z2329,Z3372⟩,⟨Z770,Z1543,Z2636,Z3663⟩,⟨(R u52 Z1005 52),(R u100 Z1751 100),Z2859,Z3897⟩⟩,⟨⟨⟨Z284,Z4027,Z284,Z284⟩,Z1216,Z2047,Z3199⟩,⟨⟨(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),Z4144,(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44)⟩,Z1431,Z2365,Z3445⟩,⟨(R Z828 u76 76),Z1582,(R u52 Z2665 52),Z3722⟩,⟨(R u21 Z1052 21),(R u108 (R u100 Z1846 100) 108),Z2909,Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3966,Z35,Z35⟩,(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121)⟩,⟨⟨Z372,Z4069,Z372,Z372⟩,(R Z1256 u27 27),(R (R (R u42 Z2138 42) u44 44) u58 58),Z3307⟩,⟨(R Z669 u69 69),Z1501,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3545⟩,⟨Z920,Z1641,Z2790,Z3829⟩⟩,⟨⟨⟨Z88,Z3990,Z88,Z88⟩,(R u21 Z1133 21),(R u101 Z1941 101),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u65 Z443 65),Z4090,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1328,(R u108 (R u100 Z2266 100) 108),Z3326⟩,⟨Z723,Z1527,Z2577,Z3615⟩,⟨Z968,(R u37 (R u1 Z1677 1) 37),(R u63 Z2815 63),Z3874⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4010,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1190,(R u101 Z2000 101),Z3178⟩,⟨⟨(R u12 Z521 12),Z4130,(R u12 Z521 12),(R u12 Z521 12)⟩,(R u91 Z1388 91),(R u42 Z2336 42),Z3424⟩,⟨Z776,Z1547,(R Z2644 u116 116),Z3680⟩,⟨Z1017,Z1765,(R u52 Z2866 52),Z3901⟩⟩,⟨⟨⟨Z291,Z4031,Z291,Z291⟩,Z1220,Z2051,Z3206⟩,⟨⟨Z619,Z4149,Z619,Z619⟩,(R Z1446 u76 76),Z2375,Z3454⟩,⟨(R u21 (R u1 Z847 1) 21),(R u91 Z1591 91),(R u37 (R u21 Z2710 21) 37),Z3758⟩,⟨(R u85 Z1061 85),(R u108 (R u100 Z1855 100) 108),(R u57 Z2924 57),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
