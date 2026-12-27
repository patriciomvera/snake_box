import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s2730338 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 138555109113976) (lf 548869) (lf 548869)) (lf 1532077) (lf 119311441649815) (lf 3277077)) (node (lf 13892722831) (lf 169328347856932) (lf 15101321435) (lf 3490145)) (node (lf 118209782145171) (lf 139100905906333) (lf 1958123) (lf 139648178307096)) (node (lf 319523) (lf 7315529805) (lf 8523849851) (lf 15772057652))) (node (node (lf 2483200005) (lf 12684992677) (lf 16711884953) (lf 3244331)) (node (lf 10403111059) (lf 34638307581975) (lf 6510338141) (lf 3506553)) (node (lf 972878684850667668) (lf 17114325179) (lf 9298226494919463764140) (lf 11275624488)) (node (lf 99517145063557) (lf 7449731143) (lf 208915598884956) (lf 14362894422))) (node (node (lf 13355786375) (lf 11745419407) (lf 1810525) (lf 3391803)) (node (lf 10537312403) (lf 855784546461073558) (lf 129757741859012) (lf 85771570872336)) (node (lf 103914386186381) (lf 1613893) (lf 16040960209) (lf 15436374118)) (node (lf 96218610196615) (lf 123709085573265) (lf 141304358756543) (lf 123159664394326))) (node (node (lf 92918464454789) (lf 11879653521) (lf 139103322218653) (lf 3293515)) (node (lf 47830433718279) (lf 11585104751532957909018) (lf 1071983720075411622) (lf 85772107743256)) (node (lf 14966513807) (lf 1035945575395639430) (lf 1666398938913718322) (lf 123156577386536)) (node (lf 101716168335525) (lf 14564352197) (lf 1157564759124410592) (lf 15301697636)))) (node (node (node (lf 1106053) (lf 1925295) (lf 999917878962176150) (lf 3408153)) (node (lf 927837190414786694) (lf 101716973740197) (lf 140202833862863) (lf 3178861)) (node (lf 118209782145159) (lf 1135011022429847708) (lf 68726792429645) (lf 98966515908636)) (node (lf 1368227) (lf 14027432133) (lf 8523833403) (lf 12214362166))) (node (node (lf 13221568645) (lf 15906349229) (lf 6241869907) (lf 3211569)) (node (lf 7748434236364146507923) (lf 1396146124410372118) (lf 123709890961617) (lf 3375485)) (node (lf 1269787) (lf 17114325167) (lf 17114718439) (lf 12215148598)) (node (lf 125906229502117) (lf 16040730831) (lf 1153060609606910172) (lf 15302418532))) (node (node (lf 13355901063) (lf 16040452239) (lf 12839366271999406604316) (lf 3408193)) (node (lf 10537345173) (lf 101717107875993) (lf 129757741613220) (lf 98965710602256)) (node (lf 846763051944411276) (lf 1026932878448541828) (lf 16040730801) (lf 1925283)) (node (lf 127004935774343) (lf 14027432081) (lf 1153061708313116862) (lf 15772336214))) (node (node (lf 86321394720901) (lf 3959857203) (lf 139103053652125) (lf 3424599)) (node (lf 10256632912558071889926) (lf 16845873339) (lf 991335) (lf 98966247473176)) (node (lf 122058542629006) (lf 745551) (lf 1859795) (lf 15771959336)) (node (lf 101716168319113) (lf 14564237461) (lf 3219847) (lf 139653278580836)))) (node (node (node (lf 1204359) (lf 1417261) (lf 15101272279) (lf 3227941)) (node (lf 936845489248256140) (lf 101716973625493) (lf 14967070935) (lf 3342703)) (node (lf 101715094462613) (lf 8523341883) (lf 15906676941) (lf 117658213859356)) (node (lf 29140078370853) (lf 15906480325) (lf 17114816731) (lf 125356540198966))) (node (node (lf 13221666949) (lf 4228259887) (lf 14832853203) (lf 3506485)) (node (lf 29139004497941) (lf 105015777091735) (lf 1153045214564942040) (lf 3539325)) (node (lf 14698127515) (lf 565315) (lf 17114718383) (lf 1597603)) (node (lf 8412526037914533249156) (lf 13893165199) (lf 1153060608667254972) (lf 1925187))) (node (node (lf 2751537159) (lf 3288670225) (lf 16980353243) (lf 3375433)) (node (lf 99516339626117) (lf 136901614280873) (lf 61029808136231) (lf 117657408552976)) (node (lf 990895282651824268) (lf 5839052807) (lf 140753462198480) (lf 16912769148)) (node (lf 6715398561535624495238) (lf 5839151123) (lf 141304359002337) (lf 125359358771296))) (node (node (lf 112710479126669) (lf 12282405043) (lf 53332690001999) (lf 3178845)) (node (lf 10268893319) (lf 16845856923) (lf 8120999977) (lf 117657945423896)) (node (lf 6509797401) (lf 1794253) (lf 2039929) (lf 100067638165556)) (node (lf 828755251310133384) (lf 120960373522580) (lf 3326211) (lf 138553901154406)))) (node (node (node (lf 1597587) (lf 11879686309) (lf 123709622509721) (lf 3309863)) (node (lf 5570224147) (lf 828761849185206420) (lf 17114587351) (lf 3375481)) (node (lf 101715094446217) (lf 69823216705591) (lf 15906480301) (lf 136349911810076)) (node (lf 88255274378863047984037892) (lf 1695823) (lf 2072701) (lf 136351656640566))) (node (node (lf 4765048839) (lf 7449600047) (lf 16846151899) (lf 3424567)) (node (lf 86321931657363) (lf 855785096552530086) (lf 15504023779) (lf 3441023)) (node (lf 14698373275) (lf 1614019) (lf 131407143362735) (lf 15033720928)) (node (lf 56628540203047) (lf 8781650092566125265038) (lf 1720444884831944766) (lf 16912449603))) (node (node (lf 84122371432583) (lf 11879702673) (lf 16980386013) (lf 3162443)) (node (lf 6641530511650192507012) (lf 1116994424628740264) (lf 130857387704518) (lf 15771762704)) (node (lf 12819062927) (lf 127007486173319) (lf 140753327751344) (lf 100066832859176)) (node (lf 1384489) (lf 14698602707) (lf 17249050873) (lf 136354475212896))) (node (node (lf 112711552966797) (lf 12282388627) (lf 69825364418639) (lf 3293535)) (node (lf 118207768879239) (lf 139100906021021) (lf 893035) (lf 10201423896)) (node (lf 794649) (lf 1794243) (lf 17181909176) (lf 123157382692916)) (node (lf 368675) (lf 1540282755446358038) (lf 3514795) (lf 16912449643))))) (node (node (node (node (node (lf 155655) (lf 139654620758136) (lf 155655) (lf 155655)) (lf 1925293) (lf 122609976631495) (lf 3293461)) (node (lf 11745222791) (lf 169328347856916) (lf 123710025162959) (lf 3514795)) (node (lf 12282159239) (lf 851282596235411612) (lf 1925347) (lf 10469269532)) (node (lf 417827) (lf 6241755205) (lf 8389615707) (lf 136351522422836))) (node (node (lf 9463472261) (lf 11611185293) (lf 136904298930329) (lf 3309867)) (node (lf 12013723795) (lf 11437260579116744491030) (lf 1585320401457348688) (lf 3539321)) (node (lf 7969822186296669536392) (lf 12819292335) (lf 1957999) (lf 12080021539)) (node (lf 125906229469349) (lf 7449862223) (lf 208915598770268) (lf 15033172035))) (node (node (lf 11208351879) (lf 16040452263) (lf 68725987057755) (lf 3522875)) (node (lf 12147925139) (lf 101717107974313) (lf 129757741858980) (lf 9663963152)) (node (lf 121506572230797) (lf 15369609413) (lf 16040960177) (lf 876579)) (node (lf 127005338443943) (lf 14027448465) (lf 1153061709118554334) (lf 125358687682646))) (node (node (lf 92919001325701) (lf 797232803100295312) (lf 16980353229) (lf 3342667)) (node (lf 47832447000599) (lf 12819341499) (lf 8121016421) (lf 10200834072)) (node (lf 104463940632718) (lf 1477224662940811272) (lf 2056419) (lf 125355600674856)) (node (lf 92919941079177) (lf 14832787653) (lf 3162371) (lf 15772450916)))) (node (node (node (lf 1204357) (lf 1532067) (lf 972895731106496662) (lf 3490073)) (node (lf 114908697059465) (lf 101716973740181) (lf 15101321423) (lf 3309933)) (node (lf 1253401) (lf 1135011022027194524) (lf 68726792429613) (lf 100066027552796)) (node (lf 1466531) (lf 14832771277) (lf 17114833147) (lf 13087719478))) (node (node (lf 11074117765) (lf 15906218125) (lf 6376087579) (lf 3375413)) (node (lf 1220629) (lf 1396149973036613654) (lf 141302345474257) (lf 3391869)) (node (lf 1270064574820999186) (lf 1144019321196298414) (lf 16040911055) (lf 548899)) (node (lf 125906229436549) (lf 14027448463) (lf 1153060609606910140) (lf 15435874371))) (node (node (lf 13356032135) (lf 8781505959783715618958) (lf 15101305051) (lf 3506497)) (node (lf 99516071190661) (lf 136901614297257) (lf 1892455) (lf 100065222246416)) (node (lf 990878240020267148) (lf 1630279) (lf 17248919761) (lf 16643981347)) (node (lf 127005875364007) (lf 15101206673) (lf 1148555359906676926) (lf 136353804124246))) (node (node (lf 95117487743109) (lf 3557187603) (lf 9298167940976811278492) (lf 3490135)) (node (lf 10268893331) (lf 12819325083) (lf 8121016361) (lf 100065759117336)) (node (lf 122058542596238) (lf 12175328519692063703106) (lf 1859763) (lf 136350717116456)) (node (lf 6789194545579406164104) (lf 120960776290500) (lf 3227907) (lf 15435915366)))) (node (node (node (lf 1335431) (lf 3288703013) (lf 16711885015) (lf 3309861)) (node (lf 936845489248256136) (lf 103915996881045) (lf 17114587355) (lf 3359091)) (node (lf 101715094462601) (lf 4228309039) (lf 15906676909) (lf 123155772080156)) (node (lf 55528894308389) (lf 13758931085) (lf 17114816699) (lf 126456051843126))) (node (node (lf 13221798021) (lf 7449485359) (lf 16846135515) (lf 3522869)) (node (lf 29138736029701) (lf 101717107859607) (lf 1153045214564942032) (lf 3359103)) (node (lf 120407060603027) (lf 581699) (lf 16040714415) (lf 14362001443)) (node (lf 8412526040113556504708) (lf 16040845519) (lf 2089087) (lf 1597547))) (node (node (lf 2751537157) (lf 11215841098488869093392) (lf 14832853149) (lf 3408201)) (node (lf 10537312389) (lf 136901614280857) (lf 13208364209366475784230) (lf 123154966773776)) (node (lf 10403111055) (lf 56630687883271) (lf 140753462198448) (lf 17046683683)) (node (lf 8486285992611741450374) (lf 1761491) (lf 17249067257) (lf 126458870415456))) (node (node (lf 112711552868493) (lf 12550840499) (lf 69825498701911) (lf 3293533)) (node (lf 12282175639) (lf 9224227824150620029082) (lf 827433) (lf 123155503644696)) (node (lf 237585) (lf 1695939) (lf 3080313) (lf 12080144436)) (node (lf 828759099802173576) (lf 120960776175764) (lf 3350935) (lf 139653412798566)))) (node (node (node (lf 873787397950718084) (lf 12685025453) (lf 136903762043033) (lf 3326247)) (node (lf 10134659219) (lf 846776247694688404) (lf 17114587343) (lf 3408249)) (node (lf 119309428007049) (lf 69823216672815) (lf 139104127590605) (lf 138548935098396)) (node (lf 99517413531813) (lf 5436465223) (lf 68727732019293) (lf 138550679928886))) (node (node (lf 9597689991) (lf 11879702695) (lf 14967070875) (lf 3506487)) (node (lf 99516071190675) (lf 855785096552530070) (lf 1876069) (lf 3506559)) (node (lf 981886983818403986) (lf 1630403) (lf 140203773255855) (lf 15301640227)) (node (lf 56628540137479) (lf 1712209) (lf 1720444884026638398) (lf 16913031292))) (node (node (lf 92918464454791) (lf 97318390276241) (lf 15101304989) (lf 3195211)) (node (lf 1237015) (lf 1116994424628740248) (lf 130857387704486) (lf 136349106503696)) (node (lf 14966546575) (lf 127008023044231) (lf 1007699) (lf 11274838056)) (node (lf 26940786663461) (lf 14430134419) (lf 141304224751841) (lf 138553498501216))) (node (node (lf 918828892453707908) (lf 12550824083) (lf 12913288357932669026382) (lf 3318163)) (node (lf 118209782161559) (lf 103915996946589) (lf 909419) (lf 15771828248)) (node (lf 794641) (lf 1053962173398220994) (lf 16711876792) (lf 125356405981236)) (node (lf 483373) (lf 1540278906820018198) (lf 3547567) (lf 16913358972))))) (node (node (node (node (node (lf 548883) (lf 139654889193596) (lf 548883) (lf 548883)) (lf 1433763) (lf 122609976533143) (lf 3211543)) (node (lf 13892706439) (lf 1387137825643986964) (lf 140202833862871) (lf 3359079)) (node (lf 14429642887) (lf 1135011022429913260) (lf 2056427) (lf 10940022812)) (node (lf 811043) (lf 7315497029) (lf 8389615675) (lf 138550545711156))) (node (node (lf 10000343173) (lf 15906218149) (lf 1117015867454570648) (lf 3326251)) (node (lf 12013756563) (lf 1396149973036711974) (lf 141302345490653) (lf 3187075)) (node (lf 972878684850667656) (lf 140200551833775) (lf 69826438291535) (lf 12080930868)) (node (lf 125905424130181) (lf 14027448519) (lf 141304224653533) (lf 15033983072))) (node (node (lf 13355835527) (lf 12819226767) (lf 68725987057741) (lf 3350935)) (node (lf 86321931657349) (lf 101717107974297) (lf 125909249589412) (lf 10939924496)) (node (lf 121508719730843) (lf 13758931077) (lf 17248936145) (lf 1925155)) (node (lf 100616656707719) (lf 15101206733) (lf 1153061709118554302) (lf 126458199326806))) (node (node (lf 92919001391241) (lf 1466419) (lf 14832738461) (lf 3359063)) (node (lf 47832446984211) (lf 12685107379) (lf 843877) (lf 10939990040)) (node (lf 122056126677134) (lf 647245) (lf 2056403) (lf 126455112319016)) (node (lf 101716705222823) (lf 14161584277) (lf 3187075) (lf 136354743648356)))) (node (node (node (lf 1335429) (lf 1925307) (lf 999917878962077846) (lf 3522841)) (node (lf 792713258540826760) (lf 103915996995749) (lf 17114603743) (lf 3211631)) (node (lf 1677910037) (lf 1564735) (lf 13429720636300764741676) (lf 10469531676)) (node (lf 1859747) (lf 15906513101) (lf 16980599003) (lf 117659958689846))) (node (node (lf 13221601413) (lf 1433647) (lf 104576584825608357357961242) (lf 3391797)) (node (lf 29138736029715) (lf 101717107957927) (lf 9445746397716005191888) (lf 3416479)) (node (lf 10537361555) (lf 21475344432) (lf 16040911023) (lf 1597475)) (node (lf 6641602578041397330052) (lf 14966972615) (lf 1153060609606779068) (lf 15436636262))) (node (node (lf 1122313) (lf 1450033) (lf 139103322218715) (lf 3522881)) (node (lf 10268876933) (lf 136901614297241) (lf 7449927719) (lf 9664225296)) (node (lf 990895282651873428) (lf 5839118407) (lf 17248919729) (lf 16644333688)) (node (lf 127005338427527) (lf 1728595) (lf 141304359002361) (lf 138552827412566))) (node (node (lf 112709673787525) (lf 3959873587) (lf 1826911) (lf 3539287)) (node (lf 100615582834835) (lf 16845889723) (lf 843817) (lf 10201096216)) (node (lf 999903581216882830) (lf 1695949) (lf 1728691) (lf 138549740404776)) (node (lf 828759099802173604) (lf 120960776290452) (lf 3252619) (lf 15772467302)))) (node (node (node (lf 1597575) (lf 7315267629) (lf 14564384921) (lf 3211559)) (node (lf 936845489248239752) (lf 846777897163571364) (lf 140202699579599) (lf 3391859)) (node (lf 119307280507017) (lf 8523341879) (lf 16980484301) (lf 125354795368476)) (node (lf 55528894341157) (lf 15906611405) (lf 16846119099) (lf 12214689846))) (node (node (lf 7231862348606289805445) (lf 4228243495) (lf 14832853147) (lf 3359031)) (node (lf 29139004465157) (lf 105015642841255) (lf 1153045214564909264) (lf 3383707)) (node (lf 12550627475) (lf 680003) (lf 140203773452495) (lf 14362632278)) (node (lf 1368103) (lf 14966972559) (lf 1720444884832075870) (lf 16643981379))) (node (node (lf 1677860873) (lf 97318524493969) (lf 139103053766813) (lf 3424585)) (node (lf 12147990677) (lf 136901614182553) (lf 127008828350631) (lf 125353990062096)) (node (lf 12819062935) (lf 127008023109831) (lf 130857723101360) (lf 17046986878)) (node (lf 8486322021408760414342) (lf 1794259) (lf 141304358969569) (lf 15033262176))) (node (node (lf 95118293049477) (lf 12148170899) (lf 69825498701903) (lf 3342685)) (node (lf 14429659287) (lf 103916399665309) (lf 991273) (lf 125354526933016)) (node (lf 794653) (lf 1794255) (lf 141303956054201) (lf 13087703092)) (node (lf 828759099802157192) (lf 1761367) (lf 3416479) (lf 16643981419)))) (node (node (node (lf 1089541) (lf 11879686285) (lf 16711950553) (lf 3162411)) (node (lf 10403094675) (lf 846777897163456660) (lf 9371954918371161194702) (lf 3424633)) (node (lf 828746454143238280) (lf 12819325111) (lf 139104127590573) (lf 139648446742556)) (node (lf 95119098552453) (lf 7449747535) (lf 1711436586065690716) (lf 139650191573046))) (node (node (lf 10134560903) (lf 12819243183) (lf 14698569883) (lf 3522871)) (node (lf 10268876947) (lf 828762948696850582) (lf 125909316706469) (lf 3539327)) (node (lf 1286173) (lf 1728707) (lf 9372022478413690945710) (lf 15302156388)) (node (lf 88859811084653856798556166) (lf 6510223437) (lf 141304358985951) (lf 17046683715))) (node (node (lf 92919001325703) (lf 11879686313) (lf 139103322218701) (lf 3244363)) (node (lf 30238247673875) (lf 1116994424628641944) (lf 127008761233574) (lf 138548129792016)) (node (lf 14966841499) (lf 963883583311200390) (lf 1007667) (lf 13087604776)) (node (lf 3288670217) (lf 14698569875) (lf 17249050849) (lf 139653010145376))) (node (node (lf 9731956871) (lf 6863008549520194945170) (lf 123710025195735) (lf 3375457)) (node (lf 12282159251) (lf 139100905971885) (lf 1007723) (lf 136349643374616)) (node (lf 1335331) (lf 1679437) (lf 140754200232120) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 1540282755446259734) (lf 3383707) (lf 17046683755))))) (node (node (node (node (lf 9518817198302440767492) (lf 1532079) (lf 999917878962176198) (lf 3375385)) (node (lf 13892968591) (lf 169328347742228) (lf 15101321431) (lf 3342697)) (node (lf 14429905047) (lf 1135011022429913244) (lf 1941613) (lf 92369446043676)) (node (lf 1351843) (lf 7315628109) (lf 8523833435) (lf 139650057355316))) (node (node (lf 11074084997) (lf 12684992653) (lf 6376104027) (lf 3178801)) (node (lf 14161240211) (lf 1396149973036711958) (lf 141302345490649) (lf 3219847)) (node (lf 972878684850651272) (lf 17114325175) (lf 13503516619794991923246) (lf 12214255651)) (node (lf 99517413499013) (lf 14966989007) (lf 141304224653501) (lf 15301640259))) (node (node (lf 11208417415) (lf 16040583343) (lf 68725987057693) (lf 3375425)) (node (lf 99516339658901) (lf 136901614297269) (lf 1062975421309026468) (lf 92368640737296)) (node (lf 103914386137229) (lf 15369543813) (lf 17248936113) (lf 1335403)) (node (lf 127005875314855) (lf 123709085556881) (lf 1153061709118423230) (lf 14362173526))) (node (node (lf 756688309476966532) (lf 3691421747) (lf 16980353181) (lf 3408215)) (node (lf 47832446984199) (lf 12685107355) (lf 6913040425) (lf 92369177608216)) (node (lf 122058542629014) (lf 745549) (lf 2056371) (lf 11275165736)) (node (lf 101716705222821) (lf 14832836805) (lf 3195139) (lf 138553766936676)))) (node (node (node (lf 1597573) (lf 1053944579064430754) (lf 999917328870719638) (lf 3195163)) (node (lf 936828446616682632) (lf 103916265447589) (lf 140202699612375) (lf 3285391)) (node (lf 1261021641035644936) (lf 4228341815) (lf 16980484325) (lf 13087506460)) (node (lf 1351717) (lf 14832738501) (lf 16980598971) (lf 123157516910646))) (node (node (lf 11074183301) (lf 3288719399) (lf 14967087323) (lf 3424565)) (node (lf 29139004465171) (lf 105015777091751) (lf 1013431976714764496) (lf 3441021)) (node (lf 12550643867) (lf 1597507) (lf 17114718415) (lf 1335363)) (node (lf 8412490009117514285188) (lf 16040714439) (lf 1139548160517701820) (lf 876611))) (node (node (lf 1677795335) (lf 3288719401) (lf 123709890977949) (lf 3547567)) (node (lf 12147957909) (lf 101716973658265) (lf 6912794663) (lf 13087408144)) (node (lf 990895282651873420) (lf 6912925767) (lf 15906513073) (lf 16912449571)) (node (lf 127005875298439) (lf 6107619411) (lf 17249067261) (lf 139652339056726))) (node (node (lf 95118293082253) (lf 3691405331) (lf 53332690034775) (lf 3440987)) (node (lf 118207768879251) (lf 12550824091) (lf 991333) (lf 13087473688)) (node (lf 237593) (lf 1679555) (lf 137454121795762) (lf 139649252048936)) (node (lf 792726454291169416) (lf 118761350267028) (lf 3293443) (lf 136354877866086)))) (node (node (node (lf 1335443) (lf 7315234853) (lf 136904298930391) (lf 3227943)) (node (lf 1543675923) (lf 846777897163571348) (lf 14967038159) (lf 3252619)) (node (lf 119309428007063) (lf 8523341871) (lf 16980484269) (lf 126454307012636)) (node (lf 55528894275589) (lf 8707854109071898083468) (lf 9372081034554964132026) (lf 15772074038))) (node (node (lf 2617434119) (lf 7449468967) (lf 14967070931) (lf 3408183)) (node (lf 10182728842672787832836) (lf 105015642742935) (lf 1153045214430691536) (lf 3408255)) (node (lf 14698111123) (lf 811075) (lf 140203773452463) (lf 15033172003)) (node (lf 56628540153895) (lf 16040714383) (lf 1720444884832075838) (lf 16644595832))) (node (node (lf 2751668233) (lf 11879702697) (lf 15101305037) (lf 3490121)) (node (lf 12147925125) (lf 833265998702641304) (lf 131407143297191) (lf 126453501706256)) (node (lf 14966546583) (lf 118211393151111) (lf 140753461969072) (lf 98967321215016)) (node (lf 8486322024707295297670) (lf 1728659) (lf 17249067233) (lf 15772418144))) (node (node (lf 112710479093893) (lf 12550856883) (lf 69825364451415) (lf 3211615)) (node (lf 100615582834823) (lf 139100906021045) (lf 1621361843396968488) (lf 126454038577176)) (node (lf 204817) (lf 1925327) (lf 17181909208) (lf 117659824472116)) (node (lf 385069) (lf 1540282755446358086) (lf 3449251) (lf 16644923512)))) (node (node (node (lf 1409359877) (lf 15906250925) (lf 15101272217) (lf 3195179)) (node (lf 12013707411) (lf 1499191) (lf 1843297) (lf 3449251)) (node (lf 972861642219094152) (lf 140200551866551) (lf 130307497500845) (lf 11274616867)) (node (lf 125905692598437) (lf 6375989319) (lf 208915598884972) (lf 14362001475))) (node (node (lf 11208302727) (lf 12819226791) (lf 9224371956933029675162) (lf 3359035)) (node (lf 99516339626131) (lf 855785096552431766) (lf 130307497435301) (lf 83572547584016)) (node (lf 6241361941) (lf 1859779) (lf 17248936173) (lf 15435874339)) (node (lf 100617059377319) (lf 15101206735) (lf 141304358887615) (lf 17047249022))) (node (node (lf 84122371432581) (lf 11879686289) (lf 123709890863261) (lf 3260747)) (node (lf 30238247673863) (lf 1116994424494424216) (lf 130857387475110) (lf 139647641436176)) (node (lf 12819030159) (lf 1035941177349128326) (lf 679987) (lf 117659019165736)) (node (lf 97318121824421) (lf 14832836819) (lf 17249018081) (lf 126459138850916))) (node (node (lf 11745239183) (lf 1482805) (lf 140202833862875) (lf 3440993)) (node (lf 14429642899) (lf 139100905971869) (lf 1941739) (lf 138548666662936)) (node (lf 303139) (lf 6241787981) (lf 2056315) (lf 12080472116)) (node (lf 1433773) (lf 122610110881991) (lf 3178773) (lf 17047576702))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a403c34f07ed 0x6a404c0e501ce 0xa72405c05900be 0x69e06881a705f6) (w 0x16e2406c2710575 0x156c2dc480f8b02 0x204e35a86649023 0x1aaa31ac6b50c69)) (q (w 0x92404448158d5a 0x20662b584da902f 0xfb428780310691 0xf542c685a907d6) (w 0x16e42ae82a69037 0x17dc2fc86b90c76 0x1daa40ec6690cd6 0x16402e86db04a2))) (q (q (w 0x122c240837a84a3 0x20862af83f8903f 0xfb401880c10035 0x15941f6482387d6) (w 0xa9a413c5a9104b 0x162c2d4482984ce 0x20b607a84089057 0x1aa4417c6b50d65)) (q (w 0x3ac078801a9063 0x1e14287877a9067 0x20de168857a906b 0x15cc35986b50d31) (w 0x20ee06783ec9073 0x196a41ec6ad0c91 0x107c3b0483f8d4e 0x210e2c585ac9083)))) (q (q (q (w 0x1a4e2fe86930ac1 0x211616782d30ed5 0x15da423c329041d 0x1a7c31748498b9a) (w 0x212e31a862a8c5f 0xaea426c327057d 0x143c260484f864e 0x17dc34e857290a3)) (q (w 0x21562fe862a90a7 0x18b242bc6830d01 0x121c204483d907a 0x216e2ad85b490b3) (w 0x1e0a42ec5f90d75 0x2116422875705aa 0x66c0d187e3041d 0xc542dc485f830e))) (q (q (w 0x218e0e0820e90c3 0x183a432c5d11085 0x1814074460f8d4e 0x1816067870881d3) (w 0x16c2433c2670509 0x17e435048698a1e 0x1982340c6810ae6 0x7f41b586230cf6)) (q (w 0x21b613a829690d7 0x17cc312486f8186 0x1ab434d462583fa 0x219c438c5730c5a) (w 0x21d61e983ec90e7 0x16b243bc81107ed 0x1264416487985fe 0x18160648604905b))))) (q (q (q (q (w 0xdea43dc46707d9 0x1dc243ec45308ca 0x1d6243fc7570592 0x21fe43f82cf058a) (w 0x18b2440c219041d 0x1edc00d48838d5a 0xb243ca47b78e9a 0x14542d848858ece)) (q (w 0x71c26f488788d2 0x222e18f820e9113 0x7c2446c2d10af1 0x1032447c1870312) (w 0x1ad43424891890e 0x224e28785508d0b 0x12b244ac56d0579 0x188c0fe489788ba))) (q (q (w 0x226624684b48c47 0x226e217838f06f5 0x22761ee8133087d 0x6a44fc81107f1) (w 0x1ca2450c0f901de 0x228e0c4818b057a 0x1e7407b80ed0035 0x18bc35748a58f7e)) (q (w 0x21f643e88228c5f 0x1682453c69f0d5d 0x111c2d0462f8c5e 0x33405e801a9153) (w 0x24c089816a9157 0xfba368c17b0da2 0x10cc23548ad868e 0xfbc1f6887d068a)))) (q (q (q (w 0x228413e856f115f 0xfb2450c11101de 0x22ac44dc3ef1136 0x10e42de85969157) (w 0x202a2dec209040e 0xa2c2b7480b825a 0xa2e10485bd1136 0xa8c44dc6350d51)) (q (w 0x1c042c083150b42 0x6c06b88af0b96 0x102422380db01fe 0xf4c43e828b0dc2) (w 0xa7c24f82d70dfe 0x22ac204428b8412 0x226c15242a387a6 0x226e2c083150b42))) (q (q (w 0x1baa455c5d30e01 0x1dc2457c6e9058e 0x22be45782cd05a6 0xa92458c1750dc1) (w 0x2e400d48b3862a 0x10ec24e48b5818a 0x5ac0b183ad093b 0x17fc352861c916f)) (q (w 0x15ba45cc0b703fa 0x18bc14048bb8b2a 0x17642bb48bd888e 0xc404d801a917f) (w 0x10e41f583ed0812 0x22aa460c3d30866 0x6d437582671136 0x5b2461c6e90dfe)))))) (q (q (q (q (q (w 0xabc2e9859705e2 0x110423388c30566 0x208c1ba83b1075a 0x62419d856510fa) (w 0x15dc2bd86fb0096 0x1a32411c1750dc2 0x20fe293836b107e 0x16d42228443062e)) (q (w 0x1aa435c85a1101e 0x199433485fd0bee 0x1c04239858107ee 0xd741cc83ad0b96) (w 0x15bc1e683d30de2 0xcec16b82af055a 0x1bb437c804b0696 0xf4c43e42ad8dfe))) (q (q (w 0x12c0c4833b06ba 0x7642ec82ac90fb 0x15ec26a84d70996 0x21da156c8230aee) (w 0x17dc2fc86b90cd6 0x11cc15286390c76 0x99c45585f9862a 0xab437381c70dd6)) (q (w 0x1b8443e83550de2 0x6d41a586e902ea 0x15da156c5770df6 0x1a7c33448238ba6) (w 0x21841fb86b910ef 0x11cc2fc855d0abe 0x15bc46085968bf3 0xf4c2ec828b04ca)))) (q (q (q (w 0x1c042fc86f106aa 0x744103823f1046 0x9fc16882c7115e 0xcec2bd8577055a) (w 0x12c0da81890696 0xa2e37d84d509ae 0x5aa156c69f0ca9 0x17e437582b3055e)) (q (w 0x7942ab487d836a 0x1724157823f03a2 0x21f60c4887d0e02 0x18e2460c58b0b85) (w 0xa9431cc6b90d3e 0x15d443e469f8b72 0x188434b85ea8aeb 0x165c2b7487d800e))) (q (q (w 0x231617e820e9187 0x71c463c5f90dd5 0x232e22083f09193 0x5a217bc2f71189) (w 0x110c1e7842d0252 0x1a342f4865b06d6 0x16d418683170a4e 0x1be433786b9101e)) (q (w 0x10b62c084730dda 0x203c2da83170a4d 0xc74461466f8b02 0x2024375816b056a) (w 0x36c37686e30df6 0x2026283859e856b 0xe142fe86a90b39 0x19bc1b586b30706))))) (q (q (q (q (w 0x17a42f6868d0cba 0xf3c15a85e70bd6 0x16cc37686f9079a 0x128a1c2c6ff0b02) (w 0x17dc33e842d0706 0x11cc33286690bfa 0x7403380928707 0x15340bd86bf070a)) (q (w 0xe0c26083f707fa 0x11cc025834b0682 0x1b9c27986f50dfe 0x10b422284a28707) (w 0x3a21c2c4730cfe 0x17a600385e70bd2 0x17e42f4809907ed 0xd8c1fe805100a6))) (q (q (w 0xe142fb86550cd2 0x1b8c0da834b0706 0x1b9c37f84730dda 0xaec176859680a3) (w 0x6c46382790ade 0x17b42f582b5003a 0xf3c06d836b0cba 0x19a41fb83fd079a)) (q (w 0x1441de842d0bee 0x1bec0da81890696 0xe641ba86ed0df2 0xd741d683a50762) (w 0x11cc2d9804b0676 0x176446486ff0de2 0x15d42bc81b50996 0xd741d883a5075a)))) (q (q (q (w 0xa2c20986f10676 0xd2c02584d709aa 0x14e2b385ca80a3 0x2662fa86ab0b41) (w 0xa6215ac2670501 0x144455438384e2 0xe941d685750af2 0x104c378835d0762)) (q (w 0x12c1a5833b0516 0x11cc1fb405189ae 0x4c422a843e8517 0xef628d84c2870b) (w 0x83a216c2670549 0x54417cc2f90602 0x594175832a8aeb 0x17cc2f8432b82d6))) (q (q (w 0x17c613a80a88bd3 0xa5c18e8221041d 0x17ce138880d0532 0x16542fbc2770add) (w 0x1956341866a8bfb 0x2fc43646698c76 0x19fe13b820e8cdf 0x10b2436c5810b39)) (q (w 0x1aa42d048ab862a 0xe9428c837a918b 0x146619d85570aa6 0x231e2ab821f0aa1) (w 0x23262e483ff0aed 0xd72466c4130aed 0x7940e848cf875a 0x233c2e448d18476))))))) (q (q (q (q (q (q (w 0x23562c9820e91a7 0xff4334c6690551 0x155a46bc0e304ce 0x195a46cc35d074a) (w 0x17ec30646578d06 0x236e24884088c1b 0x1a028c17900a1 0x1dea2f5c5ed0bd6)) (q (w 0xe3429045ed89e6 0x59a46ec5530aae 0xf6445d48df825e 0x238e312869091c3) (w 0x6240e5867f0575 0x239613882948cff 0x18f2473c2ed0add 0x70c107463d8bf6))) (q (q (w 0x23ae18685b691d3 0x7f22fdc5fb0c65 0x6a4472463390fa 0x23b6163838290fb) (w 0x164c477c27b0add 0x23ce2e9878691e3 0xdaa310c62103f9 0xbd4107465d8cba)) (q (w 0x174c3ff48f585f6 0x174c2ec880491ef 0x23ee098843e91f3 0x130a47ec5910926) (w 0x1ab430448ff8a1e 0x88414b49018c5a 0x296052827c9207 0x2392482c06902a1)))) (q (q (q (w 0x4bc1794907858e 0x242e163880c9213 0x15e2486c51d0985 0x15742dc490f8bb2) (w 0x1a489c8b31223 0x18aa2f1c5e50bc6 0x19a41fd45e59026 0x245606d83fc8cd3)) (q (w 0x235248bc3270b95 0x162c2e248d58a0a 0x23460c488d09233 0x233448dc33b06b9) (w 0x149c18888e2923b 0x8e62da85b90472 0xfb2471c2670551 0x2486055891f8882))) (q (q (w 0xfea491c3470989 0x12fc2aa49258abe 0x24a6096814c924f 0x242495c04b1235) (w 0x15742d0492d80de 0x17d431686ab0506 0x18b612f80908beb 0xfc2355c34707e5)) (q (w 0x13cc3e1492f8156 0x1d7c239876e9263 0x24d627987e89267 0x24de1eb82790add) (w 0x30449cc12d0151 0x24f61eb82791277 0x23ca49fc3210b95 0x5c438448f38bf2))))) (q (q (q (q (w 0x250e20d857a9283 0x17c0474945859a 0x2526210857a928f 0x2536028894b859a) (w 0x1444a7c41b117d 0x254e032809292a3 0x255602882d5121d 0x8ec4abc5d90aad)) (q (w 0x135c0c4895503a2 0x25441ae83a5129a 0x5324a8c04b0676 0x202c08f49558262) (w 0x5ec36e80f502c6 0x12c19d8189116a 0x6d41a585f90f9a 0x90411f81750e36))) (q (q (w 0x106c2bd82d503a2 0x6240da85f90f9a 0x23e43cd804b0696 0x202e4a6895100a2) (w 0x90411f83ad02d5 0x106c08b81d106ba 0x202c2bc857705aa 0x144025833b0312)) (q (w 0x13cc3b64117929a 0x90411f816a9017 0x6244a482d503a2 0x106c15148b58096) (w 0x12c19d835d0312 0xb544a44951875a 0x254410481d112b3 0x12c0c4894d116a)))) (q (q (q (w 0xf4c20448b580a2 0xcec1aa82a292a3 0x230e13e88c28547 0x1aa41f984410b39) (w 0x199441986b5068e 0xd2c0c4847307fa 0x1b4406d85810676 0xe942aa85070a42)) (q (w 0x166419d835d06da 0x446088804b11a2 0x4441aa83d31141 0x7fc1038241047e) (w 0x252416682d503a2 0x12c19d81890842 0x14424f84d709aa 0x22d413f81170b32))) (q (q (w 0xbc4177856e8223 0xcec20288ce85e3 0xd72332c04b080b 0x1994088837701ea) (w 0x144025833b116a 0x22dc06d86688223 0x15ba332c34b0f9e 0x5ac05284030b7a)) (q (w 0x29610380f502c6 0xf34461837506b9 0x29445b866501d6 0x12c19d8189036a) (w 0x1ffc13f849f09aa 0x904103879d04ce 0xb3416a81d1047e 0x1664028804b0312)))))) (q (q (q (q (q (w 0x1444a48111022e 0x4460348946814b 0x86c08bc2e70609 0x164c49f435d8296) (w 0x90612080888807 0xfda052c5d30149 0x14c42744d58ab6 0x15ea029c0f3064e)) (q (w 0x3d415145bd85a6 0x62420d85bd0f02 0xa8e05280510096 0x22bc16988f30eed) (w 0x144085834b036a 0xc22052c2a3014a 0x9844a942a38442 0x14405289488ccb))) (q (q (w 0xc1c100830a814b 0x74416a8578860f 0x294028804b0312 0x19a607982ba8617) (w 0x2182368c2cd0af1 0x213e23988338b02 0x234a450c4210aed 0x230e19d88b59192)) (q (w 0x15dc19d841b11b1 0x2534185823b0096 0x14626b8051014a 0x2963ee84230aed) (w 0x15e416682d503a1 0x62405288c3047e 0x8fc45a40a58096 0x12c19d818903a2)))) (q (q (q (w 0x164428c88d48617 0x23260c488c38a0a 0x170a425c84b0505 0xc2c0e188c9091a) (w 0x233e02584d711a2 0x1e3c3e088d70ef1 0x170c23688cf0de6 0x23441a581b51192)) (q (w 0xc2c0e1888d0096 0x170a464c4d700a2 0x23240c484991186 0x12c468830b0386) (w 0xabc45a430b89ae 0x135c025833b0616 0x10742bb42af8af2 0x29415787dd0617))) (q (q (w 0x15e2052c4d700a2 0xe4426142af858e 0x1f72461c4c5116b 0x174c05280510bbe) (w 0xf4c1f740a5814a 0x3f409a816c9193 0xb343344135863a 0x155c1c685528cd3)) (q (w 0x234e209857a919f 0x203a46bc07f0125 0x177c2bc485d90ba 0x23ce25c84dc91b3) (w 0x101a49fc06f02a1 0x11f420349478906 0x12342e3494d87b2 0x12402582bc92a7))))) (q (q (q (q (w 0x257625c84da92b7 0x32c09380270531 0x1ace42a86b292bf 0x207e3ba8781103d) (w 0x12d242ac3bf0969 0x120c25a4961890e 0x117c25b4963877e 0x148c1a584e092cb)) (q (w 0x494012812092cf 0xa5c17182a292d3 0x1fc12542a38532 0x25b60e582b892d7) (w 0x168434ec8a70d39 0x25be4098698914f 0xa724b8c41112a1 0x7424b9c025004e))) (q (q (w 0x25d611f82b7008e 0x22024bbc50f0b55 0x10426e4881847a 0x25ee041816a92f3) (w 0x17124bec0cf07dd 0x15ac14a497f8ac6 0x260e2b582989303 0x1a4c2c3d312f9)) (q (w 0xfc15e45e98bd2 0x26260e782bc930f 0x222a4c5c07f02d5 0x81c1844325864a) (w 0x26360d582989117 0x9c4406823f0579 0x240e4818298931f 0x252326c64f0c99)))) (q (q (q (w 0x263c2f949918796 0x264e2c085a08be7 0x232335c85d0cd5 0xfb242ec03f0086) (w 0x12e426c499588b2 0x266601483ee932f 0x16da4cdc0f30241 0x14c446a499d8b02)) (q (w 0x100c42385c90b8e 0x158c26348478a52 0xc842e3499f8b52 0x6ba4d0c8d5041e) (w 0x205a4d1c02b0446 0x10c1204817876e 0x9060c489748087 0x7524bac1871345))) (q (q (w 0x62c13e41d58312 0x165e282859684fb 0xd7a29ec5010a79 0xce41a4435f8676) (w 0x7460c481d08693 0x74a0ebc18903ad 0xcec1b041d38312 0x148627f852086c3)) (q (w 0x6b20d7c187035d 0x61c0d841ad830e 0x6ce0c381b28363 0x22024c2c4151309) (w 0x13e42864881830e 0x6f60c081bc8a1b 0x662293c4fb0a4d 0x1d54452419982fe)))))))) (q (q (q (q (q (q (q (w 0x14661018518914b 0x1a40dc3791035 0x179c00345ef8bde 0x179e30e81fc800f) (w 0xb820fec61f03f9 0x1904170461d8c7e 0xb8632182e08c3f 0xdaa31fc65906d5)) (q (w 0x197c1b546418cb6 0x1966330836a8c87 0x15821b5c66306d5 0x1ad430e45618d2a) (w 0x187e356861e8c3b 0x182a2b0c6ad0ac1 0x193c170460b8d06 0x179e35285e685c3))) (q (q (w 0x1a31fc6a50c7d 0x1a9c0fe40078d4e 0x1906353864083fb 0x185a308c6970c21) (w 0x1a3c32146178d2e 0x180e33d86028c87 0x19e2327c67b0ce5 0x19ec2f7465b8cf6)) (q (w 0x196633d86588bdf 0x6a30dc6450c35 0xcf400d437386e6 0xce619c801a867b) (w 0x6a322c72d0035 0xcbc00d465f8f66 0xcee19d801a865f 0x6a19fc33f0035)))) (q (q (q (w 0xde400d436f86de 0x19863ae801a86f3 0x6a331c7a90035 0x1efc00d46738f76) (w 0x19ee3d0801a8cf3 0x6a341c78b0035 0x1bbc00d468f8f5a 0x1a5e3d2801a8d2b)) (q (w 0x6a352c7750035 0x1c3c00d46a78d9e 0x6600c837a8037 0xdea356c73106f5) (w 0x541bd400f801e 0xdee3a486ac802b 0x197a322c17d0c89 0x1cbc197465f8e8e))) (q (q (w 0xcfe0c6833e865f 0x198a330c7210cc1 0x1d4433946638e7a 0x19e63aa86788ce7) (w 0x1a0a33dc7350cf5 0x1d0434746838e52 0x1a5637286948d1f 0x1a9234bc7390d2d)) (q (w 0x1b1435346a58e4a 0x6e382801a8d4f 0x206a33fc67f057d 0x141c26346ad86e2) (w 0xfbc22085690b46 0x9a431946b587e6 0x9c0d7463384d6 0x1eda362c2991206))))) (q (q (q (q (w 0x1fdc00780150032 0x3dc07683388d9f 0x3dc07687b68ddf 0x1cb60e384dc8e1f) (w 0x1cc635e863d054d 0x15642c7825d0605 0x1d1e28785b10b52 0x130c13985130611)) (q (w 0x68c4c1829d0532 0x14441e285508e93 0x11fc24480148ebb 0x1e2e11485ac8eeb) (w 0x1e860d182750531 0x154a3d2c3250575 0x68414c47a98a52 0x1fa23d9c2710f5b))) (q (q (w 0x13bc3c847bb89de 0x206e1df84ac8f7f 0xf5c19c49a38912 0x269e1f9883b134b) (w 0x1f9a4d4c4ef0ef5 0x3b433049ab89de 0x71c26d49ad81ee 0x12e44d8c529135f)) (q (w 0x26d623385b09367 0x171a4dbc02f0529 0x3742f549b98b16 0x26f613989089377) (w 0x163424883d90709 0xf6c07f80a8870b 0x2fc0968275137f 0x270e13782a69383)))) (q (q (q (w 0x123c36740dd81ba 0x271e2af82a6938b 0x6ba4e4c58f0b59 0xcc1a441af8432) (w 0x35c19749cb8722 0x3541f649cd8186 0xfb24e8c467139f 0x124436749d381ae)) (q (w 0x157415249d5892e 0x3c00a867893af 0x1bc04649d98ffe 0x37c4dd49db80fa) (w 0x232e05588ca81bf 0x13e427e859f0ff1 0xe4c01683488ff3 0xe4e06a815107e2))) (q (q (w 0x16824ddc4970819 0x119436749dd8b0a 0x3fc08287b693bf 0x8c411985b693c3) (w 0x8c411789d713c7 0x189e2f386268463 0x23024b5c32312d5 0x14a42ab49d78b9e)) (q (w 0xa6c2b385ac93cb 0x13f427d85b493cf 0xc442c485b893d3 0x27b629485c893d7) (w 0x16d24f7c3d307e1 0x142c2cf439d873a 0x27ce019833893e3 0x3c00c80150cc5)))))) (q (q (q (q (q (w 0x27de10a85a293eb 0x19ca4fcc5290b95 0x195c35049fb81ae 0x27f629484de8caf) (w 0x27ca4ffc30d0b71 0x41c16049f3830e 0x280e29788c09403 0x281604083c30121)) (q (w 0xee2475c52311d5 0x2041e1852b06aa 0x1a2c2864a07892e 0x1a442934a098cb2) (w 0x172c120840e8d23 0x14b40e584da8483 0x3c00a867a9417 0x172a506c7c90032))) (q (q (w 0x13cc3f24a0f8ac6 0x284e2c785ae9423 0x83a50ac5230b69 0x163c26e84d90486) (w 0x16c42d685170ac6 0x28661868810942f 0xfb41f7838f0691 0x287600580c31437)) (q (w 0x287e04083c3011d 0x16aa510c52d09bd 0x288e10782f70a2e 0x27ca512c4f30f21) (w 0x3c1a44a27802a 0xfb41f7838f1453 0x28b62e988cc9457 0x14a42e1856309b5)))) (q (q (q (w 0x158c26c4a2f8ba6 0x14a40288a318b86 0x2762517c5d3145e 0x137a4ecc7ff0032) (w 0x244a519c52b06aa 0x104c1f64913905e 0x12643de4a3587a6 0x28e61d785ca946f)) (q (w 0xa520afc15f011d 0xa6251dc18b030e 0xd2c2074a3d8ace 0x35406b801a947f) (w 0xa6c4ba81489483 0x291612c80909487 0x291e3238635054d 0x2902524c0c30675))) (q (q (w 0x90c0e84a418186 0xfba525c4dd09b2 0x26dc14b4a4d8186 0x293e2198596936f) (w 0x16d2528c3db0679 0x1c40a84a538b02 0x1454231882a94ab 0x96403f809094af)) (q (w 0x14c419485c494b3 0x2976191896c94b7 0x297e06a88f5052d 0xa6a530c07d0119) (w 0x168a531c9750ada 0xe441a44a658a12 0x29a61a5836294cf 0xa92313c62704a5))))) (q (q (q (q (w 0x1d8a0dcc3130372 0x8c0484a6b89de 0x13bc38a4a6d8126 0x29c6247840694df) (w 0x136a539c69b0ae5 0x16cc26c80a5814a 0x26c007833a94eb 0xfac1f784570896)) (q (w 0x1242024a778092 0x24c011807a880b 0x91404440238122 0x1ada53cc16702ca) (w 0x3c43304a7b8ac2 0x17742d44a7d81d6 0x2a0622c83f294ff 0x246a541c50f0b51))) (q (q (w 0xb9c09d4a85874a 0x106407a8858950f 0x25e601f89789513 0x1ada545c55b07f1) (w 0x203c546c5810132 0x17c4d64a8f888e 0x10241d6835e935b 0x17c3304a918816)) (q (w 0x1d92549c0eb01e2 0xf40934a9589d2 0x260c2624a978242 0x144c0d484c29533) (w 0x136402884da9537 0x2a7625c84c280a3 0x47254fc5d30af1 0x1302550c0c500be)))) (q (q (q (w 0x40c3304aa38972 0xf4c2054aa581fa 0x2aa60e788f2954f 0x142555c04703a5) (w 0x104443a4aad8972 0x21f617d887c955f 0x232558c109154d 0x20e42db4ab38436)) (q (w 0xa9255bc581156b 0xfea55cc1810306 0x1543664abb81c6 0xccc1dd83cb06c6) (w 0x25bc2b943318662 0xcd41998abb157b 0x15cc31a8698957f 0x99c561c2a71583))) (q (q (w 0x2b1e25c856e958b 0x1ef2564c2670505 0x12e43d54acb862a 0xfac01883ec959b) (w 0x2b46098870c959f 0x10240508acf065d 0x104c21e84350876 0xa5c13a89f295a7)) (q (w 0x5c45684ad5853a 0x2b5656a83f095af 0x10f420e89cd07d9 0x2b2a56cc7a3086a) (w 0xa9c20e84b10baa 0x1e8c56c877304ce 0x2aec336863d15ae 0x10d421d83350666))))))) (q (q (q (q (q (q (w 0xcba21dc79f01c6 0xc5440e4acb813a 0x174c3de4ad788e6 0xfb45678aca95b3) (w 0x1bb421a843d0842 0x10ee3c48ad30876 0x1722569c5d90f71 0x3345654adb8a62)) (q (w 0x2b7634c85729597 0x107c41d4adf8d26 0x2b8e27787a695c3 0xfac04e803101b1) (w 0x2b9621a843d07da 0x1e7a573cabb0f3d 0x2bae2088ae9957e 0x1dca572c13115c9))) (q (q (w 0x2ac4e68aed9592 0x2b460ba8ad0939b 0x10f4577cacb07d9 0xf2c2594af1886a) (w 0x2b9257ac5dd15e7 0x10f43768aeb13a6 0x10ec3da8789086a 0x2bc221dc137065e)) (q (w 0x1e8a21dc43b083e 0xe5a21dc43b15a2 0x3c23283450792 0x168c03480810a0e) (w 0x20543d8817b0d9a 0xc340b585730d36 0x1c34096832f0942 0xfdc06d846d02ea)))) (q (q (q (w 0x15cc34c881307f6 0x15d221ec3350666 0x1ec4397806900fe 0x2b462e785c88aeb) (w 0xfea40bc575102d 0x5ac572c0db157a 0x119c1978ad1102e 0xc3419a8333025a)) (q (w 0x205e18a87bd1596 0x2b4619a833315c9 0x205c572c1750e19 0xcba21ec43d0f72) (w 0x4b423382ff120a 0x5d40bd870d0d9a 0x2bc655e83f6902f 0xcd4199843d08da))) (q (q (w 0x1d6c27887a6887b 0xa5c14d82cf0356 0xbbe197813b05de 0x2bde16781a30539) (w 0xa2a2e1c5290b85 0x2be619a8333157a 0x54416c825505f1 0x15d4034811d011a)) (q (w 0x2b1419780db00be 0x1b343b9812d08ce 0x5d40bd88170e1a 0x10f42b887b10e5e) (w 0x15d63c4843b1596 0x12844fb822f1171 0xcb4141858502ea 0xcd4133842d0ac2))))) (q (q (q (q (w 0x1400087af0e56 0x1d6a000c815066e 0x474167800589ea 0x4b4197805f0ac3) (w 0x5d40bd870d0d9a 0x36c00087731596 0x17ec40983fb07ee 0x1a6c34c864d0c7a)) (q (w 0x15d43dc85730d46 0x10ec19a8333087a 0x28a221ec7890216 0x10544164575868e) (w 0x20b63de881787a6 0x31402f8415023d 0x1c34366812d065e 0x1e8c07a817502f6))) (q (q (w 0x1a4c46248b98f3e 0x231619b833504ce 0x10f63d1843d1171 0x22e620c83d315dd) (w 0xfea32bc6570ae5 0x47a4fbc3350666 0x107c56583f30052 0x22e43cf89f701b6)) (q (w 0x107c1f648b9887a 0x22e4197809d014e 0x172245ccabd087a 0xcba55ec52f0912) (w 0xefc577c019001e 0x2bf63d8838b15f7 0x1ea57fc5d71131 0x204195809103fe)))) (q (q (q (w 0x28600580a10032 0x11b40508a8705dd 0x20bc196880f049a 0x1ac435486cd0c9a) (w 0x23142d081730ee6 0x116c3dc870d0b02 0x11043d8845908ae 0x2bf457f87bd062a)) (q (w 0x10ec21e88b9083e 0x5aa050cacb0f12 0x8940d642ef8756 0x22e6096870c887b) (w 0xfc2543c3c515f5 0x126c2e44acb897e 0x119c2d74afb8a5e 0x274069832e95fb))) (q (q (w 0x1bb40b7870c9603 0xa6c2b589229607 0x6ac1a389ef028a 0x2b362748acc960b) (w 0x1e7c0968b05065d 0x2c1658186ed157e 0x2c1404e80d1065d 0x141c2644b059606)) (q (w 0x63c4f784410b46 0x20541978281068e 0x1a8c34d812d0bf6 0x1dcc1338b010ae6) (w 0x2afc3cf8b03160a 0x1e240508ae30dda 0x4b45814b058f72 0x5d445c4b038142)))))) (q (q (q (q (q (w 0x2c1e1a38ae29173 0x19b42fd89cd07e2 0x2b3c208879f1576 0x2ba24e6c3350666) (w 0xcbc22c89cd07a6 0x2c143c480a10dda 0x5e43d149cd9606 0x28437689cd15d3)) (q (w 0x122c1c685748143 0x2c0425884b71502 0x16b42d482e70276 0x107422c8acf0aca) (w 0xe3619787b10bb6 0x49c16a84f30eb5 0x15d61a380290f4e 0x33423389cd87e6))) (q (q (w 0x5e43768ae50842 0x10ec197838d0f46 0x15e21c6c0a10f6a 0xeb42054b0385a6) (w 0x104c2044b058812 0x2b9657287a29613 0x265245cc8b90f45 0x22e404e80a7083a)) (q (w 0x216620b8858814f 0xe3245cc0650239 0x29e05087b5014e 0xe361f6838f07dd) (w 0x1b3602f817b0d99 0x174c0ab81550b8d 0x1dcc46285810f7a 0x1b34093811f05a6)))) (q (q (q (w 0xcbc58080a70f72 0x159405087b50842 0x11044e641558f12 0x10841978b0102aa) (w 0xfba0aac0a10f6a 0x1ed421081550aea 0x5561978b010142 0x1bb22bac2610129)) (q (w 0x2b940aa89cd82f2 0x556572812d0f46 0x2a1a572c25d119d 0x1aec4194a878f62) (w 0x2a1c2574b018caa 0xb4c3b988c50882 0x15da585c5810846 0x20ca586c7bd0baa))) (q (q (w 0x1ef453dc58114f6 0xcdc19a846d091a 0x2c2c5864b0f84ce 0x108c1698773161e) (w 0x2c3e211857a9617 0x29c3dc81551616 0x1e2421d80a10f6a 0x2c462ef84b49617)) (q (w 0x2b9a589c3150b6d 0x15dc19a8333082e 0x2b9e23685df1602 0x2b9c20e8a871621) (w 0x2c0622b83f295cf 0x10ec0538ae70f71 0x1e240aa8b0b0dda 0x55458680a10f6a))))) (q (q (q (q (w 0x55420e80a10f6a 0xc2a050c0a10f6a 0x12420440a78baa 0x55c2054155880e) (w 0x10ee1ab840c82af 0x104c0aa45d5820a 0x29ec51b4ae787a6 0x11b419b833504ce)) (q (w 0x1dcc16888d294f7 0xb544694a7b94f6 0x13b453d875a9617 0x104c45f4a7b95ce) (w 0x1e2453d87b9161b 0xf4c1784a7b8142 0x1dcc26181a9041e 0x16dc35e863d1156))) (q (q (w 0x160455685230a7e 0x177c3de87a3062a 0x12e43d8872f0ba6 0x1d6c27987a7119a) (w 0x1ee40da81cd0392 0x4142074b11961a 0x2c5e2ef8576962b 0x55c5734b19882e)) (q (w 0x2c4426e85690826 0x1e2453d87ab06b6 0x147c0d641578142 0x1aec4198ad294f7) (w 0xccc14584730caa 0x177c3d14ad3866a 0x208c2bb87bd15a6 0x55e0ab879f0f12)))) (q (q (q (w 0x99c588c315054d 0x10844e687a29637 0x158c53a4b1d883a 0xc3458fc5290b8a) (w 0x1e7c5698ad89643 0x55e58e815695a7 0x17e256cc28f0985 0x2ac35a45f9836e)) (q (w 0x1ad61408283031e 0x1e9c29481c912b9 0x13a4277875b0f56 0x2be43de4b1d89ea) (w 0x15745614af9963a 0x2c7627487aa9587 0x1054591c0c910f5 0x5d43868b2587a6))) (q (q (w 0xcd41338ade964f 0x10d400a4adf866e 0x33c41d8357071a 0x2b7c2368773081a) (w 0x3e43d885811066 0x1a64417841507a6 0x2c9c3dc43578ae6 0x1ed4050882d06ae)) (q (w 0x1e7a1abc78902ae 0x1ed4050835715f2 0x20cc51b435782ae 0xd5c4e6443588da) (w 0xd6c0e488f286af 0x1e9c27487ab105b 0x1e7c27a875b09de 0x25bc4fb483b957e))))))))) (q (q (q (q (q (q (q (q (w 0x36c07c879f0ae6 0x2ac0678aec92df 0x15cc35185fb023e 0x2afc02e8004957f) (w 0x20ec376896f92de 0x1ed441d86ed083e 0x1e8c3c480a102ae 0x27dc3cf40a186ae)) (q (w 0xd5e575878882af 0xd5e1ab841f0dd9 0x20ee2c0883910c1 0x17742eb87b90f7a) (w 0x2afe25784b708da 0xcc2543c015150d 0x2a1a198cabf0cae 0x12c41e283bf0902))) (q (q (w 0x269a32bc7b1096e 0x25bc0d589f30186 0x2afc2a584c30982 0xcc437686570e5e) (w 0xcc656683570f12 0x2ec13a83db0151 0x1214256454b81de 0x2b361eb83ec8caf)) (q (w 0x2bba198c33115c5 0x1ec45434aeb802a 0x2bb61c58a87877e 0x1ef434d85810131) (w 0x17742eb85730f72 0x10d43dc40998882 0x20bc1fb84590f3e 0xcd419986991026)))) (q (q (q (w 0x26425a857308da 0xd5c3c4844b15da 0x1ec457540998662 0x10d607c843a8663) (w 0x55a21dc4b90989 0x2afa0abc0db01ea 0xcb2575c3c508be 0xfdc3cf4aef862a)) (q (w 0x204c236847d15f3 0x15cc2bf8699087e 0x28419a833315be 0x116c55f8a8707aa) (w 0xd5c04c877315d6 0x164421f4a878f12 0x121c57c4abf88fe 0x2bae19a833308da))) (q (q (w 0xec1d5808b14f1 0x12bc0ab8165023e 0x2ac05886ed15d6 0x99c1ab80a10506) (w 0x1a8c2fd8a870e1a 0x1dcc2b986991026 0x12d2045c7890132 0x1ef42448aed0bae)) (q (w 0x115c3dc83310b02 0x2b7c04584590896 0x2643b9878906ae 0x2662c088c48117) (w 0x15dc04585df0f69 0x2c6a0abc08b0f6a 0x2643de435781c6 0xeae1ec81548133))))) (q (q (q (q (w 0x22c3da841d02ad 0x2662e980988117 0x111c38680c91469 0x16f43b980990882) (w 0x1ee404587a30f12 0x1e8c3c48ad30bb2 0x26621085770116 0x2520abc3e90531)) (q (w 0x2732462c3c900e2 0x26604587a30132 0x189a4e6c08b15d1 0x1ed2313c7af0e56) (w 0x154a3d7c09915c6 0x5d43d14a798a66 0x13bc3da4a878116 0x2a1c3864ad38132))) (q (q (w 0x3bc197470d88ce 0x138c3da4a8781f2 0xc340004ae98132 0x1e8c23685cb15d7) (w 0x193434d89cd0116 0x15cc35185fb0c7a 0x2ba43d585290afe 0x1ed456f85810f7a)) (q (w 0x1e7a574c7890132 0x2ba4576c3f7102e 0x273437683350666 0x1ef42b986991026) (w 0x2643da8adf0b02 0x2ba638687b90f12 0x1bb419a833315d9 0x15cc34c8813139a)))) (q (q (q (w 0x22b2576c0990f6a 0xf4c2048a87019a 0x2bac3d148ad882a 0x2a1e4e687890116) (w 0x1eac00082a109a5 0xccc2e585230a52 0x1e2404587a3066e 0x59a000c46d139a)) (q (w 0x1e7c4fb80db150e 0x284576846d115a 0x193434d89cd0dda 0x204c35185fb0c7a) (w 0x16043de85730d32 0x1e2404c87b515be 0x2ba43d3870d0f72 0xd1c4b7832e8e1b))) (q (q (w 0x105404c87b50f12 0x1bb44c280a10a96 0x3d408f454b939a 0xd22456c9cd0dda) (w 0xe342a588ad0052 0x10542a5c3d3130a 0xcd419983f70f3e 0x22b64e686ed019e)) (q (w 0x273437680cf0a95 0xcbc1eb85f08a97 0x59408f803b0d9a 0x152c3cf89f701b6) (w 0x33c04587a30142 0x22b423689cd0dda 0x1ed42b986991026 0xec2b0454b8132)))))) (q (q (q (q (q (w 0x273437680990f6a 0xcbc366856092df 0x36c0b285f112de 0x10541ef879f13ee) (w 0x33c456846d0a96 0x1a64409870d0ee6 0x22c3d180a10ae6 0x2643da89cd0dda)) (q (w 0x174031832e8143 0x152e0e481f087bf 0x68c0fa87a107bd 0x218c1974561859e) (w 0xf7c491827303e2 0x1e844c182990436 0x1e9c0d18af70ac2 0x1cbc16780cf15a6))) (q (q (w 0x144e686ed0f62 0x1e7a2b0c0990f6a 0x42e583f7146e 0x6d421682a9061a) (w 0x204c342852909b6 0x1ef4326863d0bf6 0x1a8c34d86990972 0x1eac3d3857f0b02)) (q (w 0x13a42778adf0ae6 0x1dcc13383350666 0x1ed43dc87890ac2 0x173c41540018132) (w 0x189a050c0010142 0x105443a46278426 0x76c31346cd819e 0x22ac0bd832d045e)))) (q (q (q (w 0x1ef42c48281062a 0x1dcc13380a115be 0x193431e85fb0ac2 0x22c3d185730d46) (w 0x143c3c480990f6a 0x236a000c0010f5e 0xb342bd408b87b2 0x2861ec84088133)) (q (w 0xaf415f82771101 0x71c16481f103e6 0x13a427a87ab0eb6 0x3ec2b0c0010f62) (w 0x162600080990f6a 0xaf2313c2c90009 0x71c1ef870d84f2 0x13a427a87ab0eb6))) (q (q (w 0x162407d87898002 0x189c00080990f6a 0x162600080990f6a 0x10f6262843d0981) (w 0x189e16686270f69 0x13ac3d547af8002 0xa1c0c784c50972 0x4923dcc6a30bf6)) (q (w 0x16243cf87af15a2 0xf7c3dc875a8b13 0x1ebc09080ab017a 0x33c09047b98b12) (w 0x15cc3d787b90ee6 0x3b41ef80048f73 0x1600085890f72 0x1ed21efc1c703e1))))) (q (q (q (q (w 0x163d780050af6 0x22c4c3270581 0x1e242b047b981e6 0x142b0811b0f13) (w 0x1774434411b8f72 0x143c2e785a88ac3 0x10843da47b98b16 0x14a002c0050236)) (q (w 0x11b423987bd0a52 0xccc3d58af10002 0x1ed2029c4e3066a 0x1e9c029811b9292) (w 0x13c43ad4053800a 0x218e16682c90f6a 0x143d3800100a6 0x218e431800080a7))) (q (q (w 0xd7a43ac00515c5 0x250c3da48ad8096 0x143d3886310ea 0x2c3a002c0530f3e) (w 0x143d18001059a 0x1443a87b4800b 0x14e22c83ea800b 0x1e9e22c85d11055)) (q (w 0xa62431c1c70579 0xc40914875819e 0x1e243da40318052 0x189e00086271292) (w 0x43138b070ddd 0x1ebc08d80050e5e 0x46e29f84c2800b 0x189e0d180bb0531)))) (q (q (q (w 0x6b23c4c4891405 0x71c58e47af8446 0x1140b548db8002 0x136c26e83af1236) (w 0xb042b584e90f56 0x236e46d846d0002 0x12e44a1c5130985 0x67c27487ab12df)) (q (w 0x236c191831d041e 0x1ec439784f50eb6 0xfec06d83f70002 0xcd42b986991026) (w 0x236e571879f0666 0x83c1988595126d 0x13040cf834313e6 0x43d8872f0986))) (q (q (w 0x83c2fe8330939b 0x14b44e685130a22 0x23cc26d835506b6 0xf4c3d8872f0972) (w 0x1d6c5718001038e 0xcc646d8b1d09ea 0x17f616181a30705 0xaa23d8c3e90989)) (q (w 0xc844de48db9042 0x83c46a88f5137b 0x29424e6c25f04b2 0x27de206840906b6) (w 0x160444d84a10d3d 0x9cc14a4a03862a 0x95c2a942958346 0x28de2d882f90a5a))))))) (q (q (q (q (q (q (w 0x29460e1825703e5 0x2a1e1c3842706d5 0xc6618c831b10d5 0x88418dc0330359) (w 0x2b4e2618ad18982 0x143c43485a90ac6 0x12e43964adf8bb2 0x83c17c8a1295c7)) (q (w 0x5400c86949427 0x4ea574c6fb001e 0xc9448c413b85d6 0x2bae171820e85d7) (w 0x2bb62d685a90452 0x29c2319c6330505 0x3c408f4a7187b2 0x2bde09d816495e3))) (q (q (w 0x240a454c5811151 0x85c2d14af98196 0x2c1e40a88830502 0x204c154803907f5) (w 0x39c35186990c7a 0xc54239889e963b 0x5fc0c18280964f 0x1914065898c9653)) (q (w 0x2cae13880f701da 0xaba596c1030c89 0x5e439b4b2f8bbe 0x1cfa597cb2f1663) (w 0x177c5984b3389da 0xb1c4a44b358af2 0x102a597cb2f0dc6 0x35c3d64b3781f6)))) (q (q (q (w 0x32c0e286448f5b 0x2cac2fe8627057a 0x138c39f4b2b84e2 0x9c407982bd038e) (w 0x1d2c1618b2b0e76 0x32c3224b2b965e 0x5bc38140cb8176 0x2cac37180bf1673)) (q (w 0x83c10d89b69677 0x68401281f5063a 0x20340e28b3b0c8a 0x1d140be82bd131e) (w 0x7c20bec2c304e2 0xadc59681a1004a 0x2ce215bc09b0586 0xae4023864501a2))) (q (q (w 0x9c40be809b056e 0x5f659586e30586 0x5f42fe84ef0e75 0x25720becb2f0e96) (w 0x13d438f42b78396 0x2cbc3a5817d0bfb 0x1d161e5809282fb 0x2a7242dc85b07f1)) (q (w 0x2cae0d1895d8a1e 0x492596c56d0531 0x32c0904b2f81b6 0x32e06d8b2f00ba) (w 0x2432597c0e30551 0x5e43714b398352 0xb760ec82dc9677 0x246259ecac10551))))) (q (q (q (q (w 0x15cc3a54b3f8a52 0x60c0c088b29683 0xc5431c85b69687 0x2d1e2ef830a968b) (w 0x2d260c18181165d 0x2d2e2c084730b69 0x2cec5a6c2d31291 0x1b0a5a7cb470e6e)) (q (w 0x36c16788b902f6 0x15cc351863d0552 0x5f43938b4f0e96 0x33c2fe81830302) (w 0x1a8c31e8b490dc6 0x1c9c5a7874b0ae6 0x32c59e45fd82fa 0x1d2c0c18181059e))) (q (q (w 0x107c0be8727169e 0x2d02065c5fd0e6e 0x27b439f46c3969e 0x13ac24689ed8bae) (w 0x2d0c55c8753061a 0x1c7c36186a30c7a 0x1c9c5a7874b0196 0x32e2fe873702fa)) (q (w 0x32c3718ac11691 0x5f43938b4f0e96 0x159451f84d28197 0x6042e489530a46) (w 0x27b42eb8499030a 0x2cc406587330932 0xaa406d8ab9061a 0x2d0c3a981830302)))) (q (q (q (w 0x1a140be87270c7a 0x15cc37186a30d32 0x1d4a269cb4f0e96 0x1a8c31e8b43102e) (w 0x1c9c5a7874b0ae6 0x32c39984d302fa 0x5f60e18a208197 0x136c269c3af1235)) (q (w 0x1c8c4418b288b93 0x13cc39d45fd8196 0x13b439f8529155a 0x1a162e9830b0e6e) (w 0xd3423c839d06c5 0x1a24551863f0682 0x13b439d850d0e7e 0x1cac0fc805709e6))) (q (q (w 0x10a41c385070e86 0x16044c986930b3e 0x6140c186850ea6 0x1ac431586b70ca6) (w 0x15cc3a58b290bf6 0x32c39185fd0d36 0x15cc3a582cb0e3e 0x1c9a0c2c5fd0d36)) (q (w 0x60c0c08185165e 0x208a0c2c5fd0c6e 0x22ac3a98b410842 0x1b8c34d80cb0e46) (w 0x17f431b8727030a 0xb345a041f98302 0x1a6c0c286e303f2 0x17f453941858bfa)))))) (q (q (q (q (q (w 0x1d2c0c28b3483f3 0x2524371439d83f2 0x6140fc874b073a 0x7e62948a74830b) (w 0x15ea1cec2770571 0x12e40fc44298596 0x194e16585788bfb 0xa02342c5db0615)) (q (w 0x2d24361c6371106 0x32c391817f0306 0x1d0e1f38aa28e57 0x1cfc4a9cadf0a1e) (w 0x32c27984ed0e76 0x1cac39382cb0e3e 0x15e445085770dc6 0x1d3c2ec81850e9e))) (q (q (w 0x21c41404185830a 0x1d2c395c17f0dc7 0x60c0658723030a 0x1cee1d384b6830b) (w 0x2422395c1830e55 0x1ac42d0473f84ee 0xd6c59948718b02 0x2b3c06086451562)) (q (w 0x1c0c4c98441146a 0x17ec45e87270d62 0x1d4c59485811406 0x177c2e9874f0e6e) (w 0x5fc0c181810bb2 0x614399841307a6 0x1ccc46680cb0e46 0x2cec39b417f830a)))) (q (q (q (w 0x1c7c4698b1905aa 0x5fe0c2873302fe 0x1c8c0bf872b0e95 0xf142ac40cb8196) (w 0x10444ca417f8a2a 0x14376418187a6 0x60e1e98b08800b 0x1eca0c2c5cf167d)) (q (w 0x175c4d146458586 0x1c0e27c8a868ddb 0x1ab2313c2cf0c4d 0x33c4d346ad88a2) (w 0x189e13a86268e3f 0x2b2a391c3d71439 0x16b42d889e70aca 0x1c9e06a82ff08ce))) (q (q (w 0xfc2395c019144d 0x279c2d885651396 0x119c06a82ff10f2 0x1cde27a8a948e67) (w 0x2302142c1970509 0x175c579474b8ba2 0x1d4e1c885b08e9f 0x1ece31a881311b5)) (q (w 0x27d243cc0e3021d 0xbf42d848bd8fc6 0x3bc33c49098a2e 0x19dc23d49a381f2) (w 0x1ef43fe86778c82 0x269e1a783fa8f7b 0xaa24e5c0d71491 0x482137c0e504de))))) (q (q (q (q (w 0x172a4f3c0ef0176 0x3ac34b49ed8a6e 0x99c50149f581e2 0x1cee39d84b09407) (w 0x12ca50ec5cd1181 0x14a510c3c508be 0x229c2b94a278822 0x99c523832c914f)) (q (w 0x89c5754a3f862a 0x5940a5814d048a 0x1e84391424582ce 0x3fc4fb4a478186) (w 0x292600b800b090e 0x161e2c384770b69 0x21aa539cac30b6d 0x29d6065847708f2))) (q (q (w 0xf1e1e383c1001d 0x8e2543c56907e1 0x32c2f142398196 0x1e06580068bc7) (w 0x17aa2f4c0cb0bd1 0x32c2f745eb8196 0x188e06586228bdf 0x1882312c0cb0c49)) (q (w 0x32c2f346218196 0x7f606581fc8bcf 0x37a435c0cb10d5 0x32c18c40df8196) (w 0x32e06586328633 0x18ce37e84150f95 0x2ac620984210de1 0x176432946338c66)))) (q (q (q (w 0x17bc30c81bc9573 0x2b0640c82bc8c33 0x184a561c4b9135d 0x1a5a565c1990bde) (w 0x1f5c00c800f002a 0x11a422a8ae895d7 0xf6c080840888ab 0xe3e1c7875288d3)) (q (w 0x1d4e0f9802703d9 0x8ae115822902a1 0x137c474c18911d1 0x2ca607d89509613) (w 0x18fe31f86710891 0x10364fb835f0819 0xa0414180211595 0x11e41a683f68ce3))) (q (q (w 0x3a600380e89597 0x1372597c2c311c9 0x1972598c1c906b6 0x1eb2599c47108de) (w 0x38c1534b358586 0x10448d4b3b84ce 0x136c02584d8967b 0x2d062818501167f)) (q (w 0xaf258ac35b1629 0x26c0934b4381f6 0xae43cb4b49824a 0xae455582ba969f) (w 0x2d461a584de9557 0x24525a9c0e30f65 0x138448ac2c10696 0xaa42af8aba96ab)))))))) (q (q (q (q (q (q (q (w 0x130c18d84c096af 0x2d6607283f88637 0x2a225adc0f71235 0x2f40914a8987a6) (w 0xf2c2a84b5d81de 0x140402887d70bbe 0x1da25afc50309fe 0x98c5af87f709ea)) (q (w 0xff2101c2090406 0x12ca5afc47315ae 0x2d0448d4b6188b6 0x5ec13086d896c7) (w 0x130a5b2c7d70406 0x83410487e310be 0x26ba104c50309fe 0x244a106c5030a02))) (q (q (w 0x217e35186990c7a 0x271c55d49138ae6 0x204c351863d01c6 0x93419649af8d32) (w 0x172c3ff4b678c9a 0x1404282830d062a 0x15cc5b386a296d3 0x105c48d4b6796d2)) (q (w 0x2d0426c81e50af6 0x14045b387f709b6 0x2d94101850306ee 0x289e1e98a269683) (w 0x2d9622c83d3159d 0x2d04106c20d0f2d 0x12c26d4b418406 0x2d025b3c5030a02)))) (q (q (q (w 0xc544894b698932 0x2d042368b690ffe 0x140428184db036a 0x244c2bd87f69227) (w 0x140c28084db03ca 0x8345a083ff0406 0x80c1bb8b671236 0x140c28084d88407)) (q (w 0x3cc15f42038406 0x1e042718208841b 0x80c27187ec8413 0x9941338b4e9227) (w 0x130c0c781e70502 0x140c27f832d061a 0x1a8c2fd864d049a 0x244c3f141e78ae6))) (q (q (w 0x9c415c41e783ce 0x1fb40f382089227 0x2cec3cb41e78406 0x228432987c90df6) (w 0xcb43238635119a 0x22342e28781061a 0x174c12685010a0a 0x194a104c1e70fee)) (q (w 0x10743fb45058bbe 0x2044403488d83ce 0x1bea5a0c813105e 0x1f5c2108b4f82f2) (w 0x22360f387f7111a 0x1f5a41ec83d0659 0x2da60bc8b678bbe 0xf4c42c81790fad))))) (q (q (q (q (w 0x28fc06d80e30f92 0x1f263cb824d0f02 0x1f241688b690af9 0x8243ff888d0852) (w 0x15ea104c1e70fee 0x82437d87c985aa 0x79e0f387f7111a 0x80c104c4ed0fd9)) (q (w 0x18820f3c1e70ed2 0x77c26147ff8c22 0x79e0f3850309fe 0x1fb40f384e50fc5) (w 0x8243b441e78406 0x154c0f3c20303ce 0x167a101c4ff0a02 0x1cc42dd42098b02))) (q (q (w 0x38c18a8ad71042 0x1764101485988e6 0x6dc50188f6911b 0xb4c3cb87690f02) (w 0x1fb44a482cd05aa 0x80c281850100a2 0x80c5b3888d0ff6 0x2084268869e8f03)) (q (w 0x21642398ad716be 0x2d3a34fc0e3062a 0x80e1018b670f02 0xfac1f780c908d5) (w 0x836186820c8f03 0x20cc40e88210e61 0xc543cbc0e30e63 0x3d44b489f68ff7)))) (q (q (q (w 0x21660c98280903b 0x16d206fc0df0c41 0x1b6223ac4750a4a 0x14042aa83cb02ee) (w 0x12ba0f3c1e709fe 0x149622d84870822 0x1a220f3c1e70fad 0x2d3c0f346898bce)) (q (w 0x3f449d41e78df6 0x1fda36cc3d704f2 0x167a37dc20309ea 0x12448d47d78b0a) (w 0x6f40fe8614911b 0x24ee083897091ef 0x25c618b83110c45 0x1aaa5a7c02907e5))) (q (q (w 0x1645784b6781a6 0x2da60da82aa95e3 0x5325b1cb6309b1 0x39c2f54b6b8882) (w 0x1886187862096db 0x2dbe19681db0859 0x140c1bb850116c5 0x80c3fb84e90fda)) (q (w 0x7840f18b5c86ef 0x1f8c26084c313e6 0x2cc420a84db09de 0x1fb437d876906ee) (w 0x80c3fb81e709d2 0x78e28084ff0a06 0xfdc0f3c3a114a5 0x12343a7420388f2)))))) (q (q (q (q (q (w 0xe8626882aa86ef 0x13f42cf44ff94e6 0x654143450189f2 0x14dc19489188a07) (w 0x1da60e784dc8df7 0x3a20c8c191050d 0x14a44cb40e9800a 0x3a604b80e88fc7)) (q (w 0x1e123f6c55d0b39 0xac3d747f78f72 0x62c0c482b88f5f 0x1a4e13486929233) (w 0x12e45aec52909b5 0x2dc62ee877896c7 0x1e3a5b9c5630981 0x14dc3a54b758bba))) (q (q (w 0x270e07289c296ef 0x1dec3be88351545 0x83e0f1820e906b 0x17ca33fc1e30cfd) (w 0x78c46e45f383c6 0xbe60f182f891bb 0x211a47ac1e311e9 0x78c440484783c6)) (q (w 0xc960f183249103 0x268217bc1e305ed 0x78c3d249a183c6 0x3e0f1800e8f4b) (w 0x6200ac1e30029 0x78c3ba401983c6 0x285e0f18a168eeb 0x28aa511c1e31445)))) (q (q (q (w 0x78c5144a2b83c6 0x297e0f18a5e9453 0x2bb253bc1e314ed 0x78c1754aed83c6) (w 0x28de0f18a3685d7 0x284a4e6c1e31399 0x78c1e34a1383c6 0x9160f18244878f)) (q (w 0x2c22395c1e30e55 0x78c4744b0983c6 0x1d545b1874083c7 0x19ca474c1890e7a) (w 0x3c3524b7981d6 0x2df608182be96f7 0x19da311c3130c45 0x6434143198632))) (q (q (w 0x14b44b54677801e 0x2dfe0e5825912d7 0x1a3a5c0c0190ce5 0x2e0e0078019002a) (w 0x2dea54cc1a31531 0x250a5c2c019002a 0x61c14c4b87833e 0x36c0904b898316)) (q (w 0xd941b3847a9717 0x3c00c866086cb 0x11ee1948ada86cf 0x5aa56dc329041d) (w 0x216078808515ee 0xa0201ac0690069 0x545c04af78aba 0x84c1964b81801e))))) (q (q (q (q (w 0x16825c6c2810ce2 0x5dc3604af795ee 0x39c1a883fa8d83 0x15d61e58574971f) (w 0x1a0a4f6c32913d9 0x1a0a5c8c017001a 0x4bc096820f00ea 0x1d65c88151029a)) (q (w 0x2325c8c1a30875 0x5440a982f904aa 0x2325c9c0690296 0xbe44214b9580fe) (w 0x97410748438ba2 0xbe403a4b9784ae 0x4bc10740758e52 0xbe40a8814d00de))) (q (q (w 0x2cbe0d18b2e9733 0x2e6e191831d041d 0x6a5cecae30fe5 0x2e7e0078019002a) (w 0x1a52122c12d0489 0x2e8637080bf01a2 0x2baa5d1c5d70b85 0xa025d2c4930936)) (q (w 0x9742a94ba7832a 0x541b34ba98a52 0x19de00a867686cf 0x6f25d5c27110c5) (w 0x9bc4e18235846a 0x2df60e28b7c975b 0x1a5a122c0eb0489 0x9125d7c0fd0206)))) (q (q (q (w 0x72403a4245802e 0x150426f40758386 0x2ec610b82808393 0x17745d9c3bf0965) (w 0x2e6c46f820e976b 0x278e4f1832c976f 0x2ee60c588630e81 0x2dce541850f16e5)) (q (w 0x1d322c4c0db0b11 0x23b60c3872511da 0x1eda5ddc0f30be5 0x13725dec10301fa) (w 0x3f400d4bbf8b92 0x2f0e19182b89783 0xa8a5e2c0f30dd1 0x7ca5e3c29705ee))) (q (q (w 0xebc107825d167a 0xafc40c872d048e 0x2f2615e82770ad6 0x1b6a5e5c19f1219) (w 0x3c43db405580aa 0x14b426d4bcd81d6 0x2f4622786ce979f 0x26f610788d51379)) (q (w 0x1fba5e9c48b0d9d 0x122c5da4bd589ca 0x2f6624986ce97af 0x2a0a4edc05b13b5) (w 0x8f40b54bdb8bba 0x2604486820e97bb 0x7d411d82f7052a 0x3ac341429583e2))))))) (q (q (q (q (q (q (w 0x1740788124921b 0x26f647a89bc97bf 0x19ca5f0c05d0cf1 0xa725f1c06300ba) (w 0xa525f2c0c711ea 0xa9a14ac1a3111e 0x134087488f8c6e 0x2fa618b880e97cf)) (q (w 0xa74139819b041d 0x2fb647a8beb852e 0x1a924edc25b13b5 0x240d94bef81d6) (w 0x2fce26f87ee97e3 0xcfa5fac53b0b95 0xa5447f806300ba 0x1d2a14ac1a30c4e))) (q (q (w 0x117c5e8474b8a6a 0x11fc24486ce97a3 0x2f6624d8bd897ef 0x2fe610781e3179d) (w 0x2e125fdc5630b1e 0x2f225fec44d08ba 0x2e5c3a94bff838e 0x278e18b89e29803)) (q (w 0x13e070804f021d 0x137a5bcc0f116f1 0x5dc36d4c038a46 0x301e09687b6980b) (w 0x2e3632685fb1719 0x2432604c1c7177d 0x3ac33c490d81e2 0x16fc40c4c0b81e2)))) (q (q (q (w 0x16fe0e38863057e 0x14320ebc23b03ad 0xc8446f46898d12 0x30361df86ce91bf) (w 0x213a607c3af1679 0xb02418c9931062 0xf1425b4c118646 0x30560818c089827)) (q (w 0x2cca60bc1310295 0x6240f646178c2e 0xd2c6014c19830e 0x1ffe3ff81989807) (w 0x188a60dc91b09c1 0x11844214623861e 0x2f6c2b188fe9087 0x9dc5e7820e983b))) (q (q (w 0x307e5cd82c10ad6 0x16341df83c50e55 0x2f6c60e874716e6 0x30761658bfe8e8f) (w 0x1ca448680c51725 0x18f458d4c2180ca 0x5f417c8a169847 0x309621184b4942f)) (q (w 0x2682613c2f90b59 0x16ac22a85170936 0x162c52d82f90b5a 0x61c47f44558dca) (w 0x83c29c8ae88b57 0xeb41d284b29853 0x116022891a9857 0x14e41d983b70655))))) (q (q (q (q (w 0x17141d989b8876f 0x134c52545398b16 0xd2c0da88f28b8b 0x30be2fd8286985b) (w 0x83a480c901021d 0x11c26e40838106 0x1d8427887d09863 0x13c447f873c9867)) (q (w 0x30d60c3818d0e42 0x1bd261bc53709b5 0x13c43ab4c3989e2 0x99452e4c3b8ef6) (w 0x2ea628b8ba8987b 0x30de10781e3186d 0x276261fc5150ab1 0x83a620c5290a56))) (q (q (w 0x282c2d88c438a2e 0x31162d685630b1e 0x154a623c321041d 0x235a624c5170436) (w 0x40c48d48d784b2 0x72c5eb84df183e 0x8ec2a94c4b85f2 0x1cfe39f820e989b)) (q (w 0x1c4a121c2431899 0x8642614c4d82de 0x6d46014c4f8636 0x2b6e1908ada98a3) (w 0x314e27984ed0fbd 0x83a2fcc34f0bf1 0x31562b1858f1416 0xfd4625c52d1895)))) (q (q (q (w 0xc0437282f908c2 0xbe41808c4a98af 0x316627687d29897 0x1fba62dcb9b02d5) (w 0x1bec17c4c5d89da 0x14dc1754c5f8b5a 0x31865cd867e85d7 0x266a631c0f30249)) (q (w 0x2e6c39f4c65859a 0xd9a39fc5af0a3a 0x242e24c678926 0x31ae27987d098d3) (w 0x3042636c2e30605 0x117440f4c118396 0x108c2ed84b7184a 0x2416062890498df))) (q (q (w 0x99c18a883d0505 0x31ce02c87b698e3 0x2ca259ac2711669 0x10445b24b29882a) (w 0x2eae1618baa96cb 0x1e22486c0f31219 0x17740bf47898ba2 0x15d6032857482ff)) (q (w 0x20d22d5c18d0b55 0xb2c2df48358b32 0x2fb65c48bec8b7f 0x2faa14ac2cf0529) (w 0x2e242f94a3b9476 0x2076243881c8be7 0xeda042c0110109 0x2e245e343b78a6a)))))) (q (q (q (q (q (w 0x2eb60018bac9713 0x1d222ac5cf08a9 0x27a411c4075838e 0x2e4e0068b928473) (w 0x12fc56a800914cd 0x159c2d7856d07e2 0x35414e8467052e 0x10742be4ad585fe)) (q (w 0x1c9c3994bc78bb6 0x1cce20c881c8e4f 0x912042c3750109 0x3cc61042458172) (w 0x1cfe17c873e903b 0x26e64dc8b7715d9 0x1bd243cc05710f1 0x13b43b74b7789e6))) (q (q (w 0x288e1908a2297d7 0x25da610c4ed0f25 0x1bd263ac50f15b2 0x1bda63bc6f709ca) (w 0x163c6214c7989da 0x310e17c85ad0b62 0xb0263dc0691779 0x12045e94c7d8ace)) (q (w 0x31fe23d8c4297a7 0x2b8c5ff83af1119 0x13cc3b5488d9586 0x2e6c4c58bb69903) (w 0x1bec51181849317 0x1f92511c5cf0b16 0x4c40b34c8389ca 0x5d40bc86e0990b)))) (q (q (q (w 0x322627287d2990f 0x1d8a645c4ed0fe5 0x323e3b28c8d89ca 0x1c5a640cc810fc9) (w 0xca45fa4c9189ca 0x17c08f4bf58936 0xf061e084b29927 0x12ca5eecbdd0655)) (q (w 0x645bd4c9597a6 0x1dd6244847f0eea 0x2dee3b084eb0fa5 0x29aa61ccc390dcd) (w 0x31442dd4a6b89ea 0x204c239828b10be 0x1dba42fc699105e 0xc5442f4c9789ea))) (q (q (w 0x90e1218bce90bf 0x1d6264cc4f50ec1 0x2b4454e4c9b89ea 0x2ea41924ad18972) (w 0x30da5d4c5cf030a 0x10fa64ecb970a32 0x6344d84c9f8272 0x138c3f94ba99752)) (q (w 0x13a43ef44e38fd2 0xb0418685ba9943 0x137426f856b0a46 0xa2c1fc834b01b6) (w 0x328e2398813105e 0x1ea25ffc2c917fd 0x2a742e78b6303be 0xb2444647a98a1e))))) (q (q (q (q (w 0x143c2308a36911b 0x1f4a230c5dd0b56 0x13a43be4ca589d2 0x32a60818678994f) (w 0x2fb2655c4e90f25 0x13bc3e84cad818e 0xbdc4e4820e995f 0x32862778ca09393)) (q (w 0x6240c68b5d0ea9 0x32c627786f496bb 0x14b45288b3d1611 0x13bc39e4a51840e) (w 0x32ce2b185ac9613 0xae42b58277186d 0x2fba65ac1c7064a 0x31ac3b04bef81e2))) (q (q (w 0x32e66258c44996f 0x1c4c2338b7f1885 0x32e438c4b7f8da6 0x5bc5bf830b08b2) (w 0x1f6265dc3f502ee 0x5e465d85d90bba 0x1c84279873c997b 0x2ddc3734cbd997a)) (q (w 0x243a65eccbd197f 0x32f665e879905ae 0x32a49cc3d71271 0x32e2818287032e) (w 0x1f42281c0e107f1 0x1d82660c7e50d0a 0x317a661c76b0d0a 0x22fa62fc58b0b9a)))) (q (q (q (w 0x331665e895392a6 0x2b462878ad10ac1 0x33140bc87d908b2 0x118c1b34cc5997a) (w 0x254c37e4cc788a2 0x155a65eccbd198a 0xbc1f94cc58a5a 0x332e1a389231993)) (q (w 0x1e2e2c5878b1055 0x20ae0c581890579 0x299a666c4f51979 0x159c1f58afd0e7e) (w 0x73c15e8895084a 0x24f40a880d30d2a 0x7fc03784670602 0x5ec63086e10d7e))) (q (q (w 0x127c2b883f502ea 0x30f4141473f8dca 0x1a4069815105f2 0x1b8435f869508ce) (w 0x5d40bd810301fa 0x1ba437282df0e7e 0x15c42b986a30bf6 0x1cfe65e81790dd6)) (q (w 0x22562ee85cf0fb9 0x23261ec4f50ead 0x15ac2d7821f12f2 0x73c03e82bd0ace) (w 0x333e4158c60843f 0x334603480d302a1 0x544069821f0cc1 0x318449e830100de)))))))))) (q (q (q (q (q (w 0x23a10fc4590e42 0x52c0988153078e 0x43c03480d3009a 0x1c1c10f80db154a) (w 0x5dc0b784590d8e 0x183439f8ccd0ec2 0x15c416f85730d46 0x54e65e8c9b197a)) (q (w 0x122c10fc08102d5 0x24f61d38092878f 0x1bd2630c08102d6 0x1164143819315a2) (w 0x1bcc2b986a30bf6 0x1b9c3748cbd0e7e 0x2ee45e4415382a6 0x1cfe0e384cb0596))) (q (q (w 0x7b43a982250365 0x2ee611e820e8367 0x54c0bc8ab90fb1 0x32f60bc878e9793) (w 0x176c3294bc99792 0x1d3424f8cba8bb7 0x1e622edc5dd0bb6 0x54c5e485db0d0a)) (q (w 0x11442318b9e8bb7 0x1c4a65dc4671793 0x2dfa666c46702f2 0x5e45bfc1770e72) (w 0x5e43bc4cd382de 0x31f447584da99ab 0x145c2d785630afe 0x2e4c3694c7d983e)))) (q (q (q (w 0x43c0698177009a 0x1c4c63e80db175e 0x71c34c882f199a 0x1a8c30681790e72) (w 0x5bc0bc88950ae6 0xbe4130896a9727 0x5dc39c87130da6 0x71c0b78b9302f2)) (q (w 0x12e40d2892292d7 0x176c4b58cd29727 0x206448a496b82a6 0x16d4186852309be) (w 0x11cc651855b1022 0x2bb22dac82f1026 0x1cb248ac563031a 0x7bc48a84db181e))) (q (q (w 0x3044186832d049a 0x137a48ac1c70582 0xd2c0f784b30a92 0x20841fd804d08da) (w 0x24522a4c55f021e 0x9940c7854901b6 0x11641fa8283050e 0xcec3964549838e)) (q (w 0x6741ef4915867e 0x3f448a82b11736 0x17742a442b18206 0x193430686991026) (w 0x15262b986a30bf6 0x31140b78c4b0e11 0xfd422c87250bba 0x23ac62445498a92))))) (q (q (q (q (w 0x3312475cc1f0582 0x177462182610796 0x210c3c582ea981f 0x176a175c4590ba2) (w 0x15264b581530a92 0x26e2421c3890691 0x25ae2c585d1091a 0x17744dcc4610e8d)) (q (w 0x152465e84590f7e 0x1afa2a4c1530bb6 0x11b43708af502e6 0x204c141882118ae) (w 0x15cc35186990bf6 0x1bac37285dd188a 0x176e2a486e908b2 0xa0c132855d11d5))) (q (q (w 0x1a8c34c85fb105e 0x177462285730dca 0x54c37581c70dca 0x36c2a484590dd2) (w 0xc9413b82c091d7 0x2194175878b0606 0x36c47587010ba2 0x71c37284590bb6)) (q (w 0xbae2a481530dd6 0xa0a2edc1c70b69 0x2ea438048eb84d2 0x15cc34c86eb0bb6) (w 0x176c34c4af58de6 0xbac57a4c118ae6 0xae2175c54902a6 0x148c18684e10ad6)))) (w 0xff442d88110696 0x1386409882f07f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(2,548888),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(17,62871669684270893469147278),(24,7969880750134456926341),(26,59243416400319521383055493),(33,113260906021007),(34,117661570228367),(39,1261055726097432583),(40,1121527164602957921),(41,1139534415280095428),(42,1116971880478351369),(58,626467483461813756522782687286),(65,837764099563708551),(66,999912927199961223),(69,120411020517526),(76,136903694672025),(80,999919528296767638),(82,9187550532427432124542),(83,17114800353),(101,762603104460553606615871422470),(110,1396149973036507155),(111,2150098843603716468584700197396484),(116,1992356458997481521156),(136,7674552683927042113669),(139,1135011022027194523),(141,1157556511243518116),(154,999901933895573646),(157,981889732597473426),(169,626467481986069718775355588628),(170,999917878962176135),(171,8006774238283755307172),(175,7674705805214861066376),(190,127006881996969),(191,139103322087600),(192,139103322169492),(193,136904097587350),(194,140204712976574),(200,1387137825308483604),(204,10773348923201055662084),(211,828761848849604741),(214,810742502202318980),(215,1026918033095172228),(216,1026919682362613892),(217,71637267356225689452093606),(220,1396172513025081391),(222,10847144907794660253702),(228,1067480119307190438),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981732978822),(241,1040433780048076967),(243,14093884498192559104071),(252,140204444541154),(254,1769972931565568044),(257,115465033918169381509677135),(260,208915733127276),(262,828762947891437631),(263,102266259734690),(271,999912929481638033),(277,1067474069576982676),(280,14094708658021262041135),(282,10847144917140509089798),(284,115457101795687044351639596),(288,5172633490890096238072543470485671),(289,1153051262482923695),(290,999920074092650643),(296,9150274186628532469809),(311,1396163716931960851),(318,837769598330101906),(322,11363649242107861958661),(325,12618144956902162448454),(330,1139536611954204825),(337,76169374120719644240347284),(342,3449161),(343,140754199961781),(344,69822513563232643302219912),(346,169328482099236),(347,1071983720276615343),(366,1116994424628510761),(368,15975429841075831193626),(373,626467481985997644138887430164),(375,999914030134444182),(376,124258908332187),(379,1139514621721690274),(380,1139514621251829917),(387,138551150149788),(389,17181909217),(396,17614218290707897049534109230584750124),(397,8707894651362471149736),(402,1148522920622260386),(405,9371945888628964769934),(407,80273342496835),(408,991299),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(420,125358017388676),(427,11437553330685045284889),(430,623988277693590468266221011084),(431,126457663250566),(432,126458200121478),(434,1576329145255452749),(435,981897982156013608),(437,15053020595190753755202),(439,923326993851793540),(441,932334193106534532),(443,140202833838225),(444,986377388634980484),(445,119860593524899),(449,828762948898160788),(450,139102919516317),(454,118761350340756),(455,1153060606586691772),(457,8412706204990915911837),(462,855786745887121574),(464,93695846661227923003334678),(469,999919528296767623),(475,1076487318427582614),(478,1139536614974398628),(480,9445746397716005118097),(483,1013423728363749521),(495,8523224525001905701000),(513,140203706269883),(514,14966907031),(518,549710667369995814319500083332),(532,136903694672041),(534,1396149973036736550),(538,8191327264457945718919),(541,127008962543780),(542,8449626707038980866180),(554,1148557003737727000),(560,9335092958720137961629),(564,999917878961954963),(570,14093884496543895789647),(573,140754602934447),(590,9371954918370892693659),(617,131406002446470),(618,1540298698834763846),(624,8377207150223629689048501349703702),(625,1144040764491153529),(639,7748648029807154386458399899836438),(640,25502392427),(641,12617996332616565071879),(642,136904298651817),(646,1639370194458083372),(652,9445804942310728138925),(656,1135037413527748780),(658,123709488234653),(659,1648378493358686254),(668,1153061709319626942),(670,1144045712428351662),(676,626467481985997625444974927892),(677,8523224517304988532871),(688,1139536614907412668),(698,1013402835159752844),(707,1720444884026613847),(708,1148518522240155671),(715,1144052860663316666),(725,16980418723),(730,124830114095222515898785879),(734,136903694655641),(735,77682892871240829436764310),(737,1153061709118496990),(738,72241841135667322746634374),(740,8523413693230698774662),(746,999917878962151559),(749,124830114095224165166227543),(753,1751936540138848260),(754,2810165),(755,1751958533056086060),(756,1842008532686258180),(757,1787965337157812228),(758,125356405588009),(759,1823994134176776196),(760,7748447747163028619411),(761,828762948898046100),(762,1878069770264682516),(763,1126024165750956215),(764,4685936918815998140457),(765,3547445),(766,140204444541157),(769,3318037),(770,84122639171612),(773,3514649),(774,3547417),(775,3219739),(776,3252517),(779,89162190343223924555874370),(780,252559716987521837668862312452),(781,3350823),(782,15237560078127449128986),(783,15385134030717125541914),(784,14610298722576773791788),(785,1819512527802261548),(786,1842030525603495980),(787,1031423831812808851),(790,936843839980814476),(791,169882936098908),(793,119305065381912),(794,3383607),(796,3137847),(798,3547447),(799,262472305979671133941301526556),(800,14499618272979467206722),(801,14794766178158820032578),(802,824258248953725061),(806,3547457),(807,3318109),(809,140754199961769),(810,3514711),(811,77380661308244735987212496),(812,14942340130748496445506),(813,3318111),(814,14610298737421724516418),(815,80273342496875),(816,756685010740740136),(817,1026900988382969956),(818,936841641494454414),(820,1121500773102272665),(821,1544804499565822014),(823,846777897163399315),(824,6247229765881803170348101124898822),(825,1134987379439861884),(827,981897982156128310),(828,1143994578694602878),(829,963850593599782998),(831,8523251547150365327510),(832,2891897),(833,819735405523927094),(834,16980582625),(836,32947139744644019507281964),(839,1035908187637710950),(840,1837529677708247086),(841,15237560097920202006581),(842,684627416702812184),(843,1008886589873487968),(846,3121529),(847,38387896242242555199545369),(850,810728206269186100),(851,657604719426961424),(853,1031445275443626117),(854,140754468692184),(857,3137845),(858,940927525594581006408802017330),(864,85771570872345),(865,170977615298596),(866,68915560935102388437680265),(870,120960708944025),(871,1117012568181407864),(872,140754199961753),(876,12282208403),(881,66524010659876),(886,1148541614803321039),(887,7268841412844082880644),(893,1153061709319823535),(897,15053034108739421585474),(902,828762947891413139),(903,9150409303414520447096),(911,66498889887485050399801476),(913,125358822563987),(915,140754468380829),(917,981897982156251301),(918,1040455772025577641),(920,38388006882169101574660118),(921,8523409190179820552345),(923,15436415097),(925,1153045214430691535),(927,9187518997881305768086),(929,1062976521022185689),(930,1013406682913554568),(931,633901773121827542677144805532),(932,76170776073269245562290324),(933,9408979015306290381007),(935,1148541614937571473),(937,828759099802173573),(942,1153052361860325581),(948,1040455772025577607),(954,9408852910117267865652),(960,623989487689483386902231416985),(964,140204712927439),(965,1153061709319733421),(971,38388006882169101574660121),(976,8449437547607555735699),(978,77075810226508334890238102),(979,140204713017569),(980,1148557008704413865),(982,828761849185247365),(983,98967322140813),(984,1031448574045749397),(985,15237433991081509568534),(987,1116972980930379896),(988,140204712960220),(989,139653278580857),(990,76771438557433324471173196),(991,125356540370998),(996,136903694557337),(1003,208915598770235),(1009,140203236565190),(1014,1711436585126035507),(1019,9408870922864898834484),(1020,25503432811),(1021,4686035996358532849689),(1023,262473513614020486333089488900),(1027,1540287703718486098),(1028,208923115102330),(1029,138549740404837),(1030,855785096552554646),(1031,1720444885033271358),(1032,1720444882952806462),(1033,3383639),(1034,3416445),(1035,17114521753),(1036,130857387319462),(1037,9445746397716005191887),(1038,626464157034187869881665462326),(1039,1013432525396541492),(1040,1540282755446104086),(1041,17114800344),(1042,138003475005588),(1043,9445872506202152960148),(1044,1396149973036736534),(1045,101167352012950),(1046,1040457422433755271),(1047,3383679),(1048,4686035998008136097847),(1049,1720444885033271351),(1050,9334935305786890158132),(1051,136903694655657),(1052,3137657),(1053,572025880273731639),(1054,20737146928),(1055,274854729019115366590001463342),(1056,977373488384573480),(1057,125358352932996),(1058,833250051756556328),(1059,9445881510652762488994),(1060,140204713124056),(1061,170977615298580),(1062,1148519072331514006),(1063,14093884498192760496183),(1064,139103590695108),(1065,3448953),(1066,1153045214564909263),(1067,3514721),(1068,1387164214124494889),(1069,115465033918161135642271766),(1070,792725353370058887),(1071,113949781466451338358046775),(1072,1720444884831944759),(1073,8523224525002509721750),(1074,1148557008301686972),(1075,1387138925356941332),(1076,1153060608197492924),(1077,262470492037476332793191841836),(1078,1711437685778645084),(1079,103366442524819),(1080,237503035449436),(1081,544965795038658580),(1082,828761849185206425),(1083,3449175),(1084,10330568524684251570196),(1085,1139529467074683028),(1086,8449437548707872874653),(1087,833250047327371304),(1088,105015844151461),(1089,3416373),(1090,833250050884157480),(1091,1153060606586618013),(1092,1071983718196240553),(1093,1135011021691650204),(1094,69823915655401530727874713),(1095,1873531533537984534),(1096,1013428677844189334),(1097,1153060608801546448),(1098,141304223744096),(1099,77380587521269540660576461),(1100,1153061707440652496),(1101,4686035995256873697318),(1102,9224371956933029240979),(1103,115465033918152339079282710),(1104,17181909145),(1105,101166009729078),(1106,9371635123209427206198),(1107,68727665008732),(1108,1711437685778554909),(1109,1396185707164639270),(1110,126457663250599),(1111,1121498015665127448),(1112,85772108308504),(1113,1396185707164614694),(1114,1031448573240713380),(1115,76775054650753708889129102),(1116,6789163011584847675537),(1117,1017933926403367090),(1118,1026940575633997924),(1119,16980582616),(1120,1153061709319880926),(1121,125909249663140),(1122,923334691171475592),(1123,140753461969069),(1124,118761685811348),(1125,115461875015701),(1126,17181909207),(1127,140753461944496),(1128,833265998501306502),(1129,16711868600),(1130,1148555905367113890),(1131,114360954527880),(1132,16711950520),(1133,103374594981762691779313686),(1134,9445868003702573760684),(1135,1148539963320803478),(1136,1017933926738911410),(1137,1396146124611698710),(1138,846777897297813668),(1139,1017928977325973682),(1140,89618654216292),(1141,169328750534676),(1142,824248351939559476),(1143,1126024165750956179),(1144,1148542163887808659),(1145,127008962560166),(1146,851279847053607069),(1147,262474118076930293647676858374),(1148,141303955308668),(1149,9224371956933029675165),(1150,1148538865957093533),(1151,139103590695076),(1152,1391626030229389320),(1153,828761849185280148),(1154,8117414155484079988869),(1155,1121499673590669476),(1156,1153060607593193645),(1157,1121500773102297238),(1158,84122774044726),(1159,16980582584),(1160,1720444882952634419),(1161,855785096552554662),(1162,69822218352273219801628804),(1163,1148555359906676919),(1164,104465954168995),(1165,117661570228358),(1166,1153058407630561414),(1167,118761349873757),(1168,118761349423125),(1169,125909249327237),(1170,1540278906014556182),(1171,8781681617762845589669),(1172,990895282651824275),(1173,117661570228391),(1174,7674638263315883761806),(1175,120960373522453),(1176,125358687567913),(1177,9371909852130196578344),(1178,139653278580777),(1179,137454121574547),(1180,801727055402270867),(1181,123709958054071),(1182,8228180198764080906376),(1183,8117414164280441471121),(1184,810733701343641625),(1185,125909249400996),(1186,136903627563161),(1187,8302007728900404797638),(1188,16711614617),(1189,16711606425),(1190,1013430327178879174),(1191,139104932782233),(1192,122060287959190),(1193,9335174024613210783912),(1194,990912327162503316),(1195,1139547610896007344),(1196,16711491737),(1197,896317493198864519),(1198,139103724937380),(1199,7969822201691711414405),(1200,1153045214162247888),(1201,1153045214162247887),(1202,9445746394416664912029),(1203,1040455769877504071),(1204,972878684850667653),(1205,9408979015306290364578),(1206,8523251547150365376687),(1207,127008962355364),(1208,1819524075560099884),(1209,846777897163235461),(1210,125355601207437),(1211,1153060609606852796),(1212,127008760733831),(1213,999903582626168967),(1214,972892981387763865),(1215,1153061708313157822),(1216,1022420481855627428),(1217,1022418282630906004),(1218,118210654806169),(1219,6789226075723526119559),(1220,8523224525002509566087),(1221,67102135271651103778979985),(1222,8449437547608159715461),(1223,828762948898250902),(1224,1013406682913538184),(1225,208915733127260),(1226,1139534415280095380),(1227,130857387729094),(1228,972892978166177925),(1229,972878686863958164),(1230,1720444885033402430),(1231,77380587570812985120686244),(1232,9445881505701738938530),(1233,9371914347487110922366),(1234,950367834143244420),(1235,1540287703248683030),(1236,125356406153268),(1237,138553766936697),(1238,55314555042511816999641128),(1239,13909236883231651323929),(1240,1148544913740587177),(1241,1148544913941913769),(1242,1153060608666992797),(1243,846777897163571333),(1244,633901773195632536121956008105),(1245,972895730905170070),(1246,9408654724793481052317),(1247,968371786755506323),(1248,118209647976595),(1249,1396163717401862163),(1250,77078171589914098054824056),(1251,1396161518378606614),(1252,77380587498728999716487330),(1253,896315842521899142),(1254,9408654726442077364369),(1255,990910679371653277),(1256,1139529467074879645),(1257,990910679371653253),(1258,1117015317564457080),(1259,140204713033950),(1260,1144034165945630846),(1261,779215654804922503),(1262,208915598639163),(1263,9150580475938179620984),(1264,1117010915222388856),(1265,1720550988039798831),(1266,1153061707843240112),(1267,7969961814929628668051),(1268,210015244607582),(1269,210015244501051),(1270,1148555359436914863),(1271,120960709066900),(1272,1711436586065633325),(1273,108312969494662),(1274,1008890439305035872),(1275,69823657410009289765077124),(1276,1148555359436914878),(1277,9297974246605583335548),(1278,140203236311206),(1279,1720480069539807326),(1280,968378385771675814),(1281,4686035998005652791334),(1282,113811265822860),(1283,127008023109777),(1284,269902968788186869195566759980),(1285,127008761110703),(1286,981902380337037398),(1287,1148548762098712766),(1288,136354743648297),(1289,76473265944715673285705885),(1290,1720506457818873950),(1291,633901773195591988878479999133),(1292,1720480069539577939),(1293,1026939476390346884),(1294,1148557009912447198),(1295,113809185407112),(1296,1153045214564819101),(1297,1148557008704020642),(1298,125356539822121),(1299,139103322169540),(1300,1026940575633998021),(1301,8412697201091672653972),(1302,17114800343),(1303,1148554809681100897),(1304,9445881514501657575622),(1305,127008023109798),(1306,136903963369620),(1307,633901773380108981306104496285),(1308,9408965499558397796542),(1309,6936804533563708219540),(1310,1130504673687797908),(1311,571987392802979862),(1312,99515802632220),(1313,564557484106178380711255556244),(1314,936844939492442252),(1315,972878686729871507),(1316,1040455223477985427),(1317,8523413684433464918150),(1318,972892981387763859),(1319,1144052860663341242),(1320,69823362217051072580911273),(1321,1720444885033402462),(1322,8117490733720443977873),(1323,140754603188429),(1324,114360954527884),(1325,140754603163823),(1326,1040432681274720431),(1327,6789217068525882196125),(1328,792713258406576263),(1329,68916557090809215412502669),(1330,1711436584656273485),(1331,130307430326404),(1332,1477290084553752584),(1333,15302197369),(1334,936845489248256133),(1335,125354795540508),(1336,1148538315999994054),(1337,115457101791187840623108118),(1338,2576128491667288936085707345477676),(1339,557138307421240675575851663511),(1340,1153051260871901359),(1341,71637304344289428509073540),(1342,756688860172288040),(1343,1139548160517742812),(1344,1139534415279980692),(1345,1153060609606852828),(1346,117661771554950),(1347,124809335308436),(1348,15101255833),(1349,1540298698834763798),(1350,210565000568924),(1351,4686035998008270110749),(1352,8486475169637499846790),(1353,6198795142532256833576),(1354,126455112474664),(1355,972878684850651271),(1356,8449491592453157101716),(1357,125909249466541),(1358,129757876101284),(1359,17114800312),(1360,6789108968389319204997),(1361,129757876101316),(1362,824251100920053800),(1363,118761685827734),(1364,1040457421293019271),(1365,69520245219352135872135336),(1366,1121527164602982497),(1367,123709823836308),(1368,136903760986136),(1369,6973648462321869226120),(1370,572024231006421054),(1371,572025880273862718),(1372,139104932520105),(1373,12617964804669589348377),(1374,1153061707440578750),(1375,9408852908469007302810),(1376,8781690611767021191318),(1377,1071983720276615337),(1378,544969643463712790),(1379,1126026915805282482),(1380,169328482099220),(1381,1540300897388216399),(1382,120960775782547),(1383,120960776290437),(1384,76473081517835373604405416),(1385,8707894651363075195048),(1386,139100570427549),(1387,12655038445049581330454),(1388,8707894651363075236021),(1389,140200551743650),(1390,3375225),(1391,9335174023513095176360),(1392,1013430876531761305),(1393,1040457421293019305),(1394,1153052360249286825),(1395,136904097587335),(1396,981897982155882520),(1397,1008926177124515936),(1398,77380587633858430155210914),(1399,175930383720496),(1400,972861642084851847),(1401,1153045214564941969),(1403,14020912673430140526628),(1404,6789217068525815013509),(1405,140754602811582),(1406,1139548160517439645),(1407,140202833805520),(1408,1013428677173084308),(1409,140754199945369),(1410,972895731106570390),(1411,15385147558008279416877),(1412,15302156409),(1413,136903627448473),(1414,16980582615),(1415,136904298659993),(1416,1396185707164614678),(1417,1720444884832075831),(1418,1040453574143393927),(1419,16711950552),(1420,16711950551),(1421,1396185707164639254),(1422,13909236889828251287559),(1423,1153061709051388094),(1424,1153061709051387967),(1425,1139529467074683033),(1426,139102650605721),(1427,115465033918153988346667030),(1428,122060220588185),(1429,1139537714687156393),(1430,950360688592978068),(1431,1031427681043259561),(1432,1040455773166313607),(1433,119687567288493311217205314),(1434,100617462030469),(1435,7969961829224420925593),(1436,1139536614974202029),(1437,11437373172956055117849),(1438,117661570228361),(1439,130857387704455),(1440,15237582618667923464254),(1441,7932928714643804045465),(1442,1400689311288770615),(1443,2040033),(1444,972878684850643080),(1445,14093884498193632993367),(1446,16711590041),(1447,990910675210543237),(1448,130857387212871),(1449,15237433991081509568537),(1450,56829324605287432133439569433671221335),(1451,846844681832268992830538719254),(1452,12617996332616565317651),(1453,7896134314484615553175),(1454,15503483006),(1455,4685909891719534927894),(1456,1153045214564843677),(1457,140203236565158),(1458,139103322169477),(1459,1031445275443699845),(1460,1396207697866973206),(1461,846763051944411229),(1462,119989097627488584571437060),(1463,96725502829749450922336293),(1464,1157564204535513140),(1465,1153060608197492932),(1466,1157564204669730870),(1467,125354526449688),(1468,1134991228871409788),(1469,1035951070872805472),(1470,855785096552456327),(1471,633901773195609995025752227865),(1472,1135026966690889852),(1473,1035947774888738918),(1474,981897982156111924),(1475,125909249401001),(1476,57732997103667068974366868),(1477,972878684850651159),(1478,8782530966338594028248931724574726),(1479,1540278906819895303),(1480,1040457421158785193),(1481,127008962322565),(1482,792729751416569992),(1483,102266461036706),(1484,76472675441733133644497041),(1485,105015642783906),(1486,76775239046128054444212326),(1487,981897982155915292),(1488,6678405983748827086872),(1489,1148555359436939486),(1490,1148541065248735328),(1491,1387164214124494893),(1492,1148557008704037033),(1493,1040432131384615062),(1494,93702598165064096694992915),(1495,1008906931979452512),(1496,1387168612171005997),(1497,1153045214564942031),(1498,1139534415682830543),(1499,67102135280663800927461526),(1500,860289795288826018),(1501,6789226077373598998676),(1502,1116993323036344440),(1503,1040455773099180166),(1504,6752210975541687255068),(1505,828762948696924326),(1506,824257697989165080),(1507,139104932864184),(1508,1139532215585308700),(1509,1139536614974136489),(1510,1116976830361927800),(1511,127008761045158),(1512,9150598491985956544632),(1513,1117016417612955768),(1514,136354877866085),(1515,139103322210511),(1516,1148554259388268664),(1517,1139548160047980764),(1518,9371945888629166096526),(1519,972878685924434055),(1520,76773025234156882953797758),(1521,9297920205609078169724),(1522,55617266207344130883035289),(1523,1261083213888143380),(1524,1720444885033271343),(1525,139649252048999),(1526,6789217066326523355284),(1527,810732055700734004),(1528,1026919682631049351),(1529,9150657026134043983974),(1530,140204511453359),(1531,9408956494009484279928),(1532,8523413677835724071074),(1533,9335183031808640229538),(1534,9335065932723052249140),(1535,69823362113460033941610646),(1536,6863017550671263318149),(1537,127004733988935),(1538,136349106503705),(1539,9150292210922579591288),(1540,8523413693229625057414),(1541,1143998428126150782),(1542,9150598490336890814584),(1543,626467483646510881940721344657),(1544,69822218352253976670117975),(1545,1153045214430691533),(1546,8523413693229625057431),(1547,990912325082054796),(1548,101166882300067),(1549,71939609680763667063554182),(1550,75264155630643656852258966),(1551,8523220015354763034774),(1552,126456051449897),(1553,1950128461331210262),(1554,9445854485756463677593),(1555,77380587633858429014261917),(1556,4848067889464883355353859535077400),(1557,1153045214430617799),(1558,127008961519655),(1559,238047824478228),(1560,1040455772025315463),(1561,1026943871618064480),(1562,139099496538233),(1563,77077544414110445611589794),(1564,1026913084218744856),(1565,1026919682362253364),(1566,98967321780276),(1567,1153060606788083888),(1568,1076487319165960318),(1569,9445872497402972487837),(1570,77380587548290037033918626),(1571,1148522920018280610),(1572,1153060608801218733),(1573,5132021626032217347535217639047325),(1574,123155772080153),(1575,8707894651362471190696),(1576,127001042673703),(1577,15436906537),(1578,9335183031809378451618),(1580,126458870366249),(1581,8191178622027722571918),(1582,136354877866025),(1583,77078356174457222494175389),(1584,7637807827212045525128),(1585,972878686863958152),(1586,1121515066753228948),(1587,9408843893572164190248),(1588,72241841135667322746634373),(1589,125359358738473),(1590,860291444757594268),(1591,76473745582598280105369652),(1592,571987392802979860),(1593,74959046177398833338679416),(1594,77380587633863380306436277),(1595,126459139260440),(1596,126454038077464),(1597,74960153031586150884679800),(1598,63475768820354252810498559107904225407),(1599,77380661434346625333215389),(1600,136354744041592),(1601,136354743648359),(1602,999919526551462038),(1603,10470228065),(1604,126458870407264),(1605,139653412798505),(1606,125355600699432),(1607,126459139391528),(1608,126454307004444),(1609,7969682573058819367045),(1610,77380403053827703516528760),(1611,139649252049017),(1612,123156577591392),(1613,100066833408054),(1614,42540468468895521613713903614246068386),(1615,9224371956933029675195),(1616,15436906617),(1618,126458870571104),(1619,126455917781044),(1620,9371770231199187894398),(1621,126456051998774),(1622,6789217066326523355289),(1623,125359358943328),(1624,125354527105048),(1625,1153060608063275196),(1626,77077544224957611994587298),(1627,125359359328352),(1628,5192923326018474139437177471516829),(1629,139103053660188),(1630,123157516566553),(1631,125355601100824),(1632,1139536058104184928),(1633,1139503072755318824),(1634,1153048512159940783),(1635,1139532215585407016),(1636,990910678431998085),(1637,1031448574247501957),(1638,1139533865858334745),(1639,1040432681274671254),(1640,990895282651799685),(1642,123157382332441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2730338,get4 s2730338 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2730338 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bac1758ab90df9 0x1a8a0a9c1530a92 0xbae07185731846 0x15cc2918b51135d) (w 0x1526071882f14e6 0x5dc3848c0f0d91 0x152257ac72502de 0x1526071863516d2)) (q (w 0x5e43bc845915e9 0x17ec5644af585d6 0x2da62b986a316a3 0x1de4607c45912d5) (w 0x2da43c3872502f2 0x152456e4af595ea 0x2bd657a81529847 0x18345b488790ead))) (q (q (w 0x54c57a85730d46 0x24a6060892890f3 0x38c133884b1635 0x216e601885a95eb) (w 0x200a57acaf502a5 0x1164342874d12d6 0x1f742338c5e92d7 0x5e438987d90e72)) (q (w 0x21e457a896b02de 0x1e0c3428cd492d7 0x217a43cc87912d6 0x2da437e485f9022) (w 0x25ae43c86e902a6 0x11cc34c882f10bd 0xaa401c83fc90bf 0x1794145403981ce)))) (q (q (q (w 0x137c30c834b050a 0x270c07381b5046e 0x42658b1b1156 0x148c18a8267053e) (w 0x148c55686f51096 0x11cc13388110b76 0x1af2142c1d9062a 0xa1614285e596a2)) (q (w 0xa7c14282d70af1 0x1ba44b586850de6 0x25ac2ec815310f2 0xa162338c2682a7) (w 0x162c37286fb1162 0x1bcc0a987010b9a 0x54e43c896b0d0a 0x71c0e18c430e15))) (q (q (w 0x2cf426f48798312 0x2ed42a7854103de 0x2e5c0bf454f8966 0x14ac48d8a290026) (w 0x163426d84dd07e2 0x11642b185650b1e 0x153c5f8891a82ff 0x72625981c9176a)) (q (w 0x5fc2d685a90452 0x2c405583f510f2 0x153e25d845908da 0x1e4439e8cb90e29) (w 0x2c41fa89b912d7 0x54c2a7845902a6 0x155c0818a848a9f 0xc0412b852d183e))))) (q (q (q (q (w 0x71c6228a171886 0x1ce438989b988ce 0xfd42a78a858f1e 0x2d522a7c1530162) (w 0x158c2b3857f142a 0x15fc409882f13fe 0x36c42d83fc93ff 0x27fc2d48517183e)) (q (w 0x15cc34c8813105e 0x145e38587190e0a 0x12041bd89b90ced 0x16b41808bd70392) (w 0x11640bf85a90a2a 0x21e428b846107ea 0x54c05880ab08b2 0x54c05883f5150a))) (q (q (w 0x13d438c417f8a9e 0x28a41f841c98e0e 0x1d6228bc5650b1a 0x25ac27887211896) (w 0x28845eb85170b5a 0x145e22c8ad108b2 0x72c296881914b9 0x145c3cc874d1886)) (q (w 0x2ac1fa846d0392 0x116416f81530162 0x72c06d84e08a9f 0x1c843ac82f9199e) (w 0x6419c45a98602 0xd1c1a1837b002a 0xd9c2d4888690b7 0x6419e83f08b53)))) (q (q (q (w 0xdec00a800f1452 0x120427a85a8910f 0x2ac1fa85170916 0x15cc34c81530162) (w 0x16a60e58c428a2f 0x2f5c2b581031835 0x72c0ff8a5d199e 0x1d34621896b8a5a)) (q (w 0x11641fa85170f32 0x2c416f854f0392 0x2dfc3c741c982a6 0x54c058817f0392) (w 0x6ce12b81b282ff 0x28dc62188790a1e 0x1ca438582db08ce 0x1d344dc87188393))) (q (q (w 0x7242ed86990ae6 0x5fc0a980b107ea 0x145e27a87068393 0x326c2da81890b51) (w 0x15cc34c851708ce 0x15b421283ec8a2f 0x1c642338c4314ba 0xb7c28b87990e9a)) (q (w 0x2c405583f50392 0x5fe0bf849f02a6 0x302417c810318f9 0x109443d8569179e) (w 0x1ce41fa81c708ce 0x1d8427a87d88393 0x15cc34c882f0392 0x17745ba87d90e26)))))) (q (q (q (q (q (w 0x5fc0a980b10156 0x5bc384417f82f2 0xb7c4b541c982fe 0x72417ccc431372) (w 0x1dc439283f508b2 0x7260bf8cd502fe 0x7245b88c111879 0x5fe0bf87830ee2)) (q (w 0x119c2c683d511f5 0x28dc0e181b28393 0x6ce2ee84611886 0x1f92230c0e3164d) (w 0x6cc3b58ad110b2 0x195435e84610fb2 0x18dc31d863d1106 0x1d3438c84671636))) (q (q (w 0x38c13380b105d6 0x1e0c18a8c2285d7 0xa7c0a982db05d6 0x2448e417f82fe) (w 0x255c54383a50692 0x95c5e785150a1e 0x28dc50b852d05d7 0x21e4394870b1886)) (q (w 0x1a1466685d90ca6 0x5fc0a980b10156 0x254c2798cc08a2f 0x145c0bf85711986) (w 0xccc19a828a8a2f 0x145e0bc85168667 0x2c6c56b8639113d 0xbaa2a7c473062a)))) (q (q (q (w 0x14b451b8a170386 0xbae2ec84671886 0x1c4c39c85a985ae 0x153c45f841d121e) (w 0x54c058817f0156 0x145e28b80e3053e 0xbac3ab89530bd9 0x5fc0a980ab0e4a)) (q (w 0x1a143bc89410a2e 0x216a0bfc51702fe 0x1bec14242eb87aa 0x11fc5cf45178b16) (w 0x1e9c2e187890a2a 0x225438e87130b16 0xbe623382f88c73 0xbe416d81b3192d))) (q (q (w 0x119c401875507ea 0x54c0588639112a 0x11fc44341b382fe 0x170c3c487b90a2a) (w 0x2ac0d9858b0f4e 0x2c431c8467112a 0x1f720d9c17f02a6 0x18e40d987390a2e)) (q (w 0x5fc44a81530162 0x1fc194824a8367 0x2e6429b81c304aa 0x6ce0bc81b28a6f) (w 0x2a1c019802907bd 0x3f460a81030cf2 0x24d21efc2cb0e7e 0xfd41ef876f12a6))))) (q (q (q (q (w 0x6cc058871d08ce 0xf7e0bf81530156 0xf7c2d4c5a9121d 0x2c40bf87550e3a) (w 0xf7e0a980ab0366 0x14d431cc49b1439 0x2bb428b8bc890f3 0x1bec43c818516ba)) (q (w 0xf7c2e6858b0162 0x6ce0d9815302fe 0x126c1efc4631709 0x170c52d8aed0926) (w 0x162c39285cf030a 0x5fe0d9817f0f0e 0xc0a1efc45107bd 0xa4047430385ce))) (q (q (w 0x21e61a486fb805a 0x21ee23b83cf07f1 0x13d437a87470dcd 0x1b941fa82f909de) (w 0x17740bf86fd08b2 0x8c40ed81bc85f3 0x1c30a832d0502 0x20bc2fd864d000a)) (q (w 0x22ac18a82670d32 0x1e2b986a30c7a 0x1e00380210501 0x99c58d80e701ca) (w 0x54c26582f90dd6 0x15cc35185fb0c7a 0x1c040bf86e90dfa 0x2da118c17f0de6)))) (q (q (q (w 0xbe600285e30bfe 0xf445ac401f803e 0x1d1e27a86fc8bc7 0x15cc34c85db0dce) (w 0x1a2edc17f0dfa 0xe42f185fb0996 0x1a8c31e86991026 0x99c37e84730ae6)) (q (w 0x54c11885db0dd6 0x8c60bf86e90e02 0xbe407483d107f1 0x6d4601828a81d3) (w 0x20bc45988110b76 0xc5423986351026 0x1b9c4a98b768bb7 0x2256118817f1572))) (q (q (w 0x1b9444a85a91161 0x2ac11886850de6 0x303a0a9c17f02a6 0x8c60a9817f0dca) (w 0x22c22d4c4670a6d 0x5fc11886f308aa 0x259c1fb415382a6 0x23a118c8110b76)) (q (w 0xea426c445580fa 0xcf419c80528b77 0x54007801906f6 0x12dc39d86ad078a) (w 0x22562ee841f08b2 0x2ffc64c489f82a6 0xfd40a9873901e6 0x1a4631286909283))))))) (q (q (q (q (q (q (w 0x1a8c2fd80071591 0x39c003c2670ae6 0x132c18a8b1b1386 0x1a8c31e81530216) (w 0x1f644a0878f0ae6 0x1de24a0c89f0fba 0x22fa44fc941113e 0x54c44f89418842)) (q (w 0x20f641e8858913f 0x213242cc3d507d9 0x12740b5484d81e6 0x127603f8c6102c6) (w 0x18e24a9c3d50add 0xca457646398a5e 0xf9c26049578b16 0x2dcc2c6885a92cf))) (q (q (w 0x1634541496b9506 0x2a8c29583e710b6 0x26e645f850f155a 0x27fe0c681f90e81) (w 0x170a0c2c9570309 0x126c23d495788fe 0x2e5c53c820e942b 0x143c2b1858f1796)) (q (w 0xb9c23d820e942f 0x2ba41ea847f157e 0x1c0452b88650f16 0x1eea173c459112a) (w 0x1eb41a447898f12 0x33c1678a810ada 0x1e2e22c841f15c2 0x25aa1b0c3610771)))) (q (q (q (w 0xcf402943b9942e 0x2b84591830280a7 0x116443283d5157e 0x107c39d4303883e) (w 0x25ae04d80d890cb 0x2b62425c84b1675 0x243c4348adf0ac6 0xcf2434c50f1506)) (q (w 0x12243a54a1786f6 0x28a648489c88e97 0x28de57d8a15188d 0x8a52dc4cb0e6d) (w 0xa4c1f840238102 0x5d43834293933e 0x29e60ba871c933f 0xa1a542c259041d))) (q (q (w 0x178c17c4ab98156 0x2b4624d8bc8957f 0x2eea56cc0cf07e1 0x24a56fc0cf058a) (w 0x1c402c80150786 0x54449481310cc2 0x2416064814d120a 0xe4e1c98a6302a1)) (q (w 0x1ff2531c0590239 0xf5464f49e993d2 0x27442b28afc95eb 0x96424e49d185fe) (w 0x2d4616285f29647 0x24125aac4f5133d 0x1fc12c831b05fe 0x5ec3638b9903fe))))) (q (q (q (q (w 0x32439b84b9186a 0x29ac2878b5508ce 0x27440a9490589ea 0x15c41fa8737084a) (w 0x29ac24f850f16aa 0x61438b4905920a 0xbe20c2c71d0e0a 0x207445c49d18042)) (q (w 0x1e745ff87f29173 0x22e645c86d696ab 0x12725accb9d0f39 0x207426f8255048e) (w 0x1d42d480651732 0x32439487930d96 0x16a60728b6c80eb 0x2e625b6c30f03f9))) (q (q (w 0x1ca4365870b0192 0x5d4142871696e3 0x173c2e1847b0e82 0x173c63f42858b16) (w 0x2dd603e867896e7 0x1bda5bfc0fd1951 0x132c6504b9d82a6 0x2eee2fd82b4976b)) (q (w 0x15ca5e4c5730d46 0xff242fc31510be 0x133e40987b3099e 0x11cc01c85e3000d) (w 0x1a643f9863d1026 0x15cc13387b90d46 0x13a438b877d08ce 0x1e0bc8ca102ea)))) (q (q (q (w 0x1c27482950ded 0x5e44828ca11956 0x145c5688184800f 0x2d743dd85cf050a) (w 0x5d44d482670bb6 0x6162b986990996 0x63c5e4885f0f0d 0x6143d4850f153a)) (q (w 0x20441454185920a 0xc34409882f0696 0x127434c807508e6 0x14dc2b98b7116aa) (w 0x32440e806504c2 0x1ca438586cb08ce 0x127c1fa8153030a 0x132c0bd8175120a))) (q (q (w 0x2b545374075800e 0x1baa0c2cb2b059e 0x1b94511870110be 0x5d40038075030a) (w 0x3312003c90502f2 0x54a03aca2904ae 0x61659585ab111a 0x22e2142c4e90fe5)) (q (w 0x1c5c23380c902f6 0x2414164829f09d2 0x1bda145c175000e 0x145e0bc829589d2) (w 0x30443dd428b8516 0x2414003828b1752 0x24141fa828b030a 0xf5447e4007800e)))))) (q (q (q (q (q (w 0xa2e08182c0830b 0xb9e2ee878905cd 0x2f8229bc0d70d29 0x13fc4d745db817a) (w 0x3841a983fc89ff 0x11641dc8bda81c3 0x312463643538b56 0x216c54043b98a5e)) (q (w 0x174420f88650606 0x16ae3d3851d08b2 0x5442d837b00a5 0x219418180bd019a) (w 0x11642e8841f0b56 0x14e3d3851d0a36 0x49c09280cd1149 0x1e74164841f00ca))) (q (q (w 0xd4e2ee83528607 0x1cdc27487d31942 0x24ac26d45ab800e 0xc542a4478989b2) (w 0x1e9e0038cae8a93 0x295c17386ad06f5 0x16ac2d985d10e96 0x227c3d3841f0216)) (q (w 0xb9e2d58153000e 0x28a2145c1cf0515 0x7ba105c20b040e 0x137c5288b3d051e) (w 0x1d45cb852d077e 0x1e2c37280759452 0x78c53f85ad0a2a 0x177422c89090416)))) (q (q (q (w 0x2b8437289c88a2b 0x14542b18565179e 0x1164484820b03c6 0x78c03a45158bba) (w 0x1d62ee89090416 0x1d42968cb309b5 0xb0c48940759452 0x145417345d1838e)) (q (w 0x29ac3d385ab07ea 0x78c584807485cf 0x42c0bf89090416 0xfd42ee8a6b05ce) (w 0x1d63d384590b56 0xbe20bfc5a715a5 0x1c64c420b812e 0xbe625f829a85cf))) (q (q (w 0x169429a8af515d5 0x130c5d289a10b96 0x162c39c84b9077a 0xa0225fc321040e) (w 0x16ac13384bf031e 0x32d225fc00700ea 0x17ec25f878f0592 0x227c2b98c370d46)) (q (w 0x1c39c81530ef2 0x16ac03a84b91796 0x16ac03a82e71656 0x12fe1a384c685cf) (w 0x1c0a98053113d 0x90a003c0750b56 0xbdc2ee84b90a1e 0xb9c00380750b56))))) (q (q (q (q (w 0x14e0d584be800f 0xb9c22c80070ac1 0xb9c1a98c3500ea 0x13b43ab400780ea) (w 0x90e071854e80eb 0x1b9a173cc53191d 0x2d7a25fc76b1606 0x2b5c545451581c6)) (q (w 0x158623980e30d3e 0x28422d3c0071901 0x5e45bb45ab800e 0x172c0bc84be8b97) (w 0xb9c4508153000e 0x313437944bf8bb2 0x54c39384bf0b97 0x169c2ec82e71142))) (q (q (w 0x1dbc18a875885cf 0x169c34282e6897f 0x18640cb828085cf 0x10b44e182a701ce) (w 0x65e133863d0bf6 0x26cc2d3c4f50ecd 0x1d2e16181ec8d3f 0x16fe16585bf0af1)) (q (w 0x1d9c27985fd0fc1 0x41c3fe87950b7e 0x1f822dfc7c70f2a 0x1fac2df87f50d3e) (w 0x1fd234fc7950ffa 0x1a7c3f585bf09de 0x1a7e06b898c8b7f 0x1e2e34d88150b3d)))) (q (q (q (w 0x1ff451684e90fe9 0x1aba2dfc5bf0f8e 0x71c2d346af90a6 0x5aa2d3c0fb057e) (w 0x103c2d388ad0762 0xaec2b682bf08da 0x20e44f445a781f6 0x2ad22d3c5b30b4e)) (q (w 0x13ec27e85a7061a 0x169c27a88848b4f 0x1e544a287f50f2a 0x1e9e29589968b4f) (w 0x121c3ca893b0f8d 0x5e43ea47a98f8e 0x1f1c2d387a90df2 0xb2c46945a78b7e))) (q (q (w 0x1ea62ec89b88b7f 0x12ba3d9c5df0fb5 0x12ba3f0c4810896 0x1ffa177c48b05de) (w 0x3ec16047eb8042 0x10044ad891a8ffb 0x136c26e82bd0a56 0xed401d80888fff)) (q (w 0xee08a816702c6 0x136c26c804b03a1 0x1f1427287c28113 0x207627787c29023) (w 0xc6a41cc04b0581 0xd7a429c4c30446 0x61242fc3a5002a 0xd5426c418588a6)))))))) (q (q (q (q (q (q (q (w 0x40419c48658a6a 0x12c5b141098212 0x115c1f548858fc6 0x2afc074488d90b6) (w 0x6ac4c1892281d3 0x22e6221836a915b 0x101a47ec0d5155d 0x19e2482c33b067a)) (q (w 0x244e29185290b6e 0x72c33f82471581 0xb1c2bd467f83fe 0x256e2368a529257) (w 0x1d4e3a9825d1735 0x63c2ae88090991 0x212a404c2870506 0x14842aa484b84ce))) (q (q (w 0x26e600387769367 0x18624e4c41b1045 0x8bc01b80970042 0x2c6c15a828303b6) (w 0x193431e85fb065a 0x99c50189130d7a 0x4c0068017062a 0x76e3a085810e5e)) (q (w 0x5c34182cd1145 0x1ce230cc013001a 0x1d0426d8b1903b6 0x76e3aa818d0312) (w 0x280c0db8b0b0e41 0x18640ed8b190e72 0x5c2de86a501ea 0x1d5420d8013001a)))) (q (q (q (w 0x22fc3a841db9392 0x1d020edc41b03b6 0x6340c484e5177e 0x1866009874d03b6) (w 0x62400985c911e5 0x17e439c45c9831a 0x177c34187550cc2 0x22844a5882305aa)) (q (w 0x3400b84211292 0x1cf42e4868f0026 0x1d340ed87350c32 0x1b9400b800d0026) (w 0x61c4ae8b0883b7 0xc545ae45c98ea2 0x5c18687fd0d06 0x624009800d0316))) (q (q (w 0x148c55b8b5c8c33 0x18640c4818d09b6 0x2efa2e4c7410b92 0x18660c681890026) (w 0x18fa2e4c7410b92 0xc54539472f870e 0x6340c384c28e7b 0x1b9427485c88e83)) (q (w 0x173c4bb41db83b6 0x143c26345c98b16 0x230a3fec18d030e 0xa620c6c18d030e) (w 0x61c009818b1482 0x228e22d83f28317 0x12b2461c38b0961 0x112c2584913891a))))) (q (q (q (q (w 0x1a9a4f4c47d1393 0x116c47e4a2382ee 0xf3c23b850291fb 0x2c405684490bde) (w 0x246a059c64f0166 0x3d444843cf9856 0x173446645038832 0x224620883ee8c9f)) (q (w 0xfaa545c41307dd 0x116c1f54aaf8822 0x2afe272868e956b 0x1e02568c95902a5) (w 0x107c45147818842 0x21624580849147 0x13620aac47d02a9 0x158c2c88593193a))) (q (q (w 0x2b4e2eb85c30a52 0x19ea4a9c59112a5 0x2bda56bc05d00c6 0x178a57ac883102a) (w 0x16f230bcbad0c2e 0x2d343c34af78836 0x2cae27287e89617 0x15da5aac3550f4d)) (q (w 0x1c0247cc59911f2 0x200c5858b5f82f2 0x2c2c5a387dc9617 0x2d7c3ee4b0b9006) (w 0x2ea64018b71968e 0x1f725d6c0331991 0x287c0074bbf82f2 0x2f5e2298bcb88ca)))) (q (q (q (w 0x2dd25f0c5110981 0x2dd608f808d017a 0x292c42d808b1679 0x2cf625c8979076e) (w 0x2cf45ba817b0dbd 0x302c55682cd0842 0x88c5f587f31546 0x6c40d68219044a)) (q (w 0x1b7a0d8c94904fe 0x5d40bd871d1796 0x33421083ef07aa 0x9c019802b175a) (w 0x22820d8c4210362 0x6c43ee82198bbe 0x4820d8c8031752 0x88e60581250bb6))) (q (q (w 0x88c0668027024d 0x6c44ac88028447 0x176e0bb86de8363 0x19e25bac3d31515) (w 0x2a2a5d4c0ff020a 0x2a2e1e98033005e 0x200c58581b116e1 0x12e4598876e8363)) (q (w 0x19e2585c28509ea 0x13d4585876f034a 0x83c17682c09617 0x282c13c8937038e) (w 0x15cc0d849378202 0x2f2e27a81b096e3 0x2fc60d18beb8ede 0x1e1c5b88c2f0d45)))))) (q (q (q (q (q (w 0x2fc6055818f17e2 0x102c21783ad10b5 0x268c1428bff93ee 0x10541f783ed0066) (w 0x2fc41e981b10eaa 0x2ffe1e98bfe9807 0x15bc2198b5510b5 0xa145858bff0146)) (q (w 0x12f401983d30eaa 0x13641d98406981f 0xfbc60783ec9823 0x303e0d88bf107a6) (w 0x78c620827b11c1 0x2a260dc8f309b2 0x22740998c278ace 0x306c1ff83550e56))) (q (q (w 0x1e7443380b10e3a 0x68c0cf8787126e 0xa1458584f50ede 0xf9c5b886a30bf6) (w 0x63c3aa84bd0686 0x300c3808bf107a6 0x1c72099cc0f0362 0x21cc4ec80b108a6)) (q (w 0x306c3c3879d06aa 0x89428881a3126e 0x13d425c8aa30ede 0x63c3aa82851616) (w 0x1c040998bf113de 0x1dba099c1b11806 0x6c45d481a509d6 0x1a645b843ff8266)))) (q (q (q (w 0x99c0da82a90c6a 0x68c5ac878709ba 0x303c099840101b6 0x12f61ff87f30972) (w 0x12e4395cc311495 0xffc3f984bd020e 0x4ce60781330802 0xffe2328453001d)) (q (w 0x1eea25ec355128d 0x304a099c1b10266 0xf5c526489d88ae 0x109c1a687bc926f) (w 0x68c3dd434d87f6 0x6c45e487870f7b 0x251e5e5876f031e 0x6842718b7f10c5))) (q (q (w 0x12ec13287870586 0x4341a6882089c7 0xa1c57a834d82f2 0x1a6c0c7876f09c6) (w 0x1a6440986a30bf6 0x1f3c00388050ae6 0x201428484f10abe 0x6c409987cf000e)) (q (w 0xd32271c9470f3a 0xa1c57a83870abe 0x2f2c3b781a30f0e 0x1a6c0c784e30fd2) (w 0x1a6440986a30bf6 0x1f3c00388050ae6 0x15742cf81b10266 0x20142b9869b102a))))) (q (q (q (q (w 0x6c409987cf000e 0x1e1c3de876e869b 0x6c40c7834d0dc6 0x88a1a6c1b109ea) (w 0x1e1a271c7dd083e 0x4723dec2cf1792 0x20863ce88a50592 0x1e1c1678c0b0239)) (q (w 0x88a410c8211792 0x1f7420f83030f7a 0x1c740b981750dbe 0x63c4104223831e) (w 0x542181c2230192 0x67408bc14b022e 0x1c181802b0342 0x287a181c2230192))) (q (q (w 0x5ec41086df0056 0x119422987dd13b2 0x3240c7830308b6 0x5ec271402b8446) (w 0xac0f480650dbe 0x4cc3e781b117d6 0x282015c34d0e02 0x2054404413388fa)) (q (w 0x6c6351869b0bf6 0xfb2111c49110b5 0xd1c01a430388a6 0xd3606488a2806b) (w 0x138e16684210241 0x1ef61eb80c307d9 0x29625c80a5132d 0x1fc2206c4870819)))) (q (q (q (w 0x2692404c7e709ca 0x2a5c09383ed0052 0x2792410c45b069a 0x15cc3c148a38bae) (w 0x251e077840a914b 0x10bc1d3838b1709 0x111c30283ec934b 0xd0c58049e58882)) (q (w 0x12dc1e2881e949b 0x5cc384481f8962 0xf2c5c286c9089e 0x108c40f83c5077e) (w 0x22bc54688329603 0x1e1c5878a8d8216 0x309444c878508da 0x207c2208b0118de))) (q (q (w 0x292a211c5df0846 0xd1c2f6481f9236 0x2fbc3e4875707de 0x134c02845ed8842) (w 0x17b42b483d30e56 0x1f2421187790132 0x134e5f780090842 0x1e122f6c8a102a5)) (q (w 0x21243c2464f8c9e 0x54c272877c8f93 0x1ddc3c287c90842 0x1fdc327c77b0c9e) (w 0x14e41dc89768f93 0x162c3e4846707be 0xee632787850b9a 0x1ba229cc41b05ad))))))) (q (q (q (q (q (q (w 0x7642b888450ac2 0x193e48787848b9b 0x1d43be85d90bd9 0x17343be40758f0a) (w 0x1d41658ad10ee2 0xee43c387850c9e 0x1d4586877680eb 0xf2452c40758f0a)) (q (w 0xf2461f43b980e2 0x41407f89048b9b 0x2406c45ed93ee 0x2ff46098b848c9f) (w 0x2e123e4c6ad12c6 0x1e123fbc3bf078a 0x1d603a87790d0a 0x2e12424c97f00a1))) (q (q (w 0x11cc3cb48998792 0x136c02588d08f2f 0x22345c248d189b2 0x4cc04d83ec911b) (w 0x2e4c352888d0896 0x12e425e87571662 0x104465389a909ea 0x10e42b7488d87a6)) (q (w 0x27e04d809f0812 0x10cc5ff80a30add 0xf4c04f83ed07de 0x144455140a38972) (w 0x2e144bbc85b0867 0x2e4c35280a316aa 0x13d425c87571662 0x25fe4d48725194e)))) (q (q (q (w 0x124409b8c27087d 0xf4c1f483e710b6 0xfc40608708887f 0x20542ce8441088e) (w 0x141c2b985810d36 0x10fc41a84c10f0a 0x2d5427484ef07a6 0x2cc45c986a501fe)) (q (w 0x329c25c84f50eae 0x30da21fc97f1352 0x10fc3c3483591e2 0x2e4c3528b87106a) (w 0x13d425c87571662 0xf4c3928ca71352 0x10fc4468778887f 0x2e00580a2887f))) (q (q (w 0x20d653883ab06bd 0xe9465389971351 0x245a1d4c3df0752 0x221448d43df8a52) (w 0x329c4d4888d8fc6 0x25fe0bd86c891e3 0x1e1c538c581114d 0x1c9427a875715a6)) (q (w 0xea43c289a50882 0xf0c4bf43a9994e 0xea43bc838b170a 0x11cc34084a292ff) (w 0x25fc1ba88f10f0e 0xea43bc84410776 0x2821d4c43f0eee 0x12ac2bb40a181ea))))) (q (q (q (q (w 0xea43c187790952 0x28620d80a08753 0xea40ba84530e11 0x12a41e18b848953) (w 0x5ec1d4438b8716 0xea41c586c88753 0x104c1e984068717 0x101e0ba87088753)) (q (w 0x2e12254c0bd0d49 0x1dc1cb44ab8102 0x14bc24a89d680ef 0x23c64d487828d03) (w 0x12c24bfc05908a9 0x102a1c5c4b50716 0x40415e440b86b6 0x3344cc49a584f2))) (q (q (w 0x275e0668b4e9333 0x47a568c8170f0d 0x2a344a44b018192 0x11b43bc89e515a2) (w 0x1e0c03a81830846 0xf4c20a80f5087e 0x60c04d833a80eb 0x102a211c3a915ce)) (q (w 0x27961e98105820a 0x1ba446685df19a9 0x5e4374407580ea 0x2b4622b8b84951b) (w 0x193a47dc45311f5 0x10fc3c1464f8022 0x114c60b407580ea 0x4de09b89be887f)))) (q (q (q (w 0x295a585c34713dd 0x91c4604a578b9e 0x23062c585c715da 0x104c56784231469) (w 0x173c4604aed87a6 0x2b462258ad09663 0xfb25a7c8230f0d 0xb5437f4b598c66)) (q (w 0xe1c32c4b718eda 0x167c2d0847912e2 0x1ac42c38a530b6e 0x160431585fb105e) (w 0xb8c10d8bb896ff 0x137c20282c085c7 0x26ca202c1c71032 0x5f4528836d074a))) (q (q (w 0x1442b58a5f04ae 0x28e24d9c2d111a6 0xe5a51cc91b075a 0x22ea5d4c34500da) (w 0xacc2f843dd87ba 0xb022f8c271052e 0xade0e582b7048e 0xb041d781011235)) (q (w 0xbb400884dd09b6 0x12e413883d70ade 0x22ec06185f09177 0xf5c2b782f105d2) (w 0xa6a174c2710972 0x130c11485f18186 0x12e40e5820f0352 0x72e174801704e2)))))) (q (q (q (q (q (w 0xaf410782911285 0x5c138809b056e 0x72e25c81cb05d2 0x6a426182290535) (w 0x83c07e82b69177 0x5c17481cb1176 0x12b20e5c2710972 0x1eda15bc53f0a82)) (q (w 0x14fc15782e989ea 0x216c5f08014895b 0xb04176856f07aa 0x9c426b891b0092) (w 0x12e45058a9b041e 0x1982176c52b0c32 0xba60e781ab05d2 0x135e26289230671))) (q (q (w 0x2b8c29f82af05d1 0xbb426e81cf09ae 0x130430c84b90396 0x13740e784d713e6) (w 0x18640e584b905da 0xcec0d584d685d3 0x12e426d84d9039e 0xba617486190396)) (q (w 0xcec26084ad09b1 0x68c0d589f30cc2 0xbb625c81cb09ae 0x1d3427a874b0cc1) (w 0x136c29f8543055e 0x340c381890e82 0x72e25c81cb05da 0x21b2157c35b0ed1)))) (q (q (q (w 0x72a176c5730d3a 0x72e25c82e9055e 0xba629a89530029 0x1302256c0f71311) (w 0x29ec21d44d790b6 0x1a7625c885b09ae 0x7f419a83370d25 0x854293868d0c82)) (q (w 0xe8c2138233070e 0xcb44c9859f0ff2 0x192435885b90b6e 0x18ac44185fb105e) (w 0x20fa19ac5810b32 0x16dc11983a3084e 0x1a8c326832d0b72 0x16643fc8699105e))) (q (q (w 0x264c2c0859f070e 0xd9a19bc69b102a 0x2202293c44b08ae 0x30c29b45b984ee) (w 0x19060788a628a6f 0x1a3627784e911d1 0x8d415446938b66 0xd542814235854e)) (q (w 0xcb410a859e8e97 0x112c22b86ce842b 0x21b609781688ed3 0x24ea45dc48d1749) (w 0x124405048e9890e 0x14de06785368143 0x552456c0d71159 0x107455a415587b2))))) (q (q (q (q (w 0x250e1ed89469277 0x2c02448c3d31121 0xf5447d4947883e 0xd6069803491f7) (w 0x1a424a9c3551821 0x7fc528469189f6 0xa4e14985b094a3 0x1fc21c9c0d50725)) (q (w 0x8840a845b189d2 0x255a531c7af022e 0x12ca4abc5d70b22 0x1fc2227c44f0902) (w 0x141c1044a7b89d6 0xe76192839c95c7 0x2b4a580c6930649 0x8ec26d4ad3891a))) (q (q (w 0x1c5a5d2c56311aa 0x13d43b64bb989d2 0x1d640e587569797 0x7fc4454beb89ea) (w 0xcf459b86829117 0x109c2d04b378676 0x10ec62c4bef8b06 0x1e9a5f8c1ab068e)) (q (w 0x12e45f0801506b2 0x2ff61df84ae8f4f 0x2582566c0c11599 0x1032461c4871186) (w 0x10644b481250082 0x2912206c0f50a06 0xe7c0f34a458796 0x9dc5c3820e83cf)))) (q (q (q (w 0x1c3b64bff8ad6 0x303e5e588009807 0x26aa608c4931909 0x272260bc5b111e6) (w 0x1ecc18549c98902 0x13b43f847b3893e 0x136c2918b129837 0x309e20f8126984b)) (q (w 0x2dbe31e864d16dd 0x1ffa334c2790cd1 0x14a442447ff838e 0x124c2e348498ba6) (w 0x2a7c40245918b22 0xb3c3a489aa8b8f 0x257a3a4c9591002 0x2de44afc9990ada))) (q (q (w 0x30ae09081271333 0x26aa3a4c7491795 0x30be5e58be30c4e 0xb4c40082cf1795) (w 0xf542258ae09797 0x8f611e82629863 0x33c61389990241 0x98e5e587db083e)) (q (w 0xb3c0938a4717c5 0x33c6154999819e 0x291c1698c0e948f 0x30bc08e49999332) (w 0x26642108c0e948f 0x20040678a4697c7 0x291e5e589990842 0x1eb41a2856d15b1))))))))) (q (q (q (q (q (q (q (q (w 0x303c5bc8a46981f 0x1d245e5846517c6 0x26642108801019e 0x20040678748981f) (w 0x2e023a4c9990842 0x20142b3818517ea 0x36c5bc8b270f5a 0x98c409882f148e)) (q (w 0x303c4cc84150f9a 0x1d240678be317da 0x10844008add1796 0x1d4456f42639332) (w 0x2fa2131c2630f36 0x1dd41c5474988e6 0x1fea1c5c5d7113a 0x2494153477588e6))) (q (q (w 0xfca3d6c6351026 0x97c5424925868a 0xf4c2118a1a9333 0x291e5a38cd48847) (w 0x47a2a9c5130aa5 0x17e4302877d09a6 0x2d1c3bc88230f0e 0x1ba442280750eee)) (q (w 0x134e52388af0ae2 0x286c1f78b3d1559 0x17c02c86a507ae 0x17e40bd877d0d92) (w 0x1d43bb8b470ef2 0xb342b8884505aa 0x1ba408c8113115e 0x15ec2698b4f148e)))) (q (q (q (w 0x10845a3877902ea 0x134e54687788233 0x1e0a08cc119168e 0xb023bec119187a) (w 0x36c3be81c71032 0x79c186852307fa 0x204c417880f14a6 0x42c0a987850d32)) (q (w 0x4643c1857308f2 0x229608c88a483cf 0x25c432c85090411 0x161c2db82110ef6) (w 0x2f3c291820f17fe 0x1c942b582771032 0x79c2c087730efe 0x20bc34d8815038e))) (q (q (w 0x54c3c288a50d32 0xa2c60441e78216 0x136c29185b7061a 0x23c22c3c1c707ea) (w 0x12e42c347738232 0x1a6441785810ee6 0x42c0a98785114a 0x1bc31641e783ce)) (q (w 0x1e0c0f38c3c8b0f 0x1dca0f3c7870232 0x239c160462d8976 0x83c1ed810104f2) (w 0x1c940d2819f0d4a 0xc345ff8a008203 0x4044ae8785156e 0x2b0c4168bcf0a46))))) (q (q (q (q (w 0x71c316877b0972 0x1e1c0f387770e4a 0x2faa080c1190f06 0x4643c181e7853e) (w 0x1d5c27881010ef6 0x40608c87830202 0x4643c181d903cd 0x76408c87831876)) (q (w 0xa7c5f58c3a83cf 0x1a960808bc48c5b 0x218c33f8bff1351 0x79c3ab887f0d4a) (w 0x1e0c39281010dd2 0x26a2080c29f0232 0x71c08c878316c6 0x18b43c141018202))) (q (q (w 0x324a080c1010232 0x329c3c140c5818a 0x40608081e78232 0x111425183810b39) (w 0x167618985e68703 0x1e142f3c4731075 0x19fe1e188988c5b 0x1d43bb89b90c59)) (q (w 0x1e0c3bc81010ee2 0x269c30b462d8232 0x16a62d485e907a2 0x25404980710955) (w 0x61433f826100ca 0x101c31687870efa 0x134c3bc817b0d92 0x101c20f838a880f)))) (q (q (q (w 0x1b4254811e8717 0x1f842578b8502c2 0x1f4203841f15a2 0x15d403286650102) (w 0x101c0b986c90796 0x10643e4406d8e12 0x4643c189b90bba 0x21643fb44a9880e)) (q (w 0x20bc407846d095e 0x181422d85730d32 0x4043b88315080e 0x4643c1838b0f0e) (w 0x12a43c2806d027a 0xe2e20f840680db 0x1b61c5806d0ef9 0xc5461180750eed))) (q (q (w 0x4643c181010ee2 0x1b60f3806d0dd2 0x79c0368ad30f0d 0x1b620387250efa) (w 0x12e42ca8b8717f1 0x4064af871e80eb 0x2eca08cc5dd1125 0x122450641e78912)) (q (w 0x30c4fd438b88fe 0x12a625c8a9a880f 0xa72255c41113d1 0x2962269c9810f62) (w 0x50603f81690282 0xb620b4c5dd112d 0x15d608f812100ca 0x2dc4e183130c41)))))) (q (q (q (q (q (w 0x66430986110c06 0xe407441998042 0x17a622989548073 0x18162fd8b6f0569) (w 0x2712198c3310f69 0x115c4924611892a 0x185e07c840a8c27 0x188613882c510e9)) (q (w 0x2922a1c543189d 0x84074462d8a52 0x199631e89c681d3 0x19fe0b383b502c5) (w 0x1a9601f803d057d 0x824364c217050d 0x19c081867e8dd3 0x28140498a6d0286))) (q (q (w 0x1bfa0a1c3c30102 0x1c3e2470984c6 0x1d5e00387c08e4b 0x2e1a3b8c0070f85) (w 0x2d2c3c647738972 0x1a0c315835b105e 0x15bc132827b0502 0x78403a83d511e6)) (q (w 0x130c26b8b93031e 0x144291853f0a56 0x2fe43ce879b0f1e 0x1dcc2e985d90bbe) (w 0x1ca425c82d100da 0x135a03ac57b0aee 0x2ac223870b087e 0x1adc5bf828715ea)))) (q (q (q (w 0x130c5a58211031e 0x14ac3ce88530636 0x14429185d30a7e 0x1e5400084b90f1e) (w 0x1b43c680750aee 0x1dce2bb85df0f36 0x9fc45785df1979 0x1dce2bb857b0ee6)) (q (w 0xd6e1ad872b0815 0x19dc42d89370d39 0x254c39486830146 0x12e403a83d306b6) (w 0x1d4545892280eb 0x1d645f87730972 0x155a394c41d0f1d 0x1ca403a472b91a2))) (q (q (w 0x10840bc86ea8e53 0x1bfa03ac72900ea 0x2ffc3ff472982f2 0x1dde4a587288ee7) (w 0x194c2a38c190ee5 0x1dce25c8a0b0596 0x298a1eec3dd0031 0x110426084c307d2)) (q (w 0x1b842cf85a10a0e 0x2d2c35b8175102a 0x2ac421087010b02 0x144291877302f2) (w 0x72c3bb84b903f2 0x1bc44ad85ec8ef3 0x1dee57a86b71696 0x2ac3788b7f050d))))) (q (q (q (q (w 0xf544f983ed055e 0x111c37084d70db2 0x1be4380877b0882 0x61c0e5806d000a) (w 0x12e42618033031e 0x10e621c85968ef7 0xc6c10881790ef5 0x2642bb853f0982)) (q (w 0x14ac3bb87790852 0x14429181cb03f2 0x305439f45978972 0x1d43d485968e7f) (w 0x9e41ed8ac68b2f 0x1dde25c82af13e6 0x167a3b9c7730851 0x1ecc3ed47798aba))) (q (q (w 0x22fc4b388688ef7 0x1df625c85d90a1e 0x130c0b78a630e25 0x2a419c477f8972) (w 0x307c13b82f1039e 0x1dfa054ca0b041e 0xd1c5d780a90a26 0x1ce41f483e707c2)) (q (w 0x252c3be86f30972 0x45a054c41d0396 0x1c4c0bb86d317ae 0x1ebc017802702de) (w 0x2a8c21d843d0a26 0x252c20e86f30152 0xbe3be84b90396 0x2a62ca8431158d)))) (q (q (q (w 0x1ddc084843913ed 0x144c26084c30066 0x42625c81f90402 0x144413b88e115d5) (w 0x2d54084831b041e 0x1df425c8a0b0396 0x4260178b170e72 0xbcc21b898b060d)) (q (w 0x2e6c09c85950bee 0x332c34b413984ee 0x2bac1d683b1026a 0xacc0bb86d30272) (w 0x9dc26d84d90516 0x83c5cd85110a7e 0x1ce425c8a0b0636 0x2dfc55c41358396))) (q (q (w 0x136c1ea852307da 0x73c5548359002a 0x5bc3898acd0d2e 0x130c0c780330686) (w 0x4d410885130982 0x1f543d185770af6 0x1f7437981090f82 0x1df43bd84b903f2)) (q (w 0x2c5c0e5806d0132 0xf8c2b74109805e 0x130c0c7828104ca 0x8042898a4f0982) (w 0x11044c986b10bf6 0x11aa09ac77b0fba 0x9dc0548aeb0286 0x83c5cd85110a9a))))))) (q (q (q (q (q (q (w 0x5dc36981350636 0x2c5c37987390212 0x1df401780990aee 0x1b425c81f91416) (w 0xbe2cb80750396 0x1d401787731585 0x1cb4200873e805f 0xb2c15c82bf0ad6)) (q (w 0x7b203ac429038e 0x32a04cc21b0442 0x9fc16b404f809e 0x4d60178a248213) (w 0xb3427189ad024d 0x50e3bc82828273 0x2eba110c02f18d5 0x16fc60e80750ea6))) (q (q (w 0x1d8416581c70e72 0x8865a3878f0442 0x4d43ac89590dd5 0x7fc29689b2826b) (w 0x4d2145c0d517da 0x233a09ac22102f2 0x2372159c4df03ca 0x1b9a178c1ff04b2)) (q (w 0xffc56742f389e6 0x8860bc8220860f 0x245218dc02f197e 0x3f408180750ea6) (w 0x71c1658735183a 0x4d416588d3026a 0xf844a5831a87c3 0x252c373431b826a)))) (q (q (q (w 0x300434a43e1826a 0x252c07e8103063a 0xb2c0e38c1d00ea 0xc6c1fa8619026a) (w 0x252c5bb40758442 0x1d41f08135005e 0x70c5e7402f8442 0x4d629f80a480eb)) (q (w 0x17c2110c2290a41 0x46c2bb431b84ea 0x13cc3f484b9014a 0x25645af40a58056) (w 0xfa4052876f07c3 0x16419e40a58fba 0x2aca02cc11f018a 0x27641f1c1170102))) (q (q (w 0x44c6688345005a 0x1c7436f80591816 0x1d544a4817502f6 0x10841f683d507ae) (w 0x23e405287dd16be 0x44e3ee8b5f0842 0x10841698b2d07d9 0x294089802b16be)) (q (w 0xea2052cb470fba 0x130a089c355092e 0x1dbc49a84b9026a 0x2c5c2bb87dd07c2) (w 0x2941f381358056 0xf4c20983ea814b 0x1f744508b5e8753 0x102c33c43e18616))))) (q (q (q (q (w 0xf4c05e80cd1346 0x100620989e487cf 0x304205c1710e39 0x12943ee84010cf2) (w 0xac21d87550846 0xf9c38083a907c2 0xf8620980a516ea 0x1c041f080d30815)) (q (w 0x2945ba841307ce 0x112c22b89d887c3 0xea41f087dd097a 0x29605283d30826) (w 0x1084380841d177d 0xffc4924135826a 0x1e40a843e1801e 0x2e5c467407988ca))) (q (q (w 0x124c24d832115d2 0x2a7c517884905aa 0x132c4ff85d30a52 0xf9e25c84d68643) (w 0x1b82200c1a309a5 0x12ec48781750516 0x15ec20e86f30dca 0x2ab40d1811a8517)) (q (w 0x15e414586f50972 0xa2e2bd841d0de6 0xcb40cbc22f032d 0x3943268b8d045f) (w 0x280c2a786bd006e 0xc8409a8315109e 0x1b40a982670dfe 0x1bc420e86f30516)))) (q (q (q (w 0x426588d30af6 0xa2e0ec802f053e 0xa0414180e701d1 0x18f42fd88771636) (w 0x213c54786bd0d72 0x4d4239831501d3 0x1b401782670642 0x1194574432185a2)) (q (w 0x17b434a8491159a 0x1b840828a33060e 0x2945018175036a 0x1bc455883d31046) (w 0x1b4372802f0642 0x54c31940a585a2 0x15c40528b71117e 0x17b2052c2d103b2))) (q (q (w 0xb5405241058932 0x6d44178c24814b 0x16044c9889b0d52 0x102e5a386f28643) (w 0xa2a052c2d5014a 0x17ba052c0a512b2 0x2e9c31180e70042 0xaa413782810506)) (q (w 0x431e85fb085a 0xc82137c267053e 0x294179428b8882 0xbc18a81348853) (w 0x10c42e98b210863 0x1d843168c6a8863 0x102a21bc0a50b66 0x20f428644398842)))))) (q (q (q (q (q (w 0x20fc34581f7049e 0x109c1c383a30cb2 0x7de2cf88330b6e 0x181435886bd1326) (w 0x10e42de806d04ce 0x102c14f80010996 0x2943b087d50862 0x10dc09a8581005e)) (q (w 0x109e5a6806c849f 0x106c169889f0f81 0x93c3bd88bf121e 0x7da127c40b086e) (w 0x1ac435e89930ff2 0xa7c00085810c0a 0x10ac30e41f784ce 0x10ae1d18691107e))) (q (q (w 0x8662058219049d 0xce2127c0f51375 0xd6c4a9885b013e 0xf4c1d48a351996) (w 0xbc14f85710c66 0xc0a04fc4b9014a 0x574521430387aa 0x102e4bb8ae882bb)) (q (w 0x23d429580d50bd2 0x14b40ed81750dc2 0x7dc0368219155a 0x12e40fc8135062a) (w 0x132c37384290dea 0x10c62cc80a5005e 0x1b421bc31503ed 0x1d8c41185bd026a)))) (q (q (q (w 0x1664052802f0996 0x2c0c2a144398842 0x25e403e80930a8e 0xa7c25c8aad0b8a) (w 0x10e410c80a5005e 0x14fc45044398862 0x86455684b90986 0x18ac417884e887b)) (q (w 0xba41338281026a 0x8040d4827d00da 0x2ab425c802f053e 0x6a60c780110432) (w 0x6a4100cb4d0359 0x8020d4c0a5087a 0x147c26b4201814a 0xdc41b684b90402))) (q (q (w 0x80445a843a8403 0xbc14f85c50352 0x2ab425c8431014a 0x2ab463481a98432) (w 0x294017829f0972 0x5ec36a42018432 0x80610c84390402 0x28ba13ec17b0431)) (q (w 0x7dc21342e98926 0x22f41748135062a 0x9f436a83c30792 0x29401784cb0ec6) (w 0x80421885990432 0x130c01981a884fb 0x2ab425c85411546 0x6a6100827d0432))))) (q (q (q (q (w 0x4d2100cb4d0861 0xbc26581f9086e 0x12e4100806d0b32 0x2940d4875f0f86) (w 0xc5442481348353 0x80610c802f061a 0x1d7c0d484bb1261 0x324383427d814a)) (q (w 0x10e6210843085d3 0x7dc35e864d045d 0xa7c000884f1406 0x10e4411422f8b32) (w 0xbc265822f026a 0x80413e81a90432 0x10da0d4c431084e 0x2bdc214422f8b32))) (q (q (w 0x15ac145427d8352 0x56c05c89bf0296 0x27dc4bf809106de 0xd9c06283c900e2) (w 0x28cc20d80a101ea 0x6d437386c70e0e 0x76c2658a0303ee 0x5d413381a90b32)) (q (w 0x864196824d02f6 0x294100827d00da 0x14e454f40c5805e 0x294017829f1046) (w 0x8dc215415b8352 0x203c2db8ba706fa 0x284417888306ce 0x1b9c32386491466)))) (q (q (q (w 0x7dc06281b50ece 0x56c09a85811406 0x132c13e806d04ce 0xbc052829f0002) (w 0x8040d482190b32 0x28429f84d6818b 0x28cc25c8aad0aee 0x280c0fb81b50ec6)) (q (w 0x132c20d8af700da 0x8642cc802f014a 0x56e06282010352 0x83c13988e10815) (w 0x2d540368a9b0a5a 0x1bd40fb84b9155a 0x76c265815b0dce 0x8642cc802f014a))) (q (q (w 0x56e06282010352 0x18b4411841b0de9 0x6a4062815b026a 0x31463a86fe818b) (w 0xa7c2bc82d70972 0x30a20adc0a5005e 0x76c0ad858d0b1e 0xb5c59c8219155a)) (q (w 0x294017829f0af2 0x56e25c80c50dfe 0xef4551828f071d 0x15e416b815b0a36) (w 0x1bfc052802f053e 0x1bfc2ec84b9018a 0x2b1c14685ae82b7 0x6a62c6845107aa)))))))) (q (q (q (q (q (q (w 0x56e062815b0de9 0xb9c3e18355049d 0x14ac55687e70842 0x56c10c80c5014a) (w 0x1f9c4a0815a83ef 0xe543c04201818a 0x216c26b83d30b4a 0x76c10c849f013e)) (q (w 0x106c2bb83f50972 0x27e10081f702b6 0x5421085bd0d39 0xa7c04f881f0012) (w 0x7dc0ad80a5005e 0x1b7204fc2010972 0x15143d7817b12fe 0x15dc2de88bf087a))) (q (q (w 0x864556815b018a 0xdd410084b9103e 0xbc14f80a5013e 0x27ca0fbc15b0842) (w 0x130c55180330146 0xf642bb835b0a7e 0x12e455681f70836 0xa7c0ad809f0402)) (q (w 0x76c10c80a5005e 0x314052880a813f 0xbcc21088bf013e 0x285a04fc09f014a) (w 0x14545ae40a3801e 0xd2c19d86970cf6 0x3160bc8696814b 0x14465b415b813e)))) (q (q (q (w 0xfcc48d8347075e 0x274c06b856907a6 0x1463de883702b6 0xa7c4e985691495) (w 0x56e0288837005e 0x1440ad833f1495 0x1ef441b802f053e 0x56e41b8cb680a3)) (q (w 0x56c0fbc179013d 0xfb4148811a82b7 0x46e25c857b0aee 0x806295885b0f4d) (w 0x8662b683e505f1 0x93e1f982910875 0x265c08d83d50401 0x93a100c05102b6))) (q (q (w 0x32da127c57b10b6 0xd641ea824f03ee 0x93e41b820100a2 0x56c25c811b09b5) (w 0x144100804b049e 0xe942dd404b962e 0x12e025806c80a3 0x274c06b8bad1659)) (q (w 0x23c10e807a8237 0xa24054407b8126 0x1d0454e84d7041e 0x12a425c852d0a7e) (w 0x2a6626809e811f 0x56e04f8b1702f2 0x136459f8a6d0149 0x21e41f7856911a2))))) (q (q (q (q (w 0x1b4c1e18a070102 0x2bac295829f02ee 0x27c58b872303ee 0x2b1a100c57b005e) (w 0x81c13a83d7149e 0x14ac59f80890d2e 0xa7c3b08bf115d6 0x23a103c4b9005e)) (q (w 0x8041038aad0a56 0x20dc2bb85d30af6 0x3542298465162e 0x1b4025815b08ce) (w 0xaac6168aba8097 0x1af435c863d10ee 0x27c07183151626 0x199435e408f805e))) (q (q (w 0x38c18a8b13011e 0x23e2c0802f013e 0x1c4c06a88f502b9 0x15ac17885c302de) (w 0x7e42948b1f0ac6 0x1ce403685b30c5a 0x107404f81770da6 0x2664502415b8096)) (q (w 0x11944ba812f15d6 0x23d41c9829b1486 0x15ac25c88fb05e2 0x57606a87390ac6) (w 0x2cfc26c83c31239 0x5bc389815d0e56 0x1b4c0368579053e 0x1074017809f02ee)))) (q (q (q (w 0x23c635415d8096 0x11b40ae8523011f 0x1f040ad81350ff6 0x1664017809f0826) (w 0x56e025841d0ec2 0x207c03383a511ad 0x2fc44cb8b3f0112 0x148c27987d10972)) (q (w 0x4d40bb86d3011e 0xa7c3b0815b0ba6 0x104c3e0806d0216 0x12c20e802f013e) (w 0x2fe417281568113 0x12a42008b910346 0x23d4054408f8972 0x12c20e873900da))) (q (q (w 0x55e06a8c4c8153 0x27c03a80a91476 0x1b4025841d05a2 0xe94110855482b7) (w 0x95c2968a5106da 0x55c14b80a902fa 0xb44047815b0ad6 0x1ce403685990112)) (q (w 0x12c20e809f0826 0x143c3a188688113 0x243c2ec82d105ce 0x1f0403680890ef6) (w 0x7dc025841d0826 0x22606a806c8097 0x1f02047c0150145 0x9fc0d981f7083a)))))) (q (q (q (q (q (w 0x104c025809f0216 0x2a60b7809e8147 0xf72051c0a3117d 0x124457540d584f6) (w 0x16045a28b1a82af 0x104c089830682b7 0x416082811387a6 0x11b405585e510c1)) (q (w 0xf4c08984231436 0x1604025802f0826 0x28c3bd8739026a 0x574209810482bb) (w 0x41658c87390e26 0x20b419c415d8bfa 0x234c1d48acd05ae 0xc8422084130226))) (q (q (w 0x1ce4389815d026a 0x99c13f810b053e 0x28c3bd809f005e 0x2c6408284b90096) (w 0x1f02054c0a903ee 0x2a60548b4703ee 0x2d1c082c1790f81 0x27c0bc877a8227)) (q (w 0x2ec42cf40a38146 0x27c3ba802e82bb 0x1f520bec0a30152 0xe1c4c941b3968e) (w 0x8cc40a883f0b3e 0x56c31b847708f2 0x451f83570ff6 0x132c2c080e3053e)))) (q (q (q (w 0x6cc04f802f0096 0x2a4051813502fa 0x7dc15988ba8147 0xff41a58529153e) (w 0xc3459d863b0caa 0x170c236804b163e 0x38c2e981f90ac6 0x28c04f80a9005e)) (q (w 0x42c14f8a9f05ae 0x28c017804b04fe 0xb44036402f813e 0x264c09f82828097) (w 0x116c566409f84ce 0xf6c07f84088147 0x4d60b786c08153 0x1b9a0bec30f0b39))) (q (q (w 0x266453641b381ea 0xf642488c9e83ef 0x80642d83ea83f3 0x17ac33885090cb9) (w 0x160c05780b5163a 0x229c56485a30ab6 0x1a8c2fd8267160e 0x1352057c69b102a)) (q (w 0x204c05788a70736 0x126c63340b58d32 0x8764db806c840f 0x149a10fc49b043d) (w 0x88625a84b70912 0x149c1b3847f0961 0x88644e8221077e 0x93e39b8b5514d5))))) (q (q (q (q (w 0x9ee0498a6d00cd 0x9f666889290cc1 0x2c2c1a2843f110d 0xa261ff806913de) (w 0xe1c23c81730c7d 0xa3617486e68517 0xd9a148c8fd00d9 0xf140b442b3940a)) (q (w 0xb4628783e682d3 0xa360ba81790519 0x16216bc1790dcd 0xf841c68acd14fa) (w 0x1c1c36380c908ca 0x1b9c210817502f6 0xdc41b6872102f2 0x31e063806c85cb))) (q (q (w 0x20d2174c90b00d9 0x3232178c375091e 0x125c1b342f3868e 0xbcc33042f9885e) (w 0xbe40c18ae701fe 0x2dd4172802f0eca 0x1d6207fc28d146a 0x29f455286e70ff6)) (q (w 0xbce236875f0ede 0x1d6213ac27500d9 0x126c36c876f1062 0x1b9c2108af085f3) (w 0xc1e0bd81790d8e 0x5e436381110dcd 0xed417c866102f6 0xd9c2358307074e)))) (q (q (q (w 0x127c3b68441085e 0x3fc3af828d05ca 0x2a5c080812685f3 0x5e437388450842) (w 0x40603685710e42 0x162183c42105ad 0x1b1c24d86fb05e6 0x1b9c0ba817b0e0e)) (q (w 0xd9c1da83a702f2 0xfcc1f683d507ae 0x1db439082f9060e 0x16607f828d05ca) (w 0xf8a179c35d0119 0x9f41b389d7005a 0x2bc41f983030cc2 0x1b9c13f8421048a))) (q (w 0x5ec0bc81010d8e 0xb9422084470e0e 0xbe63b6828d00b2 0x19844eb802d05e5) (w 0x9141f9827d04fe 0x1642108af10202 0x5e437381750e0e 0x406146817b0d8e))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(2,548888),(3,16979533911),(5,69823915677937673893593235),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,1033125766064871907334),(17,62871780490838325389918353),(21,17047003262),(23,2040039),(24,7969880750134456926341),(26,8449347462419258081413),(28,56830784599541309136064328824661385220),(29,65591236260552650184065161),(33,113260906021007),(34,117661570228367),(37,136901614182452),(39,51180957174882100489991900257442799636),(40,127008761323727),(41,1062975421308903557),(42,1116971880478351369),(44,9298280532063650848808),(54,1474612),(58,127008761045161),(59,71334740861516989099909253),(60,923341289315082388),(61,62871669594184056575164548),(65,837764099563708551),(66,1013423726082072711),(68,10537312308),(69,120411020517526),(71,981900731069595794),(76,851281496253997222),(79,114859316629765052525092893),(80,136903896260761),(81,123709554925715),(82,4685791280266009529418188837019673),(83,17114800353),(84,122060287959187),(87,4203860631213206530883318479508884303571648541),(89,551314261484843848226273820464185927213077),(90,34438026290898587941573346312469520861325653508125),(98,1008886589873487897),(99,86321931657268),(101,762603104460553606615871422470),(106,1017926779175133331),(110,1396149973036507155),(111,2150098843603716468584700197396484),(112,12618036868861837647879),(116,21104029974474776529288369846882811928),(127,1121514515990323240),(128,76171514105154631891689512),(130,123159664312345),(132,833265997897203765),(136,7674552683927042113669),(137,136903559659545),(139,76170444013856571673182348),(140,1139541562978214096),(141,990910677626822789),(153,1013430327178879126),(154,10470162457),(155,986406527840714899),(156,616559428310643586712864956456),(157,981889732597473426),(160,67103057689934427164221585),(161,14020912673431214268436),(169,1139537711398584407),(170,1013430327178879111),(171,8265145765950108827744),(173,4686036005152478371862),(174,114859316620756203868667949),(175,7674705805214861066376),(180,1139534415682797773),(190,1751958533391704108),(191,77682818994189793674821800),(192,139103322169492),(193,136904097587350),(194,17114554525),(197,101167217795100),(198,15369609379),(200,1387137825308483604),(203,589386009212750467881162380231987163365415),(204,421967749281364223386256700565464404918293),(211,828761848849604741),(212,76473265994285508910817445),(214,810742502202318980),(215,1026918033095172228),(216,13909876463652198326292),(217,968366288995155992),(220,1396172513025081391),(222,10847144907794660253702),(228,139103120875677),(229,127008962437301),(232,819750800968704134),(233,1035923583082487942),(234,1035927981128999046),(235,1035927981732978822),(237,1335320),(241,1040433780048076967),(243,1153061707440685263),(251,7674683293264038183045),(252,1126020867820282043),(254,1769972931565568044),(256,8449599697538260811982),(257,115465033918169381509677135),(259,1148540514217558056),(260,208915733127276),(261,1033125767164584837124),(262,828762947891437631),(263,102266259734690),(266,14020966716627682312237),(268,8744788131264694026421),(270,846777896961876020),(271,1148531717184864401),(272,9445881507353824919592),(273,1031446924644434117),(277,1067474069576982676),(279,4686036000754431860777),(280,7748727289405614060789395989651518),(282,767611684168060962188527058950),(284,115457101795687044351639596),(286,860284847150923920),(288,5172633490890096238072543470485671),(289,4685909891718528278553),(290,999920074092650643),(295,118211392897145),(296,9150274186628532469809),(305,138550613057660),(311,130870131137938629398536230),(314,12013690932),(317,62870636630562972860792966),(322,139653412798585),(324,7933027779539941597317),(325,21103705478204643567895774965170454545),(326,92368976748584),(328,123709487816756),(329,633901773380099974109601497269),(330,126454038732824),(337,76169374120719644240347284),(342,3449161),(343,1040455773166428295),(344,69822513563232643302219912),(345,65893984233305266644418600),(346,169328482099236),(347,8818611144054810575064),(360,1139537714687459534),(363,92369178075176),(366,1116994424628510761),(368,15975429841075831193626),(369,105016045478050),(370,1121509018432184360),(371,139103523110999),(372,1121500773102043188),(373,125908243038405),(374,572025880273846364),(375,8302025743848468627606),(376,1148544363515281623),(379,1139514621721690274),(380,9298280501822316322856),(385,120411020042388),(389,17181909217),(396,17614218290707897049534109230584750124),(397,103366241058963),(402,1148522920622260386),(405,9371945888628964769934),(407,80273342496835),(408,2031683),(409,1540300898059345987),(410,11400659863431501299765),(411,13909417057456000352318),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(420,125358017388676),(422,123708212748441),(425,139103590686889),(427,11437553330685045284889),(431,126457663250566),(432,589328980125787105439928926342),(434,1576329145255452749),(435,981897982156013608),(437,15053020595190753755202),(439,923326993851793540),(441,932334193106534532),(443,140202833838225),(444,986377388634980484),(445,119860593524899),(448,114860939934234693262360653),(449,828762948898160788),(450,139102919516317),(453,9408852910117939150934),(454,118761350340756),(462,77075920911479125554020514),(464,93695846661227923003334678),(468,136903963369668),(469,999919528296767623),(475,1076487318427582614),(476,112711687184529),(480,9445746397716005118097),(483,1013423728363749521),(487,9445746396616090771590),(495,1148555359436914871),(513,140203706269883),(514,8781690633207967834281),(515,1135006621899997308),(518,8302003220351229903001),(531,16711360564),(534,1396149973036736550),(537,127008962617540),(538,8191327264457945718919),(543,120407060545676),(551,1153045214363517085),(554,936828446482432135),(560,115465033918153988346667033),(564,999917878961954963),(570,14093884496543895789647),(573,140754602934447),(590,5152286701149666042906178862850184),(596,127008962420909),(597,140752589643991),(598,8523224525002509590663),(607,1144014372185038888),(615,15237474527328594223126),(617,8449586170244556562596),(619,1062975421309206734),(624,8377207150223629689048501349703702),(639,520014102812356786808349774545902649942038),(640,25502392427),(641,123709488152729),(642,136904298651817),(646,1639370194458083372),(651,126454038732897),(652,9445804942310728138925),(658,123709488234653),(659,1013431426019033128),(667,99515802632216),(670,1144045712428351662),(676,124830113842996195069714457),(677,8523224517304988532871),(679,4685909891718528278550),(681,1153052361859924141),(688,4685936918815998140441),(698,614083548195233381211310293137),(707,936843840786145422),(708,1148518522240155671),(712,140754602909886),(723,7181353014),(724,37364062767750901858131376535997798576900618108932),(725,1139547060468113449),(728,138553901154425),(730,124830114095222515898785879),(732,860288146155643045),(737,1153061709118496990),(739,1135044007644086396),(740,140204712960188),(741,123155772538976),(742,1153060606586519697),(744,1040435979809628329),(746,999917878962151559),(749,139647641436185),(753,1540282755446136851),(755,4686036011202611175479),(756,120409140994196),(758,8523395679932774629508),(761,828762948898046100),(762,1878069770264682516),(763,1126024165750956215),(764,4685936918815998140457),(765,3547445),(769,3318037),(770,1950092727203307561),(773,3514649),(774,3547417),(775,3219739),(776,9408956492909435781240),(777,1013428677172691077),(779,8523368657784918974599),(781,3350823),(783,15385134030717125541914),(784,100617461989529),(785,1819512527802261548),(786,1842030525603495980),(787,1031423831812808851),(791,169882936098908),(793,119305065381912),(794,3383607),(796,140204713124047),(798,3547447),(799,262472305979671133941301526556),(800,828746454008995975),(801,14794766178158820032578),(802,824258248953725061),(806,3547457),(807,810733705035423879),(809,140754199961769),(810,3514711),(811,77380661308244735987212496),(812,14942340130748496445506),(813,3318111),(815,80273342496875),(816,756685010740740136),(817,1026900988382969956),(820,1121500773102067859),(821,1544804499565822014),(823,846777897163399315),(825,1134987379439861884),(827,981897982156128310),(828,1143994578694602878),(829,963850593599782998),(831,113812205420694),(832,140204712845519),(833,819735405523927094),(834,16980582625),(836,32947139744644019507281964),(838,10939777145),(839,1035908187637710950),(840,4095636594410358423596),(841,17114095737),(842,684627416702812184),(843,1008886589873487968),(847,1031425481885761669),(850,855785096552194183),(851,657604719426961424),(853,1031445275443626117),(854,140754468692184),(855,3121273),(857,3137845),(858,940927525594581006408802017330),(865,170977615298596),(866,68915560935102388437680265),(868,1387168612170965012),(870,120960708944025),(871,1117012568181407864),(872,140754199961753),(876,12282208403),(881,66524010659876),(884,114859316629765052390809620),(886,1148541614803321039),(887,7268841412844082880644),(897,15053034108739421585474),(900,138550612819992),(902,828762947891413139),(903,9150409303414520447096),(911,66498889887485050399801476),(913,125358822563987),(914,1139537163924217958),(915,140754468380829),(916,138548666663009),(919,269902968640626434001976442908),(920,38388006882169101574660118),(921,8523409190179820552345),(923,15436415097),(925,1153045214430691535),(926,14093884495994609393686),(928,15839568035),(930,1013406682913554568),(931,136349642727448),(932,14093884498192760496175),(933,1040455223410811033),(935,1148541614937571473),(939,1139533865389334624),(942,1153052361860325581),(948,1117016417478754424),(952,1139536064412590180),(954,4686035998007800291353),(957,138555176222816),(960,623997043697225914418342690969),(964,1071983720075542734),(965,207266331443308),(971,38388006895679900456771609),(976,8449437547607555735699),(978,77075810226508334890238102),(982,15237402456538739040278),(987,1116972980930379896),(988,140204712960220),(989,139653278580857),(990,120960776052883),(991,125356540370998),(1003,208915598770235),(1008,123709756735696),(1009,140203236565190),(1013,262473513614020486333089488917),(1014,1711436585126035507),(1020,25503432811),(1021,4686035996358532849689),(1022,139103590449315),(1027,1540287703718486098),(1028,138553902006396),(1030,855785096552554646),(1031,1720444885033271358),(1032,126459139768406),(1033,3383639),(1034,3416445),(1035,17114521753),(1036,130857387319462),(1037,9445746397716005191887),(1038,125358687854678),(1040,68010047175514136018886804),(1041,17114800344),(1042,138003475005588),(1043,9445872506202152960148),(1044,1396149973036736534),(1045,101167352012950),(1047,3383679),(1048,4686035998008136097847),(1049,1720444885033271351),(1052,7342659925882862485639),(1055,274854729019115366590001463342),(1056,977373488384573480),(1057,125358352932996),(1059,9445881510652762488994),(1061,3210012722242485690388),(1062,1148519072331514009),(1063,14093884498192760496183),(1064,139103590695108),(1066,1153045214564909263),(1067,3514721),(1069,125908712800453),(1070,792725353370058887),(1071,1035947775090065607),(1072,1720444884831944759),(1074,1148544913740849359),(1075,1387138925356941332),(1076,9445872513349582553256),(1077,262470492037476332793191841836),(1078,999903583431532686),(1079,103366442524819),(1080,237503035449436),(1081,544965795038658580),(1082,828761849185206425),(1085,1540300897656692758),(1086,8449437548707872874653),(1087,833250047327371304),(1088,105015844151461),(1089,3416373),(1090,140203236565127),(1092,1071983718196240553),(1093,138551150108828),(1094,1148544913942167758),(1095,1873531533537984534),(1096,123709488136340),(1098,16980385945),(1102,140752589619405),(1103,9372085527155850346583),(1104,17181909145),(1105,1148544913673683120),(1107,68727665008732),(1108,1711437685778554909),(1109,1396185707164639270),(1110,125906430894213),(1112,85772108308504),(1113,1396185707164614694),(1115,76775054650753708889129102),(1116,1010196854899879905402200621122),(1119,16980582616),(1120,9445881522747390787746),(1121,1153045214162247885),(1122,923334691171475592),(1123,140753461969069),(1124,118761685811348),(1125,115461875015701),(1126,17181909207),(1129,16711868600),(1130,1148555905367113890),(1131,114360954527880),(1132,16711950520),(1133,103374594981762691779313686),(1135,1148539963320803478),(1136,1017933926738911410),(1137,1396146124611698710),(1138,846777897297813668),(1140,15101255863),(1141,169328750534676),(1142,824248351939559476),(1143,1126024165750956179),(1145,127008962560166),(1146,851279847053607069),(1147,262474118076930293647676858374),(1149,137453853434013),(1151,139103590695076),(1152,1391626030229389320),(1153,828761849185280148),(1154,67103352950414751847989380),(1155,1121499673590669476),(1156,1153060607593193645),(1158,84122774044726),(1159,16980582584),(1160,1720444882952634419),(1161,9445881507354093748432),(1162,69822218352273219801628804),(1163,1148555359906676919),(1164,104465954168995),(1165,117661570228358),(1167,118761349873757),(1168,118761349423125),(1169,125909249327237),(1171,8781681617762845589669),(1173,136903694672053),(1174,7674638263315883761806),(1175,120960373522453),(1177,9371909852130196578344),(1179,118760410620051),(1180,801727055402270867),(1181,1121520016367845533),(1182,8228180198764080906376),(1183,8117414164280441471121),(1184,16980582553),(1185,972895730300821651),(1186,136903627563161),(1187,1013396238090027144),(1188,16711614617),(1189,16711606425),(1190,1013430327178879174),(1191,139104932782233),(1192,122060287959190),(1193,8523413694331284504783),(1195,140203236532443),(1198,139103724937380),(1200,1153045214162247888),(1201,1153045214162247887),(1202,9445746394416664912029),(1204,972878684850667653),(1205,6641530511650326749316),(1206,8523251547150365376687),(1207,127008962355364),(1208,1819524075560099884),(1209,846777897163235461),(1211,1040457422635385037),(1213,999903582626168967),(1214,972892981387763865),(1215,936832844864520327),(1217,1022418282630906004),(1218,118210654806169),(1219,6789226075723526119559),(1220,8523224525002509566087),(1221,67102135271651103778979985),(1222,8449437547608159715461),(1223,828762948898250902),(1224,1013406682913538184),(1225,208915733127260),(1226,1139534415280095380),(1228,102266460979345),(1229,972878686863958164),(1230,1720444885033402430),(1231,92369446510632),(1232,9445881505701738938530),(1234,968375087236694163),(1237,138553766936697),(1239,13909236883231651323929),(1240,1148544913740587177),(1242,1153060608666992797),(1246,9408654724793481052317),(1248,118209647976595),(1249,1396163717401862163),(1252,140752589643992),(1253,896315842521899142),(1254,9408654726442077364369),(1255,990910679371653277),(1256,1365185175439622160390),(1258,1117015317564457080),(1259,990910675546087557),(1261,779215654804922503),(1262,208915598639163),(1263,9150580475938179620984),(1264,1117010915222388856),(1265,1720550988039798831),(1267,7969961814929628668051),(1269,210015244501051),(1270,1148555359436914863),(1272,1711436586065633325),(1273,108312969494662),(1274,1008890439305035872),(1276,1148555359436914878),(1278,140203236311206),(1279,140204443983974),(1280,968378385771675814),(1281,4686035998005652791334),(1282,113811265822860),(1284,269902968788186869195566759980),(1285,127008761110703),(1287,1148548762098712766),(1288,136354743648297),(1289,76473265944715673285705885),(1290,140754602811567),(1292,1720480069539577939),(1293,1026939476390346884),(1294,1148557009912447198),(1295,113809185407112),(1296,1153045214564819101),(1297,657604719426961433),(1299,139103322169540),(1300,9445872497403442348194),(1301,8412697201091672653972),(1302,17114800343),(1304,9445881514501657575622),(1305,127008023109798),(1306,136903963369620),(1307,1153061706232332450),(1308,9408965495159814340742),(1310,1130504673687797908),(1311,571987392802979862),(1312,99515802632220),(1314,1013406133157740684),(1316,1040455223477985427),(1318,1031448024223162516),(1321,1720444885033402462),(1322,8117490733720443977873),(1323,17114833101),(1324,114360954527884),(1325,11275280487),(1326,1040432681274720431),(1327,6789217068525882196125),(1328,792713258406576263),(1329,76170444013854373186871444),(1330,1711436584656273485),(1331,130307430326404),(1332,1477290084553752584),(1333,15302197369),(1335,125354795540508),(1336,69827377963100),(1337,115457101791187840623108118),(1338,2576128491667288936085707345477676),(1339,557138307421240675575851663511),(1340,139648446742625),(1341,1135033558257049641),(1342,756688860172288040),(1343,1139548160517742812),(1344,1139534415279980692),(1345,1153060609606852828),(1347,124809335308436),(1348,15101255833),(1351,4686035998008270110749),(1352,8486475169637499846790),(1353,6198795142532256833576),(1354,126455112474664),(1356,8449491592453157101716),(1357,125909249466541),(1358,129757876101284),(1359,17114800312),(1360,6789108968389319204997),(1361,129757876101316),(1363,118761685827734),(1365,69520245219352135872135336),(1367,1013430876867543236),(1368,136903760986136),(1370,1013428677508628637),(1374,1153061707440578750),(1375,1035908187637710949),(1376,8781690611767021191318),(1378,544969643463712790),(1380,169328482099220),(1381,1540300897388216399),(1383,120960776290437),(1386,139100570427549),(1387,7895967656007152246870),(1388,990907379897245849),(1389,140200551743650),(1392,1013430876531761305),(1393,208923115118717),(1394,1153052360249286825),(1395,136904097587335),(1397,1008926177124515936),(1398,1121518367771648162),(1399,175930383720496),(1400,972861642084851847),(1401,1153045214564941969),(1402,1878069770264682532),(1403,136903627546777),(1404,6789217068525815013509),(1405,140754602811582),(1406,1139548160517439645),(1407,140202833805520),(1408,1148522920622260345),(1410,972895731106570390),(1411,15385147558008279416877),(1412,15302156409),(1414,16980582615),(1415,136904298659993),(1416,1396185707164614678),(1417,1720444884832075831),(1418,1040453574143393927),(1419,16711950552),(1420,16711950551),(1421,1396185707164639254),(1425,628941247698933842576762085512),(1426,139102650605721),(1428,122060220588185),(1429,139653278580839),(1430,950360688592978068),(1431,1031427681043259561),(1432,1148557008100360354),(1433,119687567288493311217205314),(1434,100617462030469),(1435,534855082711522775972787028022),(1439,130857387704455),(1440,15237582618667923464254),(1441,7932928714643804045465),(1443,2040033),(1444,972878684850643080),(1445,14093884498193632993367),(1448,824258247879999636),(1449,15237433991081509568537),(1450,127008962699471),(1451,846844681832268992830538719254),(1452,8117513229725864738840),(1453,7896134314484615553175),(1455,139648178307169),(1456,1153045214564843677),(1457,140203236565158),(1458,139103322169477),(1459,1031445275443699845),(1460,66524144902164),(1461,846763051944411229),(1462,14499618258134516482092),(1464,9298280511169976664088),(1465,9408979010358152020125),(1466,136903627669652),(1469,1035951070872805472),(1470,855785096552456327),(1473,1035947774888738918),(1475,125909249401001),(1476,57732997103667068974366868),(1477,972878684850651159),(1478,8782530966338594028248931724574726),(1479,1540278906819895303),(1482,792729751416569992),(1483,102266461036706),(1484,76472675441733133644497041),(1485,105015642783906),(1486,9334863232799689334808),(1487,981897982155915292),(1488,6678405983748827086872),(1489,1148555359436939486),(1490,77078282337941328869294242),(1491,1387164214124494893),(1492,8707854109071897665669),(1493,1040432131384615062),(1495,1008906931979452512),(1498,15301812327),(1499,67102135280663800927461526),(1500,126454307168284),(1501,238047958835236),(1502,1116993323036344440),(1503,139653010145305),(1504,6752210975541687255068),(1505,828762948696924326),(1507,139104932864184),(1508,66524144902180),(1510,1116976830361927800),(1511,127008761045158),(1512,9150598491985956544632),(1513,1117016417612955768),(1514,136354877866085),(1516,1148554259388268664),(1517,1139548160047980764),(1518,9371945888629166096526),(1519,972878685924434055),(1520,125909249663172),(1522,55617266207344130883035289),(1523,1261083213888143380),(1524,1720444885033271343),(1527,208915598663771),(1529,9150657026134043983974),(1531,9408956494009484279928),(1533,9335183031808640229538),(1534,1013431976714764495),(1537,756672915240050728),(1538,136349106503705),(1539,9150292210922579591288),(1541,1143998428126150782),(1542,9150598490336890814584),(1544,1148538314254688406),(1545,1153045214430691533),(1547,1135015968889602169),(1549,138553901154345),(1551,8523220015354763034774),(1552,126456051449897),(1553,69820152100722944894230553),(1560,123709756448921),(1561,1026943871618064480),(1564,1026913084218744856),(1569,9445872497402972487837),(1576,127001042673703),(1577,15436906537),(1578,9335183031809378451618),(1580,126458870366249),(1581,8191178622027722571918),(1582,136354877866025),(1585,972878686863958152),(1586,1121515066753228948),(1592,571987392802979860),(1593,74959046177398833338679416),(1595,126459139260440),(1596,126454038077464),(1597,74960153031586150884679800),(1601,136354743648359),(1603,10470228065),(1604,126458870407264),(1605,139653412798505),(1608,126454307004444),(1610,77380403053827703516528760),(1616,15436906617),(1618,126458870571104),(1621,126456051998774),(1622,6789217066326523355289),(1623,125359358943328),(1624,125354527105048),(1629,139103053660188),(1630,123157516566553),(1635,1139532215585407016),(1639,1040432681274671254)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2730338 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86c0b28a930119 0x287a0a2c06f028a 0x524096866100be 0x1c1c578806f028a) (w 0x164040810102ea 0x5e4373828d0842 0x92a080c17b0d8e 0x21b4107853b04b2)) (q (w 0x20c43b7810115b6 0x1d6404082f90e42 0x1d7c02c8af103aa 0x5d4383876d01fe) (w 0x1b9c14684210272 0xbc0bd86c702f2 0xd9c210830280b3 0x5e438386e700b2))) (q (q (w 0x16614682e502ea 0x1982080c5d315f5 0x8a44968ba900fa 0x4b409783050436) (w 0x1c840a581511732 0xb8c0b1413980e2 0xf44cc812f029e 0x198403e84550122)) (q (w 0x296409c80d30182 0x184a01ec0710e42 0x1b2060c41f019a 0x66c036413985f6) (w 0x526169806c828b 0x1b20cdc29900d9 0x203403641a7834e 0x8a614b806c83ab)))) (q (q (q (w 0x1b212cc2c700d9 0xa6c03640cf819e 0xa3614e806c84fb 0x1b206cc27f01b1) (w 0x2fc03640d181a2 0x2ee05d806c817f 0x1b2061c0c300d9 0xb3c03640d781ae)) (q (w 0x6860d0806c852f 0x1b214cc2c300d9 0x9c4036429b858a 0x9ce139806c84e3) (w 0x1b214ec2f500d9 0x6ac03641a38346 0xb0e13f82de8357 0xb62162c27f05b5))) (q (q (w 0x9fc0d642c784fe 0xb3e13f8304835b 0x1b2147c28f00d9 0xbf403642d385fe) (w 0xb6e472806c85b3 0x1b216fc90700d9 0x23d403642e58be6 0xbd64b9806c85e7)) (q (w 0x1b217cc97d00d9 0x240c03642fb930a 0xa8e151806c85fb 0x1b217bc2f700d9) (w 0x263403642ff931e 0xc1e4c1806c860b 0x1b2190c9c100d9 0x1e84036435b8e3e))))) (q (q (q (q (w 0xe3e362806c86bb 0x1b21c9c72300d9 0x2904036439594be 0xef643e806c8737) (w 0x1b21eccae100d9 0x2be403643dd90ea 0xe0e1c1806c87c3 0x1b21f1c6cd00d9)) (q (w 0x273403643e58c4e 0xfbe484806c87cf 0x1b21ffc9e700d9 0x272c03644018e4e) (w 0x108e59a806c8817 0x1b2214cba100d9 0x2a64036442b9756 0x10de4de806c8863))) (q (q (w 0x1b221ccb8900d9 0x2cbc036443b8cde 0x112e5f2806c887b 0x227a235cad500d9) (w 0x1744036447f84fe 0x12f613f8b9c894b 0x5fa149c29300d9 0x14c036417f84fe)) (q (w 0x1356514806c80a7 0x1b2271c8ad00d9 0x9fc0a9418b8316 0x142613f896a82a7) (w 0x1b228acaf700d9 0x9fc08b451b8f7a 0x147e56c806c822f 0x1b2290c93700d9)))) (q (q (q (w 0x9fc531453990de 0x150654d806c8a77 0x193a29bc53700d9 0x1a7c036454384fe) (w 0x72e0e5806c8a8b 0x1b22a3cc3100d9 0x28f4036426384c6 0x15de596806c8adb)) (q (w 0x1b22c1c64500d9 0x24ac03645978c42 0x1696384806c8b3b 0x1b22dbccad00d9) (w 0x9fc2ba45bb96a2 0x134e269806c8aeb 0x1b218dc31b00d9 0x12a40364407880e))) (q (q (w 0x6a60d4806c8953 0x1b210cc21900d9 0x273c036411b8236 0xf613f803c80db) (w 0x2520d8c1b10ae5 0x3f433d427f8792 0x90426f45bd8206 0x14d444485630ad2)) (q (w 0x9061aa849510ca 0x2be22380af0ae5 0x2bc23880b50945 0x229c35084fd10ae) (w 0xa7c00084470ae6 0x164c139856e815f 0xbcc49f8436816b 0x9cc14e827c892b)))))) (q (q (q (q (q (w 0x10441e98200853b 0x128e20f88208403 0x50a27ec0cd0d55 0x1a6a29ac883102a) (w 0x26417a456f8bea 0x40c5cd82b1122a 0xa6421584a501fa 0xcdc2b94099838e)) (q (w 0x9ee1e5827a8563 0x16842cf83870a19 0x10ae017881085eb 0x129601784e50f89) (w 0xb540858ab10af5 0x12943e5450d8f96 0x16fe1eb8a1a8b27 0x171601784ed0f89))) (q (q (w 0x1436286875f0f96 0x14322e8c2751271 0xd1c21845e589ea 0x17ae27487c48863) (w 0x2b5c218867b0a96 0x17943af81a307ca 0x23a1f2c0cf0a1a 0x20e2047c3d707aa)) (q (w 0x6dc5f944318092 0x267c3b041b7836a 0x17be24f854b827a 0x1d622f8c85b1085) (w 0x15cc34c81cb0a92 0x29ac25c87888be7 0x110407982ef0e6e 0x264c25f8523061a)))) (q (q (q (w 0xfd42d98a53101e 0x1a64417869b102a 0x21043b08c030ae6 0x1dbc2eb8220897f) (w 0x5d43b08841097e 0x886383816f0dce 0x29ac127897706cd 0x26c48244bf8e6e)) (q (w 0x55423e8acf07da 0x93c25f85270266 0x26e20883d30e42 0x2ff2099c5d71579) (w 0x17f622d824f8916 0x264c2bf8ba30edd 0x15cc34d8815114e 0x110439b822108da))) (q (q (w 0x1d7c60185fd049e 0x25dc535424f8136 0x93c1b38a5b0eca 0x3240bb86e68aff) (w 0x1f841e583030d8e 0xa2c363457f8afe 0x205425782090796 0x11dc2b988a70d36)) (q (w 0x16042bf822108da 0x300c24f875b0ece 0x93c293809b0ebe 0xd9c4ab87368443) (w 0x8843b7824f078a 0x175c12785271226 0x1c1a110c2210ede 0x107c373824f82de))))) (q (q (q (q (w 0xfa429d428b8442 0x17cc2838a9d1546 0x107c37380070412 0x300c2b9869b102a) (w 0xa2c22d809b0ebe 0x8861108a6b0e6e 0x1d3c45188c70479 0x14a41d683a50266)) (q (w 0x1dbc2eb87e3111a 0x26c39b8a6b0442 0x1d8204dc28b08b6 0x2a52110c09b02f2) (w 0x17bc383839512da 0x1d8406782fd1736 0x21fc13887210136 0x8f63ac82210dce))) (q (q (w 0x125403784650565 0x1c8421b818507ce 0x26c0bd87608517 0xbf60388a588567) (w 0x36c10f83b906cd 0x1fc12581b511b6 0xf9c14583290a62 0xacc36381850e42)) (q (w 0x1b9c06785ef0e0e 0x1a8c31e88130442 0x1a6460185e70ede 0x26c3b0823d0ae6) (w 0x147c1e68b8e874b 0xdf400e83450b52 0x198453e897a868b 0x2ccc1b58245068a)))) (q (q (q (w 0x1d6c3b3837d08ca 0xd16237847108da 0xdae1f380691409 0xdac1bec17b0d8d) (w 0xd9c043816b14fa 0x6143908329068a 0xa2c1be408788da 0x1dbc38383a5010e)) (q (w 0x33c11e85e70bde 0x204c351863d1806 0x26c3b085730d32 0xf2043c2210dce) (w 0x24b201ec4650792 0x87c46f8adb1332 0x2041e1811114fa 0x1b1c01e8367040e))) (q (q (w 0x1b9c04387210566 0xf638381850442 0xe043b384e9107d 0x264c22186a110ae) (w 0x1d242c0869b102a 0x15cc34c882f1696 0x1d6c601809b0ec2 0x1d9454e8a6a8223)) (q (w 0x141c29d811108ea 0x16044c9859f0882 0xfd401e876f1266 0x1a6c40a8c03000e) (w 0x1d842b98699105e 0x1c1c06480870136 0x1d842f782210dce 0x205c3af403d8136))))))) (q (q (q (q (q (q (w 0x1d843b782d7007a 0xf4c48f40878136 0x1b9c20a87070192 0x21c454803d0ebe) (w 0x1684110809b0ec2 0x2952043c0870b02 0x12fc3af409b88ca 0x1abc0434111807a)) (q (w 0x81e0d4895c810f 0x1ab42d7817f0351 0x257425c84510b1a 0x29ac39b81110a1e) (w 0x1b9c20a80870eda 0xf601e875f0442 0x1c84576845b049d 0xf43b580ff0ec2))) (q (q (w 0x104c1e984090366 0x1d84243803d0ed6 0x21e01e876b01fe 0x1dac2ef841d0961) (w 0x215429340ff807a 0x1dac20e85df01fe 0x4462a580ff807a 0x21c3af886905cd)) (q (w 0x164088870708ce 0xf43b580ff0ec2 0x3fc3b080590bb2 0x154207fc03d0ed6) (w 0x21a466383a70766 0x1dac2ec80ff0a1e 0x21c3af82e7007a 0x1645a38760810f)))) (q (q (q (w 0xf601e876b010e 0x16603480d102a1 0xd7a043c2130569 0x105c07fc94d02aa) (w 0x20a2088c02f06ea 0xf0201bc42d006e 0xbc5c141518916 0x12c5e341558d9e)) (q (w 0x1fbc1f78bfa82ff 0x1c3a687e509ca 0x13bc3e541a98b5a 0x11640d487c30367) (w 0x1bf20d4c5dd02fe 0x5fc38c421382fe 0x5fc0b7821282ff 0x5fe0d482d3000e))) (q (q (w 0x5fc3e184a50365 0x146c5ef833c82ff 0x116420f83d90236 0x5fc08581db052e) (w 0x5fe27787708237 0x25940d4c16f0e31 0x225436786fd078a 0x11642ee86ad0e76)) (q (w 0x107c0a98bd48367 0x6ce34287e50366 0x6cc109c6850f95 0xc4c5b6411b8236) (w 0x25c11a88290c2a 0x46a001c2670006 0xb9c109411b82fe 0x13d401e417f8236))))) (q (q (q (q (w 0x46e0bf811b0367 0x1eda0bfc06505cd 0x84e01e806100b6 0x30e2110c0d30511) (w 0xa5437281cb0132 0x8d613482e08133 0xa5400284cb0561 0x24842d0423d861a)) (q (w 0xa2621e803c849f 0x27742fa87eb15e9 0xc9c380428b902a 0xc5419b423d847a) (w 0xa2a159c5730563 0x18f4583842d0626 0xa2e13386a30d36 0x58a0d8c0ab0361))) (q (q (w 0x1bc2021c67f0086 0x15c428682d782f2 0x6ca170c6850f82 0x207417087cb06a6) (w 0xf2194c50d05cf 0xd743e841f583ea 0xd1627a84ef007a 0x66a0d1c1a30079)) (q (w 0x1eda1a9c0bb04ea 0x1b3a077c0ef01f2 0x17401e435d8786 0xd9e13884ac80bb) (w 0x220c40a824f1591 0xdae06484a2849f 0x27f20f8c1f10079 0xff41bac1b50696)))) (q (q (q (w 0x2234657437d96a6 0xbc3ec84990936 0xc4c18780de874b 0x78c21682a90422) (w 0x63c0f68021036a 0x99c37182c51592 0x1a8c2fd863d005e 0x32bc3ec40df8ae6)) (q (w 0x12a40f142a9805e 0xe9420182a916c6 0x205c37980df0a52 0x1ce43ea8403172e) (w 0xbc3ec85290f46 0x2d5a06fc78f074a 0x136426d834b036a 0xdd415541e381c6))) (q (q (w 0x78c507830d135e 0x1a8c31e852901c6 0x7b2154c6991026 0x10b2189c297028a) (w 0x2b6a0cbc63d032e 0xa8a189c7390626 0xc4c0e185b7019e 0xcb40cb824d052e)) (q (w 0x283c25c830d0fa2 0x14a426587a30ad6 0x1bcc351864d03b2 0x1f641d285730552) (w 0x9941ee4197805e 0x10b41528297028a 0x1f642b986a30c7a 0x2ec19d42a5805e)))))) (q (q (q (q (q (w 0xa5c0a2856d07c2 0x2e1c3e8826f0ace 0x83c152830d13f2 0x136c59f81b50806) (w 0x1bcc0cb84d900ea 0x1d5c2b986a30552 0x1f541d280df0f82 0x1f643c785290e72)) (q (w 0x2b945804075805e 0x123c2028aeb0b82 0x904294802f0fb2 0x158c294891700ea) (w 0xf7a06fc0751362 0x65e03a89b10ac6 0x1a64409858907f9 0x1f040cb846d0ae6))) (q (q (w 0x222440c834b01be 0x1f642948075038e 0x1f6425c8c33005e 0x125c0ab4075805e) (w 0x59c03e8c0681bf 0xe8c348415782d6 0x65e2ae89111626 0xdc105c0210415)) (q (w 0x6fc1794241958a 0xa6413889190572 0x8744458aaa854b 0x321c2e5431384e2) (w 0x3cc06785ba86eb 0xd161a28696874b 0x1cda1d3c03f08a9 0x8a452e8323054a)))) (q (q (q (w 0x9c4044818b072a 0x5e4369418b827a 0x5ec37942298d7e 0xe3c04642a582ee) (w 0xe54211807f0476 0x69c0348b9b0572 0x2ebc068808d860a 0xb7c440885c871f)) (q (w 0x2fc179806f0d2e 0xbfc5cd831d01a2 0x1f6417482e5057a 0xb7a1d9c2710e72) (w 0x1bc4ed885d035e 0x34421482f3077a 0xb9415e82ff1736 0x5e40ed86fd05d2))) (q (q (w 0x62c09e82710766 0x6be1d282a50452 0x76c214808d0d29 0xe3a046c13d04e2) (w 0x3f404681790e72 0xa9411481af0206 0x9ea046c3a504e2 0x1fc08181bf0476)) (q (w 0x6be13883230572 0x57a11dc2710729 0x51c3298aab00ce 0xf2c2ef802f05be) (w 0x340c3874d11da 0x9c408181af0476 0x51e046818b074a 0x160c37a84e70079))))) (q (q (q (q (w 0x3f42148695060a 0x1bf401786f70206 0x62c09e83a504e2 0x6be27286d482bf) (w 0x1a9c36b80d1060a 0x1b6c08180fd005e 0x9c40a3815f02ee 0xef40d740d18316)) (q (w 0xba436b882b1736 0x62c0bb86db005e 0x139c37a414781a2 0x7145cd803d077a) (w 0xb9437b82bd0852 0x76c37e802f05d2 0x4f41d28271028e 0x2320a3c0d10316))) (q (q (w 0x1c422a415f91b2 0x2e6c4c586a517a6 0xf2c3a6807d0b0e 0x69c21d87b6835f) (w 0x7541918b9b05e6 0x51c0af874d035e 0x2360c5808d01a2 0x34638c816f0df9)) (q (w 0x1cc048888105b5 0x4ec0b2848b173e 0x4c5cd81030022 0x1ea008c07d063a) (w 0x9c40088371130e 0x2603e81030012 0x2410d82270121 0x5bc09a807d0796)))) (q (q (q (w 0x2340098b9b06ea 0x261d28099074a 0xdd400488d901a1 0x1c5a004c3a5011a) (w 0x2640b7801189d6 0xba45be80d1007a 0x9c408189890012 0x6a004c3a5011a)) (q (w 0x1ce0ea80fd0846 0x4603980110079 0x1ee0e584f10e29 0x24039803d0022) (w 0x1c42008c08d02de 0xe6c1514073800e 0x5bc00888e900e6 0xe94046837504e2))) (q (q (w 0x461d280990012 0xaf417f850503a5 0xc4a039c02f04e2 0x9c429b8bc70546) (w 0x3f434a8423005e 0x344004837500e6 0x1ce1d2808d0022 0xb8c03580251321)) (q (w 0xc4c4458b9b0872 0x2463828271043a 0x9c415e82ff03a5 0x2f0401780908277) (w 0x2f1c282802f0276 0x344039816f026a 0x2341ba80090022 0x1ec38b4009874a)))))))) (q (q (q (q (q (q (q (w 0x5bc14c803d09d6 0xe94004825901a2 0x96404c80d08023 0x4600883a50012) (w 0x2412c80990df9 0xa640d94073874a 0x162046c00900f7 0x2460ab898b0272)) (q (w 0xbcc02c83a70f6d 0x2445e9807114b2 0x9c416083c717a2 0x2f440a740918796) (w 0x97c2c38a0502b2 0xc8c5cd82f300de 0x2ef404840998796 0x2f4a02cc09900b2))) (q (q (w 0x50403f8a4500e2 0x7da048c3cb05e6 0xf1c0408bbd10da 0xf2c22f8bd117a6) (w 0x4b405f814c826b 0x24409a8059017f 0x96404686db0132 0x1cc0bb80110012)) (q (w 0x96403d874c8023 0x2dea008c0090022 0x443ec8c330396 0x96414c807302f2) (w 0x1c3c640098012 0x11f4241837a8023 0x1ce1bf863e80b3 0x2c643db84e90d1d)))) (q (q (q (w 0x1edc349833880f7 0x110415b408d9632 0x19e403d82ed09b6 0x1edc47f86730312) (w 0xcfc26185071632 0x634208805913e6 0x195a02cc08d0672 0x13bc3db407b8bae)) (q (w 0x1643318b19011b 0x177c29e855080b3 0x23419c8205005e 0x198c1c8838906da) (w 0x2afa046c5b30686 0x27fa048c74d005e 0x1a4c3db409989ca 0x1d541a186630132))) (q (q (w 0x2361a48339011a 0x1a6c3a0881515c5 0xce400386730ae6 0x2645a3874c8133) (w 0x23419c80590cf6 0x29c34687b680b3 0x31419c80590eaa 0x1a3a02cc33903b6)) (q (w 0x2c22046c02f09da 0x24433980590ffa 0x19cc02c87fd0cc6 0x26627786628123) (w 0x26402c833f10a1 0x13940aa41358ce6 0xdcc1b78379026a 0xcfc42886630122))))) (q (q (q (q (w 0xe2a048c67300b2 0x16540fc4135890a 0x4ee24b85d48273 0xd9a0a0c1070b79) (w 0x121c06f41478536 0x536152822881bf 0x25da0a7c5d703cd 0x13e4344415786da)) (q (w 0x57e27c8a0882b3 0xf20c5c58113c5 0x69e2be818d85aa 0xf20d9c25b0079) (w 0x67401e41d584ba 0x5160a2803c833b 0xf20f3c2cb0079 0x77c01e41f784c2))) (q (q (w 0x7e612b803c83bf 0xf2102c2550079 0x19401e41e583ca 0x18e031803c80cb) (w 0xf2030c0610079 0x68401e405b80b6 0x8a6164803c8343 0xf211dc2990079)) (q (w 0x70401e41bf837e 0x70e0e1803c8383 0xf20e3c1c70079 0x69401e419f833e) (w 0x7860f0803c834b 0xf20f4c1e90079 0xa5c01e41c5838a 0x12e025803c84ab)))) (q (q (q (w 0xf20f6c1ed0079 0x7cc01e41eb83d6 0xf60f7803c83e7 0x74a0e8c1d903a1) (w 0x7640d641d383b2 0x19e0ec8066835b 0x4220f7c1d90585 0x764163410983b2)) (q (w 0x104455a80d883b3 0x68c26242579122 0x1104497887284b3 0x19e40e382ed0d06) (w 0x13a434787e309ba 0x135c2628507031e 0xdcc1bc833d0676 0xcfc02c82590122))) (q (q (w 0x79c15d425b89ea 0x99434181411736 0x1ac42fd8281056a 0x174c33c85810b3e) (w 0xfd412c88cd0122 0x63c26082250a0e 0xcfc12d87b7098a 0x96c0aa84ed00b2)) (q (w 0x5561b9837906de 0x89620d818d0af5 0x1e2a12dc4e50cc5 0x141c37185730aba) (w 0x1a6c2208af484bb 0x554212857307d6 0xcf40c780590132 0x5560c387b70122)))))) (q (q (q (q (q (w 0xa1a0c3c2590cc5 0x972130caf51196 0x16426284c1031e 0x97604c8091067e) (w 0x141c2d188cb0a69 0x2054130818f098e 0x9ee11f81d084c3 0xcfc02c84ef030d)) (q (w 0x2c3a0c3c25d09ea 0x166402c8781031a 0xde41b7833d0122 0x42c0c387b703b6) (w 0x61c04687b683b7 0x24ec06241db83b6 0xf4c02c8b7501b2 0x262062c1db0d2a))) (q (q (w 0x16424f8155098a 0x76c06287b7067e 0xf4c02c8256818b 0x316062869703b6) (w 0x1eda0aac56f0ae5 0x2c42208155162e 0x24406c801b07e6 0x95e0ed869500b2)) (q (w 0x1a5425b83cb1445 0x38411c425d83b6 0x80c53a81590196 0x9742eb86790316) (w 0x166c1c3855f04d2 0x20bc1418287042e 0x19342fd85351026 0x15cc351869b0d32)))) (q (q (q (w 0x2ac58b87b702aa 0xcbc12b845b07e6 0x76c34a80590cbe 0x32e062867b0122) (w 0x19e40c5804f02b1 0xe1c353826906ee 0x5dc1418287042e 0x18342fd8535105e)) (q (w 0x1a8c34d86990c9a 0x197c19781550ae6 0x19ec0ed86950122 0x32c20e87b7018a) (w 0x624479868e809f 0x9841e6833d100e 0x17ec34d833f00b2 0x15cc34c88130d46))) (q (q (w 0x19ec20e87b70122 0x11b404c80cb018a 0x10743db83cf0966 0x262070c0cb018a) (w 0xefc1e2808f04c2 0x1a8c2fd833f00b2 0x1edc04885730d36 0xbd204cc0cb083a)) (q (w 0x1a6c40a858109de 0x130433141898d16 0xe1c059818913e2 0x16044c982090a0e) (w 0x26407085d70cf2 0x1a6c34c88151026 0x164197804f0ae6 0x1a5424f8091067e))))) (q (q (q (q (w 0x32c20e87b703b6 0x552027c0c50cf6 0x110422d801b0162 0x32c20e87b7009e) (w 0x6e04881db0d2a 0x1a5c0ed81790d29 0x79c2bc401b8036 0x23412c825a809f)) (q (w 0x1a3c00d833f00b2 0x61c02cc7b7005e 0x9b411b8196811b 0x2c4c4f882a70556) (w 0x2642048c581062a 0xf204cc06903ee 0x29ea062c1f7038e 0xf2065c1c5039e))) (q (q (w 0x38660f81d5033e 0x305c27a80490082 0x1d4406589ab0b62 0x41c3a880e08083) (w 0x3864d2808c8197 0x382013c02703d2 0x307a070c22900c6 0x32c083802712de)) (q (w 0x12e426d83af1236 0x26ac2d88c1709ea 0x8a45a140278ea2 0x6cc03080948197) (w 0x714046406b80d6 0x9e020802682ab 0x83a020c1f704fd 0x13220c3c1d503f2)))) (q (q (q (w 0x2f820c4c5110686 0x1f2c20e83eb0ad2 0x2aba0cbc34308ae 0x22343e241cf87a6) (w 0x73c1b6819709d2 0x2a1a0cbc4570686 0x1c942d884d70362 0x6240ab85110346)) (q (w 0xd0c0e7837106da 0x6c627a84e908ae 0x5b20e7c37102ad 0x2742538249048e) (w 0x14242aa85590a7a 0x1c40fb837701b2 0x1bf41b681770db6 0x68c26b8a87078a))) (q (q (w 0x6242888397034a 0x73c3f784ed078a 0xd0c1b8836d0362 0x27620e841f08ae) (w 0x232012c02500cd 0x3665a4812501ee 0x36606c86a50119 0x8c20b6c0070dfd)) (q (w 0xafc15e830d0ad6 0x204c0e384e101b6 0x17404641b1905e 0x3c4075808c839f) (w 0x8c60178c888407 0x91e232834307e5 0x248a124c1a10b2d 0xd7a12bc4b9034a))))))) (q (q (q (q (q (q (w 0x96e1b6838d0a86 0x61a12ec3471191 0x8a406581f304ee 0x9861a382fa8197) (w 0x242134c23711ed 0x1a6431e8815105e 0x15f2048c6a30d36 0xf4c548427f8292)) (q (w 0x3860e380e0852f 0xe4c13a81a30335 0x8c43e8429984aa 0xa6e0c689488463) (w 0x75e0fa81d703e1 0xafc15e85b903e5 0xa960df820e8547 0x1e941928277057e))) (q (q (w 0xb060ea81f4856f 0x4b4097808300b1 0xa6a041c16702d6 0x59e01787d309da) (w 0x3de07b80ed00b1 0xb0e0b384e90fb1 0xcda163c1a30705 0x8a43d18573041a)) (q (w 0x1f6c16187d3038e 0x59c3ec83f50eae 0x234076870c841b 0x832164c05d00c6) (w 0x8360b387d909ea 0x1e3c2b987a30561 0xfd43ab87db041a 0x83616181670fb2)))) (q (q (q (w 0xfe2161c1c703e5 0x136a165c3fb073e 0x71c65242d5838e 0xb7c16481f285bf) (w 0xb260b387d90452 0x13bc3e98b630fa1 0x1f740b387d909d2 0x18c1a242df841a)) (q (w 0x33c0b387d900ba 0x6844fa811c85d3 0x7d40c78bc9019e 0x10a176c1670fb2) (w 0xc340b98713025a 0x2344fa86d3085a 0x174031806505d2 0x1a8c31e81b505da))) (q (q (w 0xba60b387d90ae6 0x39c145813f0415 0x2f2456488e304de 0xb7c0da82e904aa) (w 0x15cc351863d0bf6 0x42c3ea82c90f1e 0x59c3ec87570fb6 0x36c021413f87ea)) (q (w 0x112c0978adb11c6 0x1a8c31e81730e26 0x8343ee87390ae6 0x6d436981670fb2) (w 0x1e3c07982b68087 0x1ce40f281df0086 0x482021c20d0fba 0x7c4031803b13ea))))) (q (q (q (q (w 0x2b240c780ab15b6 0x1c4c21b812f1792 0x15cc35185fb02e6 0x8343ee839d0f1e) (w 0x10c36981670fb2 0x1ce40c381f703f2 0xc6201dc13f03aa 0xf445f783650596)) (q (w 0x1f6c10687a30bc6 0xfd40b387d90eae 0x2dc3ea86230cb6 0x9bc31182a10c06) (w 0x1a8c08587d5032a 0x1a64409869b102a 0x59c3ec8bc90042 0x1f445b18ca483bf))) (q (q (w 0xa0c326832d03be 0x5cc35185fb04ce 0x8a43c786d3049a 0x9540b387d90ae6) (w 0x7dc0fc80430076 0x4fc0ea8739030e 0x1f6427a820d0fba 0xe1c0ac403b82ce)) (q (w 0x4fe0e388f28087 0x1bc0b3c05b14c1 0x1b644c580590366 0x79615181f083bf) (w 0x93615c82e303d9 0x7d2137c901050d 0x70401f820f028a 0xa860e18bce8517)))) (q (q (q (w 0x3c00a80190119 0x5622e844d001f 0x6b200cc4831035 0x231c5d240338066) (w 0x7b215bc5291146 0x2274007428b8516 0xb2620889630956 0x130a165c19f12dd)) (q (w 0x6a16fc51d033e 0x552174c05d00c6 0xba20aac2a3033a 0x51416d419d84f2) (w 0x3b405d82e484f3 0x8ec16c82788177 0xa8e01d87c084f3 0xb660bc80090dd5))) (q (q (w 0xa2c0fa80630119 0x31c225829d03f2 0xa2e0d1825506a6 0x3a16dc25507c9) (w 0x4ce2eb81330b22 0x187a176c081001d 0x7f4095858504da 0x4ae12986290c1e)) (q (w 0x5c00680130119 0x23ac0ac8534801b 0x304410f800e8027 0x1a6c2508b06802f) (w 0x204c31e81990072 0x2f2401082670d32 0x15cc35185fb1592 0x7f60a282c08333)))))) (q (q (q (q (q (w 0x79210fc2a30de5 0x71c07d822901c2 0xb0a129c4b9055e 0x3b418f82e9030e) (w 0x20641148ac10572 0x3a160c529038e 0x3ac17442c38926 0x6cc04a42f5824e)) (q (w 0x158c4f6409580de 0x70c0f941b38542 0x5f42ff41f383f2 0x1a8c31e80b70482) (w 0x5f600180210ae6 0x2f245648199032a 0x61c28c42ff815e 0x123420188471462))) (q (q (w 0xc162eb89570a52 0x238205ac0b5041d 0x25a406c431384e6 0x2d8c442827a81b3) (w 0x5e079801684f7 0x175c4ab875d001d 0x9045e443198a52 0x114400742419592)) (q (w 0x295c3408b31063b 0x52c096801a863f 0x1194038805b00c2 0xa5200dc1f7118a) (w 0x1c40b34325902e 0x59e110800f011a 0xc92110c1a30079 0x1c2a192cca502f2)))) (q (q (q (w 0x1c4020432f82de 0x5d40be8ac88083 0x1a8c2fd863d1792 0x283c15088d482fb) (w 0xce6006852913f2 0x219403cc079001d 0x614179827d0ad6 0x5f213ec089001a)) (q (w 0x1a6c40a87f902f2 0xc7c10884cb0ae6 0x100c10782cb0f7e 0x3419281b30a52) (w 0x100c10782cb195e 0x3419285290366 0x12a40e180b4863f 0x2d60068b630972))) (q (q (w 0x9f45378175195d 0x6cc201820f028a 0xc94294831f016a 0x1f5a0a2c00d07a6) (w 0x32920afc1fb02be 0x6ce0a28b290a2e 0x136c658817900e9 0x6cc29481c716c6)) (q (w 0xb2203ac1451652 0x126427a80750bae 0x51606681da80eb 0xe320d9c2af0529) (w 0x76e1e98415019e 0xba20fdc1c713f9 0x32e0e380cb134a 0x24e46282ed0125))))) (q (q (q (q (w 0x231404983c3001d 0xb7c509427d83ee 0x161c24b8c5a855f 0x3408383c30102) (w 0x84413b82a485db 0x20a152c2bb057e 0x34034806f15b6 0x143c25c82ae8107)) (q (w 0x3406542af801a 0x7dc17681668197 0x5e437e41678db2 0xc7e5868b2505db) (w 0x162192c1750e31 0xcf61e980bd0c2e 0xa5a19fc31f0649 0x2b3c14d85090a86))) (q (q (w 0xbc1e98413146a 0xa5e220831f067e 0x1bf431980c907d9 0x5e418fc3d307ea) (w 0x111c38c8441067f 0x2d7a1a2c2971002 0xd144698a2d031a 0x218412786b686bf)) (q (w 0x6340bc86eb06cb 0x104c469846d03ce 0x342c083d315da 0xc34152897086cf) (w 0xd9c1af42a5801a 0xaea1afc3450882 0x345cd820f04ee 0x5e45b888d284ef)))) (q (q (q (w 0xa5e14b834506be 0xaee5aa81570d9d 0x1bda19fc33f0e31 0x1c521a2c7170192) (w 0x88a1afc6f50192 0x139c1af8223892e 0x2bb41d48a35068a 0xcfc0bc800d005e)) (q (w 0xcfe14b8441088e 0x31721afc4ed052d 0x18cc5ac8acf067a 0xa5c22083f507a6) (w 0x130214bc1790dfa 0x2a0c2b188ff0066 0x2c343f840338a1e 0xd7c14b802f067e))) (q (q (w 0xce2ec8032852f 0xcf658c82230fa1 0xcf42738b190fa5 0x340178aed0752) (w 0x1e3c2c08364867b 0x11b458c81e70fba 0x2bb420988d3145a 0x1dec19e800d07a6)) (q (w 0xcf614b8441161a 0x1b3a164c5dd0591 0x14941e283bf01fe 0xa5c3ec84110996) (w 0x2b3c2f640ff867a 0x110407f87ef090e 0xa5c3ec841107a6 0x23207fc00d067a))))))))) (q (q (q (q (q (q (q (q (w 0x2884007433f80b6 0x1020a7c14f0bae 0x64007404180ca 0x662ee81690d5a) (w 0x5a619e80ff01a1 0xcf414b84870fb1 0x12bc1e586da86bf 0x1064220835f02e6)) (q (w 0x1c6414b87d902d2 0xbc207fc33d01fe 0x1bb41e2800f12ae 0x7a4264407b80f6) (w 0x7a61028b9482d3 0x2c54102c2570119 0xed449e429787a6 0x11f4241820085e3))) (q (q (w 0xcf63178ac88403 0xd7e2328453001d 0x1f621b2ca050d9d 0xe140b3436785da) (w 0x83e006820e82cf 0xbca1b7c00d11a9 0x3417b42f3801a 0xdc600689a085ef)) (q (w 0x1bba19dc00d0675 0x341b94377801a 0xde6006839486e7 0x284a1bdc00d14ed) (w 0x34205437f801a 0xe2600687328707 0x2eda1c5c00d1735 0x3460f438f801a)))) (q (q (q (w 0xe4e0068c548723 0x262a1cac00d1885 0x345cc4397801a 0xe7600684d48737) (w 0x2b6a005c00d0015 0x3459b439f801a 0xe9e00688c0874b 0x2e92171c00d05c5)) (q (w 0x3420643b3801a 0xee60068998876b 0xdaa1adc00d06b5 0x345b9436b801a) (w 0xf060068a36877b 0xb02145c00d0515 0x340ef42c1801a 0x61e006818683bf))) (q (q (w 0x93215bc00d056d 0x34182424d801a 0x11641008018801b 0xb241b340198822) (w 0x2b240868b1a8593 0x18f42fd88e90f32 0x1ec40189930d62 0xd9c07f841108b6)) (q (w 0x34416488010dfa 0x166005805880f7 0x972164c0bd05d1 0x2a2403d40cd819a) (w 0xaec0668058860b 0xfd408586330c2e 0xc943ec405987a6 0xc40d284c4819b))))) (q (q (q (q (w 0x2c14234808d0ad2 0x106407d8483086a 0x8a406543c58452 0x33618280cc8197) (w 0x49409080b905d1 0x190455087b68173 0xc7c58289de860b 0x42c20a808b07a6)) (q (w 0x1ee066807b01ea 0x96a045c13b06e5 0x223a066c3a908ca 0xc5419e824f021a) (w 0x1e4a09dc2670b02 0x3a12dc7d311d2 0x806241820108ae 0x3e61b980f91609))) (q (q (w 0x140c4b088c310bd 0xc543028870863f 0x1dec09d878e867b 0x22fc0f381790fba) (w 0x2c641e9841311a6 0x2c6c04b8ac88277 0x1ac431b85fb171a 0xc544c981bb049e)) (q (w 0x1bac501858104ce 0x234c45f81e716e2 0x1425d83d30826 0x2c64379802f0dee) (w 0x33204bc13b0e02 0x60c55380df0446 0x234c0848179020e 0x25c01783d30826)))) (q (q (q (w 0x25e017809718f2 0x1bd401784e50ded 0x1ea04bc0970276 0x13b412d40cd961a) (w 0x3fc066877b067a 0x1ec04b807b005e 0x1f72066c17901fe 0x5e403d80cd1632)) (q (w 0xbc07f809718f2 0x25e03d8a2d00f6 0x13b4066c22f0fe1 0xbc45f8c8b1842) (w 0x37e4a282250836 0xc7a066c0cd0f25 0x28420d802f0bbe 0x106c41180de8143))) (q (q (w 0x12ba03dc07b012e 0x12e416a409797a6 0xdb41df8c9481bf 0x295c5ec83bc81ff) (w 0x4ee109827c8213 0x206421885631471 0xc9c4fe818389b6 0x7243674223838e)) (q (w 0x274641422597a6 0x116407f8225113a 0x54c3f780d10bba 0xd9c03d87cb1002) (w 0x116c0c2814e813b 0x165411382ce81ff 0x53e47d843f0bd2 0x25446b8bbd071d)))))) (q (q (q (q (q (w 0x2b40ae812a82a7 0x212c1198883102a 0xc5451f815b0c6e 0x160413380e306ae) (w 0x1b640a7813a815b 0x62c312412b8156 0x192c4758703042e 0x220c2fa8535105e)) (q (w 0x9bc30486070c16 0x1ac0ef4225821e 0x89406d806b872e 0x11e405687990256) (w 0x1f2c3fa87b508ee 0x11b404e859900f6 0xd9c1e580d1027a 0x4ae37e81770db6))) (q (q (w 0x77e1e585d716c1 0x1343cc809902a5 0x200c23b812b015a 0x5dc36d83cb03be) (w 0x1bf403d87cb0fea 0x4f4236809d06ce 0x13b4117412b81a2 0x264c397859e82a7)) (q (w 0x31ec1cb42278b02 0x2ea4033422f822e 0x24c040807d0d9e 0x8bc12f892d0456) (w 0x1664055845b029e 0x5dc36d83cb08da 0x54c3cc836701a2 0x24e37e809d0256)))) (q (q (q (w 0xa409880770d9d 0x94033822b0296 0x1bc040899117a2 0x6bc012c25f125a) (w 0x24c11280db072e 0x1b6c1e581530f32 0x1ed423c80d102ee 0xd9c03d87cb0fea)) (q (w 0x1bf402b846d013a 0x3012014c12b03de 0x200c068807783be 0x11b41b386fd0052) (w 0x2ef410980988053 0x1b64109409381fa 0x24c0358bd3118a 0x5dc36d83cb03ee))) (q (q (w 0x1ec3e587fb0f32 0x344014809d0dfa 0x123403b406b86ce 0x1bf4035880300ef) (w 0x4a035c0d106ce 0xa1c1c38be90326 0x17d429a882f0322 0x26630486071106)) (q (w 0x74a012c3cb0049 0x333c15f8bd305fa 0x6bc012838b072e 0x264087412b8796) (w 0x2ac22d814a8133 0x2964107812f0132 0x40c5de802500d2 0x1b6c1e5812b01b6))))) (q (q (q (q (w 0x1fec3cc80d102ee 0xd9c37e807b0f96 0x1ac0f78029013a 0xd9c03b86fc804b) (w 0x9606880251006 0x2540498481072d 0x1fec3cc80d104fa 0xa404e807b0f96)) (q (w 0x1541e58057009a 0xa61b386fd004a 0x3444628bf716c1 0x7dc01488030bae) (w 0x13402a80570796 0x9637e8367004a 0x232014c1c70721 0x119c08440578db2))) (q (q (w 0x22dc1d8804480d7 0x1de174811c808b 0xd8a049c49d0735 0x18ac3288867003e) (w 0x7e18a834f1682 0x25613386c31155 0x6f430d868709ed 0xf40c7801f012a)) (q (w 0xfc41a083490976 0x8fc03483bb07aa 0x8b40f488d704fa 0xe6c02080650126) (w 0x42c0bd86db03ee 0x39c07280db08e6 0x200406484670a9e 0x1f2c24f81750e32)))) (q (q (q (w 0x7e012880300f6 0x5fc0ff81ad12b9 0x474233839b1542 0x5ec36d403d8192) (w 0x7643f7803d0083 0x5d438c801f0bf2 0x1f2c012854f01b6 0x1ec4008803053e)) (q (w 0x42c133831501d2 0x1f2c4018473004a 0x8a40d8401f80f6 0xaf40ce81e4807b) (w 0x512049c229038e 0x26603e8095817a 0x8a407986d900ed 0x28641fb40778192))) (q (q (w 0x20bc409834b008a 0x27602f8c72808b 0xd9205eca1f06bd 0x10fc08b825f118a) (w 0x2c8a074c0250192 0x119c1cd41098646 0x2f605e80e8821f 0x83c03e812f02c5)) (q (w 0x1a403787b70716 0x274084810f017a 0x1b6c07980c90db2 0x7c3cc802502f6) (w 0x5d438c849f00f6 0x8e1e18022803f 0x940c2806504f9 0x1b6c0ba8719003e))))))) (q (q (q (q (q (q (w 0x28141af406f82f6 0xc1446f82450772 0x2f2041c0c90106 0x1b6c012805f00d2) (w 0x5d438c806b02f6 0x11940a5405f803e 0x20c0968bd900e2 0x190402f8bcd0f6e)) (q (w 0x1c6400f80250192 0x7640bd86db02ea 0x17c02b406b80de 0x5c1e4807112fe) (w 0x1c64035801f064e 0x940bd86db02ea 0x1d1404c8574802f 0x7e20f81f700ca))) (q (q (w 0x2bfc44e89c91819 0x12ba02bc41f0bae 0x7c0b080810ed2 0xf2c0fb80650e8a) (w 0x1f6420f81730db6 0x12ba00fc025002e 0xb45e9843f181a 0xd3422d841f0182)) (q (w 0x28c174402d8192 0x107c0168bcd128e 0x1c6401280170fb2 0xb24631401f803e) (w 0x17e20f82291336 0x9400f80170fb2 0x2541288c70803f 0x76409281210156)))) (q (q (q (w 0x1f6420f8799003e 0x27a035c025002e 0x18dc4008883102a 0x9438c8b11112a) (w 0x1be13380170fb2 0x36c03781d906d5 0x1f643cc801f00d6 0x1f62035c025002e)) (q (w 0x15e012801700ae 0x92035c06b1006 0x1be00b87d9083e 0x1b6a038cc5d003d) (w 0x55c508408382e6 0xf2c3f080970133 0x1c4041806f003e 0x1be00b87d90e32))) (q (q (w 0x4a40c582350d21 0x1934417899d0422 0x1aa4186838b02ca 0x122c1e380810d62) (w 0x11043b489930732 0x160404180f300de 0x1c4265847f1002 0x9403d87cb1006)) (q (w 0x1c6403580170fb2 0x1be04783ec80d7 0x17c202bc05700d5 0xb4257814f077e) (w 0x225420f834d0192 0x9400b87d900ae 0x120404c8070804b 0x5c3ec801f17a6))))) (q (q (q (q (w 0x7c22d8024803f 0x5e00b87d900ae 0x1f3200fc50d0de1 0xbd405c402585c2) (w 0x32402bc18d005b 0xd14210805680d7 0x15e09e802f0dee 0x1fec23b81770159)) (q (w 0x1a421f827c80e3 0x44c00b406980c2 0x55413b408380f6 0x25e0fb81f50212) (w 0x25c030c061067d 0x14cc1e18360812f 0x9f4007807f00b6 0x7dc2e681c9072a))) (q (q (w 0x1b4c236877b08ce 0x5dc1fe80710e26 0x38c03d834f02de 0x11843ea802f0fa6) (w 0x18ec32a863d0d7a 0x26600b808306ae 0xf0204fc1790fa5 0x2b642d852f0aa6)) (q (w 0x182c0c28be704f9 0x2b243188375029a 0x155a05cc0e30216 0x6c007852f0786) (w 0x1c4c0a6818503ee 0x2e405580b102f2 0x264041810b177e 0xe9c297831c8037)))) (q (q (q (w 0x32f204cca57143a 0xc2c00b401b8036 0x6e00b804f0036 0x2c63cd82430ef5) (w 0x5bc3ea80710f1d 0x177c2ec80b102f2 0x2efc00b80830036 0x5c00d85df0ba6)) (q (w 0x7600e808c80e3 0x25c5d780d300d1 0x42c1ba814d0db2 0x5e403d807103ce) (w 0x5c00d85df0ba6 0x1a65a387d28037 0x1c600b802f02f2 0x119c4da83010065))) (q (q (w 0xce28780170bb2 0x6e00d84ed00e1 0x15c038c1750e2d 0x15e00b801b005e) (w 0x69a016c0c90059 0x274415a40838842 0x18ac058c2670506 0x5d45a080e501ce)) (q (w 0x2e623983150a9e 0x20c380804f0dd6 0x6c00f8057002e 0x5d438d40bd80f6) (w 0x1bfc5b88421005a 0xb600b85d90036 0x1ec00d80b9003d 0x1c2c210806a8173)))))) (q (q (q (q (q (w 0x5c0ba80b90dd6 0xa6c380406b8036 0x6c02b801700d6 0x2dc081801c80d7) (w 0x1804152828704d6 0x190c32c821702ba 0x203c221815f10d6 0x167c1c084750316)) (q (w 0x205433e86bb1326 0x204c32a864d0bf6 0x79c002866d0cce 0x6c00f8473002e) (w 0x53200ec58100f6 0x127c1fe80db012e 0x7204bc473069e 0x1b8436c809709ca))) (q (q (w 0x79c37c870102ea 0x2f4016806b1296 0x6c00f8057002e 0x13c375401d80f6) (w 0x19a406c402d8106 0x13e0798a8f061a 0x31e202bc30d0cd5 0x6c00e8017005e)) (q (w 0xfcc4eb8a6680d7 0xcc233811f104e 0x5d406d8717068a 0x176436887930a9e) (w 0x1ec00d801f003a 0x5c017806b0842 0x13c1a28c648067 0xcc06687f1059a)))) (q (q (q (w 0x7c239801d005e 0x1ac210807b0036 0x322c00e84ed002e 0x7600b802f003a) (w 0xce017829b0ded 0x295c04c86390585 0x321a027c0170ba6 0x144c26480ad030a)) (q (w 0x75427286f5033e 0xcc236847b06e2 0x6c00e85d30106 0x404007406b802e) (w 0xa9c0c7830d0312 0x19b4315863d056a 0x7c00b83fd099e 0x25e133807b0036))) (q (q (w 0x9f428380ad02d1 0x156c35f859f03ee 0x204c358880702f6 0x39c058862b0bf6) (w 0x139437a809701ca 0x1ac0ba86e1030a 0xb402786ff153e 0x1ec00f8033069e)) (q (w 0x6c00e85d30106 0x16fc046402d802e 0xbc45086f68067 0x5c00e85d30036) (w 0x87a00ec02d09da 0x5c03d801b168e 0x6e27a8017803a 0x201200ec7250fe1))))) (q (q (q (q (w 0x2a743c8402d800e 0x5dc36b404f8f26 0x1ee277801680d7 0x1f12041c1f703d9) (w 0x1e204bc7f300ea 0x2e3203cc3850602 0x99c18a80dd006e 0x59c03540998c7a)) (q (w 0x5bc38b80990f26 0x5c2b986a309de 0x5c2d887c50f56 0x15cc04c86a280d7) (w 0xa8415740ad802e 0x1efc38584b908ce 0x1a8c277816f0132 0x403580170ae6))) (q (q (w 0x2de0ab800e8133 0xa841af820f0272 0x12e4165871b0173 0x1f6c4d5817116aa) (w 0x26603580170132 0x1c4c25c8a0b055d 0x5bc65d81790fa2 0x2640e380271466)) (q (w 0x9e035801709de 0x17da04cc79f0159 0xe4c295820f011e 0x2643c680df1416) (w 0x143c1658aa30686 0x9c3e687c30972 0x9e035801709de 0x29fc2ac858f030d)))) (q (q (q (w 0x2d9400c8a671086 0xb9c2ee8a2708b2 0x121c52482968133 0x2643e689ab0822) (w 0x9e0358027002e 0x1ae3dd802b12b9 0x2b644683ad0fc5 0x162c2e787c30b86)) (q (w 0x1f32035c06b00ea 0x13bc035880500ea 0x9c00b8097002e 0x1ae0e385b4804f) (w 0x14ac48d80490051 0xd5c3cd80df027e 0x15cc351863d0596 0x26ac00b83f5003a))) (q (q (w 0x12600b8027000e 0x12e406f81e30f35 0x204c40285291356 0x15cc351863d0d32) (w 0x12400b83f5003a 0x13d400b8027000e 0x113c05b4027802e 0x1261e5845b02a2)) (q (w 0x2d5425c82cb0171 0x41598016816f 0x142c10440b9804e 0x2e605c8cbc817b) (w 0x844060c4ef02b1 0x29c41c381070052 0xcdc18b83110b3e 0x5e43d187d30f82)))))))) (q (q (q (q (q (q (w 0x205401385810172 0x6c00b85730d36 0x15cc15880268173 0x5dc36540cd802e) (w 0x1e3419785250796 0x33605c8001019a 0x62c2fd86e90181 0x1a6441786a30c9a)) (q (w 0x20542c0859f070e 0x5c53885730d36 0x95c0a0802881a7 0x2fbc11c40d98596) (w 0x189433a844906d2 0xc4406c87c313e2 0x1e7c3e2833702de 0x29c40c5838711d2))) (q (q (w 0x33414f85a70b3e 0x1a8c32680270b02 0x1a64417869b102a 0x2e424f80170ae6) (w 0x34a05cc01709ea 0x15cc35185fb11d6 0x95c5d740cd802e 0x8444f883910fa2)) (q (w 0x2cc3e98971038e 0x1a64409833702f2 0x167c53883870a02 0x32f434d88150b02) (w 0x15cc351863d06ae 0xccc3d140d9802e 0x1a6440980cd01b2 0x89a066c0170ae6)))) (q (q (q (w 0x4342af887b1596 0x34c059897102ba 0x17ec19b816f0622 0x140434c88130d46) (w 0x16042cf8a71070e 0x5c2b9869b102a 0x15c4066849f0662 0x5c05c84f5002e)) (q (w 0x1d43ee4027804e 0x5c0bc80b38f82 0x14941e585da8173 0x343e7816f0e3a) (w 0x13d400b80970172 0x28aa05cc017004e 0x126c24985690972 0x2da415481e30156))) (q (q (w 0x1a6440986a30c7a 0x33629480170ae6 0x1e3a069c18303f5 0x14a40bc80cd0446) (w 0x15c4212809f177e 0x2e41fa8027002e 0x123407f8716819b 0x1b7a06cc7f302de)) (q (w 0xb140bb81b50106 0x15c414f80e311c6 0x15cc351863d004e 0x312041c0170172) (w 0x1e7436c85db00c2 0xac0b7871d0106 0x3401380cd01b2 0x13d401380cd01b2))))) (q (q (q (q (w 0x1c3ed4027802e 0x46008879a80c3 0x9a041c6c90285 0x5a013c01709d2) (w 0x2e601386eb16d2 0x8f414182651401 0x31635185fb002e 0x83c04683db0bed)) (q (w 0x257416f81a50726 0x71c0d980c50dfe 0x12e415085730172 0x1bdc37880171962) (w 0xdc05840b9804e 0x18f418a800302ea 0x1c0437986a30bf6 0x1bc40c086f900ea))) (q (q (w 0x9c00b80b90156 0xa403c88b08163 0x1bac0e381071466 0x1bdc0c086f30162) (w 0x2e405580270de2 0x21e0438aee80f3 0x21c37581070051 0x1e42b940b18422)) (q (w 0x10c2cf4079802e 0x29c419b83170622 0x1403c86ff0b02 0x15cc34d881509de) (w 0x5c37880750e02 0x19342fd80b1004e 0x1d438085730d46 0x9c37b80170de2)))) (q (q (q (w 0x40c07e82048087 0x84405e80290dea 0x1bac18883870182 0xcdc53882090316) (w 0x1bfc37b80050562 0x1a8c3268027097a 0x1a64417869b102a 0xa600b80430ae6)) (q (w 0x1be40be800d0de5 0xa438085730dee 0x34a03cc017004e 0x2c629481c7047a) (w 0x1bd41cf80ad0671 0x2f2403c81950422 0xa438080b10dd6 0x10c1fa84bd0dfe))) (q (q (w 0x13a401380170dee 0x2d541684027802e 0x10e231831c8053 0x9e00b84f5004d) (w 0x1e63f480750f85 0x2b638e80750e21 0x20a058c4451171 0x1a6c40a86a30bf6)) (q (w 0x1c7400687168107 0x2f624680fe8173 0x17ec34d80830025 0x32c40e40138d46) (w 0x5c6508027002e 0xebc5ad80928107 0x9c06f813f04a6 0x1f141e283b4818b)))))) (q (q (q (q (q (w 0x8a404180c50fa6 0xacc3c74083804e 0xca43e640c58166 0x1415940cb8546) (w 0x1efc066c0270216 0x34e00b80750f76 0x1d2c00a8c13001d 0x34c4d585dd0d5a)) (q (w 0x207404180270832 0x5600b8caf002e 0x3282066c0cd002d 0x2e3200ac017002a) (w 0x18f404380370006 0x141c10486b10c9a 0xa04141818f153a 0x42c0028315066a))) (q (q (w 0xe13384bb004e 0xefc043c2b70b85 0x22342eb8197026a 0x32c3e380030f9e) (w 0x5401382a30f1a 0x293406a40038106 0x83c30b8095011a 0x106412b82cb07a6)) (q (w 0x9c25c82a116aa 0x42c00280c50197 0x5c0018015004e 0x63c5dd40c58106) (w 0x1f6c2b9895d0d46 0xc06280cb0f1e 0xe00a8083002e 0x1fc42ee86ad063d)))) (q (q (q (w 0x1f143c98419019a 0x5c00187d3012e 0x24a001c083004e 0x1224043401581e6) (w 0xddc0494083877e 0x17c3df4087804e 0x9c01d8027002e 0x3344d540c58006)) (q (w 0x3140018017000e 0x3b417481f0818b 0x71c16080930056 0x1eea065c0270452) (w 0xec0628017001a 0xdea062c003004e 0x21c2958433011e 0x95c06f813f0126))) (q (q (w 0x1ba043c027083e 0x4c17783430156 0x141c1c3890d1546 0x205418683170b3e) (w 0x29c434d83370882 0x1400885810ae6 0x107c25d83f50216 0x2e32009c017004e)) (q (w 0x1a8c31e80371386 0x4c13383150ae6 0xec0858005010e 0x95c01380030976) (w 0xc62009c017018a 0xba2037c5d70106 0x302c1f6811f07ae 0x14d42d180ab0882))))) (q (q (q (q (w 0x141c2b9869b102a 0x1bc016802b153a 0x5c013841f04ae 0xc062803b0026) (w 0xb240924013804e 0xea015c0270242 0xb6013800300be 0x17e00b80131941)) (q (w 0x1b5c05181730e2d 0x80c08f857505d2 0x2b2435a80ab068e 0x2054016879304ce) (w 0x15cc351869b0bf6 0x107c00e857100be 0xec1fa80170026 0x1e32009c0270006))) (q (q (w 0x48a00ac027002a 0x1efc11480fb01c2 0x10541e98617012a 0xb600b8027002a) (w 0x254005838d0ced 0x254c30b8253074a 0x12e400a841507a6 0x2e013802d04ae)) (q (w 0x83c1b783d711dd 0x221415082cb0676 0x95c065879d0fc6 0x78426140158972) (w 0x141c064811d09be 0x1c2c2918065008a 0x22a45a586cb0412 0x1ac008890d02f6)))) (q (w 0x12e400a85b308e6 0xfd424f802704ae 0x1a6c40a8699105e 0x2c26580130ae6) (w 0x5c3df8015802e 0x5b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1491011),(1,459419944321720360),(2,548888),(3,16979533911),(4,1499188),(5,1040378796546891816),(6,140203236532264),(7,14631420108),(8,963870384137904182),(9,56081535901736),(10,1040457411628277800),(11,983093),(12,139103590686935),(13,434217),(14,1035945570361876582),(15,117655797940248),(17,7637870877608305197201),(18,136903559970902),(19,1245237),(20,1139537714687459543),(21,972878684648546344),(22,1040431573105025064),(23,2040039),(24,7969880750134456926341),(25,1026939472229482628),(26,8449347462419258081413),(27,1396149973036736519),(28,56830784599541309136064328824661385220),(29,123155570753623),(30,1022608294668004303447496777768),(32,136349106503777),(33,16980353230),(36,9445773423162395173009),(37,136901613223976),(39,8707682948089889194038),(40,127008761323727),(41,1062975421308510260),(42,1116971880478351369),(43,1544839684072382558),(44,9150625517982371225720),(45,79723788034088),(46,84121834545192),(48,1008874494372872279),(49,84121834528808),(50,84122371432488),(51,684622468900487209),(52,136904633532512),(54,990910679371456564),(55,140203236565217),(56,126454307012705),(57,262472305979671135590703185948),(58,17114521721),(59,824245053739671592),(60,1026889992394014806),(61,827445),(66,1013423726082072711),(68,10537312308),(69,972895730904744068),(70,9798992004),(72,113945944534679557234941974),(75,1035897191648772182),(76,1139534408903737384),(77,923341288241266833),(78,9150274191577006022776),(79,126458870415385),(80,136904298913945),(82,4685791280266009529418188837019673),(83,17114800353),(84,122060287959187),(86,702630819223224348),(87,309521583406448604964677025821),(88,123315045764145496264917058),(89,1008875593884500054),(90,9408879935013968576552),(91,1040457422433656872),(92,8301737463987246006300),(93,828762947018973236),(94,17114603677),(95,990895282651815988),(96,4464602999982429421612),(97,10000425012),(99,86321931657268),(103,10268876852),(104,136349912072312),(107,10000310324),(119,9150553418602596302968),(123,824242854582845560),(124,65289927305011402011459716),(130,123159664312345),(136,136904298946775),(140,1139541562978214096),(141,139103523578070),(153,140202833707198),(155,986406527840714899),(157,74961444303668561774051368),(163,1040432129505288244),(164,136901614051380),(166,15033630864),(173,4686036005152478371862),(182,684615321202122776),(195,12483698728),(196,15369609380),(204,170161290184088513898860221641761503805464),(205,828760198978109492),(208,90718635196456),(209,125905154768936),(212,136349911810073),(213,125905155432500),(219,74962182358064795186700327),(220,1396172513025081391),(223,100617059360808),(224,96218475716648),(225,127005338427432),(226,100616522227752),(227,127005875298344),(229,127008962437172),(231,689131016531509288),(232,819750800901324841),(235,69520023849405603923410984),(237,118211258556468),(245,6789194543930004275240),(246,828759099600830504),(248,828753601908244520),(249,1040432680737505320),(251,11879456808),(252,11879702568),(254,828757448319205416),(256,1031448024693031127),(257,10268893316),(259,9335115477818055286836),(260,208915733127276),(261,1365185175439756402694),(262,1008890437694128215),(263,12483674284),(265,9150242665829321605160),(266,14020966716627682312237),(268,8744788131264694026292),(270,846777896961876020),(271,123159664394264),(272,8449401510561984184360),(275,7707630123940456252785615486599196),(276,101717107744808),(280,136904500314208),(285,101717106917416),(286,7047480478460130828312),(288,767615916109437416138644619288),(291,1031443075682246804),(292,824242853374230568),(294,57128534202866953104949288),(298,101715093651496),(299,127008962027560),(300,1031448572635545640),(302,1031443076353261701),(304,1031442522436575284),(305,138548733771828),(308,274854729018971232707811794950),(312,12282388532),(313,12550823988),(314,12013690932),(316,1139511322648936488),(317,9408879935012694573097),(319,1153058408301273140),(322,139653412798585),(324,1031427681042202664),(325,1031410636598706216),(326,846777896022474804),(327,103916265316404),(328,123709487816756),(329,633901773380099974109601497140),(330,126454038732824),(332,7969682571959239868456),(334,842263300809064500),(336,127008761045032),(337,123159664861280),(340,113950667378609957139570713),(342,3449161),(344,13909417057456000352311),(349,9150625517982573060216),(355,8449437548705657290792),(357,127008962355240),(361,139100905775156),(363,117657945514070),(364,83569393713204),(365,8449572640197643239464),(366,1116994424628510761),(369,12819341489),(370,828762946817654836),(373,125908243038405),(374,136349643374689),(376,1004416528169443464),(377,103915527053364),(379,139100905914420),(380,972892981387534388),(381,118210654576692),(383,3457034754419935051300495091981119936079921176),(385,120411020042388),(386,5030493191096055084262149191770232),(387,1022418281489924148),(393,1017933926738911284),(397,103365100068916),(400,118208037281844),(402,136349911810145),(405,9371945888628964769934),(412,9408879931164336685096),(425,828752501658509364),(429,8117540254073347932212),(430,9150566960191360868472),(431,14832746653),(437,123707407442073),(442,15033663640),(444,828760199649271860),(446,8377481994372554904779106902286358),(447,9335115471767049961629),(448,114860939934234693262360653),(449,109411407282228),(452,1040455223410622617),(453,12819292332),(462,1153060607593136180),(463,17114325164),(464,93695846661227923003334678),(469,999919528296767623),(473,9408970011955728621740),(475,1076487318427582614),(476,12483698833),(494,828760198978150452),(497,120960708714548),(511,7969961814927749570612),(512,140754468184116),(515,1134989028707237940),(531,16711360564),(533,136904500232278),(565,139100570230836),(596,127008962355252),(617,8449586170244556423220),(625,125906430500916),(638,1031445275443667077),(639,520014102812356786808349774545902649942038),(646,117658012811350),(650,136903627317300),(656,118760410341428),(668,103366442246196),(672,125909249400884),(674,1031425481684066356),(675,123709756219444),(676,124830113842996195069714457),(688,4685936918815998140441),(699,950360687451996212),(713,117655798063190),(718,136903694671924),(722,138546787024920),(725,1139547060468113449),(728,138553901154425),(738,136903559659561),(739,1135044007644086396),(740,140204712960188),(744,707147614802567220),(754,117658012532777),(755,4686036011202611175479),(756,120409140994196),(757,126458199482454),(764,4685936918815998140457),(765,3547445),(776,9408956492909435781240),(779,8523368657784918974599),(785,1819512527802261548),(786,1842030525603495980),(793,119305065381912),(794,3383607),(798,3547447),(806,3547457),(812,14942340130748496445506),(834,16980582625),(840,4095636594410358423596),(850,855785096552194183),(857,3137845),(903,9150409303414520447096),(916,138548666663009),(920,38388006882169101574660118),(926,14093884495994609393686),(931,136349642727448),(932,14093884498192760496175),(952,1139536064412590180),(954,4686035998007800291353),(957,138555176222816),(964,1071983720075542734),(971,38388006895679900456771609),(982,15237402456538739040278),(987,1116972980930379896),(988,140204712960220),(989,139653278580857),(991,125356540370998),(1003,208915598770235),(1009,140203236565190),(1014,1711436585126035507),(1020,25503432811),(1021,4686035996358532849689),(1028,138553902006396),(1033,3383639),(1034,3416445),(1038,125358687854678),(1041,17114800344),(1042,138003475005588),(1047,3383679),(1048,4686035998008136097847),(1049,1720444885033271351),(1062,1148519072331514009),(1063,14093884498192760496183),(1067,3514721),(1069,125908712800453),(1087,833250047327371304),(1090,140203236565127),(1094,1148544913942167758),(1113,1396185707164614694),(1122,923334691171475592),(1131,114360954527880),(1151,139103590695076),(1159,16980582584),(1169,125909249327237),(1171,8781681617762845589669),(1184,16980582553),(1185,972895730300821651),(1191,139104932782233),(1192,122060287959190),(1198,139103724937380),(1204,972878684850667653),(1226,1139534415280095380),(1230,1720444885033402430),(1237,138553766936697),(1239,13909236883231651323929),(1258,1117015317564457080),(1264,1117010915222388856),(1269,210015244501051),(1272,1711436586065633325),(1273,108312969494662),(1281,4686035998005652791334),(1288,136354743648297),(1290,140754602811567),(1293,1026939476390346884),(1308,9408965495159814340742),(1318,1031448024223162516),(1330,1711436584656273485),(1332,1477290084553752584),(1335,125354795540508),(1337,115457101791187840623108118),(1340,139648446742625),(1344,1139534415279980692),(1358,129757876101284),(1359,17114800312),(1361,129757876101316),(1378,544969643463712790),(1393,208923115118717),(1395,136904097587335),(1401,1153045214564941969),(1406,1139548160517439645),(1414,16980582615),(1416,1396185707164614678),(1417,1720444884832075831),(1418,1040453574143393927),(1420,16711950551),(1426,139102650605721),(1429,139653278580839),(1439,130857387704455),(1450,127008962699471),(1459,1031445275443699845),(1461,846763051944411229),(1477,972878684850651159),(1491,1387164214124494893),(1498,15301812327),(1500,126454307168284),(1505,828762948696924326),(1507,139104932864184),(1510,1116976830361927800),(1513,1117016417612955768),(1517,1139548160047980764),(1518,9371945888629166096526),(1549,138553901154345),(1552,126456051449897),(1553,69820152100722944894230553),(1576,127001042673703),(1577,15436906537),(1580,126458870366249),(1582,136354877866025),(1595,126459139260440),(1596,126454038077464),(1601,136354743648359),(1605,139653412798505),(1608,126454307004444),(1618,126458870571104),(1621,126456051998774),(1623,125359358943328),(1624,125354527105048)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2730338 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x8a403b884d14f1 0x4c01681c7004e 0xf43df402d8996 0x9c00a802d08e6) (w 0x132c00985730d32 0x662005c0170016 0x5c013810b015e 0xeb41cf8338802b)) (q (w 0xb63f1888d0596 0xfd425d8015100a 0x1a6c40a87f90016 0x1c26580130ae6) (w 0x42c17f4015802e 0x1a8c2fd863d004e 0xf600b80130ae6 0x20543fc80151356))) (q (q (w 0x132c2b980070d36 0x1f3a00ac00b002e 0x5d405680b7005a 0x5c2658013002a) (w 0x11403d8078808b 0xa0a00ac017002a 0x9c08582810416 0x17e20a8950808b)) (q (w 0x17ec0ba80370089 0x15cc56286a30c7a 0x5c13384cb0026 0x2e00a800b062a) (w 0x18f4013810b0071 0xa0401086991026 0x1a8c2fd82670506 0x299200ac0170ae6)))) (q (q (q (w 0x11bc31286590162 0x54187862308e2 0x6e40cc8ba70482 0x99c013810b000a) (w 0x205435185fb0c7a 0x5c05785730d36 0x1a6c40a87f9007a 0x16c400b80070ae6)) (q (w 0x5600b80070016 0x4c010c4e9002d 0x25a00ac015006f 0x5c005801509d2) (w 0x5d403b8716802b 0x2c01387930026 0x5400b84e90027 0x2c2f38caa802b))) (q (q (w 0x16c401b8015002e 0x5600b80070016 0x8400a829f0025 0x4e00b800b0bd6) (w 0x1e4a00ac4e90039 0x9c08580050562 0x1fc45928716800b 0x2c01381750042)) (q (w 0x13a400140218026 0xfd400b80210007 0x1acc02240218026 0x6ec266815b133a) (w 0x15ca01bc31504ce 0x280c0ba8037000a 0xc01080170016 0x32ac00b801307ea))))) (q (q (q (q (w 0x2c14280170016 0xe00b801300ea 0x3ec11484150055 0xe00980270006) (w 0x1654082eb1329 0x2e2f4809b001d 0x4e3f48a9d0fe5 0x23fa001c01b0005)) (q (w 0xc0d18255060e 0x33c14c80f8802f 0xc13083d3082a 0xf8c02184f50037) (w 0x232010c00304c6 0x9e30b83551286 0x9c3f784ed0035 0xf4c1f1804304c2))) (q (q (w 0x84001894f082a 0xb6a010c00304c6 0x84131800709ea 0x285402140278006) (w 0x173c2e487b905ee 0xc1698afc8057 0xdc1698218806f 0x109a01cc0850006)) (q (w 0x33c00b403d8006 0x2cfc4f940178006 0xb4c1bf80bf0a5a 0x2a8c192800308ce) (w 0x1fbc25c84a912ba 0xc00b85f90a1e 0xc0e58c5c8087 0x5c4a080430f32)))) (q (q (q (w 0x25040158802802f 0x2f3200bc003002e 0x5c286402b80a6 0x13f401c835a802f) (w 0x145408995104a 0x5c151841f08b2 0x840138003019e 0xc4a002c00304c6)) (q (w 0x96442d820f0006 0x12e42548b550542 0x1f342d880178006 0x72c2d8402189ea) (w 0x1439440278022 0x2d41eb80a48073 0xc44287e304ae 0x13a4611801c8087))) (q (q (w 0x1bfc010831507ea 0x1bc2d84045800a 0x11440280390fb6 0xc01083f5004e) (w 0xdc00c83748043 0x68c28788ff0ac6 0x8400cc0050006 0x70402d8220804f)) (q (w 0x5201bc00303f2 0x8401381a312ba 0x81c01440158006 0x52010c0030a1e) (w 0x12c2bd401589ea 0xbc60d40278006 0x200420980270053 0x104c0134039802a)))))) (q (q (q (q (q (w 0x14e06b825c808b 0x317200cc0190071 0x6400a80390042 0xbb200cc039161a) (w 0x462010c015000a 0xa4c42d83bf0a66 0x2f6c1ce85650b1a 0x1f6422c850f0bba)) (q (w 0xc00a88010042 0x9340e28406802b 0x68c1388289058e 0x171a010c0030096) (w 0x1dec01787f10ac2 0x843cd80030096 0x1437f8019004a 0xa400a4019802a))) (q (q (w 0x10041ba40198032 0x1400186850bb2 0x15e2002c019002a 0x1bf200ac0030096) (w 0x10bc1d54019852a 0x9841a9800f011a 0x95400d841507c6 0x68c00b81890032)) (q (w 0xc16d86f08033 0xc2200cc0030032 0x6e001828b0a82 0x5ec08e82130db5) (w 0xc542f3873101b6 0xd4c001825508e6 0x68c00280cf04aa 0x179c37e40218006)))) (q (q (q (w 0x640028021004b 0x7ac02381228043 0xd1c10d808d00ba 0xd4c17c82730612) (w 0xa342bb819b06d6 0x16640678255083e 0xa600181a3000a 0x13a437b8ae31539)) (q (w 0x68c2b9869b102a 0xa437e8003000a 0x641fa8021043e 0x13d402c8c5c8033) (w 0x1742010c0190bca 0x23141ae40298006 0xcac5ee813111ae 0x6ac01a403982ca))) (q (q (w 0x2dac3f640358006 0x6dc283812f1166 0xbc41ac85510772 0xa7c00583c3076e) (w 0x16642d9849f0bc2 0x137c1dd8a68808f 0x73446b81dd0682 0xbcc19684c50a5a)) (q (w 0xa7c01c8047051e 0x12e418a80050b66 0xd4046807d060a 0xc0678029013a) (w 0x17e40ba87ef0e32 0x193431e8815055a 0x1adc35c86db01b6 0x179c0bd87310d7a))))) (q (q (q (q (w 0x142398315109e 0x2d9c59f835a806b 0xc25c841f08b6 0x15340158bdc8073) (w 0x5cc36d80810046 0xe438c8bd3096a 0x1fbc25c852b0952 0x16cc14f83bf09da)) (q (w 0x33c5268547001e 0x13d401a820d083e 0x1d1c00c80210006 0x9d409b40198032) (w 0xa34139801a8043 0x95400dc3dd060e 0x33c00285990346 0xae27a80238006))) (q (q (w 0x98430880ef0811 0x7c31983d303b6 0x6ac49140358006 0x2f340b540398006) (w 0x22341d683b10072 0x1fbc25c87e304f6 0xfd4401829f09da 0x8c0158803006a)) (q (w 0xb414a40238032 0x1bf400c870100ea 0x8c37e84f50046 0x9d4061819a8033) (w 0x5e400b87d28047 0xae00c810509d2 0x1dd427485490fa5 0xb600285730d32)))) (q (q (q (w 0x329201ac1790031 0xb401a87dd0086 0xae01583f50032 0x2b414880bd0f9d) (w 0x8b4348402d8006 0xb2c283820f0fae 0x22414e87c5153a 0xc0d180050522)) (q (w 0x1c4400b8bb88087 0x8541d184e90086 0x160418a88331626 0x2054351864d005a) (w 0x15cc34c882f0d36 0x64015816f000a 0xb60018052802f 0x13ec136835104d1))) (q (q (w 0x2c443d682150556 0x160427483151626 0x1a8c31e864d01c6 0x1a64417869b102a) (w 0xc344d740438ae6 0x1fc26f824b0696 0x144c29f820f0386 0x1b7c00987f30092)) (q (w 0x22414e80bd030e 0x4e00181a30976 0x5dc009816f0171 0x142b9804309d2) (w 0x4e0158019002e 0x5e00980350fb1 0x13402a81f70441 0x6a400c402b8006))))))) (q (q (q (q (q (q (w 0x4c3e580170522 0xc01140358006 0xc5409988028047 0x17a409d4043861a) (w 0x11e00180890636 0x1cc423c8477044d 0x3440b780bd1006 0x1fd4085829f0002)) (q (w 0xd3c3d686a9093e 0x6401a800501c6 0x5c0d181890086 0xd8a024c0030026) (w 0x1aa432885a300e6 0xac26f834b0f5a 0x11c29f82f30386 0x5bc36d845b15e6))) (q (q (w 0x11e423b817701a2 0x200c1a0873108da 0x2a7403784c50a0e 0x10c02487ef0972) (w 0xa7c00080050312 0x38c3fa81a30216 0x127c00c8013006a 0x13d4000c003002e)) (q (w 0x5e27680008027 0x103c1c180210119 0xe424889e1162a 0xc25c83d30576) (w 0x4c3e580170fde 0xfc1ac84de802f 0xecc493402180ce 0x29451c80230a42)))) (q (q (q (w 0x1f8c13d82dd00a2 0xe43ba8803110a 0xa7c00284a90a56 0x427687ef0972) (w 0x10941238303001e 0x42c00b83f5093e 0xc04480130032 0x136c46b81d0801f)) (q (w 0x863c48b3f0042 0x14b429582f30015 0x5dc36d83cb0042 0xe4044810b053e) (w 0x3c3ec83f50972 0x6400b84ed0fde 0x6a400180130002 0x6a000c0130032))) (q (q (w 0x142cc80cf10fe 0xa52005c0030346 0xc00586eb0396 0xb62005c00109ea) (w 0x2c000878f0216 0x8243ce400b8006 0x32ac027806f0a0e 0x15cc34d881509d2)) (q (w 0x1400084bb0346 0x2e27a80030016 0x7b40f882e30d49 0x3e00181c50476) (w 0xa240118545011a 0xc13881a30476 0x1eda005c00b09ea 0xa240118545001e))))) (q (q (q (q (w 0x1e6413881a30476 0x13b4001800b0002 0x43cc81cb0fde 0x31e2000c0030016) (w 0x114001802f0a2a 0x2a4046400b8002 0x3e088820115ce 0x42b8800b003d)) (q (w 0xc84045835e8017 0x1c400183d300da 0x1140178c5909da 0x3c0008413005a) (w 0x3e0008413005a 0x2009c0270001 0x5e00780130b8a 0x400b841d0209))) (q (q (w 0xbca005c00b001e 0xf41ba814d006e 0x138c0d18023011a 0x107400180010096) (w 0x12c00981a309a6 0x1cc2007c0030002 0x17e437b81491716 0x11cc18a802f0112)) (q (w 0x17e403840138006 0x31e2009c02f0026 0x4c10f85df04fe 0x5e00183f5005e) (w 0x1e5c01784ed00d1 0x14000800f002e 0x87a00bc3150016 0x661fa86f70bf2)))) (q (q (q (w 0x107400c879718b1 0xbc00280170842 0xc54007800b0002 0x208c2138700800b) (w 0x2e00280030002 0xbc005842118f1 0x3a005c00f0002 0x322c053809f09da)) (q (w 0x140078001005e 0xbc61040058016 0x2400780050002 0x18c0eb40018006) (w 0x179c0b64005811a 0x3e00180888017 0x9ca00bc00304e1 0xc172401b8006))) (q (q (w 0x8e00182fa8043 0xde2015c00305ed 0xc10e402d8006 0xde00183fe806b) (w 0x145201cc0030521 0xc29c403d8006 0x10e001859c807f 0x11aa023c0030b49)) (q (w 0xc06340498006 0x13e00180ce809b 0x952025c0030095 0xc0a340518006) (w 0x15600181a080a7 0x8ea004c0030011 0xc05d40598006 0x19e001827880b7)))))) (q (q (q (q (q (w 0x922034c00303f9 0xc0ed406b8006 0x562ef80148007 0x200200dc01b041d) (w 0x2cc3ec406d8ef6 0x14201dc6f30076 0x1be0008cb109ea 0x105407a80311435)) (q (w 0x41e9804f0046 0x8e000806f1962 0xc07a89d500bd 0x2072001c0230dfa) (w 0x5e4001801f0002 0x1f640008cae8007 0xd404640038006 0x6fc0e2802b007e))) (q (q (w 0x5c033838b057e 0x18c0e7402380b2 0x114001402b823a 0xd627287928063) (w 0xfe00180010855 0xfa022c1bf1785 0xbc40440318062 0x5d4648403f8002)) (q (w 0x19e118800280bf 0x5e437a84e70ded 0xc4017803d0002 0xc600080670006) (w 0xc428682d70f81 0x11a001c0030ae2 0x43f280070bce 0x14400586fc8063)))) (q (q (q (w 0x1c6422388308017 0xc2728030807b 0xc92018c0030ac2 0xc0058049000e) (w 0x6c0164049808e 0x10200dc1f300d2 0x1fbc01e801b00ca 0x12401280030bce)) (q (w 0x5e401880030016 0x1e00380468017 0x1e6403580f70045 0xc02380070dfa) (w 0x16c04640078016 0x1f7c3c8805300d6 0x8e277800100a2 0x5c02c823d0571))) (q (q (w 0x8c37b86eb038e 0x4641402389d2 0x15403181f0804b 0x1fbc0e382bd0e1e) (w 0x1e640288017004a 0x2c00380230dfa 0x243c01f400782f2 0x31da005c0070096)) (q (w 0x401780270842 0x2c0018775000e 0xff402b82b88047 0xd3c01680db037e) (w 0x1f7c3c880170042 0xd2007c001001e 0x11cc007802d008a 0x8400b80348043))))) (q (q (q (q (w 0x11cc025802f001e 0x40ba8714801f 0xc017800f00be 0x1e011800b000e) (w 0x11c00085ab0005 0x302005c179000e 0x243c8820913e2 0x215c3a489eb0702)) (q (w 0x1a643508815105e 0x11cc2f385730d36 0x3e00085810006 0x1c00780011421) (w 0x250463b400b8016 0x4005802f008e 0x108400c400f82f2 0x4e01780030026))) (q (q (w 0xbc21080431841 0xbc003801318ee 0x5e4000800f0016 0x1f943b887e6800f) (w 0x8c43ec400b8002 0x4003800300c2 0x1eb41d08090801f 0x1f4407183150e7a)) (q (w 0x1a8c31e83f5043e 0x1c2b98699105e 0x1e3a001c0010006 0x1c00780030012) (w 0x400382308007 0xe00380030fb2 0x1f92003c0011769 0xc3e180071632)))) (q (q (q (w 0x13d404c40078002 0x1f7c01787e50006 0x43f38001000e 0x1f7c276804a800f) (w 0xfd4005802f178e 0x400187e7000e 0x2e5da87e4800f 0xc3e186f50142)) (q (w 0x1441c4400f8002 0x3c3ef84f50006 0xc37a80a10fca 0x1c52007c0010f86) (w 0xc3e1803902de 0x1e42007c001001e 0x18c10140138012 0x14400bc121024e))) (q (q (w 0x660278003083e 0x8627a80010dea 0x8dc268826d0d21 0x8541558b1108f2) (w 0x38c3fd89af1626 0x18f43268581062a 0x20bc34d88150d46 0x3c01085730d32)) (q (w 0x1e0008013000e 0x1074276804b0af9 0xbc3ef80030bbe 0x400387e50002) (w 0x3e0008cb0800f 0xdc0928969039d 0xc20c805101ea 0x13c4000881d0027)))))))) (q (q (q (q (q (w 0x860008cb1000e 0x4c011c4f3000d 0x4c58c86fc8027 0x4e0018021003e) (w 0xa00fc4ef000d 0x7c00981a90072 0x1c2c980031632 0x1446584013803e)) (q (w 0x13c00b401f8002 0x3c0018017883e 0x6437e400f803e 0x152400e400f801e) (w 0x29cc15589af09a2 0xfd400880e3062a 0x1a6441786a30c7a 0xc5427f80908023))) (q (q (w 0x20bc351863d01c6 0x1c00985730d32 0x4c2b980110f7e 0x4600780090002) (w 0x1fd424f86a9044d 0xc09e88010f6a 0xaac628899c8033 0x7631a882f0f5a)) (q (w 0x11dc00e80190351 0x663f787fb08f2 0x38c00c84e5000d 0x46c0364007862a) (w 0x41fa8003093e 0x642cc80068033 0x1e009800f0022 0x4400380090f31)))) (q (q (q (w 0x8c00180150046 0x1e02880168007 0x3e02580510df9 0x2e27280010015) (w 0x4602680290055 0x400184ef00f1 0x400187ba8027 0x3ac02a8004802b)) (q (w 0x144008820301e2 0xcc08a8010800b 0x4600d806300ba 0x14000804f00a2) (w 0x4658800114de 0xec0038cb0800b 0xc000800502ea 0x5e405e87d2800b))) (q (q (w 0x11b41be40078e2e 0x38c34c88130552 0x542b9800b000e 0x140b780050026) (w 0x42002c0010f7e 0x1fbc37e804f001e 0xc9400080050016 0x1fba003c179000a)) (q (w 0x1f64401800b001a 0x240018005000e 0x40018b2a800b 0xc002802f0fe6) (w 0xc0258a9e8007 0x1627a8003800a 0xbc0008c530005 0x45088002800f))))) (w 0x5000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h32 h36 h44 h52 h58 h59 h64 h79 h100 h106 h120 h122 h123
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2730338 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4165,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1062 85),Z2205,Z3417⟩,⟨(R u79 Z335 79),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u79 Z2412 79),Z3762⟩,⟨Z554,Z1546,(R u101 (R u85 Z2742 85) 101),Z3939⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1908 37),(R u57 Z3106 57),Z4045⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1107 85),(R u106 Z2265 106),Z3521⟩,⟨(R u65 Z443 65),Z1358,(R u16 Z2439 16),Z3863⟩,⟨(R Z614 u80 80),(R u79 Z1595 79),Z2804,Z3982⟩,⟨Z923,(R u37 Z1970 37),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4084⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1167 85),Z2329,Z3591⟩,⟨(R u106 Z492 106),(R Z1393 u123 123),(R (R Z2588 u116 116) u122 122),Z3896⟩,⟨Z705,Z1712,(R u120 Z2888 120),Z4004⟩,⟨Z968,Z2046,Z3247,Z4124⟩⟩,⟨⟨Z179,(R u120 Z1227 120),Z2371,Z3668⟩,⟨Z521,(R Z1470 u30 30),(R Z2646 u123 123),Z3918⟩,⟨(R u79 Z768 79),(R Z1815 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4025⟩,⟨Z1017,(R u106 Z2145 106),(R Z3313 u96 96),Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u85 Z1068 85),(R Z2219 u123 123),Z3433⟩,⟨(R Z349 u69 69),Z1316,Z2416,Z3810⟩,⟨Z558,(R Z1550 u96 96),Z2770,Z3944⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1932 101),(R u57 Z3118 57),Z4051⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1111 85),(R u37 Z2281 37),Z3546⟩,⟨Z455,(R (R Z1365 u28 28) u59 59),Z2472,Z3873⟩,⟨Z618,(R u79 Z1599 79),(R u120 Z2837 120),Z3986⟩,⟨Z927,(R u101 Z1987 101),(R Z3205 u122 122),Z4088⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1171 85),(R Z2351 u42 42),Z3615⟩,⟨(R u106 Z498 106),Z1428,(R (R Z2593 u116 116) u122 122),Z3901⟩,⟨(R Z718 u80 80),(R Z1761 u100 100),(R u120 Z2895 120),Z4008⟩,⟨Z972,(R u120 Z2053 120),(R Z3262 u123 123),Z4128⟩⟩,⟨⟨Z284,(R u57 Z1242 57),Z2375,Z3719⟩,⟨(R Z533 u15 15),(R u85 Z1482 85),(R u52 (R u36 Z2655 36) 52),Z3923⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1879 37),(R u121 Z2942 121),Z4029⟩,⟨Z1029,(R u106 Z2158 106),Z3320,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1076,(R u106 Z2250 106),Z3491⟩,⟨(R Z403 u80 80),Z1328,(R u79 Z2421 79),Z3825⟩,⟨Z594,(R u32 Z1557 32),(R u120 Z2791 120),Z3951⟩,⟨Z894,(R u101 Z1937 101),(R u121 Z3143 121),Z4057⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1131 21),(R u101 Z2307 101),Z3569⟩,⟨Z471,Z1373,(R Z2484 u80 80),Z3879⟩,⟨(R u79 Z648 79),(R u37 (R u1 Z1666 1) 37),(R u120 Z2841 120),Z3992⟩,⟨Z933,(R u101 Z1997 101),(R Z3210 u122 122),Z4092⟩⟩,⟨⟨(R u36 Z151 36),(R u32 Z1199 32),(R u106 Z2361 106),Z3652⟩,⟨Z502,Z1435,Z2613,Z3908⟩,⟨(R Z723 u80 80),(R u36 Z1774 36),(R u120 (R Z2906 u116 116) 120),Z4014⟩,⟨Z983,(R u57 Z2080 57),Z3293,Z4133⟩⟩,⟨⟨Z288,(R u121 Z1265 121),Z2387,Z3742⟩,⟨(R u79 Z543 79),(R u85 Z1493 85),(R u52 Z2662 52),Z3930⟩,⟨(R u16 Z790 16),(R u101 Z1891 101),Z3052,Z4034⟩,⟨(R Z1039 u116 116),(R (R u106 Z2168 106) u122 122),Z3327,Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1103 85),Z2256,Z3505⟩,⟨(R u1 Z421 1),(R Z1338 u122 122),(R u79 Z2427 79),Z3858⟩,⟨Z605,Z1566,(R u120 Z2795 120),Z3958⟩,⟨Z906,Z1958,Z3158,Z4062⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1144 21),(R u101 Z2316 101),Z3575⟩,⟨Z486,(R Z1389 u123 123),(R u121 Z2516 121),Z3883⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1692 65) 101),Z2851,Z4000⟩,⟨Z954,Z2009,(R (R Z3234 u59 59) u64 64),Z4099⟩⟩,⟨⟨Z172,(R u120 Z1218 120),(R u106 Z2367 106),Z3661⟩,⟨Z506,(R Z1442 u96 96),(R (R Z2641 u116 116) u123 123),Z3913⟩,⟨(R u79 Z764 79),Z1810,(R u120 (R Z2911 u116 116) 120),Z4018⟩,⟨Z989,(R u121 Z2102 121),(R u120 Z3301 120),Z4138⟩⟩,⟨⟨Z293,(R u121 Z1277 121),Z2399,Z3755⟩,⟨Z547,Z1536,(R u37 (R u21 Z2710 21) 37),Z3934⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1898 101),(R (R (R Z3100 u116 116) u122 122) u123 123),Z4041⟩,⟨(R u21 Z1045 21),(R (R Z2193 u44 44) u59 59),Z3337,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4166,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1064 85),Z2207,Z3418⟩,⟨(R u79 Z343 79),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2413,Z3763⟩,⟨(R u79 Z555 79),(R Z1547 u96 96),(R u101 (R u85 Z2745 85) 101),Z3941⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1910 37),(R u57 Z3111 57),Z4047⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1108 85),Z2268,Z3524⟩,⟨(R u65 Z446 65),(R Z1362 u28 28),(R (R Z2456 u44 44) u64 64),Z3864⟩,⟨Z615,(R u79 Z1596 79),Z2806,Z3983⟩,⟨Z924,(R u37 Z1972 37),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1168 85),Z2332,Z3596⟩,⟨(R u106 Z495 106),Z1422,(R (R Z2589 u116 116) u122 122),Z3898⟩,⟨Z706,(R u106 Z1755 106),(R u120 Z2889 120),Z4005⟩,⟨Z969,(R u120 Z2047 120),(R Z3258 u123 123),Z4125⟩⟩,⟨⟨Z181,(R Z1229 u96 96),(R u106 Z2372 106),Z3670⟩,⟨Z522,(R u85 Z1475 85),(R u52 Z2649 52),Z3920⟩,⟨(R (R u79 Z771 79) u80 80),(R (R u36 Z1840 36) u44 44),(R u121 Z2939 121),Z4026⟩,⟨Z1018,(R u106 Z2148 106),Z3317,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1069 85),(R Z2220 u123 123),Z3437⟩,⟨Z386,Z1317,(R u79 Z2417 79),Z3816⟩,⟨Z565,(R Z1552 u96 96),Z2771,Z3945⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1933 101),(R u121 Z3132 121),Z4052⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1112 85),(R u37 Z2291 37),Z3563⟩,⟨Z459,(R (R Z1366 u28 28) u59 59),Z2475,Z3874⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1601 u96 96),(R u120 Z2838 120),Z3989⟩,⟨Z929,(R u101 Z1988 101),(R Z3206 u122 122),Z4089⟩⟩,⟨⟨(R u65 Z130 65),Z1180,(R u106 Z2356 106),Z3618⟩,⟨Z499,Z1429,Z2594,Z3902⟩,⟨(R Z719 u80 80),Z1765,(R u120 Z2899 120),Z4011⟩,⟨Z980,(R u120 Z2057 120),(R Z3263 u123 123),Z4130⟩⟩,⟨⟨Z285,(R u57 Z1245 57),Z2379,Z3722⟩,⟨(R u79 Z539 79),(R u85 Z1487 85),(R u52 Z2656 52),Z3924⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z4031⟩,⟨Z1036,(R (R u106 Z2164 106) u122 122),Z3321,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1077 21),(R u106 Z2252 106),Z3495⟩,⟨(R Z404 u80 80),Z1331,(R u79 Z2424 79),Z3833⟩,⟨Z599,(R u32 Z1558 32),(R u120 Z2792 120),Z3952⟩,⟨Z898,(R u101 Z1938 101),(R u121 Z3144 121),Z4058⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1133 21),(R u101 Z2310 101),Z3570⟩,⟨Z473,Z1375,(R Z2485 u80 80),Z3880⟩,⟨Z651,(R u37 (R u1 Z1672 1) 37),(R u120 Z2842 120),Z3997⟩,⟨Z934,(R u101 Z1998 101),Z3211,Z4093⟩⟩,⟨⟨(R u36 Z157 36),(R Z1205 u56 56),(R u106 Z2362 106),Z3653⟩,⟨(R u106 Z503 106),Z1436,(R Z2620 u59 59),Z3909⟩,⟨(R u79 Z761 79),Z1785,(R u120 (R Z2907 u116 116) 120),Z4015⟩,⟨Z985,(R u121 (R u106 Z2093 106) 121),(R u120 Z3295 120),Z4134⟩⟩,⟨⟨Z289,(R u121 Z1268 121),Z2388,Z3747⟩,⟨(R u79 Z544 79),Z1496,(R u52 (R u36 Z2663 36) 52),Z3931⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1894 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4036⟩,⟨(R Z1040 u116 116),(R (R u106 Z2169 106) u122 122),Z3328,Z4153⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1104 85),Z2259,Z3506⟩,⟨(R u65 Z434 65),(R Z1339 u122 122),(R u79 Z2428 79),Z3859⟩,⟨Z611,Z1571,Z2796,Z3959⟩,⟨Z920,(R u37 Z1959 37),Z3166,Z4063⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1156 85),(R u101 Z2317 101),Z3578⟩,⟨Z488,(R Z1390 u123 123),Z2541,Z3885⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1698 65) 101),Z2852,Z4001⟩,⟨Z956,Z2011,(R (R Z3236 u59 59) u64 64),Z4100⟩⟩,⟨⟨Z173,Z1220,(R u106 Z2368 106),Z3663⟩,⟨Z512,(R Z1443 u96 96),(R (R Z2642 u116 116) u123 123),Z3915⟩,⟨(R u79 Z765 79),Z1811,(R u57 Z2924 57),Z4020⟩,⟨Z990,(R u121 Z2106 121),Z3302,Z4139⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1280 121),(R Z2406 u15 15),Z3756⟩,⟨Z548,Z1543,(R u37 (R u21 Z2716 21) 37),Z3935⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4042⟩,⟨(R u21 Z1046 21),(R (R Z2194 u44 44) u59 59),Z3339,Z4159⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4167,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1065 85),Z2214,Z3424⟩,⟨(R u79 Z344 79),(R (R Z1312 u28 28) u58 58),Z2414,Z3784⟩,⟨(R u79 Z556 79),(R Z1548 u96 96),(R u101 (R u85 Z2746 85) 101),Z3942⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1911 37),(R u57 Z3112 57),Z4048⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1109 85),(R Z2274 u100 100),Z3525⟩,⟨(R u65 Z449 65),(R (R Z1363 u28 28) u59 59),Z2464,Z3866⟩,⟨(R Z616 u80 80),Z1597,Z2823,Z3984⟩,⟨Z925,(R u101 Z1985 101),Z3198,Z4086⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1169 85),Z2343,Z3613⟩,⟨Z496,Z1423,(R (R Z2591 u116 116) u122 122),Z3899⟩,⟨Z707,(R u106 Z1756 106),(R u120 Z2893 120),Z4006⟩,⟨Z970,(R u120 Z2051 120),(R Z3259 u123 123),Z4126⟩⟩,⟨⟨Z184,Z1235,(R u106 Z2373 106),Z3716⟩,⟨Z528,(R u85 Z1478 85),(R u52 (R u36 Z2650 36) 52),Z3921⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1873 37),(R u121 Z2940 121),Z4027⟩,⟨Z1020,(R u106 Z2152 106),Z3318,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1073 85),(R Z2221 u123 123),Z3439⟩,⟨(R Z400 u80 80),Z1319,(R u79 Z2418 79),Z3820⟩,⟨(R u16 Z566 16),Z1553,(R Z2776 u56 56),Z3947⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1934 101),(R u121 Z3137 121),Z4055⟩⟩,⟨⟨(R u65 Z68 65),Z1129,Z2299,Z3564⟩,⟨Z462,Z1369,Z2482,Z3875⟩,⟨(R u79 Z645 79),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u120 Z2839 120),Z3990⟩,⟨Z930,(R u101 Z1995 101),(R Z3207 u122 122),Z4090⟩⟩,⟨⟨Z141,Z1182,Z2358,Z3619⟩,⟨(R u106 Z500 106),Z1430,(R u52 Z2601 52),Z3904⟩,⟨(R Z720 u80 80),(R u36 Z1770 36),(R u120 Z2900 120),Z4012⟩,⟨Z981,Z2064,Z3291,Z4131⟩⟩,⟨⟨Z286,(R u57 Z1248 57),Z2382,Z3724⟩,⟨Z541,(R u85 Z1488 85),(R u52 (R u36 Z2657 36) 52),Z3926⟩,⟨(R u79 Z776 79),(R u101 Z1889 101),(R u121 Z2944 121),Z4032⟩,⟨(R Z1037 u116 116),(R (R u106 Z2166 106) u122 122),Z3322,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1080 21),(R u106 Z2253 106),Z3500⟩,⟨(R Z405 u80 80),(R Z1336 u122 122),Z2425,Z3835⟩,⟨Z600,(R u32 Z1560 32),(R u120 Z2793 120),Z3953⟩,⟨Z901,(R u101 Z1939 101),(R u121 Z3150 121),Z4059⟩⟩,⟨⟨Z87,(R u21 Z1140 21),(R u101 Z2311 101),Z3572⟩,⟨Z476,Z1378,(R Z2486 u80 80),Z3881⟩,⟨(R u79 Z656 79),(R u37 (R u1 Z1677 1) 37),Z2849,Z3998⟩,⟨Z936,(R u101 Z1999 101),(R (R Z3232 u59 59) u64 64),Z4097⟩⟩,⟨⟨(R u36 Z159 36),Z1214,Z2365,Z3654⟩,⟨(R u106 Z504 106),Z1440,Z2636,Z3910⟩,⟨(R u79 Z762 79),Z1808,(R u120 (R Z2908 u116 116) 120),Z4016⟩,⟨Z986,(R u121 (R u106 Z2096 106) 121),Z3296,Z4135⟩⟩,⟨⟨Z290,(R u121 Z1271 121),Z2390,Z3749⟩,⟨(R u79 Z545 79),Z1532,(R u52 (R u36 Z2667 36) 52),Z3932⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1895 101),Z3097,Z4037⟩,⟨(R Z1041 u116 116),Z2170,Z3331,Z4156⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1105 85),(R u106 Z2261 106),Z3517⟩,⟨(R u65 Z437 65),(R Z1340 u122 122),Z2429,Z3860⟩,⟨(R Z612 u80 80),(R u79 Z1591 79),Z2797,Z3960⟩,⟨Z921,(R u37 Z1961 37),(R (R Z3179 u58 58) u64 64),Z4064⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1157 85),(R u101 Z2320 101),Z3579⟩,⟨(R u106 Z489 106),(R Z1391 u123 123),Z2577,Z3886⟩,⟨Z671,(R u101 (R u65 Z1703 65) 101),Z2858,Z4002⟩,⟨Z959,(R u36 Z2022 36),Z3240,Z4101⟩⟩,⟨⟨Z175,(R u120 Z1221 120),Z2369,Z3665⟩,⟨Z515,(R Z1445 u96 96),(R (R Z2644 u116 116) u123 123),Z3916⟩,⟨(R u79 Z766 79),(R Z1813 u100 100),(R u57 Z2925 57),Z4021⟩,⟨(R u52 Z1008 52),(R u121 Z2109 121),(R u120 Z3304 120),Z4140⟩⟩,⟨⟨(R u79 Z331 79),Z1282,Z2409,Z3758⟩,⟨(R u79 Z550 79),Z1544,(R u37 (R u21 Z2720 21) 37),Z3937⟩,⟨Z830,Z1905,(R (R Z3104 u116 116) u122 122),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z2195 u44 44) u59 59),Z3341,Z4160⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1066 85),(R Z2217 u123 123),Z3432⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u28 28) u30 30) u58 58),(R u79 Z2415 79),Z3800⟩,⟨(R u79 Z557 79),(R Z1549 u96 96),Z2753,Z3943⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1913 37),(R u57 Z3117 57),Z4049⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1110 85),(R u37 Z2278 37),Z3545⟩,⟨(R u65 Z450 65),(R (R Z1364 u28 28) u59 59),Z2467,Z3868⟩,⟨(R Z617 u80 80),(R u79 Z1598 79),(R Z2829 u56 56),Z3985⟩,⟨Z926,(R u101 Z1986 101),Z3199,Z4087⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1170 85),Z2345,Z3614⟩,⟨Z497,Z1424,(R Z2592 u122 122),Z3900⟩,⟨Z714,(R u106 Z1758 106),(R u120 Z2894 120),Z4007⟩,⟨Z971,Z2052,(R Z3260 u123 123),Z4127⟩⟩,⟨⟨(R Z191 u100 100),(R u57 Z1239 57),(R u106 Z2374 106),Z3718⟩,⟨Z532,(R u85 Z1481 85),(R u52 Z2651 52),Z3922⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1875 37),(R u121 Z2941 121),Z4028⟩,⟨Z1026,(R u106 Z2154 106),Z3319,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 (R Z1075 u69 69) 85),(R Z2222 u123 123),Z3443⟩,⟨(R Z401 u80 80),Z1325,Z2420,Z3823⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1554 32),(R u120 Z2790 120),Z3948⟩,⟨Z883,(R u101 Z1936 101),(R u121 Z3138 121),Z4056⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1130 21),(R u101 Z2304 101),Z3566⟩,⟨Z465,Z1372,(R Z2483 u80 80),Z3876⟩,⟨(R u79 Z647 79),Z1659,(R u120 Z2840 120),Z3991⟩,⟨Z932,(R u101 Z1996 101),(R Z3209 u122 122),Z4091⟩⟩,⟨⟨(R u36 Z150 36),(R u32 Z1187 32),Z2359,Z3620⟩,⟨(R u106 Z501 106),Z1434,(R u52 Z2604 52),Z3905⟩,⟨(R Z721 u80 80),(R u36 Z1773 36),(R u120 Z2901 120),Z4013⟩,⟨Z982,(R u57 Z2076 57),(R u120 Z3292 120),Z4132⟩⟩,⟨⟨Z287,(R u57 Z1251 57),Z2383,Z3737⟩,⟨Z542,(R u85 Z1490 85),(R u52 (R u36 Z2661 36) 52),Z3927⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 Z1890 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4033⟩,⟨(R Z1038 u116 116),(R (R u106 Z2167 106) u122 122),Z3325,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1083 21),Z2255,Z3501⟩,⟨(R u1 Z408 1),(R Z1337 u122 122),(R u79 Z2426 79),Z3854⟩,⟨Z601,(R u32 Z1562 32),(R u120 Z2794 120),Z3954⟩,⟨Z903,Z1957,Z3155,Z4060⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1142 21),(R u101 Z2313 101),Z3574⟩,⟨(R Z481 u42 42),Z1384,(R Z2487 u80 80),Z3882⟩,⟨(R u79 Z657 79),(R u37 (R u1 Z1678 1) 37),Z2850,Z3999⟩,⟨Z945,(R u101 Z2000 101),(R (R Z3233 u59 59) u64 64),Z4098⟩⟩,⟨⟨(R u36 Z161 36),(R u120 Z1215 120),(R u106 Z2366 106),Z3658⟩,⟨(R u106 Z505 106),(R Z1441 u96 96),Z2639,Z3911⟩,⟨(R u79 Z763 79),Z1809,(R u120 (R Z2910 u116 116) 120),Z4017⟩,⟨Z988,(R u121 (R u106 Z2100 106) 121),(R u120 Z3298 120),Z4136⟩⟩,⟨⟨Z291,(R u121 Z1274 121),Z2394,Z3752⟩,⟨Z546,Z1533,(R (R u52 Z2669 52) u56 56),Z3933⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1896 101),(R (R (R Z3099 u116 116) u122 122) u123 123),Z4040⟩,⟨(R u21 Z1044 21),(R (R Z2191 u44 44) u59 59),Z3333,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1106 85),(R u106 Z2262 106),Z3519⟩,⟨(R u65 Z440 65),Z1341,Z2435,Z3861⟩,⟨(R Z613 u80 80),Z1592,Z2798,Z3981⟩,⟨Z922,(R u37 Z1969 37),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4083⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1166 85),Z2325,Z3589⟩,⟨Z491,(R Z1392 u123 123),Z2586,Z3895⟩,⟨(R u16 Z684 16),(R u101 (R u65 Z1704 65) 101),(R u120 Z2887 120),Z4003⟩,⟨Z967,(R u120 Z2045 120),Z3246,Z4102⟩⟩,⟨⟨Z178,(R u120 Z1224 120),Z2370,Z3666⟩,⟨Z520,(R Z1446 u96 96),(R (R Z2645 u116 116) u123 123),Z3917⟩,⟨(R u79 Z767 79),(R Z1814 u100 100),(R u57 Z2928 57),Z4024⟩,⟨Z1016,(R u106 Z2144 106),(R u120 Z3307 120),Z4141⟩⟩,⟨⟨(R u79 Z334 79),Z1288,Z2411,Z3760⟩,⟨(R u79 Z551 79),Z1545,(R u101 (R u85 Z2736 85) 101),Z3938⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1907 37),Z3105,Z4044⟩,⟨(R u85 Z1060 85),Z2201,Z3412,Z4161⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
