import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2598599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1736788) (lf 57349) (lf 57349)) (lf 126455515504774) (lf 1646665) (lf 69826572574767)) (node (lf 92919001325703) (lf 1450033) (lf 53331750412305) (lf 2056315)) (node (lf 46731190542357) (lf 106115288604825) (lf 999917328870719638) (lf 3309863)) (node (lf 6107144219) (lf 69823350956091) (lf 15101313232) (lf 3187075))) (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 792726454291169416) (lf 110514207752328) (lf 1080995317645164718)) (node (lf 95117487743109) (lf 91882494582086001678942224) (lf 123709085573265) (lf 8389500989)) (node (lf 117110136283283) (lf 8254873627) (lf 6510305365) (lf 3309885)) (node (lf 103914654638229) (lf 4362584112) (lf 1892455) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 126458199326806) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 893005) (lf 132507124760752)) (node (lf 360297316978098184) (lf 8855301943827497320616) (lf 1728595) (lf 1148555359906676926)) (node (lf 1677910035) (lf 35738221977629) (lf 12839366270349736509468) (lf 3244363)) (node (lf 123705863938193) (lf 14295834821) (lf 66528037642343) (lf 92369446043676))) (node (node (lf 40134925950983) (lf 3288719375) (lf 7449862223) (lf 1859795)) (node (lf 10403094675) (lf 29140413874196) (lf 5704818709) (lf 3244303)) (node (lf 1677885448) (lf 106115557138605) (lf 69825364418639) (lf 3318163)) (node (lf 12148088997) (lf 56630687883271) (lf 1639378441399271468) (lf 123156577386536)))) (node (node (node (node (lf 1106053) (lf 1966192) (lf 1106053) (lf 1106053)) (lf 26940786663433) (lf 57729796874311) (lf 13503584177088541343790)) (node (lf 92918464454789) (lf 35737416622097) (lf 62128917192777) (lf 8523833403)) (node (lf 29139004465157) (lf 864792845361676440) (lf 9076798001593970114710) (lf 3244331)) (node (lf 120407060603027) (lf 8523341883) (lf 123709957996704) (lf 3342715))) (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 385069) (lf 745549) (lf 62129856946225)) (node (lf 918828891648401540) (lf 132503030849705) (lf 114912724066449) (lf 16980590780)) (node (lf 99516071190661) (lf 16845873339) (lf 6107602973) (lf 3178821)) (node (lf 846763051944411276) (lf 869299194305118384) (lf 61029808136231) (lf 92369177608216))) (node (node (node (lf 13355786375) (lf 126458870415456) (lf 13355786375) (lf 13355786375)) (lf 11879686309) (lf 14027432077) (lf 1007667)) (node (lf 7674566190327676371080) (lf 1378133375302656018) (lf 6107619411) (lf 3187075)) (node (lf 47830433718279) (lf 68723839311901) (lf 53332690034775) (lf 3178833)) (node (lf 123708011454617) (lf 13758931077) (lf 66527500754985) (lf 109961632350236))) (node (node (lf 40133852209157) (lf 7449468967) (lf 14966989007) (lf 17114800375)) (node (lf 12013756563) (lf 103915996881045) (lf 14295908500) (lf 3277077)) (node (lf 101715094462601) (lf 139101174472877) (lf 123710025195735) (lf 3342691)) (node (lf 810742502202318980) (lf 118211393167559) (lf 139104396091597) (lf 1474612)))) (node (node (node (node (lf 1409359877) (lf 109964048269376) (lf 1409359877) (lf 1409359877)) (lf 468400752277372936) (lf 468414498119122952) (lf 140203907735759)) (node (lf 110512261111941) (lf 62125695672361) (lf 101553901350691461298487368) (lf 16980599003)) (node (lf 83417800140907063963435012) (lf 1531963) (lf 1007707) (lf 3178801)) (node (lf 1286173) (lf 140200686117039) (lf 1892579) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 117661971955796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1433773) (lf 1794253) (lf 4169459615997977296944)) (node (lf 9961593105863934074886) (lf 97318390276241) (lf 132506252353737) (lf 69826438225983)) (node (lf 117108525670533) (lf 16845856923) (lf 6510256157) (lf 3342661)) (node (lf 6375858199) (lf 869298094524989600) (lf 495453140528185382) (lf 109961363914776))) (node (node (node (lf 11208417415) (lf 131956831289446) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 1062963875027648652) (lf 67076786634802)) (node (lf 1204243) (lf 102266662445202) (lf 14698586323) (lf 3260675)) (node (lf 118207768879239) (lf 68723570745373) (lf 69825498701911) (lf 3342673)) (node (lf 1351717) (lf 47834058006599) (lf 62129453998121) (lf 126454307012636))) (node (node (lf 40134926016521) (lf 11879702671) (lf 13893165199) (lf 17114783959)) (node (lf 15944596496403) (lf 846776247694688404) (lf 1761367) (lf 3178789)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 140202833862863) (lf 3309933)) (node (lf 56627600613383) (lf 118210990497927) (lf 16980484269) (lf 123157382692916)))) (node (node (node (node (lf 2483200005) (lf 126456722931776) (lf 2483200005) (lf 2483200005)) (lf 101716705222821) (lf 114912455614601) (lf 140203773452463)) (node (lf 110512261243017) (lf 62126769446953) (lf 123709085573321) (lf 16846119099)) (node (lf 99516071190675) (lf 8254890043) (lf 16846151899) (lf 3309875)) (node (lf 4093878293) (lf 35738289143856) (lf 15839543460) (lf 116557896908816))) (node (node (node (lf 4764803079) (lf 136353669906516) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 5436448837) (lf 132507124990160)) (node (lf 113261375774854) (lf 106114751733905) (lf 8265082710607389065360) (lf 69826371108926)) (node (lf 7822122132367603810436) (lf 68723839311931) (lf 8389304397) (lf 3293511)) (node (lf 88521223381137) (lf 1459208065542299652) (lf 1071983720075411622) (lf 126454038577176))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 7449747535) (lf 2023603)) (node (lf 3422740499) (lf 29140480991253) (lf 14698569875) (lf 3178761)) (node (lf 13745439023113) (lf 139101174472891) (lf 8523620447) (lf 3244381)) (node (lf 1315079681447600132) (lf 47833655336967) (lf 68727060930605) (lf 98967321215016))) (node (node (lf 79791760605864921497911300) (lf 16040452263) (lf 1712209) (lf 16712122552)) (node (lf 46731190509587) (lf 136902151184565) (lf 47834259308566) (lf 3326245)) (node (lf 828750302635278472) (lf 9298023808194401632412) (lf 1144036915530088654) (lf 3285391)) (node (lf 127005338443943) (lf 127007486173319) (lf 69826572574823) (lf 138550545711156))))) (node (node (node (node (node (lf 155653) (lf 1753174) (lf 155653) (lf 155653)) (lf 1384489) (lf 44535120453701) (lf 69826438291535)) (node (lf 110511187370119) (lf 35737416622121) (lf 53331750395977) (lf 8523849851)) (node (lf 29138736029701) (lf 136902151184553) (lf 1108007568553951382) (lf 3326247)) (node (lf 6107389979) (lf 4362592303) (lf 123709957996704) (lf 3219847))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 828755251310133384) (lf 114362699792520) (lf 1144046262788145326)) (node (lf 95118293082253) (lf 91882494649641645491191824) (lf 132505178595473) (lf 68727664902204)) (node (lf 86321931657349) (lf 4501284810151336230938) (lf 8389402715) (lf 3326269)) (node (lf 103914386137229) (lf 4362567728) (lf 61029942616135) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 131955757547606) (lf 9597689991) (lf 9597689991)) (lf 7315234853) (lf 630797) (lf 132506990543024)) (node (lf 360314359609671692) (lf 1466419) (lf 5839167571) (lf 1148553160883421374)) (node (lf 47830433718291) (lf 68723839311925) (lf 12839492374438240419868) (lf 3260747)) (node (lf 123708011454621) (lf 117111478853765) (lf 62129454243913) (lf 98966515908636))) (node (node (lf 13745036271621) (lf 7449485359) (lf 7449731087) (lf 1859763)) (node (lf 12013707411) (lf 32988905898004) (lf 46734747664404) (lf 3293455)) (node (lf 88520954929301) (lf 106115557138589) (lf 6376054863) (lf 3162467)) (node (lf 11342749829) (lf 12027664488512367419398) (lf 16980517101) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 2031736) (lf 1204357) (lf 1204357)) (lf 26940786647049) (lf 44535120453641) (lf 140203907735783)) (node (lf 110510650499205) (lf 62126769446959) (lf 53331750363153) (lf 8255135803)) (node (lf 46731190509573) (lf 1116998273120764072) (lf 1794139) (lf 3260715)) (node (lf 120409073885339) (lf 8523341871) (lf 15101198496) (lf 83572547584016))) (node (node (node (lf 11074183301) (lf 131954818023496) (lf 11074183301) (lf 11074183301)) (lf 483373) (lf 745551) (lf 62129856716849)) (node (lf 918828892453707908) (lf 106114751783057) (lf 132506252353741) (lf 139105000063164)) (node (lf 117108257235077) (lf 12819325083) (lf 8389353501) (lf 3227973)) (node (lf 846764701413179532) (lf 869299194305118368) (lf 495453140528414790) (lf 98966247473176))) (node (node (node (lf 10134610055) (lf 131956428636256) (lf 10134610055) (lf 10134610055)) (lf 12685025453) (lf 15906480325) (lf 811091)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 5839151123) (lf 3195139)) (node (lf 5838659603) (lf 33538661785629) (lf 69825498701915) (lf 3211601)) (node (lf 123708011454609) (lf 14295801989) (lf 57731273269289) (lf 116558702215196))) (node (node (lf 40134925950981) (lf 7449600047) (lf 16040730831) (lf 16712130791)) (node (lf 14161240211) (lf 846777897163571364) (lf 117112082825364) (lf 3326229)) (node (lf 88520954912905) (lf 139101174472861) (lf 140202833862875) (lf 3178861)) (node (lf 1368103) (lf 127007486189767) (lf 139104396091565) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 468400752277356552) (lf 468418346611163144) (lf 140203907735727)) (node (lf 92919001391241) (lf 35737416605713) (lf 101553310987325458780586000) (lf 16980598971)) (node (lf 83418980732527781374738436) (lf 4228358203) (lf 745499) (lf 3211569)) (node (lf 33537051025429) (lf 105565935583406) (lf 15906660549) (lf 1179664))) (node (node (node (lf 1105927) (lf 123159530176596) (lf 1105927) (lf 1105927)) (lf 1532077) (lf 1794255) (lf 508967238012370992)) (node (lf 96216999387271) (lf 132503030833321) (lf 123709085524113) (lf 69827176546398)) (node (lf 117110136348821) (lf 1548349) (lf 8389402701) (lf 3162439)) (node (lf 34086605471758) (lf 1613893) (lf 131407143297191) (lf 116558433779736))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 1695823) (lf 2056439)) (node (lf 1543675923) (lf 1482805) (lf 14295916691) (lf 3293443)) (node (lf 83573018345606) (lf 95509714830349899919622172) (lf 6510338135) (lf 3277139)) (node (lf 29140078370853) (lf 56630151028807) (lf 66527500509225) (lf 131951865233436))) (node (node (lf 40134926082057) (lf 16040468655) (lf 16040845519) (lf 16577781975)) (node (lf 29138736029715) (lf 846777897163456660) (lf 52232641372183) (lf 3227941)) (node (lf 720660063086346376) (lf 139100905906333) (lf 140202699612375) (lf 3342701)) (node (lf 1324083581899038726) (lf 127007083520135) (lf 15906480301) (lf 126455917625396)))) (node (node (node (node (lf 4630683653) (lf 131954281152576) (lf 4630683653) (lf 4630683653)) (lf 101716168319113) (lf 114362699792580) (lf 131407143362735)) (node (lf 7379382255801213173892) (lf 62125695639569) (lf 132505178595529) (lf 1144052860663316666)) (node (lf 117108257235091) (lf 4228341811) (lf 14698569883) (lf 3178813)) (node (lf 270231922305826828) (lf 35738289143856) (lf 15168209060) (lf 117657408552976))) (node (node (node (lf 4764852231) (lf 138552693194836) (lf 4764852231) (lf 4764852231)) (lf 3288703013) (lf 663629) (lf 132507124990128)) (node (lf 9346855575561) (lf 132504104607913) (lf 8855378520966094717072) (lf 1148555360443678942)) (node (lf 7822230218758660702340) (lf 33539064504349) (lf 5704884253) (lf 3342663)) (node (lf 106113677893785) (lf 1459212463857246212) (lf 1108012517094375590) (lf 131951596797976))) (node (node (node (lf 13745036271623) (lf 139654889193596) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 6375989319) (lf 2056419)) (node (lf 5570224147) (lf 33538661720085) (lf 981902380739747986) (lf 3211529)) (node (lf 1677901844) (lf 103916399665309) (lf 69825364451415) (lf 3277149)) (node (lf 99517413531813) (lf 56629748359175) (lf 62129722466349) (lf 1376296))) (node (node (lf 84122371432583) (lf 12819226767) (lf 53331750412361) (lf 16712122552)) (node (lf 46732801122323) (lf 101716973658265) (lf 51682885550102) (lf 3162407)) (node (lf 828750302635262088) (lf 9298010295745849426076) (lf 1843297) (lf 3309935)) (node (lf 127004935774343) (lf 127008023044231) (lf 62129856897103) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 1835104) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 57729259987013) (lf 69826438291503)) (node (lf 110512261111943) (lf 26941189333009) (lf 62127843418185) (lf 8389615675)) (node (lf 46730922074117) (lf 136902151184537) (lf 1108003719927611542) (lf 3162411)) (node (lf 10404369013426366930962) (lf 69823350956079) (lf 15101313184) (lf 3277179))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 828759099802173576) (lf 114362699776136) (lf 1144045712428351662)) (node (lf 112710479126669) (lf 106114751783081) (lf 123709085556937) (lf 16980590828)) (node (lf 99516339658901) (lf 12819341499) (lf 6510305309) (lf 3244351)) (node (lf 720662262378037388) (lf 106115557171377) (lf 61029808365639) (lf 139647641436176))) (node (node (node (lf 10134560903) (lf 138552827412566) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 14027432133) (lf 1007715)) (node (lf 360314359609655304) (lf 3959857203) (lf 6107603027) (lf 9408965512754617893054)) (node (lf 1677910023) (lf 35738221912093) (lf 12839492371139302883356) (lf 3293515)) (node (lf 106113677861009) (lf 13490495621) (lf 62129454243881) (lf 1277980))) (node (node (lf 40133315338245) (lf 4228243495) (lf 4058707078566841466894) (lf 1728691)) (node (lf 10403111059) (lf 103916265447589) (lf 117112149942421) (lf 3326223)) (node (lf 101715094462613) (lf 139101174472885) (lf 8523604055) (lf 3228003)) (node (lf 12148121765) (lf 12027736546106405347334) (lf 16175177933) (lf 131952670539816)))) (node (node (node (node (lf 1204359) (lf 2064508) (lf 1204359) (lf 1204359)) (lf 468400752277372964) (lf 44535120437257) (lf 132507192058063)) (node (lf 92919001325701) (lf 35737416605737) (lf 62127843385361) (lf 13946306041455445753914)) (node (lf 46732801187861) (lf 1116994424494424216) (lf 778331) (lf 3309867)) (node (lf 102265051635858) (lf 11732696719620923932718) (lf 1859683) (lf 85771570872336))) (node (node (node (lf 13221666949) (lf 138551887888456) (lf 13221666949) (lf 13221666949)) (lf 483375) (lf 181425459019852) (lf 508967238281003088)) (node (lf 1171471) (lf 132504104607919) (lf 123709085556881) (lf 16980476092)) (node (lf 117110136316053) (lf 16845889723) (lf 6510256205) (lf 3260741)) (node (lf 1812127759) (lf 869299194305052832) (lf 495453140528414758) (lf 1245208))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 13758931085) (lf 811059)) (node (lf 7674638256168252850312) (lf 12148170899) (lf 12470404365078758055954) (lf 3227907)) (node (lf 5838659591) (lf 68723570810925) (lf 6510338139) (lf 3244369)) (node (lf 864779649611399312) (lf 954875284611965060) (lf 66528037642313) (lf 117658213859356))) (node (node (lf 22541666230281) (lf 11879702695) (lf 14966972615) (lf 16712130775)) (node (lf 7748434236364146507923) (lf 846777897163571348) (lf 117112082825364) (lf 3244315)) (node (lf 101715631349909) (lf 103915996946589) (lf 123710025162959) (lf 3195245)) (node (lf 25841275035655) (lf 113812943986823) (lf 132507057627309) (lf 109963242962996)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 468418346611146760) (lf 132507191861423)) (node (lf 110511187435657) (lf 62126769446957) (lf 101553901283135817486237712) (lf 17114816731)) (node (lf 83418980840616371454885892) (lf 4094124083) (lf 6376087635) (lf 3244337)) (node (lf 1946378261) (lf 1581121) (lf 15906414757) (lf 105562780467216))) (node (node (node (lf 1543577607) (lf 126458065109076) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 14631420108) (lf 508966138500743216)) (node (lf 113809185431687) (lf 106114751766673) (lf 132506252353681) (lf 69827176546366)) (node (lf 117110136283269) (lf 35738222026805) (lf 6510190621) (lf 3211591)) (node (lf 51681207468046) (lf 46734412161093) (lf 1108016365720846534) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 139653412798566) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 5436465223) (lf 2023651)) (node (lf 3422724115) (lf 33538661834789) (lf 14698602707) (lf 3326211)) (node (lf 117657878806662) (lf 106115557187765) (lf 69825498701903) (lf 3178845)) (node (lf 29139809902597) (lf 43435608825863) (lf 1941613) (lf 138548935098396))) (node (node (lf 79790579942186610048679940) (lf 12819226791) (lf 16040714383) (lf 2039929)) (node (lf 46730922074131) (lf 106115288703145) (lf 51682885648454) (lf 3260709)) (node (lf 828750302635278484) (lf 7084401006900703232156) (lf 140202699579599) (lf 3211631)) (node (lf 1324114368627269638) (lf 127008023109831) (lf 1135039063399170220) (lf 131953475846196)))) (node (node (node (node (lf 4630814725) (lf 136352327729216) (lf 4630814725) (lf 4630814725)) (lf 6789194545579406164104) (lf 936859236700815496) (lf 140203773255855)) (node (lf 9887797121271134789636) (lf 62126769446929) (lf 114912858284177) (lf 2072701)) (node (lf 99516339626131) (lf 8254906427) (lf 16846119067) (lf 3244349)) (node (lf 88521223397525) (lf 4362584124) (lf 129757540286628) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 139652204838996) (lf 2617434119) (lf 2617434119)) (lf 4094042157) (lf 7315529805) (lf 1085498367919390896)) (node (lf 26939175854089) (lf 132503030800529) (lf 8855446076609906933904) (lf 1148555360443678910)) (node (lf 7822230220957683957892) (lf 68723570860085) (lf 8389304349) (lf 3162443)) (node (lf 123705863938201) (lf 117111747322053) (lf 1108016365720617126) (lf 138548666662936))) (node (node (lf 22541666164743) (lf 3288719399) (lf 7449731143) (lf 2056403)) (node (lf 3025491222364862709779) (lf 32988906012708) (lf 1744981) (lf 3293449)) (node (lf 13745371906056) (lf 139100906021045) (lf 6376087639) (lf 3293533)) (node (lf 11611218085) (lf 56630687948871) (lf 1639378441600868428) (lf 105564391079976))) (node (node (lf 92918464454791) (lf 16040583343) (lf 62127843434569) (lf 16712122552)) (node (lf 15944596496389) (lf 136901614280873) (lf 122609976533143) (lf 3211559)) (node (lf 1946378259) (lf 1564735) (lf 6510338129) (lf 3342703)) (node (lf 127005338427527) (lf 963883583378350214) (lf 62129856897071) (lf 1572928))))) (node (node (node (node (node (lf 141838207991812) (lf 1884262) (lf 141838207991812) (lf 141838207991812)) (lf 22542605918217) (lf 40136939708425) (lf 13503521126143398363182)) (node (lf 84122371432581) (lf 62125695688745) (lf 62128917192781) (lf 8523833435)) (node (lf 46732801155093) (lf 136901614182553) (lf 1108007568553853078) (lf 3195179)) (node (lf 102814874558611) (lf 8523358271) (lf 123709957996704) (lf 3309947))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 828759099802157192) (lf 647245) (lf 1974385)) (node (lf 112710479093893) (lf 97318524493969) (lf 132505178579145) (lf 139105000063164)) (node (lf 117108525703317) (lf 12685107355) (lf 8389353557) (lf 3350935)) (node (lf 846764701413228692) (lf 7121298999747529801888) (lf 56631493189671) (lf 85772107743256))) (node (node (node (lf 11208302727) (lf 139652339056726) (lf 11208302727) (lf 11208302727)) (lf 3984766962290204639244) (lf 15906513101) (lf 1007699)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 5704933395) (lf 3162371)) (node (lf 5838675991) (lf 68723839311917) (lf 1826911) (lf 3342667)) (node (lf 123705863905425) (lf 14295867589) (lf 66527500755017) (lf 105563585773596))) (node (node (lf 22541666164741) (lf 3154436111) (lf 14027448519) (lf 1126035161941164210)) (node (lf 14161207443) (lf 103916265447573) (lf 14295908548) (lf 3178773)) (node (lf 101715631349911) (lf 106115557073053) (lf 8523604047) (lf 3309923)) (node (lf 12148056197) (lf 12027736550504854511622) (lf 16175177901) (lf 139649252048936)))) (node (node (node (node (lf 9798992004) (lf 2080894) (lf 9798992004) (lf 9798992004)) (lf 468396903785332744) (lf 468418346611163204) (lf 132507192058031)) (node (lf 110511187370117) (lf 26941055115281) (lf 62128917192721) (lf 17114833147)) (node (lf 46732801122309) (lf 1116998273120665752) (lf 745555) (lf 3326251)) (node (lf 119859250946194) (lf 140200686117051) (lf 23757373539) (lf 92368640737296))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (lf 163831125229612) (lf 1695949) (lf 508967238281003056)) (node (lf 3154255887) (lf 106114751766697) (lf 132505178579089) (lf 2089087)) (node (lf 99516339626117) (lf 12550824091) (lf 8389402709) (lf 3293509)) (node (lf 4228046863) (lf 869299194036617376) (lf 468430992672604198) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 15906480269) (lf 679987)) (node (lf 7674638256168252833928) (lf 12550824083) (lf 14430150867) (lf 3252619)) (node (lf 118207768879251) (lf 68723570810909) (lf 53332690001999) (lf 3293521)) (node (lf 1008894837687255184) (lf 1630279) (lf 66528037642281) (lf 123155772080156))) (node (node (lf 40133852274697) (lf 12819243183) (lf 16040714439) (lf 17114783975)) (node (lf 1220629) (lf 828761849185206420) (lf 14295793812) (lf 3326235)) (node (lf 101715094446217) (lf 139100905971885) (lf 140202833862871) (lf 3260781)) (node (lf 56628003282983) (lf 127008023060679) (lf 16980484301) (lf 116560312827956)))) (node (node (node (node (lf 4630618117) (lf 123158187999296) (lf 4630618117) (lf 4630618117)) (lf 101716705222823) (lf 114912455614661) (lf 140203773452495)) (node (lf 110512261177481) (lf 35737416572945) (lf 101553901350691461298487312) (lf 17114816699)) (node (lf 86321931657363) (lf 4094124059) (lf 14967070931) (lf 3227955)) (node (lf 1946329101) (lf 35738356260913) (lf 15839543492) (lf 109960827043856))) (node (node (node (lf 2617319431) (lf 131955623329876) (lf 2617319431) (lf 2617319431)) (lf 12483674284) (lf 1679437) (lf 132507192107185)) (node (lf 113811198713999) (lf 132504104607917) (lf 8855446076609906966728) (lf 69827176415294)) (node (lf 6641530511650192507012) (lf 35738222026781) (lf 8389402653) (lf 3227975)) (node (lf 51681207435278) (lf 46734143692805) (lf 1108016365720846502) (lf 123155503644696))) (node (node (node (lf 7305658333200028598407) (lf 138554572243056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 6376005711) (lf 2023635)) (node (lf 1812127763) (lf 33538661834773) (lf 14430134419) (lf 3350935)) (node (lf 1253401) (lf 106115557187741) (lf 6510338127) (lf 3195229)) (node (lf 1315075283132653572) (lf 56630687899719) (lf 68727060930637) (lf 139648446742556))) (node (node (lf 79791760533807327459983364) (lf 11745419407) (lf 8781650092566125265038) (lf 2040054)) (node (lf 29139004465171) (lf 106115288703129) (lf 51682885648406) (lf 3309861)) (node (lf 828746454143238280) (lf 9298023808194401697964) (lf 1144037465621479630) (lf 3244399)) (node (lf 96218610196615) (lf 118211393151111) (lf 1957999) (lf 136351522422836)))) (node (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (lf 828759099802173604) (lf 936859236700815496) (lf 1144046262788341966)) (node (lf 86321394720901) (lf 91880723694654925561987088) (lf 132506252353743) (lf 8389615677)) (node (lf 117108525670547) (lf 3959840795) (lf 1126021967331868826) (lf 3277117)) (node (lf 103914654638235) (lf 35738289143856) (lf 15839297700) (lf 126453501706256))) (node (node (node (lf 4764917767) (lf 123159664394326) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 630853) (lf 1085498367919390896)) (node (lf 44531361898505) (lf 132504104607889) (lf 8855446076609772716176) (lf 1148555360443547838)) (node (lf 1237015) (lf 35738221977645) (lf 8389238813) (lf 3195211)) (node (lf 106113677893777) (lf 13758963909) (lf 9076870067985174806694) (lf 139648178307096))) (node (node (lf 40133852209159) (lf 4228259887) (lf 5302181903) (lf 2056371)) (node (lf 10134659219) (lf 32988906012692) (lf 5704933397) (lf 3244301)) (node (lf 1677901832) (lf 139100906021021) (lf 8523604059) (lf 3342685)) (node (lf 99517145063557) (lf 56630151012359) (lf 1639371844329504812) (lf 109962437656616))) (node (node (lf 110510650499207) (lf 16040452239) (lf 62128917192783) (lf 2039992)) (node (lf 29139004497941) (lf 136901614280857) (lf 1108007568553951430) (lf 3227943)) (node (lf 3959660571) (lf 4362592315) (lf 6510329936) (lf 3252619)) (node (lf 95668787273862) (lf 1035941177416278150) (lf 69826572574799) (lf 1638472))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d242ec3d709e9 0x202242fc3dd0a9e 0x1ada430c8070b82 0x130c27b48638d06) (w 0xe3c1c8823690cb 0x219e32386b6871f 0x21a6041808f001d 0x13ea435c44d0151)) (q (w 0x41c16f486d8aa6 0x21c617b82ec90df 0x15d427f487386c6 0x198c2db48758ce2) (w 0x17e435a48778cb2 0x13940f082f090f3 0x197435d44e58cca 0x178c352487b8cae))) (q (q (w 0x63243fc69110fb 0x63a070c19d01c2 0x63e0d281ab064e 0x3a0cec64f09ed) (w 0x1a3c3524881823e 0x221633885029107 0x140628086570a0d 0x13aa283c56d07d2)) (q (w 0x21b2443c1350786 0x9d4100486d828e 0x222e32986a49113 0x223617d82f70fb9) (w 0x13a2447c68f0d51 0x178c4414891825a 0x22563c1873e9127 0x16023b7c7790edd)))) (q (q (q (w 0xd9444748978962 0x226e2e086329133 0x1ff444ec3010fb5 0x1412450c7ad113f) (w 0x191c35948a387de 0x1eba453c4f5114b 0x22a644687a905ea 0x1a9a455c3bd09cd)) (q (w 0xfc428048ad8d1e 0x1f0c09687ca915f 0x22ce32c82ec9163 0x1f0245ac2af046d) (w 0x13ba45bc7c70602 0x12c42c543bd877a 0x1fa409688009173 0x1fdc09688389177))) (q (q (w 0x22f62f186ac8fef 0x22343f583010fb1 0x1fec096883c911b 0x1fd40968836917f) (w 0x1c343b087449183 0x19ea461c22f085a 0xb3417648c58cda 0x3a464c121118f)) (q (w 0x118c45348cb8242 0xfc4007446388be 0x2336309863a914f 0x1c3a467c3650d51) (w 0x13a2387c22f0dae 0xdc435448d1899e 0x2356349823691a7 0x22c409281270fdd))))) (q (q (q (q (w 0x1fa417d87da8fdf 0x235e12482369163 0x1faa46cc5e90d59 0x205246dc7f10392) (w 0x205a46ec83f0392 0x138a46fc1bd0376 0x15a445748e18986 0x238e34386b6915f)) (q (w 0x147a472c5e30c71 0x178c31d48e78d22 0x23ae32784e291d3 0x147a386c70d045d) (w 0x3a0c4c4d90312 0x23be0a888ed829e 0xec2478c5590afd 0x232a479c1bb06d6))) (q (q (w 0xf1c21a48cb826a 0x23de1e084ea91eb 0x23e6095811b001d 0x13aa47dc09502e5) (w 0x111c2cb48fd8796 0x1fa2480c44511ff 0x139a481c7ad05fe 0x45c0074905878e)) (q (w 0x48c0bd49078246 0x242e1e0859a9213 0x1dd234cc6990ccd 0x181c44ac42d112a) (w 0x243e1c383a0921b 0x1b32488c68f0d75 0x1c38489138efe 0x245e10181fe922b)))) (q (q (q (w 0x1cf436487290775 0x94c2fa4919885a 0x89a48dc5970b36 0x24762fa824d04a6) (w 0x247e1ae836f046d 0x10b400389130e81 0x248619986a29227 0x165a491c55109e9)) (q (w 0x17bc2cc49258bde 0xb3c3498666924f 0xd7c1b982369253 0x9de13b80b886e7) (w 0x7fa36ac6d70da9 0x1ca41dc41ff80aa 0x10b439e86d78d92 0x231e08e88c69257))) (q (q (w 0x24b61be86810d6d 0x10d2497c6910ccd 0x193c17049318bde 0x19ac33b4933820e) (w 0x119c2f684348cd7 0x18e249ac6410c76 0xe7249bc641049a 0x1a5c11b49398686)) (q (w 0x24f61a183a29277 0x1cc49fc5d10825 0x176435149418912 0x25160a3815e9287) (w 0x57a4a3c4890afd 0x123c2bf4949827e 0x253608087c29297 0x1b3636786cd000d)))))) (q (q (q (q (q (w 0x1b3e2ea81d10b3d 0x253e13a826d0759 0xf324a8c06d02bd 0x135434c4953888a) (w 0x255e01781e892ab 0x56a4acc70f0ef9 0xbf43f4495b827e 0x1b243b585de92bb)) (q (w 0x1fa24afc42d0e7a 0xb340074961820e 0x25960fc823692c7 0x24fa4b3c37d0d69) (w 0x2454117493f8912 0xbb40f38962922b 0x25a622583cc92c7 0x103a4b5c2cf0ccd))) (q (q (w 0x1c24117496d8912 0x25be03984108e13 0x8da3a0c7410859 0xd6c11b497186aa) (w 0x17cc2cc497386da 0x25d612781e88be7 0xbb24bbc8eb05c1 0x41c1704979849e)) (q (w 0x19e6181867892f7 0xb424a6c1071299 0x28c12c40e981d2 0x1224247879685a3) (w 0x25fe04f81aa92fb 0x1ada4c0c5f10b31 0x1b1c00349838c92 0x1b5c36346c98d92)))) (q (q (q (w 0x1a3c35e46c7800e 0x261629887c48daf 0x25624c3c14702b5 0x1adc13586070702) (w 0x1a40b049898d66 0x26361c3839c9317 0x211a4c7c9471011 0x9400749918aa6)) (q (w 0x2656269800e9327 0x166a4cbc1e7001d 0x40c0b049998796 0x26762a9857e9337) (w 0x10924cfc3cb09dd 0xf0427349a18782 0x269604380c89347 0x12da4d3c9570b2d))) (q (q (w 0x112606680c70892 0xb7a4d4c387073d 0x256430349ab821a 0x26b6267850292b3) (w 0xcc6198832f0ccd 0x1a8a4d7c3870d6d 0x26324d8c5d9069a 0x27c4d249b38686)) (q (w 0xdde1938376934b 0x25c24dac09902f5 0x79c177497186c2 0x26e630086b2936f) (w 0xe8a4ddc4cf09d5 0x15944d749bd8692 0x1904223863a935f 0xf5c2b284fa937f))))) (q (q (q (q (w 0x270e32585aa9383 0xaac4b849c589f2 0x1f124e3c3af0756 0xad41c749c98202) (w 0xbaa4e5c3ab0762 0x934353865f0492 0x273e2fc86b2939b 0x6060bf81811185)) (q (w 0x13fa4e8c5910b75 0x15a427f49d38ada 0xd9c11b49d589aa 0x70c1d849d786ae) (w 0x94612881aa93b3 0x276e30186051185 0x16aa4eec64b0b5d 0x12942c549df8c8a))) (q (q (w 0x278e34186b293c3 0x16224f2c49f0b11 0x16124f3c49f0ada 0x49417949e98ad2) (w 0x27b613683ae93d7 0x3bc354865f05d9 0xf5c27d49ef89c6 0x27ce258864093e3)) (q (w 0x8e010802305e5 0x27d62e985c91051 0x20d24fbc5e30d4d 0x218a4fcc8370bf2) (w 0x9bc46b49fb8aca 0x27f602485ba91af 0xbb417982cb11ad 0x4b427549ff8762)))) (q (q (q (w 0x280e2fc89e29403 0x16ea502c66305d5 0x123420a4a078cde 0x282e33182ee9413) (w 0x162a506c2730d79 0x1b540034a0f888e 0x28462b785008dab 0x284e2c886730b75)) (q (w 0x16c250ac0710829 0xf3c27a4a1787ae 0x108a50dc0571433 0x25e41774a1d87e6) (w 0x287e2b7888492f3 0x2886005800902a9 0x1e82511c5f90c5d 0x6aa512c299052e))) (q (q (w 0x1a043554a27804e 0x26ba515c5d51453 0x24ec35e4a2d8d06 0x28c62588422945f) (w 0x28ce00680090271 0x8da51ac5470b09 0x16d251bc36906b2 0xa6c40d4a398b22)) (q (w 0x1a0c35a4a3b8f2a 0x20341a487c4947b 0x1afc309893a947f 0x173c4154a418d86) (w 0xadc1d84a438ba6 0x196c2ce4a4586c2 0x27fc1d54a478d4a 0x194c36149ff86ca))))))) (q (q (q (q (q (q (w 0xb340aa46c18d82 0x21ae014886a8d87 0x19da026c04d04ed 0xcbc07442778cda) (w 0xcbe092887281d3 0x2702439c1b91349 0xdbc4e649a5828e 0x118e2b0846286df)) (q (w 0x1a369c6d3000d 0x1b4400346cb8d96 0x1b46382822e800f 0x8ba382c707045d) (w 0x1c5c164422f8e16 0xb2638c82c88e0f 0x10b2385c73d0859 0x1d0c21647178e7e))) (q (q (w 0x1cf63a2842c8e33 0x1332216c7470859 0x1d942c744cd8ea6 0x1d0e3b4858e8e7f) (w 0x163a3a2c7670b1d 0x1e14346458f8ec6 0x1d4e3c4868c8e8f 0x1bea346c7870d19)) (q (w 0x1e0439946fb8f02 0x1b463c086d08e67 0x163a385c7810e15 0x1e0c3ab458f8f02) (w 0x1d8e3c1876c8eaf 0x1c12365c7830d95 0x1e0c38b47058f06 0x1bce3bf86f28e2f)))) (q (q (q (w 0x1caa37fc77f0dfd 0x1dfc39b472b8efe 0x1c1e3bf87068e6f 0x1bd239fc77f0e7d) (w 0x1de439646f58ef2 0x1e3bc80068e5b 0x1c62117c779045d 0x1d8436e47198ef2)) (q (w 0x1b8e3b086e28dbb 0x1ce2397c7610e5d 0x1d843a747398ec2 0x1d763b0875c8e9f) (w 0x1cf2369c7610da5 0x1c9c372473d8ec2 0x1be639386f88dcb 0x1c0a377c7270ddd))) (q (q (w 0x1c9c37547038e4e 0x1c8e39387228dd7 0x10d2393c64d05c1 0xd0c3ea47618ae2) (w 0xb1448a47658682 0xb7c0ea8767858e 0xf14212476985c6 0xd041d1476d8962)) (q (w 0x1a4c15983748ef3 0x178c35686a50c86 0xb2c2f383788eff 0x282c17982ef0b32) (w 0x12ac31c478183c2 0x15ac3b047838bca 0x1e1612a86a88ec3 0x26323c3c10d09c5))))) (q (q (q (q (w 0x182c31d47898682 0x1afc13e8392939b 0x1b32524c68f1222 0x13dc27d84cb07b2) (w 0x158c2ae873c9497 0x293e1c3880e949b 0x1602528c29d0741 0x29562b88a53893e)) (q (w 0x18d252bc9951121 0x24ea52cc5cd091a 0x1af42db85e703f2 0x1644337860b139a) (w 0x29761c883ae94b7 0x31a52fc3b309d9 0x244a530c26f04f6 0x1052263c4c7098a))) (q (q (w 0x23ac16f4a638912 0x1aa412688d494cb 0x7c448a48d58d5a 0x1a3c35f491583de) (w 0xad4155823694cf 0x238e2a588e294d3 0x29ae23f84870859 0xe8a536c0fd02c1)) (q (w 0x1dc42f04a6f8532 0x19c45334a718e7a 0x3d40a0815a94e7 0x29de2b9843494eb) (w 0x1c7a53cc6930d51 0x1c374422f845e 0x29f622680aa94f7 0x1b4a53fc3ed0839)))) (q (q (q (w 0x28ac3594a8181e2 0x27c04580ce9457 0x2a0e2ea862c8117 0x57a542c3890d6d) (w 0x57a543c05d028a 0x3bc2744a8980e6 0x2a3633886c49517 0x2a3e12f82630d69)) (q (w 0x2a4612f82630d71 0x1254549c70b0e91 0x19cc1f784fe952b 0x45653d8114952f) (w 0x58253dc03f0b5d 0x16aa54cc067020a 0x1f5254dc45b08c2 0x29ea54ec36506c6))) (q (q (w 0x1b3438a4a7b807a 0x2a863058640953f 0xbc2551c1850369 0x11ec3a04aa5923e) (w 0x3d40788544954f 0x1d0438c86cd0eb6 0xbc432f86a89553 0xe0434486b69557)) (q (w 0x2abe30586c0955b 0x66a558c3ef0b69 0x17543524ab3866e 0x2ade0398412956b) (w 0x15542bf84590d65 0x2aee1c0839c9573 0xe7255ec0d30229 0x2a8a55fc33906fe)))))) (q (q (q (q (q (w 0x122c20a4aa384c2 0x2b0e00c820e9583 0x13b2562c4cf1145 0x181a563c4cf0266) (w 0xe0c1d04ac98eee 0x2b3634486b49597 0x1c3255dc3391575 0x1b12567c283051a)) (q (w 0x133c2844ad18cb6 0x2b5655688c295a7 0x290256bc6930d55 0xe3c5174ad9871e) (w 0x26fa517c2b7055a 0x2b6e3058a2f0c16 0x108a54bc4cf152d 0x2a643664add87de))) (q (q (w 0x1042543ca8714ea 0x152c39e4adf8766 0x152c3a04ae18aaa 0x6c40af454b8aaa) (w 0xadc156823695c7 0x2b9e32f82ee95cb 0x2ba609f83cf0a11 0x221a575c52f1019)) (q (w 0x9420d4aed899e 0x4842754aef8846 0x2bce13e862095e3 0x3a57aca731222) (w 0x17a44414af789ae 0x2bee334867695f3 0x57a560c06f1581 0xa245654afd80be)))) (q (q (q (w 0x2a6e54d857e9597 0x88257fc04107c5 0x8041104b0180b2 0x116422a85aa9607) (w 0xe8a54dca9b160b 0x155c2bf4b078526 0x2c2e2b984fe9613 0x15fa586c3430d45)) (q (w 0x7c0554b0f8916 0x33a588c0cb019a 0x1622589c0950156 0x4a40bd4b158932) (w 0x182c5174b17811e 0x1241ff4a2f8cde 0x2c6628185050ada 0x190a4fec04713f9))) (q (q (w 0x21c0bd4b1b8bca 0xf4c2d54b1d8246 0x17e435c4b1f8bf6 0x2c8e1c783aa9643) (w 0x2c963ef85c70fc5 0x2c9e0ba804502f5 0x2172594ca0b0b35 0x7942cc49dd93ba)) (q (w 0x17343f24b2b8bce 0x2cbe2ca84ec965b 0x2cc632f86650d56 0x165a599c5910b31) (w 0x133c2824b358b22 0x47608e800e966f 0x223a59cc3c109dd 0x52436a4b3b86d6))))) (q (q (q (q (w 0x10b45258b3d8286 0x118c2324b3f8e82 0x11962ff83d108c7 0x139a5a0c6f30e81) (w 0x1bc5044b43899e 0x2d1e2588642968b 0x162208ec12f0239 0xcac46b4b498962)) (q (w 0x199a195c3b10756 0xb42744b4b8b22 0x3fc0ad4b4d89ce 0x4c41e184ee969f) (w 0x2d4e25a858696a3 0x185c1f5c3eb0b69 0x7841794b558cde 0x1aea5acc2fb16af))) (q (q (w 0x160a5adc66f0c16 0x29c0c74b5d88f2 0x2d7e3398ab0814f 0x18445b0c5710d81) (w 0x2d96278815496c7 0x7a25b3c6730a09 0xdac3564b6984a6 0x2db615d88f296d7)) (q (w 0x228a5b7c09902ed 0xdac35448a38ce6 0xcae19582f296e3 0x2dce0f082f505e5) (w 0x1a9a5bac3ef0841 0x2dde2f8868f06d2 0x5ca5bcc5ef0d55 0x7e09181ab003e)))) (q (q (q (w 0x14125bdc4a10b11 0x1ab25bec50308da 0xbe41764b7f8bde 0x2e0e18288c49703) (w 0x16aa5c2c2970741 0xc1433f4b878bee 0x2e2e0e185869713 0x2e3627f80530a05)) (q (w 0x16625c7c3f70a01 0x7841774b918bc6 0x11e42a385809727 0x13a432b8676972b) (w 0x2e66037815e972f 0x2bce35d8af30d7d 0x133c4554b9b8cd2 0x2e7e09384e8973b))) (q (q (w 0x126c2124ba1899e 0x2e9632e86a89747 0xfcc2c881fb140d 0x194c32e8b8c940f) (w 0x283e50786ac974f 0x10725d4c1c90b09 0x28f25d5c4a5077e 0xaec3214bad8bf2)) (q (w 0x2ec61398638975f 0x10d25d9c12d1671 0x1602457c507115e 0x134c2744bb58ade) (w 0x87c13a83ae976f 0x2eee2f18ad69773 0x2e3a5dec26f0c7d 0x1db25c7c56d02a2)))))))) (q (q (q (q (q (q (q (w 0x2eac457476d811e 0x22be041815107e2 0x23da5d5c2570be9 0x16442cd4bbf89a6) (w 0x239e2b488e69783 0x2f0e2b586950a3d 0x2f16234846b0d81 0x111c273865d0d49)) (q (w 0xd1c4a14bc7888a 0xa7424686329287 0x2f2e12a85f49793 0x18ca5e6c4d51719) (w 0x135c4514bcf8532 0x2f4e05280ce97a3 0x27da5eac3711179 0x19025ebc68f06e2))) (q (q (w 0x185431d4bd98936 0x2f76308864097b7 0x13fa47ec12b11f9 0x4940d34bdf87fe) (w 0x7ec1114be18376 0x2f9609688d097c7 0x140a5f3c3c11685 0x2da42cb4be989aa)) (q (w 0x2fae3308b698b36 0x2efa5f6c4b10849 0x20c0bc4bef8236 0x2fce2ea863497e3) (w 0xbba5fac0990849 0xc943564bf7825a 0x2fee14b839897f3 0x2ff60f0811905dd)))) (q (q (q (w 0x1c025ffc09902f1 0x2bda3a7c4970e9e 0x19cc280850307f6 0x78416582ea95ef) (w 0x22d615288b49803 0xdcc30782a90c75 0x130c27c4c038d5a 0x301e33785b4980b)) (q (w 0x255a562c6731589 0x1664604c597049e 0x16bc13481f29817 0x170c58f4c0d8b56) (w 0x8dc1b98ad6963f 0x3ec08786d495af 0x239e26a88e6981f 0x304624c84a50869))) (q (q (w 0x304e2e385cd10a1 0x1a9412a8325046d 0x8410e4c158d52 0x1d9c16f4c178056) (w 0x19c426a8b0a8ecf 0x30660a384f69617 0xfbc4e84c1b8986 0x307622a83e493a3)) (q (w 0x15941c3886709ed 0x30860398944983f 0xe821a4c3490739 0x51c60f4c2386fa) (w 0x229645284f6984b 0xbba613c06d02c1 0x133c47b4c298cca 0x30b633786d69857))))) (q (q (q (q (w 0x1aaa617c12d16e5 0xe8c2ea8c318666 0x30ce14e848f0c6a 0x2312558c5911561) (w 0x7241d748c585fe 0x1a0c2a886b2986b 0x30e62ef86a2986f 0x30ee17a83551801)) (q (w 0x16ea5ecc61117b1 0x1cb438f4c3d87e6 0x13b238fc3530772 0x184c51b4c3f8cba) (w 0x310e04c81729883 0x162a622cba509d1 0x10ec2a2446988d2 0x11543238922988f))) (q (q (w 0x11e42bf4ab99572 0x312e1e784209893 0x5ea182c3050cf5 0x2f4233dc301011a) (w 0xbc1e64bd1829e 0x17a42558642989b 0x31460e38b52989f 0x22a629c36b11b1)) (q (w 0x2eaa62ac1c10966 0xd8c5f04bab889e 0x2ff617d8bfc97c3 0x2bd256dc66f15b5) (w 0xa945dc4af58ce2 0x11962b084649773 0x12f262bc66f0d7d 0x16f225ec4bf085e)))) (q (q (q (w 0x2ff225fc5b90caa 0x11f423245b9859a 0x1484296842c88cb 0x3f607e8a808b7b) (w 0x1ab4555865d165d 0x4cc1b88a818d52 0x2c964fa8b249557 0x2cbe0f8805d041d)) (q (w 0x13e25fec44b0d59 0x31661eb84cb0286 0x16aa54fca9f0541 0x130452f4c5b87ae) (w 0x13da52fc4f5081e 0x6bc1914c5d8286 0x244a0c1c68b0306 0xf5c27c468b87ba))) (q (q (w 0x3186293842c98bf 0x1b9c0884c638daa 0x8ec0ec4c658d92 0x53c08c817498cf) (w 0x31ae0e4817a98d3 0x77c636ca0b1331 0x2642637c2f7025a 0x186425f49918ab2)) (q (w 0x31ce0f0821c98e3 0x20463ac5b9001d 0x31ce17b8c7298ef 0x31dc63981f718e9) (w 0xd5445a897118de 0x122c4154355985e 0x11a42c24c2f891e 0x31be255858688d3)))))) (q (q (q (q (q (w 0x31ce12e82690c65 0x31d624c85710b0d 0x18b4319823f14e1 0x133628a84cc98f3) (w 0x145602880550a01 0x31ee02280490a01 0x31f633983ef13a9 0x31fe343855b0d65)) (q (w 0x32060a385651149 0x320e0a3855d09ed 0x21ba642c73b07c9 0x128421a486f858a) (w 0x17c43524c87895a 0x322e33084ec9913 0x230a646c43b0afd 0x1c643ad4c8f88f6))) (q (q (w 0x7ca649cc471923 0xf6c2d74c958e02 0x181c3668776992f 0x2174491845d07b2) (w 0x2a5414988c29933 0x327605881b49937 0x268a64fc14d09ed 0x1b2436c4ca18cae)) (q (w 0x1bda652c0791947 0x2a8a653c1d70da6 0x1b4c366870d0dda 0x1c2437f81f29547) (w 0x32a62b086b883e7 0x5e2655c4890c65 0x275c4ec4cad8102 0x2dde5bb838e93b3)))) (q (q (q (w 0x32be25885e30c85 0x1f2a620cc410dad 0x162a658c10701fe 0x9540d54cb38392) (w 0x31ec0b9425784ae 0x1d542a04cb582a2 0x2840634cb78e16 0x2c5a050c08714d2)) (q (w 0xf4427a4b1785ee 0x303c3a14cb98ac2 0xdd265dc3d707b2 0x1b3265ec231046a) (w 0xfec2dd4cbf828a 0x330e0698c649983 0x33162a785490e81 0x26aa663c2630c0d))) (q (q (w 0xed448949ab8682 0xf0c09584ee9993 0x33362b28c189997 0x2802667c04907f9) (w 0x1542da4cd18cca 0x1cdc1f24cd38b6e 0x1cfc3a04cd58e82 0x5e406f817a99af)) (q (w 0x336e037816099b3 0x1ad4431855f13b5 0x337e083815c99bb 0x316a2ecc5d91185) (w 0x4ac6354ce18c9a 0x33961eb840e99c7 0x1af2673c1cb0b15 0x1b546424ce98cde))))) (q (q (q (q (w 0x269e4d38598990b 0x33ae0a7811b02ed 0x2d32676c3330745 0x41c4c34cef899e) (w 0xcd419f870e99e3 0xb14163891499e7 0x33de1a388c299eb 0x277267cc1d50425)) (q (w 0x328c03b49dd87ae 0x33ee12083a29947 0x84a67ec65905d5 0x24541064cff80e6) (w 0x340e02a83fe9a03 0xe8a682c5fd1185 0x1a0c3514d0785b6 0x342e36987009a13))) (q (q (w 0x148c4ed4d0d981a 0x34460e882e29a1f 0x344e42e864b18b5 0x5d268ac10714c9) (w 0x121431a4d17824e 0x346e03d81789a33 0x2eb2027c04f07fd 0x3cc4894d1d870e)) (q (w 0x348616282dc9a3f 0x348e2aa86030d65 0x83a692c6d10ed5 0x2a4c24b4d278b52) (w 0x120c21f84149527 0x34ae1c08acc9a53 0x1d02696ca870e11 0xb4c1864d2f950e)))) (q (q (q (w 0x34c60398414861b 0x2ac2699c4b30b05 0x148c5354ab18ce6 0xcf43514d358afe) (w 0x18043844d378d0a 0x34ee14a839a9a73 0x18b269ec5f91901 0x29ac69fc633047e)) (q (w 0x350e1d988e09a83 0xc8a6a2c4410c59 0x10ec31a4d47858a 0x175c21d862c9a93) (w 0x115c22d840e9a97 0xe141c0870c9a9b 0x35464ef88789a9f 0x267a6a9c45d0859))) (q (q (w 0x19142d6499f8262 0x355e2fc89cf1aab 0x104a6acc4591185 0x12044614d5b80e2) (w 0x91431a44819596 0x345e0dd8d169abb 0x5726afc10f0d99 0x8426b0c05d0292)) (q (w 0xf9401c8d638082 0x118422b86329acb 0xe8c1a28d4e9acf 0x13d401f8cc29ad3) (w 0x7626b5c4c310ca 0x32a267dc20d19f6 0x24ac3978ca99a9e 0xc541cd4d6d8772))))))) (q (q (q (q (q (q (w 0x278a18dc2c90636 0x158427a8d6f88ba 0x1c643ad85429ae3 0x35d621585429ae7) (w 0x1b5427c805d1ac5 0x14345544d63967a 0x115429087409aef 0x130c2bf84f5191a)) (q (w 0x84c12e81f49af3 0x1b41094d7b841e 0x35fe020820e9afb 0x36060a4805d09f2) (w 0xb226c1c7550a85 0x1aca6c2c1d90456 0x21626c3c6ab0d02 0x2f5c4074d8997aa))) (q (q (w 0x30e25ebc7c51012 0x230c3b58d8b8d0a 0x1a8a3b5c5270e16 0x8a40fa4d8d8d0a) (w 0x35ec63381d90422 0x36463818d7a9b1f 0x364e2d4845d085a 0x1b1c55b84570859)) (q (w 0x36562798143167a 0x360e385876b1b05 0x116c03980671255 0x10fc0a384f902ba) (w 0x306c26184e30a1a 0x362e19c8d8a9b2f 0x358c36a8c671b01 0xdc44474d638df2)))) (q (q (q (w 0x1f1c40f88211b03 0xe7418b81b29b33 0xa0c56780b106fe 0x1a3634686509b37) (w 0x33ec18d83130b4e 0x1bdc6cd83a30742 0x1b437086d3190a 0x36644a28a8700ba)) (q (w 0x10b429c843b1a62 0x3d46b184f90202 0x138426182d3020a 0x13e422d850d0aca) (w 0x130c6cb81471836 0x1bf437b8d8e8203 0x1f5a18dc6cb0da6 0x203a67dc85b1b12))) (q (q (w 0x14e46c4c80d1132 0x320c1698d63085a 0x358e07a81050986 0x36661078c670421) (w 0x358a6cdcbd90869 0x130c27c845b0aca 0x306c6cb81470202 0x5420386c68203)) (q (w 0x54203892a9ac7 0x365e27c815d08b6 0x25126cec29d0c69 0x4043ed4d9f8072) (w 0x2b3c6b483a08203 0x8bc1a94d69955a 0x36862d486b8845f 0x230a6d1c5a91af5))))) (q (q (q (q (w 0x230a6d2c9e308ba 0x36546cb4da787ba 0x138c21f850d1ac2 0x4044b08c1b0986) (w 0x1bf42d58d7a9b2b 0x974461870508c2 0x36526cbc20f0426 0x1c0c6d14a999532)) (q (w 0x31e6107842d18f2 0x1adc35c85111aa5 0x36563698d4f1aa7 0x278c431826b1b49) (w 0x2a6467887d89b47 0x12c420d41018202 0x36a62d286509b4b 0x10ac2888c7f07ca))) (q (q (w 0x36ac6b485429b57 0x1cbc39587330eb2 0x1b1c1dc80d90e52 0x1cce27a803f087e) (w 0x1d0437886ff1b1d 0x16a40fa47598e16 0x52c3634dad841a 0x36c63818d8e9b5f)) (q (w 0xf4420383d70eb1 0x36d62b584349b67 0x24ac20383d71b1d 0x36de21687030df2) (w 0x5400e8d2719a9 0x278c22e8db7076e 0x1bc46d84d278a4e 0x1cca6d8c58f0e86)))) (q (q (q (w 0x10fc4d785111b66 0x21943fe84f5007e 0x36ac6d347338986 0x1bf4384870703ea) (w 0xa3456787390e0a 0x83c12e87fd155a 0xedc00a801d0426 0xfc21f87330006)) (q (w 0x349c43284c309ea 0x130c27a803f087e 0x10fc6d7470790ca 0x14443ac4733807e) (w 0xc6c06c8db10ca2 0xf4420383d70eb3 0x10fc26187338e66 0x2f5c4064d27807e))) (q (q (w 0x1fec44987f49b4f 0x14a46d34dab8ff2 0x6041bf81b49b4f 0x1d5437285430162) (w 0x1b96385842d1186 0x83c2d38d910e85 0xdfc0bf81b48e87 0x1bf43ab87050a86)) (q (w 0x1b9422f83dd1af6 0x83c12e803f1b4e 0x84c14c828d052e 0x84c3fe82991b56) (w 0x21946938015003a 0x1c1c26184f5087e 0x230c19c8d8282ff 0xce46c646e58a4e)))))) (q (q (q (q (q (w 0x1d8c6c587048e0f 0x1b941ee8d7b0dfa 0x83c12e828d0532 0x10fc00a801d0426) (w 0x10fc26187fd0e66 0xf444894733807e 0x14f43994d27876e 0x130c27a84e302fe)) (q (w 0x169c6cc417f90ca 0x144439886510df2 0x1b1c49583b901b2 0x2032399c03f087e) (w 0xbdc0e483b106ca 0x212c1b288bc9b07 0x124a6c1cd83109a 0x84c63c8d8b8536))) (q (q (w 0x236c45c87f498f3 0x236e6c187f10fda 0x31fc385874918f2 0x84c10782810b52) (w 0xfc21f8733003a 0xf741eb839510ca 0x31fa399c4c309ea 0x36428886510b4a)) (q (w 0x1ccc00a8d631256 0xfc21f83d707ba 0x1cce43284c309ea 0x1cc437d86f91b1d) (w 0x18b237dc3b90e52 0x117446d82910bc2 0x1d8c39c83e5183a 0x35ec14086fd0e02)))) (q (q (q (w 0xe5437d801d0426 0xedc1e887588df7 0xfc21f84c30df6 0x1bec0a58d628df7) (w 0x13d401f843f0e66 0x1fa237dc8650986 0xd941d847339b12 0x1bee37d87328ec7)) (q (w 0x4945f083630655 0xe5417b87c511be 0x1bec29e88db8fd2 0x138c08087ad02fe) (w 0x1b546ca417f8986 0xf740f788c28df7 0x360e18c865098f3 0xedc1e884070eb1))) (q (q (w 0xfc21f84c310ba 0xa5c14c84948eb3 0x5400e899d0426 0x10fc385892b0e92) (w 0x11544ce44958a42 0x1d643fe84950e93 0x364643284c309ea 0x365627a803f1b5d)) (q (w 0xe9c6d3c1bb0f89 0x11742d48cd49b5f 0xa046d7837d0d72 0x5400e8213041e) (w 0x1eb454e82f71b2a 0x2a763f484f5007e 0x1f0a6cac52f1b11 0x36543fc87fb1676))))) (q (q (q (q (w 0x4046c88759153a 0x10fc26184f510ca 0x5fc298852f0a42 0x361a0bfc4c309c6) (w 0x24b41d5475988ba 0x14ec48947f98d52 0x2b0a496c10b0a52 0x641094a9d8022)) (q (w 0xe1c6d04ac38022 0xa3438486ff1af6 0x64561820f0506 0x26326c8c03f0022) (w 0x2ab46c88cc30332 0xfc0bf81010ffa 0x365643284c309ea 0x368634788d30f89))) (q (q (w 0x2a4c20a4daf901e 0x6f445c87ff07a2 0x149c40287c51012 0x36bc3d6880d0a72) (w 0x4456182970532 0x130c27a84e11ad6 0x84406180769b5f 0xe0c1bf81f5159e)) (q (w 0x117c1e883dd036a 0x1b6c37e892d08aa 0x65c0ca86cb0da6 0xfc0698daf0216) (w 0x65643284c309ea 0x5fc0808d950ffa 0x203414c8bd6832f 0x1f1417b88f297af)))) (q (q (q (w 0x364c4f14d958f5a 0xfc40685390a4e 0x35ac0088019041e 0x130c27a82d302fe) (w 0xa046ca810110ca 0x5fc0808d6b1586 0x27ba6c9c2d3032e 0x13841b287ad05ee)) (q (w 0xbdc0ba49ef8986 0x27bc42687bd0392 0x65c09f8d930a7a 0x5fc077810110ca) (w 0x7244ff419785a6 0x27be3d6880505ee 0xb8a6c9c2850e11 0x260a6cac1d3067e))) (q (q (w 0xb841718213072e 0x1c226d7c015003a 0xb6c19f820d04d2 0x2b3c1c3839b0d72) (w 0x43c07d86cd0da6 0x10fc6d786fa9b63 0x35a237dc4e31b2a 0xfc6c88cc30da6)) (q (w 0x5fc3f58aad01a6 0x130c27a81970202 0x8f41714d6990ca 0x1a245424d9183a6) (w 0x36445488708950b 0x74c6b182129b5f 0x36bc6a9838b0e12 0x8fc1094daf950a))))))))) (q (q (q (q (q (q (q (q (w 0x138c21f8dae9b67 0x13d401f86d50d9a 0x24aa6d7c8650986 0xf5c1ee85f918fe) (w 0xe5c3878d529b6f 0x11746b94db98506 0x36ee35b86b90d0e 0x101c1eb81f50421)) (q (w 0x1c2439786ff0772 0x36e46dd83851a9e 0x36ba6dccaad1356 0x35ea6dec8650296) (w 0x1c2440d86ff139e 0xccc11e825d117a 0x84c1078649058a 0x5437d82e105c6))) (q (q (w 0x138c6de800303aa 0x219426184f5007e 0x22f4300881a9b7f 0x96c1c583730d72) (w 0x260a6e0c1d30e12 0xd4c38482dd0716 0x178c31f4dc38e3a 0x1e5440d84b51b8b)) (q (w 0x36b4140828f0522 0x206a6d6c2290bee 0xb743168333117a 0x150c32484410876) (w 0x370c6d68c7f0d66 0x13d401f8a851b82 0x1f1c34e88650986 0x2ab46d84dad821a)))) (q (q (q (w 0x1d7c3668dad1b63 0x3ec36586fd181e 0x219426184f5007e 0x205a6d6cdbf021e) (w 0x35a46df8dad1b62 0x219426184f5007e 0xc6e00d831a9ad3 0x20220cbc1970fd1)) (q (w 0xc4c3844dad917a 0x19444dc86b70e7e 0x36b46db86a90d02 0xb8416f81d30666) (w 0x10fc27a8daf058e 0x7d24dcc4c309c6 0x1c146d686fd139e 0xb14199823d04ba))) (q (q (w 0xb8c109820f0c92 0x26e40ea801505c2 0x138c43284f5007e 0xdac3e249b98986) (w 0x180435c4db19b5a 0x36c454287090716 0x43c366810d03a6 0x130c27a803f01f6)) (q (w 0xf5c6bd4db790ca 0x11042a14dbf880e 0x7d42d48a2318fe 0x370c1148291041a) (w 0x1a746db8db1150a 0x1d7c366810d072a 0x43c36586fd181e 0x219426184f5007e))))) (q (q (q (q (w 0x328a4dcc9b901f6 0x26e46b44db18186 0x36e440f49b9832e 0x10fc43284f5007e) (w 0x35a616f84c309c6 0x35a4293833d1b45 0x74c6d782c705be 0x138c21f84f503aa)) (q (w 0xd346d14d698986 0xb1437d881f0a4e 0x35a417082e3058e 0x10fc43284f5007e) (w 0xd4a6b4c4c309c6 0x16a463c89e30a52 0x1b4437f871b1af6 0xb1412e8d910e12))) (q (q (w 0xb84171820f0426 0x13d401f81d5002a 0x130c271843f10ca 0x35a41ca8dbd1b47) (w 0x36de29387409ad3 0x20344f1853908ba 0x35a408780fb0d9a 0x219426184f5007e)) (q (w 0x35ea0cbc9b9032e 0x83c3848c790dfe 0x217454a857e9373 0x11542bf4d6990be) (w 0x35ec37e87171b73 0x26e4148828f1ad2 0x1484548852d150a 0x35ac00880191586)))) (q (q (q (w 0x130c27a803f0a62 0x65c080817f10ca 0x217c42e892a9ad3 0x1a2418986b69b7b) (w 0x353c13486b89b83 0x101c54883530422 0x335439e88c30e46 0x14bc29685210b7a)) (q (w 0x35b438f4dc39b82 0x37046e1845d07a2 0x36bc16382df1b7a 0x13d401f81d503a6) (w 0x1484271853110ca 0x1c7e261852f0a5a 0xb1c37d8da31b5d 0x13d401f871f05c2))) (q (q (w 0x16f237dc8650986 0xfc37d8c0f1b72 0x35a443284c309ea 0x224c4044197832e) (w 0x1c7e1b9888e8df7 0x291c2f188590fa6 0x9a43184d698766 0x301a318c2870422)) (q (w 0x1b1a6b6c60b0b22 0xe0c1cd4da39b7e 0xb546d7c709159e 0x1d142888651058a) (w 0x1b4c36383d71a4e 0x10fc26181d50d9a 0x328c1094dc3807e 0x1bf45678acb1b7e)))))) (q (q (q (q (q (w 0x1b3436586d30e12 0x144c64e4dbf807e 0xe5c4dc86e30856 0x84c12e8acf052e) (w 0xb146df8015041e 0x36546e182e105c6 0x2032371c03f087e 0x1c2412d86311ad2)) (q (w 0x149c32885e1058a 0x100c3a285110a52 0x1b1c3b983d71a4e 0x1b5436686d31ac6) (w 0x130c0e881d503a6 0x1bf46d14631887e 0xfc271843f0d96 0x35a643284c309ea))) (q (q (w 0x1c6c294852706a5 0x364412e86d11372 0x35a400a820f0426 0x18c417082e3058a) (w 0xfc271843f0dc6 0x18c643284c309ea 0x1c2c39683d10771 0x10fc2a187550eb6)) (q (w 0xf441eb8cd68dc7 0x1ca41ee858e8e37 0x194438d83b91256 0x163e21f86e30d3e) (w 0x18bc03b84910185 0x1cf434640778422 0x18c2346c3d10e36 0x4040bf88650296)))) (q (q (q (w 0x1b346d74631832e 0xdfc19146e38da6 0x3ec28885130dc6 0xb6c16c81d3021e) (w 0x35a60de88b88e5b 0x194419a85110ea5 0xdac3fe4da385ba 0xa1c3844daf8f8a)) (q (w 0x11042f04dbf8522 0x36de29c8db69b87 0x167a147c28f1b25 0x91c3714d938bc6) (w 0x1b4c16282d7159e 0x974651820e8dc7 0x371e3668709051e 0x35ea690c33d1a41))) (q (q (w 0xe0c3844dc99946 0x328c1084dcb86fe 0x1c240da80af04ce 0x372c1cc83370326) (w 0x369440841938d9a 0xc6a1ccc8171036 0x1eb218dc3d7080e 0x82c20a48db91b6)) (q (w 0x372c2a1839b0876 0x4340e982db0e5a 0x1cb62708c0f0ebe 0x8341cd838303e9) (w 0x373616282d7159e 0x303c261872d1b46 0xe72396ccbb07ae 0x74c16d8da39b96))))) (q (q (q (q (w 0xfc069810f0d9a 0x109e2138d749b9f 0x169c32882d70745 0xcd46a34d75841a) (w 0x35d41468acf1b96 0x1b4c36685110a26 0xcd45678d009a8f 0x110437182dd067e)) (q (w 0x1b4c6a385430886 0x1cb46e78427190a 0x1b4c366810d0986 0x1b2c37e8c0f0ebe) (w 0x1b8e069803f021e 0x177c1cd8d8d159d 0x373416e472d9b96 0xf745e7872d03a6))) (q (q (w 0x14e4216845508ba 0x1b3437183430a4e 0x1bf460787730da6 0x34c01f810f0d96) (w 0x10540388c9c8dc7 0x150c116831d0876 0x1d7c28887530642 0x99413381b48e5b)) (q (w 0x98412f81b484cf 0x3406133820d04c3 0x3406680838d1939 0x1c468085130309) (w 0x194416282d91af6 0xf5c65d8db70e5a 0x303c26184f507a2 0x1b3437686e10e4a)))) (q (q (q (w 0x43408786cb0dfa 0x2bc03b472d89c2 0x1b2c36d82111946 0x1b7c04e870904c2) (w 0x3041514cbb8d9a 0x362c31644918922 0x60c03b820b0922 0x169c2d28cbb045a)) (q (w 0x27428885130ca2 0x1c5436f85430bc2 0x321436586db0d9a 0x30a03bc03f084e) (w 0x2be1088ca3015e 0x2454384818504c2 0x60e01f86cd0dda 0x169c0d68db10421))) (q (q (w 0x98601f86510646 0x81c0da80c50161 0x98432283210b5a 0xfc64286cd0dc2) (w 0x169c10840b1845a 0xc7406186511946 0x18d430480b1035e 0x2c6116803f190a)) (q (w 0xc74304829b1939 0x8b432885ad0642 0x6bc0d683228187 0x169431682a30182) (w 0x81410580c30c8a 0x10ec0c1822d0162 0x1dc21484430882 0x1d440e982d905b6))))))) (q (q (q (q (q (q (w 0x1c54370877d0ee6 0x1d7c2138c850d9a 0x83203bc0d3007e 0x91a058c9151b8e) (w 0x2ec05f86330bba 0x83465185a9036a 0xa3c68040bb8426 0x8a41c680bb017f)) (q (w 0x1c9416282d70162 0x2ee64286cd0dc2 0x2f414783130369 0x1d0c2d38ca3041a) (w 0x144c05d82dd0ca2 0x321436685430a22 0x2fc12340bb884e 0xb1416b81850162))) (q (q (w 0x1b3437686e10e4a 0x19442d3820c8163 0x2fe1a98753047a 0x328c10680bd0369) (w 0xc5c32887430b4e 0xb7405f83190626 0x10a422184410162 0x109c64280770176)) (q (w 0x1b3438e87730ebe 0x2ba03bc03f01a6 0x97c55140af84ce 0x1a140c28709015e) (w 0x74c16c809d0ca2 0x34c36686ed0dbe 0x83413381f4813b 0x1bb40c2828f015f)))) (q (q (q (w 0x1bf46bd8ca30d9a 0x130c27a803f0d96 0x1d1404e8d2110ca 0x149c6db845507ba) (w 0x303c39680770a72 0x34c08786d30d9a 0x130c27a86e3007e 0x65c080810d10ca)) (q (w 0x10ec3a740778c62 0x10546bd82970532 0x35ac00880191586 0xf441eb831b125a) (w 0x2c619b839c813b 0x1b340c98dcb159e 0xd141d140bb8da6 0x34c6b580bb051a))) (q (q (w 0x219426184f5007e 0x1e440e388fa8177 0x6543f887ab0fda 0x27405d8ac3052e) (w 0x4fc07781970202 0x13d401f863101a6 0x27603b88650986 0x35ac3fe853d0e65)) (q (w 0x10b438181f48177 0x1ff205ec3d107ae 0x40405d810b11b6 0x27403b8631032e) (w 0x138c21f86c680ef 0x1a346c182de813b 0x130c38d8d27058e 0x16f460784e30177))))) (q (q (q (q (w 0xf4426185210a5a 0x219427a803f017f 0x1252060c52f0986 0x30426184f51b72) (w 0x1b1c6b18cf88187 0x19446de8744818b 0x74c39183530632 0xb7c17087310e5e)) (q (w 0x60e00182c70772 0x83c162825d1371 0x3140ea8d9105c2 0x30c0c186c71ac6) (w 0x13d401f853109c2 0x148406088650986 0x1b346bc40c38a5a 0x13d401f80d3021e))) (q (q (w 0x138c43280c58986 0xb640c280ae8307 0xc740da40af858a 0x64e32887530642) (w 0x1bf436686ed015e 0x117c3a280d30d96 0xfc06986d310be 0xa3c6e440af89ea)) (q (w 0x1bf436682c505b2 0x1b4c3a281930d96 0x217c22f80af01a6 0x138c0878c0f0b7a) (w 0xfc29885210186 0x30443284c309ea 0x14bc080819700ee 0x2f5c6d540af80ee)))) (q (q (q (w 0x4400c82130532 0x14bc0cb81011ad6 0x2bc0bf80770a62 0x30e39987fc8183) (w 0x1dc29780c1015e 0x2a9440f4077832e 0xbdc17940af8fd6 0x20b423c8d5a8183)) (q (w 0x2d4c45c85870f46 0x1e8c0d88bfa82ff 0x5fc0de81c70eca 0x1bec42687bd10ae) (w 0x2ea0c9c54709e6 0x65641680bb87b2 0x1bec42688571b4a 0x14340c984f9079e))) (q (q (w 0x130c27183b3087e 0x344452341938aa6 0x65e2f188bd0666 0xecc0c9885b10b2) (w 0x364a0c9c4c309c6 0xf6469341ad83a2 0x53460741af876a 0xed40d7842d09f2)) (q (w 0x158c2ae80fb0986 0x1e8c23c8a14840b 0x20b41028b530b0e 0x1f542a381bd1692) (w 0x154c4264205821a 0x1bec3de8857040a 0x91e08080770326 0x127c130c6910869)))))) (q (q (q (q (q (w 0x6f463785870d4a 0xa3c4c8884e851f 0x216c42c87d70bc6 0x64c08682470f7e) (w 0x1dc2a3810109e2 0x13e401c8d7e8327 0x10b46078247829a 0xa3e26185630aba)) (q (w 0x64e0c9856500ed 0x7245a4819502fd 0x65c40f87bd109a 0x1bec42c417f8766) (w 0x154c0bf419590ae 0x138c286843f032a 0x21320bfc5470986 0x202437d87bd040a))) (q (q (w 0x5fe0bf8553101e 0x5fa0cac5e316d5 0x1dc08081930aca 0x15f43bc8d7282ff) (w 0x365421f8a710c6a 0xa646b384e30a1a 0x35cc2208d488327 0x4346b3855d040b)) (q (w 0x359c28682048547 0x303c6838246840b 0x64c14c8d670b7a 0xa640c982a30986) (w 0x64e0bf80770986 0x2ec151c14d09f1 0x754163892b0daa 0x10b426182e305be)))) (q (q (q (w 0x83416a86508177 0x18bc2fe82690e8a 0x1c3c3a38a71050e 0x35cc38c833b0696) (w 0x158c52680bb085a 0x138c286843f0986 0x36bc44740bb8986 0x2ec086880d101e)) (q (w 0x64c0bf80770aa6 0x5fe03084128177 0x64e0e9834b05c5 0x2ee03b85650175) (w 0x33a218bc2c70da9 0x158c21643198c16 0xc7616386d50637 0x158c216814b0da9))) (q (q (w 0xc7416f858f09f2 0x143429c852f0a7a 0x125a18ec4c309c6 0x104c1088287050a) (w 0xf64030874b03da 0x7b649587171186 0x1cac3b88dbf1871 0x104c10883b90e5e)) (q (w 0x115c27c8035007a 0xb1416a81ed08b6 0xa1612381d30c92 0x16c41dc872f0e89) (w 0x118401a803d0826 0x7b432884f908ae 0xb7c19e869f0b1e 0xc7412381d3050a))))) (q (q (q (q (w 0x143429c852f0a7a 0x365a0f6c4c309c6 0xb141a6825d1372 0xb8c10782130c9a) (w 0x40ea801505c2 0x138c286853903da 0x14e414741ed8986 0xa3e0f682d9050b)) (q (w 0x19bc2c8860b0b6d 0xb66607831a85ab 0xc6e1ec80610821 0x14e414182990ed5) (w 0x97c0d9431d8746 0x194434288c3030a 0xf8401d82110e7e 0x53427c80390082))) (q (q (w 0x130c6db842d0dde 0xb642b185390a1a 0x143429c828503a6 0x1dc0f680fb051e) (w 0x363a01dc0bb0a7a 0x36427c8c5f080e 0x30a05dc3b90daa 0x66c2a140c38aca)) (q (w 0xc542a987190eb6 0xc00b82c9063e 0x1bdc38087290176 0x143439e870b085a) (w 0x158c26184e3087e 0x6ce37b8d848337 0xee422d845702fd 0x91c0d9872f0e7a)))) (q (q (q (w 0x10fc0cd80050002 0x1dc26184e30a1a 0x52c06e417f8076 0x60455940dd82fa) (w 0x84c0f7828d159e 0x5400b8d7b041e 0x1c0406e86d5003a 0x10fc39e842d1ae6)) (q (w 0x1dc286817f0ac6 0xa8a00bc4c309c6 0x1cbc37b40dd87b2 0x104c6cc83b902fb) (w 0x115c27c8035007a 0x13e20bfc00108b6 0xf640308d99007a 0x5fc39e892b0dee))) (q (q (w 0x5c061417f8002 0x138c286843f02fe 0x154c26180770076 0xf846b2401780ee) (w 0xc6c0a68c6709f2 0x3e4085892d048e 0x1c5c6b986f70e6a 0x30e27084c30e7a)) (q (w 0x30a085c6fb19f5 0x158c286810b0a76 0x30c29d82048217 0x14342b1810b0532) (w 0x5fc48940c38fd2 0x2032085c55d0ac6 0x27bc3fe40c38186 0x3bc40680c30fd2)))))))) (q (q (q (q (q (q (q (w 0x60632d85968187 0x30a07cc0f91259 0xec03b81010aca 0x5e03b8553002e) (w 0x18d2061c5f103d1 0x6641ce41018532 0x80c2a980768333 0xf401a8d988337)) (q (w 0xbdc3d641b389f2 0x1bd422d81b283db 0x44437386e90e16 0x1f3a002c0050002) (w 0x1f12088c1bb0392 0x14f446d41b3824a 0x1ff4101803b1532 0x81610180170a5e))) (q (q (w 0x91e18e828d0745 0x194410685a70e89 0xd1c34f8acf03b2 0x1cf437982470672) (w 0x35427c845b1b6e 0xec2618c651986 0x1dc28682051532 0x1b9206ac5390406)) (q (w 0xa0c14682990ac6 0x1406a8ac303b3 0x1dc261850d0a72 0x8141018a990076) (w 0x13e2002c53d0336 0x52c39580bb0b1e 0x1d0421686f70e02 0x5fc2b18a4d0216)))) (q (q (q (w 0x2ec2b182468177 0x1dc28684e30076 0x1429c853d0a5e 0xee10182050986) (w 0x7400a81d90425 0x14e4271853d0a5e 0x80c03b8205000a 0x80c00b803b0986)) (q (w 0x5e07c84e2800b 0x2fb201dc361071d 0x78459440778132 0x3562f3838e8177) (w 0xeac1d882af071d 0x42e4b087ac81f3 0x167a0bfc0050fb5 0x26420cdc1dd0bce))) (q (q (w 0xd6445a41d989e2 0xe3c45a83ae840b 0x3e41b48359048f 0x1d8c61d88b4850b) (w 0x19641658a48851f 0x41c3d642a39726 0xc5653d8c0c8593 0x57c36a803909f1)) (q (w 0xc6e26180f5167a 0x1e5a18ec64905b9 0xcfc386431f8126 0xc6c2164321866a) (w 0xc8e0de89b48637 0xe363db81070fe1 0x3052203c0991461 0x19bc4888a670c32))))) (q (q (q (q (w 0xecc05d44278d1e 0x1eec08387f48177 0x1e9c08687aa8853 0x312c27c4443929a) (w 0x41418d445f827e 0xc6e2b1850d130e 0x124640685390f5a 0x1eb46d0853b0635)) (q (w 0x154c402431b8922 0x25cc4b28c708923 0x4945ac835b06da 0x13e462f8807079e) (w 0x26d43ff84c3027e 0x6f400287db024a 0x125e0468c76892b 0x4940de849502e2))) (q (q (w 0x143ed88b10f8a 0x13ce0f08bc0892b 0x124418d853d0929 0x10d41378bc4892b) (w 0x2f0c0fb8447043a 0x38400785810a27 0x464094816b05d2 0x1415187da82d7)) (q (w 0x20428942a38a8e 0x5ac007818d0b0e 0xa8c08c812905d2 0xd7448f8a490cae) (w 0x368444781910d4a 0x22c44068d890d1e 0xc6c2a380050fb6 0x91a0b5c4950922)))) (q (q (q (w 0x91e07c835706ce 0x1fa2151c05b02bd 0xacc11b416b82d6 0x51c5a7431b8552) (w 0x8ec1c188c286af 0xb8c1d1839d058a 0x12561a0810d1356 0x144e3d68cf102d5)) (q (w 0x1f6c3e282470ff9 0x227c2bd87c511be 0x7240de87c6848f 0x91e00282468b1f) (w 0x28d42d2c1bd0f89 0xc5a2d3c4910a26 0xb6427182df076e 0x158c21684c301ba))) (q (q (w 0xc5e0e487fc85b3 0x1252248c5130922 0xb6449544958ac6 0x1e1c171801d0ac6) (w 0x143426184910682 0x169c29d816b021a 0x1ff4142880c85b3 0x1444f87db0923)) (q (w 0xb642d3853d0a26 0x14342d3853b092a 0x2d5a0b5c80f02d6 0x306c3d642d986e2) (w 0xa12289c16b092b 0x55c450880d1b4e 0x14c43fe80050fb6 0x2fa2d3c5130a5e)))))) (q (q (q (q (q (w 0x36043f440bf8a5e 0x14bc40687c50bbb 0x17f42d645e18a62 0xcfc461818504ce) (w 0xb8439382e3058a 0x1bbc60784e3003a 0x115453586cd19aa 0x1f944ce814b1af2)) (q (w 0x130c27a803f1126 0x14c4296852110ca 0x219401f80bf000a 0x169c2f084c309ea) (w 0x107a133caeb02d6 0x13d41e7857f08f2 0x26426184e30766 0xfc05f80c50ffe))) (q (q (w 0x178426184f510ca 0x2fe0b582670a26 0x16d2062c9c90f59 0x282c4b9866f0c32) (w 0xf5c0f08b59100e 0xf3c5b787ff0f8a 0x22c40d980050fb6 0x13d429e813f000a)) (q (w 0x6ce3f488650986 0x13d41e880bb002d 0x20346d087ff029a 0x4fc0bf84c316de) (w 0x22c40b581b310ca 0x286a05dc0050a26 0x2040fb821d04e2 0x223c174891f001e)))) (q (q (q (w 0x2ec08c8129101a 0x22c40bf8865027e 0x144c0d980050986 0x6bc00b40bb82d6) (w 0x5e29484c307a2 0x27205dc0bb0fd1 0xb1c0d9c01d035e 0x130c16f82e309c6)) (q (w 0x2fc40242678a4e 0x2fc29e8246817f 0xc5c24842478a26 0x91c002889f0fb6) (w 0x36da123c513017e 0xa4c6e5441f87a2 0x23ea248c3a3073a 0x1f043ef878f037a))) (q (q (w 0x6f40e3878c8b4f 0x178462187fe8bc3 0x3bc09f84910b4e 0x3ec08786cd083e) (w 0x1429e834304ce 0xc842484267807e 0x7e41b9441f9596 0x19bc2c8888f0b76)) (q (w 0x1ffc1eb8491900e 0x4341e7880d0f8a 0x143ed85a51886 0x4340778267027e) (w 0x5ac43284c309ea 0x2ec05f8513048e 0xb1c0d982e28b4f 0x16944d583410a52))))) (q (q (q (q (w 0x6ce26184e3007e 0x31d42c289e11b69 0x1f12318c7ff0b4b 0x18c41eb880d0922) (w 0x6bc3184491879e 0x12444d58529058e 0x13d413381b302fe 0x2fc289816b10ca)) (q (w 0x91c26185a709c6 0x14c43eb40bb8176 0x2ee05d880e817f 0x1c6c328416b8aca) (w 0x115421641b38a4e 0x15fc2908c8d167a 0x1ec2123c551020a 0x5ac24a4267828e))) (q (q (w 0x30ec45a82268923 0x6ec4c2451383c2 0x169e24881c9100a 0x4a400780810a25) (w 0x4fc0ba46318232 0x22340b585a710ca 0x5fc3188491000a 0x1ff40028491111a)) (q (w 0xedc66444918fd2 0x3d408286d4876f 0x18c630086b48b4f 0x1052342c9b50ffd) (w 0x125c0bb468d8876 0xbec0b58865027e 0x1a0c0d946c782fe 0x5c6dd41b38986)))) (q (q (q (w 0xfc51683870296 0x138c21f886509ea 0x267405d80ef0986 0x1b1c07784e30806) (w 0x1244261816b09ea 0xbec5b787fe8d8f 0x2194363813f02fe 0x2ffc3ff46df82d6)) (q (w 0x1b8e17d81788dc3 0x71c3cb84070f41 0x201424b83cf0dc6 0x276c1a2839f0526) (w 0x36ec22e8cd51642 0x26bc1c386870d72 0xfc09f8aad145a 0x2ec43284c309ea))) (q (q (w 0x4942718985087e 0x5fc36386df01de 0x5fe24884c302d6 0x124405d8c250f59) (w 0xb64062417f82fe 0x5fe0bf87e88527 0xe6a16cc24305b9 0x138a1cfc6b5198e)) (q (w 0x2a3c1cd44918216 0x6bc16381b2892f 0x90c00e81d68367 0x1b1e1a186a305c6) (w 0x36da36fc6010c5d 0x138c07d810f0d9a 0x1eb408886e08dc7 0x280c0a388a10732))))))) (q (q (q (q (q (q (w 0x1bcc39b83e50d8e 0x149c6db852f0366 0x1a0c29c813f09c2 0x1b8c1d983cf0a7a) (w 0x13d401f89e308ba 0x2ec00288650986 0xc7a088c16b02fe 0x178421d8171082a)) (q (w 0xe1c20f8d5300ea 0x2a20d9cb6f02ae 0x2dac0d5844f04ae 0x23404987fd1b5e) (w 0x1f140de81710366 0x354c03a868c8367 0x6cc44f8387083e 0x6f436d8c430ffe))) (q (q (w 0x1b2c36986cd0daa 0x434087803f0f8a 0x138c27a80ef01f6 0x142618865027e) (w 0x55c0b5817f0176 0x201203ac111101a 0x5fc26180750306 0xb4c261849102d6)) (q (w 0xe1c6dd407582fe 0x6020c1c43f0f12 0x2ea0d9c87d0bc6 0x5ac26184f50306) (w 0x13d4201899d02fe 0x1f220bfc16b0986 0x2044416882b16da 0x53400b8dae8307)))) (q (q (q (w 0x72427a87f90296 0x21940bf889f0ffa 0x5ac05d80050986 0x5e088880d00ea) (w 0x6ec00f8cad001d 0x6bc3e28daf01a2 0x2014290853109ea 0x5c09f889f0ffa)) (q (w 0x14261886502fe 0x444406807502d6 0x130c62584f4802f 0x26403a83b302d6) (w 0x5ac24a80170ffe 0x7e0de8c42802f 0x1600280170fb5 0x5e16f824103ad))) (q (q (w 0xc8a03ac43b081d 0x2eac01840bb824a 0x91c27a40318b3e 0x35ca088c4c310ca) (w 0x7744c0416b887e 0x6be30785b682ff 0x162a123c4ad0869 0x204007431f896a)) (q (w 0xe662fc89de8647 0x8da201c37113d5 0x260411b441f8be2 0x9b448f8c01140a) (w 0x264227c223044e 0x6fc1d3449183c2 0xc8e0468322892b 0xbca346c9690b31))))) (q (q (q (q (w 0x113a363c12512e6 0xc8e2dc832303c2 0x25a2227c5f9186d 0xb62cd8599005a) (w 0x1b2e32a865905de 0x18ba2ecc5d70bb1 0x167a36dc63508b2 0x2e42370c5e5077e)) (q (w 0xbec19146e38b22 0x125e1c284968647 0xff2372c5d91619 0xf142cf46e98c2e) (w 0x7453246ed83c6 0x104401b85ae8deb 0x1c0613682008df7 0x6aa381c56510c9))) (q (q (w 0x149c46147159756 0x51c381471b8a72 0x1c9669285de8e3b 0x18fe30885e70c7d) (w 0xe8a393c6cd1b95 0x12ac2c54729853a 0x1cce25386428e5b 0x1ff23a1c3070cfd)) (q (w 0x1d0c3d64745945a 0x3e64eb80f88e8f 0x1d2e0dd89d70761 0xeba07cc1bb01f1) (w 0x6ec07c8391054a 0x1a2e1f0868a81f3 0xb7c170833f03ad 0x17fc3ae8ca88e9f)))) (q (q (q (w 0x10d20b5c16b0a86 0xe1c590454388d6 0xdac15288d48ea3 0x12ac21a475391e6) (w 0x1a443b1c49f0ebb 0xb8a3b5c87d0efe 0x90411747738026 0x19343a747878626)) (q (w 0x1fc657d880e8f23 0x1eb442fcb890ff9 0xeac13788d4911b 0x19ac403426f8762) (w 0x237e5c487ac91b7 0x1afa47dc64d0b55 0x1c449f491396ee 0x1af42398a66925b))) (q (q (w 0x22cc3f449618d1e 0x25a61b287e89167 0x261a4c0ccf11119 0xd945c0899181de) (w 0x19dc44686590fd2 0x64c3b449819302 0x26064c087fc9373 0x255c1e6836917f9)) (q (w 0x178c2cb8599005e 0x260440549578b22 0x165c061859a9303 0x28843a9813c8187) (w 0x79c2cd475399b2 0x2ff41e649c9878a 0x22b24f5c1e713bf 0x1a0435449ef9262)))))) (q (q (q (q (q (w 0x148466a845d0d66 0x248c432803f0a5a 0x190a50dc4c30aa2 0x2b941df84350936) (w 0x22e2510c5970d22 0x286c4028a318392 0x137416989570f5a 0x2a6630788e8946b)) (q (w 0x2eec5724aa3946e 0x28dc5728a98954b 0x28d4556c3591533 0x2ace52187de946b) (w 0x2b0e40485cf0fb5 0x28d60028981146a 0x2ca61d98d110b35 0x1374342875317fd))) (q (q (w 0xc0404c82d309e2 0x1a140e488048d0b 0x1eb451a8a1b0ffe 0x1d4e45a82248d0b) (w 0x25943a980990ffd 0xc04342836906b2 0x2882342c7ad146a 0x178c4fb8bbb0cb6)) (q (w 0x1a1634288069437 0x2162510ca1b12ad 0x223c51ac7e70b9e 0x18646164a219442) (w 0x28d45a9cb77146e 0x203a510ca21155a 0x18642db4a35911e 0x1644417866f155b)))) (q (q (q (w 0x22d44b282250132 0x28d41b48359146e 0xb4c26e8a210602 0x28dc57288cc9443) (w 0x21442f189f706b2 0x2122466c68f0b9e 0xa143e881c90a62 0x23343f1830101f2)) (q (w 0x1eb43428a2110aa 0x1fb207cc981000a 0x286c2cc859713d6 0x3e426e85910bc6) (w 0x1fd42e787d8850b 0x141428ac28d0b 0x2a6434242859302 0x14142835906ca))) (q (q (w 0x1b8a142c0f91302 0x259410f468583c2 0x30ec0f0817f116a 0x80c3f488a90b22) (w 0x2142142c28501f2 0x1f8a3ecc5cf1436 0xbdc1b287d90922 0xa143dc88290fe6)) (q (w 0x3e607c8981000a 0x16642cb836513d5 0x1f942c885e312ae 0x277c2cb4285964a) (w 0x16445c885e303c6 0x304a248c80909ba 0x17341428491117a 0x124626e84010ba6))))) (q (q (q (q (w 0x201c40482bb1545 0x174c2e682850922 0x1426e80f90802 0x78c5e040f99302) (w 0x17046d64285878a 0x124607c8981000a 0x178c3a982790c75 0x22d404c8a370ea7)) (q (w 0x1a743e087d30306 0x1f820c1c36b06b2 0x1d4a3e0c7df195e 0x14c43e087ff0132) (w 0xd6451b886115ca 0x22843d68183000a 0x17042e484910b42 0x60e07c8981000a))) (q (q (w 0x60c4c085c70009 0x80c18640f981f2 0xc36163809c8307 0x124607c871d1469) (w 0x1d4e47085911651 0x253447083b30365 0x143a988608f83 0x253419987c10fd2)) (q (w 0x2604248836506d6 0x96c4dc40f981f2 0x18ec3078a368923 0x3e607c87fc8ea7) (w 0x19bc11b89651559 0x1f661df89248f83 0x17ac11b48a9886a 0xfae30683ea8bd7)))) (q (q (q (w 0x233613c826d0c75 0x194c32a8c0b13ed 0x1662492c6770bc6 0x202a124c9a70492) (w 0x1a443554925924a 0x255e34089ae929b 0x1aa24c0c6210dad 0x1a4c20f49df99da)) (q (w 0x277e34789de883f 0x16124f5c5ef0d49 0x269a510c4691b6a 0x29c251ac6a50cb6) (w 0x293c35c4a9988fe 0x3e435788db0bf2 0x1fc449288090aca 0x2a8e14c890e924b))) (q (q (w 0x57a556c43d14e1 0x15440884ae580ba 0x2d5e03981608223 0xdcc354841f0d59) (w 0x26064b08980883f 0x18ca5b5c32506e9 0x18449f46b18d62 0x2db61c386b8927f)) (q (w 0x34125c0c28b0641 0x2942284b938bf6 0x11462f783bf0952 0x25fa254c1d305b9) (w 0x146c26d497f8246 0xfe42dd44db81d6 0x29f60148a7c8a37 0x320a05dc2fb0175)))))))))) (q (q (q (w 0x17045114bd78992 0x144e17a85129447 0x252a147c2f5051d 0xf6405e4bfb8ab2) (w 0x5a60b4845e817b 0x358a1ecc371118d 0x714050445f8072 0x2ff6122862e8143)) (q (w 0x261c481c9030cfd 0x9cc11b4bff85a6 0xbfe17f867e9803 0x16d25ffcbff1249) (w 0x1a4c2f54c0b88ce 0x1d1a2f5c6a90d5a 0x1d423a3cbff130e 0x196c3554bff8aca))) (q (q (w 0x1d1e3a3880a981b 0x6061d981810d55 0xb5260dc1d505c1 0x21c0b94c2d84ea) (w 0x30e63298676986f 0x24943a380c511a6 0x1f12492c92505fe 0x4343e84c4b821a)) (q (w 0x24944054c658fe6 0x21e66aa8878924b 0x2492633c10b0e8d 0x319e63387438e86) (w 0xbf43a380ef0525 0x202c3a1892518ce 0x527 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,220453289377796),(11,88253540411941717050294276),(15,68009493705635181274251412),(17,846777897163235461),(22,1017930077441392789),(24,76171181955672715442585733),(29,1148524020670898357),(38,13825794191),(39,1035941177416278159),(58,468416697343721540),(59,8892344063958235553945),(69,62871559003799854209179781),(78,25692699257109127823933444),(80,58337533764408135539343493),(83,65894021054729772913016965),(87,475422778704764485921533329460),(88,35738289135645),(93,8301940156211544694937),(94,27204041017111690512547879),(95,1144000075715584085),(96,7121289988698641997972),(97,9335070422577039343748),(98,85772108210197),(106,1148550412037005503),(110,47834259333127),(112,102265387180181),(116,12081062043),(124,139094060081216),(126,1823973793681547270),(128,4169450606598088564777),(133,98966247743509),(136,4685909891720541315093),(138,25389360799403214108672004),(142,99516339626118),(180,60755754392562064010436690),(181,172884047721921402539646877613083710554140),(190,2662693),(191,139103388934313),(192,139104060145733),(193,1116994422614433833),(196,1126021967331434643),(199,8043501078399339872396),(201,238715522013962260),(202,139104395731101),(203,1139543210029654036),(204,35738288889877),(205,132504305901737),(206,51682885394454),(214,139104395755557),(215,9076883578784056729766),(217,16980517060),(236,139644487065687),(246,106115288703000),(249,2140029502325107515398),(255,109413085282471),(258,1139516821281841321),(279,37479061866046405432672284),(291,1013429776953229457),(292,1062973768954421416),(296,6936754985170774499476),(299,1067448230181314708),(304,139105066926284),(307,900803494196871191),(311,1139516821214789792),(315,2040023),(322,127007083274373),(327,1139516820744904864),(329,139096274690133),(337,13745371881479),(356,83568588398613),(360,71333560125763489279221905),(362,140203907670182),(364,490925348289396781),(383,16711590041),(386,136905708019865),(390,210474592314386612064247398404),(394,88859885128367218314510359),(395,123705863905344),(396,1148555360108077246),(397,132503634845865),(398,67623992074276),(399,132506251952273),(400,1819489987679658030),(401,139100369002649),(405,58337607600939420448153748),(407,869294245831483545),(408,1108009767241474203),(420,68723839320093),(426,959372835650085017),(427,47832312815641),(439,1139511872942645421),(441,139100905914525),(443,9298023808193998979227),(454,8264952076524132671509),(455,140200686117036),(460,4686026999605779816518),(463,7423676388582859890083266424193084),(475,27203967239142594794635270),(478,117111747322004),(492,1139511872942481555),(501,9076883578784056991945),(513,9334881263145278742681),(515,8892344063958369771673),(527,16979968157),(531,140204712976606),(532,8855247886883912065045),(534,224306412503116),(545,810733705034899477),(548,4868332964281059952614886513688712),(551,4686036006804967399511),(552,1139523419156750481),(559,342312608973602825),(561,38387453479846891496267846),(562,572019280922140745),(564,15101190304),(576,240187571441019951737509085201),(584,52892718456142193724915718),(586,58337681405931764137042065),(587,572024227247915055),(596,270245118056177705),(606,1080987069898621072),(607,130857387475110),(611,3136320334185749331972),(614,14757823148216879308818),(621,117661972979867),(626,7859263343236157448361),(633,127006747828393),(640,122060220711062),(643,1013428127551529110),(649,106115020169352),(650,122060220457095),(653,9076838540037728813191),(673,131406270963916),(677,1783495277937418316),(711,1013398437112578076),(722,140202833682592),(723,1842018978516606982),(732,99517144965267),(734,224306882322510),(748,37783101318059662709833774),(750,140204712370228),(752,1013398437112283152),(757,139104395690158),(761,124258572673188),(792,572024230469156911),(799,9408924959465169879213),(821,2040039),(828,136905708019881),(829,7121204408760111628421),(834,1139543212379513001),(837,31133160660864922755940356),(838,8338883194402104443012),(844,9076816018191502762162),(856,38387564205351728073662512),(864,140203706269886),(865,963869838073323654),(867,6789217066326187810969),(868,213856219611140),(869,9113646445497033334948),(870,218254266122244),(871,13154230309),(872,213858904293420),(873,222652312633348),(874,224851335888900),(875,1148557009711120574),(877,508966138500735024),(878,3318025),(879,4685981960860726591535),(880,132504910110884),(881,139104396042404),(882,2535603291981519605143532657352750),(884,77077839584549018143350918),(885,3350805),(886,129755862343813),(887,3350811),(889,3252517),(890,3136216737647807332357),(892,3350821),(893,31435871780652443064893447),(895,3252519),(896,126455716831366),(897,69824827531286),(898,216057927548972),(899,68726725025851),(900,217707194990636),(901,213861052039244),(902,222105241501740),(903,224854020571180),(906,76171182140333495109787796),(907,216060075294796),(908,220458121805900),(909,4612068867280560570412),(910,69824827531289),(911,140204712509597),(913,3350845),(914,4132561606655657492524),(915,2398360480549229871108),(916,62126769537041),(917,3252549),(918,132506252320928),(919,3318085),(921,1085497266327330992),(923,3252551),(924,3318087),(926,222657145061452),(927,26643054691),(928,217709342736460),(930,105561640116311),(932,53332153065543),(933,7121271971552024567961),(935,88253983147315782721110020),(936,572019281996005441),(937,76473450484245341910048944),(939,3219805),(940,76473265800574641451425863),(942,1085491219885859022),(944,140202833862860),(945,132506252427473),(946,1134992872366907445),(947,18135842856281024290144260),(948,18135842856281025699545094),(949,76473450434684304659652764),(950,1085491218744549509),(951,3285357),(953,270245116042616837),(956,35737685065757),(959,76473450358123110994354332),(960,623994624664841926109983637652),(961,132507124900045),(962,139105000071341),(963,37479061875055253954797596),(964,69823350874141),(968,88255237579957639766507524),(992,9408879933363091505321),(1004,139103389196489),(1015,689132662241525788),(1016,2039934),(1019,9150274193224595308596),(1020,76471679380615642940956766),(1070,463922444504809545),(1071,16711360576),(1072,131956831363177),(1073,69827377741886),(1074,51682885672982),(1075,69825297276990),(1076,110511187443849),(1077,108313439240333),(1078,53332152991769),(1079,382838957635182617),(1080,7121289988699581522068),(1081,7674552683927042113669),(1082,1148536116574019782),(1083,130857387319462),(1084,38387564232378275183706150),(1085,140203706269907),(1086,16980590833),(1087,16980517083),(1088,959353042293014660),(1089,17114833132),(1090,1148539965200285846),(1091,959382182841196677),(1092,126456656355462),(1093,16980566252),(1094,16710631448),(1095,17114833084),(1096,117112082702489),(1097,17114833137),(1098,201766424133708),(1099,132506252460233),(1100,140204712665269),(1101,4464621033075656753200),(1102,106115288473640),(1103,101715093749800),(1104,101709120864280),(1105,1040449725517078678),(1106,572017632124526614),(1107,968384434159108228),(1108,1139534965170094281),(1109,117112082899145),(1110,140204713017532),(1111,1013428127148482695),(1112,101715093651496),(1113,1112492474402766900),(1114,106115355779241),(1115,6825997952931338715164),(1116,132506252288160),(1117,84122639433780),(1118,16980517052),(1119,9371635122109512581172),(1120,8855126288044705611828),(1121,3320765255823988736044),(1122,136903627546777),(1123,846777897163399315),(1124,959370087072440467),(1125,117110136283270),(1126,132506990272679),(1127,139104999710901),(1128,14430150804),(1129,139104999612573),(1130,139100838830254),(1131,105015844151461),(1132,139104395829436),(1133,2039910),(1134,7895931627206777421888),(1135,16711688216),(1136,47834460618772),(1137,69825498669118),(1138,139104396099792),(1139,1139534415481462938),(1140,139104396099760),(1141,46733808001044),(1142,968358042658717828),(1143,118207768879236),(1144,8523620432),(1145,9334921797191997825177),(1146,119861063303365),(1147,117112082866324),(1148,117108257235078),(1149,495453140528185395),(1150,117112082473093),(1151,124258841370820),(1152,15168315597),(1153,16710533144),(1154,14295908557),(1155,86321931657350),(1156,6789122481387425824901),(1157,124259109773476),(1158,33854018585810625662386222),(1159,8523358256),(1160,1148557009711120606),(1161,9408979025753060131009),(1162,31131979875570177766735876),(1163,95668719894569),(1164,3320792278522472734724),(1165,1135039062660972740),(1166,76171182140342292813521032),(1167,139100905971886),(1168,103912238432364),(1169,572010484829143110),(1171,139103389196452),(1172,9335160511064274591891),(1173,3320765255824928448516),(1174,4169401049959085973521),(1175,9335160511064878760114),(1176,139104127500494),(1177,382851601616109593),(1178,8892402620099441590445),(1179,132507124760749),(1180,68723839320117),(1181,140204578291884),(1182,68723839246384),(1183,4169401049959085973511),(1184,4169401049959085973529),(1185,563017031214440493),(1186,5838675976),(1187,62128917299273),(1188,10133643272),(1189,62128917299217),(1190,139104060399804),(1191,869298093920936096),(1192,22541666271249),(1193,954878033391034500),(1194,9076816018191838306482),(1195,137997232824385),(1196,33854018585804027250196524),(1197,10133643284),(1198,136901614182452),(1199,4132561614353581309996),(1200,1148557009710866622),(1201,6936804533563104067718),(1202,1040433780048076967),(1203,105011884277870),(1204,139101174472756),(1205,9224480046622017282195),(1206,4169432588350818664516),(1207,3837251568591855493145),(1208,106115557138606),(1209,103915996954781),(1210,851279296895164548),(1211,382843355278901268),(1212,828761849185280148),(1213,382835108740366361),(1214,900799097895395409),(1215,6936696433977102311557),(1216,77078356160951372085706926),(1217,69825297104947),(1218,10469777493),(1219,5838675988),(1220,314473646348514927369418973228),(1221,40133852299269),(1222,8523358268),(1223,131947905663049),(1224,9999933465),(1225,108311694352518),(1226,117112149426308),(1227,99516876472454),(1228,124259109470341),(1229,29138735923205),(1230,6510272592),(1231,14295474309),(1232,117111948648584),(1233,14295908553),(1234,572013783363952665),(1235,1062973768954380456),(1236,69823350931504),(1237,382841706011574301),(1238,1108007568553975958),(1239,69827176357953),(1240,563017031214342189),(1241,69827377504309),(1242,7416419872882147139732),(1243,828761849185075333),(1244,18135842856279375626797062),(1245,118211795779732),(1246,68723839205405),(1247,132507124736176),(1248,572013783363952662),(1249,495453140528291910),(1250,4058752127208035762198),(1251,7121298997548305088657),(1252,124258304303237),(1253,9408708775686396182673),(1254,1148550411970207920),(1255,572024230469492830),(1256,1108012516356202662),(1257,9076811512392852299974),(1258,1108009218089869510),(1259,106115557081245),(1260,8301904129064263073949),(1261,38387490413869084560539692),(1262,3837386689776091471910),(1263,140204711616560),(1264,123708817088672),(1265,69827377872990),(1266,1085491220154278048),(1267,1085491219684516000),(1268,123709756727456),(1269,16980590797),(1270,7121298997547902492832),(1271,1148557007831810236),(1272,463922444504735766),(1273,1085498367181136048),(1274,1035937873579024425),(1275,139105000104124),(1276,8855473099851636269140),(1277,69827377684542),(1278,1108012517093875847),(1279,9334921797192333394068),(1280,959382182505652377),(1281,572025879736934494),(1282,1022420481855627428),(1283,1148544912062750855),(1284,4169432575156343152648),(1285,1022418282630906004),(1286,9408965512751396298927),(1287,1139534414541717664),(1288,1148541614467629206),(1289,127008023036070),(1290,3837283095438514528273),(1291,4058752127208035786790),(1292,109407715909714),(1293,1139543210366345404),(1294,1040445876621869191),(1295,1148541614467727510),(1296,140202833707168),(1297,4686017992406793510960),(1298,1080943079768596521),(1299,6936718953624775065733),(1300,139104060145787),(1301,9334899247853350002782),(1302,69827377684545),(1303,1148550411634352305),(1304,1085491218744877209),(1305,954848893111279751),(1306,1139540460177817768),(1307,139101174472878),(1308,135255904018630),(1309,8855301925678172479529),(1310,69827377872958),(1311,138548934615101),(1312,9408947495606255337644),(1313,1080973869852729385),(1314,8892199939423304261792),(1315,139104060211364),(1316,9408979023552426016954),(1317,14647138180724011745284),(1318,222657480679500),(1319,17046183999),(1320,62126769553425),(1321,132506252460239),(1322,140203907621071),(1323,959366236700983428),(1324,4464621031974131597329),(1325,9408924972108412747945),(1326,9408708773486836179104),(1327,527407190828243891917175726150),(1328,7047444454062500708488),(1329,4169432588350818648072),(1330,382843355748802580),(1331,1148557009710989502),(1332,106115355779217),(1333,1837530776884428881),(1334,15944596389893),(1335,62126769537065),(1336,4575283472122610548780),(1337,1148557008100319422),(1338,5704458259),(1339,1148540514956067020),(1340,16980082875),(1341,468430992672219143),(1342,108313439338637),(1343,7674777890300112208007),(1344,1139527816331042964),(1345,1067415241476603984),(1346,8523595835),(1347,218258762702873),(1348,40134926082070),(1349,14295908373),(1350,9408965508355497582782),(1351,69827176046639),(1352,69825296998447),(1353,33853465129440271045066768),(1354,33853243727977340482420752),(1355,1040453574143418569),(1356,307043285919005528165165137964),(1357,468430992672825423),(1358,468396903785209861),(1359,2271751207637107473949635981131780),(1360,1148550411634475184),(1361,69826572197929),(1362,1139543209829433521),(1363,14610258205025279508553),(1364,307036333451750000147088588804),(1365,139102516584605),(1366,4575283472122811891756),(1367,1148550411634589886),(1368,130857387614409),(1369,8855337967673156640840),(1370,16980590701),(1371,3837283095438648746009),(1372,572010484829134927),(1373,69827377504315),(1374,25389360799404313821626372),(1375,8389140539),(1376,3837359656632179695633),(1377,131952670613609),(1378,1040449725718405270),(1379,968391031027835037),(1380,14610325770565971460142),(1381,4362461201),(1382,69826370846779),(1383,1819489987478298665),(1384,9408947493957323702462),(1385,9076798001594171441302),(1386,314465183056012789434441646124),(1387,1139540459775164573),(1388,9408947495606255362220),(1389,1148550411634450625),(1390,1040449725382860936),(1391,887266306096152584),(1392,1824027674583752780),(1393,52231030382600),(1394,22541666271239),(1395,1130504673687797908),(1396,9076798001593969074199),(1397,16912228437),(1398,968391031363379333),(1399,114362699792517),(1400,959382182505652371),(1401,77078245480486929828659406),(1402,77078356133924276226678990),(1403,1040453574142902404),(1404,140204713058509),(1405,2089209),(1406,40133852315655),(1407,12027664488512367419431),(1408,792726454291169289),(1409,69519728665474378209755270),(1410,468430992672694351),(1411,35738154803217),(1412,6510215247),(1413,140202431144134),(1414,563017030878896181),(1415,53332622778385),(1416,515044718053547161499015979150),(1417,34564065999672052511452006068327161988),(1418,1013431975842226336),(1419,7416460411875863240837),(1420,609136020865038158979241525385),(1421,132505111470256),(1422,6789122481387425898629),(1423,508963389319012425),(1424,572019281996005438),(1425,9408708775686396280992),(1426,1035937876733272169),(1427,828750302635262087),(1428,1017851452963856404),(1429,132506319233197),(1430,8855193826645483528232),(1431,3837386660635610390535),(1432,9335011871383769882772),(1433,15839584420),(1434,15839584452),(1435,1108003720128938134),(1436,14295834772),(1437,140204712665245),(1438,1842020078028251140),(1439,232759931426677612220204130308),(1440,161084493905996),(1441,14430150852),(1442,4169432575156343218193),(1443,1085497267669508272),(1444,1085491220154228896),(1445,1126035162276708530),(1446,14295908485),(1447,29139004497942),(1448,117111478526085),(1449,1148557008704118973),(1450,1148544913740783817),(1451,40134926082068),(1452,846776247090618516),(1453,1148555360108077278),(1454,123709957603409),(1455,1071983720075550921),(1456,1148548761964372158),(1457,1148550411231813822),(1458,83022926889047),(1459,1040449725517054102),(1460,1017921280006226052),(1461,7084410015749225414812),(1462,69826371108929),(1463,7416419872881677353108),(1464,139104999710877),(1465,869298094323605652),(1466,1040449724913057928),(1467,140204712665279),(1468,139104999809212),(1469,1013431975841890449),(1470,1108003719927685270),(1471,16980222140),(1472,14905478154053432549425),(1473,136903627645081),(1474,35738288988177),(1475,1076417492459208774),(1476,16711688345),(1477,1013431975909269661),(1478,1108007568553951367),(1479,1013428127551135879),(1480,139104396001444),(1481,34156250045217882449068076),(1482,15100272721),(1483,16711852180),(1484,40133852315665),(1485,77078245493997728710770894),(1486,118211795853513),(1487,117112082505881),(1488,118211795460249),(1489,1085481323140251784),(1490,16980271292),(1491,138003609215111),(1492,123709957873817),(1493,138554573168781),(1494,572025879736934462),(1495,1085497266528592041),(1496,1085497266528460975),(1497,117111478722713),(1498,140202833797328),(1499,14295400595),(1500,7121271971001933267104),(1501,139104395690171),(1502,8892402629995650343087),(1503,117111478452371),(1504,15503753380),(1505,1148541614736162970),(1506,140201759989950),(1507,139102516814029),(1508,4169459613796873543697),(1509,1135039063399170237),(1510,1108007568822427783),(1511,4169459613797343305769),(1512,1040449724912705683),(1513,62871706577752443885592712),(1514,139104395632797),(1515,6107619353),(1516,1148550410023805104),(1517,1085497266461343919),(1518,1148550410090963120),(1519,609136020754357694537387278470),(1520,869294244422172825),(1521,8523224517304988532871),(1522,118211795656857),(1523,14430150857),(1524,1108007568822427798),(1525,950367285595668612),(1526,1085491218744901768),(1527,117111478493331),(1528,7416419867933875028103),(1529,1067415241073754160),(1530,936859236566376601),(1531,7859141737249454194841),(1532,139104060170427),(1533,69826572460049),(1534,4169459613796068098093),(1535,572019281995948097),(1536,131404123218092),(1537,9335137998565105016989),(1538,47834460635158),(1539,1148548762367180998),(1540,8707881120222623891621),(1541,9076870067985174896847),(1542,139104060465340),(1543,1842018980395655174),(1544,123709689569481),(1545,1080990362527146057),(1546,139104999694510),(1547,6789194545579406041221),(1548,51682885648409),(1549,238718270792957957),(1550,12027736547755672788998),(1551,69824827367446),(1552,47833655091225),(1553,12818325552),(1554,69824827367449),(1555,22541666254865),(1556,950360688592978068),(1557,118211795820692),(1558,1148550411634335919),(1559,1080973868241920017),(1560,139105000063037),(1561,76473781971626089083576337),(1562,8301904132363334844569),(1563,5903647236803349586053),(1564,2056441),(1565,106115422920873),(1566,9076838540037326160007),(1567,138003005079700),(1568,77078356160951919358492861),(1569,7416352313939464470676),(1570,139102516641940),(1571,12839492371139302924316),(1572,14026547294),(1573,85767611654165),(1574,954875284611965093),(1575,1139543211977056432),(1576,1085491220153835665),(1577,1139543210634780829),(1578,8301940153461960220805),(1579,1148555359436914878),(1580,463918595274121235),(1581,4058752127208774099017),(1582,423386199231766547),(1583,463918595878494230),(1584,1837537373148790860),(1585,37782068160772245918105604),(1586,8486313007608073199637),(1588,7932928713543084351635),(1589,8301904129062719357064),(1590,7859141737248514539653),(1591,1085491220154261664),(1593,508963937866604583),(1596,2089311044680134223620899460161575),(1597,122060220211335),(1598,1040455223679312073),(1599,69826371084375),(1600,69826371051545),(1602,30830486416546749686530052),(1603,123709689569425),(1604,16980590765),(1605,124808865546388),(1606,6510329933),(1607,240187571441019956135555612716),(1608,191870819483724),(1609,37480021200333676290342940),(1610,1819479540909793286),(1611,3837386691974174916615),(1612,172882053839365383047538598453573272616964),(1613,18611017558423014092934938014148599854),(1615,51682885648391),(1616,16577634505),(1617,21761550277852453192908804),(1618,21762140573662811898560516),(1619,1623493642813708484612),(1621,4169459613798484222000),(1623,1139543211977023664),(1624,954848886466486293),(1625,123709018349721),(1626,8191322730618124664967),(1627,3542180232303420735516),(1628,572004986935435337),(1630,864795044384989340),(1631,1787942797505085444),(1632,9076838540038265684103),(1634,1783478785128718412),(1637,117111478493317),(1638,69824827506713),(1639,963883583378350217),(1640,959374484917608601),(1641,1108016365720846471),(1642,30830929165428868883472390),(1643,459421593857802316),(1644,828750302635253896),(1645,40133852299281),(1646,314474553411819013518439956524),(1647,382835107062530056),(1648,4058752127208035786803),(1649,68009936535594184767242373),(1650,3837386685927331012676),(1651,123709018349713),(1652,1148555359906750654),(1653,7933059319581075726472),(1654,12684107824),(1655,14430150789),(1656,47834460495897),(1657,1842007985816510510),(1658,31131795439656287464644612),(1659,309512213530320782689804173358),(1662,1112492474403037348),(1663,3837251556495415607321),(1665,1035941177416278183),(1668,69827377856572),(1669,162179173105668),(1670,257522661627091286292695138308),(1671,314474553005990655442641436716),(1673,4058752127208505663561),(1674,382843355748802585),(1675,7859182271293958594710),(1676,4169450606597887303728),(1677,6789122479188201316487),(1678,572025879736934465),(1679,222852783928994738480156295172),(1680,68723436593188),(1681,572024229798355023),(1684,468427692728459272),(1685,69826370871355),(1686,3136207726600731828249),(1687,3320796782122099875865),(1688,3837283095438514528281),(1689,1013431975439237265),(1690,1837537375027994718),(1691,68726724976693),(1692,14610393325660497461292),(1693,508942496182009901),(1694,572019281995948057),(1695,508967238012370989),(1696,123314603060305974304391213),(1697,108307734503444),(1698,508967238012371021),(1701,563012083211108429),(1702,468426593351049284),(1703,1819524072808636460),(1704,38387564232378275183771710),(1706,554003234286264358),(1707,4685981958661636603942),(1708,33551012273072582468943916),(1710,4169432579004164341805),(1711,14647097629632178044934),(1712,391835709247488007),(1716,1085491218744582297),(1718,140203907670214),(1719,572025878461669447),(1720,572025877991931983),(1723,307037844609024518433556971524),(1725,88859885123832280323784710),(1726,3837138962656105013265),(1727,3837242545447534395399),(1731,9335115454171709292638),(1737,139104395755684),(1738,292763115857453076),(1740,88255421988844984502124548),(1741,9408924964962526896304),(1742,4169450606598088564753),(1743,47833520742407),(1745,217707664867372),(1746,1085491218744918212),(1748,4501505510174121058354),(1751,139100905013276),(1753,4021858607171692167176),(1754,1148541615004565708),(1755,217711691604046),(1759,1783487578738401321),(1760,69825297096763),(1761,200119438647340),(1762,1139543212849496240),(1765,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2598599,get4 s2598599 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2598599 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf614a828b0e1d 0x1f920c0c18111c1 0x21523a1c5c10b92 0x2aca3a3c7e70b92) (w 0x248a492ca43165a 0x33523a4c4c30e92 0x13dc01f852d0a42 0x248c3a48ab38986)) (q (w 0x10d23a4c4c30aa2 0x20bc1f587d9129a 0x269c12787e70ba6 0x2ccc2c88293000a) (w 0x11744c4494d8bc6 0x130c2a889231b0e 0x2cb6355868101f2 0xfae2c883eb1151))) (q (q (w 0x2382454c41712a5 0x254e08683411652 0x178c12489cd1299 0x194c4fb42498b22) (w 0x2ccc4d38249049e 0x6ba124c5e30b22 0x233443e894d8ca6 0x178c2c888bd123e)) (q (w 0x31c62e9882698cf 0x1d1a124cc670491 0xa4c00282491126 0x1f841f58c708493) (w 0x27dc59686530d22 0x16843138239049e 0x92400285e31666 0xdc43ac43eb8526)))) (q (q (q (w 0x13dc01f87c519aa 0x248c29885210a5a 0x1d6626185a10aa2 0x269c1248401100a) (w 0x2cb62f1859107d6 0x1d6463ac5d30fb5 0x1d6614980050bc6 0x2cb43ac8c710fc1)) (q (w 0x142c883eb134e 0xfae12485e30526 0x1422e85a31565 0x201c2e487da8eb3) (w 0xfae149800507d6 0x1f862c88c091665 0x2c9465782811351 0x1f8619985e30fc2))) (q (q (w 0x2c942588bb1195d 0x22f43f08c67123e 0x3e42f183eb0492 0x3a124c293000a) (w 0x92456143eb87e6 0x1f02124c293000a 0x20123f0c31b126a 0x203a49ac5a10e92)) (q (w 0x10244ce49a79126 0x130c49a88051246 0x300a49ac9a7000a 0xe5449a876b0bc6) (w 0x1d6249ac24901f2 0xe1c4ce86b90812 0x1426185511246 0x6b4171475981f2))))) (q (q (q (q (w 0x60427183330766 0x13d20c0c5e30986 0x159435c81ad8b46 0x130c3ac8849070e) (w 0x269c49a80f9000a 0x171c6b487fe8eb3 0x41c40387c50f5a 0xa4c0028181021a)) (q (w 0x1daa0c0c759126a 0x1fb465782a9083e 0x1d640c087f30b8e 0x3e41ca8005126a) (w 0x248a0c0c2490526 0x50c296816108be 0x1d6626188e102b6 0x27dc1b880c511c1))) (q (q (w 0x2e446c9865b0766 0x604124832303c2 0x247c53c82368303 0x1fb632d86a88ed7) (w 0x1fd63fa85c10fe5 0x10d400784d912d5 0x19bc5aa87c1140e 0xa143ec880f0d1e)) (q (w 0x20242e687ff0e92 0x16440bf85a10302 0x201414980050492 0x604149800510c2) (w 0x353c39c83e48e93 0x219427a8983007e 0x203c0b5842b0ab6 0xb84199833f111e)))) (q (q (q (w 0x2f042e681d105c6 0x23841d98809087e 0x60400284c30d3a 0x254c2d087490af6) (w 0x5ae14980f90b22 0x5aa215c1811011 0x159427b49358592 0x1ffc407801f027e)) (q (w 0x1d2426189350f8a 0x3e42c889530492 0x10ac2e6816b01de 0x1c7a0b5c293000a) (w 0x5ac3e287c1046a 0x16440bf80f912a6 0x1443087e90492 0x13ca07cc2930302))) (q (q (w 0x5ae12480f91a86 0x8d63dd80991055 0xb3400789651879 0xbc414286590596) (w 0x3142e683710ffe 0x16440bf81e11012 0x604149800501de 0xc8c12480f902d6)) (q (w 0x1443080f90492 0x20a207cc2930302 0x15fa0b5c82b0b82 0xb1c17041818816) (w 0xa4e0a1815a8493 0x13d2215c14902b5 0x1ce439e8c1d0a1e 0x143c0a484f68e93)))))) (q (q (q (q (q (w 0x11fc287c73d0e92 0x7d601b81f48e93 0x2b7a49ac6910d49 0xac2774953879e) (w 0xf0448580c31307 0x47c5db40c38b22 0x29e6244899c9353 0x2662559cb53111d)) (q (w 0x23524c1c3cb1306 0x220a155c3ad0556 0x248a3c2c68f0f0a 0x11ec2058b3f0992) (w 0x124451b48d580d2 0x15fa248c3331b5e 0x261c3d64adf9572 0xe745c083a0965b))) (q (q (w 0x35ea5c0cd4f16a7 0x16444854bb183aa 0x17bc1e3859c976f 0x90c11d86349807) (w 0x12461ca84909813 0xe8c0b082811601 0x307614a8d4e9603 0x30f62c881e31331)) (q (w 0xcde19b83450e19 0x30761ce8c1d0745 0x319e19d834b0e19 0x2e0460e82290641) (w 0x31c616282de9703 0xcfc171823b0745 0x320e2e6862c98ef 0x16ec2db846f0869)))) (q (q (q (w 0x1a442768965078e 0x1644329865d0d26 0x32a661287fc993b 0x154464687491701) (w 0x1d262a8857f0912 0x2294525845d1591 0x23d42774ac989f6 0x238c1c28c98995b)) (q (w 0x11ec59f84c918fe 0x70c1374c998aa2 0xe546d78c449977 0x2cb407780ff1952) (w 0x1042661c0f91002 0x5245724cc78872 0x2bf60a48afc95cb 0x229422e84c91529))) (q (q (w 0x154427d895109ee 0x13dc13588669993 0x1fa2564cac9114a 0xdac65d4cc39986) (w 0x34a464c857e9977 0xdf41ce4c998aa2 0xccc30c8ce919f3 0x203c347888f0e3e)) (q (w 0x2cb407f8cc30f8a 0x2acc3eb471f8ffa 0x33a459d880e99d3 0x2cb407f8cc30e3e) (w 0x162c2b582468e3f 0x62421a424788d2 0x330e33087d8965b 0x35b238fc71f0fd1))))) (q (q (q (q (w 0xc9c1ba4ce988da 0xa401280c899f7 0x156c26484f69a03 0x1b2437381129a0b) (w 0x18cc2ed8d388dcf 0x1d046df84850c6a 0x1b340a68a4a8bb7 0x341e38f87ac829b)) (q (w 0x32342bf8525154d 0x344629a88c2954f 0x162c2ea84790201 0xa743c74d258d4a) (w 0x28943f2478f8532 0x1e3e0e387790f1e 0xfe42df847500ad 0x2ea42b2882080af))) (q (q (w 0x1e243e247e58a8e 0x49c694c80f1a4f 0x23d26a3cd071a73 0x3c0fd808100ae) (w 0x198432b84ef0796 0x341c27484d109a6 0x15e1ca830b1a8e 0x5d4694c1bd1a51)) (q (w 0x15e68380571a72 0x351e6838203113d 0x29f425d80b3018d 0x139c0618a37074a) (w 0x1a4426886a91912 0x162c2348bc7086a 0x5b40078d470616 0x49c095811b02de)))) (q (q (q (w 0x124413740b39a0e 0x5e404087db0ffa 0x2cc00783170066 0x4ac08d80ef00ae) (w 0x264c0b940b39a0e 0x27f427484d309de 0x13a4330865702e6 0x341c02b80b3062e)) (q (w 0x134c5b240578fd2 0x2ce6838d3909d2 0x160a0b6c4450a85 0x5b427b85471a52) (w 0x2cc02980510b7e 0x195c260866109a2 0x341c69c84e909de 0x1ff2059c057027e))) (q (q (w 0x67416f833304de 0x3bc0b181650fca 0x1f9427b4163827e 0x2cc0b184e90982) (w 0x1fa402b813f1a0e 0x255c3544057900a 0x21fc3ae40b38666 0xc5a0b1c58b08d2)) (q (w 0x203c0b181bd1a4e 0x15e683805702c7 0x20120b2c3410739 0x15e33587e900ae) (w 0xebc1d88275146d 0xc5e26884e682df 0x1f121d2cb7712c1 0x2cec248c7ad06ae))))))) (q (q (q (q (q (q (w 0x1f9632584f48a87 0x56c07f81491371 0x76c175495781fe 0xe3c620496185ea) (w 0x193c42e499386d2 0x1ff41a087c49373 0x8c4119839294fb 0x6cc34888f496cb)) (q (w 0x197427341b390fa 0x13b407781969883 0x34e62b58b5a9a53 0x17aa438c12d10e1) (w 0x2f6c11b45eb946e 0x196c349817f0636 0xe445b0431b8bc6 0x21f418d81b297b7))) (q (q (w 0xc6e6da8ba88367 0x1fa26a3c8830bde 0x150e44c8d470a86 0x2f0c4488b9f19f5) (w 0x255a5e1c88f09a2 0x28dc3eb87fb04b6 0x1aa45b888cf0666 0x33ee0e4846896e3)) (q (w 0x28dc30ec61d17b5 0x22445b54bdb911e 0x6f42358bc510f6 0x2f162b884690b02) (w 0x186c0fe83f90b7d 0xb7c2fb8ce083fb 0xe3c07f88070d82 0x1fa43ff87c51566)))) (q (q (q (w 0xfe644c8b3b0f0a 0x2acc0b5cc1302d5 0x15ac4d187ad07f2 0xccc6a3893109a2) (w 0xbaa1fcc883111e 0xbd446781e10cbe 0x12642c045bf86ca 0x2f0c5e284348933)) (q (w 0x2f0e23585b48c37 0x24c25e2cc3910f9 0x1aa2498c8830ae2 0xab451b4c139872) (w 0x338614183a09873 0x10b454a80630da9 0x3fc0b082930856 0x15442bf8c8d0a4a))) (q (q (w 0x10ae1c28ce08527 0x17dc2bf84790c71 0x178c43e86810d66 0x13b231cc9a70aa2) (w 0x2012174ca4705d2 0x7d410644ed8c72 0x29a405b8b1083eb 0xd661b48359146e)) (q (w 0x7b231cc1c50555 0x286420e41ed930e 0x25645580950982 0x139a4d3c4ed1011) (w 0xe3c1e086d70cae 0x18bc2fb87fd0ffe 0x220c2ea8785128e 0x332c58946d78b9e))))) (q (q (q (q (w 0x1ff43c987ff038a 0xa0444185ef0f0a 0x28644ab87ac9433 0x1b5c14381910666) (w 0x15fc2478479128e 0x1ff2247cdaf0fd2 0x154c407848f06ca 0x123e44787db134e)) (q (w 0x20bc1e08c410d51 0x203a36bc553128e 0x327c366448f891e 0xb7408480f70c9e) (w 0x1d0446181d30326 0x1f4c51b852504b6 0x1544646836b0666 0x3dc01b8ca292af))) (q (q (w 0x64c109820d0212 0xd5c46181d30522 0x15fc55c8c8d0a4a 0x252c4a385cf150a) (w 0xd6421a40f78aa2 0xf043d38095038a 0x324c3e4850b17ae 0x28dc12d80f70f1a)) (q (w 0x32341b580f90d3a 0x251c2bf8ab908f2 0x2a144ab85511296 0x1fa42a8857f1572) (w 0x2ad204ac3650fb6 0x25424740f78d02 0x217204ac7fd09da 0x255e4e783598c8e)))) (q (q (q (w 0x30ba50cccd110e1 0xdf431c87a11346 0x1aa432e86810d6e 0x2a2c5ab4a478afe) (w 0x332255ac7bb1056 0x197455a8401028e 0x15442bf8c8d0d52 0x1f6c2a88a470f76)) (q (w 0x13b6276848f012a 0x19744d186390f2d 0x264447b46398d52 0x1aa432e87b91052) (w 0x29a40e74a478c72 0x3bc0f687f90752 0x291c6838aab09d2 0x273c35b837d0c72))) (q (q (w 0x1aa432e86810d26 0x154427689471296 0x10d204ac095091e 0x1ff20f6c00f03fa) (w 0x29bc3ed4095812a 0x123e4d38333012a 0x269c247888f0dad 0x123c55187da891f)) (q (w 0x2564028095134e 0x3de4e780f71445 0x123e51185d51469 0x532276cbd71925) (w 0x15120a5ca4b0296 0x19c59e414d9922 0x1b5e0338a6c8c73 0x2b7a3fcc0671335)))))) (q (q (q (q (q (w 0x9ac30349a78aa2 0x191c4338a358d66 0x13dc01f8cd490cf 0x49c2774a4789ea) (w 0x84c1d986ce9497 0xa6c0388a150c6a 0x1cf43bd88668d9f 0x1f5c1e08a4a90cf)) (q (w 0x15ec04a4a15905e 0x192c18a84fa812b 0x1ffa534c85d07ae 0x2ce43ff4a6d8ba6) (w 0x190430785ea956b 0x149453545eb88f2 0xe2c35c4ab98afe 0x2c4e13d8a369623))) (q (q (w 0x71406683b1075e 0x310618082b90126 0x311a433c4c910cd 0x29a426486fd0eae) (w 0x2ebc3bf475790ba 0x178c0c8857f08f2 0x1dfe4c780950646 0xcfc31e82810745)) (q (w 0x203c63f89890bee 0x224c0a685110ffa 0x11ec3ab8baf0fd2 0x1a742bf8c8d08f2) (w 0xc8c2f1820301f2 0x263c3bf80950c4e 0x14461e08bf48647 0x55c11a89a11055)))) (q (q (q (w 0x11e428887fe846b 0xc8c3abc0950afe 0x103c00a83ba8647 0x1cac662477f8826) (w 0x154c19149898efe 0x29a607986d48647 0x14945544baf8206 0x15fc64684fb08aa)) (q (w 0x2fd429a8cc497eb 0x3c600880f10d9a 0x324a5fac3230f59 0xd5c5eb886d07ba) (w 0x3e434e857f191a 0x1f42623c7e917ea 0x2fd440c8b3b06ae 0x13b61ab84ec9923))) (q (q (w 0x3234648885515be 0x1a7462387f30afe 0xc8c6838bf501f2 0x214048800e95bf) (w 0x3c426581149923 0x13dc27d80110072 0x13b2078c15f02b6 0x1a74449885108fe)) (q (w 0x2fd42bf8c8d01f2 0xc8c6838c470fe6 0x266c0798c9889db 0x32342bf88d502c2) (w 0x31fc1c2860691ab 0xa4c3bd8c9311c6 0x269c3a488d50a1e 0x311c3f984ed10aa))))) (q (q (q (q (w 0x1a7456f857f191a 0xc8c6838bf501f2 0x51c07843238aa6 0xc8c16980f90d3a) (w 0x21428940f197ea 0x3c62a980f08647 0x17043dd8c490469 0x341c3dc42358b8e)) (q (w 0xf041f5842089db 0xfae61e809917de 0x154c11a450f8ffe 0x8d607880951126) (w 0x1d2640485cd0ffd 0x2542bf84790a22 0x13b4449855301e2 0x7643ab4235846a))) (q (q (w 0x8d43d680f10b8e 0x102443384f483b3 0x15444d3857f191a 0x201c1f5880f0ffe) (w 0x13b411a80f1012a 0x143a11ac62703b2 0x3c404a88090b9a 0x7642768235100e)) (q (w 0x31fc2d1892283b3 0x3234149814d0992 0x1a744078551134e 0x171c31381d901f2) (w 0x20243f4889301e2 0x55c38f88070b82 0x364a0ecc0f103b2 0x171c3ff81e10782)))) (q (q (q (w 0x8d60ec80f1012a 0x25411a8685100d 0x17043dd423583b2 0x139433342938f72) (w 0x19bc3e0835d0596 0xf043ff44098d1e 0x218440484f30b9a 0x3c404a81d9046a)) (q (w 0x10d466188aa812b 0x144418b842108ce 0x1f4a078c3c10132 0xa4a0ecc7d10b82) (w 0x204211ac16b01e2 0x1ec2149c8190b8e 0x2062272c7b90b8e 0x329a276c81b0b82))) (q (q (w 0x31dc17182c70292 0xd0407f82df02b6 0x14463b981608a1f 0x143e1a080ff0a1e) (w 0x2edc1f581e11a0d 0x168e04a880487d7 0x34a43d683b312dd 0x1ffc3f483d702c6)) (q (w 0x2c9444187db100e 0x178c352865d1346 0xf5c4b741638b46 0x201c3ff87ad0d0b) (w 0x224417483b30fb6 0x19744d18b2502c6 0x58e2f186ad0d4a 0xba64d7856506b1)))))))) (q (q (q (q (q (q (q (w 0x255a059c0b31319 0x157442e43598aca 0x18bc2428b930992 0xcfc35585d50202) (w 0xa641d18333066a 0xecc26084e68203 0x11e42a3840f10ba 0xf5c0e4858b0b0a)) (q (w 0x150e5ed85428e3f 0x1c7c3dd8359101d 0x175449a43598a86 0x11e45e3862d086a) (w 0x17e40e48cfb0b16 0xd64417882b0f62 0x20221acc543124a 0xd6440787579a7a))) (q (q (w 0x17bc30d43598a86 0x186e441888f0f0a 0x58c40383590ff9 0x2cc3f343598b46) (w 0x2ce1ca87a90c36 0xe5430d82e910b1 0x1e1614c89de8ee7 0x162c6928bc704c1)) (q (w 0x1e3c3eb426188d2 0x9863fd8261037a 0x31fc11cc2391559 0x11942478a23179e) (w 0x1e1413087f38bf2 0x98634e87730532 0x1fcc3df868f0201 0x9843dd87ab0532)))) (q (q (q (w 0x8e2059c69d0166 0x288c5e78c7f0ac2 0x20bc2fc80f7091e 0x1f7c41582990f0a) (w 0x2ce492869d0166 0x2cc080cc210fb5 0x1ffc0b185a306b2 0x186c17487e68167)) (q (w 0x311211cc3950f52 0x98614c812d19da 0xa6413089df0f7d 0x29c412283a284c3) (w 0x288c5e78c7f087a 0xa6413085f908ca 0x8e634e82391012 0x8e2130cb3d0e61))) (q (q (w 0x288c41741018202 0xccc356888f0baa 0x1f7c41582990746 0x58c49280b30202) (w 0x2152059c3590b46 0x1f8c42887851546 0x2ce059816306b2 0x17e407b8b950c65)) (q (w 0x1094024841a81ef 0x8e630d87ae8203 0x33ec21a42e98a86 0x31e21acc8210f7e) (w 0x273c27a86890876 0x11e42c085471aae 0xa442fc8c7f0c5a 0xba41ac843d81ee))))) (q (q (q (q (w 0x1d0c35285d50bde 0x130432e83c1062e 0x10d21acc8091346 0xf0418b89310932) (w 0x268c32e86a50bde 0x10f45b88820891f 0x1a942ea8809091e 0x268c260865d0e86)) (q (w 0x1e3c3e9435986b2 0x230421a8a4b08d2 0x1e3c2c5443d8f76 0x1efc60888bf142a) (w 0x10f414c80f7091e 0x2ce43a1840101f2 0x1f6c1ac83c1062e 0x197435285ef02c6))) (q (q (w 0x261c2d180b31346 0x3de0598b3901de 0x17bc60189750d55 0x304420e83ed086a) (w 0x332c5d9800f0106 0x198432e83c1062e 0x1ee2041c9a309a6 0x2ce40778083130e)) (q (w 0x25405980f71092 0x2ce5ff88088107 0x13ea07bc01b0821 0x31720b1c14907c2) (w 0x316468643598996 0x704699441d87ae 0x5241f089c4887b 0xfe65ed83f8891f)))) (q (q (q (w 0x8141d742398472 0x1efc0e4830104de 0x6cc2d182391042 0x205c5bb884e840b) (w 0x2ee42ca86a48933 0x15e451b8691062e 0x72467d8ba904de 0x8e441087bf0602)) (q (w 0x6cc27882050932 0x186c3d64205812a 0x20c1028395101e 0x1c7c3fe42058b46) (w 0x1eb404180f10ffe 0x2cc10240f18b46 0x2ce04181b301e2 0x20c05981b30469))) (q (q (w 0x268c330890a8167 0x3c63f5881103c2 0x17c034864b0839 0x80c0a3894518be) (w 0x8144c88ab4840b 0x1092059c0b30106 0x134c64882059822 0x5ac1e089a3062e)) (q (w 0x20c2d181b30166 0xa6c6be4083900e 0x2c61c080b08167 0x1b4a11ac3850735) (w 0x20aa11cc0fd1316 0x50c11c438194de 0x1c3224cc15b066e 0xd1414587ff0472)))))) (q (q (q (q (q (w 0xe741d081490286 0x1b9a058c15b0162 0x2cc4179434581a6 0x150e1b282f710e2) (w 0x15e6355859505e1 0x341c02b815705d1 0x1aaa174c083012a 0x7f448f80af0b2a)) (q (w 0xf1c1e5800f086a 0x197433284d309a2 0x22442a184ef0cae 0xb4c2c8869d025a) (w 0x150e61087ae815f 0x2bc54083650fba 0x1c7e04185a305d2 0x8da3a1c14702b9))) (q (q (w 0x1a442f785f103da 0x233c35686530d26 0x1f6c2a1859106ca 0x2bc38f8121026a) (w 0x2be04185a305d2 0x3c21a81fd0ed5 0x48409a85ef0be2 0x2a0435686530d22)) (q (w 0x2bc4088365119e 0x168c041859105d2 0x341c30d8056815f 0x247a0f6c083012a) (w 0x23d42bc800f03fa 0x199426984d10796 0x224427786570cba 0x2532174c591025a)))) (q (q (q (w 0x164443e85e3119a 0x1f6c61087ac8a87 0x2bc1ca81ed05d2 0xe0230dc0830b46) (w 0x1f7c199891f0a86 0x150e612882e8703 0x186c3d88381111e 0x2bc1ca81ed05d2)) (q (w 0x7b2057c5a30106 0x20c04a805707f2 0x15e2d180af0366 0x3c47a81fb0a35) (w 0x13bc32b84d309a2 0x4b461e859109d2 0x7b61398220812b 0x259411b89fd10ee))) (q (q (w 0x15c2df87fc84e7 0x2bf407e42e9815e 0x20244078b01183a 0xdc44b287ad0f8a) (w 0x16440bf833306ba 0x9cc00740fd83c2 0x9ce32c82cd0596 0x25464e80fd0af1)) (q (w 0x9cc0d9840905d2 0x5fc02b81e109e6 0x20c2c880af187a 0xe1424c8b0081fb) (w 0x1f14404880f0162 0x3c01981fb0f5a 0x3f407781210266 0x5fc61e81b30812))))) (q (q (q (q (w 0x2542c881e109e6 0xba404180af00ae 0x3c420485428163 0x16fc04a80b10f62) (w 0x5fc02b82d309e6 0x15e0418591015e 0x15c04183eb0185 0x30441f9841a812b)) (q (w 0x2ce418b8121001e 0xf0404a81e70b46 0x15e0418057176e 0x161a041c56f09fd) (w 0x17242d540958382 0x2c626784fe815f 0x56a061c60d1471 0x3f608380f18362))) (q (q (w 0x56a0d9caef001d 0x17545864273820e 0x36dc29586e685d3 0x1de21c0c6cd0e82) (w 0x174465543eb8532 0x2c1422b87e487f3 0x16dc0ff85b48813 0x126613a89ec83ff)) (q (w 0x394193819f0319 0x200a28dc6a901cb 0x210a2a1c6770cda 0xccc0cf88e70e52) (w 0x12c407c86910d52 0xe542c084b3039a 0xb940bb45798b0a 0xc9c2cd80e106ea)))) (q (q (q (w 0x105c20c86a91912 0x146c28185010caa 0x160434884d511ce 0x200a172c585037a) (w 0x15e4172837581f2 0xb9446e4419872a 0x15e62c2857b1752 0x1fa22c3cc670ecd)) (q (w 0x166c19981d105c6 0x110c32a84170d52 0x146c46785030a02 0x16042598585039a) (w 0x7340cf86a8839b 0x15e41ba84d511ce 0x3e42c286910832 0x67c54186ac882f))) (q (q (w 0x1e6c23c8585039a 0x1e942fc85c101f2 0x12c425987a10f3e 0x2ea4172419f8b02) (w 0x239c63e8af5033e 0x12cc20b879b09aa 0x160434884330962 0x341ff419f81f2)) (q (w 0xc9c072818d0a02 0x146c5f440e58d52 0xdd447380e50ce6 0x67c43f84bb0382) (w 0x160434884310866 0x150c40540e58b0a 0x39607280f9031b 0x13a428f832701c1))))))) (q (q (q (q (q (q (w 0x1aa4400869109a2 0x38607285850d22 0x3960af8ae90825 0x10b40a081450da9) (w 0x7360af899b033f 0x1ad2172c3e909fd 0x15b417243279aaa 0xdd61c5863085cb)) (q (w 0x244220bc56d1629 0x119c21a44198ce2 0x174c36788088887 0x1ffc3ed87930956) (w 0x11a45c184351016 0x16142b48cb308f2 0x32cc21a84ad0392 0x7242c2856908d2))) (q (q (w 0x147e2b68b7a8a37 0x29842568c170155 0xda451b8c4102de 0xec41d788f302f6) (w 0xc040e482b90126 0xebc13e88e88157 0x72428d8301054a 0x5bc25d8cb282df)) (q (w 0x16da0b7c51b0156 0xebc13e84990cb6 0x1a940e48301054a 0x336426b888b1632) (w 0x2f1c223813d029e 0x23cc147816f1966 0x72428d8301054a 0x5d459388ec827b)))) (q (q (q (w 0x72428d8301027a 0x4f460b867a827b 0xc040e482a50932 0x15a4070413d8a36) (w 0x72451b8a0e82df 0x4f60b7813d086a 0x2964147c5d50d4d 0x202c3ff87931012)) (q (w 0xec414080ab1706 0x7244f3851b0602 0xeac45a832d027a 0x146c1808a370762) (w 0x126410e40ab8392 0x23433d802b054a 0x5440a7800f0156 0x15b42c484670a02))) (q (q (w 0x72428d8301027a 0x20e33880828157 0x105c0b789e10869 0x141a055c1c90156) (w 0x240a9413d92b6 0x141428b8576865b 0x17fc35c43698a02 0x170c67244998aaa)) (q (w 0x185c1fa8c068a0b 0x57c008815a8a0f 0x19c42b78a668a2f 0x35b402a82d48a37) (w 0x12a61a684a880ab 0x2a522a1c1e718d9 0x2342144c2890516 0x199427f45778266))))) (q (q (q (q (w 0x3e440045798cb2 0x123436745a39006 0x18362a889568b7f 0x18b230dc3430735) (w 0x156c42e467b9726 0xba42cf46938992 0xb8c16f81d10c92 0x15c41942e98686)) (q (w 0xd0c16e46a581f2 0x1b3e2ba8a768d4f 0x32da03ac43f00e9 0x1a3c4fb46e78882) (w 0x1dae07d8d5e8e3f 0x16b422d86450d65 0x1e160a985088ee7 0x1e3e2d68aff0b55))) (q (q (w 0x1a7e324869f05bd 0x26b23cdc3030cfd 0xdc0ae47a98ade 0x3d408286d2806f) (w 0x16d413c86228f57 0x1cdc3c747df8b76 0x235c1d847e58e82 0x15644a347e78756)) (q (w 0x93e12782508fd7 0x13d2128c2570b3a 0x2e323f9c4c90a1a 0x15a45c647fb8ada) (w 0x1a5c3f08c0690a3 0x2d6c305865b0d2a 0x13e632384f88fc3 0x1a8a433c8ff1235)))) (q (q (q (w 0xd4638785d906a2 0x13aa438c4b519cd 0x23f4007412b8256 0x13ae2818b8d029e) (w 0x23aa43fc07b001d 0xe8a086c9ab021a 0x17c20e48bf852e 0xfd4061441d80d2)) (q (w 0x186e14c861a8187 0x392460c54f09f5 0xfd44e948cd80e6 0x8fc1d148d58ce6) (w 0x134c57848dd848a 0x52415182a091d3 0x1c3438286d30e26 0xa8e1d1839d04be))) (q (q (w 0x6aa475c5d319fd 0xeea0d2c1a506ee 0xecc17443778872 0x1b4a47fc8e105d3) (w 0xaec10f492581e6 0xfbc6d2493185ea 0x4ae1e1812a926b 0x1bb421284a51239)) (q (w 0xd945e543c3878a 0x8f411d82e286cb 0x13a401289948ddb 0x6f45258b2702f6) (w 0x25366e583a0923b 0x13a22f6c5ed0e65 0x1cce26e85370fde 0x29a3f7c3c709dd)))))) (q (q (q (q (q (w 0x48c0b940a78862 0x9fe13f80b892b7 0x273a4b7c5ff0e35 0x1c5c2a589758d0e) (w 0x1f922a5c7350e6e 0x4da39bc52d1536 0x15a43b147e58012 0x15024c5c5850b16)) (q (w 0xe2c1c4835186a2 0x1a0c21687190eb6 0xcc238cc5670abe 0x29743a544db89b6) (w 0x17dc4f1474b8376 0x199c28e869a9323 0x129c58d43318662 0x28f40d889e28a3b))) (q (q (w 0xab451b8aa48363 0x3b616780ec855b 0x38c28185190ccd 0x19cc26784e901be) (w 0x19cc06140df8b22 0x38e2f28b348187 0x14665858bcd07fd 0x1b3213fc47504fd)) (q (w 0x1a6e034847580be 0xff66b6805507f9 0x11ac233887b10e9 0x2656395877e90f7) (w 0x2db24d3c5f91aa1 0x19c41d249ab8ab2 0x244e3388912874b 0xfbc2c882790b75)))) (q (q (q (w 0x187e30f86230ce6 0x1062311c5210e6d 0x1ada20cc6110aea 0x11742074737946a) (w 0x11762aa847b0d66 0x103c20a803907cd 0x26be3388ad887cf 0x2a9a4e9c3fb16cd)) (q (w 0x151c2bf49ed8d9a 0x15362a688c2942b 0x28d60e282bf019d 0x1f92440c1311101) (w 0x15b421a400d801a 0x11d43a047e58ad2 0x28de11e83a088eb 0xdde20983770821))) (q (q (w 0x26ea51cc69515e5 0x1a6c0af4a598796 0xe8c1c18cf694bb 0x2442533cabf0742) (w 0x1a3c35f8c1504fa 0x2a0623d8b0894ef 0x5040a286cd0e82 0x9ee13d80b89507)) (q (w 0x29a54dc69b0e81 0x29e0de800b0246 0xf32552c59102fd 0x1022226c029089a) (w 0x1924254440988aa 0x192c18a49439286 0x1c9a18ac4fb09ea 0xa34393c141028a))))) (q (q (q (q (w 0x2a9e1ce83a302be 0x1b42556c141197d 0x1a6255ac38306fe 0x266400744d989b2) (w 0x174c2084699932e 0x1354497499780e6 0x28965128a3a925f 0x18a4230850d1219)) (q (w 0xe6c35b86b504c6 0xd0c3418b0d0882 0x28ee14b89bc8c53 0x58256fc4a70849) (w 0x7e44b94ae981fe 0x1b2c5ac87810b6e 0xbec2c881e1005a 0xe7c22088948d97))) (q (q (w 0x118428686830d46 0xbca1cfca3d10c6 0x1f843ee478192c6 0x12d404a47dd9036) (w 0x1ea633887a8896b 0x32342bf8523191d 0x19145c386c48fc3 0x8fc35148958d02)) (q (w 0x278a1cdc3470736 0x3824b1c86304d6 0x8cc05040e18ad6 0x25fe0dc897e8143) (w 0x150a4b0c36112c1 0x13544284543826a 0x21ee2ba887a90a3 0x3a342c5cb0d09)))) (q (q (q (w 0xf444604af182a2 0x2bce21d8c929183 0x10721e1c0910785 0xa2464d441d80e6) (w 0x2a9e0398aa68513 0x2e22edc5d10bb5 0x2e606780c904e2 0x214a064c0990845)) (q (w 0x201a138c82d0b8e 0x108257fc7ff0b8e 0x3bc00780531a86 0x5e466c817b0786) (w 0x72407c80990602 0xf0e56180048603 0xc0600283011585 0x214a191c323001d))) (q (q (w 0x7e44304b018b82 0x258445a8237043e 0xc8c16681e11876 0x144a191c2f5000a) (w 0x3012191c3230122 0x238421f815d08be 0x144e07c880c88bf 0x2194001845b1255)) (q (w 0xe0a38c0508be 0x149c271843f0802 0xc043d684c30a26 0xf0c19183010216) (w 0x2eac12b81a48603 0xc8e43581a484af 0x2cca22fc8610009 0x95c191845f03ba))))))))) (q (q (q (q (q (q (q (q (w 0x30141e780c90966 0x26d4621813f02d2 0x2ec07c83010986 0x2c0442b40c98786) (w 0xfcc27687f511fe 0x238400783b30842 0x32407781170246 0x3e418080050176)) (q (w 0x3a05dc3c30132 0x7842dc89c917c6 0x164404c87c305f6 0x5a629e87c48193) (w 0x2ec07c8323901a 0x17843b287288177 0x1f1c0ec87d30192 0x14f440640c9837a))) (q (q (w 0x1405d80c903b3 0x2ee1e180f90602 0x10fc29380030f5d 0x100416488e111fe) (w 0xe18080bb0a26 0x3d429c8d9f18c5 0x219422d88e1020a 0x13cc3f440c9980a)) (q (w 0xf0c28980c90766 0xe0a3845f0006 0xe00180bb0f59 0x78461d89651261) (w 0x2d1a05dc5911656 0xefc07140c98bce 0xc062b28a4681c7 0x35c429c85a10802)))) (q (q (q (w 0xf0e28985270986 0x164421a8b55101d 0x9b40ff445f8786 0x117a276c63d0b6e) (w 0x34e222fc00301c6 0x117c40785b98d2a 0x1d121e1c0030786 0x3e43d6880d1462)) (q (w 0x117e407871d0006 0x1f422f0c53d0f4d 0x2d243cf81bd1476 0x1c762e487b918a2) (w 0x12c422f856b0b01 0x6b44f1445f8006 0x1fa447f87fc835b 0x1b840f082bb0216))) (q (q (w 0x117c6cd880e8217 0x1b0228ec0030a3a 0x10d430885711846 0xc22f880f0ffa) (w 0x147414082bb0216 0x42e3ed85130006 0x27ca28ec347160d 0x32a415d85651322)) (q (w 0x1eb428980030fb6 0x1724403410b8216 0xf0c002810b0dc3 0xefc52a84348217) (w 0xf3c2038da50e8e 0xc26184f5035a 0x42c289845f0786 0x225c0014745800a))))) (q (q (q (q (w 0x31923a2c7450a8e 0x3bc00f8b6f05f6 0xecc60288e1027e 0xc2038077079e) (w 0x7e3a2810b0786 0x55c00285470e39 0x1d1400f87e30216 0x7e28980030786)) (q (w 0x10d429c8453148d 0x13d41e78da5077e 0x10042618527003e 0x1d14289845f0006) (w 0x7c5188818803f 0xc1e1810b0e8a 0x24ec13685b68007 0x24da00fc66f0cb6))) (q (q (w 0x1de30585b90ec6 0xf3400480251605 0x66c0ee86430956 0x1dc59282b30bce) (w 0x2bfc00240778462 0x15c41fe80030217 0x24ea0cdc00309e2 0x182c5ad86c1185a)) (q (w 0x1f242e387d084db 0x66c1368afe85f7 0xc00284dd00ee 0x1de00180050e92) (w 0x19420cdc7490009 0x784346426d99ae 0x1ffa1e1c59109e6 0x3ec1c0440798ea)))) (q (q (q (w 0x3641db4381821e 0x10142938c0504da 0x1429c84c311c2 0x10b42ad873681b3) (w 0x130c06e44058efa 0x35c429c830081bb 0x374180c82f0a4e 0x168400180770986)) (q (w 0x1dc261830081bb 0x36222fc0030b42 0x3662618d710d06 0x168406c85a70809) (w 0x1a0c29c84c31ae2 0xc06e819b0c4e 0x101603b880f08be 0x16640128637044d))) (q (q (w 0x13cc0f083c30d96 0x1dc40743c38b22 0x1fa445883c288bf 0x3641c084070f5a) (w 0x174c2d080f909ba 0x14e42618d71000a 0x101c05d87e88787 0x142d080d90702)) (q (w 0xf0c29c84c31ae2 0x66c20280dd08be 0x1dc26183010006 0x3e440685a10006) (w 0xe001800515fe 0x1d54216868306a1 0xefc21a40778e16 0x2ee49a80c318fa)))))) (q (q (q (q (q (w 0x207440980031029 0x3761e2859a81b3 0x2e32180c67313a1 0x13b21a8c6710ade) (w 0x16d40f381e11152 0x2cd459985910ce6 0x3e402b883483cf 0x13fc25283fe8703)) (q (w 0x194c2178581174e 0x116c6b743c38cba 0x116422b89e2880b 0x10be391842c880f) (w 0x996132826b0b61 0x166222bc08f12b5 0x13444d1445f8cc2 0x273406a8a5a894b))) (q (q (w 0x331455c40d58576 0x13ce268889089db 0x2fc22adc3871709 0x31a400745b582a2) (w 0x16d617b8b170b6a 0x18de0a784d7143d 0x1a3629385391525 0x18e60ad863902c1)) (q (w 0x153c2a485330859 0x15444b145499a6a 0x1a6c66384128d97 0x18243ba87770e2e) (w 0x1c2e543894c8c13 0x17f62fe81ef0b59 0x15fa215c42b1a59 0x24ec362471d88f6)))) (q (q (q (w 0x174c55b46218c42 0x1d16143871a8e47 0x146a3a3c3850da1 0x1e0c21a47559846) (w 0x1b123b1c60b0b72 0x169a2d9c5090b66 0x1a6c0b0815f028a 0x2a0453a842d0e82)) (q (w 0x30da2d3c5210a5a 0x102421647658246 0x97413185b08eeb 0x22523c1c2650742) (w 0x51c27d479f86fa 0xd6428b868a8f87 0x1a2e2a9886d028e 0x34ba2bec57d1311))) (q (q (w 0x8023e8c55f0ace 0x8f43174201808e 0x10cc51c47e38d46 0x207626384e28feb) (w 0x3562027c471009d 0x2a14646857f047a 0x26344d58a9111c6 0x110a238c3870742)) (q (w 0x21962cb8421088e 0x32ba44ac57113c9 0x16440ff48a9855a 0x1fa20ffc66f0c16) (w 0x127c21a48b592e2 0x23fe02b880c91c3 0x1fee42887fb0869 0xeb2498c5911655))))) (q (q (q (q (w 0x1afa15ac361056a 0x20ea1d6c66f0d2a 0xca411b49358a62 0x230c318895e929b) (w 0x256e43186b508c2 0x2586461828b12bd 0x274a1ccc399139d 0xbe433f497182a2)) (q (w 0x2c5421a42f98fd2 0x15cc3fa49898ec2 0x26ae2d1880c9323 0x26d64018cf11001) (w 0x23dc485802b16d1 0x19dc32a86570782 0xbe43cd82d3136a 0x2e243d687ff04ee))) (q (q (w 0x15c07c88368057 0x244e2b789128f37 0x2fa24dac1c30b09 0x106a4e6c6710ae6) (w 0x1a2c64243ed87da 0x15fc64684550072 0x57c2a9852310da 0xd3c684468b8a2e)) (q (w 0x17b615b85ec869f 0x27463e680030f95 0x20d24e9c569112d 0xb8a4f2c8410006) (w 0xd3468489f38486 0xe241c588c2943f 0x14bc29b87ca9473 0x296e010800e948f)))) (q (q (q (w 0x20fa1c0c3811081 0x14cc68746a58d4a 0x2c0e39487929603 0x21ba582c1031a3d) (w 0x136421a4b07866a 0xf261e4843489b3 0x1f1258ac6491619 0x12b42c549d993b2)) (q (w 0x2c661a3870e962f 0x1f8258dcb1505bd 0x2afc1d1828d0506 0x1b542a44b258aa6) (w 0x2d664b981aa9663 0x16f25b3c5370f89 0x3e457545bd8e1e 0x2db629c88c296d3))) (q (q (w 0x2dbe166812105e1 0x1d960b9876510fd 0x108425f816d0845 0x8dc0f685b682db) (w 0x185c5b041ed92ca 0x25965788af690ff 0x1612123c2470b09 0x53c57b458f8b1e)) (q (w 0xec4e3496592ca 0x1344274403b9396 0x28764fe8a1c938f 0x2bc62bf850d0299) (w 0x5b2577cc1115dd 0x2c5a0b6c04500a2 0x12b404a4b178382 0x204c07c8814812b))))))) (q (q (q (q (q (q (w 0x185c2ba891096c3 0x1e8661787a08c2f 0x162a5b8c5ff0bb1 0x10d25bbc1cb190e) (w 0xb3c26c4b0b9616 0x136658b8a20859f 0xb661a682d90d45 0x18bc31a843b1725)) (q (w 0x18d64d987f08877 0x288633b866d0b45 0x81258bcb031011 0x230a102c3c1094a) (w 0x3e40ec44c5898a 0x275633689d496f7 0x1fa25c1c6710fe9 0x15ac3fa436386c6))) (q (q (w 0x1fa22b5c66b0cd2 0x23d45a142ff85fe 0x21d423789108feb 0x26ba43ac6710aea) (w 0xafc5e94b878bce 0x4c452c41bf837e 0xafe13f80c68263 0xd661ac81470d15)) (q (w 0x1a2e034810302b9 0xeaa5cac1471731 0x10d21d7c3af1872 0x2a443194ba782de) (w 0x15642384bab8c02 0xd662a9835888e3 0x1fa22bbc5770fd1 0x15b45294bb38266)))) (q (q (q (w 0x2ee62558580976f 0x184e3098bbd0d79 0x1fa25dec69b1335 0x15cc28c4125824a) (w 0xb343f445198866 0x2f1e32782d8859b 0x18ca099c13316b1 0xe825acc601151e)) (q (w 0xbdc3f446b18d62 0x288e1218a2285ef 0xc725e6c0ff18ed 0x23741d18b0d0476) (w 0x121420a431d867e 0xdb43f44b0d887e 0x76e0ed87e886db 0x1fa2175c2eb0fd1))) (q (q (w 0xbb43f442ef85de 0xd861b087e885db 0x1fa2096c12d0fd1 0xbcc3f442f185e2) (w 0x4de169813685e7 0x1fa209dc2d30275 0x4643f4412f825e 0x48609087e88233)) (q (w 0x1fa2094c1290fd1 0x4d43f442e785ce 0xbd617a87e8826b 0xdea0efc1df0fd1) (w 0xb2c3f4437b85a6 0xd6e1ad87e88597 0x1fa21aec35d0fd1 0x7943f441e183c2))))) (q (q (q (q (w 0xc26169830883cb 0x7a2185c2d30615 0xdc43f441e985a6 0x224644887e886e3) (w 0x3a24b9c9730fd1 0x29143f440e985a6 0x8e01187e8948b 0x1fa2500ca010fd1)) (q (w 0x25e43f4436f86de 0x247e48f87e892f3 0x1fa24dbc9b70fd1 0x282c3f44a05940a) (w 0x27fe4ff87e89417 0x1fa252bca570fd1 0x2b1c3f446c38d86 0x221e44387e8958f))) (q (q (w 0x1fa244cc8990fd1 0x234c3f448cb9196 0x47608e87e891a7 0x1fa25b9cb730fd1) (w 0x233c3f4432b8656 0x231646287e8919f 0x1fa25e7cbf70fd1 0xb4c5f54bd397c2)) (q (w 0x2bb657687e897b7 0x1fa25f0cbe50fd1 0xd543f44bd597aa 0x2f8e63487e886ab) (w 0x1fa2555caab0fd1 0xb4c65e4be599fa 0xe36169838c97d3 0x10a2197c32f0fd1)))) (q (q (q (w 0x1b1c3f4442985a6 0x100e20187e88d8f 0x1fa2463c8c70fd1 0x27243f443d987b2) (w 0x2dae1698b6a9393 0x1fa250cca190fd1 0xb4c68345438a86 0x30606087e897d7)) (q (w 0x1fa20d2c2d30349 0x23a43f4436586ca 0x232646487e891d3 0x1fa234cc6990fd1) (w 0xb4c0064b2b9656 0x1e063c087e8801b 0x1fa212bc2d304ad 0x79c3f442d389e6))) (q (q (w 0x13ce57387e883cf 0x1fa2573cc290fd1 0xad43f445b58b6a 0x2dbe5b787e8856b) (w 0x1fa2498c9310fd1 0x4cc3f4403b8076 0x1fa649984e28267 0x20d2499c0150026)) (q (w 0x84a41ac8390cd6 0x37214dc5cf0536 0x157c51c40dd8b22 0x137c13648398ace) (w 0x101c20284129473 0x43c37a82e297e3 0x2fd62e685be8deb 0x167a574c06f15d1)))))) (q (q (q (q (q (w 0x11162f28643088a 0x1c625fbc1031835 0x26fc21a47199a96 0x20d407c884097ff) (w 0x1a5c1658666906b 0xb2c1ad82f08ccf 0x304463e8b8286b7 0x2d262b785891692)) (q (w 0x232c34c866111ed 0x23a420d84250092 0x2b4e3388ad29707 0x296a58cc3391631) (w 0x81459c84d3001a 0x1a0c66e400d9346 0x300e4b48a1a94b7 0x19c434a85730d75))) (q (q (w 0x83411f8d08980b 0x1d02106c1d3069a 0x301e08186cd191a 0x36ca60ac61f1561) (w 0x15bc5d44c1783a6 0xefc2f285969837 0x177e22085de9847 0x100a614c05d0425)) (q (w 0x4941764c2d83c2 0x177c69b4c2f86e2 0x1a5421a45df8456 0x30e602b8802986f) (w 0x268261dc6490d45 0x1d9a4d0cbef10d2 0x74c0ea864d0bfa 0x34422fec2e305be)))) (q (q (q (w 0xf044324c418a4a 0x2fbc43484d10cc2 0x29fa432c9a31342 0x260c09b4869893a) (w 0x139c277866109a6 0x10d209bc8650782 0x3c61180851746 0x26a433084d117b6)) (q (w 0x4dc1e084e7133e 0x10d424d83ec826f 0x4dc474800e87db 0x129c08044d18782) (w 0x1984443410187da 0x40426843ed9392 0x40609b83ed0782 0x200a09bc9510f25))) (q (q (w 0xc5c08043ed828e 0x308c21a41018782 0x2b42268c65b0d2a 0xd6440648878caa) (w 0x47c5df48e980ae 0x1fe03f8868823f 0x3a434c34314dd 0x25466158aed0242)) (q (w 0x18e631c8ae5175d 0x270c27a45498a92 0x13d62a785fb07ba 0x58e0b185171661) (w 0x22962a885f91149 0xb824c1cb4103ad 0x280a103c20719ea 0xe436a47198e32))))) (q (q (q (q (w 0x268e0f282f09343 0x2a124e1caad02bd 0x14945414a7f8ab2 0x30442c04a838a6a) (w 0x2b9602081f295a3 0x3452576c33518e1 0xba61a1810705d2 0x2cc604f812f0355)) (q (w 0x320a5a0c0c30ec5 0x11f43164ba38912 0xecc0e887e8977f 0x1fa608385970b32) (w 0x19b44ea885107fd 0x2d646398d5490a3 0x28dc1ce49d58bf2 0x16041e18442946f))) (q (q (w 0x34aa1e1c65d09fe 0x110e4af872508c2 0x13fe2af85670859 0x1c1432287350f1d) (w 0x355239acacd0d6a 0x214212eca8f04ba 0xdca3c7c66b0866 0x129c2f488d90c26)) (q (w 0x129e2fc862286e7 0x17a62b780e115a1 0x244a005c00b0659 0x3a4497432d8d1e) (w 0x11ac60540e991ce 0x188e2fb84768c27 0x1a3c4c08be90d51 0x10cc21884ba8d53)))) (q (q (q (w 0x1d04549899490a3 0x180c2b0846291b3 0x17e443c4463880e 0xf7c47d82dc8ac3) (w 0x1bcc087876b03ae 0x1f84540854c87bf 0x17f448a8c968a9b 0x193416282c703aa)) (q (w 0x17f62e582df05c6 0x105420780111341 0x239e575880090f3 0x23ee52389350fa9) (w 0xa8a489cc3d11cd 0x19cc2d142a3863a 0x200249acc3d125f 0x7b41af8981930a))) (q (q (w 0x16440bf8c3d126a 0x78c4898bc1004a 0x136c283843486bf 0x203a0c5c1a90316) (w 0x20243ff818b0fd6 0x2e440bf81ed1302 0x1644142802d124e 0x2f040148025187a)) (q (w 0x24bc1af891303c6 0x211a014cc3d1226 0x16ea0bfc83d01f2 0x2dd20c5c5b70dd2) (w 0xc40141a9878a 0x2014142c80103db 0x20e1f7808286bf 0x36720f0c1e10fb5)))))))) (q (q (q (q (q (q (q (w 0x2f8440144db891a 0x89e11387da8dd3 0x2004011836302d1 0x7244ff817b101a) (w 0x1ba417b8129100a 0x7245f1800e9227 0xd8c179492f85ee 0x200c4978804926b)) (q (w 0x198c17649139226 0x24be29e88008cc7 0x203459381250f8a 0x201417b81c90156) (w 0x1ba640186e91226 0x244e09283630181 0xbba4cacbd1001d 0x239a08cc119059a))) (q (q (w 0x1ba4401869d17c2 0x291e5f088009343 0x1f223d0c97d0f41 0x6ec4ff47c98a62) (w 0xa6a4bec2f7024a 0x14c43c687d300e2 0xb23e9c1d10f92 0x1f6c17b87d3140a)) (q (w 0x20344be84dd12d2 0xbca4ffc6e91342 0x1f6c17b89ff0fa6 0x2684406897d12d2) (w 0x20344b488bd0dd2 0x25a413747d39342 0x20343e982f7038a 0x291c401426f9342)))) (q (q (q (w 0x6ec5fd878c8fa7 0x202405f8531038a 0x9bc2da81bb1806 0x268440686e90fa6) (w 0x268440688991006 0x6ec1958bd284df 0xbdc47d812506c6 0x16d63e488228657)) (q (w 0xcac17b8c2d1301 0x202c374826f06aa 0xeac16588d684df 0x6ec489832f0762) (w 0x2314137432b85ee 0x71468d426f9006 0xd562a88862865f 0xbb21d5c65f05d9))) (q (q (w 0x28341d446e985ee 0xb2c0f2838f046e 0xbdc1d588b30dd2 0xf0450c41e58182) (w 0xa6c4198071104e 0x9bc0e885cf000a 0x1a7447d88328537 0x21944a587968dd3)) (q (w 0x173c00286e9128e 0xa6e14d879c8dd3 0x9bc3cbc0571001 0x22cc182880a8f3b) (w 0x144c3ce830585ee 0x202a3cec80d04de 0x154437447c991b6 0x1f9c0e2880f0536))))) (q (q (q (q (w 0x2dcc17687db0596 0x9bc3ce83051012 0xcac0f280c105ee 0x15ec278835e83cb) (w 0xbb2182c80b0537 0xbdc59381750d86 0x724195c26f09e2 0xdf41aa41e583ca)) (q (w 0x2d9c4024355874e 0xcae19581bb074f 0xeac19589f71019 0x20020f2c1e505ee) (w 0xb2c176432b90ca 0x3040f281c90fce 0xc40540c185ee 0x39c274830483cb))) (q (q (w 0x2e2413784f102aa 0x72417b8175164e 0x5562e7800481cf 0x25a4406836316cd) (w 0x30606080e7100a 0x9bc060812d0535 0xa6e17b867e81cf 0x9bc14d81e50fed)) (q (w 0x302073c0e70182 0x170400241e59176 0x2da45bd87ce8537 0x39c13781e5024a) (w 0x2043ed40c18182 0x1f6c33486788103 0x7962558cb281cf 0x2472137c8650ffd)))) (q (q (q (w 0x2be440642ed824e 0x1ffc4a385371012 0x151c45388050f8a 0x221459b8b7d086a) (w 0x3c0a88671139a 0xc1658787fe85ef 0x20143c9855910ca 0xcbc0e482f7101e)) (q (w 0x3c0a88d1702f2 0x88c3ed42f799d6 0xcbe23386408447 0x35b430583fd145e) (w 0x30140618bfe88cf 0x1b0e51784ab8c16 0x3561c880d503fd 0x1b0c2338b5509a1))) (q (q (w 0x19bc06a86bd0cb6 0xc4c56640d58c16 0xc4e15b825883ff 0x84a268c46112b1) (w 0x97c3b341f583ea 0xe8c01a839d179a 0x3fc1a0816102b6 0x6600c83448d7b)) (q (w 0xd161b680a30355 0x3a361c4b111c9 0x2d543e086e9859e 0x16445528a070fb2) (w 0xa44308ac30cde 0xa64308ac30e92 0x1e7640180570b45 0x1b123e0c3331159)))))) (q (q (q (q (q (w 0x17bc31785f70d9e 0xa43ce86710d1e 0xdf45278809072e 0x29ac58440298baa) (w 0xcfc67983979186 0x201401487c08bdf 0x293c1be879d0a36 0xa5438783968053)) (q (w 0xe0c29685210746 0x2024400802906fe 0x293c3ce851b100a 0x169c400439786fa) (w 0x2f5c28b8b3e8f83 0x1f6a28bc1470aa6 0x12c13d46798cf2 0x1f3e06087ac84f7))) (q (q (w 0x26421c0c3811069 0x19bc30b47d38ce2 0x146633885188c2f 0x2e6a0dfc4af037d) (w 0x5bc5bb44af8cd6 0x13660e084d88fcf 0x2dc212ec26304b9 0xd0c58d42638c02)) (q (w 0x62e337818a8fef 0x1a322d9c66f0b65 0x1a0c24b468d8a5e 0x1d960dc8764892f) (w 0x25821eec3dd08c5 0x414499423f847e 0xf0e32983c288c7 0x197c4bc894d0755)))) (q (q (q (w 0xc1e18387da8757 0x1f6a157c2af0fb5 0xacc3ed42b18562 0x76e0ed87da8567) (w 0x1f6a152c2a50fb5 0xaec3ed42b98572 0xc0e18187da8577 0x1f6a17ac2f50fb5)) (q (w 0xaa43ed42bd857a 0xa9e15387da8553 0x1f6a10bc2170fb5 0x25c3ed40938126) (w 0x26604c87da812f 0x1f6a046c08d0fb5 0x1f43ed40898112 0x21604287da80fb))) (q (q (w 0x1f6a0efc1df0fb5 0x7e43ed41f783ee 0x7ee0fd87da83f3 0x1f6a0eec1dd0fb5) (w 0x2443ed41e383c6 0x86610c87da8123 0x1f6a10ac2150fb5 0x25743ed421b8436)) (q (w 0x87e10f87da906b 0x1f6a10ec21d0fb5 0x8843ed4225844a 0x7a610181e88443) (w 0xb02187c203061d 0x80c18442c18406 0x80e101830a8613 0xc2e1a68c171a11))))) (q (q (q (q (w 0x166a20dcc110835 0x94c0f447db83c2 0x1a6a442c59b0b2e 0xc1c33e48ad8282) (w 0x22ee04c84209167 0x1d2a353cb150d4d 0xc941bd474b913a 0x231613a891686f7)) (q (w 0xd6428bca810a2d 0x4c17048d78a66 0xc32009c10302ba 0x10fc1dc430d8c9e) (w 0xd0428886bc91cb 0xbd41d4434181fe 0x1ee45c488188a23 0xaa411b46bd8cd6))) (q (q (w 0x80c04c47b98566 0xc247dc17502e6 0x108a489c1e3078a 0xf1c2cf44238132) (w 0x2d0c401491d8bca 0x29343864933878e 0x25662fd8bbe929b 0x10e06780430195)) (q (w 0x200c40389f10ffd 0x24d65d989348197 0x150414f85d71a31 0x1c3c368875f0e22) (w 0x15060468ce2853f 0x1ffa2ebc9b10e11 0x51c0ce80130296 0x1a0c4d889630e12)))) (q (q (q (w 0x1d7e3d68565150a 0x25763de80570f65 0x13c45f580570701 0x17e44b0c80d0703) (w 0x66c3af895d1902 0x19414f475f8c4e 0x40358bb080cb 0x175a14fc6ff0296)) (q (w 0x159414f85db0d0e 0x14ac68b87c48baf 0x1e744068d05027e 0x194586495d89e2) (w 0x176439e834f0a66 0x1ff4384814b12ba 0x28b44d8870d113e 0x20344b185d70d06))) (q (q (w 0x159454288010f3a 0x1d7c27885cd08ca 0x1963ff86270336 0x20b40cdc0571045) (w 0xa6c2fc89e312ae 0x23f2032c0650aca 0x46c656429b899e 0xa6c4b2800f0ad2)) (q (w 0xe1c314434f91aa 0x17e438c8bac8baf 0x1c6604082f68c53 0x34ea3afc0ef1375) (w 0x2f0c2c1489f867e 0x11ac50e81b291fb 0x19cc55885910c3e 0x3cc12441b387de))))))) (q (q (q (q (q (q (w 0xe401f815c8493 0x35606a881692af 0x117a076c18701d9 0x22ca0c3c4e904ae) (w 0x7ec25f445f8cd2 0x78c4cc43f387e6 0x40442546698b22 0x2f440d9495d904e)) (q (w 0x133c44e871892f3 0xefc56f47198012 0x25f609489b6877f 0x4a609481df05e5) (w 0x22124c8c1e105dd 0xb344c849998cc2 0x5e404089069323 0x1c0411149a182ea))) (q (q (w 0xcf46384701844e 0xe143028a3c936f 0xf044cc84e6870b 0x17042e3895c9333) (w 0x2274479495d9092 0x19c44c948f38576 0x29cc1928bba9327 0x2be421a85731492)) (q (w 0x19c42b98a76864b 0x1c7c4c987fc93ef 0x264e0ed838e8e3f 0x27fe21a8573170d) (w 0x89a1f9c60b07e5 0x7dc023823703b6 0x184443d8640940f 0x9c608082708c83)))) (q (q (q (w 0xbd4288899305e5 0x178c3a988bc8a23 0x6543eb42ad855a 0x196c5c8475381fe) (w 0x28360fc81ae9327 0x165c5c88c4f1899 0x21f4194865b0f72 0x2fe2194c5e3117a)) (q (w 0x160421a8a49088e 0x185c28d80ab02de 0xafa223c56f0ce2 0x345215fc0090112) (w 0x22f40cb83330766 0x79a0cbc7ad020e 0x29543ae41e78bc6 0x190a30bc519176a))) (q (q (w 0x167a159c5e70566 0xd445ef4a1983c2 0x3a50ec6710ade 0x28623b6c76d115e) (w 0x7a2f2c8f50bca 0x7e3058aa1126e 0xea010c0210135 0x7742f9403b8396)) (q (w 0x1a5c21a8619046e 0x164435f83ad0d82 0xad60e582b4875b 0x232c30e83ab0d75) (w 0x2c450e835108de 0xeae2b78671099e 0x17ce44e81c90761 0x30d230ec1fb043d))))) (q (q (q (q (w 0x70c6374937913a 0x299419983129433 0x179c2cf83b3089a 0xc4e40082c903ba) (w 0x28be5b18c370d7d 0x2e2c26a847901c9 0x18fa523c6710ade 0x7dc04d463f893e)) (q (w 0x281e503821e8137 0xc6e0e4872d0635 0xaec55089bf11c1 0x1eca470c60b0b72) (w 0x10d22f0c7bd0bc2 0x7244f389e903ca 0x7742f38b3283cb 0x26bc2f689fe937f))) (q (q (w 0xaec5ec8b470ade 0x279e61387928bdb 0x1eb440089e9818a 0x2926080880893ff) (w 0x77405182b104b1 0xac64c0880484b3 0x29562f881dd0b31 0x204549c08d001d)) (q (w 0x93412982269543 0xac40f0840284a7 0x1f043d64aa59162 0x2d4a561c8050ffe) (w 0x2c363938adf8da6 0x2c5640982730f5d 0x20c258dc3cf00e9 0x2d4a5a3c8250b4e)))) (q (q (q (w 0x151c39e8a7306fa 0x2a044a3852d0a42 0x1ff43ff88011012 0x2d66473879d100a) (w 0x2c7c1ef86f30f21 0xf7e5c988c30e12 0x239c5528b591009 0x144014791900a)) (q (w 0xbf42164aa59002 0x2b0a5acca6705fb 0x138443c47918f22 0x8f46ae487981f6) (w 0x2dce0f0821c96e3 0x1e7433884190649 0x89a192c79115d6 0xd6c1548a071526))) (q (q (w 0x22c408c81250d8e 0xc9440046c783c2 0x15bc53b4325900a 0xd7c3c8c80d0ce2) (w 0x29da5bac3250af6 0x2afc1ef4a778ce2 0x1bd449e831d0516 0x202429c83430a4e)) (q (w 0x1ff45ba880702d6 0x26c458f898287bf 0xb7c17186490c9a 0x260e29c86f50a4e) (w 0x1ffa5bac6a112b1 0x33e428d43df87be 0x223c406451b901a 0x5ac552851b0666)))))) (q (q (q (q (q (w 0x2a4c0bd451b864a 0x22c409281bd196a 0x146c1ef863702d2 0x10d21efc3250ade) (w 0x10c06680a5016a 0x1e1205acc870087 0x1a5426a83ff165a 0x10c633884330862)) (q (w 0x56c14a80690e4d 0x2a4e1ce83a302c2 0x29763938a5d0e11 0x2afc0828383052a) (w 0x29d4549839d0746 0x1eaa5bbc7ad1012 0x1a6c0b0815f028a 0x372c38687ab94ea))) (q (q (w 0x1eac3844b7d8706 0x2df41d0828b0e1a 0x2ddc4048339068e 0x7b428d83df0f5a) (w 0xf7e3ff87fd064a 0xc74079810314b9 0x146e549837f0706 0x10d21efc3df1001)) (q (w 0x185c19247ab9772 0xc942bd835f07be 0xf7e449880c864b 0x111421a849f17b9) (w 0x9a40f9444583c2 0x1e0c2b186088c2f 0x51c3e18bd7138a 0x1e0e62c83d70b8e)))) (q (q (q (w 0x1f1c25a8cdb0f29 0x2c8a52ec53d020e 0xdac0dd8a93855e 0x2034158889d0e96) (w 0x14bc4024b23864a 0x2c8e5618b2316ef 0x18b25bec32d1019 0x1a845c58b9308f2)) (q (w 0x14e44c1834d0a4e 0x26dc29e88090f8a 0x1eb4403856f020e 0x260e60d816b16fa) (w 0x70c1b18a930761 0x2df40b48b8785ea 0x1ffc1928b231306 0x15bc18989ae9307))) (q (q (w 0xc945918c1b1306 0x2224010821c8627 0xec1d485111466 0xbd45c3836103b6) (w 0xc4c19282bb0182 0x2c8c2b78983135e 0x19ea010c801064a 0xc4e29185330d42)) (q (w 0x200a192c1bb1211 0x8640080210216 0x29441d1802911cd 0x20140dc8793053a) (w 0x11e4021410b9012 0x151c4a5857f0f26 0x45c00788a70a02 0x19d447d89cd08ae))))) (q (q (q (q (w 0xa41d143a99012 0x2a3222bc29d14a2 0xafc2bf827b0a8e 0x27c23c849d018e) (w 0x5440a7800f0116 0xe82045c0990752 0xa041d1827b8052 0x1f1422b87930116)) (q (w 0x1a3c40487fd0a62 0x14c43e2810b15d6 0x10d2045c8050ffa 0x1a3c20c89f706e6) (w 0x1f14045852f101a 0x19c401088050a62 0x42e38f881e8117 0xe8a15fc47f1611))) (q (q (w 0xe0c1bf85ef05fa 0x14b415f873d16a6 0x2b2c38643738a42 0x51423186d3194a) (w 0x9cc53a816118ee 0x1eec21483a9960e 0x2ab2214c40106e6 0x14b40b0874108c6)) (q (w 0x41c58a8521057e 0x84214881b0f5e 0x294465244298116 0x29d423180350e4e) (w 0x1edc0b0815b18ee 0x10a440b884b071a 0xe3604580210802 0x1eb4214c1070751)))) (q (w 0x14bc08544578802 0x841c6880508ae 0x48c489408b8116 0x2643e288af001e) (w 0x18dc2f4880d0a7a 0x71b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123703179010133),(2,6980034645),(3,220453289377796),(5,10201784453),(6,8301994210401316962357),(9,238718269719232517),(11,88253540411941717050294276),(12,25388807397082652425232390),(15,1148555909863891152),(16,9408875422067821846568),(17,846777894210412596),(20,9335133431732418109501),(21,16711688264),(22,1017930077441392789),(24,76171181955672715442585733),(27,175654130839355399),(29,9408852893623250985012),(33,539804727765020336780639010951),(38,13825794191),(39,126457260597391),(42,140203907670151),(43,139102516093015),(50,7379269653164534194229),(58,57179772624966),(59,21104030014089462360109902238228889646),(62,79723788034088),(63,932355636938809479),(64,84121834545192),(65,9408879932815282159817),(66,110510113611816),(68,79723788017704),(69,42373807874515158517945252294643064872),(70,84121834528808),(72,110510113595432),(73,84122371432488),(74,1013431975707648145),(75,110510650499112),(76,110511187370024),(77,495228912380657396922425835560),(78,25692699257109127823933444),(80,7121222419309793493125),(83,1013422626637553797),(85,1139534415212847257),(87,4464607518428148318249),(88,1108007568553976006),(89,4169432557562009690129),(90,557138910629564697202163515527),(92,62871743399174749788635270),(93,1085494518890553545),(94,27204041017111690512547879),(95,1144000075715584085),(96,12953264180),(97,132506655056079),(98,85772108210197),(100,1085491218744737965),(101,1035945575461928982),(106,9408924972110693793856),(108,9150598488138068787264),(110,127007083233413),(111,1040451924875976851),(112,140204712927451),(113,132506654974153),(114,4990022472863264538348701790445576),(115,140204444229672),(116,76473634906646785942020149),(118,7748474770410060284051),(120,52231030382612),(123,3837251568588701106181),(124,16979255381),(126,427888698072670233),(128,16174981321),(133,9408924963312453517376),(134,382843356084346909),(136,4685909891720541315093),(138,25389360799403214108672004),(140,828752501658509364),(142,86321663098932),(143,117111478526099),(144,117107988783156),(146,86321931657268),(148,6936804518167793008680),(149,959382182840967301),(150,117108257234996),(151,86321663090740),(152,118211795460229),(153,7859096689706898915380),(154,117107988668468),(155,79167588868118),(157,7822104116319625445429),(158,8302003220902125445140),(165,1787980734951661572),(166,4575197900431155626012),(170,544997683157966889),(177,2535581006038756245748729921060882),(178,35738289086493),(180,10470006869),(181,1080990367828877417),(182,8523377657286786998407),(183,139103322202327),(190,2662693),(191,1144053407936053374),(192,436900845800972297),(193,1116994422614433833),(195,5111761495721462112248277280915509),(196,1126021967331434643),(197,77077544414125840653402246),(198,983126),(199,8043501078399339872396),(201,238715522013962260),(202,139104395731101),(203,1139543207077126197),(204,35738288889877),(205,9334953287748799856712),(206,51682885394454),(207,3320765255821773955076),(210,623979814585573784367605579829),(212,1040449724912566405),(214,38388006931717495716503634),(215,9076883578784056729766),(216,69827377872919),(217,9372026980363044200594),(223,8892253987565024190600),(230,3320765255823653019656),(236,16912130077),(237,95118829191208),(238,11611185192),(239,90718635196456),(240,11073388584),(241,11074052136),(242,1085491219684401305),(243,76473450493252542641373236),(244,774709854475821097),(246,123709420413013),(249,2140029502325107515398),(250,88859885123836129285840932),(251,96218475716648),(252,127005338427432),(253,127004801294376),(254,9076838540037728886919),(255,69826370838587),(256,126455515504777),(257,1116998273119723561),(258,123709353959560),(259,255031667983396377978766172164),(262,38388006927186405009727526),(266,91820295004200),(267,101716705206312),(268,101716705189928),(269,101715899654184),(270,6789194543930004275240),(271,828759099600830504),(272,792724804889280552),(273,828753601908244520),(274,828759099600601128),(275,828759099466383400),(279,37479061866046405432672284),(282,571992890830880815),(284,14942191478422131326982),(287,32946549349754469469339697),(291,140202833346705),(292,29139474259987),(295,779213455983091860),(296,8338811121962176454804),(297,1067454278367510568),(299,623994324093630006337891106869),(300,8707709974639147098152),(302,572014334193311791),(304,1463717709329129476),(305,38388006967750691788636218),(306,468430990793498671),(307,900803494196871191),(310,36876001039406278252265522),(311,14295441480),(312,76171219002310186616430697),(313,46732801155094),(315,2040023),(317,9335133431732418093104),(319,16040190086),(322,123709421158521),(324,2271852729299684337516471925555249),(327,139104999669869),(329,8486403099393105141824),(333,118211795427461),(335,982955827027461095863823540265),(337,170159794417140806412737738578635868225540),(338,106114751782952),(339,97318524297256),(340,132503030849576),(341,9334921800491338039441),(342,139104396042433),(343,106114751766568),(344,15034122396),(345,132505111207976),(346,8301904132362596393012),(348,106114751537192),(349,132504104607784),(350,132503030603816),(351,7584096335),(352,8855301943827497320489),(356,83568588398613),(357,12550823988),(358,12013690932),(359,9076816011044274528403),(360,71333560125763489279221905),(361,120410818682932),(362,140203907670182),(364,563017027187785773),(370,9076811512392852299977),(371,103916265185332),(372,562996687028002841),(373,846777896962129972),(374,1013427026496037017),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(378,106115287646248),(379,532378599941109804061609230468),(380,16711688244),(381,8486403079601895841820),(382,34155475169369098644045873),(383,16711360564),(384,127008023060646),(385,136902151184424),(386,109957673107473),(387,136901614051368),(388,864792843481686057),(389,38388006927186405009727496),(390,25692330236676303277309956),(391,1116998273120534569),(393,2535581006341209075088224736985132),(394,88859885128365020432351272),(395,14698586308),(396,1148555360108077246),(397,9408924968810951745689),(398,68723839246381),(399,132506251952273),(400,1819489987679658030),(401,16912711765),(402,7121271961105254645893),(403,4685968447862754230310),(404,9335137992516516249640),(405,13490135124),(406,1148557008301646017),(407,1085498365973160112),(408,76776087812551869449257115),(411,1819489987679600669),(416,35737684910105),(418,6383294111765480218676),(420,68723839320093),(423,69823768085969036104638598),(424,1148541614467727495),(426,3914970574576625371637837124608087),(427,47832312815641),(428,563003285574320153),(429,842263300809064500),(430,139100906020916),(431,117661972242528),(432,106115557072948),(433,106115556941876),(434,8855504620655411175476),(436,76775866352537745550262422),(438,103915459944500),(439,1139511872674177076),(440,139100905775156),(441,508960089911599157),(442,69827176570927),(443,97926828689894800309157892),(445,9298019304593834606645),(448,9334737114967692730421),(450,572025879065534511),(454,631421963886724035549405552680),(455,140200686117036),(459,9335133481763955286079),(460,4685981958661636603974),(461,563017027993190445),(463,38388006963242141405921340),(466,1148557007630491841),(467,15033663613),(468,25692330290720599659716628),(469,5172583969359257645684273605705780),(470,77078097838970448526164008),(471,9335137974922853679264),(475,27203967239142594794635270),(478,117111747322004),(479,132504910110856),(481,9261301476626448203991),(484,119860593467525),(492,1139511871331786804),(494,572025879065714767),(495,17114734716),(499,807168341448901064183173947460),(501,508942495577874461),(502,14361501719),(505,9408924972109150609448),(508,4169459609948582707241),(510,9408924972110023606472),(513,9334881253798960111668),(514,69827377619015),(515,69827377635407),(516,468430991934496847),(523,1013428127551529120),(524,1148557009375387855),(525,1013429776416293060),(526,31435871780660139847262217),(527,16979968157),(529,936859236700463144),(531,140204712976606),(532,3136270787441479450649),(533,38386531012022871490109465),(534,224306412503116),(535,174278633439308),(536,5172583968452710863933088239648902),(541,279807093713012224690040995884),(542,1013431975439212689),(545,2576143351179295940261280410353708),(546,77077913344505912628772904),(547,9408979015306290323609),(548,4868332964281059952614886513688712),(550,116561655931021),(551,4686036006804967399511),(552,1139523419156750481),(555,7416275711508206755880),(558,38387896246746154290192452),(559,140204443901992),(561,382835107062423557),(562,572019280922140745),(563,9408924972110023557313),(564,15101190304),(568,8523620417),(570,222852783929084810472502403076),(576,240187571441019951737509085201),(583,4058752127208035393543),(584,85772108226613),(586,58337681405931764137042065),(587,572025876515356719),(588,572019281593229374),(594,14698586313),(595,2576145825548512420449066393706568),(596,562979093835259945),(597,1148550411634532528),(599,9408965514404019552462),(602,1085491220153868433),(606,1080987069898621072),(607,130857387475110),(610,25692736177649662017519660),(611,3136320334185749331972),(614,14757823148216879308818),(616,33854018585813373099032620),(620,140202833322129),(621,4169450606597618802705),(626,8486403077402872586264),(629,9076798001594171539609),(630,123325043930958643830816797),(633,1130504672546816052),(634,4169432591650964299855),(636,67625804152854),(639,224308895670348),(640,122060220711062),(642,4169428079254102941764),(643,1148544913740849359),(647,3210026231940983791641),(648,77076142290418558675877928),(649,8322211925),(650,122060220457095),(651,436896997711618073),(652,1148544363515273416),(653,309519164669266585374983364633),(654,68723839180817),(655,1013428127551193233),(672,68009936535594184767217704),(673,117110337478708),(676,37783101264014816236085273),(677,98834371735454046510235724),(678,37782510873621169109844012),(685,69823350775825),(688,4685981958661636341798),(693,1148554810285105371),(699,118211795460148),(700,122060220711091),(702,257520848127757985293489741894),(707,1000271571706995785064201109508),(711,1013431972217225244),(721,16980295892),(722,140202833682592),(723,53332018798617),(729,5172633488774476053746941877870742),(730,954873082635100232),(732,1148550411634614491),(734,3579051199152825679916),(735,508963937396793361),(747,572025878998425653),(748,37783101318059662709833774),(749,980486898678163469707078221865),(750,140204712370228),(751,1639378991356272693),(752,1135023664800137240),(754,72845824371577529225871400),(756,1148557008301646025),(757,9335137995813775867985),(758,77077913344504265040207912),(761,8301904131263286157352),(766,279805581411845898707698786324),(772,171520924371698959144977193805692927156242),(774,4685981958111478079561),(777,1108012517094465743),(779,4095438417333848432646),(781,4612194960923569856553),(782,8523224521153279221800),(783,9372026984761090752713),(784,5172623587974540044265836049186988),(785,8191291231262276173935),(788,38388006967746843095334996),(792,572024230469156911),(794,136897586798645),(795,1148541614467260563),(796,1842020079907446809),(799,9408924968811018715309),(800,1148550410560725168),(817,1022420481855356980),(819,9408947487359112798260),(820,127007888285736),(821,2040039),(828,136905708019752),(834,3800421132488487018521),(837,328791911534084101),(838,4612190468320334037008),(841,572013783632502857),(844,1017930623573082164),(845,1787969185918369801),(847,68727731560468),(850,1139533865389334624),(851,563009331411722276),(852,5172640920948847739914203027439669),(856,38387564205351728073678896),(862,136896043286552),(864,140203706269886),(865,1139543212849635529),(867,1085453832127152168),(868,213856219611140),(869,572025878663061551),(870,218254266122244),(871,140202699579596),(872,213858904293420),(873,222652312633348),(874,224851335888900),(875,22541934731269),(877,508966138500735024),(878,3318025),(879,4685981960860726591535),(880,126451958226985),(881,139104396042404),(882,2535603291981519605143532657352750),(883,4021822603116570853404),(884,74357276762474696936571012),(885,3350805),(886,29140346839060),(887,3350811),(889,3252517),(890,46733271146501),(892,3350821),(893,31435871780652443064893447),(895,3252519),(896,8486331026406911295528),(897,69824827531286),(898,216057927548972),(899,68726725025851),(900,217707194990636),(901,3136239252897635049497),(902,222105241501740),(903,224854020571180),(906,76171182140333495109787796),(907,216060075294796),(908,7933059324528877953064),(909,4612068867280560570412),(910,53332622827593),(911,1148557009375387712),(913,4464472393944773500953),(914,4132561606655657492524),(916,62126769537041),(917,3252549),(918,132506252320928),(919,3318085),(921,7859258815443045720116),(922,21103725755664602350500046195415957548),(923,110621398517234025747955790),(924,3318087),(926,222657145061452),(927,26643054691),(928,217709342736460),(929,47830433693704),(930,309519165112046987189651079209),(931,14352138882237063446572),(932,131954818097257),(933,9408708769087514419240),(935,88253983147315782721110020),(936,572019281996005441),(937,628950013407263712472931180565),(938,9408979012007083122736),(939,1080933736470208537),(940,4685909891720541315092),(942,1085491219885859022),(943,118211795779605),(944,140202833862860),(945,1148550411634614478),(946,5792966772361092284561),(947,18135842856281024290144260),(948,18135842856281025699545094),(949,1787975784867209222),(950,8892344071655152361618),(951,3285357),(953,38387453524891683795820582),(954,123314270987379752888311884),(956,35737685065757),(959,97926828689898649003040838),(960,846777894948618292),(961,311997464038493762913328177177),(962,609133602644441523648273203334),(963,37479061875055253954797596),(964,69823350874141),(967,1121520016971981000),(968,140202833797244),(971,139096341798996),(973,1139542655241158743),(974,16980295801),(975,631423777164358608555522703423),(976,1080973871396167761),(980,1148541614467752086),(981,1085491220154368206),(988,132503634845736),(992,116554742702105),(993,51682885550105),(996,983142),(999,12952436760),(1000,4685900883421171097625),(1001,1148549861811642583),(1004,139103389196489),(1005,124257967702056),(1006,77077544396099341609599016),(1007,76775866424604137023455430),(1008,37782510954685962402512940),(1009,37783433377478385121165357),(1010,123710025162956),(1011,1139534415212847249),(1012,1062973762578063385),(1013,69826572460105),(1014,16980402364),(1015,14295867540),(1016,2039934),(1017,6107619398),(1018,119861197578446),(1019,563009331411722260),(1020,29139809804293),(1021,9076811512392852275335),(1038,25692551701197325070286852),(1050,136901613223976),(1052,572009384579162156),(1064,1080984321119551632),(1070,463922444504809545),(1071,16711360576),(1072,131956831363177),(1073,69827377741886),(1074,14295834777),(1075,1135039062661013700),(1076,563012080190791721),(1077,108313439240333),(1078,53332152991769),(1079,382838957635182617),(1080,132506252222609),(1081,7674552683927042113669),(1082,1148557007630516431),(1083,130857387319462),(1084,123616502361213118391427093),(1085,140202162659535),(1086,16980590833),(1087,1148544913673674942),(1088,117108525670534),(1089,17114833132),(1090,1017921276784058409),(1091,1148548762098712766),(1093,16980566252),(1094,16710631448),(1095,17114833084),(1096,117112082473012),(1097,17114833137),(1098,1148550411231813792),(1099,132506252460233),(1100,140204712665140),(1101,4464621033075656753200),(1102,106115288473640),(1103,508942496181952557),(1104,101709120864280),(1105,1040449725517078678),(1106,4685981958111478079510),(1108,1139543211977023681),(1109,117112082899145),(1110,1787969185918410761),(1111,1013428127148482695),(1112,101715093651496),(1113,136905707692072),(1114,106115557081140),(1115,6825997952931338715164),(1116,132506252288160),(1117,905332389907210280),(1118,16980517052),(1119,35738154770449),(1120,436896997912944662),(1121,3320765255823988736044),(1122,105014568730665),(1123,846777895552704564),(1124,959370087072161844),(1125,117107988676660),(1126,4990022472863264538348701790576665),(1127,139104999710772),(1128,14430150804),(1129,139104999415860),(1130,1040455223410835663),(1131,68725987008537),(1132,18611301549299293467516058235602255888),(1133,2039910),(1134,7315398701),(1135,16711688216),(1136,9408924972110761697320),(1137,69825498669118),(1138,178125716103172),(1139,16913170529),(1140,7858857964287333826585),(1141,4464440855001540362265),(1142,968358042658717828),(1143,118207768879236),(1144,8523620432),(1145,9335137974920638832680),(1146,119861063303365),(1147,117112082866324),(1148,117108257235078),(1150,609136323133431593377767932064),(1151,117106310848599),(1152,15168315597),(1153,16710533144),(1154,14295908557),(1155,86321931657350),(1157,124259109773476),(1158,33854018585810625662386222),(1159,8523358256),(1160,1148557009711120606),(1162,31131979875570177766735876),(1163,95668719894569),(1164,3320792278522472734724),(1165,1135039062660972740),(1166,132505447014564),(1167,139100905914420),(1168,103912238432364),(1169,572010484829143110),(1170,14942101404230292127748),(1171,139103389196452),(1172,9335160511064274591891),(1173,3320765255824928448516),(1174,4169401049959085973521),(1175,14228103197),(1176,132506654711860),(1177,14295867478),(1178,7859182271294428389428),(1179,8301904132362797785128),(1180,68723839320117),(1181,140204578291884),(1182,68723839246384),(1183,4169401049959085973511),(1184,4169401049959085973529),(1185,4612194960922965811241),(1186,5838675976),(1187,62128917299273),(1188,10133643272),(1190,3505273228957730586668),(1191,869298093920936096),(1192,968391031362994228),(1193,896324634721984520),(1194,9076816018191838306482),(1195,39034340671495),(1196,4169450606599632183369),(1197,2576175541549842782730036271595564),(1198,8486511197329034125408),(1199,4132561614353581309996),(1200,5608368711288796930101),(1201,69827377741871),(1202,1040453574142926980),(1203,105011884277870),(1204,139101174472756),(1205,9224480046622017282195),(1206,4169432588350818664516),(1207,314474553079813653936220782636),(1208,1040449725516685447),(1209,103915527053364),(1210,572019281996005467),(1211,382843355278901268),(1212,9372026980363044200601),(1213,382835108740366361),(1214,828760198239789108),(1215,846763051877277829),(1216,14228357217),(1218,10469777493),(1219,5838675988),(1220,9408852907368488968352),(1221,132506252402848),(1222,8523358268),(1223,131947905663049),(1224,828743705162055720),(1225,139105067212964),(1226,8523364146484884848772),(1227,4464440867097980248089),(1228,959377230407311401),(1229,29138735923205),(1230,6510272592),(1231,14295474309),(1232,6789122481387425939496),(1233,846774598091571252),(1234,572013783363952665),(1235,4685981958661636407358),(1236,14295474323),(1237,14363033724),(1238,1108007568553975958),(1239,9408924967162288283820),(1240,563017031214342189),(1241,69827377504309),(1242,123709957873821),(1243,68723436593172),(1244,463922444504735795),(1245,118211795779732),(1246,68723839205405),(1247,132506654711848),(1248,572013783363952662),(1249,218254735900676),(1250,4058752127208035762198),(1251,14698586260),(1252,124258303909940),(1253,9408708775686396182673),(1254,140202431144086),(1255,572024230469492830),(1256,8301998720048258031644),(1257,1085491219953017033),(1258,4685981958661636489263),(1259,106115557081245),(1260,8301904129064263073820),(1261,38387490413869084560539692),(1262,3837386689776091471910),(1263,140204711616560),(1264,123708817088672),(1265,69827377872990),(1266,8486515701484524347494),(1267,79167588868116),(1268,5756068777311282208793),(1269,16980590797),(1270,29319919442319331806986244),(1271,1148557007831810236),(1272,463922444504735766),(1273,490925348289355796),(1274,1035937873579024425),(1276,8855473099851636269140),(1277,69827377684542),(1278,1108012517093875847),(1279,954848893111238697),(1280,959382182505422900),(1281,572025879736934494),(1282,1022420481855488052),(1283,56221839806623085169639464),(1284,4169432575156343152648),(1285,1022418281489924148),(1286,9076883578784056729640),(1287,1139534414541717664),(1288,1148541614467629206),(1289,127008023036070),(1290,14966071376),(1291,4058752127208035786790),(1292,8892344075503711821981),(1293,1139543210366345404),(1294,77077507516134644034158792),(1295,572025875709927444),(1296,16980582612),(1297,38387859393793699971702821),(1298,1080969473349263401),(1299,6936718953624775065733),(1300,139104060145787),(1301,9334899247853350002782),(1302,69827377684545),(1303,77078097884008095141167294),(1304,1085491218744877209),(1306,72845455346594921403482248),(1307,4362584109),(1308,302088200514829742241441267733),(1309,562985690300915729),(1310,69827377872958),(1311,138548934615101),(1312,9408947495606255337644),(1313,1080973869852729385),(1314,8892199939422767284276),(1315,42373706450087739165605419674820091912),(1316,14295834736),(1317,117111142981785),(1318,222657480679500),(1319,17046183999),(1321,132506252460239),(1322,139103388934184),(1323,959350842263109684),(1324,118211795386501),(1325,38388006922695450907066412),(1326,40047557464884822791191784610265997337),(1327,527407190828243891917175726150),(1328,7047444454062500708488),(1329,4169432588350818648072),(1330,382843355748802580),(1331,4612091385279905538096),(1332,15089675356819968540676),(1333,1837530776884428881),(1334,109959283810345),(1335,62126769537065),(1336,4575283472122610548780),(1337,1148557008100319422),(1338,5704458259),(1339,140204712902871),(1340,62128917241929),(1341,468430992672219143),(1342,105563585749045),(1343,8523620411),(1344,6510207049),(1345,3578997129017047572484),(1346,8523595835),(1347,218258762702873),(1348,40134926082070),(1349,14295908373),(1350,9408965508355497582782),(1351,69827176046639),(1352,69825296998447),(1353,77076142290422958669430824),(1354,33853243727977340482420752),(1355,1040453574143418569),(1356,307043285919005528165165137964),(1357,27203708975718360653381641),(1358,468396903785209861),(1359,2271751207637107473949635981131780),(1360,84122438541352),(1361,69826572197929),(1362,14363033704),(1363,2693517401725474119684),(1364,307036333451750000147088588804),(1365,139102516387892),(1366,218254736023556),(1367,1148550411634589886),(1368,130857387614409),(1369,140204712976577),(1370,213859374194732),(1371,3837283095438648746009),(1372,1837530776884461597),(1373,69827377504315),(1374,25389360799404313821626372),(1375,8389140539),(1376,3837359656632179695633),(1377,123159531028632),(1378,1040449725718405270),(1379,968391031027638324),(1380,314470623664994976676645617668),(1382,69826370846779),(1383,1819489987478298665),(1384,123709958078665),(1385,9408839394920943370390),(1386,314465183056012789434441646124),(1387,1139540459775164573),(1388,9408947495606255362220),(1389,1148550411634450625),(1390,1040449725382860936),(1391,34154552760095171590275076),(1392,1824027674583752780),(1393,52231030382600),(1394,2619698892536864374823),(1395,950360687451996212),(1396,328791911802544145),(1397,16912228437),(1398,35738087759892),(1399,1013429776416292997),(1400,37480279454750158468251676),(1401,4575197900431356968988),(1402,77078356133924276226678990),(1403,1040453574142902404),(1404,140204713058509),(1405,2089209),(1406,47833654960135),(1407,126457259958377),(1408,38388006958739093681815596),(1409,79172421034044),(1410,27203708975707365537128454),(1411,382841706414252057),(1413,1148536116305559750),(1414,2292073233437636393316735562858500),(1415,53332622778385),(1416,69826371108911),(1417,1139516821416157327),(1419,131951059542076),(1420,1842040971433844782),(1421,109408386916425),(1422,6789122481387425898629),(1423,508963389319012425),(1424,572019281996005438),(1426,37782510923160765480796201),(1427,828750302635262087),(1428,1017851452963856404),(1429,132506319167540),(1430,9224371949235441213587),(1431,3837386660635610390535),(1432,6936696433976565342260),(1433,15839584420),(1434,15839584452),(1435,1108003720128938134),(1436,14295834772),(1437,140204712665245),(1438,1842020078028251140),(1439,232759931426677612220204130308),(1440,1148550411634614487),(1441,14430150852),(1442,4169432575156343218193),(1443,7896161336626363678745),(1444,1148541614467653792),(1445,1126035162276708530),(1446,14295908485),(1447,29139004497942),(1448,117111478526085),(1449,1819516376227233845),(1450,1148544913740783817),(1451,40134926082068),(1452,37783101232484672585867322),(1453,1148555360108077278),(1454,123709957603409),(1455,1071983720075550921),(1456,1139528367697559616),(1457,1148550411231813822),(1458,12886466733),(1459,10470006881),(1460,6510272597),(1461,7084410015748688412725),(1462,37782252659739282601525292),(1463,959370085729984564),(1464,508963937866719277),(1465,6789194543928124538920),(1466,37783101295548811465793597),(1467,15033409621),(1468,139104999809212),(1469,5839167517),(1470,1148541614467588220),(1471,16980222140),(1472,1819524076029878325),(1473,959381083329691700),(1474,35738288988177),(1477,1013431975909269661),(1478,1108007568553951367),(1479,1013428127551135879),(1480,139104396001444),(1482,47833654960145),(1483,16711852180),(1484,40133852315665),(1486,118211795853513),(1487,117112082505881),(1488,118211795460249),(1489,4464621033075992436809),(1490,16980271292),(1491,1139534415212953804),(1492,123709957873817),(1493,4685981958661032509487),(1494,572025879736934462),(1495,1842001386330562566),(1497,117108525670452),(1499,132506252402895),(1500,132506252460237),(1501,139104395690171),(1502,14647043586436918034437),(1504,15503753380),(1506,16980582641),(1507,563017029201076269),(1508,4169459613796873543697),(1509,1135039063399170237),(1511,7859141735599247138868),(1512,1040449724912705683),(1514,139104395436084),(1515,6107619353),(1520,118211795427380),(1522,1112492474402897972),(1523,14430150857),(1526,1085491218744901768),(1528,4686036001855554265096),(1529,1067415241073754160),(1530,544997682218082321),(1531,238718270792998917),(1534,4169459613796068098093),(1536,131404123218092),(1539,1967626491485306554723745086455814),(1540,508963937866588197),(1542,139104060465340),(1543,1842018980395655174),(1544,123709689569481),(1545,16980582588),(1546,9372026980363044241609),(1547,4021858611570007154696),(1548,51682885648409),(1549,1148541614467588249),(1550,1819524076029878332),(1551,69824827367446),(1552,47833655091225),(1554,69824827367449),(1555,22541666254865),(1556,3837138962656105013255),(1557,118211795820692),(1559,9334881261495541506100),(1560,139105000063037),(1561,76473781971626089083576337),(1563,140204578554060),(1564,139102583955577),(1565,68726724984883),(1567,138003005079700),(1568,3579019662959512485917),(1573,85767611654165),(1576,1085491220153835665),(1577,1139543210634780829),(1578,8301940153461960220805),(1579,1148555359436914878),(1580,463918595274121235),(1581,4058752127208774099017),(1583,463918595878494230),(1584,1837537373148790860),(1589,8301904129062719357064),(1595,35737685041172),(1597,122060220211335),(1598,1040455223679312073),(1600,69826371051545),(1603,123709689569425),(1605,124808865546388),(1606,6510329933),(1610,1819479540909793286),(1616,16577634505),(1620,105561639804953),(1621,4169459613798484222000),(1623,1139543211977023664),(1624,954848886466486293),(1626,8191322730618124664967),(1628,572004986935435337),(1629,1139534413736378525),(1632,9076838540038265684103),(1638,69824827506713),(1639,963883583378350217),(1641,1108016365720846471),(1645,40133852299281),(1647,382835107062530056),(1652,1148550411634598095),(1655,14430150789),(1656,47834460495897),(1663,3837251556495415607321),(1664,7674732831760427630725),(1665,1035941177416278183),(1668,69827377856572),(1669,162179173105668),(1673,4058752127208505663561),(1674,382843355748802585),(1678,572025879736934465),(1680,68723436593188),(1681,572024229798355023),(1683,85770430324789),(1685,69826370871355),(1687,3320796782122099875865),(1688,3837283095438514528281),(1691,68726724976693),(1695,508967238012370989),(1696,123314603060305974304391213),(1698,508967238012371021),(1701,563012083211108429),(1702,468426593351049284),(1703,1819524072808636460),(1706,554003234286264358),(1707,4685981958661636603942),(1712,391835709247488007),(1718,140203907670214),(1723,307037844609024518433556971524),(1727,3837242545447534395399),(1731,9335115454171709292638),(1738,292763115857453076),(1740,88255421988844984502124548),(1745,217707664867372),(1748,4501505510174121058354),(1751,139100905013276),(1760,69825297096763),(1761,200119438647340),(1762,1139543212849496240),(1765,217707664891948)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2598599 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc0de810d0f89 0xe342588bed0b12 0x8404580990ade 0xee40be81d68117) (w 0xb8c53285390486 0x41c1a187f70dea 0x84045845682fb 0x15bc44b408b8ffa)) (q (w 0x22e04588008487 0xe364db87250fed 0x1c9437981d70d4d 0x40c18e8abf1b96) (w 0xe7412f8533071a 0xe361a1831d0746 0xee64258b691085 0x22c4028b691005))) (q (q (w 0xefc3b0858088af 0x1ed224ec4b10132 0x224c406849d02fa 0xc55285c11086) (w 0x84200845713ca 0x2bac40b44578116 0x19d422b80d916c2 0x17c412c408b8116)) (q (w 0x96638882a081b3 0xe72045c08b1001 0x2a321cbc627072e 0x8dc13a82790d9e) (w 0x784110845101b2 0xc443e280970d1e 0xa0414582fd066e 0xe5c19980290742)))) (q (q (q (w 0x148415f87930e7a 0x189c4028c330a5a 0x203404580210d1e 0x22e47388048053) (w 0xa601480d98d3a 0x36401483df1011 0x82014caa50ffa 0x1a8421d42758bd2)) (q (w 0x1b6c5b642798a4e 0xa7413c43978a4e 0x2c5c3c983470672 0x201c0b48627087a) (w 0x9d4010880d0ade 0x202213ac7fd0052 0xf7a21dc0210486 0x9d421d445182d2))) (q (q (w 0x22a014caa50052 0x22e01488611126 0x84014824310c1 0xaa411340298116) (w 0x224c5bb880c84eb 0xa4142808a8877 0x14c440240299002 0x2cec473408b8f8a)) (q (w 0x1276402802908af 0xe961d287d313dd 0x67a045c49d0115 0x127613982bf0a42) (w 0x2b422c4c8611549 0xc401856f0fa6 0x1252045c0210116 0x118c24e44958572))))) (q (q (q (q (w 0x200224ec52d02c2 0x115c4c0408b8116 0x7b22f4c029100a 0x22c01085e90bda) (w 0x2012010c8010052 0x1ff4014c80906e6 0x16ec1fd827e8117 0x2a92026c04d0b6e)) (q (w 0xf242cd427f8e92 0x34042cf45e9939a 0x18bc3c984790baa 0x59c1408bc90c66) (w 0x16dc11182210bee 0x31a0b3c1e30b22 0x10d44288217089a 0x29c2c1817b0062))) (q (q (w 0x14f43e281bd0246 0x18dc5508167101a 0x25940f185e9009a 0x19bc2c885070ade) (w 0x1eb43ff8021088e 0xc640487490116 0x22c01882e90f21 0x2c2a018c27f0ffa)) (q (w 0xf144ca408b8fb2 0xc040fd83ef1176 0x14bc04587bc82cf 0x78c06e408b8f6e) (w 0x8dc26a8929001e 0x16443ec8a55086a 0x78e18081f903f6 0x22c0f1817d1019)))) (q (q (q (w 0x19bc2c88b5502ce 0x207a045c3ef0802 0x16442978b5503c6 0xc404588170cde) (w 0xdcc1dc408b8042 0x22e3fe808b100a 0x2bbc26b816d001d 0x31f41f780831422)) (q (w 0xc404582850107 0x22e21d80318042 0x7b20b6c5131005 0x84018808b1682) (w 0xc4559880c8063 0x115c3e2408b8042 0x201404580310a7a 0x1a540c4813a8117))) (q (q (w 0x31c21a81ab0112 0x1e4a063c4ad0146 0xd9c02680c719b6 0xeb45c5838f055e) (w 0x2d243ff85910a0e 0x203429e87c50386 0x19bc16487ad065a 0x22c0f68c1b0ade)) (q (w 0x334a018c0210062 0x76c00782370c32 0x100c09486630596 0xdc40928c2f07b2) (w 0x203415888b10cde 0x13656180310042 0x19bc2c88b5503c5 0x1364068021009a)))))) (q (q (q (q (q (w 0xb42258bcb05e5 0x16440f085990b36 0x13606c804c8117 0xb411b82cb05dd) (w 0x164449881e1141a 0x36616582ea818f 0x2460428091001d 0xaa409dc1f90449)) (q (w 0x6263ce880c82fb 0x136402852f009a 0x28345aa86e9046d 0x24c40f080e301ba) (w 0x3761f9866f0b22 0xb4225836505e5 0x16440f085990b36 0xaec25540e385ea))) (q (q (w 0x78e2b784268357 0x22c41c9800b0b65 0x94c34a84d50442 0xf241188233049a) (w 0x112c2fa83cd004a 0x7842cc859b0a0e 0x78c041856f0b22 0x2e0108031009a)) (q (w 0x2e00582850099 0x111406e8217018d 0x2c2dc866f05aa 0x2e02680310042) (w 0x7b4470808301c5 0x84018804d0016 0x14cc17e400b9002 0xe8c1bf850d0aae)))) (q (q (q (w 0xe72012c39d128e 0x2f2a018c3430a36 0x36bc1d2404d8896 0xf6c49f40c78ffa) (w 0xa429880c681bb 0xa657580f91006 0x17f45ba874504f1 0x26dc2e4869f1362)) (q (w 0xa60148804818f 0x10f428c40f98f22 0x2542ec8453086a 0xdfc1c18793072e) (w 0x250c30d88bf0a4e 0x1ff43e282990686 0xa42e4853d0ade 0x306c04ac00b01f2))) (q (q (w 0x365438540f98052 0x7b65be802883c7 0x31c0e18b490ffd 0x7b429e82c90f8a) (w 0xa400580f9012a 0xa62c488071012 0x2acc40283730ff9 0x25640288e70052)) (q (w 0x11f403083d50825 0x25604a880880c3 0x80c3e28b1d0f25 0x3e6434880c818f) (w 0x2a041c0830ffd 0x111c60d87fd01f2 0x78a07cc0950052 0x2d5c04141e38532))))) (q (q (q (q (w 0xa400587ad0592 0xa640480f9012a 0x200a04ac5910fb1 0x202400581550052) (w 0xa6413d8a6e8053 0x1ff207cc00b101a 0xa407c81ed8182 0x85e333823681f3)) (q (w 0x8962fb828f0c5d 0xe84199837d151a 0x2c2e7829914de 0xccc5bf427b8d1e) (w 0x1b6c249427f94de 0x9143a680b311d6 0x1c2c5438b710482 0x173c53782990f6e))) (q (q (w 0x9ec13f86ce851f 0x1484538427b8016 0x18bc23f824504ff 0x148469742459136) (w 0x14b412285fb0563 0x21343de88530746 0x2c2e7829904f6 0xafc158427b81f2)) (q (w 0x1eb400582b18a5a 0x226440b42c981f2 0x9ee014827b0592 0x1eb413d82b11099) (w 0x1b0213dc00b01f2 0x29bc199868f044a 0x173c14c83a106fa 0x1b3c21b828e844b)))) (q (q (q (w 0xb2407c800b044a 0x8945598816844b 0x1ef2112c27b0592 0x3e4112884d0562) (w 0xbc207cc52f0016 0x2012097c12f144e 0x1d5440640f981f2 0x9ee06087fd044b)) (q (w 0xd14147c0b70581 0x21c439809f019e 0x10d45fa87930942 0x29c06085190ffe) (w 0x15bc0928cb5001e 0xd1c13c42c18c6e 0x9e614c88bf157e 0x31541a2828f0171))) (q (q (w 0x1e4c2598873013e 0x3c160808f04f2 0x15bc2e78125196a 0x201c06087fd0c6e) (w 0x49651f8a6e8173 0xa6413d869d0172 0x2c07c80c10ffa 0x1a7409281bd0052)) (q (w 0x3043fe829904f6 0x2e601480f90016 0x197434a88d50869 0x18645308a8c84f3) (w 0x21c04f8b3112e6 0x29e05382790ade 0x2c2e785bf0105 0x29c3c980f90172))))))) (q (q (q (q (q (q (w 0x15bc05c89650052 0x1a74092408381f2 0x29c0de8082814f 0x3043fe829904f6) (w 0x20e01480f90016 0x29bc1d083471b95 0x268a053c299150e 0x15bc2c240b986da)) (q (w 0xa64112412581f2 0x9e60628b56844b 0x14f43e3427b8ffe 0x4743c0428f814e) (w 0xb061658954823b 0x372a164c0830f59 0xe8454380b30482 0x2ce40f87a314de))) (q (q (w 0x289405980a70ff9 0x29e2e781c10bba 0x2c07c82250ff9 0x49401480a7051e) (w 0xa600580f90592 0x70c0e589ff0015 0x3e404181250052 0xd8c08e40299012)) (q (w 0x55401488028107 0x27844c440298016 0xa440440a781c2 0x2ce299854c8053) (w 0x3cc36685330e81 0x1fe40af815b00ba 0x148c0cf8523057e 0x3e629987f9057e)))) (q (q (q (w 0x2032014c0291001 0x42c401411d93be 0x314c3e2410b8a26 0x15cc29884350216) (w 0xa44018a730832 0x42e402880d0a26 0x496406871f0051 0x14bc1be811d0215)) (q (w 0x1f3c3fe410b900a 0x1afc34a87aa823b 0xdf45b1856f0ce2 0xc40180290216) (w 0x28642f0410b8216 0x29020aac0290f5e 0xe82112c6710ade 0x2ddc092410b8216))) (q (q (w 0x42c3fe41258216 0xb5402a88c48483 0x140928802851f 0xb261ef8028824b) (w 0xba62b78671145d 0x2042196c56f0b1d 0x15bc1a2c24314ba 0xd9450c87c486cb)) (q (w 0x224c29e832d02aa 0xa42b782e90592 0x286415a89fe82ab 0x2c0aa81ed0482) (w 0x200c2b782e9044a 0xa409280050216 0x15bc1a287ae844b 0xadc0c189d8856b))))) (q (q (q (q (w 0xcb415a838f0722 0xb2400580290cea 0x10d20c1c2c90a7a 0x1ffc31f8073148e) (w 0xadc2b782431432 0xe3c3e78169056b 0x2c0c182c90482 0x140148803044a)) (q (w 0x2a092c1250216 0x11b461b42258dc2 0x2abc56d8d6d0632 0xa4005828f0ffa) (w 0x42e092810b044a 0x1142092c43b0051 0xa5c2b78793096a 0xa408581250016))) (q (q (w 0x552112c125050a 0xad413d41558306 0x4740f687fd135e 0x15bc00581550802) (w 0x89409280031006 0x90c3ff41558052 0x49400180291006 0x3244d7415582aa)) (q (w 0xa45a088028193 0x20620c1c1250006 0x5542e489f50192 0x894401856f0306) (w 0x42c14081250006 0x2e40080290016 0x67a064c37f0a99 0x148c5448a810a66)))) (q (q (q (w 0x496039899b0217 0x1ffc4a3854709d5 0x19c42678809100a 0x55600588650016) (w 0x56c1be80f315bd 0x2b4c2fb813f151a 0x1d422083cf0c5a 0x133c072806900be)) (q (w 0x370a0c1c6710016 0x25643ad88dd0ede 0x14340c1814d0a8a 0x12241a089470a8e) (w 0x201c3fe87ff0f5a 0x2c26e8809100a 0x554347869d02d6 0x2aa42fb8d448307))) (q (q (w 0x1a741be80f10d8a 0x3c62a3850d0d1e 0x2ab42848b1b0e81 0x14456941ed827e) (w 0xf3c2c986990442 0x45403a859501a2 0x3bc0cc8aa91376 0xa0435681ed02b6)) (q (w 0x3c41ce83a10666 0x143434e84dd1502 0x394034805f00b2 0x2c26789470a8e) (w 0x202424487fd0ce2 0x5543ff87ad100a 0x2b4a068c18302d6 0x5561e7840b1292)))))) (q (q (q (q (q (w 0x60e03e8089001d 0x9455f8b710625 0x122440380d1101a 0x20143ff880902d6) (w 0x2f9c00540d18ffa 0x24940ad40d181a2 0x1a407881ed16a6 0x122428680e500be)) (q (w 0x2c2678671128e 0xc843b340f1857e 0x5140a080690da6 0x89663b815b02c2) (w 0x31dc0ad81411619 0x56c0b0814500d2 0x97c29980c88483 0x24f418e839d0ffe))) (q (q (w 0x32653b880d0686 0x2c0648be10f59 0x2032064c7fd100a 0x29dc4028627071a) (w 0x2032121c0c901a2 0x144284428594ee 0x78411042979a06 0x23d4218807d052e)) (q (w 0xad656384cf0ce2 0x28dc35183cf0f3d 0x2dc2a68b1908ee 0x18f42f3823704b6) (w 0xd6c15a86110946 0x2b043c9823f03c2 0x299c1408ac70766 0x148c55f8bb3085a)))) (q (q (q (w 0x1ffc3e285331502 0x55c338880715fe 0x3da11fc5370016 0x5840728abd02aa) (w 0x133c33884dd02be 0x8fc14240f78016 0x201412180c901a2 0x23e452c800e8193)) (q (w 0x133c1a887ad0c6e 0xffa15ac0d10016 0x203215bc0b10e32 0x1eb2164c4cf10ea) (w 0xad4338800b056e 0xecc61f86ba856f 0xf3c23788f912da 0x1ffc3d680b10e32))) (q (q (w 0xadc3388809100a 0xade0b582b50016 0xad415b8c1b0f59 0xa941c78620856b) (w 0x1245b942b7855e 0x2dca024c3ff1a06 0x1242848297008a 0x32ac25e862285d3)) (q (w 0x1145b982810572 0xfdc28480510096 0x5ac00584cf0ce2 0xc43fe404585ea) (w 0x11bc4888031901a 0x133c50e86710162 0x202400582b501a2 0x232c468404b8ffe))))) (q (q (q (q (w 0x133c06883510096 0x2bd4406404b8016 0x10b4534815a81a3 0x54299852303da) (w 0x12244b682bf0826 0x2c2678671100a 0xcc1e7816b0627 0x3cc23a431987fe)) (q (w 0x148c15f815f0a66 0x2014190c68b02b6 0xc64284832d827e 0x19c400584cf01a2) (w 0x34640487ff056a 0x148c072806903d9 0x2c26786710642 0x34422988050912))) (q (q (w 0x2024142816b056a 0x2d3c3e240d18ffe 0x3443d4813f136a 0x34615a804b0016) (w 0x1e120b5c1211321 0x19c415b804905d2 0x12617a800b099e 0x11bc1b0838f1519)) (q (w 0x77c28482f309e6 0x1140078153026a 0x133c338816b0092 0xbd41d582b502ae) (w 0x2014005804b01a2 0x12c06882f50756 0x2f9c3ff88090016 0x21943d640458016)))) (q (q (q (w 0x133c5a689648093 0x1ffc07887fc8097 0x114404800b152e 0x1f141a087fc81a3) (w 0x12c06887ac81e3 0x34640280450016 0x2c022866912c9 0x202401887fe82a7)) (q (w 0x1140058a970f5a 0x2a5c3a480d102a6 0xc4a018c00b008a 0x14241e7841300be) (w 0x1eb44068489065a 0x133c33888090ffe 0x1140188ab3152e 0x1d2440281530016))) (q (q (w 0xc60058045152e 0x19a421a80df001d 0xc41a888d51266 0x2c02284cf09e2) (w 0x34634d84108063 0x3302059c31d0165 0x2d2c166800f03f6 0x141c2cd88f50d2a)) (q (w 0xc433481e10b22 0x2c2678671008a 0x40406487fc8063 0xaca022c00b0062) (w 0x2c26e877f08f2 0x37e079815a8193 0x1424072813f0d36 0x1cac06483cf02aa)))))))) (q (q (q (q (q (q (q (w 0x2a0429185330e82 0x133c33887ff0f5a 0x1d2c40680310016 0x19c456c82bb14ee) (w 0x2d9c40640c98062 0x20140808a770192 0x3260058031008a 0xe741bf83830165)) (q (w 0x1ffc3fe83430167 0x6ac53b880d01cb 0x20140058a970062 0xa5c10e40c98192) (w 0x3c35d807d0c22 0xbac0e781350cbe 0x29144648511126a 0x2b6417a836103b6))) (q (q (w 0x133c33880450576 0x324018810117c2 0x283449d40458016 0x1f63058c57110e) (w 0x24ec11b82cb1695 0xdf41ce8b1904b6 0x1f6267867100fa 0xdb4178865f18ad)) (q (w 0x10b403e81db16ca 0x2a0429185331766 0x1ffc3fe85370f8a 0x32453b81ab101a) (w 0x2c0228a970062 0x90c1494045900a 0x2c0188101008a 0xbec4eb82d080fb)))) (q (q (q (w 0x247430884b90a6e 0x179c0ee82b30c76 0x2c4ae8a7704e2 0x19c456c82310576) (w 0x2c03e81010062 0x2caa03ec0450062 0x2b6417a8361140a 0x13940f0823f0526)) (q (w 0x19c403e810117c2 0x25740188a7704e2 0x3a022c00b008a 0x25c4281814f0cd2) (w 0x1f600584cf0ce2 0x1eb401886270719 0x1ff4022828500fa 0x201402280310356))) (q (q (w 0x24c40fc821680fb 0x11403e82d50b22 0x2c01884cf0ce2 0x8ac4af8d36808b) (w 0x1a5c3dc864080fb 0x133c50e86110d76 0x1145a0867117ce 0xffa018c00b0062)) (q (w 0x19c45c680b10592 0x116072800b099e 0x2e341ff846f0d81 0x32633880b1099e) (w 0x20243ff892d0f25 0x114064838f0142 0x140c0a7800f079e 0x13c01884cf171a))))) (q (q (q (q (w 0x2014338800b0162 0x2332022c00b10ca 0x20243ff87ad0912 0x19c400584cf009f) (w 0x114402803113ea 0x2a022c00b17ce 0x13a025c0450096 0x2a5c52184cf0ce2)) (q (w 0x12c018800b008a 0x19c42754045900a 0x12e3d6800b099e 0x12c3ff81250061) (w 0x2c0228101050a 0x2e344a84045900a 0x133c39987ac809f 0x28614280450016))) (q (q (w 0x3da064c6eb0e61 0x1cc08580010dae 0x11405080310ba6 0x13a050c7ff050a) (w 0x2c62027c4cf0ce2 0x2b3c1d183a10706 0x2afc540842d0e7a 0x28207bc5330a46)) (q (w 0x2014022800b009e 0xecc3af815c808b 0xc4025899700e6 0x2c41e787a9027e) (w 0x1ffc0058671008a 0x263a018c00b17ce 0x151c402880d15f2 0x15d42b984350ade)))) (q (q (q (w 0x241400540458062 0x15bc07288048097 0x13e02284010062 0xc42b78a151009) (w 0x15bc40288090912 0x1d2c5b340a18062 0xc42b788050f5a 0x148c02c81cc8163)) (q (w 0x2c41d381bf1502 0x151c40283050f26 0x15cc21a84370ade 0x11420080310aea) (w 0x11602780a10576 0x57c0798145180d 0x1794050404f82c2 0xc42ba8573086a))) (q (q (w 0x12a022c00b008a 0x15cc21a800b099e 0x2082018c0310aea 0xdcc41e404b8ab2) (w 0x12c01889470ab2 0x2162025c031128e 0xc4025881b08e2 0x2862ac883c8097)) (q (w 0x1fac058c031101d 0x6d406b818481cb 0x2b61be80ad036e 0x24c15c84950892) (w 0x15fc21687a10dde 0x156453f8a810a5a 0x20dc42b885906d6 0x10cc2bd803101ca)))))) (q (q (q (q (q (w 0x6ec44e81910a16 0x14bc41e404b8096 0x20da06bc7eb0062 0x12e02580d70a5e) (w 0xc405fc0bf1079 0x12c06bc8090fd6 0x1efc3f587ba8097 0x2c2025c0310096)) (q (w 0x156442c41358ab2 0x45c07641538062 0x3c076c4d7029e 0x2dc0518237013e) (w 0xae402180cd019e 0x24c0dc84711036 0x54c2bf84790f42 0x8da0aac03110b2))) (q (q (w 0x2dc051800f01da 0x10c06680cf12fe 0x1eea021c2b906d6 0x10d406b80e502aa) (w 0x23c4417404b8096 0x156441740a38062 0x2b406640b78062 0x22741b582b9092a)) (q (w 0x20b453f83731022 0x6e437780b70a5e 0x28c3d08a6b0126 0x1484415857b096e) (w 0x2b60c88031105e 0x20b45c080431021 0x1e8404981b90a5e 0x114c39e80a308f2)))) (q (q (q (w 0x20ac29680ad0866 0x16d4018882f0a42 0x10e02588230f62 0x12e01885a71079) (w 0x12a051c1d70491 0x2072056c0430fd6 0x15fc23d80ed881a 0x5ae2d3883682ab)) (q (w 0x1272056c043015a 0x616411882b020e 0x206a021c043015a 0x6e406782b908e2) (w 0x11e43d08093014a 0x1eec42c81530afe 0x2b6021803101ca 0x2b40b587eb0096))) (q (q (w 0xae45c088108097 0x2940dc873d019e 0x11e43d0847f0126 0x1ec429080b70afe) (w 0x208c417882b030a 0x10c21b80310096 0x10c2da80d70087 0x353c54883a08087)) (q (w 0x1bea025c73d15aa 0x1924326873707b6 0x303c270823b05ba 0x12c19f8c770746) (w 0x11ec39e877b085a 0x12e29685210afe 0x23bc0b881a30761 0x1e8c0498a35013e))))) (q (q (q (q (w 0x227415d81bb11e6 0x2962bf84790ffa 0x2943d781950f79 0x122c23d868d0096) (w 0x10c31381350afe 0x68c0b840a58162 0x218c1be88ef092a 0x204c44e88f31076)) (q (w 0xaf4067809f08e2 0x122c3cc80930372 0x1ecc2ac857f08f2 0x27e02180b1014a) (w 0x27a052c55902a9 0xec204fc7ff0f82 0x71406683af1626 0x1f5404982bd015b))) (q (q (w 0x1e9c3c687c7116e 0x11e4245847b0d1a 0x4d42bf85310096 0x27c02186270162) (w 0x14b405280be8097 0x32c40b0806900be 0x12e04f80310096 0x1f2a050c0310141)) (q (w 0x296018883d0f12 0x294409889d0159 0x122c3cc8093057a 0x20ec050857f08f2) (w 0x2a0a050c7cb0a6e 0x32c45a7816100d2 0x12c3e580a10f66 0x27c2da809f0086)))) (q (q (q (w 0x12e6e0886e8087 0x2b5a04fc4710161 0x16442f18a55141a 0x2bfc40686730143) (w 0x1a7447340a58e92 0x261402180a5015b 0x21e427140439002 0xf4c03584c7085a)) (q (w 0x14842078415086e 0x165c01783b3079a 0xed413f402f8b32 0x2c7c2d68209082a) (w 0x34fc2ea802f0b1a 0x3742fc83f91746 0x202402188070912 0xbe29787ff0162))) (q (q (w 0x1ff2035c1ff045d 0x28ac5d140a588e2 0xa440e981f4816f 0x17fc2ed88c30dfe) (w 0x2eac290852d016e 0xdac244855914fe 0xbc2d08043014a 0x1ffc4048aeb0162)) (q (w 0x654406402f930a 0xbc238852f0ffa 0x1914057402f8162 0x2be691860307a6) (w 0x2de4ed8b111185 0xb82017c02f1301 0x117205fc2df0f0e 0x7544af872f0776))))))) (q (q (q (q (q (q (w 0x34dc2ef8d210ee2 0x148c29986830456 0x33e45987ac819b 0x10d206bc2771015) (w 0x18ec32d86151202 0xdfc5ac40dd8c86 0x3964a389390aae 0x4d62c885e30fd1)) (q (w 0x54e3ae89d30f1d 0x160443d83c3095d 0xc220aac56b0ade 0x34743dd416b872a) (w 0x556335815482e3 0x5542c08a5302a5 0x6844c541538ade 0x10d20aac8d1117a))) (q (q (w 0x6165dc816f176e 0x3720cac3030cfd 0x204206ec87d0bc6 0x2cec3e241a3928e) (w 0xf6c58241ab901e 0x1a4406e41b587a6 0x15a42b687f481bb 0x6e6300896e836f)) (q (w 0x6fe19e834d0e11 0x2a820c2c1b70309 0x2a84192411b8236 0x7164d0814f11de) (w 0x73624d83e90845 0x19cc1fa856d11f9 0x7bc12e8210839f 0x7766958ae483b7)))) (q (q (q (w 0x89a0efc1071001 0x20320f6c21f0402 0x159450141ff9366 0xf9402e8d7e8403) (w 0x94401381a480bb 0x3c12b83cb0b3a 0x2ebc0ad40279102 0x51c57e88c1085a)) (q (w 0x1d0434d8944834b 0x15742b1815b01e6 0xe8c14a8da28413 0x1a8a10bc4130d36) (w 0x275a115c6830dce 0x4ee15c84950276 0x2772118c2bb0e95 0x1d84628423b8b96))) (q (q (w 0x17d211fc1c70e5a 0x90e1138599055e 0x2022128c14713e1 0x1ffc06b880314f2) (w 0x328433b4271900a 0xa1613787ac84ff 0xd5c28984011002 0x13b2138c271031a)) (q (w 0x5240a18b3d0d9a 0xc1c3d641438a6a 0x9c629b82708293 0x1f12149cafb1015) (w 0x1ff2138c80504e2 0xfb40ae4195832a 0x3fc06b87ff00e6 0x202a0aec80b032a))))) (q (q (q (q (w 0x2d3a0aec15d111a 0x19fa14bc0d707da 0x52640583eb0292 0xabe3d6845f101d) (w 0x202414b814902b9 0x1240ab800c8293 0x2002006c14904e2 0x1f14006818d16f6)) (q (w 0xc5c03f8434801b 0x1fe32b8b9e8093 0x1af20a4c1951015 0x200c33588291842) (w 0x576405814901ae 0x1ffc402860d0355 0x200c006880d0322 0x5763fe815d01ae))) (q (q (w 0x340cacb511331 0x20ea0aec14902ba 0x200c289815d0b46 0x1ffa0aec80901ae) (w 0x8820d5c8050c1a 0x2292138c41f054e 0x201457d880f028e 0xa5e40580d71006)) (q (w 0x1094273866110cd 0xa5c46d42a78782 0x1fc06742979016 0xa5c405800d0f5a) (w 0x1ec40938b9680ff 0x1fc14b800d032a 0x2fcc44140cf9016 0x33c3068489101e)))) (q (q (q (w 0xa6440187c90b8a 0x57406b880500fe 0x35c4d540cf901a 0x304a067c809019e) (w 0x340c8880d1b5e 0x60c138415d9016 0x27ac27384bb0b2a 0x195c44584690b16)) (q (w 0x19dc0d081f70ca6 0x26a413f8c13083e 0x572138cb971102 0x9c433f815702d6) (w 0x202c00680cf101a 0x35c40185131002 0x237c093830882bb 0x203433f8b9704e2))) (q (q (w 0x144c067815d1002 0x3440580d71006 0x21243f58828819f 0x6340d5880b0cd6) (w 0x205c650867882bb 0x33c0ae88db089e 0x6320aec18d1016 0x6ae4a3816b8aa6)) (q (w 0x5740d580e7105d 0x5ae0b581a31016 0x47e08f8091054d 0x34067869d02d6) (w 0x205c073884e82d7 0x39e405815d02d6 0x2094299852301c9 0x39606b80e7019e)))))) (q (q (q (q (q (w 0x694414415d8aa6 0x14cc072880b0cd6 0x58a0b5c0cf0a46 0x251c133815b01e6) (w 0x55c072815d02d6 0x1a74006811f019e 0x51c10440e5819e 0x57607280d7107e)) (q (w 0x12140a380df042d 0x33c073834302ba 0x170c06b883f07ae 0x202c33580e51092) (w 0x212206fc0e5104e 0x20fc405866b04a2 0x39441380df01ae 0x33c34e800d023e))) (q (q (w 0x15240c640df9012 0x202440280cf01be 0x37e405885f0f5a 0x1fc06f8869019d) (w 0x18d40a4407f9012 0x1ffa06fc0cf1016 0x35c40180e59842 0x93c0f440e781be)) (q (w 0x13a4330899f0b32 0x47e09381bd04ae 0x1efc26c88bf0f15 0x47c446834302e2) (w 0x39c446839511b6 0x202c067869d01be 0x37a03fc00d00fe 0x1fe006807f032a)))) (q (q (q (w 0x2da440040df9002 0x1fe402818d00fe 0x39e40580e71119 0x70c2d28201101d) (w 0x33c00688db0ffa 0x63403f880b01ce 0x63467880de81cf 0x39c516818c81bf)) (q (w 0x37c157411f819e 0x1e4a06fc11f1016 0xd0c45f880f09b2 0x37c03f800d023e) (w 0x3640480e7019e 0x21f203fc99310f9 0x4043ff40cf81ba 0x345e2880a81bb))) (q (q (w 0x34516880c801b 0x202c0c68afb101e 0x634610800d8292 0xac184867e81bf) (w 0x340ab880b01be 0xae24b8768801b 0x1eb206fc2690b5d 0x202c42f800d801a)) (q (w 0xccc5d28b9e81cf 0x7fc3c4898d0f8a 0x203c0738801001a 0x39a006c80b15f6) (w 0x200c0068513145a 0x202c57d880f01ae 0x39e11e8bfc801b 0x47e2ff85550d65))))) (q (q (q (q (w 0x203c0a4c7eb1011 0xf6c02f841282bb 0x5840a08a9a82c7 0x5ae07f8b4f0a4a) (w 0x3cc384869b1385 0x227c19a828b0206 0xe1c4c6890f0482 0x3f607e862882e3)) (q (w 0x2d5a0aec15d1009 0xc43ce418d81fe 0x50a0cac80d001a 0x3fc5a7816100d2) (w 0x6560ca815c8287 0xc40ca83ed0641 0x145a0cac00d02ba 0x57401888430a66))) (q (q (w 0x210c1c0800d10ae 0x340ae8031032a 0x340188802832b 0x50c03a8af08347) (w 0x12242e383d709ea 0xa426e81a3001a 0x50e006819502ba 0x50c421805710ad)) (q (w 0x340ae80310052 0x1d045de86d48287 0xc8415f8141085a 0x12240b185230a66) (w 0x58e421800d0b8e 0x50c0b183d710d9 0x340ca815d0062 0x24620a1c7ad100a)))) (q (q (q (w 0x5762098015802a 0x23420b1c673100d 0x4fc0ad819581de 0x2d0a0d5cb37034b) (w 0x6ac1e7840f0766 0x6ae00685cd02c6 0x20340f4c7e70f25 0x9020d5c1ab091a)) (q (w 0x6ac3fe88d101de 0x7a41d98b448357 0x6ac0a141e99686 0x2dc460482e28357) (w 0x12c5d5870883ff 0xf9a025c10703fe 0x12c2b3855f076e 0x29d455686d50e76))) (q (q (w 0x17c2e6815b101e 0x34083816100d2 0x11f424280ec8097 0x58402f80690096) (w 0x12e0d58801020e 0x3a448086130869 0x12c40140ed8b22 0x56c45687088097)) (q (w 0x2a2c0d5c9b702c2 0x133c34183751362 0x6aa0ffc803101e 0x26c40ff837503be) (w 0x12e407804b0d06 0x51403482390b0d 0x3fc5a781610282 0x17c03487668283))))))))) (q (q (q (q (q (q (q (q (w 0x1ac0ca81ab82c2 0x7fe0b885f90282 0x343768a2305c5 0x173407381950413) (w 0x5820cac5f9001a 0x1a1c2d5840b036a 0x27541ba84850c8a 0x85e2fc800d0b9a)) (q (w 0x200403581070355 0x5c42fc81ff0282 0x77c1044141842e 0x17340a080e7032a) (w 0x12c40185f9001a 0x16ac57285ac8283 0x6561ed837682e3 0xb140b841ab8da6))) (q (q (w 0x5c603582df0c9a 0x203a073c0e70411 0x3f45d641418282 0x203c00685cd1406) (w 0x12c0a1857b0282 0x1ae03587688097 0x26b2073c5f901cd 0x68c02540fd836e)) (q (w 0x1004032880e8097 0x192c20e4141801a 0x5060a0804a8347 0x317a0ffc26106ed) (w 0x68e0a389450346 0x8263e28ae90f25 0x1d0a10bc4910095 0x85c26c879300de)))) (q (q (q (w 0x85e02581410286 0x74411ccb33100d 0xd0c3fb82e30baa 0x30ec16f42418ffa) (w 0x9465ca8792849f 0x3fc12884d90f89 0x12c0a08143042e 0x5060ac81fe8097)) (q (w 0x3bc08388d1106d 0x12e02588088287 0x28f20acc25d0449 0x287c4ed88c304ca) (w 0x171c1ee869300ea 0x7fe00689b707ae 0x13fc0dcc1b913c5 0x9b210bc9b70e1e))) (q (q (w 0x218c4ad8567058a 0x20e40dc42258d06 0x149c26f82250712 0x6e634189b11a12) (w 0x1cfc03084c50ca1 0xcf40df82d70ed6 0x26c41ba82170372 0x1eb2030c5390d06)) (q (w 0x17ac478404b8096 0x336c3c980a5057a 0x82443880f08373 0x2c440140f182aa) (w 0x215401888408163 0x6e60dc880482ab 0x6e407f8daf1179 0x2843e241b9900e))))) (q (q (q (q (w 0x201c33981b90682 0x286401880d0096 0x6e640681851005 0x6e440684010651) (w 0xff2050c04b0142 0xc43478b5b19d2 0x11442241b9901e 0x3420081b910b6)) (q (w 0x216c0188844808b 0x3402281548373 0x344b0804b0142 0x7ac1e78a12808b) (w 0x7441d9820f132e 0x174c2f186e3166a 0x200c00680a180e6 0x556022804b100e))) (q (q (w 0x6fe006802f1075 0x142c22a84830299 0xecc47a89971a62 0x30c2c88131110a) (w 0x6343ea88530096 0x211442681bf09ba 0x3402285d302aa 0x252407e41318802)) (q (w 0x536422807301fb 0x53441d810702c1 0x4c4422867300e6 0x116022815510a6) (w 0x112098c68b1591 0x2432022c00d12c2 0x218c291840704d6 0x1564478853313c6)))) (q (q (q (w 0x12c4028627029b 0xbc4004155808a 0x70c0e58208805f 0x175c3fe418d9316) (w 0x1140258803031a 0x1594098415582aa 0x12c3138155028e 0x208401888148263)) (q (w 0x6fe058800c82ab 0x235c42442098262 0x154c0c0815e844b 0x8920c0c14710da) (w 0x10dc59f40d581aa 0x15c427d843507a2 0x16e447087dd0a8e 0x203c0c080d5100e))) (q (q (w 0x189c5eb81470d16 0x82409880450096 0x3cc1c18a9e81ab 0x17c1ce83a3063a) (w 0x25144c3868b1732 0x189c06a8343028e 0x308410480450096 0x33c31240458412)) (q (w 0x178c31d864308d6 0x11415d86af0b42 0x10c5a340cf8096 0x33c40640d5801a) (w 0x3234540816a819f 0x17dc6e241318ab2 0x4c457986870d66 0x33c40f8795057a)))))) (q (q (q (q (q (w 0x2c3c23c80d509ba 0x10042ac88f11502 0x2002067c8050096 0x203402580f1032e) (w 0x3405880cf1006 0x148c29980b6819f 0x26dc3418d230ab2 0x3560678045143e)) (q (w 0x6d43a0891901a1 0x40c0838d230a46 0x171c341853301e6 0x11406780d5001a) (w 0x1b4c37980a281a3 0x287c4db870d0e12 0x28e0b0806900be 0x356302838b1479))) (q (q (w 0x34440240a38146 0x3440c6880281a3 0x234440940d18096 0x205405180ef020e) (w 0x28e067804501a2 0x6fa067c1c31315 0x56448740a38146 0x114051800d0b8e)) (q (w 0x1b4c34d819481a3 0x6aa078c7090e5e 0x3c438641318e5e 0xe2c1d040f18b8e) (w 0x171c078815984ba 0x41c4c68335001a 0x26320b5c0f30206 0x28c068816b067e)))) (q (q (q (w 0x2002051c1bf008a 0xdda068c00d11fe 0x1bdc364872f00be 0xf430b405f8de2) (w 0x193c62d85af18be 0x171c0eb82e10c9a 0x34201ec00d07ae 0x34600685c7000a)) (q (w 0x193462d86170b5d 0x7417182e1069a 0x171c00080690822 0x7600689b707ae) (w 0x5ae1a689f3049d 0x26dc00e805f007a 0x31642e3800507ae 0x182200ec0d1001a))) (q (q (w 0x192c264846101be 0x171c4f88c5f138a 0xf60068c5907ae 0x269400e81030282) (w 0x171c00283d70c4e 0x11402580a3001a 0x17e376822e803b 0x36a2051cb570039)) (q (w 0xe245428acd099a 0x1a2416283db000e 0x2a145d784fe800f 0x1c8c4cb8439028a) (w 0x41c0af80f1000e 0x1cc0ed80f30206 0x1c32003c00d0b8e 0x1cc00685c70262))))) (q (q (q (q (w 0x3460798103020e 0x16a435a8ae30d65 0xb74398864906ee 0x2cbc107823d175e) (w 0x41c00381d319fe 0x342e380730206 0x5543a981b8800f 0x37e00688030062)) (q (w 0x1f5c067884f024a 0x3fc40181550062 0x842067c00d000e 0x171c06889150506) (w 0x3cc0818073001a 0x34419a8aa681a3 0xb72067c103019e 0xa3411e80df1876))) (q (q (w 0x33c0e98c1719fe 0x171c02580a3000e 0x74039800d008a 0x1a4c31c842c800f) (w 0x1c8c20486850872 0x28e00683d70b8e 0x189c05181470079 0x12c022801d000e)) (q (w 0x2b8438e873c800f 0x1eb200ec5350a4a 0x2aec4614007800e 0xf63418d230a46) (w 0xf46a781990455 0x1a4c1c281ff0e7a 0x141eb83dd00ea 0xf61a1800d0b8e)))) (q (q (q (w 0xf5c4f880750af9 0x11600685c7000a 0xb7c025c57d1371 0x342e3800507ae) (w 0x1a0c5e389228147 0x342e980cc819f 0x1b2c2a887e1019b 0x34600685d3000a)) (q (w 0x37e1fe828f10fd 0x1436580cd0e19 0x230a066c00d0ba6 0x236403e807103b6) (w 0x33400685d300ea 0x1a4c1ee80750e7a 0xf5c00685d3000a 0x1dfc3f9877480fb))) (q (q (w 0x1c3c39883d7000a 0x342e98533019b 0x640f889dc81e3 0x348429985370afa) (w 0x342e98005136e 0x1c446c412587ae 0x1d403e830b019e 0x174c002869307ba)) (q (w 0x105a002c3d7001a 0x200c3e28ba70386 0x1c63ff880d100a 0xb7a03ec5591621) (w 0x2ae2098c2c50676 0x4c4387870d15c2 0x5820a0c0ff0a6a 0xb7a0aac15b006a))))))) (q (q (q (q (q (q (w 0x1cf4324872106a6 0x8b424c863111c6 0x210c018885882bf 0x20ac5f38836831b) (w 0x65e0d28ac4832b 0x8dc188807d0b79 0x7e42fb880108a6 0xc04558861f14aa)) (q (w 0xc43ff81970b22 0x666406800d0c4e 0x69640882ad1059 0x6ae15681351025) (w 0x1ae403e8649017d 0x2d7c2ac85f70d66 0x6aa05fcdaf0fda 0x6944068809032e))) (q (q (w 0x201c00381991012 0x4f4402419988e2 0x20040838ab10c3e 0x34018862717ce) (w 0xaec3fe41a58ffe 0x6944048805195e 0x4fc45141a58ffe 0x138c02c84c119be)) (q (w 0x304408383b315ba 0x2f9c63e88010836 0x1ffc1f781a5109a 0x1bc43a383a0834b) (w 0x1e4186874f053a 0x58436e803508c6 0x2c1c0838b8102b6 0xea20d5cbe71002)))) (q (q (q (w 0x20020a1c8370286 0x1c0a18135826a 0x6940d5880d17ce 0x1c40381990ffe) (w 0x50e401800d0162 0x50c0ccc4f10311 0x1c3ff4143801a 0x29941d98bc0834b)) (q (w 0xd2c17181d11002 0x2fe40380bf0357 0x31f40e18c110b15 0x2fc40287fd0f8a) (w 0x2fe0ef88070356 0x65c05f81df18ed 0x2c40a18807034a 0x624406800d09e2))) (q (q (w 0x2a6431940bf801a 0x149414386010dbe 0x342e781410a6a 0x116403e87088287) (w 0x23c41588a87152a 0x309c296852114fe 0x6ae0038801020e 0x14841a9811f085d)) (q (w 0x4f404a8ba6823f 0x6ac4008107100a 0x201c0d280bf032e 0xc7c14c8836812b) (w 0x20cc3cc81c1121e 0xe1c5c281650f96 0x6d60f188588357 0x13c400680950161))))) (q (q (q (q (w 0x30a40338d0a812b 0xa442e7821303ea 0x6e60e98229001a 0x65c0dc81351011) (w 0x201c0d281d30492 0x2564068095017e 0x2fe5838d950855 0x1924162843f023d)) (q (w 0x41c170897705c6 0x3404a8188823f 0x97454c86de812b 0x1494073814113aa) (w 0x342e080ff0a6a 0x5065f387fe826b 0x39c0b84197800e 0x5c62fc800d0b82))) (q (q (w 0x152c132895707c5 0x2754243847f02be 0x342e080e702e2 0x25d4579415f826a) (w 0x5c62ac88f1057e 0x1c09a815f020e 0x36bc50d4135812a 0x41c61882de82bf)) (q (w 0x1bd20d2c7e90cb6 0x148449586ab0666 0x193c69184e3087e 0x1fa432d81a50c92) (w 0x6e608388090bc6 0xb7c3f483331819 0x118c01a830d0bc6 0x2004083827302c2)))) (q (q (q (w 0x65c00381351012 0x664401800d0162 0x13740b84135801a 0x3fc0c98142832f) (w 0x25409a819701ff 0x50c06e88088287 0x3402b80b1000e 0x4d407f817081bb)) (q (w 0x91416f4143812a 0x14b40b0864d0416 0x17e400685c9094e 0x41c073811f020e) (w 0x342e480ff0286 0x1c04a813509e2 0x3fc0dc880081ff 0x2c4003809501ba))) (q (q (w 0x340c4800d09e2 0x3427880b108e2 0x2094289882281bb 0x47e0c4800c81ff) (w 0x47a09ac00b02fd 0x5c4bd40dd81ba 0x1b4c37b8107061a 0x5840aa846314ea)) (q (w 0x5044008017820e 0x200c0018796823f 0x3408f81438d4a 0x24ac3b985b0823f) (w 0x138c294853b13b6 0x18142d640db81b6 0x274369864b0e1a 0x5543fc820701b6)))))) (q (q (q (q (q (w 0x4c40c98b4f02c2 0x200400685c9020e 0x3408f81430282 0x84c162805e813b) (w 0x7545fb86f503b6 0x3408385c900ce 0x345439788e480bf 0x25ea06dc22f0e1a)) (q (w 0x41c2e48b2f061a 0xe2c1934131801a 0x5562e4860503de 0x17e440485e30349) (w 0xb1434483890d6a 0x55409881d301b6 0x504400809d00be 0x2c408f800d0286))) (q (q (w 0x17e006814309e2 0xe1c48785610541 0x40f9816100c6 0x18e57687050e26) (w 0x255c53d80370b5d 0x1d3c32682c70da6 0x1c3436886f100c6 0x1bb4487403795da)) (q (w 0x18e02f8037806e 0x1d442b3833f0e69 0xccc45e883713f2 0x3bc4688387131a) (w 0x17c27885a100c6 0x18e003809501ba 0x5640318107006d 0x25400380dd00be)))) (q (q (q (w 0x26a4048820480c7 0x20943c488310f9a 0x309402f800d0d4a 0x56401b409180be) (w 0x17c0318091020e 0xde003809501ba 0x1c06e834100bd 0x25744194063812a)) (q (w 0x32bc154841e8123 0x61441187cb013b 0x1684048819500c6 0xdc2e0800701ba) (w 0x17c2148095001a 0x18e04a800701ba 0x1e6c07f809d13a1 0x1a9440180570a1e))) (q (q (w 0x3401b85c100c6 0x1c04a80dd00be 0x1ffc5f381aa806f 0x41c05f406380be) (w 0x2092031c05f00c6 0x18c0c440918336 0x25406e8037001a 0x2f9c41e4037800e)) (q (w 0x1aa2031c031105e 0x22ac0d0865716d6 0x16043b08af9077a 0x38405382551822) (w 0x15c4238883111e 0x18c09a86a50122 0xe542148063801a 0x6d2048c5a100be))))) (q (q (q (q (w 0x213c3d281c1063e 0x24400587d7184e 0x18c26e81070682 0x37402f8395006e) (w 0x3404a85a1000e 0x7bc6aa86b2806f 0x39c035405f8c0a 0xdc40640638bf2)) (q (w 0x14cc29188c2806f 0x29fc15f83751362 0x1ae01b8683029a 0x2463eb80310f99) (w 0x1ae006806b0161 0xd6204ac00b1079 0x1ae0358037000e 0x2a5450f805b175d))) (q (q (w 0x280c05b804f085a 0x23c453f85230a66 0x1ac3418d230ab2 0x340588007006e) (w 0x153c204857e80b7 0x4e0ce801280d7 0x1c01b835900b5 0x200c5f3880080b7)) (q (w 0x1c3ff8017013b 0x26c441c89ce802f 0x17e42e08bad1a96 0xd7a053c683001a) (w 0x1cdc077806511ee 0x1df436983e112ae 0xb64387870d080a 0xe241c587c30026)))) (q (q (q (w 0x159432784c10996 0x13c43418ccd13f6 0x169205bc00d028e 0x1ff440787c50386) (w 0x2dc1ab88050ffe 0x16c01b8007002e 0x13e42b186e480b7 0x1b6403c803909f6)) (q (w 0xc741ce828b156a 0x51c5eb8011127a 0x1ca44a28abf130e 0x2afc15140118686) (w 0x261c07981030686 0xdc02d80070022 0x14f404e4011802e 0x172405d8818802f))) (q (q (w 0x101430185b08073 0x206406a82070e36 0x58402c806715ba 0x41c4db816b0072) (w 0x162a01cc4b1001a 0x12c401c87c50386 0x14e410b40399012 0x41c0b5803906ea)) (q (w 0x26cc00b8803013a 0x1ffc01b86830022 0x1b40274017800e 0x3e45244039952a) (w 0x2ac4424404f900a 0x278a02dc5f713b6 0x14e402d80678fa2 0x41c0b589b70a4e)))))))) (q (q (q (q (q (q (w 0x13e027883f1066 0x14cc29184070071 0xe62ac88f101f2 0x5c0088007009e) (w 0xe4413404f806e 0xdc0038017009e 0xd0c01540178022 0x17416d8d088057)) (q (w 0x358439b85cf04c6 0x1ce4369877d07c2 0x12a4386870f080a 0x132c1c4838b0f86) (w 0x2f5c6408013033a 0x51c66689fb0aca 0xdc003800d0d06 0x6fc008c0170022))) (q (q (w 0x2ce4077815a8027 0x340018095028e 0x1c3ff80110026 0x1c1ac88048007) (w 0x1eb40098003006e 0x10f41df87e48007 0x135c1724007812e 0x463398c150366)) (q (w 0xbb449b837b0be5 0x4e001889d0576 0xb3a00bc01f16b5 0x25c447c800f0fde) (w 0x19a44df84cf046e 0x19cc2c88a0d0186 0x19a40db8964803f 0x7c194880c806f)))) (q (q (q (w 0xa00fc8090006 0x2ac3fe403983ca 0x22740e2404f901a 0x127c2b8801680b7) (w 0x1ff401c8808802f 0xc0b3801f0bae 0x3440380b11006 0x312c594810c803f)) (q (w 0xe61ca87c514fa 0x249c0b9821b02e9 0x10d41fd84fd120e 0x6f42c181cf0fbe) (w 0x203407680e90072 0x3401888010bae 0xc01b85910ce6 0x14f40e287c48073))) (q (q (w 0x1ff402788010392 0x17600181571142 0x17202dc05b0005 0x7c31380370072) (w 0x2c440380031006 0x17ca00fc805001a 0xde44e81c91526 0x3427885d70311)) (q (w 0x1944044039803e 0x26fc00987fc80bb 0x7c402800d00ae 0x17400640398072) (w 0x7c432803900bb 0x5c3b140398006 0x2c0a036c80f002f 0x1e4a03cc003038e))))) (q (q (q (q (w 0x25602c80931412 0x253204bc29d1279 0xe0c6e5814b0a7e 0xd24084831d157e) (w 0x9c10c80b4816f 0x1f144d489c7030e 0x5ec04b8793016e 0x246c1d98079012a)) (q (w 0xd0c12080ef0fde 0x62413787491012 0x341ca80570b22 0x2194402803900da) (w 0x9e001801f09e2 0x26fc00b80131041 0x5d408d81788027 0x14c2dd406d8006))) (q (q (w 0x2f2c11c405383f6 0x62c3f78c6b042a 0x19bc036805311f2 0x1ff440781c9006e) (w 0x4c2c881571142 0x3402b8039004e 0x7c2788865100a 0xd7c00640138006)) (q (w 0x201c00f84f10026 0x4c23881be8027 0x9440440278b42 0x4c0c483430ffe) (w 0x9c278800d0b42 0x24ec269896a804b 0x28344df800f046e 0x203c337802500aa)))) (q (q (q (w 0x4c23885910cd2 0x2ad412c40258b42 0xc741ce848104be 0x2afc646893d0a46) (w 0x92013c553133a 0xb7a012c00310ca 0xc0ab82dd0032 0xde01287fc8033)) (q (w 0x1ffc58789cb0f25 0x4c2a980030376 0x94450880f0b42 0xe601b800302ae) (w 0x2c3c3c980930275 0x22841c887ff0aa6 0x16840098157004a 0xe44eb880f0006))) (q (q (w 0x14dc0094039806e 0x219401c87c50b42 0x3402b880d0006 0xd5401cc00d0162) (w 0x9445085a10026 0xc0dd82bb02ae 0xcbc6674053806e 0x5f430781f9097e)) (q (w 0x13c43e2805313ae 0xc0ab80251142 0xe402e80370576 0x21942d080130a6e) (w 0x3402b880d0006 0xe60dd805a806f 0x13a201bc0371005 0x133c38c805391f2)))))) (q (q (q (q (w 0x943fe803700ab 0x59c02140258006 0x16e2d188e6806f 0xdc01285a10026) (w 0x342d08013004a 0x2cc41440258006 0xde1a180250026 0xd41bb80c90225)) (q (w 0x62000c0d30002 0x14cc05180010096 0xc0ab83d7008a 0x1ac17e82888003) (w 0x2afc6468523127a 0x13740008553133a 0x9a000c5370686 0xd0c00680010b82))) (q (q (w 0x2d72000c7fd006e 0xecc1e3840f0ec2 0x33200cca4b037a 0x2afc12f831d0a7e) (w 0x1f14013c77902ca 0xf5c001880f0032 0x44028aff0ffe 0x3401287fd006e)) (q (w 0xc432800d0312 0xc1188b668033 0x25b4299815c806b 0x2024291848909ea) (w 0x9440383d7006a 0x27c42a38ba8806b 0x20140e4806d027e 0x2bfc40787ff006a)))) (w 0x3426e8025100e 0x6240018019113a 0x19801a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,527422910110665456155804213288),(1,1245237),(2,314474553042884138092301033513),(3,72846082634999008414801960),(5,17114497145),(6,983093),(8,9372026980363715403977),(9,56081535901736),(10,3320792278522472734729),(11,140203907670241),(12,64685390563147261661323304),(14,1824027674583572509),(15,459419944321720360),(16,1148544363044741160),(17,846777894210412596),(18,15502581800),(19,309516445693076181571609206813),(20,140203840405625),(21,314474551308664991540586905606),(22,1017930077441392789),(23,64987585124560023898038325),(24,17114521721),(28,7932969232745120571432),(29,9408852893623250985012),(30,314474552710770679474372911148),(33,64987585124560023427915816),(36,7859231820238325686407),(38,1135039063399112893),(39,1013428123927019584),(41,117112082473094),(42,968391030826278952),(43,139102516093015),(45,14363033697),(47,4685941425714630090793),(48,2576175538829575275204527601917993),(49,1416266118938142421061105284073052987210235910),(50,7379269653164534194229),(51,38388006954225597040369689),(54,7859141725702702145576),(56,61662337802057675920965660),(58,57179772624966),(59,21104030014089462360109902238228889646),(62,69826371133487),(63,16980517028),(64,84121834545192),(65,869295893689450548),(66,110510113611816),(68,79723788017704),(69,623994323872359171437967605800),(70,84121834528808),(72,702630819223224348),(76,110511187370024),(77,495228912380657396922425835560),(78,13489586260),(79,118205620953153),(80,626470506182398303005783171097),(82,12885942369),(83,572025879736934453),(85,1139534415212847257),(86,14228103265),(87,38387859348754407243718697),(88,8456708182),(92,801735851965055028),(93,1085494518890553545),(94,27204041017111690512547879),(96,12953264180),(97,132506655056079),(98,85772108210197),(99,5030512999043377938444091943780368),(101,1035945575461928982),(103,38388006895679900993626157),(104,2576175538527085498323245551943721),(107,1761400),(108,846779546632224820),(111,77077913371531361235042345),(113,72544072527512889412976680),(114,109957001584665),(120,20771276762515151087601916078870331433),(123,563003284634738729),(126,9076811512393052135432),(128,16174981321),(133,4612122907726168924164),(136,4685909891720541315093),(138,25389360799403214108672004),(140,828752501658509364),(142,4295393304),(144,117107988783156),(146,20771276762515151087606419678161993751),(148,6936804518167793008680),(149,959382182840967301),(150,117108257234996),(151,6936777500419930759220),(153,7859096689706898915380),(155,79167588868118),(158,8302003220902125445140),(164,131949918953545),(169,140204444491991),(175,9335137979321100533788),(177,16577650790),(180,10470006869),(182,14362312789),(183,139103322202327),(192,53332153016345),(193,80274080735272),(194,1139543211977138389),(196,14362312825),(198,1080933187922559062),(199,8043501078399339872396),(201,238715522013962260),(207,3320765255821773955076),(209,468430991934431257),(212,1040449724912566405),(214,38388006931717495716503634),(215,9076883578784056729766),(216,69827377872919),(219,123710025162965),(230,8892299031260832145448),(236,16912130077),(238,314470018058256409860937941031),(240,11073388584),(242,1085491219684401305),(243,76473450493252542641373236),(244,5132006767729173024900935060103193),(246,8486331033006531444776),(251,96218475716648),(252,127005338427432),(253,127004801294376),(254,9076838540037728886919),(256,572025879736934487),(257,1116998273119723561),(262,38388006927186405009727526),(270,6789194543930004275240),(271,828759099600830504),(272,792724804889280552),(273,828753601908244520),(275,828759099466383400),(282,571992890830880815),(284,15839035494),(285,3800452665382795550758),(287,1148550411231371409),(289,5111761499650913878471174930890792),(291,140202833346705),(296,79170676269081),(297,1067454278367510568),(306,468430990793498671),(311,14295441480),(314,8892159402077714448424),(315,2040023),(316,5756068744874883883033),(317,7379400274594278744089),(322,14294777880),(329,2089080),(333,118211795427461),(335,982955827027461095863823540265),(338,106114751782952),(341,9334921800491338039441),(344,508960089911402521),(349,132504104607784),(352,9076816018191838306356),(357,12550823988),(358,12013690932),(361,120410818682932),(371,103916265185332),(373,846777896962129972),(374,1013427026496037017),(375,828760198978109492),(376,846774597487591476),(377,846777896022474804),(378,106115287646248),(379,532378599941109804061609230468),(380,16711688244),(383,16711360564),(389,38388006927186405009727496),(391,1116998273120534569),(394,88859885128365020432351272),(397,9408924968810951745689),(401,16912711765),(405,13490135124),(408,76776087812551869449257115),(411,1819489987679600669),(423,69823768085969036104638598),(429,842263300809064500),(430,139100906020916),(431,117661972242528),(433,106115556941876),(436,76775866352537745550262422),(439,1139511872674177076),(440,139100905775156),(442,69827176570927),(450,572025879065534511),(460,4685981958661636603974),(461,563017027993190445),(463,38388006963242141405921340),(475,27203967239142594794635270),(479,132504910110856),(502,14361501719),(527,16979968157),(533,38386531012022871490109465),(545,2576143351179295940261280410353708),(562,572019280922140745),(563,9408924972110023557313),(568,8523620417),(583,4058752127208035393543),(594,14698586313),(596,562979093835259945),(616,33854018585813373099032620),(621,4169450606597618802705),(634,4169432591650964299855),(640,122060220711062),(642,4169428079254102941764),(650,122060220457095),(654,68723839180817),(655,1013428127551193233),(672,68009936535594184767217704),(673,117110337478708),(685,69823350775825),(688,4685981958661636341798),(699,118211795460148),(700,122060220711091),(722,140202833682592),(723,53332018798617),(735,508963937396793361),(748,37783101318059662709833774),(782,8523224521153279221800),(788,38388006967746843095334996),(820,127007888285736),(821,2040039),(834,3800421132488487018521),(841,572013783632502857),(844,1017930623573082164),(856,38387564205351728073678896),(865,1139543212849635529),(867,1085453832127152168),(869,572025878663061551),(874,224851335888900),(875,22541934731269),(880,126451958226985),(881,139104396042404),(892,3350821),(896,8486331026406911295528),(897,69824827531286),(899,68726725025851),(900,217707194990636),(902,222105241501740),(906,76171182140333495109787796),(907,216060075294796),(908,7933059324528877953064),(909,4612068867280560570412),(914,4132561606655657492524),(922,21103725755664602350500046195415957548),(923,110621398517234025747955790),(926,222657145061452),(928,217709342736460),(932,131954818097257),(936,572019281996005441),(939,1080933736470208537),(940,4685909891720541315092),(946,5792966772361092284561),(948,18135842856281025699545094),(950,8892344071655152361618),(961,311997464038493762913328177177),(964,69823350874141),(974,16980295801),(1000,4685900883421171097625),(1005,124257967702056),(1009,37783433377478385121165357),(1013,69826572460105),(1015,14295867540),(1016,2039934),(1021,9076811512392852275335),(1050,136901613223976),(1070,463922444504809545),(1072,131956831363177),(1073,69827377741886),(1074,14295834777),(1075,1135039062661013700),(1077,108313439240333),(1083,130857387319462),(1096,117112082473012),(1098,1148550411231813792),(1102,106115288473640),(1103,508942496181952557),(1108,1139543211977023681),(1111,1013428127148482695),(1112,101715093651496),(1114,106115557081140),(1116,132506252288160),(1123,846777895552704564),(1124,959370087072161844),(1127,139104999710772),(1128,14430150804),(1129,139104999415860),(1134,7315398701),(1139,16913170529),(1140,7858857964287333826585),(1142,968358042658717828),(1143,118207768879236),(1146,119861063303365),(1147,117112082866324),(1153,16710533144),(1157,124259109773476),(1159,8523358256),(1162,31131979875570177766735876),(1163,95668719894569),(1167,139100905914420),(1168,103912238432364),(1175,14228103197),(1176,132506654711860),(1178,7859182271294428389428),(1184,4169401049959085973529),(1187,62128917299273),(1191,869298093920936096),(1192,968391031362994228),(1193,896324634721984520),(1195,39034340671495),(1201,69827377741871),(1203,105011884277870),(1204,139101174472756),(1208,1040449725516685447),(1209,103915527053364),(1212,9372026980363044200601),(1214,828760198239789108),(1216,14228357217),(1221,132506252402848),(1222,8523358268),(1226,8523364146484884848772),(1227,4464440867097980248089),(1235,4685981958661636407358),(1236,14295474323),(1241,69827377504309),(1245,118211795779732),(1246,68723839205405),(1247,132506654711848),(1248,572013783363952662),(1252,124258303909940),(1255,572024230469492830),(1258,4685981958661636489263),(1261,38387490413869084560539692),(1264,123708817088672),(1265,69827377872990),(1267,79167588868116),(1268,5756068777311282208793),(1270,29319919442319331806986244),(1278,1108012517093875847),(1280,959382182505422900),(1281,572025879736934494),(1282,1022420481855488052),(1283,56221839806623085169639464),(1285,1022418281489924148),(1286,9076883578784056729640),(1287,1139534414541717664),(1289,127008023036070),(1291,4058752127208035786790),(1293,1139543210366345404),(1296,16980582612),(1300,139104060145787),(1304,1085491218744877209),(1308,302088200514829742241441267733),(1309,562985690300915729),(1310,69827377872958),(1311,138548934615101),(1317,117111142981785),(1318,222657480679500),(1319,17046183999),(1322,139103388934184),(1323,959350842263109684),(1325,38388006922695450907066412),(1327,527407190828243891917175726150),(1329,4169432588350818648072),(1334,109959283810345),(1335,62126769537065),(1343,8523620411),(1348,40134926082070),(1351,69827176046639),(1358,468396903785209861),(1361,69826572197929),(1362,14363033704),(1365,139102516387892),(1368,130857387614409),(1371,3837283095438648746009),(1373,69827377504315),(1375,8389140539),(1377,123159531028632),(1379,968391031027638324),(1394,2619698892536864374823),(1395,950360687451996212),(1403,1040453574142902404),(1407,126457259958377),(1408,38388006958739093681815596),(1420,1842040971433844782),(1424,572019281996005438),(1426,37782510923160765480796201),(1427,828750302635262087),(1429,132506319167540),(1430,9224371949235441213587),(1432,6936696433976565342260),(1433,15839584420),(1436,14295834772),(1441,14430150852),(1442,4169432575156343218193),(1451,40134926082068),(1459,10470006881),(1463,959370085729984564),(1468,139104999809212),(1471,16980222140),(1473,959381083329691700),(1474,35738288988177),(1478,1108007568553951367),(1479,1013428127551135879),(1480,139104396001444),(1483,16711852180),(1484,40133852315665),(1486,118211795853513),(1488,118211795460249),(1491,1139534415212953804),(1492,123709957873817),(1494,572025879736934462),(1497,117108525670452),(1501,139104395690171),(1509,1135039063399170237),(1511,7859141735599247138868),(1512,1040449724912705683),(1514,139104395436084),(1520,118211795427380),(1522,1112492474402897972),(1523,14430150857),(1528,4686036001855554265096),(1530,544997682218082321),(1536,131404123218092),(1543,1842018980395655174),(1544,123709689569481),(1545,16980582588),(1548,51682885648409),(1550,1819524076029878332),(1551,69824827367446),(1552,47833655091225),(1557,118211795820692),(1564,139102583955577),(1568,3579019662959512485917),(1576,1085491220153835665),(1584,1837537373148790860),(1597,122060220211335),(1603,123709689569425),(1605,124808865546388),(1610,1819479540909793286),(1620,105561639804953),(1623,1139543211977023664),(1628,572004986935435337),(1629,1139534413736378525),(1641,1108016365720846471),(1655,14430150789),(1668,69827377856572),(1673,4058752127208505663561),(1683,85770430324789),(1685,69826370871355),(1688,3837283095438514528281),(1696,123314603060305974304391213),(1701,563012083211108429),(1702,468426593351049284),(1707,4685981958661636603942),(1723,307037844609024518433556971524),(1731,9335115454171709292638),(1738,292763115857453076),(1740,88255421988844984502124548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2598599 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6201ac5371009 0x66401800310ca 0x1ffc68488dd0079 0x400987fd0686) (w 0x3402b880d0032 0x1bf434987168003 0xf5c3018075062a 0x201c57f87ff13c6)) (q (w 0xde012800d0aa2 0x1b409f89c10ffd 0xdc00988050392 0xc000889d0032) (w 0x21940068057101a 0x203a000c8030006 0x3401280010042 0x6601288068027))) (q (q (w 0x200455284c30359 0x4c00085510032 0x624000800d06be 0x2c2000c803001a) (w 0x27c000401388e2 0x202200cc7fd001a 0x2752010c8051316 0x151c572858308f2)) (q (w 0x269c2b0889f1a56 0x6f401085f90ea2 0x7c3c483870f8a 0xc000880509e2) (w 0x13c405887fd0032 0x201200cc00d0002 0x73421a847102de 0x2bfc4308099077e)))) (q (q (q (w 0x94001800d101a 0x7e3fe80190002 0x14f43298b2d0f89 0x1db42b4814f0a06) (w 0x10d429784d5100a 0x21941df81cd1002 0xc57f88610132 0x6400680250002)) (q (w 0x427880b1003e 0xe40014019801a 0x4ac17b401f8002 0x1f142988801099e) (w 0x6444e8099003e 0x10a010c0010006 0xc00c802100aa 0x1b2010c00d0002))) (q (q (w 0x227438c854111da 0x8440280190392 0x1f1449780030002 0x84402804f003e) (w 0x40018019072a 0x13c405280b08003 0x8d200cc805001a 0x36543b480010506)) (q (w 0x156c063401f8002 0x3400086750006 0x2c9c0a7800f0162 0x433a820302ea) (w 0x6f40c8800d09e2 0x2032010c0030032 0x31ec2b48435141e 0x6f433a820302f2))))) (q (q (q (q (w 0x7c1998151171e 0x365400780330056 0x45c091800d0002 0x6401080ef0006) (w 0x6600684f10162 0x7e3c489b30fa9 0xc440780191a4d 0x265200cc7fd001a)) (q (w 0x57c4064021811e 0x641ca88010a5e 0x26040c8800310ca 0x2452012c00310ca) (w 0x43c07d8c0f1a82 0x4053853100c6 0xe6402085f900fa 0x15644e786871aae))) (q (q (w 0x944048a7f0656 0x2c40018019072a 0x2014403800d09e2 0xda42398ab0804b) (w 0x19cc004815115ee 0x6a4007400987de 0x26004802117a2 0x94001800d0062)) (q (w 0xc00c8a310043 0x20240538806804b 0x84055880d004a 0x13c405880190006) (w 0x944bc4021801a 0x8400680310006 0x3400086e10043 0x3400180310012)))) (q (q (q (w 0x842e788091462 0x6400680010006 0x13a407781928013 0x133c5d087c51882) (w 0x32010c0010006 0x84012c009005e 0x2bc2ac8a7f00be 0xe54001804f100a)) (q (w 0xc440780010032 0x201c00487ff001a 0x29fc1858b008043 0x42ac89e3100e) (w 0x34018880f0042 0x5cc14d88ee8057 0x6ec093802b00b2 0x6400185370f8a))) (q (q (w 0x794402402b8042 0x64001802b005f 0x203c01080a71012 0xae403800d0062) (w 0x640018025005d 0x8405388090056 0x201c0068031101e 0x133c4b880528043)) (q (w 0x13c4028025804a 0x8400c83950006 0x8401280028057 0xc0f28018804b) (w 0x133c4b8834e8033 0x2002017c0030042 0x64404802f00c2 0x16840008025100a)))))) (q (q (q (q (q (w 0x34018880f0042 0x29b401580090ffe 0x2600680010012 0xa00cc00d0312) (w 0x1ff41a18b2504de 0x6400080091006 0x29bc06f88088043 0x7c013880f100e)) (q (w 0x24401869d0002 0x219417687c50686 0x8440287fd04de 0x433a80030406) (w 0xc6a00fc019001a 0x148c05e4021912a 0x406880cf041a 0x2014299826f0d96))) (q (q (w 0x6400488030006 0x12a43278cb8804b 0xa7c3bb87090c0e 0xe244f18963000a) (w 0x151c137800110c6 0x6400180251752 0x160048803003e 0x49432784a901e1)) (q (w 0x32c42e823b04d2 0x6400081571a26 0x201c13788051006 0x14407800908ce) (w 0x202400f800310ca 0x2440288030aa6 0x940e48020804b 0xc4048005101e)))) (q (q (q (w 0xa7c3a04005803e 0x14cc52f83d707a2 0x413784890a46 0x49c4028553000a) (w 0x200c00c80350f8a 0x203a00cc0030012 0x200c0068065048e 0x1e4c00181c90012)) (q (w 0x6413788650b7e 0x4001801f000a 0x9ba002c009154a 0x3400080050ba6) (w 0x2402d80018006 0x34000800906be 0x2032001cbe10003 0xbfa002c0031872))) (q (q (w 0x1440580098002 0x8dc00082c0800b 0x30c50687db11ea 0x433985911262) (w 0xf044338b82801b 0x3a00cc0010b22 0x2f2c12188c913fa 0x2ccc33487db0896)) (q (w 0xbd40f086730b22 0x214210401f8002 0x41e0895107e2 0x1600287ac8043) (w 0x2012012c2a5046d 0x1aac4b480b1014a 0x6142f18b910cb6 0x9e00081e100ae))))) (q (q (q (q (w 0xa2c00e83371839 0x15fc55586b10f8a 0x7600088090912 0x3534242850b033d) (w 0xfdc1cc840f11ea 0x14040b18069079e 0x3c09f87fb02c2 0x6dc1d983c702b6)) (q (w 0x33bc5a180ef0242 0x133c00e880511a2 0x440480570162 0x7a43f58804803b) (w 0x2c43a4801d0ffa 0x8401387ff1012 0x624002880d00ae 0x3bc02489e6804f))) (q (q (w 0x30ac5ce83c112a2 0x9c14287ff0002 0x361c2d48a9c8057 0x40c88371022a) (w 0x1f1c36b89ec805f 0x26ec1d98997005e 0x2a2407780d3028a 0x174c26e855916ae)) (q (w 0xbe05085e31032 0x42f189690d59 0xcc238802e8067 0x20340158027000a) (w 0x35da017c031101e 0x2a244a3803f08b6 0x24436b853516ae 0x250453183b3158e)))) (q (q (q (w 0x15c0178149031a 0x174c0028073101a 0xbe00080270056 0x203401781851009) (w 0x1ff42e9801c8063 0x20140f48808803b 0x174c002802f003a 0xc440680270056)) (q (w 0x20d433e40058312 0x14405401d8002 0x40f0807e800b 0xae41a867e804f) (w 0x2e5c33f82e71825 0xd745dd402f8002 0xbc00240318002 0x72c04d4005901a))) (q (q (w 0x150c10f81ed044e 0x78400682bb1316 0x417a80030042 0x1b1c59583788043) (w 0x1440bb402f8002 0x92c0078081043a 0x280416583790796 0x2b9c17782ed0232)) (q (w 0x1a7409688b105e6 0xce00081e1000a 0x2e0a01aca050b31 0x41e084a51822) (w 0x2ccc026859a806f 0x40f080050d3a 0x87415288b48073 0x2e3463d851517ca))))))) (q (q (q (q (q (q (w 0x484177403d8002 0xbd449a403f859a 0x2ecc64540418002 0x254c4dd40438002) (w 0x58409f80ef0a02 0x1c52022c06f1732 0x1a742c88b330072 0x45d981e1000a)) (q (w 0x60c17a87948093 0x9340fd8221140e 0x17d434c8b450466 0x1f6c2258b6f0766) (w 0x1a742c88b330072 0x431381e1000a 0xfe000803e8097 0x1eb201dc0010075))) (q (q (w 0x14cc00a40038006 0x148c1eb84130a0a 0x1d24403848909ea 0xb2c01780391012) (w 0x2f3c1798a0b100a 0x4b406088b10066 0x784002869d09ba 0xa143d680010802)) (q (w 0x200a00ac0031006 0x3dc40240038006 0x141428015023a 0x7f4403402f8002) (w 0x21ac208813307ae 0x4b40b9876500b2 0x433086570766 0x2a464385828067)))) (q (q (q (w 0x4fc27b818f0a8e 0x199426080b90066 0x26a41e5889114ae 0x1fbc21a81bd1496) (w 0xce00082d3025a 0x403d808714ad 0x29bc11f88088073 0x28ec3c98c1f101e)) (q (w 0x71c01c8173027e 0x1f1451f8a3b0f26 0x4b42e9802f0066 0x1a743d68285023a) (w 0x40018015000a 0x45d98b388007 0x201402080a4802b 0x2d9c00080b103c2))) (q (q (w 0x2d9a017c805000a 0x141e0890b0086 0x1ffa019c00103c2 0xc01780330302) (w 0x2f9c401402f900a 0x6c2d489968067 0x174c0d8810b153a 0x1cda00dca8916ae)) (q (w 0x1cf42ac801b0ef6 0x1cc5f886830a66 0xcc3ff85230ba6 0x1ffc3f580050162) (w 0x201401780b10066 0x604474401b8006 0x6e00188050036 0x342429f88dd0e49))))) (q (q (q (q (w 0xe1451f802f9576 0x3401088070ffa 0x15dc3e2869d1012 0x405880051006) (w 0x1ff451f898c801b 0x151c01e40218d3a 0xfc403800f139e 0x189c01082f5003e)) (q (w 0x1a0c0f0869d001a 0x200c6778577099e 0x405880050036 0xccc43b82f0801b) (w 0x8dc68481f90c1e 0x201c11c89bf0baa 0x7845d9835b000a 0x104654401f8002))) (q (q (w 0x201a010c00103c2 0x1ffc40480170f06 0x78402087fd002a 0x1e4a019c001101e) (w 0x1242ea81c109b6 0x189c0d188070472 0x1ffc3fe80210066 0x40f080150082)) (q (w 0x28fc547802e8043 0x1a0c3e2869d137a 0x150c023800e805f 0xaec01f8227043e) (w 0x189c01787fd05ea 0xbe00081e1000a 0xa2c55d852b00ed 0xce3e2853f137a)))) (q (q (q (w 0x9942478c95142d 0xf5c5d685f90e7a 0xcc02588070d26 0xbc40484650a7e) (w 0xbe3e2800509ba 0x203c00b81a3100d 0xdc3ff8021005e 0x293460c40338af6)) (q (w 0x1a8c38686470a7e 0x68c11c85d50e0e 0x26f451f82950516 0x94201cc7c50d3a) (w 0xe43fe82f50076 0xbc40780331012 0x140f0857b0042 0x8600080370ffe))) (q (q (w 0x3c17a82bb0c39 0xccc51f8b6f0ffa 0x17544078d09003e 0x2bfc11c8669002e) (w 0x1ffc01085c70e92 0x1a740f0800d006e 0x400d8003000a 0x342429f8724801b)) (q (w 0x28fc14682831576 0x5e3e2869d137a 0x72c3c981b70089 0x189c00b87fd1316) (w 0x200c2bb80b1000a 0x137404e87ff0ba6 0x58c07e40178002 0x1cc00b88090c52)))))) (q (q (q (q (q (w 0x200c04e87ff0ba6 0xc00284dd0162 0x5e006801b0af6 0x5c0018c210019) (w 0x201a00ac0150ffe 0x1ffc08080190eae 0x26f200cc0050d3a 0x72c09b401f8532)) (q (w 0x7c3fe85a5028e 0x4044048019101e 0x1f1461080050ffe 0xc006801b002a) (w 0x472001c80b002e 0x9dc001400d8002 0x40158002802b 0x5600a8802802f))) (q (q (w 0x6600089030005 0x5c00a810101c9 0x2ecc47b401b8032 0x219c29b86610f8a) (w 0x1a743ff83c11706 0x86000801b000a 0x1cc1eb84890825 0x5c00a80210b8a)) (q (w 0x64001866b100e 0x1a12010c01b1012 0x1f145d984ef0766 0x201401b87ff003e) (w 0x6400d88090042 0x19ac0028017100e 0x1600080150006 0xc00282f90ff9)))) (q (q (q (w 0x23438040038002 0x36411b4005801e 0x88c1b781f7123e 0x560008081044e) (w 0x4a411181f9123d 0x540078005011a 0x202a00ac0010232 0x5e000811d0026)) (q (w 0x28140408275123d 0x4643718b91000a 0x239a00cc00103c2 0x5c27880030f3a) (w 0x92c1298034802f 0x6e00081e1044e 0x1d6200bc0171015 0x2c400880f0222))) (q (q (w 0x4e00180170026 0xd8c4638023001d 0xc473401f8002 0x286c2d387fe8043) (w 0x20043fe802112d2 0x40098003002e 0x89c00d80248043 0x20c17580850596)) (q (w 0x417a81e106c6 0x55c56189810037 0x4c3fe857b002e 0x8440482b10006) (w 0x4e00b80031002 0x89c00f80850059 0xaec17a82f3140a 0x40f0800306c6))))) (q (q (q (q (w 0x4e009880a802f 0x4c0018a211019 0x4c00180ac8027 0x445880188027) (w 0x7e00082ea8033 0xbca010c00105e1 0x416640238002 0xae00082ca804b)) (q (w 0x25ca017c00112d1 0x41b740338002 0xde000891e806b 0x234a01cc0011409) (w 0x4467403b8002 0xfe0008bd4807b 0x2722020c0011b31 0x449840438002))) (q (q (w 0x11e0008362808b 0xd6a024c0011661 0x43ed404b8002 0x13e00081e0809b) (w 0xbd2028c0011161 0x408c40538002 0x15e00086c680ab 0x25f202cc00103cd)) (q (w 0x4045405b8002 0x17e00080e280bb 0x12000c001025d 0x13c0288055115e) (w 0x34242938442800b 0x28a2030cc611632 0x17dc30786b5006e 0xde00185e300b2)))) (q (q (q (w 0x28f419c834709a1 0x245a02cc39f10c6 0x16dc669805904b6 0xcc202cca3d0bee) (w 0x40d3800f01d6 0xfec11b80330056 0x1142c88a13035e 0x253c48b40018ce6)) (q (w 0x52019c5b719a6 0x2de200ac04f00a2 0x15a435b84350d02 0x14402e40638a8e) (w 0x147452d405d8006 0x248401040658a72 0x19642cc802d0baa 0x3002034c0030caa))) (q (q (w 0xc43618caf006a 0x76336801c8063 0x200400c80570645 0x663d688090006) (w 0xe6c301853900c1 0x293c3418a3d10c6 0x1abc01f880d070a 0xd640480031002)) (q (w 0x71c28f806318a1 0x2e141ce87930666 0x201440487ad070e 0x1f140ec80190026) (w 0xd60018801006a 0xe1c02c80371019 0xd440381630b22 0x19200cc8090032)))))))) (q (q (q (q (q (q (w 0x201c3c98387157e 0x14f43e280bb000e 0x20144048027101a 0x1e00188010026) (w 0xe6c51e8abf13b5 0x14e42938683070e 0x20044048027101a 0x12c11b40358006)) (q (w 0x16440228a0d005a 0x1c0348035100e 0x2034341853d0f8a 0xc400804f004e) (w 0xc413d40079012 0x20240018801007e 0xc60ab8013100a 0xe1c1cd8abf0855))) (q (q (w 0xc3c018880d0d06 0xe5400c8157000e 0x1e001880104ee 0x1ff401380170645) (w 0xc4008809000e 0xfc454827a802f 0x55c0018801101a 0x201440487fd001a)) (q (w 0x72c4f440198026 0x55c3fe88b90386 0x5c00680031002 0x4c4028809000e) (w 0x1b540f88040804f 0xc608280f50df2 0x10440381eb0001 0x58407781050062)))) (q (q (q (w 0x1be434e87fd0386 0x1cc5f8853918c2 0x6401387ff0ba6 0x1c00680170d5e) (w 0x201440482771016 0x5a400188010026 0x200400380170032 0xfb438140018006)) (q (w 0xd7c40580090f5a 0xc40080011006 0x2c14940018026 0x60018001101e) (w 0xc00d80430271 0x54402d800e800f 0x16ac1e785010af2 0x2c8435a85470c8a))) (q (q (w 0x17643f140098bf2 0x13844ab400f8e36 0x149c6988ab7076e 0x5e2e885ff0c56) (w 0x16fa002c0110009 0x189c00240198ba2 0x74405800b0002 0x160018013100a)) (q (w 0x4313801500b9 0x201c5278008802b 0x2c40028749002a 0x14402a880b0016) (w 0x4313804f003a 0x1eb400684f10006 0x34551880e800b 0x202a002c0050002))))) (q (q (q (q (w 0x1401486710cee 0x1600086270006 0x159c14a828b0e69 0x17e43a8890f070e) (w 0xe401280068013 0x20340178023003e 0x14c00d87c50a7a 0x1e02780031002)) (q (w 0x218400380090ff9 0x189c2008011100e 0x2c400581570002 0x201400e880b09e2) (w 0x1e00180050026 0x17e44d381dd0ac1 0x28fc0e080488013 0x8840fc823714aa))) (q (q (w 0x841e6802b0112 0x1342cc802d0896 0x1e4c00488070b22 0xa7414a828b0666) (w 0x243c1c3898d0502 0x1d240278013100a 0x2600180010c4e 0xdd41c48567001d)) (q (w 0x1a0c5d68a030a4e 0xc4008cbb101a 0x17e43fe8013100a 0x197c01e400b8002) (w 0x14f4406802f003e 0x17c403800b0f8a 0x13c00487fd00a6 0x200400086270e92)))) (q (q (q (w 0x202c05880070006 0x2003c4f1003a 0x35a004c0071546 0x24005c4f10162) (w 0x280c6a587d08013 0x1c2006c5f90b8a 0x10040c881c313c2 0x2dfc5d3400f900a)) (q (w 0xbc00780c5027a 0x140ab84f1101a 0x243fe80031002 0x201c0068013100a) (w 0x189c00586af0022 0x1400188010002 0x260098805000e 0xec155868112cd))) (q (q (w 0x1ff413c802f0396 0x644068aa30f26 0x20140038157001a 0x200400487ff0026) (w 0x42fc80050006 0x2c40a9880a8017 0x2014278800b101e 0x55c13c400b8026)) (q (w 0xaac13e8032801b 0x72c2c8802f083e 0x13c40588aa30ffa 0x20140b18bf50f26) (w 0x202c00680010026 0x1ffc00588070cd6 0x200400280070012 0xb0c51c400f8006)))))) (q (q (q (w 0x84c0e885270042 0x1ff40068047002e 0x14e45f886831546 0x20340b080f501de) (w 0x1ffc2e88073001e 0x13c405880010012 0x2c403866b1016 0x140018801000e)) (q (w 0x3c406853900ce 0x200400284f10162 0x201c335880b0006 0x1fc2002c0070016) (w 0x200c0b680010402 0x202c33588071002 0x4c001800506be 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h27 h28 h44 h46 h58 h59 h64 h91 h108 h114 h116 h122 h128 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2598599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4054 u27 27) u91 91),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z988 u81 81) u91 91),Z1818,Z2815⟩,⟨Z175,Z1182,Z2020,Z3105⟩,⟨Z472,Z1437,(R Z2218 u108 108),Z3505⟩,⟨(R u15 Z622 15),Z1557,(R (R (R Z2482 u108 108) u110 110) u128 128),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1038 u116 116),(R (R Z1868 u108 108) u116 116),(R Z2855 u117 117)⟩,⟨Z285,Z1205,Z2046,(R u46 Z3178 46)⟩,⟨Z495,(R u21 Z1467 21),(R u46 Z2330 46),Z3603⟩,⟨Z709,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2594,Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u46 (R u37 Z1913 37) 46),(R (R Z2910 u116 116) u128 128)⟩,⟨(R (R Z375 u16 16) u136 136),Z1230,Z2064,(R Z3261 u128 128)⟩,⟨(R u15 Z513 15),Z1512,(R u46 Z2351 46),Z3665⟩,⟨Z818,(R u114 Z1752 114),Z2652,Z3943⟩⟩,⟨⟨Z151,(R u21 Z1132 21),(R u37 Z1972 37),(R u121 Z2942 121)⟩,⟨(R u65 Z437 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u46 Z2135 46),Z3385⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1537,Z2399,Z3756⟩,⟨(R u114 Z924 114),Z1785,(R (R Z2778 u50 50) u53 53),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4061 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,Z995,Z1824,(R Z2830 u53 53)⟩,⟨Z179,Z1190,Z2028,(R u57 Z3118 57)⟩,⟨Z476,(R Z1441 u91 91),Z2222,Z3521⟩,⟨Z651,(R u15 Z1569 15),(R (R Z2486 u108 108) u128 128),Z3872⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4107,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1044 21),(R u37 Z1875 37),Z2863⟩,⟨(R Z296 u69 69),Z1215,Z2050,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨Z499,(R u85 Z1482 85),(R u46 Z2336 46),Z3632⟩,⟨(R Z722 u110 110),(R Z1654 u128 128),Z2613,Z3922⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4134,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1103 85),(R u101 Z1935 101),(R u57 Z2925 57)⟩,⟨Z401,(R (R Z1256 u17 17) u27 27),(R u57 Z2076 57),Z3318⟩,⟨Z521,Z1516,Z2383,Z3689⟩,⟨Z822,(R u114 Z1757 114),Z2656,Z3949⟩⟩,⟨⟨Z156,(R u21 Z1142 21),(R u101 Z1986 101),(R u121 Z3026 121)⟩,⟨(R u65 Z449 65),Z1331,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3417⟩,⟨Z599,Z1541,Z2409,Z3774⟩,⟨(R Z930 u81 81),Z1796,Z2793,(R (R Z4034 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4067,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1014 u28 28) u148 148),(R (R Z1842 u44 44) u164 164),Z2840⟩,⟨Z183,Z1195,Z2032,(R u121 Z3137 121)⟩,⟨Z480,Z1447,(R u46 (R u37 Z2284 37) 46),Z3545⟩,⟨Z671,Z1588,(R u121 (R u114 Z2516 114) 121),Z3901⟩⟩,⟨⟨⟨Z87,Z4114,Z87,Z87⟩,(R u85 Z1060 85),(R u101 Z1891 101),(R Z2882 u184 184)⟩,⟨(R Z323 u5 5),Z1220,Z2054,Z3231⟩,⟨Z503,(R u85 Z1493 85),(R u46 Z2342 46),Z3641⟩,⟨(R u15 Z743 15),(R Z1658 u128 128),(R (R Z2619 u59 59) u179 179),Z3928⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4150,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R Z1957 u110 110),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z406,(R (R Z1282 u81 81) u91 91),(R u121 Z2096 121),Z3323⟩,⟨Z547,Z1520,Z2388,Z3696⟩,⟨Z883,Z1770,Z2666,Z3954⟩⟩,⟨⟨Z160,(R u85 Z1158 85),(R u101 Z1997 101),(R u121 Z3037 121)⟩,⟨Z460,(R Z1339 u122 122),Z2170,Z3488⟩,⟨Z612,Z1545,Z2416,Z3816⟩,⟨Z946,Z1800,(R u114 Z2797 114),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4072,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1026,Z1851,Z2850⟩,⟨Z187,Z1200,Z2042,(R u121 Z3150 121)⟩,⟨Z488,(R u21 Z1456 21),(R u101 Z2316 101),Z3560⟩,⟨(R u46 Z690 46),(R (R (R Z1627 u16 16) u28 28) u160 160),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3907⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4121,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u37 Z1906 37),(R (R Z2906 u116 116) u128 128)⟩,⟨(R (R Z352 u69 69) u79 79),Z1225,Z2059,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z507,Z1504,(R u46 Z2346 46),Z3649⟩,⟨Z814,(R (R Z1735 u33 33) u50 50),(R Z2643 u116 116),Z3933⟩⟩,⟨⟨⟨Z141,Z4164,Z141,Z141⟩,Z1128,(R u37 Z1961 37),(R u121 Z2938 121)⟩,⟨(R u1 Z420 1),Z1296,(R u121 Z2109 121),Z3351⟩,⟨Z567,Z1530,(R u15 Z2392 15),Z3745⟩,⟨(R (R Z908 u17 17) u50 50),Z1774,Z2768,Z4017⟩⟩,⟨⟨Z164,(R u85 Z1168 85),Z2011,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨Z466,Z1433,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3496⟩,⟨(R Z616 u108 108),Z1550,(R Z2434 u79 79),Z3823⟩,⟨Z969,Z1810,Z2811,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4055 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,Z1819,Z2823⟩,⟨Z176,Z1187,Z2022,(R u57 Z3106 57)⟩,⟨Z473,Z1438,(R Z2219 u108 108),Z3506⟩,⟨(R u15 Z634 15),(R u15 Z1561 15),(R (R Z2483 u108 108) u110 110),Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1039 u116 116),(R (R Z1869 u108 108) u116 116),(R Z2856 u117 117)⟩,⟨Z287,Z1206,Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z496,(R Z1470 u157 157),(R u46 Z2332 46),Z3604⟩,⟨Z714,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2600,Z3916⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4129,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1083 21),(R u46 (R u37 Z1914 37) 46),(R (R Z2911 u116 116) u128 128)⟩,⟨(R (R Z377 u16 16) u136 136),Z1235,(R u57 Z2067 57),(R Z3262 u128 128)⟩,⟨Z516,Z1513,(R u46 Z2353 46),Z3666⟩,⟨Z819,Z1753,Z2653,Z3944⟩⟩,⟨⟨Z152,(R u21 Z1133 21),(R u37 Z1974 37),(R u121 Z2943 121)⟩,⟨(R u65 Z440 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3388⟩,⟨Z592,Z1538,(R u15 Z2400 15),Z3765⟩,⟨(R u114 Z925 114),(R Z1787 u33 33),(R u114 Z2790 114),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4062 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1001,Z1825,Z2837⟩,⟨Z180,Z1191,Z2029,(R u57 Z3124 57)⟩,⟨Z477,(R Z1442 u91 91),Z2276,Z3522⟩,⟨Z654,(R u15 Z1573 15),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3895⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1046 21),(R u37 Z1879 37),Z2869⟩,⟨(R Z298 u69 69),Z1216,Z2051,(R (R Z3209 u110 110) u122 122)⟩,⟨Z500,(R u85 Z1487 85),(R u46 Z2339 46),Z3635⟩,⟨(R Z723 u110 110),(R Z1655 u128 128),(R (R Z2615 u59 59) u179 179),Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4137,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1104 85),(R u101 Z1937 101),(R u57 Z2926 57)⟩,⟨Z403,(R u121 Z1268 121),(R u57 Z2080 57),Z3319⟩,⟨(R u15 Z525 15),Z1517,Z2385,Z3690⟩,⟨Z823,(R u114 Z1758 114),Z2657,Z3950⟩⟩,⟨⟨Z157,(R u21 Z1144 21),(R u101 Z1987 101),(R u121 Z3027 121)⟩,⟨(R u65 Z450 65),(R Z1336 u122 122),(R (R Z2167 u108 108) u122 122),Z3420⟩,⟨Z602,Z1542,Z2411,Z3810⟩,⟨Z936,Z1797,Z2794,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1015 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),Z2841⟩,⟨Z184,Z1196,Z2033,(R u121 Z3138 121)⟩,⟨Z481,(R u21 Z1449 21),(R u46 (R u37 Z2285 37) 46),Z3546⟩,⟨Z677,(R (R Z1600 u79 79) u91 91),(R u114 Z2573 114),(R (R Z3902 u27 27) u91 91)⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,(R u85 Z1062 85),(R u101 Z1895 101),(R (R Z2884 u64 64) u184 184)⟩,⟨Z332,Z1221,Z2055,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z504,Z1500,(R u46 Z2343 46),Z3642⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1712,Z2639,Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4152,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),Z1958,(R u121 Z2935 121)⟩,⟨(R u1 Z408 1),Z1288,(R u121 Z2100 121),Z3325⟩,⟨(R (R Z559 u79 79) u91 91),Z1524,(R u15 Z2389 15),Z3703⟩,⟨Z894,Z1771,Z2667,Z3957⟩⟩,⟨⟨Z161,(R u85 Z1159 85),(R u101 Z1998 101),(R u121 Z3039 121)⟩,⟨Z462,(R Z1340 u122 122),Z2188,Z3491⟩,⟨(R Z613 u108 108),Z1546,Z2420,Z3817⟩,⟨(R (R Z957 u17 17) u27 27),Z1801,(R u114 Z2798 114),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4075,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1029,(R (R Z1865 u108 108) u116 116),Z2851⟩,⟨Z189,Z1201,Z2043,(R Z3155 u117 117)⟩,⟨Z489,(R u21 Z1458 21),(R u101 Z2320 101),Z3598⟩,⟨(R (R Z692 u16 16) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3908⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4122,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1077 21),(R u46 (R u37 Z1907 37) 46),(R (R Z2907 u116 116) u128 128)⟩,⟨Z354,Z1226,Z2060,(R Z3258 u128 128)⟩,⟨Z509,Z1506,(R u46 Z2347 46),Z3651⟩,⟨Z815,(R (R Z1737 u33 33) u50 50),(R Z2644 u116 116),Z3936⟩⟩,⟨⟨⟨Z146,Z4167,Z146,Z146⟩,Z1129,(R u37 Z1969 37),(R u121 Z2939 121)⟩,⟨(R u1 Z421 1),Z1305,(R Z2112 u97 97),Z3352⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z1532,Z2394,Z3746⟩,⟨Z920,Z1775,Z2769,(R (R Z4018 u27 27) u91 91)⟩⟩,⟨⟨Z172,(R u85 Z1169 85),Z2016,(R (R (R Z3101 u108 108) u122 122) u128 128)⟩,⟨Z469,Z1434,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3498⟩,⟨(R Z617 u108 108),Z1551,Z2435,Z3824⟩,⟨Z972,Z1811,Z2812,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4056 u27 27) u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,Z1821,Z2824⟩,⟨Z177,Z1188,Z2023,(R u57 Z3112 57)⟩,⟨Z474,Z1439,(R Z2220 u108 108),Z3517⟩,⟨(R Z643 u5 5),Z1562,(R (R (R Z2484 u108 108) u110 110) u128 128),Z3870⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1040 u116 116),(R (R Z1870 u108 108) u116 116),(R Z2858 u117 117)⟩,⟨Z288,Z1213,Z2048,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨Z497,(R u85 Z1475 85),(R u46 Z2333 46),Z3609⟩,⟨(R Z719 u110 110),Z1643,Z2606,Z3917⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4131,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1085 21),(R u101 Z1932 101),(R u57 Z2923 57)⟩,⟨(R (R Z379 u16 16) u136 136),(R u57 Z1242 57),(R u57 Z2070 57),Z3263⟩,⟨(R u15 Z517 15),Z1514,(R u46 Z2354 46),Z3668⟩,⟨Z820,(R u114 Z1754 114),Z2654,(R (R Z3945 u27 27) u91 91)⟩⟩,⟨⟨Z154,(R u21 Z1140 21),(R Z1983 u167 167),(R u121 Z2944 121)⟩,⟨(R u65 Z443 65),Z1325,Z2152,Z3390⟩,⟨Z594,Z1539,(R u15 Z2401 15),Z3769⟩,⟨(R u114 Z927 114),(R Z1788 u33 33),(R u114 Z2791 114),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4063 u27 27) u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1011 u28 28) u148 148),Z1831,Z2838⟩,⟨Z181,Z1193,Z2030,(R Z3129 u53 53)⟩,⟨Z478,(R Z1444 u91 91),(R u46 (R u37 Z2278 37) 46),Z3524⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1575 u27 27),Z2488,Z3896⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1050 21),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2880 u64 64) u184 184)⟩,⟨Z300,Z1217,Z2052,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨Z501,(R u85 Z1488 85),(R u46 Z2340 46),Z3637⟩,⟨(R u15 Z735 15),(R Z1656 u128 128),(R (R Z2616 u59 59) u179 179),(R (R Z3924 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u101 Z1938 101),(R u57 Z2927 57)⟩,⟨Z404,(R u121 Z1271 121),(R Z2086 u33 33),Z3321⟩,⟨(R u15 Z530 15),Z1518,(R u15 Z2386 15),Z3691⟩,⟨(R Z824 u79 79),(R Z1760 u97 97),Z2664,Z3951⟩⟩,⟨⟨Z158,(R u85 Z1156 85),(R u101 Z1995 101),(R u121 Z3028 121)⟩,⟨Z455,(R Z1337 u122 122),(R (R Z2168 u110 110) u122 122),Z3445⟩,⟨Z603,Z1543,Z2413,Z3811⟩,⟨Z942,Z1798,Z2795,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,(R (R Z1844 u44 44) u164 164),Z2842⟩,⟨Z185,Z1197,Z2034,(R u121 Z3143 121)⟩,⟨Z484,(R u21 Z1452 21),(R u37 Z2287 37),Z3547⟩,⟨(R u46 Z678 46),Z1606,(R u114 Z2586 114),Z3903⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4117,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2885 u64 64) u184 184)⟩,⟨Z333,Z1222,Z2057,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z505,Z1501,(R u46 Z2344 46),Z3644⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1723,(R Z2641 u116 116),Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4153,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u37 Z1959 37),(R u121 Z2936 121)⟩,⟨(R u1 Z414 1),Z1293,(R u121 Z2102 121),Z3327⟩,⟨(R (R Z564 u79 79) u91 91),Z1527,Z2390,Z3742⟩,⟨Z897,Z1772,Z2753,Z3959⟩⟩,⟨⟨Z162,(R u85 Z1166 85),(R u101 Z2000 101),Z3052⟩,⟨Z463,Z1431,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3493⟩,⟨(R Z614 u108 108),Z1547,Z2425,Z3820⟩,⟨(R (R Z962 u17 17) u27 27),Z1808,(R Z2803 u117 117),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4076,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1036,(R Z1866 u108 108),Z2852⟩,⟨(R Z272 u5 5),Z1202,Z2044,Z3158⟩,⟨Z491,(R u21 Z1462 21),(R u101 Z2322 101),Z3601⟩,⟨Z698,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R (R u114 Z2592 114) u122 122),Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1078 21),(R u37 Z1908 37),(R Z2908 u116 116)⟩,⟨Z359,Z1227,Z2062,(R Z3259 u128 128)⟩,⟨Z510,Z1507,(R u46 Z2348 46),Z3661⟩,⟨Z816,Z1749,(R Z2645 u116 116),Z3938⟩⟩,⟨⟨Z149,(R u21 Z1130 21),(R u37 Z1970 37),(R u121 Z2940 121)⟩,⟨(R Z429 u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2117,Z3357⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1533,(R u15 Z2395 15),Z3747⟩,⟨(R u114 Z922 114),Z1782,(R (R Z2774 u50 50) u53 53),Z4019⟩⟩,⟨⟨Z173,(R u85 Z1170 85),Z2017,(R (R (R Z3102 u108 108) u116 116) u122 122)⟩,⟨Z470,Z1435,Z2214,Z3500⟩,⟨(R u15 Z619 15),Z1553,(R u46 Z2437 46),Z3825⟩,⟨Z981,(R Z1813 u97 97),Z2813,(R (R Z4050 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4058 u27 27) u91 91),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z992,Z1822,(R Z2829 u53 53)⟩,⟨Z178,Z1189,Z2025,(R u57 Z3117 57)⟩,⟨Z475,Z1440,(R Z2221 u108 108),Z3519⟩,⟨Z650,(R u15 Z1563 15),(R (R Z2485 u110 110) u128 128),Z3871⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u116 116),(R u37 Z1873 37),Z2859⟩,⟨Z291,Z1214,Z2049,(R (R Z3206 u122 122) u128 128)⟩,⟨Z498,(R u85 Z1481 85),(R u46 Z2335 46),Z3613⟩,⟨(R Z720 u110 110),Z1653,Z2610,Z3918⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4132,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1102 u150 150),(R u101 Z1934 101),(R u57 Z2924 57)⟩,⟨Z400,(R u57 Z1245 57),(R u57 Z2074 57),Z3317⟩,⟨(R u15 Z519 15),Z1515,Z2382,Z3670⟩,⟨Z821,(R u114 Z1755 114),Z2655,Z3946⟩⟩,⟨⟨Z155,(R u21 Z1141 21),(R u101 Z1985 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z447 65),Z1326,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3412⟩,⟨Z597,Z1540,(R u15 Z2402 15),Z3773⟩,⟨(R u114 Z929 114),(R Z1791 u33 33),(R u114 Z2792 114),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4064 u27 27) u91 91),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z1013 u28 28) u148 148),(R (R Z1839 u44 44) u164 164),Z2839⟩,⟨Z182,Z1194,Z2031,(R u121 Z3132 121)⟩,⟨Z479,(R Z1445 u91 91),(R u46 (R u37 Z2281 37) 46),Z3525⟩,⟨(R (R Z670 u69 69) u79 79),Z1583,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3900⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4113,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1889 101),(R (R Z2881 u64 64) u184 184)⟩,⟨(R u15 Z308 15),Z1219,Z2053,Z3211⟩,⟨Z502,(R u85 Z1490 85),(R u46 Z2341 46),Z3639⟩,⟨(R u15 Z741 15),(R Z1657 u128 128),(R (R Z2618 u59 59) u179 179),Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u101 Z1941 101),(R u57 Z2928 57)⟩,⟨Z405,(R u121 Z1280 121),(R u121 Z2093 121),Z3322⟩,⟨Z542,Z1519,Z2387,Z3694⟩,⟨(R Z825 u79 79),Z1765,Z2665,Z3952⟩⟩,⟨⟨Z159,(R u85 Z1157 85),(R u101 Z1996 101),(R u121 Z3036 121)⟩,⟨Z459,(R Z1338 u122 122),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3449⟩,⟨Z605,Z1544,Z2414,Z3814⟩,⟨Z943,Z1799,(R u114 Z2796 114),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4070,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1020,Z1845,Z2849⟩,⟨Z186,Z1199,Z2035,(R u121 Z3144 121)⟩,⟨Z486,(R u21 Z1455 21),(R u101 Z2313 101),Z3557⟩,⟨(R u46 Z689 46),Z1608,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3906⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4120,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1905,Z2889⟩,⟨Z336,Z1223,Z2058,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z506,Z1503,(R u46 Z2345 46),Z3645⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1727,(R Z2642 u116 116),Z3931⟩⟩,⟨⟨⟨Z139,Z4163,Z139,Z139⟩,(R u85 Z1112 85),(R u37 Z1960 37),(R u121 Z2937 121)⟩,⟨(R u1 Z417 1),Z1294,(R u121 Z2106 121),Z3328⟩,⟨Z565,Z1529,(R u15 Z2391 15),Z3743⟩,⟨(R (R Z906 u17 17) u50 50),Z1773,Z2767,Z3960⟩⟩,⟨⟨Z163,(R u85 Z1167 85),Z2009,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨Z465,Z1432,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3495⟩,⟨(R Z615 u108 108),Z1548,(R Z2432 u79 79),Z3821⟩,⟨Z968,Z1809,Z2806,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4077,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1037 u116 116),(R Z1867 u116 116),(R Z2853 u117 117)⟩,⟨Z284,Z1203,Z2045,(R u46 Z3168 46)⟩,⟨Z492,(R u21 Z1464 21),(R Z2325 u110 110),Z3602⟩,⟨Z700,(R (R (R Z1630 u16 16) u64 64) u160 160),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3911⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4124,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u46 (R u37 Z1910 37) 46),(R Z2909 u128 128)⟩,⟨Z360,Z1228,Z2063,(R Z3260 u128 128)⟩,⟨Z512,Z1511,(R u46 Z2349 46),Z3663⟩,⟨Z817,(R u114 Z1750 114),Z2646,Z3939⟩⟩,⟨⟨Z150,(R u21 Z1131 21),(R u37 Z1971 37),(R u121 Z2941 121)⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u46 Z2124 46),Z3375⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),Z1536,(R u15 Z2398 15),Z3749⟩,⟨Z923,Z1784,(R (R Z2776 u50 50) u53 53),Z4022⟩⟩,⟨⟨Z174,(R u85 Z1171 85),Z2019,(R (R (R (R Z3104 u108 108) u116 116) u122 122) u128 128)⟩,⟨Z471,Z1436,(R Z2217 u108 108),Z3501⟩,⟨(R u15 Z621 15),(R u15 Z1556 15),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3854⟩,⟨(R (R Z983 u81 81) u91 91),(R Z1814 u97 97),Z2814,(R (R Z4053 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
