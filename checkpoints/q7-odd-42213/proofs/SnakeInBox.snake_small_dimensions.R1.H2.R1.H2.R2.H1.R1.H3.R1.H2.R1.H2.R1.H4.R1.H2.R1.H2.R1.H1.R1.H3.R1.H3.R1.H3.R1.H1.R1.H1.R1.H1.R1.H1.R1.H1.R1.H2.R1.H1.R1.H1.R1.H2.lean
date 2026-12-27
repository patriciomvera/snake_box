import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (lf 57349) (lf 8707709976289488437388) (lf 6510223377) (lf 811059)) (node (lf 113809185431687) (lf 29140413874196) (lf 119311441764505) (lf 1157564758318907584)) (node (lf 10256777044238822162438) (lf 106115691405495) (lf 1843297) (lf 3326271)) (node (lf 123708011454609) (lf 4765294601) (lf 8121032805) (lf 131951596797976))) (node (node (lf 10000343173) (lf 16040452263) (lf 1728595) (lf 2056315)) (node (lf 3422740499) (lf 34088551759894) (lf 8255152219) (lf 3277077)) (node (lf 17593863946260) (lf 35738221944865) (lf 9445746397716005126304) (lf 3178833)) (node (lf 1026919682631049348) (lf 1794255) (lf 130307430383788) (lf 123157382692916))) (node (node (lf 10134560903) (lf 106114751783057) (lf 51132995624981) (lf 7248511036)) (node (lf 46732801155093) (lf 12819325083) (lf 53332555767885) (lf 3244321)) (node (lf 155037179789339) (lf 6778626117) (lf 486445941139210276) (lf 3309923)) (node (lf 11879637157) (lf 15906611405) (lf 140203907735759) (lf 125357211287616))) (node (node (lf 9739988966106397196292) (lf 3557187603) (lf 52232641372183) (lf 1153061709118423230)) (node (lf 117110136316053) (lf 106115557138605) (lf 53332690001999) (lf 3244331)) (node (lf 1318945) (lf 6912860231) (lf 131407143526599) (lf 105562780467216)) (node (lf 12483674284) (lf 16040714439) (lf 508967238012370992) (lf 136353804124246)))) (node (node (node (lf 1106053) (lf 7449485359) (lf 132506252353743) (lf 2056403)) (node (lf 44533509398537) (lf 103366241173668) (lf 136904298930389) (lf 3195139)) (node (lf 118207768879239) (lf 140200686117039) (lf 53332555735073) (lf 3293509)) (node (lf 55528894275589) (lf 7046995977) (lf 62129722662989) (lf 1490998))) (node (node (lf 13221601413) (lf 8781505959783715618958) (lf 6107619411) (lf 8523833435)) (node (lf 10403111059) (lf 104465887019158) (lf 6376087579) (lf 3211543)) (node (lf 88520954929301) (lf 35738154827808) (lf 6913040483) (lf 3277139)) (node (lf 1324087980348203014) (lf 6241787981) (lf 62129856897071) (lf 105565330604086))) (node (node (lf 11208351879) (lf 11879686289) (lf 46734747664404) (lf 69827176546398)) (node (lf 10182981059645083369476) (lf 1548349) (lf 12839366271999406669900) (lf 3178789)) (node (lf 119859250946194) (lf 6778560517) (lf 1062975421309026468) (lf 3309933)) (node (lf 96768164659336) (lf 6376005711) (lf 131407143362735) (lf 139650862661696))) (node (node (lf 9731907717) (lf 12282405043) (lf 51682885550102) (lf 141304358969569)) (node (lf 117110136283269) (lf 864795044787683500) (lf 69825364418639) (lf 3178801)) (node (lf 53330676293649) (lf 56630687948871) (lf 130857387704486) (lf 126453501706256)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 141303419363505) (lf 131956428636256)))) (node (node (node (lf 1089541) (lf 4228243471) (lf 123709085556881) (lf 1728691)) (node (lf 7674638247921714299016) (lf 103366241058964) (lf 1117015867454570708) (lf 3293443)) (node (lf 819738705199775878) (lf 1144019871287689398) (lf 53332488618016) (lf 3227975)) (node (lf 11611185285) (lf 57179973926920) (lf 7315693613) (lf 1835104))) (node (node (lf 1105927) (lf 35737416605713) (lf 14430150867) (lf 16846119099)) (node (lf 14161240211) (lf 4228358203) (lf 16846151899) (lf 3326231)) (node (lf 119307817394313) (lf 869299194305052832) (lf 1876069) (lf 3342685)) (node (lf 15503581351) (lf 7315628109) (lf 69826438291535) (lf 125356540198966))) (node (node (lf 13356032135) (lf 12953460881) (lf 990910679573217476) (lf 141304358985967)) (node (lf 12147925139) (lf 35738221977645) (lf 123709890928845) (lf 3326245)) (node (lf 14832607393) (lf 11953940565911115702276) (lf 61029808365639) (lf 3285391)) (node (lf 11812520072) (lf 5302181903) (lf 1974385) (lf 126458065109076))) (node (node (lf 9731940485) (lf 12282388627) (lf 122609976533143) (lf 141304358772929)) (node (lf 47830433718291) (lf 35738356211759) (lf 123710025195735) (lf 3326257)) (node (lf 12953329817) (lf 118211393151111) (lf 62129454243941) (lf 1245208)) (node (lf 11879686309) (lf 62128917192783) (lf 1085498367919390896) (lf 136354743648356)))) (node (node (node (lf 2483200005) (lf 12819243183) (lf 1008921229322190992) (lf 2097401)) (node (lf 1204243) (lf 34638307581975) (lf 1117015867454554264) (lf 3178761)) (node (lf 18143619768341) (lf 1581121) (lf 141302345441441) (lf 3244363)) (node (lf 15369281669) (lf 745551) (lf 132507057823917) (lf 2031736))) (node (node (lf 2617434119) (lf 11216124826914795126800) (lf 14430134419) (lf 7315628093)) (node (lf 46730922074131) (lf 12819341499) (lf 1810525) (lf 3293467)) (node (lf 972861642219094152) (lf 1153027620231053472) (lf 59930162274341) (lf 3318163)) (node (lf 127005875364007) (lf 14027432077) (lf 13503584176538181550126) (lf 139650191573046))) (node (node (lf 1677795335) (lf 8855301943827497320592) (lf 990910679573102740) (lf 140204578693311)) (node (lf 12147957909) (lf 11658630518499585720364) (lf 1008927827197329612) (lf 3309863)) (node (lf 990879889287708812) (lf 116561924366468) (lf 495453140528414790) (lf 3219847)) (node (lf 163831125229612) (lf 14027448519) (lf 62129722695729) (lf 123159664394326))) (node (node (lf 13758472325) (lf 33538661834773) (lf 999917878962077846) (lf 141303419248833)) (node (lf 47832446984211) (lf 69823216672815) (lf 140202833862863) (lf 3211583)) (node (lf 15101075617) (lf 126457663250566) (lf 7584161895) (lf 117657945423896)) (node (lf 11611185293) (lf 5436448785) (lf 1007715) (lf 139653412798566))))) (node (node (node (node (lf 155653) (lf 1433647) (lf 7583965201) (lf 679987)) (node (lf 113811198713999) (lf 270245118056103956) (lf 136904298930391) (lf 1157561459784024256)) (node (lf 100615582834835) (lf 140200686117051) (lf 53332690051153) (lf 3350935)) (node (lf 1351717) (lf 5436399625) (lf 8121098345) (lf 136349643374616))) (node (node (lf 11074084997) (lf 12819226767) (lf 5839167571) (lf 1040507)) (node (lf 3025491222364862709779) (lf 100617327796375) (lf 6241869851) (lf 3293461)) (node (lf 13745371906056) (lf 35738289143856) (lf 9445746397715736690848) (lf 3293521)) (node (lf 1368103) (lf 14631420108) (lf 1957999) (lf 125356405981236))) (node (node (lf 11208302727) (lf 132504104607919) (lf 51132995510293) (lf 2089087)) (node (lf 46732801122309) (lf 12550824091) (lf 6510321749) (lf 3277089)) (node (lf 12550627475) (lf 5167947781) (lf 129757741859012) (lf 3342691)) (node (lf 11208532105) (lf 15906480269) (lf 140203907735727) (lf 126456722931776))) (node (node (lf 9731907719) (lf 3959873587) (lf 51682885648454) (lf 1153061708313116862)) (node (lf 12147925125) (lf 12953559221) (lf 69825498701911) (lf 3260715)) (node (lf 35736342700049) (lf 6912925767) (lf 127008828350631) (lf 116557896908816)) (node (lf 1417261) (lf 13893165199) (lf 508966138500743216) (lf 139652339056726)))) (node (node (node (lf 1204357) (lf 4228243495) (lf 123709085573265) (lf 2056371)) (node (lf 97316510998665) (lf 103366241173652) (lf 123709622493337) (lf 3227907)) (node (lf 118209782161559) (lf 140200551866551) (lf 53332622934096) (lf 3342661)) (node (lf 1315079681447600132) (lf 57179973926980) (lf 7584194637) (lf 1572928))) (node (node (lf 11074183301) (lf 1450033) (lf 5839151123) (lf 8523833403)) (node (lf 12013723795) (lf 100617260679318) (lf 14967087323) (lf 3227927)) (node (lf 119307280507029) (lf 141300197744829) (lf 194620404039779) (lf 3178845)) (node (lf 1324114368627269638) (lf 7315529805) (lf 69826572574799) (lf 116560447045686))) (node (node (lf 13355835527) (lf 16174686381) (lf 50583239688212) (lf 69827176546366)) (node (lf 10268876947) (lf 35738222026805) (lf 123709890978005) (lf 3195173)) (node (lf 10403094669) (lf 55531042086981) (lf 129757741613220) (lf 3342701)) (node (lf 11812520100) (lf 7449747535) (lf 140203773255855) (lf 117661971955796))) (node (node (lf 10268778629) (lf 12550840499) (lf 119311441748167) (lf 141304358969537)) (node (lf 7822230218758660702340) (lf 1564735) (lf 12913153249393756520526) (lf 3211569)) (node (lf 1297071879269580816) (lf 56630687883271) (lf 127008761233574) (lf 131951059927056)) (node (lf 4094009381) (lf 1712209) (lf 141303419347121) (lf 139653010145376)))) (node (node (node (lf 1409359877) (lf 7449600047) (lf 132505178579089) (lf 137454121795762)) (node (lf 7674638256168252850316) (lf 1499191) (lf 1008925627905638552) (lf 3318163)) (node (lf 963853893275631750) (lf 1144019871287689390) (lf 141302345490649) (lf 3293511)) (node (lf 15369347237) (lf 57179973910536) (lf 7315497005) (lf 1867876))) (node (node (lf 1543577607) (lf 62126769446957) (lf 14698586323) (lf 139654822838458)) (node (lf 7748434236364146507923) (lf 4094124083) (lf 14967070875) (lf 3195163)) (node (lf 720660063086346376) (lf 1153027620231151792) (lf 59930162520133) (lf 3211615)) (node (lf 12282290311) (lf 14027432133) (lf 69826438291503) (lf 126456051843126))) (node (node (lf 7305658333200028598407) (lf 16174817457) (lf 990910679573217428) (lf 141304358985951)) (node (lf 14295408787) (lf 4362575925) (lf 15101305045) (lf 3162407)) (node (lf 12684796045) (lf 125908377247941) (lf 61029808365607) (lf 3342703)) (node (lf 11812503688) (lf 7449862223) (lf 62129856946257) (lf 131955623329876))) (node (node (lf 95117487743109) (lf 12550824083) (lf 999917878962176198) (lf 141303956250849)) (node (lf 30238247673863) (lf 69823350956087) (lf 140202833862875) (lf 3227955)) (node (lf 15100813465) (lf 127007486173319) (lf 66527500755045) (lf 100065759117336)) (node (lf 12685025453) (lf 53331750412305) (lf 9445818464107209818288) (lf 139653278580836)))) (node (node (node (lf 4630683653) (lf 16040468655) (lf 1080978823360118928) (lf 17181909208)) (node (lf 1543675923) (lf 34088551858214) (lf 1794139) (lf 3211529)) (node (lf 13745439023113) (lf 35738356260913) (lf 9445746397716005191888) (lf 3260747)) (node (lf 99517413499013) (lf 181425459019852) (lf 132507057627309) (lf 2080894))) (node (node (lf 4764917767) (lf 12953460911) (lf 14698569875) (lf 8188166236)) (node (lf 46732801122323) (lf 12685107379) (lf 53332555817045) (lf 3326235)) (node (lf 972865490711134344) (lf 1153027620096835744) (lf 486445941139456068) (lf 3342687)) (node (lf 127005338427527) (lf 14832738501) (lf 140203907735783) (lf 116561118134336))) (node (node (lf 1140924421) (lf 1466419) (lf 1761367) (lf 140203773386943)) (node (lf 14295441557) (lf 106115557187765) (lf 1826911) (lf 3326247)) (node (lf 990895282853200012) (lf 125358017388676) (lf 495453140528414758) (lf 83572547584016)) (node (lf 1433773) (lf 16040730831) (lf 62129722499121) (lf 125358687682646))) (node (node (lf 13758734477) (lf 33538661720085) (lf 999917328870719638) (lf 1157564758855909600)) (node (lf 47832446984199) (lf 11732417495893935570990) (lf 140202699612375) (lf 3244351)) (node (lf 106113677861009) (lf 126458200121478) (lf 8121032807) (lf 123155503644696)) (node (lf 15906218149) (lf 62128917192781) (lf 1007699) (lf 136355548954736))))) (node (node (node (node (lf 155655) (lf 3288719399) (lf 62128917192721) (lf 67076786634802)) (node (lf 113261375774854) (lf 32988905898004) (lf 123709622509721) (lf 3162371)) (node (lf 118207768879251) (lf 106115691372719) (lf 53332690051105) (lf 3178821)) (node (lf 29140078338053) (lf 7047094341) (lf 1941613) (lf 139648178307096))) (node (node (lf 13221568645) (lf 16040583343) (lf 6107603027) (lf 1007707)) (node (lf 10134659219) (lf 105015642742935) (lf 6376087635) (lf 3326229)) (node (lf 17593863946248) (lf 35738289143840) (lf 9445746396616225063072) (lf 3162451)) (node (lf 56628540203047) (lf 1679437) (lf 69826572574823) (lf 131953475846196))) (node (node (lf 13355786375) (lf 132503030849681) (lf 50583239802948) (lf 69827243532351)) (node (lf 10182836929063844724740) (lf 16845856923) (lf 6510321741) (lf 3293473)) (node (lf 14698111123) (lf 6778691653) (lf 129757741858980) (lf 3178861)) (node (lf 11879637129) (lf 1695823) (lf 140203773452495) (lf 131954281152576))) (node (node (lf 10268778631) (lf 3691405331) (lf 51682885648406) (lf 1148555359906676926)) (node (lf 14295408773) (lf 12953559213) (lf 69825498701903) (lf 3309867)) (node (lf 53328528744465) (lf 5839052807) (lf 131407143297191) (lf 117657408552976)) (node (lf 3288703013) (lf 16040845519) (lf 141303419363565) (lf 125359358771296)))) (node (node (node (lf 1204359) (lf 3154436111) (lf 132505178595473) (lf 1859795)) (node (lf 6493974569610265067656) (lf 99517749035156) (lf 136903762026649) (lf 3252619)) (node (lf 118209782145171) (lf 140200551833775) (lf 53332622934048) (lf 3162439)) (node (lf 1315106069726666756) (lf 43985163288584) (lf 7584194605) (lf 1736788))) (node (node (lf 13221666949) (lf 62126769446959) (lf 6107586579) (lf 17114816731)) (node (lf 14161207443) (lf 104465886920854) (lf 16846135515) (lf 3277079)) (node (lf 119307817394327) (lf 141300197744817) (lf 15504023779) (lf 3244381)) (node (lf 12282355879) (lf 6241755205) (lf 69826572574767) (lf 117659958689846))) (node (node (lf 11208417415) (lf 106114751766673) (lf 121510599237829) (lf 69827176415294)) (node (lf 99516071190675) (lf 4362575931) (lf 15101305051) (lf 3227941)) (node (lf 14832607387) (lf 46734412128261) (lf 1892455) (lf 3211631)) (node (lf 96768164659336) (lf 6375989319) (lf 1080995317645164718) (lf 123159530176596))) (node (node (lf 10268844169) (lf 12148170899) (lf 122610110881991) (lf 141304358904033)) (node (lf 1237015) (lf 35738356244535) (lf 12913288357932669026382) (lf 3244337)) (node (lf 1297089473536073744) (lf 12027736550504854511622) (lf 130857387475110) (lf 136349106503696)) (node (lf 7315234853) (lf 6510223439) (lf 1153054011731837136) (lf 126459138850916)))) (node (node (node (lf 2483101701) (lf 4058562945784431820814) (lf 132506252353681) (lf 2039929)) (node (lf 7674638256168252850312) (lf 34638307680295) (lf 1117012018962530456) (lf 3326211)) (node (lf 963870385950048390) (lf 1144019871287656622) (lf 123710025179297) (lf 3162443)) (node (lf 12148056197) (lf 647245) (lf 13429734148748914294828) (lf 1884262))) (node (node (lf 2617319431) (lf 62126769446929) (lf 14295916691) (lf 8255283293)) (node (lf 1220629) (lf 4228341811) (lf 16846119067) (lf 3244315)) (node (lf 7969714099905612644488) (lf 1153027620231151776) (lf 59930162520101) (lf 3244383)) (node (lf 15503646887) (lf 14832771277) (lf 13503521126143398363182) (lf 131953610063926))) (node (node (lf 1122313) (lf 16174686353) (lf 972894631594852500) (lf 141304358887615)) (node (lf 117110136283283) (lf 4362575917) (lf 15101305037) (lf 3211559)) (node (lf 14832607373) (lf 117111747289221) (lf 56631493189671) (lf 3252619)) (node (lf 385069) (lf 7449731087) (lf 62129856946225) (lf 136353669906516))) (node (node (lf 11611021453) (lf 837769598330101906) (lf 999917878962176150) (lf 141303956250817)) (node (lf 47830433718279) (lf 69823350956079) (lf 123710025162959) (lf 3309875)) (node (lf 12953329809) (lf 127008023044231) (lf 7047274597) (lf 105563317338136)) (node (lf 15906250925) (lf 6510223437) (lf 1153054011731607728) (lf 131956831289446)))) (node (node (node (lf 4630814725) (lf 12819226791) (lf 1080987069898670224) (lf 2040024)) (node (lf 3422724115) (lf 34088551858198) (lf 6376104027) (lf 3178773)) (node (lf 18143619768329) (lf 35738356260897) (lf 8302034753247350751392) (lf 3293515)) (node (lf 125906229502117) (lf 1695949) (lf 130307497500845) (lf 100067638165556))) (node (node (lf 4765048839) (lf 11879702673) (lf 981902380739747986) (lf 8188166204)) (node (lf 29138736029701) (lf 12685107355) (lf 6510321755) (lf 3178785)) (node (lf 972865490711117960) (lf 1613893) (lf 486445941139456036) (lf 3162467)) (node (lf 127005875298439) (lf 15906480325) (lf 132507192058063) (lf 117660629778496))) (node (node (lf 1677795333) (lf 3691421747) (lf 52232641470535) (lf 1153061709118554334)) (node (lf 99516071190661) (lf 12953559227) (lf 53332690034775) (lf 3162411)) (node (lf 990895282450497676) (lf 1630279) (lf 468430992672604198) (lf 1179664)) (node (lf 1532077) (lf 14027448463) (lf 508967238281003088) (lf 126458199326806))) (node (node (lf 918828891648401540) (lf 32988906012708) (lf 123709622509781) (lf 1157564758855909568)) (node (lf 10256632912558071889926) (lf 11732696719620923932718) (lf 140202699579599) (lf 3277119)) (node (lf 123705863905425) (lf 5436399685) (lf 66528037642341) (lf 125354526933016)) (node (lf 15906349229) (lf 53331750395921) (lf 1007667) (lf 139654083887216))))) (node (node (node (node (lf 141838207991812) (lf 4228259887) (lf 101553901350691461298487312) (lf 2056419)) (node (lf 26940249612297) (lf 103915996881045) (lf 136903762043033) (lf 3187075)) (node (lf 100615582834823) (lf 140200686117047) (lf 53332689952801) (lf 3227973)) (node (lf 55528894341157) (lf 5436383241) (lf 7584194661) (lf 1474612))) (node (node (lf 11074117765) (lf 16040452239) (lf 5704933395) (lf 1007675)) (node (lf 12013707411) (lf 104465887019174) (lf 8255168603) (lf 3162391)) (node (lf 17593863929864) (lf 35738289045536) (lf 1859683) (lf 3227987)) (node (lf 56628540137479) (lf 5436448837) (lf 62129856897103) (lf 139650057355316))) (node (node (lf 10134610055) (lf 12953460909) (lf 50583239802900) (lf 69826438225983)) (node (lf 10182981044251920580612) (lf 9224227824150620029082) (lf 6241820749) (lf 3326241)) (node (lf 14698373275) (lf 5704818693) (lf 125909249589412) (lf 3244397)) (node (lf 11879620745) (lf 5436465223) (lf 140203773452463) (lf 136352327729216))) (node (node (lf 84122371432581) (lf 11289668611578937106450) (lf 47834259308566) (lf 141304358969585)) (node (lf 14295670933) (lf 12685058221) (lf 69825364451415) (lf 3326251)) (node (lf 53330676293657) (lf 6912794631) (lf 130857387704518) (lf 125353990062096)) (node (lf 4094042157) (lf 16040714383) (lf 132507192107185) (lf 126458870415456)))) (node (node (node (lf 9798992004) (lf 7449468967) (lf 132506252353741) (lf 1859763)) (node (lf 7674566190327676371080) (lf 846776247694688404) (lf 136904298930329) (lf 3260675)) (node (lf 118209782145159) (lf 864796144299327662) (lf 53332622835744) (lf 3211591)) (node (lf 12148121765) (lf 57179302821896) (lf 7315693645) (lf 1753174))) (node (node (lf 13221798021) (lf 62125695688721) (lf 12470404365078758055954) (lf 17114816699)) (node (lf 12013756563) (lf 855784546461073558) (lf 14832853147) (lf 3293463)) (node (lf 119307280507017) (lf 141300197744801) (lf 15436906723) (lf 3293533)) (node (lf 11745419399) (lf 7315497029) (lf 62129856700463) (lf 123157516910646))) (node (node (lf 13355901063) (lf 132504104607917) (lf 119311307415701) (lf 69826371108926)) (node (lf 117108257235091) (lf 4094124085) (lf 14832853205) (lf 3309861)) (node (lf 12684894349) (lf 55531042021381) (lf 61029942616135) (lf 3244399)) (node (lf 11141415048) (lf 7449731143) (lf 1144046262788145326) (lf 125358553464916))) (node (node (lf 684626317392527492) (lf 12550856883) (lf 119311441649815) (lf 141304358904001)) (node (lf 30238247673875) (lf 69823350956091) (lf 12913288357382577635406) (lf 3309873)) (node (lf 10805780625) (lf 127008023109831) (lf 1071983720075411622) (lf 139647641436176)) (node (lf 7315365933) (lf 7583965263) (lf 1153054011731837104) (lf 131956697071716)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 1080987069898670284) (lf 17181909208)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 1117015867454570648) (lf 3350935)) (node (lf 1253401) (lf 1144019321196298414) (lf 141302345441489) (lf 3195211)) (node (lf 15369412773) (lf 745549) (lf 132507057823949) (lf 1966192))) (node (node (lf 4764803079) (lf 11215908654132681342992) (lf 14698602707) (lf 8255152189)) (node (lf 29138736029715) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 3277083)) (node (lf 972865490711134356) (lf 9445602264933595480224) (lf 55531981545509) (lf 3293535)) (node (lf 15503515783) (lf 15906513101) (lf 13503584177088541343790) (lf 136351656640566))) (node (node (lf 1140924423) (lf 132504104607889) (lf 990909030104334484) (lf 140204578824383)) (node (lf 10268876933) (lf 4094074925) (lf 14832804045) (lf 3227943)) (node (lf 846764701211852940) (lf 125908377182341) (lf 61029808136231) (lf 3187075)) (node (lf 483373) (lf 4058707078566841466894) (lf 62129722695761) (lf 139652204838996))) (node (node (lf 13758505101) (lf 1482805) (lf 972895731106496662) (lf 141303956119745)) (node (lf 47832447000599) (lf 69823216705591) (lf 140202833862871) (lf 3178813)) (node (lf 15100813457) (lf 117661570228358) (lf 66528037642343) (lf 116558433779736)) (node (lf 12684992677) (lf 7583965261) (lf 1153054011597390000) (lf 136354877866086)))) (node (node (node (lf 9463472261) (lf 11745419407) (lf 1080987069898653840) (lf 17181909208)) (node (lf 1812127763) (lf 30239925518358) (lf 6241869907) (lf 3227925)) (node (lf 18143619751945) (lf 35738356162593) (lf 9445746397716005191840) (lf 3342667)) (node (lf 125906229436549) (lf 1794253) (lf 131957301805228) (lf 105565196386356))) (node (node (lf 9597689991) (lf 16174686383) (lf 1744981) (lf 8188035132)) (node (lf 46730922074117) (lf 16845873339) (lf 6241869909) (lf 3211553)) (node (lf 155037179535378) (lf 5704884293) (lf 468429893160960036) (lf 3228003)) (node (lf 1035927981531652230) (lf 13758931085) (lf 132507192058031) (lf 123158187999296))) (node (node (lf 1677860873) (lf 3959857203) (lf 52232641470487) (lf 1153061709118554302)) (node (lf 117108257235077) (lf 12685107381) (lf 69825498701915) (lf 3195179)) (node (lf 990895282853150860) (lf 5839118407) (lf 495453140528185382) (lf 100065222246416)) (node (lf 1532079) (lf 14966972615) (lf 508967238281003056) (lf 131955757547606))) (node (node (lf 96216999387271) (lf 32988906012692) (lf 136903762043093) (lf 1157564758855778496)) (node (lf 10256777027746147745798) (lf 11732696719070832541742) (lf 1144037465621479630) (lf 3309887)) (node (lf 123708011454617) (lf 7047012421) (lf 7584161893) (lf 126454038577176)) (node (lf 15906218125) (lf 7584096337) (lf 811091) (lf 139654620758136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa42400c36308c5 0x66e071819b05ce 0xa42401c2690551 0x1932402c0e3032a) (w 0x108c23248078c46 0x7dc0fc81569013 0x18ec2fd84449017 0xd142bf8540901b)) (q (w 0xc240f0480f8b0e 0x17ec32643038606 0x204e060827e9023 0x13f4239481584ba) (w 0x20660608120902f 0x1a1c40dc6c90319 0x15a240ec0070d0a 0x3dc090481f8c1e))) (q (q (w 0x208e2d2864a9043 0x522412c6090cb9 0x209e0ac815f057a 0x1192414c5fd0539) (w 0x34c007482b8c06 0x1144229802d01a7 0x20be12e829c905b 0x3a418c423088d)) (q (w 0x1562419c0cd01ba 0x1d6438b48358a52 0x20e60bf8790906f 0x178241dc6710a3d) (w 0x17fc231483d8aee 0x21062ff853e907f 0x1922421c6230c91 0x211e23188458bf6)))) (q (q (q (w 0x192a424c4230891 0xbcc326484b8c46 0x1aca427c623109b 0x5c43c546b38eb2) (w 0x214e0c781e090a3 0x78242ac6a901fd 0x9741404857848e 0x844106829a90b3)) (q (w 0x846129833a841b 0x1aba42dc2eb064d 0x1ce438e46af8d26 0x21760ec839b0dca) (w 0xaaa42fc5c303c1 0x9b414548618366 0x3a432c0d510c7 0xf54423486781aa))) (q (q (w 0x94c19943d187a2 0x211e0c7829087ab 0x1b9e0ec86970dcd 0xaa2434c43108a5) (w 0x180429f486b860e 0x1aae3aa86aa90db 0xe8a437c5a50c9d 0xa2a438c4cf09ae)) (q (w 0x1a5c358487384d2 0x21d60f881e08d63 0x21de3c0857d0ef9 0x15b243cc271001d) (w 0xc2c0f0487b836a 0x21fe0b9879090fb 0xaaa440c6290c99 0x180c22448838c22))))) (q (q (q (q (w 0x1b9637281d8910b 0xe8a349c1e30d26 0x51425b48878776 0x92c0e941458876) (w 0x91c0c781d28877 0x222e12585f69113 0x22360848105001d 0x41c447c103001d)) (q (w 0x224e271850e9123 0x1ee244ac25303a1 0x21c441648979122 0x219e0748866905b) (w 0x18fa44cc5870c81 0xbcc14d489b8c46 0x87410b8330913b 0x35c065800e913f))) (q (q (w 0x228e06b813c9143 0x184a452c3bd0b3d 0x180c13f46318c62 0xe6c41b874c914f) (w 0x20b2455c5b51153 0x1441bb882d8862 0x22be2fe884c915b 0x167a458c7550d15)) (q (w 0x22ce2a1854703f6 0x167c0fa81fb03a5 0x1c458871883f7 0x161431e48b18736) (w 0x22de12e827c916b 0x14f245cc7550e31 0x9a414648bb8bf2 0x22fe2718462917b)))) (q (q (q (w 0xa6a460c2f3064d 0x97414d48c38c02 0x231e0cb8544918b 0x1a52464c21f0109) (w 0x9b405946958d2e 0x7d42f588a48d2f 0x65c2a281d30a8e 0x232e05a844a8bd7)) (q (w 0x9ac30982bf0511 0x23360e9824b03c2 0x1114467c5ff0a75 0x234e068800e91a3) (w 0x9bc30948d581c6 0x218e068886291af 0x78246cc805001e 0x108c23148db84de))) (q (q (w 0x237e311863a91bb 0x1122470c2f31189 0xc0419a48e38bfe 0x239e1a287c091cb) (w 0xcda474c2eb1189 0x161c3da48eb8592 0xffc28848ed8f62 0xf642cd83a291df)) (q (w 0x17b2478c5f50bde 0x1684479c5f503ea 0x18bc0f048f58bda 0x23e607b846891ef) (w 0x163431e48fb89c6 0x23fe2ea863c91fb 0x1112480c0ed0249 0xfac2884903868a)))))) (q (q (q (q (q (w 0x241e2c2863a920b 0xb4c40a49098a8a 0x2436169863e9217 0x762487c6230986) (w 0x1a2c34686e18dc2 0x1a2c0034911800e 0x17ec223468b8d1a 0x111a346c4c30c76)) (q (w 0x18c2489c2810c06 0xd143d14631886e 0x245e3738752922b 0x1c3a687590d11) (w 0x192c07984e50b6a 0x1ec248cc2a1109a 0xebc31d491b868a 0x192c1048326923b))) (q (q (w 0x188c22380bf1232 0x3bc2e881670986 0x68c14d86030542 0x140432183190d02) (w 0x247e0da891a9233 0x151c0cb81b50f39 0xcf42a68919123e 0x246631184c3121a)) (q (w 0x247e0dc88db0551 0x11bc48f81970f39 0x150c2cc861d0a8e 0x187248fc33d0ac6) (w 0x245448d880308de 0x246417582f3123e 0x130c3118563121a 0x140432183190d02)))) (q (q (q (w 0x24661348288922b 0xbcc14d86030889 0x24540d181b50f3a 0x245631184c3121a) (w 0x7060e081c51199 0x2014466c26d001d 0x24142f8491f8516 0x59c0d884c30382)) (q (w 0x159448a861d08d6 0x190c18c86810ac6 0x6c40f041c18a02 0x241617382df08d7) (w 0x18643b889070381 0x1e920e0c4c30c46 0x1e8c3cf85870cea 0x2456175864a8f47))) (q (q (w 0x150a490c0c110b1 0x248e2618623120e 0x130c3c380c10895 0x18ea491c923067a) (w 0xd143c949258b0e 0x304494c44b124f 0x239c225492b8986 0x24ac3d1863a91cf)) (q (w 0x130c31185631246 0x7060e086190ee2 0x943d1c3bd06b1 0x17ac2a285471247) (w 0x10fc2b1892b832e 0x9fa496c1c10c32 0xb4c060892f8bfa 0x97413f490d921a))))) (q (q (q (q (w 0x112a499c2d31263 0x184a49ac547067a 0x78421c862f04e6 0x24d40cc8193001e) (w 0x24de02885010d02 0x243449b86670f91 0x1e9249bc4c30182 0x1e9c0b3866711de)) (q (w 0x24de26189370f3e 0x30449a81831225 0x6c449b866b0f4e 0x1dc42b1892d1256) (w 0x24ae30c84c3087e 0x1fcc496c3450895 0x24de1ff838a926b 0x70449a866b11cd))) (q (q (w 0x1dc413b80c1121a 0x239e49586190986 0x59c49ac4c311dd 0x24ee2fc853a9273) (w 0xe6a49ec6750f15 0xb6c0f047198e32 0x24ac261892885b7 0xb9c16f81e09253)) (q (w 0x24fe0d8891f1257 0x24a405a80510382 0x24fe028893e8383 0x11144a0c5fb0c7d) (w 0x24fe05a893e9287 0x1e944a2c16711dd 0x1e9c33586670f3e 0x239c49481c1127e)))) (q (q (q (w 0x7063b886190986 0x1e7e1a2857f0715 0x1512473c1dd061d 0x940fd49298b3a) (w 0x251e015828a927f 0xa020fbc1f70515 0x2bc13a49498182 0x9d603a8200815f)) (q (w 0x19324a5c33d0891 0x1a14003494d8bfa 0x3dc23346858d0e 0xa2c01588d28d0f) (w 0x253e134892b1232 0xcc2056c0ad0c25 0x138c46e49518592 0x2556076846892a7))) (q (q (w 0x20c24abc6231249 0x1a1a4acc4c30182 0x231c476495b8846 0xb2446c48c78b0a) (w 0x1443ce88c70c82 0xd744ad84c30ac6 0x253a463c1b50cce 0x231c3d387b90372)) (q (w 0x22fc028835d12b6 0x1e3c4ac842306ba 0x7063b881c10c32 0x84c2da82ef122d) (w 0xa7a3d3c6490c9a 0x7043c648c784ba 0x2d425c84528383 0x257621a800e929f))))))) (q (q (q (q (q (q (w 0x257e2338603053d 0x119a4b0c3570a8d 0x3dc4af49638c06 0x6c449588d892bf) (w 0x2f409348d980a2 0x259e23f861c92cb 0x23ec3c749698382 0x25a61ae877112d2)) (q (w 0x1e224b5c05106ed 0x1d4049496992d2 0x25be2fe863e92db 0x11fc456497184fe) (w 0x1a4c47b48ad92d6 0x12f41cd81b10e3a 0x1994310863f098a 0x231417582f105da))) (q (q (w 0xf1416985650346 0x257c3f1469387be 0x22b41b7869312d7 0x25a40e081a306ba) (w 0x257a349c7710f12 0x25ce3b881a306ba 0x1ef41b7847f1059 0x704028869312e6)) (q (w 0xdbc4b546938f12 0x1dc40d1835d115a 0x1e24349866b0382 0xd5c22c41c192d2) (w 0x10d413886128d27 0x22b6271850c905b 0x23640da81c10f0d 0x23660da87a88383)))) (q (q (q (w 0x105a0e0c1c10c31 0x25a6046809500ee 0x18724b5c067011d 0x121c30e4973891a) (w 0x25de036809492eb 0x1e3a4bcc89b0f35 0x245c2da497b92ea 0xd744a9897a92fb)) (q (w 0x25cc3c6497f8382 0x25fc4c1c1c11303 0x2616218847492ff 0x261e16282c30c25) (w 0x26262c682d70c79 0x1cca4bfc97f0f35 0x13bc41bc39b106e 0x262e10f808c89df))) (q (q (w 0xba24c6c07112d5 0x5640f982bd857a 0x2b2174c09302be 0x78447b813304e6) (w 0x1d44bb82170116 0x22844c6800f05d2 0x584045c66b04ee 0xba6035800e815b)) (q (w 0xf8c26c80ad0eb9 0xddc1ce83a107b2 0x5a421f850100a2 0x2b62b181c112fe) (w 0x22a4bbc0ed08cd 0x5bc1f183d900a2 0xddc1ce83a109b2 0x25fc21f850100a2))))) (q (q (q (q (w 0x1d72045c5630382 0x1e5c2618511080a 0x25fc33380ad0116 0x260c4bf866b0f16) (w 0x2b61ff850a8117 0x1e1c0e089750115 0x1016271879a8117 0x22a16dc2e105b5)) (q (w 0x22c419891f120a 0x22e30c81c100a2 0x18720e0c3bd0a89 0xb4c19444d9891e) (w 0x20ce21884548ac7 0x18643cd86690f21 0xedc2f7491f8116 0x17fc2ac497f8bea))) (q (q (w 0xc0a4c7c4671307 0x264619a833b049a 0x100c1c8499385c6 0x265e2d28648932b) (w 0x18624ccc4890c35 0x774189499b8ce6 0x14b42b5499d83b6 0x2c0048112933f)) (q (w 0x268e2e381e09343 0x24624d2c4f508e5 0x11ca4a3c269128e 0x11da4d3c43709e2) (w 0x3a4d4c10d0872 0x7c414849ab821a 0x13dc33049ad8676 0x145423b49af860e)))) (q (q (q (w 0xb940f0451588f6 0xcf42a449b185ba 0x26d6294855a9367 0xaaa4dbc1790675) (w 0xa424dcc04f00a2 0xf842e749bb8306 0x16c42d9885c937b 0x27062ff855c937f)) (q (w 0x4ea4e1c52d0ad1 0x16944da49c58086 0x4f4011828c938f 0x90c19c49c981ba) (w 0xcec18289b09397 0x26c447249cd8672 0x2734127824303c2 0x273e2fc855891cb))) (q (q (w 0x274620484f50a45 0x274e27884cd0a3d 0x15ba4eac5870c79 0xbac40349d786ba) (w 0x276e2c3854093b3 0x8409b49dd868a 0x12e422c49df8276 0x278e339861e93c3)) (q (w 0x119a4f2c1b9054d 0xd8c23449e79382 0x27ae18382a693d3 0xa424f6c47d1309) (w 0x26ea4f7c0210046 0x19c44d749f1816a 0x1f4c2d287d0935f 0x27d61b187de93e7)))))) (q (q (q (q (q (w 0x21d24fbc36308cd 0x1142b548758432 0x27ee070845493f3 0xa224fec6070cbd) (w 0xcf41c949ff8c1e 0x280e20183929403 0x27ea502c60f0519 0x1a540034a078862)) (q (w 0x28260de82aa8d2b 0x21f2505c2b90625 0x67c146487d861a 0x283e11082a6941b) (w 0x9a4401821d0555 0x282e4018a0b1423 0x11d20fbc1f70519 0x2408a4a1389ee))) (q (q (w 0xbac1564a158016 0x16942ef4a178346 0x26ee16489ba9433 0x178a50dc5a30cc9) (w 0x21f44014a1d8806 0x2886294855c943f 0x282c1454a2386c6 0x23dc32f4a0b84d2)) (q (w 0x10c024808c944b 0x28a602682a6944f 0x23da3adc4030eb5 0x182c32f4a2b8436) (w 0x28be2968566945b 0x23da518c02508a9 0x28ce33186610b86 0x22e61cd88b90e0d)))) (q (q (q (w 0x28d6170824f0675 0x456134826d0229 0x2ba024c0491191 0x120450340af8586) (w 0x23260b7898c8587 0x271a4c6c5751445 0x13a41e849c78ae2 0x1a46348800687a3)) (q (w 0x1a344c689000d 0x1b740ec40078d1e 0x1b7636f81d88d1f 0x99a0ecc6e303b1) (w 0x1bd413346df8de6 0x1b8e38a839a84cf 0xe6a379c7170735 0x1c741cd46f58e36))) (q (q (w 0xe6e38f839a8e2b 0x10ba38bc727085d 0x1c94217471b8e52 0x1c7639f852a885f) (w 0x14aa38fc7430a55 0x1cf429547258e82 0x1a9e3ab86a68a57 0x1c32369c7570da5)) (q (w 0x1d5c347470d8eae 0x1b8e3ab86e28d1f 0x14aa217c757085d 0x1d64365452b8eae) (w 0x1a263ac86888d97 0x1bca36ec7590db9 0x1d5434f46f38eb2 0x1b363aa86cc8d3f))))) (q (q (q (q (w 0x1c1a36bc7550dad 0x1d5438847078eaa 0x1b7e3aa86de8e23 0x1c7238bc7550e2d) (w 0x1d44003471d8eaa 0x7663a881d8800f 0x1a8a37ac7510de9 0x1ce435c46a38e72)) (q (w 0x1b1639c86c48d73 0x1c4a384c7390e11 0x1ce439147138e72 0x1c9e39c872e8e47) (w 0x1a42394c7390e6d 0x1ce438a46918e72 0x1c0638187008e2b 0x1aea368c7030da1))) (q (q (w 0x1c0c36d46bb8e06 0x1a9638186a48db7 0x1bc2363c7030d8d 0x16142a446f18e06) (w 0x12e430687038c82 0x2442397c45908aa 0x15aa39bc26104be 0x103c2f64739836a)) (q (w 0x86412c473d8b2e 0x65c136828c84b3 0x1d0643e82a88e7f 0x1d0e11a85871439) (w 0x1a2a3a8c5bb0bdd 0x11a4215875586ca 0xd143f9475788ca 0x281e11a83268eb3)))) (q (q (q (w 0xa32511c107001d 0x28e61348a37832a 0x1e4a51dc5810fe5 0x16043d84a3d8b02) (w 0x15cc2be87f4947f 0x290e0d9800e9483 0x291627c84090a35 0x73c153830b10e9)) (q (w 0x6d42dd881f03a2 0x28762c18a1c948f 0x28aa524c1b50ad1 0xc2419c4a2b83e6) (w 0x29362d1864a9497 0x18ea527c25b0539 0x22c2528c53d0bf2 0xe4a529c427084a))) (q (q (w 0x60c29f4a5587fe 0x111405a85ff0522 0x221413f4a578896 0x93412081e094b3) (w 0x296e077868a8483 0x220252ec2eb0661 0xfec1cd488189be 0x27c09f43f187e2)) (q (w 0x29862c485dc94bf 0x404531c0070d59 0x299e132829c94cb 0x12ec2224a6981de) (w 0x12ec26f850c94d7 0x1e24183879a94db 0x29c627d83a294df 0x1812539c6030539)))))))) (q (q (q (q (q (q (q (w 0x1c3504a758a66 0x14a42d285588d43 0x29e62fe829a94ef 0x144253dc5850bb9) (w 0x3cc52d4a7d87f6 0x29fe2d285dc94b7 0x56a540c1750eb9 0x130c2884a838292)) (q (w 0x2a1e31189d4950b 0xb6634786f705b1 0xcec19883070cf5 0xbf40ec86fc8def) (w 0x114a545c2b11513 0xa41ad4a8d816a 0x39c0af8457077e 0x2a46313863e951f))) (q (q (w 0x192a549c10f1355 0x29e454ac2070412 0x1c8253cc207040a 0xb8451947218dc6) (w 0x2a5e33783070666 0xa82378c6f10735 0x190254cc207040a 0xb345484a9b83ce)) (q (w 0xe9c49d863a953b 0x1a840644a9f8b1e 0x1a8601d855c8193 0x2a8610482051369) (w 0x2a8e1e683d30ab1 0x1bb2350c0390d41 0x16ec2fa46ed8d16 0x2a9e294853a954b)))) (q (q (q (w 0x2aa61d683b10a81 0x1932555c6e70e95 0x1a82556c2ef0c56 0x10c422b4aaf8a52) (w 0x2ace16483249563 0x139428783cb0c91 0x16440f3863c956b 0x2ae61778324956f)) (q (w 0x14d631a85350c09 0x32255dc93b0c79 0xbc0074abd8136 0x2b0631c8540957f) (w 0x2ada561c4010725 0x2a6a55bc5911176 0x16ec3414a9b83d2 0x115a562c6610cca))) (q (q (w 0x16d2563c43101ce 0x13943264ac98e9e 0x2b36315864a9597 0x203248ac5a31229) (w 0x1652567c3a70756 0x7bc568c7150e92 0x2b5616a891095a7 0x2ae256bc5bb0ad1)) (q (w 0xbd41934ab9859a 0x16fc0dc856895b3 0x2a5c1278a3295b7 0xbfa54bc66f060e) (w 0x181c33242ff8dfa 0x2b7e218847a95bb 0xa72570c4250889 0xc0c51948af915e))))) (q (q (q (q (w 0xc0c5124ae38cde 0x2896337824f0486 0x21ca572c349071d 0x11e2573c2e301ce) (w 0xeec1ad4ae986ba 0x354575c45308aa 0x16fc2b64aed8016 0x2bc619e838e95df)) (q (w 0x221e229888708a9 0x2bce27284df0e29 0x2bd627284df0e31 0x114a535c42514d5) (w 0x178a57bc43108fe 0x130c2864af98b0e 0x2bf61fe851095f7 0x11ea57fc60b0519))) (q (q (w 0x15aa580c0ed06ba 0x250a581c47b0c1a 0x2342582ca570592 0xa42583c4c30b0e) (w 0x264c3ae4b0985c6 0x9140494b0b8f36 0x2c36312863a848b 0x1732457c2f3115d)) (q (w 0x16943ca4b0f844a 0x2c4e21c800e9623 0x57a47ac5c111e9 0x24ac1454b1580ee) (w 0x199c30b4b1781ce 0x2c661ed85ce8c2f 0x2b0a58dc6f10471 0xf342874ac380be)))) (q (q (q (w 0x49258ec3ed0716 0xe0c0924b1f80b2 0x2c8e55083269643 0x2c961a0858f0a75) (w 0x2a8a593c3bd06b5 0x2a8c2874b298a52 0x163c1a5880c9657 0xbc40d2829a965b)) (q (w 0x2cc60d3829e965f 0x1b94370869114b6 0xf2c1e385589667 0x3a595cb2b166b) (w 0x16da59bc06300d2 0x7c0494b398e9a 0x16ec2f8401f812a 0x8c611883289677))) (q (q (w 0x190259ec1ad054d 0x13ec2394b3f8b0a 0x2d0e0f6818a9683 0x190c2b3891f0ad1) (w 0x2d16169863c923f 0xe8a5a3c3e106f1 0x2d2e2688b498996 0x11c41bb4b4d88a2)) (q (w 0x522238c04f07be 0x1ab407e4b4f8152 0x19d430f4b51800e 0x2d56200850e96a7) (w 0xbcc1924b5782ca 0x2d6e06c828a96b3 0xc525aec5a51085 0x186a188c31103be)))))) (q (q (q (q (q (w 0x161c2ef43158cd2 0xc0c17089ac96bf 0xd1458249ad8ce2 0x2d862c38aba960b) (w 0x16942af8a170c95 0x16ec5124b638c46 0x2d961a2838e944b 0x11dc27a804506f1)) (q (w 0x16142a54b6788ea 0x27e602189f896d3 0x2d8230dc66b0c35 0xb4c44c4b6b85a6) (w 0x2db608584749133 0x11da5b7c3ff0a1d 0xde25b8c10b1106 0xd842ac4b7387be))) (q (q (w 0xc0c19a4b758b4e 0x4f25bcca3516ef 0x151a5bdc1370082 0x27044004b7d940a) (w 0xbac07682ad0346 0xd8c2bd880713d2 0x16640ce85449383 0x159c0458568833b)) (q (w 0x2dfe29685448117 0x1862582c5811609 0x108c4004b818cce 0x283e1128a0e9707) (w 0x200a5c2c43108ed 0x22a514c2691452 0x3d434a4b878a5a 0xe6c3ab8b8981e2)))) (q (q (q (w 0xf441eb4b8b8e32 0xf5e2d5835f07a3 0x23da5c6c6cd0e31 0x21f43318661141e) (w 0x2e461a2853e971f 0x21a25c9c66b0cc1 0x17c5014b9588fa 0x265602f8994972f)) (q (w 0x14325ccc0e31419 0x23ba5cdc4bd09ba 0x2a6c1944b9d898a 0x12942234b9f85aa) (w 0x14b43094ba1893a 0x2e9608884749747 0x2e9e228802d08a5 0x2afa5d4c06b1145))) (q (q (w 0x2eae148828b04da 0x115a5d6c1670241 0x2ebe07382e31756 0x148247fc8ff0c95) (w 0x65c1484bb1882a 0x2ed62dd865c9767 0x198a03cc079104d 0x2ee62e08bb789f2)) (q (w 0x6325ddc5c50add 0x102c2914bbd8d9a 0x11d41ef8476977f 0x2f0e23f84749783) (w 0x11525e2c06d0265 0x7325e3c4530776 0x205a5e4c1830456 0x13f45e14bcb86de))))) (q (q (q (q (w 0x2f3e1698324979b 0x19825e8c5a30ab1 0x187a162c2c50582 0x2f4e247861f8cee) (w 0x2f56239804f08e9 0x2f52259c4b30291 0x278a5ebc43108fe 0x17c0924bd98906)) (q (w 0x1974587866097b7 0x2f76271884e961f 0x7425efc0b504fd 0x6dc2b44be180ca) (w 0x2f9603b882697c7 0x212a5f3c60917a9 0xb8c5d94be98b4a 0x2fb627b851a97d7))) (q (q (w 0x151a5f7c1ff0b3d 0xbcc1914bf18a5a 0x13cc31684b697e7 0x23f616a88fc97eb) (w 0x9745fbc2f30539 0x18125fdc0f717f3 0x100c2f04bfd8c46 0x7f42cf4bff846a)) (q (w 0x300e21b8bd49803 0x55a602c44f0519 0x60c2a54c0780e2 0x302e2e085f49813) (w 0x73a606c37908e5 0x130c2224c0f836e 0x38424088689823 0x304e21b847490d3)))) (q (q (q (w 0x16da60ac1b5039d 0x68c2ae4c17841e 0x306e18382ac9833 0xa3260ec1b50555) (w 0x1145b84c1f81c2 0xe7c27f4c218086 0x308e12d827e89ff 0x30960cb80cd0519)) (q (w 0x151a613c1971179 0x102447a444f889e 0xa7a47ac66d073a 0xdd45894c299056) (w 0x562589c47908ea 0x2442615c4d500ee 0x2cbc14f82ed0136 0x86c2e74c2d8536))) (q (q (w 0x215e11d8856985f 0x30c60d8823f03a1 0xe6a619c42308cd 0x15b261ac3b1093a) (w 0xbe442e4c378b76 0x83c0d44c3985ee 0x1ce261dc5590aba 0x161c29d4c3d8a5a)) (q (w 0x18ec1d6838a987f 0x143a620c58b07ee 0x2dd2621c391023a 0x5a43ae4b758af2) (w 0x311e0b38770988b 0x312605d80c30d29 0x1a5a625c4c31285 0x1fd2626c43501aa))))))) (q (q (q (q (q (q (w 0xa72627c57b0b06 0x30d2628c0f71056 0x9fc31e80190d2a 0x9fa629c27d0c7e) (w 0x10dc5a047378e6e 0x315616b863e9683 0x2d4262bc491026d 0xa1412e8261003a)) (q (w 0x11e262cc44304fe 0x1b8262dc10b090a 0x7b43204bbd977a 0x89c1f385cc98bb) (w 0xb5c62e827c98bf 0xa7c01e846698bb 0x108c4fb4c6181f6 0x31961828b3c98c7))) (q (q (w 0x27ea633c48f0629 0x12e444d49fb891a 0x28de0748a3698d3 0x73a635c10f10c1) (w 0x270a636c1950042 0x211423241b98372 0x270e610813a908b 0x11ea610c6110519)) (q (w 0xe2a2b0c6130ac2 0x1bd438d4c6f875e 0x31ce0c781ca98e3 0xce263ac58516fd) (w 0x19a430c4c7782fe 0x188c271864898f3 0x31f6335861898f7 0x144263fc4c31061)))) (q (q (q (w 0x6c45774c818802 0xb6c18189ca95df 0xdda4e5cb79146a 0x4ca51ac56907c2) (w 0x17725bcc10700ca 0x6440e94c838b46 0x321e2dd891e990b 0x29f2644c26f054d)) (q (w 0x18a43024a7d8982 0x323626189709917 0x2f0a5f7c3c317dd 0x19b45224bc38862) (w 0x28862b98a20948b 0x2f32557c573155d 0x5dc6154bcd8862 0x29de2b88a769857))) (q (q (w 0x2cb23a1c57f0e85 0x19bc4e54b2d898e 0x323e2be8c3e9397 0xf5a55bc1e5156d) (w 0xe7420e43d789d2 0x9b4612441d883e 0x2bb621a8aec883f 0x2b3a54fc3a9153d)) (q (w 0x138c4004acf898e 0xf5e1f783d6984b 0x324625d84c10735 0xa5c34a871f0c09) (w 0x201c1b2836301f2 0xd141a3846308ca 0xa5e21184450846 0x240a649c1890501))))) (q (q (q (q (w 0x19b45d84c958846 0x10ac07884669763 0x8e264cc363192f 0x230c2ad4c9b8dda) (w 0x3a461c209040e 0xd8c2ac4c9d80ca 0x48a650c529193f 0xe42af4ca381ee)) (q (w 0xd942d28467194b 0xe6c38a86950e4a 0x111a653c5ff07ae 0x3c42324ca98bfe) (w 0x1940d981ce9957 0x32be1b488b0995b 0x32c6379873309d9 0x17fc1a085890a75))) (q (q (w 0x3e4132829e9967 0x131c48e8444996b 0x18fc00d8ad4996f 0x31256ac447088a) (w 0xe4265cc6850d3a 0x32ee1af88dd0792 0x32f608280cd026d 0x1e3a65fc3630715)) (q (w 0x16043f74405880a 0x2dbc3cb4cc18b06 0x194632886129987 0x15ba45dc8bb13a9) (w 0x3ec65c49a39346 0x294a662c0f701f2 0x162c223844b068e 0x13542904cc78c72)))) (q (q (q (w 0x12942854cc9881e 0x83c2f04ccb893e 0x6d44f54ccd840a 0x1296252871a999f) (w 0x3fa38dc2d50c7d 0x3fe14e829b0072 0x3346020804508f1 0x334e31484e70c91)) (q (w 0x217266ac8290c95 0xe2a66bc4e709d2 0x97c4094cd98b02 0x104420583a29027) (w 0x336e30684568817 0x337628783a90a19 0x1d7a66fc3ed10b9 0x16c43fa4ce180da))) (q (q (w 0x1b640d54ce38b56 0x207c1554ce58d22 0x29262968a4899cf 0x6a2674c06d0275) (w 0x17820d4c6e10dae 0x19409d4ceb87fe 0x33be4488ced801e 0x26da5c8c5291721)) (q (w 0xbe446249b79362 0x43423a4cf1834a 0x8c0e54cf38872 0x1d6c3c04cf583a2) (w 0x5fc24285248eb7 0x7fc0fe815e99ef 0x33ee235856c99f3 0x33460848cd10269)))))) (q (q (q (q (q (w 0x132267ec10b1309 0x128c67fc6e30e56 0x9fc00c881c8947 0x1cc0464d0184fa) (w 0x1772120c0670482 0x340e2d586490792 0x1604224827b0a81 0xd7c2314d05868a)) (q (w 0x312438f4d0789d2 0x9f2684c36306ca 0xdd42b54d0b830e 0x26c65c4d0d836e) (w 0x138426e87189a1f 0x344e10485b49a23 0x1d0446dc1ad11b5 0x21f43324d15855a))) (q (q (w 0x346619f88b09a2f 0x97468dc0f70539 0x347e0da856e9a3b 0x2162690c04506ed) (w 0x42c1554d23816a 0x188c27182969a4b 0x4ec052813c852f 0x2d7e2d28b5e9a4f)) (q (w 0x2172694c0c10245 0xb3c3724d2b8b1a 0x34be32382a09a5b 0x15b2698c0df0279) (w 0x3dc6144d3386ba 0xabc1ae89549a6b 0xa7c301868692ab 0x34e606b81329a6f)))) (q (q (q (w 0x271269dc0f908c9 0x42c09d49c5809a 0x138c07b88ae9a7b 0x34fe4a6829a915f) (w 0x350607b8a730d0d 0xa9a6a1c88308e9 0x7bc29e4d4584d2 0xb443734d4783d6)) (q (w 0x15c45af4d498596 0x352e261890c96bf 0x279a42ac68910a9 0xc9a4f3c36b01f6) (w 0x12fc31d4d4d82ce 0x1441bc4d4f8c4a 0x354e0c1827c9aa3 0x18f26aac5a910b9))) (q (q (w 0xd144244d578c46 0x15e462184689ab3 0x2fa2621c3ff06c6 0x1a4436c4d5b85e6) (w 0x12f44df46d99876 0x357e0c182849abb 0x358640085ff193d 0xffc6b1c4e30a15)) (q (w 0x359e0608a589acb 0x178a6b4c0db026d 0x12c1bc4d6b87ee 0x35be1a284489adb) (w 0x17452d4d718182 0x2f405b8b329ae7 0x35de07781209aeb 0x27026bcc4c31609))))) (q (q (q (q (w 0x254413f49c189c6 0x35ee05b88b092a3 0x19226bec25f04f9 0x2af26bfc4e50b62) (w 0xd1452c4d818036 0x2abc3484d838182 0x361e27388b09b0b 0xd14570c4bf15c1)) (q (w 0x10a427384629b13 0x9845324d8b86c6 0x1c8639084069b1b 0xfd41c983ad0a21) (w 0x17402c86ec9b1f 0xbbc56646ed8472 0x364e10786e69b23 0x3656312849d0c75))) (q (q (w 0x365e40481191061 0x143428784bd07e1 0x189c167863c9b33 0x36760f3885c9b37) (w 0x323a6cfc04f06ed 0xc8a647c529068a 0x368e16a8da18466 0x36962f081e90bb9)) (q (w 0x34da6d3c167179d 0x36a607b8037006a 0x17726d5c6dd0da9 0x36b62c5863b0752) (w 0x36be1e483cd0715 0x36ac0d54db1867a 0xbd417786e49b57 0x36d64e788229b67)))) (q (q (q (w 0x1a4a6dbc423196d 0x68c150469381ca 0x36ee06c8c569b73 0x265c6dec5f90ab5) (w 0x137442e4dbf8b4a 0x2bf62628afc9b83 0x1a2a6e1c2130bc1 0xbb43704dc581f6)) (q (w 0x279e0d389e69b8f 0x372610582130ab5 0x178a531ca6301fd 0x5c46b44dcb83de) (w 0x21061a288409b9b 0x17826e7c0c30d15 0x343a6e8c3d30792 0xdac2334dd38076))) (q (q (w 0x18126eacb890d2a 0xf3c42144a18942 0x3766312863e9baf 0x36241cd4ddb897e) (w 0x164431e4ddd8d2a 0x378626a83a29bbf 0x189c31e4de3899a 0x379e0bc87909bcb)) (q (w 0x19926f4c2f30c95 0xe040914c839906 0x37ae211844908ce 0xbea6f6c2350bc5) (w 0x201c1588def8426 0x99a6f8c89b1086 0x36dc1cd42678d22 0x37ce27384e90c46))))))))) (q (q (q (q (q (q (q (q (w 0xa126fac1670a21 0x35c26fbc2d1030e 0xb546ef4df98846 0x37ee368871e9bbf) (w 0x22c26fec2cd1bc9 0x21ba6ffc34706be 0x15aa6dfcdbf142e 0xc140f04e01837a)) (q (w 0x380e15483058602 0x1772702c2690555 0xe6a703c3c7079e 0x34246454e098c52) (w 0x108c1a2833f1bfe 0xac43264d098176 0x16ec5174e0b8c56 0x383e38a87249c1b))) (q (q (w 0x1c62708c35f06c6 0x35f2709c4c7097e 0xebc3204d7d859e 0x118c00d8dd29c2b) (w 0x374e2118809088a 0x385e19f83651bfd 0xfc41cd83af0bc5 0x386e07c84669c33)) (q (w 0x2b5a70ec5bb0cbd 0x3f42334ad78a5a 0x1c1cd86ad079a 0x2ec06184231892) (w 0x299e07c8a668d5b 0xcd270fc0130725 0x1812710c17f135a 0x26c5a84e2384c6)))) (q (q (q (w 0xce410d82da9c4b 0x3886338817f1c42 0x312711c6271c45 0xe6c35289f70136) (w 0x20e43b84e278036 0x26b471086629c53 0x38861158330935b 0x1902715c2f10dc9)) (q (w 0x29d24ddca511376 0x30e465846358c6a 0xb8c0bc821094eb 0x38b613d86408423) (w 0x111c717c0c10f0d 0x111a718c4230ee2 0x8ec4d84e338182 0x26ee2c389ba9c6b))) (q (q (w 0xc0a71bc25d18c1 0x38e619c833b05c2 0x8ec12382db16ed 0xb941814b779c72) (w 0x29467168a509c73 0xcf43c9819716f9 0x2d45bec4231822 0x304664a8423088e)) (q (w 0x2dda716cbeb0fc9 0x2d46f38e2d0ce2 0x2ecc1708ae29c5b 0x2d45f587f29c77) (w 0x20c46088c951c5a 0x304611786e497d7 0xc0a716ce2f0ee1 0x38be19a833b048e))))) (q (q (q (q (w 0x15125f5cbeb1c59 0x20c271ec1930b32 0x15c1c84beb97d6 0x312470b816b00af) (w 0x38fe05d8e190d8e 0x272c0bf8e3b0fc9 0x182c2c28c829c77 0x281414685490656)) (q (w 0x2ddc3c981971766 0xcf447781610a0e 0x2d426d8423088a 0x19c40bf89ac8657) (w 0x111419e8702935b 0x65c5d98a050592 0x26b4211832b0fca 0x38ea195c4db016a))) (q (q (w 0x136c195879716fa 0x3174680432b816a 0x29bc12e89ad9c6e 0x5c419d83390592) (w 0x94c21187870176 0x2fac19587970cde 0xb3c3704b77992a 0x23143458d01199a)) (q (w 0xbac537825d1c6e 0x38fc1158a9b0662 0x6c4778161022e 0x2df605d8423088a) (w 0x1b1c641c22f02d5 0x189c1d7839b10ba 0x38fc31f86411536 0xb24211844511de)))) (q (q (q (w 0x141c3c3811716fa 0xcac27084dd11de 0xcae5bb8c9517d6 0x2a6e71786710f21) (w 0x3b409980550721 0x32c41e683c908ce 0x18fc32084a7075e 0x108c54d82c9088a)) (q (w 0x2fac05a832b02e2 0x64c2cc854a8657 0x2dde62e885c9537 0x2ecc50282c90e05) (w 0xcc1c84703832e 0x20c4195879a96fb 0x1b0464186e08657 0x320e43e8a3297d7))) (q (q (w 0xce2195c32b0f15 0x215a71dc30310ae 0x38fe19d83350602 0x182c135885f0cc9) (w 0x3906060877290bf 0x3ec54c4e438f3a 0xbc453383270d16 0x2a745cf86e49c8b)) (q (w 0x1a8461d4e459c8a 0xbc471381aa9c8f 0x3140028a67196a 0x1384688869f0dae) (w 0x632713c01b09ba 0x31743668e498a72 0xebc2fe8d1104fa 0x392e16986410c7e)))))) (q (q (q (q (q (w 0x1e74726c2d30c81 0x190418e88289c9f 0xdc2334e519b6e 0x2e45c481250d2a) (w 0x1df2729c42302ce 0xd2c1d38df50e06 0x394c3b84df5867a 0x13742708df50736)) (q (w 0x108c222801b016a 0x1e226fac32b1062 0x20c421184451c4e 0x37d408b82770656) (w 0x1c0e38187b09c4f 0x108c22283af1ca1 0x315c07687031ca3 0xd2c1d3851102c2))) (q (q (w 0x185422d843f1c4e 0xcf441880b50a02 0x37d4211832b088a 0x389e48187929beb) (w 0x2d42118df5184e 0x17f413e4df59062 0x37d472587869ca7 0x20c421184450036)) (q (w 0x1a1c3b84df58656 0x37d465883cd0f12 0xe042224e4b8846 0x1e4a1c0c42308ce) (w 0xc74150803d1bba 0x1dc405c8381024a 0x65c3c48cc508ce 0xcac31f82c90522)))) (q (q (q (w 0x111400d80b504ee 0x129c1cc88310846 0x14c448d43819c96 0xcf441880b50e06) (w 0x119a6eec423088a 0x6c13b83cd198a 0x392e4188423088a 0xf434782f10541)) (q (w 0x39560628cb90d3a 0x14cc2aa86e70e3d 0x299c65a860505e2 0x33142338e55013a) (w 0x32c42538d950e36 0xcac54e8ddd1c96 0x111400d82771bea 0xe0408b88310846))) (q (q (w 0x1cd43948e448703 0x6c66284ed1ca2 0x108c2228397072a 0xcf405a82770e06) (w 0xe0421184450696 0xe064188df50656 0xe5629c854b0f61 0x18fc2fe827d0306)) (q (w 0x1e7472782d30b0a 0xcac1c08445067a 0x14e468044a78846 0x39341698c5d04fa) (w 0x111c05d8e3704ba 0x1e1c299c423088a 0xe061958381094e 0x9f468081e50645))))) (q (q (q (q (w 0x1c0e2aa81aa894f 0x1c6e16582d10dc9 0x2d46138c950f25 0x1e823cec3811062) (w 0x38c23d0c77b0182 0x82c2af4ddd8f3a 0x3916729863e9c63 0x119a3cec79d0f0d)) (q (w 0x32c41e683c916fa 0xb4c1d78ddb0d5a 0x377408b879d1c9a 0xcac2118831088a) (w 0xcae1c082931bea 0x6b4007892b1009 0x1e761b284668703 0x1e926eec5290a7d))) (q (q (w 0x1df23d2c7810182 0x168c3314df58182 0x1e7607d879c9c97 0xcaa727c16f0eb9) (w 0x256c3c44e518986 0x127465883cd0ee2 0x3956728832b098e 0xcac24e84c71961)) (q (w 0x15465d4e579ca2 0x3b443f80d90266 0x394472b83cd1866 0xb341924cbb9caa) (w 0x39660cb8bf09cab 0x1e5272dce510f21 0xaac60e81a30abe 0xf341e98c3301da)))) (q (q (q (w 0xcac263849d1962 0x24ac4234e5d84d2 0x3972423c30d10fa 0xe0265dccbb1ca2) (w 0x211c40182a70206 0x5cc5bc80d904d2 0xf3472b438181b2 0x32ec3c3495b92b6)) (q (w 0xb741728e3a9977 0x78271dc6711c5e 0x38b2728c23f0496 0x3dc6f54e5784ee) (w 0x1cec62484489cbb 0x127465884ed075a 0x397e0bc878a8e77 0x396c72f8e3b0f15))) (q (q (w 0x14e40f6881a9cc3 0x17f400e863d0d0a 0x3c46b3827f050a 0x38ea731c0c101ea) (w 0x110c6d74e6582f2 0x18f42c283949ccf 0xa1419e85fd0306 0x32c4733844904fe)) (q (w 0x396c280849d0846 0x32ec169832b098e 0xdc39d43959cc2 0x1cee6d783930716) (w 0x180460e85590f29 0x3b4733827f04b6 0x32c41e683d308ce 0x396c280849d0846))))))) (q (q (q (q (q (q (w 0xb4c19584c7072a 0x206a1cace611976 0x316442c868505ae 0x1cec2218345068e) (w 0x131c24e8cb10792 0x32c41e6846701f2 0x108c71b8501093a 0x32ec1ca895b098e)) (q (w 0x1812195ce5b0656 0x65c48c43958e06 0xcae195879a8e07 0x2d4239dc5291875) (w 0x143400d803b1b2e 0x20c404d844508c6 0xcac26184231012 0x2d460618e2492b7))) (q (q (w 0x1dc462cc0f71011 0x365e6e984469977 0x256e1958cbb12b5 0x315a6e9c6d50e75) (w 0x20c405a850d02c2 0x140430a845b087e 0x345643e8d1498af 0x130c40480ed18ad)) (q (w 0x17ca4adc32b12b6 0x234c4234c578b86 0x200c15581b30336 0x3b43c482691a2a) (w 0x32ec3c3832b1012 0x45c6cb4e5b8656 0x21fc6dd4d978846 0x36ee30a845b087e)))) (q (q (q (w 0x16ec61b81c50be9 0x5cc3d983eb0266 0x19b41ae83630726 0x4cc2018ce0838b) (w 0x7141c981730f6a 0x110c68780130702 0x3b401d8117016a 0x24ac2e38566838b)) (q (w 0x65c5d987b3140a 0xd741c0891b06c6 0x218613488608703 0x71422480d90701) (w 0x70c50241c58846 0x1e542dd8567186e 0x4cc1ae879706c6 0x107c00741c381da))) (q (q (w 0x1b403587670703 0x70c4ed8a0300ca 0x45c2218d0f0032 0x3b409980550076) (w 0x70c6ff84488387 0x12fc263803b0846 0x21fc06c81c501f2 0x716115885a8387)) (q (w 0x118c07681c31b75 0x1e1c6cb88090846 0x70e195895b1cb6 0x2d4220fc95b0f21) (w 0x98470b485b822e 0x376c211827f0892 0x14cc1af8e1299c3 0x26c061868b10b6))))) (q (q (q (q (w 0x14ce01d82d319c2 0x72242dc2d11a15 0x379c71d4ce18082 0x107e20f895b0f16) (w 0x256e01d80c116a1 0xcac404842308c6 0x30f43c94d0f8386 0xd741b183450f2a)) (q (w 0x1e24211844908c6 0xcac65d832b1a1e 0x365e1388c1c9a1f 0xe8a6ddce130889) (w 0x14cc2314dff8822 0x70c687841f1012 0x70e3cd832b0846 0xc9a195c2691839))) (q (q (w 0x1ce220fc2f1045a 0x343e60e85338c1e 0x299c71dc20b0355 0xd1c1c74cb5996a) (w 0x39860da82a69cb7 0x13a427387550e31 0x1dc405f80b91b6e 0x37ca733c1c30c46)) (q (w 0x399c2338e699712 0x70c2118771017e 0x1e2438189269ccf 0x399c211844905c6) (w 0x249c72e8770924f 0x3a493c78b1cce 0x249c3c34e67814a 0x151416488b4924f)))) (q (q (q (w 0x191417c8394916b 0x37c21cac29d053e 0x2fc34586fb1c26 0x202401d809b0ee2) (w 0x118c3118649079e 0x249c65d84230386 0x18142a887249977 0x382c6f282b50c6a)) (q (w 0x37ba15ac6230c92 0x19241e787150dfe 0x385a31ac42308c6 0x1c5415a863501f2) (w 0x11242318649079e 0x20c440484c7097e 0x70c2118623100e 0x74231ac9271976))) (q (q (w 0x19e410849279ca2 0x1e4c1a289db0f2e 0xa445d981830f22 0x8460e184e305c6) (w 0x84265dce110c09 0x1e1c3c5863501b2 0x37960b886348423 0xb8c14881c70661)) (q (w 0x202417580ed0266 0x8446f281c3100e 0x1940e441c78c6a 0x3640e34211835e) (w 0x71e3c3878b0c6a 0xf40d586db1be5 0x33541508557041e 0xe3a31ac42308ce)))))) (q (q (q (q (q (w 0x37961a384490026 0x387a68cc3471a31 0xd342da844907ee 0x1b6c37986890ea6) (w 0x155c10781ab0daa 0x193c69f8629079e 0xec179884d01f2 0x70c404842308c6)) (q (w 0x2e405f86948357 0x14ec00c8b42869b 0x1df43bf85290a7e 0xd941a68d6e909b) (w 0x1dc43c48c270f26 0x108c0e184671be6 0x14b461d87b29687 0x1ec40cb85470a4e))) (q (q (w 0xd34224833d069e 0x108c6f98e690db6 0x1dcc07a84610386 0x1b444264c3b9686) (w 0x34fe05f8e68909b 0x1df46f983451099 0x309c0e18d3f0386 0x30ec5a180ed0656)) (q (w 0x1dfc557873a909b 0x309c3c9473b8efa 0x1cec734834f1a7f 0x21342248df30db6) (w 0x309c23081c30846 0x30ec5a180ed0656 0x70c17986348e77 0xa4450288b48c6b)))) (q (q (q (w 0x18d407b8770909b 0x2e2239dc73b038e 0xe6c3b88deb068e 0x13a42738831075a) (w 0x70c21180b50892 0x16b4325473b8e76 0xa9c48a856e916b 0x18142938795036a)) (q (w 0xcaa04ec269013a 0x3140088795111e 0x27dc3c48b79013a 0x45c311846706ba) (w 0x31204ec4e310fe 0x27404d80fd0002 0x37cc35886a50846 0x2760e1873b022e))) (q (q (w 0x34fc48d81971099 0x188c04e8449068a 0xe3a04ec1c30846 0x3161b284670066) (w 0x11241a28d3f0f11 0x1cec06c809c8d63 0x37946628448813b 0xbcc53384231a32)) (q (w 0x118407d81c70386 0x139c274809d0c6a 0x2b5204ec1c3038e 0x3f417a86ab1c26) (w 0xec5568623100e 0x70c404842308c6 0x341c404809b01fb 0x27408b81c30846))))) (q (q (q (q (w 0x12fc65d4635838e 0x1ac239dc4230c46 0x18d606c84230c6a 0x12fc1cd80bf1711) (w 0x11143118db701fa 0x202421184490136 0xcac3bf40fd8386 0x341c07e46b18ee6)) (q (w 0x322a07ec1c30846 0x385c5c482670e3e 0x3f40788347068a 0x3b455683630d62) (w 0x202421184630076 0x18d40e181c7013a 0x99e0b3812681fb 0x71c04e81ab01f9))) (q (q (w 0x26f4524409d8f0e 0x60c0e740fd987a 0x6d461e87931552 0xe4c1ae80550f2a) (w 0x2d441d4846713ee 0x108c06284490d5a 0x45c0e184e7013a 0x108c7168448818b)) (q (w 0x1e220d5c09d04ee 0x108c22281ab018a 0x6ae1378926818b 0xc8a0e3c1ed04f9) (w 0x26246d9864b0baa 0x18d631182d30c7a 0x1ab63258d130645 0xa1431e81ed0319)))) (q (q (q (w 0x19e447246b185a6 0xd7461e8794909b 0x3072447c46713ee 0x1c943ca860504b6) (w 0x21343cb8b63122b 0x1e2c44780ed08c2 0xd1c1a287930d62 0x70c311809d0846)) (q (w 0x1c5422184e310fe 0x139c1d6839b0da2 0x223a358c1c309d2 0x2a54191488f81da) (w 0x1ac635880c4924f 0x389c3cb8531194d 0x18143c58db7109a 0xb4c43f80bb0186))) (q (q (w 0x188c44d883104f2 0x1ac404e81c30846 0x1e440e184e709c6 0x1cea13cc1c309c6) (w 0x1ac61a28e1704c2 0x392213cc2790f11 0x18f414281ed003a 0x16b42ef473b85a6)) (q (w 0x16947188cd69063 0x262448a82cf17d2 0x1e5c07684611cc6 0x37e472f884d1bd6) (w 0x108c13c87710f16 0x139c2748db70e2a 0x37cc36884430e76 0x27406281c30c46)))))))) (q (q (q (q (q (q (q (w 0x3160e184e30f22 0x9e40628e330ee1 0x3163c48423013a 0x2ec061868b1c25) (w 0xbea13cc449088a 0x1b3437c82b50e76 0x12fc70986f30e2a 0x84c3118db70886)) (q (w 0xec42183cf04f2 0x244215ac42308c6 0x315470580bb0186 0x84c15a889b088e) (w 0x202423188430076 0x70c2118623100e 0xbea062c0c5013a 0x33b215ac6dd0df2))) (q (q (w 0x12fc35846f993be 0x341c3118db704f2 0x7ac0c642798846 0x1c7c6828d0a8d63) (w 0xbdc36e8c350c0a 0x1b5436d820b0c8a 0xd8c1ca829f053a 0x13a412e842308c2)) (q (w 0x19161d4838a872b 0x3e434a8d190736 0x38dc1ca84671bca 0x139c04e80c50846) (w 0x70a1cac1c309d2 0x108c71b88dd04f2 0x9e61ca80c5013a 0x70c27384e91a31)))) (q (q (q (w 0x111c05d8e37088a 0x274062842304f2 0xe5468488dc872b 0x97413c8445088e) (w 0x2740e184231c6e 0x38d44e6409d818a 0x70e0b880c59c7e 0x15a213cca350ad5)) (q (w 0x15ac4cd8395937a 0x203c4cd87968e77 0x22f461381830f26 0x21ca48ac7990f0e) (w 0x211c15381ad1256 0x30fa4e6c2690ffe 0x266c2b487fd0a4e 0x1d643f98c630ff2))) (q (q (w 0x283c15380ed061a 0xa2c49581ad1422 0x2741348c27139a 0x5cc2478136939b) (w 0x28d64e6878693bf 0xa9c18684050fd5 0x9a4145892b035a 0x28d622d8a350f0e)) (q (w 0x26f256ac09d0f31 0x307440f82ad044a 0x1fac0b38afa9687 0xc3444b89cd0f0a) (w 0x24ac0d68a11054e 0xa4c45e828b032a 0xb8c3c549cd84d2 0x282a5b1c2690516))))) (q (q (q (q (w 0x2de613481f71c06 0x30ee0bc86770189 0xb6a645c1ef05b1 0x136c50d4c6598ca) (w 0x6544488a10994f 0x3645ad88bd1256 0x130c4564cbb84d2 0x1e44682c167198b)) (q (w 0x27465d89150ee2 0x8646708112922b 0x9a449581ad054e 0x34422d8287850e) (w 0x14fc293856a99c3 0x26e45c883450f2a 0x116c08987930366 0x2464381818304d2))) (q (q (w 0x32ec48a80d119c2 0x6cc46a8b78922b 0x9a432189150556 0x273651a89cc922b) (w 0x14fa143c0d1050d 0x1fe42b585270eb2 0x2e4251ac7f31722 0x21f451a4b918306)) (q (w 0x44c51481b31372 0x24643818183031e 0x344134845b050e 0x338652182aa946b) (w 0x273406880e3146a 0x24561348cbb122a 0x11224e6c04103a1 0x28a40894a359a32)))) (q (q (q (w 0x63c22d878b060a 0x36422d82871232 0x3440718ce101a2 0xa1e48a826916c6) (w 0x1e1a48ac26918c9 0x8fc67a4287850e 0x319669081d096c7 0x26f41f081e10496)) (q (w 0xab440f8739044a 0x32ee155826f0c1e 0x2022670c4c3088d 0x16fc2b44d0989c6) (w 0x34fe05a84489a17 0x2c842884de58522 0x2c8607b81670d0e 0x74a640c1691901))) (q (q (w 0x5943b64deb847e 0x37be1d5838a8edb 0x4526f8c1750661 0x5cc4ef828d16f6) (w 0x233208ac48f01b2 0x3645d4828d16f6 0x1e5a466c48f02e6 0x60c24789e3101e)) (q (w 0x2492466cad5119a 0x130c48149259276 0xa1c21187af1be7 0x130c14b4df9919a) (w 0x2334701c791052f 0x171c48f4df99bf2 0x247c55387e6923f 0x1fac5c087e90b0e)))))) (q (q (q (q (q (w 0x28141a28c4b068a 0x364148892b0592 0x203c3f44e1195aa 0x108c6f987eb1702) (w 0x2b546fc8e110306 0x32740e948cd919a 0x1ac64e4df39ca2 0x15142618b3e993b)) (q (w 0x45450282c90f5e 0x116c3d881971766 0xe043c9411581b2 0x123c0b98b7b1752) (w 0x22942a2438181b2 0x1fac5c088a58a8e 0x1ac6f54df98fca 0x5a42864deb9be6))) (q (q (w 0x8f4332876709b6 0x74a6f9c21b0432 0x844708c00f00d6 0xb8c3f987c11be6) (w 0xa3413684c30c16 0x229406c82911256 0xb9c1368df91bd6 0x2814146892b05be)) (q (w 0x1e4a108c0d90522 0xe047018211032e 0x233456a8287022a 0x8463d18544822b) (w 0xe0606c892b0521 0x3562452c1b7001d 0x303c3f648cd816a 0x37ae54387f4981f)))) (q (q (q (w 0x96c6f5852917f9 0x2334148828d0592 0x2b5430c84230ce6 0x8f40e54bfd8f26) (w 0x229439d4deb8362 0xa444ff880501a2 0x1d0c3af8deb1256 0x266c32187b50f52)) (q (w 0x346a39dc6190cee 0x346e3e2878105e6 0xa34164825b150e 0x68c0e74df38522) (w 0x1cec4668df29bf3 0x19dc4cd8115050e 0x1cee56a8bfd0c32 0x233607b8a4f0519))) (q (q (w 0x114495821b0ad9 0x68c60782890396 0xa7415088d504b6 0x1f0407b82f3119a) (w 0x19dc39d87b10efa 0xa1c5fe854d0c32 0x1e5a39dc11515aa 0xd143ca8529187e)) (q (w 0x24ac6f248cd9336 0x1f243a1876f1bd6 0x31e433b87590ffa 0x266c21188cd0c32) (w 0x1cee56a873b0f26 0x27a23acc5a518f5 0x3dc684476f81ee 0x293e249861c919b))))) (q (q (q (q (w 0x2b5422d843f0e76 0x203c3da473b822a 0x303e54a883097fb 0x276c1a2886d1a35) (w 0x2b5430c8677068a 0x27743fe486d822a 0x2ff456a886d18f2 0x1e4c39d8183050e)) (q (w 0x318a39dcad51336 0xbcc526486d81ee 0x124c30e8ad493bb 0x45421f845b0e76) (w 0x2ff627189e88e77 0x18642f589230a89 0x17ae0cb852d1cb2 0x7f41de899b0b3d))) (q (q (w 0x281414885470a8a 0xb43d14923832e 0x327a016c5470a8a 0x1dfc3c087a38b4a) (w 0xc40074c3f8f0a 0x34427484e71a32 0x213c53484491732 0x1ecc3fc87c305e6)) (q (w 0x1ed25ccc0b50846 0xd8c34387b90f46 0x19dc2118c3f1732 0x183c293899b0c32) (w 0x65c63c8923005a 0x1874249843f0bd6 0xa1c22d843f0e76 0x214a08ac11515aa)))) (q (q (q (w 0xa1e145829104d6 0xda4234473b9256 0x1f0c33587f890a7 0x2e6627188069247) (w 0x30fe2d481a50ab5 0x1e1a684c58b1a55 0x168c53d4115822a 0x346e107864a94f7)) (q (w 0x177a695cccd19c9 0x22ca6f2c5e30796 0x58c5ed48b386b2 0x278e24789e29bd7) (w 0x1fe26f9c1790189 0x17c1c84e0398f2 0x7842358d0a9c2f 0xf847288c649c3f))) (q (q (w 0x3074687826f103e 0x13a44274e27836a 0x249e17a89269c63 0x161c1a2893b13a9) (w 0x3934221827e9277 0x9742c382d316d6 0xb4c4978b449c67 0x392608a80c11c6b)) (q (w 0x1e5a418c22d1061 0x398e08a82d313aa 0x225c1a28d3f026d 0x1ff40b98e331752) (w 0x108c2478e630c46 0x1640914897822a 0x296429c82849753 0x188c31e811505a6))))))) (q (q (q (q (q (q (w 0x19a413b87a50ffa 0x34fe08a82d30ce6 0x38ce08a82d313a9 0x38cc3118e490f09) (w 0x19a444b8d3f0b0e 0xb4c54348978ce6 0x277c0658c9c9a7f 0x38ce0b9848f0276)) (q (w 0x15b244bc89715a9 0x6d465d4e638b46 0x214e27488529cd3 0x2da244bc8970f25) (w 0xb4c6b38b45067a 0x39ae2e2837696d3 0x9e2736c6cf0319 0x27dc3bf4279836a))) (q (q (w 0x223e211888e9cdf 0x4544478bf90f11 0x14b47014e7181da 0xa140c189f70a8a) (w 0xb4c2118e490b0a 0x123c3c281150182 0x380e73880ed0c3a 0x29624a5c94b0a8d)) (q (w 0xe6c6ea8e49803a 0x252c29687b310a6 0x9fc14282610306 0x390c48684c7097e) (w 0x39a473748538ee6 0x3924458494b88b6 0xa141af836504c2 0x131c25f846704fe)))) (q (q (q (w 0x108c4a580c1121a 0x2d42458c11505a6 0x1dfc2d28363194a 0x116c06087a51cd2) (w 0x1e96149811504ee 0x1dc46af862316d1 0x22c408a82d30f4a 0x19a430e848f0f36)) (q (w 0x35c67647a58ce6 0x2fe442940cb8196 0x214e16982770846 0x97417980fb094d) (w 0xb4c13b80bb1c86 0x22c449987889163 0x4542988e3310a6 0x38cc40a878490a7))) (q (q (w 0x380c3d288530f72 0x19a444b811505a6 0xd1462547a595aa 0x1e44261897890a7) (w 0x225e08a82d30cce 0x454458c2d31275 0x1e5a4a5c7e50fd2 0x130c08a87931132)) (q (w 0x2b543d288971296 0xab432a881e912f 0x1e424a5c1b5183a 0x352c3b847a58f4a) (w 0x2d464dc800e92f3 0x7ea5b4c055024d 0x151400783bd00d6 0x32b430782710a8e))))) (q (q (q (q (w 0x151c293855c83f7 0x1e541b18c4b067a 0x68c68a819305a6 0x252c0c981fb0556) (w 0x223c3cd8b811a2a 0x1e944878ad5112e 0x1e946a58771022a 0x85c0df41fb822a)) (q (w 0x26b2447c1d3039e 0x2ec12e82d30a62 0xb4c211878912e2 0x7ec3d284c3022a) (w 0x19dc3c541fb912e 0x1e960fd8ad50f22 0x217244bcbef02bd 0x29724d6c4c7097e))) (q (q (w 0x82c5454a5d8592 0x3474676c29f194b 0x2aae55585949abf 0x35920fdc1fb0f15) (w 0x19ac3cd8e038986 0x1e5c3d28ad503f6 0x7ee56a81fb0cea 0xcb642b832d1911)) (q (w 0x1e960b182350651 0x1e4a719c40f0a49 0x1dc2721c2d31b06 0x318c3ca4e6993c6) (w 0x4ec6938a229cdf 0x349e6b787929447 0x7ee0fd861915a9 0x1e4256ac0f70f11)))) (q (q (q (w 0xb4c4294e719a96 0x39ce4d88e2e90a7 0x39d60b889b10675 0xce2739c1711ce5) (w 0x39ce73983090476 0x74a734ce690f21 0x5c47394e7780da 0x32be1b58cae9ce7)) (q (w 0x398a73cc1a71221 0x5a45034e6386ba 0x92411e81e09cf7 0x39fe21184449cfb) (w 0x57a715c2ed1c55 0x103c1d14e818592 0x178a742c4091d07 0x278c3c84e878642))) (q (q (w 0x2f4e5e987909d13 0x36fe23280ed1b7d 0x742110c2210559 0x171c2b44e8b90ae) (w 0x3a3e066828a9d1b 0x6e2748c57b0139 0xe542b54e938436 0x3a5620483a2872b)) (q (w 0x3a5e49086b11029 0x3a663f785770fd9 0x6d474985c918c9 0x172639c80fd1492) (w 0x31960f0846b1d19 0x36ca746c1a31cc5 0x191c2f04e938e2a 0x3a76116871a9d37)))))) (q (q (q (q (q (w 0x35520dcc5c70371 0x9a451b4d558b4e 0x33f62408cfc946f 0x2862659c57f1965) (w 0x5e44264a198aee 0x230e0d288c2909b 0x2b3265ac0051969 0x15d46504e9f85ee)) (q (w 0x9060bd82409943 0x7ea4ddc57d1375 0x17c0934ea18afe 0xa02752c1631d47) (w 0xf846cf4ea78306 0x367e5248c3d1c4e 0x16e2713c1ef0bbd 0x15e40fd45b9922e))) (q (q (w 0x3aae036875c9d53 0x3ab6119822d0dcd 0xaa2757c31d125d 0x23c46324eb18c1e) (w 0x15cc3fc48f19ca2 0xbac3274eb38fe6 0x15b430785a3055e 0x11941ae80ed0ad6)) (q (w 0x27245fc4e3117e 0x28f404e4eb58b02 0x3ae62bd87ec9d6f 0x1eca2a7c54f08c5) (w 0x36439d4ebb8af6 0x2c862118b209d7b 0x1df275cc5811d71 0x348467d4ebf8b02)))) (q (q (q (w 0x3b060ef85bf1862 0x3f2520ca411d31 0x160c3da40fd844a 0x75c1658d009d33) (w 0x3b162c187969d87 0x9841404ec7813a 0xa140c487369d93 0x3d423241899bee)) (q (w 0x2bc61ae8af09bef 0xc9a765c02b08b1 0x36cc74ec3251d3a 0x1c4072815e9d9b) (w 0x7b40f285e29d9f 0x3b4e30c87989da3 0x32ee0da894b1975 0x3b5613c804f0e71))) (q (q (w 0x78217fc1d905fd 0x8cc6d94ed78432 0x14b40cc89609db3 0x15b440f89549db7) (w 0x204432482eb0b46 0x22fe27188bf0bf6 0x29224aac9f904f1 0x1c6c0c440fd81fa)) (q (w 0xc9476c83289dbb 0x3b7e1d9835a9db3 0x3b86093805f0eb9 0x3b3476c81d50e35) (w 0x21f413782ae83ab 0x3b3612f827e8e37 0xbac2b7860f054d 0x2114408835d0b46))))) (q (q (q (q (w 0x118a76cc46508d2 0x193c40885a313ae 0x168c6998d4093af 0x3dc6dc80f719aa) (w 0x34ce2158ce499ab 0x36a40f582b11b55 0xa7c65189310416 0x3dc12e88591a3a)) (q (w 0x3a3674688449b73 0x34ca771c8fb1852 0x3144614846505f2 0x7941944d3381ee) (w 0x3b8a772c2d1050a 0x11a2771c4e301ee 0x3ec14f8ee7807a 0x1e5c2bf853e9dd3))) (q (q (w 0x3bae1ec83a28a7f 0x742776c5830bb9 0xd4c1d14eef808a 0x22fe0da88be9de3) (w 0x2b22779c1670649 0x11a44228757079e 0x3bd645f87889593 0xd4277bc11f0725)) (q (w 0x3b450b4ef98e0a 0x3bee1d3838e942f 0x204258fc0f5163d 0x2b2442284650426) (w 0x30a47738d329593 0x32ec30c4d3381ee 0x3b9e4fc800e9977 0x10a4659835f0e31)))) (q (q (q (w 0x32ce23284690eae 0x23a0a2c1450745 0x15a77ec029004a 0x10a423240578806) (w 0x31a780c4e71dff 0x9f2781c6850d3a 0x34ea782cf030032 0x10ac2324d3b8856)) (q (w 0x4f2712cf031c4a 0x40c6cb4f0785d2 0x33c06f800e9b2f 0x9664ce8258819f) (w 0x3c1612e8f051261 0xa9a4d9c5851365 0x63c1444f098c22 0x3c3630188009e17))) (q (q (w 0x2632473c1db11cd 0x2002787c2a70346 0xc245db4f118852 0xbac72543098b96) (w 0x392e07b8d41131e 0x3dc72584db08d1 0x3c4e17b86e49c97 0x3c0a78ac5291655)) (q (w 0x17ec6df4f179a76 0x17ec4004dbf932e 0x84c17f4f19932e 0xc941198e2a9e37) (w 0xda441a4f1d8652 0x84c2da4f1f8b4e 0x17ec4088f218c92 0x3c8e34586c09023)))))))))) (q (q (q (q (q (q (w 0xd8c2ff8e4708d1 0x22fc3ca4f259002 0x3ca607689e89e4f 0x3712795c0e10f0d) (w 0xbb46d54dc581f2 0x3cb6417829f05e2 0x2634379820f1671 0x5c1a84b399942)) (q (w 0x3442797c3910716 0x386a798cf2f0e0e 0x18434d86890856 0x279c1c58391002e) (w 0x181c2b74e1b86c6 0x392e1b18e4a8adf 0x3cce05e80b70d29 0x3cd62ff845d0ab1))) (q (q (w 0x1ff279bc5810f81 0x15ec3e14f398b06 0x3cf62bd87f89e77 0x59c79fc57b0efd) (w 0x3a2c1808c889e83 0x3d0e5c4870a9913 0x2cc2539ca7313ed 0x38ac37086911b8a)) (q (w 0x79450c4f4585da 0x2b9602e8ae49433 0x11a27a3c01b071d 0x32aa7a4c0f506d6) (w 0x326436c4cab8856 0xdac4c746d986c6 0xa642af436b81ea 0x191c4c74f4b931e)))) (q (q (q (w 0x3d3607b8d4113d2 0xe3a761c25f1d85 0x1ccc344834300ba 0x10a41e984ed1962) (w 0x279c343898f08d2 0x1cce64c836301ee 0x35127a7c1970f0d 0x26c7814d45836a)) (q (w 0x8e434786e89ea3 0x18ac17b864c9ea7 0x3d5e1f085cc9eab 0x2c1e2bf8345160d) (w 0xe0411e898b0391 0x1b40b78071032a 0x3d664a586189317 0x28327adcd510559))) (q (q (w 0x130c31f4f5d81d2 0x10c423e84729ebf 0x2d9e21c8b669ec3 0x48a507ca0f0be5) (w 0x16f45174f6381da 0x229e4538446945f 0x2d127b2c0bd0d15 0x384c7814f678b0a)) (q (w 0xebc2ca4f038d16 0x2cd41e4883e875f 0x2cd60b4850e907f 0x16f423789b906ed) (w 0x3da62b4856b0556 0x3dae0928b010721 0xcc02e825d1b19 0x3636090812704fe))))) (q (q (q (q (w 0x7427b6c1630eb9 0x2a9a7b7ccf500de 0x13d45df4f71868a 0x2efe004811089eb) (w 0x3dce27285ab0c9d 0xdea65fc579197d 0xdbc2b34f7588de 0x161c6804f778b8a)) (q (w 0x398c2314f798b1a 0x4c0904e639086 0xb3466b4f7b824a 0x2a743704f7d85aa) (w 0x14456b4f7f973e 0x3c5c7124f819c1a 0x67c50289609c4b 0x3e0e25e839a9e2f))) (q (q (w 0x111c019801714a5 0x3e1609081270896 0x49401a80370ab9 0x39c5ca4aaf955e) (w 0x3e2654c83269f0f 0x49413180351221 0x3e2414e82a11ef6 0x1844239491194d2)) (q (w 0x3e2e04e87bc9f13 0x7221fdc3fb14c1 0x35542ee4a618322 0x5e44d883349f1b) (w 0x3e4605281129f1f 0x60c2fe8f670a95 0x3d9e169828504fe 0x6d40e78cad05d1)))) (q (q (q (w 0xb4c13e4cad9b2e 0x3e5616d82869f27 0x1e1a7cbc5a10be1 0x13f45384f9983ee) (w 0x3e6e169832294e3 0x14727cec4850a45 0x12742314f9f89a6 0xeb43224fa18852)) (q (w 0x161c2ed8f2e8c8b 0x3e961d88cfe9f47 0x190241bc83709d5 0x11da7d3c4590972) (w 0x10c40858cfd16e6 0x14e47d34b738902 0x2f1c1ad4fa7867a 0x2ec0618a629f53))) (q (q (w 0xf3442e4a6384ba 0x373e05d8dce9f57 0x3eb60d383670abd 0x2ec7d7c427088d) (w 0x3ece1bc847a9f63 0x111a7dac3d906f1 0x13dc7ce4fb79282 0x28045584f9d8ce2)) (q (w 0x8da500c0b5023e 0x8da7dcc6dd0dd6 0x20327ddc391010e 0x11ea7dec33f0b16) (w 0x12f45864fbf8222 0x17f431b827e961b 0x3f0626984588c6f 0x19027e1c4f713d9)))))) (q (q (q (q (q (w 0x134c7c34fc58886 0xbcc47f8bf29f0f 0x139c6fb48ff8c46 0x2dc26486910852) (w 0x1c9e39380bd0182 0x2e941f083070cc5 0x2e9633884f706f2 0x16145f78e810c79)) (q (w 0x3a062638fbc9bef 0x3ef605c80bf0d21 0x11427e3c47d08a9 0x130c2854fc988fa) (w 0xce451583349f97 0x2d44f04a2b8cc6 0xb5c0c38e5293c3 0x9a43094fcd9312))) (q (q (w 0xc5624483149f9f 0x35bc2a0827b1575 0x36542314fd1868a 0x13742854fd38852) (w 0x122c7e04fd587fe 0x3f5e2788bd49f83 0x159a41dc17f1075 0x181c316862f11e2)) (q (w 0x23c63368bb50b76 0x210a7ecc5fb08cd 0x240a7edcdd10b56 0x6327eec63b0bf6) (w 0x97c13e827f0186 0x41c4304fdf8596 0x3f8605b868890c3 0x2c8e2948dc91645)))) (q (q (q (w 0x1112141c96f0505 0x3ea44fd48419082 0x16436c496f891a 0x131428846d980ba) (w 0x28ba7d4c3f513f7 0xbc7654a2f86de 0x25c1ee808c805f 0x18627f1c1751d97)) (q (w 0x13842344fe58cea 0x3fa62fe89d49fcf 0x3baa61fcc3f1a11 0x147c29184cb09a2) (w 0x12ac1ef8ef09dd7 0x3fae2188b1308ee 0xf962b383e508e5 0x3fb602c80390249))) (q (q (w 0x26927b2c0b71ec9 0x2d2c01749a586de 0x38ce2688e32805f 0x3fbe0f781e90651) (w 0x3fc602c80f30249 0x39827f9c2eb105d 0x3a2e0da8e8b04de 0x3fd605280a902ad)) (q (w 0x3e4a257c4af0291 0xaf40af4ff784ba 0x33b414e42bd82b2 0x3fe61d3835099db) (w 0x114a609c4f11825 0x36c2294ffb899e 0x3f0606d8fc09ffb 0x3ffe0f381e50509))))) (q (q (q (q (w 0x400601580a7001d 0x4f4229802512b9 0x5cc2698fc116f6 0x400e3368aa496f7) (w 0x2b3e2618acf0a21 0x1e61cf84d500f1 0xc5a113c2270109 0x11bc5a143178572)) (q (w 0x14942788e849687 0x38cc5a444f18a3e 0x13c623e84f113a2 0x15142a383bd127d) (w 0x15c4553493f8332 0x27f40454e338b0e 0x5c45258e74a00b 0xbdc17c82d89ceb))) (q (q (w 0x184c25a8632a00f 0x13dc47844b5930e 0x2ce13980b28c67 0x29c23a84b10c25) (w 0x2ac30940a7814a 0x114c22a84ad1fd6 0x29e2968431014e 0x300c1bc40ab8016)) (q (w 0xf9c11344ad9682 0x17402c868a844f 0x10c424084728963 0x38347c08376930f) (w 0x3fae3378e729683 0xa7c14e86d51c75 0x402e3378bb4a013 0x401a40bc825102d)))) (w 0xf6440b482585e6 0x5f4674481787b6 0x2fb 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,7674638256168252850309),(22,1031448573710205077),(23,8302007727800624390277),(36,13825794191),(43,508963937195270151),(60,8301958159063772708997),(69,1121527164602957921),(78,66527433515093),(83,571997517233665424539738333316),(85,69823915677937673894011027),(86,62128917299292),(87,100067639189659),(89,7748474768760792842387),(98,140750441865376),(100,3099287203109908037636),(101,972865490711134357),(103,117108257235078),(105,117107988676740),(126,9372026980363983642807),(127,84023517582450822507331602),(138,57180443811892),(162,9224371956932157210771),(190,1013428673683046545),(196,30527775292244086690578438),(205,12148121733),(206,1085493419445756077),(212,2140065532221906542598),(213,1085468127524077704),(220,1148544913941913775),(224,1031448573240713380),(225,140750441865369),(226,105015239254048),(227,490925348289396781),(234,14905541230836763238432),(236,220455974060076),(251,99517749108884),(253,6980034645),(262,30239925592079),(264,8449626715836214706308),(272,1076464776828543126),(275,16040190086),(280,292766964148076561),(288,58337533764408135539343493),(290,72845455265533976401526924),(300,9372026958920956649616),(307,436884899660726280),(314,8707709976289488437393),(316,1040455773099319430),(321,414364154623983636),(323,103366241140884),(331,572010484829167671),(346,2361467000100808409132),(350,66498004439271410741969036),(353,968391031027835033),(354,1153061707239088283),(364,2361457992901419450412),(365,106115557138606),(372,84122438541446),(383,4648863265240792809516),(385,140200686117036),(386,106115691372716),(388,9445881507353221144751),(392,139650863194294),(394,140204444491989),(395,1144019321397625006),(405,127005875413142),(406,1157531219388670118),(422,1842018978516606982),(437,4058752127208035393543),(448,99517480599705),(458,9372026980363782176934),(461,224306412503116),(471,13429734148748914237484),(488,38387453479846891496267846),(490,1153054008711561404),(491,69826572378191),(498,69823804983961882663182534),(504,1837530776884428881),(509,4169459613798752854093),(514,139652338819167),(517,123709689569425),(526,131956429430928),(527,508942495712141344),(535,14351972260597132320786),(541,132502762324104),(551,8449626718586067517589),(565,127006076666023),(568,14966907031),(592,441403896880578610),(593,3542193743102302847003),(594,14757823148216879308818),(595,247607655189311302961954177030),(598,77077507502626044578029774),(599,121508518387858),(600,218254735982601),(601,122608030015634),(602,1144038564260364443),(620,16711950489),(631,4649007398023202455628),(632,9445818456958974992544),(634,77379554463065167384281233),(639,1144037465621381325),(650,8302003222551192674454),(661,213861857525859),(665,127006882062515),(666,4021845122763840700453),(671,1080919442483347492),(679,4095650118955552137298),(688,619042261483807790925434208406),(689,35737685065760),(695,1130534363857469606),(732,38085258954455229361668140),(740,76775645023141756350939319),(757,1121523316177928373),(779,140204444623064),(781,140204444418241),(783,136904298922177),(792,1017933926738911410),(793,1148550411634614487),(794,1819524076029878325),(795,67626206666772),(802,57180846399558),(808,9482775003198496850098),(834,213856219611140),(835,391858252256043033),(836,216055242866692),(837,218254266122244),(838,59380138156052),(839,213858904293420),(840,222652312633348),(841,1031445275444158597),(842,224851335888900),(843,7748447747163028619411),(847,3252501),(848,468430992672219143),(849,3318037),(850,3350805),(851,3186967),(853,3252503),(854,7423676388582859890083266424193084),(855,3318039),(856,1315106070867517444),(857,3219739),(860,3318043),(861,3350811),(866,3318049),(867,3350817),(869,3219749),(870,3252517),(872,3350821),(873,3186983),(875,3252519),(876,31435871780660138572193801),(877,3350823),(878,216057927548972),(879,14646976032994075500562),(880,217707194990636),(881,213861052039244),(882,222105241501740),(883,224854020571180),(886,277313379838514087694780465161),(888,167681563672652),(889,216060075294796),(890,220458121805900),(891,614090803299736137216784990368),(892,972865490711134354),(896,3350847),(897,125906699346101),(899,3252549),(900,3318085),(902,3187015),(904,3252551),(905,3318087),(906,222657145061452),(907,14647120165776485146642),(908,217709342736460),(909,9408681751339047633046),(910,218259904036963),(911,224307217989731),(912,33853465129440271045066768),(913,3318097),(914,222108194734179),(915,8214690355266556165292223898001429),(916,3318111),(919,69218973125751846554730556),(921,38085000704551694606196761),(923,18135842856281024290144260),(924,127008761233591),(925,12148129940),(926,9445818464106740195533),(927,125906229297299),(928,1148518522240204950),(929,62129185497105),(936,9445881516151260635312),(938,1787976885586771972),(939,1787980734951243780),(940,572019281996030039),(941,1080947483116970008),(950,9150233644883486449689),(951,463922444504588313),(974,47834259185671),(975,508962288934977606),(976,8264952076524132671509),(977,4685981958661636636759),(978,508942496047505425),(979,314473646348514927369418973228),(1024,56631157776466),(1025,104465887043734),(1026,12617949317),(1027,8523595838),(1028,51682885672982),(1029,779213455983067284),(1030,59379802611780),(1031,62129185660964),(1032,110621398472192531379150926),(1033,382838957635182617),(1034,382838957366747161),(1035,77380661294731738014687439),(1036,382835107532316694),(1037,1747451633954234372),(1038,3689546993467687747588),(1039,130857387319462),(1040,391843406298685460),(1041,572024230469492798),(1042,4685756755037546512428),(1043,8117549265121833009292),(1044,67624126308374),(1045,51682885394454),(1046,1126024165952250003),(1047,34088551882774),(1048,4685981960860726730799),(1049,972895731307806868),(1050,495453140528439366),(1051,3542202753600629358668),(1052,106113677860960),(1053,77077323035185857238147225),(1054,4464621033075656753200),(1055,3837386685927398170694),(1056,3837377681477190844452),(1057,8523726942),(1058,572017632124526614),(1059,1148522920622334100),(1060,47834460618772),(1061,8523726910),(1062,132506252222647),(1063,69825297129527),(1064,10805780544),(1065,454916894383153205),(1066,3172948079714691497988),(1067,12953534641),(1068,30240126828564),(1069,454899300049502253),(1070,3320765255823988736044),(1071,77077913330979720920457388),(1072,100617461899399),(1073,12617949331),(1074,117110606307475),(1075,117110136283270),(1076,990910129817165977),(1077,1148524020133937302),(1078,463918596079673369),(1079,572019281996005438),(1080,14832804046),(1081,103366375415956),(1082,105015844151461),(1083,8855464059666629992472),(1084,100617327526020),(1085,130857387475127),(1086,140200551833772),(1087,10805780576),(1088,69825498669118),(1089,116010759012502),(1090,46733808001044),(1091,8043753310768959438996),(1092,106115020202120),(1093,1153054011597389997),(1094,118207768879236),(1095,1035927980860309638),(1096,100615582834820),(1097,572010484829126688),(1098,132504104517768),(1099,8855504629451168415892),(1100,508962289404616757),(1101,8523579452),(1102,571992890495352870),(1103,869298093920936096),(1104,10268876934),(1105,972865490711019653),(1106,127004801384580),(1107,414377898989232148),(1108,201766424133708),(1109,33854018585810625662386222),(1110,572010485164728352),(1111,4685909891719199383577),(1112,4169432590550647185461),(1113,8855468603954295308420),(1114,572024230469156911),(1115,32989040255012),(1116,178676679950412),(1117,4169450606599497809956),(1118,100617461989524),(1119,1040432127760146519),(1120,571992890495336480),(1121,468430989786751023),(1122,34088551882790),(1123,30240126844950),(1124,936832844864536709),(1125,81919790981188),(1126,4685909891720541560857),(1127,486445941139333188),(1128,3984965149814021595204),(1129,99515802632324),(1130,12147925126),(1131,1126024165750956215),(1132,1040437078246555702),(1133,100617327837351),(1134,51682885673030),(1135,8523710556),(1136,571992890495377446),(1137,54431530385428),(1138,1153054008711504032),(1139,105565935550637),(1140,105007051874342),(1141,9445602264932790042685),(1142,1080989267109191734),(1143,62128917282848),(1144,1148550411634614494),(1145,1153054011731607725),(1146,1148550411433287887),(1147,140204578291884),(1148,423386198426705945),(1149,4685909891719534927897),(1150,67077793128493),(1151,572019279445590071),(1152,83015275585544),(1153,55531511914578),(1154,127006278066343),(1155,15905800284),(1156,1031448570488635484),(1157,382841706145816601),(1158,414377899324776473),(1159,572010484694786101),(1160,19647332212725034982252566),(1161,414377898519330836),(1162,106115557154997),(1163,201764276387884),(1164,103366375415972),(1165,1026920776303419446),(1166,67076383940677),(1167,1148554809681133743),(1168,382836208453320729),(1169,9482747976646218530880),(1170,4169450606599498072132),(1171,572024227247915055),(1172,1031448573240516772),(1173,12685058222),(1174,55531511914516),(1175,67623992074260),(1176,32989040254996),(1177,35737819324436),(1178,62128917225504),(1179,508963939007643716),(1180,508960089911599129),(1181,508963939276202044),(1182,141303956250688),(1183,131956765114501),(1184,6174695484),(1185,50583239688252),(1186,508960090381361177),(1187,103366375415941),(1188,382835108740366361),(1189,1157565307470405782),(1190,69825297104947),(1191,972894631594008597),(1192,58337681351875366213795860),(1193,572010484829167686),(1194,1040455773099319433),(1195,69826572492892),(1196,436896998315434009),(1197,3136266277794537988117),(1198,117112149426308),(1199,391851654179504153),(1200,1031448573777313925),(1201,47833453846550),(1202,238708374114467845),(1203,16711868629),(1204,594278926303732231058777817224),(1205,62870046267194771252543621),(1206,7674638263316085088398),(1207,616563056195096241600810090628),(1208,50581561843732),(1209,16711852185),(1210,16711868569),(1211,83018967040070),(1212,684600475379048501),(1213,16711360598),(1214,33854018585804027250196524),(1215,1153054011731583152),(1216,16711360596),(1217,495453140528291910),(1218,999917878962200726),(1219,999917329072046233),(1220,67077793030189),(1221,99516071157893),(1222,56631627538470),(1223,4058752127208035762198),(1224,9445881489759759761553),(1225,9445881489759289999505),(1226,508963937195335697),(1227,572024230469492830),(1228,140754200305877),(1229,16712081633),(1230,139650863194285),(1231,127008962560166),(1232,117657945956485),(1233,77077544414117043620905126),(1234,8523409190731657134287),(1235,1013430327178879174),(1236,972895730301067411),(1237,968374535333134468),(1238,3431477246563149266988),(1239,9408965501208202059959),(1240,12953559214),(1241,1031448570488528965),(1242,495453140528439334),(1243,1153045212618424494),(1244,109413689344135),(1245,6678387953955746127964),(1246,1144046262788087982),(1247,38387490413869084560539692),(1248,6752080354657738432599),(1249,65289927183388373549236359),(1250,972869339471618183),(1251,572019281996062758),(1252,7969808689242353901701),(1253,1148550409084117152),(1254,96768164552839),(1255,554003234286264390),(1256,77380144799408473029337248),(1257,9445746396066469306528),(1258,67077793423420),(1259,69823804758733514997424190),(1260,12818833502),(1261,508963939276062756),(1262,1076430138117726263),(1263,1121520012542263444),(1264,972894630654484501),(1265,136905372737689),(1266,1040435979809603759),(1267,468430991934283783),(1268,56631157776406),(1269,1148524020133937318),(1270,1013431976379195542),(1271,103366240837765),(1272,103366240018453),(1273,8855473099851636269140),(1274,1080981565830127687),(1275,56630687973398),(1276,127008760733831),(1277,53331683287072),(1278,1153061708313157822),(1279,124807187701924),(1280,544758604907153001017950543893),(1281,508963937061052424),(1282,124806717800596),(1283,508942496181780497),(1284,1040432131183132807),(1285,9371810781190369230996),(1286,1031423832416747653),(1287,633898146602546534286789836975),(1288,100617462079638),(1289,9408852906269715611798),(1290,117659959222405),(1291,100609542119447),(1292,38387859393796452441759781),(1293,1148555358832672879),(1294,544997684566949905),(1295,1148518522441531542),(1296,544992186539229222),(1297,7969817686545534091396),(1298,1148550411634352305),(1299,6494006103054195196039),(1300,104465887043719),(1301,77380661425339424266764448),(1302,1153061708312854707),(1303,1085494519158989007),(1304,7969952822021810364549),(1305,9445881516150320775340),(1306,27203967257159738794852358),(1307,117110270763141),(1308,100617461858437),(1309,1144039658134380649),(1310,15301812329),(1311,1026920778719633462),(1312,1080990369707925609),(1313,100616522317956),(1314,9408924968811891458255),(1315,1148550411634270344),(1316,130857387729079),(1317,9445881489758954578080),(1318,131400163344446),(1319,1121519466880598168),(1320,3984965149814021333013),(1321,3136320334185749331972),(1322,508963939007627272),(1323,56826191711672146827321412),(1324,382843355748802580),(1325,1787959290313760772),(1326,869291495843684413),(1327,155037179535383),(1328,792728653314195589),(1329,212951378718396210410770571270),(1330,3173083187703512612868),(1331,47832917008403),(1332,34088551653395),(1333,53332421550148),(1334,572010485097603104),(1335,106115690905654),(1336,140202699579596),(1337,463918594536169494),(1338,237713202851774116047855476780),(1339,572019281996062790),(1340,69822679752751),(1341,1076490610653593680),(1342,508960089911697440),(1343,4685981960860727042128),(1344,12953329680),(1345,66498963705999737238995084),(1346,53332018855968),(1347,69826572492860),(1348,4648867771589467684908),(1349,4648867771589669011500),(1350,990910679573217301),(1351,68916889244808477129744544),(1352,6174507067),(1353,118209782145156),(1354,69827176046639),(1355,9408924967160811806901),(1356,30239858483222),(1357,132506520682669),(1358,6174548027),(1359,57181383303245),(1360,468430992873758767),(1361,468430992672809039),(1362,9445881516150924902576),(1363,486445941273698372),(1364,468429892825489444),(1365,33853944789819433645621292),(1366,69825297129531),(1367,299612925378856203508879925255),(1368,990910129817288852),(1369,103908211408928),(1370,572024229395554336),(1371,57181383041069),(1372,69823350923296),(1373,486445941139210300),(1374,3099287204209620992004),(1375,108312969494662),(1376,3837377682025805750308),(1377,468427692124086289),(1378,631424987049895369756034728126),(1379,990910129817288885),(1380,38387527302855832113430532),(1381,572024229395554366),(1382,69826370846779),(1383,53332018831392),(1384,33853944789827131569438764),(1385,33853944789827131569438781),(1386,100061396803607),(1387,1148550411634647206),(1388,571992890025566240),(1389,1085494518957400239),(1390,1148548762098712766),(1391,999917329072046230),(1392,6107603012),(1393,1148550411030372524),(1394,468429891281559557),(1395,117110941868213),(1396,999917878961684551),(1397,8412688192243149996164),(1398,1026939476591943827),(1399,132506654916783),(1400,109414628261896),(1401,1824027674583752780),(1402,1783495277937418316),(1403,1121517267924459668),(1404,508963939276161072),(1405,53332622876704),(1406,53331481591825),(1407,138000857333908),(1408,999917328869679127),(1409,8523395679381877997718),(1410,815218059786289237),(1411,62129185759317),(1412,106115020128404),(1413,9445602259983913697296),(1414,7248552027),(1415,77380661420845722727334094),(1416,126452360945775),(1417,8523395679932774531204),(1418,8117490733720645304465),(1419,117110136520878),(1420,1144046262788169902),(1421,277325772508900886745327173648),(1422,468427692862636064),(1423,47830903496711),(1424,29319845718424221232062489),(1425,3837386693622905561120),(1426,57181383442509),(1427,130307430326404),(1428,468430992874135631),(1429,3837386691975785865248),(1430,6778691661),(1431,463906499438460975),(1432,463901001544548359),(1433,2089231806845254059076751080964100),(1434,436900846270685201),(1435,9799082121),(1436,311994743623349231121865490508),(1437,9408924974859943542960),(1438,104465887019183),(1439,15905554492),(1440,9408924972111030304974),(1441,628946084029523218783045869734),(1442,67077457584181),(1443,131407076188294),(1444,1013431426489106636),(1445,123709890928846),(1446,8302007727800893161668),(1447,119859250946199),(1448,896316943107244164),(1449,136905372664001),(1450,53332622442513),(1451,53332622385169),(1452,571992890830938144),(1453,103366241173657),(1454,69826572509278),(1455,572019281996062768),(1456,508963939276062780),(1457,132502896558213),(1458,468429892288561160),(1459,69521536635570073923379337),(1460,75318694191124),(1461,4169432590549506334773),(1462,8191327264458147291289),(1463,62128917299232),(1464,7969961822626344386713),(1465,8486470664936548933766),(1466,62129319985231),(1467,227808170937485680697634340910),(1468,1144014922813980820),(1469,1013428677709602964),(1470,468418346409451527),(1471,129757876101284),(1472,17114800369),(1473,56631157776469),(1474,972895731307823254),(1475,1121527164602982497),(1476,1842020078028251140),(1477,28413077566733106960080900),(1478,161084493905996),(1479,9445881505702342967468),(1480,743151120033816661),(1481,9408965514402811355326),(1482,1013430876867567764),(1483,508963937061117969),(1484,69825498636350),(1485,53332421566496),(1486,62128917159968),(1487,50581897322528),(1488,52232909922324),(1489,1126026915805282482),(1490,347126234128313064970096546819989669298310),(1491,990910679573217413),(1492,13745371906055),(1493,887312492832915590),(1494,436884899660742676),(1495,8117526774614507036806),(1496,77077913344508114605703313),(1497,125906699329684),(1498,9445881521099398504670),(1499,9445881514501254799550),(1500,9445881516150522241214),(1501,9408879933364501004454),(1502,3689610048812018343940),(1503,819738705199775877),(1504,972895731106570390),(1505,1121518367436087446),(1506,720660063086346385),(1507,972894631594926228),(1508,91268592312357),(1509,9408879927867479834831),(1510,9408960992110882447510),(1511,35738289086496),(1512,1076417492459208774),(1513,136902150922336),(1514,999917878962176135),(1515,1121518367436087431),(1516,136905372737751),(1517,17593863946257),(1518,572010484829003831),(1519,81917643235378),(1520,96768164569223),(1521,130857387704455),(1522,66498963782546636447826065),(1523,1130525566757953671),(1524,69826572509246),(1525,980482665629869768148489871384),(1526,77380661308244735987212496),(1527,16108069005),(1528,127008962543780),(1529,571992890830938160),(1530,9408852908469007302810),(1531,571992890495352854),(1532,571992890495377430),(1533,4685864843627626668057),(1534,572013784035155990),(1535,508967238012248081),(1536,131957301805245),(1537,999919528296767623),(1538,8006846303024618815652),(1539,6936696432327499325573),(1540,129757741613093),(1541,9445881516149381390512),(1542,69521425955105635693084806),(1543,4686022496006420889647),(1544,14905478150204336472081),(1545,1013430327178879126),(1546,127005875273864),(1547,13503584177088541343783),(1548,752158319288533062),(1549,1148524020133838998),(1550,127005875388566),(1551,959366238378950809),(1552,116010624778388),(1553,98410317651988),(1554,572013784035156050),(1555,125906363785364),(1556,423386197419933718),(1557,1013422626436186257),(1558,2089249138005804045390101610545156),(1559,1144046262788145329),(1560,132506654728328),(1561,47834460635158),(1562,1837528577726980174),(1563,1148550411634393254),(1564,38386715538020300621275180),(1565,136904298733751),(1566,127008962560183),(1567,2292182187577074751467756854919223),(1568,549501283926122566),(1569,4169428084752600719385),(1570,79171347292193),(1571,83569393803297),(1572,1842018980395655174),(1573,53332018757692),(1574,959366236768223379),(1575,131956831363177),(1576,423386197889835033),(1577,302086084451810955135031590918),(1578,67076383744045),(1579,77380661380311125580972207),(1580,423386199433338905),(1581,8302034750497363517593),(1582,50581092057133),(1583,131957436235919),(1584,391858251249369095),(1585,56630687997974),(1586,1148544913740611756),(1587,140204444491929),(1588,14832099388),(1589,118209782366343),(1590,99516943605893),(1591,490949539357368390),(1592,27204004159657838140555282),(1593,99517614891174),(1594,127008962281581),(1595,9445746381771072995481),(1596,17114800353),(1597,69826371133527),(1598,17114800321),(1599,53332153114644),(1600,53332488495121),(1601,9445881516150320717996),(1602,96768634192005),(1603,1148554810352263394),(1604,106115154362504),(1605,4021678471983831351342),(1606,436895897126084628),(1607,544997684231839829),(1608,1837521980522930254),(1609,454892702778163205),(1610,55531511930965),(1611,47833453633555),(1612,56630687506451),(1613,277313379838514083846355468292),(1614,10268852361),(1615,495453140528414807),(1616,60480052568151),(1617,391843405828882440),(1618,4648867771589668995111),(1619,1148555356684542047),(1620,54432000286740),(1621,51682885181459),(1622,127005875273881),(1623,31133160660864922755940356),(1624,4649011904371877331020),(1625,4169419075903608242180),(1626,1324114371378864147),(1627,67075914219597),(1628,1918569481602930360324),(1629,1121523315171057814),(1630,7969961813278951940243),(1631,508963388580823108),(1632,131956697145449),(1633,131947905663008),(1634,572010484829167648),(1635,34156176177170196241481734),(1636,9445818456959444689056),(1637,53332421533776),(1638,508963937866604583),(1639,1148544911525994674),(1640,67103352950413652806238343),(1641,69826371084375),(1642,8522967767039405907993),(1643,38386900045993434027507756),(1644,544991085618315332),(1645,1022438075987951764),(1646,53332622811168),(1647,29319771904421380357472300),(1648,53332018872340),(1649,1080990362929848399),(1650,3763342978061292322820),(1651,1071983717189468310),(1653,508967238012510256),(1654,38083524775852071021019158),(1655,7969817686545534173316),(1656,572013781216305199),(1657,999917878961954963),(1658,11812520069),(1659,77379554481079565961142425),(1660,1067474069577007252),(1661,1071983718196265132),(1662,999917329071923353),(1663,3542193746401240399948),(1664,30225359338372845508116486),(1665,4686022496006420889679),(1666,4685909891720541642777),(1667,69824827506767),(1668,4169455102501000265774),(1669,1085494518957334694),(1670,127008761372807),(1671,127006882062486),(1672,1783478785128718412),(1673,13503521126143398363185),(1674,140200014872726),(1675,9408965508355497320620),(1676,3320796782121629925382),(1677,572024227046481959),(1678,391847256133115929),(1679,1071983720075411639),(1680,117661570228361),(1681,81917307691044),(1682,968374537145335961),(1683,125350030491668),(1684,382835107062530056),(1685,279805884713302022934367354884),(1686,1819487788119474220),(1687,4685972946511357853718),(1688,7969952794534355206277),(1689,38387158331941710465277956),(1690,423386197419933721),(1691,3210048751038498021398),(1692,720660063086248069),(1693,51682885427219),(1694,7969961814378463568008),(1695,572019281861550133),(1696,391851654649405465),(1697,8191327264456335212694),(1698,127006345191605),(1699,468429893160902701),(1700,1842007985816510510),(1701,436895897461628953),(1702,436884902143983641),(1703,7248502869),(1704,126457663250599),(1705,90713736257586),(1706,34156250045217882449068076),(1707,8523710524),(1708,55531176370196),(1709,572019281995767863),(1710,314470321470447075264389660716),(1711,20937105661722705870220209271324483606),(1712,495453140528382039),(1713,572010485164728400),(1714,572019281593335895),(1715,382843355748802585),(1716,972894628239057046),(1717,508966138500718640),(1718,126457663250575),(1719,55531042127892),(1720,454910297111961625),(1721,1787959290313760777),(1722,2089231806845364757556692634509333),(1723,247715573369307155),(1724,815218059786330197),(1725,222852783928994738480156295172),(1726,3959857188),(1727,572024229798355023),(1728,3099363781346339233798),(1729,454910295635566617),(1730,122408203811973330150506500),(1731,314465485176787228646323568644),(1732,6778740821),(1733,69825901322327),(1734,3173110225794890932244),(1735,468427692728123400),(1736,69826370871355),(1737,1842033274382549031),(1738,7248535643),(1739,127005875183763),(1740,1837530776884461600),(1741,7248240693),(1742,27203708975711765798461486),(1743,1085494519158980791),(1744,508942496182009901),(1745,62126769553453),(1746,508967238012370989),(1747,436884902144024601),(1748,391843405828792327),(1749,3763397025106856566790),(1750,549501284328996941),(1751,57180980633668),(1752,108308875436111),(1753,1819524072808636460),(1754,38387564232378275183771710),(1755,67076048461901),(1756,3763527634444456501268),(1757,1783472187186462788),(1758,554003234286264358),(1759,55313042229327946379411543),(1760,240189082819664412155060797484),(1761,4169432579004298559535),(1762,1787976884513071108),(1763,14610114074992051601452),(1764,468430992672546863),(1765,4169432579004164341805),(1766,972894630453649558),(1767,1787975784867209222),(1768,508963938873499696),(1769,118478567708927282362368006),(1770,123616465476733266517180420),(1771,69825297244231),(1772,6174761020),(1773,6107603004),(1774,468430992873914404),(1775,67076987822125),(1776,123709890969806),(1777,15101305038),(1778,508966138500735024),(1779,12953329760),(1780,572024230267854903),(1781,35735805804561),(1782,4169450606598088564753),(1783,490949539155984452),(1784,869299194305052817),(1785,140752589430967),(1786,8412399899736201928725),(1787,8855504629449289269370),(1788,11006967847),(1789,161085299392611),(1790,7248289851),(1791,1013429776953229457),(1792,1040455772025577607),(1793,572019281593294933),(1794,100617462005910),(1795,508966138500735047),(1796,1837538475210555468),(1797,69825297096763),(1798,1148550411634647238),(1799,3763586205431351590988),(1800,792723704639537286),(1801,217709544120398),(1802,50582702825532),(1803,468418346409467921),(1804,1010193228048634083570570797104),(1805,31435871731116694447521808),(1806,9445881521099398504638),(1807,1085494518957424812),(1808,869299194304921649),(1809,53881573171255),(1810,28412966872728175315566596),(1811,4169459613796068098093),(1812,106113677393944),(1813,1819489987813892140),(1814,98966247743509),(1815,1153061705292939424),(1816,572004986733994039),(1817,62129320009796),(1818,59377990410260),(1819,391858251249393671),(1820,140200686117053),(1821,1324114369768120326),(1822,132506520928429),(1823,1153027620096893088),(1824,6715299436706505596949),(1825,1026867448647163929),(1826,50581561843748),(1827,88859885128367218314625047),(1828,3136216737647807332357),(1829,77380660763244850986803225),(1830,59379802447925),(1831,10805780496),(1832,16174760113),(1833,67623992074276),(1834,35738289135648),(1835,83568588398613),(1836,127008962543797),(1837,468421095188398085),(1838,391859900516605972),(1839,15100813376),(1840,127006345191602),(1841,8523143429417253658706),(1842,17114603713),(1843,83023128215684),(1844,136905371680792),(1845,9408915964910768808070),(1846,1819509227992162308),(1847,126449676361750),(1848,1008853050137681945),(1849,140754602696857),(1850,1153061705292841113),(1851,96768030351505),(1852,255033179546521786635035754500),(1853,508960088569397265),(1854,12483698833),(1855,50583374045252),(1856,7583998029),(1857,1085491219885859022),(1858,132506252427473),(1859,34156139369251541522817057),(1860,136905372147808),(1861,1040437629546848392),(1862,69820151979125755559075862),(1863,846776247694598291),(1864,66527366406229),(1865,38386715538020300755558444),(1866,1085491219885859020),(1867,88255274563518880117104644),(1868,1080963974248079414),(1869,38387564205351728073662512),(1870,14905478154053499658272),(1871,69826370822199),(1872,62129185677397),(1873,17593863929873),(1874,35735805788177),(1875,90713266470932),(1876,62129319895125),(1877,10268778512),(1878,1842034374364053553),(1879,4538191810746502094868),(1880,124807321936022),(1881,9371981942711529709673),(1882,66527232188501),(1883,125352446451797),(1884,126459139006569),(1885,1035927977974374454),(1886,12148129945),(1887,1026904286045216792),(1888,8892371092703496495276),(1889,3689641581156839342086),(1890,16107118697),(1891,131949516218453),(1892,29139474219027),(1893,7637744768020833730696),(1894,32989308690452),(1895,8117526762517664243845),(1896,508963937866588197),(1897,2097272),(1898,1040455773099319447),(1899,105015844151468),(1900,69822218338743175975985174),(1901,127008962683013),(1902,122105234316143551899140102),(1903,125358352932996),(1904,79166984888340),(1905,8522967772538641768473),(1906,292763115857379348),(1907,1040455768535539844),(1908,423386197420032007),(1909,77379554490087315307290784),(1910,544997684701659216),(1911,109413219483783),(1912,1031444175731146949),(1913,436884902144081945),(1914,1040401339421220918),(1915,3837283092687386517525),(1916,14315123807345938309124),(1917,468418896635412488),(1918,7674732831760427630725),(1919,51683154124822),(1920,69825095983126),(1921,28110403106213564138962948),(1922,25389656068923175989297158),(1923,7969714099905478410374),(1924,116011228913830),(1925,103366241173677),(1926,56631157776435),(1927,7010587004604886327383),(1928,56631157809239),(1929,14905541203348301398060),(1930,3837386693625053306912),(1931,1031441424804118661),(1932,572019281996005463),(1933,4649079440771954163756),(1934,14905478154053365456928),(1935,4169432591651232735311),(1936,906210496653181138927253831743),(1937,158880638222340),(1938,10847153946333620658230),(1939,824228557643063383),(1940,83020040880215),(1941,117108257234996),(1942,252559415088166880182555295750),(1943,97926828761958442332684358),(1944,2109618216107587199033608698953798),(1945,1842001386330562566),(1946,4058752127208572772435),(1947,1026926276277772352),(1948,1144046255204147305),(1949,1035933475532513344),(1950,1144040757646008425),(1951,1035911485299957784),(1952,69518842983032871031676961),(1953,1463717709329129476),(1954,17115575176317557277088818839498670084),(1955,468412845562855429),(1956,463922444504342535),(1957,33249297426088228964261943),(1958,38387232159450402956697625),(1959,15369281588),(1960,3099161103420054618116),(1961,4132331908230449299472),(1962,69825297080375),(1963,1080995317645107374),(1964,1148554809680781462),(1965,8486430124843791212694),(1966,1031441424804364421),(1967,67076719550524),(1968,1013431976379195590),(1969,83014805782536),(1970,1787958190802116614),(1971,1031432071169875988),(1972,72846304045476286668619942),(1973,549710364953614057675222622216),(1974,79169199546393),(1975,792724804084039814),(1976,486445941273698389),(1977,572019281593229374),(1978,1035947224662728838),(1979,1148544913740849359),(1980,34156176064566460923658246),(1981,17593863946245),(1982,38386900045993434497392686),(1983,1783476034336047136),(1984,1148550411634647175),(1985,1837521980522872908),(1986,27808430148951556166459412),(1987,123709488275637),(1988,999917878962077875),(1989,7896071221203576725568),(1990,2292179711696996144672912345350188),(1991,1153045212618539182),(1992,963853893275656326),(1993,35737685082148),(1994,106115020210324),(1995,72846562308895571464028332),(1996,97868145918004),(1997,35738289086512),(1998,77077323003654061233012889),(1999,8302034751048126169248),(2000,51133398310982),(2001,802219301633189160023335944241),(2002,4021822604766240997454),(2003,65289853238753650522161189),(2004,6510190624),(2005,28715308972093318854197292),(2006,495453140528062471),(2007,50583239294995),(2008,50583239565331),(2009,69521425950599287017750662),(2010,126457864577158),(2011,50583239622676),(2012,2361444477154332344336),(2013,6166110035219378392697363514097697),(2014,1824004580007124998),(2015,549710364954037452123342520454),(2016,123709353918617),(2017,1148541614467752086),(2018,486435493631197205),(2019,8302003224201265709204),(2020,8302025743299115630788),(2021,53332622876752),(2022,62129185398829),(2023,1126024165750923445),(2024,3984965149813551808565),(2025,59379735519302),(2026,508960090381574231),(2027,8302021240249378291847),(2028,67625804152854),(2029,572019282062991408),(2030,59380406648917),(2031,88255274563524378078126124),(2032,14499379546461262888964),(2033,7637821338010592051336),(2034,16712081601),(2035,436896997912920086),(2036,62129185456179),(2037,140203907358873),(2038,21442624430087),(2039,59927746158624),(2040,30238717452295),(2041,105007051874326),(2042,846764701010518156),(2043,35737819324452),(2044,11953940565911451246596),(2045,986407079945846932),(2046,990910679573217433),(2047,29140346839060),(2048,98417364869254),(2049,9408924972110761820336),(2050,77380661416341023655182433),(2052,14462706751190205644806),(2053,9408965510005369061569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cc2674c5a51b69 0xa8c23d4b318d42 0x20a46f442a38c22 0x36d601e81a89053) (w 0x193227fc39d09fd 0xf3c1c54f219e42 0x401e27283ed0c92 0xdb2806c1670651)) (q (w 0x403e1c58393006e 0x404627283ed0a15 0x1112809c52d1a19 0x11da80ac0bf14a6) (w 0x59c5ac501786ea 0x9c408682aaa033 0x28c606f8a30a037 0x95e0bd8257012d))) (q (q (w 0x34a27fc4ff06b5 0x399c5e140d381ca 0x7ac2a04bc397ae 0x2f5e6e4864a8a83) (w 0x382c42e82d505f5 0x188c32688430426 0xc9a37fc7150dfe 0x5945ed4e0b83ce)) (q (w 0x2c3e3168b0e97b7 0x2bda488c1e71221 0x10c423f8ba71786 0x399e0bb851c95ef) (w 0x199280ec4b10e31 0x8942e7446d88da 0x2c06b80788b9f 0xefc1ac40d782e6)))) (q (q (q (w 0x233c6b7501f8052 0x3f82467c3450b0e 0x182c1534fe1817a 0x18bc72850218cca) (w 0x20fa811c5f50cba 0x7cc76b483f878e 0x3b5e0e481f38572 0x6540da8c6d1179)) (q (w 0x2f400a885898db 0xf647cb502592ca 0x8fc5778ec1073a 0x259c045860f162e) (w 0x118c2ff8e469f2f 0x25840074e4788d2 0x38020cfc00f033e 0x41c504496186ea))) (q (q (w 0x28260878a089c03 0x9a40fb87411415 0x184c32b82ae8e83 0x409e77885429417) (w 0x6e40c9871b03c1 0x40a6778871b97e2 0x9bc2a2819318c9 0x14b438d8a0b077a)) (q (w 0x13c814843d1492 0x3c1d181bd06ea 0x6f41b98bba887b 0xdce1a288d0837b) (w 0x17541e9849d1155 0xc8c326864b0412 0x226c3118b450762 0xb4c55d471b85a6))))) (q (q (q (q (w 0x744137887491a3 0x81c1d5885c9417 0x2a7419483250c82 0xac46454bbb973e) (w 0x2ecc48285689917 0x24162968197005a 0x18f435683b11151 0x18fc24e86231136)) (q (w 0x212c40383d30c46 0x288460b88348d5b 0x2ec60bb8bb09153 0x143428784bd19bd) (w 0x38ec14f4bb399ba 0x109c6b74c17853a 0x1b2436786851f7a 0x112a66fc05900ba))) (q (q (w 0x2fc3455015a02a 0x1992709ce130172 0x2f4631085f917a2 0x245e6898a79122d) (w 0x1a4446f83431bdd 0x16cc4df86e50c8a 0xc8c0f4863c8687 0x154c14d4d1385aa)) (q (w 0xd0c22f82631c46 0x201c5338a7309ce 0xd0a22fc9e706c6 0x191c69d88010852) (w 0xd8c4f3845f05ee 0x16541a4838a8687 0x117e38a83d70796 0x191446f83ab18dd)))) (q (q (q (w 0xf2c5be868a8aa7 0x10a4215885d08be 0x1d2c421846908c6 0x1b9437386e119ae) (w 0x31be109884288bf 0x19c41844def900e 0x3dd60278f748613 0x3c2a120c1dd0481)) (q (w 0x3a478b4f0b85c2 0x3e760bf8f9c9e2f 0x3f1a7ebc4371fad 0x13f440b4fc78862) (w 0x2d962c08b64902f 0xf9203cc00b00f1 0x15e43d143e586de 0x270e08389c28f47))) (q (q (w 0x3f9a4b7c0e112dd 0xd144204fe786be 0x3b060ed8ec09083 0x3e8a764c0b71d91) (w 0x2e941bd45d98bb2 0x2abe2b98aae86f7 0xc04182885718e5 0x3022180c1b51a8a)) (q (w 0x110c7268e450b0a 0xaf2221c2d3067a 0x23c25d2cbef19f2 0xc147304c7389e6) (w 0x36ee3458dba99f3 0x15a22a7c54f1085 0x85e30388f7042e 0x16ec6398e8511e5)))))) (q (q (q (q (q (w 0x940e94e618cda 0x17dc20783591f47 0x92c2cc8a9b0326 0x2a6e3368e611d72) (w 0x1e52730c57b0f29 0x2d0451e4e919d22 0x27422d84f91d22 0xe8c316865c9d23)) (q (w 0x3a443368409081e 0x40ae0b98494a053 0x3a4433690292045 0x3c2668144a047) (w 0x2741d18eb90332 0x151c80f815ca053 0x13345fa860d005a 0xe8c75c82b90582))) (q (q (w 0x78474888f10b82 0x10fc54d90230b86 0x5cc075502d813a 0x2ec403e815b02ba) (w 0x664814800d099a 0xb0415c902d032e 0x170c47b81e11d72 0x23c481185c10746)) (q (w 0x27421f8a9b1d22 0x3a4421f8a9b1466 0x146a03ec66d013a 0x116c30a85212056) (w 0x3a4403e866d081e 0x1e5c03e84d5087e 0x181203ec09d0b06 0x65c10840eb9c1e)))) (q (q (q (w 0x2122108c52d1cb2 0x139c1cd8d191892 0x108c7318db71a0e 0x6dc01882610bfa) (w 0x116c6cf87b891e3 0x398c27387149537 0x36dc30287251a0e 0x2a6c4788d9f8c46)) (q (w 0x14c42a68ec70846 0x108c6cf48f1836e 0x9740db85310a9a 0x1f43cd807d11e2) (w 0x2421f82110f0e 0x1652478c09d147a 0x3c0c3a588df18aa 0x188c06180bb1892))) (q (q (w 0x3ac0508d189537 0x111c1bf84bf1866 0x16046db84231092 0x139c79040a1813a) (w 0x1e22075c7530736 0x14b4478845b04f2 0x1e76211879d1d6e 0x108c68386230141)) (q (w 0x2841a680ea8143 0x36dc2118d070a9a 0x1e7476385d10c46 0x2fc05c8dba9093) (w 0x1a1c72e835f06fe 0x116c42482790f72 0x23c403e809d0846 0x9e63ce8eb70a5a))))) (q (q (q (q (w 0x151401285e703a5 0x39640cb8211120a 0x1f43cd437f8a5a 0x28454d878680fb) (w 0x15342e8843f06fe 0x36dc2118d070a62 0x3adc3ce82790c46 0x3aa03ec07d1d8e)) (q (w 0x1f43ca40a19c12 0x22da03ec09d0af6 0x3ae16b8d5703da 0x1cac68484c911bd) (w 0x127431f42798dc6 0x3cc1a6437f8c4a 0x35da2f3c127024a 0x17402c8695069a))) (q (q (w 0x79429e479d8bce 0x340868fb29093 0x1eec03e87bc91e3 0x42400749058f8e) (w 0xacc158829c9537 0x35de27b8bd48567 0x1492122c4150489 0x13d64e984f51bfe)) (q (w 0x375a292cba1106d 0xf244214d9f879a 0x38f40f043cb8796 0x157a6dbc60f04de) (w 0xe3a6ddc20b0426 0x27da6ebc3911ff2 0xd5c7e34dff9e6a 0x383e2ab88449c13)))) (q (q (q (w 0x11ae0e8888908d5 0x37c2444c1b51ed1 0x3f47454df184a2 0x39760cc81d281fb) (w 0x4012731cb2f1e89 0x8a2745c6670b76 0x12e0dd856d0096 0x30820ddc66f1549)) (q (w 0x3860708a310046 0x111c21284271a31 0x10e450942298896 0x18ea518c485020a) (w 0x245c42e8d09098a 0x188c42582cd1596 0xbcc4408a790a9a 0x40640b388c103ce))) (q (q (w 0x15cc55349178f2a 0x35bc1d88a52954b 0x1c82610c3450896 0x3222390c4bf098e) (w 0xfc44fd4c89836a 0x366427084dd0736 0x7fc1e185a093f7 0x16446a38d5683ff)) (q (w 0x351e2718dee8787 0x17826b7cd930ea5 0xe42653c50b194e 0x1d3c37984b11df6) (w 0x269a2dbc5b70e9a 0x59c54249a786f2 0x36661be84629b27 0x2a7e1a08a9f0725))))))) (q (q (q (q (q (q (w 0xa72748c22d1a99 0xd5422c496392c6 0x3bee7de86e486ab 0x30f279ac79d0735) (w 0x19927a2cf5908de 0x353a7acc5cd11ee 0x3da63a5839b0b2a 0x18fa7d9cfef1aad)) (q (w 0x322e31188df1916 0x3f6296895501f9 0x3c08783751a1d 0x6d4129901b19ea) (w 0x78447b88d692ab 0x343e2ce902691af 0x353c2ee83ef0dc5 0x11ec2b286649f8f))) (q (q (w 0x3fe61f6850e8acb 0x157a5ddcbbb0a21 0x4e2802c2050412 0x18ea80cc0df00d6) (w 0xeae262850b0756 0x17fc14f8b010ab9 0x1a3a580c6030842 0x94c0dd502385e2)) (q (w 0x74c02181bea053 0x36247b4502b8396 0x40be02e8392a05b 0x399a5d4c0f31751) (w 0x3a1c31e4e6789a6 0x2c3a743c3f70b16 0x7a47dc4b0f8742 0x34d27dcc5dd0bc2)))) (q (q (q (w 0x1122697c0f71a5e 0xf8c6b6503194a6 0x3a3e1368e8e9adb 0x1e1a4e5c9cb0f0d) (w 0xeb448e503385b6 0xd261a4853a923b 0x198281ac52d0339 0xbdc15b50378c5a)) (q (w 0xa4281cc62b04c6 0x371a227c9ff089e 0x1a8c0638a6705e2 0x640c686cf0d9a) (w 0x371e7748e248d47 0x115a15fc2bf03c1 0x247442e503b86b6 0x40fe80b800ea07b))) (q (q (w 0x405a820c4d106a9 0x9a460f50438212 0x411e2ab88faa08b 0x3232824c4fb161d) (w 0x8740df4c8d8182 0x348e0c18d22843b 0x3ac40383ab1871 0x230c10a504b8c46)) (q (w 0xbe410685b3034a 0x413e8128a5aa09b 0x2a42828ca790429 0x15bc3324a91859e) (w 0xa7c1058e788adf 0x20ca73cc25d105e 0xc045204bab9756 0x290627b8c828603))))) (q (q (q (q (w 0x1e1a641c3c10b41 0x30448949ef93de 0x1f8c03e87d6a0a7 0x415e03e878ca0ab) (w 0x30262c2833d1811 0x416602180410559 0x1e1a82dc84d0f2d 0x367c4be4a97952e)) (q (w 0x417e6cd885ca0bb 0x312573cae70f0d 0x7b414240c582ea 0x418e16b8d5720c3) (w 0x29764038a5d1135 0x35ea6aec4c51ab9 0xb2c4094d7b817a 0x2b6c6db8888a0cb))) (q (q (w 0x2dc68048898a5a 0x3b5465d4adb84fe 0x105e1ed84169977 0x30f465d8f451685) (w 0x2d0e29681b50c3a 0xe8a444c8890c39 0x343e47b862d1a1e 0x2d0a279c4f3206d)) (q (w 0x32ea444c7891112 0x2d0e307873908de 0x6d44a58655054e 0xab24a5c6190c3a) (w 0x18740da82a71686 0x1e3407688189687 0xac0ab81610ee2 0x1a41608c15004e)))) (q (q (q (w 0xcb40f982590626 0x2a4c6368cf50f0e 0x18740da897508fe 0x1ce43078c1d0c32) (w 0x252c5a18225137a 0x1a61a2853e8057 0x1f143de8ea10f81 0x60c03487928a7f)) (q (w 0x1224293878d0512 0x6d419681f30d02 0x8944de87390c1e 0x186430e8b431296) (w 0xbac7cd40699112 0x20663c3822b1686 0x1a440c853f0f75 0x6d419686810912))) (q (q (w 0x22244a5861d0c32 0xcbc049402b8056 0xa1a034c99d03f2 0x1a40f081a10572) (w 0x104037800f014a 0xac67a81cb03a2 0xf9c58c8619036a 0x1ce43078c1d0b9e)) (q (w 0x252c5a18225137a 0x9c4b5402b9112 0x32240e8800f04b2 0x365c096812f020e) (w 0x183c60e802b195a 0x26f458c83e70e72 0x6d44a582250b9e 0x962015cb430c3a)))))) (q (q (q (q (q (w 0x32240e88027011e 0x365c096812f16a2 0x1a02013c1b5195a 0x206429f87bb0912) (w 0x187408980a510e6 0x7cc0da8619065a 0xf641f180271686 0x2d0c027846f06ee)) (q (w 0x203c3c641138c3a 0x55481d87970f26 0x1464340412d8126 0x33e40d0828b025a) (w 0x3c0c180a500d2 0x44c67a81cb1ede 0x2d0c30c81b5004e 0xf8c1ec839d0c1a))) (q (q (w 0x13c30e846f06ee 0x72c124806e804f 0x1dea034c1b5182a 0x23bc3cb406f824a) (w 0x7440b0805500de 0x12e403481f11016 0xd6c6cb849308ae 0xe7430e81b5001e)) (q (w 0x644656406986ee 0x294034406f9342 0xc2c5a7806f001e 0xe840138d1718f2) (w 0x181c30680ed06ee 0x207c238804f08de 0xac43d856919ce 0x22240da861d1686)))) (q (q (q (w 0x161c7ee40278f12 0x1a657981d48057 0x2bdc037c4db0a1d 0x4b61dc84168227) (w 0x27920aac2d50dcd 0x2a4c81f41a1861a 0x8962c388ba83e3 0x27f2196c4af02ad)) (q (w 0xf8e64383b98b76 0xf9e3c8899b004d 0x117a237c5bf1f2d 0x293a238c7a706be) (w 0x1862257c3e70a02 0x14fe0138519927a 0x3a257c43f095d 0x406c1348c6d1412))) (q (q (w 0x1e1a2e7c789036a 0x14fc1f385cf12f2 0x1e32257c97b095e 0x12bc3c7853f92ce) (w 0x1e2445f83e6895f 0x3d7c3c643e7895e 0x173e31184af85a6 0x9c33383e70f35)) (q (w 0x6c468540278c32 0x1e9e0fe85a087cf 0x202e13680d5051d 0x72a407c4dd1dfd) (w 0x249240cc1b10476 0x11fc22848738b0e 0x39c58444518862 0x281448f487b8f0e))))) (q (q (q (q (w 0xd52444c0e70e76 0x3a421aac3a310e2 0x59c4fd86e705e2 0x22fe307891e9177) (w 0x247e073873b0516 0xca2492cb810f2d 0x59c16a89250466 0x25ae1768e549297)) (q (w 0x252c01381671176 0x1e6c3c58b810f2e 0x84245dc79b18fa 0x11a2108c52d127e) (w 0x31a4a5c0fb06ca 0x12f42854979996a 0x26860cb844e933b 0x417a4c0c9810ee1))) (q (q (w 0x175c6b149bd9312 0x1e6c311863b03f6 0x1e3c4c084c318fa 0xa5c7f287de93fb) (w 0x9c4fe8c7d0f36 0x2f4c3b849fd9302 0x278c3cb49fd93fa 0x38b2504c7910ee2)) (q (w 0x24c44c0861d091e 0x1e443c382d3004e 0x1de4750877c949f 0x10fc52784d90422) (w 0x1e4450485d11302 0x282426c87749413 0x142a504c9fd0f22 0x39140c686cd1a22)))) (q (q (q (w 0x130c16989710186 0x16342c3858b0bae 0xb4c261864103f6 0xb4c44d879b124a) (w 0x1e4a0fdc9810986 0x249410884c30056 0x10fc44d879b1702 0x7ec3c389810986)) (q (w 0x22fc5ad45d79412 0x9c14b879b1d7a 0x1e1c2eb82c91302 0x27f43c58a0903f6) (w 0xe453141fb8f1e 0x7ee0fd87708baf 0x97414e85d70535 0x22fe0058bbe8baf))) (q (q (w 0x21cc46784411fa1 0x1dc2492c57f0b0e 0x7ee0fd898192ea 0x2c4a4fec5c5176d) (w 0x2eac3c34a099536 0x28240828b12949f 0x2a6e52b87869413 0x3fea584c4c312ad)) (q (w 0x3e9c1124b138866 0x2fc258cc5871576 0xa2c3c341c18382 0x2d6e1648c4a9687) (w 0x1e3a52bc4c314ae 0xdd42b64bab81ee 0x13d60bb84f4976f 0x1e1a0e0c52d0381)))))))) (q (q (q (q (q (q (q (w 0x120c3c845eb8bd6 0x384c4814bbf8c3a 0xd941af84231ab2 0x108c07b846703f6) (w 0x27c260ac02703f6 0x24ec46789db0592 0x1f7c4f8c57f068a 0x30563c38c151336)) (q (w 0x181413188b50dcd 0x23f438a839b0e4a 0x213c71884e7196e 0x1fbc3cd862305e6) (w 0x9c2a6899b18f2 0x30543e087db0846 0x30565df85eb0f22 0xbac17983e30f35))) (q (q (w 0x23f40c543e3804e 0x2c9429e839b0da2 0x161c311857f0c02 0x18042c3857f0692) (w 0x213c27484e7053a 0x31e43e9879b05e6 0x1f2c3e780f71336 0x2efc60a87bb0f9a)) (q (w 0xd260fd80270bd6 0x17ae3df84830f79 0x65c70f82bb1809 0x14b481a89a11cb2) (w 0x24ae49587868577 0x3a400789dd17c5 0xf9c4958865050e 0x1e6c31180270f7e)))) (q (q (q (w 0x18741a484891702 0x1e9c2f849a18f0e 0x16fc760839d07b2 0xa2c4958aef047e) (w 0xaec4d0860f01ce 0x12243f4847f0f0e 0x8922f8c61d0692 0x247a3d3c7e50afe)) (q (w 0x65c3d3491f8592 0x1a0448f88890306 0x12242f885d10c32 0x65e3c383490c3a) (w 0xe5407480d51149 0x206416d89ff1f2a 0x1e4433b861885b7 0x1e5a0cbc1970693))) (q (q (w 0x8443c687931612 0x31f43cd8fe5032e 0x27e423542118f0e 0x3c0ef823b0c1e) (w 0x39c4318f950516 0x31f416d819505c6 0x8463c382111fca 0x11ba16dc4010ed5)) (q (w 0x190c0ed86810576 0x84430c88bb0e76 0x45c22d849301ce 0x18740cb850103f6) (w 0x8443c542bb8f0e 0x3c559886288d7 0x2bbc6188b63008a 0x7ec0b387870362))))) (q (q (q (q (w 0x1e6c013846b05e6 0x2eda237c1971d16 0x7422f8c00f036e 0x17a400781b716d2) (w 0x38c06884930be2 0x11bc39d80b501ce 0x1864280861d022e 0x11ac0fd81670f0e)) (q (w 0x171c340446f832e 0x24e43cb45e98e76 0x14042f480e70f1a 0x11bc3c386190422) (w 0x124a2f4c1fb032e 0x39c07180d10be2 0x18743c381fb022e 0x2dba249c1970a02))) (q (q (w 0x19943ef85f189b6 0x77c67d868108da 0x183c249873b03ee 0x59c2f4808b0c0e) (w 0x65c280861d03f6 0x1e1c30c82bb0422 0x7de108878b08de 0xa2a15dc6550621)) (q (w 0x22c249860f1566 0x186423581670576 0x1e1c0fd80270526 0x7dc1758211032e) (w 0x65e77188ba8117 0x22720fbc5ab1a11 0x1744b242119b56 0x36ac10183948517)))) (q (q (q (w 0x1e4a15dc54d0346 0x352c3c54311950e 0x24b2235c08b03f6 0x1142236c4c30182) (w 0x3bc41d190270782 0x3b6c1f2800f014e 0x404c296847f0862 0x19441398c64814f)) (q (w 0x179445986810b3a 0x354c2a243c18a5a 0x97400784390782 0x14b480980270116) (w 0x15142f2893e8783 0x89c048446f8332 0xca40fa82350ec6 0x14043e984170b3e))) (q (q (w 0x105c1f18324882f 0x151480f802508de 0x59c0cc8bf10382 0x2e1c296808b05a6) (w 0xf0430c41c183f6 0x140480980a70382 0x22c3c582d308d6 0x185c3cb40a7970e)) (q (w 0x12e408941c188fe 0x7ec04581671132 0x1e6c0e0879307fe 0x1e346d3802705e6) (w 0x7ec235878b014e 0x17c54040a78116 0x22a089c161024e 0x1e343c981fb08da)))))) (q (q (q (q (q (w 0x3a9c48441c192ce 0x130c63e879b0c46 0x22c013825d0182 0x1e340e0852d03f6) (w 0x30da053c0a712ce 0x29c5df41c18346 0xb4c5ac40a78f1e 0xf8e25881248783)) (q (w 0x9a20bc6e31df1 0x65e0fd80a7032e 0x1e32235c6770f21 0x1e6c3c886691332) (w 0x1e2c1698bfb102a 0x22c01381970692 0x18f2013c1fb014e 0x9fa045c2d7038e))) (q (q (w 0x3552053cabb1f8a 0x65e2ef85e30752 0x148a0e3c33d1ecd 0x9c3ca41fb82e6) (w 0x161c7f480a68693 0xea61769022814f 0x1e1a236c2e30f0d 0x162c797446f9326)) (q (w 0x19ac4c844938b0e 0x7e10d801e8a47 0x19742f98621120d 0xb8c40a87868437) (w 0x2a646e142e38592 0x1796138886a8b3b 0x48a22ac60908a9 0x3bea2f4c05d017a)))) (q (q (q (w 0x33fa328c1a5034e 0x33fc4ab466989d2 0x13a417c82788e77 0x210c4258e9f1b5a) (w 0x4823b1c62319a6 0x3ed23d3c1271ae6 0x1d44b6808d008a 0x2b4c46f48199ada)) (q (w 0x188c26185531ebe 0x36ca435c4e509be 0xbcc41448899f66 0x22667c387869053) (w 0x4072073c0e70f0d 0x13847fc48a59932 0x36606c87869167 0x12b245dc2d312e1))) (q (q (w 0x1e1a256c3a109f6 0x12f4286426d84da 0x247e4a38786920f 0x24fe24580df2081) (w 0x154c2348c971b0d 0x16b454a85e0928f 0x97c5438ada92cb 0x25b63118989059e)) (q (w 0x98405b81410145 0x1a2c35c84e708ba 0x25b437086e50eae 0x26244a3838312ca) (w 0x160c1eb80590c46 0x1d5e74d83268d73 0x251e1b1857b1e99 0xca45a281e51ca5))))) (q (q (q (q (w 0xe4a4c8c2d11fde 0x205a4c9c91d07ee 0x1e1a4cccf9d0ce2 0x63c3c342e785ce) (w 0xa261448786831f 0x1e1a146c28d0f0d 0x200c3c3419b8336 0xb8617087869007)) (q (w 0x1e1a147c28f0f0d 0x20143c342918522 0x38e0718786900b 0x1e1a068c0d10f0d) (w 0x3543c340cd819a 0x37606e878681ab 0x1e1a074c0e90f0d 0x9a43c34195832a))) (q (q (w 0x9ae135878684d3 0x1e1a16fc2df0f0d 0x22f43c349199232 0x2be13b80ae917b) (w 0x1e1a161c2c30f0d 0x28443c349a1943e 0x27264e4878693bb 0x1e1a506ca0d0f0d)) (q (w 0x28143c349ff93fe 0x284651c8786940b 0x1e1a39fc73f0f0d 0x2a3c3c34a1f958e) (w 0x2a3e57687869473 0x1e1a54ccb170f0d 0x28a43c3486790ce 0x2ace58587869453)))) (q (q (q (w 0x1e1a563cbaf0f0d 0x1a5c3c34ad3983e 0x2bb662687868d2f 0x1e1a577cc270f0d) (w 0x32f43c3486990d2 0x2c1658287869617 0x1e1a51bca370f0d 0x38143c34b179af2)) (q (w 0x26ee4dd878696b3 0x1e825b1cb790f0d 0x217c3c347a184ee 0x245648a878690bf) (w 0x1e1a46ac8d50f0d 0x1c0c3c3432b8656 0x211e42387868e07 0x1e1a1c0c3810f0d))) (q (q (w 0x218c3c348d391a6 0xa1e143878690c7 0x1e1a5b4cf0b0f0d 0x262c3c34b799a8a) (w 0x2e1e78b87869317 0xaf24b7c96f0f0d 0x3f3c3c342bd84ee 0x21864308786975f)) (q (w 0x1e1a432c8650f0d 0x67c3c347418e82 0x6760ce8786833f 0x2e925dbcf5d0f0d) (w 0x2bfc3c3427784ee 0x386070878695ff 0x1e1a5d2d0450f0d 0x113c3c343018602))))))) (q (q (q (q (q (q (w 0x202e4058786889f 0x1e1a5dfce8f0f0d 0x295c3c34be3a06a 0x1e1e4f8878694af) (w 0xd3e1a788851925 0x5422486031291 0x12142564885802e 0x2fc638a8e6c93e3)) (q (w 0x192c40383d3106d 0x39241424c058c46 0x14b42e44c158186 0x5242598b0e8b93) (w 0x17dc1d9854a8293 0x352461a45f78b2e 0xac454a8d9c961f 0x355c68185df1b2a))) (q (q (w 0x188c6d688431096 0x307e4bf83a2983b 0x1df43c0887716c1 0x18bc135861290ef) (w 0x21741a588728c27 0xd2e2c38d4f135a 0x3a5b0c84716f1 0xa9c40280a9009a)) (q (w 0x309e42382691006 0x30de13582df051d 0x2dea626ca050a8d 0xb340aa4b7b8916) (w 0x30a4746846882ab 0x1d8e63d876298cb 0x1992424c1e91091 0x212a197c65d065e)))) (q (q (q (w 0x13ec32e4c6d9872 0x337438c4c878c5a 0x322605e81190d16 0x11ea196c32d02bd) (w 0x20ea23bc4770a26 0xed627b8f9d076a 0x144e1a28ac11081 0x18fc5a283b10b29)) (q (w 0x2bcc5d9483b85a6 0x325e55a885c9583 0xa32656cf4f0a95 0x15d47b84cbb84b6) (w 0x10d621a8aea997b 0x22dc669c3a91035 0x327266ec0c30bae 0x110c6254ce784e2))) (q (q (w 0x110e26188bb05a6 0x84e10782131189 0x190431385871779 0x268a67ac63f18ba) (w 0x36409e49a384d6 0x33ee31683a299f3 0xc0a529ca531ae1 0x17f431e4d0b831e)) (q (w 0x352630e87e09a8b 0x2eae56a8bab0f59 0x34d447d8e0f1a65 0x2f4699c4e301ee) (w 0x2cfe59f854a9aa7 0x197a6acc0d50519 0x30041484d7190fa 0x35e654988029ae7))))) (q (q (q (q (w 0x190431f85d3139d 0xda44c18462939f 0x2112231c4e10b4e 0x1694422498389c6) (w 0x2224192484589c6 0x2ee63368bb89113 0x1c0423280f705f5 0x28645580a10852)) (q (w 0x325a380c4011669 0x131425e81e91572 0x2d140b389270652 0x7a631182d31136) (w 0x220259ac4df120d 0x2b443478af318de 0x165480887450e92 0x135c58a45958c72))) (q (q (w 0x9f40f685de8e8b 0x16523a4c2d10466 0x237c1d582b103de 0x188c4038f5f0986) (w 0x21744d68dd88b2b 0x3040e38d66962b 0x38c0af4c6f85a6 0xffc7e54c9780e2)) (q (w 0x36760f288b69b0f 0x17726dbc3ff1dd9 0x12145b64dc387de 0x26ce4d9844a96db) (w 0x36f26ecc0c10bad 0x36f62d28965199a 0x32e2702ce0b0649 0x4c08f86911a5a)))) (q (q (q (w 0x32dc5678393084e 0x8a4568833f07ea 0x21ac46f836703de 0x137c27284c31ebe) (w 0x3642435c6230af6 0x32e65688aab07a6 0x11ea696c0310451 0x2e32705c439021a)) (q (w 0x740c68425067e 0x30482984470896 0x231401c882e971b 0x97462e8cdc9c1f) (w 0x317266ec2d31176 0x373c1144e138bfa 0x112c1d38f849c3f 0x232e465828e874f))) (q (q (w 0xd2a716c0b5051d 0x23f46fe88311a06 0x1c621a5c5870c46 0x1c040304831a00e) (w 0x1a2438c869b1b5e 0x1782718c0bb1b9e 0x29641e78b1d0642 0x15fc1ff838b1842)) (q (w 0x30840608e309843 0xdc2c4857f14d6 0x16262bf83ff0716 0x15021a7c0c3069d) (w 0xf1c5b2454183de 0x18e422543c78726 0x308601e805696cb 0xfa2718c1950521)))))) (q (q (q (q (q (w 0x65400743e98b46 0x394e7078daa9c93 0x974002809b1e59 0x39b621589f69cb3) (w 0x3c6214cce630532 0x37fe07b85a51bfe 0x346e17c8d1b1189 0x1e043f481670ac5)) (q (w 0x31ac4d54e638f8a 0x9a442382a69d17 0x16c427483d09d1b 0x28dc74543d18796) (w 0x80251bc2690656 0x844194e8b8326 0x38f62968e3c9d1f 0x18fa748cd870eed))) (q (q (w 0x23dc653494f929e 0xea460a881a9d37 0x206e12e82d31f26 0x1a12750c2f30e35) (w 0x305a753c0ef01e6 0x3a9c4638d29006a 0xd674b86c90da6 0x1b4e17c80eb1e25)) (q (w 0x1e3260bc4c30f55 0x366c3724d298986 0x15a4735856a9d7b 0x1eac03e87ac9cd7) (w 0x168c3a44ec18f5e 0x206c3328ec50f2e 0x206e12e829d05d6 0xc3a76ac25d0069)))) (q (q (q (w 0x100c6f64ee38b8e 0x293652685f29bdb 0x2b62776c06b1121 0xe6c4448155152a) (w 0x5a457e8b350e2a 0x37471848898c46 0x2cd63078b4295b3 0x90e33c82430675)) (q (w 0x33477cc26d0519 0xb6e1ff82da9df7 0x4cc08583ff0f69 0x1e4a77fc2db02f6) (w 0x42c4ee4b05960a 0xb1e13582c69e17 0x3c4e56784ef0a19 0xcc278bc60b1685))) (q (q (w 0xd243cc4f2d82e2 0x3c44f8be09e8b 0x5c4718828710ae 0xa1e5a1826b177e) (w 0x1ec244fd0570f31 0x2f863f287f3052e 0xa1a718c07d0f31 0x15dc04e428788da)) (q (w 0xa1e06c82869e9b 0x3d763ff8f3d0139 0x2e4a700c2691c01 0x39ca515c66b1456) (w 0x70c3c44b938cd6 0x248c20288008387 0x108c22d83191c06 0x248e0138b930386))))) (q (q (q (q (w 0x248c3fe8c250fe9 0x19d45c98423004e 0x70e0e1846b0386 0x70c5c982970f35) (w 0x2120e1c97b17a6 0x934120809707ba 0x19e033817b03b6 0x5ee26a840f19ed)) (q (w 0x25ea0e1c1c30f19 0x9065ae8bd309c6 0xd22126c94f1261 0x12345a942418482) (w 0x90612087970386 0x1e6a1eec0db16f5 0x9040e1848d0c36 0x9060c981c88387))) (q (q (w 0x1d72235c1091b99 0x181c80544d596aa 0xedc1d184fd1eee 0x321c51287512052) (w 0x14d21dbc5bb0cde 0x68c69b44418882 0x3dc2b3856906ba 0x7061ae81c08acf)) (q (w 0x2b741758d410542 0x186e2dd80f70ace 0x19d66cb8c9d148d 0x71632f81c512fd) (w 0x2b3232fc867051d 0x42c4d042b18562 0x93e12782008ea3 0x25f2491c4851331)))) (q (q (q (w 0x25346f4894f87a6 0x162c53f497b8bfa 0x289600c8f509333 0x1f72523c82f1c1e) (w 0x160c3fb4acd804e 0x6b44954b538af2 0x2dee13482a716ab 0x2e4e25f84c71809)) (q (w 0x1e443cd807d1136 0x3e6443e8b7a97a7 0x311c13480d91686 0x1d47fa832c984b) (w 0x74a196c1dd05ce 0x262c0074cf7831e 0x284606e8a109317 0x33608180cd0e81))) (q (q (w 0x218418c8a11001e 0x227c3c748618ee2 0x6cc0cd88d2913f 0x200c15589a1108e) (w 0x6b474648d384d2 0x1f43c680e71532 0x9a43c78c790f32 0x145c113801e9343)) (q (w 0x52431684ad0cca 0x564413892b05be 0x38c27b8c971762 0x15243c9401f80e2) (w 0x23c56e80230056 0x13dc04185cb1dfa 0x20e43e8bb90f2e 0x20c4958c2702ad))))))))) (q (q (q (q (q (q (q (q (w 0x378c2058bb90b3e 0x21f400f84b9099a 0x38c038832d00f2 0x434087878d001e) (w 0x1e447b689a11132 0x584430816711a6 0x19546f1851e803f 0x347c24a81bd0cb6)) (q (w 0x3640c78b5113fe 0x24ac54c80e311aa 0x2de40d0884710fa 0x7c013816104d2) (w 0x20c0528b608107 0x38c5b04083803e 0x20c086810f001e 0x311c3c84083803e))) (q (q (w 0x2d82041c083014b 0xcac00f808301b2 0x1f43c7401f803e 0x4520a4c78d0107) (w 0x1e643c6878f147a 0x121424589df15de 0x4560b080d9026e 0x4bc13489c9001d)) (q (w 0x58408a81070206 0x4cc0858148822b 0x58408a813d0916 0x4f4247879901b2) (w 0x4560b080d9022a 0x262c0abcc450f21 0x68608a81070206 0x58406c8bc502ad)))) (q (q (q (w 0x31aa08ac1a1022a 0x10e434b41a184d2 0x1e3c402800f01a2 0x38c60341bd80fa) (w 0xb040de810d001e 0x3db40b083190626 0x2f4c164807d0f1e 0x4543b882eb0a02)) (q (w 0x27bc04641bd803e 0x864086800f00e2 0xb240de89dd0446 0x14040b082eb17a6) (w 0x1f43c781a11eda 0x6f600f81150ee2 0x3ae4122834b0f2d 0x8663c989e5043e))) (q (q (w 0x1c410c892b1009 0x43400780e3141a 0x6840de8803054e 0x584134807d0f1e) (w 0x1e6c08a87711eda 0x2dec5a141bd803e 0x6f43c680e704d2 0x201c27386688433)) (q (w 0x355c1d8821905d6 0x2d0c3c782c91136 0x6f43c680e71132 0x7c3cd850104d2) (w 0xf447d08cfe837b 0x226c6ab83630762 0x4540de80a48433 0x88e08a80a4837b))))) (q (q (q (q (w 0x3c0878c630f1d 0x1e34013879510c6 0x2a6407681bd0f32 0x1e5a113c92b04d2) (w 0x1e3c04a84151d52 0x104514878d10ea 0x39c0ef810f008e 0x2d0c4318227001e)) (q (w 0x1e54134891f1232 0x5841118799004e 0x2fa43cb41df837a 0xbac01387951336) (w 0x77c5bd801f0f36 0x6f60de82230f32 0x6f47b681150ee1 0x3440718a42822b))) (q (q (w 0x7c1348b630556 0x12c41c8401f822a 0x38e02e86b881a3 0x1a84091411588c2) (w 0xcfc38c82290962 0x112c5d08b75084e 0x6f62c18ca9088e 0x1b446248edd1fbd)) (q (w 0x381c648871510ba 0x130452a838b006e 0x8cc2ee82090976 0x8a20efc3ff0bc6) (w 0x2fb2104c5d71c1e 0x1b140b642238cda 0x9161bf8906844f 0x312c22582c91c59)))) (q (q (q (w 0xa1c3b843138986 0xcb62b88f1e8657 0xed21a5c0e506a9 0x10e44784355890a) (w 0x12e2df804a876b 0x19a21cc66d1481 0x9c56240678012 0xdce2c0837288c3)) (q (w 0x7da24ac57f1275 0xc0c81b41f78b5a 0x13062b988a88977 0x249a28fc4c30e41) (w 0x16041e345498c46 0xda61b483d0878f 0x17621e8c5771b7d 0x15ec1a145bf8b16))) (q (q (w 0x172e2c08a9e8687 0x298a2ebc0bf1109 0x14a455745d98182 0x3e6415f8f168cab) (w 0x3454142bf8c16 0x1a5e04e87628cd3 0x1ae619389110649 0x2f5a390cf4f0a8d)) (q (w 0x19bc3cd47638b66 0xf5618383d4900b 0xe42423ca2d054d 0x9ec49648618802) (w 0xd1426188411896 0x32f45b28d8284f7 0xab2420c0c1068a 0x6b44d84875836a)))))) (q (q (q (q (q (w 0x13dc1bd8f60910b 0x20aa1bdc47d0862 0x20ae13f873701ea 0x164e26285930c81) (w 0x25ea454ca951ea5 0xa741508263041e 0xf241bf8bba91a7 0x1a2c7bf48f18a22)) (q (w 0x1432488c6551646 0x37543a9491f91e2 0xd8c59c84c10852 0xf3c05049279932) (w 0x31ec47d83ab1eaa 0x138c5ee8b991a8e 0x377c46940a18c46 0x234e31182f31bd2))) (q (q (w 0x38ea49dc6bf02d9 0x30a42348c5106c6 0x3c0438c86d71296 0x17a4672497b81ee) (w 0x3a4c5c03d06c6 0x8e01189a1a036 0x396a4d0c06b1341 0x235414849dd8bae)) (q (w 0xab44168a4293bf 0x16c441a482d9d62 0x1dfc0e187c293cb 0xc8413f4a11804e) (w 0xdb458e83cf19d6 0x1a64344870d04c2 0xe4c01b80610d36 0x130c726406187fe)))) (q (q (q (w 0x165c1a9854a86db 0x1f842448d48879f 0x1a6e2188fc88d33 0x160c3ee8b410fbd) (w 0x1a6c1ce86990af6 0x370a1cec4d106a6 0xfbc79746998b4e 0x12c434a87190e16)) (q (w 0x24a34dc05d00b2 0x231a01fc097007e 0x17fc07b86870aaa 0x1c3633b889e8aab) (w 0x132411b858b1ad5 0x1b9c34787310dd2 0x1f76338879a8e63 0xacc0f380e305b1))) (q (q (w 0xfdc4c98d570bc6 0x16ac3118cff0b16 0x38e78086970b5a 0x226c46f82b303ed) (w 0x1e5c34b8f0101c6 0xc643ee87891d8a 0x1e3c21f86790a02 0x19dc3cc870d1756)) (q (w 0x7de33b879881c7 0x38c3b883dd20a9 0x1c72386c1f70ce2 0x10841ad86050a62) (w 0x114c37083bf0052 0xa616482cf02be 0x1e4c0afc18316fd 0x1e540148a87116e))))) (q (q (q (q (w 0x1a5c68d85a51bee 0x3f0426980db01d6 0x1e5c3c686230916 0xa612e807d1d8a) (w 0x5fc143870d0f1e 0x7dc07186790ee2 0x9444840e38f12 0x3f0406d8dcd027a)) (q (w 0x7de245817f01b7 0xd6e071878f20ae 0x117c30082cf18a5 0x262460e836b1b5a) (w 0x16945ae83630f46 0x1e5c64c862306d2 0xdae2a68c4f0ee2 0xe56153860f0729))) (q (q (w 0xefe4258b110f2d 0xdac42583631b75 0x16943c7845f8cf2 0x19e41ad87dd189e) (w 0x16cc22f470d8f2a 0x1c343ef87f506d6 0x1f741ad8679189e 0xdae000896c86b7)) (q (w 0x33fc39284290c09 0x2a1c415858b0e4e 0x97c6cd889b06d6 0x37bc40382b5059e) (w 0x264a22fc6231312 0x4563118553022a 0x335c6be836b0319 0x101439d86231312)))) (q (q (q (w 0x1b443218ec708b6 0x3b143b881150736 0x1c3627383d70ba2 0xce41ad81b50729) (w 0x100c3ae818104a2 0x22d44b2878905d6 0x1e2c38682031a36 0x4543c887150c6a)) (q (w 0x190c22d84e7080a 0x188c3b885d11d8a 0xdac42e411587ae 0xd6e31189891716) (w 0x366c5a2805f0e61 0x162c1d589930c76 0x188c4c483d706b6 0x741c9435b9bde))) (q (q (w 0x2d1405e82850ba6 0xad4258868b05a6 0x26721b5c9890dc2 0x2ab46cd845f0ba6) (w 0x3c044bd80f506d6 0x201c655835b072e 0x45478c88431bde 0x3b143b8862307ae)) (q (w 0x275a08ac5d11d8e 0xab415582eb0c1e 0xd6e0da8ed901da 0x36e245883901b5) (w 0xb4c44d8fa51689 0x1e4431180db0f16 0xd6c27384050f1a 0x36e1eb845b0c86))))))) (q (q (q (q (q (q (w 0x138c6b284bd2095 0x3a8442880290f22 0xf5c08a85d10f12 0x1744763811501b6) (w 0x285c1df40298f2a 0x17441b1898f0abe 0xa42bb85a50a9a 0x169434b878881b7)) (q (w 0xa606d80290aee 0x9fc06dc0190319 0x1b74167825f1afa 0x6640e541158d96) (w 0x6cc08782ac86d7 0x2e145e08f5a821f 0xb446d043958862 0xdc01d8122872f))) (q (q (w 0x2ce0a180b2806f 0x50e26b835308b1 0x3caa1cac10b0729 0x2c644ea80b5125e) (w 0xf5e0ca8ba4877f 0x117e08381b31835 0x139e49880b51631 0x34922afc3071af1)) (q (w 0xd5c16141ab8356 0x174e1078daa8aef 0x288a34bc0dd1419 0xf7c6a8470d9a62) (w 0x1160228b8487bf 0x112392c0251d1d 0x6d44d040458082 0x1cee39f8a8e8e63)))) (q (q (q (w 0xaaa065c0cb026d 0x1c6239fc2ad1416 0x6d40e847dd8d32 0x19e03980669057) (w 0x3c123806b14c1 0x183c308827111ae 0x1ce667845f036a 0x6e00e801b10b1)) (q (w 0x161c7e68d9b1511 0x21461678ecc9073 0x119e23383cd08c9 0x333c0da85c7103d) (w 0x40c2f2407380e6 0xa5614a82988207 0x63c007887d1451 0x1cfc0e74299832a))) (q (q (w 0xa9c0f981ca8bcb 0xbd42d9884a8e7f 0x1405b8736913f 0x1cde64c84b0800b) (w 0x20d44218dc91f55 0x188c29489bf0c96 0x16440c3853c925f 0x264e2718f4892f7)) (q (w 0xc124ebc57b0fcd 0x126423c4a0b831e 0x43a506c37915be 0xd1c40e410f860e) (w 0x10c67b81e0903b 0x205c2fa4a17835e 0x63c0e545f58b82 0x2b8c3058b68902f))))) (q (q (q (q (w 0x272c2e084fd065e 0x170c0d688469453 0xccc6858290908f 0x12044468474945b) (w 0x26a41ef8cf29483 0x1ac09889a1001e 0x2914741413180ca 0x88e24289f10446)) (q (w 0x7ea1efc5991115 0x35dc60641fb8812 0x20fc493488b89ee 0x1b645928ae50722) (w 0x1b66294857b06c6 0x20fe77885971959 0x288441a8d6f0981 0x400c47982168983))) (q (q (w 0x19c25d42178b76 0xd5450483a30836 0x13dc49184851f3a 0x6060c0846e80cf) (w 0x171c0f081931251 0x40dc331862f0746 0xcca1aac52d0cc2 0x171c0f09033048e)) (q (w 0x106e33086630c5e 0x3bac18482bf065d 0x222c6bb83e110ce 0x13dc218847d1ec2) (w 0xcbe0bf833a8613 0x219c2298bc71691 0x27f427983a288df 0x1ecc42087b08977)))) (q (q (q (w 0x33ec33044f38f56 0x72a41ac4f71772 0x25fc74a4923942e 0x16ec63982530376) (w 0x24a67eb89a6924f 0x24541998a0b1231 0x17dc1d149a184a6 0x274c0bd83a2934f)) (q (w 0x2320bdc17f13a2 0x20f41158095025a 0x232096c5a318be 0x7440fc8ecb0092) (w 0x7e6036824903a6 0x20f613489c919dd 0x1d045ac80dd1485 0x1a4474e40dd819a))) (q (q (w 0x272630a86829353 0x1ed458384430f61 0x1e5a4e8c7a90f56 0x7e40ab4935926a) (w 0x42c68a893502c2 0x1e444e8878b0f1a 0x214c22187da82af 0x313c3c681f9813a)) (q (w 0x274e7c587ba93a3 0x55c3c88c4f13a2 0x3c2c0c7838082af 0x55c3c487518ea2) (w 0x1eac04e87ac93a3 0x130c47787de8f5b 0x7c3c8878d013a 0x55c4e889d30f5a)))))) (q (q (q (q (q (w 0x311c49a4157989e 0x55c3c8878b0f1a 0x24d6756839a82af 0x372a4e8c8d515dd) (w 0x130c66e49fd83ce 0x285e08b8a0b90a6 0x55c3c5878d08b6 0x7e44e94a218f22)) (q (w 0x2c3c1944a43989e 0x8d43808ded1902 0x2cbc1ff8e1b02d2 0x1f443e987cb08c6) (w 0x274c12e81171486 0x55c5108791189e 0x288657f865c846b 0x364036812d1e9e))) (q (q (w 0x5843ca875d0f26 0xffc6c3851109b6 0x1e5c2618c81162e 0x8d43c686150d06) (w 0x26a211ac7910f16 0x24e43b849a994d2 0x40541a28f689487 0x364c5678b9f0792)) (q (w 0x59c3ce8ff115f6 0x8d42618a430f02 0x1c2478e4a4382ae 0xf3434c85bf0c72) (w 0x1a0c72584ef1ba2 0x59c5b7849d098a 0x1ddc3e887d3128a 0x55c62786431486)))) (q (q (q (w 0x55e3c58615046a 0x18245f38b4708e5 0x1e4211ac6610cc6 0x95473b415782ae) (w 0x11ce3d8875f1e9e 0x182622188530f61 0x247e16984c3123d 0x295a3a8c75108e5)) (q (w 0x130c6408751068a 0x1b40b78a228ea3 0x1d443b284910f5a 0x23c41648ad91902) (w 0x185448f84c30a1a 0x11ca248c09d02ae 0x1b343a34473962e 0x312c1d78747831a))) (q (q (w 0x214c2618c151c8a 0x34540f182d306da 0x18240fc85d10216 0x7e4612847283f3) (w 0x7e60ab849102d2 0x33409581291079 0x3aec2218aef01ba 0x285a06ec1f91d72)) (q (w 0x2d6a06ec0dd013a 0x3d3c6268291067a 0x32b2095c7930253 0x4aa0fcc585067a) (w 0x37606e8b1701b2 0x2d434681f90895 0x3ae426184430252 0x29448f40dd81ba))))) (q (q (q (q (w 0x7e43d8412981ba 0x13bc6c48ae11a9e 0x14341e48acf013a 0x2c12095c4c30a22) (w 0xb24321812b0e06 0x4ae261850d11e2 0x4ac0b3801f0ee5 0xcf429387208257)) (q (w 0x1df21b6cb1d1656 0x36245708d4f03f2 0x3c4a0fcc09d09de 0x17440fc879d205a) (w 0xf245cf8acf013a 0x29426185110a1a 0x55c09486430256 0x110c75c412981ba))) (q (q (w 0x1c0c5aa873e8257 0x7e675c8f4f04d2 0xa6c12d83850625 0x1b9c1788327040a) (w 0x2e7c28883c91ed2 0x130c54e850d159e 0x3d3c0fc8ebb1e82 0x4a475c85810256)) (q (w 0x3760ab85d101ba 0x2172094c49f0941 0xbb46698bb31652 0x2f3c4c88fa9048a) (w 0x6412e8b2f05a6 0x4ae2bd89331fee 0x30dc11f89231c21 0x3d3c77d80d90702)))) (q (q (q (w 0xc944248e2a82af 0xe6c38a81550652 0x37606e878c83f3 0x136c0768ae910c1) (w 0xc4e5ab8bdb00be 0x1bac3798f150229 0x264412282070472 0x59c1698da70ac6)) (q (w 0xebe2fc8b30870b 0x112a06ec0dd0f15 0xf26829868d1812 0x38ac6698d851cf1) (w 0xb4c4c8832505da 0x3743c844739fee 0x42c0b9813a81bb 0x5cc69e87888277))) (q (q (w 0x12465188c9d090a 0x216c4c486211035 0x20bc1768e790f2e 0x11cc0b0813501da) (w 0x24cc05d80b504ba 0x121464e84910f2a 0xb4c60a84f71462 0x4ea248c0dd0106)) (q (w 0x3c0c67a413b890a 0xe8c10581a7078a 0x3b406b88c7105e 0x2ec6688135001e) (w 0x305445b8931016a 0x97464e8485022e 0x35547e386c881af 0x12fc31c801b031a)))))))) (q (q (q (q (q (q (q (w 0x2d4223844910b2 0x121450981350842 0x3a045188c9d191e 0x216209ac2cf05ae) (w 0x1b843648dcf031a 0x82c0d380110d1e 0x424463882f001e 0xb5c167813501da)) (q (w 0x4ec3d4817301ae 0x28c44f88c8f193a 0x24143e187c509ee 0x313c06e86150922) (w 0x1d2c5ba883a81af 0x63436486d10dc6 0xa1426381ed0c02 0x243471a863704fe))) (q (q (w 0x376c60a87710182 0x210443b413585a6 0xb4c09a8531068a 0x8b42d785e0826b) (w 0x1b24371868f07de 0x38d414281ed031a 0x125474080c120ca 0xb4c6ed87f50efe)) (q (w 0x35c1698c15026a 0x2dd45f84135989e 0xa142fe86011312 0x3a0460a8ddb04fe) (w 0x1a6431c8ca88277 0x238c2ad449196ea 0x1774102900506fa 0x18e44d68d55032e)))) (q (q (q (w 0xb5c2488b8d097e 0x323c74088510276 0x1f0c3e287750182 0x35e62780d7026a) (w 0x3640b98cd11e0d 0x4d627b8a31090a 0x274209dc0dd01ae 0x18c04642058342)) (q (w 0x24ac46a815300fe 0x1dc04083a2811b 0x206205803f012a 0x25403a807f03c1) (w 0x41244948517007e 0x54e03180810742 0x10dc1bc81451f7d 0x5161d0839f0c5a))) (q (q (w 0x2a405884770a41 0x1e46158411001e 0x1e2203cc3a306f2 0x1e4a054c8d50342) (w 0x1254054878915de 0x51c16340a98f2e 0x2340a980810c5e 0x23646a806302ee)) (q (w 0x317c2e683db011d 0x23dc16386650296 0x92411e892b03c2 0x13dc0bb8063011a) (w 0x2fd2046c75d11aa 0x54c04082c1086e 0xd1c003408180c6 0x4fc08e86b70726))))) (q (q (q (q (w 0x98c15b85db053a 0x29a46ed86271bfa 0x1b841b080d0800f 0xfbc3b4808f9186) (w 0x8ac0408007126a 0xc941918a6902c2 0x12e404682eb1b46 0x2d446a8fb71752)) (q (w 0x1e9474080a91bb6 0x39f40a94081989e 0x1e4c3ae8f4f186e 0x2c60bb875c811b) (w 0x355458a83ef0bc1 0xa7a068ce811bb6 0x17f45e885df0aae 0xbac06888fd0b1a))) (q (q (w 0x23a0a3c2f105da 0x1e943ae408f87de 0x17ec34c8a348297 0x163408c80f301de) (w 0xca4068814711fa 0x34617882ed1bb6 0xf146f1814500f1 0x13dc3ca80d1126a)) (q (w 0xbb474082931bb6 0x313c3d280b10296 0x2c40408495011a 0x1e63b880a90f4a) (w 0x37f400385d51f59 0x1c0478b14800f 0x29a41928da31d02 0x1e43ca8323045a)))) (q (q (q (w 0x1e5c62787710152 0x1c0c3c387ec800f 0x1c0c3c940798f66 0xb2403c8c8f0f12) (w 0x1fbc5c8829080f3 0x1ed40d0870311aa 0xb2462780790fea 0x1b847de87a680f3)) (q (w 0xbc418e8ff11c56 0x3ef425881268103 0x3fc4046c6e50dc2 0x353c0cb408f883e) (w 0x2ea42488cc70452 0x46432882a08153 0x23c19080a901a3 0xb54166808114d2))) (q (q (w 0x1e662780790f2a 0x3fc419388c30119 0x1e43cb408194d2 0x37409d8771000e) (w 0x1e2c06e808301ae 0x7ec6f040078f1a 0x19b424289f10446 0x71c279407989ee)) (q (w 0x1e43b98e411ace 0x236169800701ba 0x7ec30889b906f1 0x23e2428b6d18b6) (w 0x18dc06bc7471075 0x3046c1890d050a 0x23c3b882d3182a 0x19b42e8843903c6)))))) (q (q (q (q (q (w 0x23e06e84f7000e 0x8d409dc2eb1bb1 0x13dc03e866d090a 0x332409d8834828f) (w 0x51c3bf847302c2 0x23448589310176 0x1c3368c15011e 0x37427b82d300fa)) (q (w 0x23606e807d0f1e 0x1e606e8079000d 0xe8c2cd807b0401 0x28cc330818f0c5a) (w 0x23e27b866d1772 0x2fd42e182c5061d 0x19b421b84cd190e 0x1024605413b89ee))) (q (q (w 0x19b47a785f70746 0x52e173808e828f 0x54e125832505d6 0x7c0a982c91231) (w 0x3743c48439031e 0x17ca0a9c08d000e 0x1dc20bbc5a10b82 0x5dc1d1407980f2)) (q (w 0x8ac6648415028e 0xc9419181611eda 0x19b451982eb0276 0x239c0a5414789ee) (w 0x23400381470496 0x1e40a9829301ba 0x12e42e0821a828f 0x105412a8bb10746)))) (q (q (q (w 0x19b40b08f6d1992 0x52c04087948297 0xa4c27b82eb0276 0x28cc125808e8103) (w 0xb3427b866d0102 0x1e40a382c905aa 0x54c04680dd000e 0x1e3406e80831cc2)) (q (w 0x1e610781a8800f 0x34e2003c0070f15 0x40c085800f193a 0x2063c48171021e) (w 0x2ec6e78f790fb9 0x23612e8ddb1262 0x97404683af1ebd 0x91c11d8e9a811b))) (q (q (w 0x822047c3310456 0x23c1758dd90922 0x130c1ff808d0592 0x1e443cb8e8108b6) (w 0x313c143811702e2 0x20600387950102 0x24542af819513bd 0x6f46c3408f821e)) (q (w 0x1e443cb8e570986 0x1e2404787950ee2 0x30fa06ec081000e 0x1a346548ba10922) (w 0x84c7d6413b8986 0x376473c88551516 0xb3c09d80bb0186 0x1e047488e81011a))))) (q (q (q (q (w 0x23612e84c318ba 0x32a41f68aa30a15 0x317404680c1171a 0x23612e84c304f6) (w 0x8a405488c31359 0x21445d4849105ae 0x1fa43bd87a1102a 0xb246ed408d811a)) (q (w 0xd847c48d191686 0x29541c8835d06ce 0x6f405a80b9023e 0xffc6c388ef09b6) (w 0x1e443b887970986 0x116c18c8643011a 0x3743ca86150932 0x2060038c4f0102))) (q (q (w 0x26c2046c0071fd6 0xc1c1ea80a9908e 0x239205cc66f0ee6 0x2e43c483131502) (w 0x323205cc66f0af6 0x1ecc3bf83d50592 0x1df205cc66f0172 0x1ec206ec773040a)) (q (w 0x8d4181830707be 0x2bec54284db07d6 0x594559413b8cde 0x2c5c06e813b02c2) (w 0x2e633780b90c86 0x1e4c0c183c5134d 0x9ec3b88921171a 0x97462e87950af6)))) (q (q (q (w 0x130c33784ad04a6 0x23430a84990172 0x269a05cc0070102 0x94c3be8a291e9e) (w 0x2aca06ec4ad0cde 0x1e542bd83131502 0x190c05c8b1701ba 0x23430a84990cde)) (q (w 0x2063c880070102 0x19c40bc846d1c5d 0xcdc3178856811b 0x16c50140b98cc2) (w 0x27fc016829081bb 0x1c73280808277 0x23dc50d40818f1a 0x8ac123823b19d6))) (q (q (w 0x4c42c41478662 0x4e00d8a55002a 0x12f426286391f19 0x52e0b888a2802b) (w 0x313c0a9c09d0f1d 0x31fc4eb41778102 0x2747f58f3f0182 0x20400381770f1e)) (q (w 0x65e04081490f1a 0x15475d80f70249 0x272c0e989a102c2 0x27475c8f3f1e9e) (w 0x5dc129866f0f1e 0x1c0cb82870102 0x68c4c687ce82ef 0x9a448a89eb0e06))))))) (q (q (q (q (q (w 0xe4448e88a4838f 0xd8c1ff8463197e 0x7ec1e985b683f7 0x32644078fd908d2) (w 0x3dc4af81a5131e 0xd8c2bd81c70f56 0x1f443e587cd0eee 0xa1c040864302ee)) (q (w 0x65c0468007032e 0x413c0904007800e 0x23672b89328103 0x5de4288aab1c69) (w 0xbfc31380d71af9 0x8e457e8177017a 0xc9410381150dd6 0xb4c0b38991201a))) (q (q (w 0x26442828c5c82ef 0x71e2c78e4c832f 0x371a100c46709d9 0x6412e86a3032e) (w 0x10ea0cbc9331fee 0x183c4654205831e 0x16142a58545067a 0x88e0b98cf88437)) (q (w 0x8f6261894119c1 0xb164a1833d167d 0x223a152c2a51dad 0xf22028c1cf00a2) (w 0xb2410d42c7982e 0xce411d8f8e8437 0xb5c5de430f82f2 0xc4e498885910a2)))) (q (q (q (w 0x19bc1298e750ee1 0x16240ef83728673 0x36bc53584ee83bf 0x29f43c98b6f068a) (w 0xdf6505878a86e7 0xffc1a281df0725 0x116c1be41df8026 0xdca1bec7910f12)) (q (w 0x45c3c58797014a 0x4094052878a86e7 0x190c1b9439f822e 0x3b542988cc108b6) (w 0x1e44003854d073e 0x1eb21b9c37d0f12 0x77c3ed437d9d32 0x110c660809d0fbe))) (q (q (w 0x77e1b9879106fa 0x77c3e2858313a5 0x1cc42f241df86e6 0x14b44b081b50216) (w 0x1821cfc77106e7 0xffc099879f016a 0x1e4c727834f068a 0x327417587971cf6)) (q (w 0x116c085901b055a 0x15341cf87711982 0x347a030c007036a 0x1e421a7c47b0cb6) (w 0xd743cf406180c2 0x220c30787c1069e 0x42c6928373055a 0x1f143df877507fe))))) (q (q (q (q (w 0x1c0ef81b500c2 0x109c0608d2680c3 0x175c149845b14ca 0x59c09381210066) (w 0x1f921a7cc6f0182 0x33041a787e91162 0x77c030878b18de 0x27e402785e480c3)) (q (w 0x6d4296899f1cd6 0xd3c6608152869f 0x18600381df00c2 0x28c464e81731145) (w 0x1c24284f71412 0x77e7078d0082a7 0x1840a9808d0ee5 0x2aec2208942811b))) (q (q (w 0x242c45887b082a7 0x1ed21d0cc6f1982 0x1e2c04683a11216 0x78c66981de811b) (w 0x9dc2a5901f057a 0xb1405d81730972 0x1de40c18c1517be 0x31bc7fb82d31266)) (q (w 0x241412e807d0a62 0x234030837d0c2a 0x9de45887da83bf 0x24143ef858303be) (w 0x18403e8615011a 0x1c637839e811b 0x42c37c41df811a 0x1df40b98a31090a)))) (q (q (q (w 0x350a053c2d3014e 0x1e0215ec4850216 0x6d427b82bd014e 0x1c0ef8e431982) (w 0x29e3c58061011a 0x160c13b834f000d 0x23405389050fbe 0x18630a806100fa)) (q (w 0x3492046c4430f21 0x250a053c1b5103e 0x77e3d7891b182e 0x1f941a2858102a5) (w 0x9747fb89331416 0x29c3b8415385a6 0x234169815303be 0x116c00380610b76))) (w 0x37d2046c78b1ce2 0x77c33a87791d6a 0x352c26188bb0886 0x53c2d3000e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,18135842856281024625795076),(3,140203169316985),(9,4169432588349610565637),(10,2292169807874229059308969219538988),(13,37936842579973),(15,100609676443681),(17,7932924201697455186054),(19,2040039),(20,572023680713547829),(21,62129185718357),(22,1031448573710205077),(23,8302007727800624390277),(26,252569994295902161459331932164),(27,39034340671495),(31,7674638256168252833927),(34,972895731307323527),(36,13825794191),(37,8892371079507343696007),(40,1035937327917334664),(43,508963937195270151),(48,77077876392456672711974965),(51,633902377990592743962234593433),(52,314470925711986937148620578848),(55,122602056712224),(57,1148544911525994649),(60,4095438422831675006982),(62,123703179010133),(64,14646962521644095184916),(65,123709420413013),(69,67073766473773),(70,631417127814497179809683775541),(71,1148536115432972340),(78,66527433515093),(80,38387527302857481381142553),(82,123155503390753),(83,347128061796519906955634633027017066856501),(84,77380661380287484873121975),(85,69823915677937673894011027),(86,62128917299292),(87,100067571884085),(88,15100813328),(89,945858736152543379),(92,77380661294719091953074336),(98,140750441865361),(100,3099287203109908037636),(101,118757994471574),(102,864791744037937204),(103,117108257235078),(104,2089298657723290842374773225496597),(105,14295408774),(106,117107988783156),(107,302091223198223574549978718212),(108,10268876852),(109,1315106069726666773),(110,508963937061052421),(112,7969952790684990742580),(113,1157548813655220406),(115,14295408692),(116,117107988668468),(117,69822679785517),(126,76775645023141755545460919),(127,84023517582450822507331602),(129,1148524020133732499),(135,1148536115432972423),(137,106113676812308),(138,1769969632695140396),(148,53882311630898),(149,36573806509506618376757280),(150,326710787595983853626409625164066079957072),(152,8486470648442398122121),(154,1148541614467260468),(157,1031440875518197812),(161,1031443076219510932),(162,5172583968452747775443882183164038),(163,5172564152646300072867170058305633),(164,123709421158521),(165,972883632652877957),(169,4624944023343359973188044824420376),(170,224854490456110),(171,132506520330292),(175,129757876101157),(187,311994743512650738534988554265),(189,77380144799408473029222553),(190,1013428673683046545),(192,9445881507352281227316),(196,30527775292244086690578438),(199,11611185204),(202,11074052148),(203,247617327518313516669291896856),(205,11610923060),(206,1085493419445690420),(207,8449626716382547722292),(208,118209782014004),(212,2140065532221906542598),(213,8892299018064343801992),(220,1148544913941913775),(221,9408924972109620846768),(222,299615645461923311531780677652),(224,1148550411633352743),(225,16711688345),(226,633902378359572668578852773920),(227,454914145067212853),(234,14905541230836763238432),(236,220455974060076),(244,572010483352510489),(248,69823436044574058253271172),(249,12819341489),(251,1013427027100229785),(252,17282012711237326575372558300873080864),(253,302091525577423591775132114969),(255,15906668685),(256,866596112205286806849086701590),(258,132502762094644),(260,227806962269929492498805596184),(262,30239925592079),(264,2576118579078961000193125115068422),(265,61026586763311),(267,77380661425349872177651920),(268,4685936918266242564156),(269,69217054195936639607873588),(270,1035932929870848134),(272,1076464776828543126),(273,1013428673682931764),(274,508963939275997220),(275,1824010629938421776),(276,414377900196921350),(280,292766964148076561),(282,77380661330763833635692734),(286,53332018692116),(288,1031421083302281352),(289,8892344059559652221088),(290,53332421345312),(294,65289853517988371687202869),(295,72846488364282292471103628),(299,72845455346594921403482248),(300,9372026958920956649616),(307,436884899660726280),(308,12282388532),(309,12550823988),(310,12013690932),(314,8707709976289488437393),(316,2576145823130181102813050780991534),(317,468429893093990453),(321,414364154623983636),(323,12953264180),(324,103366039732276),(325,29139205824517),(326,97867541938228),(327,846774597487591476),(328,103365100077108),(330,255041944627725441412058374148),(331,572010484829167671),(332,1148518521367576628),(337,8191322751510859112615),(338,7047507517102942773384),(344,69826370838587),(345,33539064520726),(346,2361467000100808409132),(349,628946084029563664857626370054),(351,138000387440692),(353,968391031027605556),(354,1031414480796033084),(355,4645196740822593371972063572729876),(364,2361457992901419450412),(365,131951059804241),(367,12685107252),(368,106115557072948),(369,869298637636034585),(371,12684992564),(372,84122438541446),(383,4648863265240792809516),(384,72543961761470703555387444),(385,140200686117036),(386,106115691372716),(388,633902377621630835392586981428),(391,140752589430974),(392,125352849317948),(393,3689596541861561008132),(394,140204444491989),(395,1144019321397625006),(405,12952436760),(406,508963389520404559),(407,9445746381770938777753),(412,140203907358744),(417,38387859384786503334289452),(420,2039910),(421,981903480318443653),(422,1842018978516606982),(423,1148544913942167735),(426,77380661335271281956339902),(429,1040432127760121943),(436,69825901289551),(437,125905893900421),(438,69214840559628945073799200),(441,1040457422433869977),(445,5172583969359257645680422563233926),(447,6376087612),(448,95668518723636),(450,2271887398270577312315581428604944),(458,69521204589672050697101465),(459,508942496181952557),(461,224306412503116),(462,77077470622645396767055958),(467,27808430162463454560198676),(468,1751935993403334700),(469,67076719624269),(474,8486502191234995904659),(475,1148550411634532545),(476,9445881516150925058238),(479,65289853261278248077926460),(480,571992890495377440),(481,572014334059495469),(483,4464566976134622248968),(485,8523489359),(487,1085493418573537444),(488,55313042265361691200700503),(491,959367336212602932),(494,15101239449),(495,1153054011127627949),(497,1787946645930033170),(498,8523413694331284504783),(499,132506655146159),(500,8191291231262276173935),(504,1837530776884428881),(509,4169459613798752854093),(514,139652338819167),(523,30226466282644251840389124),(525,77380661335267431719354420),(526,131956429430928),(527,508942495712141344),(535,14351972260597132320786),(538,8412688192238989238404),(542,5172586446448372684998147017162884),(545,1031377646686576693),(551,8449586183988720205876),(552,1121517267924459716),(554,1130522268021588116),(559,1148524020133732487),(560,77078245412924138787963070),(561,4169432591650964299855),(563,47834259382294),(565,7969961830873352577159),(566,12953559092),(567,68010047306144916779876404),(568,11602029744235765502899550109615044907713631207468),(585,97927160843895161135693894),(593,3542193743102302847003),(594,14757823148216879308818),(595,247607655189311302961954177030),(598,1148544363515281623),(599,954830197721931829),(600,218254735982601),(601,122608030015634),(602,1144038564260364443),(605,9445881510652964077758),(608,20937795382504471522075606384950853676),(618,79171347529760),(620,16711950489),(627,534854476440611348308944150581),(631,4649007398023202455628),(632,9445818456958974992544),(634,9445746396616225120401),(639,9371972933319761895556),(649,468429892288487460),(650,8302003222551192674454),(652,16712081472),(655,4132489554010965655568),(657,9408960980014576435345),(658,29017724939481407440912404),(661,213861857525859),(665,127006882062515),(666,4021845122763840700453),(671,16711868500),(672,468429891147636781),(676,69823350931503),(679,4685945929314257789010),(681,69825968316486),(682,3800475183379724541977),(688,619042261483807790925434208406),(689,35737685065760),(690,5172633488774476053746941877870742),(691,8781690634850322014233),(695,77077802691065268636467366),(699,8449577176787116400692),(713,53331481821229),(714,4685977452862583324757),(718,34155991687203214269472790),(731,20937612838342158098752097202355773458),(732,38085258954455229361668140),(735,11953999126450703745073),(740,9372026980363983831223),(741,66527232106504),(743,954832946501001269),(745,4095636583414302564358),(747,382835107062423557),(748,25995041347460474903633926),(754,100616455241864),(755,15089819488501457166344),(756,29138736037893),(757,9187455935386055524416),(760,122603130593312),(762,77380661380300130934710448),(777,1148542163887808564),(779,140204444623064),(781,77077913371529703443587097),(783,136904298922177),(792,1017933926738911410),(793,1148550411634614487),(794,1819524076029878325),(802,57180846399558),(810,4464575992126815543303),(815,7859159749997756465204),(820,66498963705999737238945927),(826,1148550411634270361),(834,213856219611140),(835,391858252256043033),(836,216055242866692),(837,218254266122244),(838,59380138156052),(839,213858904293420),(840,222652312633348),(841,1031445275444158597),(842,224851335888900),(843,1031422181471461428),(844,508966138500931663),(845,18777455058675928265903065816319016969),(847,3252501),(848,468430992672219143),(850,3350805),(851,3186967),(853,3252503),(854,4685977453959947206716),(855,3318039),(856,1315106070867517444),(857,3219739),(860,2398355982997856133142),(861,3350811),(866,3318049),(867,3350817),(869,3219749),(870,3252517),(872,3350821),(873,1819524072674353205),(875,3252519),(876,311997464038493770610849005593),(877,3350823),(878,216057927548972),(879,14646976032994075500562),(880,217707194990636),(881,213861052039244),(882,222105241501740),(883,224854020571180),(886,277313379838514087694780465161),(888,167681563672652),(889,216060075294796),(890,220458121805900),(891,614090803299736137216784990368),(895,38386863166017186210226230),(896,53332622712849),(897,125906699345972),(899,3252549),(900,3318085),(902,7969952807179208827016),(904,3252551),(905,3318087),(906,222657145061452),(907,14647120165776485146642),(908,217709342736460),(909,572013232131653685),(910,218259904036963),(911,224307217989731),(912,125909249589300),(913,3318097),(914,972895731307323525),(915,8214690355266556165292223898001429),(916,3318111),(919,69218973125751846554730556),(920,8523364136589280223366),(921,38085000704551694606196761),(923,1787985682753593353),(924,127008761233591),(925,972894627433701428),(926,9445818464106740195533),(927,851280946833703076),(928,864791743836618804),(929,62129185497105),(930,7859236316688711581841),(932,34156213156219589218418733),(938,1787976885586771972),(939,314470925970241356379577516064),(940,572019281996030039),(941,1080947483116970008),(945,4686022491058282971183),(950,9150233644883486449689),(951,463922444504588313),(963,62129185660980),(977,572019281996038231),(978,508942496047505425),(982,7896161326732369788982),(1024,56631157776466),(1025,104465886789684),(1026,141303418986622),(1027,8523595838),(1028,51682885672982),(1029,959370085729984564),(1030,59379802611780),(1031,53332421566486),(1032,110621398472192531379150926),(1033,382838957635182617),(1034,382838957366747161),(1035,96768634437684),(1036,8486398587000874860689),(1038,30226281747630826018979846),(1039,130857387319462),(1040,391843406298685460),(1041,572024230469492798),(1042,4685756755037546512428),(1043,8117549265121833009292),(1044,572017630178107414),(1045,127005875372168),(1046,9224331408041292513412),(1047,34088551882774),(1048,980486899010267923875134799940),(1049,972895731307806868),(1051,3542202753600629358668),(1052,38085332736920228326711342),(1055,72846230222468997331918900),(1057,8523726942),(1058,4685981958111478079510),(1059,9445881516148173234351),(1061,8523726910),(1062,132506252222647),(1063,69825297129527),(1064,3959857172),(1068,30240126828564),(1069,454899300049502253),(1070,3320765255823988736044),(1071,77077913330979720786182196),(1072,468427692258238472),(1073,12617670708),(1074,117110606028852),(1075,117107988676660),(1076,990910129816936500),(1077,2576165635006992634769922987827246),(1078,463918596079673369),(1079,572019281996005438),(1080,14832804046),(1081,508963939276259396),(1082,127006345191574),(1084,100617327526020),(1085,117110941712436),(1086,140200551833772),(1087,10805780576),(1088,69825498669118),(1090,106115557154983),(1091,8043753310768959438996),(1092,572010484225024017),(1093,77077507516135194125549774),(1094,118207768879236),(1095,1035927980860309638),(1096,100615582834820),(1097,572010484829126688),(1098,132504104517768),(1099,8855504629451168415892),(1100,123709488275508),(1101,8523579452),(1102,571992890495352870),(1103,69825901109295),(1104,10268876934),(1107,414377898989232148),(1108,38387896282753508818911248),(1109,33854018585810625662386222),(1110,572010485164728352),(1111,4685909891719199383577),(1113,53332153065504),(1114,572024230469156911),(1115,32989040255012),(1116,178676679950412),(1117,50581897388052),(1118,100616321007668),(1119,100065759912069),(1120,571992890495336480),(1121,468430989786751023),(1122,34088551882790),(1123,30240126844950),(1124,936832844864536709),(1126,4685909891720541560857),(1127,508963939276202004),(1128,3984965149812410818613),(1129,38387527302859678928003094),(1130,10000318516),(1131,9408857406568660320428),(1132,1040437078246555702),(1133,100617327837351),(1134,51682885673030),(1135,8523710556),(1136,571992890495377446),(1139,105565935550637),(1140,105007051874342),(1141,9445602264932790042685),(1142,1080989267109191734),(1143,62128917282848),(1145,1153054011731607725),(1146,1148550411433287887),(1147,140204578291884),(1148,423386198426705945),(1149,4685909891719534927897),(1150,67077793128493),(1151,572019279445590071),(1152,83015275585544),(1153,55531511914578),(1154,9150598488138068787264),(1155,53332622925856),(1156,1031448570488635484),(1158,414377899324776473),(1159,572010484694786101),(1160,20106683061891809215621439448955371524),(1161,414377898519330836),(1162,106115557154868),(1163,4685932415214894374937),(1164,103366375276596),(1165,1026920776303419446),(1166,8187912261),(1168,382836208453320729),(1169,837766298721116212),(1170,508962288934879285),(1171,9445881516150925041857),(1173,12685000756),(1174,55531511914516),(1175,314468205850280762412575965228),(1176,32989040254996),(1177,35737819324436),(1178,34155475169369098644045873),(1179,508963939007643716),(1180,508960089911599129),(1181,1765463834782605328),(1182,141303956250688),(1183,1013427027905290373),(1184,6174695484),(1186,508960090381361177),(1187,4686017986907825692697),(1188,382835108740366361),(1189,51682885427207),(1190,69825297104947),(1191,33854018585813373099032620),(1192,58337681351875366213795860),(1193,572010484829167686),(1194,1085494518219284663),(1195,69826572492892),(1196,436896998315434009),(1197,3136266277794537988117),(1198,117112149426308),(1199,391851654179504153),(1200,1040455773166428295),(1201,391851654649405462),(1202,4686022496006152257583),(1203,16711868629),(1204,594278926303732231058777817224),(1205,35738087776288),(1206,4685981933919268970502),(1207,75264044945690457300566068),(1208,50581561843732),(1209,16711852185),(1210,16711868569),(1211,83018967040070),(1212,5963711797206095146526712491319300),(1213,468429893160837165),(1214,33854018585804027250196524),(1215,1153054011731583152),(1216,16711868440),(1217,572017632325853206),(1218,999917878962200726),(1219,999917329072046233),(1220,67077793030189),(1221,215423027224516386338524807186),(1222,56631627538470),(1223,4058752127208035762198),(1224,35737685041184),(1225,4685936918815997894663),(1226,508963937195335697),(1227,572024230469492830),(1228,4685981958661636489293),(1229,16712081633),(1230,53332622925904),(1233,631419243840446817494164095028),(1234,8523409190731657134287),(1236,2292073236158125441925010654543876),(1237,968374535333134468),(1238,3431477246563149266988),(1239,9408965501208202059959),(1240,12953559214),(1241,69219341839909105416445972),(1242,495453140528439334),(1243,1153045212618424494),(1245,5460781243502124826676),(1246,302091525724938987123352444974),(1247,38387490413869084560539692),(1248,6752080354657738432599),(1249,7969961814378463568007),(1250,972869339471618183),(1251,572019281996062758),(1252,1157557060663509113),(1253,1148550409083945012),(1254,96768164552839),(1255,34155991790801950362615868),(1257,7896161332229927927872),(1258,67077793423420),(1259,1035951067718557792),(1260,12818833502),(1261,508963939276062756),(1262,3837305611786377175045),(1263,103365099962420),(1264,972894630654484501),(1265,136905372737689),(1266,4685941425715100115014),(1267,468430991934283783),(1268,56631157776406),(1270,1013431976379195542),(1271,103363288014900),(1273,8855473099851636269140),(1274,1080981565830127687),(1275,56630687973398),(1277,1837530776884404256),(1278,508963937866719277),(1279,124807187562548),(1280,544758604907153001017950543893),(1282,124805576818740),(1283,508942496181780497),(1284,8523395679932774555780),(1285,29319624348477141675319320),(1286,5030607101831722761240512524632198),(1287,633898146602546534286789836975),(1288,136896043286552),(1290,117659959222405),(1292,38387859393796452441759781),(1294,544997684566949905),(1295,990910129817288756),(1296,77380661366792627164446772),(1298,3099219650765100589062),(1299,6494006103054195196039),(1301,9408960995957830828192),(1302,77380661164111953040408628),(1303,1085494519158989007),(1304,1148541614467260563),(1307,1040449725718257716),(1308,68916889244808477129572404),(1309,1144039658134380649),(1310,15301812329),(1311,1026920778719633462),(1312,8191322759759008047236),(1315,25389729855899471699968021),(1316,130857387729079),(1317,9445881489758954578080),(1318,633898146602546530435076145214),(1319,65289927318511755197464628),(1320,3984965149814021333013),(1321,250089580487348004608691716100),(1322,508963939007627272),(1323,3837377684225969913908),(1324,382843355748802580),(1325,1787959290313760772),(1326,7121235933955757949020),(1327,155037179535383),(1330,3173083187703512612868),(1331,47832917008403),(1332,34088551653395),(1334,572010485097603104),(1335,106115690905654),(1336,140202699579596),(1337,463918594536169494),(1338,237713202851774116047855476780),(1339,572019281996062790),(1340,69822679752751),(1341,1076490610653593680),(1343,4685981960860727042128),(1344,12953329680),(1346,53332018855968),(1347,69826572492860),(1348,4648867771589467684908),(1349,4648867771589669011500),(1350,990910679573217301),(1352,6174498869),(1353,118209782145156),(1354,69827176046639),(1355,9408924967160811806772),(1356,117109935161396),(1357,56823350899569048402034740),(1358,6174548027),(1360,468430992873758767),(1361,468430992672809039),(1362,544994935452770372),(1363,486445941273698372),(1364,468429892825489444),(1365,33853944789819433645621292),(1366,69825297129531),(1368,990910129817288852),(1370,572024229395554336),(1371,57181383041069),(1372,69823350923296),(1373,486445941139210300),(1374,3099287204209620992004),(1375,108312969494662),(1376,1002769818794941442904845287456),(1377,468427692124086289),(1379,8117526774614506651700),(1380,38387527302855832113430532),(1381,572024229395554366),(1382,136903559790678),(1383,53332018831392),(1384,33853944789827131569438764),(1385,959364588171894836),(1386,100061396803607),(1387,1148550411634647206),(1388,103364361756724),(1389,30225359338372845508173830),(1390,1148548762098712766),(1391,999917329072046230),(1392,6107603012),(1393,1148550411030372524),(1395,117110941868084),(1397,8412688192243149996164),(1398,959351393092788276),(1399,125906363514932),(1400,109414628261896),(1401,1824027674583752780),(1402,1783495277937418316),(1403,1121518367771648213),(1404,508963939276161072),(1405,53332622876704),(1406,53331481591825),(1407,137999716352052),(1408,67103315556994605969236006),(1409,8523395679381877997718),(1411,62129185759317),(1412,572019281861812309),(1413,7969961801733610037300),(1414,7248552027),(1417,120411020501140),(1418,25692551701192929574240300),(1419,544991086759288884),(1420,65289853238760249941073980),(1421,277325772508900886745327173648),(1422,468427692862636064),(1423,47830903496711),(1424,29319845718424221232062489),(1425,3837386693622905561120),(1426,57181383442509),(1427,130307430326404),(1429,3837386691975785865248),(1430,6778691661),(1431,463906499438460975),(1433,2089231806845254059076751080964100),(1434,124807187431476),(1435,9799082121),(1436,311994743623349231121865490508),(1437,9408924974859943542960),(1438,104465887019183),(1440,9408924972111030304974),(1441,103366039601204),(1442,67077457584181),(1445,123709890928846),(1446,8302007727800893161668),(1447,119859250946199),(1449,136354877808745),(1451,53332622385169),(1454,69826572509278),(1455,572019281996062768),(1457,1144014920733589556),(1459,69521536635570073923379337),(1461,4169432590549506334773),(1463,62128917299232),(1464,7969961822626344386713),(1465,8486470664936548933766),(1466,62129319985231),(1467,227808170937485680697634340910),(1470,468418346409451527),(1471,129757876101284),(1472,17114800369),(1473,56631157776469),(1475,125908376657972),(1476,1842020078028251140),(1477,28413077566733106960080900),(1478,30226540074124144762257433),(1479,9445881505702342967468),(1481,4685905391419516428350),(1482,1013430876867567764),(1483,508963937061117969),(1484,69825498636350),(1485,53332421566496),(1486,62128917159968),(1487,50581897322528),(1488,52232909922324),(1489,1126026915805282482),(1491,990910679573217413),(1492,30238247649287),(1493,117659958190103),(1494,436884899660742676),(1495,1126024165750923316),(1497,3579091720553550413856),(1498,9445881521099398504670),(1499,1031441424602669108),(1502,3689610048812018343940),(1503,103364361871412),(1504,972895731106570390),(1505,9187478466036428349572),(1507,972894631594926228),(1508,91268592312357),(1509,9408879927867479834831),(1510,9408960992110882447510),(1514,999917878962176135),(1516,136905372737751),(1517,53327991848977),(1518,572010484829003831),(1520,76775202269732942950096981),(1521,1085494519158644788),(1522,66498963782546636447826065),(1524,69826572509246),(1525,980482665629869768148489871384),(1527,16108069005),(1529,571992890830938160),(1531,571992890495352854),(1532,571992890495377430),(1533,4685864843627626668057),(1534,572013784035155990),(1535,508967238012248081),(1536,131957301805245),(1537,999919528296767623),(1538,4685905389770248912958),(1543,4686022496006420889647),(1544,14905478150204336472081),(1545,1013430327178879126),(1547,954863183070994486),(1548,752158319288533062),(1550,572019282465882216),(1551,9445818464106001842352),(1552,508963935114895367),(1553,98410317651988),(1556,423386197419933718),(1558,2089249138005804045390101610545156),(1559,1144046262788145329),(1560,132506654728328),(1561,47834460635158),(1562,1837528577726980174),(1563,102815344263220),(1564,38386715538020300621275180),(1565,136904298733751),(1566,127008962560183),(1568,549501283926122566),(1569,4169428084752600719385),(1570,79171347292193),(1572,1842018980395655174),(1574,1031432077814431796),(1575,131956831363177),(1576,423386197889835033),(1578,67076383744045),(1579,77380661380311125580972207),(1580,423386199433338905),(1582,50581092057133),(1584,391858251249369095),(1586,8522967770889374326806),(1587,140204444491929),(1588,14832099388),(1590,38387453461827544915828780),(1591,1031371048274534425),(1592,27204004159657838140555282),(1593,1148550411634614491),(1594,127008962281581),(1595,9445746381771072995481),(1596,17114800353),(1597,69826371133527),(1598,17114800321),(1599,53332153114644),(1601,130307430523052),(1602,96768634192005),(1604,16118796218247631296296920847959080966),(1605,4685887361076544569390),(1609,454892702778163205),(1610,55531511930965),(1612,56630687506451),(1613,277313379838514083846355468292),(1614,10268852361),(1615,495453140528414807),(1616,60480052568151),(1617,391843405828882440),(1618,4648867771589668995111),(1619,5172633476378964512527236532404272),(1621,51682885181459),(1623,31133160660864922755940356),(1624,4649011904371877331020),(1625,4169419075903608242180),(1626,1324114371378864147),(1627,67075914219597),(1628,21103766332862303684425424588553699372),(1629,90169886015539),(1631,508963388580823108),(1632,131956697145449),(1633,131947905663008),(1634,572010484829167648),(1637,53332421533776),(1638,508963937866604583),(1639,1148544911525994674),(1640,67103352950413652806238343),(1641,30225543850852327656562692),(1642,8522967767039405907993),(1643,38386900045993434027507756),(1644,544991085618315332),(1645,1022438075987951764),(1647,1319610221861216265),(1649,1080990362929848399),(1650,3763342978061292322820),(1651,100617327681673),(1652,4685981958661636407358),(1653,508967238012510256),(1654,38083524775852071021019158),(1656,572013781216305199),(1658,279802256386195085714495152132),(1662,999917329071923353),(1663,3542193746401240399948),(1664,30225359338372845508116486),(1665,4686022496006420889679),(1666,4685909891720541642777),(1667,69824827506767),(1668,4169455102501000265774),(1670,127008761372807),(1671,77078282297406185860087982),(1672,1783478785128718412),(1673,67074571878445),(1674,140200014872726),(1675,9408965508355497320620),(1677,572024226576769071),(1678,391847256133115929),(1680,117661570228361),(1681,90719708962869),(1682,968374537145335961),(1684,14227873885),(1685,279805884713302022934367354884),(1686,608036532934787092),(1687,4685972942113311342617),(1689,4685909891718528049156),(1690,423386197419933721),(1693,51682885427219),(1694,7969961814378463568008),(1695,572019281861550133),(1696,391851654649405465),(1698,7248248883),(1699,69825498636335),(1701,436895897461628953),(1702,436884902143983641),(1703,7248502869),(1704,126457663250599),(1705,38386973832958183657906197),(1707,8523710524),(1708,959364588171845684),(1709,572019281995767863),(1710,38387490413872933992087596),(1711,20937105661722705870220209271324483606),(1712,495453140528382039),(1713,572010485164728400),(1714,572019281593335895),(1716,972894628239057046),(1718,15436669071),(1720,9445881521099196784812),(1721,8855504620653464682548),(1722,2089231806845364757556692634509333),(1723,9408852906269715611783),(1725,27203708975707365537128454),(1726,3959857188),(1727,572024229798355023),(1728,3099363781346339233798),(1729,454910295635566617),(1731,62128917299285),(1732,6778740821),(1733,69825901322327),(1734,3173110225794890932244),(1735,468427692728123400),(1736,69826370871355),(1738,7248535643),(1740,423386199232225349),(1741,7248240693),(1742,270246217769164845),(1743,8523472967),(1746,508967238012370989),(1747,436884902144024601),(1748,391843405828792327),(1749,3763397025106856566790),(1750,549501284328996941),(1752,108308875436111),(1753,1819524072808636460),(1754,2619698896935045136423),(1755,544997684701659233),(1756,3763527634444456501268),(1757,468430990793498671),(1758,4685981958661636489263),(1760,240189082819664412155060797484),(1762,1787976884513071108),(1763,232759024621528839717696741380),(1764,468430992672546863),(1769,118478567708927282362368006),(1770,123616465476733266517180420),(1771,97926828761958441661038596),(1772,3173222820734921252885),(1773,6107603004),(1774,468430992873914404),(1775,67076987822125),(1778,508966138500735024),(1779,12953329760),(1780,572024230267854903),(1781,35735805804561),(1783,8523595823),(1784,106115624304785),(1785,140752589430967),(1788,11006967847),(1789,161085299392611),(1790,7248289851),(1791,38387564205356126589870105),(1792,1040432129505288244),(1794,35738289020960),(1795,508966138500735047),(1796,8449622213886928388229),(1797,999917328065290387),(1798,1148550411634647238),(1799,34088551882759),(1801,67626139557933),(1802,50582702825532),(1803,468418346409467921),(1804,1010193228048634083570570797104),(1805,31435871731116694447521808),(1806,9445881521099398504638),(1807,14647129172425581174790),(1808,869299194304921649),(1809,53881573171255),(1810,28412966872728175315566596),(1811,4169459613796068098093),(1812,106113677393944),(1813,1819489987813892140),(1816,136354542051413),(1817,62129320009796),(1818,59377990410260),(1819,391858251249393671),(1820,140200686117053),(1822,132506655170733),(1823,1153027620096893088),(1824,6715299436706505596949),(1826,50581561843748),(1827,88859885128365020432351286),(1828,90719508283444),(1829,77380660763244850986803225),(1830,59379802447925),(1831,10805780496),(1832,16174760113),(1833,252558508504491642501588156455),(1834,35738289135648),(1836,30830006724629745713192979),(1837,468421095188398085),(1838,125905893654661),(1839,15100813376),(1841,72543814182997471216967728),(1842,17114603713),(1843,8302034751048126169233),(1844,136905371680792),(1845,9408879933364970504326),(1846,56630687481875),(1847,126449676361750),(1850,1153061705292841113),(1852,255033179546553311831286497284),(1855,50583374045252),(1856,7583998029),(1858,132506252427473),(1859,4501514517922796019745),(1860,136905372147808),(1861,8707894630471481794700),(1865,38386715538020300755558444),(1867,88255274563518880117104644),(1868,1080963974248079414),(1871,69826370822199),(1872,572013232131596341),(1873,17593863929873),(1874,35735805788177),(1875,1751930493294796804),(1877,10268778512),(1879,4538191810746502094868),(1881,9371981942711529709673),(1883,125352446451797),(1884,126459139006569),(1885,1035927977974374454),(1886,1819513626642726956),(1887,1026904286045216792),(1888,7896161326732369723446),(1889,3689641581156839342086),(1890,16107118697),(1891,131949516218453),(1892,29139474259987),(1895,8117526762517664243845),(1896,508963937866588197),(1897,2097272),(1898,30831298131823994318561284),(1901,127008962683013),(1903,125358352932996),(1904,79166984888340),(1905,77077839584536922911359158),(1906,292763115857379348),(1907,1040455768535539844),(1908,423386197420032007),(1910,100615582834825),(1911,109413219483783),(1912,1031444175731146949),(1913,436884902144081945),(1914,1040401339421220918),(1915,3837283092687386517525),(1916,90169886793780),(1917,90170222338100),(1919,4868310677429609781965477886173238),(1920,69825095983126),(1921,28110403106213564138962948),(1922,25389656068923175989297158),(1924,116011228913830),(1926,56631157776435),(1927,7010587004604886327383),(1928,56631157809239),(1931,138001326964788),(1933,4649079440771954163756),(1934,14905478154053365456928),(1936,110621398517234025747955790),(1937,158880638222340),(1938,10847153946333620658230),(1939,824228557643063383),(1940,83020040880215),(1941,117108257234996),(1942,869299194305052825),(1943,97926828761958442332684358),(1944,2109618216107587199033608698953798),(1945,1842001386330562566),(1946,27203967239144243122667545),(1947,1026926276277772352),(1948,1144046255204147305),(1949,1035933475532513344),(1950,1144040757646008425),(1951,1035911485299957784),(1953,1463717709329129476),(1954,983142),(1955,468412845562855429),(1957,33249297426088228964261943),(1958,544997684231725141),(1959,15369281588),(1962,69825297080375),(1963,1080995317645107374),(1964,631421964071223004235155488940),(1966,9372063008604333727829),(1967,67076719550524),(1968,1013431976379195590),(1969,83014805782536),(1970,1787958190802116614),(1972,123314566121771383975936044),(1973,549710364953614057675222622216),(1974,79169199546393),(1977,572019281593229374),(1978,126458401448087),(1979,1148544913740849359),(1981,17593863946245),(1982,38386900045993434497392686),(1984,1148550411634647175),(1985,1837521980522872908),(1988,999917878962077875),(1992,963853893275656326),(1996,97868145918004),(1999,8302034751048126169248),(2000,51133398310982),(2001,108313707839621),(2002,4021822604766240997454),(2003,65289853238753650522161189),(2004,6510190624),(2006,495453140528062471),(2007,50583239294995),(2008,50583239565331),(2010,126457864577158),(2012,279807698175818434919547650064),(2013,6166110035219378392697363514097697),(2014,1824004580007124998),(2015,549710364954037452123342520454),(2017,1148541614467752086),(2022,62129185398829),(2025,59379735519302),(2026,508960090381574231),(2028,67625804152854),(2029,572019282062991408),(2030,59380406648917),(2032,1769943792292634630),(2033,7637821338010592051336),(2034,16712081601),(2035,53332153065494),(2037,140203907358873),(2038,21442624430087),(2040,30238717452295),(2041,105007051874326),(2043,35737819324452),(2044,53332622827552),(2046,990910679573217433),(2047,29140346839060),(2048,98417364869254),(2052,14462706751190205644806),(2053,9408965510005369061569),(2054,436884902009765913),(2055,98531291680774055686422596),(2056,69825498677327),(2059,8523368657784918950023),(2060,972894627769270405),(2061,118209782268051),(2064,9408911456361728368806),(2066,247727118711201797),(2069,1035927981665927332),(2071,468418346275250181),(2072,25692551701197325070286852),(2073,106115557081140),(2076,571990141984759834),(2078,36875558263498165526577196),(2081,8523368657784918974599),(2083,314470321470447071964445335577),(2086,4685941425712012869679),(2088,38387453335714109019439118),(2089,414377898519330841),(2090,9371959417022582866041),(2091,123709286195287),(2092,104465886683271),(2093,123708011634800),(2094,314470623997072390003337052204),(2096,490925348289355796),(2097,69822545502228)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16042538c5d19a5 0x30c04e842318c2 0x54c12e8ff70176 0x130c22180a71176) (w 0x18416987911a96 0x1a547b440a7811a 0xd1c19f80f918ba 0x97471b84451866)) (q (w 0x2d041ae88d9078a 0x16043e08e0d15ae 0x130c3de84230ba2 0x23405387bf13a6) (w 0x20a046c061000e 0x1c030808d0c66 0x1e04583877c80c3 0x91c0c881ca811b))) (q (q (w 0x3c40f85c711ae 0x43c80d8f090c1e 0x1e2418381b5199e 0x34aa053c061000e) (w 0x329a05dc01307fe 0x18846ec8cf5040e 0xb247af823d116e 0x4c12e845b028e)) (q (w 0x14440b08d8709b6 0x51e261858307fe 0x383c2ec8faf0175 0x51a0a9c583118a) (w 0x1c2a6815305d6 0x1e5c261845b00c2 0xd1449240a7814e 0x29e0538790828f)))) (q (q (q (w 0xd20a9c533199d 0x1a3422585870036 0x77e12e84c30182 0xab40a9804f1cd5) (w 0x333c30781b5060e 0x8f6763878e82a7 0x77e3ef81df0ef1 0x8f213bc5830f01)) (q (w 0x136c80540a7814e 0x130c31d850b0c42 0x6ec2f783eb0b0a 0x94c33785bb0f22) (w 0x29e0308007014e 0x19e338892700cd 0x6ee667860b135d 0x14b47bb8a6f06a9))) (q (q (w 0x390474c88cf0f62 0x19c449386430f6a 0x20c03381bb09ee 0x8f60038061014e) (w 0xd215ec0670ee1 0x2c0c0a3835d13ba 0x20bc0d180ed0f2e 0x44c05c82eb118a)) (q (w 0xaf406088150592 0x249c27b823d04ba 0x29c041854d0ce2 0x249c762800700c2) (w 0x1c03080a70ce2 0xb41de8d72806b 0x14b47a785450a8e 0x3c0cd887c80c3))))) (q (q (q (q (w 0x6d480d81a1054e 0xcf440640a784d2 0x3d3c2a285470b0a 0x30dc0f040b98a5a) (w 0x2f8c7a783e7005a 0x224193419b8a5a 0xe6c38a85e71c56 0x2261fe816707e6)) (q (w 0x130c05c8b170f25 0x8f63c88007006a 0x18215eca3f0f59 0x1b8a1bec007006a) (w 0x62c3648cdf078e 0xb5428988cf0032 0x131c09a87731576 0x23b43d88d4f1fba))) (q (q (w 0x33043da87a91236 0x8f401a837d014e 0x3b42b240a7800e 0x68c14d829f05d6) (w 0x73412d860b0c22 0x7f41ac8025051e 0xb41de859f03ea 0x14b47a785450a8e)) (q (w 0x1e1c3cb4135800e 0x13dc05381350f26 0x1f43c7823d006a 0x5840ad40a7847a) (w 0x19b430a8905038a 0x38740ff82c10572 0x85c2f68e511906 0xe8c207897f11e6)))) (q (q (q (w 0x19b4319819b11ea 0x1c05385bb18e6 0x1df2053c23d006a 0x58477087810f0e) (w 0xb84516833b016a 0x106c0308303048e 0x20c493818109ee 0x8f405382870ce2)) (q (w 0xd63c68007006a 0x31c52383a90d39 0x161c06d40838032 0x1b9c6fe8d7d10a2) (w 0x27ec4c8822d0da2 0x29e1698167201a 0x61c041ce590105 0xd9402b40db832e))) (q (q (w 0x1b5c65a868a826b 0x3ea46888b6e8303 0x6345f58af8838b 0x24c442886cf03d6) (w 0x34ec712869110b2 0x167441c831283fb 0x371465a882f018e 0x30020ffc69f0dae)) (q (w 0x394440b423d877a 0x6d4153830b10fa 0x88468b429b84d2 0xa8a110c1db061a) (w 0xab415486651eae 0x2a2a110c60b0442 0x2a4437042a393fa 0x2dba15ccfb10d16)))))) (q (q (q (q (q (w 0x184c0f042c1814a 0x130c4d9868c8617 0x1184771865c86fb 0x18c21cfc60b04d6) (w 0xeac65743a184d6 0x11a400885fb0856 0x3b4448880f08ca 0x18fc0f7863a8753)) (q (w 0xebe143877c83df 0x1a447de80ef1759 0xebe1d787c0878f 0x19b4639873d0745) (w 0x3b47f943c98b76 0xd4218823508ea 0x2d40a1879287ab 0x1e5c169893309ce))) (q (q (w 0x12041ea8a71189e 0x291c7fb4143806a 0x27240a1878a87b7 0x2afc51041438f12) (w 0xe8c4c38bd507c2 0x3cac1dd873b14e2 0x27240a182c310d2 0xd42408431095a)) (q (w 0xe0c4808ade8287 0x17c37642c386ba 0x2c7419e8a1e8777 0xf6e1ed893287e7) (w 0x1a420a1c1430ee1 0x1d2418d8e2b000a 0xbac33185a319d6 0x136c12e89a9083e)))) (q (q (q (w 0x13ba1fec16716de 0x12e422d8fa907e6 0xb3437043f3893a 0x353470284b1045a) (w 0x102e0b38a691de6 0x161c1e687091e5d 0x23f42ee84ef1c56 0x198c31085a31f52)) (q (w 0x1e2420582eb0cc2 0x2dbc24e84db1ed6 0x10fc321894507fe 0x272401a843108b6) (w 0x1e5c0a18167189e 0x1dc20a1c78b0f22 0x102e01a83cd99fa 0x1e021cac4810729))) (q (q (w 0x102c0a142c18582 0x103e0d985e48817 0x2dcc240810b008a 0x136c1608045806a) (w 0x1143bd81430816 0x161c34d40458286 0x13bc05b869906c2 0x1e541698fa91b1a)) (q (w 0x23bc1ff849d1ed6 0x10c421f864316de 0xb060b3845b006a 0x6845c788671f31) (w 0x1e5c01a82c104d2 0x313c0a186150d06 0x59c2f84143808a 0x1140a182c18f2e))))) (q (q (q (q (w 0x1e22022c78b0f22 0x81c7d4885d05da 0x158c4c88325048a 0x2324622414385a6) (w 0xde400783c50286 0x2f546b68fb5020a 0x10c4240898708ea 0x294095440b806a)) (q (w 0x102e20587730efe 0x3c0a887250279 0x3cac5ea873b149e 0x1046218848110d2) (w 0x1e4401a840b0ee2 0x141dd440b8f16 0xfb458e8f6b002e 0x1e240958794882b))) (q (q (w 0x106e205879102ce 0x10de6a8804d08f5 0x135221ccf4f0399 0x10e424d806309de) (w 0x30dc1e78e510746 0x15ec3218f4f06da 0x13021b6c03501ce 0x2a742888b9f0586)) (q (w 0x14a459581f9097a 0x3ea401a86431646 0xdb221dc57b02ce 0xe8c2678145086e) (w 0xd41e7843108b6 0x10421c41459e9e 0xdb61b8847b009a 0x3dac55e82c31e8d)))) (q (q (q (w 0x10c421f8125024e 0x53c32f42c3806a 0x76c42f8091012a 0x6fc10e821f081a) (w 0x15402f84390eba 0x39440a2836d0586 0x10ec3c98f4f186e 0x3ea42bd80e71fe2)) (q (w 0xd408b85d10862 0x2463c4879502ce 0x1e4420d840b008a 0x3c70487b0812b) (w 0x1dcc1df8a31019e 0x11f42188d770f6a 0x1994310824c828b 0xb4c0a2882f05d6))) (q (q (w 0x3f0c076847d0862 0xf3401a8f6107c2 0x38cc3e04145806a 0x199422a833d06ae) (w 0x3c3d4882f05d6 0x1dd45b98a31019e 0x313c0a287c50f86 0xf847e180ed1aee)) (q (w 0x3d8423e84311116 0xb244e74145806a 0x3c518880b0f02 0x12e44198f4f06ae) (w 0x11f46bb886708a6 0x7b4260414f8862 0x6fe7198aa51bba 0x6fc3c9814f0715))))))) (q (q (q (q (q (q (w 0x2a74419833d0c86 0x35dc43384530972 0x1e5401a843108fa 0x10c444583c5189e) (w 0x1f020a7c03508fa 0x21cc518800f0aee 0xcf40a787c50eea 0x219c22988330972)) (q (w 0x35dc7b0835d028a 0xd4218804508fa 0x1ac0a54145989e 0x6fe2408a41029f) (w 0x87649888510029 0x1dc401a8431037d 0x6b48104145828a 0x1152096c12d1362))) (q (q (w 0xaa47ba8a9301ca 0x24dc332833d0c16 0x3d620dfc35d07c2 0x87e123823b0606) (w 0xd5e1bc8d511ddd 0xd5c23d84371399 0x33ac20e83e886db 0x1040e8822b04a2)) (q (w 0xdc423d804d008e 0xdc662780350862 0x3292184c6710611 0x18844c4824d05a6) (w 0x20bc46382eb0cca 0x3f0c07686430f12 0x10c44458f6107c2 0x1e5c01a804508fa)))) (q (q (q (w 0x1a4c58c876686f3 0x37ac2698e6701ca 0x3b423e878b05a6 0x313c1bc8a930f2e) (w 0x3d841ec8fc3028a 0xd423e84311116 0xd40228899008a 0xefe02f886086f3)) (q (w 0x69c45b8ed115b5 0xffc3ca88390546 0x313c463820b04ba 0x11c0208968834f) (w 0x3ffc10e88ee808f 0xe442f1811d0236 0x11ec382835d0926 0x10c421f80ed1d4e))) (q (q (w 0x87600983ff006a 0x1e5410e81a7105d 0x313c0a283190c86 0x1e5c3c4879106f2) (w 0x8d41ea8a6e834f 0x190c0d3847d0ce2 0x4b20d3c379006a 0x2a043ae86f7166e)) (q (w 0x1e443ca83ff17b6 0xed410f8a0d01da 0xc1c0a281170c2a 0x4b61bc81a7021e) (w 0x94459b80711fc5 0x3c0768bdb0eba 0x10c40df8e0b08f6 0xc1c6278145006a))))) (q (q (q (q (w 0x4b40d38379021e 0x6fe11082a8825b 0xdec3cb812d0f21 0xc1c08781bf021a) (w 0x51408b8035034e 0x8943c9412d86f2 0xa3416481831e9e 0x69e06a826d10ca)) (q (w 0x87c1ab836d1f7d 0x19920dfc0350862 0xf84170821d8606 0x65423d829115fe) (w 0xdc4007811101d2 0x313c21881a7037e 0x4b41848145022e 0xc243c8803506f2))) (q (q (w 0x1e5c01a8379025a 0x23e1bc812d011e 0xbac19e845508c1 0xd43c4882f126e) (w 0xb4c27341118f2e 0x1fa43df87af0fca 0x37c76d80ed0222 0x261c504847506ba)) (q (w 0xd404784310902 0x144ea8ec28223 0x16402e862105fe 0x26447b58461045a) (w 0xb4c0b382eb201a 0x1ed43d483ff1b4e 0xd43b884310c86 0xff2002c111011e)))) (q (q (q (w 0x4b600981671fe2 0x29a44628e0f0175 0x1a0c096878a828b 0x105442e412d8c2a) (w 0x7941228fa905da 0x3fdc6d382d3040e 0x4b43e28e6302ce 0x1dc400280350862)) (q (w 0x72a002c7910222 0x7840c9854503ea 0x195c0078ba304e6 0x11ec2b483750b8e) (w 0x20bc46280ed0346 0x14b401a8edb0862 0x1a0c1aa811185d6 0x3a64660852d1eee))) (q (q (w 0x160478615000a 0xd4240814f1411 0x36aa096c005011e 0xc0c4628e0f03c6) (w 0x168c109866505d6 0x151a0a7cd9b0bba 0x6fe7788ab11a46 0x381c3758fbb16dd)) (q (w 0x84c2dc86dd07a6 0x161c57c8d9b0bba 0x68c2b7421f87fe 0x3b441788c705d6) (w 0x10c42e2836f08f6 0x2f6c11b4221806a 0x45456d86eb01e6 0x168c2f082070546)))))) (q (q (q (q (q (w 0x53c332858d0b0e 0xffc12e83190c86 0x1e4a0a7c14505d6 0x181c01a8871037e) (w 0x18844c4821f0c5a 0x88418c8643029e 0x1dc43cb808f0a9a 0x1609680050f12)) (q (w 0x1e42096ccff16ed 0x2bc5d14005800a 0x10c40df862d096e 0x21c40a7c52d006a) (w 0x33042968f771d32 0x1601a808f000a 0x1ea447688d10f61 0x6fc6fc88c6837f))) (q (q (w 0xe8c2658459067a 0x24fc06f8edb005e 0x19c5188a09193a 0x23c218847d134a) (w 0xd40028fc301da 0x53c273877c805f 0x1e043ba8b4b05a6 0x23c218847d134a)) (q (w 0xbc3c48035000a 0x147445f8ede80cf 0x3f0c269814f08b2 0x10c4002847d134a) (w 0xbc3c4808f006a 0x2c43d28796805f 0x24cc16980b5005e 0x1e2400280670f16)))) (q (q (q (w 0x2d341d9851a805f 0xbc33884bb09a2 0x26943c4882f05d6 0x3b4047843108fa) (w 0xbe01a80051f86 0x3b6c1d180ab001d 0x26940178cc1073a 0x116c002847d1aee)) (q (w 0x1601a808f0862 0x21e2017c035079a 0x2a4c23d82af06ea 0x12c41c74067836a) (w 0x3b6c4ea87928157 0xbac23080670c42 0x23c2188da705a6 0x1e2c0028035005e))) (q (q (w 0x2ac2017c7910f2e 0x724010802510e2 0x171c46b82470322 0x19c810860f0b8a) (w 0x10c40178307199e 0xd4002808f036a 0x1e4c0728b188043 0x1e2c76d879705a6)) (q (w 0x11f47e18a930376 0xd404780050042 0x195c13885608043 0x19c4b08569001e) (w 0x330476d852d1526 0x10c400281b50042 0x2b4a002c035011e 0x1dc42408a09032a))))) (q (q (q (q (w 0x1a0c01a808f073e 0x1419580050c2a 0x25141f98b6e8043 0x1e443cb80350c86) (w 0x14017c117014a 0x268a010c78b0042 0x2d0c59a81b706ea 0x39c4388ac7031e)) (q (w 0x19e218887b08da 0x63c78b85c50439 0x21ec23680e700ce 0x84002808f006a) (w 0x19e6d884ee8043 0x11f46bb89a508dd 0x343400740df8862 0x3bc43168ba304da))) (q (q (w 0x3d3c2968f770a8e 0x37c0108cc11db6 0x10c40478005146e 0x2543c54005806a) (w 0x1d7454088188043 0x94c73a8771077e 0x572047c35d0cde 0x166c03d824f1a46)) (q (w 0x17041d18b4f09ae 0xbac33086630c5a 0x23c23d80ed105e 0xd421882e50f12) (w 0x1457181dd0cde 0x15a203dc0210f22 0x231c17581a315ba 0x120423a80ed053a)))) (q (q (q (w 0x23e12e80350862 0x50c4c882f10829 0x59c1698da70652 0x1e2404787710f16) (w 0xedc2dd85d10862 0x1ec3c88035000a 0x3fdc041893280f7 0x296c46340838eea)) (q (w 0x2b8c0c7887a811f 0xd403d80050042 0x2f1c58983a28043 0x10c42408f2b1796) (w 0x2b741f388f6812b 0x118206fc5bb08c2 0x239c173828f0c16 0x2543b8414f831e))) (q (q (w 0x2cc72441bb806a 0x80c1ba81e1186e 0x29a40768c9b08f6 0xbac35c83271c0a) (w 0xedc2e8843101be 0x53c01a80e7000a 0xb0c073805d00be 0x6ec3c580a51fe2)) (q (w 0x8404a83b70f12 0x8601a800500f6 0x1ee010841b1e75 0x170420c89b104e9) (w 0x64c1ef85ef079e 0x94c01a8eb90b32 0x1457181db0cde 0x1ee010807b012b)))))))) (q (q (q (q (q (q (q (w 0x2b8c17089ff0339 0x3cfc7a780911e76 0x1403d84111d72 0x1ee01a802113ae) (w 0x4140078edb1479 0x10c4240904308ea 0x7940414091806a 0x20e3b98ff70ac6)) (q (w 0x1744321858102ed 0x334a059c0050042 0x7946d390250b02 0x20c0598ff70ac6) (w 0x153421f8091014a 0x1ec01a8005076e 0x343c23040918042 0x14b451781110362))) (q (q (w 0x1ea42c087c115ae 0x141db80210122 0x2463c8803500f6 0x14b45f181b10615) (w 0x10c451e80b395ae 0x1ec04880df806a 0xe12010c0050042 0x10543ca84ef0e02)) (q (w 0xd4218864308b6 0xc9410380050ba2 0xb4c12289910652 0xd467e87711f52) (w 0x8401a8cfd014a 0x75c5688d9a80f7 0xc1c17283328123 0x1e2c129866f15c6)))) (q (q (q (w 0x1e44010800500f6 0x1e446d3878a80f7 0x15a456e82eb0ee2 0x1ec2dd83b7036a) (w 0x8401a8cfd000a 0x3cfc0bb8f3a80f7 0x190c4eb8581012a 0xd467e80050ba2)) (q (w 0x25603d80210526 0x2b741758da70f21 0x2b5c2b48f371d7e 0x2542dd83b7036a) (w 0x8467e800500f6 0x654549407b806a 0x9a44338741051a 0x8403d8a970342))) (q (q (w 0x17d2010c005006a 0x170432e862f1ca2 0x19b423e84311116 0xd400280210c66) (w 0x862ce8a88800b 0xe5203dc6a50e15 0x2ac204ac10b10ea 0xd2c44641119de2)) (q (w 0x1c0405a8e4f026e 0x13ec27e84db1266 0x1e4401a8481000a 0x1e2c00284f70f12) (w 0x2940958082826f 0x10fc09b87750ef6 0xd400284f70f12 0x1e447fc81428107))))) (q (q (q (q (w 0x20c3c58117014a 0x20e00284f709b6 0x120423580cf178d 0x13ec1d180350862) (w 0x20c3b8800509fa 0x87c5d187928257 0x54057862f0f2a 0x21440ad866905ae)) (q (w 0x1fc05a89b11262 0x18c5138053104e 0xffc18c8643001a 0x366c599405384a2) (w 0x161c7e6821f0406 0x209c3c989b10132 0xc6432181110e8a 0x4c0b0887104ba))) (q (q (w 0x1d7403b8ec50f2e 0x1e245ab80831986 0xe8c09584db006a 0x1fe00284fd09f6) (w 0x5402983750f29 0x24c4428804705ae 0x142c03f80b501a6 0x1d741ff825100ee)) (q (w 0x330c0b08ec50f2e 0x13ec1d1843110e2 0x1e245ab808309fa 0x1426d803509ee) (w 0x1427b87910256 0x24c5258084802b 0x13dc3c8403f807e 0x1dc01f4047800a)))) (q (q (q (w 0x104c33782531502 0x11c0958b570eba 0xe8c26d8083002a 0x5600284fd09f6) (w 0x6d480c901b03e1 0x1dc402284810216 0x1427b80350862 0x26c40d6901a807f)) (q (w 0x11603b8df1104e 0xfc18380950ee1 0x1e2a01fc015006a 0x11e002803f0582) (w 0x24c41380492035 0xfac128807702ea 0x34c5ab850f0ed6 0xe8c26d8b6f10e2))) (q (q (w 0xd400284fd09f6 0x34c0224049821e 0x5840b2875d10e2 0x11c08783070092) (w 0x13f427d83a3006a 0x1e4401f8015000a 0x3ff201fc00509ee 0x135c21887710902)) (q (w 0x1427e84fb0746 0xfb458d4045806a 0x26442878907040e 0xb4c0528ef30652) (w 0xe8c1d284f70f16 0xfc2e884fd09f6 0x1426d8b57022e 0x1427b8791008a)))))) (q (q (q (q (q (w 0x19bc0548332808f 0xfc023830704a6 0x3cac5e34015802a 0x1e2a01fc4310902) (w 0x1dc43cb8583005e 0xe8c00a803f09ee 0xd400284fd09f6 0x20fc06f8eb8805f)) (q (w 0x1427e84fb0746 0x14a40fc4047806a 0xef459d87951646 0xfac1f68255143e) (w 0x143c26a84b9097a 0x1e243c980a50a1a 0x13dc26d80470f16 0xbc41f803f074a))) (q (q (w 0x13f427d83a3002a 0x3a023c035000a 0x211c08682bf01d2 0x2ebc32c86531006) (w 0x11c0d0829b0a5e 0xe8c218802f107e 0x5400284fd09f6 0x1427b8791006a)) (q (w 0x39c4388be4805f 0x5840b281a70eba 0x114762879716de 0x13f427d83a309b6) (w 0x11600a8035000a 0x28b41de8c572065 0xce408980b51562 0x143c28683eb0972)))) (q (q (q (w 0x94c33789cb02c2 0x13ec1d184db008a 0xbc01a800509fa 0x1427b8791002a) (w 0xffc6948510800b 0x237c62a8ad0802b 0x116002879a805f 0x382a00ac0150f2d)) (q (w 0x15464e839106ba 0x12c43588ec8808f 0x139457a8a530d9a 0x40c2024c0590bae) (w 0x14e28783ed070e 0x6d40d5901b1939 0x3b940c6891280ef 0x42c099407f925a))) (q (q (w 0x21617982088107 0x3aac72780830f11 0x116c03f80b5010a 0x387c00086cd0802) (w 0x140c2728acf15ea 0x17ec017407f950a 0x13942e8892d088e 0x22340388256810b)) (q (w 0x3aac72781330eba 0x1fc3c58085016a 0x140c1f58acf14da 0x543b88a850802) (w 0xfb428f407f808a 0x1fc287850d0802 0x22a200ac0150ba2 0x1e3203fcab91112))))) (q (q (q (q (w 0x1246c64015802a 0x3040938acf08b6 0x17402c804500a6 0x1e340608acf024e) (w 0x9ec0174015802a 0xbe26f84e50c46 0x12605a8d2d1141 0x14e09980711119)) (q (w 0x1782042c90f0089 0x11c04140939c42 0x58426d85070f12 0x1f140368efe808f) (w 0x94c52e408385b6 0x142c1ff80830f16 0x40440b08049008e 0xcfc52a4047808a))) (q (q (w 0x17847dc8c39010e 0x1e5c17b82f91b4a 0x141c26f82090c8e 0x25a041d01108b6) (w 0x1f14036825100a6 0x142c1f583ff05b6 0x12402381610106 0x403a024c0452022)) (q (w 0x1b4c435833f0e26 0xbe4808802f04f6 0x404422d85070412 0x1b14369402f8ba2) (w 0x142c200820902d6 0x404422d8049005e 0x542618047008a 0x24a00ac771010a)))) (q (q (q (w 0x1a22017c2eb0c8e 0x3764354844b0036 0x3ec412e8e0f01fe 0x24b40f58b8c808f) (w 0x130c8089053114e 0x5406080050f36 0x112c496881c802b 0x36aa024c4c31f62)) (q (w 0x27c05d4053872e 0x18ac16590391046 0x2fdc470803905e6 0x543c6408384ba) (w 0x2162d28144802b 0x212043ce9f05ee 0x29e47dc40858c8e 0x21604380850bc2))) (q (q (w 0x24e3248eaf0c9d 0x1e2451e83730f29 0x2563b880150af6 0x1122011c0230395) (w 0x175c53284270712 0x59c09081270066 0x254060845b002a 0x541638a3e812f)) (q (w 0x8a04fc0950182 0x14b4129889512c2 0x1f2479c8a3b036a 0x2e32011c0051e7a) (w 0x130c62a85812022 0x25c04f80230c46 0x282a011c015012a 0x3a5a04ac02308b6))))))) (q (q (q (q (q (q (w 0x3cc1e386cf0b02 0x3040b38bad204a 0x2560118015012a 0x26c419882eb008d) (w 0x94c29684c307ce 0x1e1479c8a3b02e2 0x1422d8f3d0f92 0x27e04a878a812f)) (q (w 0xb241758f2d0ee1 0x94c261889b008e 0x116c04b809f1d8a 0x5604a8023002a) (w 0x304023cba90091 0x205412e894903d6 0x563c68023002a 0x236a011c6c70735))) (q (q (w 0x12615482ad03c6 0x40204ac10b0ee1 0x16c432740978d42 0x130c29f409f89ca) (w 0x1246d940a98f32 0x6640e6404985d6 0x2a605487908177 0x187206bc34701ad)) (q (w 0x1e6405480df8906 0x3fe26187be8153 0x1dda086c4c30fa1 0x130c3eb410f8986) (w 0xd841b38d7a8223 0x4ae00e83508227 0x1c416e84b302b1 0x39400581751d9e)))) (q (q (q (w 0x4ac05e82808017 0x30bc1b5407186a2 0x406c2b4836f001e 0x14b40da873912c2) (w 0x4ae1a3902e81cb 0x5ea09bc36109d5 0x41420a1c4850cf2 0x53e17c820d199a)) (q (w 0x56616782d70dc1 0x3a2a0adc03d0721 0x40040e4407580ea 0x327412c83750272) (w 0x223464e814a82eb 0x2a22082c0cb020a 0xb3c684414b9522 0x37c403a830482f7))) (q (q (w 0x1e4c3c4875d04a2 0xa0c1648e970f16 0x163457986cf031a 0x2d744cc8a7f0b0a) (w 0x23bc09581650056 0xffc06083490af2 0x1e5c23f878d0ee2 0x1862015c7990152)) (q (w 0x120c01583190d02 0x1e6424187910f32 0x31f43c5402b8f36 0x1e6401588ef02ce) (w 0x1d63b887970152 0x1f3463e890d0bd5 0x2a422d80750ef6 0xac3cc848308fe))))) (q (q (q (q (w 0x1d64ab87ec8057 0xae3cc802b0c39 0x64e2bc857f0fd9 0xaa0ccc1c30f15) (w 0x2f02015c79912ea 0x1e320cec00f0212 0xfc44cc41a79a96 0xaa0d5c4df15e6)) (q (w 0x2f320ddc7990a32 0x10c45758887117e 0x6fe013847f095a 0x1f320d3c967034d) (w 0x2f644b381a7121a 0xac3cc80a90ee2 0x173c3cd40a98376 0x185c744819912e6))) (q (q (w 0x1e6401580a9090e 0x2a605784b48057 0x2f4498885105f5 0x1bf46f788071716) (w 0xf8c68840af8dea 0x3f9c1cd41a78a0a 0x3dc498894b1e66 0x3dc12e8d5e8377)) (q (w 0x3ccc09041c385ae 0x2c7c7f3839b0393 0xe6c02c81c8839b 0x59c5cd8fe70722) (w 0x3ccc13341c986c6 0x1384688839b0962 0x2e220ebc1671736 0x13141cd81cd0516)))) (q (q (q (w 0x59c31188ad1afe 0x226c7d2863c83b7 0x7b406b41e38c46 0x38d452c8d83050a) (w 0x169c45c40d785a6 0x7c62f185e10926 0x17920fcc67b1c7d 0x80e0da82ab19ce)) (q (w 0x74c2a282470b3d 0x8762bc8dfe8413 0x187210fc02b0f1d 0x224a110c7990912) (w 0x24c211ac3ff02ce 0x137c27289bd02f6 0x33c41ff85791332 0x124a0bdcb5d0c46))) (q (q (w 0x2bd40898a7f0e0e 0xffc2bc899909be 0x1e420bdc17b16ba 0x87c3cc83490eb2) (w 0x28ac71c8522848b 0x2a0426d84050eba 0xffc1b185791c2e 0x1e641a4802b0f16)) (q (w 0x19ac062424f843e 0x5943c4879b0eba 0xd24127876f16de 0x1e2c3cc821f048a) (w 0x3d40eb42458f22 0xffc5ce81c901e2 0x87c7a281670af2 0x9140b38b6f048a)))))) (q (q (q (q (q (w 0x164c37041c98f22 0x2f405b868b03ae 0x20847f88b2f12d6 0x75e0b382d304ba) (w 0x1dc20e4c1c90f2d 0x9163cc81998332 0x724127c9730ee1 0x19dc18741c98f32)) (q (w 0x956244861e84a3 0x1faa0e4c2210391 0x27da110c7d712b2 0xe6c63f8c4916fa) (w 0x200419f84dd09c2 0x1e3421184c31cfe 0x7242bc836307fe 0x3d14015878f0f22))) (q (q (w 0x7260e4878c84af 0x1eca12bc2570f2d 0x9446f982eb1a3a 0x9c50887c30cee) (w 0x944436878884a3 0x72410f879904ae 0x94461d878a84a3 0x916122879904ae)) (q (w 0xb4c13f86010f45 0x31e43cd42518182 0x7241a4825104b3 0x87c12282570f32) (w 0x5cc4bb80ca848b 0xd8c2118771091e 0x87c12281c90692 0x32e3cb879904ae)))) (q (q (q (w 0x30a20e4c4e30edd 0x9162718983208e 0x32c3cc893d1da5 0xd8c0eb88f884a3) (w 0x1eca0ebc7f90fd6 0x87c128802717f6 0x2e6c0ed42578f32 0x3b4c33983c10f5e)) (q (w 0x9443cc821f0196 0x2fec3d741db84ae 0x19cc12881db02ce 0x1e6410f80cb1da6) (w 0x76c0eb87b883b7 0x19cc3338251004e 0x87c06587991da6 0x182c008882c83af))) (q (q (w 0x3c402482a90d22 0x131417581cd01da 0x22b46d38907163e 0x4601387e709c6) (w 0x4840768c230551 0x7840c88fa28093 0x6b441684571ca2 0xab4305861104de)) (q (w 0x2d45fe80ed0552 0x369c25c82eb0092 0x75c00882d3115a 0x94476980cb0ce6) (w 0x19cc3c8821f0f32 0x463cc80cb1da6 0x1e34024c0c101ad 0x94406585d10022))))) (q (q (q (q (w 0x94408b80a50c46 0x1e640658ed30ce6 0x1e6476986670f36 0x83c2ae40118196) (w 0x1e64008824e81af 0x140c79840f18f1a 0x73621a800e8323 0x75e26e84e11671)) (q (w 0x1e3c7a284051705 0x32c5c080f10056 0x443cc8e690f32 0x28045b740118196) (w 0x1fe456183ff010a 0xcf40088c4f0fea 0xae21880b508ae 0xaa042cc751aad))) (q (q (w 0x97413f87f918d2 0x2fbc600815c8057 0x151c2a2844d06a6 0x2a6218852d0152) (w 0xa4c054802b0fcd 0x9fc05a88b70306 0x4430a849704ba 0x32e17c8bbc8153)) (q (w 0x1f94043814501d6 0x3c63f787f31982 0x9fc45b80190152 0x1df2054c01104ba) (w 0x2163bf8785010a 0xac0aec52d07c9 0x16456d402b8862 0x1f8c2c18a5501d6)))) (q (q (q (w 0x1cbc19e802b0fbe 0x9fc05a88b70306 0x572015c01104ba 0xac3ec87e70862) (w 0x2d43978b131de2 0x214054825d04fe 0x21407888b70306 0x22dc13f81830032)) (q (w 0x932015c01104ba 0xf471b8fd90842 0x125c14f820b19ca 0xac22d80f71a3a) (w 0x22dc00c86150a62 0x4412e827f016e 0x1fcc69987e48153 0x9fc45b80190056))) (q (q (w 0xa7a015c0a904ba 0x296c258868b02b6 0xffc0a282f90dc2 0x1e6c078c25d010e) (w 0x2dc45b80190f2e 0x44660825d04fe 0x14e438b883082b7 0x188c26284bd0a6a)) (q (w 0x22dc12e889b1aae 0x22dc0c3815a82bb 0x1faa054c02b0152 0xac05487e9150e) (w 0x22dc0c180848057 0x1e043c28a870056 0x21c065402b8056 0x3b143cb81450026))))))))) (q (q (q (q (q (q (q (q (w 0x4412e828103d6 0xffc4fe80f0810b 0x160c043c0b7017a 0x21600880850f2e) (w 0x1e6a054cd531b71 0x23a042c791010a 0x346c0ac808f9b56 0x324c0f58623059e)) (q (w 0x32e12e8ba90502 0x160406580870f2d 0x33aa043c011010a 0x5141518213040e) (w 0x160404387fd07fe 0x1b82043c011010a 0x30840b6408f811e 0x296c3618ff1053e))) (q (q (w 0x346c0ac81d9011e 0x2f40758623059e 0x21c3f487eb0196 0x4412e80850b02) (w 0x974109814e810b 0xac0428770810f 0x2a40ef87ca8057 0x1f8a042c011002a)) (q (w 0x4400a80850442 0x1de2042c7910056 0x1dec3bb809d002a 0x44015808504ee) (w 0x2167f8808e8057 0xc940f2820705da 0x3c68128329116e 0x23844608a791ca5)))) (q (q (q (w 0x23a0a7c16705e6 0x53c3fe8ff1083e 0x409407882d10596 0x3a843f540f182ce) (w 0x383c02940f181e2 0xbcc04188e1010e 0x1e043bd878507fe 0x4401580f104ee)) (q (w 0x4fc52d86b48057 0xbdc15b84df105e 0x22dc00c862b1eaa 0x14e12e827f016e) (w 0x1e5a041c55315e5 0x1e3a043c43f02f6 0x444a38087002a 0x84c4618cea810f))) (q (q (w 0x1e6a078c0110af6 0x7b450c4087810e 0x9fc00c80b71666 0x53e008825d116e) (w 0x18e45cb81bd00e1 0x30740b68dad0b0e 0x53c040862316ba 0x1b9436286e10e0e)) (q (w 0x15ec82685a51d3e 0x1b847b2801104ba 0x15ec7d6825d209a 0x1c600885a51d3e) (w 0x1c20adc1e71c4d 0x3a7c0a7815b1ab6 0x1fa43f585a5209a 0xac2bd825d010e))))) (q (q (q (q (w 0x6ac5ae40878022 0x369474f86e50dce 0x1e141ff85a501e2 0x15ec04387810ef6) (w 0x402015c0110056 0x138c0918391006e 0x9fc130894d0962 0x3862043c6ab07fe)) (q (w 0x363c52a8165046e 0x1c5404380b70962 0xad437488811ee6 0x1b8437286e70d1e) (w 0x2f6c11b85e2810f 0xffc8078a650a72 0x2b6c344870f0dd6 0x9fc05b827d0032))) (q (q (w 0x1814665842e81e3 0x53e0c686c90a56 0x181411b8ccb0de1 0xd0429c85370bc6) (w 0x29541c8803b17b6 0x2dc0a780f100b2 0x204c13e827f0032 0xffc043862b04be)) (q (w 0x16ac27286488077 0x267426280ae81e3 0x3c401d84e31aca 0xee1ff80870c56) (w 0x1a5456d83fb0735 0x9fc05b827d0032 0xec3118964815f 0x17f44c4403b87fe)))) (q (q (q (w 0xffc01d8ed104fa 0x16401b83908077 0x2e6481e900e81e3 0x56415a87111102) (w 0x16b42d58623059e 0x56e1ff803b13fa 0x188c42589650569 0xec4fe815b0562)) (q (w 0xee015879707fe 0x1f14072c0e501f9 0x160c6278cc11d32 0xee008802b0076) (w 0x139438983ad201d 0x8d45b781d500d2 0x3f60b383ff128a 0x56e5ab84db1ed5))) (q (q (w 0xec76280fd0f2d 0xe4201dc79b0022 0x2ba07ec36700b2 0x97c4cb8d7f09be) (w 0x36946de80870c56 0x15ec1ff80fd0b4a 0xad45f440878022 0x36f46d280870562)) (q (w 0x442bd83ff0b4a 0xec403440878f2e 0x16944a28b6f1b6e 0x21c3cb81670022) (w 0x1e44015803b0f36 0x69c3c7402b8ee2 0x23bc5d58121016e 0xac0028fa916de)))))) (q (q (q (q (q (w 0x3174010403b8022 0x160c12e814501ee 0x44548816707fe 0x13140e181ba8043) (w 0x8428280ad097a 0xec0b3878f0f12 0x4401580050c86 0x44002878e8043)) (q (w 0x1e540a9878a8077 0xac002803b014e 0x52a010c0210022 0x3f6428281670116) (w 0x33944c5894b1fda 0xa7c05e80b70416 0x9746dc80f71a3a 0x86010879680d3))) (q (q (w 0x21e42889e11521 0x7ec0e2811d1fb1 0x310c1c884dd0e6e 0xd8c008857b07fe) (w 0x2b627085b6814f 0x143c780a70f2d 0x8600880210056 0xae00181010bd1)) (q (w 0x3dc7f88fe12011 0x32c2053c25d1b72 0x11a41f783f70852 0x82c4c583910d0e) (w 0x347405b811f118e 0x442c18db901ee 0x860108790815f 0x1dc2080cf2302d9)))) (q (q (q (w 0x2fac2f140218042 0x34445488c5d0b16 0x5ac09a81fd0a0a 0x97400981ff0d82) (w 0x12f47ea414587fe 0x16fc55b8ebc8297 0x7c420b87071542 0xe4400b87190e2a)) (q (w 0x2d42698452802f 0x292453d854282f7 0x25b404741878a5a 0x26247f890251a36) (w 0x134400541a78c46 0x2641d1800f0eba 0x29944f68c13202e 0x48402c805d01da))) (q (q (w 0x10c44d28ea3024e 0x136c7cf400b88fa 0x16b44b2884307d6 0x5ec00540998c46) (w 0x10c423e81a70f2a 0x13d43ae400b8f36 0xb4c3d2847d09a6 0x1854005878b0cfa)) (q (w 0x3740b6400b8022 0x1b9404786c50036 0x3ac2c188511752 0x5ee00886231a36) (w 0x1b4c01e8057044d 0x464463829d19ca 0x346c0bd80bd016e 0x4412e85830c46))))) (q (q (q (q (w 0x3d8202bc5010f36 0x5b426d899506ba 0x1b9415a86c5100e 0x24ea0bdc5830a02) (w 0x2a1c19e8115172e 0x2640bd82cf010e 0x442c186231312 0x1404005805702c2)) (q (w 0x23a02bc79b08fa 0x21e4988ba905ae 0x226c25c84f51ed9 0xc64169867d0f36) (w 0x11f4008861500ae 0x30d4421400b8016 0x16fc2ea86e71b3e 0x2ae42a4889b0e12))) (q (q (w 0xb4c31a8b450ac6 0x1e3a02bc6231312 0x37ec302400b8016 0x9847648427031a) (w 0x49c02c805d14ca 0x262406081470242 0x2c0d3878d0c46 0x3943dc408f8042)) (q (w 0x17476a8c6f0f16 0x3040a381270fe6 0x2c04787f90fae 0x26b415c408f8042) (w 0x4ac4b280f11b3e 0x26242c18403132a 0x4406088510c46 0x3f6c29288428133)))) (q (q (q (w 0x1afc08a8a950b5a 0x3a040a3809902da 0x188c4c485830182 0x23c005878d0022) (w 0x1e3204cc0210a02 0xc7c1778fdb162a 0xb4c38d8e870a92 0x160c31189890132)) (q (w 0x23c00880210016 0x5b41f780228133 0x6c06e812b15c2 0x1f2407287b91daa) (w 0x3a040a387f318de 0x23c04c87f90fae 0x8400585830a02 0x18a409b400b8022))) (q (q (w 0x16941798de919d2 0x15646da855a8047 0x9fc18e8822811f 0x8c04786010bf2) (w 0x1b9439485830126 0x8e2d280111b22 0x1a441b38a771bad 0x30405e80b7023e)) (q (w 0x160c37287090046 0x8e2d280111b22 0xad46de83831b75 0x49c6c682d300e2) (w 0x26245f4858310a2 0xe42047c0110c46 0x20dc08983cb0d36 0x161c3118dad16ba))))))) (q (q (q (q (q (q (w 0x442c185a5183a 0x492049c0b70182 0x36ec1b3838314ca 0xdfc16782b51b7a) (w 0x2dc02b80710126 0x160c04780c1017a 0x188c4c48b5d17d2 0xac0c640578022)) (q (w 0x1af436586a70057 0xd9c0b682810d7e 0x37246dd84030c02 0x2fa403882b51b7a) (w 0x30742c386231312 0x21442c180570b4a 0x227c011408f8022 0x8e02b86231312))) (q (q (w 0x36ec20183670201 0xdfc16782b51b7a 0x23c05e80b70126 0x262402b802300e2) (w 0x160c5f48b5d0c46 0x84280879b0022 0x1e6a005c03b0016 0x8e00580110052)) (q (w 0x105c38c8755071d 0x15e05780a68077 0x33fc1af83ef0721 0x1c62c1809d0b96) (w 0x132403884b10e59 0x27541a08e4d0c4a 0x160c04e8b6b0b0e 0x33fa038c2d30022)))) (q (q (q (w 0xcb45928a511fa6 0x160c04e85290b0e 0x375a047c01106c6 0xb2c78d40939e86) (w 0x1e945ff8a0705a2 0x266008858302c6 0x29e0118e650041 0x2be3d98b7f0f61)) (q (w 0x3763b48ea50f85 0x3963d48ea50ebd 0x100c5cb833d030d 0x1d9a078c7610f82) (w 0x3a94142858502be 0x160c07882d31c6a 0x8bc2dc41018022 0x265450e85dd06be))) (q (q (w 0x3f3471a87610806 0x37407281010b0e 0x446dc88510b06 0x161c0c180ae81bb) (w 0xb4c71a82850b0a 0x92412040af8f52 0x3421e843311ae 0x39ac0dc85c51a42)) (q (w 0x14b476d8a49187a 0x351413f400d836a 0x161c71a878a81cb 0x1e54057800d0f26) (w 0x116c6dc80a701ba 0x8c01a86430016 0x15c3c440af8022 0x1ea404c875e81bb))))) (q (q (q (q (w 0x1da404c87c28203 0x366c6088a1c8243 0x4d42c38fcd0d22 0x442c1876101e2) (w 0x3c404c875c81e3 0x399402b81010242 0x37202bc5010c86 0x1e4a04cc5010c86)) (q (w 0x1e54006878b00e2 0x2dc73280570132 0x8428080af017a 0x2c011803508b6) (w 0x2dd467f400d8022 0x9fc2c58fa10c02 0x160c04e8e351176 0x8e169801106c6))) (q (q (w 0x25042d38c4119fd 0x27dc4c78fd906fe 0xd8c2c1809d13d2 0x46c04940578022) (w 0x3104167812c80e3 0x180c21485a70b52 0x27dc4c78fd900ae 0x441b18583013a)) (q (w 0x1404011878a80af 0x2f404780708047 0x27428080570046 0x29c1b180110b06) (w 0x1e5c006800b0042 0x5b41fc838c8017 0x36ec425400d923a 0x154c83189bf10ba)))) (q (q (q (w 0xd8c2bd83691b16 0x24ba010c01110a2 0xec3018a9118ba 0x2f439b8dd519fe) (w 0x154c01087190736 0xd8c2bd83691b16 0x1dc2011c0111932 0x10040ad400b8016)) (q (w 0x543e5403b82ca 0x49a02bc0110f9a 0x42047c05f02ca 0x2663c78093808a) (w 0x2b22053c9550f15 0x137c63640af8bd2 0x3ea455a8f210b6a 0x14240a740dd8c46))) (q (q (w 0x22dc44d80bd016e 0x3ac12e86231262 0x12941cc881081e3 0x2dc04341018e2e) (w 0x1c7430281010006 0x3c4167815903b2 0x97408a874d01ba 0xe3118d1b01d6)) (q (w 0x1d343a78fe10101 0x346c07580dd1fe2 0x32c0ae40878c46 0x442c080ef0232) (w 0x2bcc1e58f208197 0xa06ec5530722 0x1d4c06e4003887e 0x36ac3738059007a)))))) (q (q (q (q (q (w 0x20bc46382f70da6 0xc2c080870196 0x4468d80eb087e 0x11c49040038c46) (w 0x3ac00180570182 0xf681280848007 0x2c2e880030f21 0x11e63885348007)) (q (w 0x15e16b85911aad 0x1e3a001c0030f11 0x1e440f48795014e 0x23a2001c00b0006) (w 0x21445d483371b56 0x13c2042c0c105c6 0x1e2c33c80879bce 0x2143c640a78a02))) (q (q (w 0x346c075867904a6 0x29c72f878b0c46 0x1e3c00580031d42 0x21343c540858f12) (w 0x214001800b014f 0xabc2588f628197 0x9fc370825b04c2 0xbac1778a8d20c6)) (q (w 0x10c423e81b50e36 0x226c25c85490f2a 0x188c02440dd85a6 0x12406e878c8093) (w 0xdc1c740dd8ba2 0x14e425885810312 0xa143708aab04c2 0xec42a4906304fe)))) (q (q (q (w 0xb4c44d8623168a 0x3743c740378022 0xc00580850196 0x1b1402c800c8007) (w 0x3fb44c584e914ea 0x231c05786d30d22 0x346c05e80b71e02 0x36e407580f71a3a)) (q (w 0x17443c486230152 0x1e42006c0030016 0x21600680031e4e 0x15a42b68af119b5) (w 0x3405380848153 0x7a43c8400d8016 0x3c0468381e2810b 0x264404581190c06))) (q (q (w 0xbbc01b87271b66 0xb4c44d83b10e36 0x2142808623168a 0xc00685d10092) (w 0x1143c740038016 0x1f2400287bc801b 0xee02f803a810b 0xf202fc0030131)) (q (w 0x7946d382ed05e2 0x59c1698ff7201a 0x1f6400287ea807b 0x1e240348790814f) (w 0x1e6c3378153124e 0xc00587950f16 0xe3a034c05f08b6 0x14d45c583bb08ba))))) (q (q (q (q (w 0xa2c05a80b71f4e 0x21446be8d9b1522 0x81c2c082ff04be 0x22cc4c88fa902ee) (w 0xf46d3900d1736 0x1e4400882d302ce 0x185424b879b006a 0xc008800b0ba2)) (q (w 0xf6034805f08b6 0xee2001c0030f35 0x16ec68e856705d6 0x307c1258d7080d3) (w 0x29242b488f50c0e 0x31cc0348789036a 0x1e5400185bb0cda 0xe02f800b007a))) (q (q (w 0x35d201ec2cf00a5 0x10b4497405384ba 0xc4c2948b250c0a 0x188c02985e91cf2) (w 0x9742bd904d01d6 0x2aac46f405f8022 0x324c1c983f50a12 0x17c52d811d0036)) (q (w 0x413437080530102 0xf4075825d0af6 0x1544094403d8022 0x2aac6ca88df1086) (w 0xe4c1b083f90e2a 0x5b400d8c93071e 0x1b140408a5b023a 0x214437286e100be)))) (q (q (q (w 0x3ac12e857b209a 0x16c4251405f8022 0x2a4474f90390762 0x30402982cf1b36) (w 0x4134075803d00be 0xf6008857b04ba 0xfd42c780fd0055 0x201c6ae8af311be)) (q (w 0xad435786cd1096 0x21442bd86e50dc2 0x48a015c01120c6 0x1b8435784b1012e) (w 0xa0430087630dca 0x14e008857b1d92 0x212c30082eb12a1 0x14c01585b30ec6))) (q (q (w 0x94c311857b1502 0x23c00585d1007a 0x44001906310a2 0x201c1b380828057) (w 0x15ec37282b50d22 0x3ea448e8ef680a7 0x137c089406987ea 0x16cc42588431b76)) (q (w 0x442bd862300d2 0x12f402380908103 0x97c6be8d9b1522 0x1c6420b80aa808f) (w 0x15c62a84bd0226 0x2dc05e80c11afe 0x442bd862300d2 0x35fc040804700a6)))))))) (q (q (q (q (w 0x1a405b80bd0182 0xac008857b0c46 0x2c2e88003007a 0x12a4602402b8f22) (w 0xbdc81c8f550762 0x2ccc1678d9b1522 0x3ac02f80bd016e 0x15ec2e8825d209a)) (q (w 0x293201ec5010022 0x126c6ca85851d0a 0x201c39485b109d6 0x188c15a86e51096) (w 0x379c47540478a02 0xbac6e4860104fe 0x140402385b31096 0x15ec83188510cf2))) (q (q (w 0x11e01e82530022 0x304043884d0f55 0x1e3c33c803d008e 0xc005802b0a02) (w 0x375a015c0990f16 0x1a4425883670caa 0x4fa01ec6e10e12 0x2ab431582b70952)) (q (w 0x1bac35986dd04be 0x101a023c3230472 0xe3c6eb834113ca 0x1c8c348836701fa) (w 0xf437240538e12 0x214401b403d8af6 0x227c55c803c806f 0x11c0298db2807b)))) (q (q (q (w 0x15ec01e8163023e 0x2f41698049113e 0x440f48037016e 0x2945ca878c807b) (w 0xf44c8878f016a 0xb4c44d84b90092 0x1744001802b006e 0x3222015c0990016)) (q (w 0x264c6b089e90b62 0x362c64c857b09c6 0x27401080230022 0x375a010c0110af6) (w 0x1b3c342870900b2 0xe403c40238d92 0x180c64f855d13ee 0x15ec0c682810c02))) (q (q (w 0x39e201bc01106c6 0x216449885e903d6 0xe64288c9901ee 0x180464f80790ab9) (w 0x74142828105ae 0x15ec000805d071e 0x76008885106c6 0xdc16b906101c9)) (q (w 0xe436c801d0046 0x15ec04e836310a2 0x842e880111932 0x10a455185b6803b) (w 0x1a1c4f4898f1b76 0x15ec07b8d1d0aaa 0x8e0088c9906c6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,83569729249305),(2,17114521721),(3,140203169316985),(5,16107372597),(6,8456708182),(8,983093),(9,4169432588349610565637),(10,968390476238168117),(11,153824911901520433165380536448554872905781),(13,37936842579973),(14,8891794562121935822868),(15,100609676443681),(16,572013783363788825),(17,38085295852451924009197593),(19,2040039),(20,572023680713547829),(21,83568655507481),(22,1031448573710205077),(23,3914970567321262461349009656774719),(26,17114497145),(29,7933045764797969408017),(31,968391031631585332),(34,14429438073),(37,8892371079507343696007),(40,1035937327917334664),(43,69825766793261),(48,1080990919531593780),(51,59544245663953655750639692),(55,122602056712224),(56,2109618213084866745033781068079108),(57,1148544911525994649),(58,8486529164448006717532),(59,1085494518219202713),(61,2662677),(62,123703179010133),(63,2576168110886849745504801195917344),(66,864760405808562240),(68,1967616586453945731687391428812817),(69,67073766473773),(70,8855464059665019215896),(71,53327991832593),(73,14429438005),(74,118209782145048),(76,8456421429),(78,66527433515093),(79,572013784035090494),(80,38387527302857481381142553),(83,1008875593884500054),(84,589329282283450506109053108232),(86,1405099412452957890651952283650795377183105042),(88,15100813328),(89,9408924972111030272052),(92,1040457414178676788),(93,1031421082832273541),(98,140750441865361),(100,3099287203109908037636),(102,864791744037937204),(103,117108257235078),(104,2089298657723290842374773225496597),(105,14295408774),(106,117107988783156),(107,4095645615356193062959),(108,10268876852),(109,16949624555416188267747194648354029589),(111,16711950551),(112,7969952790684990742580),(113,1157548813655220406),(115,14295408692),(116,117107988668468),(117,69822679785517),(126,468430991464275975),(127,1008911875889078336),(129,1148524020133732499),(130,972895729965334681),(134,1035944469373657181),(135,954846690396577816),(136,1144030862041161821),(152,8486470648442398122121),(157,1031440875518197812),(161,1085491219684401305),(162,1405100772419310513272379371913796851847143448),(164,123709421158521),(165,62128917274711),(170,224854490456110),(171,132506520330292),(172,217707396374574),(186,190087290032199336372671585734834399396080757278654608),(190,1013428673683046545),(192,14647174209519822618628),(199,11611185204),(200,2109618216107587226056855999053894),(201,126459138941033),(202,11074052148),(203,247617327518313516669291896856),(204,16710631448),(205,1085494519158964276),(206,65289927305011402011459716),(207,8449626716382547722292),(208,118209782014004),(212,2140065532221906542598),(222,299615645461923311531780677652),(223,631424684080498639506322423956),(224,1148550411633352743),(226,1783487581355958304),(227,454914145067212853),(228,4685936918815998140441),(230,8412688192238989131908),(235,311994743623349234970693132364),(236,220455974060076),(247,8188035117),(249,12819341489),(251,1013427027100229785),(252,628948502213235354470192701600),(255,36264914477045447968417442583517039953005133365252),(256,866596112205286806849086701590),(257,127005875183766),(258,132502762094644),(260,72543998803589188382130312),(262,30239925592079),(264,2576118579078961000193125115068422),(265,61026586763311),(267,77380661425349872177651920),(268,4685936918266242564156),(269,69217054195936639607873588),(270,4685981958110806728729),(273,1013428673682931764),(274,508963939275997220),(276,414377900196921350),(280,292766964148076561),(286,131957301747901),(289,8892344059559652221088),(290,38387195238940656766492694),(298,136904298897601),(300,16711950462),(308,12282388532),(309,12550823988),(310,12013690932),(316,2576145823130181102813050780991534),(323,12953264180),(324,103366039732276),(326,97867541938228),(327,846774597487591476),(328,103365100077108),(330,255041944627725441412058374148),(331,572010484829167671),(332,1148518521367576628),(338,7047507517102942773384),(345,33539064520726),(348,27808430036345073612931076),(349,628946084029563664857626370054),(350,8412679184492260171830),(354,1031414480796033084),(364,2361457992901419450412),(367,12685107252),(372,84122438541446),(384,72543961761470703555387444),(386,106115691372716),(391,140752589430974),(392,125352849317948),(394,140204444491989),(395,1144019321397625006),(405,12952436760),(407,9445746381770938777753),(417,38387859384786503334289452),(422,1842018978516606982),(423,1148544913942167735),(429,1040432127760121943),(436,69825901289551),(441,1040457422433869977),(446,8449626689441224106004),(447,6376087612),(448,95668518723636),(461,224306412503116),(464,1017933926738911284),(467,27808430162463454560198676),(468,55314001631156014957707351),(469,67076719624269),(471,1026875694917255192),(481,572014334059495469),(484,9408924972111030395086),(485,8523489359),(488,55313042265361691200700503),(491,959367336212602932),(493,3099345772447535636504),(494,15101239449),(499,132506655146159),(504,1837530776884428881),(514,139652338819167),(519,100615381385351),(523,30226466282644251840389124),(527,508942495712141344),(545,1031377646686576693),(551,8449586183988720205876),(552,1121517267924459716),(559,1148524020133732487),(561,4169432591650964299855),(563,47834259382294),(566,12953559092),(568,11602029744235765502899550109615044907713631207468),(594,14757823148216879308818),(599,954830197721931829),(600,218254735982601),(620,16711950489),(631,4649007398023202455628),(639,9371972933319761895556),(650,8302003222551192674454),(658,29017724939481407440912404),(672,468429891147636781),(676,69823350931503),(679,4685945929314257789010),(681,69825968316486),(699,8449577176787116400692),(714,4685977452862583324757),(731,20937612838342158098752097202355773458),(740,9372026980363983831223),(745,4095636583414302564358),(757,9187455935386055524416),(781,77077913371529703443587097),(802,57180846399558),(826,1148550411634270361),(839,213858904293420),(840,222652312633348),(843,1031422181471461428),(847,3252501),(848,468430992672219143),(854,4685977453959947206716),(860,2398355982997856133142),(861,3350811),(866,3318049),(875,3252519),(877,3350823),(879,14646976032994075500562),(880,217707194990636),(882,222105241501740),(883,224854020571180),(889,216060075294796),(895,38386863166017186210226230),(897,125906699345972),(902,7969952807179208827016),(906,222657145061452),(908,217709342736460),(911,224307217989731),(912,125909249589300),(920,8523364136589280223366),(921,38085000704551694606196761),(925,972894627433701428),(927,851280946833703076),(928,864791743836618804),(929,62129185497105),(939,314470925970241356379577516064),(940,572019281996030039),(941,1080947483116970008),(950,9150233644883486449689),(963,62129185660980),(982,7896161326732369788982),(1024,56631157776466),(1026,141303418986622),(1027,8523595838),(1028,51682885672982),(1029,959370085729984564),(1031,53332421566486),(1040,391843406298685460),(1042,4685756755037546512428),(1044,572017630178107414),(1045,127005875372168),(1047,34088551882774),(1057,8523726942),(1058,4685981958111478079510),(1061,8523726910),(1063,69825297129527),(1068,30240126828564),(1069,454899300049502253),(1070,3320765255823988736044),(1073,12617670708),(1074,117110606028852),(1075,117107988676660),(1076,990910129816936500),(1078,463918596079673369),(1079,572019281996005438),(1085,117110941712436),(1086,140200551833772),(1087,10805780576),(1088,69825498669118),(1090,106115557154983),(1092,572010484225024017),(1095,1035927980860309638),(1096,100615582834820),(1098,132504104517768),(1099,8855504629451168415892),(1100,123709488275508),(1101,8523579452),(1102,571992890495352870),(1103,69825901109295),(1108,38387896282753508818911248),(1109,33854018585810625662386222),(1110,572010485164728352),(1111,4685909891719199383577),(1113,53332153065504),(1114,572024230469156911),(1115,32989040255012),(1118,100616321007668),(1120,571992890495336480),(1121,468430989786751023),(1123,30240126844950),(1126,4685909891720541560857),(1129,38387527302859678928003094),(1130,10000318516),(1134,51682885673030),(1135,8523710556),(1136,571992890495377446),(1143,62128917282848),(1149,4685909891719534927897),(1150,67077793128493),(1151,572019279445590071),(1153,55531511914578),(1156,1031448570488635484),(1159,572010484694786101),(1160,20106683061891809215621439448955371524),(1162,106115557154868),(1163,4685932415214894374937),(1164,103366375276596),(1165,1026920776303419446),(1166,8187912261),(1169,837766298721116212),(1173,12685000756),(1176,32989040254996),(1177,35737819324436),(1178,34155475169369098644045873),(1179,508963939007643716),(1180,508960089911599129),(1184,6174695484),(1186,508960090381361177),(1187,4686017986907825692697),(1191,33854018585813373099032620),(1193,572010484829167686),(1195,69826572492892),(1197,3136266277794537988117),(1198,117112149426308),(1199,391851654179504153),(1201,391851654649405462),(1202,4686022496006152257583),(1203,16711868629),(1205,35738087776288),(1207,75264044945690457300566068),(1208,50581561843732),(1209,16711852185),(1210,16711868569),(1212,5963711797206095146526712491319300),(1213,468429893160837165),(1214,33854018585804027250196524),(1216,16711868440),(1218,999917878962200726),(1222,56631627538470),(1223,4058752127208035762198),(1228,4685981958661636489293),(1229,16712081633),(1237,968374535333134468),(1238,3431477246563149266988),(1242,495453140528439334),(1243,1153045212618424494),(1245,5460781243502124826676),(1247,38387490413869084560539692),(1248,6752080354657738432599),(1249,7969961814378463568007),(1250,972869339471618183),(1251,572019281996062758),(1257,7896161332229927927872),(1258,67077793423420),(1259,1035951067718557792),(1260,12818833502),(1261,508963939276062756),(1263,103365099962420),(1265,136905372737689),(1267,468430991934283783),(1268,56631157776406),(1271,103363288014900),(1273,8855473099851636269140),(1274,1080981565830127687),(1275,56630687973398),(1277,1837530776884404256),(1279,124807187562548),(1282,124805576818740),(1287,633898146602546534286789836975),(1288,136896043286552),(1290,117659959222405),(1295,990910129817288756),(1298,3099219650765100589062),(1303,1085494519158989007),(1308,68916889244808477129572404),(1309,1144039658134380649),(1310,15301812329),(1316,130857387729079),(1323,3837377684225969913908),(1327,155037179535383),(1331,47832917008403),(1332,34088551653395),(1334,572010485097603104),(1337,463918594536169494),(1338,237713202851774116047855476780),(1339,572019281996062790),(1340,69822679752751),(1347,69826572492860),(1352,6174498869),(1353,118209782145156),(1356,117109935161396),(1357,56823350899569048402034740),(1363,486445941273698372),(1364,468429892825489444),(1365,33853944789819433645621292),(1366,69825297129531),(1370,572024229395554336),(1372,69823350923296),(1373,486445941139210300),(1376,1002769818794941442904845287456),(1377,468427692124086289),(1381,572024229395554366),(1382,136903559790678),(1386,100061396803607),(1388,103364361756724),(1395,117110941868084),(1397,8412688192243149996164),(1398,959351393092788276),(1399,125906363514932),(1403,1121518367771648213),(1404,508963939276161072),(1405,53332622876704),(1406,53331481591825),(1408,67103315556994605969236006),(1411,62129185759317),(1412,572019281861812309),(1413,7969961801733610037300),(1414,7248552027),(1417,120411020501140),(1419,544991086759288884),(1424,29319845718424221232062489),(1425,3837386693622905561120),(1426,57181383442509),(1427,130307430326404),(1429,3837386691975785865248),(1430,6778691661),(1431,463906499438460975),(1436,311994743623349231121865490508),(1438,104465887019183),(1441,103366039601204),(1442,67077457584181),(1449,136354877808745),(1454,69826572509278),(1455,572019281996062768),(1457,1144014920733589556),(1459,69521536635570073923379337),(1463,62128917299232),(1464,7969961822626344386713),(1465,8486470664936548933766),(1471,129757876101284),(1472,17114800369),(1473,56631157776469),(1475,125908376657972),(1481,4685905391419516428350),(1484,69825498636350),(1485,53332421566496),(1486,62128917159968),(1487,50581897322528),(1488,52232909922324),(1491,990910679573217413),(1494,436884899660742676),(1497,3579091720553550413856),(1498,9445881521099398504670),(1499,1031441424602669108),(1503,103364361871412),(1505,9187478466036428349572),(1508,91268592312357),(1516,136905372737751),(1517,53327991848977),(1518,572010484829003831),(1520,76775202269732942950096981),(1521,1085494519158644788),(1524,69826572509246),(1529,571992890830938160),(1531,571992890495352854),(1532,571992890495377430),(1536,131957301805245),(1537,999919528296767623),(1538,4685905389770248912958),(1543,4686022496006420889647),(1547,954863183070994486),(1548,752158319288533062),(1550,572019282465882216),(1558,2089249138005804045390101610545156),(1560,132506654728328),(1563,102815344263220),(1566,127008962560183),(1568,549501283926122566),(1574,1031432077814431796),(1575,131956831363177),(1576,423386197889835033),(1578,67076383744045),(1580,423386199433338905),(1582,50581092057133),(1586,8522967770889374326806),(1587,140204444491929),(1590,38387453461827544915828780),(1595,9445746381771072995481),(1596,17114800353),(1597,69826371133527),(1598,17114800321),(1599,53332153114644),(1602,96768634192005),(1605,4685887361076544569390),(1610,55531511930965),(1612,56630687506451),(1614,10268852361),(1615,495453140528414807),(1616,60480052568151),(1617,391843405828882440),(1621,51682885181459),(1624,4649011904371877331020),(1625,4169419075903608242180),(1627,67075914219597),(1628,21103766332862303684425424588553699372),(1629,90169886015539),(1631,508963388580823108),(1632,131956697145449),(1634,572010484829167648),(1640,67103352950413652806238343),(1642,8522967767039405907993),(1643,38386900045993434027507756),(1644,544991085618315332),(1649,1080990362929848399),(1654,38083524775852071021019158),(1663,3542193746401240399948),(1664,30225359338372845508116486),(1665,4686022496006420889679),(1666,4685909891720541642777),(1672,1783478785128718412),(1673,67074571878445),(1674,140200014872726),(1677,572024226576769071),(1680,117661570228361),(1682,968374537145335961),(1687,4685972942113311342617),(1690,423386197419933721),(1694,7969961814378463568008),(1695,572019281861550133),(1696,391851654649405465),(1699,69825498636335),(1702,436884902143983641),(1707,8523710524),(1708,959364588171845684),(1709,572019281995767863),(1713,572010485164728400),(1714,572019281593335895),(1716,972894628239057046),(1727,572024229798355023),(1728,3099363781346339233798),(1732,6778740821),(1733,69825901322327),(1738,7248535643),(1740,423386199232225349),(1742,270246217769164845),(1743,8523472967),(1748,391843405828792327),(1750,549501284328996941),(1753,1819524072808636460),(1754,2619698896935045136423),(1757,468430990793498671),(1760,240189082819664412155060797484),(1762,1787976884513071108),(1763,232759024621528839717696741380),(1769,118478567708927282362368006),(1771,97926828761958441661038596),(1772,3173222820734921252885),(1773,6107603004),(1775,67076987822125),(1778,508966138500735024),(1780,572024230267854903),(1781,35735805804561),(1784,106115624304785),(1790,7248289851),(1792,1040432129505288244),(1799,34088551882759),(1801,67626139557933),(1802,50582702825532),(1805,31435871731116694447521808),(1809,53881573171255),(1812,106113677393944),(1813,1819489987813892140),(1816,136354542051413),(1822,132506655170733),(1826,50581561843748),(1827,88859885128365020432351286),(1829,77380660763244850986803225),(1832,16174760113),(1833,252558508504491642501588156455),(1834,35738289135648),(1837,468421095188398085),(1838,125905893654661),(1842,17114603713),(1846,56630687481875),(1847,126449676361750),(1865,38386715538020300755558444),(1871,69826370822199),(1872,572013232131596341),(1881,9371981942711529709673),(1883,125352446451797),(1884,126459139006569),(1885,1035927977974374454),(1888,7896161326732369723446),(1901,127008962683013),(1903,125358352932996),(1907,1040455768535539844),(1908,423386197420032007),(1910,100615582834825),(1912,1031444175731146949),(1914,1040401339421220918),(1916,90169886793780),(1917,90170222338100),(1920,69825095983126),(1921,28110403106213564138962948),(1922,25389656068923175989297158),(1926,56631157776435),(1927,7010587004604886327383),(1928,56631157809239),(1934,14905478154053365456928),(1938,10847153946333620658230),(1940,83020040880215),(1941,117108257234996),(1942,869299194305052825),(1946,27203967239144243122667545),(1948,1144046255204147305),(1949,1035933475532513344),(1950,1144040757646008425),(1957,33249297426088228964261943),(1958,544997684231725141),(1959,15369281588),(1962,69825297080375),(1966,9372063008604333727829),(1967,67076719550524),(1972,123314566121771383975936044),(1981,17593863946245),(1982,38386900045993434497392686),(1984,1148550411634647175),(1985,1837521980522872908),(1988,999917878962077875),(1992,963853893275656326),(2004,6510190624),(2006,495453140528062471),(2012,279807698175818434919547650064),(2014,1824004580007124998),(2028,67625804152854),(2032,1769943792292634630),(2034,16712081601),(2035,53332153065494),(2037,140203907358873),(2040,30238717452295),(2043,35737819324452),(2061,118209782268051),(2064,9408911456361728368806),(2069,1035927981665927332),(2076,571990141984759834),(2081,8523368657784918974599),(2090,9371959417022582866041),(2091,123709286195287),(2092,104465886683271),(2093,123708011634800),(2094,314470623997072390003337052204)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10a41e980d70b6d 0x27a44fb898f0bfe 0x4464c83630af6 0x1c47f08dd2806f) (w 0x2f4011803701ea 0xd8c2e88021003a 0xac008857b013a 0xe3b880030016)) (q (w 0x2e49881eb10b1 0x2fca00ec2f31bb1 0x11c2010c2d11b3a 0x188c5558cd70b02) (w 0x383c00e8a248047 0xbcc5fc8933116e 0xd0c636401d85a6 0x362c1b1855306d2))) (q (q (w 0x2002015c0110af6 0x17ec7818c9f07a6 0x317404581850bf2 0x279c00588b701f2) (w 0xb5c008857b04ba 0xa545338f048017 0x24cc7fb8019185a 0x15ec04e825d13ce)) (q (w 0x64201bc2d30022 0x27a44fb89410c8a 0x442bd809d06c6 0xf60c88f0c8073) (w 0x2741b1897104fe 0x3912023c0110af6 0xd8c5128d01007a 0x26c008857b013a)))) (q (q (q (w 0xe2a024c039008e 0x14e1fa84c51c2a 0x442bd809d0431 0x3f64045405d85a6) (w 0x2e1b1825d0016 0x152417783b10045 0x8e3568d571136 0x17e1798e5311c1)) (q (w 0x1a63ef80050ff9 0x3e0a038c0350fad 0x384c62a4079898a 0x24742c78aa68103) (w 0x21e21380a28107 0x153a045c0350f35 0x41c1bb40918846 0x30f41b983e10406))) (q (q (w 0xa04bc0031492 0x85c5da40a387ba 0x31dc18b832e814b 0x1e2a055c2530cf2) (w 0x141f380ab1d42 0x3a7a055c0030022 0x68c15d85690b46 0xbcc01088e11c1e)) (q (w 0x1dc7508788815f 0x2de04980778006 0x1e2c05ec1430005 0x1cc469e40b7816e) (w 0x2dc3cb40c19386 0x336205bc7950f1e 0x1e42065cd9f0796 0xb4c18840b7816e))))) (q (q (q (q (w 0x2dc40ba82ac81af 0x42c80d817d1a4a 0x12140088005036a 0x35c05b40dd8006) (w 0x3740bf80c0816f 0x1e2a060c003090a 0xc2428173020a 0x24c3c780b701af)) (q (w 0x29205bc7910f1e 0x1e5a052c40909f2 0x2ac3d4407780ee 0x1e5a055c52d0f8a) (w 0x25c03b80ab017a 0x1e543cd878f016e 0x1de008878f000a 0x1405780c10f11))) (q (q (w 0xa04bc52d0022 0x25c06b40ab820a 0x1e3c03b85d1016e 0x1e443c780930f2a) (w 0xc0fb878a80ef 0x19d43cd40938f12 0x1d0c3c940978006 0xa43da40af8eba)) (q (w 0x28e05187908053 0xf22014c0290021 0x1722052c66d014a 0x35a400140b7869e) (w 0x6dc027856a817b 0x1f4051878c809f 0x1de00880770f22 0x1e2408587310271)))) (q (q (q (w 0x12042189043019e 0x2da051c0030f1e 0x28c22d8789012e 0x28c2a680771dea) (w 0x1b45e48af8816f 0x2bc16983ff044a 0x330400187930f2e 0x1e2404b81b50022)) (q (w 0x25e05b854d00ee 0xb4c02b8d3f0045 0x25c271835b0f62 0x28c2a68077016e) (w 0x36c49940238022 0x1dc00181171fee 0x8c21f854d00af 0x9fa04bc011001a))) (q (q (w 0xc08b827d144a 0x101424089848147 0x17c107864f09b6 0x227470780a30596) (w 0xc41780ed0042 0x97421f854d00ee 0x25c01182f30c86 0x1e3c24080aa8043)) (q (w 0x5140ff81c48047 0xc08b858307fe 0x25e202fc01100ee 0x28a04bc69f0dae) (w 0x371a05bc25d01f6 0x9f400c8003022e 0x2a42060c25d04fe 0x30468882fd098a)))))) (q (q (q (q (q (w 0x2dc41788c70416 0x9fc00c80970df6 0x974001811704fa 0x160c009401980ee) (w 0x17e008807700be 0xcea04bc0210f15 0x1e5a067c253100a 0xb240b880cf00be)) (q (w 0x10fc01080990032 0x6600180970a9a 0x1e6a04cc1f90f71 0x6404b878900e6) (w 0x367c03c40198006 0x100402d8d63071a 0xc08b8bb302d6 0x351c37286c50dce))) (q (q (w 0x6c2718f5501d6 0x351c06081590302 0x138c12e8ee9087e 0x94c33d401b80ee) (w 0xbac1648331066a 0x185440380c102e2 0x4427186430a02 0x8400d40738006)) (q (w 0x1ea200dc54d0032 0x1dc00c84e306b6 0x86010801b0a9a 0x20aa067c01b0f11) (w 0x94c06782031dda 0xa2010c0210006 0x64271802106b6 0x6600d854d00ee)))) (q (q (q (w 0xa00dc1710155 0x25c00c81710046 0xa5c3dd40198006 0x240c5f0402197ba) (w 0x4443e484230886 0xd428080210fae 0x1dc3c780110526 0x6400a80190a9a)) (q (w 0x86008854d00ee 0x8e00c808b0021 0x1cc7aa905d11b9 0x3ac03b84e318f6) (w 0xae2014c6231a36 0x3ec63f84c30186 0x84271807318ca 0x1dc3118d1b01d6))) (q (q (w 0x543c780230a9a 0x4400c854d00ee 0x25e48787aa8043 0x64010835b0f52) (w 0x8c2a6807709c6 0x16f469040238f1e 0x3ce461e8a49112a 0x1ee404e81b51476)) (q (w 0x6401a87d70fc6 0x8e01180210022 0x305c6b285310b29 0x841ad87ab057a) (w 0x1dc01184e30022 0x2022010c0190a9a 0x254c2718c7f12b6 0x54010878e8047))))) (q (q (q (q (w 0x442a680770032 0x6402b87c28033 0x1c5403c81c68043 0x38ac27084dd0dce) (w 0xb4c1ed80c105da 0x45c597819710b6 0x843c5825d0006 0x36ec10a4021887e)) (q (w 0x69410688c30426 0x2c01b405784ba 0x1dc3c58003022e 0x3fac3fa40218042) (w 0x6400187f900be 0x39b478240378632 0x279c0018117016e 0x1e5a02fc0110af6))) (q (q (w 0x33b46e280131fd6 0x56418c825d0006 0x15c005805f0f36 0xc08b857b06c6) (w 0x84008843f006e 0x20bc175830e8027 0x5fc24580bd01da 0x4c3c880e30006)) (q (w 0x4e3c782930042 0xc3868eed0179 0xde00c87948043 0x27a47ec89d503ad) (w 0x97c0d4405786c6 0x83c02b86a10146 0x25ec650898d164a 0x15e169843f0a52)))) (q (q (q (w 0xcc6eb807b018d 0x202019c09b0002 0xcc02480a3007a 0xd8c01c8053008e) (w 0x15c019c003022e 0x442bd82d3087e 0xe6009878b006e 0x1e24010c1730041)) (q (w 0xe43c880030916 0x4c3c440398026 0x1e6c7f58002807b 0x306481040478072) (w 0x263c26d85ff0b46 0x3b41b189e913ee 0x3212024c037060e 0x3c0248d15048e))) (q (q (w 0xc22f8103193a 0x58416480988093 0x24dc00b8fa900a6 0xd8c0a583ff08c6) (w 0x11c02487f90ffa 0x4c21f80190c2a 0xe401e81f70f22 0x3a009c0110006)) (q (w 0x117c0818c9d1cba 0x3ae46278f3d04a6 0x64008803d0026 0x4e3c780030072) (w 0x1f0c3d480eb0685 0x217200bc01118f6 0xcc1b485911b16 0xdc5a28aad1d76))))))) (q (q (q (q (q (q (w 0xeac00b8bdd05a6 0x10fc00c84e31a8e 0xce00986230022 0x1ea4005c00b0055) (w 0x174015c003022e 0xce009803300ee 0x391c36a8d8b0de5 0x210c1b185b10aa6)) (q (w 0x138c03987b31d76 0x2a01cc0190022 0x24c005c003022e 0x10fc01c80770f22) (w 0xce01983190026 0x8201ec9c10021 0xf43c880030916 0x4e0198013006e))) (q (q (w 0x8679688850559 0x1f5a009c0130f1d 0x2f7404b40339eba 0xb4c05b4017802e) (w 0x3b04015807d17f2 0xcc00b80770f22 0x640098615000e 0x153c01440178022)) (q (w 0x2746278ebb0ba2 0x4427180390846 0x2c76040298032 0xcc00b802900ee) (w 0x6400980070c2a 0x415c3c8400b8022 0x1c30a8032802f 0x1e00880190026)))) (q (q (q (w 0x274a011c0230fa1 0x138c00887bb0122 0x4c00c8023095e 0x1c311800b0526) (w 0xa60098011002e 0x4c00c802300ed 0x8e003800b0526 0x2e6417583a90041)) (q (w 0x138c1e8879704a6 0x1c00880030016 0x4400b80290046 0x1e22003c78f0026) (w 0x116c0018117003a 0x116c006878b000e 0xa005c011000e 0x1204009c0070036))) (q (q (w 0xc0038011002a 0x12143c840178016 0x1c00180130037 0x103a005c00b002e) (w 0x120405e8b730262 0x42c0088019002a 0x4600380030016 0x42c00c8b671939)) (q (w 0x4e00380030016 0x34f200ac0110f21 0x2c00a801310fe 0x6c00880070006) (w 0xe00380030022 0x26fa003cb131de1 0x672005cca11b16 0x10c42408f2b0e76))))) (q (q (q (q (w 0xe82008c0030aee 0x1c8477881e10006 0x14b45f18a2f07ce 0x203c2db40138006) (w 0x35041788f4b1932 0x3dc7f3857b06c6 0x3b6c4ae80b2802b 0x3a00bc0031f02)) (q (w 0x3b9a00cc8671df2 0xef4600820910ca 0x14b45bf8edb0e42 0x300a00dc0031e9e) (w 0x3bec1d1800f0956 0x4424088690aee 0xc01f80031e9e 0x7600181568023))) (q (q (w 0xb242c289ff0a89 0x8e001832a8043 0x3d3c5bf823d0a8d 0x743cb40298006) (w 0xe4402d84168057 0x118c65f8e1b00a6 0x52c3ca83ff06c6 0x10fc2988c4f0056)) (q (w 0xf743c882c90f1e 0xa4400e80290022 0xc7958f4f140a 0x22a2008c7710f32) (w 0x59c68988891caa 0x1e2c31182f31a9a 0x9b46ac402b8022 0x40ac0d780188067)))) (q (q (q (w 0xac1298b870396 0x1e5c0018f4f0526 0x1e442a686231afe 0xae43d87c28033) (w 0x447a78013122e 0x1f1201bc0030032 0xdc3fa89170036 0x1fa201bc0190022)) (q (w 0x6401b87e70026 0x245c43d87bc8027 0x3d3c00c80130fb2 0x3532009c0030022) (w 0x59c6898acb00fe 0x3200cc62305e6 0x360404740138026 0x3ee40018ac317b6))) (q (q (w 0x169407e82f305ee 0x160c1ff896517d2 0xc01540378c46 0xac00d878a8057) (w 0x3d3c21f8037122e 0x4c3c880030ba2 0x19c50f401b8022 0x2dbc7d484b9097a)) (q (w 0xc2c18167128a 0xe6001887a806f 0x116427783c5000d 0x3ea425c84bd092e) (w 0x59c4a2803716de 0x29c0738039010a 0x3d3c08b80130036 0x282003c0030022)))))) (q (q (q (q (q (w 0x1e44009c0f7048a 0x1640c087188037 0x3ea445981251ef6 0x3dc407801502ce) (w 0x3d2c6dd80ac806f 0xd8c64c8a7313d2 0x1f1400b8f3b0f86 0xdc07b880f0f92)) (q (w 0x2d465d403d8036 0x1540d18ca3053e 0x3d3c12981d30396 0x1e5c01fc00301ee) (w 0xf60088007007a 0x5c4eb87330fcd 0x6c01e87eb0fd2 0x3c7200bc0070022))) (q (q (w 0x119c4fd871502aa 0x3dec6d480c90856 0x2eb420f8b9d024a 0xc07b880f02ce) (w 0x6c01c878a8037 0x440038f4f087e 0x1e3c88003002e 0x5e00188990f1d)) (q (w 0x96c01ec0e7051d 0x5e00b8006808f 0xa8413183650ba5 0x37a45fb89631a26) (w 0x3dc311894705e6 0x14e2bd87328093 0x14c3cd80a50f29 0x78202bc5010092)))) (q (q (q (w 0xf2025ce510096 0x202c007804b04d6 0x16141758d570592 0x2dfc76d8e3d19aa) (w 0xc7a789470f86 0x3cec72587c2807b 0xf43e480a50cda 0x5c3cb803f00ae)) (q (w 0x181200bc0070022 0x76438f84a5008e 0x22d416482cd02aa 0x213c47e8be914d2) (w 0x14c431182f311fe 0x340018f4f087e 0x226401c87bc807b 0xc7a7803d0006))) (q (q (w 0x2dfc0148896807b 0xc0738f4f0a5a 0x37ac26980b10f2a 0x1744024805301ee) (w 0x7ba01fc501007a 0x10a42d38a7519fe 0x27dc7a58fd91882 0x160c1b189e914e6)) (q (w 0x7740fa8922808f 0xef4405859f033e 0x14b45bf80290e42 0xa600185d11e9e) (w 0xa421f80470055 0x5c01e80f7007e 0x3d3c00880070a02 0xca003c7990006))))) (q (q (q (q (w 0x15ec79240118006 0x1e425e86db1156 0xeac28688b31a8e 0x5e31184e318f6) (w 0x5a003c0070f11 0x4162014c4e316de 0x6cc0e581cf03e6 0x445db800f0057)) (q (w 0xc1348f4f0e06 0x1512003c61d000e 0x313450283531802 0x248a019c0e70006) (w 0xc49582df047e 0x440078007089e 0xcc0018b871e9e 0xc7a78007089e))) (q (q (w 0x1e40aa8328800f 0xce10d88de8023 0xf6007806b111d 0x8646f80210589) (w 0x743bb8785021e 0xfe0018f4f000e 0xfc01a801d0f05 0xc010403f800e)) (q (w 0x73c0d783808043 0x3d3c77d803d00ca 0xc0038061008f 0xd43cc403f807e) (w 0xfe01f87708093 0x1f5a019c0331ebd 0x442025c035115e 0xd40258b21119a)))) (q (q (q (w 0x1eac68287b88097 0x1e32025c0350096 0x1bbc11c4057800e 0x2241a68fbd07e2) (w 0x143428884e5074e 0x29e40f380f30986 0x230453686b9064a 0x15c006816705e6)) (q (w 0xfc003804b0f12 0xc23689de807f 0x94c0e581d30086 0x1eec021c0031e9e) (w 0xfc261804b800e 0xc311803280b3 0xfc0258f4f00b2 0x2d41be40338006))) (q (q (w 0xc7a7829113fe 0x1f2402cc00308da 0x1c01a804b0066 0x2e43e14033807e) (w 0x237c2c6882517d2 0x1f2407f87c51136 0xc00380350a02 0xfc019805700b2)) (q (w 0x27fc48440338f12 0xd34114403f8006 0xce01987988097 0xfa02ccbdd0331) (w 0x1e6c311889b0592 0x15c2618f4f1702 0xfe3cb80330006 0x3d3c00180070275)))))))) (q (q (q (q (q (q (q (w 0x9c023405b8006 0xce3b880030066 0x15c0198939007d 0x16c236878a8067) (w 0x1dda019c0330006 0x1f4c001800702ae 0xc144403f800e 0x15e001828c808f)) (q (w 0xa4202dc0031685 0xc073405d8006 0x19e00180d480bf 0x62a039c00301d1) (w 0xc13440778006 0x1fe001826a80f7 0x24aa040c0031231 0xc45e40858006))) (q (q (w 0x23e00189ee8113 0x2a6a048c00313fd 0xc36f40938006 0x2660018a38812f) (w 0x2a6204dc0030191 0xc57640a18006 0x29600188688147 0x2c5a053c0031615)) (q (w 0xc4dd40ab8006 0x2c60018b62815b 0xb62059c00311a9 0xc43140b58006) (w 0x2e60018898816f 0x209205ec00312dd 0xc43240c18006 0x31e00187408187)))) (q (q (q (w 0x382064c0031915 0xc18040cf8006 0x35e0018ae681ab 0x36206dc00314ad) (w 0xc79540d98006 0x386001846c81bb 0x30da071c0030f0d 0xc39040e58006)) (q (w 0x3a60018f4e81cf 0x2efa075c003050d 0xc70040f18006 0x3d6001819481e7) (w 0x63a00fc003003d 0xc77d40f98006 0x3f6001870281f7 0x2b6207fc00315dd))) (q (q (w 0xc11141018006 0x33600180cc8207 0xa62082c0030409 0xc0d041078006) (w 0x44600189148217 0x1a5a089c00307ad 0xc03041158006 0x46e00183ae80c3)) (q (w 0x1452001c0030335 0x12144e2802d0c1a 0x73c0268051000e 0x3a407d803d00ca) (w 0x134718878e809b 0x1fc02b879113c6 0xf403281d31ca2 0x3a42a6803301f6))))) (q (q (q (q (w 0x32e201ec03f0ee2 0x3da40aa8d571bb6 0x32dc2ab8b00809b 0x338c689804d0aa6) (w 0x201c42584db0b66 0x313c034862305e6 0x14c422d89750ff6 0x1e3c07587c50a9a)) (q (w 0xfc26c87fb00fa 0xf43c080330fd2 0xfe0198790807b 0x212c16682d5129d) (w 0xa026c6ad100e 0xf400e877f000e 0x1fd400380608007 0x1932001c03d0006))) (q (q (w 0x8200ec629093a 0xcc003878d1726 0xbcc602402185e6 0x8201ec4c7097e) (w 0x14622d802181d2 0xd8434884b11cb5 0x1a64d686e50dc2 0x2f6402880450f31)) (q (w 0x1f40104045807e 0x1c01a90550f1a 0x2ea010c045007e 0x39440f080250362) (w 0xb42cb80e506b2 0x14b471e8b7f01ce 0x1f543f0886d0fee 0x8400380e91336)))) (q (q (q (w 0xe001803f008a 0xe00180430f15 0x1e5a010c0070291 0x16a001c7890006) (w 0x454007402581c2 0xd7423c8f890212 0x192c26d85f90ab2 0x172016c5a510de)) (q (w 0xc47f82c901b2 0x10e075878b01d2 0x3846f8875b005d 0x2fa471482eb0ba2) (w 0x16946ad88430eea 0xcc62780430efe 0xb2017c0030ba2 0x1f1c3fb82f316a6))) (q (q (w 0x3ac242897501f6 0xc017878301d2 0x1c030803f01be 0x1e62016c0030ba2) (w 0xa017c03f01be 0xdfc26440439ab6 0x1a3c06080c90e56 0x3a7c0198c1d0b1a)) (q (w 0x16943118dad1086 0x1160018be905f2 0x5040778265010d 0x3ef45d081bd00d2) (w 0x76435b86e51f5a 0x210c74f8c1d0b1a 0x1145f482f90b4a 0xc2e88c4f0086)))))) (q (q (q (q (q (w 0xb60178795005a 0x40e435d8a5f17ed 0x21741cd8263059a 0x10e03f81e0805f) (w 0x174400380610059 0x8401f402d8006 0x1f82010c799005a 0x356c3ba4045959a)) (q (w 0x356c2f540518efe 0x1e52022c615008a 0x19dc0288045043a 0x9c30c861d09b2) (w 0xfc00180330042 0x1c43ea4003805a 0xc003808a8043 0x96401f40078f32))) (q (q (w 0xe3c48003000e 0x3f4074802b0165 0x4f2001c00301fe 0x2bac067810102a2) (w 0x29424080dd0862 0xae3b880078006 0x1e22016c78d0f1e 0x1e44016878b0032)) (q (w 0xbd45608db28033 0x2ad444488a9064e 0x188c7d48ab91bbe 0x3ea456086e4805b) (w 0x7c01687928067 0x3d402b402d8006 0x19c063403f80e6 0x42c01f8a93001e)))) (q (q (q (w 0xb60168018808b 0x1f64022c07b0089 0xb600c802d0f9a 0xb43dd80450f79) (w 0x2ae401940198032 0x2dbc3ab8233045a 0xac0b383ff0b06 0x1e3c3c687990032)) (q (w 0x1e4a00cc78b0f22 0x64015c0030156 0x36245968c048033 0x1e6400c8790805b) (w 0x59c5968f348033 0x3c07a805c8067 0x18606180d300a3 0x742028c0b300a1))) (q (q (w 0x28f401d875d00c6 0x784007823b035e 0x16c07c80f500fe 0x17c01c80e1016e) (w 0x8c3c680030862 0x17c01240198032 0xac00c8790804b 0x663cc878f0f22)) (q (w 0xca015c0030f25 0x1e541798881013e 0x9c015878b0f1a 0x644c089670032) (w 0x2c407a89aa8067 0xee08580b30112 0x1e22031c2c90125 0x1e3c321803b0066))))) (q (q (q (q (w 0x19e2ba80da8067 0xc3e789390fdd 0xd14031889a80d3 0x190c01d87af007a) (w 0x1f642ba89670f9a 0x6401387e70fca 0xce01987bf0006 0x2e9c22884ff15ed)) (q (w 0xee23f84310c86 0x2baa01ecfe50f2d 0xc218847f00be 0x1c6001808c80c7) (w 0x35fc26f804b0735 0x188c261899916ba 0x43403a404b87fe 0x18c3c680710096))) (q (q (w 0x14400480310326 0x3ac01380e1016e 0x64019803d1fca 0xc01d40098006) (w 0xc407187cc8063 0x243f289570972 0xc00c8033007a 0x2f743e040098f1e)) (q (w 0x2f7400440198006 0x41402180a08063 0x2f743c540339862 0x27043d8403b8012) (w 0xeac005403d8006 0x14a440382ef0786 0xf431184e30ae6 0x44c066800e8017)))) (q (q (q (w 0x5a400b403d81e6 0x1ecc019806d0ebe 0x10c00f80168087 0x1fd401e87b4802f) (w 0xd6c3d84017802e 0xf600184e30fda 0xd6c2718afb0fa1 0x5c3c484e3003e)) (q (w 0x1f0a005c00b0ee2 0x2c3d489c106b6 0x2764156400b89c6 0x224405084e3035a) (w 0x1f5200bc07b0226 0x7c3c18017198a 0x2400587c70f6e 0x59c014400b8076))) (q (q (w 0x2c01d878b0012 0x2c9c76f8a0e802f 0x22b425c849708b2 0xfc02f80a1047e) (w 0xc03d800908b6 0xa457d87d48053 0x1fec3e387b702ce 0x2c08b867f002e)) (q (w 0x2427186430076 0xc44b987748017 0x7243e140178016 0x9c004801717ba) (w 0x16400440178016 0x2f7440487ba8053 0xa400484e301ee 0x3c3a00bc00b002e))))))) (q (q (q (q (q (q (w 0x1dcc014c07b13b2 0x9c271877d0efe 0x2c2018c9730006 0x190c3f687b11e52) (w 0x3c9201fc00300be 0x15d46bf80790db6 0x22b431184e30f66 0x6b44ec82a68087)) (q (w 0xfc05080430097 0x1ec021405189c6 0x59c013803f00a2 0x1f0a018c03109c6) (w 0xc43e087a90052 0xc013800909c6 0x1432014c0170016 0x130c2718789003e))) (q (q (w 0x2e0c50840318f1a 0xc6271878d0062 0xc40b38cc50f19 0x5c014878b0012) (w 0x1844575400b8016 0xe402f802501ea 0x116c00bc4970006 0x24005802981d6)) (q (w 0xc75b87ce8063 0x2ac1ad87d08073 0xaf44e084e30072 0x4c3cc800308b6) (w 0x2c00480310046 0x1fd44fa88fa8027 0x8c0138fe508b6 0x8e004800b0026)))) (q (q (q (w 0x3c3c04080f90609 0x1ed43fa807b0222 0xc0138fe50fde 0x2400580130046) (w 0x2c341d586fe8017 0x138c2be8d03150e 0x282009c5870c46 0x4c3db807b0096)) (q (w 0x24271803b0056 0x2f743dd40238016 0xc458480188063 0x1f3c7a6803c8033) (w 0x27ca018c0030fe2 0x2743d6884306b6 0x1744271845b0afa 0x1edc00f8afa8073))) (q (q (w 0xc401c87c70faa 0x24011801909c6 0x174434086190016 0xa400cc6430016) (w 0x2d7450840238012 0x21143ca402989c6 0xc6401480f7004e 0x35c3ac87b28053)) (q (w 0x240118029004e 0x255a011c0190016 0x3ac18c811b021e 0x31643e740298006) (w 0x2c243c640318006 0x272018c4e30062 0x1fc43e787b101aa 0x3143b640398006))))) (q (q (q (q (w 0x4c3ea87b715f6 0x190c33d80310072 0x8c01485d109c6 0x4e004800b0032) (w 0x6600187590fd9 0x138c5848b5d0fa1 0x8c00980270032 0x263c880090016)) (q (w 0x4643018cb70a49 0x83c193889d0542 0xbcc004850114f2 0x188c6f4884f07a6) (w 0x4e2b980828017 0x2405c83dd0ef1 0x334405382e88033 0x121406c81730206))) (q (q (w 0xbcc004880709b6 0xaa4175802c8047 0x1e2404a878d00f6 0xac01180090a02) (w 0x663b8878f0032 0x64011c0eb0f15 0x34448840198ee2 0x7429480bf1c46)) (q (w 0xbc0268525084a 0x24280800b165a 0x344c425880707a6 0x640158a690c46) (w 0x2e43c6401d85e6 0x76004801d0053 0xe646ed82cd12f9 0x2cb40058d13180a)))) (q (q (q (w 0x6400485011096 0xa431182f30056 0xac004801d0ae6 0x2405c87aa8017) (w 0x64022878c8033 0x32c74940198632 0x140448d802d1b12 0x2cb43118ddf0012)) (q (w 0x32c42e401d8006 0xb41a28d8905ea 0x188c6ef80090a02 0x7400f8ab9165a) (w 0x1e2c005802b0032 0x38412189b68017 0x24129867902f2 0x2e3c7800b0033))) (q (q (w 0xc9c02a822b1055 0xaac076801f024a 0x1ec0da82a705d6 0x1e640058796803b) (w 0x1e5c3c7800917b2 0x1f41ee878c8017 0xb63b8800b0012 0x1e62011c0230ee1)) (q (w 0x155c6a0402d805a 0x20a41798d2f11a6 0x2b540158789005f 0xba018c78b0016) (w 0xbe015800b01ee 0x10a465580970c09 0xda442e8cd70dc2 0x1e542948013113e)))))) (q (q (q (q (q (w 0xc400f801d1572 0x188c6ef802f0632 0xc2005c02b0016 0x416c3c540138032) (w 0xb400580130012 0x184404c400b8f32 0x2c4cd80088027 0x66737878c8017)) (q (w 0x92005c00b0f2d 0xc07084d30026 0xa9c1758be88027 0x1fb200ec9b50346) (w 0xc00587b11ab6 0xbcc5f4800a803f 0x1b2403b40258f2a 0xa4004402d8d1e))) (q (q (w 0xa6015800b01c6 0x1e3a009c1790025 0x410840298052 0x2aa429d802d0c02) (w 0xb542d68cd7123a 0x355c4258807059a 0xa42c3857d11be 0xbcc0058d5b0c46)) (q (w 0x178a000c7890056 0x3df4403831b1b32 0x276c29e8aa90bfe 0xa42c38623181e) (w 0x202016c00b0afa 0x355c164802d0306 0x2c015858711be 0x24742a040018002)))) (q (q (q (w 0x1f42808279016a 0x188c6078d030012 0x2c2be80290b0e 0x407b8f010566) (w 0xa400585871aae 0x1ea400987ac805b 0xac2be8023005a 0xa422d800b0012)) (q (w 0x17c02d40018002 0x355c164878d00f6 0x1f4005802b0b0e 0x1e6400080290012) (w 0x4e01380248003 0xbd417782331b69 0x29dc5f48b5f138e 0x9c00f80130f66))) (q (q (w 0x1e2c009c00b0002 0x26000800904aa 0x66401480f70031 0x40048789004e) (w 0x15c400e40098026 0x2c004807b0b4a 0x4013802b0f2a 0x1e64004c00d0003)) (q (w 0x21740aa82308017 0x3702009c4bd00f2 0x2bf4009850d173e 0x14a44b58b231656) (w 0x3c42009c1690ae6 0xfb41ff8b3903ae 0x14a459280131c36 0x1dc2009c0010ae6))))) (q (q (q (q (w 0x84009879107ba 0xac2b9800b013a 0x52009c7890002 0x42b9809d0036) (w 0x4c3c4800100a6 0x2e3cc800b0056 0x4e03d830d1679 0x28200ac0010f35)) (q (w 0x2c03d80150026 0x3acc04e800c8017 0x15340058021006a 0x282005c0030002) (w 0x1e62006c01300f6 0x6c01b400b8016 0x28f405440198002 0x4bc05181b1029a))) (q (q (w 0x1840e6800f010a 0xcc02a806b00ca 0xc01a80dd0b76 0x24d40768fe68037) (w 0x5bc57c84c50266 0x52c0568dfd00da 0x1e5c2c380af07fe 0x6c0018cc10f26)) (q (w 0x2406e800b0f2a 0x1e4200dc015006a 0x5401a801b07ba 0x704234401b8ee2) (w 0x3dc30d84db1a6a 0x1cd46ca8200803b 0x26c0c08cb30856 0x3dc7f888211ef6)))) (q (q (q (w 0x32c200fc0010b0e 0x379462883f71b2a 0x4190831d0bc6 0x18942338cfe8047) (w 0x275432083410bf6 0x161c00f80231576 0xc07b87930f2e 0x1e5400e80191982)) (q (w 0x2c0018035087e 0x1e2400d8009002a 0x3401a40098f32 0x23a006c0010ff2) (w 0x1ec07a81cf0e7e 0x1040694019836a 0x3e40238057054a 0xa9c00a803510fa))) (q (q (w 0x2c00681b50556 0x402006c00900f6 0x6e448806b054a 0x6d415580191525) (w 0x3e4200cc07b0fee 0x6402e8091009e 0x1ffc43e80f90036 0x1fdc0da82ab054e)) (q (w 0x2c006800900f6 0x21f407c873f0002 0x1ffc3fb81b5054e 0x2c004807b001a) (w 0x123409c40098002 0x1c3c7400b81ba 0x2f421089f6800f 0xc22d80ed142a))))))))) (q (q (q (q (w 0x2401380070f2a 0x1e3c680090016 0x1e5c0158b070f21 0x2400a8c671702) (w 0x15d41124007800e 0xc3e887d30f9e 0xc64a87ee8017 0x1d9c0b488ee801b)) (q (w 0x2c261800d160e 0x1e3c3c882c90306 0x25d44b980f101f6 0x1ac032806d001e) (w 0x2e040138c67000e 0x1dc40018009002a 0x2e49a8010800f 0x2f0a006c003037d))) (q (q (w 0x45c006807300de 0x2e043cb83ff02ce 0x1e3c0048007002a 0x25ac0058944801b) (w 0x2c944af81a502ce 0x9c0c9852906c6 0x3dc5cd8fe70012 0x1e54001800702ce)) (q (w 0x2e043cb80270056 0x1e240068009002a 0xc18a87908007 0xe3c68009002a) (w 0x2c1c1a280670fe9 0x545c0843f00d2 0xc0038009004e 0x5463c87908007)))) (q (q (w 0x41a001c0090006 0x4c0428081016e 0xe3c580150006 0x5473280eb002d) (w 0x8400a80050006 0x122002c7990002 0x1600a8005087e 0x140018c7d0f35)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h100 h116 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u36 := (R (R (R Z3969 u15 15) u79 79) u100 100)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1128,(R u36 Z2029 36),(R u57 Z2927 57)⟩,⟨Z333,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2253,(R Z3314 u126 126)⟩,⟨(R Z538 u15 15),Z1580,Z2435,Z3612⟩,⟨Z823,(R u36 Z1822 36),(R u36 Z2661 36),Z3936⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1168 85),Z2064,Z3105⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3417⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1620,Z2485,Z3689⟩,⟨(R Z934 u81 81),(R u101 Z1895 101),(R (R Z2804 u117 117) u126 126),Z4041⟩⟩,⟨⟨(R u65 Z116 65),Z1216,Z2124,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z475,(R u85 Z1487 85),Z2340,Z3471⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u36 Z1724 36),(R (R Z2567 u58 58) u178 178),Z3773⟩,⟨(R u84 Z1016 84),(R u101 Z1939 101),Z2840,Z4071⟩⟩,⟨⟨(R Z162 u20 20),(R u57 Z1245 57),Z2188,(R Z3260 u123 123)⟩,⟨Z501,Z1537,Z2387,Z3521⟩,⟨Z777,(R u36 Z1771 36),Z2632,Z3903⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1996 101),(R (R Z2884 u64 64) u184 184),Z4130⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1133 21),Z2045,(R u121 Z2940 121)⟩,⟨Z372,(R (R Z1336 u92 92) u122 122),Z2261,Z3319⟩,⟨Z547,Z1588,Z2450,Z3639⟩,⟨Z903,(R u36 Z1834 36),Z2765,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z68 65),Z1180,(R u57 Z2076 57),(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),(R (R Z1390 u92 92) u123 123),(R u37 Z2291 37),Z3424⟩,⟨Z592,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3703⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1907 37),Z2813,Z4050⟩⟩,⟨⟨(R u65 Z126 65),(R u84 Z1220 84),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u14 14),Z1500,(R Z2351 u14 14),Z3488⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1728 36),(R Z2592 u122 122),Z3816⟩,⟨(R (R u84 Z1036 84) u92 92),(R u37 Z1960 37),Z2851,Z4078⟩⟩,⟨⟨(R u84 Z179 84),(R u121 Z1265 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3296⟩,⟨Z505,(R Z1548 u126 126),Z2399,Z3545⟩,⟨Z797,Z1782,(R (R Z2642 u116 116) u123 123),Z3911⟩,⟨(R u21 Z1080 21),Z2009,Z2894,Z4137⟩⟩⟩,⟨⟨⟨Z35,(R u21 Z1143 21),Z2052,(R u121 Z2944 121)⟩,⟨Z402,(R (R Z1340 u92 92) u122 122),(R Z2270 u100 100),Z3325⟩,⟨(R Z559 u79 79),(R Z1602 u79 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3645⟩,⟨(R u84 Z921 84),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u62 Z2771 62),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z88,Z1196,(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨(R u65 Z450 65),(R u21 Z1449 21),(R u101 Z2316 101),Z3430⟩,⟨Z609,(R Z1653 u92 92),Z2541,Z3749⟩,⟨(R u84 Z969 84),(R u37 Z1913 37),Z2823,Z4057⟩⟩,⟨⟨(R u65 Z130 65),(R u84 Z1225 84),(R Z2164 u122 122),Z3239⟩,⟨(R u78 Z491 78),Z1511,Z2366,Z3496⟩,⟨(R u78 Z713 78),(R Z1737 u33 33),Z2606,Z3823⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u37 Z1971 37),Z2859,Z4117⟩⟩,⟨⟨(R u78 Z284 78),(R u121 Z1277 121),Z2214,Z3300⟩,⟨Z516,Z1558,Z2409,Z3551⟩,⟨(R u78 Z815 78),Z1809,Z2648,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1103 85),Z2019,(R Z2908 u116 116),Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1157 85),(R Z2059 u100 100),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u123 123)⟩,⟨Z406,Z1358,(R Z2275 u100 100),Z3351⟩,⟨Z566,Z1606,Z2480,Z3665⟩,⟨(R u84 Z925 84),(R u37 Z1879 37),Z2792,(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1205 u20 20),(R u121 Z2106 121),(R u62 Z3178 62)⟩,⟨Z463,(R u85 Z1475 85),Z2329,Z3447⟩,⟨(R Z615 u92 92),(R Z1657 u92 92),Z2560,Z3756⟩,⟨Z980,(R u101 Z1935 101),(R Z2832 u53 53),Z4064⟩⟩,⟨⟨(R u36 Z150 36),Z1232,(R Z2169 u122 122),Z3253⟩,⟨(R u78 Z497 78),(R Z1521 u14 14),(R Z2376 u126 126),Z3505⟩,⟨(R u78 Z719 78),(R (R Z1760 u97 97) u100 100),(R (R Z2615 u59 59) u179 179),Z3868⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1985 101),Z2872,Z4124⟩⟩,⟨⟨(R u78 Z291 78),Z1294,(R Z2221 u123 123),Z3310⟩,⟨Z528,Z1571,Z2416,Z3608⟩,⟨(R u78 Z819 78),(R (R Z1814 u97 97) u100 100),(R u36 Z2653 36),Z3930⟩,⟨(R u85 Z1108 85),(R u36 Z2024 36),(R u57 Z2923 57),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1129,(R u36 Z2030 36),(R u57 Z2928 57)⟩,⟨Z336,(R (R Z1313 u58 58) u154 154),Z2255,(R Z3316 u126 126)⟩,⟨Z541,Z1583,Z2437,Z3613⟩,⟨Z883,(R u36 Z1825 36),(R u36 Z2664 36),Z3937⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1169 85),(R u57 Z2067 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R Z429 u137 137),Z1381,(R u37 Z2285 37),Z3418⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2486,Z3694⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z4042⟩⟩,⟨⟨(R u65 Z117 65),Z1217,Z2135,Z3211⟩,⟨Z479,(R u85 Z1490 85),(R u62 Z2341 62),Z3472⟩,⟨(R u78 Z650 78),(R u36 Z1725 36),(R (R Z2588 u116 116) u122 122),Z3774⟩,⟨(R u84 Z1018 84),(R u101 Z1941 101),Z2841,Z4072⟩⟩,⟨⟨(R u84 Z173 84),(R u57 Z1248 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3262 u123 123)⟩,⟨(R u78 Z502 78),(R u78 Z1538 78),Z2388,Z3522⟩,⟨Z794,(R u36 Z1773 36),Z2636,Z3907⟩,⟨Z1076,(R u101 Z1997 101),(R (R Z2885 u64 64) u184 184),Z4132⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1140 21),Z2046,(R u121 Z2941 121)⟩,⟨Z391,(R (R Z1337 u92 92) u122 122),Z2262,Z3321⟩,⟨Z548,Z1592,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨(R (R Z904 u17 17) u20 20),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u62 Z2767 62),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z69 65),Z1182,(R u57 Z2080 57),(R u57 Z3118 57)⟩,⟨(R u65 Z446 65),(R (R Z1391 u92 92) u123 123),(R u101 Z2304 101),Z3425⟩,⟨Z595,Z1636,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3742⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1908 37),Z2814,Z4054⟩⟩,⟨⟨(R u65 Z127 65),(R u84 Z1221 84),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z486 78),Z1501,Z2356,Z3489⟩,⟨(R u78 Z702 78),Z1729,(R (R Z2593 u116 116) u122 122),Z3817⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),(R u37 Z1961 37),Z2852,Z4114⟩⟩,⟨⟨(R u84 Z181 84),(R u121 Z1268 121),Z2198,Z3297⟩,⟨Z509,Z1553,(R Z2404 u15 15),Z3546⟩,⟨(R (R Z798 u14 14) u15 15),Z1785,(R (R Z2644 u116 116) u123 123),Z3914⟩,⟨(R u21 Z1081 21),Z2011,Z2900,Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1144 21),Z2053,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z403,Z1341,(R Z2271 u100 100),Z3326⟩,⟨(R Z560 u79 79),(R Z1603 u79 79),Z2467,Z3649⟩,⟨(R u84 Z922 84),(R (R (R u36 Z1844 36) u44 44) u164 164),(R u62 Z2773 62),(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),Z1197,(R u121 Z2096 121),(R (R Z3155 u117 117) u126 126)⟩,⟨Z455,(R u21 Z1452 21),(R u101 Z2317 101),Z3443⟩,⟨(R Z612 u92 92),(R Z1654 u92 92),Z2547,Z3752⟩,⟨(R u84 Z970 84),(R u101 Z1932 101),Z2824,Z4058⟩⟩,⟨⟨Z139,(R u84 Z1226 84),(R Z2166 u122 122),Z3240⟩,⟨(R u78 Z492 78),(R u62 Z1513 62),(R u78 Z2368 78),Z3498⟩,⟨(R u78 Z714 78),Z1755,Z2607,Z3825⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u37 Z1972 37),Z2862,Z4120⟩⟩,⟨⟨Z285,(R u121 Z1280 121),(R Z2217 u123 123),Z3307⟩,⟨Z520,Z1560,Z2411,Z3557⟩,⟨(R u78 Z816 78),Z1810,Z2649,Z3924⟩,⟨(R u85 Z1104 85),Z2020,Z2909,Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1159 85),(R Z2060 u100 100),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u1 Z408 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2276,Z3352⟩,⟨Z567,Z1608,Z2482,Z3666⟩,⟨Z926,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2795,(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),(R u84 Z1213 84),(R u121 Z2109 121),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z469,(R u85 Z1478 85),Z2330,Z3449⟩,⟨(R Z616 u92 92),(R Z1658 u92 92),(R (R Z2562 u58 58) u178 178),Z3757⟩,⟨Z981,(R u101 Z1936 101),Z2837,Z4068⟩⟩,⟨⟨(R u36 Z154 36),Z1235,Z2170,Z3257⟩,⟨(R u78 Z498 78),Z1527,Z2382,Z3506⟩,⟨(R u78 Z721 78),(R (R Z1761 u97 97) u100 100),(R (R Z2616 u59 59) u179 179),Z3895⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z2875,Z4125⟩⟩,⟨⟨(R u78 Z293 78),Z1305,(R Z2222 u123 123),(R Z3311 u126 126)⟩,⟨Z532,(R Z1574 u15 15),Z2420,Z3609⟩,⟨Z820,(R (R Z1815 u97 97) u100 100),(R u36 Z2655 36),Z3931⟩,⟨(R u85 Z1109 85),Z2025,(R u57 Z2924 57),Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1130 21),Z2031,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2256,Z3317⟩,⟨Z542,Z1584,Z2439,Z3632⟩,⟨Z900,(R u36 Z1830 36),Z2753,Z3939⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1170 85),(R u57 Z2070 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u65 Z434 65),Z1384,(R u37 Z2287 37),Z3420⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2487,Z3697⟩,⟨Z954,Z1905,Z2811,Z4046⟩⟩,⟨⟨(R u65 Z118 65),Z1218,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3227⟩,⟨(R Z480 u14 14),(R u85 Z1493 85),(R u62 Z2343 62),Z3473⟩,⟨(R u78 Z651 78),(R u36 Z1726 36),(R (R Z2589 u116 116) u122 122),Z3810⟩,⟨(R u84 Z1021 84),Z1958,Z2849,Z4075⟩⟩,⟨⟨(R u84 Z175 84),(R u57 Z1251 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3263 u123 123)⟩,⟨(R u78 Z503 78),(R u78 Z1540 78),Z2390,Z3524⟩,⟨Z795,(R u36 Z1774 36),Z2639,Z3908⟩,⟨(R u21 Z1077 21),(R u101 Z1998 101),Z2887,Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1141 21),Z2047,(R u121 Z2942 121)⟩,⟨Z400,(R (R Z1338 u92 92) u122 122),Z2265,Z3322⟩,⟨Z554,Z1597,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3642⟩,⟨(R (R Z906 u17 17) u20 20),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u62 Z2768 62),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z70 65),Z1191,(R u57 Z2083 57),(R u121 Z3143 121)⟩,⟨(R u65 Z447 65),(R (R Z1392 u92 92) u123 123),(R u101 Z2310 101),Z3427⟩,⟨Z598,Z1641,(R u121 Z2516 121),Z3745⟩,⟨(R u84 Z967 84),(R u37 Z1910 37),Z2815,Z4055⟩⟩,⟨⟨(R u65 Z128 65),Z1222,Z2154,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z488,(R u62 Z1504 62),(R u78 Z2359 78),Z3491⟩,⟨(R u78 Z707 78),Z1730,Z2594,Z3820⟩,⟨(R (R u84 Z1038 84) u116 116),(R u37 Z1969 37),(R Z2855 u117 117),Z4115⟩⟩,⟨⟨(R u84 Z184 84),(R u121 Z1271 121),Z2201,Z3298⟩,⟨Z512,Z1554,(R Z2406 u15 15),Z3547⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1791 u33 33),(R (R Z2645 u116 116) u123 123),Z3915⟩,⟨(R u21 Z1083 21),(R u36 Z2016 36),(R Z2906 u116 116),Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1154 u151 151),Z2057,Z3052⟩,⟨Z404,Z1352,(R Z2273 u100 100),Z3327⟩,⟨(R Z564 u79 79),(R Z1604 u79 79),Z2468,Z3661⟩,⟨(R u84 Z923 84),(R u37 Z1873 37),(R Z2776 u53 53),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),Z1202,(R u121 Z2100 121),(R u62 Z3166 62)⟩,⟨Z459,(R u21 Z1458 21),(R u101 Z2322 101),Z3445⟩,⟨Z613,(R Z1655 u92 92),Z2548,Z3753⟩,⟨(R u84 Z971 84),(R u101 Z1933 101),(R Z2829 u53 53),Z4061⟩⟩,⟨⟨Z141,(R u84 Z1227 84),(R Z2167 u122 122),Z3246⟩,⟨Z495,(R u62 Z1515 62),(R u78 Z2370 78),Z3500⟩,⟨(R u78 Z717 78),Z1756,Z2610,Z3854⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z2863,Z4121⟩⟩,⟨⟨(R u78 Z287 78),(R Z1282 u81 81),(R Z2219 u123 123),Z3308⟩,⟨Z521,Z1562,Z2413,Z3560⟩,⟨(R u78 Z817 78),Z1811,(R u36 Z2650 36),Z3925⟩,⟨(R u85 Z1106 85),(R u36 Z2022 36),(R Z2910 u116 116),Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1166 85),(R Z2062 u100 100),(R (R (R (R Z3102 u92 92) u116 116) u122 122) u123 123)⟩,⟨(R u1 Z414 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3412⟩,⟨Z570,Z1609,Z2483,Z3668⟩,⟨Z927,(R u101 Z1889 101),Z2798,Z4034⟩⟩,⟨⟨(R u1 Z104 1),(R u84 Z1214 84),(R Z2112 u97 97),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z473,(R u85 Z1481 85),(R u62 Z2332 62),Z3469⟩,⟨(R Z617 u92 92),Z1712,(R (R Z2563 u58 58) u178 178),Z3765⟩,⟨Z982,(R u101 Z1937 101),Z2838,Z4069⟩⟩,⟨⟨(R u36 Z156 36),(R u57 Z1239 57),Z2181,(R Z3258 u123 123)⟩,⟨Z499,(R u78 Z1529 78),Z2383,Z3517⟩,⟨(R u78 Z722 78),Z1765,(R (R Z2618 u59 59) u179 179),(R (R Z3897 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),(R u101 Z1988 101),(R (R Z2880 u64 64) u184 184),Z4126⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2250,(R Z3312 u126 126)⟩,⟨(R Z533 u15 15),(R Z1577 u15 15),Z2425,Z3610⟩,⟨Z821,(R u36 Z1819 36),Z2658,Z3932⟩,⟨(R u85 Z1111 85),Z2026,(R u57 Z2925 57),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1131 21),Z2035,(R u121 Z2939 121)⟩,⟨Z370,Z1331,Z2259,Z3318⟩,⟨Z546,Z1586,Z2444,Z3635⟩,⟨Z901,(R u36 Z1831 36),(R u62 Z2764 62),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1171 85),(R u57 Z2074 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z440 65),(R (R Z1389 u92 92) u123 123),(R u37 Z2290 37),Z3422⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,Z3701⟩,⟨Z956,(R u37 Z1906 37),Z2812,Z4049⟩⟩,⟨⟨(R u65 Z125 65),(R u84 Z1219 84),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3231⟩,⟨(R Z481 u14 14),Z1496,(R u62 Z2346 62),Z3475⟩,⟨(R u78 Z654 78),(R u36 Z1727 36),(R (R Z2591 u116 116) u122 122),Z3813⟩,⟨(R u84 Z1027 84),(R u37 Z1959 37),Z2850,Z4076⟩⟩,⟨⟨Z178,(R Z1256 u17 17),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3295⟩,⟨(R u78 Z504 78),(R u78 Z1543 78),Z2394,Z3525⟩,⟨Z796,(R u36 Z1775 36),(R (R Z2641 u116 116) u123 123),Z3910⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),Z2889,Z4134⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1142 21),Z2051,(R u121 Z2943 121)⟩,⟨Z401,(R Z1339 u122 122),Z2268,Z3323⟩,⟨Z558,(R Z1600 u79 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩,⟨(R u84 Z920 84),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u62 Z2770 62),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z71 65),Z1192,(R Z2086 u33 33),(R u121 Z3144 121)⟩,⟨(R u65 Z449 65),(R Z1393 u123 123),(R u101 Z2311 101),Z3428⟩,⟨Z600,Z1642,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3747⟩,⟨(R u84 Z968 84),(R u37 Z1911 37),Z2816,Z4056⟩⟩,⟨⟨(R u65 Z129 65),Z1223,Z2158,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z489,(R u62 Z1507 62),(R u78 Z2362 78),Z3495⟩,⟨(R u78 Z711 78),Z1732,Z2600,Z3821⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u37 Z1970 37),(R Z2856 u117 117),Z4116⟩⟩,⟨⟨(R Z189 u100 100),(R u121 Z1274 121),Z2205,Z3299⟩,⟨Z515,Z1557,(R Z2408 u15 15),Z3550⟩,⟨(R u78 Z814 78),Z1808,(R Z2646 u123 123),Z3917⟩,⟨(R u21 Z1085 21),(R u36 Z2017 36),(R Z2907 u116 116),Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1156 85),(R Z2058 u100 100),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨Z405,Z1353,(R Z2274 u100 100),Z3328⟩,⟨Z565,(R Z1605 u79 79),Z2478,Z3663⟩,⟨(R u84 Z924 84),(R u37 Z1875 37),Z2791,(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1203 u20 20),(R u121 Z2102 121),(R u62 Z3168 62)⟩,⟨Z462,(R Z1470 u157 157),Z2325,Z3446⟩,⟨(R Z614 u92 92),Z1656,Z2551,Z3755⟩,⟨(R u84 Z972 84),(R u101 Z1934 101),(R Z2830 u53 53),Z4062⟩⟩,⟨⟨(R u36 Z148 36),Z1228,(R Z2168 u122 122),Z3252⟩,⟨(R u78 Z496 78),(R u62 Z1518 62),(R u78 Z2373 78),Z3501⟩,⟨(R u78 Z718 78),Z1758,Z2613,Z3866⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),Z2871,Z4123⟩⟩,⟨⟨(R u78 Z288 78),Z1288,(R Z2220 u123 123),Z3309⟩,⟨Z522,Z1566,Z2414,Z3598⟩,⟨(R u78 Z818 78),(R (R Z1813 u97 97) u100 100),Z2652,Z3929⟩,⟨(R u85 Z1107 85),(R u36 Z2023 36),(R Z2911 u116 116),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1167 85),(R Z2063 u100 100),(R (R (R Z3104 u92 92) u116 116) u122 122)⟩,⟨(R u1 Z417 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3415⟩,⟨Z576,Z1614,Z2484,Z3670⟩,⟨Z929,(R u101 Z1891 101),(R (R Z2803 u117 117) u126 126),Z4035⟩⟩,⟨⟨(R u65 Z115 65),(R u84 Z1215 84),Z2117,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z474,(R u85 Z1482 85),(R u62 Z2335 62),Z3470⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u36 Z1723 36),(R (R Z2565 u58 58) u178 178),Z3769⟩,⟨(R Z988 u81 81),(R u101 Z1938 101),Z2839,Z4070⟩⟩,⟨⟨(R u36 Z159 36),(R u57 Z1242 57),Z2183,(R Z3259 u123 123)⟩,⟨Z500,(R u78 Z1532 78),Z2385,Z3519⟩,⟨(R u78 Z723 78),(R u36 Z1770 36),(R (R Z2619 u59 59) u179 179),Z3902⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R (R Z2881 u64 64) u184 184),Z4129⟩⟩,⟨⟨Z332,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,(R Z3313 u126 126)⟩,⟨(R Z534 u15 15),(R Z1579 u15 15),(R Z2432 u79 79),Z3611⟩,⟨Z822,(R u36 Z1821 36),(R u36 Z2659 36),Z3933⟩,⟨(R u85 Z1112 85),(R u36 Z2028 36),(R u57 Z2926 57),Z4166⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
