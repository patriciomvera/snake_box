import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2720998 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653278580836) (lf 57349) (lf 57349)) (lf 3691405331) (lf 15101272279) (lf 139104127525053)) (node (lf 7674638256168252850316) (lf 139100905971885) (lf 12913288357382577635406) (lf 3293455)) (node (lf 53330676293649) (lf 1468229558850871302) (lf 1108016365720617126) (lf 3260753)) (node (lf 4094042157) (lf 13893165199) (lf 141303419363505) (lf 1490998))) (node (node (lf 13221798021) (lf 103366241173668) (lf 9150593986187843240088) (lf 9445881521099734106334)) (node (lf 5704687641) (lf 106115691372719) (lf 53332622934048) (lf 3260709)) (node (lf 1315079681447600132) (lf 14564237449) (lf 13429788193594314162220) (lf 3162467)) (node (lf 8707709976289488437388) (lf 15101206733) (lf 2023651) (lf 126455917625396))) (node (node (lf 11208417415) (lf 4094124083) (lf 68725987057749) (lf 141304224751857)) (node (lf 118207768879251) (lf 35738289045536) (lf 59930162520133) (lf 3260721)) (node (lf 56628540137479) (lf 1679437) (lf 62129856897071) (lf 3309935)) (node (lf 16040452263) (lf 14430150867) (lf 17114783927) (lf 123158187999296))) (node (node (lf 10268844169) (lf 68723570810925) (lf 15101305037) (lf 3162371)) (node (lf 118757524684936) (lf 46734412128261) (lf 1892455) (lf 3178821)) (node (lf 96768164659336) (lf 8707854109071898083468) (lf 140203773452463) (lf 138548129792016)) (node (lf 16174686383) (lf 52232641470535) (lf 8255135803) (lf 125358687682646)))) (node (node (node (node (lf 1204357) (lf 139653412798566) (lf 1204357) (lf 1204357)) (lf 12148170899) (lf 14564384921) (lf 1139548160517701820)) (node (lf 188435) (lf 35738356244535) (lf 140202833862871) (lf 3293461)) (node (lf 10805780625) (lf 15503909063) (lf 66528037642343) (lf 3227987)) (node (lf 7315234853) (lf 62128917192783) (lf 1085498367919390896) (lf 1835104))) (node (node (lf 2617319431) (lf 34088551858214) (lf 8255152219) (lf 9445881518900173848766)) (node (lf 1243039680132431876) (lf 140200551833775) (lf 9445746397716005191888) (lf 3227943)) (node (lf 11611185285) (lf 114362498449544) (lf 132507057823917) (lf 3342691)) (node (lf 7449485359) (lf 16175079633) (lf 2056403) (lf 105565330604086))) (node (node (lf 1122313) (lf 4501284810151336230938) (lf 12839492374438441861196) (lf 141304224686273)) (node (lf 118209782145171) (lf 141300197744829) (lf 59930162274341) (lf 3309875)) (node (lf 11745419399) (lf 6241755205) (lf 69826438291503) (lf 3219847)) (node (lf 1450033) (lf 14430134419) (lf 2039929) (lf 136352327729216))) (node (node (lf 1207006482650996740) (lf 12953559227) (lf 16980353237) (lf 3252619)) (node (lf 155037179535378) (lf 14295867589) (lf 56631493189671) (lf 3227975)) (node (lf 11812520072) (lf 7449747535) (lf 1144046262788145326) (lf 100065759117336)) (node (lf 11879686289) (lf 51682885648406) (lf 16980598971) (lf 138552827412566)))) (node (node (node (node (lf 73733) (lf 139654620758136) (lf 73733) (lf 73733)) (lf 1482805) (lf 123709622493337) (lf 69827243663423)) (node (lf 10403111059) (lf 69823350956079) (lf 1008928926708973774) (lf 3293463)) (node (lf 15100813457) (lf 127007486173319) (lf 68727060930661) (lf 3293533)) (node (lf 11879686309) (lf 62128917192721) (lf 1007715) (lf 2031736))) (node (node (lf 2617434119) (lf 105015642742935) (lf 14967087323) (lf 141304359002337)) (node (lf 30238247673863) (lf 1144019321196298414) (lf 9445746397715736690848) (lf 3162411)) (node (lf 15369281669) (lf 647245) (lf 139104127590605) (lf 3178861)) (node (lf 4228243471) (lf 8855446076609906966672) (lf 1728691) (lf 125356540198966))) (node (node (lf 1188963496369373188) (lf 9224227824150620029082) (lf 15101305051) (lf 141303956119745)) (node (lf 963870385950048390) (lf 869299194305052832) (lf 486445941139210276) (lf 3309885)) (node (lf 15503515783) (lf 6241755149) (lf 13503584176538181550126) (lf 1179664)) (node (lf 35737416605713) (lf 50583239802948) (lf 16712122584) (lf 123159530176596))) (node (node (lf 13758505101) (lf 16980091067) (lf 69825498701915) (lf 3326211)) (node (lf 14832607393) (lf 15369543813) (lf 468430992672604198) (lf 3195211)) (node (lf 483375) (lf 7449862223) (lf 62129856946225) (lf 123155503644696)) (node (lf 16174817457) (lf 8191327264458147414166) (lf 68727732019293) (lf 131956428636256)))) (node (node (node (lf 565253) (lf 32988906012708) (lf 16711950553) (lf 69827176546366)) (node (lf 5704458259) (lf 11732696719620923932718) (lf 53332690051105) (lf 3244321)) (node (lf 123708011454617) (lf 13356277897) (lf 68727060930605) (lf 3277151)) (node (lf 11611185293) (lf 15101206735) (lf 811059) (lf 105565196386356))) (node (node (lf 11208302727) (lf 1107986125593821334) (lf 53332555817045) (lf 141304358969537)) (node (lf 47832446984199) (lf 35738356162593) (lf 194620404039779) (lf 3309867)) (node (lf 1026919682631049348) (lf 1695949) (lf 1135037413527748780) (lf 3211631)) (node (lf 12819243183) (lf 5704933395) (lf 16712130775) (lf 138550679928886))) (node (node (lf 9731907717) (lf 68723570860085) (lf 123709890928845) (lf 9482770506747171569856)) (node (lf 119307280507017) (lf 1153027620231053472) (lf 129757741858980) (lf 3277119)) (node (lf 1035927981531652230) (lf 14832738501) (lf 140203907735759) (lf 125353990062096)) (node (lf 11216124835161333678124) (lf 118761551708356) (lf 8389615707) (lf 136353669906516))) (node (node (lf 1771031555610981269512) (lf 12953559213) (lf 69825364451415) (lf 3227913)) (node (lf 1318945) (lf 1630279) (lf 1108016365720846534) (lf 3342667)) (node (lf 1532079) (lf 14966989007) (lf 508967238281003056) (lf 136349643374616)) (node (lf 3691421747) (lf 9076798001593970114710) (lf 68727664771132) (lf 126459138850916))))) (node (node (node (node (node (lf 155655) (lf 131956831289446) (lf 155655) (lf 155655)) (lf 11289668611578937106450) (lf 136904298930391) (lf 1153060609606910172)) (node (lf 7674638256168252850312) (lf 16980091061) (lf 123710025195735) (lf 3178773)) (node (lf 1297071879269580816) (lf 14430101703) (lf 9076870067985174806694) (lf 3293521)) (node (lf 7315267629) (lf 16040845519) (lf 141303419347121) (lf 1572928))) (node (node (lf 882795696314450053) (lf 12617949348) (lf 1794139) (lf 9445881521099734106302)) (node (lf 5704687621) (lf 140200686117047) (lf 53332622835744) (lf 3309861)) (node (lf 1315106069726666756) (lf 14564335753) (lf 13429788191944442740780) (lf 3195235)) (node (lf 1433647) (lf 16174948557) (lf 2023635) (lf 131953475846196))) (node (node (lf 13355901063) (lf 8254890043) (lf 68725987057741) (lf 141304224751841)) (node (lf 100615582834823) (lf 35738154827808) (lf 59930162520101) (lf 3309873)) (node (lf 1324087980348203014) (lf 5436448837) (lf 69826572574799) (lf 3342703)) (node (lf 12819226767) (lf 14698586323) (lf 16577781975) (lf 125357211287616))) (node (node (lf 10268844169) (lf 11658630518499585720364) (lf 16980386013) (lf 3187075)) (node (lf 972865490711134344) (lf 55531042021381) (lf 61029942616135) (lf 3227973)) (node (lf 11812520100) (lf 1695823) (lf 131407143362735) (lf 139647641436176)) (node (lf 132504104607919) (lf 47834326425623) (lf 13946306041455445753914) (lf 126458199326806)))) (node (node (node (node (lf 1204359) (lf 138554572243056) (lf 1204359) (lf 1204359)) (lf 12550856883) (lf 136903762043033) (lf 1153060608667254972)) (node (lf 417811) (lf 69823350956091) (lf 140202833862863) (lf 3211543)) (node (lf 12953329817) (lf 14430036103) (lf 66528037642341) (lf 3277139)) (node (lf 4094009357) (lf 53331750412305) (lf 9445818464107209818288) (lf 1867876))) (node (node (lf 4764803079) (lf 34088551858198) (lf 6376087635) (lf 9408965512754617893054)) (node (lf 1237015) (lf 864796144299327662) (lf 8302034753247350751392) (lf 3260711)) (node (lf 15369347237) (lf 118760544960648) (lf 139104396091597) (lf 3211625)) (node (lf 4228243495) (lf 15101206673) (lf 2056371) (lf 116560447045686))) (node (node (lf 13745036271623) (lf 12819341499) (lf 12839492372788973043788) (lf 141304224555201)) (node (lf 118209782145159) (lf 141300197744817) (lf 486445941139456068) (lf 3178813)) (node (lf 15503581351) (lf 7315497029) (lf 69826438094895) (lf 3309947)) (node (lf 35737416622097) (lf 14698569875) (lf 140754200477912) (lf 138551351017536))) (node (node (lf 1207006484530044932) (lf 139101174472891) (lf 16980353229) (lf 3260675)) (node (lf 12550627475) (lf 15369609413) (lf 61029808136231) (lf 3293511)) (node (lf 11812503688) (lf 6375989319) (lf 1144045712428351662) (lf 105563317338136)) (node (lf 16174686381) (lf 47834259308566) (lf 17114816731) (lf 139652339056726)))) (node (node (node (node (lf 4630585349) (lf 139654889193596) (lf 4630585349) (lf 4630585349)) (lf 33538661834789) (lf 16711885013) (lf 69827243532351)) (node (lf 14161207443) (lf 69823216705591) (lf 1144036915530088654) (lf 3244315)) (node (lf 15101075617) (lf 127008023044231) (lf 62129722662989) (lf 3342685)) (node (lf 12685025453) (lf 12396716473473078771788) (lf 1007699) (lf 2064508))) (node (node (lf 4764917767) (lf 855784546461073558) (lf 14967070931) (lf 141304359002305)) (node (lf 47830433718279) (lf 1581121) (lf 9445746396616225063072) (lf 3195179)) (node (lf 99517413499013) (lf 745549) (lf 139104127590573) (lf 3244397)) (node (lf 7449600047) (lf 1728595) (lf 1126035161941164210) (lf 126456051843126))) (node (node (lf 10268778631) (lf 1548349) (lf 139103053766869) (lf 141303419248833)) (node (lf 1253401) (lf 1153027620231151792) (lf 130307497681061) (lf 3326269)) (node (lf 127005875364007) (lf 14027432133) (lf 140203907735783) (lf 98965710602256)) (node (lf 62126769446957) (lf 121510599237843) (lf 17181909208) (lf 125358553464916))) (node (node (lf 1216014783430647814) (lf 106115557138605) (lf 53332690001999) (lf 3350935)) (node (lf 103364831690892) (lf 125908377247941) (lf 495453140528185382) (lf 3244363)) (node (lf 163831125229612) (lf 7449731087) (lf 62129856716849) (lf 125354526933016)) (node (lf 16174686353) (lf 9076798002144061571222) (lf 68727732019261) (lf 136354475212896)))) (node (node (node (lf 4630814725) (lf 103366241173668) (lf 15101272217) (lf 69827176415294)) (node (lf 5704687635) (lf 11732696719070832541742) (lf 53332689952801) (lf 3326241)) (node (lf 1351717) (lf 14027382921) (lf 68726792429645) (lf 3293535)) (node (lf 15906218149) (lf 16174948559) (lf 679987) (lf 117659824472116))) (node (node (lf 13355786375) (lf 1107989974220062870) (lf 68725987057755) (lf 141304358904033)) (node (lf 10256632912558071889926) (lf 35738221944865) (lf 15504023779) (lf 3326251)) (node (lf 1368103) (lf 1794253) (lf 1957999) (lf 3244399)) (node (lf 16040468655) (lf 6107619411) (lf 16712130743) (lf 139650191573046))) (node (node (lf 10268778629) (lf 35738221977645) (lf 139103322218709) (lf 9482770506746634698944)) (node (lf 87971199107208) (lf 1153027620096835744) (lf 125909249589412) (lf 3309887)) (node (lf 11879637157) (lf 15906480325) (lf 140203907735727) (lf 126453501706256)) (node (lf 11216124826914795126800) (lf 120960574963908) (lf 8389615675) (lf 138552693194836))) (node (node (lf 2951695233922430500872) (lf 139101174472877) (lf 69825364418639) (lf 3326217)) (node (lf 35736342700049) (lf 56630687948871) (lf 1108016365720846502) (lf 3178833)) (node (lf 12483674284) (lf 16040730831) (lf 508967238012370992) (lf 138548666662936)) (node (lf 3959857203) (lf 123709622509781) (lf 563017030879117372) (lf 131956697071716))))) (node (node (node (node (node (lf 141838207991812) (lf 136354877866086) (lf 141838207991812) (lf 141838207991812)) (lf 12282405043) (lf 123709622509721) (lf 1153060609606910140)) (node (lf 7674638256168252833928) (lf 16980091053) (lf 140202833862875) (lf 3227925)) (node (lf 1297089471455625232) (lf 15503843527) (lf 62129454243941) (lf 3342673)) (node (lf 4094009381) (lf 16040714383) (lf 1153054011731837136) (lf 1736788))) (node (node (lf 1105927) (lf 1499191) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 1243022086067339268) (lf 140200686117039) (lf 53332488618016) (lf 3326245)) (node (lf 1315106070263537668) (lf 118761216065732) (lf 139104396091621) (lf 3228003)) (node (lf 3288719399) (lf 14027432081) (lf 2023603) (lf 138550545711156))) (node (node (lf 13356032135) (lf 4228341811) (lf 68725718556749) (lf 141304224751809)) (node (lf 118207768879239) (lf 106115691421873) (lf 55531981545509) (lf 3195187)) (node (lf 1324114368627269638) (lf 6241787981) (lf 69826572574767) (lf 3252619)) (node (lf 16040583343) (lf 14295916691) (lf 16577781943) (lf 126456722931776))) (node (node (lf 1187977) (lf 11658900734477227950124) (lf 139103053717709) (lf 3195139)) (node (lf 118757994471560) (lf 1459212463857246212) (lf 57731273252903) (lf 3293509)) (node (lf 96768164659336) (lf 5436465223) (lf 1144046262788341966) (lf 1245208)) (node (lf 132503030849681) (lf 52232641372183) (lf 17114833147) (lf 131955757547606)))) (node (node (node (node (lf 9798992004) (lf 139654083887216) (lf 9798992004) (lf 9798992004)) (lf 12282388627) (lf 15101272277) (lf 2089087)) (node (lf 679955) (lf 35738356211759) (lf 140202699612375) (lf 3227927)) (node (lf 15100813465) (lf 15503777927) (lf 1621357445551800420) (lf 3178845)) (node (lf 7315365933) (lf 62128917192781) (lf 1153054011731607728) (lf 1884262))) (node (node (lf 2617368583) (lf 30239925518358) (lf 8255168603) (lf 141304359002361)) (node (lf 30238247673875) (lf 9371810785588751548590) (lf 9445746397716005191840) (lf 3309863)) (node (lf 12148056197) (lf 118761216065672) (lf 139104396091565) (lf 3228009)) (node (lf 3154436111) (lf 16174948497) (lf 1859795) (lf 117659958689846))) (node (node (lf 13745036271621) (lf 16845873339) (lf 123709890978005) (lf 141303956250849)) (node (lf 819738705199775878) (lf 141300197744801) (lf 486445941139456036) (lf 3244349)) (node (lf 12282290311) (lf 5167947789) (lf 13503521126143398363182) (lf 3342715)) (node (lf 62126769446959) (lf 1744981) (lf 17181909238) (lf 139650862661696))) (node (node (lf 9731940485) (lf 12685107381) (lf 1826911) (lf 3293443)) (node (lf 14698111123) (lf 15369674949) (lf 495453140528414790) (lf 3342663)) (node (lf 385069) (lf 7449731143) (lf 1974385) (lf 116558433779736)) (node (lf 132504104607917) (lf 51682885550102) (lf 17114816699) (lf 125359358771296)))) (node (node (node (lf 4630618117) (lf 3557187621) (lf 14564368537) (lf 69826438225983)) (node (lf 945853788618670227) (lf 69823216672815) (lf 1843297) (lf 3293467)) (node (lf 106113677861009) (lf 1035945575865442438) (lf 62129722662957) (lf 3211615)) (node (lf 15906250925) (lf 12396644407632502292496) (lf 1007667) (lf 2080894))) (node (node (lf 4765048839) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 141304358969585)) (node (lf 47832447000599) (lf 35738356260913) (lf 1859683) (lf 3244331)) (node (lf 125906229502117) (lf 745551) (lf 1080994217999302828) (lf 3309933)) (node (lf 4058562945784431820814) (lf 5839167571) (lf 17114800375) (lf 131953610063926))) (node (node (lf 10268778631) (lf 35738222026805) (lf 14832853205) (lf 9482770506747171700960)) (node (lf 2214797335) (lf 1153027620231151776) (lf 130307497435301) (lf 3211583)) (node (lf 127005338427527) (lf 14832771277) (lf 132507192058063) (lf 100065222246416)) (node (lf 62126769446929) (lf 990910679573217476) (lf 2056315) (lf 126458065109076))) (node (node (lf 96216999387271) (lf 12953559221) (lf 69825498701911) (lf 3178761)) (node (lf 120958896832666) (lf 125908377182341) (lf 495452590436827174) (lf 3260747)) (node (lf 1433773) (lf 4058707078566841466894) (lf 62129454063665) (lf 126454038577176)) (node (lf 8855301943827497320592) (lf 9076770979996205891734) (lf 68727664902236) (lf 138553498501216)))) (node (node (node (lf 11074084997) (lf 12617949362) (lf 136904298930329) (lf 69826371108926)) (node (lf 3556974597) (lf 106115691405495) (lf 53332555735073) (lf 3178789)) (node (lf 55528894341157) (lf 14564253833) (lf 68726792429613) (lf 3318163)) (node (lf 15906349229) (lf 14027448465) (lf 67076786634802) (lf 123157382692916))) (node (node (lf 10134610055) (lf 9076653868811560468630) (lf 68725718605909) (lf 141304358904001)) (node (lf 10256777027746147745798) (lf 35738289143856) (lf 15436906723) (lf 3178801)) (node (lf 30239724199943) (lf 1794255) (lf 69826572574823) (lf 3260783)) (node (lf 12819226791) (lf 5839151123) (lf 17114783975) (lf 116561118134336))) (node (node (lf 10268778629) (lf 68723839311925) (lf 15101305045) (lf 9482770504547611443392)) (node (lf 972865490711134344) (lf 1613893) (lf 1062975421309026468) (lf 3326271)) (node (lf 11208532105) (lf 15906611405) (lf 132507191861423) (lf 131951059927056)) (node (lf 12953460911) (lf 120960776315076) (lf 8523833435) (lf 139652204838996))) (node (node (lf 114910844690577) (lf 16980123837) (lf 12913153249393756520526) (lf 3244301)) (node (lf 53328528744465) (lf 56630687883271) (lf 1071983720075411622) (lf 3211601)) (node (lf 1417261) (lf 14966972615) (lf 508966138500743216) (lf 139648178307096)) (node (lf 3557187603) (lf 14564384981) (lf 68726725247036) (lf 136354743648356))))) (node (node (node (node (node (lf 1106053) (lf 138553901154406) (lf 1106053) (lf 1106053)) (lf 12550840499) (lf 16711885015) (lf 1153060609606779068)) (node (lf 1204243) (lf 1564735) (lf 123710025162959) (lf 3277077)) (node (lf 1297089473536073744) (lf 13893165191) (lf 66527500755045) (lf 3162451)) (node (lf 3020201997) (lf 1712209) (lf 1153054011731837104) (lf 1753174))) (node (node (lf 1543577607) (lf 34638307680295) (lf 6241869907) (lf 9445881521099197104318)) (node (lf 1243039678253383684) (lf 140200551866551) (lf 123709890896033) (lf 3211559)) (node (lf 12148121765) (lf 972891882010476680) (lf 132507057823949) (lf 3309923)) (node (lf 4228259887) (lf 132506252353741) (lf 2056419) (lf 139650057355316))) (node (node (lf 7305658333200028598407) (lf 8254906427) (lf 12839366271999406669900) (lf 141304224686305)) (node (lf 118209782161559) (lf 106115691421857) (lf 59930430971973) (lf 3227955)) (node (lf 12282355879) (lf 7315529805) (lf 69826438291535) (lf 3187075)) (node (lf 16040452239) (lf 14698602707) (lf 16577650871) (lf 131954281152576))) (node (node (lf 1253513) (lf 106115557187765) (lf 14832804045) (lf 3227907)) (node (lf 155035032051730) (lf 1459221259950268420) (lf 61029808365639) (lf 3342661)) (node (lf 11141415048) (lf 6376005711) (lf 1080995317645164718) (lf 98966247473176)) (node (lf 12953460909) (lf 51682885648454) (lf 16980599003) (lf 136353804124246)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 12550824083) (lf 136904298930389) (lf 69827243663455)) (node (lf 1812127763) (lf 69823350956087) (lf 140202699579599) (lf 3277079)) (node (lf 12953329809) (lf 127008023109831) (lf 1941613) (lf 3277149)) (node (lf 3984766962290204639244) (lf 53331750395921) (lf 1153054011597390000) (lf 1966192))) (node (node (lf 4764852231) (lf 34088551759894) (lf 4501428942933745877018) (lf 141304359002353)) (node (lf 47830433718291) (lf 1144019871287689390) (lf 9445746397716005126304) (lf 3326247)) (node (lf 15369412773) (lf 118761216049288) (lf 132507057627309) (lf 3342697)) (node (lf 7449468967) (lf 132506252353681) (lf 1859763) (lf 123157516910646))) (node (node (lf 1188959098322862084) (lf 12819325083) (lf 139103322218715) (lf 141303956250817)) (node (lf 963853893275631750) (lf 141300197728433) (lf 468429893160960036) (lf 3277117)) (node (lf 15503646887) (lf 7315628109) (lf 13503584177088541343790) (lf 83572547584016)) (node (lf 62125695688721) (lf 6241820741) (lf 140754200477912) (lf 117661971955796))) (node (node (lf 11611021453) (lf 139100906021045) (lf 53332690034775) (lf 3318163)) (node (lf 12684894363) (lf 14295801989) (lf 495453140528414758) (lf 3162443)) (node (lf 483373) (lf 5302181903) (lf 62129856946257) (lf 117657945423896)) (node (lf 12953460881) (lf 9076798002144061571270) (lf 2072701) (lf 126458870415456)))) (node (node (node (lf 303109) (lf 4094074917) (lf 136903762026649) (lf 69827176546398)) (node (lf 3556974611) (lf 11732417495893935570990) (lf 53332690051153) (lf 3326235)) (node (lf 123705863905425) (lf 14564253893) (lf 68727060930637) (lf 3244383)) (node (lf 12684992677) (lf 12396716465226540220432) (lf 811091) (lf 100067638165556))) (node (node (lf 10134560903) (lf 1107989974220161174) (lf 1810525) (lf 141304358969569)) (node (lf 47832446984211) (lf 35738356260897) (lf 6913040483) (lf 3260715)) (node (lf 125906229436549) (lf 181425459019852) (lf 1135039063399170220) (lf 3342701)) (node (lf 11879702695) (lf 6107603027) (lf 16712130791) (lf 136351656640566))) (node (node (lf 1122439) (lf 68723839311931) (lf 16980353243) (lf 9482770506747171700928)) (node (lf 17593863946248) (lf 9445602264933595480224) (lf 129757741859012) (lf 3244351)) (node (lf 127005875298439) (lf 15906513101) (lf 132507192058031) (lf 117657408552976)) (node (lf 11215908654132681342992) (lf 120960776315090) (lf 8523849851) (lf 131955623329876))) (node (node (lf 44533509398537) (lf 139101174472885) (lf 69825498701903) (lf 3211529)) (node (lf 120958896832652) (lf 1026937276964839556) (lf 127008828350631) (lf 3293515)) (node (lf 1532077) (lf 14027448519) (lf 508967238281003088) (lf 131951596797976)) (node (lf 1466419) (lf 9076798002144061472918) (lf 68727664902204) (lf 139653010145376)))) (node (node (node (lf 13221568645) (lf 12148162724) (lf 16711884953) (lf 141304358887615)) (node (lf 5704458245) (lf 140200686117051) (lf 53332622934096) (lf 3227941)) (node (lf 55528894275589) (lf 14027366537) (lf 13429734148748914294828) (lf 3342687)) (node (lf 15906218125) (lf 132506252353743) (lf 2056439) (lf 125356405981236))) (node (node (lf 13355835527) (lf 4228358203) (lf 53332555767885) (lf 141304358772929)) (node (lf 100615582834835) (lf 35738289143840) (lf 1876069) (lf 3211569)) (node (lf 56628540203047) (lf 14631420108) (lf 62129856897103) (lf 3285391)) (node (lf 11745419407) (lf 12470404365078758055954) (lf 17114783959) (lf 117660629778496))) (node (node (lf 1122437) (lf 68723839311917) (lf 139103322218701) (lf 9482761497348356702400)) (node (lf 118757994471574) (lf 55531042086981) (lf 129757741613220) (lf 3350935)) (node (lf 11879620745) (lf 15906480269) (lf 140203773452495) (lf 136349106503696)) (node (lf 11879702673) (lf 1761367) (lf 8523833403) (lf 123159664394326))) (node (node (lf 6493974569610265067656) (lf 12685058221) (lf 12913288357932669026382) (lf 3260685)) (node (lf 53330676293657) (lf 1468220762757849094) (lf 1108012517094375590) (lf 3244369)) (node (lf 3288703013) (lf 16040714439) (lf 132507192107185) (lf 1474612)) (node (lf 3959873587) (lf 119311441764505) (lf 141304224653501) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x205617d847307cd 0x205e3d985090f69 0x8ce11985a50475 0x4ce099827f0445) (w 0x88a11dc205046d 0x175c30d4819825a 0x20761da83e89037 0x207e2fa859307a1)) (q (w 0xa7e14f82a502f5 0xfba410c5930c35 0x48a411c5bf091e 0x198433188258d3a) (w 0x16bc27d4827800a 0x1862415c5a51053 0x16a4310482d8a7a 0x1654115482f8b46))) (q (q (w 0x20ce2cd83e89063 0x20d630185a907ad 0x180a41bc1f90455 0x83415648398bca) (w 0x16fc1f942ad841e 0xfc42d183f69077 0xfde243830307e3 0x1e7a355c73f0d55)) (q (w 0x20f63d187a50a4a 0x20fe32286430f81 0x20fc3fa86510f95 0x210e25b84ec9083) (w 0x21163e484130f79 0x211e20f84150fb1 0x211c3bc84130ed9 0x107c20d87f2908f)))) (q (q (q (w 0x1de420c87709093 0x18cc30348499092 0x18b43e5484b8bca 0x19143e6484d8c72) (w 0x1bc2426c84d1026 0x4643c4484f8e92 0x214e2f2860690a3 0x181a42ac2771095)) (q (w 0x215e31885e50502 0x11a42cc62d0b95 0x165c1f340478616 0x217620a87bc90b7) (w 0xfd242fc30909fd 0x175c30b48618612 0x21962c9861690c7 0xba41ea486787ce))) (q (q (w 0x21ae20d87f690d3 0x1862436c41b0f11 0x1794302486f8bae 0x21ce18583f090e3) (w 0x175c43ac28f0c35 0x21e6318885290ef 0x1e0a43dc5070fd9 0x21fe071887d8216)) (q (w 0x5ea440c12702f5 0x6b4114488383ce 0xba41ee41ad8362 0x22160f882da8363) (w 0xb02443c3a90965 0x143c3044889850e 0x1742446c4371117 0x1494305488f8b76))))) (q (q (q (q (w 0x19be33786909123 0x1bda348c12f0435 0x5cc19b86b90e3a 0x22562ad817a9127) (w 0x8e244bc5b90b9d 0x82410e4899829a 0xdbc1b988669137 0xdce0f882d286df)) (q (w 0x88a433c30b0019 0xa1c11b489d824e 0x228613b8606913f 0x1aee0b986730d75) (w 0x8da451c3c107ad 0xa7c16948a58b82 0x181a453c277024e 0x17a40bd48a98506))) (q (q (w 0x1a363a2868c9157 0xf5a456c53d0c39 0x119c19f48af88d2 0x872459c4551163) (w 0xd4c19648b5840a 0x6440bd48b78656 0x22ee295860a9173 0x119c1ee48bd88d6)) (q (w 0x142c3b948bf85d2 0x83400648c18eee 0x53c2e285009187 0x231e141821c918b) (w 0xf6a464c2a702f5 0xbb4465c2210b62 0x18b42e648cd825e 0x11043bd48cf8b6a)))) (q (q (q (w 0x1f7c08c87be91a3 0x23560f8816a91a7 0x21ca46bc10d0f11 0x192416d48738906) (w 0x177430d48d983e2 0x168c2d8823891b7 0x237e2f3843491bb 0x8e2470c45f0951)) (q (w 0x115c19f48e38b82 0x1ae635c817291cb 0x5a2473c5b50b9d 0x118c45448e982a2) (w 0x23b61bf856a91d7 0x171418688c30471 0xd6419f48c3829e 0x12c4259837d0862))) (q (q (w 0xf2c076843491df 0x23c629d861c886b 0x5aa479c1eb02d5 0xb6247ac1e7024e) (w 0x7ac2c748f783e2 0x20841f448f98a5a 0x314060800c91f7 0x23fe08580e491fb)) (q (w 0x231a480c5c70471 0x2fc00648c7840a 0x11d425149038186 0x241e0f88168920b) (w 0xb6a484c9030f75 0x17e2485c10b04fa 0xa3c114490d8bae 0x24461ad8536921f)))))) (q (q (q (q (q (w 0x1742489c2ed09b5 0x213c39c49158826 0x24662a68917866e 0x243c48dc59510e9) (w 0x16dc2e8491d88ea 0x24862f28620923f 0x14da491c7450ccd 0x249626b84db0336)) (q (w 0x249e0ca819b02d5 0xa040bd49298a6e 0x24b621b83da9257 0x1bca495c26f1255) (w 0x248e19b80051246 0x862497c881043d 0x1d14379493183f2 0x24d62c884cc9267))) (q (q (w 0xf9a49bc205043d 0x14c426b493988ea 0x24f614782c09277 0x5ea49fc1f90451) (w 0x23924a0c271050a 0x4bc26c48e588d6 0x19c633986709287 0x2442339c2090129)) (q (w 0x5ac26d81950b06 0x132a488c12f09b2 0x16ca4a2c3d10b2e 0x226c00649478416) (w 0x82c0bd49499032 0x25361da83e69297 0x24fa4a7c5d70be9 0x179c2d94951851e)))) (q (q (q (w 0x25562db85cc92a7 0x12824abc29d05a9 0x14443da495981fe 0x14bc19f495b8f62) (w 0x14be2c6858706ee 0x25762c681950b09 0x5ea4afc5850a72 0x2d41f649618bda)) (q (w 0x17da4b2c47512c7 0x258c3d449678a32 0x25a61c384a492c7 0x25ae26c850f0be9) (w 0x175c220825d0bf1 0x1ad635a817292db 0x25be00286670cd2 0x199e33486670009))) (q (q (w 0x3f4334c3910949 0x6f40db82d292e3 0x16341ab853892e7 0x1aec3a149758b0e) (w 0x25e61a585f492ef 0x8da4bdc14f0f2d 0x86a4bec1531296 0x52c0bd497f840a)) (q (w 0x260e14386189303 0xb424c2c5110be9 0x83c2d9498783de 0x262e143862a9313) (w 0x1e0a4c6c5910995 0x1bcc19b498f8c9e 0x2646133817a8de7 0x9fe13f826d02f5))))) (q (q (q (q (w 0x24be2d5824d125d 0x264e1e885930bf1 0x202a4cac0ff0f05 0x20324cbc62d0c6a) (w 0x265e4cb88130c82 0x1e524ccc1770555 0x65c10e499b8c5a 0x267e32085cc933b)) (q (w 0x8824d0c6450b99 0x14cc26c49a383ee 0x269e2ca861a934b 0x198633186610009) (w 0x1ee4331c0b507d5 0x8724d4c3b505f2 0x26b610289ab84fe 0x1fa43b2814f1351))) (q (q (w 0x11d44a649a98612 0x26c605583ec935f 0x198a4d9c5d71309 0x250c4ad49b5876a) (w 0x94c4a449438a1e 0x1143cb89430bfa 0xbe44da844109ee 0x26b227bc14f0c6a)) (q (w 0x13dc3d387bb02a6 0xbe449c82f9136a 0x25543c380a1076a 0x13de3b283091352) (w 0x1d924a1c2831291 0x17bc426847512c6 0x13dc32283090f7e 0x25ea426c14f05f2)))) (q (q (q (w 0x4ec3cd87a7123a 0x1e6c02289428f37 0x13dc316884d0142 0x188a27bc7650612) (w 0x13dc2e6479b8bca 0x11d440644f78b6e 0x250e0fc822c909b 0x35a27bc4f70f09)) (q (w 0x114c19f49498092 0x25ee209891e92c7 0xf1400644f789ee 0xfac2cd822c9353) (w 0x26e617a84da936f 0xf724ddc0b5136d 0x8342d942f585ea 0x11d425049bd878a))) (q (q (w 0x270607582ae937f 0x174220bc4170ba1 0x13dc2db840b8816 0x4ec48e87809387) (w 0x27160308082923b 0x270c0a7891d0f0d 0x1efc4d787bc923b 0x247420b85cd0c8a)) (q (w 0x270c27b82f90b6e 0x24744cd85cc923b 0x107c2e8491d8b6e 0x247648e87929387) (w 0x1e1a4e3c41f0ba5 0x25dc2a6440b8816 0x16dc4d7840a9393 0x1e12205c4f705f2))))))) (q (q (q (q (q (q (w 0x272e27b85b7082e 0x9842fb440b8816 0x102c3ca49cd8a32 0xcdc42787148817) (w 0x1fa240c481109f 0x16c00649cf837e 0x274e03380e493a3 0x3e427b89d5883e)) (q (w 0x18c20f80e493af 0x2ac1f5406389ee 0x13dc084806293b3 0x12941c8875080c7) (w 0x275c031878f0882 0x272c48e840b0c6a 0x102e23a879480c7 0x271227bc2731321))) (q (q (w 0x18c4aa491d83e6 0x264620e85d280c7 0x25543ca86370f11 0x165c27649c580c6) (w 0x225a4ebc3eb1397 0x64410d48978806 0x276e0ca86050b56 0x173a4eec53d0c2d)) (q (w 0x19342e649df881e 0x5dc15749e18b6e 0x1c067417782ea 0x15840bd49e38012) (w 0x225e328889693cb 0x279e1e3848307dd 0x171c06483c907e9 0x27ae064800c93d3)))) (q (q (q (w 0x27b616d81910445 0x9a6134827902f5 0x174213cc4b709dd 0x44c16d49ef8832) (w 0x10c022823893e3 0x27d608d822293e7 0x224a4fbc37f0ad1 0x13c24fcc5470a92)) (q (w 0x10dc25449fb8b2e 0x27fe25d84fa93fb 0x87a500c53d04f1 0xb62501c0e5003a) (w 0xa841344a0583c6 0x255a503c2d905b6 0x7b40f1817b04d2 0x16442764957940e))) (q (q (w 0x282e1d084b29413 0x1740724a0d88be 0x283e28885f680bb 0x14ec508c2f90a05) (w 0x2856143881a9427 0x174a50bc51109a1 0x16ac10e4a198c9a 0x5ea50ec6071437)) (q (w 0xb6c14e82a103da 0xbe427f4a1f85aa 0x288e0a982349443 0x8d24fdc9fb07d5) (w 0x88a512c5c10546 0x14943024a27803a 0x1f541da87e29453 0x22e60dc88b89457))))) (q (q (q (q (w 0x22e2516c03b09fd 0xb6c10e8223040e 0x28c62d7821a945f 0x87a519c5bd09fd) (w 0xf041ec4a358b5e 0x28e61d4858c946f 0xfc2338c6710009 0x170c27f4a3b8912)) (q (w 0x28fe0ab8238947b 0x2322520c24b055d 0x4dc10f48c98552 0x29160e082349487) (w 0x17042f282a90c46 0x8ec0de8238948f 0x17145114a49840a 0x292e2e2823a9447))) (q (q (w 0x290611d8a491481 0x87a526c30d0659 0x122441d499d933a 0x2400380d0949f) (w 0x4ec14382328013 0x15e2529c61d14a3 0x94c4fa4a558a7a 0x295e25b84f093eb)) (q (w 0x29061028a410439 0x291e1028a471255 0xcb252cc9610c45 0x10411a4a5b8752) (w 0x297e22d83d694bb 0x298613d826b02f5 0x298e53081bb0f35 0x296a532c4190ba5)))) (q (q (q (w 0x156c4b04a67861a 0x1b8a534c6290c4a 0x24ce17383371266 0x29ae13981ed05b5) (w 0x28be13b8a2f05a9 0x189e313859f0c51 0x8ea1fbc40107ed 0x16ec2e646298b76)) (q (w 0x28de1ff8a3694db 0x872537c64d14c9 0x15c4744a718b4a 0x29ce2db89ee91d3) (w 0x25f24edc28113b5 0x1414500497d8b8a 0xdbe23d836e9403 0x12167c2cf14c5))) (q (q (w 0x1994002466d8cda 0x1633580048ccb 0x5ca335c6b102e5 0x1adc0b946b18d66) (w 0x1ace363820282e7 0x80a35bc6c50405 0x1bbc19b42038d92 0x1b1e37883368d8b)) (q (w 0xcda364c6f5066d 0x1be419b46ef8dee 0x1bc638483be866f 0xefa37ac70b077d) (w 0x1c9425c43bf8e0e 0x1be639484b88def 0x12e2383c7230971 0x1c8425c47098e4e)))))) (q (q (q (q (q (w 0x1c2e3a685e28973 0x19aa2f1c74b0bc5 0x1d1c362466b8e8e 0xefe3a383be8d8b) (w 0x199225cc7470971 0x1d2435846658e92 0x1ade3a486b68d63 0x1c1a363c7490d8d)) (q (w 0x1d1433c47078e92 0x1a163a286848cf3 0x1aa234fc7450d3d 0x1d1437146a98e8a) (w 0x1ba63a286e88dc7 0x1aca390c7450e59 0x1d1437846b38e8a 0x1bde3a286f68de3))) (q (q (w 0x1cf2350c73f0d41 0x1cfc33f47238e7e 0x1b0639f86c08cff 0x12380c73f0e01) (w 0x1cfc0b940058e7e 0x1b2639f86c882e7 0x1a22340c71d0d01 0x1c7434a46898e3a)) (q (w 0x1b9638e86e48d2b 0x1c0a375c71d0dd5 0x1c7438847038e3a 0x1c6e38e871a8e23) (w 0x1bba336c71d0cd9 0x1b7c36e46ef8e3a 0x1a9636f86a48dbb 0x1aba34bc6df0d2d)))) (q (q (q (w 0x1b7c33d46af8dbe 0x1b4e36f86d28cf7 0x8ca34dc6df0d35 0xb1416746df92fa) (w 0x17f428784dc858b 0x1c76245833e859f 0x32392c05514cd 0xf5c1ee83c505de)) (q (w 0x171427f472788b6 0x1c72396c14f0e53 0x294c13c473d890a 0x674303473f8a7a) (w 0x16a43a3c5350e8b 0x20d41eb83dd06b6 0x64409c474988b6 0x1d2e0a888e902ce))) (q (q (w 0x1d360978209043d 0x224a41ac8c91149 0x133426781830696 0x25f62a98586914b) (w 0x248431281c50555 0x7541604a538bca 0x814096821e94c7 0x1e8c285879e94cf)) (q (w 0x2004285880c94eb 0x1ec428587b494ef 0x141c285880294f3 0x29f60a6800c94f7) (w 0x12a23a3c7470c05 0x2a062458a7f873e 0x59c11a82a71171 0x17042a9882b02d2))))) (q (q (q (q (w 0x53c27d42a7829e 0x2a1615282d89507 0xb62162ca61058a 0xb1416a4a878542) (w 0x140c29d8618858b 0x8aa544c5a70baa 0x1b841724a8b83ee 0x13342c885f4951b)) (q (w 0xee41db8922951f 0x2a460cd85348773 0x181c10d8a9386ba 0x2a562cf85a50c0a) (w 0x182c30381951155 0x2a5e2f286249157 0x236a54cc0ad0ccd 0xe3419b48db88e2))) (q (q (w 0x23c0744a9b8712 0x1294446857c811f 0x2a760ff896e911b 0x8aa54fc0050d1d) (w 0x2b60568aa18402 0x2a8e21c84710941 0x1e52552c5bf152d 0x14d2553c7810546)) (q (w 0x123419f4aa986ba 0x2ab62cd822a9557 0x1b3a557c5e90c0d 0x1a1a367c26502e6) (w 0xd743034ab1800a 0x2ad618188229567 0x2ade25b853d09d9 0x21255cc5950451)))) (q (q (q (w 0x2a5a02cc06d00b2 0xe342524abb8c66 0x2a660588a98957b 0x1d4255fc53d0aed) (w 0x11042524ac1821e 0x2b162eb8a0e9587 0x2b1e33586cb04c5 0x2b262888441151d)) (q (w 0x2b2e14c81730db1 0xff41eb4acd847e 0x2b462ed85f8959f 0x27aa569c5bf0c55) (w 0x6a430c49eb8196 0x6a430e4ad5834e 0x18cc4384ad7834e 0x1b14398852095b3))) (q (q (w 0x2b5256ec18315b7 0x2ae60d381a51572 0x1bee1cb86c50df5 0x2b7e2e1830907dd) (w 0x2482290c1830a41 0x154c4904ae18c5e 0x2b960e0892a95c7 0xa8c169827314d1)) (q (w 0x6941174ae78c7a 0x9042ce4ae9834e 0x2bb60c085fc95d7 0x2bbe28d82df1289) (w 0x17d2578c25715a1 0x2bce28d8343131a 0x13c2054cab10151 0x69413c4ab18066)))))))) (q (q (q (q (q (q (q (w 0x12dc2664af58352 0xdac1b884ec95ef 0x2bee13b88b495f3 0x28f2558c0311561) (w 0x154c2c64a3d8612 0x2bfe25b84ca95fb 0xe5a580c27712fd 0x1ed2581c3350666)) (q (w 0x2c163dc87a90c92 0x2c1e1a4834f09a1 0x199c38780990895 0x2b3a584c6f30d92) (w 0x16ac3034acf8782 0xd3c56e4b0b8442 0x148435d873695bb 0xa2c2ef861a8a43))) (q (q (w 0x2c3e1a784ca961b 0x154c588c30909f1 0x2c5625b8ab09627 0x180a58bc3ad0651) (w 0xda430b4b198a1e 0xafa58dc4770946 0x130c2ce4b1d8516 0x26342fb44c38be2)) (q (w 0x86010800c8be3 0x197a576c18315d9 0x2c7e312862b0aa6 0x2c861e083fd10c1) (w 0xfc2591c2870c35 0x46c2684b2588da 0x1bfe37f8396964f 0x1e2592c2f91649)))) (q (q (q (w 0x11dc30d407380e6 0x2ca62ef861880f3 0x21c2595c5591241 0x872596c2810a5a) (w 0x14ec4c14b2f83ee 0x2cc631788529307 0x2cce1a18347103d 0x2cd637787350a3d)) (q (w 0x25ba59bc6e90de5 0x154c27d4b3984be 0x2c7612b8b1c9677 0x2cb259ec2910581) (w 0x7b45344b3f8c5e 0x18f42e082a315ce 0x2d0636c829a95cf 0x18925a1c5a70c55))) (q (q (w 0x18bc5968b459192 0xedc1e84b478bca 0x246e48d822a9693 0x2d2e31e829f14d1) (w 0x7b40f1829f14b1 0x9d445a4a598c7a 0x1d063a0854c969b 0xcb25a7c53b0c2d)) (q (w 0xe8c19f4b518612 0x17a43024b538736 0xf4426385f496ab 0x2d662ab850096af) (w 0x2d6e23b84710ddd 0x2d7623b84710de5 0x15f25afc2831615 0x11042504b618a22))))) (q (q (q (q (w 0x2d961c784a496c7 0x78c0bd4b67887e 0x2cb414f41ed83da 0x2da62d5821e965b) (w 0xfe61fc85ad09fd 0x25125b5c4410f71 0x88a4a2c4410a22 0xc0c19f4b6d84ea)) (q (w 0x7960f2808096df 0xb0a5b8c5d90be9 0xbdc1954b7384be 0xa3c48d4b75916e) (w 0xcb400f83249237 0x2de617b832496ef 0x2a9449081c50acd 0x2dee29d8278954b))) (q (q (w 0xfc25bec4371151 0x325bfc30b0196 0x15644af4b818792 0x14ac232883892bf) (w 0x16d431a85ca9707 0x24542d183d6970b 0x2e261bd8568970f 0x128a5c5caf50581)) (q (w 0xd417f4af995f2 0xb9c3728734971b 0x63400c8b8f8a3e 0x146c16f881e9723) (w 0xa3409f82289727 0x2a640a0822c972b 0x2e5e35c86b50cda 0x2e661b4836509d9)))) (q (q (q (w 0x7dc2ce4af995f2 0x2e7608d821e9737 0x8d25cfc1d10585 0x143c2fe4ba1828e) (w 0x2e9624683ee9747 0x2c4a5d3c1890241 0x271427d4b138b7e 0x27162da860d09f2)) (q (w 0xcfa5d4c25d0bed 0x2ea5d5c459089a 0x174a5d6c0050d1e 0x104c2e94baf8c9e) (w 0x2ece14782be9763 0x218a5dac3990961 0x190c2e54bb78a7a 0xe061c083149773))) (q (q (w 0xc5231bc63711cd 0x14442bc4bbb86fa 0xa7c13989ec977b 0x192c51749ed8c7e) (w 0x2f062e0879a977f 0xf725e1c6470c05 0x14943014bc588b6 0xa8c2e082c4978f)) (q (w 0x29840f68a86858b 0x28fa50fca1f04d6 0x14442f84a3f8b8a 0x16f42a98a589793) (w 0x28b601c8a2c94b3 0x239a5e5c5270b1d 0x9745e448e78c72 0x2f3606383f29793)))))) (q (q (q (q (q (w 0x2984169857f15b1 0xb122bfc79b0ab6 0x18cc3cd42c58c66 0x287e3248a1e979f) (w 0x15f25e8c6410b9d 0x1540064bd38722 0x2f5e14f82d497ab 0xdc0724bd994d6)) (q (w 0x175c5ab4bdb81be 0x2f7651a84da96af 0x2f7e33086e105cd 0x2f86294813509b1) (w 0x18e27c806309f5 0x135a5f1c6350b99 0x7145224be58976 0x16ec52e8628948b))) (q (q (w 0x2cb42bf4629840a 0x9f4234884a8aff 0x2f9e2a1861694bb 0x2fa605780b30ce1) (w 0x17421bac36f06e9 0x29144b04beb880e 0x2fb646486270c4a 0x2fbe20682ed07a9)) (q (w 0x182a5f8c3fb1145 0xea42c74bf388b6 0x12dc28284cc97eb 0x10ec23784a097ef) (w 0x97c57682c297f3 0x2b409f8a9c97f7 0x12c254ec22f0456 0x8240104bfd8752)))) (q (q (q (w 0xf6c5ffc223043a 0xea420084a89803 0x301617783dc9807 0x301e32383af095d) (w 0x157c604c30509f1 0x4bc1114c0b8b7a 0x16f42a98620981b 0x30460978162981f)) (q (w 0xfd2609c2f1064d 0x9f43054c158b86 0x30660f8890a982f 0x218260dc06701c1) (w 0xbb41ec48618b86 0x307e2348608983b 0x18125bccb7716f1 0x308629985e504f6))) (q (q (w 0x23aa611c69f0245 0x12ec4894c258bca 0x30a632188ea984f 0x30ae1f9837d07e9) (w 0xafa616c06101b5 0x14ec2764c2f84ba 0x30ce08984ae9863 0x16e4201864d0b95)) (q (w 0x30de29284d8986b 0x16321fac04107e9 0x11d443b4c3983e6 0x30f602981689877) (w 0x30fe1e083ff115d 0xbdc620c39b065d 0x31160a884fa9887 0x28ca623c4371095))))) (q (q (q (q (w 0x28ce18684bb02a2 0x12aa624c1f90b39 0xbac1934c4b8742 0x14f44374c4d8742) (w 0x314613a8c0c989f 0x87a629c1f10b1d 0xbb41ee4c55825e 0xfdc439833e98af)) (q (w 0x21ce1e283d687ef 0x162a5aac52516a9 0x31341fb4c598372 0xc2e02a80c50616) (w 0x30721fbc19f0a6d 0x12ec26d4c4d878a 0x237e24188de98b7 0x189a62ec28f0579))) (q (q (w 0xcb262fc37906f6 0x16a43014c6180ce 0xd4c1ab83d518c7 0x170c184850098cb) (w 0x259e12f896698cf 0x7e4634c28f0455 0x14da636c0b518d7 0x101c2e74c6f833a)) (q (w 0x16e45f545cf8b72 0x31c61e4886097d7 0x28a2448c2831121 0x1632639c5e50506) (w 0xdec2c34c758736 0x1b40794c778b1e 0x31ee09d816298f3 0x161a63ec11b09bd)))) (q (q (q (w 0x5440b34c7f8aba 0x320e22083d09903 0xfca451c3ff1145 0xea41974c85878e) (w 0x32260a78166990f 0x180a02ac05501c5 0x322e2f285250c5e 0x8ca646c1af0a9d)) (q (w 0x19c1974c8f8546 0x324e22d83d49923 0x325622d86311071 0x38264bc14f0471) (w 0x16ec20b4c99803e 0x32762d782389937 0x106c64fc06701c5 0x2cae2458b2a9943))) (q (q (w 0x3b61e580ed0129 0x24da355c6ab0285 0xe7c4af4ca3825e 0x8b21cfc63b0672) (w 0xc4c5c0495f9066 0x2e062e183f107e6 0x86a652c1bb0ad1 0x220a653c12f040e)) (q (w 0x7842c3488383ba 0x32a630589410aae 0x32ae0a581e102d1 0x270a656c5c50469) (w 0xed41f54caf8b6e 0xdfc01d83149963 0x13e2659c325065e 0x109419b4cb58b7a))))))) (q (q (q (q (q (q (w 0x170c5904cb7869e 0x251e2e289469643 0x32e62a985bd0a01 0x32ee14982951125) (w 0x13b427881af0285 0x32fe25d872c997b 0x1d42660c5110995 0x3fc3b24cc38202)) (q (w 0x26c0518670998b 0x33262208992998f 0x237e22783c711bd 0x332e1cc83a1067d) (w 0x8aa5e0c8c91781 0x5ea666c0b51066 0x181c301819d0496 0x5c3388cb6999f))) (q (q (w 0x32de10c85f90bee 0x2e962df83c71749 0x392668c2610bf1 0x33560338cd3882a) (w 0x335e063840507e1 0x33662d3827d0c09 0x17f2434c45910d1 0xe142b34cdb8312)) (q (w 0x336c10c41c7838e 0xd41f54cdb84c2 0xc0266ec0b9045a 0x11d447d4cdf86ca) (w 0x106431b4ce1851e 0x33961508ba099c7 0x335a065c0cb1131 0x24406748998912)))) (q (q (q (w 0x8d412880cf829a 0x27fe0a989fe99af 0xfa2673c6e90e75 0xff460e486590ca) (w 0x16f43cd4ce98782 0x94c3044ceb8aa6 0x15f416184370a1e 0x7541c88101094a)) (q (w 0x2c4625d8b1099db 0x58a677c6c90de9 0x6ec4154cf1824e 0x175c23a861699e7) (w 0x33de31c85cc99eb 0x2d6267cc51f0bed 0x154c4ba4b598296 0x99c6534cfb8c7a))) (q (q (w 0x13dc14f8a0499fb 0x36a502cbd914d6 0x15da535c0c300a6 0x3541f64bd98a76) (w 0x340617683da99ff 0x31d2681c40f0ba5 0xc3427f4c758ab2 0x239e20988e69a0b)) (q (w 0x8d2683c35709ad 0x106c4434d098416 0xd7c0cf8534910f 0x274e20d89d29a17) (w 0x2af2686c06701b5 0x11a43034abd887e 0x34462ad8a609a1f 0x1672689c3790965))))) (q (q (q (q (w 0xd142254d158bba 0x346623a89589a2f 0x2c6c1b285931271 0x27fe2e289fe9a37) (w 0x219268ec3870945 0x2ac2d783ed1426 0x11d42e28233046a 0x31c60608c709427)) (q (w 0x347e29583a70b1d 0x22f2430c40910c1 0xd7c1fb4d2184fa 0x30863198c2087ef) (w 0x2162675c62f19d5 0x105462648598b6a 0x33de2da8cf69a47 0x31c2692c5bd17c5))) (q (q (w 0x19246904c718812 0x1c9620d87249a43 0x295a540c63b1501 0x141c13c4a578a0e) (w 0x2c562838b149a4f 0x3192031c5b700c5 0x171c0654c6586aa 0x31ce3178c728197)) (q (w 0x2ada393c40d0e4d 0x141c57b4ab78a0a 0x2e4e2228b9295ef 0x229a185c4090615) (w 0x1c3a548a78c66 0x1d2e2e08b46800f 0x2812552c5bf1549 0x18f45964a058c7a)))) (q (q (q (w 0x2d1e2858cc0965b 0x2dca544c59f1511 0x17045f64b7383a6 0x2c7e2de8b1e97db) (w 0x14022bfc63d0afd 0x2f8a27ec4fd0b42 0x15c00345018b6a 0x2bbe2228aee800f)) (q (w 0x2cca579c34515e5 0x141c3ad4b33888a 0x49c5804be38eb2 0x10e421f83369603) (w 0x224623188909a53 0x287623482831439 0x3da695c35f0a69 0x34b63058d0b9a16))) (q (q (w 0x22a2697c6311241 0x1cd2698c5e708ae 0x2bc1f547358e06 0xea42574d33877a) (w 0x8fc12082289a6b 0x17942e085b29a6f 0x14b4140860a9a73 0x113c22f833e9a77)) (q (w 0xea420684a89a7b 0x350601884f29a7f 0x59a6a1c0af07d1 0x248a6a2c053029a) (w 0x1c5423f492385f6 0xc5c1eb4d478d8e 0xcdc21e83d09a93 0x8b26a5c67117be)))))) (q (q (q (q (q (w 0xf426a6c0b70402 0x2ce26a7c44512f2 0x2ce61e885f90032 0x354633086830149) (w 0x2db26a9c0c101bd 0x102c3c34d55825a 0x35662b084fc9aaf 0x8741048c3d0019)) (q (w 0x5240064c3d83ba 0x355461e821d0412 0x874103817b04ea 0x30f613a8223024e) (w 0x355a49ac935141d 0x16a42d1846d0c4a 0x344e68984ac941f 0x2d405b80b91aa1))) (q (q (w 0x109c215849e9aab 0x6940d7857a9ab7 0x2f9e2c98be69abb 0x28926afc485067d) (w 0x10ac37a4a25829e 0x1bd612f85f88857 0x2f26b0c0fb173d 0x2f611582290062)) (q (w 0x358e020804507e1 0xee01b803b07e1 0x13341a585151125 0xc244f34d65899e) (w 0x11e430b49e78b86 0x20c430c4d678bba 0x35ae37683009ad3 0x35b623c847b1125)))) (q (q (q (w 0x12826b7c5ad07b5 0x2f426b8c4a3068a 0x19043eb4bd18b72 0x2ac1f44d738fb6) (w 0x19b435681449aeb 0x1ec428387b29aef 0x35ee364870e9af3 0x1ab40a14d7d9a2e)) (q (w 0x16ec4cf4d7f8cda 0x2a0e25d8a829b03 0x360e02786610ce9 0x1eea6c2c66d0d45) (w 0x361e53685cd0b6a 0x362635a86a90285 0x2ee26c5c407111d 0x11d430e4bb98806))) (q (q (w 0x240c02a800c9b1b 0x16dc404405580ba 0x9a44f84d8f8b6a 0x36461c1833e93e3) (w 0x9dc3198b2d06e5 0x364e218833e965b 0x365609f8295127d 0xf242e380c907e5)) (q (w 0x34466888bce9b2f 0x58a6ccc05f0019 0x3da6cdc169003a 0x3720cfc19f033a) (w 0x11a6cec0c50076 0x11e0628d630076 0x367e362870d088d 0x209e10c8017104d))))) (q (q (q (q (w 0x36860ce819505ad 0x224c43781af127d 0x964222843d1976 0xd9c2bb4da384c2) (w 0x8626d2c5430c2e 0x2246a84da7823a 0x11cc23786f29b53 0x36b60d4854c9b57)) (q (w 0x20d44a5c1471295 0x23243154daf8466 0x325e2e28c969b63 0xbbc6d9c41507b9) (w 0x7e405a822a9b6b 0x36e62e28a829b6f 0x36ee37986e90601 0x2ef26dec1af0289))) (q (q (w 0x14644494dbf8a7a 0x370e30a822e9b83 0x13f26e2c5bd0c45 0x2d44af4dc785f2) (w 0x35ae3388d6a9b93 0x26c611e82f91361 0x198a6e5c5c50a06 0x16726e6c22d0b36)) (q (w 0x2dc1f44dcf877a 0x2f3e2de8bce9ba3 0x38a6e9c4370949 0x2d448d4dd5818e) (w 0x269c1144dd788ea 0x2d455686629bb3 0x376e1028234955b 0x13326eec0170241)))) (q (q (q (w 0x36fa6efc185031a 0x2e44fd4dbf8a0a 0x3fc16049fb85fa 0x48434f86b49bc3) (w 0x176421e85f49bc7 0x379e2d2821a9bcb 0x137a1fac04507e9 0x15044494de982b6)) (q (w 0x37b62eb85f69bd7 0x313a6f7c51117ed 0x10ec4fc4df1851e 0x145428988929be7) (w 0x37de04b8b969beb 0x7ec10c4df9813a 0x37f62a386169bf7 0x2c543364dff88ee))) (q (q (w 0x380e35181209c03 0x32f2702c43d1691 0x12dc58a83e5016a 0x382617e8a569c0f) (w 0x1aea705c28b1651 0xeac2554e0d835e 0x176421285f49c1f 0x384e06a881c9c23)) (q (w 0x1284251843b1535 0x176c12c85f69c2b 0x38660c088929c2f 0x386e2bd81830aed) (w 0x224a70ec0ff185d 0x373270fc255039a 0x373605a802b0052 0x1a9a710c3ab095d))))))))) (q (q (q (q (q (q (q (q (w 0xd142be4e238d62 0x389e14382be9c4b 0x145c2fa83450aed 0x38ae28885769c53) (w 0x15da711ce230289 0x1ae2716ca9b0a2e 0x20b2717c2910516 0x2c54658482d9412)) (q (w 0x38c61da8d4e9413 0x38ce3258463182d 0x8ba71ac31909bd 0x16442774e378276) (w 0x38ee29e89dd1c73 0x2d9271ec46f1125 0x11bc19b4b658886 0x390614486b49c7f))) (q (q (w 0x13ba4fdc14113f5 0x2f2721c1ab0366 0x102464f40bd953e 0xa1c09d893e953f) (w 0x391e05186669c8b 0x39261b883670af5 0x36a2725c0fb14c5 0x18c454b4da98066)) (q (w 0x393e17e83ea9c9b 0x15f2728cbe90ce2 0xaf2729cb330a2e 0x91610182450482) (w 0x2bda72ac64711d5 0x994090859d0be6 0x377c35186d1048a 0xb04161866d047e)))) (q (q (q (w 0x99625b80d5162a 0x17ce16f8b0f07a1 0x2c3e323846316bd 0x218a5afc4290b39) (w 0x11ec1f38e5786da 0x282617e8a089cb3 0x396e364870f0891 0x39762a985bd1241)) (q (w 0x1122571c5c515c5 0x337c1f34e5f866a 0x10f42ec85f89cc3 0xd9421c86f29cc7) (w 0x128c1f38d710942 0x14742fb4e65876a 0xcdc16f83d09ccf 0x39ae1468a9c9cd3))) (q (q (w 0x34b2736c6d50531 0x44c32584631a6a 0x32ec6ef8e669a6b 0x176c67c4e6f88f2) (w 0x176c2fb4cf98e62 0x39ce08987889ce3 0x186273ac4e90b39 0x178c2ce4e77851e)) (q (w 0x2f665ec862a9cf3 0x39ee6b484eb045d 0x35ac38a847f051e 0x353a38ac36b0cca) (w 0x6cc14b4e7d8b2a 0x2434431881b047e 0x3a0633682029cff 0xcda69ac27d1a69))))) (q (q (q (q (w 0x11e423d85d71c62 0x179c1cc833e9d07 0x9f430384af0a62 0x44c32584631c66) (w 0x3a1607f84a4895f 0x3092733c25f1ccd 0x1dc43be877b0c62 0x6cc13c4c258ece)) (q (w 0xc04273859c9d0f 0x3a2619a84291ace 0x13f2745c5250b1d 0x95c73848f191e2) (w 0x3a36121859c9ce3 0x294671d8a511159 0x5ea747c15709fd 0x8dc748c29d0542))) (q (q (w 0x2c2c2878b269d27 0x18c44754b0b8c16 0x2c9e2f287af11d7 0xcda08bc1170ea1) (w 0x186c1b68e958bba 0x8fc30d4e978c3a 0x1c242ce4e998bbe 0x221e08688868e13)) (q (w 0x1ea274dc5c10479 0x10f43794e9d84fa 0x118c3f64e9f888a 0x3a8e29284de9d43) (w 0x397a6fdc2591bf5 0x91c2ce4e5f8662 0x16542fa4ea58452 0xf9c00c8da89d4f)))) (q (q (q (w 0x36a61da881d07a2 0x14cc2e088c9152d 0x17945e386030f6a 0x18c431787f09d53) (w 0x3aa4317878e9d57 0x92c44a4ea98f16 0x65c2d08a691242 0x28a42928ea309ae)) (q (w 0x106c5fe4ead8bca 0x3abe2f3833e97fb 0x1e32443c463110d 0x2b8e317878115c6) (w 0x1f024e0c9c10129 0x15f2758c6470c92 0xd3c7124eb38696 0x389672484251cb6))) (q (q (w 0x3ace54d8eb3066d 0x2aee2e082a31575 0x12b275ac64b0fed 0x18c43e04eb788c6) (w 0x3ad43e64eb98c66 0x154c6e24eb59d72 0x2c1c21284489d73 0x16f425d8b3a9d77)) (q (w 0x170415186249677 0xdac05d83ea9d7b 0x331c00283370d1e 0x1604d80a3076a) (w 0x1c26307853d0e11 0x1b9617386e50d45 0x1ed275fc5a709ad 0x2a82760c7af0c8e)))))) (q (q (q (q (q (w 0x646b54aa1816e 0x4644f682d49d87 0x3b1e2af833e9d8b 0x3a92764c1ff0b39) (w 0x646a84ea583fe 0x3a360ff8e8c9d97 0x13da766c0891759 0x46476282d90376)) (q (w 0x176c7644ec58c7e 0x3b3e00c89329d93 0x1fc2428c8510ec9 0x189a768c7af15ce) (w 0x1ae24f6c9ed1d8a 0x27d42fe4ec5851a 0x1fda769ca8f13eb 0x3b463ce87c11da2))) (q (q (w 0x98a76ac5530f69 0x18f43c74ed79bbe 0x3b6e13a82d49db3 0x1eba76eca451b61) (w 0x14d276fc79d126e 0x2cc4304835f033e 0xe8429a435f81ee 0x215c25486030752)) (q (w 0x24aa770c6310bca 0x267410e8db1148a 0x1fdc10285c10bca 0x17045a24ee38f5e) (w 0x215e31885e510ae 0xd7a587cb0f0f69 0x3ada1afc2830bca 0x394419b4b458836)))) (q (q (q (w 0xf4404c82df1d6f 0x200a772c3b5013e 0x2b9e3d987c515ce 0x482773c2051449) (w 0x144456485fd030a 0x26475b878c9dd3 0x320c77382e305be 0x1d943c187930f02)) (q (w 0x355c2378473076a 0x2b6c2664eb787be 0x6cc2fc81210af6 0x126c76b816d034e) (w 0x16542cc81ff0532 0x35c34f86dd0da6 0x1bcc19b8cdd045e 0xb7c6dd80350056))) (q (q (w 0x27c1e88ee50cc6 0x11bc75b8765016a 0x1b4e10883b508e6 0x351c1b583711085) (w 0x2b6e1da83d105be 0x18fc5538e731db5 0x38ac1088ed10f06 0x3b543134e2b8f26)) (q (w 0x38aa75bcaa71dce 0xb7c6a3836706e2 0x38ae23683b507a2 0x3a0435681710285) (w 0x210c27782fd0cda 0x38247404ed5896e 0x3b542a78171035e 0x27c0458e510e86))))) (q (q (q (q (w 0x5c625b83b50b3a 0x382625b8ed50b39 0x1fd20b8c21102e1 0x2a9c313863f130a) (w 0x3b544c287ca9dab 0x27c0458e090a76 0x5c425b83b50b3a 0x18fc75b41718422)) (q (w 0x8447688ae70f06 0x3ade4c2879295cf 0xcd4216817115ce 0x1d943ca846d1c56) (w 0x89c74341718da6 0x17ec28e8a9d0d72 0x19b40ff86cb1dae 0x12dc17e859d0cc2))) (q (q (w 0x18f43f84227816a 0xa1c76d85fb8c7e 0xd406b822f01f2 0x1e4c1138d6b1b9a) (w 0x198c04f80b50422 0x3adc3c183b50132 0xdac6a3842d0f2a 0x1d941e8866305be)) (q (w 0x5c61da86d302e2 0x89e13a81131109 0x1dfa365c2170bf9 0x2b9e3b286d38142) (w 0x2843b5417182e2 0x3a1e0ee82689c57 0x4ec4ba8b7b0f19 0x19c48388f519f6)))) (q (q (q (w 0x12fc3c7863d03e2 0x1a7c774879292eb 0xf4417182df1b56 0x5c410883b512ea) (w 0x2144502878e92eb 0x14447694b7b81a6 0x25d45bd879319f7 0x7e466e497582e2)) (q (w 0xb643338aa716f7 0x320c16f810b1b56 0x1dfc3c980a30136 0xed476c878f03e2) (w 0x2b243658ee89d6f 0x36ac34f87930a22 0x3adc1e882e305be 0x25d64ba8171076a))) (q (q (w 0x214475bc9d30f11 0x5c44ba8ed181a6 0x2dec66341718f06 0x5c60b8879492eb) (w 0xb6416d8273053d 0x79c27b8bd69da7 0x2a3a5ebced303ba 0x19c64346cb8d96)) (q (w 0x38417c89d89da7 0x276620d806714b6 0x2f7276acabd1265 0xb743c58bdd825e) (w 0x3b661da8ed79906 0x5c476c8c510ffd 0x3b6e62887ec9db3 0x39cc76d863f17ad))))))) (q (q (q (q (q (q (w 0x9cc2d28b4a9dcf 0x3ba60978c0d043e 0x5c47738c511001 0x79c14f4c519db2) (w 0x2b9a76cc2d505b6 0x394c4994c5198a2 0x3b5c3c94e538032 0x3ba43f64ed7876a)) (q (w 0x2f62773ca050232 0xb242d285ab0a1e 0x303451a821f09ba 0x126c5eb878b025e) (w 0xb7400c8ed501f2 0xed4239846f07a2 0x4644f642c988da 0xb7416749ed8c7e))) (q (q (w 0x303451a825307a2 0x1fb43fa812f17af 0x11b44f683b50592 0x1e3c76b8ee68593) (w 0x209a164c46d0592 0x2a9c0fc8b7b19b6 0x42c16d82d904a6 0xed43bf87930136)) (q (w 0xb243c7863d03e2 0x1ad24f6c17118a2 0x199c4138d5d04b2 0x2a9c0fc8b7b127e) (w 0x72457682d1050e 0x3b5407c87931ca6 0x26c1da83d10032 0x73e0e7810297b3)))) (q (q (q (w 0xd2c19b88930d36 0x17e42fe8aed0bb6 0xf4400c8ed51ca6 0x5fc7594aed876a) (w 0x2dec10c8cc7104e 0x394e04d83b503f2 0x2f641298aed0f25 0x3b5424d877f01a6)) (q (w 0x11cc23783d10032 0x5c462882c9076a 0x18fc3c4417193da 0x21b406f42c99db2) (w 0x351c1b583eb0156 0x17e42fe842d0696 0xed4164825307a2 0x31440b8810b0f26))) (q (q (w 0x4ac29484de82e3 0x28d412982ce8593 0x1e52167c12f181a 0x73c35a417182e2) (w 0x232453441cf8d32 0x5c43c149ed8b82 0xcc4199847e82e3 0x337413b8b2e94d3)) (q (w 0xfac7728ec30efe 0xed43c080b507a2 0x26431985e51d7a 0x331c7344aed8eca) (w 0x2bb4050876916f6 0x18cc2f28ebd076a 0x11b40b8847308de 0x39cc517877e95db))))) (q (q (q (q (w 0x34d43ce4a2f8c66 0x28469a877097b3 0x2bb425f846d145e 0x34d43fb4a2f82e2) (w 0x11b425f8a2f0816 0x30343c54a2f82e2 0x2843bf827715db 0x28be0b88a2f0eca)) (q (w 0x87445382071105 0xb62453c2770446 0x9ec135829f1106 0x42c628c6331db2) (w 0x5aa734c171145e 0x93c4414ebd8256 0x118c48582d501ea 0x1fdc08c8eb504fa))) (q (q (w 0xb5414e88829d6b 0x220c5434ec385b6 0x2a1e761826b14c2 0x28bc734840b1d69) (w 0x22d20b8c78302e2 0x81c5294a2f948e 0x28bc10e8a478b4a 0x81c44a862a9cd3)) (q (w 0x2843b44eb58b56 0x335a773c7971dab 0x17046d7817b0416 0x25d61da897499af) (w 0xb0433380b915d1 0x1ae2774c28d1542 0x3ad410e4eeb97f6 0x29c415985c90cbe)))) (q (q (q (w 0x33740ff86ba9d6b 0xb0415f86670302 0x3ba475a82871542 0xd0c24d8dab066e) (w 0x11bc239849508da 0xcba75ac3b507a2 0x4043a78065075a 0xf4416e8e85094a)) (q (w 0x3ad445a87808e9f 0x6411181270e9e 0xacc32f83b507a2 0xf342e483df0842) (w 0x2fa44a44eb5892a 0x252616e8769065e 0xa2435c81d10df5 0x6477482c3057e))) (q (q (w 0xed41e883430dde 0x24bc659862a83a3 0xf7c11a8147029e 0x1704102838705ba) (w 0xcdc0e889491c4e 0xe1c1a1849b1b56 0x2b9c75a874f04a6 0x64237847308da)) (q (w 0x197c2b683b507a2 0x17241ef84210566 0x3baa0e8c495079a 0x1d3e774842195e2) (w 0xfac04480b91d95 0x1e04033832905f2 0x84406982dd076a 0xfac5588cbc925f)))))) (q (q (q (q (q (w 0xca43c682f9096e 0x89476b8067054e 0xd0c6d586a9125e 0xed41e882dd070e) (w 0xacc24a85c90cbe 0x18458b492f83a2 0x2ac616e87551293 0x16742f1851d0bf9)) (q (w 0x51427486b91d9e 0x35341468289056e 0x29400182011542 0x36ac37786850d52) (w 0x2c5e00c846f08e6 0xb7416f89490eb1 0x4b403680229293 0x29ac661800d00c2))) (q (q (w 0x2940438b171562 0xbe44a48dab0d0a 0x2f7468680ab07d6 0x24bc25280f90202) (w 0xf4400c82dd0422 0x12542e4865f076a 0x5c40e880d30566 0x1a7c2648122925f)) (q (w 0x16546d5821919b6 0x9742fe85f90696 0xb0c0d382be94d7 0x1dfc3c9825d0842) (w 0x11cc1a1849b0dde 0x10861da83d108de 0x2ac66aa8b1707d5 0x11cc19b878112ea)))) (q (q (q (w 0xed41e8801908de 0x9742fe4b1781a6 0x32f63cb87b91967 0x38c42fe82b71061) (w 0x643d28d551d6b 0x3b5e1da83d10696 0x32f476b8cb30f25 0xed41e88b170696)) (q (w 0x14727878c962f 0x30b41a582a70156 0x1e4c6618cb300c2 0x3e458b82250efe) (w 0x11bc4978421094a 0x172432f83b507a2 0x74406982b3092a 0xac1f541d182e2))) (q (q (w 0x2645f480d70ce2 0x1dca210c3b501fe 0xd0c742877b059e 0x1d92497c2dd05be) (w 0x11cc49783370842 0xed41e8801908de 0x1d3c3c9492f82e2 0x2ac41da83d10032)) (q (w 0x11cc6d586ef0f02 0xed41e8801908de 0x24bc069821102e2 0x1ee416787b09563) (w 0xf441a58eb4859f 0x2f743ff4b17876a 0x2ac1678b171d6b 0xd0c25280f91a1a))))) (q (q (q (q (w 0xf4416e8ab105be 0x2ac649783b502e2 0x19c5f6812711e5 0x1e4c3c58cfb0f1e) (w 0x24bc55882051946 0x8620e8c1d108da 0x29ac3c9492f8b2a 0xf4400c81d10efe)) (q (w 0x394a0e8c171076a 0xaee4ba8eb30576 0x3a142108343066d 0x29ae1da83d10032) (w 0x7461ef81d11aad 0xdac3c086630ec9 0x2ac61da81d11a8e 0x373459c8e6b1ad5))) (q (q (w 0xed41f586f515e2 0xd454e8d6a9ca7 0x394c06b82b7045e 0x35541f587650132) (w 0x5c42fc86f50f02 0xed41e880190422 0x1e4c558842d066a 0x33ec4ec87b4953b)) (q (w 0xf4416e87af059e 0x35541f54ab1876a 0xf4400c821106d6 0xa341174e53876a) (w 0x354434180350cd6 0x1aec37c4e6b814a 0x167414684c109d2 0x39ac0458aa11a9a)))) (q (q (q (w 0x384437a8d5507d6 0x2ac47298d47085a 0x8440e8817115e2 0x34c1da83d10032) (w 0x1d3a37aca9d0f26 0x11fc58b87170e36 0xccc19880191aaa 0xb3c75a83b507a2)) (q (w 0xf4416f82dd0422 0x7440b886f5076a 0x8842d784da859f 0x132426f87b08deb) (w 0x17e42ca82190236 0x1e5c65e825d0a1e 0x5c416783d105ba 0x13244134717876a))) (q (q (w 0x32cc12e8cdb0432 0xf4404d8b7b03f2 0xb3c38b877f076a 0x5fc15e471782e2) (w 0x328238dc219104e 0x2a761f5874f8156 0x2ac61da8d4706d6 0x2c5e38f8a690fea)) (q (w 0xa3465ec4e90289 0x394e1f2822b045a 0x3ace12a825b0d71 0x10b42ce8e531539) (w 0x19b408686ad162e 0x25d45bd81f90ef6 0x1e943fa80a10136 0x640e887170f72)))))))) (q (q (q (q (q (q (q (w 0xed40b882cf07a2 0x88c0ce8bf4859f 0x18ec5f6812703d6 0x1df43b98cfb0eee) (w 0x1c5e65182050ee2 0x1b9c1738adb0f19 0xfac0558be9192e 0x640e88d4706d6)) (q (w 0xb3c10283b507a2 0x14ec2bb87fa953b 0x49c5f68db10c76 0x17542e082530446) (w 0x38c440087ed0bfa 0x2a7416f83430696 0x7442368ca30e2e 0xb3c10283b507a2))) (q (q (w 0x3406188348e2f 0x3b7c043812d024e 0xa9c3f782fd0cce 0x84411287f100ce) (w 0x19c1954087840a 0xf4416e841b054f 0xdac3798087076a 0xf4400c81d105f2)) (q (w 0xb3c67d83b50e2e 0x1fbc4ec8802810f 0x325c471813b14ae 0x74404383eb0156) (w 0x33ec1da8717040a 0x27644064087859e 0xed467d80870fee 0x328c3c5871703a2)))) (q (q (q (w 0x4344e94087859e 0x238e129821c8e2f 0xf44043834b0bfa 0x21e1678205076a) (w 0x21c21688e30bf1 0x1e72043c2cf040a 0x2b9a167c7710142 0x24bc2fc48e3810e)) (q (w 0x97454ec4c913b3 0x1c5c3ce4adb9966 0x21c3bf4adb95b6 0x8643728122962f) (w 0xd2c2fc859519b6 0x2b6c58b8cb304ba 0xf4400c808711c6 0x1e4c0e88171076a))) (q (q (w 0x106c0338a5a810f 0x11cc2378a6a83a3 0x35ac5978cdc8dcb 0x12dc597859c91c7) (w 0x10b41da828311c6 0x2c9c331836b1a8e 0xb7c04c809f010e 0x1d9437283b507a2)) (q (w 0xcfa471c79502e2 0xa0c37a4a5b8a62 0x23ac3f68a6b825e 0xb7437280870bca) (w 0x23ae1da817107a2 0x198a535ca6b1001 0x23ac5354adb86d6 0x238c3b283d105ba))))) (q (q (q (q (w 0x21c4638087076a 0x394c1448e7891c7 0xc0458aa107d6 0x17bc475c0a51aaa) (w 0x1bbc00c80870422 0x1aa4342846f08e6 0x5c41e882df1b56 0x1e0447180d3076a)) (q (w 0xb745ee87b094d7 0x2c9e1418c0c962f 0x2f744a44b2f8ff6 0x40415c857d165e) (w 0x24cc1a1834b094a 0xfac17c82dd1542 0xf4400c82111aaa 0xae40c74949876a))) (q (q (w 0x87473584a504a6 0xd0c1a5834d024a 0x1a840fb81ff045e 0x1a1c66e80351266) (w 0xfac4a480a51d96 0x6406982111aaa 0x29ac58b83b507a2 0xed4239846f07a2)) (q (w 0x296471808702e2 0x19c4e984a7064d 0x12fc3c4886d1dc2 0x21b460d412585f2) (w 0xfac343c0ab094f 0x11b43ca83b5024a 0x238c16e80a5010e 0x49620d8ed2814b)))) (q (q (q (w 0xf42350c4b7099d 0x87a052c3b5014a 0x1372436c12f148e 0x30344368a350bfe) (w 0x1e54159878b025e 0x2941e882dd08da 0x2960438171076a 0x355c2f285c11db9)) (q (w 0xf7c10e899d1256 0x28ba26ec20508da 0x17fe1128ee30c62 0x17fc484886b1835) (w 0x29411284dd14ce 0x296043846d11c6 0x1e8a26ec62f1d59 0x1dca2ffc7770142))) (q (q (w 0x238e3cf886d8142 0xca24a4c0a515cd 0x20a517c39d060a 0x25d4475439d873a) (w 0x1bbc19b86850d52 0x11bc23983b51b56 0x23ac16f878a91d7 0xed41e880190bde)) (q (w 0x21c4a4878101a6 0xd46a84a6b82e2 0x15f415c8aa1045e 0xbe419483ad0f46) (w 0x35543a9806707d6 0x13743c7475381a6 0x4043a982bb09bb 0x23ac1a1834b094a)))))) (q (q (q (q (q (w 0x6416e85ef08da 0x11cc06983b507a2 0x2944a4878108de 0x29ac25f8171010e) (w 0x18c40868b448577 0x39743f747538f3a 0x23ae0558ca10fe2 0xdac1b883eb1086)) (q (w 0xfaa535ceab08da 0x167472984b711d6 0x3aac5358d47085a 0x3a9435a48eb88da) (w 0x7340e984c1028a 0xdc472485771086 0x15e2535c36b06ce 0xa340e6893f035e))) (q (q (w 0x86412a825b0d6a 0x10b42ce84c1098a 0x23ac0fc8a6b1a8e 0x1c7c5348667010e) (w 0x2dec33686ad12ea 0xed404d83d10032 0x5c43c081f911ae 0x1d4c3c589490576)) (q (w 0x21c4a480a508da 0x2943bf47538576 0x1c7c5348bde91d7 0x23ac4ba8b7b0136) (w 0xaec3c08753097e 0x1e541da83d10032 0x1d4e571878e8577 0xb7416f84dd0f15)))) (q (q (q (w 0xfac29d8d4089bb 0x1d4c31782fd1242 0x1dfc26e80050f1e 0x11bc2e0822508da) (w 0x137637283b507a2 0xe44475c1090ea1 0x29a607c84a51293 0xbe465685af09fd)) (q (w 0x2ac0c883eb1192 0x53c64480db02d2 0xed4504878d00ce 0x1437182e70b82) (w 0x1b9423782251b56 0x29a41da83d10032 0x18ac1188168800b 0x19c29d81c9185a))) (q (q (w 0x2af42bb857d1986 0x29a400283430696 0xf4457384dd0efe 0x17042f2846d076a) (w 0x118c4a08852800b 0x17043188a970552 0x5c423680050f12 0x1e5415d80a5010e)) (q (w 0x35c6e68b08800b 0x1dec043c0b5013e 0x21c3b540a58f72 0x27c21040878f52) (w 0x2154043876502e3 0x11042128437014a 0x11cc694843f0932 0x21543c14087800a))))) (q (q (q (q (w 0x1d44676878e814b 0x179414181091662 0xd7a052c0a50463 0x29415dc283181a) (w 0x110421b80870f26 0x231c3c94087800a 0x21c0028441014b 0x1d944da8780810f)) (q (w 0x11142128d4706d6 0x1542210c793000a 0x6a404f80991ca2 0x1c7c2bb8e250e46) (w 0x396c23f83450e32 0x3aac4da850f06d6 0xa0c4548c250c12 0x142128437076a))) (q (q (w 0x1e042f285ef010e 0x1fd2210c0870842 0x351c22282bb13a6 0x235c0028425086e) (w 0x32c215dc421010e 0x21c15d836b0d0e 0x95c15f42bb8842 0x13760978c5a8843)) (q (w 0x1e32372c0870f11 0x8e464b813b09e6 0xdac1b88cb10156 0x1422284251a8e) (w 0x32c2391c2050b82 0x23245d048538156 0x232413f889c9153 0x21c391489d8552)))) (q (q (q (w 0x215c3c940878576 0x19c20d80e08e47 0x1b94043872290af 0xaec2368005086e) (w 0x12c06b40878efe 0x18941548cce8097 0xaee2e086310bca 0x1b9600284410f11)) (q (w 0x1c8e0f081eb02f5 0x21c535c21115cd 0x1e4c162878295c7 0x28243a942c590fa) (w 0x6cc14d47539d52 0x298c161857b047e 0x1e4c3a8875303aa 0x2504445429b8212))) (q (q (w 0x18ac29d85610aee 0x387a445c5e50b82 0x232416082bf02fa 0x3432445c88b050e) (w 0x1e3417e83eb0156 0xa6c3c987531116 0x126424b83b5058a 0x25d466387810dba)) (q (w 0x10942398d29087e 0x10dc04386e515c6 0xa6e3c4846d000a 0x109423f8cc70e3d) (w 0x397c4ba8712858b 0xb161da8b7b058a 0x1e0a24bc1130f05 0x32fc3e246e59576))))))) (q (q (q (q (q (q (w 0x222e24a88d68ea7 0x222c24a84251561 0x14222829b15c6 0x18c420d84ac9413) (w 0x10dc2368a090f72 0x1414d8ae31116 0x282415d87929117 0xa6c21b846d1116)) (q (w 0x5fc03d42bb800a 0x32f42ce4187830e 0x1450482c49117 0x21c15d829b092a) (w 0x21e097897e800b 0x2a1a002c0050f29 0x2ac40e429b8226 0xb1662887828577))) (q (q (w 0x640198e131759 0x2241e883e70942 0x1ea2504c3b5103a 0x10dc3c98855118e) (w 0x9f44254ab18882 0x10dc55887990f4a 0x1da23d2ca090882 0x1d9c558c77b118e)) (q (w 0x128c1b28d289577 0xf9c55d80ff02e2 0xed450484410f4a 0x79c66b4171800a) (w 0x1e9615182d303ba 0xcc504c0a31d99 0x207455dc3b507ce 0x284002817115c7)))) (q (q (q (w 0x2d440e417182e2 0x5c4597c765162f 0xdfc3104171800a 0x12425a2c31506fa) (w 0x309654b879b0706 0x58265ec8c91b5d 0x343266bc19b032a 0x5c440e80ab0216)) (q (w 0x156c2c54d41800a 0xd54137892b0e46 0x179429586030c0a 0x35066a087828b17) (w 0x145408e81d3031d 0x16742f086b504b6 0xe5c5ca84b700d2 0x35ac19b81f90cfa))) (q (q (w 0x2b8c3338bdf0e0a 0x64663834306ca 0xf446d481010112 0xf9c01984a1093e) (w 0x3432034c81d076a 0x11043c9877f0462 0x2ac0698069086e 0x5c46a08005103a)) (q (w 0xae40a2893e831f 0x1e4a118c57b039a 0x146a080690882 0x2aea15cc17101a6) (w 0x77c4a045e181a6 0xe94038808501ee 0x32e47228cea810b 0x34a440a878f0f1a))))) (q (q (q (q (w 0xcc17c85e1198e 0x63c1da83e7103a 0x34c0028d4100d2 0x63a07bc2b902e2) (w 0x140b880d315c6 0x20541b682308573 0x34a454d8e650d4e 0x28c66386670cca)) (q (w 0x10e407b82b9016e 0xed41f3881d0066 0x146a08069031e 0x8ea034c17101a6) (w 0x2ac3c085c1113a 0x2cbc3bf8005103a 0x2ac42b40f7800a 0x63e343881c82e3))) (q (q (w 0x3da118c2f907cd 0x3de0028069031e 0x369a15cc0690f11 0x95435c45e184b6) (w 0x284504467d904e 0xed41f386878066 0x3dc0028857903a 0x325a07bc005165e)) (q (w 0x117c7634a09841a 0x41603d81049577 0x2b8e2a981eb0b0d 0x20743a7c8d70e9d) (w 0x1a415c80f7000a 0x81464b40058f2a 0xa340e682c080d3 0xae62d7872c81ef)))) (q (q (q (w 0x6ac0a24d41992e 0x369e6a68aa11aa3 0x35c45f48365066d 0x35404f84a31546) (w 0x20743b28da988ea 0xed4002893908ea 0x46c28784cc9b5f 0x13045758262899b)) (q (w 0x253c48682e70a3a 0x32575c5d707a2 0x29c40938e930122 0x9d440c80f50446) (w 0x53c65640f5840a 0x2bac21b80f49c27 0x1b8433380250f02 0x1bbc36286f30da2))) (q (q (w 0x38c423d8479076a 0x1d94739809f0132 0x3d60028daf0bae 0x1e0a368cbe91d05) (w 0x9d457640f581ea 0xd42cc822f1cde 0x26404f867119ba 0xed43b280b50cc6)) (q (w 0x38c423d80f51d06 0x1f0a575c0050bae 0x16641178e6f18aa 0x19c466e803503ee) (w 0x2d43318099013e 0x3d47418aeb0ed6 0x175c718847b076a 0x1dea07ac77f000a)))))) (q (q (q (q (q (w 0x1fd2575c771177e 0x1e4a3fac7af15f6 0x39cc3c48aed977e 0x3d63c18daf01ea) (w 0x2bee3ce84af17b1 0x222a07ac0f50efd 0x8ac1168613052a 0x1b5c74f8e7e9117)) (q (w 0x2243b2809f0cce 0x185c1b6881d0066 0xed400283e70bae 0x39cc5764bbf965e) (w 0x214457547f58fea 0x36bc5df87f5162e 0x286c45040f581ea 0x1c8c0b447f584ee))) (q (q (w 0x3d607a878290a3 0x1dfa14dc64b0535 0x194c11340f581ea 0x1423a8ed0844f) (w 0x33f4441816a95d7 0x11d43c44aed825e 0x2bac07a4bbf800a 0x5344834aeb8f06)) (q (w 0x315608580f497b3 0x31546d7c2bb1a19 0x3d63c180f515d6 0x20f63d1883d0b0d) (w 0x15341e881d31c49 0x1ac43a18e8305c2 0x1a9c35786c70cca 0x6bc0ff8035028a)))) (q (q (q (w 0x35a4115822f09d6 0xc02170c3b507d6 0x2bae0a286ad0dd6 0x37641b684eb035e) (w 0xf9c019828f0c3a 0x3156002881d076a 0x387e04c809f0ce1 0x13042ce808b0405)) (q (w 0xf3c4998af1129e 0x130637785d70032 0x133c2658017174d 0x2e9e3b98775096e) (w 0x53c11a898309f9 0x387c17e878d0b8a 0xfac74185d705f2 0x8140028781076a))) (q (q (w 0x1bd24c1c7650f02 0xb7416f87b1025e 0x391646388068deb 0x231c3ff4e5380d2) (w 0x260c05287809cbb 0x1470f8e829307 0x5fc7124e6b8166 0x3aec58581211d82)) (q (w 0x7dc3844b0b8f72 0x4bc58782210aee 0xd3c1a28b0b0f62 0x1a7437a87b907a2) (w 0x19843368713066e 0x27c70f84630506 0x2cc73587b90ed2 0x11d41da8769015e))))) (q (q (q (q (w 0x2efc002847b08f2 0x1a945d346f59306 0x11e41da8e830982 0x175c07a8e3108f6) (w 0x27c36844c1800a 0x1a465180050982 0x130637a89830156 0x167415f82410d6d)) (q (w 0x12dc35386150c1e 0x39747228e071086 0x2bc1f283b501aa 0x328c03484c10eca) (w 0x3d44c180ab0dea 0x11d417044c1800a 0xa3c550847b08f2 0x2d43b242e1800a))) (q (q (w 0xb8626080f505c2 0x11d4260c8d71d6d 0xb86170860f800a 0x1e3c07c8a63022d) (w 0x1a3474f8b38822f 0x175c40d80bb0522 0xed41f38033161a 0x63a35bc005103a)) (q (w 0x1a3405d418f85c2 0x63c68680f91cca 0xf9c01980ab0112 0x34c170881d076a) (w 0x1a3604f8be8831f 0x38c435b843d066e 0xed404483d10bae 0x218c1b68005103a)))) (q (q (q (w 0x1ade00283b507ce 0x12dc7448add0995 0x1bb417d82650e7e 0x387c7228e811cba) (w 0x328c3b28069013e 0xf9c01980ab161a 0x20741da808907a2 0x17ce25b85f284cb)) (q (w 0x1ec40978abf161d 0x35ac1a783450be6 0x1c4c7448e5f0892 0x27c70f8e810dda) (w 0xed43b487af0f72 0xf9c0198b0d04ca 0xed404483d1031e 0xb8435b8005103a))) (q (q (w 0x36a4558426581ea 0xf9c40e86b704ca 0x1407a83b505c2 0xf3c59c418f831e) (w 0x175c40d82910112 0xed41f38033161a 0x99600280f5103a 0xbec25b8d151dc9)) (q (w 0xed46518e531cba 0xcc0558ecd0f02 0xed41f38019079e 0x647408005103a) (w 0xf9c0198b0d0112 0x1407a881d076a 0x3154170818f04ca 0x3d63bf80f505c2)))))))))) (q (q (q (q (q (w 0x171465f89f71505 0x99653580f4831f 0x325c18e820b10a1 0x862170c14f1a82) (w 0x15c415e44498312 0x17dc4e68e2f0c32 0x21ba35bc5d704ba 0x36b415e46d19c5e)) (q (w 0x183c13246f58c32 0x183e329895684cb 0x15e2384cad50579 0x199c74f473f8a8a) (w 0x21461e8809b0146 0x255e3e2829b100d 0x215e132885701e9 0x260e13281711039))) (q (q (w 0x2a0e5e385251d7d 0x2ac635886d5052d 0x1dec3bb8a830ee5 0x366c09c8162957f) (w 0x230e4618d4095bb 0x15aa585c6491831 0x13a4180456b8736 0x1ab430986eb0b3a)) (q (w 0xf94445822d0456 0x41416043e588f6 0x4161478ab9035a 0x17cc38d825b0cf9) (w 0x1a9c0288105028a 0xd141a886990cea 0x199c33086650cda 0x254442880a31cb6)))) (q (q (q (w 0x11e41e781f9051e 0xf941f580b708f6 0x3d400281f916f6 0x32da082c857076a) (w 0xd160fc85d71b46 0xd4649f8dbd0c39 0xd143bd84af1a69 0xfac08280b70ed6)) (q (w 0x11b423d83e5136a 0xed45bd81f9000a 0x2cbc24a80f510ae 0x2efc082c8571306) (w 0x62c0c0807a868b 0x62c0c382188317 0xa4c25186b50206 0x3a5c1b2836f052a))) (q (q (w 0x25340fc843f1a52 0x129c16741878d32 0x198433a8051030e 0x2dc05189750cce) (w 0x2c5c62a881d0156 0x2dec1088105068a 0x215c07a8005076a 0x61e2538764820b)) (q (w 0xb9c19b84b71a29 0x127c1b2834319be 0x253440e80ab030e 0x25d437386ed04ca) (w 0x41405083d10146 0x141da8b7b03f2 0x281a002c85701ea 0x27ba07acec31d0e))))) (q (q (q (q (w 0x61e3c881058b76 0x26b2052c0a50efd 0x170444e8235028e 0x414132c2051022) (w 0x27cc27f4105800a 0xdbe082877e868b 0x8d41548d570fed 0x16ec10e827f028e)) (q (w 0x8a1f2c20504ca 0xf943bf402387ee 0xdbe00283df06de 0xf9a1f2c0050f21) (w 0xfde1da881d1b52 0x1df43fb80ff16c5 0xaa44098909020a 0x9fc0a38a49046a))) (q (q (w 0x16ec49b821d025a 0x89400288c704ca 0x9d43c14105840a 0x2b1a132c205043a) (w 0x339427b44a7831a 0x4b44818a48895f 0x81410e893704fe 0x11044df45f38b76)) (q (w 0x1e24428c0ff0cfb 0x17cc05281870eca 0x4120c3c3e5000a 0x355c40e410586de) (w 0x9940c3810486df 0x61e10284ae820b 0x27da082c1050efd 0x1cb42e881c505c2)))) (q (q (q (w 0x8e42d782331056 0x9fc04342658b76 0x12be09589a485c3 0x13ea2f9c4751039) (w 0x2b6c6a348578aae 0x24260f0816a9117 0x24de0f0814902d1 0x11fa3afc0fd0ebd)) (q (w 0xa0c1114983851e 0x27ce299817a935b 0x124a4d2c9a502f5 0x12a417b837d0676) (w 0x191c09281d10752 0x27dc22f82f693ef 0x162c17b49f7824a 0x2692503c631024a))) (q (w 0x6dc4958ca71462 0x19c4d2c16702d6 0x43c1684adb825e 0x26364c68984961f) (w 0x5a24e2c5611389 0x46c5644b2f83be 0x1673 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,66527433515093),(3,127008895303815),(4,117659959222405),(16,108312969494662),(17,76171182140337893424562309),(29,999917878961578119),(35,8191327264454321750151),(37,144128933447737351),(42,972878135564640402),(44,936845490254913669),(46,118757994471557),(49,1121527164602957921),(52,127005875413142),(57,5476443726140886613743508215889926),(60,572024229395554366),(66,9335043405925735080072),(67,125906699346101),(71,155037179535383),(82,12281937972),(84,378330957209452548),(86,34088551653395),(94,212944427136656475319624056836),(101,118209782366343),(103,7896030714099120930967),(118,120408469848211),(122,140750441865376),(123,508942495712141344),(130,824215912252612660),(139,8855450553817697361982),(146,132506252247193),(153,12148121733),(184,15100747799),(185,220455974060076),(187,139650863194285),(195,1107991623890297013),(197,2951753796110950449160),(199,9372026980363983577262),(207,130306893258912),(214,30239925592079),(216,120960776315085),(227,131957436235919),(231,980482665629869768148489871384),(232,132506252263577),(242,72845455265533976401526924),(246,132504104681649),(257,14905230450026009223186),(275,132506252222645),(280,109407715909714),(281,104465886920854),(285,1107989974220185750),(290,122103906101030099490308114),(306,9372067512757542764694),(308,12953559214),(316,495453140528439334),(319,12685058222),(333,139103321989303),(335,140200686117036),(339,118760544960665),(342,9371810785588281720979),(348,127006882062515),(349,83019436843093),(354,140204712394816),(356,132506520682669),(359,1008905282778824789),(368,125906363785390),(378,1031445275444158597),(389,1031448024155627655),(411,224306412503116),(418,74357461319975881103687815),(424,727947130258135529607255203846),(431,9408979013656687059104),(439,9371909813096862621718),(441,1153054008711561404),(442,38387453479846891496267846),(448,1035945575395221638),(462,7637744768020833747080),(463,9408974517204422500559),(476,3136320334185749331972),(479,14351972260597132320786),(498,136346421878869),(504,999917878962077846),(506,9076770979996205637767),(507,4685909895568966721561),(508,74357461301979076122427542),(517,139644487065687),(523,136905708183705),(528,562985691710447648),(533,14757823148216879308818),(538,1126021967399051411),(548,490925348289396781),(576,4649007398023202455628),(587,15100813376),(595,4021678471983831351342),(599,139103590695085),(604,213861857525859),(608,1253472),(609,37782953708079925550268453),(614,1067443828376248418),(622,127008962543797),(635,106115557138606),(638,130857387475110),(640,17114800369),(656,307042983687456031321362907180),(663,77380144857956366622785709),(693,9372031488361724780718),(703,9408979023553701093557),(709,9445881522748665733301),(743,17181909207),(752,454899300049502253),(753,14905536733288342437946),(760,4612172464368527114300),(761,572010484829167638),(765,1157565304919687264),(767,1080962876816883797),(775,1085491218207924384),(787,1153061708313116862),(788,1121500773102297223),(795,140204444491992),(816,213856219611140),(817,391858252256043033),(818,216055242866692),(819,218254266122244),(820,508960090381090833),(821,213858904293420),(822,222652312633348),(823,3318039),(824,224851335888900),(825,945855437886111891),(828,3252489),(829,3350793),(830,4686035998007800537120),(831,3285261),(832,3318031),(834,3252501),(835,382845004613591063),(836,3318037),(838,1842020082054799383),(840,125906699329714),(842,3318043),(843,3350811),(845,3350817),(847,3252517),(848,468430992873914404),(850,3350821),(852,3252519),(853,1805973140476846086),(855,3350823),(856,216057927548972),(857,14646976032994075500562),(858,217707194990636),(859,14905541237437054328885),(860,222105241501740),(861,224854020571180),(864,3285297),(866,213861052039244),(867,216060075294796),(868,220458121805900),(869,4612172464368527310901),(871,4575067281746565644332),(872,14905541237436853002284),(873,12080291865),(878,3350847),(879,1040435979809554582),(881,3252549),(882,1148557008100057152),(884,3252551),(885,3318087),(887,222657145061452),(888,14647120165776485146642),(889,217709342736460),(890,7423676388582859890083266424193084),(891,218259904036963),(892,224307217989731),(893,4132476041012858945552),(895,14610325754071686414352),(896,3285329),(897,3318097),(899,216060880781411),(900,4686022469615054454831),(901,15053110685878018850874),(904,3318109),(906,15952663001182005286527008519512702980),(907,1843353),(909,247607655189311302961954177030),(910,1148541615004664012),(912,3252585),(913,16174760113),(914,1085494518890045575),(915,139103322153094),(916,1040455772025577638),(918,127008761233591),(922,2990417),(926,140202833862860),(927,4685981960860726591535),(928,14905473675745324285998),(930,9445872513899875238061),(931,77380587633869427754893516),(932,77380587588826834210062549),(933,9408979020803646873781),(934,15369412755),(935,123705326567447),(937,8449500604050592022592),(943,9150233644883486449689),(973,9445881522749001547966),(978,633902378359451046648762261656),(1018,1153060607593291957),(1034,463924093772251215),(1035,8855473083358559150134),(1036,12617949317),(1037,69827377741886),(1038,51682885672982),(1039,563009333223923780),(1040,69825297276990),(1041,9408812373322977894598),(1042,1747451633954234372),(1043,30225359338372845508116486),(1044,1108016365720461478),(1045,130857387319462),(1046,38387564232378275183771710),(1047,1153061708313116883),(1048,67624126308374),(1049,51682885394454),(1050,1148518522240204950),(1051,34088551882774),(1052,1153061709319864540),(1053,9408839395470833500310),(1054,633897237842002339431340343348),(1055,1157564209166024768),(1056,1157562001754161216),(1057,495453140528439366),(1058,977386680309416000),(1059,119305065365528),(1060,119305065463832),(1061,1148557007965921468),(1062,9372026914934182633559),(1063,192970331111500),(1064,38388006895679902000357401),(1065,83018967064646),(1066,1148557007965921461),(1067,9076883578784056729766),(1068,140204713124056),(1069,54432134520902),(1070,977386682524008512),(1071,1108012517094514854),(1072,1040449725516685462),(1073,69827377872990),(1074,572017632124526614),(1075,118210855846020),(1076,1013428677710069965),(1077,1144033612632408160),(1078,1026904284635766837),(1079,69827377872958),(1080,1153061709319864508),(1081,120960776315027),(1082,572024229194113079),(1083,572025878461554743),(1084,1148557008301686972),(1085,8412724170455587283040),(1086,10805780544),(1087,972861642218995776),(1088,102266729513125),(1089,12953534641),(1090,1153054008711544992),(1091,1153060609002840217),(1092,105007722922016),(1093,2555821323262962288069097571147801),(1094,5132068656567198261872026636910624),(1095,16711876791),(1096,9445872508951536083125),(1097,3320765255823988736044),(1098,1148550412171165868),(1099,136904298913985),(1100,9408852905718818726041),(1101,12617949331),(1102,140200551833781),(1103,1107986125593690175),(1104,9445872513898734166197),(1105,120960709206169),(1106,2109620692289712716710386317246500),(1107,140204712665269),(1108,9408947463717465219244),(1109,9445872497403912134830),(1110,572019281996005438),(1111,139102718173394),(1112,121510666346702),(1113,14832804046),(1114,12617965749),(1115,118761014739080),(1116,105015844151461),(1117,9445872508950931939516),(1118,1153060609002676412),(1119,14497259725),(1120,8855464059666629992472),(1121,127005875159172),(1122,130857387475127),(1123,16980041909),(1124,140200551833772),(1125,8117526766917590098084),(1126,1031445275242627253),(1127,17114833145),(1128,9297843613625530097688),(1129,7895931627206777421888),(1130,132504104501384),(1131,10805780576),(1132,1139543209829433504),(1133,69825498669118),(1134,116010759012502),(1135,1139534415481462938),(1136,77380587521269540660576461),(1137,1026919681288339541),(1138,16980353230),(1139,140204444393665),(1140,15503589511),(1141,10805780496),(1142,1144045712428294318),(1143,77379554463061318557016224),(1144,8523287566048020906046),(1145,132502762324104),(1146,106115020202120),(1147,1153054008711561376),(1148,1153060609002700973),(1149,572008835561537558),(1150,118207768879236),(1151,118760209064072),(1152,968374537145335958),(1153,100615582834820),(1154,572010484829126688),(1155,132504104517768),(1156,132502896541832),(1157,1153060605781213337),(1158,69827377725500),(1159,571992890495352870),(1160,9482761486902056362120),(1161,125909249728676),(1162,16712122581),(1163,201766424133708),(1164,33854018585810625662386222),(1165,572008834085085206),(1166,8892267480221696008334),(1167,16711999704),(1168,9445881522749001547998),(1169,255042852133805447216663412740),(1170,9298240002969432588484),(1171,15906218120),(1172,1135039063399170184),(1173,139100905971886),(1174,117112082825309),(1175,67623992074276),(1176,32989040255012),(1177,3689754181594427990020),(1178,37783101313563761207377956),(1179,132502896312455),(1180,572010484829143110),(1181,1139536614974398660),(1182,571992890495336480),(1183,34088551882790),(1184,16980091054),(1185,30240126844950),(1186,37783101295547713162223684),(1187,9224412492627606724791),(1188,725163660230271057),(1189,100617327837351),(1190,51682885673030),(1191,69827377856604),(1192,571992890495377446),(1193,9335160511064878760114),(1194,17181909223),(1195,8486515684436188381248),(1196,436900847075991577),(1197,8855464076159572877366),(1198,1153054011731607725),(1199,423386197419933718),(1200,140204578291884),(1201,1139532216055480524),(1202,4685909891719534927897),(1203,563017031214440493),(1204,114905475416096),(1205,8449626689443103457372),(1206,4686035998007666155573),(1207,2140029502323630850052),(1208,508960090381033489),(1209,1153027620096827559),(1210,1842020082055045173),(1211,201764276387884),(1212,563017029805252677),(1213,16711999701),(1214,9445881516151260635312),(1215,103366375415972),(1216,127006076666023),(1217,866587045224723684386174132279),(1218,563017031214735452),(1219,869299194304921745),(1220,9224480046622017282195),(1221,9408965512754617892927),(1222,37783101313563761207640132),(1223,141303956250688),(1224,140754200305817),(1225,563000536661000252),(1226,105559626096665),(1227,1157562001888608368),(1228,864796144030826669),(1229,141304224751742),(1230,12148162733),(1231,139104933036273),(1232,139104933036225),(1233,103366241058867),(1234,1139536611954163848),(1235,69825297104947),(1236,117112149426308),(1237,12148162734),(1238,16980025508),(1239,572010484829167686),(1240,609126650398519927660924878935),(1241,572025879736918108),(1242,391859901523484697),(1243,391851654179504150),(1244,1031448573777313925),(1245,391851654179504153),(1246,9224480046622218576019),(1247,572010485164728352),(1248,628937015646912957381935808659),(1249,16712122521),(1250,1148554809681133743),(1251,17181909145),(1252,33854018585804027250196524),(1253,495453140528291910),(1254,563017031214342189),(1255,53199193175658590463164552),(1256,84122438541446),(1257,15100805273),(1258,16711418009),(1259,4058752127208035762198),(1260,563000534983155748),(1261,1153060604975915181),(1262,572024230469492830),(1263,1153058410315129045),(1264,136905372786913),(1265,117657945956485),(1266,1148549312122667180),(1267,1040455223679320279),(1268,972895730301067411),(1269,118209782145156),(1270,9445881516150320717996),(1271,16712122593),(1272,1153045212618424494),(1273,1139541013222080686),(1274,815220259279306789),(1275,42208120912556818846592187533595189380),(1276,38387490413869084560539692),(1277,468430991934283783),(1278,9445746397715736690781),(1279,1071983720276615343),(1280,572019281996062758),(1281,7969808689242353901701),(1282,1148550409084117152),(1283,5172640919437247721031143905239172),(1284,127005875159187),(1285,9445746396616225038496),(1286,9445872500154570481824),(1287,9445696852070775922783),(1288,9076870067985174544455),(1289,69822476669742844266422359),(1290,105011884302430),(1291,4612194982366663966756),(1292,136905372737752),(1293,16845865141),(1294,140754468642997),(1295,1139543209829392544),(1296,1108012517094113351),(1297,1040435979809603759),(1298,1148544911525994674),(1299,103366240837765),(1300,9445872513900143747260),(1301,1035945576267300947),(1302,1108012517093875847),(1303,1040445326530584712),(1304,124807187701924),(1305,140203236565127),(1306,15235195044),(1307,118211795779737),(1308,1153054011731746992),(1309,9408852906269715513494),(1310,127008761372838),(1311,1040432131183132807),(1312,9372053980518184034454),(1313,125906229543045),(1314,1108016912255041711),(1315,633902378470167539337880051891),(1316,1107986125795221654),(1317,1040435979809628310),(1318,1040450275138142343),(1319,9408852906269715611798),(1320,55313890842610679671480414),(1321,633902378470275642222282490038),(1322,4685981960860727042096),(1323,544992186539229222),(1324,1148550411634352305),(1325,1139541013222342862),(1326,140204712829121),(1327,1139534415280120018),(1328,139101174472878),(1329,508942496181780497),(1330,17181909217),(1331,12282404997),(1332,725163660230271068),(1333,10201243701),(1334,17181909175),(1335,16712081633),(1336,16577429685),(1337,16711999713),(1338,8855464075059792781364),(1339,9372026978707803414633),(1340,8855464076159304409142),(1341,1080990362527146085),(1342,100616522317956),(1343,77380144799411771899838671),(1344,9408924968811891458255),(1345,9445872508951536042180),(1346,9445881489758954578080),(1347,1153060605781270688),(1348,9261305965378909757502),(1349,98410451886102),(1350,1747442840008957956),(1351,4612172464368527310884),(1352,1080994217999302821),(1353,1080994217999442085),(1354,77380587620358628872519861),(1355,9445881522749001416894),(1356,1787959290313760772),(1357,1837530776884428881),(1358,37782953708079374922121269),(1359,118208238657686),(1360,47832917008403),(1361,572010485097603104),(1362,633902378470248625024578281678),(1363,106115690905654),(1364,1080994217999442092),(1365,1148540514956067020),(1366,391851654649405465),(1367,1153060607593251003),(1368,2361467000100808409132),(1369,9445872513899875115196),(1370,1148536666665402575),(1371,572019281996062790),(1372,69822679752751),(1373,77078356129421226556498138),(1374,508960089911697440),(1375,633891798266001797567702925336),(1376,12953329680),(1377,563003285440167968),(1378,572025879736918076),(1379,2361457992901419450412),(1380,37783101295547713162223652),(1381,4648867771589467684908),(1382,4648867771589669011500),(1383,14765711573),(1384,68725651243067),(1385,9408965508355497582782),(1386,69827176046639),(1387,69825296998447),(1388,1148557009039663292),(1389,139103590326425),(1390,1026919682899542182),(1391,1040453574210543826),(1392,9408979023553701462238),(1393,9445881516151260635309),(1394,1139542110049312935),(1395,12080840789),(1396,30239858483222),(1397,3763487110843433541638),(1398,125907034873992),(1399,563007134804648013),(1400,68725651284027),(1401,563007134804615245),(1402,468430992873758767),(1403,544994935452770340),(1404,3837386691975785865248),(1405,9335052406529261830196),(1406,9445881516150924902576),(1407,486445941273698372),(1408,1139516820879220909),(1409,1513271053555212304),(1410,9482446177196128600118),(1411,468429892825489444),(1412,307037240588845604125068541956),(1413,139104395731097),(1414,69825297129531),(1415,869299194305052817),(1416,1108016365720871127),(1417,1148550411634622679),(1418,544992186538844167),(1419,423386199433338905),(1420,1153060609606778989),(1421,572024229395554336),(1422,572025876515348512),(1423,5172638446277990141194655717916862),(1424,127008023158934),(1425,105011884277854),(1426,972895727079120967),(1427,16980418741),(1428,69826370846779),(1429,77380661434359820882550991),(1430,1148557009375207605),(1431,96218408689800),(1432,1148557009375428796),(1433,68725181653069),(1434,33853944789827131569438764),(1435,179776191578188),(1436,49872802254085820120834133),(1437,1148550411634647206),(1438,571992890025566240),(1439,1148557009375109293),(1440,14757962747159199006766),(1441,9408947493957323702462),(1442,633902378359595182179548192902),(1443,4612231016111485501508),(1444,50583642480708),(1445,9408947495606255362220),(1446,12953510069),(1447,131400163344478),(1448,1040450275608494216),(1449,16175022289),(1450,9445872508951535780027),(1451,38388006931716396070641746),(1452,1108018014988058799),(1453,1824027674583752780),(1454,1783495277937418316),(1455,441403896880578610),(1456,4612194982366664065072),(1457,563003286044188704),(1458,563003284902903825),(1459,436895898266763281),(1460,16845807780),(1461,9297978721614351212598),(1462,12953493668),(1463,119861197504711),(1464,68726725247067),(1465,563012080190726176),(1466,8412688191692588777604),(1467,118761216065669),(1468,8412688191693260423366),(1469,391858251249393671),(1470,1153060609606459485),(1471,999917878961954951),(1472,8523395679932774531204),(1473,9445881522748665798861),(1474,140204444623064),(1475,136903963377877),(1476,1144046262788169902),(1477,31435871794158843363450912),(1478,1468220762757849127),(1479,33853944789819434383802372),(1480,4132561619851005173821),(1481,68726255427661),(1482,463906499438460975),(1483,2089231806845254059076751080964100),(1484,468430992672694351),(1485,98414478770258),(1486,12148162597),(1487,292766964148076561),(1488,1107989974220161199),(1489,130300517253180),(1490,1148538315999994054),(1492,563017030878896181),(1493,123709890928846),(1494,1992356458997280194564),(1495,136905372664001),(1496,17181909205),(1497,571992890830938144),(1498,9445746397715736682656),(1499,572025879736934494),(1500,1139547611433017559),(1501,1035950524204638342),(1502,4612194985665400447024),(1504,9445881522748464226476),(1505,9335178533710866424028),(1506,1139534415280120004),(1507,9445872513900143747292),(1508,37783101295547711215902773),(1509,9445818459157528420528),(1510,74357129233564152391721113),(1511,9408979019154983493822),(1512,1139547611097399511),(1513,4169450606599229276177),(1514,84122438541444),(1515,69217681632951267649822802),(1516,1085473625350406279),(1517,118757994471559),(1518,15369535669),(1519,3689691126247949647876),(1520,1085493419445756077),(1521,8486529173794392449040),(1522,129757876101316),(1523,572019281391935567),(1524,1842020078028251140),(1525,2040023),(1526,9445881505702342967468),(1527,1031448024491663570),(1528,123709823836373),(1529,9445872506202488479932),(1530,1153054011597529264),(1531,508966138433806372),(1532,563003285842878496),(1533,563000535318634528),(1534,9445818456959444320409),(1535,108314513285254),(1536,8117526774614171492486),(1537,9445818456959444811991),(1538,120960776315013),(1539,76473450434700800018350225),(1540,1108016365720846543),(1541,140203236540623),(1542,15369470133),(1543,9445881521099398504670),(1544,125906229526694),(1545,8449581677640984625285),(1546,8523368657784919343254),(1547,1153060608667254977),(1549,14496768150),(1550,125908578640082),(1551,1139548160517644476),(1552,1148557008569901229),(1553,1787984030600568836),(1554,633902378470275643323539177662),(1555,127008962683044),(1556,1139548161390158005),(1557,9076770979996205965462),(1558,87971199107217),(1559,562985691710398496),(1560,1076417492459208774),(1561,9445746397716005126337),(1562,136905372737751),(1563,1139543212245663908),(1564,1153054011731607697),(1565,4686035998007800373303),(1566,12953493657),(1567,139102651064473),(1568,1085486271345229960),(1569,596756015677219643141009768580),(1570,1108016365720846471),(1571,1148557006153941085),(1572,549493036112338997),(1573,8302034753247350726816),(1574,125908578640019),(1575,572025879736934462),(1576,140204712665248),(1577,1153054011597390017),(1579,125908847100117),(1580,77380144857966262831538351),(1581,127008962543780),(1582,571992890830938160),(1583,1153061706366836926),(1584,118761216065689),(1585,1153060608667254995),(1586,9445872495206566863053),(1587,130857387614374),(1588,571992890495352854),(1589,571992890495377430),(1590,4685864843627626668057),(1591,1135039063399170237),(1592,127008022667411),(1593,1148557009375502517),(1594,1153061708514320560),(1595,1153054011597381808),(1596,846764701211828357),(1597,11812503591),(1598,129757741613093),(1599,9445818463005751771311),(1600,127004599976071),(1601,563003285440184388),(1602,9076798003793396162710),(1603,1085491219751534728),(1604,127005875273864),(1605,1148557009375502556),(1606,13503584177088541343783),(1607,1148524020133838998),(1608,118761216049305),(1609,9335065929974743187652),(1610,1148557009039925461),(1611,127005875388566),(1612,972885831676248197),(1613,136903493345433),(1614,1108010315185176726),(1615,118757994471574),(1616,123705796796566),(1617,15369429173),(1618,1144046262788145329),(1620,9445872508952005894364),(1621,132506654728328),(1622,1040435979809603750),(1623,16711999641),(1624,47834460635158),(1625,563009333223759925),(1626,1148548762367180998),(1628,1148550411634393254),(1629,38386715538020300621275180),(1630,140200014872726),(1631,127008962560183),(1632,4612194982366664212548),(1633,79171347292193),(1634,83569393803297),(1635,224855832567814),(1636,563003285440069692),(1637,15101280465),(1638,423386197889835033),(1639,9445872513898734149806),(1640,563017029805056045),(1641,117108727029896),(1642,14295498905),(1643,130303739084936),(1644,1153060608667312321),(1645,563000534513369133),(1646,391858251249369095),(1647,1468229559052197894),(1648,4685909891719199383574),(1649,17114800353),(1651,3006791),(1652,15369691349),(1653,1148557009375518910),(1654,76473781971626089083576337),(1655,27204004159657838140555282),(1656,99517614891174),(1657,1040429932092973222),(1658,572025879535558743),(1659,17114800321),(1660,960679253549839124742575448108),(1661,6678284366765666115676),(1662,125907034923189),(1663,423386198426525721),(1664,125908847075538),(1665,140754200305877),(1666,1108012517094113415),(1667,1031448573509214404),(1668,1107989974488637606),(1669,8855504633851362640032),(1671,1153060609606721724),(1672,77078356160951919358492861),(1673,9445746396616225054880),(1675,12839492372788973043793),(1676,4685909894469454929945),(1677,4685909891720273322016),(1678,114905475432480),(1679,9445872508951267483824),(1680,139104395829441),(1681,125908376821907),(1682,140204444623079),(1683,544996034964398118),(1684,1837521980522930254),(1685,1080994217999040653),(1686,77380587588826833874288800),(1687,9408979023553500029150),(1688,140754468692149),(1689,47833453633555),(1691,33539064520742),(1692,9408979012556504359090),(1693,9445872508950931742893),(1694,139103322218702),(1695,9445818456959444811989),(1697,423386199231766547),(1698,100616321048711),(1699,4649011904371877331020),(1700,990909030104359109),(1701,2535548814157015163209898149330948),(1702,47832447107091),(1703,563017029335531597),(1704,1324114369768120326),(1705,972895727750684819),(1706,391843407640846340),(1707,139652338819167),(1708,1148544911861473446),(1709,53332421533776),(1710,508963937866604583),(1711,1148541615004565708),(1712,292766964148019217),(1713,999917878961823879),(1714,2292169807269803029477903456124964),(1715,69826371084375),(1716,572017629976780822),(1717,3763487110841554223108),(1718,38386900045993434027507756),(1719,124809335447748),(1720,53332622811168),(1721,9482747966750479745108),(1722,83019436843090),(1723,3763342978061292322820),(1724,8486529194685113376822),(1725,191870819483724),(1726,37480131907821365780660300),(1727,1992455546985175367684),(1728,139104932995255),(1729,81073589989720068),(1730,161079661477892),(1731,140754199494710),(1732,2140065532221906542598),(1733,16711868599),(1734,572017632325853246),(1735,136905774579814),(1736,131406606581964),(1737,122610379243724),(1738,572013781216305199),(1739,999917878961954963),(1740,9799016582),(1741,11812520069),(1742,8191327264454791602311),(1743,3542193746401240399948),(1744,9445800424966601416864),(1746,4686022496006420889679),(1747,10847144930335655092230),(1749,1783478785128718412),(1750,13503521126143398363185),(1751,720660059327750229),(1752,77078245480485829779841196),(1753,120960574849177),(1754,120960574496901),(1755,391847256133115929),(1756,130857387729079),(1757,3763541157889266212870),(1759,4686036006804967432240),(1760,309519165997544756920166334510),(1761,4685972946511357853718),(1762,9445881521099197178046),(1763,130857387212871),(1764,423386197419933721),(1765,4827785482278566801817606686490711),(1766,391843405828792327),(1767,549493036447842323),(1768,423386199232012307),(1769,121502545084448),(1770,7969961814378463568008),(1771,4685909891719199383577),(1772,572008833883758630),(1773,1107989974220185766),(1774,160532187676709),(1775,468429893160902701),(1776,436884902143983641),(1777,2140056525022651785220),(1778,68726725238869),(1779,135802303979684),(1780,1062975419295604903),(1781,279808000370424894123485380652),(1782,69827377856572),(1783,563012082741321764),(1784,4686036006804967137335),(1785,2576175538225075449395465706487852),(1786,34156176249234388490338350),(1787,2089231806845364757556692634509316),(1788,255033179546553315131432206361),(1789,68723436593188),(1790,572024229798330447),(1791,572024229798355023),(1792,122408203811973330150506500),(1793,1819482839713095684),(1794,68725584339012),(1796,166076074051985657719832796263996966715396),(1797,69826370871355),(1798,1842033274382549031),(1799,8302034753247350358161),(1800,68726725271643),(1801,127006345191602),(1802,15053106176229332729888),(1803,68726724976693),(1804,27203708975711765798461486),(1805,508967238012370989),(1806,4612122903329531928601),(1807,224855832338438),(1808,9445746397716004733073),(1809,3763397025106856566790),(1811,105007723020320),(1812,4612235519711716900941),(1813,864774697043623989),(1814,1010196855158192875277879296077),(1815,1819524072808636460),(1816,563017029469773901),(1817,139104060448961),(1818,1062975419496824969),(1819,91813382119446),(1820,554003234286264358),(1821,4685981958661636603942),(1822,240189082819664412155060797484),(1823,15052980065543490486348),(1824,14610114074992051601452),(1825,468430992672546863),(1827,1787975784867184646),(1828,508963938873499696),(1829,508942496181723153),(1830,9408979023552627589310),(1831,463918595878076423),(1832,123616465476733266517180420),(1834,1139548160853287093),(1835,572025878461669447),(1836,572025877991931983),(1840,98531217857769513719308294),(1841,68725584339004),(1843,563017030409134125),(1844,77380661434346623454380213),(1846,14462814842529937571886),(1848,68726725025851),(1849,12953329760),(1850,4501469469831491633191),(1851,572024230267854903),(1853,4685936904520669257750),(1854,562996688169050163),(1858,436899746759057433),(1861,9445872508951535943856),(1862,441397847553171511),(1863,9076838540037124972679),(1864,106115691372716),(1865,9076667379610442629270),(1866,1837538475210555468),(1868,69825297096763),(1869,9408695262138332397718),(1870,1139514621787897910),(1871,1783494178157273166),(1872,1139536064882180192),(1873,1139543212245418148),(1875,68726725247027),(1879,139105066926284),(1880,1157564208629153856),(1881,1819489987679658030),(1884,9445881521099398504638),(1886,125905893957768),(1889,1153027620096893088),(1890,14905261980171605827628),(1892,563003834994483255),(1894,243207575561093124),(1895,450409445995413573),(1898,819738700769837109),(1900,1153061705292939424),(1901,1008912431550595168),(1907,819754098429173814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720998,get4 s2720998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5aa5d3c05b17a9 0x88a5dfc00d00b6 0xbdc1974c1984fe 0xc5419c8c4298ab) (w 0x7845ba8169008a 0x87c32d827f025a 0x19c38b88ff043a 0x329e2d2821e9887)) (q (w 0xddc62a4cb79386 0x310a62acb750672 0x16d42db85d31222 0x19c20f85a10b4a) (w 0xf941ef83cd1386 0x339614788ac9887 0x29c2686c4930951 0x4bc4d24d158506))) (q (q (w 0xc540218c1a934b 0x32dc0968b7518aa 0x19c20f8caf134a 0xf7c1e68c4318ab) (w 0x37c43e14c4387ca 0x32de32686510ff6 0x17ca69ac53d19e9 0x12dc6604d41816a)) (q (w 0x368e56a873e9983 0x35aa6d4ce1f066d 0x8bc3318dbd806a 0x285c1e78a8e9c0f) (w 0x389616f84ce951f 0x174a722ce1f066e 0xa0c50d4e538c82 0x46c63d4a1b9852)))) (q (q (q (w 0x2ef45fb84ef0392 0x1ddc29e84b70a22 0x1dcc3bd877d0eea 0x14445ce8a8e977b) (w 0x26404f8e08951f 0x1ed42eb853d076a 0x1e343dc87b10f76 0x29943218c43177a)) (q (w 0xf946718a7314de 0x393c7224b9d820a 0x1f1c43b847b08f2 0x12dc05a83b51016) (w 0x11ec23c8d649853 0x2d41478b29103a 0x37bc13f81a31082 0x87408d8c290a7a))) (q (q (w 0x29bc24a84b7043e 0x190c32889ef0b4a 0x46c5fb41a394ca 0x329a614c21f1083) (w 0x204c40685111082 0x27bc5378ce30346 0x1ffa0d1ca650c86 0x2e740d18801196e)) (q (w 0x29943218bbd0f1a 0x310c6718a7314de 0x15c64041a387ca 0x2ef66218764973b) (w 0x24ac57281bb02c5 0x18e51a822300c6 0x2e2419c82f70651 0xc3427e81bb194a))))) (q (q (q (q (w 0x2b9602b815111d2 0x11043d889850f69 0x9d45384b898bae 0x21443d4864f0b9a) (w 0x21463dc87af1712 0x2e26655831d16b1 0x87411182071101 0x247a621c27f1103)) (q (w 0x13f263dc5b71712 0x544474830d0b02 0x2d42f987889903 0x68c1f2810510a2) (w 0x2ce40b54851977a 0x1d540328c4303be 0x1ed43d480ff0cd2 0x1eec22086350c72))) (q (q (w 0x1e243dc87b11b0e 0xf940d18bbd10a2 0x393c3334b39820a 0x17f2653c51b1b56) (w 0x46c7124cb78882 0x95c12f82231126 0x2fe46538cb704a6 0xed422084a108e6)) (q (w 0x380c7224ca7896e 0x329c0b68e4f0cda 0x2fe404f8099096e 0xed422084a108e6) (w 0x2a3a653c0b501fe 0x196c4e2878f0b5e 0x310c2e682b318f6 0x2ce46538d8f0f1a)))) (q (q (q (w 0x68c5de88510f12 0xfb24e2c78b07ca 0x1e4a547c47305f6 0x33dc3c149c5938a) (w 0xf9442889c50f2a 0xa0c545821c90a3 0x27163d780b5051e 0x2714545c47507ed)) (q (w 0x2ce601580d6938b 0x31ee2db899f15c9 0x2a3c3b18d290cd1 0x265c70f880903be) (w 0x9402b8c7b02d2 0x29c400681490b9a 0xa0c40c889b1886 0x3fc46785ef079a))) (q (q (w 0x27143dd87f7016a 0x133430249c5919e 0x1fbc2cf8de7096e 0x1f044aa85cd04ee) (w 0x26fa266c7ed107e 0x181c442843701f2 0x19142e6859f152a 0x11d458b87a904ee)) (q (w 0x233c4e284cd0f2a 0x4140d18bbd10a2 0xbac637410587ca 0x379c26d81a389b2) (w 0x4bc4f78a6f0b42 0x20fe23a881a899b 0x2f7451a83211221 0x21462e685d1025e)))))) (q (q (q (q (q (w 0x24462a0813f09dd 0x21424e2c5171b81 0xf94097821f0b4a 0x190c5324851820a) (w 0x1d363a6800c93df 0x1dfc0828b2710a1 0x2ef613e879890a3 0x15e25eec1af0c31)) (q (w 0x2862653c57d06d2 0x2464c4cb7883a 0x149c17584de8013 0x361e25d8c369acb) (w 0x156c0b481bd0c4d 0x39a4137892b0e46 0x1e0c13b8a709b1f 0x156c41e4dc1933e))) (q (q (w 0x17bc13889410e46 0xa44384483d8ada 0x2f241e78cb28e13 0x73439f4e038a22) (w 0xcbc1bb83148e7f 0x14ec27e4e098656 0x39165f483369c4b 0x8c09882f109bd)) (q (w 0x136a011c13105e2 0x4041cb4e4f8b42 0x8b41b58dbc9cb7 0x36f61da83eb103a) (w 0x36ac4a68cdf093d 0x397e2da89c29cbb 0x325c119861f1055 0x4043344c97829e)))) (q (q (q (w 0x399601484f08cd3 0x5624e1c5bb1385 0x39a60b58167036e 0x15ea735c13b0459) (w 0x10f44494e6f8392 0x6ac5664e79888a 0x36dc73fc22d159b 0x3a0e08589d49d03)) (q (w 0xb2e44182cb1a11 0xea40e888ef0249 0x3986730849e91df 0x3a1e07d81d50585) (w 0x1e02744ccb70ec9 0x271c3b24e97816a 0x42c13482da9d4b 0xa1c6db87809d53))) (q (q (w 0x1cb418e81689d57 0xbf44914ead829e 0x3ad60a0896e9247 0x15ea712c2f91c49) (w 0x27944154eb78722 0x298a4f2ccad0416 0x77c0bd4a638202 0x187427583509d77)) (q (w 0x38ba1a8c951135e 0xdec19f4ebf8cda 0x1fcc4248a0c9d83 0x2f4e0ea8bd29d8f) (w 0x3b12042c46b0109 0x7744554ec58512 0x242e485827d1157 0x7c42968e9105a5))))) (q (q (q (q (w 0x1e962f287a49d97 0x1e02768c06502d5 0x74c6c44ed394da 0x29b44aa87b29daf) (w 0x3b7e69e8cce9dbb 0x1e52770c9410c0d 0x15c6cc4ee38b6a 0xfa40558a509b33)) (q (w 0x3086610829e94a3 0x17943118383152d 0x3ba62aa84fc9dcb 0x1e0a775c52d053d) (w 0x19147524eed9342 0x9dc6e08a949d4b 0x2843bf8dc18c8a 0x3bbe7768ea5097e))) (q (q (w 0x3a92348c2770d21 0x37043cf4ea58142 0x3704348877e9b83 0x3bb47778ea50b4a) (w 0x15542c646918f06 0x364e1ae8d929b83 0x1e421f2c69107c9 0x3bac2c346918d22)) (q (w 0x3a9652c855319d6 0x136a485c4631215 0xb4a09bc2f1026e 0x331c3764eed83ba) (w 0x181a730c3b51cc2 0x36ec1b686170baa 0x398421b843f0872 0x11d449c881d0066)))) (q (q (q (w 0x31dc19f4e61876a 0x135c2f381ed05d6 0x3bbe033816898ef 0x82c6564ef1829e) (w 0x398448587889de7 0x220c0b44e618eca 0x260477bc0671deb 0x398477cc27b04d6)) (q (w 0x169c63b4e618eca 0x2d562928a2916aa 0x2f3a63bce610f19 0x3a943ca4bcf8ac2) (w 0x1e3c285878a9cc3 0x1fc428587ec9df7 0x2a5c2188c249dfb 0x2a5e2de8c211096))) (q (q (w 0x3bfe1ef84950f2a 0x2a5a485c90b0fed 0x242c54bcc510232 0x39841ef8efb1dfe) (w 0x3bfe2b084fa9217 0x31dc3c68ef91215 0x242e34883e50eca 0x31de4df84370fe9)) (q (w 0xcfc2f4844f1141 0x23e42aa855702f6 0x1dc41d48d1f1472 0x7c444280f918ee) (w 0xac4103821c98ef 0x31dc77880671956 0x1834485877f05a6 0x4bc6c342b183e2))))))) (q (q (q (q (q (q (w 0x220c4c0816298ef 0x12ec67e812f095e 0xac43bf8efb19fb 0xac61f2890b0d22) (w 0x9dc4c08ef70ecd 0x242c158827b04d6 0x2a5c53a426b8f1a 0x229c53b42b18f4e)) (q (w 0xf7c73082b119fa 0x2cb453d87f88563 0x2a5e40487a115b6 0x1d9454b8ef90561) (w 0x1a441f2890b04d6 0xbc40988c5a84d7 0x1e2423a8dae8563 0x1e521f2c64b0216))) (q (q (w 0x9ac3b283e50c66 0xf96324878e84d7 0x1dca485c1bb0acd 0x1e2a54bc77716aa) (w 0xf943c78c5b96aa 0x1a4400285090a0e 0x14943d8426b84d6 0x9ae13e826a87cb)) (q (w 0x32b26c3c30509f9 0x8140a78b011d22 0x9ec14f8bce9b5f 0x2c04748427b94c2) (w 0x2f3e1d48e8a9603 0x1e047658bf50f11 0xb5a730cb1703e2 0x39843c748ab9156)))) (q (q (q (w 0x28e43f743f787ee 0x5ec4b981c510ae 0x87409385af040e 0x7c41698a710446) (w 0x25ce74b881c90af 0x1e840c782a11dd9 0x34c05088e31dce 0x14242858b171cc3)) (q (w 0x3a2e306856d000a 0x29e2543ce73150d 0x1fe2776c81719fa 0x3a2c77680871b5e) (w 0x1428585090ada 0xb4a1fbc3f7162e 0x3a2e0f88b17154e 0x1ed2778cb551001))) (q (q (w 0x3a2c40687a5162e 0x364a745c0d307be 0x212c43886251dca 0x29e42f285bd1842) (w 0x39826c9c7bb102e 0xf7c58b8d930f4a 0x142c284856d01a6 0x20226c9c0051d16)) (q (w 0x1e9467eca7719fa 0xf7c6c98b171dda 0x3a2c284856d01a6 0x2bea1fbc3f7000a) (w 0xfdc23684750142 0x141c23a88568f4b 0xfdc62d87a5000a 0x3a843fa4afb8f1e))))) (q (q (q (q (w 0x21c3c547f5981a 0x1fd43d24c0d9dda 0x11d40028afb0a16 0x1b4c13547a587ee) (w 0x2cb420588568feb 0x215c453880c90af 0x215e00285070a16 0x33f257dcb2d1de1)) (q (w 0x229c596c80d0a12 0x1fd4002885715f6 0x9ac34883f70f4a 0x1e960a38adc87ef) (w 0x1e3a1fbc27d07ed 0xb3a3fac0050a16 0x215e0698b1708ea 0xc34006820d0469))) (q (q (w 0x32fc2e2814f0542 0x1e84453c2b1031e 0x17fc4718ee70a12 0x215c00280d30142) (w 0x1924348826b0fea 0x17fe1fb86330c96 0x36bc23a8b171609 0x17bc2858a7b0fe2)) (q (w 0x1924348800504d6 0x215e2ff83f70c96 0x238e58b84751db5 0x2b763fd85090ff1) (w 0x17fc42b88e31819 0x1924348800504d6 0x1e9a42bc3f70c96 0x141358b2d0142)))) (q (q (q (w 0xfdc31986490d22 0x17fc13b885684d7 0x3ba2135c78304d6 0x14b457143f7860a) (w 0x5ec4c08efe8bff 0xbac49d46918b7a 0x238e1cd8dc090af 0x3249dc43707a1)) (q (w 0x7dc6de4ae39902 0x2cb6296817a95f7 0x161a604c5551811 0x156c5e04c0d836e) (w 0x3032142c941050a 0x4ec7124c0d8382 0xcfc1bc85849903 0x11ac22b8a530ab6))) (q (q (w 0x14943dd894104e2 0x294e2b08bc084e3 0x27ca67ec66d1d65 0xd5c3a349f38bd2) (w 0x181c4f9860a9b27 0x364c30149f39282 0x37060e68eb29b27 0x37aa4f9c46313e5)) (q (w 0x1c41b04deb8a7e 0x14c4175846b074a 0xd866af84ac80e3 0x2ee21d2c40113cd) (w 0x170c588446b8b72 0x279e3188b2a8a63 0x11a588c6471a3d 0x191c44340478812)))))) (q (q (q (q (q (w 0x28be0328a2e910f 0x1482595c647179d 0x142452a45218306 0x2ee62e08db094ab) (w 0x183a1fcc5c307f1 0x18bc2c5460f8226 0x13364f784cc8b17 0x3a92477c41b11dd)) (q (w 0x18bc1424bcf8c7a 0x291e1028a46850b 0x369a68fc6491d95 0xa4c5944da78006) (w 0x21603280849b63 0x27da41ec62f1079 0xee46a549f78836 0x3986141889a9a97))) (q (q (w 0xd6c19089370a69 0x66c103817b07ae 0x16c41ed84d51802 0x11a410e85ab0c12) (w 0x340a49bc2830446 0xa0c41e4c018c86 0x33ee2858cfa907b 0x482745c5b7133d)) (q (w 0x17a45964d859b0a 0x2504305c6070c16 0xe6c2ae858c965b 0x181c45e8eae9d43) (w 0x15c4d28ae49d4b 0xa0c7308819001a 0x3b2e28288509d5f 0x153276dc3070651)))) (q (q (q (w 0x2acc4384ce799ce 0x15464bb85509567 0x281e50380090249 0x2ed21b0cd1306c1) (w 0xd861b08d3d0916 0x1fce3f986311d8e 0x26092800913ed 0x381a4fbcadb140d)) (q (w 0x2a841da809f016a 0xc417e84f4940f 0x266c4e344f5975a 0x17cc46b499b95ce) (w 0x38405589d51336 0x17ce573841f00ce 0x267a4cdc8c70f75 0x231c3da49d59a2a))) (q (q (w 0x345646385f2975b 0x1ecc0978ecb0f61 0x34541418eaf0446 0x8441e689d5175a) (w 0x17ca5d6c5f3119e 0x141440449d593aa 0x340978ae51002 0x398442888190446)) (q (w 0x8441e6880d0506 0x1fc2572c5f3119e 0x3268ac7771a82 0x4b4730812f18f6) (w 0xf346a0877500c6 0x1fba031c5f3119e 0x2b941e680631d5e 0x2eb44ea85f3119e))))) (q (q (q (q (w 0x1fb46a0877280c7 0x31ec282810498f7 0x2b9468a8063164e 0x2eb42f9821113aa) (w 0xf341ef8c5480c7 0x17ca031c0630be6 0x18e3c880631436 0x24ac391814702d1)) (q (w 0x1aea082c8b504de 0x2202137c1d3039a 0x27dc00445f39256 0xfa434389388013) (w 0x1872343c3b508ea 0x11d449c8dd91902 0x179c604833e93ab 0x24ec30449f78b3e))) (q (q (w 0x8c465a493b8a4a 0xa3c4ea423188da 0x16842d782369437 0xed450d868695cb) (w 0xbe442986de964f 0x54c4ff84ff038a 0x3236fc4bb0b8a 0x11ec50349ff861a)) (q (w 0x17fc4644a07962e 0x1a422ffc62f19d6 0x303a297c7230a5e 0x179431785530462) (w 0x35aa118c3b50f2a 0x1244044801906c6 0x333c21b843107a2 0xf9c17c803316b2)))) (q (q (q (w 0x33ac607846d07d2 0x16842d387950c5e 0x13841da83df0462 0x10c617c8cb08463) (w 0xf9c17c8b591dbd 0x303c2de89e708da 0x191c3ca85e519d6 0x2022118c3b50462)) (q (w 0x1e82248c8010a0e 0x1e323cfc79f0a0e 0x1e2c4f3c0050a0e 0x1fba118c0630462) (w 0xa1c30e487b90f6 0x13f42d7853b047a 0xfa417c80ab09fe 0x8f623a85c51272))) (q (q (w 0x1e763cb8a1b0f39 0x2eb63bf8b270f11 0x27f2604c26b0462 0xb741f383d108da) (w 0x106c0e8812505f2 0xed41d480a10eca 0x3024323877f13fb 0x24e427289509813)) (q (w 0xed43fc87ed0d0e 0x30243cf89e7000a 0x18c1358231000a 0x8c432389fc8463) (w 0x18c0028c090f3e 0x10dc64587948463 0x135c16e83b507a2 0x279e11885250976)))))))) (q (q (q (q (q (q (q (w 0x279a461c9031185 0x32a24f3c26b175a 0x279c323852508c6 0x25d469449e78462) (w 0x322c40487bb102a 0x8c41da83d1086e 0x28c67e49fd93ce 0x2dec5ca82190136)) (q (w 0xed440487bb03f2 0x94c4988270975b 0x2eb43178c8b10e2 0x3a8c26b811b0b42) (w 0x149415989fd05ba 0x9c613589e70462 0x1e54317828510e1 0x1e224fec2310a4a))) (q (q (w 0x163a138c9fd04e2 0x25a616181c912d2 0x1e9c317883d10e1 0x8c429284bf04e2) (w 0x20f627183e684e3 0x21c611286870f11 0x187427281af1aed 0x246c019828f12a2)) (q (w 0xed423a89390d0e 0x246e031826b000a 0x2dec09f8cfd0e35 0x1ebc147895103f2) (w 0x28c438891b0fde 0x8c425f83b50136 0x1dfc135827113ce 0x2cac0f089f284e3)))) (q (q (q (w 0x8c413888718c8e 0x7e45bd871a8463 0x17fc4cd4271851e 0x10cc19f471b844a) (w 0x1d2c2c58bc10706 0x124469c8b3f0c5e 0x10ce102871b097a 0x35c2398dcd1ad5)) (q (w 0x3fc58b80b50cc6 0x162e1da8099013e 0x1c6e0338cab0be5 0x1fdc3dd858b0efa) (w 0x1413582310866 0x25ca3a5c4e100c6 0x8c438d876508da 0x1d2c2f2862f181e))) (q (q (w 0x18c00282310866 0x18bc2f28b7c8e97 0xd0c2838bde9237 0x35c252802b0b16) (w 0x26407f80b50cc6 0xed41e88019000a 0x1dcc28387749337 0x2f8c0308d8e93cf)) (q (w 0x129424f810108da 0x7842ad858d070e 0x246c4cd89e70be6 0x1244317887b1af2) (w 0xacc00284330e96 0x10ce118806304d6 0x2ac2f9843116b1 0x10c611880690b8a))))) (q (q (q (q (w 0xed450d8a8b0ed1 0x1d2e13582310e36 0xa3c503871b0ee1 0x1384218874b0f5e) (w 0x10c613584330462 0x1e323a5c8c70461 0xa3c6ec893909ca 0x21ec23a874b1af2)) (q (w 0x141da84330862 0x24ea218c06304d6 0x3a8c2d382dd0506 0xed4218812f186e) (w 0x2abc0bd44318462 0x22f44fb44339256 0x8c472a82830b4e 0x395248dc4310c8e))) (q (q (w 0x1c5249dc4910bca 0x32c4503847905fa 0x27c49d828f103a 0x279c6bc80b50132) (w 0x18c13580051236 0x1d2c21884950462 0x246c20d80089237 0x8c41e683df0e96)) (q (w 0x10c432388910862 0x29ec56e40098462 0x243fa878a8463 0x169c303443180c6) (w 0x1fd646489e48e97 0x1d3c6de4891829e 0x7140c7474f892a 0x24ee004878e9237)))) (q (q (q (w 0x24ec4f2c5090f19 0x1e8c28487a09277 0x1b7c448818e93e7 0x10c400484bb095e) (w 0x63e03180051276 0x1b7e3f785090fe1 0xcfc00683cb1311 0x302c34883cb9466)) (q (w 0x215c3dd85e50b7a 0x12bc1358b270562 0x209a49dc4310976 0x2d224c4c16f04aa) (w 0x1c2c199843905ce 0x1be462489890873 0x7e45bd89750dce 0x26c051893b1436))) (q (q (w 0x10c425f83b50bde 0x24ee270826b031e 0xac442b8c0b0795 0x1e9c2f285bd0d22) (w 0x9ac0c783b50f3a 0xf2e21884bb095e 0xf2e1e5893b0f11 0x136c38584b51891)) (q (w 0xb745ef811b0666 0x3acc1e882710432 0xed440a8b951a52 0x19b425f81f91312) (w 0xd42138c09b0146 0x312421c828f08ea 0x1b9c35382710df2 0x28c4ba89890cca)))))) (q (q (q (q (q (w 0x7e45bd84bf0136 0x27cc40b86df076a 0x142f7818f0796 0x10c4004806304d6) (w 0x1e040fc874e84d7 0x63c270826b14d6 0x9c63bf80a30136 0x1e3a1a8c74f0ee9)) (q (w 0x28c1a883cb8a12 0x205c0fc80a10136 0x24002827113e6 0x63e031818f04d6) (w 0x34a2135c0670eed 0x266c04c809f1ca2 0x1fc44018777102a 0x162c3ba4271876a))) (q (q (w 0x1413885090fde 0x344c08d0484e3 0xac42d282070412 0x12bc09782830442) (w 0xd46218818f0976 0x36f40fb82830441 0x7de04c80b5013e 0x139414189a30459)) (q (w 0x200c3bb80b50cc6 0x328c40b812f076a 0xd440028431031e 0x1dd221cc0630012) (w 0x4bc21c850903ee 0x10c40c78ca3102e 0x18c0048351000a 0x260c7843115b6)))) (q (q (q (w 0xf9a031c4130b95 0x1bac3778cdf084e 0x7de05983e8831f 0x63e377818f084e) (w 0x190c4ef43518712 0x10e61e288ae8863 0x212a2c5c469182d 0x155c2c6427b84f6)) (q (w 0x17943a288388d23 0x1c2e68d84a28dbf 0xb02232c465067d 0x1d1671782bf1b82) (w 0x1d3e0c4817f0af9 0x9960a78c9704c9 0x58c6cd819b0271 0x1e760b98b408337))) (q (q (w 0x29b2425c1b902f5 0x16dc21848578c86 0x7c468f858e8863 0x262632289549277) (w 0x38ba4d1c0090f09 0x4c44dc49f783a6 0x26c24fec4bb1373 0xa1c29d84fd1056)) (q (w 0x8f42c988210c2e 0x36e211ec5c508ea 0x65c0bd491b9236 0xafc4fb82c29363) (w 0xeec2ee842e93ef 0x5b47594a1b88f2 0x32b20b6c74513ee 0x14ec14385030b5e))))) (q (q (q (q (w 0xfb4432882105f2 0xf9a3a2c5c507d2 0x1874410853b1422 0x14ec6e38aac93ef) (w 0x2d471b80b51ad2 0x28ce1de8d769423 0x257c53dcc8110c9 0xa545194aaf92ca)) (q (w 0x2d4666895f07d2 0x11d405a8aae9467 0x2b6e506833e955f 0x275623a882113a9) (w 0x8b456ec03507d9 0x11a47704b278172 0x2cfe0a58b2c9657 0x155419f87231621))) (q (q (w 0x169c2f485e709f6 0x10343a445558b3e 0x13ec1bf833e8e93 0xf6c4c082f309fe) (w 0x167c2d485e90bce 0x103462b45e98976 0x2df622d87491683 0x16ac2ea8b4f1b95)) (q (w 0x2c8e2ea8b230b4e 0x124a5a7c45b0bd1 0x34fc1fb88af0786 0xf7c306845b081a) (w 0x1e2422d8b7d167e 0x2eb60888c0696fb 0x268a603c2f3067d 0xd440b64b7d96fa)))) (q (q (q (w 0x5b668c84a31ae2 0x5b21a8c14f0479 0xd443d487b501fe 0x66a0b6c47509c2) (w 0x2cb459f852503c2 0x2df40b684691952 0x2df607f82be82db 0x5b6004816d0f09)) (q (w 0x22bc18685ad0e59 0x1c9a604c40d0e4e 0x1e0260bcb41000e 0x5b4306865d1812) (w 0x191c3c44c099346 0x35aa0b6c16d1812 0xd443c04c098056 0x2d3a0b6c16d18ab))) (q (q (w 0x44c3038d2d0a66 0x1ebc74e84691c66 0x2d3e0b682b3150e 0x11a43038b3f0aa9) (w 0xacc54387af1d3a 0x13e22aac16d169e 0x22bc30b853b062e 0x167c2d485d507b6)) (q (w 0x3a74234874b0c0e 0x155423a82b306a2 0x1556004878502da 0x5b42aa864b0f11) (w 0x3a44166819e8e97 0x53c5918a13183e 0x67e234827d08ea 0x1e02509c3b307d1))))))) (q (q (q (q (q (q (w 0x243a58785033e 0x5b63bf816d0aaa 0x2594457840d0f81 0x35dc66e80350766) (w 0x31ac11682950f7a 0x7e405a80091b6e 0x67e04b809d09c2 0x27522aac28f1421)) (q (w 0x15543cc474b851e 0x22aa0cfc16d033e 0x1e24231864b04fa 0xd406b896501f2) (w 0x2d41168d770052 0x36dc14a828703f2 0x2592231c097013a 0x2d44af8a33006a))) (q (q (w 0x138423148ab88ea 0x28ca0b6c16d033e 0x67e05a895f15ba 0x1e220b6c16d0efd) (w 0x104c1eb44318862 0x10c423a83e90766 0x9961328a6c9467 0x5b451980ab0f02)) (q (w 0x8f43e84a3388d2 0x28cc3d58857029e 0xfaa11ec16d0012 0x215e1d985ad1442) (w 0x22aa0b6c43102d9 0x8f40b6809d09c2 0x2caa0b6c77f1346 0x179423486df14a6)))) (q (q (q (w 0x10c62348c16847b 0x22ae06b8dcd1aed 0x243c284310f11 0x28860b687948863) (w 0xfa41f584731811 0x307c66b85349467 0xc5c1748d591282 0x17941ed88af1a02)) (q (w 0x12442b831788d2 0x1e0c2de80ff01ae 0xc8418b485794ba 0xc5e23483db115e) (w 0x16b474d861f09f5 0x16f405583170b62 0x53c42b823d029e 0x1e02529ca210862))) (q (q (w 0xecc18b813b045a 0x138406b8a330b36 0x7e4735431781fe 0x297418b87a910ae) (w 0x25c04e8a531d2e 0x243c28a210862 0x1e54317823c862f 0x33aa11ec31702da)) (q (w 0x5b411e87951d56 0x1dfc0048785062e 0x8f61dd83e882db 0x1a0c053431788f2) (w 0x5c10c44318cc2 0x5b43b248578862 0x28ce1de8dd09443 0x10c476683bd07d1))))) (q (q (q (q (w 0x4ec712893894a7 0x11d448788210c3a 0x43402a4a87851e 0x116c20883d7078a) (w 0x282605f8a0880ab 0x15651080550f11 0x3841e28c9917a9 0x28842088a5f178a)) (q (w 0xf141ef80d095bb 0x346510841114be 0x12aa1a9c3531d81 0xfa42368b2391ae) (w 0x10c020850306a6 0xecc2d683c301a2 0x15452f8bc50b46 0x2ac510841108b6))) (q (q (w 0x23ba02ac78915ba 0x6f453040d18c8e 0xcba56ec2d905b6 0x2cfe61082ed18be) (w 0x2cfc1978c650761 0xf0c1ea4b3f85da 0x3bac1694b4f88a6 0x18042c34c0995b2)) (q (w 0x34442ad85a307ae 0x31446048a61058e 0x3022163c78303e2 0x19c483460183e2) (w 0x168c2d882349813 0x314663a833e982f 0x180462bc2770efd 0x317e093821a8c03)))) (q (q (q (w 0x17943cd855b1655 0x5d60ba89988f37 0x2f1c54185e7180d 0x1d1c1ad83dc9333) (w 0xf52541c5e51072 0x103452f4b2b8b52 0x182e530860a978f 0x2982632c39b0659)) (q (w 0x2f0a63dc1f118fe 0x2f0e22d85e70336 0x357a63fce9d1d49 0xa143c04b839706) (w 0xa163ca845b10f2 0x344a39dc6a90e75 0x140a640c4110232 0x5562b181550622))) (q (q (w 0xc4620683990951 0x2fca281c5a307b5 0x16ac13b8c5f0a6a 0x12a22b1c45b0e8e) (w 0x29821d0c40d0742 0x318c6494bf3828e 0x296e22d8c0714b6 0x23ba219cd3b0865)) (q (w 0xa4c35c48ef8232 0x17941298d0e980f 0x318e50e877e98bf 0x166c649c5e11b11) (w 0x3741e28bd48b37 0x18043c14bd587ae 0x36d45ea46018422 0x339c1804bd5882a)))))) (q (q (q (q (q (w 0x24e427581af06da 0x208430e89a70452 0x11d4670828f0172 0x148410a8af6992f) (w 0xa0c5de42158586 0x2ef651984308a43 0x22b44ee8247052d 0x2c662ea8b18848f)) (q (w 0x29464ee859314a1 0x181a64cc3b31ae9 0x55419f4b2b9656 0x32a620a8c1c82ab) (w 0x2c664ee8b1914a9 0x307c2d48415115d 0x9f4234810b1a16 0xafc0e98ec499af))) (q (q (w 0x2743364cdf8586 0xa44673ceb319c3 0xeec1f480af11b6 0xd7e234835e99fb) (w 0x2f52225cd7b0895 0x2f5620a83d71932 0x307e2348d0b183d 0x326629f82fb1085)) (q (w 0x1c2a0c7c18f0e81 0x42460f474188ea 0x22b40d582469a0b 0x6cc2a642479c76) (w 0x164c410854d8c2e 0xfa40198dba9a17 0x11a41ee4d0f87ce 0x36ca688c2ed082a)))) (q (q (q (w 0x155c3054d1585da 0x12841c384370b1a 0x1e522abc6490946 0x140c6124d1b94ba) (w 0x20e43a3833b06b6 0xf7c2f286df053e 0x20e65858cd68a07 0xb1a585c53d1acd)) (q (w 0x309600487cd10ba 0x215a66bc62f0f29 0x1794234860704a6 0x2c9c51980d30012) (w 0x318c3ca862f03f2 0x21d43c1485799ae 0x242f7844b0bba 0x215c64b878290eb))) (q (q (w 0x1e6a42bc56d1072 0x347e3ca87810b82 0x347c15484691659 0x1e5468fc62f0f02) (w 0x2e7c5814d2d90ae 0x19bc35887011d66 0x2ea337c68b0d1e 0xa44019866f0112)) (q (w 0xeec46d83e907ce 0x34c3c18b0d0896 0x1284251870b0ada 0x24dc3bf40bb9ae2) (w 0x242f780bb0cdf 0x2ee69688571072 0x1a2e07c846917a9 0x25245ea40bb8176))))) (q (q (q (q (w 0x10dc25180bb0f1e 0x240c07040bb8942 0x2ee34580ba8d1f 0x1dfa380c64918a5) (w 0x7241614839987a 0x1d4e3a987a890af 0x1c0442e82ed1921 0x105419749498a4a)) (q (w 0x9ae069826b05da 0x2c0e17684151921 0x2ec34584a3070e 0xdec6e989988177) (w 0x7c43808587070e 0x3352345c5250c92 0x18cc281499981f2 0x140e24a83df1aae))) (q (q (w 0x8b414682891c45 0x94c4b44bd5906e 0x322c3178a29086e 0x1e024b4c5250bca) (w 0x2cfc28146e58dca 0x1e3c1c884a5086e 0x45431982c70ea2 0x1e0c20a806701f2)) (q (w 0x45605d8495058a 0xb163178d1b1849 0xf5c1298e27141d 0xb1e1ef862f1662) (w 0x168c29d898b057d 0x307c457857704a6 0x33b422588eb0a26 0x129421b82c70f1e)))) (q (q (q (w 0x11cc23680090bde 0x105408a85e508de 0xb1a281c0bb0f16 0xb1e05d841508d2) (w 0x1bbc66f82531a09 0x1e3c676838d0ea2 0x11bc2398503058e 0xb1e05d81150bca)) (q (w 0xe1c25284371a29 0x337a163c2c71606 0x32281c6ef1d66 0x11a421c8b2d00ea) (w 0x7cc1d680590106 0x3e4661841500ce 0x454163862f00b3 0xf41ce833e80eb))) (q (q (w 0x250400683c303be 0x341406e88af1b6a 0x19c2348439010a 0x179407c8cc3082a) (w 0x45416380751a22 0xf605d83df1aae 0x2ec01e84751a3d 0x33b44758cd480eb)) (q (w 0x1b942f280750f1e 0x355c05d846d007a 0x1e0a01ec3df0176 0xd3c225407594ba) (w 0x25c33840838aee 0xf43b24085813a 0xfa41dd8d168177 0x39d208ac4a30942))))))))) (q (q (q (q (q (q (q (q (w 0x33b42a789d707c2 0x11cc23785e31b06 0x19b439c870d022a 0x37346bb86650cc2) (w 0x27404b828d0512 0x2d46db80d7045a 0x183400485ef0176 0x331403a81f90bca)) (q (w 0x2a208ac03d00ea 0x2872163c0111466 0x4543bf878f0c5e 0x2a6c0e9888c873b) (w 0x13c33b867b0d62 0x129221cc77f0506 0xa2421c40838106 0x2a46a680ad0356))) (q (q (w 0xb1c237839d19da 0x2d406b8dcd0022 0x1d42f280090176 0xa0c46642c7822a) (w 0x3fc3b3835f08d2 0x1d408a82c701f2 0x2746b54115807a 0xb1e01a836d09d6)) (q (w 0x28cc16388650f29 0x512163c0b507da 0xdb42758d0b0e76 0xd41f4879510ca) (w 0x1ab21afc0b507da 0x2774575436d8dd6 0x164c1af879517ce 0xfb41f481ab006a)))) (q (q (q (w 0x2d408a8ccd12be 0x4541ef8d570176 0x182c47c87a4822b 0xd7e345864903e2) (w 0x4ec2748b9b1d35 0x10e61768328873b 0x15bc161821317ed 0x22a449542138ae6)) (q (w 0xa062e082050502 0xf862cb83e109d9 0x35c1de809d1b05 0x15be1f682fd07d2) (w 0x182c0f88ea118fd 0x17bc3d487b5160a 0x2c222f1c4a1086e 0x12841f483bb013a))) (q (q (w 0xd7c3c146779ae2 0x128c2508437070e 0xd7e3c781150bc6 0x14f436a8d670d8d) (w 0xd7c1c48795048e 0x1d408a84a31ae2 0xd7e01e8a210f1a 0x1e6a2f1c1150f01)) (q (w 0x94c5be868b850e 0x170405d862f1662 0xe2c01586768d5b 0x128c2b780d707da) (w 0xeec57c8d7c8cef 0x1ab43c7473b8b2e 0xd7c25084370bc6 0xf9c1dd8d7c8d5b))))) (q (q (q (q (w 0x1e9674b80ba8f37 0x37840be81cd1b11 0x13bc1ce82871192 0x10a42ce81fb0426) (w 0x10e43c584b71afa 0xe241c3875100ca 0x242f783e305f2 0x2ac2f28ced022a)) (q (w 0x35c43cd80bb0166 0x33b42b787a50712 0x2405d84a30942 0xd7c35685e50bde) (w 0xf942c442138efe 0xb0c2ce81c9042a 0xf9c148853b09ce 0x10a446d8d6719fa))) (q (q (w 0x1d045868d7d0776 0xe1c6b887bb0f6a 0x128c25086770166 0x16721cec5ef0012) (w 0x33f425b8291042a 0x1e543c58b0d11b6 0xf9625084291ae2 0x135c0ae85a11939)) (q (w 0x1494176843909be 0xe74055838707ca 0x35f41f182f90166 0x128c6b881150cee) (w 0x2417d80bb0942 0x1e520aec78f0bde 0x5746be842913ba 0x17bc39d881507ce)))) (q (q (q (w 0x12842518d710012 0x1e341af82130efe 0x112a0aec03d1442 0x20a109c46f08e6) (w 0x3942041c46f08e6 0x20a1afc09d012e 0xf841af846f1536 0x11b408a86e48107)) (q (w 0xd7e0ae83df1aae 0x11d408a8d1f0f1d 0x5741ef8d5702ba 0x4ac29984de873b) (w 0x1e043c58bb905da 0xd241a78aff0bca 0x14ec23684a50426 0x2ec0ae839d0106))) (q (q (w 0x84e2f78009022a 0x15cc3778eb30585 0x20c2a08213071a 0x11bc23980090bde) (w 0xe7405d835f02ba 0x1e343bf815d0816 0xdca041c03d1442 0x9dc580815d8c92)) (q (w 0x46c16e88ca8427 0x18242878af70996 0x24dc041435f896e 0x20c07f80748107) (w 0x23643c7439d8176 0x3fc3c180f904fa 0x261a1f2c0bb0106 0x2944205c763154e)))))) (q (q (q (q (q (w 0xc4355442984fa 0x38ec4328ad70db2 0x11a429e8b19048e 0x15b421487cd0cba) (w 0x12542e4839d07ca 0x3f407f80f9022a 0x91e2f180bb0106 0x1d43e6827d0815)) (q (w 0x1e321cec0f908ea 0xf4510839d048e 0x20c07e80ff022a 0x241a01ec9370176) (w 0x14945308067181a 0xf4283878b18b6 0xe8c4b140838c92 0xbb43808c7b157e))) (q (q (w 0x20c4f38a970a4a 0x142427085ef0c92 0x9aa041c03d0a0e 0x13843bb82311a3a) (w 0x2d3c19f40bb8a12 0x2524176839b0746 0x20c3b5885d0f86 0xf428380090176)) (q (w 0x1f1c16287cc8107 0x20c23a8d1b0ed6 0x1dd2041c03d0a12 0x155c3c640bb9442) (w 0x1e3c1ef81f11aae 0xcaa08ac08314ba 0x19c69182ed13fe 0x1e2c123c9fd082a)))) (q (q (q (w 0x29e2135c03d0a16 0x9ac3c642c5848e 0x45604180bb022a 0x9ae306862f1849) (w 0xe7628582470f85 0x35c4250870b10e9 0x1f1c13587cd08ea 0x4543e287a9073a)) (q (w 0x20e01e80830176 0x45605a82c712bd 0x112c2c6853b1acd 0x128c2508d71070e) (w 0x1e54135c4750e16 0x242f781f10c92 0x45623a8114858f 0xb1c40689f3102e))) (q (q (w 0x20c0b6803d0a12 0x118c40442c794ba 0xb1c3d987a107cb 0x1e0c041816d14ba) (w 0xb1e283878a8107 0x102e041803d12d2 0x10a601e85090f1e 0xb040e48d1d0b19)) (q (w 0x33ac607828708da 0x20c317878d0aa6 0xd0428144638bca 0x128c19f847308de) (w 0xe1c1958b4f06ee 0x19c58182ed01ee 0x1e841188803082a 0x139e041803d0f66))))) (q (q (q (q (w 0xcb418688730019 0x3bec01e45039b6a 0x91c53a4557848e 0x118c2ab84e68adf) (w 0x35e2214c4290176 0x14242708491192e 0xf40418d1108c7 0x1da464b877c8aaf)) (q (w 0xf428485570ae7 0x20222abc4290106 0x1e522f1c7b3192e 0x140a33bc1f9150e) (w 0x128c2508387086e 0x1eec23a841500ce 0x2ec21485e30cee 0x140e2b680830aae))) (q (q (w 0x1e5c3d3874b0f41 0x155c21480830a06 0xf433b82c48a07 0x140c27384290106) (w 0x139c2b785570176 0xf42ab80bb0a06 0xbb46b784d68177 0x118c162c52508d2)) (q (w 0x102e205803d0106 0x25c14688ab0459 0x2d40fc8837013a 0x198a214c7b30f42) (w 0x11a42728d010766 0x1fec05a81f9045a 0x141c20587a30f6a 0x2ec0b684290a12)))) (q (q (q (w 0x1802041c03d0106 0xbb475140bb8c5e 0x192462d43b3825e 0x141c1d987c304ee) (w 0x1c6c3b243b3807a 0x9dc51889128817 0x8c43e38429825e 0x1f1a231c4e10a12)) (q (w 0x10a4118439d873a 0x309a214c4630f8a 0x139e2148463825e 0x140e3ba85090eed) (w 0x155e4af84e507d9 0x15be3c683cb0079 0x3022041c9370105 0x178e0f8864915ba))) (q (q (w 0x18063e285070f85 0x178c248811513cd 0xf43cf860114ba 0x1e0c324858a822b) (w 0x45607c81150a4a 0x20c08a83b30f19 0x35e4292858a822b 0x17bc08a87a9160a)) (q (w 0x1e0a08ac56d007a 0x20c07c8a210bc6 0xece08a840b022a 0x2ec3ca8aaf0f01) (w 0x2ee08a83b302da 0x2474196803f0701 0x2f8c20a8067075a 0x11a4645403f93ce))))))) (q (q (q (q (q (q (w 0xfc2b68d110ae6 0x20c07c80ff0202 0xfe05d83df007a 0x15b464b8cd700b1) (w 0x20c05d87811442 0x213201fc937007e 0xf4284855700ea 0x1f1452e83e480b3)) (q (w 0x344428180b500b2 0x8c440b842913e6 0x3bea02cc03f007a 0x288203ac03d007e) (w 0x16403a84e7048e 0x140a02cc03f007a 0x3bea03ac2311a22 0x16407f8075048e))) (q (q (w 0x2ee01e803f0106 0x2ec51084631181 0xfc02c80ff00ea 0x9aa01fc03d0106) (w 0x297450f849101f2 0x17bc30081f10c92 0x16601f803d0012 0x3a4411a8bf316a9)) (q (w 0x20f46b340758c92 0x35c422540838776 0x2ee23a870b0942 0x16842d780750f05) (w 0x149417682c909ae 0x119202cc03f00b2 0x340108db5169e 0x1c6c1fb8c89000e)))) (q (q (q (w 0x53c504841500ce 0x10cc0f0869080eb 0x84c1a887cc822b 0x1642ff80751442) (w 0x230c5104075807e 0x1d4109c9fd18ee 0xafa02cc03f00b2 0x317c31785c10d16)) (q (w 0x36d434740758c5e 0x12841c0c43704d7 0x16403a849108ea 0xf44cc8067082a) (w 0x89468f4075807e 0x63a1d9c60d007e 0x236c6b380830522 0x34642518d710176))) (q (q (w 0xecc24884750e82 0x3fc2b680090bde 0x16401e807513ce 0x11a46da4059858a) (w 0x28845048007001a 0x41203ac03f00b2 0x20e034800d006e 0x2e245ac831907b1)) (q (w 0x20c1e281050be6 0x16403a8a670b8a 0xfc02c8213007e 0x1f1c28487c480b3) (w 0x20e02c856e80eb 0x2ee77a829d1de5 0x53c460839d00ce 0x1f1c28587c2820b))))) (q (q (q (q (w 0x4140b68daf031f 0x16401e8083007e 0x22441a88a76820b 0x1c644800d0252) (w 0xfc504893700ce 0x1e02c803d0106 0x25fc0b181b91255 0xb042ba878e82db)) (q (w 0x49c4488a77120a 0x3fc656828702da 0x1c51088c1040a 0x53c02c803d020a) (w 0x2882003c03f0106 0x1c6138247025e 0x284c5e340078106 0xf622d8d3f08da))) (q (q (w 0x78c2f38ea10925 0xf201fc8a110aa 0x2a0a01ec647016a 0xe5202cc45b0c62) (w 0x1b1c71786fd1c96 0x15ec28a85130dde 0x1c3c440838af2 0x9dc1748b2a820b)) (q (w 0x2f0c249416d8ac6 0xf7c3058b830382 0x84e1c181f108b6 0x28e4109803f0865) (w 0x3ac41ef81f11a7e 0x1e0c082845b000e 0x1a9c0fe8664807f 0x390c30981430b3a)))) (q (q (q (w 0x192c22d816c8287 0x192c3a4416d881a 0xfe3c1803f020a 0x274a109c28f0f29) (w 0x221c02c8213022e 0x1660828411007e 0xaf40bf801b1b09 0x143c1298bf715fe)) (q (w 0x45e22d8c9510f2 0x9aa02cc0590ec9 0x116c208878100ce 0x37d40e98a548427) (w 0x9e46b382fd1b12 0xa2c29e8ab71932 0x84c3b242478522 0x2ab202cc10500b2))) (q (q (w 0x84e05a828f1cf6 0x185c17e85951925 0xa4414582791086 0xf9c58a859a84d7) (w 0x50a162c4eb07da 0x210c1f082fd013a 0x50e25b861504f2 0x178458a80af12dd)) (q (w 0x2c344d388fb0a92 0x41218cc09d0c3a 0x4141428059007a 0xef42f08ebe807b) (w 0x852142c3e91066 0x3542678af70696 0x16747178eb3023a 0xa1405783e30cda)))))) (q (q (q (q (q (w 0x184416284f105fa 0xa2c25b821304d6 0x84c0a1809d0522 0x2eb43a841438ada) (w 0x95410b88a4842b 0x12dc16082bf15ea 0x85c07d8214842f 0xc64236847b08f2)) (q (w 0x50e2f7814308b6 0xf40a1864718c5 0x1e2c02c803f020a 0x25c670403d858e) (w 0x27ec0fc85e11d8a 0x210c17e8d7e8287 0xbf41f6421584f2 0xef46a142178166))) (q (q (w 0x25c04e821484d7 0xd7a10ac4b71c86 0x50a142c4690506 0xfc02c803d0462) (w 0xb1614287a28287 0x8046a3842d0b39 0x1b8433083bd1466 0x2bfc1a0801b05ca)) (q (w 0x18c4287874717ee 0x12dc0038009192a 0x80664c89fb08b6 0xb1410082850f4d) (w 0x8042d48bc68403 0xf411881050286 0x14ec5e087808287 0x116c31886df042a)))) (q (q (q (w 0x1e5401e823100b2 0x1e02100c1050286 0x116c43c877f0502 0x4140a182010f2a) (w 0x2f040e380808287 0x3e407d87810ea2 0x34ac15e82bf0392 0x21e436f8d9304a6)) (q (w 0x116c2f28c950c62 0x4146db80818f2a 0x50c01f8059007a 0x179408b82c4838f) (w 0x383a08bc0ad13f6 0x10343b182018222 0x11b408b880d1c96 0x71c040845b199a))) (q (q (w 0xfc02c81050286 0x2063c5803d0462 0x45e10982470f1d 0xbf40418af51dad) (w 0x2adc6b382791652 0x45c3c7853d1932 0x275a041c213000e 0x1e2a08bc0b305fa)) (q (w 0xf411880810106 0x1dfa01ec03f00b2 0x332c197403f825e 0x2fbc5a783c51b32) (w 0x41422d840d05da 0x317201ec78d007a 0x1c02a40598392 0x2a441104007807a))))) (q (q (q (q (w 0x55449540558c12 0xf0c17480550e4e 0x168c2d485b10b5a 0x103422d8a5f178a) (w 0x191c1d4811480ab 0x17146ed405580aa 0x116c02a4081829e 0x156082803d000e)) (q (w 0x882041c0890861 0x59208ac60909aa 0x5ec516882b0376 0x824103800d1302) (w 0xa0c08a41438b4a 0x50c082845b0bd2 0x12bc003812f09ba 0xf402a84bb13fa))) (q (q (w 0x76c33586bc800f 0x1561438cac807b 0x4162ef82930c35 0x30640ef89cf02c1) (w 0x184084806d025a 0x456063886080c3 0x556244840107dd 0x30ca0ddc4410bf1)) (q (w 0x2ddc00641c78ca6 0x2e641b3885a83bf 0x85609f82788427 0x181a123c6311549) (w 0xcec3a340ef81de 0x3bc46f42858bce 0xb16004878681df 0x113c25685e701de)))) (q (q (q (w 0x1e141e18a5e81df 0x1c3c240ef81de 0xd4607d87508633 0x30043c2435f8f06) (w 0xc621c1c0090f22 0xc0c1f743198012 0xddc1ab833e873b 0x121c200839c8767)) (q (w 0x2dfc6cb81de873b 0x121c20083990606 0x10042438bb48733 0xf862df8d2e87b3) (w 0x2b6c1f1c48301dd 0x192c08c83d9080a 0x5562df815487cb 0x32d21fbc2ed09bd))) (q (q (w 0xf9a187c55f061e 0x35a205c8631c4a 0xbf44dd40118022 0x95c6b644298282) (w 0x2bc435a442d84be 0x1224726443197f6 0x2ef452944338b7e 0x118e21d83368897)) (q (w 0x35c014802b09e1 0x2ba41604465962a 0x7fc014896e895f 0x8ac117801101ae) (w 0x1eaa267c0ad095e 0x1efa26ac7ad0012 0x1cdc29144e7800a 0x4a40b044f18d76)))))))) (q (q (q (q (q (q (q (w 0x59c6a289d082c3 0x1f42289ca09029e 0x862291c009000e 0x13dc440455784ba) (w 0x15be4ce877e8ac7 0x77a2b9c48f1555 0x170c638840907ea 0x20bc0aa43f58612)) (q (w 0x101425845758912 0x166e1a78d9e8b17 0xf8223ec84f08f9 0x10dc2fe43e18912) (w 0x16a616e84c907ba 0x2f22f1c4611895 0x2f60fc809b0146 0x282a2f4c09b1c8d))) (q (q (w 0x193c4e345ff88b2 0x18fc244858a8c17 0x1ac435f81d68b17 0xbfe59b82fe8c23) (w 0x184e2778b8d09d9 0x299233bc43b16e1 0x11741ee468b8ca2 0x1a461e785fc8d1f)) (q (w 0x111a355c45d17e1 0x11e40fb46ad8e22 0x25c223866d0776 0x7de388809d0142) (w 0x19b236cc253010d 0x15a236fc099013e 0x13e627f84f90382 0x1bcc370c6e90c25)))) (q (q (q (w 0x1c2e220849e8dcb 0x2734130811d125d 0x1c9e20983d48e37 0x32d2347c4110d1d) (w 0x169c2f585ed0a5e 0x14be31d8c0f0aa6 0x24922f6c63101dd 0x25c332473b9a0e)) (q (w 0x2a846db80a88ccb 0x12dc7218b8a8e8f 0x1e6e22088128e93 0x17cc32d479f8012) (w 0x87467988808f47 0x20ce22184a48f4b 0xb0a426c52709ad 0x3ca427c18d0306))) (q (q (w 0x38fc25040918122 0x216e0fc855681e7 0x1afc059804b03b5 0x69c35c86b10cda) (w 0x12aa430c2c3057e 0x39fc1154875881a 0x220622a83d690f3 0x2f4243ac45d10e9)) (q (w 0x7c4d44887880e 0x1a3c5ed80e507ae 0x2bf200fc10d08ba 0x2ccc252468f8c76) (w 0xde41d8488d8882 0x21a4176892486f3 0x5ea1d8c5a30b42 0x2be43724869838a))))) (q (q (q (q (w 0x1b8435a46e5957a 0x14d619c85348dc3 0x163c2c6819d10d1 0x5fc5fb458d8496) (w 0xb4a434c51514aa 0x3aa2452c6231216 0x2b1a454c10b150a 0x218a455c293052a)) (q (w 0xe8c5e548c38a76 0x2366244852e9197 0x2f3204ac20f0129 0x18f4607420f8b8e) (w 0x20be417882291bf 0x20ba455c28f1155 0x22421bbc37b06ee 0x14f4416482f8322))) (q (q (w 0x2dbc632833e905b 0x16fc6108ee491f3 0x241676783d091f7 0x13fa158c2b10019) (w 0x170c18484bb0382 0x39da2b2c5650ad2 0xd46c448319062 0x91e24482469217)) (q (w 0x2b82372caa30dc9 0xeb461c491d8b7e 0x1564247891c924b 0x15362a6861a923b) (w 0x2a7a49bc0ff0585 0xc4c60a4949818a 0x258e07f8bb28627 0x171c10680c90471)))) (q (q (q (w 0x15c183843892d3 0xbb41e283da92df 0x261e6ef8de287b7 0x13421f9c5c307e5) (w 0x390c30c44d1830a 0x224c12f82969317 0x186c43181b31d32 0x1b6e37786db0bae)) (q (w 0x133c4b181810581 0xb424ccc0ff051e 0x60426749a984d2 0x333c0e289209377) (w 0x2ee2312c5e50c4a 0x7142b44895912a 0xbbc4f58b20939f 0x199604e866493f7))) (q (q (w 0x212a109c3650425 0x3321b2c24b0326 0xfbc51d80cd8792 0xb92425c5bf0912) (w 0xc3474740138026 0x92c45a49ff8b8a 0x282c0498a4a9417 0x16cc12688b48127)) (q (w 0x81425d85c50126 0x13640ce897e8127 0x12ec0a9817b026a 0x67411041538126) (w 0x5ea110c13509b2 0x54c27d8221148a 0x81425d85c50126 0x17140ab83448127)))))) (q (q (q (q (q (w 0x24c00682050976 0x254a049c4bb026e 0x30c51f4153878e 0x267441a8a4082af) (w 0x243b7424d840a 0x243f343458eda 0x53c20543c78fb2 0xf9c43184e30eea)) (q (w 0xaf2205c005076a 0xdc430d44e38306 0x147c39886c510de 0x10f412e85d709c6) (w 0x17e412e8ded088a 0x2462271c25d0bae 0x6a42b88371084a 0xd3c15e861b0c32))) (q (q (w 0x97448685d71752 0x5a410588b88353 0x16ce1d1832e8ae3 0xd1c449483585d2) (w 0xb0c15f85fd034e 0x129a45acbfb15e2 0xa44db44a7847e 0xdb46a848b98056)) (q (w 0xd3c48b436d8602 0x175c48685f70dea 0xdc42eb85f9084a 0x210a37ac86f1036) (w 0x1d1a48bca57191a 0x2ab41178011006a 0x13941174747816a 0x18aa4a9c0b5155a)))) (q (q (q (w 0x16462ea85911862 0x25de6d68ab912ed 0x97c15e81830bed 0x206c0d98862857b) (w 0x17b624285ec933b 0xe824dbc21110a1 0x194c47743a188b2 0x162e08c858a91df)) (q (w 0x16321bbc48f06ed 0xd41b6458d86ca 0x1fce42487f286db 0x24ea1d8c4130761) (w 0xa34257493b8c92 0x11962838464895f 0x33c2163c2c70f19 0x20414e8e911106))) (q (q (w 0x4644e94081829e 0x3bd413387a49107 0x2bb4118815111d2 0x99e002800d00ae) (w 0x8bc143811305a1 0x13dc111815b016a 0x20453c813b0296 0x3bea27bc0050462)) (q (w 0x99c00580050e9a 0x2bb427b88c08017 0x2c096805f02ce 0x1e32005c883000a) (w 0x220c57342678796 0x4a4748400b8016 0xf2e1a58bde8253 0x32cc4ec850f18f9))))) (q (q (q (q (w 0x13de12e82dd079e 0x1e4a110cafb0441 0x1c5c535474d8012 0x2d40348a788f4b) (w 0x195a034c2310156 0x10f47108d470c1a 0xb741e884371107 0x1d7403283ab0652)) (q (w 0x172424a850b1726 0x1114441475d88da 0xca416e83d1086e 0x1d743ac80650756) (w 0xac06b80f901f6 0xdac04f80991ad6 0x32c440e82f908da 0x8c453a84e100d2))) (q (q (w 0x1424a818f1182 0x1d342e48009076a 0x1a63d2800b0e2e 0x1c6423f85550f01) (w 0xf44222843d0d92 0x20741b583b5092a 0xadc2fc475d9962 0xac2ca822f01ae)) (q (w 0xf3c6b58dbd006a 0x13743cb809f0132 0x20741b5875d05ba 0x32c417c8cbf09c2) (w 0x2641108536856f 0x137426c82eb013e 0xadc3cc8753025e 0x1e943a684e10976)))) (q (q (q (w 0x2c65882f900d2 0x260c11742218012 0x352c36480350e32 0x2f5c1b58445087a) (w 0x27c04c8ca3102e 0x32c425f8005076a 0x1d44f9812f103a 0x1d3400284950442)) (q (w 0x2e03487a50016 0x8864f98ca3102d 0x2d411080931d2d 0x1a603480050f4a) (w 0x1dfa049c20d0561 0x2e3d2800b00d2 0x2e00587170ec9 0x2c5f08143043d))) (q (q (w 0x1a609784bb026e 0xf9c23d8e9f0f25 0x49417c82dd07a2 0x2c1da800903a2) (w 0x1d9c2eb8c488287 0x240a1877b0ed2 0x11ec3634221876a 0x102c71884230563)) (q (w 0x1dec18285d7067e 0x241108513197e 0x143439587070e42 0x1a427084bf0ada) (w 0xade0058d65000a 0x1df42978c0b1abd 0x14be242852e879f 0x14bc3d389750f75))))))) (q (q (q (q (q (w 0x7442898305067e 0x12ec6b282b7079e 0x2c2b6850d0e5e 0x1403484e1097e) (w 0x1eec42d87cc856f 0x28240a187a71026 0x50e005800911de 0x8842058e310561)) (q (w 0x243bd877d0bae 0xf3e392800c8563 0x1df400689ff0441 0x102a1e7c00b079e) (w 0x1df4158822108f2 0x241e781430ef6 0x1a3c0ad8b3a8287 0xadc08d81310286))) (q (q (w 0x1c1c39084bb0752 0x2c2b6850d0e56 0x1a427084bf000a 0x8867488e128287) (w 0x1a60a180690da5 0x11e44828437038d 0x2c8a0a1c3b508da 0x2d22158c4950836)) (q (w 0x10f47318de51722 0x83407642b78666 0x165466e8e1e81db 0x351c23f8d4f0e3e) (w 0x125458b8cb106d6 0x2d40048813076a 0x235c06e43cf8f76 0x19c0e883150086)))) (q (q (q (w 0x2c1ef84950836 0x10e0348765067a 0x1f1419b82fd1c3d 0xa3c4a98a0681bb) (w 0x50c06e8315800a 0x2c5c6588e3108f6 0x1e0405a874d0bae 0x2c1d487950086)) (q (w 0x102e2118069097e 0x139406e8e7d0459 0xdac1da80050f8a 0x37658b80b51962) (w 0xbf46a6809f0e29 0x32c458b800509ca 0x12543c68513816a 0x71a297c42300d2))) (q (q (w 0xea429780dd08a2 0x121421180690016 0x235c5fe44238816 0x121431d84950eca) (w 0x1d34205800b0846 0x7ac5fa440b8f02 0x10dc15844238a52 0x27e42168cf88563)) (q (w 0x1bbc36885490d8a 0x14a6651877e890b 0x10c205852f8142 0x102e41e88628087) (w 0x26d43b3885b0ed5 0x57c19482f91dce 0x4bc08d82eb03e2 0xf3c3be412f9aca))))) (q (q (w 0x2c2b6863b056e 0x1e9a1e7c74d097e 0x144c05087cd044e 0x1a424a87bb1012) (w 0x2c2b684bf056e 0x10c62882278e9a 0x1df2364c00b1196 0x232c36486d198a2)) (w 0x1b261e780430016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,66527433515093),(3,139102516093015),(4,16979255381),(5,1080987613747929173),(8,17593863946245),(9,1459212463857246217),(15,123709555384473),(16,108312969494662),(17,1135039062861742213),(29,999917878961578119),(30,4132331908230449299472),(31,15369281588),(33,8449622216079777128533),(35,999917325045055623),(37,144128933447737351),(42,1040432131183263807),(44,797206957395509303),(46,118757994471557),(48,99516071157893),(49,140754200477909),(52,8523427210071659700309),(56,139103590523025),(57,5476443726140886613743508215889926),(58,8855473088856117289024),(60,572024229395554366),(64,127006546518197),(65,378315564382208004),(66,224853684854790),(67,125906699346101),(71,155037179535383),(72,846764701010518156),(73,1040457420286353542),(74,945858736420995219),(82,12281937972),(84,378330957209452548),(86,34088551653395),(93,1040437629076947080),(94,25995041347460474903658502),(101,118209782366343),(102,7933050311282242281606),(103,7896030714099120930967),(104,1139543211976687769),(110,38219199410981815614900055281462861849),(118,120408805392531),(119,9445872500154973249752),(121,123314012683421475182051360),(122,140750441865376),(123,508942495712141344),(130,69825297080375),(138,1040449725516931225),(139,4058752127208035393543),(146,132506252247193),(148,869299743725232261),(151,40047638559864847410139779250323644501),(153,12148121733),(155,125909249466501),(161,328069590468385210339414695573951538118732),(169,9335160511064878801074),(170,1148541614467727558),(171,1040432131183157383),(174,1139543209829449916),(176,792728653314195589),(182,76473413554725100279308469),(184,15100747799),(185,220455974060076),(186,105565935550637),(187,139650863194285),(195,1107991623890297013),(197,2951753796110950449160),(199,8855464081656862548032),(205,1067478468093411494),(207,38387158331941710465277956),(209,76171182104325591295041700),(212,4686036000755103023157),(214,30239925592079),(216,120960776315085),(221,563017030140862524),(227,8892344075504718577857),(231,980482665629869768148489871384),(232,132506252263577),(239,972891882010067078),(242,72845455265533976401526924),(246,132504104681649),(251,1002769818758124531896023425049),(256,1013431976714764433),(257,14905230450026009223186),(263,8191327264458147291289),(265,468430991934496847),(266,4058752127208975163439),(267,463922444504342535),(272,1040437629077045420),(275,5152299083874309527534306320883737),(280,1080990369707925609),(281,104465886920854),(285,1107989974220185750),(286,51683154124822),(290,122103906101030099490308114),(291,77078356133924276428005582),(294,1107991073731813526),(306,136904701304982),(307,131956831363177),(308,12953559214),(309,51682885181459),(311,1842034374364053553),(312,4868347824999926430274824765448247),(316,495453140528439334),(317,1148557008704340161),(319,12685058222),(320,1148557005885464757),(322,9445872508401713119451),(333,139103321989303),(335,140200686117036),(339,118760544960665),(342,9371810785588281720979),(344,1013431975908941917),(347,563011532784099413),(348,127006882062515),(349,83019436843093),(350,563017027993190445),(354,16980295765),(355,126459139006569),(356,132506520682669),(357,9482734445510197125286),(359,1008905282778824789),(368,125906363785390),(378,1031445275444158597),(383,3320801285721727492102),(389,1031448024155627655),(391,1148544913740849359),(392,9445746397716005167311),(393,8523368657784918950023),(394,38387859276690215196352537),(395,69825095983126),(396,16979533911),(411,224306412503116),(418,1139528367697231896),(424,79169199546393),(425,131406270963909),(431,105562780213273),(432,77380661434348274332565664),(434,12819341489),(438,459410047710519335),(439,9371909813096862621718),(441,1153054008711561404),(442,38387453479846891496267846),(443,9445881502405955821775),(444,8855446084306689687696),(448,7969952807178738925661),(449,139103321391191),(460,123709488226487),(462,1108009217821393103),(463,9408974517204422500559),(464,1153045214564884685),(466,127008694296791),(472,76171514226791410088812757),(473,130306759336135),(476,3136320334185749331972),(479,14351972260597132320786),(483,1139547059529613432),(485,4021840605965778468868),(487,5213146312685264655902489447161941),(492,1153045214095073440),(493,125908847075475),(496,1148557009174143191),(497,9445872500154771898583),(498,1139534415212847257),(504,999917878962077846),(505,8523395679932775022742),(506,8523364151436378431641),(507,129757741752484),(508,8523395679381877997718),(517,38388006931717495716503634),(523,136905708183705),(528,562985691710447648),(529,1153054011127767213),(532,463918594066161671),(533,14757823148216879308818),(534,314474552415622775944287592494),(536,14610384306913283522592),(537,1148557008301646014),(538,1126021967399051411),(540,1031441426616467592),(548,490925348289396781),(549,3468379745206075965444),(561,15053106167432971141196),(562,36573806527539157284364295),(565,139104932864215),(574,3542202753600629358668),(576,4649007398023202455628),(578,1416267479901436315513971306421543994621698092),(584,9371981942711529709673),(587,15100813376),(595,4021678473083544305710),(599,292764215503224854),(604,213861857525859),(608,1253472),(609,37782953708079925550268453),(614,136904567431349),(615,19647332212725034982252566),(616,3984965149812410785837),(618,1139528367697477686),(622,127008962543797),(625,314474553042870626193370497077),(627,7896071221203576725568),(632,37480722248663321169739820),(634,2231320101671669092205642664525828),(635,8449171782446271176757),(636,76775866424604137023455430),(638,130857387475110),(640,17114800369),(641,8855473066865884733464),(649,2454426606707485386178515725377561),(656,139100905013300),(657,1139533859148005463),(660,15369429044),(663,125906362998809),(664,130857387729111),(666,1080994217999327404),(678,110621398517234025747955790),(680,38085258954455229361668140),(682,8522967767039607234585),(683,562985691106394148),(689,12953493678),(690,9372026984762030350542),(693,9372031488361724780718),(695,11946795060),(696,7047480493306289627272),(697,140202699579596),(698,9445881514501254865094),(703,9408979023553701093557),(709,9408852905719489896601),(710,1153054009718202557),(712,631423777164660360175984369734),(717,4021822604766240997454),(724,65289853135170859092639781),(729,1085486271211012232),(743,17181909207),(752,454899300049502253),(753,1013431976446238880),(756,218258762801158),(758,1148557008301678808),(760,4612172464368527114300),(761,16980025518),(765,1157565304919687264),(767,9445746394417000456352),(768,8486529200182671515712),(773,136905372475545),(775,132506252222647),(776,2361444477154332344336),(777,98531513050719486512644174),(786,9445881522749001416924),(787,1153061708313116862),(788,1121500773102297223),(795,140204444491992),(816,213856219611140),(817,391858252256043033),(818,216057591832582),(819,218254266122244),(820,508960090381361169),(821,213858904293420),(822,222652312633348),(823,16980287540),(824,224851335888900),(825,945855437886111891),(827,68726725288027),(828,3252489),(829,3350793),(830,4686035998007800537120),(831,3285261),(832,3318031),(834,3252501),(835,4685909891720541552693),(836,3318037),(837,16711950529),(838,1842020082054799383),(839,9408924972110761820336),(840,563009332754030652),(842,3318043),(843,3350811),(845,3350817),(847,3252517),(848,468430992873914404),(850,3350821),(852,3252519),(853,15101255893),(854,14942295096402295554124),(855,3350823),(856,216057927548972),(857,14646976032994075500562),(858,217707194990636),(859,14905541237437054328885),(860,222105241501740),(861,224854020571180),(864,3285297),(866,213861052039244),(867,216060075294796),(868,4645228927266529679203619075448917),(869,4612172464368527310901),(871,4575067281746565644332),(872,633898145938445729384700559384),(876,125906363785277),(877,314474552378742799696000426038),(878,3350847),(879,222656809082886),(880,2231322579063310909998977780138028),(881,3252549),(882,21103786617748996635670169237431427104),(884,3252551),(885,3318087),(887,222657145061452),(888,14647120165776485146642),(889,217709342736460),(890,38388006963242141405921340),(891,218259904036963),(892,224307217989731),(893,4132476041012858945552),(895,14610325754071686414352),(896,1139543212715278529),(897,3318097),(900,572024227247915055),(901,563003286044188752),(904,3318109),(907,1843353),(909,563012082606710829),(910,1148541615004664012),(912,3252585),(913,16174760113),(915,1121517267790217412),(916,1040455772025577638),(918,127008761233591),(922,2990417),(925,9298240002969432629444),(926,140202833862860),(927,4685981960860726730799),(928,572010484829118496),(930,69822218338743175975985174),(931,3210111805282712813593),(932,3837386693622905561120),(933,8522967772538641850423),(934,8322211925),(935,508963937866588197),(943,9150233644883486449689),(973,9372080965826292457557),(974,4648863265240792809516),(975,9371513496330056687701),(977,77682855937216437684707502),(1017,77078356169914583492591640),(1018,1148544910854815910),(1034,463924093772251215),(1035,8855473083358559150134),(1036,12617949317),(1037,69827377741886),(1038,51682885672982),(1039,563009333223923780),(1040,69825297276990),(1041,9408812373322977894598),(1042,1747451633954234372),(1043,30225359338372845508116486),(1044,1108016365720461478),(1045,130857387319462),(1046,4685981958661636407358),(1047,1148544910854856869),(1048,4685968426419525967894),(1049,563003285104599072),(1050,1085486271747956872),(1051,34088551882774),(1052,12953264180),(1053,9408839395470833500310),(1055,572025878663061566),(1056,743156068171702373),(1057,495453140528439366),(1058,977386680309416000),(1059,119305065365528),(1060,119305065463832),(1061,631417430082859085715907739782),(1062,1085493419445952708),(1063,59927746158624),(1064,57180443811892),(1065,83018967064646),(1066,1148557007965921461),(1067,97311141625888),(1068,140204713124056),(1069,562985691240636452),(1070,977386682524008512),(1071,1108012517094514854),(1072,18610956671574681050394325957069651972),(1073,69827377872990),(1074,572017632124526614),(1075,118210855846020),(1076,4686017992406457950253),(1077,1144033612632408160),(1078,1026904284635766837),(1079,69827377872958),(1080,139104396026081),(1081,120960776315027),(1082,1013431976244936864),(1083,572025878461554743),(1084,38083524775852071021019158),(1085,8486529217774857560160),(1086,10805780544),(1087,972861642218995776),(1088,120411020501202),(1090,1153054008711544992),(1091,139104932995287),(1092,105007722922016),(1093,2555821323262962288069097571147801),(1094,563003285440143392),(1095,16711876791),(1096,140203236188332),(1097,3320765255823988736044),(1098,77078245457959033134047404),(1099,136904298913985),(1100,9408852905718818726041),(1101,12617949331),(1102,140200551833781),(1103,1107986125593690175),(1104,9445872513898734166197),(1105,120960709206169),(1106,42540468498610616544949466179386720444),(1107,9372026980363983659191),(1108,1153061705292841113),(1109,4685756755037546512428),(1110,572019281996005438),(1111,139102718173394),(1112,121510666346702),(1113,14832804046),(1114,309512818435974972918651650080),(1115,118761014739080),(1116,391843405627465735),(1117,9445872508950931939516),(1118,1153060609002676412),(1119,14497259725),(1120,8855464059666629992472),(1121,131400163369054),(1122,130857387475127),(1123,16980041909),(1124,140200551833772),(1125,1153054011127603376),(1126,1031445275242627253),(1127,17114833145),(1128,9297843613625530097688),(1129,7895931627206777421888),(1130,132504104501384),(1131,10805780576),(1132,1148550411634614487),(1133,69825498669118),(1134,116010759012502),(1135,9408965510005369061569),(1136,77380587521269540660576461),(1137,1153054011261837488),(1138,16980353230),(1139,140204444393665),(1140,15503589511),(1141,10805780496),(1142,1144045712428294318),(1144,8523287566048020906046),(1145,132502762324104),(1146,106115020202120),(1147,1153054008711561376),(1148,8892312547008456523912),(1149,77380661434350473288736961),(1150,118207768879236),(1151,118760209064072),(1152,968374537145335958),(1153,100615582834820),(1154,30226540096645993136242764),(1155,132504104517768),(1156,132502896541832),(1157,2619698896935045136423),(1158,69827377725500),(1159,571992890495352870),(1160,4169432591651031146543),(1161,125909249728676),(1162,16712122581),(1163,7423673912400549873440004898406470),(1164,33854018585810625662386222),(1165,9372026980363983642807),(1166,1148557009375387855),(1167,16711999704),(1168,9445881522749001547998),(1169,31133160660864922755940356),(1170,140753663541393),(1171,15906218120),(1172,1135039063399170184),(1173,139100905971886),(1174,117112082825309),(1175,67623992074276),(1176,32989040255012),(1177,3689754181594427990020),(1178,37783101313563761207377956),(1179,436884902009765913),(1180,572010484829143110),(1181,9335137983169392246967),(1182,571992890495336480),(1183,34088551882790),(1184,16980091054),(1185,30240126844950),(1186,37783101295547713162223684),(1187,9224412492627606724791),(1188,118208238657671),(1189,100617327837351),(1190,51682885673030),(1191,69827377856604),(1192,571992890495377446),(1194,17181909223),(1195,8486515684436188381248),(1196,436900847075991577),(1197,8855464076159572877366),(1198,1153054011731607725),(1199,423386197419933718),(1200,140204578291884),(1201,4685909879624235933721),(1202,4685909891719534927897),(1203,563017031214440493),(1204,118209782268051),(1205,8449626689443103457372),(1206,4686035998007666155573),(1207,1031441426616541319),(1208,508960090381033489),(1209,819706815067103257),(1210,1842020082055045173),(1211,2576143351784017050432535127269420),(1212,563017029805252677),(1213,16711999701),(1214,9445881516151260635312),(1215,103366375415972),(1216,127006076666023),(1218,563017031214735452),(1219,2109620692288642715478819879559172),(1220,139104932913345),(1221,38387896273771601955930159),(1222,37783101313563761207640132),(1223,141303956250688),(1224,140754200305817),(1225,563000536661000252),(1226,105559626096665),(1227,1157562001888608368),(1228,4685909879623900143638),(1229,299610809352780450746820124697),(1230,69827377741871),(1231,139104933036273),(1232,139104933036225),(1233,16980279383),(1234,139103590326408),(1235,69825297104947),(1236,869299193499730080),(1237,12148162734),(1238,16980025508),(1239,572010484829167686),(1240,103916332499109),(1241,572025879736918108),(1242,391859901523484697),(1243,99512782348373),(1244,125909249728645),(1245,160950945708053964401347338262),(1246,9224480046622218576019),(1247,572010485164728352),(1248,628937015646912957381935808659),(1249,16711606425),(1250,37783101318059662709833774),(1251,17181909145),(1252,33854018585804027250196524),(1253,495453140528291910),(1254,563017031214342189),(1255,1144046262788145343),(1256,84122438541446),(1258,8522967772538641825847),(1259,4058752127208035762198),(1260,563000534983155748),(1261,1153060604975915181),(1262,572024230469492830),(1263,1153058410315129045),(1264,136905372786913),(1265,117657945956485),(1266,126451958292585),(1267,8486529178192438960152),(1268,972895730301067411),(1269,118209782145156),(1270,9445881516150320717996),(1271,16980582625),(1272,1153045212618424494),(1274,815220259279306789),(1275,609136323133165828765366542398),(1277,1040449725718372535),(1278,127008962683013),(1279,127008761110663),(1280,572019281996062758),(1281,7969808689242353901701),(1282,1148550409084117152),(1283,38387158300415414032064537),(1286,9445872500154570481824),(1288,8522967767039405907993),(1290,105011884302430),(1291,4612194982366663966756),(1292,136905372737752),(1293,572007736318550042),(1297,1040435979809603759),(1298,1148544911525994674),(1299,103366240837765),(1301,1035945576267300947),(1302,1108012517093875847),(1303,127007486148753),(1304,124807187701924),(1305,51682885427219),(1306,15235195044),(1307,118211795779737),(1308,1153054011731746992),(1309,9408852906269715513494),(1310,127008761372838),(1313,125906229543045),(1314,1108016912255041711),(1315,77380661434346623454322867),(1316,1107986125795221654),(1318,1040450275138142343),(1319,9408852906269715611798),(1320,55313042229327946379411543),(1323,544992186539229222),(1324,1148550411634352305),(1325,633901773121827541580049457358),(1326,140204712829121),(1328,139101174472878),(1329,508960088569397265),(1331,12282404997),(1332,725163660230271068),(1333,10201243701),(1334,17181909175),(1335,16712081633),(1336,16577429685),(1337,16711999713),(1339,9372026978707803414633),(1340,8855464076159304409142),(1341,69820151979125755559075862),(1342,100616522317956),(1343,77380144799411771899838671),(1344,9408924968811891458255),(1348,9261305965378909757502),(1349,572010484829167641),(1350,1747442840008957956),(1351,463924093772226582),(1353,1080994217999442085),(1354,77380587620358628872519861),(1356,1787959290313760772),(1357,1837530776884428881),(1358,37782953708079374922121269),(1359,118208238657686),(1360,47832917008403),(1361,572010485097603104),(1363,106115690905654),(1364,1080994217999442092),(1366,391851654649405465),(1367,8522967772538641768473),(1368,2361467000100808409132),(1369,9445881522749269713084),(1370,1148536666665402575),(1371,572019281996062790),(1372,69822679752751),(1373,77078356129421226556498138),(1374,508960089911697440),(1376,12953329680),(1377,563003285440167968),(1378,572025879736918076),(1379,2361457992901419450412),(1380,37783101295547713162223652),(1381,4648867771589467684908),(1382,4648867771589668995111),(1383,14765711573),(1384,68725651243067),(1385,9408965508355497582782),(1386,69827176046639),(1388,1148557009039663292),(1391,1040453574210543826),(1393,1157557610888708228),(1394,124807321936022),(1399,563007134804648013),(1400,68725651284027),(1401,563007134804615245),(1403,544994935452770340),(1404,3837386691975785865248),(1406,9445881516150924902576),(1407,486445941273698372),(1409,125908377272473),(1411,468429892825489444),(1413,572019281995980887),(1414,69825297129531),(1415,869299194305052817),(1416,1139543211977056432),(1417,1148550411634622679),(1419,423386199433338905),(1421,572024229395554336),(1422,572025876515348512),(1423,5172638446277990141194655717916862),(1424,127008023158934),(1426,972895727079120967),(1427,423386197420032007),(1429,77380587498748243787415740),(1431,96218408689800),(1433,68725181653069),(1434,33853944789827131569438764),(1436,319773167407251463),(1437,1148550411634647206),(1438,571992890025566240),(1440,125909182677205),(1441,9408947493957323702462),(1442,633902378359595182179548192902),(1443,4612231016111485501508),(1444,50583642480708),(1445,9408947495606255362220),(1446,12953510069),(1448,1040450275608494216),(1449,16175022289),(1451,38388006931716396070641746),(1452,1108018014988058799),(1453,1824027674583752780),(1454,1783495277937418316),(1455,441403896880578610),(1456,4612194982366664065072),(1457,563003286044188704),(1458,563003284902903825),(1459,436895898266763281),(1460,16845807780),(1461,9297978721614351212598),(1462,12953493668),(1463,119861197504711),(1465,563012080190726176),(1466,8412688191692588777604),(1467,118761216065669),(1468,8412688191693260423366),(1469,391858251249393671),(1470,436884902144081945),(1472,8523395679932774531204),(1474,140204444623064),(1475,136903963377877),(1479,33853944789819434383802372),(1481,68726255427661),(1482,463906499438460975),(1483,2089231806845254059076751080964100),(1484,468430992672694351),(1486,15503491207),(1487,292766964148076561),(1488,1107989974220161199),(1489,130300517253180),(1490,1148538315999994054),(1491,10268852361),(1492,563017030878896181),(1493,123709890928846),(1495,136905372664001),(1496,17181909205),(1497,571992890830938144),(1499,572025879736934494),(1500,9408965508355497320620),(1501,1035950524204638342),(1503,792723704639537286),(1508,37783101295547711215902773),(1511,1148557009375518913),(1513,4169450606599229415441),(1514,252559415088166880182555295750),(1516,1085473625350406279),(1517,118757994471559),(1518,572024227046481959),(1519,3689691126247949647876),(1522,129757876101316),(1523,572019281391935567),(1524,1842020078028251140),(1525,2040023),(1526,9445881505702342967468),(1527,1031448024491663570),(1530,1153054011597529264),(1531,508966138433806372),(1532,563003285842878496),(1533,563000535318634528),(1535,108314513285254),(1536,139104932864213),(1537,9445818456959444811991),(1538,120960776315013),(1539,14905541203348301398060),(1541,140203236540623),(1543,9445881521099398504670),(1544,125906229526694),(1545,8449581677640984625285),(1547,116011228913830),(1548,12148129956),(1549,14496768150),(1550,125908578640082),(1552,1148557008569901247),(1553,1787984030600568836),(1555,127008962683044),(1556,6678523057546185203813),(1557,9076770979996205965462),(1558,87971199107217),(1559,562985691710398496),(1562,136905372737751),(1563,1139543212245663908),(1565,4686035998007800373303),(1567,139102651064473),(1568,1085486271345229960),(1569,1482926),(1570,1108016365720846471),(1571,1148557006153941085),(1574,125908578640019),(1575,572025879736934462),(1578,1040401339421220918),(1579,139101174472756),(1580,77380144857966262831538351),(1582,571992890830938160),(1584,118761216065689),(1587,130857387614374),(1588,571992890495352854),(1589,571992890495377430),(1590,4685864843627626668057),(1591,1135039063399170237),(1592,127008022667411),(1593,1148557009375502517),(1594,1153061708514320560),(1596,846764701211828357),(1600,77379554481078466382405785),(1601,563003285440184388),(1602,9076798003793396162710),(1603,1085491219751534728),(1604,127005875273864),(1607,1148524020133838998),(1610,1148557009039925461),(1612,4169432591651232735311),(1613,136903493345433),(1615,118757994471574),(1616,123705796796566),(1617,15369429173),(1618,1144046262788145329),(1619,508966138500735024),(1620,125908377288857),(1621,132506654728328),(1622,1040435979809603750),(1623,16711999641),(1624,47834460635158),(1625,563009333223759925),(1627,136905372737689),(1628,1148550411634393254),(1629,38386715538020300621275180),(1630,140200014872726),(1631,127008962560183),(1632,4612194982366798454852),(1633,79171347292193),(1634,83569393803297),(1635,224855832567814),(1636,563003285440069692),(1637,15101280465),(1640,563017029805056045),(1641,117108727029896),(1642,14295498905),(1644,1153060608667312321),(1645,563000534513369133),(1646,391858251249369095),(1647,14905478154053365456928),(1649,17114800353),(1650,4685981958111276572727),(1651,19647295310230787350216710),(1652,15369691349),(1654,76473781971626089083576337),(1655,27204004159657838140555282),(1656,99517614891174),(1658,572025879535558743),(1659,17114800321),(1661,6678284371164316606556),(1663,423386198426525721),(1664,125908847075538),(1665,140754200305877),(1668,1107989974488637606),(1669,110621398472192531379150926),(1670,5192925800084979504328948749828302),(1671,30831076793430702073430092),(1673,9445746396616225054880),(1676,4685909894469454929945),(1680,139104395829441),(1681,125908376821907),(1682,140204444623079),(1683,544996034964398118),(1684,1837521980522930254),(1688,140754468692149),(1689,47833453633555),(1690,4686036006804967399511),(1691,33539064520742),(1694,139103322218702),(1695,9445818456959444811989),(1696,4685909891720541560857),(1700,990909030104359109),(1701,309515236103133249538357248004),(1702,47832447107091),(1705,972895727750684819),(1706,391843407640846340),(1707,139652338819167),(1709,53332421533776),(1710,508963937866604583),(1711,1148541615004565708),(1712,292766964148019217),(1713,999917878961823879),(1714,132506520756388),(1715,69826371084375),(1716,572017629976780822),(1717,3763487110841554223108),(1718,38386900045993434027507756),(1719,124809335447748),(1721,9482747966750479745108),(1723,3763342978061292322820),(1724,8486529194685113376822),(1728,139104932995255),(1731,130857387548838),(1732,2140065532221906542598),(1733,16711868599),(1734,572017632325853246),(1736,131406606581964),(1738,572013781216305199),(1739,999917878961954963),(1740,1196169),(1741,11812520069),(1742,8191327264454791602311),(1743,3542193746401240399948),(1744,9445800424966601416864),(1745,4686022496006420889647),(1746,4686022496006420889679),(1747,1324114371378864147),(1748,3320796782122099744774),(1749,1783478785128718412),(1750,13503521126143398363185),(1752,69826370822199),(1754,120960574496901),(1755,391847256133115929),(1756,130857387729079),(1757,3763541157889266212870),(1758,252566065286988412263367589892),(1759,4686036006804967432240),(1761,4685972946511357853718),(1762,9445881521099197178046),(1764,423386197419933721),(1766,391843405828792327),(1767,549493036447842323),(1770,7969961814378463568008),(1771,4685909891719199383577),(1772,572008833883758630),(1774,160532187676709),(1775,468429893160902701),(1776,436884902143983641),(1778,68726725238869),(1779,135802303979684),(1780,1062975419295604903),(1781,34156250045217882449068076),(1782,69827377856572),(1783,563012082741321764),(1784,4686036006804967137335),(1785,2576175538225075449395465706487852),(1787,2089231806845364757556692634509316),(1788,255033179546553315131432206361),(1789,68723436593188),(1790,572024229798330447),(1791,572024229798355023),(1792,122408203811973330150506500),(1793,37783101295547712356753461),(1794,68725584339012),(1796,8486475169086804394118),(1797,69826370871355),(1798,1842033274382549031),(1800,68726725271643),(1801,127006345191602),(1802,15053106176229332729888),(1803,68726724976693),(1804,27203708975711765798461486),(1805,508967238012370989),(1806,4612122903329531928601),(1807,224855832338438),(1809,3763397025106856566790),(1812,4612235519711716900941),(1813,864774697043623989),(1814,1010196855158192875277879296077),(1815,1819524072808636460),(1816,563017029469773901),(1818,1062975419496824969),(1820,554003234286264358),(1822,240189082819664412155060797484),(1824,14610114074992051601452),(1826,27204041026120535947534340),(1828,508963938873499696),(1831,135805055565988),(1832,123616465476733266517180420),(1833,139104932995288),(1835,572025878461669447),(1836,572025877991931983),(1837,831929559901757939104627564577),(1838,8032641370782863038724689525047302),(1839,17114800281),(1840,16980025491),(1841,68725584339004),(1842,3837386691973973352455),(1843,563017030409134125),(1844,1035927980860309638),(1846,14462814842529937571886),(1847,797199263834374224),(1848,68726725025851),(1849,12953329760),(1851,572024230267854903),(1852,37782363340203724858834988),(1856,20937105661722705870220209271324483606),(1857,16711688345),(1858,436899746759057433),(1859,508942496047505425),(1860,136905372737560),(1861,139104932995303),(1862,441397847553171511),(1864,106115691372716),(1865,9076667379610442629270),(1866,1837538475210555468),(1867,100061396803607),(1871,1783494178157273166),(1875,68726725247027),(1878,1040455773300646064),(1882,255033179546521786635035754500),(1883,4169459613798484017169),(1884,9445881521099398504638),(1885,102266461061265),(1886,125905893957768),(1889,1153027620096893088),(1890,1819489987813892140),(1892,563003834994483255),(1893,4169428086951154196532),(1896,11812503697),(1897,17181909046),(1898,819738700769837109),(1900,1153061705292939424),(1901,936862535100989575),(1902,140754199298102),(1905,16712130686),(1911,11812520089),(1918,8855464099249048592480)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c206ec0dd0f51 0x3ec39084af1d3e 0x144c1b5875b0a1a 0x1405a8b170cc6) (w 0x189a257c2b7076a 0x156424580fb1112 0x374257833f0eaa 0x10c0348495044e)) (q (w 0x15b425f874d056e 0x7cc09787650016 0xea436481c903e2 0x4be1e7874d0016) (w 0x28e20f9c25f1ac1 0x194c0f881431186 0xc543c042278752 0xadc034822701ba))) (q (q (w 0x38c4005856d097e 0xed43a68e590bae 0xa3c15e848481bb 0x1dd4113876b10ee) (w 0x38c472c80dd0ed2 0xed409785d7056e 0x1a425f800b0ada 0x108c4f640dd8e9a)) (q (w 0xb0c36c87a6825f 0x1d8c3e680fb0142 0x28e449281c903e2 0xb843d342278016) (w 0x232c19f42e18142 0xb8411381e10aba 0x374021800b0efa 0x56c6848722844f)))) (q (q (q (w 0x170438e8d651196 0x89c21188c9025e 0x10e06e80430016 0x1e9c0f081471821) (w 0x18ec3be80a105c2 0x10e06e800b0086 0x13d2097c52f01b9 0xbf42ab8cb10b32)) (q (w 0x331c051809b0312 0x12142718ba90c2a 0xcdc097876b0ece 0x38c472c82250816) (w 0x12fc005856d056e 0xed400280dd1946 0x4be3a680430bae 0x4bc3ba80a10f41))) (q (q (w 0x1a606e80691946 0x1a40a1840b1a1d 0x175c15b8e311cb2 0x15b41da80050086) (w 0x1d3425f800b0752 0xf9c17c81d08087 0x1a6021800b076a 0x10c00583a90561)) (q (w 0xb7409240dd88da 0xed403480dd07a2 0x32c2021c0430016 0x2c0e882f902e2) (w 0x376021878a80d3 0x496002878d0a0e 0x379415b84c71691 0x38ba097c005087a))))) (q (q (q (q (w 0x175c0d48ba90a3a 0x1a603487648287 0x71a0adcb571209 0x163c1ae833b0926) (w 0x284443787b882e3 0x6747618da1050e 0x6740b88538833b 0x1834021800907be)) (q (w 0x49447183a90b1e 0x7c451c853b1ce6 0x1254034800b0ca6 0x2ea412b820282e3) (w 0x9120cec5d71bda 0x67428f81830142 0x1bdc398859d0116 0xc5474f86c50dde))) (q (q (w 0x175c718815b0f86 0x141da812f1cb2 0x22e045824482b7 0x32c417c872d0f01) (w 0x167425a809f1c8a 0x15541da8b931cb2 0x36b4437419d8bae 0x1ce40a18e2f0116)) (q (w 0x396409786c70dde 0x175c7338b93076a 0x4bc2708555033a 0x17145ac8c428117) (w 0x14740c58dec8287 0x50c3d48a071976 0xbc06b8799020e 0xbe46dd802b0142)))) (q (q (q (w 0x1bf41c9868d1962 0x22c19b86c70d36 0x12540978e591726 0x1384005856d076a) (w 0x1e4c0b88069024a 0x56c3ff402b8012 0x15b400481710056 0x49427080430016)) (q (w 0x6dc27d402b80d2 0xbe2de85a712c2 0x371423688c912e5 0x18ec347802f181e) (w 0x1a400583a90aa6 0x10e0158795024a 0x12543dd888b162d 0x15b40978069076a))) (q (q (w 0xac4098b930016 0x1e9a045c0dd0012 0x7ac0a780a119e2 0x1a4092800b0116) (w 0x2572015c0430056 0x10c01585530c76 0x2e00583a9024a 0x1532015c0e71435)) (q (w 0x3a543a1833708f2 0x37b40c489308087 0x111c4a7406984c2 0x22e362870d138a) (w 0x3762ec84250bf1 0x387a092c0090fa5 0x133a0a1c0d70162 0x56e147893d03a6)))))) (q (q (q (q (q (w 0x1efa0b8ce910469 0x62e3e487bd0016 0x676120823f0455 0x71e2e184bb10bd) (w 0x198a0e8c4e51b79 0x2adc3d8420389ca 0xebc0f242278f76 0x2400387d483cb)) (q (w 0x9161b58e568483 0xac61b4836710c5 0x13ca15bc1ef1da1 0x24f20d9c1ab0366) (w 0x2de207dc0fb03aa 0x3012170c32506b2 0x178c5b7431588ba 0xf0c2268bee864b))) (q (q (w 0xd6627588648677 0xda60b488f51301 0xdb21c9c1ef161d 0x35345508cb109ca) (w 0x22e205bc005016e 0x18f457e4027804e 0xf3e6658b76875f 0x8144804423874a)) (q (w 0x3041e48a4e890b 0xc1419f448b880a 0x10dc30385e71512 0x15b454d865d094a) (w 0x1b1c3a183411b5a 0x4ec0a286a70d5e 0x90c69b8e0b00f2 0x172424a87930d9e)))) (q (q (q (w 0x236c129860d0566 0x26640588ce70302 0xa3c056893d1572 0xc1627080ff12c6) (w 0x224c4e284430be9 0x21bc12b807912ee 0x2ae427083050bae 0x24f40c0828f11b6)) (q (w 0xc163c6896301fe 0x30a21a0c3070659 0x53c05d44af8a22 0xcdc54d88328177) (w 0x133e70a847308de 0x138e28e8ddf1bd9 0x1d0a272c4751339 0x18ec69f44f39c1a))) (q (q (w 0x144e3628a8c89eb 0x2a6a297c0ff1585 0x37822a6c5110cee 0x80c1174557839a) (w 0x80e14780b5076a 0xcfa2f1c6df0d71 0x147c6f24627974a 0x37b2346c737066e)) (q (w 0x129c2fc46a7909e 0x38d2253c5d7129e 0x4ac0b18c89032a 0x6560a78cbf1122) (w 0x1abe0bd8961128d 0x2eaa363c8b50949 0x17d2364c4f5073e 0x1b4e221849f068e))))) (q (q (q (q (w 0xeb61d680650871 0xb9a21cc28d0cd5 0x17447e46d98032 0xeba37bc409153e) (w 0x2a046af46fd83e2 0xc9620083248e0f 0x15dc2bd81830c21 0x2d46e18dc88c23)) (q (w 0xd8650683608e1b 0x344c1ab85ed067d 0x116c64a840d0966 0x1c56502877e8967) (w 0x1e4a1a4c34912f1 0x642894719800e 0x7fc14982488e3b 0x308445247218bbe))) (q (q (w 0x1c962f288fb0b7e 0x932395c64711c1 0xa3472047318b46 0x1a7c34480a71542) (w 0x1a2600b81230d46 0x492225cb270895 0x65448d4125800e 0xcaa0cac14f195a)) (q (w 0x314189473793f6 0x11d472c8d0e8627 0x182e305878e8ea7 0x26c23adc2771109) (w 0xc8c48388d5037a 0xb6416d824b0b1a 0x1e3c32781f10ba6 0xc8e0de815885b3)))) (q (q (q (w 0x161a2c6c0a10f09 0x16322b5c58f0ad6 0x182c3b2864f1762 0x1df433e87928ebb) (w 0x1dbc3b683451092 0x173c5d88baf19ee 0x39ca3b1c64f0b92 0x1e143c980f90cfa)) (q (w 0xdba3b3c64f1762 0x1f743fb87bb016a 0xf7c07c87630ece 0x29b467b8a6f1762) (w 0x26fc3e8436f8c9e 0x228400484370fba 0x33dc2e6859f06de 0x1dfc3278bb114de))) (q (q (w 0x182c16c875d01f2 0x1e4c13b821c86df 0x1f7c2d28d5716c6 0x29bc67b85cd0f9e) (w 0x1dfc1b785cf1762 0xb6407c864f0eba 0x2ae40da42d98f1e 0xa540d68549027e)) (q (w 0x1c00487d6836b 0x123421a886686df 0x27449144358bd6 0xfb42c983bb0da6) (w 0x167e05a83e904d6 0x2e3a305c25915a1 0x17f4264864f8696 0x28c1e88cdb13b2))))))) (q (q (q (q (q (q (w 0x7e422081bb0b26 0x8b40d58eb48993 0x224a3aec1f9106e 0x32123b1c1b51bfe) (w 0x6c23b3c5bf091a 0x2a4c11141b188b2 0x9de13b8ad910aa 0x202a040c0810461)) (q (w 0x7f46e7436f86de 0xd761ae853883fb 0x1f7222cca270efd 0x1e1229cc7eb0016) (w 0x183c3c747978016 0x6c620681b08c1f 0x1dfa3ccc2451391 0x43c07a47a1969a))) (q (q (w 0x11dc2a5886281eb 0xe5c39a851e821f 0x15c5ec4347868e 0x152e21b8d00872f) (w 0x53c18d8cd90e51 0x14b449d856b0176 0x1e3c3248e9103da 0xa8453082a1053a)) (q (w 0x7b612087e28177 0xdca120c5230fbd 0x2ee3c786490176 0x2ea14ec1e305a5) (w 0x110c6f940bb84fa 0x29b42c08eac84fb 0x25c41342a18976 0xa86150888e8637)))) (q (q (q (w 0xa840ca89ff0125 0x24e25d87811b72 0xc74652882f1911 0x1cb427d8ead06fe) (w 0x384a0cac14f0b6e 0x28ba150c5af02ee 0xa840fa89e305ee 0x15a419c814f0596)) (q (w 0x16bc5228e130c3e 0x8843d1813883eb 0x65c16680908443 0x3411081770332) (w 0x7d46cd816311d2 0x24540a78a450c3e 0x29b45398caf0b6e 0x16bc7098d8b04ca))) (q (q (w 0x882048c88f032a 0x5a40c881b91122 0x231418e89e31912 0x6542d78e130122) (w 0x32bc5398d8b04ca 0x24c0a7888f14da 0x18e44aa40918f02 0x5de16e892c8127)) (q (w 0x133a0cac25f0d75 0x144449a41978ce2 0x1e244f080908333 0x2444c78ed283eb) (w 0x99632087928443 0x11046ab8cc50941 0x25ec65787930f0a 0x18d432081f517d6))))) (q (q (q (q (w 0x24611080911da6 0x7d612e81bb0f09 0x8f2110cb331125 0x7740b1423d88de) (w 0x14444c642a18296 0xb365b6877e8597 0x133c35d828d0aad 0x34943c742f781fe)) (q (w 0xc740e982c2863b 0x108218ec0ff04be 0x3fc17b83738512 0x34943c7831d0122) (w 0x1e543c188cf0f26 0x29a049c7950126 0xd4c19642f79b4e 0x1e3a18ec32b09fa))) (q (q (w 0xc405e4353996e 0xa3c6358951017b 0x148e16287928843 0x8a2296ccaf0ec9) (w 0x2f60fc822b017a 0x2544055813b07f1 0xa342a843f998d6 0x11044d94551851e)) (q (w 0x15a61e188808aaf 0x14442f885a90331 0x15ae5168a4c8333 0x2b222c0c21d0efd) (w 0x16a6220851113ea 0x13f230fc2531991 0x10418e4639939e 0x243df4037806e)))) (q (q (q (w 0x29cc3c440418f7a 0x157c2478920863b 0x9fe13f877e8ce3 0xda2150c2a10ac5) (w 0x5e40ee85af145a 0x226c2b1821d001a 0x16dc150812d04ea 0x87620987d682f3)) (q (w 0x1f6c5f58c3b0f9d 0x34944cf879512f6 0x87418e80910b6e 0x247c2e482d9108a) (w 0xa8620387e4843b 0x87448f80091d16 0x206444d8ae286d3 0x34943ca890d04a6))) (q (q (w 0x1dfc2db82a10b9a 0x8741b487930882 0x24a150c91f063a 0x87429680911a82) (w 0x1dfa10ec2a1063a 0x24c306865b02f2 0x125429685b70b9a 0xc7410e85ef0ada)) (q (w 0x247c203878682f3 0x1f3a0bcc1790543 0x247a1b4c413080e 0x52c5974407880e) (w 0x298c3ab80650be6 0x8743168795051e 0x1dfc4d087bf0122 0x5e43c980090b6e)))))) (q (q (q (q (q (w 0x101e4aa831d080e 0x14b22b1c4130fb5 0x101c1b4831d0126 0x26244224093923e) (w 0xda42b180931a32 0x247c29685c9080e 0x1372049c179063a 0x182218ec9a50642)) (q (w 0x13f42d38ca50a6a 0x23a4186812709fe 0x20640068151173a 0x15b42db82831cc2) (w 0xc740498437043a 0x24e306877f123e 0x24c3ca862d12a9 0x243a049c1790f26))) (q (q (w 0xdb411541799c46 0x13841f583e906d6 0x14b405a809303f2 0xa8405a822d0122) (w 0x14b4048809303f2 0xa841da87848123 0x24648f84130122 0x32ec049ca99106d)) (q (w 0xa8624b84ac843b 0x17da18ec25d1765 0x1eea1b4c2610892 0x223c3d987b5176e) (w 0x11b43c984190122 0x37c43c6440799c6 0x2edc3e244498122 0x1e4c34580910892)))) (q (q (q (w 0x338c3ca840708da 0x1f1c43b880c8893 0x338c34584070892 0x3622203c79308da) (w 0x11262bc8035034a 0x17c224bc68b0f05 0x338c3ca44dd8d22 0x29bc4f7840689ff)) (q (w 0x184c3748e9e880f 0x434258452d86d6 0xcac16e84ca8a6b 0x37c43b4456380ce) (w 0x141455b82f90ac6 0x106444784b70a22 0x223c6f887b085f3 0x2443c682f90832))) (q (q (w 0xbe41d885d085f3 0xbe62b684190bde 0x3bc1d08311067d 0xbe43c9864308b6) (w 0xd12077c419080e 0x190c4c885cb0b72 0x1064447878085f3 0x1e4c2eb853d1cee)) (q (w 0xd16048878c8623 0x106407782f90622 0x28643bb40ef892e 0x1e5420c80ef06a6) (w 0x117443940ef99c6 0xc4628884dc85f3 0x1f1a1a9c0a101dd 0x1f143e187bf1d96))))) (q (q (q (q (w 0xec628289b68743 0x1ec4101c20310a1 0xec410187b4880f 0x80e3c6877f080e) (w 0x14f455b85050a59 0x1f945db84b71366 0xe8410187e10fc6 0x223c50c89ef0f26)) (q (w 0xd4c3bf84cd17d6 0x3bc20c868b0122 0x1d52101c78509fe 0x80a1a9c7b51d0e) (w 0xe8620c8b8708ba 0x332c1a042038406 0xed46414341867e 0x101e14484388763))) (q (q (w 0x86a13ac2750efd 0xa1209ac13504e6 0xdfc490427388a6 0xa162df848f1046) (w 0xe2421cc473093d 0x125e66d8acc88a7 0x38c42fa84c71209 0x74411644cd876a)) (q (w 0x32c400c84cd0b2a 0x110400283b1016e 0x4fc0a085e2816f 0x206c65d86da83a3) (w 0x133623d8d9e845b 0xcec2068ccb0955 0x11ec14a808a8957 0x218c4378db11c52)))) (q (q (q (w 0x38ba26ec5d71ace 0xa3c418452d8d4e 0xe9e1d3872a8ac7 0x156e2ad8c590c45) (w 0x17f2257c4af0efd 0x8243bf45b78a2e 0x172e21d84a08413 0x15ee2a28ad50af5)) (q (w 0x9640fd8ac50635 0x24e218dc5d7139a 0x178e6c6882109d6 0xb0c5d4817f125d) (w 0xdda2f8c25b109e 0x1dfa2c5c58b0c7e 0x86c3bf4127824e 0x87e10f877e8437))) (q (q (w 0x1dfa099c1330efd 0x88c3bf423b8476 0x17ce40c877e8447 0x1dfa096c12d0efd) (w 0x81c3bf4205840a 0x9b6136877e840f 0x1dfa09cc2110271 0x23343bf42838506)) (q (w 0x18b64bf877e8c13 0x1dfa348c8c70efd 0x24ac3bf46a793b6 0x1cb6524877e8e53) (w 0x1dfa39aca030efd 0x28c43bf47a39486 0x1e9e51a877e8f4b 0x1dfa40cca670efd)))))))) (q (q (q (q (q (q (q (w 0x21543bf4821952a 0x20be4d5877e9047 0x1dfa2bfc57f0efd 0x2ffc3bf46298c52) (w 0x20ce450877e9063 0x1dfa41ecc730efd 0x29c43bf46738ce6 0x2126698877e908b)) (q (w 0x1dfa428cde70efd 0x844167485599f6 0x217e523877e859f 0x1dfa0c3c1870efd) (w 0x22743bf4087810e 0x220e60c877e9103 0x1dfa442c9ad0efd 0x39843bf48899136))) (q (q (w 0x4de09b877e9117 0x1dfa0cdc2110335 0x5b43bf42118502 0x186030877e82db) (w 0x1dfa126c24d0efd 0x2da43bf4281890a 0x1d6e3ad877e890b 0x1dfa040c0810efd)) (q (w 0x9dc3bf47318e62 0x16a62d4877e84ef 0x1f5209ac1350efd 0x11f23bfc7d90122) (w 0x175c30c881b06e2 0x8fc56a8e1888fb 0x37b46d285791c22 0x175c714886310de)))) (q (q (q (w 0x223e10187788c33 0x1f8a448c2c50f09 0xd0244dc77f0012 0xf8c244884b0076) (w 0x1004123837f0672 0xb2a123c3e10c62 0x379473c889305be 0x10045a842cb8a22)) (q (w 0x81c136821a8673 0xdfe3d384da84db 0x65200fc411003d 0x16b4605419584ae) (w 0x212e18485c307de 0x16da44ec11d1bdd 0xff455a45b78886 0x144430c48a18782))) (q (q (w 0x194c0f88bf4914b 0x113c22f8b6e916b 0x257c53d83ec889f 0x137667a84dc9173) (w 0x1882461c9a30f9d 0x17ae2df85eb091a 0x14c2310c4370401 0x169410f48c58aca)) (q (w 0x2136175884c918f 0x1e241c88cc30949 0x11a43f448cd8f06 0xd3c28f48cf84ba) (w 0x147e12e85f91752 0x137a46acb1b1125 0x2e3c6f248e1807e 0x18f414e43338666))))) (q (q (q (q (w 0x23a65a9832e853b 0x24c4412c4071049 0x3322477c0a3017a 0x160227bc25d09ee) (w 0x49c14f48f58506 0x233e46787be91f7 0xbb426b83b30655 0x2e9c1e185ad082a)) (q (w 0xece6548b031a46 0x213402b8c41067d 0x21cc2d683c3001a 0xbd617683d505ea) (w 0xcfc006839b12dd 0x115460e83c5878a 0x23a21eac2f508ce 0xbd422a83d500be))) (q (q (w 0x11546b742f585da 0x152c4ec43d5867e 0xf0c19f446784ba 0xcfc22a8d008a97) (w 0x23a61d1839b0a96 0x3447ec0571db5 0xdf45dc8e689203 0xdf62ac88fd0652)) (q (w 0x241617a840d0f11 0x232e0f8863d1195 0x246248dc46d1695 0x2594432824509d6) (w 0xa54221843b1b92 0x2d423a883f129e 0xd8c2a58d00923f 0x1d8a490c56d1232)))) (q (q (q (w 0x175c0fc80691c2e 0x1d8e4a7843b0886 0x11dc5ae809d0439 0x218c0878920843b) (w 0x1a43b1821d045a 0x10ec6f682530c12 0x1fa44a784370886 0xbd41fe83b30ede)) (q (w 0x1494293850f120a 0xecc48f8764821f 0x2414087850f0ada 0x21942758806843b) (w 0x2d45578dc912ca 0x43c23a821d0ef6 0x43e48283b30a4a 0x37244b28359033d))) (q (q (w 0x233a10ec475016a 0x8721acc7e90e02 0x1c3bd8609813a 0x36545cb435986b2) (w 0x7e404e821d0fc6 0x37fc369822c843b 0x1dbc3ba84750776 0x37ec2ce808d043a)) (q (w 0x8641ac85d700d2 0xecc47081f91a02 0x241447482f507fa 0x135c25a85ad17ca) (w 0xbb408784df0236 0x43e2d08b42811b 0x87608d885b007d 0xd6617a83fd0f0d)))))) (q (q (q (q (q (w 0x1d9405a835f01ad 0xca41d680490ec7 0x43c3118bbb0c7a 0xd6417a83fd0766) (w 0x23f425d85a70b42 0xeb62ac82ed11d2 0xecc02480650ec5 0xd6417682c9053e)) (q (w 0x5942c18b448c47 0xeb419186230652 0x23a417a83fd11fa 0x12ec2d385a1044a) (w 0x35941ea82ed09be 0x246c2cf432385da 0x1e4c3c6821d0f06 0xeb601f84bb0b42))) (q (q (w 0x46c10c821d092d 0x1d921eac03f03f2 0x24141d98323075a 0xd6400382ed0592) (w 0xc8c04687948647 0xeb61e183c48647 0x50412d86651cd9 0x10dc1ea8807172e)) (q (w 0x8fc09d8b3b1a02 0x36dc4a182190356 0x46c0038097013a 0xeb40fc808d0f2a) (w 0x21344dc8913007e 0x8fe1ac80b50646 0x18f468084550da1 0x1dec10e876b03e2)))) (q (q (q (w 0x26e43ca83ad047e 0x1c1918913109a 0x2361d9808d06b2 0x1d9210ecba309bd) (w 0x33d43c3423f8766 0x253c28785890a76 0xff43ca879303e2 0xc8e48288e905ea)) (q (w 0x31d41acc455067d 0x10dc191863d1196 0x1494380432383e2 0xca2191c8e90646) (w 0x16140af81e111da 0x1ea20afc6590b1e 0x8d2194c7b908ce 0x156445843c39bd2))) (q (q (w 0x232422a83c30b12 0x16bc08d815f0652 0x135c5f284df0b42 0xf4c04688e9081a) (w 0xc8c23482ed0592 0x1e4a0afc2f50826 0xf0e21b85d50bea 0x134c4de890106b1)) (q (w 0xf4c08d83290786 0x143c2938131011a 0x23a4234832302be 0x1f2a1acc2ed05ea) (w 0x1e544a787e91a32 0xff419483590b82 0xbd41e98437011a 0xc8c4828469047e))))) (q (q (q (q (w 0xca608d815f0a1e 0x2ee4236835f0941 0xcfc1be855900ca 0xd662d3843708aa) (w 0xd646ab89950941 0x1ea21acc43707fa 0x244c1ac87b91966 0x143c2938329184e)) (q (w 0x8fc191846902be 0x23a417a82ed0592 0x14a421b808d120a 0xeb2046c08d0f02) (w 0x3404489884d0262 0x1e4404682ed1ade 0x1622046c2f50826 0x272c1f341318aba))) (q (q (w 0x57e239853f05f6 0x65e10b8011032d 0x8fe23a853d10c9 0xafa164c3a910e9) (w 0x2d414b42f58a5a 0x10c1dd86dd07d2 0x2c7446a40439232 0xb0c221843b0306)) (q (w 0x24345d480ff0e12 0x172a0c1c5d704ba 0x332c254429788e2 0x8640c485788647) (w 0x24c20c4c25b03a6 0x1014107432982fe 0x2f605080bc841f 0x14f42bd8d5d1c71)))) (q (q (q (w 0x8bc09e8ac686b3 0x20da09ec0b1033a 0x23ba018c93f0062 0xd7e12e81f919b6) (w 0x24ca1bec59519b5 0xd0e1e88343013e 0x33221d6cc3b0e99 0x110412e8cb3153a)) (q (w 0x22f42ad89408787 0x184a1d1c3a30a56 0x14f437243c58a9e 0x1cfc6d282ca87a7) (w 0x14442eb89671ce2 0xf560c684d08597 0x355440e8473016d 0x17b419140b78e9a))) (q (q (w 0xc8e20084890c62 0x91a22fc45f1175 0x119e19183e11576 0x11a648e872b067d) (w 0xf8c1d487950912 0x204224bc64b0802 0x119c3ca44a98406 0x89420083e3092e)) (q (w 0x12a224bc0d30c96 0x1fac00487dd000e 0x29741e344a9892e 0x1c46143c799c6) (w 0xf1c3c384d1858a 0xd821e3c4970952 0x192c3b6841b0232 0x1dbc46984b286c3))))))) (q (q (q (q (q (q (w 0x12541628361000e 0x11a2162c64b0566 0x12241f184670752 0xd8632583e50802) (w 0x1fca20dc2c5111d 0xb1420d811919c6 0xcfa162c49506c2 0xecc64080d104e6)) (q (w 0x283400487dd08b6 0x21ac1f281190fd6 0x8941e382c50efa 0x2832068c64b092a) (w 0x46632584010226 0x192c20083e3067d 0xb1408983d8858b 0x224408cc64b0232))) (q (q (w 0x34fc6c88a38858b 0xba4176816d03e2 0x315c4198b2b0bce 0xb14206845b0c96) (w 0xba60f88a3882db 0x116c32581131a25 0x296a1b0c2c5081a 0x343219dc40d0676)) (q (w 0x116c32582731996 0x7040cd4273881a 0x124c2f3860714c2 0x34fc45a81f105d2) (w 0x192c1b0833b04e6 0x116c08c80d10c1a 0x1e42068c16d058a 0x4b40064119800e)))) (q (q (q (w 0x1e1c268838282db 0x9ce0188e228337 0x7e4001808917a9 0x181455486068007) (w 0xa545ee893e8113 0x8141088580858b 0x170444082348423 0xa446b642e9840a)) (q (w 0x313c5db8e291c16 0xcee2eb89670a7a 0xac42a3847b06e9 0xd867338e2e8563) (w 0x301a1bac28f0351 0x1eaa1c1c29500d2 0x243f543c796d6 0xc240aa43d98fba))) (q (q (w 0x34414d87ac82ab 0x106e02d890287cb 0xbd40ca8ad51679 0x2d9414b86ef066e) (w 0x9da14bc5d70202 0x2d4c19342778afe 0xc9e2d7858085eb 0x78e32981e305b5)) (q (w 0x1d6a16dc209043d 0x219c5ba44678c92 0x124e2dc85d088d3 0x94224bc0c70e59) (w 0xec43a64251840e 0x12a62d585808763 0x1e42259c10b05a1 0x7400644d1868a))))) (q (q (q (q (w 0x1200ecbdb01ca 0x8140ab44d38a12 0x135e5f5878682af 0x3226fc3b30f61) (w 0x169c46f452598e2 0xd5c19f848f061e 0x17ac52c897d0dfa 0xcfa187c5530c7a)) (q (w 0x10142c54357916e 0x14b61b889c88a4f 0x14fe2ca89a71cee 0xc4041c0170105) (w 0x2443f1454f906e 0x15ee0a3827e8abb 0x11f22c1c205046a 0x243421ec43d088a))) (q (q (w 0x1e243ca87930016 0xc562068314888b 0x5aa17cc40d05f1 0x1840064585824e) (w 0x1704440823a80c3 0x20bc0a382e88b17 0x33143c442e9840a 0x165600587868b1f)) (q (w 0x3e4650459f8f0a 0x81439a800c8b4f 0x169c06180bf01b2 0x31c2cf40d981f2) (w 0x364072841101b6 0x39420e879101f2 0x1e2206cc0f901b2 0x2fc03084119986)))) (q (q (q (w 0x1042030c0d90186 0x18406c80f9185a 0x32e10280ca80c3 0x17cc00683c90ce5) (w 0x3206cc00b0f0e 0x93c06c80c918f2 0xd4407c82b3055e 0x1114129800b0f0e)) (q (w 0x29414385ef092a 0x36617480610eca 0x34036845900fd 0x1cb40e181b90192) (w 0xa1c222825301b2 0x17bc1a8849501f2 0x29400587870196 0x1fe17480610eca))) (q (q (w 0xb1c0f282cb0f1d 0x3663c58a23037e 0x1b406c827f0be5 0x8d4064800d0f46) (w 0x1e1c065807f0476 0xd4407c82050016 0x1e540308765014a 0x160c2c0406d85d2)) (q (w 0x11e4266407f840a 0x1fc143881b01b3 0x94c4868ded069e 0x1e1435585810f0e) (w 0x29424a820500da 0xf5a036c2e90f2a 0x2c3c2845d081a 0x1b42d185c70f0e)))))) (q (q (q (q (q (w 0x163a036c0610b1e 0x80c3c8406180c2 0x1e12030c06100da 0x16ec48a406d8d56) (w 0x6e6323845e80ff 0x13520dfc5e51565 0x1da20e1c7ad000e 0x20e43b241e59d0a)) (q (w 0x93e0f6889a8407 0x1d32165c5051931 0x20e439842e98cfa 0x107620685fe8823) (w 0x212a222c5bd0ce1 0xa9414e445f891e 0xa96718874c853b 0x1d320b8c20502e1))) (q (q (w 0x24458f44cd8aae 0x8562a482148aaf 0x245a097c12f0e99 0xab44e045838a0e) (w 0xac617d82b0855b 0x2942138c00b04e1 0x12dc23245a78a12 0x137600284dc88cb)) (q (w 0x16e616089bb057d 0xa9a2f3c03f09b5 0x15244c542a78812 0x42c74889a88bdb) (w 0x9a60a382688bff 0x14fa01ecad50079 0x8ac11781ff035e 0xd9c06e86c68457)))) (q (q (q (w 0x253c24040dd894a 0x199c218453f8cee 0x181e23287490c0b 0x8aa309c0dd0941) (w 0x175c1478e771cce 0x16c4b4800c8457 0x192e03381668c47 0x32b232cc05f13d5)) (q (w 0x29f2094c1670252 0x16ec5728233137a 0x19ce2208cb28ce3 0x19c20480c701c1) (w 0xf041fe88ae8cfb 0x198c27489428d57 0x1db2274c597016a 0x27da331c77b000e))) (q (q (w 0x8cc11c82870b5e 0x17140a787450156 0x1b7600b81228da3 0x15941bd856b03bd) (w 0xc242e185310976 0xdee4598c0483bf 0xdec5d284550869 0x31c60d44359142)) (q (w 0x117c5d2835688ab 0x256075809486af 0x1742075c2870aad 0x54427e445f8b6a) (w 0x53464744fd861a 0xc2439b414d8186 0x5ec10581288a63 0x59c0f381dd0272))))) (q (q (q (q (w 0x2372094c14f02d2 0x4560638115029e 0x20b209cc2eb0b65 0x219a0eec8ad164a) (w 0x53c311420b8792 0x8cc2b882388aaf 0x15ae0a781688acb 0x340f3805b02c1)) (q (w 0x16bc2d8820d0d5e 0x536512814d029e 0x144438d8e171595 0xfac1b583e882c3) (w 0x53c2b0882887d7 0x5362de814d144a 0x49c00688c90c51 0x15940b34571825a))) (q (q (w 0x8d41b281628acb 0xa442a4886e8b67 0x85e23a82168a93 0x180c39483550ab5) (w 0x6fe2f2852b037e 0x16fc24684570c49 0xe42c2817a86ab 0x17ac19f40398292)) (q (w 0x5d4125808888af 0x304c00640898556 0x11e1e48047174e 0x1eaa0bac48714fd) (w 0x92e3de80d10536 0x149c44c80470111 0xa141bb81c50bca 0x12241f08d3d070a)))) (q (q (q (w 0x10cc191844f0802 0x2dbc2ac8574808f 0x300c2308451067e 0x13cc2c140898912) (w 0xba0e2ca571086 0x58a017c68f12ba 0x113466540398072 0x1cf420684b1095a)) (q (w 0x7a40d04285883a 0x932037c12b00de 0x227c15f412b817e 0x7a627387bc8343) (w 0xaae3d580050f59 0xd7a137c26f066d 0x34c3c983c30882 0xb9c702432387be))) (q (q (w 0xdac42142e7813e 0x386c1a784f11126 0xa34315853b0aee 0x109423682870512) (w 0x13dc1e187b086bf 0x974220861286d7 0x48c34f873286ef 0x88c16e861e870b)) (q (w 0x193a1f0c03f06fe 0x379404c809f0c0e 0x15ec2d9441d9c0a 0x10ce01f8205010e) (w 0x69411483471d4d 0x1aec14682c10396 0x2fec25283670d1a 0x110457884a1111a))))))))) (q (q (q (q (q (q (q (q (w 0x72e2138b5e834b 0x9b40f08039177d 0xe601f82db1106 0x3b144128e010eb9) (w 0x9742f882bf0512 0x434071422990b6 0x2e9c20287b9018e 0xc443d843478916)) (q (w 0x66c3c943118f6a 0x3540e8822e8337 0x16c407c81a083a3 0x1014063820f1baa) (w 0x83e27585908343 0x12242458ba70341 0xe1428f41a18b7e 0x44c13a8ed8870b))) (q (q (w 0x143c3444d8c7e 0x12b620480e488c3 0x24741aa83a3067d 0x1e021aac5e50c5e) (w 0xd7c25143a38cfa 0x20dc47588cd0722 0x16fc2f280e10156 0x12b408480f90812)) (q (w 0x3e41bb878f0f26 0x19c3c1878d095a 0xd521afc7890746 0x21f464f43558b7e) (w 0x26c051875d0156 0x11042648cdb04b2 0xd5419187cb0f8a 0xe8c2b681f90812)))) (q (q (q (w 0x1d721afc78906be 0x1d9c04d80a30156 0x132447c8cdb04b2 0x18043e581390882) (w 0x102403383230f8a 0x99c1aa856d03f2 0x4e63c483a306be 0x29aa191c1d51d6d)) (q (w 0x3b1416041398272 0x11e318804686ab 0xc2c1afc0230019 0x68403383110617) (w 0x122c023834704ba 0xea431d85348343 0x100424481a10623 0xd1e02387928343))) (q (q (w 0x1e3c4e6820f0311 0x250c14382890eba 0x3e454f80ab106e 0x6260fc85bf0452) (w 0x4343fc894906bd 0xd1c0c488031c06 0x1224023809b0146 0x6260d0848b00ce)) (q (w 0xea431d88d70961 0x100424484950312 0x11c18582308313 0x624188848b00ce) (w 0x4e609c84010912 0x29aa044c63b0111 0x4e63c287830272 0x24dc14481d31bed))))) (q (q (q (q (w 0x27407b81f916fa 0xe146fd418981fe 0x69c04e879d0bb6 0x3fc2f88937057e) (w 0x13dc3a641a184ba 0x201a107c7f10fca 0x14243f7824f09ee 0x83e2308231041e)) (q (w 0x24ca114c7430789 0xec433988150696 0x1e1c3a683b5025e 0xc2e28380a30ada) (w 0x201c1e184f70ff1 0x11843c4830b049e 0x4e42ca8139041e 0x14cc03741398f06))) (q (q (w 0x17c424c8cda80df 0x93e28d8cb2841f 0x112a09cc1390f09 0x5c0fc8689041e) (w 0x15cc569420f90b6 0x1bc0bd81bd0382 0x179401f816500e2 0x8443c0407180ca)) (q (w 0x1d520b2c7930272 0xf1c25283910212 0x115407c85ef0f5e 0x320dec4090dee) (w 0x94011821b0412 0x181c3d88d4b007e 0x94c0328099013e 0x25c41b380dd0eaa)))) (q (q (q (w 0x3fc5618b63157a 0x15b43b487af078e 0x49c11140238bde 0x11b406e8bed04a6) (w 0x18410284410942 0x6f401187890383 0x17240b285ef0cbe 0x702011c56d0272)) (q (w 0x1ecc10888070cbe 0x4e42e480230fde 0x8443da40238ada 0x217c0a941659016) (w 0x6fc25e833f091a 0x16fc48e862f107a 0x4e40b2879302a7 0x5b473441658046))) (q (q (w 0x3840b6c0c50182 0x7060338409037b 0x2ccc5fd841d0901 0x79407f8b6306ce) (w 0x1ebc1e381c10ed2 0x18120f2c5ef000a 0x1d24232809f0132 0x11041f087650f16)) (q (w 0x49c479430b80c2 0x19f418587888623 0x4e4306816503ca 0x8e3c1878d0046) (w 0x33b40b2c8eb0ded 0x7963c985e50f12 0x1b7c66f8e8d0d71 0x2bdc17185150772)))))) (q (q (q (q (q (w 0x119407b84b70d42 0x1bc75d807085c7 0x1e2c01f826d0506 0x1be2f28ced0ea2) (w 0x1a8c66f8ddf1bb9 0x2be423282e30dbe 0x12dc2c78765157a 0x8c09c81e500de)) (q (w 0x1be3c687890f26 0x1c62208a690ded 0x1b8c44986d91c09 0x2dcc252843106ce) (w 0x2bc407b8abd0942 0x796038858f0882 0x2d1c00d8911130d 0x3dc21842e3896e))) (q (q (w 0x1dd409080ff0d3e 0xb8c4a2801b04be 0x79456485110bfa 0x1e242208af100e2) (w 0x1be011813900de 0x1c63c981530f1d 0x5ac07c825310ad 0x79603386f70446)) (q (w 0xc2e3b282250381 0x120470280190665 0x2d8c4468bfb06ce 0x183418580ff0a5e) (w 0x20ea185c441000a 0x5b42f983f10416 0x8a2105c0670812 0x1d2421886bb0dd2)))) (q (q (q (w 0x94c1058775096e 0x2fec236836701ba 0x2bc400284a1094a 0x82e112860d0882) (w 0x19c204816d01c5 0x89410580f90b1e 0x181c3c640e38616 0x38c07f809f0132)) (q (w 0x1e2403884410616 0x8e011813900de 0x1e0a037c1c10ed5 0x91a011c4610046) (w 0x1bda023c0470422 0xc92038c49511ae 0x804088832d08a2 0x26620083ab00ca))) (q (q (w 0x43a038c0710ec9 0x122409b83990ace 0x8142df8235028e 0x1c6038802281c7) (w 0x21c071836502d5 0x15f2043c12d00be 0x38e6f28ca70442 0x38a087c7a509b1)) (q (w 0x43c28785790a82 0x94c12f825703aa 0x14a404c83530eaa 0x32088c03f0ada) (w 0x12240658d97010e 0x4443d940878802 0x1e4c2b68489010e 0x2ee4522827e810f))))) (q (q (q (q (w 0x81409984850446 0x5b631085fc8223 0x112427741c186a6 0x70412f8deb09da) (w 0x2e4c25b8de51ce2 0x15b43d987b112b6 0x3409681108383 0x21c0e080cb1b2e)) (q (w 0x100424485bf0f26 0x446287810e810f 0x7cc129825701c6 0x3dc3a88e8703aa) (w 0x26601f809906a2 0x1e2c3a8851102d9 0x38e20084891d0e 0x1e2c28882e315ed))) (q (q (w 0x26407182570f1a 0x122403880870f26 0x4e4011856d008e 0x2243c740478f06) (w 0x392011c023008e 0xc844944047821a 0xfc2f384d905d6 0x8e011846080e3)) (q (w 0x8c401f81e500e9 0x8a03ac1390046 0x1d4281408793ca 0x19f40de40758046) (w 0x69204cc0670812 0x10cc071c7690b1e 0x1dc43ba89e70a0e 0x21c2df80230132)))) (q (q (q (w 0x4e403a81530f26 0x1dac33e806e80eb 0x1e22037c13900ea 0x1d6069858f034a) (w 0x120429f84c71c09 0x1104250852f06ce 0x12fc5c9887b01fe 0x18343c9878100ea)) (q (w 0x10cc163407587be 0x99c2df815300ea 0x1bc09c8023010e 0x224133406f8f06) (w 0x39a2037c06f0046 0x19c44181670292 0x7b428487e480eb 0x11044cd40878012))) (q (q (w 0x1f92044c7ef0fc6 0x140c044850904e2 0x8c401f881700ea 0x2642e084328133) (w 0xb7410e40998462 0x2643c941539326 0x1bc0118139010e 0x26628387e0810f)) (q (w 0x5b600481ed107a 0x12fc01c80e30ee1 0x6405b40e38ada 0x1f8a0dec12f0762) (w 0x21ec6bc81bd0132 0x2d8c1b383428133 0x3fc29783b5025e 0x7063d787ad0882))))))) (q (q (q (q (q (q (w 0x11fa0d2c0ff0349 0xbf417d8e1f0e3e 0x1f7c58b89b5025e 0x38c0e08089034a) (w 0x15b43068099097e 0x4b448488828113 0x162c06180bf001a 0x33c128409980ce)) (q (w 0x232465e8895046a 0x94c2548223024e 0x2645b1846d01ba 0x184219887b0882) (w 0x1e4c04485c1040a 0x1bc011813902da 0x1bc2ca8783010e 0x11473440238f0a))) (q (q (w 0x19c47f404582ce 0x1e1c011806f8812 0x12043c78f09a6 0x21c03787e304ce) (w 0x1c92043ca6b0046 0x134c3ef40898c66 0x315c04440998fde 0x219c55a86268113)) (q (w 0x4dc03885b105d6 0x1e94444821b0bce 0x44205fc03f04ea 0x22405f40c384a6) (w 0x33e01180870113 0xe4a06ec5bf04ed 0x1d64071c127053e 0x11044b885a90446)))) (q (q (q (w 0x1e3c10182750f26 0x3743c48023010e 0x33e0118087019e 0x21c06780890461) (w 0x8c043844d0046 0x9d462387928113 0xe4456184a5019f 0x143b7875701fa)) (q (w 0xfc15b89e51072 0x1e3c0448099010e 0x21e04485950046 0x224043823108c1) (w 0x22a43b240878f0a 0x8c043863d03e2 0x58c02b81588113 0x2660f8829d02d6))) (q (q (w 0x2263c280a10111 0x7c416988fb0131 0x22413a87a10c7a 0x148a011c023010e) (w 0xbc4292408789ee 0x71c0a88309054e 0x19c20483568113 0x2843b280998612)) (q (w 0x21c3c440dd8046 0x28c1e5408781ba 0x19cc5bd81118136 0x1f843a683b50762) (w 0xf0c1b787e4826f 0x118453c81370a16 0x4de06e8789010e 0x192c0b481910fe9))))) (q (q (q (q (w 0x230209cc14f00ce 0x3743b78005010e 0x28401181370272 0x40c0e7807a810f) (w 0xe341a68051035a 0x964028c6b9157a 0x19b45ef86990cea 0x26c2f48661104e)) (q (w 0x2dec1e88cdb0032 0x1dac09c87a903f2 0x1f2c0508441076a 0x7a402087bf0a16) (w 0x37404387c70f82 0xdc00640878046 0x55451d83cf0792 0x165420083a50612))) (q (q (w 0x21c081c023006f 0xfd45d28b52810f 0xc242a98c670812 0x21b209bcb130b5a) (w 0x13dc1b581390786 0x148c12e87890992 0x374043856d0046 0x1ea409c8e2a82ab)) (q (w 0x397209cc02302aa 0x1bb4397850d05be 0x2dec1e889750bd2 0x1f2c1da84410272) (w 0x1f040f480410f7e 0x8c27080dd02aa 0x165209cc0870ada 0x8c043813911b2)))) (q (q (q (w 0x1114472827a810f 0xae451241398c66 0x56606e852282ab 0x21c011814d0f01) (w 0x5b60f3816882c7 0x158400686af00be 0x16bc106882b061a 0x53c5128155182e)) (q (w 0x21c0118ed50546 0x214c06d415582c6 0x64085809b1ad6 0xed466e83b108a6) (w 0x1104033878f0f0e 0x1dba06dc1f90f12 0x19d402841638142 0x19843368bdf1d92))) (q (q (w 0x26c28586f90d32 0x1ddc66385e90032 0xed40508cdd0762 0x110466d8163000a) (w 0x55406d82cf03f2 0x8c27080dd02b2 0x237a028c0870566 0x17d424f85d508da)) (q (w 0xe1c28787930882 0x1e241d78587179e 0x1440f8863d0aa6 0x8c01b80870046) (w 0x5ec2b08c44806f 0xc9c1038127001a 0x23d444588850be6 0x2322028c5bd0506)))))) (q (q (q (q (q (w 0x32c656800d0266 0x1e04102814f12d2 0x207a043c0370046 0x136426d850f05ba) (w 0x115a06dc4bb007e 0x37648e862f037e 0x1ca40bd82070435 0x8c02887928267)) (q (w 0x1dc1604051806e 0xcdc37781431d8a 0x1de1c780ff0716 0x1b1433581cd194d) (w 0x17f46ef81210d3a 0x1444262801b1bca 0x23045778ac9128a 0x5562208af10ee6))) (q (q (w 0x224c371854d05cd 0x2fec1c484310d76 0x3fc29780f7111a 0x1e3c2208af102aa) (w 0xdc01180db0132 0x1a7c36640998882 0x176c6ef8ddd04c6 0x14444c284c50bfa)) (q (w 0x1f0c0c78ac9128a 0x110404c87c701b6 0x14404380370046 0x3743c940518f12) (w 0x3aa043c5bd0aa6 0x7ac0f08de112c2 0x379428785890392 0xe1c23683670902)))) (q (q (q (w 0x3fc29784a1111a 0x26622085530c1a 0xf7c04c81370ec9 0x21c2de855301ba) (w 0x8c02880370f06 0x21e29180518f12 0x88a04cca790555 0x32b446481270b66)) (q (w 0x3762de8205029e 0x2da04cc0db0131 0xec400c8d55047a 0x110442a40198fc2) (w 0x2dc0de87e4816f 0x26422080db0032 0x8c043844101ba 0x663c48051006e))) (q (q (w 0x1e02043c8910f25 0x26601b802301ba 0xdc04c81bd0f0d 0x1e2400c856d00a2) (w 0x8c09c80be8033 0xada028c0370032 0x1d8404cc27501c6 0x144067897104ee)) (q (w 0x8c01b85bd0406 0x189a028c0190f1e 0x136c0388c0b06b6 0xc2425d803f09b2) (w 0x1c405b878a80e3 0xdc3c780510bde 0x6418787890046 0x25c43ab40518046))))) (q (q (q (q (w 0x80c41184370132 0x3662038c7930e9a 0x14dc09a89270412 0xfc26c84db06b6) (w 0x2dc3c580998976 0x643c780710bde 0x1c60288023006e 0x90400280991df9)) (q (w 0xdc01180710fbe 0x2b0a028c0510032 0xebc07c8793070e 0x7c43c487150afe) (w 0x8c2de801900a2 0x663c28103006e 0x29c2a784070d05 0x213c2a84037802e))) (q (q (w 0xc8c2518e490512 0x7541c88a6317a6 0x144436e40518202 0x1a9435d8e711bf6) (w 0x24dc26785f1039a 0xda038c25d01fe 0xe107811d0006 0x26c333860b0d69)) (q (w 0xef43698922806f 0xfa41f6800f0b26 0x2660558903047a 0x29e66d864f0ce5) (w 0x3ae205bc0c70475 0xea431d8553005e 0x17e40c685f4805f 0x1f0c41c8772817f)))) (q (q (q (w 0x3762a7885a819f 0x2dba071c25d0311 0xfbc1fe8435117e 0x641e085bf07fa) (w 0x3de54c894281d7 0x40e0b78b351c2d 0x22fa08ec0671069 0x123c246833f07fa)) (q (w 0x1e54075c0eb0032 0x2c7414b803c826b 0x8cc0be894a807b 0x2fac3c84137846e) (w 0x74c00b8df68273 0xb0c5ca89310512 0x5560fc825d1c3a 0x4de14381371c5d))) (q (q (w 0x1e4a0acc4030925 0x5d419f416388d6 0x5be32383a707c6 0x5d63e084410f95) (w 0x11043ea417d8f7a 0x23443b64189900e 0x63e3cd87dc831b 0x1eda076c0ed16dd)) (q (w 0x1e420c8c0d10536 0x244437041a5912e 0x96413086b4835b 0xcf418182f4837b) (w 0x6fe1bd805f05de 0x17c0b58021190d 0x113c1704021801a 0x706184842280bf)))))))) (q (q (q (q (q (q (q (w 0x327c0608ba711fd 0xe6c1818c60838f 0x2843e841cd8812 0x7567418782839f) (w 0x2ac20f2c0a10fa9 0x79e23c881b133a 0x7ae05a81f91d01 0x28941068d990251)) (q (w 0x80638e8cc083e7 0x2e5a0cbc097032d 0x3f402541fd83fa 0x24342cd85f68097) (w 0x234364420b8bae 0x86e22e84f48423 0x13ec2d68d491add 0x17042a9814f1972))) (q (q (w 0x264c1e180a6843b 0x29e22080a304ba 0x361a110c63f0509 0x6443e442298abe) (w 0x4e43c34191901e 0x1f34741877c8477 0x9466818790848f 0x98e3fc8ac51011)) (q (w 0x1fc3ca8e97047d 0x1e1c3c4841310b2 0x1cea133c7910272 0xbb419787270b5a) (w 0x99c3c942718826 0x105a133c791068a 0x211c3b288af0b46 0x99c3c887870e9a)))) (q (q (q (w 0x1e12133c7930272 0x4e404342778e9a 0x4e40cd878f04ce 0x9ee21d860a84cf) (w 0x99c1a28d350f11 0x1e52142c23b0f22 0xc1c459429d91ce 0x3664138832b1c12)) (q (w 0x104c04882ed189a 0xa1414e878284e3 0x97466f42858f22 0x1f8c0aa87ac853b) (w 0x3fc3c880910272 0x1ec4282820082ab 0x3fc2db86ef053a 0x806239846f04ba))) (q (q (w 0x57c0cb811f1c89 0x38c3d885051bde 0x16dc3c682010b96 0x3fc03f827102aa) (w 0x17bc3c880910272 0x99c142825d079a 0x224a071c78f0f12 0x93a08fc1f90bc2)) (q (w 0x7543b241558886 0x105a0eac791032f 0x11d4100c7651dc6 0x4e407187870f12) (w 0x2edc10042858f22 0x1e440718345050a 0x242a071c78f04ce 0x1e52100c2910516))))) (q (q (q (q (w 0x97404882631be2 0x1a2c20786370f06 0x38c09c85ef04e2 0x802131c2670f22) (w 0x89c6278a01113a 0x98c3d987b10f76 0x9c434586370f06 0x17bc048813900fe)) (q (w 0x1e44071840f04ce 0x7bc3a840e38f1e 0x38e071858c8403 0x110c24c826b1245) (w 0x75607181d4844f 0x196a131c0e30ec9 0x98c20f89c708be 0x1e4413382b30bde))) (q (q (w 0x38c07741d583aa 0x1ef2071c1d50f22 0x38c2b682d91762 0x38c3c8898f0f22) (w 0x31b411d40ef8142 0x168c45741d581de 0x1e44409841300c6 0x99e2da806284c7)) (q (w 0x7543c2879104c6 0x5541b1811e84c7 0xa341eb88b3023f 0xdcc5fc88010b46) (w 0x104c0468063185e 0x3bc07187f701fe 0x1e4413387910476 0x1e040ea82630f0a)))) (q (q (q (w 0x18c128878480c7 0x18e050879114da 0xf5c19b83630a95 0x3441a8025010a) (w 0x104c60288731b32 0x26fc2e584370886 0xc743d587af08ea 0x190432687930142)) (q (w 0x1e4411d80e300c6 0x31b43d7402581de 0x1934077802501fe 0x1e4411d80e300c6) (w 0x200408f833e804b 0x23414688bf0ad2 0x2fe41b982bf0826 0x1eec3fb825d01fe))) (q (q (w 0x28401289970fba 0x193431a80ef0ada 0x8ec071879100c6 0x38c1328062804b) (w 0x3c338411f8f22 0x4dc11b866d0b56 0x24403f81e4801f 0x25c49183ec826f)) (q (w 0x26fc22185cb013a 0x2cc007415588ea 0x16ec0aa80ab015e 0xa1c3c88025026e) (w 0x8ec077811f1c3a 0x73a007c0a10f0a 0x18c326800f00fe 0x163c01280e30f22)))))) (q (q (q (q (q (w 0x18c32680ef01a6 0x355a007c79101c6 0x3c3ca40258272 0x38c3c880630c6a) (w 0x18e23d8dfc801f 0x2be3c8800f032d 0x38a077c00f0ec9 0x47e3c987911ca6)) (q (w 0x1e5209bc07f0ed1 0x9408f80af10ee 0x1e02012c00f108e 0x1e4401281371936) (w 0x1e445c28785001e 0x96007884701c6 0x3c3c48e8901c5 0x127a012c0250f22))) (q (q (w 0xec208fc4a11cb6 0x13dc400413785be 0x19c07280f905d2 0x1d340778791083e) (w 0x140401281390f0e 0x1e2405780e30f22 0x3e415d8c9e815f 0x2e14123847505d2)) (q (w 0x9409c878701c6 0x3bc3c8800f083e 0x17a437f400f8f12 0xba417e870b0202) (w 0x175c4d7847500c6 0x3c09b874d0ada 0x9405780e30f12 0x13443ca81390f0e)))) (q (q (q (w 0x3c31a89c6801f 0x32dc3c880ef01c6 0x3e071879101de 0x9635a8e2301ed) (w 0x20dc0748a990d25 0x414149824908e2 0x25c49880170bbe 0x356c1df406383f2)) (q (w 0x48c34e84b90b3a 0x150c23b8616815f 0x3a60f6880681c7 0x336c35a8acb0125) (w 0x1efa049c1f90c16 0x92c3ed40ef87ca 0x13b448584ee81ef 0x3be07787e8826f))) (q (q (w 0xc5c0f380b30635 0x3a09cc5d7139a 0x2ba0aac787026a 0x243404e8097093a) (w 0x1a40fc85d71262 0x10ac19a8d0a815f 0x33bc26141cf8de2 0x98428e8dec83ab)) (q (w 0x385c2cd860a83cb 0x7b609a878683cf 0x5be1fd845b02dd 0x37e2031c25900c5) (w 0x754081423b83f2 0x37ec70b860b0876 0x70c3dc410383f6 0x75614780bc8387))))) (q (q (q (q (w 0x7ee12d832918b9 0x24c401881d50105 0x75612e828f18d6 0x171c064820d1d25) (w 0x1fb414d87fe848f 0x92e54d857c8493 0x254207bc0f70fa1 0xce2128c28f04e6)) (q (w 0x1f8212cc3a51996 0x32075c80101d6 0x2b3a131c9fd07b6 0x238c19f4265886e) (w 0x4ec23688f084cf 0x9c6147895107f2 0x98e25d89ff04c5 0x12ec1318c0b1165))) (q (q (w 0x284355878484e7 0xa1600783190f0e 0x2e5412d82550475 0xa2411d425b83f2) (w 0xb0c15f893102fe 0x7e45ca80ff04b6 0x96e00c83d882ff 0x2ba142c2850f25)) (q (w 0x195416b8253158a 0x12542f785c90ada 0x1d5c0f7800f0c1a 0xc4143804b0f7e) (w 0x250c01480d701f2 0x15345b040af8162 0x2bc674878b0a16 0x2c402581d70d76)))) (q (q (q (w 0x18c03486b10d7e 0x2be00785d7058a 0x12d43c68a3d0f0d 0x4ec05781cf0b3a) (w 0x1ad405887391286 0x25c01286b102e6 0xb14031806903f2 0xa14050809d0bae)) (q (w 0x14c2057c0a10f0a 0x1e041fe8b210cb2 0x2bc3c2878d0f0e 0x308c6fd40af8142) (w 0x8b455886f3158a 0x1b4c4e680e30272 0x11d440d809d0bae 0x33fc3a0413989ca))) (q (q (w 0x10a0b9c475048a 0x4e40b9891904f6 0x139467a881b0da6 0x175c057860908ea) (w 0x10e1428183050a 0x2be56580310049 0x4e6007804303d9 0x24a0b9c27303e5)) (q (w 0x373459380d70932 0x25c4a181ab1aee 0x7e46db80b5013a 0x1e0c0b98780839f) (w 0x1e340e781738f2a 0x73e14280430272 0x73c0f7c0190fb9 0x73e00780430142))))))) (q (q (q (q (w 0xa2404b807110c1 0x17c470e825d013a 0x8743c741f381fe 0x1e543c08071043b) (w 0x1e7430584370f1a 0x24dc2f881a703e6 0x73c12e80ff1c3a 0x10c09c80a103de)) (q (w 0x8ea021c00f050a 0x18c03481f9036a 0x2ce2031c00f03da 0xd640d9849b0066) (w 0x199c0918dfb1562 0x2d6c5ae85110d46 0x27744e68e290c32 0x3c284853d189e))) (q (q (w 0x146c36540338bae 0x1aec13e88db066e 0x12dc2f681371562 0x37fc2708d790f62) (w 0x3b209bc5d7001e 0x22fc00689e90192 0xe5c3c383fd037e 0x110c08140ed8f06)) (q (w 0x1ec40f281370c16 0xcc3c7808d01da 0x37fc031809d012e 0xf3414280430bae) (w 0xce00781ed0b1a 0x12dc2888af90205 0x143c1fb80eb0a0e 0x385c04b84430236)))) (q (q (w 0x3c0f7860b1bf6 0x5fc0d381830f3a 0x28470e89370be2 0xa14019825d01fe) (w 0x10ec48640338086 0x2143338337037a 0x11d413586d3013a 0x175c10b8dff09ca)) (w 0x3ae221846280c7 0x1764217826b01cd 0x73c46f0776 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,20771256480105547841791388050602106904),(2,66527433515093),(3,139102516093015),(4,16979255381),(5,123703179010133),(7,983093),(8,17593863946245),(9,1459212463857246217),(12,17114497145),(14,972868239959990418),(15,15101239449),(16,8892344072203230396550),(17,140203169316985),(18,2068949397241713069117246086889476),(19,47832446869511),(21,85233956170207278378991634),(23,1148550411634614462),(24,34088551882759),(25,53332085743641),(27,309512818251381413798393987076),(28,132506520330292),(29,999917878961578119),(30,21104030036377219028752593988643815456),(31,15369281588),(32,1139528367697559616),(33,56081603010585),(34,1035937327917334664),(35,123709554892936),(37,436862909226819591),(40,34155991786301098440450065),(42,1040432131183263807),(44,797206957395509303),(46,118757994471557),(47,626466576952150700410548158672),(48,100609676443681),(49,38388006922706997456838681),(52,572025875844210733),(54,15101255764),(55,14429986969),(56,37783101264014817041489945),(57,5476443726140886613743508215889926),(58,1035927980860448820),(59,1967616586453945731687391428812817),(60,572024229395554366),(63,16711852215),(64,72543961761470703555387444),(65,378322711275036678),(66,224853684854790),(67,14363033724),(68,127008962699417),(69,21104030014089462360109902238228889646),(70,16175112405),(71,155037179535383),(72,2040039),(73,2555893122877587100591103934668804),(74,115461271502995),(76,453132301362529157024077037655),(82,12281937972),(83,37783064370525570110758962),(84,378330957209452548),(86,34088551653395),(87,20937409897865853950911855309189488644),(91,9076766462650870865972),(93,1144053406526529648),(94,387356301359243317),(95,68727664771117),(97,1031414481936687156),(101,118209782014004),(102,7933050311282242281606),(103,1026875694917255192),(104,139103321989175),(108,38386936975519726260879436),(109,8523427155094132138036),(110,37782031208729609245204504),(113,572024230469443663),(115,698235964667900163703804739609),(116,1035945570361876582),(117,1837537373954220110),(119,1013427572224737344),(121,123314012683421475182051360),(122,140750441865361),(123,954831297166606400),(125,4685981937217938071569),(130,69825297080375),(135,1062975418758627380),(136,4021840614765294428166),(138,127008022913177),(139,4058752127208035393543),(140,139104865656919),(142,1085486271747956889),(143,831929559901816493596499083329),(146,1139536058171293783),(147,11611185204),(148,8523422688884007436341),(149,9076662876009137332276),(150,11074052148),(151,544997133670604885),(152,8892393607403165581487),(153,1139506374780420148),(154,14429438073),(158,158475065629483205501621837831),(161,15089819488501457166344),(166,1148544911525994649),(169,8449347444823514849340),(170,8456421429),(171,1040432129505288244),(172,16711950551),(173,38387564029689349152120854),(174,1139543209829449916),(175,4169432591650964299855),(176,311998673001197845845612339246),(177,136904298913916),(178,14429659152),(182,106114483273864),(183,9335137992517187461333),(184,9076667379610039926836),(185,8523355098047970721845),(186,9298167925025503092800),(187,117112081981509),(188,2576118579078961000193125115068422),(190,9298167936027263213632),(191,3800466164085841895449),(195,1107991623890296884),(196,9298194957618987671645),(197,9150598488138068787264),(198,9298113859840010592280),(199,9372081013107238641757),(200,1117016410968490048),(202,1842040971433844782),(203,16710631448),(204,65289853135177458511552572),(205,15101247612),(206,33539064520726),(207,38387158331941710465277956),(208,2555893128923544553395338852343833),(209,76171182104325591295041700),(210,123709488111736),(212,4686036000755103023157),(214,18777576763041000015676273704240078892),(216,15101239501),(220,1139543211977056444),(221,563017030140862524),(224,1040455223477985413),(225,963870384137904182),(226,20937795382504471522075606384950853676),(227,972895729965334681),(229,53882311630898),(230,132505581248665),(232,255041340054112651657076809753),(234,38388006846128209458012184),(238,534855082268683806469490794558),(239,76775645023141755679858834),(241,8892344059559652221088),(242,572025878931218477),(243,37782474043189465130164277),(244,7896161332229927927872),(245,311987186397950438711348264985),(246,8456708182),(247,116556689252436),(250,7821982504282990583861),(251,1002769818758124531896023425049),(253,571992890495377453),(254,1360485669730347099899032106072221965416079364),(256,12953460752),(257,12952436760),(258,12282388532),(259,12550823988),(260,12013690932),(261,38388006891177951573426236),(263,2535548817783977116510075702648856),(264,9408974517204221149397),(265,468430991934496847),(266,4685941425715099918383),(269,1148550411231936725),(270,9408879930066368651376),(271,11946721332),(272,1148541614333370528),(273,12617809972),(275,20771276762516965103651250812682969092),(276,140203236384934),(277,314474553042879642188718202902),(278,314474552378742799696000426028),(280,1080990369707925609),(281,104465886920854),(286,53332421566486),(287,4685981958111478079510),(288,1139533865389334624),(291,968380035039068307),(292,8412584592953274302560),(293,123314603051298775049650224),(294,1107991073731559476),(295,4612140932572455116853),(296,314467599985224731469088669740),(300,127008694263944),(301,1139528367697019001),(305,1040457422769660087),(306,14430150749),(307,9445818460257711128752),(308,106115557154983),(309,51682885181459),(310,12550701108),(311,34155475169369098644045873),(312,69823399074479079516725301),(314,12953559092),(315,14228095063),(316,495453140528439334),(318,314474553005990655443782287404),(319,12685000756),(320,968374536339898420),(321,16980090932),(322,8321933337),(331,4686035998007196393489),(335,140200686117036),(336,9445746397716005191744),(338,67076048461901),(341,7896161326732369788982),(342,76774538042836054099280019),(344,572025879065714767),(350,563017027993190445),(354,572024226576769071),(355,126459139006569),(356,1085491220154327200),(357,508963389520404559),(358,12953354292),(364,16711688304),(365,11007057972),(372,572010484829167648),(379,727992162744884661441249083396),(380,15101239443),(383,3320801285721727492102),(386,38387859344250806676676633),(392,132502762094644),(393,8523368657784918974599),(394,15101239429),(395,69825095983126),(396,16979533911),(403,15235252276),(411,224306412503116),(413,38388006967746843095261249),(416,8302016736649012117639),(420,68727664648261),(426,14905261975772888137760),(430,1135037413527888044),(432,122106193817089299280568383),(436,563017027187785773),(438,459410047710519335),(441,562985691509088288),(442,4686036000755102965813),(444,8855446084306689687696),(446,563017579560869933),(447,125907236061236),(448,7969952807178738925661),(449,14905541237433698803765),(460,123709488226487),(462,1108009217821393103),(463,9408974517204422500559),(464,16711950549),(465,14429659190),(470,4685909891720541642807),(473,15369674905),(489,2576145825548512420449066393706528),(490,468429891147636781),(492,1144053407936053374),(501,47834259382294),(505,8523395679932775022742),(517,38388006931717495716503634),(520,950360136958001204),(525,100615582834825),(528,38386567995586860485615640),(532,463918594066161671),(534,314474552415622775944287592494),(536,14610384306913283522592),(540,436899747228942415),(542,38388006891179600975142974),(549,28412966872745219692101636),(556,103363288014900),(562,4464575992126815543303),(563,1139543209829204020),(564,68916741679864183400759428),(574,38388006891177951707627582),(584,9371981942711529709673),(587,9076766458802043297844),(595,38388006873149258003284014),(597,8449622217735689380000),(599,6567603902323341697076),(601,869299194305052825),(608,1253472),(614,4685981957011966451797),(615,15053106176229332672544),(617,544997684231725141),(618,1139528367697477686),(619,2039894),(622,314474553374970580061811040311),(623,959366786456518710),(625,4686036001857030864941),(626,572025878663061551),(628,3800475183379724541977),(635,8449171789044414685237),(636,76775866424604137023455430),(638,15973802119),(639,16711950462),(640,17114800369),(649,3320792278522472734724),(656,139100905013300),(657,14362312789),(660,15369429044),(662,33854018585813373099032620),(663,4612122914325856264217),(668,9371959417022582866041),(676,572025879065534511),(677,117112150016204),(682,8522967767039607234585),(683,8523364136589280223366),(686,136903559790678),(689,572017630178107414),(690,1107986124788383880),(692,14698610901),(693,127005875372168),(695,11946795060),(696,9408960974515474677812),(704,12617924660),(719,123709421158521),(723,55313042265361691200700503),(732,2398355982997856133142),(743,17181909207),(752,454899300049502253),(753,38387195238944507204976679),(760,562985691106353184),(761,12617556020),(765,1157565304919687264),(767,7121267467952397320345),(768,8486529200182671515712),(771,170161290143531123540902925155333061099524),(773,68725651234869),(775,123708011634800),(776,279807698175818434919547650064),(780,4686036006805437251688),(790,103366375276596),(796,76775645023129110087983270),(817,5608368711287790272536),(818,216057591832582),(819,218254266122244),(820,508960090381361169),(821,213858904293420),(823,16980287540),(827,68726725288027),(828,3252489),(829,3350793),(830,14429905049),(831,3285261),(832,3318031),(834,3252501),(835,4685909891720541552693),(837,16711950529),(840,16980041780),(842,3318043),(843,3350811),(845,3350817),(851,1153060604707446836),(852,3252519),(853,16980304085),(854,14942295096402295554124),(857,14646976032994075500562),(858,217707194990636),(859,14905541237437054328885),(860,222105241501740),(861,224854020571180),(864,3285297),(867,309514329667076999896604573728),(869,4612172464368527310901),(871,4575067281746565644332),(872,1040432127760121943),(873,563017030140936269),(877,314474552378742799696000426038),(879,222656809082886),(885,3318087),(887,222657145061452),(890,38388006963242141405921340),(891,14429716633),(893,4132476041012858945552),(897,3318097),(899,77077913344508664361976012),(902,4685972942113311342617),(904,3318109),(907,1843353),(908,117106310848599),(912,571990141984759834),(913,16174760113),(916,139100905914420),(927,4685981960860726730799),(931,3210111805282712813593),(932,3837386693622905561120),(933,8522967772538641850423),(934,8322211925),(935,508963937866588197),(937,314474552673922236670552981580),(943,9150233644883486449689),(959,116556286443604),(971,123709286195287),(972,2576175538527602074710204653879340),(974,4648863265240792809516),(975,9371513496330056687701),(976,12953509940),(978,124807187562548),(979,15235055668),(1035,8855473083358559150134),(1036,12282011700),(1037,69827377741886),(1038,51682885672982),(1040,77380587620358628872519732),(1047,11946803252),(1048,108314512900148),(1051,34088551882774),(1052,12953264180),(1054,1148557009375502388),(1055,572025878663061566),(1056,743156068171702373),(1058,16577429556),(1059,119305065365528),(1060,140754468692020),(1064,135802303840308),(1066,4612231016111485452340),(1069,562985691240636452),(1070,977386682524008512),(1073,69827377872990),(1076,4686017992406457950253),(1079,69827377872958),(1080,139104396026081),(1081,120960776315027),(1082,1013431976244936864),(1084,38083524775852071021019158),(1086,10805780544),(1087,972861642218995776),(1089,11678285876),(1090,16979886132),(1091,139104932995287),(1092,12617670708),(1093,16979746868),(1094,563003285440143392),(1096,16980295892),(1097,3320765255823988736044),(1105,120960709206169),(1106,4686036006805437218917),(1107,9372026980363983659191),(1109,4685756755037546512428),(1113,14832804046),(1115,118761014739080),(1116,8522967770889374326806),(1119,14497259725),(1122,9372026980363983839438),(1123,16577232948),(1124,140200551833772),(1133,69825498669118),(1141,10805780496),(1147,1153054008711561376),(1153,100615582834820),(1155,132504104517768),(1157,2619698896935045136423),(1158,69827377725500),(1159,571992890495352870),(1160,4169432591651031146543),(1162,16712122581),(1169,31133160660864922755940356),(1171,15906218120),(1176,32989040255012),(1179,436884902009765913),(1182,571992890495336480),(1185,30240126844950),(1190,51682885673030),(1191,69827377856604),(1195,8486515684436188381248),(1196,436900847075991577),(1199,423386197419933718),(1202,4685909891719534927897),(1203,563017031214440493),(1204,118209782268051),(1205,8449626689443103457372),(1206,4686035998007666155573),(1229,299610809352780450746820124697),(1232,139104933036225),(1239,572010484829167686),(1241,572025879736918108),(1249,16711606425),(1250,37783101318059662709833774),(1251,17181909145),(1252,33854018585804027250196524),(1254,563017031214342189),(1256,84122438541446),(1258,8522967772538641825847),(1259,4058752127208035762198),(1263,1153058410315129045),(1269,118209782145156),(1272,1153045212618424494),(1280,572019281996062758),(1290,105011884302430),(1291,4612194982366663966756),(1301,1035945576267300947),(1305,51682885427219),(1307,118211795779737),(1320,55313042229327946379411543),(1323,544992186539229222),(1335,16712081633),(1339,9372026978707803414633),(1344,9408924968811891458255),(1349,572010484829167641),(1351,463924093772226582),(1357,1837530776884428881),(1361,572010485097603104),(1363,106115690905654),(1366,391851654649405465),(1371,572019281996062790),(1372,69822679752751),(1374,508960089911697440),(1376,12953329680),(1378,572025879736918076),(1379,2361457992901419450412),(1383,14765711573),(1391,1040453574210543826),(1401,563007134804615245),(1404,3837386691975785865248),(1407,486445941273698372),(1411,468429892825489444),(1413,572019281995980887),(1414,69825297129531),(1416,1139543211977056432),(1419,423386199433338905),(1421,572024229395554336),(1422,572025876515348512),(1427,423386197420032007),(1431,96218408689800),(1440,125909182677205),(1443,4612231016111485501508),(1448,1040450275608494216),(1453,1824027674583752780),(1454,1783495277937418316),(1457,563003286044188704),(1458,563003284902903825),(1459,436895898266763281),(1465,563012080190726176),(1469,391858251249393671),(1472,8523395679932774531204),(1481,68726255427661),(1482,463906499438460975),(1484,468430992672694351),(1487,292766964148076561),(1488,1107989974220161199),(1496,17181909205),(1499,572025879736934494),(1508,37783101295547711215902773),(1523,572019281391935567),(1524,1842020078028251140),(1525,2040023),(1531,508966138433806372),(1532,563003285842878496),(1533,563000535318634528),(1536,139104932864213),(1537,9445818456959444811991),(1549,14496768150),(1557,9076770979996205965462),(1562,136905372737751),(1563,1139543212245663908),(1565,4686035998007800373303),(1567,139102651064473),(1575,572025879736934462),(1578,1040401339421220918),(1579,139101174472756),(1584,118761216065689),(1588,571992890495352854),(1591,1135039063399170237),(1615,118757994471574),(1621,132506654728328),(1622,1040435979809603750),(1640,563017029805056045),(1641,117108727029896),(1642,14295498905),(1646,391858251249369095),(1649,17114800353),(1650,4685981958111276572727),(1658,572025879535558743),(1659,17114800321),(1676,4685909894469454929945),(1680,139104395829441),(1683,544996034964398118),(1684,1837521980522930254),(1689,47833453633555),(1690,4686036006804967399511),(1691,33539064520742),(1696,4685909891720541560857),(1702,47832447107091),(1705,972895727750684819),(1707,139652338819167),(1711,1148541615004565708),(1713,999917878961823879),(1716,572017629976780822),(1717,3763487110841554223108),(1718,38386900045993434027507756),(1721,9482747966750479745108),(1723,3763342978061292322820),(1728,139104932995255),(1738,572013781216305199),(1740,1196169),(1742,8191327264454791602311),(1743,3542193746401240399948),(1745,4686022496006420889647),(1746,4686022496006420889679),(1748,3320796782122099744774),(1749,1783478785128718412),(1752,69826370822199),(1754,120960574496901),(1755,391847256133115929),(1759,4686036006804967432240),(1764,423386197419933721),(1771,4685909891719199383577),(1772,572008833883758630),(1776,436884902143983641),(1782,69827377856572),(1784,4686036006804967137335),(1791,572024229798355023),(1806,4612122903329531928601),(1807,224855832338438),(1809,3763397025106856566790),(1812,4612235519711716900941),(1814,1010196855158192875277879296077),(1815,1819524072808636460),(1822,240189082819664412155060797484),(1831,135805055565988),(1832,123616465476733266517180420),(1833,139104932995288),(1836,572025877991931983),(1839,17114800281),(1841,68725584339004),(1842,3837386691973973352455),(1843,563017030409134125),(1844,1035927980860309638),(1847,797199263834374224),(1848,68726725025851),(1849,12953329760),(1851,572024230267854903),(1852,37782363340203724858834988),(1867,100061396803607),(1886,125905893957768),(1890,1819489987813892140),(1892,563003834994483255),(1902,140754199298102),(1911,11812520089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720998 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac07389c50495 0x19ac34a86bd03ae 0x3992073c6bb0d72 0x394406b82fd0b2e) (w 0x14242678be9010a 0x3b604b809d001e 0x8f424c822707d9 0x21471689228207)) (q (w 0x274284811713ae 0x3b406a823d012e 0x9842fe4137801e 0x4dc2a080e7138a) (w 0x35411e81030c16 0xa1404e80ed01fa 0x10c019850902be 0x84c25140e7801e))) (q (q (w 0x2343c540ed88e6 0x4e65cc8438826f 0x2740428be90095 0x12c07580f28097) (w 0x399406b404b96ca 0x2147288be90b2e 0x110c21d80eb1246 0x3ce0768097013a)) (q (w 0x11bc37d8af3026d 0x12c07984a1094a 0x28403181ef01da 0x7ba025c78f001e) (w 0x1e3c0508063026e 0x12e007804b0a0e 0x714365851b1245 0x25c04e878f026e)))) (q (q (q (w 0x3342076c00f0c16 0x4e4076415f86fa 0x57c09b8507096e 0x12c06a823d0206) (w 0x28403181ef013a 0xa14073878f001e 0x682025c0430066 0x3fc03880f30a0e)) (q (w 0x1e74305800f02fe 0x24dc2f8817f034e 0x12c12e80ff1c3a 0xa14021803300c6) (w 0x10e03687868067 0x12e05080330f12 0x1e0c73982210f29 0x1e0c307878080c7))) (q (q (w 0x1e2a073c78900e3 0x253c07c84370956 0xa44e2850b01ae 0x94236847b09ba) (w 0x67c30a83171286 0x2d416282930f0a 0x3c2eb89cd1b6e 0x11b418f8874804b)) (q (w 0x98c368812907ba 0x39cc3c6878108ba 0x943c28783081a 0x12c04e80a10f12) (w 0x1a8a012c2850066 0x17dc09185170d5a 0x164c4e681eb1262 0x5840498cdd084e))))) (q (q (q (q (w 0x2d44a181ab1aee 0x1e32076c1f91b6e 0x940f780ed02e6 0x25c04e80a1001e) (w 0x9614280330096 0x35c07c82c90f11 0x250c711846d0052 0xa4c14a8785033e)) (q (w 0x2846db80b500d2 0x1ec08340ed813a 0x1b0434d806b03b2 0x111c38787130cfe) (w 0x17dc0f3834f06ce 0xfb41b481eb015e 0xd406b84270b26 0xa4016809319ba))) (q (q (w 0x3b44a181ab1aee 0x39c0fc8db7016a 0x27404b80250f1e 0x12c01982850142) (w 0xa4c04e81fc804b 0x36dc2748d9500d2 0xcda014c5d703f2 0x14f47148117010a)) (q (w 0xac42eb85091616 0x146c57f402d801e 0xb407340358692 0xcc40f340298052) (w 0x1b543898299088e 0x72c0508665010a 0x250c0a0813f0126 0x36dc05a84e9013a)))) (q (q (q (w 0x18c3c4402d83f2 0xa400784d303de 0x39cc2fd88f680c7 0x1c43e087f7154e) (w 0xa401680630f1e 0xcc142804b004a 0xf9c0598300804b 0xcd423c83bb062e)) (q (w 0xa405084468053 0x1adc28b86eb0e22 0xa612e890d1bda 0x1e2c16e850b1791) (w 0x3c22e8b4107ba 0x3c00581ef081a 0xcea014c0290f12 0x1e2a016c00f0a12))) (q (q (w 0x10340cc845d1682 0x134c01681ef0f12 0x97400780290a12 0x6a40fb83608053) (w 0x37b41a785d70f16 0x10dc5a0825d121a 0x2c3c2825d121a 0x1e52016c789001e)) (q (w 0x1e0422e878d043a 0x36dc143802e8097 0x12c3c687950f1e 0x1e24007800b03de) (w 0xcc0128029005a 0x17c4717402d850a 0x11e418b881b01aa 0xd3c158820b03ee)))))) (q (q (q (q (q (w 0x2c12e890d1bda 0x86a017c789001e 0x103422e87950e0e 0x7bc025c78f0362) (w 0xbc3c4800f0016 0x940198029005a 0x1e240508043050a 0x643ca40258066)) (q (w 0x11ec5f38e588053 0x960128764805b 0x14017c3b50815 0x198a031c74d0067) (w 0xf241ce406b8e9a 0x10042e188c503be 0x1ee00f802480e3 0x162042c06704b1))) (q (q (w 0x1660dc8b1104a6 0x1e1c01280850f19 0x71c01240858f12 0x1ee03d87888127) (w 0x3a04bc0df0049 0x1ec3c2409d8f2e 0x3c04287890016 0x21608a878080f7)) (q (w 0x1e04063855701c1 0x1e1c1ff83c10626 0x8a445940a1804a 0x159448187951b6a) (w 0x19c3c0814f0b8a 0x1ec0508c55004a 0xc42d40a189c2 0xe03d802501a6)))) (q (q (q (w 0xf3427080070f26 0x3c0f680a1001e 0x34c0418218815f 0xf041f94083804a) (w 0x18742368d5707fe 0x20c12a8251035e 0x2ac0fd890f0062 0x138403d8025106e)) (q (w 0xa3c30681f9079a 0x24a018c0af0142 0xbda050c78707fe 0x20a057c6850d52) (w 0x112a041c1f90172 0x86400b802501a6 0x110c30540b383f2 0x6ac0598dab0532))) (q (q (w 0x1b5c04188371286 0x34c10c8017015e 0x5e03d81f9004a 0x21fa041c0310f05) (w 0x7e401288790156 0x3860858cd2815f 0xf3400b8261015d 0x1e4c0128067082a)) (q (w 0x13840078155000e 0x5343ca40178062 0x9400b80830f02 0x2ac42e8c9e802f) (w 0x1a4711887d12be 0xf3401287cb09ca 0x4140fc8b27000e 0x2be007807b08ea))))) (q (q (q (q (w 0xb4416a81f10ca9 0x2cc085828704a6 0x183424a85c91036 0x39e012800f08ea) (w 0xc41e680af0f26 0x1c270807b002e 0x1b443d440af801e 0x138403d801708ea)) (q (w 0x1e0200bc031015e 0x2bc1d980670252 0x24a00bc017004a 0x28401240318216) (w 0x9404180170216 0x1f7405387cc802f 0x20e00781f90032 0xed409782a50ea5))) (q (q (w 0x175c1ba87bd0f7e 0x29da041c00f0106 0x1f343f5800509ee 0x24e00780190fba) (w 0x26c5bd80a31ad5 0x1ef43df83b5135e 0x24c2eb837501c6 0x1f3a041c0830ada)) (q (w 0xf6414789d50842 0x34c04187930082 0x64270807b004a 0x4d4041c00f002e) (w 0x9c43c14093801e 0x20e04980830612 0x24e00b8029001d 0x39c08287991299)))) (q (q (q (w 0x17bc03d847519ea 0x26e2eb82c500d2 0x2e422080a3006d 0x20c23a80e71172) (w 0x175c16280690bde 0x1e1c04984e100f6 0x20c0378017010e 0x25b43d54037804a)) (q (w 0x5c01b86d10f52 0x1e4c270807b08ea 0x5c44887870126 0x4a448388a680df) (w 0x1eec0a780670107 0xdc00780170032 0x20a049c02500de 0x3c00b8019029e))) (q (q (w 0x1eaa041c02500ce 0x138403d80830d0e 0x24c0378037002e 0x9401b80850f0e) (w 0xe00187c4802f 0x3ac1274037802e 0x11cc23786bb0dde 0x37405982891d8a)) (q (w 0x2e5410785e104ba 0x1e0c0fc802501a6 0x201a01bc3cd006e 0x1e2a001c0170006) (w 0xecc20a804b0332 0x1be3c1825d004a 0x84408e839f1abd 0x1e2403784910462))))))) (q (q (q (q (q (q (w 0xecc20a8017006e 0x1e4c0078007004a 0x19c070800f000e 0x25a01bc787004a) (w 0x1be01280e50836 0x1e02041c719001d 0xe043634037806e 0x21612e8025082a)) (q (w 0x11cc251838b11d5 0x3e40338bf9010a 0x216012841500de 0x9401b87830982) (w 0x19c07040378106 0xde3c38025006e 0x243440d834f01b1 0x20e147825d1bda))) (q (q (w 0x9f411686950055 0x2cc08283831bfe 0x33d400180691466 0xe23a85d70c36) (w 0x2c340f2827d1219 0x1ecc3d484df04ba 0x11d467a86d30006 0x1c1e68017004a)) (q (w 0x1e0a015c00f0bae 0xdc01583cd0106 0x9403380e10f02 0xae00780070f26) (w 0x1054037808510f9 0x9401584c1004a 0x12cc13482328057 0x1c0158792806f)))) (q (q (q (w 0x1e52015c787001e 0x3c00b802b0046 0x1ecc1ba87c480d3 0x18c00187aa80df) (w 0x5c23a86d300de 0x175c2f7800f0056 0x1e5c3c4400380d2 0x3c015800300c7)) (q (w 0x1be2f18dd88007 0x902041c28f08ea 0x1040078083013a 0xc3c980e90386) (w 0x1a4015800f002e 0xf44088894e8007 0x28ac0c484cd16f6 0x5c3d9809b0faa))) (q (q (w 0x17bc00180690056 0x17bc01980e68107 0xaaa019c475001e 0x20c01987ab005e) (w 0xc015800f08ea 0xac007806300d2 0x17fa001c02b010e 0x241c0f881471d7a)) (q (w 0x124440684f70f9a 0x1d34269878900ce 0x1f7429c8809000a 0x3c00b802b0046) (w 0x1f52019c0250006 0xbc0f440698d0e 0x7d423a800f0f7a 0x894015801700d2))))) (q (q (q (q (w 0x18c01985d70006 0xac043802b001e 0x5c034807a805f 0xcc00182250056) (w 0xa1c04c803680d3 0x169c3c781f1107e 0x3c012800308ea 0x18c01780690066)) (q (w 0x2ea01bc02b001e 0x1d3407b84750b4e 0xacc01b879301d2 0x8c0018033005e) (w 0x1e1c00780170056 0x5e00781350007 0x9406981d50f01 0xc1ef80170f06))) (q (q (w 0x1e4c61f8024802f 0x1e1200bc0170006 0xc14783df017a 0xf7c0f68781002e) (w 0x3e3c1800f0006 0xc01284090061 0xc012867d001e 0x8dc0a382ae8007)) (q (w 0x8341e48969012a 0x2ac0ee400f8b8e 0x5e29e828f0ac6 0x8e001866f0f25) (w 0x1e0a012c0030cdd 0xc01c402b81a2 0xc60018202805f 0xaf403c803d1bc1)))) (q (q (q (w 0xce2eb828f01fe 0x372201bc0030599 0x8fc41f896506da 0xb605a802d08ea) (w 0x136201cc0030a51 0xdfc3d382f318de 0x23400180230bde 0xf6001803f0446)) (q (w 0x30da031c0c3129d 0x1a6001803f0f4e 0x1ee006805b1cd1 0x20e4a780c302a5) (w 0xbc3b6877d031a 0x1a43c9803f007a 0xbc3bc40858006 0x21601e80850032))) (q (q (w 0x4ca03ec07d06f1 0x5ac0b386a70292 0x1ca2029c00300a6 0x16c2f981670296) (w 0xb6c029800d00f6 0x14e01f87930006 0x358c19688b700f9 0x1ec0b58167008a)) (q (w 0xb6c04480670dee 0x1162048003007e 0x1d202dc0030105 0x2140224075807e) (w 0x1e42022c4950f0e 0x1143b2407b8032 0x1f60178764808b 0x5f4031c0630375)))))) (q (q (q (q (q (w 0x175c24a803d0f7a 0x20e43e440838006 0xc02940858ef2 0x220c0a5816680a7) (w 0x30ec1558067102e 0xfc1ef803d00a6 0x36c40440538006 0x20343cf879309a6)) (q (w 0xf7c029825b0fba 0x1974001803d0032 0xacc0228495005e 0x1aa017c03d0032) (w 0xbc3b4877d1876 0x1e44022803d0032 0x64c493810e805f 0x14e001803f02d6))) (q (q (w 0xf7c020803f0105 0x1ef43a680190f9a 0x1d94001803d1072 0xbc042802f008a) (w 0x375c3ee402f8006 0x35040c740458032 0x6402280091336 0x1eac54587ba8013)) (q (w 0x1e12004c0190012 0x14f40ed4045807a 0x1b0c0a18145009a 0x2d6c69486a90cce) (w 0x36c469b8b1b16ba 0x10fc3678243020a 0x13600181810882 0x1b7c54d86c303b5)))) (q (q (q (w 0x13425280771c3e 0x2b455c81810162 0x24f455185b9057e 0x7b4026c0ff051e) (w 0xf40048781008a 0xfc01b4009805e 0xf43de802f8006 0x1a6034879280d7)) (q (w 0x1de004806b0882 0x1a400185d700c5 0x24035803f00ee 0xbc3e640638006) (w 0x2401e801900c6 0x313c06d87c480c7 0x24344a785191156 0x1f340ba87cb0f8e))) (q (q (w 0xc01e8019092a 0x240318045005e 0xfc290822280c7 0x1e0400480630006) (w 0xc3d2896a8013 0x26004879080c7 0x1e3a034c3ad032d 0x375c1ec407780fa)) (q (w 0x1f6c2e7883d0f0e 0xb6401e87bd1ae6 0x1d3426b407d8006 0x135203ec07d0107) (w 0xf403e87b9110e 0x9b203bc0770012 0x94c031407d8006 0x14043ca85d7121a))))) (q (q (q (q (w 0xc0228441007e 0x1de3c7800900ee 0x18e001803f00c5 0xc01f832106fd) (w 0x240488074810b 0x7444240758006 0x1d43b2401d8006 0x21e6a0878680eb)) (q (w 0xf6432d88c70b99 0xfc1598495007a 0x6dc0bd40898006 0x2140b5805302ce) (w 0x1744001803f00fa 0x224042c5b500a7 0x2fac2b68045010e 0x116004807700ea))) (q (q (w 0x148c69a80850f75 0x1ecc03b8beb0f5a 0xf402287ab0122 0xbc3df40458012) (w 0x1d65f585231a6a 0xbc02985b50f99 0x1f12029c009008a 0x175c03a806304ea)) (q (w 0x2fac291844100a6 0x1dc022806b0122 0x87a004c0030012 0xc2c040458006) (w 0x18e001822280a7 0x482035c0030411 0xc10240758006 0x216001820680ef)))) (q (q (q (w 0xa0a043c00318ad 0xc31640898006 0x24e001827e811b 0x15ba04ac00308b1) (w 0xc41040978006 0x26e00186b28133 0x20ba04ec0030151 0xc41840a18006)) (q (w 0x29e00188448147 0x2142054c0031091 0xc34840af8006 0x2ce00188548163) (w 0x222205cc003158d 0xc44540bb8006 0x30e00188aa817b 0x5c2069c0030499))) (q (q (w 0xc14040d98006 0x37600184ae81b7 0x119a070c003094d 0xc04040e38006) (w 0x39600187a08103 0x9d2073c0030821 0xc09e40ed8006 0xfe001803e81e7)) (q (w 0x292081c0031071 0xc19340a58006 0x41e0018156820b 0x182085c0030259) (w 0xc09340618006 0x4460018496821f 0x4aa08ac0030be5 0xc18841178006)))))))) (q (q (q (q (q (q (q (w 0x48e00185708243 0x61a065c0030195 0xc40c41278006 0x33e00180ce8253) (w 0x393a001c003016d 0x2de2d080af0346 0x14b2095c0090f11 0x206c437825704be)) (q (w 0x21c43c9412d8dea 0x1774212861a825f 0x4be097812a8267 0xf43c2843d00b5) (w 0x4bc004c28f0012 0x1e42097c3df007e 0x4ac61a812f026a 0x4d601e8890825f))) (q (q (w 0x1e14005803f0011 0x6429c81350f26 0x4be097812b007a 0x4ac0978a6f0f21) (w 0x4bc0178782825f 0xae0158792825f 0x62a09ac03d0b3d 0x1e3a09bc7c50122)) (q (w 0x14a097c781025e 0x142400b413981da 0xac00bc4010f1a 0xa8209ec12f0256) (w 0x195c3de805b086e 0xbc2f7860d007a 0x15b429e886308da 0x4ac2008159025e)))) (q (q (q (w 0xf7c01f813d0012 0x16c01787c480b7 0xfc1ef813d0012 0x4ac0ac87908013) (w 0x23c63440098012 0x7fc12b87210d2e 0x5ea017c893066e 0x1c4004405b810a)) (q (w 0x4ac306812f0ada 0x2409a812a8013 0x2bc32181a280e3 0x17442e985a11c9e) (w 0xfc01e87d90832 0xfc05b85d0811f 0x2de0388790807f 0x17bc05b8419007d))) (q (q (w 0x15b4038808f0a46 0x26004812b025e 0x1f6201fc55d0fcd 0xf4014407183de) (w 0x4aa01ec7910012 0x1e04004803d09fe 0x73445940098072 0x1e1c3c787651146)) (q (w 0xcc3c040398f0a 0xcc35587928067 0xe43c187870f0a 0x99448640338f12) (w 0x1dc0298253014a 0xf608a800c8073 0x11201cc0390f09 0x27ac06940458216))))) (q (q (q (q (w 0xe40194045808a 0x1dc02240338f0e 0x3c405340398b8e 0x172022c0df1856) (w 0x304051800d01e2 0xf044598045018a 0x1d941ff8a371146 0xff40ee8304808b)) (q (w 0x1e2c3c0850b051e 0x56c3c0405d8012 0x11407f805d0156 0x1e1c3c287910066) (w 0x1e1c01c87830f12 0x45405d84688067 0x22400480670812 0xa5c0b24039879a))) (q (q (w 0xe43c985d700f2 0xcc3c0828f0eca 0x1343c040398f12 0x1e0c01980390f12) (w 0x2d7407986668073 0x24345c980bf0186 0x2b2022c09f0bae 0x243405f80450186)) (q (w 0x24c01e40458bae 0xc08880e7055a 0x171c3068765018e 0x2d8c05240038196) (w 0x26cc37d404d80c2 0x1104297888d052e 0x13423b80a50f16 0xc00480611546)))) (q (q (q (w 0x1e0c3c480390066 0x21c0ae40038f0e 0xe605d803c8067 0x13602b8149120d) (w 0x1e3a02ec0230f09 0x2b3c02684370166 0x214087817b0f16 0xdc085800d00a6)) (q (w 0x1e600480ed0176 0x43c08582470019 0x1e43c240898196 0x295a02ec00300ba) (w 0x184203cc54705fe 0x5a2047c1ad1732 0x13f40a8853b1cde 0x3060188002816f))) (q (q (w 0x11405f80c31035 0x1162eb84410376 0x11945b380791a4d 0x3e4560813b11b6) (w 0xcc0718907050e 0x23a019c0bd1b32 0x24444348db101fa 0xcc3c7853d07a6)) (q (w 0x243c582b3096e 0x348405482668067 0x80203cc1f10c92 0x54405b81690722) (w 0x1e3403c878f007a 0x2f46cc80ed0066 0xb1c03c878e8067 0x1143c980330a16)))))) (q (q (q (q (q (w 0xc00482b30f16 0x18a019c05d0182 0x3b43c0803d8112 0x1e1c3c480030066) (w 0x214026817a8007 0x3b409c8039021e 0xc3c84033806e 0x116004878a8007)) (q (w 0xe3c38beb0005 0x1f0c0928c3b0f25 0x32026c0090ffa 0xf5c439854b060e) (w 0x105408e8db518c2 0x1e608c800280bb 0xf7c020828f00dd 0x1e4c03c800308ea))) (q (q (w 0x1e661d800280df 0xa4c271827d01c1 0x180440d8863042a 0x138400184750f92) (w 0x1bc03c8009096e 0x1f52026c003009a 0xc1ef80410e96 0x1d343c9804d004a)) (q (w 0x16c05040418006 0x1e0a026ccab0242 0x10602080031876 0x1e4c1ef80b10385) (w 0x16e02080030f22 0x2840a381e11ddd 0x243d8806f80ee 0x9f4381811e80f3)))) (q (q (q (w 0x151c27186d31c5e 0x12dc40d88630516 0x2262eb84750a0e 0x2243fd80790ee5) (w 0x45c00640798012 0x22608385c50252 0x1bc3d980670099 0x200c04487b4809b)) (q (w 0x13603c8765009a 0x217409489031835 0x243e18507000a 0x1bc36887c480df) (w 0x11d4026876b0f52 0x51c50a8232809b 0x4a448180a108ea 0x1343db877900ee))) (q (q (w 0x136020800300b6 0x128c14b843b0df5 0x3fc3698b1b1a32 0x1e0c2eb800308ea) (w 0x211a026c05b009a 0x1ef43eb8e531bae 0x148c2e480230f26 0x1be00183df009a)) (q (w 0x1bc01280a50f71 0x1f5c6c087aa804b 0x148c03780250f26 0x96026800307be) (w 0x22cc1ae839b0261 0x2841eb809703c2 0x24542d185a50012 0x30ec3e3806f8826))))) (q (q (q (q (w 0x942f7804d0006 0x2261d6876c80f3 0xc61d80690f79 0x30ec40e87bc80d3) (w 0x23e0018475016a 0x94026807900d2 0x1be2f7806e80d3 0x134037807f0f69)) (q (w 0x1282037c069004a 0x110423a878100c2 0x270c3d440798f0a 0x1e1203cc0790ed6) (w 0xc03c80ff05d2 0x94034806f0f06 0x4643c94025809a 0xcc3c7404d8006))) (q (q (w 0xc643c94025804a 0x19dc36986da8067 0x11d42858da5158a 0x2012034c5110bae) (w 0x51c5db881b00aa 0x1a43db80770142 0xc23a8041008a 0x2ec4020c05b004a)) (q (w 0x15b401185ef0cb6 0x3392011c60d004a 0x148c3bf87bd08ea 0xf7c01280410b92) (w 0x1eaa02ac0230006 0x141423a805514a2 0x1724291877f0fa6 0xc1ef80250082)))) (q (q (q (w 0x1daa02ac0090046 0xc04789c70112 0x17bc32d80230082 0x1834012856d00aa) (w 0x8c69a8edc8047 0x17bc32d80410006 0x1834012856d00aa 0x191404c89148047)) (q (w 0x242b68793010e 0x1060118025009a 0x94020802d0061 0x1ec2016c0230006) (w 0x1eda018c00901ca 0xb4018806901ca 0x10401180250006 0x3b40538914805b))) (q (q (w 0x2682016c023005a 0xcc3ec86450132 0xc3a68793010e 0xb401180250ada) (w 0x6344d940318012 0x17bc08182b3019e 0x2c5c3e940418012 0x13343c2404d8012)) (q (w 0x12026c475009a 0x1ff43e987b10102 0x3d43af40558012 0x1a43ec87b716c6) (w 0x183432a804d00aa 0x1042f7856d08ea 0x94011802d0062 0x34d43fc40238006))))))) (q (q (q (q (q (q (w 0x2edc3ea40418012 0x2440208475099a 0x9401680310046 0xcfa001c7890006) (w 0x17c601402380b2 0x5bc32384010752 0x35411740258012 0xa3c55c81af0582)) (q (w 0xd2016c5d71cee 0x43400e40318a0e 0x1d940018405017a 0x274200ec7870f26) (w 0x4340238d9d1aa6 0xc40d846d080a 0x1e1c00e83a3051e 0x40c3c1401d8eca))) (q (q (w 0x1063b2801d006b 0x1e4a012c0250f25 0x9424384830046 0x74430340238006) (w 0x4cc25b809f1d92 0x2e4c017812d076e 0x21bc40d8371005a 0x11405685d7057a)) (q (w 0xc036828f0082 0x398c12b89c8804b 0xb415e847d066a 0xc24a886f1726) (w 0x175c14780450082 0x8c012850700da 0x1f2011c0450006 0x8400687230216)))) (q (q (q (w 0x84064800e8043 0x32c00184010c1a 0x1e0c01182b30f02 0x3b40f189f0801f) (w 0xc0f886530226 0x3e3c3800f0043 0xb0402481c90ad5 0x8e4055806101ae)) (q (w 0x17140a78235050e 0x3c3c7402380ee 0x2e0401d80cc801f 0x3c3c8402595be) (w 0x1e3c3c38003186a 0x2c00f8784801f 0x7e3b2800f0006 0x1e42016c0350ec9))) (q (q (w 0x13ac556401f803e 0x158c147870d0456 0x3a5c0228781005f 0x3c3c18033001e) (w 0x13ac2aa80e8806b 0xa3c6b4822f155a 0xee1ef81c3016a 0x11400780b5005d)) (q (w 0x3c052803a805f 0x9ac04d859c8077 0x224c6b686b50776 0x12dc01885490562) (w 0x1840118b1d0f1a 0x399c01782b3006a 0xec022800f0bae 0x860108034801f))))) (q (q (q (q (w 0x84001860f0f05 0x3e3c8801f001e 0x1e3c0078a6f0005 0x8d41438c4e801f) (w 0x1fe200fc2790276 0x2400787b11be2 0xeac0328b508043 0x3c0018401002e)) (q (w 0x7400780fb0ea2 0x29400bc7910f02 0xc2431c8cac803b 0x18341188399029e) (w 0x1dc007856d0006 0x39e402140238012 0x14444d98da50e7e 0x8c58e8967008a))) (q (q (w 0x175c030800f0006 0x5e3c88017003a 0x1e341478c4f001d 0x1e1c5f58016803b) (w 0x92406887b0802f 0x2424a87ff0f86 0xc00b802a8047 0x5c3c1402b8f02)) (q (w 0x19ac34e8074805f 0x36404a816c8063 0x36c4f58783024e 0x14f469340358b8e) (w 0x4ec0a78957001e 0x8c0c8802b006a 0x58c00b800301de 0x8e001801701de)))) (q (q (q (w 0x14f428488a50089 0x13e2015c023001e 0x7040128487020a 0x18342e1830904b2) (w 0xc200800f0ada 0x37b412981030f1a 0xbc022800f0a22 0x1f22012c0230056)) (q (w 0x940d2801717d6 0xf43c140258006 0x3c2888ded04a6 0x940118017008a) (w 0x8e27e8038802f 0xcc00bc0170f0d 0x16640008178804b 0xd2458384cb0062))) (q (q (w 0x95c12f85451ada 0x253c6f6886f1036 0x175c00b85110a16 0xa3c012800f1be2) (w 0x1ca015c781008a 0xb940098001002a 0x206c15a857d072a 0x10b437387050d02)) (q (w 0x285c58381950d72 0x95c001800b092a 0x14442eb8da304be 0x3c2858017004a) (w 0x408d808c8003 0x253c6f68da504a6 0x3c02285110a16 0xac03080250bae)))))) (q (q (q (q (q (w 0x2e41a483d48003 0xc00584950116 0x14442eb8da31b4a 0x3c2858017004a) (w 0x405a8317033a 0x9400785111bda 0x8c3d9400b802e 0x186429d853d0016)) (q (w 0x142c6f68253005a 0x9400780450a22 0x1dc02940018002 0x1142888ded04a6) (w 0x60008025001e 0xe84001400b8f22 0x9dc00b40138016 0x76048801d002b))) (q (q (w 0xa4414581d31215 0x2adc6278dbf1402 0x244010801d0f66 0x4c00780150016) (w 0xf7c0cd80028027 0x300407b4015802e 0x12543a687930322 0x600080170006)) (q (w 0x1e0a00ecac5001d 0x210405740218026 0x114288801d04a6 0x3c010865113be) (w 0x4c00580030002 0x8600580910f1a 0x36c405c818517ed 0x141400e853d042a)))) (q (q (q (w 0xc3e181370a22 0x24007801707be 0x1e0400080030d16 0x6009800b0042) (w 0x1dc29e8505003d 0x3c000800b0b76 0x244022878d002a 0xe0f680018016)) (q (w 0x1e4400080290e32 0x3e00187908017 0xcbc07883070145 0xcfc1cd805d18c2) (w 0x22fc66a80670ad2 0x6545cf4013882a 0x5621d80eb1126 0x542508bfb1c79))) (q (q (w 0xdcc3a48af916ca 0x1d9200ac507096e 0x1d3a00bc78f0026 0x6c2898031071a) (w 0x2fdc48886771ce2 0x5c28882cb168e 0x5e2838005096e 0xb745408b470eed)) (q (w 0x15a41ee833f0efa 0x103422e81b10e2e 0x2c25b80170f12 0x114283800500e2) (w 0x5200bc001001e 0x5c3c040158202 0x19e40758430802f 0x4400a804f0cf6))))) (q (q (q (q (w 0x3fc57c874901ae 0x141c21480b5096e 0x540258788802b 0x2bcc6cf401d8002) (w 0x259c3a785fd0bb2 0x1444738803104be 0x2fdc16589110036 0x12dc00e8511168e)) (q (w 0x1e0400a8507000a 0x141c0028071002e 0x400780450016 0xaa45d040058f22) (w 0x1e52005c5c100ee 0x2c050400f8002 0x160028077001e 0x5600580770141))) (q (q (w 0xc546cc83410019 0x5e17c8569117e 0x1e2c3c7850b00a1 0x4c3c481090ea2) (w 0x24002871719aa 0x3c3c080190eca 0x35341f5836c8027 0x9c04e83bd1a66)) (q (w 0x3fc06b80110e8e 0x103400b4011816a 0x641e680110f12 0x3c00180050f02) (w 0x2022008c7910026 0x2322009c001002a 0x53c656800f012e 0x4403b80050026)))) (q (q (q (w 0x1472f800e800b 0x52459740118eca 0x43c085817b001a 0x5ea006c08500d6) (w 0x59c0b581490326 0x21400680631cd2 0x2452006c09101ba 0x1e14002800f0b6a)) (q (w 0x5600280830027 0x1400785010f1d 0x665f58004802f 0x2a3c6d4401b8f0e) (w 0x6c05a8bf90852 0x5c00880ff157a 0xd5200dc013002a 0x11cc1b9826f0dde))) (q (q (w 0x6c01f895917f2 0x11045b980050b92 0x4407f8019157a 0x460098015002e) (w 0x19a43aa80650019 0x443d887b30f6a 0x5400984410122 0x24002800f0a02)) (q (w 0x3c67187888013 0x48a004c0050012 0x14049808d0176 0x1e0c00780090016) (w 0x15c090829e800b 0x18f4076803905a6 0x1e3c007800503e2 0x2cc0bb8a168013))))))))) (q (q (w 0x4e401b85b10236 0x1c3c980450a16 0x2403880050006 0x1ea001c7910002) (w 0xe0078003079a 0xc0028cf70f29 0x2 0x0)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h20 h28 h44 h58 h59 h64 h79 h92 h100 h116 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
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
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720998 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4147,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 Z1251 57),(R u100 Z2254 100),Z3204⟩,⟨Z403,Z1544,(R Z2408 u15 15),Z3388⟩,⟨Z797,(R (R Z1788 u33 33) u36 36),(R Z2645 u116 116),Z3692⟩,⟨(R u21 Z1078 21),(R u101 Z1997 101),Z2894,(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1339 u74 74) u122 122),Z2272,Z3258⟩,⟨(R u10 Z475 10),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3493⟩,⟨(R (R Z904 u17 17) u20 20),(R u100 Z1859 100),(R Z2777 u53 53),Z3765⟩,⟨Z1128,(R u100 Z2048 100),(R u121 Z2936 121),Z4043⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1452 21),Z2341,Z3301⟩,⟨Z542,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2547,Z3548⟩,⟨Z956,Z1905,Z2813,Z3824⟩,⟨(R u85 Z1168 85),(R u121 Z2093 121),(R u121 Z3038 121),Z4070⟩⟩,⟨⟨(R u84 Z184 84),Z1518,(R u78 Z2370 78),Z3317⟩,⟨(R (R Z615 u74 74) u92 92),Z1730,Z2594,Z3632⟩,⟨(R (R u84 Z1036 84) u92 92),Z1957,Z2850,Z3916⟩,⟨(R u84 Z1215 84),Z2181,(R u57 Z3124 57),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u121 Z1271 121),(R u100 Z2258 100),(R Z3209 u122 122)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1554,Z2414,Z3418⟩,⟨(R u78 Z814 78),(R u100 Z1799 100),Z2652,Z3701⟩,⟨(R u21 Z1083 21),Z2019,(R Z2908 u116 116),(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z91 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2284 37),Z3262⟩,⟨(R (R u10 Z484 10) u14 14),Z1597,Z2482,Z3501⟩,⟨(R u84 Z921 84),(R (R u100 Z1867 100) u116 116),Z2792,Z3774⟩,⟨(R u21 Z1133 21),(R u100 Z2054 100),(R u121 Z2940 121),Z4050⟩⟩,⟨⟨Z141,(R Z1470 u157 157),(R Z2353 u14 14),Z3305⟩,⟨Z554,Z1636,Z2560,Z3560⟩,⟨(R u84 Z968 84),(R u37 Z1910 37),Z2824,Z3868⟩,⟨Z1182,(R u121 Z2106 121),Z3052,Z4076⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u78 Z1529 78),(R u78 Z2374 78),Z3322⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u100 Z1749 100),Z2610,Z3645⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u37 Z1961 37),(R Z2856 u117 117),Z3924⟩,⟨(R u84 Z1220 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3138 121),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4166,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1288,Z2262,Z3226⟩,⟨(R u65 Z443 65),Z1562,(R Z2430 u79 79),Z3428⟩,⟨(R u78 Z818 78),Z1810,Z2764,Z3747⟩,⟨(R u85 Z1103 85),Z2031,(R u57 Z2923 57),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z102 1),Z1384,(R u101 Z2304 101),Z3293⟩,⟨Z520,(R Z1605 u79 79),Z2486,Z3517⟩,⟨(R u84 Z925 84),(R u37 Z1873 37),Z2796,Z3810⟩,⟨(R u21 Z1143 21),Z2061,(R u121 Z2944 121),Z4057⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z1496,(R u78 Z2359 78),Z3309⟩,⟨(R Z564 u79 79),(R Z1653 u92 92),(R (R Z2567 u58 58) u178 178),Z3603⟩,⟨(R u84 Z972 84),(R u37 Z1914 37),(R Z2832 u53 53),(R (R Z3897 u15 15) u79 79)⟩,⟨Z1196,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3102 u92 92) u116 116) u122 122),Z4115⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1536 78),Z2385,Z3327⟩,⟨(R u78 Z713 78),(R u100 Z1754 100),(R (R Z2618 u59 59) u179 179),Z3663⟩,⟨(R u21 Z1050 21),(R u37 Z1972 37),Z2863,Z3931⟩,⟨(R u84 Z1226 84),Z2218,Z3166,Z4137⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2266 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z463 10),(R Z1577 u15 15),Z2439,Z3471⟩,⟨Z822,(R u100 Z1848 100),Z2768,Z3754⟩,⟨(R u85 Z1108 85),(R u100 Z2042 100),(R u57 Z2927 57),Z4035⟩⟩,⟨⟨(R u65 Z117 65),(R Z1391 u92 92),Z2330,Z3297⟩,⟨Z532,Z1614,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3524⟩,⟨(R Z934 u81 81),(R u101 Z1889 101),(R Z2804 u117 117),Z3820⟩,⟨(R u85 Z1157 85),(R u57 Z2074 57),(R u121 Z3028 121),Z4063⟩⟩,⟨⟨(R u100 Z180 100),Z1507,Z2366,Z3313⟩,⟨Z600,(R Z1657 u92 92),(R (R Z2589 u116 116) u122 122),Z3610⟩,⟨(R Z988 u81 81),(R u101 Z1936 101),Z2840,Z3910⟩,⟨(R Z1204 u20 20),(R (R Z2167 u74 74) u122 122),(R u57 Z3111 57),Z4121⟩⟩,⟨⟨(R Z374 u136 136),(R u78 Z1540 78),Z2394,Z3353⟩,⟨Z777,Z1765,(R Z2641 u116 116),Z3670⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R (R Z2881 u64 64) u184 184),Z3937⟩,⟨(R u57 Z1239 57),Z2222,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4150,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1256 u17 17),Z2255,(R Z3205 u122 122)⟩,⟨Z404,(R u78 Z1545 78),Z2409,Z3412⟩,⟨(R (R Z798 u14 14) u15 15),(R u100 Z1796 100),Z2646,Z3694⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),Z2900,(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨(R Z87 u74 74),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2276,Z3259⟩,⟨(R u10 Z479 10),Z1586,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3495⟩,⟨(R (R Z906 u17 17) u20 20),(R u100 Z1862 100),(R Z2778 u53 53),Z3767⟩,⟨Z1129,(R u100 Z2049 100),(R u121 Z2937 121),Z4046⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1456 21),Z2343,Z3302⟩,⟨Z546,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2548,Z3550⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1906 37),Z2814,Z3825⟩,⟨(R u85 Z1169 85),(R u121 Z2096 121),(R u121 Z3039 121),Z4071⟩⟩,⟨⟨(R u100 Z185 100),(R Z1521 u14 14),(R u78 Z2371 78),Z3318⟩,⟨(R Z616 u92 92),Z1732,Z2600,Z3635⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z1958,Z2851,Z3917⟩,⟨Z1217,Z2185,(R Z3129 u53 53),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4163,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u121 Z1274 121),Z2259,(R Z3210 u122 122)⟩,⟨(R u10 (R u1 Z414 1) 10),Z1557,Z2416,Z3424⟩,⟨(R u78 Z815 78),(R u100 Z1800 100),Z2658,Z3703⟩,⟨(R u21 Z1084 21),Z2020,Z2909,(R (R Z3973 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3263⟩,⟨Z512,(R Z1600 u79 79),Z2483,Z3503⟩,⟨(R u84 Z922 84),(R (R u100 Z1868 100) u116 116),Z2793,Z3794⟩,⟨(R u21 Z1140 21),(R u100 Z2055 100),(R u121 Z2941 121),Z4054⟩⟩,⟨⟨Z146,(R u85 Z1475 85),(R Z2354 u14 14),Z3306⟩,⟨Z558,Z1641,(R (R Z2562 u58 58) u178 178),Z3598⟩,⟨(R u84 Z969 84),(R u37 Z1911 37),Z2826,Z3871⟩,⟨Z1190,(R u121 Z2109 121),(R (R Z3099 u116 116) u122 122),Z4077⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1530,(R u78 Z2375 78),Z3323⟩,⟨(R u78 Z650 78),(R u100 Z1750 100),Z2613,Z3649⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u37 Z1969 37),(R Z2858 u117 117),Z3925⟩,⟨(R u84 Z1221 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3143 121),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4167,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1293,(R u100 Z2263 100),Z3227⟩,⟨(R u65 Z447 65),Z1566,(R Z2434 u79 79),Z3445⟩,⟨(R u78 Z819 78),Z1811,Z2765,Z3749⟩,⟨(R u85 Z1104 85),(R Z2032 u36 36),(R u57 Z2924 57),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z103 1),(R Z1388 u92 92),(R u101 Z2313 101),Z3294⟩,⟨Z521,Z1606,Z2487,Z3519⟩,⟨Z926,(R u37 Z1875 37),Z2797,Z3813⟩,⟨(R u21 Z1144 21),Z2064,(R (R u121 Z2945 121) u122 122),Z4058⟩⟩,⟨⟨(R u84 Z175 84),Z1500,Z2361,Z3310⟩,⟨Z565,(R Z1654 u92 92),Z2574,Z3604⟩,⟨Z980,(R u101 Z1932 101),Z2837,Z3901⟩,⟨Z1197,Z2144,(R (R (R Z3104 u92 92) u116 116) u122 122),Z4116⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1537,Z2387,Z3328⟩,⟨(R u78 (R Z718 u74 74) 78),Z1755,(R (R Z2619 u59 59) u179 179),Z3665⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1974 37),Z2869,Z3932⟩,⟨(R u84 Z1227 84),Z2219,Z3167,Z4138⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1336 u92 92) u122 122),(R u100 Z2267 100),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z469 10),(R Z1579 u15 15),Z2444,Z3475⟩,⟨Z883,(R u100 Z1851 100),Z2770,Z3755⟩,⟨(R u85 Z1109 85),(R u100 Z2043 100),(R u57 Z2928 57),Z4040⟩⟩,⟨⟨(R u65 Z118 65),(R Z1392 u92 92),Z2332,Z3298⟩,⟨(R Z533 u15 15),Z1620,(R u121 Z2516 121),Z3525⟩,⟨Z936,(R u101 Z1891 101),Z2806,Z3821⟩,⟨(R u85 Z1159 85),(R u57 Z2076 57),(R u121 Z3029 121),Z4064⟩⟩,⟨⟨(R u84 Z181 84),Z1511,Z2367,Z3314⟩,⟨(R (R Z612 u74 74) u92 92),(R Z1658 u92 92),(R (R Z2591 u116 116) u122 122),Z3611⟩,⟨(R u84 Z1016 84),(R u101 Z1937 101),Z2841,Z3911⟩,⟨(R Z1205 u20 20),(R (R Z2168 u74 74) u122 122),(R u57 Z3112 57),Z4122⟩⟩,⟨⟨(R Z376 u136 136),Z1541,Z2399,Z3359⟩,⟨Z794,Z1782,(R Z2642 u116 116),Z3689⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1987 101),(R (R Z2884 u64 64) u184 184),Z3938⟩,⟨(R u57 Z1242 57),Z2250,(R (R Z3183 u58 58) u190 190),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4151,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u121 Z1265 121),Z2256,(R Z3206 u122 122)⟩,⟨Z405,(R u78 Z1546 78),Z2411,Z3415⟩,⟨(R (R Z799 u14 14) u15 15),(R u100 Z1797 100),Z2648,Z3696⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),(R Z2906 u116 116),(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z88,Z1341,(R u37 Z2278 37),Z3260⟩,⟨(R (R u10 Z480 10) u14 14),Z1588,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3496⟩,⟨(R (R Z907 u17 17) u20 20),(R (R u100 Z1865 100) u116 116),Z2790,Z3769⟩,⟨(R u21 Z1130 21),(R u100 Z2050 100),(R u121 Z2938 121),Z4048⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1458 21),Z2346,Z3303⟩,⟨Z547,Z1634,Z2551,Z3555⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1907 37),Z2815,Z3854⟩,⟨(R u85 Z1170 85),(R u121 Z2100 121),(R u121 Z3040 121),Z4072⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R Z1525 u14 14),Z2372,Z3319⟩,⟨(R (R Z617 u74 74) u92 92),(R (R Z1734 u33 33) u36 36),Z2604,Z3639⟩,⟨(R (R u84 Z1038 84) u116 116),(R u37 Z1959 37),(R Z2853 u117 117),(R (R Z3919 u15 15) u79 79)⟩,⟨Z1218,Z2188,(R u121 Z3132 121),Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4164,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u121 Z1277 121),(R u100 Z2260 100),Z3211⟩,⟨(R u10 (R u1 Z415 1) 10),Z1558,Z2420,Z3425⟩,⟨(R u78 Z816 78),(R u100 Z1801 100),(R (R Z2670 u20 20) u36 36),Z3742⟩,⟨(R u21 Z1085 21),Z2025,(R Z2910 u116 116),(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2290 37),Z3291⟩,⟨Z515,Z1601,Z2484,Z3505⟩,⟨(R u84 Z923 84),(R (R u100 Z1869 100) u116 116),Z2794,Z3795⟩,⟨(R u21 Z1141 21),(R u100 Z2056 100),(R u121 Z2942 121),Z4055⟩⟩,⟨⟨Z152,(R u85 Z1482 85),Z2356,Z3307⟩,⟨(R Z559 u79 79),Z1642,(R (R Z2563 u58 58) u178 178),Z3601⟩,⟨(R u84 Z970 84),(R u37 Z1912 37),(R Z2829 u53 53),Z3872⟩,⟨Z1191,Z2117,(R (R (R Z3100 u92 92) u116 116) u122 122),Z4078⟩⟩,⟨⟨(R u78 Z284 78),(R u78 Z1532 78),Z2382,Z3325⟩,⟨(R u78 Z651 78),(R u100 Z1752 100),(R (R Z2615 u59 59) u179 179),Z3651⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),Z2859,Z3929⟩,⟨Z1223,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3144 121),Z4133⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u10 Z1296 10),(R u100 Z2264 100),Z3231⟩,⟨(R Z455 u74 74),Z1571,Z2435,Z3447⟩,⟨Z820,(R Z1817 u97 97),Z2766,Z3752⟩,⟨(R u85 Z1106 85),(R Z2033 u36 36),(R u57 Z2925 57),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z104 1),(R Z1389 u92 92),Z2325,Z3295⟩,⟨Z522,Z1608,Z2488,Z3521⟩,⟨Z927,(R u37 Z1879 37),(R Z2802 u117 117),Z3816⟩,⟨(R Z1154 u151 151),(R u57 Z2067 57),(R u121 Z3026 121),Z4061⟩⟩,⟨⟨(R u100 Z176 100),Z1501,(R u78 Z2362 78),Z3311⟩,⟨(R u10 Z566 10),(R Z1655 u92 92),Z2586,Z3608⟩,⟨Z981,(R u101 Z1933 101),Z2838,Z3902⟩,⟨Z1202,(R Z2164 u122 122),Z3105,Z4117⟩⟩,⟨⟨Z332,(R u78 Z1538 78),Z2388,Z3351⟩,⟨(R u78 (R Z720 u74 74) 78),Z1758,(R (R Z2620 u59 59) u179 179),Z3666⟩,⟨(R u85 Z1060 85),(R Z1983 u167 167),Z2878,Z3933⟩,⟨Z1232,Z2220,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1337 u74 74) u92 92) u122 122),Z2268,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z473 10),Z1580,Z2450,Z3488⟩,⟨Z901,(R u100 Z1853 100),Z2771,Z3756⟩,⟨(R u85 Z1111 85),(R u100 Z2044 100),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4041⟩⟩,⟨⟨(R u65 Z125 65),Z1393,Z2335,Z3299⟩,⟨(R Z534 u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3545⟩,⟨Z953,(R u101 Z1895 101),Z2811,Z3822⟩,⟨(R u85 Z1166 85),(R u57 Z2080 57),(R u121 Z3036 121),Z4068⟩⟩,⟨⟨(R u100 Z182 100),Z1513,(R u78 Z2368 78),Z3315⟩,⟨(R Z613 u74 74),Z1712,(R Z2592 u122 122),Z3612⟩,⟨(R u84 Z1018 84),(R u101 Z1939 101),Z2842,Z3914⟩,⟨(R u84 Z1213 84),(R (R Z2169 u74 74) u122 122),(R u57 Z3117 57),Z4123⟩⟩,⟨⟨Z399,(R u78 Z1542 78),(R Z2404 u15 15),Z3375⟩,⟨Z795,Z1785,(R Z2643 u116 116),Z3690⟩,⟨Z1076,(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184),Z3939⟩,⟨(R u57 Z1245 57),(R u100 Z2251 100),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4152,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1268 121),(R u100 Z2257 100),(R Z3207 u122 122)⟩,⟨Z406,Z1553,Z2413,Z3417⟩,⟨(R (R Z801 u14 14) u15 15),(R u100 Z1798 100),Z2649,Z3697⟩,⟨(R u21 Z1082 21),Z2011,(R Z2907 u116 116),(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z90 1),Z1352,(R u37 Z2281 37),Z3261⟩,⟨(R (R u10 Z481 10) u14 14),Z1592,Z2476,Z3500⟩,⟨(R u84 Z920 84),(R u100 Z1866 100),Z2791,Z3773⟩,⟨(R u21 Z1131 21),Z2051,(R u121 Z2939 121),Z4049⟩⟩,⟨⟨Z139,(R u21 Z1462 21),(R Z2351 u14 14),Z3304⟩,⟨Z548,Z1635,Z2553,Z3557⟩,⟨(R u84 Z967 84),(R u37 Z1908 37),Z2823,Z3866⟩,⟨(R u85 Z1171 85),(R u121 Z2102 121),(R u121 Z3041 121),Z4075⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z1527,(R u78 Z2373 78),Z3321⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R (R Z1735 u33 33) u36 36),Z2606,Z3641⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u37 Z1960 37),(R Z2855 u117 117),Z3923⟩,⟨(R u84 Z1219 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3137 121),Z4130⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,(R u121 Z1280 121),Z2261,Z3225⟩,⟨(R u1 Z417 1),Z1560,Z2425,Z3427⟩,⟨(R u78 Z817 78),Z1808,Z2753,Z3746⟩,⟨(R Z1102 u150 150),Z2026,(R Z2911 u116 116),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨(R u1 Z101 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2299 u173 173),Z3292⟩,⟨Z516,(R Z1603 u79 79),Z2485,Z3506⟩,⟨(R u84 Z924 84),(R (R u100 Z1870 100) u116 116),Z2795,Z3800⟩,⟨(R u21 Z1142 21),Z2057,(R u121 Z2943 121),Z4056⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u85 Z1487 85),Z2358,Z3308⟩,⟨(R Z560 u79 79),Z1647,(R (R Z2565 u58 58) u178 178),Z3602⟩,⟨(R u84 Z971 84),(R u37 Z1913 37),(R Z2830 u53 53),Z3895⟩,⟨Z1192,(R u10 Z2135 10),(R (R Z3101 u92 92) u122 122),Z4114⟩⟩,⟨⟨(R u78 Z287 78),Z1533,Z2383,Z3326⟩,⟨(R u78 Z700 78),(R u100 Z1753 100),(R (R Z2616 u59 59) u179 179),Z3661⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),Z2862,Z3930⟩,⟨(R u84 Z1225 84),Z2217,Z3158,Z4134⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u10 Z1305 10),Z2265,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u10 Z462 10),(R Z1574 u15 15),Z2437,Z3449⟩,⟨Z821,(R u100 Z1846 100),Z2767,Z3753⟩,⟨(R u85 Z1107 85),(R Z2034 u36 36),(R u57 Z2926 57),Z4034⟩⟩,⟨⟨(R u65 Z116 65),(R Z1390 u92 92),Z2329,Z3296⟩,⟨Z528,Z1609,(R u57 Z2490 57),Z3522⟩,⟨Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2803 u117 117),Z3817⟩,⟨(R u85 Z1156 85),(R u57 Z2070 57),(R u121 Z3027 121),Z4062⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1504,(R u78 Z2365 78),Z3312⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1656,(R (R Z2588 u116 116) u122 122),Z3609⟩,⟨Z982,(R u101 Z1934 101),Z2839,Z3908⟩,⟨(R Z1203 u20 20),(R (R Z2166 u74 74) u122 122),(R u57 Z3106 57),Z4120⟩⟩,⟨⟨Z372,Z1539,Z2390,Z3352⟩,⟨(R u78 (R Z723 u74 74) 78),(R Z1763 u97 97),Z2636,Z3668⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R (R Z2880 u64 64) u184 184),Z3936⟩,⟨Z1235,Z2221,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1338 u74 74) u92 92) u122 122),(R u100 Z2269 100),Z3246⟩,⟨(R u10 Z474 10),Z1583,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3491⟩,⟨Z903,(R u100 Z1857 100),(R Z2776 u53 53),Z3757⟩,⟨(R u85 Z1112 85),Z2045,(R u121 Z2935 121),Z4042⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1449 21),Z2340,Z3300⟩,⟨Z541,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2541,Z3546⟩,⟨Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2812,Z3823⟩,⟨(R u85 Z1167 85),(R Z2086 u33 33),(R u121 Z3037 121),Z4069⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1515,Z2369,Z3316⟩,⟨(R (R Z614 u74 74) u92 92),Z1729,(R (R Z2593 u116 116) u122 122),Z3613⟩,⟨(R u84 Z1027 84),(R u101 Z1941 101),Z2849,Z3915⟩,⟨(R u84 Z1214 84),Z2170,(R u57 Z3118 57),Z4124⟩⟩,⟨⟨Z400,(R u78 Z1543 78),(R Z2406 u15 15),Z3376⟩,⟨Z796,(R (R Z1787 u33 33) u36 36),(R Z2644 u116 116),Z3691⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),Z2889,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u57 Z1248 57),Z2253,Z3199,Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
