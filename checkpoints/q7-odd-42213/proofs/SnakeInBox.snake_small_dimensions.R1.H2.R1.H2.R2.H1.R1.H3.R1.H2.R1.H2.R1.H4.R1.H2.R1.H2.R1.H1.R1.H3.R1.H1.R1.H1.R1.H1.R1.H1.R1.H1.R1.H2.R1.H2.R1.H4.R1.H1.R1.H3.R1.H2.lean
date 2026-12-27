import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2533216 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 68723839311931) (lf 468429893160960036) (lf 117657408552976)) (node (lf 10738647176) (lf 1153027620096835744) (lf 139104127590605) (lf 125355600674856)) (node (lf 100616656707719) (lf 7449747535) (lf 8523849851) (lf 15772336214)) (node (lf 12819243183) (lf 1810525) (lf 3318163) (lf 12819243183))) (node (node (lf 11208417415) (lf 139101174472891) (lf 128108608413863) (lf 14362001436)) (node (lf 53328528793629) (lf 1630279) (lf 9372022478413690945710) (lf 1925172)) (node (lf 97318121824393) (lf 1513254010252525584) (lf 68726725247036) (lf 139653278580836)) (node (lf 11879702697) (lf 16980353229) (lf 3244331) (lf 11879702697))) (node (node (lf 24740957921293) (lf 69823216672815) (lf 15638257833) (lf 14362001438)) (node (lf 1351843) (lf 127557309087940) (lf 1007667) (lf 12885450816)) (node (lf 1925295) (lf 5839151123) (lf 140203773386943) (lf 1925295)) (node (lf 3959857203) (lf 123710025195735) (lf 3244363) (lf 3959857203))) (node (node (lf 30238650327059) (lf 35738356162593) (lf 1007723) (lf 14362632278)) (node (lf 125355601207458) (lf 1053962173398220994) (lf 17114800375) (lf 15302418532)) (node (lf 11611185293) (lf 999917328870719638) (lf 17249050873) (lf 11611185293)) (node (lf 855784546461073558) (lf 436900846807679008) (lf 3211631) (lf 855784546461073558)))) (node (node (node (lf 4630814725) (lf 35738221977645) (lf 1062977070778040484) (lf 15771762704)) (node (lf 10404369013426366930962) (lf 680003) (lf 69826438291535) (lf 136350717116456)) (node (lf 127005875364007) (lf 14027448519) (lf 8523833403) (lf 125359358771296)) (node (lf 16040583343) (lf 68725987057741) (lf 3211543) (lf 16040583343))) (node (node (lf 1122313) (lf 1564735) (lf 9076843046387410583718) (lf 876572)) (node (lf 35736342732817) (lf 14430101703) (lf 15906709681) (lf 105565330604086)) (node (lf 8560081976655523119240) (lf 15101206735) (lf 1153060609606910140) (lf 138553901154406)) (node (lf 106114751766697) (lf 69825498701915) (lf 3178801) (lf 106114751766697))) (node (node (lf 1171471) (lf 106115691405495) (lf 1908965) (lf 876574)) (node (lf 1351717) (lf 127557309071496) (lf 67076786634802) (lf 125357211287616)) (node (lf 3288703013) (lf 1810629) (lf 9445881521099197104318) (lf 3288703013)) (node (lf 12550856883) (lf 140202833862863) (lf 3178833) (lf 12550856883))) (node (node (lf 47832447049751) (lf 292768064666468384) (lf 2056427) (lf 1335403)) (node (lf 56628003282983) (lf 7315529805) (lf 17114783975) (lf 1597547)) (node (lf 8707709976289488437388) (lf 9076798001593970114710) (lf 141304224555201) (lf 8707709976289488437388)) (node (lf 1107989974220062870) (lf 1013431976714698912) (lf 3342703) (lf 1107989974220062870)))) (node (node (node (lf 4764917767) (lf 68723839311917) (lf 1892455) (lf 245788)) (node (lf 14631256219) (lf 1728707) (lf 17114718439) (lf 12885426228)) (node (lf 8486285992611741450374) (lf 16040714439) (lf 17114816731) (lf 136354475212896)) (node (lf 35737416622121) (lf 12839366271999406604316) (lf 3293467) (lf 35737416622121))) (node (node (lf 9731907719) (lf 69823350956087) (lf 66527500755045) (lf 17046683676)) (node (lf 12953329809) (lf 14430036103) (lf 1153052362330144976) (lf 123157516910646)) (node (lf 876591) (lf 1712333) (lf 2089087) (lf 16913358972)) (node (lf 11879686289) (lf 53332690001951) (lf 3309887) (lf 11879686289))) (node (node (lf 113261375774854) (lf 140200686117039) (lf 2040041) (lf 17046683678)) (node (lf 55528894308389) (lf 12175328519692063703106) (lf 2023603) (lf 136352327729216)) (node (lf 7315234853) (lf 52232641372183) (lf 17249067261) (lf 7315234853)) (node (lf 4026966052) (lf 1144037465621479630) (lf 3178845) (lf 4026966052))) (node (node (lf 12282159239) (lf 106115691421857) (lf 13429788191944845590604) (lf 17046986878)) (node (lf 56628540203047) (lf 14027432133) (lf 16577781943) (lf 16912449603)) (node (lf 3288719375) (lf 4501428942933745877018) (lf 17248821441) (lf 3288719375)) (node (lf 12819341499) (lf 1153045214430625952) (lf 9663905808) (lf 12819341499)))) (node (node (node (lf 11208302727) (lf 68723570810909) (lf 61029808136231) (lf 12214255644)) (node (lf 3468267126628559306766) (lf 1679557) (lf 17114718383) (lf 15033172020)) (node (lf 468400752277372964) (lf 8781650092566125265038) (lf 68727664902236) (lf 15301697636)) (node (lf 35737416605713) (lf 16980353243) (lf 3227943) (lf 35737416605713))) (node (node (lf 11342520455) (lf 34638576148511) (lf 15638257893) (lf 12214255646)) (node (lf 123158188531856) (lf 127008023044231) (lf 1153052362061512880) (lf 15772074038)) (node (lf 1532077) (lf 1843409) (lf 69827176415294) (lf 139654620758136)) (node (lf 12953460881) (lf 52232909938719) (lf 3227975) (lf 12953460881))) (node (node (lf 7674638256168252850312) (lf 1144019321196298414) (lf 1925227) (lf 12215148598)) (node (lf 88255274378863047984037892) (lf 1695939) (lf 1859795) (lf 14362894422)) (node (lf 12685025453) (lf 423386749323493398) (lf 141304358969569) (lf 12685025453)) (node (lf 34088551858198) (lf 436900847076180048) (lf 3178861) (lf 34088551858198))) (node (node (lf 1319063) (lf 141300197630113) (lf 15906676909) (lf 11274838056)) (node (lf 88859811120685952352403462) (lf 15906480325) (lf 17181909238) (lf 123159664394326)) (node (lf 4228243471) (lf 14967070931) (lf 3227907) (lf 4228243471)) (node (lf 16845856923) (lf 8634112179769926238370) (lf 9664102416) (lf 16845856923))))) (node (node (node (node (lf 1335431) (lf 33539064504349) (lf 486444291670442020) (lf 123154966773776)) (node (lf 32437673631771) (lf 1597507) (lf 139104127590573) (lf 126455112319016)) (node (lf 127005875314855) (lf 6375989319) (lf 8389615707) (lf 136353804124246)) (node (lf 12819226791) (lf 68725987057755) (lf 3326211) (lf 12819226791))) (node (node (lf 13355901063) (lf 139101174472877) (lf 9076870068535266394310) (lf 15033171996)) (node (lf 35736342749201) (lf 56630687948871) (lf 17248936173) (lf 16643981364)) (node (lf 128104984289447) (lf 15101206735) (lf 139105067180221) (lf 15435915366)) (node (lf 106114751783057) (lf 1135030266232520908) (lf 3260715) (lf 106114751783057))) (node (node (lf 112711552868493) (lf 69823216672799) (lf 16712016103) (lf 15033171998)) (node (lf 1368227) (lf 114362498449544) (lf 811091) (lf 13087801408)) (node (lf 1532067) (lf 1761491) (lf 9445881521099734106334) (lf 1532067)) (node (lf 3557187603) (lf 140202833862875) (lf 3260747) (lf 3557187603))) (node (node (lf 47832446984211) (lf 292768064666468384) (lf 1941739) (lf 15033720928)) (node (lf 125355869642914) (lf 1679437) (lf 16712130791) (lf 15435874371)) (node (lf 15906218149) (lf 1108007568553951382) (lf 141304224751841) (lf 15906218149)) (node (lf 1107989974220161190) (lf 436899747296051232) (lf 3244399) (lf 1107989974220161190)))) (node (node (node (lf 1105927) (lf 35738221977629) (lf 1044961022799544484) (lf 136349106503696)) (node (lf 1523867) (lf 811075) (lf 69826438291503) (lf 138549740404776)) (node (lf 127005875298439) (lf 14966989007) (lf 17114833147) (lf 126458870415456)) (node (lf 16040452239) (lf 53332555702301) (lf 3277079) (lf 16040452239))) (node (node (lf 22541129293831) (lf 35738356244511) (lf 9076870068535266164902) (lf 1925148)) (node (lf 53328528777233) (lf 15503843527) (lf 15906513073) (lf 12214362166)) (node (lf 1044928033423917192) (lf 123709085573265) (lf 1153060609606779068) (lf 139653412798566)) (node (lf 11879686313) (lf 53332690034719) (lf 3211569) (lf 11879686313))) (node (node (lf 113809185431687) (lf 140200686117051) (lf 15638241449) (lf 1925150)) (node (lf 29140078370853) (lf 647245) (lf 2056439) (lf 126456722931776)) (node (lf 4094042157) (lf 14765670596) (lf 9445881518900173848766) (lf 4094042157)) (node (lf 32988906012708) (lf 140202699612375) (lf 3211601) (lf 32988906012708))) (node (node (lf 47832446984199) (lf 35738289045536) (lf 1941613) (lf 1925283)) (node (lf 30239321546759) (lf 6241755205) (lf 17114783959) (lf 1925315)) (node (lf 1433647) (lf 66526963769431) (lf 17249018081) (lf 1433647)) (node (lf 9076653868811560468630) (lf 1153045214564941984) (lf 3252619) (lf 9076653868811560468630)))) (node (node (node (lf 4765048839) (lf 68723839311901) (lf 61029942616135) (lf 1335324)) (node (lf 51131384602653) (lf 1859779) (lf 16040911055) (lf 548916)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 17114816699) (lf 138553498501216)) (node (lf 35737416622097) (lf 12839492372788972978204) (lf 3178789) (lf 35737416622097))) (node (node (lf 9731907719) (lf 35738356146207) (lf 57731273498665) (lf 1335326)) (node (lf 15100813457) (lf 15503777927) (lf 1153052362330144944) (lf 125356540198966)) (node (lf 10994736881380318609442) (lf 14027432081) (lf 69826438225983) (lf 17046683755)) (node (lf 106114751733905) (lf 69825498701903) (lf 3350935) (lf 106114751733905))) (node (node (lf 7674566190327676371080) (lf 140200551866551) (lf 16712016041) (lf 11275624488)) (node (lf 55528088969221) (lf 1695949) (lf 2056419) (lf 138551351017536)) (node (lf 7315365933) (lf 423386749323591750) (lf 141304359002337) (lf 7315365933)) (node (lf 1499191) (lf 1144036915530088654) (lf 3277149) (lf 1499191))) (node (node (lf 14429642887) (lf 106115691323553) (lf 13429720636300764741676) (lf 11274715176)) (node (lf 56628540137479) (lf 14832771277) (lf 16577650871) (lf 16913031292)) (node (lf 7449485359) (lf 14967087323) (lf 9482770506747171569856) (lf 7449485359)) (node (lf 12685107379) (lf 1859683) (lf 9663922192) (lf 12685107379)))) (node (node (node (lf 13355786375) (lf 68723570745373) (lf 495453140528414790) (lf 12885426204)) (node (lf 1318945) (lf 15369609413) (lf 16040714415) (lf 15301640244)) (node (lf 468400752277372936) (lf 1712209) (lf 68727664902204) (lf 15772450916)) (node (lf 35737416572945) (lf 15101305037) (lf 3326247) (lf 35737416572945))) (node (node (lf 11342585993) (lf 69823216705591) (lf 15638257893) (lf 12885426206)) (node (lf 303139) (lf 8486466157489704943750) (lf 1153051262549885104) (lf 136351656640566)) (node (lf 1925293) (lf 1712273) (lf 69826371108926) (lf 139654889193596)) (node (lf 7084346957107568115856) (lf 69825364418639) (lf 3293511) (lf 7084346957107568115856))) (node (node (lf 7674638256168252833928) (lf 1581121) (lf 893035) (lf 12886237248)) (node (lf 125905692598437) (lf 1925327) (lf 1859763) (lf 15033172035)) (node (lf 11879686285) (lf 423386199232135190) (lf 17249067233) (lf 11879686285)) (node (lf 30239925518358) (lf 3579091739248066953248) (lf 3260781) (lf 30239925518358))) (node (node (lf 1237129) (lf 1153027620231151792) (lf 16980484301) (lf 13087604776)) (node (lf 100617059377319) (lf 1695823) (lf 16712122600) (lf 125358687682646)) (node (lf 7449600047) (lf 14967070875) (lf 3252619) (lf 7449600047)) (node (lf 9224227824150620029082) (lf 1876069) (lf 100065222246416) (lf 9224227824150620029082))))) (node (node (node (node (lf 1597575) (lf 68723570860085) (lf 486445941139210276) (lf 125353990062096)) (node (lf 50029859676187) (lf 565315) (lf 9298226494919463764140) (lf 11275165736)) (node (lf 127004935774343) (lf 7449731143) (lf 8389615675) (lf 138552827412566)) (node (lf 11745419407) (lf 53332555816989) (lf 3350935) (lf 11745419407))) (node (node (lf 13356032135) (lf 105565801365676) (lf 9076870068535266394278) (lf 15301640220)) (node (lf 53328528793617) (lf 56630687883271) (lf 16040960177) (lf 16912449588)) (node (lf 792726454291169416) (lf 1712335) (lf 139104127525053) (lf 15772467302)) (node (lf 12953460911) (lf 1826911) (lf 3309867) (lf 12953460911))) (node (node (lf 13691388045) (lf 69823216607263) (lf 15638257833) (lf 15301640222)) (node (lf 1466531) (lf 127556637982856) (lf 811059) (lf 117660629778496)) (node (lf 1925307) (lf 1794259) (lf 9445881521099734106302) (lf 1925307)) (node (lf 3959873587) (lf 123710025162959) (lf 3293515) (lf 3959873587))) (node (node (lf 30238650327047) (lf 35738289143856) (lf 1958123) (lf 15302156388)) (node (lf 1368103) (lf 5436448837) (lf 16712130775) (lf 15436636262)) (node (lf 12684992653) (lf 1108003719927611542) (lf 17249050849) (lf 12684992653)) (node (lf 1107989974220161174) (lf 123709890896033) (lf 3285391) (lf 1107989974220161174)))) (node (node (node (lf 2617319431) (lf 68723839311925) (lf 1062975421309026468) (lf 138548129792016)) (node (lf 1786011) (lf 1614019) (lf 13503516619794991923246) (lf 139649252048936)) (node (lf 6715398561535624495238) (lf 16040730831) (lf 16980599003) (lf 15033262176)) (node (lf 8781505959783715618958) (lf 68725987057693) (lf 3293463) (lf 8781505959783715618958))) (node (node (lf 22541129293829) (lf 69823350956091) (lf 9076870067985174806694) (lf 16643981340)) (node (lf 53330676293661) (lf 13893165191) (lf 17248886961) (lf 13087719478)) (node (lf 1044931881915957384) (lf 14027448465) (lf 1139548160517701820) (lf 16644923512)) (node (lf 106114751766673) (lf 53332690001999) (lf 3309875) (lf 106114751766673))) (node (node (lf 113259362508934) (lf 106115691372719) (lf 16712016101) (lf 16643981342)) (node (lf 55528357437477) (lf 745549) (lf 2023651) (lf 12885778496)) (node (lf 7315267629) (lf 1761367) (lf 9408965512754617893054) (lf 7315267629)) (node (lf 4026966066) (lf 140202699579599) (lf 3260753) (lf 4026966066))) (node (node (lf 10256632915856606773254) (lf 35738154827808) (lf 68726792429645) (lf 16644333688)) (node (lf 56628540153895) (lf 7315497029) (lf 17114783927) (lf 16643981379)) (node (lf 3288719399) (lf 6376104027) (lf 17249018049) (lf 3288719399)) (node (lf 4228358203) (lf 9445746397716005126304) (lf 3187075) (lf 4228358203)))) (node (node (node (lf 9597689991) (lf 33538661785629) (lf 61029808365639) (lf 11274616860)) (node (lf 34636831121431) (lf 1613893) (lf 16040911023) (lf 1597492)) (node (lf 1384489) (lf 14966972559) (lf 2072701) (lf 139653010145376)) (node (lf 35737416605737) (lf 15101305051) (lf 3227941) (lf 35737416605737))) (node (node (lf 11342520455) (lf 69823350956079) (lf 66527500754985) (lf 11274616862)) (node (lf 15101075617) (lf 127008023109831) (lf 1071986469257216176) (lf 126456051843126)) (node (lf 1433773) (lf 15101206733) (lf 69827176546398) (lf 17047576702)) (node (lf 12953460905) (lf 69825498701855) (lf 3227973) (lf 12953460905))) (node (node (lf 7674638247921714299016) (lf 140200551833775) (lf 1908905) (lf 426019)) (node (lf 55528894341157) (lf 1679555) (lf 2056403) (lf 139650862661696)) (node (lf 3984766962290204639244) (lf 423386749323591702) (lf 141304359002305) (lf 3984766962290204639244)) (node (lf 34638307581975) (lf 1843297) (lf 3293533) (lf 34638307581975))) (node (node (lf 14429905047) (lf 141300197744817) (lf 13429788191944845393964) (lf 100066832859176)) (node (lf 88858040197222780681601030) (lf 15906513101) (lf 2039929) (lf 17046683715)) (node (lf 3154436111) (lf 16846135515) (lf 3162371) (lf 3154436111)) (node (lf 12685107355) (lf 6913040483) (lf 10939924496) (lf 12685107355)))) (node (node (node (lf 10134610055) (lf 95509714830349899919622172) (lf 495453140528414758) (lf 548892)) (node (lf 18144022470673) (lf 1876165) (lf 140203773452495) (lf 15435874356)) (node (lf 468400752277356552) (lf 53331750412305) (lf 68727664771132) (lf 136354743648356)) (node (lf 11215841098488869093392) (lf 16980386013) (lf 3162411) (lf 11215841098488869093392))) (node (node (lf 1187977) (lf 69823216705567) (lf 16712016103) (lf 548894)) (node (lf 319523) (lf 15638077637) (lf 1007715) (lf 138550679928886)) (node (lf 1433763) (lf 15101206673) (lf 572024230268092478) (lf 1433763)) (node (lf 1466419) (lf 52232641437727) (lf 3162443) (lf 1466419))) (node (node (lf 3422740499) (lf 35738356260913) (lf 909419) (lf 1335363)) (node (lf 94569275629730) (lf 1794243) (lf 1728691) (lf 15033983072)) (node (lf 15906250925) (lf 122609976533143) (lf 17249067201) (lf 15906250925)) (node (lf 34088551759894) (lf 436900847076180000) (lf 3309933) (lf 34088551759894))) (node (node (lf 10805764233) (lf 1153027620231151776) (lf 16980484269) (lf 117659019165736)) (node (lf 96218610196615) (lf 5436465223) (lf 17181909224) (lf 126458199326806)) (node (lf 4058562945784431820814) (lf 16846119067) (lf 3260675) (lf 4058562945784431820814)) (node (lf 1548349) (lf 486445941139456068) (lf 9664225296) (lf 1548349))))) (node (node (node (node (lf 13020446854) (lf 68723570860061) (lf 1062977070778040516) (lf 126453501706256)) (node (lf 10404224882845128286226) (lf 581699) (lf 1957999) (lf 15771959336)) (node (lf 100617059360903) (lf 7449862223) (lf 8523833435) (lf 139652339056726)) (node (lf 16040452263) (lf 68725718605853) (lf 3178761) (lf 16040452263))) (node (node (lf 7305658333200028598407) (lf 138551150198956) (lf 8781695141208057757862) (lf 15435874332)) (node (lf 53330676293663) (lf 12027736546106338197510) (lf 16040927441) (lf 17046683700)) (node (lf 1044931881915957412) (lf 14027448465) (lf 1153060609606910172) (lf 136354877866086)) (node (lf 11879702673) (lf 53332690034775) (lf 3326251) (lf 11879702673))) (node (node (lf 13691617421) (lf 96111964126363120197550110) (lf 16712016101) (lf 15435874334)) (node (lf 1859747) (lf 127557309087880) (lf 679987) (lf 123158187999296)) (node (lf 1053944579064430754) (lf 14698602707) (lf 9445881521099733975230) (lf 1053944579064430754)) (node (lf 92484965266054652776169490) (lf 140202833862871) (lf 3342667) (lf 92484965266054652776169490))) (node (node (lf 47830836371463) (lf 35738289143840) (lf 1925347) (lf 15436374118)) (node (lf 30239724216359) (lf 6241787981) (lf 16712130743) (lf 1925187)) (node (lf 15906349229) (lf 1108007568553853078) (lf 17249050817) (lf 15906349229)) (node (lf 1107986125593821334) (lf 1153045214564942032) (lf 3309935) (lf 1107986125593821334)))) (node (node (node (lf 2617434119) (lf 35738221912093) (lf 1062977070777794724) (lf 139647641436176)) (node (lf 14631256219) (lf 1630403) (lf 13503584176538449985582) (lf 12214255668)) (node (lf 8486322024707362447522) (lf 14966972615) (lf 16980598971) (lf 15772418144)) (node (lf 1450033) (lf 68725718491165) (lf 3244315) (lf 1450033))) (node (node (lf 1188959098322862084) (lf 35738356211743) (lf 1908841) (lf 16912449564)) (node (lf 53330676293649) (lf 15503909063) (lf 17248690353) (lf 117659958689846)) (node (lf 1044931881915941000) (lf 15101206733) (lf 1153060608667254972) (lf 16912449643)) (node (lf 12953460909) (lf 69825498701911) (lf 3277117) (lf 12953460909))) (node (node (lf 113261375783055) (lf 140200686117047) (lf 15638241449) (lf 16912449566)) (node (lf 29139809902597) (lf 745551) (lf 2023635) (lf 15772155968)) (node (lf 4094009381) (lf 48934106488855) (lf 141304359002361) (lf 4094009381)) (node (lf 3557179428) (lf 1008928926708973774) (lf 3293521) (lf 3557179428))) (node (node (lf 10256777031044682629126) (lf 106115691421873) (lf 68726792429613) (lf 16912769148)) (node (lf 56627600613383) (lf 7315628109) (lf 16577781975) (lf 16644595832)) (node (lf 4228259887) (lf 6241869907) (lf 141303956119745) (lf 4228259887)) (node (lf 4501284810151336230938) (lf 1153045214564843680) (lf 3219847) (lf 4501284810151336230938)))) (node (node (node (lf 10134560903) (lf 68723570810925) (lf 56631493189671) (lf 426012)) (node (lf 2287540397372235497486) (lf 1459208065340948484) (lf 17114718415) (lf 14362001460)) (node (lf 26940786663461) (lf 16040714383) (lf 68726792364093) (lf 126459138850916)) (node (lf 26941055115281) (lf 139103322218715) (lf 3211559) (lf 26941055115281))) (node (node (lf 1122439) (lf 69823350956063) (lf 66527500738601) (lf 426014)) (node (lf 123708011454609) (lf 118211393151111) (lf 1153052362329948336) (lf 12214689846)) (node (lf 1417379) (lf 14027432081) (lf 69827176546366) (lf 138555109113976)) (node (lf 11879653521) (lf 69825364451415) (lf 3260741) (lf 11879653521))) (node (node (lf 7674638256168252850316) (lf 1144019871287689390) (lf 16712016041) (lf 1335348)) (node (lf 55528894275589) (lf 1925325) (lf 2056371) (lf 14362001475)) (node (lf 11879686309) (lf 396364601467912214) (lf 17249067257) (lf 11879686309)) (node (lf 34088551858214) (lf 53332555800609) (lf 3318163) (lf 34088551858214))) (node (node (lf 118209782145159) (lf 106115557105825) (lf 16980484325) (lf 105564391079976)) (node (lf 88859811084653856798556166) (lf 14832738501) (lf 140754200477928) (lf 17047249022)) (node (lf 7449468967) (lf 14832853147) (lf 3187075) (lf 7449468967)) (node (lf 12550824091) (lf 15504023779) (lf 92368640737296) (lf 12550824091)))) (node (node (node (lf 11208351879) (lf 95509714816837451367415836) (lf 468430992672604198) (lf 1597468)) (node (lf 35736342749213) (lf 15369609413) (lf 140203773452463) (lf 876596)) (node (lf 97318121824421) (lf 53331750395921) (lf 563017030879117372) (lf 138553766936676)) (node (lf 106114751783081) (lf 139103322218701) (lf 3195179) (lf 106114751783081))) (node (node (lf 1384585) (lf 34638307647519) (lf 1908967) (lf 1597470)) (node (lf 417827) (lf 14027366537) (lf 1007699) (lf 139650191573046)) (node (lf 1532079) (lf 6107619411) (lf 141304358756543) (lf 1532079)) (node (lf 3691421747) (lf 69825364418591) (lf 3195211) (lf 3691421747))) (node (node (lf 1237015) (lf 35738356260897) (lf 876643) (lf 1597603)) (node (lf 1026915284316102818) (lf 1925339) (lf 1126035161941164210) (lf 15301640259)) (node (lf 12684992677) (lf 1108007568553951430) (lf 141304358772929) (lf 12684992677)) (node (lf 105015642742935) (lf 436900847076114464) (lf 3342701) (lf 105015642742935))) (node (node (lf 1319049) (lf 1153027620231053472) (lf 15906480301) (lf 123156577386536)) (node (lf 127005338443943) (lf 6376005711) (lf 2056315) (lf 14362173526)) (node (lf 11879702695) (lf 9224371956933029675162) (lf 3293443) (lf 11879702695)) (node (lf 35738222026805) (lf 486445941139456036) (lf 13087408144) (lf 35738222026805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27c39ec22f04cd 0x1abc1b586b08e7f 0xa8c1d683528e83 0x78426881e88e87) (w 0x7a6280853883c3 0x9440a347458486 0x12fc29c424b8496 0x13ac1e6835e8e8f)) (q (w 0x1d2e1da87448e93 0x4cc12080e703ad 0x15ec2c985a101b2 0x42ba85790aee) (w 0x134426d84248b27 0x133c26a854289a3 0x14e426081d88e9b 0x1d4626383548e9f))) (q (q (w 0x1a43a9c1bf03b1 0x1d5e28585268eab 0x14723acc4eb06c5 0x1a41ab475b8a02) (w 0xd84267836686af 0xd9e1e282a906c3 0x149a3aec54f0ead 0xfd420d475f8996)) (q (w 0x142c2aa852a8ec3 0x1d9622884fc8ec7 0x1b5436484770ead 0x17bc2df47678da6) (w 0x176e2f285da8ed3 0xf9a3b5c0b50c85 0x142c295476d8672 0x1dc627184fa8edf)))) (q (q (q (w 0x157c1f547738886 0x1dde1b583e08eeb 0x13f23bcc2b1004d 0x11dc203477b88ae) (w 0x101a3bfc29d0efb 0xabc1b24781889e 0x1e1625f85348f07 0x14a23c3c2990695)) (q (w 0xac41b047898a16 0x1e3611885388f17 0x1c223c7c5530edd 0x5d40eb47918862) (w 0x6d4140417582f2 0x1e4e19c83f082f3 0x13ea3cac1bf039d 0x1e6622b879789ce))) (q (q (w 0x16323cdc4770a5d 0x175c2e245818b02 0x163609982d10b4a 0x13ea3cec4e709f1) (w 0x6d413d445788ae 0x1e8615880068f3f 0x169e09985850b4d 0x4aa3d1c4ed03c9)) (q (w 0x4040f047a5804a 0x1ea626284008f4f 0x1eae16282f1058d 0x1a3d6c157028d) (w 0xd92377c66d0dde 0x3ec0f047af8562 0x94e12981468f63 0x1ece34c80b50d21))))) (q (q (q (q (w 0x1b123d0c28f0f41 0x4ba3dac6f9016a 0x30c09547b7836a 0x11ac29747b98182) (w 0x1e2e1e0878a8f77 0x79a3dec5070a71 0x12ca3dfc4cf09ba 0x169409947c188ee)) (q (w 0x1114082812c8b4b 0x1f1618884a08f87 0xb823e3c2b3000d 0xfc4187837305ee) (w 0x6d413f42f787de 0x11f40d584ba8f93 0x1f363a383548f97 0x18fe319863f000d))) (q (q (w 0x31432c84f303cd 0x1c400347cf8186 0x1f4e1b583588fa3 0x1f5622a81b50259) (w 0x1f4637b87d10d7d 0xe343ebc2190a39 0x1f6e0df81cc8fb3 0x75a3eec03d0101)) (q (w 0x8bc13247df8462 0x1f8e14e840a8fc3 0xa643f2c3310591 0x1fa60df81d68fcf) (w 0x14723f5c2190395 0x1da42f047ed8982 0x1e322f0c48d05a2 0xebc3b4c7df0982)))) (q (q (q (w 0x29c11b826a8fdf 0x1fce28585428fe3 0x42d085eb0af1 0x1fde0df81ca8feb) (w 0x101a3fcc3af06a5 0x16142c144818902 0x16160e484de8b07 0x51a3fdc0d10231)) (q (w 0x8c43f447fd8392 0x200628684de8fff 0x12cc184847f05c1 0x12c2401c28f0972) (w 0x1214402c4b902ba 0x144c0a348078962 0x202e106826c9013 0x15e62bd85790001))) (q (q (w 0x15ee0c1817f04f5 0x12cc25c82f50909 0x203e2d385e8901b 0x30c08487fd03c9) (w 0x1fd63fa81329023 0xb422d0c5a10265 0x158439d45c18b82 0x130429c48138aae)) (q (w 0x15dc2ba8000902b 0x15de02f83588aeb 0x7ea404c4691011 0x8bc0ee41fb8392) (w 0x20662858544902f 0x5ec246822d101d 0x76a407c5350a72 0x1fb40e6481b837e)))))) (q (q (q (q (q (w 0x207e0de81cc903b 0x1b4a410c5010fb1 0xebc34648238ada 0x40c33b48258cfa) (w 0x155c35348278d52 0x20ae2b084f69053 0xc82416c22f0fd1 0xf72417c5d70b9e)) (q (w 0xd0c1b148318142 0x7e40fb84de9067 0x7e611b853883ef 0x9b2210c4210ee1) (w 0x86430d47718336 0x20de1df81f8906b 0x73c41cc4c507fd 0x12e417a84b29077))) (q (q (w 0x6160c28050907b 0x21604180850b19 0x20fe09a813904ad 0x163224fc49f028d) (w 0x202420c4890916 0xefc3a248438032 0x211e19783f0908b 0x11bc28f4849873e)) (q (w 0x212e23585288a3f 0x147a426c32907dd 0x1d43e7421b8436 0xca41e283ee8a3f) (w 0x5fc03881108f9f 0x213e0f181e50186 0x214624382a10859 0x51a429c43d09f9)))) (q (q (q (w 0xa04124824d035e 0x9240a3485584fa 0x13b412781e290af 0x77c010810c90b3) (w 0x11dc29441df8306 0x6060c087ac90b7 0x13a421684d30a89 0x160e2c180008f5b)) (q (w 0xd8242ec4e90849 0x62425b485f8782 0x94a430c1a504fe 0x121c2a2425384aa) (w 0x21960c381e290c7 0x107a433c3f50839 0x20242a2486987ea 0xce421f82c690d7))) (q (q (w 0x147e0e9851e90db 0x21be1118221028d 0x21c609a813f044d 0x21b2439c5010a6d) (w 0x140441b48758566 0x151c24c880890ef 0x134c20648798a96 0x132c2a5487b8a4e)) (q (w 0xefc0f445498a92 0x37e0b080de8a97 0x77a00fc01f0309 0x30406f41858186) (w 0x43e061810e81bf 0xaea0efc4650941 0xa4c1fc42bb851e 0x436061810c87f3))))) (q (q (q (q (w 0x442089c0c30225 0x118c24241118186 0x37606080dc890b 0x38a070c0c101c1) (w 0x11943e240e38182 0x1f1627284f68943 0x60243ec4e509f5 0x15ac3b241818182)) (q (w 0x11c622d847090ff 0x11ca23ac45b08e9 0x2f407a447388b6 0x3e605e80f881eb) (w 0x71a05ec0bd01ed 0xa1c15340f7817e 0xa9e22e848e838f 0x123214bc285052d))) (q (q (w 0x2ec06c448d88ba 0x123e01c87c281b3 0x205a3e1c6710fa1 0xa3417b47d180d2) (w 0x2046278881085ef 0x1f1a401c13b1005 0xe3441847c7851e 0x210622e8840902f)) (q (w 0x22c9c0bb0b25 0x15f4000457f8afe 0x15f62ce81328003 0x4ca2cec59f0265) (w 0x16b407b41338b46 0x167e2de82d081ef 0xb422d1c5bf05a1 0x171416845ad8b86)))) (q (q (q (w 0xb462e382d08b7b 0x167a2bec5ed0af9 0x17bc2ce459f8bda 0x168e2f785a28b3b) (w 0x16622cac5eb0b29 0x17ac2da45998bd6 0x16e62f585b88b6b 0x17322dbc5e50b6d)) (q (w 0x179400045bf8bca 0x4ce2f281328003 0x16422d6c5e50b59 0x175c2dd45918bae) (w 0x170e2eb85ce8b77 0x15fa2e2c5d70ba9 0x175c2de457f8bae 0x166e2d9859a8b7b))) (q (q (w 0x1a2d9c6eb000d 0xa4400342d985b2 0xa3614680068523 0x1a2e3c6e9000d) (w 0xa3c00342838506 0xa4e1498006851f 0x1a16ac2d5000d 0x19ec00342dd85ba)) (q (w 0x173e37080068b9b 0x1a2eac6c3000d 0x1bdc00345d78de6 0x17ae36c80068bcb) (w 0x1a2f6c6ad000d 0x1b7400345ef8dca 0x1a5634a80068cf7 0x1a2ffc5ff000d))))))) (q (q (q (q (q (q (w 0x197c17040078c3e 0x1600282e08c3f 0x16ca170c66b0c3d 0x31c1fc45b38cd6) (w 0x171e33485c687f3 0xa4a141c65d0505 0x194c2e64293818e 0x173e33285ce8b9b)) (q (w 0x175a2eac65b0ba9 0x19c42f245d78cde 0x17ae33085ea8bcb 0x17ba2f6c6590bd9) (w 0x198c33d45ef8cce 0x197e32b86948c3f 0x1a2fac5f50bfd 0x20440f040078c26))) (q (q (w 0x19a6068883a8bff 0x101233dc22f0ea9 0x1ea40e5469581a2 0xdc43a46ad81a2) (w 0x82c106862e8d87 0x70c0e087f48db3 0x7440e680cf0dbb 0x112414e82c88dc3)) (q (w 0x1bba374c3390dcb 0xa32375c72d000a 0x1c437746f380e2 0x8bc03481d88def) (w 0x40c27884288f53 0xf0c1e480049023 0x22060b3852a9077 0x4ac441c15701c5)))) (q (q (q (w 0x4160828445091e 0x1e8a247c2430ea9 0x8dc133488584a6 0x2226105826c910f) (w 0xce4445c455058d 0x223e1058886911b 0x224622084910965 0xee61de83b90b79)) (q (w 0x1c4379828f0589 0x8341098616877b 0x1efc08082909127 0x225e19483e6912b) (w 0x1c42e648998792 0x2276038865e9137 0x202244fc20b0e7d 0x1514212847901fe))) (q (q (w 0xfdc27484911122 0x40c21240ff8896 0x215a450c4911013 0xa0413e81a3035a) (w 0x215e126827e835b 0x1fd2451c0c90801 0x151a077c0e901de 0xea43de47f58a16)) (q (w 0x229626a83648f7b 0x10b21d5c3ab07b9 0xea41ee48a7855e 0x22a627587f48753) (w 0x16ba455c3cb0dd5 0xea210fc21f0266 0x3b420f43a9870a 0x90c1da853a915b))))) (q (q (q (q (w 0x22c615682c2915f 0x1e1a459c2a90e91 0x142ea48b58742 0x22e626081d6916f) (w 0x179245dc0eb03b5 0x1fd245ec735000a 0x8f429c48bf8aaa 0x118428d872e847b)) (q (w 0x118428c48c188b6 0x1416282851c9187 0x5cc29b4207840e 0x15543c448c582de) (w 0x167c2ec8474918f 0x116c0a682e91193 0x232622d88c89197 0x5bc0b688b91189))) (q (q (w 0xc842cf85c89173 0x13bc157835e8b93 0x23360a68474918b 0x1fca467c4f31065) (w 0x117c1ff48d18aa2 0x22a62a888a891a7 0x230a46ac4c5083d 0x52c29048c388b6)) (q (w 0x1416100850491af 0x107a46cc4ef1065 0xfd41ff48db8022 0xc0c183841a91bb) (w 0x236e00788da8607 0x12e246fc2e5052d 0xfd41fe48e18922 0x226044809891c7)))) (q (q (q (w 0x26616782cd0641 0xb3635e85670d51 0x239617582ef0809 0x239e37885670d81) (w 0x116c46685a70bbd 0x118422e85348bbf 0x8b42848538919b 0x15442b386d491d3)) (q (w 0x1b4c2ae873a91d7 0x12442a448eb91d6 0x23be157842291db 0x14ac11481fd04cd) (w 0xf84180853491e3 0x116c46948f38766 0x23d6012836091a7 0x23de100822b04cd))) (q (q (w 0x235a044c1710111 0xe940f44171829a 0x42e08581ea91af 0xa3247cc2290a71) (w 0x1b3c45b48fb8182 0x116c22f83fc916f 0x23f624b87f288bf 0x1dba47fc47d0f11)) (q (w 0x17a4246476f8aa2 0x6440ca85a49203 0x125408484249207 0x1c0400285ea920b) (w 0xac403b8364920f 0x14043c6490989e6 0x157412588789217 0x694125886a921b)))))) (q (q (q (q (q (w 0x1002435c55d035e 0x124441e490f87ea 0x1574248886b087e 0x23161a188c49223) (w 0xb1a489c4870a69 0x245e21f8915855e 0x14a229ec4870a79 0x1447d49198a1e)) (q (w 0x124c155842a9237 0x247e2ab87c4923b 0x51a490c38d07b9 0x1cd2491c1af034a) (w 0x249623284690a86 0xb82493c2e507f9 0xa4c14780c51002 0xcc19d82c69003))) (q (q (w 0x24a623383f88067 0x462495c45109f5 0x121c433492d81da 0x212e0fe884a925f) (w 0x13e2498c5010a69 0x125c40349338ada 0x24d624c8544900f 0x24de23d83a10ead)) (q (w 0x24e6270855709ed 0x76a181c30307c1 0xbf420d40f381e6 0xc0e181893b8602) (w 0xd7a49ec19904d9 0x1104450493f8796 0x108c21084249143 0x2506106851a8843)))) (q (q (q (w 0x11444a1c56d09f9 0xc5400e8050928b 0x252618782ba928f 0x14e24a5c4ed1031) (w 0x1594293494d874a 0x254623b8526929f 0x884437892310ad 0x1244435485590aa)) (q (w 0xe34345486b89d2 0x1d41b149538c2a 0x9ec25288c692ab 0x129640c849910de) (w 0x7824abc3b5102d 0x155440c4959820e 0x21562b3885492b7 0xd9227cc56109f1))) (q (q (w 0xa424aec0750f7e 0x113427d495f806e 0x29c1d883e092c3 0x25961fb840892c7) (w 0xd92432c18910c9 0xc6c25b49678686 0x25ae010811092d3 0x9ea4b6c1511191)) (q (w 0xd0c1a5496f82ba 0x25ce14e834a92e3 0x259a4bac39d0a5d 0xe9c1ee497780ee) (w 0x5c413649798706 0xce41f741718422 0x25f62b583e692f7 0x1f6a418c3b11061))))) (q (q (q (q (w 0xa7436f497f8432 0xdec2b2876c9303 0x1404264498386ee 0xf9c2ad86f5130b) (w 0x261e0df828b0512 0x18f4144828706ad 0x262636b835786d6 0x10024c5c2ab0845)) (q (w 0x12442a1498d886e 0xa1c3fc498f89d2 0x8340e649918512 0xd5c3554993837e) (w 0x23be27788ee86af 0x2656144828706b5 0x265e24b83c90a91 0xf724ccc2130eb5))) (q (q (w 0x344487499b8762 0x26762778364921f 0xa2c14280d11319 0x267e0b180dc931b) (w 0x1e0a4d0c41b0dc5 0xa1c456478389de 0x115409349a38516 0x269e43486e2934b)) (q (w 0x120c28582230a51 0x26ae27f84c89353 0xd924d6c28b0512 0x82c13349af8552) (w 0x26ce22889389363 0x268e37189a30cf1 0x13f24dac19b04d5 0x1a41ad49b78ad6)))) (q (q (q (w 0xa1c1e3863d0dae 0xd8a1adc3a50512 0x2424dcc35f0046 0x113422183f903ee) (w 0xd0c27289b906f6 0xd82048c2830dce 0x29c13541f7856e 0xd0c4dc42b7845e)) (q (w 0x139441543f989ca 0x13942b584f68887 0x1bc43a5863c9057 0x13dc49c85610dea) (w 0x20ae41586db09ca 0x20aa4ddc4770811 0xd92048c6ab0122 0x1a44ca49bd8042))) (q (q (w 0x1bc448586c0932b 0x26524dfc5610ada 0x1b6c3b6863d074a 0xddc04649958dae) (w 0x1b024cac99506ef 0x15bc37a86f110ee 0x18f44ca85590ac6 0x1aac04886db0dae)) (q (w 0x270649c86f4932b 0x1ffa4e1c29d080d 0xebc48549c581da 0x26fe1d789be938f) (w 0x1d944df85570de9 0x1aac04886d7132a 0x155e10581cc8123 0xd0c45a4995837e)))))))) (q (q (q (q (q (q (q (w 0x143c1be808e937f 0xd841bd808c86fb 0x1eba046c0730562 0x2726039837b8686) (w 0x1bb44c4808d0505 0x23a046c6ab0122 0xdf429581f51306 0x23436d8565073a)) (q (w 0x15a405a83ea811b 0x1a4c4bf861c811f 0xcbc14d82c28123 0x23404886f086fb) (w 0xd0c4b9408d8d56 0x262600282829307 0x268e21f84551345 0x1e2e1b3878b0009))) (q (q (w 0x24624e5c3430f05 0x1b9c4c4491988ee 0x273617983291313 0x1e2a0fbc07303ed) (w 0xdc03982b106fa 0x1e2e1e4898886fb 0x9920d9c1b30501 0xd4c36b49cf8462)) (q (w 0xf0c288837e93a3 0x275622a867893a7 0x275e185830d0a91 0x1b04105873f0c79) (w 0xa2c144898493b3 0x18f439f86c0930b 0x156c1e483ef016a 0x187410c89850dea)))) (q (q (q (w 0xe541cd86f11312 0x27324c2c1bf073a 0x18724c2c985072a 0x1a4c05a89cd93b2) (w 0x1a4c4c2832907d2 0x1bd424786d687d3 0xfa41e483c50c7a 0xd6c37a43e98d26)) (q (w 0x1aac349863d091e 0x1d144df86f086b7 0xf0431e86f51312 0xe941ad86d7078e) (w 0xdfa1adc6ab07d2 0xa2c14483451356 0x262419a89869357 0x26141f4835b1356))) (q (q (w 0x2343558693037e 0x261404789cc811b 0x1a4c1ad808d0de2 0x8c40ec408d8d56) (w 0x8340e5408f837e 0x114441586aa86b7 0x2344e386da87d3 0x1b5c22889c10d56)) (q (w 0x15843b243e987d2 0xfa61f486f11057 0x11441f489430d81 0x261619284b887d3) (w 0x261e25d830d0965 0xc94224829d0581 0xe644c489ab8552 0x263434949c18742))))) (q (q (q (q (w 0xb1c01f89cd8cf2 0xfa437682a9064a 0x268e21789a293b3 0x1aac4e086df13b2) (w 0x27061d083991312 0x12c24d1c9a30d55 0xa0a4ecc551092e 0x276e14e82c1055a)) (q (w 0x1b8c01f82ab058d 0x1bb421b84310cf2 0xc944ed49dd87d2 0x11ac4ec86f493b7) (w 0x1b7c4ee83fd0ff2 0xa1c4d1832513b6 0x1b6c14582850512 0x2b413349a3811a))) (q (q (w 0x27044d186d693b3 0x268e1d083991312 0xd8401b830b0585 0xaa41a482d900e6) (w 0x276e01b82d89383 0x268c1b589c10dad 0x19741cc83a11312 0xfa4376808d0db6)) (q (w 0x1bc404886aa9347 0xa0a4d1c9a30123 0x275c25b49c1806e 0x277e159842293bb) (w 0x1b6a3d7c7af0505 0xfa4376808d06ae 0xa1421883fc811b 0x12ac09743578516)))) (q (q (q (w 0x324217803f122e 0x100c1fe86790dc6 0xa2c142898d06ae 0xfa4376808d0dae) (w 0x26b4296435788d6 0x1aac0df80911346 0x7f40e6409186ae 0x1aac0df809106af)) (q (w 0x260a048c6df0d26 0x24404686d71346 0x26244ed82c4811b 0xa0a048c65d0f42) (w 0x2441a383e99212 0x2464e087e5011a 0x101a201c34706c5 0x1aae20584ab933e))) (q (q (w 0xce416447e589b2 0xd4c1d8863c922f 0x267e1b58289050e 0x24636d80910dae) (w 0x18f24d1c0710505 0x22543f249ad877e 0x23432e897300f2 0xf9403f82c8912b)) (q (w 0xdc04043e5912a 0xf94141889580e2 0x1bb2048c08d0122 0x112404680910f2e) (w 0x11dc2a885268123 0x40c4d343e58a16 0x139c49549a781ca 0x1bb44edc08d1257)))))) (q (q (q (q (q (w 0x19e24f1c99f13c3 0xfa404649e5931a 0x278e4f186d70686 0x19e24f3c24f03c1) (w 0x10c421b86e30206 0xfc16449e9811a 0x1bb401f89e493d7 0x24604886df13b6)) (q (w 0x268e04689a30101 0x278c36d8091122d 0x22240cd89d493b7 0x2cc36085fd0c3a) (w 0x2444d1809b016a 0x2464ed89e30db6 0x1d5a2fec39d0695 0x40c0f349a38aa6))) (q (q (w 0x246048869293ab 0x13cc00c801b12b9 0x276e40f81e692bb 0x4044f486ad0cf1) (w 0x1bd2356c08d050a 0x276c04684ed110e 0x1b0430e820b0d5a 0x225404d80b50c7a)) (q (w 0x234379829d0dbe 0x2222356c0910cba 0x1ab414149db8336 0xd0c1f446ad8d26) (w 0x1ab436d836b0dae 0x1bb21f4c9e1011a 0x1ab6046898d1256 0x26360468287134d)))) (q (q (q (w 0x49c114818f04c9 0x1004064898d03c2 0x2636046828b050a 0x13c440884db03cd) (w 0x27a421886e30f8e 0x1e643768455131a 0x23432e86ad0cf2 0xa0a356c6c10d26)) (q (w 0xa0e05a8081006a 0xfa430e88170c79 0x13cc1a18363074a 0xa0c36d899f0dae) (w 0xa0e04687990dda 0xf7436b83a5119d 0x26c1f4808d133e 0x2d436d861d071a))) (q (q (w 0x139c49948178d5a 0x205c4e080809267 0x1ab404689330dda 0xa0e14189cc8d5b) (w 0x1bb240bc20d0d25 0x205c36089330506 0x2444c0808d0d5a 0xbe41e1878a8507)) (q (w 0x142c2a987570a8e 0x27c44746ad873a 0x205e31e861d0f17 0x59c12984ed0d59) (w 0x1bd42a9878f0eae 0x19741ce8693102e 0x1bc4048808d0dce 0xf2c4e846ad8506))))) (q (q (q (q (w 0xe9418982f91312 0xa1c3fa85450a4e 0x13b41f480910512 0x1bc42a8850b011a) (w 0xff436f42f98506 0x7f4296846b0906 0x94c31e80a704ce 0x1b9c32e82f90452)) (q (w 0x1b6c046828b050a 0xa0c378850b0d5a 0x121c24e89a0850b 0x99c1d282290a9a) (w 0x1874056820b07ba 0xe041d083991312 0xa1c276850b050a 0x1ab436d808d0516))) (q (q (w 0xa161f482830de2 0x1a4c14288170de9 0xa1c4d68352850b 0x1eba144c3e90512) (w 0xa2436b84f30686 0x25bc3c44289811a 0x7240c3886f028e 0x256c2aa81e503c2)) (q (w 0xa2437a84ed049e 0x1b9c32e82850d82 0xa0e14186f1011a 0x1b8c26d87c70851) (w 0x1b7c4f4843103ce 0x197427d86ed053a 0xa0c2178091011a 0x1b8c2188980850b)))) (q (q (q (w 0xa1427384f10dda 0x1bcc1418091011a 0x246048808d0cba 0x202141c4e712c1) (w 0xf2447e4285807e 0xa2e2cc80f88513 0x201a17cc20d04cd 0xfa62ad82d30652)) (q (w 0x78a30ec75103b5 0x6c15d463d89e2 0x197616082c90622 0x1632356c4e90845) (w 0x4aa360c23b0482 0x3d236dc12f02fe 0x3d620d841f02ee 0x106e05780a70be5))) (q (q (w 0x51a371c2531295 0x14ac293816703e2 0x1bc61b583dc8ddb 0x24fa36ec6dd0399) (w 0x14723d7c4eb068e 0xe6c3c34807842e 0x1ac45d80d88f0f 0x16942d0857f0b2a)) (q (w 0x72c0a8852081b3 0xbf40e34595842e 0x8c41d787cc902f 0x23f611b87cc9177) (w 0xd9249fc2a106b1 0x27c133494b80ea 0x23f24b7c21312c3 0x16e42f148fd877e))))))) (q (q (q (q (q (q (w 0x178e3c283548b73 0x20623a7c2430e9d 0x9fa4c0c49109d2 0xebc29a4989816a) (w 0x1244406498d8a02 0x93c3e4480d8aba 0x261624b8984933f 0x195405d80bf039d)) (q (w 0x2fe0fe87ba8177 0xfc232ac49910dd 0xb9c1c947bb8616 0x269e18d87769343) (w 0x12cc25d830d03bd 0x2cc19e83ee935b 0x273603a89ae9383 0x26024d4c5551351))) (q (q (w 0x156c44c49818aa2 0x21a621888689133 0x10824e8c43110cd 0x13a4450442189c6) (w 0x25de27989769143 0xfa24f0c43111b9 0x23ac3b343e985b6 0x244627489108ecf)) (q (w 0x10aa252c5550949 0x412213c427099a 0xb5c48841058072 0x10d421b87168857) (w 0x278e06887949223 0xa5a4f2c431121d 0x73a14bc5c10b6a 0x154c3f945b581ae)))) (q (q (q (w 0x27b607681da93d3 0x18722e1c5c30bb9 0x13b426f49ef81da 0x40409549f18a16) (w 0x1cc2f249f3806a 0x27de21b868c93eb 0x27e61da83b10e0d 0x19044fdc3af0ca1)) (q (w 0x90c3e649f993f2 0x4b24fec069077e 0xdac1aa49ff807e 0x17cc05586109403) (w 0x28405285f09407 0x119424f4a039406 0x11d224fc4e9085a 0x130c20083fd02a2))) (q (q (w 0x1eee3dd83ea940b 0xd8247ac02111e9 0x14d2503c0170036 0x1632504c507076e) (w 0x282e05d83b70776 0xb9e1f082e707b9 0x212407c0bb101d 0x2ec42040858176)) (q (w 0x1b8605d86e09083 0x15d2077c0bb01dd 0x2ec00045758176 0x160e05d85828003) (w 0x15fa2bcc0bb0af1 0x2ec2d2457f8176 0x169e05d85a68b4b 0x15f22d0c0bb0b41))))) (q (q (q (q (w 0x2ec2ce457d8176 0x4ce05d81328b3b 0x240a2c6c0bb0b19 0x2ec10f49038176) (w 0x177e05d85de843f 0x1b72360c0bb0d81 0x2ec06c46dd8176 0x3661b983ce8177)) (q (w 0x28360c7831b0975 0x16342e581990641 0x40409645a38b46 0x35442045cb806a) (w 0x1acc21886b4941f 0x16b62d685d29423 0x29c1334a139342 0xf4250bc237142b))) (q (q (w 0x11243f14a1986e6 0x1bec068867c9437 0x287e01f812e943b 0x58425a831700a9) (w 0x15d42c3416188fa 0x16942c780888b0f 0x187a044c57f0af2 0xb422c7c70f000a)) (q (w 0x2b449045838b06 0x288e1b587f89443 0x256a512c0d1039d 0xbcc16146558caa) (w 0x289e26b852692b7 0x1cc47a8a070ef1 0x28a603a81e491eb 0x233a515c4dd099e)))) (q (q (q (w 0x17441c848cf80ea 0x73435343918b3e 0x28b628e84c10a02 0x4fe09a813f0449) (w 0x78444280fb0ff9 0x275627889d48ffb 0x1a1a517c1030859 0x28ce21b8a31836a)) (q (w 0x118c23283390961 0x118c2348528946b 0x118c21d89c2946f 0x27e40f44a3988ce) (w 0xd34114824f0e6a 0x28f63aa864a9477 0x28ee1148a3b0d72 0x6fc0ec805f1395))) (q (q (w 0x93c1e888c4947f 0x1ae2520c2df05b6 0x28ec4838a41147e 0xb5c16d858f0452) (w 0x9bc51b873105be 0x10fc51a426f84ea 0x1c6a137c27504de 0x202213aca331472)) (q (w 0x152c325480989e2 0x119c23289de8a97 0x9be13786a093bf 0x75a519c07503cd) (w 0x1ae251fc1bf01da 0x28c41148a3f112a 0x1a84137872504e6 0x1c42d9426f8b66)))))) (q (q (q (q (q (w 0x119c23189c284e7 0x290622384fc9463 0x16ca521c4491461 0x291e0408a4580e6) (w 0x1a82521ca430e35 0x292e08c8a4981a2 0x13b435c80ed031e 0x9bc34384330a8a)) (q (w 0x1574521846908ca 0x233c3a286b8949b 0x192c1e88731076a 0xb6c13c8277146e) (w 0x9e639a83d505be 0x9e452380370b65 0xb6c16f8907149a 0x292408e427985ae))) (q (q (w 0x2d45234a498866 0x9e43878a490052 0xb7c4838687031e 0xa652182d705b6) (w 0x9e60f1896b03c9 0x192c1df8751039d 0x46407281e100be 0x1cd4219826f031e)) (q (w 0x290c0688029149a 0x78216bc6a10d0e 0x2d444a811104e6 0x50416b836b0e1e) (w 0xa6014841104de 0xa601489330e59 0x344014892d0d71 0x290c219818f0d42)))) (q (q (q (w 0x1512014c1b50d0e 0x140428c426f89d2 0xa421f872485af 0x229e27788a6925b) (w 0x15de0f582a10aed 0x1022499c4f1085a 0x27f4325496b81ba 0x13a435c87351487)) (q (w 0x23bc380842509e2 0xa4392846508ce 0x344204871a91df 0x23bc07281190192) (w 0x6d43438463031e 0x1084396827508ce 0x119423380290e4a 0x18c1aa4275925a))) (q (q (w 0x9d613a86a080c7 0x23be159866b051d 0x277a496c0290e4a 0x277e0148725087e) (w 0x1cb41b588750e1d 0x1c9401b89df09c6 0x10fc21348758052 0x21d643a85b293bf)) (q (w 0x1d4523c0210219 0x10b421183650246 0x21d438084ef0686 0x1c94233814108ca) (w 0xa613a892d0052 0x192a010c0211085 0x1cc439a827590ee 0x1c3c51a85650ab6))))) (q (q (q (q (w 0x210e01486cf06d6 0x108c42182af0e01 0x21d62338465087e 0x13bc380843f1085) (w 0x1082421c72d10ea 0x119c2328843087a 0x119c2328420887b 0x210e03a80808843)) (q (w 0x1cc415782750e01 0x156c39a86cf0aca 0x1194231833d0962 0x50409d80290376) (w 0x1ae4521870090eb 0x119c21184f109de 0x12c42ad8735087a 0x6ec2328463067a))) (q (q (w 0x21d40a0813b0052 0x21d6053864a887b 0x1fc4325492d84d6 0x1c3c0c787350fe3) (w 0x10f601486cf087a 0x28e438d84371495 0x109407284210e5a 0x10f4232846709d2)) (q (w 0x1cc2210c687031e 0x9b40fe8213146e 0x10f601486cf031e 0x149a210c43f0841) (w 0x202251ac46308d2 0x75a404c46708ca 0x1fa43504a37902a 0x290e105862a9473)))) (q (q (q (w 0xa4367818f04ca 0x1cd4274854c9493 0x119423482290462 0x292c52486a09497) (w 0x2022524c0290d9e 0x108452486b9088a 0x11942788a2e9013 0x11944ef4a2f88ce)) (q (w 0x1ab43b4873493bf 0x1ae44ef80e50246 0x1b3c2338465145e 0x20241d284210052) (w 0x8bc325442191de 0x202627686b90ed3 0x772477c3cf0a99 0x54c1ff435186a2))) (q (q (w 0x38c09549df829e 0x28be09d803f1462 0x28c62188a310e35 0x273a524c56b0e1d) (w 0xa4367818f1486 0x7040e180ee9497 0x293e3cb86b8949b 0x235607688d50fbd)) (q (w 0x233c1d281f90c95 0xb04019828c83f3 0x294415885b294a3 0x4ec0dd833d0cd6) (w 0xa4517870f0282 0x1c0441b864a94a3 0x1594398850114a2 0x1194387833d0962))))))))) (q (q (q (q (q (q (q (q (w 0x50409d81bb08c6 0x294601486cf145e 0xa4367818f0fe1 0x8a449647f194a2) (w 0x24b601486cf031e 0xb7c16d8075079d 0xcf42ad84b094a3 0x28e2529c46308ca)) (q (w 0x28e601486cf0ed2 0x782017c587005d 0x13b4496854d14a2 0x11a451c85878d72) (w 0x1cd4529870f08ca 0x4ec51781bb0fe2 0x161a496c0290282 0x1194234892d01da))) (q (q (w 0x1c3c34384210e4a 0x6ec3f8873514a6 0x50409d8029145e 0x20242a24587895a) (w 0x1fc623284690452 0x192c315809f0879 0x161c21ec0290d9e 0x1fbe07687ee8b0f)) (q (w 0x28da404c07503c1 0xd4451b492d81da 0xd46076823111aa 0xe7431589990e61) (w 0x1c3c05983f10702 0x1d408948d586d6 0x9b24ccc0810042 0x25dc3804a2f9486)))) (q (q (q (w 0xcec01984ad11aa 0xa4367813b0376 0x5040888025021e 0x1a82019c5870842) (w 0x5044cc809b145e 0x161c01486cf031e 0x9415d48d58842 0x1c041b5870f111a)) (q (w 0xcc090842105b6 0xcc09088d50b0e 0x48408840338b0e 0x944bb41218032) (w 0x26f246ac111021e 0xd0c2d98977804a 0xcc39a858709d6 0x1c3c2ad843c9333))) (q (q (w 0x1cd44cc870106d6 0x47c20440338066 0x161c23384630246 0x1c6c4f286a0823f) (w 0x4841618295053a 0x9409d81bb0676 0xa42c381410222 0x10f621087250d0e)) (q (w 0x39443482a11119 0x1c942c381410242 0x10f408f871b0842 0xa9c2d385e89333) (w 0x9ac0f689df02f6 0x116430480af04da 0x219c18283f5031e 0x1b3c4cc870f10d2))))) (q (q (q (q (w 0x1c6c0918a310052 0x1084392843d023e 0x10f40db858701ca 0x23241008268854f) (w 0xdb417785331082 0xff41f183e102a2 0xb1c14a831b0802 0x63c37380af058a)) (q (w 0xfd401981410242 0x182443482a10912 0xa43678867036e 0x161c07281231462) (w 0x1c94153811f0e36 0x1c3a014c43d0842 0x21a41508029111a 0x39421e811f0e36))) (q (q (w 0x1c940a085870242 0x1b9c46440298842 0xa427e872c8067 0x1ae45258734823f) (w 0x1cb427d879709c2 0x1a842c381230052 0x1cb425687968243 0x504090810f0052)) (q (w 0x114408f84210b0e 0x146a014c0290e5a 0x1194259411f8a02 0x15b4090c02908c6) (w 0x8062b081208247 0x1c041d7890b149d 0x1cc409186cf10fa 0x292449c87350402)))) (q (q (q (w 0xe0c42041218242 0x80606881ca8247 0x482134c0c903a1 0x89c13d412188a2) (w 0xa9e01481450276 0x1032210c0310101 0xed4325443d8192 0xecc244853488b3)) (q (w 0x12262be85d88767 0x12b606681950239 0x28d2299c339096d 0xf3c4924587873a) (w 0x1cd427682df05b6 0x119c231840c8dcf 0x2f42ce859690cf 0x8d411685a4817b))) (q (q (w 0x21a605482668b2f 0x249639885650b0d 0x152a13ac2750d9d 0x2494387454b8452) (w 0x1c0213ac275124b 0x1b3c280827503f2 0x1f6c35c41f9924a 0x249410681f904eb)) (q (w 0x161a0fcc6a10d9e 0x842d949258ad2 0x15c4153402183c2 0xa9e49287310a96) (w 0x1d4040895d0b65 0xa9e05a82a70e02 0x17c0ec82430c95 0x1f6c10c862a8a97)))))) (q (q (q (q (q (w 0x249439882a70d72 0x7e638786a103f2 0x28f2153c5530b0d 0xcf425b45878452) (w 0x99c2ad87f0924b 0x1cc4106862b013e 0x1a84367864b054e 0xa9e0fc87350e1e)) (q (w 0xa423184650a65 0x1cd438782a70abe 0x2bc30441f983f2 0x1cb418d833b0eee) (w 0x12dc153c1f90242 0x182615384b48a67 0x177a387c25f03a1 0x1c3c521826d032a))) (q (q (w 0x278417688e9046a 0x112438d89e501a2 0xa9c25a843f0e4a 0x118c2328029075e) (w 0x1c3e090872d03f2 0x1d0c0e582090065 0x1c3c3a388150f7a 0x3444f289e105da)) (q (w 0x10fc22487250e36 0x118c23282a7096a 0x484396836b0052 0x1cd428a81f9075e) (w 0x14ca019c6870d42 0x118c23280330ae6 0x1cd41d783d50052 0xce12d812103f2)))) (q (q (q (w 0x1822153c4bd0839 0xa4231846508aa 0xcc0fc83af096b 0x9cc01040338e6a) (w 0x12dc2b387308043 0xf74315831b071a 0x1194010809b07c2 0xebc0fc802908c6)) (q (w 0xdac325848f0d72 0x1cd4090872d03f2 0x8601986cf0d42 0xc6c19d8a0307c1) (w 0x118c2328567096e 0x28ec39881f90052 0x1cd41b583af0042 0x1a84090872d03f2))) (q (q (w 0x23ba010c0330d9e 0x119423484ed0452 0xf541a682db05be 0x1cc2014c1f90042) (w 0x29c133820d0aa2 0xd3437386a10c96 0x7e41ea80210a62 0x1b9c2ae80290d9e)) (q (w 0x14c40fc834d07aa 0x24fc24f40298042 0x19ac09d80e503aa 0x7e41b58467028a) (w 0x1ea2019c1210e5a 0x5161d880690ea2 0x7e41b586cf0c96 0xa435c81210e5a))))) (q (q (q (q (w 0x3b4019872483ab 0x1a430e875103b2 0x1cb40fc836b0762 0x1ae4343864b0242) (w 0xce25a80210052 0xb6c23283cf0a91 0x15740fc83d505be 0xd3401986cf0b0e)) (q (w 0x1a8401486b90042 0x161c2ae85488067 0x1a8401983a503aa 0x119401080290d72) (w 0x8a440f81e48043 0x8438084f300ea 0x21d413340298d42 0xa436781f90067))) (q (q (w 0x1fa408b81ca8243 0x1da4019411784ca 0x7e436781210d72 0x25dc15781108067) (w 0x13cc51581e106ca 0x84380814100ea 0x1c941ae842c8243 0x1cd407684eb0a9a)) (q (w 0x17c523854b03b6 0x119c0a0846508d2 0x9d20eac6b90d0e 0x1c92014c6a10052) (w 0x1fa451f80e5114e 0x84380846708ca 0xd7640a81cc84e7 0x1ae4090824f0e6a)))) (q (q (q (w 0x1a1c014803304e6 0x4042d941218d42 0xf44419427383c2 0xb7c16d8273049e) (w 0x9d427981f907aa 0x48435080210e02 0x1d4c35c40338066 0x1c04019805f00ea)) (q (w 0xa635080290042 0xa43678a430d41 0x78412783d08053 0xf5416f82db119e) (w 0xa74433403383f2 0x1e5406e80d10e36 0x1ae434386a10276 0x5043c188d50066))) (q (q (w 0x8438083430052 0x76411481d48067 0x6fc03a86b900be 0x1c0401980750d72) (w 0xf42019c6a10042 0xac447a836509d6 0xa142d980b1009e 0xf5416f82db0282)) (q (w 0x84380834303f2 0x1c0452280290066 0x116439a40298042 0x1c040fc83430eb2) (w 0x291401483a50042 0x165a010c0210e02 0x3b43e84029841e 0x48620c87fa8067))))))) (q (q (q (q (q (q (w 0x34409dc20b03a1 0x87409985ae8283 0x3de2bf80f68267 0x75610480d503a1) (w 0x16820fcc4490975 0x93c0f2420f8516 0x13fc47c81e4843b 0x8240e842738996)) (q (w 0x142411e42758196 0x7440a98474847b 0x2152145c0d10cd2 0xb6e01086b30cca) (w 0x3440df80cb0b25 0x14240f6853885bf 0x876276821c88b3 0x84127865b04a5))) (q (q (w 0x11dc224840e88c7 0xb6e16d86c888cb 0x1a9c34d83e50d49 0x7f4134887a88cf) (w 0x1b1a234c4770f36 0x22fa23ac5650ace 0x78a24fc4ed049e 0x74225ac0c50186)) (q (w 0x9ba299c0cb042a 0x93c2a3454b8922 0x159434c454d89da 0x120e24180dc8ae7) (w 0x51a125c0210495 0x8417b41478042 0x161e01085fe85ef 0x94a0c0c0210301)))) (q (q (q (w 0x8443742538042 0x16be01088848b27 0x120d6c0210359 0x8441d40058042) (w 0x17fe010890c8b67 0x248a252c0210949 0x8443546098042 0x192e01088548c57)) (q (w 0x1bb21bec02106f9 0x84371466b8042 0x1a86010891a8d0f 0x195235cc0211019) (w 0x843fe46558042 0x1b3e05a86228043 0x17ba371c8590bd9 0x115448b46e7800a))) (q (q (w 0x1432f46ed807e 0xa040d4824a8e03 0x11e4204470f84fa 0x103a38dc44b01b6) (w 0x36e22580db08f2 0x31400180c30dc5 0x13b42318878881f 0x88c12587c88dc7)) (q (w 0x215a392c5550e1e 0x5e60bc8593036a 0x148207ac8db01e9 0x13040e5472d841a) (w 0x1cd600285d68e63 0x1d0e0ff82090b49 0x14723acc2130c29 0xfc44647698e62))))) (q (q (q (q (w 0x1e9e03887a68f93 0x1fc60d081ab028d 0xf3a3fec0b50c35 0x20363fa88190626) (w 0xb12010c2530041 0x14003483388aa 0x215640284629077 0x215e19c84550971)) (q (w 0x216610480d50395 0x110424881ab0965 0x21ae00285cc90cf 0x2042437c249028d) (w 0x21d622289d509b6 0x215a43cc1030c79 0x215e0da84550cba 0x492437c24d10dd))) (q (q (w 0x38a07ec0fd006a 0x496092812d0896 0x21d243dc8870c69 0x95433547c78f8e) (w 0x1b6e22a86da910b 0x1022446c49b096d 0x1e92453c4770896 0x1e9601f87c908aa)) (q (w 0x179245fc453136d 0x9408948cf806a 0x114c2b084fc91ab 0x127427489e891df) (w 0xf0c1e486ea91eb 0xb2418482ba921b 0x121c213491b858a 0x24fe266840a9247)))) (q (q (q (w 0x11ca4ccc17f0225 0x261415d44898912 0x1f2417b86ec936f 0xcc425d49bd8672) (w 0x304061812693ab 0xa94151858293d3 0x248e15089228b07 0x4ce0f6814f0265)) (q (w 0x6d423e886f04f5 0x229e06088a683db 0x1a5216fc0cf05bd 0x3441ff469588d6) (w 0x1fd2518c3f5145f 0x28d628585450626 0x9e251cc1fd03a1 0x1b820f1c1e30af6))) (q (q (w 0x2fc334457b8a66 0x11f412540bf83a2 0x28ee24984b88dc3 0x102e20384830815) (w 0x12444c086e10965 0xdc37744838c56 0xa6c4c386a0947b 0x1024203850d0c12)) (q (w 0x19fc21b87088d43 0x10dc4dd86649487 0x10bc06080c70ca6 0x27fe08189fe9377) (w 0x216c48c84d30d41 0x27dc39046a188ee 0x1ee601f87b893ef 0x1e52522c6a10c89)))))) (q (q (q (q (q (w 0x10fc2414a498192 0x1a8622486a09497 0x24643044a4f8e12 0x7cc0f8863c9233) (w 0x11f443347f18fe2 0xa6e14d848090cf 0x51a240c3251475 0x24142978a3b88fa)) (q (w 0x294629584d30a1e 0x294e23e81590965 0x12ca4c5c4931315 0xc94380417f82fe) (w 0x237621988dc94ab 0x248a0bfc18702fd 0x8b44204a5781ca 0x259252cc5390a6a))) (q (q (w 0x16f42cb49658872 0x149c269896a94b7 0x297e0e0858c94bb 0x72a530c3810cd5) (w 0x154c1444a638196 0x243e219890e8513 0x2412453c0c7114d 0x10fc4c5490589e2)) (q (w 0x177e0a685de9317 0x267a017c091005d 0x1574241499f8aba 0xa1e14385828907) (w 0x5820f6c56703d9 0x135c13941618362 0x160e2198a3084e7 0x582407c8cd101d)))) (q (q (q (w 0x204c3b24161865a 0x14bc2878a3a9027 0x126c25c4a318a56 0x11343904a3b864a) (w 0x197632e84b0889b 0x1df21a7c34f083d 0xdc163477d8892 0x16e62dc848c94cb)) (q (w 0x2132533c3490585 0x16cc32f484d8792 0x1a04218868294d3 0x10d43854a6b9222) (w 0x10d43954a6d8cfe 0x294c2944a6f8d1a 0x2604248825308fa 0x14ea529c50b0aa2))) (q (q (w 0xebc3fc8a3714ae 0x133426d81e494af 0x25940af896a94e3 0x219c1294a7387ee) (w 0x2282433c5511302 0x1caa433c867018e 0x1a72450c7210862 0x1c2a53ac69b0862)) (q (w 0x8a429d47918f22 0x109c26d848703d6 0xd54150805f0852 0x29de1d784f10ff2) (w 0x199a53cc6f30f8d 0x217253dc6650862 0x30c06386710922 0x29f621787b890bb))))) (q (q (q (q (w 0x1b7205fc0d1017d 0x7560ea81d101ae 0x16f440b836f06a5 0x3407c436f8b76) (w 0xfdc21d877e801b 0xe641d0886a81f3 0x142c44087568877 0x1b762a886508b77)) (q (w 0xbf447984bf1445 0x19da40bc3e10eff 0x154438a48818ace 0x58c07148f38aca) (w 0xe843754127824e 0x22d43754a7f8732 0x12ea540c4d50a1a 0x20ea541c1b503da))) (q (q (w 0x15da542c3990742 0x8a4243842709a2 0x29dc25f87470a6a 0x1e4a268c4f1075e) (w 0xa3c4084577873a 0x15942bb4a778526 0xcfc28383708aef 0x13544a74371876e)) (q (w 0x1342543c47b116a 0x18f2268c1030882 0x121c114842d09b6 0xd642f187470542) (w 0x9b231ec4f106aa 0x2a2610481d10292 0x2a2e0df87a90c99 0x295a546c2430c99)))) (q (q (q (w 0x1f4a52bc3af0e8e 0x4e03581db0026 0x135c27f89131265 0x23e627f88f909a6) (w 0x18f2489c4d512e5 0xa32499c10900be 0xa7e14f82e1000a 0x6fc06880cb0175)) (q (w 0x1c0205dc1d3011a 0xd52547c3990742 0xd040314a91867e 0x39449187f880c7) (w 0xebc3ef87470a76 0x21441a943418462 0x17c47e86428ff3 0x1d1c3fc853a90a3))) (q (q (w 0x23f64ca80068ff3 0x1f6c491c20b0c45 0x18543c586349527 0x184427f8836952b) (w 0x2a5e0fe820b0a56 0x40c52887f113fd 0x13c42b2839d0882 0x2a6641c82008fe3)) (q (w 0x11ac23b8a2f0e11 0x2a6e06881d0945f 0x259254ec67f0e12 0x248c54e847704d2) (w 0x9a642886630f8e 0x190a3e3c5a71201 0x61413d4851910e 0x23e413984410952)))))))) (q (q (q (q (q (q (q (w 0x13c42958a510a5e 0x12a60da89fe830b 0x21bc2c348f98882 0x2406139852908fa) (w 0x1f342f182450f8d 0x163c17d890100be 0x8540c283990742 0x198c386841103fa)) (q (w 0x161a0c2c3bf047a 0x9c411185931266 0x1d441008a4e848b 0x614122890100be) (w 0x1dac1df88f90cfe 0x11d4363864b0d9e 0x190a0c2c66304d2 0x614122c6b1091e))) (q (q (w 0x9a60df8200830b 0x1296276824f0949 0x9fc14081830b25 0x164c13889588307) (w 0x149413b888c8bc7 0x1040aa46cf8b26 0xa1e2da82868f8f 0x23e61cc83450695)) (q (w 0x2f2480c30b096d 0x6fc4f64933847e 0x25961cc876292b3 0x152418a80fd0099) (w 0x72c24c818d0192 0x8a413d81fd0b26 0x6fc30e875501ca 0x1c9405881b500d2)))) (q (q (q (w 0x231c370827a8397 0x1a04493858c8dc3 0xa8c20b833f0d0a 0xd5407680f107b6) (w 0x29ac235861d06b2 0x1d8c42d88c70702 0x142c0fe82150406 0x72c3ed81d3011a)) (q (w 0x249e1d880a100d2 0x1b844f6c1fd0fb5 0x278c32249ff836a 0x18d43ed81fd10b6) (w 0x249e285892713fe 0x7f442d8a250e2d 0xec40e586830fb6 0x6fc28589270c8e))) (q (q (w 0x72c4f78614924f 0x189c30883b100d2 0x6d44d241cb924e 0x194a493c0c30182) (w 0xec4034892713de 0x72e0e586670c66 0xff4200838b12d9 0xa7418d86c907b6)) (q (w 0xb1416380a1052a 0xcfc01f84550c36 0xd5415082a3082e 0x23428a861d06b2) (w 0xe2e03483b103a6 0x10c436489ed10b5 0xe2c4f78676882f 0xe2e1d88069082e))))) (q (q (q (q (w 0x18ea20bc325096d 0x142c0e586cb0716 0x203432a89648397 0x14944b483da8717) (w 0xa5447143db8702 0xd2c359896588d6 0xf6e1ed83e50eae 0x1f0621787c11421)) (q (w 0xe6429289dd079d 0x1fc36d49698a92 0x12644b483e501c6 0x1b8413882230b26) (w 0xf6a36dc1b50e4a 0x182424c8655099e 0x88c11085930496 0x25b606889e087b7))) (q (q (w 0x216c46386b308d6 0x1b6c33a843507b6 0x18e430c83b10142 0xf541a6840f094a) (w 0x93c1c543db8a16 0xf6c35a866709da 0xe2e0e583d5069a 0x23e42dd86f30041)) (q (w 0x56448040218732 0x19ac23187f30a4a 0x142c45b880d092e 0x19da1edc4ed0cb6) (w 0x843b3829513ca 0x14c428a839911f2 0xf6c3c440218cb6 0x2034231825508fa)))) (q (q (q (w 0x24dc1ea834d0042 0xe2c35484ed0d96 0x10fc42e40218396 0x260411487548397) (w 0x14c40e58a4b0c76 0xfc3ea438b8042 0x11dc21c8a7287b7 0x21bc03c87b0881f)) (q (w 0x164c4f686bf02f2 0x2a0a231c6710446 0x22f4252c455064a 0x7b429783990742) (w 0x1e7c11487550d7e 0x118c292c6510ce2 0x199e03489ee88c7 0x15ea379c7510399))) (q (q (w 0x18c40b586f300ce 0x1ccc33881fd0b26 0x1944231868d0dea 0x292a231c34d13f2) (w 0xd620e5c5310396 0x29d44b246f380d2 0xf9423387570696 0x126432a8969099e)) (q (w 0x1a7430481470496 0x145411182210cae 0x1b6c33947518396 0xd341ea86370cce) (w 0x199e0e5869d0cae 0x199c36dc3b10c6d 0x22de276868e8ccf 0x203412786590495)))))) (q (q (q (q (q (w 0xe6423e8667116e 0xd343a88763118e 0x4e412c466787aa 0x92c32a4259826a) (w 0x7244f846558446 0x8940f984de8ea3 0xd141f285bb1252 0x142c4c0880d0732)) (q (w 0x11f40ac84b68ec7 0x1aa4105861882b3 0xe643b1852a916f 0x5623b1c50b101a) (w 0x7f4294480d8616 0x1c244b6870a9203 0x259634c87110cfe 0x105a4b4c0b50aed))) (q (q (w 0xe7405f44178936 0x26963fb86b092db 0x279633181fd0c96 0x198c4f283250d9d) (w 0x192c12246cf81a2 0x123c35842458cc6 0x27be278898a93cb 0x78c25b82290a79)) (q (w 0x13fc287898b0c12 0x14a426584d309ae 0xfcc4f7870a8a7b 0x3442358a2f11ba) (w 0x290c33183250a7a 0x9143b589e5077e 0x1a6433f87090e22 0x253c14a8694848b)))) (q (q (q (w 0xefe1ce850d11f2 0x14f64dd896d0cc9 0x88c23b844914b9 0xe8420b858e8d2b) (w 0x164c30486950732 0x293c23b86630442 0x12da20bc3fb0cc6 0x37420643138626)) (q (w 0x164c304888c8d2b 0x94c3b142218442 0x2236331876b89da 0x3441a685bb134a) (w 0x20343f9498b8d32 0x203624b84ed0d0e 0x1a344d2c3c30ed9 0x269439049e5873a))) (q (q (w 0xefe1ce89e5077e 0x29ac4d2c3c3131d 0xefe29183bf13ee 0x148e14682910bf9) (w 0xe7444c45fd800a 0x27dc4b6868c9133 0x17f444c89e58e42 0x27921dfc47b077e)) (q (w 0x194a2fec39d0eae 0xefe2fe83bf0a7a 0x180a29ec1970f8d 0x63c0cd84b7065a) (w 0x17f622a8a3a865b 0x3f2301c5931461 0x4d40da861f01c6 0x17f23e3c6630c06))))) (q (q (q (q (w 0xe841cc858f036a 0xb1c25084b88bfb 0x115401f83250902 0x198c2fe85930dc2) (w 0x6d41d083990b1e 0x223440688fe8943 0xe842c745fd8cc6 0x16cc14746e18732)) (q (w 0xd140fa89d2911b 0x1e3c2dd8701044a 0x7d61ce86a7126e 0x223436a867b0ca1) (w 0x1db43e486ed0532 0xaea3c7c1f5073a 0x223435f87f113e6 0x1bb43e5829901c6))) (q (q (w 0xce422a876d0f92 0x1e3e1ce834d0f1e 0x1f2407187a5051d 0x1db418787c88f4b) (w 0xd144b947f1873a 0xcbe19783e6911b 0x142c29581fd1315 0xd5e1ab852a9133)) (q (w 0xa424c5c1df096d 0xf2447a49d385c2 0x26f605a89bc91eb 0x231a4f2c23b0b49) (w 0x3441ff846b1472 0x28e43c449f187ea 0x27de06889e108d6 0x18d4100820b0c21)))) (q (q (q (w 0x27fe0df87a90c8a 0x1e2423e8687116d 0x2c4325468783fa 0x9ac014826c945f) (w 0xa61d485bd1206 0x292c481c0210ccd 0x19dc329868d1463 0x28ee4fe86349473)) (q (w 0x9ec44d85e30b99 0x180c12681a50c96 0xe0433b86750ca6 0x28e451d83af07ba) (w 0x294604d864a949f 0x194c51d8675149e 0x2a6251cca390cee 0x14ac3ab81fd08d6))) (q (q (w 0x1aa251dc50b01a2 0x72c4c0849110aa 0xf6418d8021087e 0x215621b8a3b0702) (w 0x10dc1ee8381017d 0x19c435f8a511477 0x1ad242ac8550daa 0x27dc4c7863b093e)) (q (w 0xe941d889f90a16 0x21561a689e310aa 0x27de35386670d21 0x2fa42aca3910aa) (w 0x28431c4a4f886e 0x26c3258a518c32 0x16c09b804694bb 0xc6c0dc803d14ba))))))) (q (q (q (q (q (q (w 0xe041d083d91406 0xebc51d809b149e 0x29ce050861a949f 0x278c5278a838c76) (w 0x18da527c3af1476 0x2a6651c8a4f13fa 0x163423580cd0a79 0xc740fe85270752)) (q (w 0x17e413d82730c2e 0x28bc0b581a5049a 0x1a3c44e823d0c06 0xb9c46686370cae) (w 0x26441ee838107c2 0x195c52e4527875e 0x2a6451c8a4f0a4e 0x28e452786908a4f))) (q (q (w 0x1c82293c8550a4e 0x14f636486651462 0x55242ac9fd0c89 0x65c02085d908e2) (w 0xea42c6859f0196 0x189411e831d03fa 0x28bc322860504f6 0x1b7c33287190a2a)) (q (w 0x93435983e105ce 0x5ac0d288550d66 0x19941ee83810c06 0x215416d4041875e) (w 0x1b2434080410136 0x1a43e640418a7a 0x10434d41558486 0x27c438540418a4e)))) (q (q (q (w 0x19fc3318a4b0d32 0x9120cbca430e12 0x2594192846b0442 0x13d405f81850dc2) (w 0x1c24521867f0cc6 0x10436381970e2a 0x2762020c0410d32 0x298437841858452)) (q (w 0x1d8c05383b104aa 0x194c12d834d0c6a 0x1a3433a84ed0a16 0xb6e1d8861084ab) (w 0x11c651d80a70c21 0x27fc12a814105b6 0x51431b42558082 0x195c3b5868e85b7))) (q (q (w 0x149e12d834d0b76 0x18dc29ec0a71335 0xb6c35385270702 0x71a12ac04104aa) (w 0x10640bb83050b72 0x14ec40a81d71446 0x22ec118806b0e8e 0x50423841c7875e)) (q (w 0x18420ebc3af152a 0xa45098507106e 0x1ddc1ee82e70efe 0x23a446689910a2a) (w 0xb6e0eb8673075e 0xb6c182c0ad0c2d 0x75e020825503ae 0x1d8c0a284ed0d65))))) (q (q (q (q (w 0x95612d834d0c8a 0x75c10582670452 0xb6e0eb86250082 0x1a6a238c0a70c89) (w 0x1040eb847105b6 0x9b40cd85c885b7 0x1912293c20b0752 0x149c5098507106e)) (q (w 0x1bc43bb82e70efe 0x1a0436f87190a2a 0x1c8434d83af08e2 0x1040eb82db08e3) (w 0x27fc2fe86b083af 0xd3434c88990dc2 0x120621f848085b7 0x19fc31181410d31))) (q (q (w 0x75c02085278e12 0x75e04f86428083 0x1b3c12245b98c46 0x13d434c80bf0dc2) (w 0x1c543848a430cfe 0x2fe020836b032e 0x1b1c38482db0cfd 0x1a641058850832f)) (q (w 0x1b1c0cb87150c46 0x16e4020836b017e 0x1041b580bf0d8e 0x88c14e86948083) (w 0x2fe4a8879b09a6 0x2fc3b3419788ee 0x2fe23b83fb0a2a 0xdac285898f0041)))) (q (q (q (w 0x18dc1a689f9074a 0x2fc1c083dd0762 0x103c01040bf86d6 0x9161b584770f12) (w 0x18c416dc0a10ca1 0x27dc05f82450b73 0xa7423440bf86d6 0x9140cb8690848b)) (q (w 0x26c4308592832f 0x184c050863288d3 0x17d2234c4690bfb 0x246400186130156) (w 0x14d424384b70372 0x11dc234885b09fe 0x28431d4469875e 0xc6c2348a828beb))) (q (q (w 0x65c1c083dd07b2 0x10405f83af06d6 0x65e1f286a6817f 0x9b40c789a7096d) (w 0x11dc29a8487060a 0x1e6c0fe895109fe 0x65e1228197075e 0xf8c0c7831b03f1)) (q (w 0x7f41b5846984da 0x14f423b8611015a 0x184e1b581970702 0x18c4056820b08d1) (w 0xe0423b86130f12 0x1842234c36b032e 0xebc3788613815a 0xe041b5853d08d2)))))) (q (q (q (q (q (w 0x8a44ee4469832e 0x125c1368267031e 0x7f423b86a70e02 0x65c23483a10732) (w 0x18ce05386128a7b 0x18cc29e87890d4d 0x1bc2234c46908ee 0xe042348633075e)) (q (w 0x2fe02080bf032e 0x65e05f84170081 0x1020d3c1a7028d 0x91605f8699048a) (w 0x63c196830d03f1 0x1a640eb86231112 0x188c363867f08ee 0x65c02082450dc2))) (q (q (w 0xf402d4041817e 0x65e2fa83dc817f 0x17cc05888950c7d 0x2c413f41d78c72) (w 0x186443781a303f3 0x164c11180a11406 0x165c3bf882e8347 0x66c13383e105ce)) (q (w 0xebc1b5826d032a 0xf544408040848b 0x1042a8868c861b 0x6642e4432d87aa) (w 0x82c13682670b2e 0x1ddc3bf85bd0ce6 0xcb41d783a905ce 0x2b41b586850cf2)))) (q (q (q (w 0x20dc31a432d861a 0x1dfc5098507082f 0x145417386f10eee 0x1a341b586850cf2) (w 0xf540208551104a 0x29c31a4469869a 0xc36196830d08d2 0xc3421b828b0d21)) (q (w 0xf843bf85bd0bba 0xb9c47386cd0752 0x1b2428a88eb075e 0xdac1ea80410ace) (w 0xf5402085670bea 0x11a62d68392865b 0x1042b3832d0c35 0x24c0e8432d87aa))) (q (q (w 0x165e1b588168a7b 0xa22d6c1410d4d 0xb9c46688e90b2e 0x16b2014c36b015a) (w 0xa41ea80410aa2 0xa6186832d0122 0x1bc41ec80af0b91 0xdac196851508d2)) (q (w 0x18c22d6c0290122 0x166c00645dd8aa2 0x33425685e90232 0x363c6880f091a) (w 0x46402e80d301ed 0x341fa84190992 0x44130825f1536 0x8d43c6835506a6))))) (q (q (q (q (w 0x974090836e801b 0x8d421b82450e86 0x18dc1b587770de2 0x1ef45048837001a) (w 0x442ee88e90a0e 0x16b419f835306aa 0x10dc19683d50082 0xa4048836b061a)) (q (w 0x34e4668732801b 0x3de17380a70db9 0x33425e83f5101d 0x239417583fd019b) (w 0x334202411985de 0xf6417482e507fa 0xcb400680f70232 0x1544069830d086e))) (q (q (w 0x361b583d50082 0x174c2ed828b0c2d 0x10dc28a83d90726 0xa416782cb061a) (w 0x288a066c36b001a 0x33417e83010f0a 0x1042a8800d0c62 0x27e2006c02907aa)) (q (w 0xf54020834d0aa2 0x1544238400d801a 0xcb41ea804106d6 0x1f941a5400d801a) (w 0x33614e80298892 0xebc1ee8381001a 0xf54020851511d6 0x5ec24640f786d6)))) (q (q (q (w 0x46625f87470a6a 0x1a4430d853d032d 0x159c14e84650192 0x10428a88eb075e) (w 0xdac07b800d07aa 0x4862b3804081ef 0x1bc207ac0f506b1 0xa20cbc3a7070a)) (q (w 0xa614e86f10702 0x9161ea85510081 0x1194064813b0d4d 0xa41d78245053a) (w 0x1772122c0f7001a 0x1041228029075e 0x12014c00d07aa 0x17c445a803702c2))) (q (q (w 0x101c26c829301ba 0xa74224846511f2 0x2bc056800d08ee 0x180a006c0f70052) (w 0xc6c1c084b9092a 0xa62b383e107ba 0x159c12d836b0041 0xdac2318524815f)) (q (w 0x2be0068567015e 0x159c1b586670d4d 0x18c416d802881ef 0x2bc22081cb10ba) (w 0x6d41b580f702c3 0x12e207bc00d0ace 0x180c22a83db030e 0x4ba122c1b50ace)))))))))) (q (q (q (q (w 0x18dc01f84551492 0xdac0da80f702aa 0x1c942dc40f7801a 0x1f6a12ec5fd0136) (w 0x97e1ec80938126 0x159c0da836b02c1 0x3ec1ed4161801a 0xe04493824484c3)) (q (w 0xdac1f083dd0636 0x7f4114835c848b 0x91404d828104fe 0x340da856702c2) (w 0xe04130860282c3 0x195c5178a0307ba 0xdac2b381610d1e 0x18e20b0c0f7001a))) (q (q (w 0x5e604d81a302f2 0x26c0bc81b31405 0xdac1c586d482f3 0x14ac28586308347) (w 0x68c3ed81fd0416 0x6ce1b583dd0702 0xd4c26183fd0d35 0xb2416382950542)) (q (w 0x1d5c235803f08aa 0x340d986a7048b 0xe041f0831b02c2 0x15d20d9c36b07ba) (w 0x10042ec86a701ae 0xd4c03584c3140a 0xb1c14a82a106b2 0x1c8401f84550592)))) (q (q (w 0xb9c18d81b30aa2 0x244006851507c2 0x18ea035c36b00c6 0x5840d181450c26) (w 0x19420d9c36b00d6 0x14542a888eb028a 0x6cc18286908517 0x5841b5806b0516)) (q (w 0x5540e3863a80d7 0x1ae0b0836b00d6 0x26043b184ed0d69 0xf541a6850b11e2) (w 0x18e427687628367 0x84348428b8ca2 0x1b5447586a910ce 0x86006836b0a2a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(2,119860593524871),(3,1097756),(6,1139503072822435927),(9,36573585135079029607907335),(15,13825794191),(16,626455692966868416761214533686),(20,42041541457712646982746897322758307872),(23,81073589989720068),(25,3800421128089568092191),(32,9445872499601592754263),(49,423386749323370515),(53,626466573114700946493496025143),(66,2150128559605231334346751075393563),(68,79327204186965461012833467434564999974414723166814212),(70,1491011),(71,571992890495377430),(72,67),(73,418865005472260125),(76,184724061036560),(87,626467180234040992808401821749),(93,17614035657403322253988199937570127876),(94,262474118076930293647676858374),(95,936845490254913676),(102,15369732264),(105,17046528094),(108,1008928926910300366),(109,125907236135081),(110,11544101029),(111,125355601207437),(112,15302197413),(113,15302230181),(119,2150190453584585897409895756611588),(121,463901001544548359),(122,48851238470739708346692145481494478888),(123,76471679078826634721812535),(124,16980435173),(126,792729753027379335),(127,633902377658542324192136994978),(130,127008895213703),(133,74357461157846294518218887),(134,819750800968704134),(135,1035927981531660455),(136,1035923583082487942),(137,1035927981531652230),(139,19647332235249081842548777),(140,13503588675189469765710),(143,69827377856572),(144,9335061413727711469655),(145,21104030009139818081447655068085469228),(146,792728103759954056),(147,8744801651408015532198),(153,307041168638461097597651427356),(157,35737684967453),(159,12886450351),(160,454899300049428509),(162,3579064714899979952159),(163,102266259734690),(170,4685896381471549480991),(172,9445872507300859060397),(176,9334921762552079433815),(184,563000535318634528),(186,30239925592079),(188,633901771793409735899516157985),(191,1153051262549614759),(192,105015844151461),(193,77380587377129060528570528),(194,860240859504279581),(203,4464548965035184226333),(209,42540427790154092518991933798430990389),(211,837766849014022289),(214,77378373745326065200660625),(217,348491518001401012153305505630021382225952),(227,38387859321727862213976119),(229,1153061709319823553),(234,262473816140708872359621541894),(235,106106496204816),(239,1144045712428351662),(240,104465886920854),(241,5192905994554511962466671706652840),(244,69827377741886),(246,76473302716614328085455010),(250,77380587521260742956269620),(251,122060220784775),(252,1153027620231053457),(253,9224227824150620070042),(256,454896551270432809),(259,68725651234845),(263,262474118076966323544475885574),(269,4612235513113438691357),(270,1148524020133937302),(271,307041168527758110209454997532),(272,633901773380005391369460228258),(286,69825297080351),(290,2854842515467639420193389306093333561727442996),(293,1148524020670759074),(297,1148522920622260386),(298,348491518001420828868587269104724030971969),(300,139650796011693),(302,9334921788942304682017),(303,240188780625111992299233222685),(304,106115154436265),(308,454896551404675113),(311,9445881521099197178046),(313,1130504121851306078),(314,35737685041193),(316,74357424264358147099312296),(321,16711983287),(322,11342708886),(323,17614360282430403414693036235013111826),(324,1148557009711014095),(325,5192923323902448000627967273648158),(326,13221773446),(327,13355991174),(328,14161297542),(329,1859718),(331,32039854985043497856811012),(333,1139538264443338957),(335,125908712800453),(339,554003234286264358),(347,436884901674221599),(349,1035945575865442438),(358,1157525168114368566),(360,15053020595190753755202),(362,13758644358),(363,69827377856604),(364,13892862086),(366,14698168454),(367,21103644531929143198848045331077283846),(368,119860593524899),(371,436900846807654432),(379,9445746390018014355616),(380,562985691710398496),(385,31435871780665638412476448),(386,53330676449313),(393,9445795937860856701104),(407,1153045214564942029),(416,4706090994732311221522141970620466),(423,31435871780661240298520599),(424,38387232159450402621153321),(427,9445872513898733019186),(429,562985691106394148),(432,122060220711062),(435,123709488226454),(439,4516045199375589387113358942798791589291900934),(440,572007736318550042),(443,1810587),(445,135254359851143),(446,125909182636167),(456,262472305979671133941301526556),(468,4685909893919765954589),(469,3579082731499056005151),(473,572024229798355023),(476,122407650373614628820762655),(478,1044935729736769672),(479,5192923325111779635089324549021749),(493,12953395366),(498,140204712960220),(500,9408974512256620175567),(508,136904097587335),(513,1108007568822427798),(517,9335097462319832662184),(519,1139537714687221928),(523,6198678032995133693992),(525,79171347292193),(528,87970997739655),(531,1071984270166769830),(533,1148544912331382946),(541,1139532215585407016),(542,1062975421309026341),(545,139104932921559),(550,1144051210187161700),(555,16712122537),(556,69825297096763),(559,58830852235332),(562,139103590449316),(563,990861195576377396),(564,307041169708493860410606764060),(569,1639370194458083372),(570,141304223498304),(576,140752992198832),(577,9408979015856448610466),(578,1135037413527748780),(580,32947139744644019507281964),(583,572004985123282975),(591,1148557008100139191),(592,77380587516765389733568608),(594,633901772310026670653863960738),(596,1044962120096473257),(597,8560320698773868445861),(602,135252682399907),(616,69822218352253975059431511),(636,16980582646),(642,68725651284027),(655,14429905059),(657,139103321735302),(659,1026943871617859649),(665,29140078370845),(676,1153061708313116862),(677,1153061709118496958),(678,9445881521098123124919),(683,35737685082141),(697,141304223498292),(699,16980385952),(700,1787965337157812228),(701,262463237818372264576912957446),(702,1751958533056086060),(703,1823994134176776196),(704,3318039),(705,486445391383273513),(706,9224480046622017282231),(707,1040435979809554582),(710,262470492037476332793191841836),(711,1008926177124515936),(712,3318043),(713,1139516821281816738),(714,563000534513369133),(715,38387859321731160748974112),(716,3252519),(718,1769972931565568044),(719,14352044320389790793794),(720,1783483730447679532),(721,17614096561584327188230061121174118446),(722,1819512527466643500),(723,1842030525603495980),(727,9408663734191759048854),(729,1148541615004549255),(730,55528894382085),(731,3285317),(733,1153061709319733421),(734,14942340130748496445506),(735,3285329),(736,14610298737421724516418),(737,2990417),(738,3318109),(739,1097835),(740,32039854998555396720312336),(741,1044935730676441223),(742,11275386920),(743,15301918820),(746,12885999680),(747,16912531580),(751,4575283464424686755886),(752,274854729019115366590001463342),(753,626455997522892332621903347847),(754,17046749310),(757,14362394710),(758,12214911030),(759,15436136550),(767,9408947485158948569250),(769,9445872497404247654562),(772,106115355779234),(777,53330676293662),(782,3468384250457051414550),(783,15033483360),(789,1148544911525945506),(793,6510092321),(798,571983612630984097595338186774),(799,1097758),(805,1139516820879065248),(810,9408979023550479835298),(814,77379960363500629839708356),(815,1097780),(820,486445941139087401),(821,77380587633858430155210914),(829,391848905400557599),(835,5192928284428202778055268920377397),(848,9445872502352050094242),(853,1044961022799544488),(854,9408911461862038323398),(860,631425590922509368908993396908),(864,2576128490155799620174094440783916),(865,15503990919),(876,138542827675701),(877,53332690001972),(881,77380661294713593186762816),(882,15369633928),(883,1035947774888738918),(884,15369773192),(885,1117012568181407864),(886,15101100201),(887,16644096120),(888,4464548966684787662880),(889,3468384250458058186783),(891,136351724003448),(896,119860593524788),(903,77380661164111952570761376),(909,125909249401001),(918,563009333223759925),(920,67623992074276),(922,1135026966690889852),(926,292766964819165215),(927,292766964819157021),(928,8265105215405815439414),(929,14905446628856040955950),(930,572025878461472799),(932,1148536116574019782),(933,572025878662799391),(934,1153061708313116883),(935,572008833413799958),(936,9408979012556504391863),(937,34088551882774),(938,391847256133115935),(940,756673461237555240),(941,69827377725500),(942,1148557009912430812),(943,1153060609405583580),(944,495453140528439366),(945,633902378470275643323270561982),(946,2097401),(948,563000534983155748),(950,140752589668572),(951,140204712886460),(952,292766963879641105),(953,2040039),(954,9408852909568585900192),(955,4464548966684452061216),(956,7932847631706153353351),(957,17181909161),(958,139103590695108),(960,1062975421309026473),(961,127008023134358),(963,15101214925),(965,571992890360979485),(967,42540427879315699397949155245019873367),(968,8486529217774857560160),(969,140752589652128),(970,3691421732),(971,16712007863),(972,16711606441),(974,17181909175),(975,1153027620231151785),(976,14430036130),(977,1148522370866495638),(978,1026944421642707106),(979,104465886945415),(980,391848905400533023),(981,127557107761288),(982,77380661366797577248817318),(983,140202431144134),(984,855784546259771542),(985,88517129011252),(986,963858837386477632),(987,1044941227764777096),(988,15570641059),(989,1153045214430617760),(990,69825498669118),(991,116010759012502),(992,5192923328134278620045834900545590),(993,139648111198262),(994,140754200363223),(995,633901773084929550930970746976),(996,15101116585),(997,9445872504002324045993),(999,1153045214095073440),(1000,391848905400434719),(1001,4464548966684451979286),(1002,106114214838408),(1003,563017029805056029),(1004,563017030140600349),(1005,4026982453),(1006,10738647185),(1007,571992890495352870),(1008,292766964819296287),(1009,127558718603428),(1011,15570935944),(1012,34088551882790),(1013,562979093835186205),(1014,68725651243059),(1015,38387195238940657437827113),(1016,1153060607928950953),(1017,9445881522749001547998),(1018,9445881522749001416894),(1019,32989040255012),(1020,4990044759106894469245882782638142),(1021,3837377660034230853670),(1022,123705863176220),(1023,571992890495377446),(1024,76473634834578745536864390),(1025,77380034150470326601253037),(1026,1153052362061512877),(1027,563017029805056045),(1028,118210252169382),(1029,562985691106377760),(1030,77380661434338376915804322),(1031,38387896237737305700835372),(1032,8560329705973257527465),(1033,16711139452),(1036,9445881522749001547966),(1037,30240126844950),(1038,68725651243061),(1039,12012978229),(1040,572025878662783005),(1041,1157563659410440256),(1042,9371909852130196578344),(1043,8523260544995784310824),(1044,141303955308596),(1045,2072825),(1046,292764215905927199),(1048,3579082729849721446429),(1049,108864805871752),(1050,864759852227338293),(1052,486445941139071012),(1053,119860593524764),(1054,1153052362061488304),(1055,139650863194285),(1056,314470321470415540720478142508),(1057,118209782218888),(1058,572025877991710751),(1059,1153045214430601376),(1060,1153060607928934560),(1061,1153060609605869629),(1062,1153061707440578720),(1063,74357424264358147099336872),(1065,17181909223),(1067,633894821650741259777816928425),(1068,454899300049502253),(1069,1153060609606852796),(1070,127558852305022),(1071,1013430327111630998),(1073,9445881521099733713007),(1074,1108016912255041711),(1076,292768064666312721),(1077,981897982156013608),(1078,127008694124680),(1079,869299743725289634),(1080,16912982191),(1081,69827377872958),(1082,1040440377856041110),(1083,572025877991792671),(1084,1040435979809603753),(1085,6198678001657240158240),(1086,16712007895),(1087,2040033),(1088,1157564203729944616),(1089,15302271141),(1090,633902378470293655521213210786),(1091,571992890830749727),(1092,292763116058705949),(1093,114362498228360),(1094,15369732315),(1095,4685765757837211066397),(1096,9445881513402145570985),(1097,8389140541),(1098,12282232967),(1099,1153045214564942031),(1101,100616589467688),(1103,292764215905869853),(1104,9371981942711529709673),(1105,743151119899574340),(1106,1130538760830238870),(1107,139103590228131),(1108,1148557008100319422),(1109,77078171589914098054824056),(1110,3837386691973973729321),(1111,572017632325591071),(1112,936862535100989575),(1113,140202162667727),(1114,16980263117),(1115,864791188107345973),(1116,69822679752751),(1118,1144034165945630846),(1119,16711950505),(1120,16912310332),(1121,8389484636),(1122,15503966423),(1123,1148557009039663292),(1124,37480722203628425615786028),(1125,37480722203630075017445425),(1126,8523702366),(1127,139649319247998),(1128,1148557009711120606),(1129,58830852235300),(1130,1035937327917416615),(1131,122604070346814),(1132,127008492937366),(1133,468430992672219143),(1134,486445391383175204),(1135,178126320082948),(1136,9445881511203122577584),(1137,486445941273698372),(1140,69825297129531),(1142,1153061707843354814),(1143,16980582569),(1145,141304223744096),(1146,1148557008704381135),(1147,562985691508899871),(1148,16980336836),(1149,13221798022),(1150,73671641587765),(1151,1153061709319471277),(1152,1153060609606910013),(1153,348491518001425771257208219946604875669568),(1154,1044962122311065775),(1155,981902380337037398),(1156,118211594346631),(1157,572025878461554743),(1158,9408956494009484279928),(1159,463926291520200745),(1160,1035953266741813289),(1161,16846201052),(1162,1044962121573073032),(1163,127558449922184),(1165,8560325195776425787526),(1166,1108013067185807526),(1167,140204444549335),(1168,4612122919274195189789),(1169,1008859097451700277),(1170,9445804952208077619345),(1171,12953395363),(1172,15436906723),(1173,2039991),(1174,4685936917165052977193),(1175,1076417492459233318),(1176,69827377872990),(1177,17614339905927684190041041413173665798),(1178,9445881521099733713071),(1179,140754603188429),(1180,17114800360),(1181,468430992672694351),(1182,292766964148076561),(1183,1112516666678870180),(1184,563017030878896181),(1185,16712007873),(1186,2040001),(1187,122607224676495),(1188,1035950524204638342),(1189,1108003719927611575),(1190,122604070322238),(1191,1139548160517742812),(1192,1153060609606852828),(1193,1134999471584419880),(1194,1108007568553951415),(1195,4686035998007867203613),(1196,463901001746030614),(1197,995408230879887496),(1198,118209782030471),(1199,14161297545),(1200,292768064666329117),(1201,3579064714900986667039),(1203,135254360244374),(1204,16980385985),(1205,8707908163813707710632),(1206,77380587521204661755748393),(1207,562985691710218269),(1208,14765711556),(1209,15369732306),(1210,1153060608667295932),(1211,1108003719927357575),(1212,4612122917624928198688),(1213,140752589668512),(1214,1121520017173348560),(1215,68723168157725),(1216,140204712976574),(1217,15369732311),(1218,1153061707910340784),(1219,1153051262549876912),(1220,1153045212618539184),(1221,633902075611559374769184178350),(1222,572025879535558743),(1223,1153061709118496990),(1225,68723839262773),(1226,35737819324445),(1227,1153061707440578750),(1228,1035927981732978822),(1229,3579082729849721454623),(1230,1040449725517054102),(1231,1148524020133863584),(1232,12839492372788973019164),(1233,1148557009039925468),(1234,9445881521098727366875),(1235,7711284011698127298592),(1236,1148557008569901229),(1237,15369691343),(1238,77380624464302782478155950),(1239,1108003719927685270),(1240,292768064196575261),(1241,2089209),(1242,292768063391268881),(1243,633902377695440329134866563206),(1244,1108007568553951367),(1245,1139503075641204841),(1246,140752589430953),(1247,16980304077),(1248,140752589668497),(1249,129757943210210),(1250,4685936901221664596009),(1251,4686035998007800373303),(1252,16510541959),(1253,15503909014),(1254,1108003719927685303),(1255,571992890830938160),(1256,544996034964398118),(1257,981900731069595782),(1258,1153051262549860528),(1259,1153061706366836926),(1260,436884902144081949),(1261,2398315442904628437009),(1263,468429893160902701),(1264,544994935452770340),(1265,55529028624425),(1266,122106193731488467680346156),(1267,1148524020133838998),(1268,127555161366691),(1269,127557309071529),(1270,12684025909),(1271,127008761307319),(1273,1044935730206638215),(1274,139652406370430),(1276,139652338819167),(1277,1143967638042107934),(1278,572005537026596895),(1279,8412471950182072115253),(1280,4464548966684452077590),(1281,9664471073),(1283,122060220211335),(1284,69826371084375),(1285,2576128491667288936085707345477676),(1286,1153051262548844593),(1287,21103746035597721608254844369900052517),(1288,8486529194685113376822),(1290,436884902144081951),(1291,572010483352567839),(1292,1144037465621504206),(1293,15369781412),(1294,8412679160296561352741),(1295,127555161366692),(1296,4612122919274195460125),(1297,4686017983609291030598),(1298,55528894382121),(1299,1153060608667254963),(1300,1108003718585311410),(1301,118211661512887),(1302,139646366089276),(1305,1108003718115508390),(1306,9445881522749001294014),(1307,572008833883758630),(1310,16644120696),(1311,463904850171043881),(1312,17181909221),(1314,633901773232363874337931690014),(1315,819750800968704151),(1316,11073413173),(1317,9445881522747994546338),(1318,2150190453584401461496005454520324),(1320,100062068129825),(1321,9408979015856448528546),(1322,119860794851380),(1323,574473998380409084658464571447),(1324,2576168108166656024956687278940204),(1325,2576128490155799620174094575067180),(1327,2150158270771006118239079124811820),(1329,270245118056177705),(1330,127557309087879),(1331,121509995135112),(1332,1148541615004549172),(1333,1035953269896061033),(1334,8486511172590022500448),(1335,9371981909726180876393),(1336,124807321936022),(1337,864744459064320031),(1338,1035953266741813300),(1339,8560329682331811201158),(1340,1040439828100227234),(1341,1035953269560516713),(1342,11342733417),(1343,1139547059999326328),(1344,1139548711078707320),(1346,139103053660188),(1347,139103322210509),(1348,35737685041184),(1349,9150125540348340396085),(1350,1116962534629826615),(1351,139103053660212),(1352,423388398658183190),(1353,1008859097451651125),(1355,633901772789344723461648916533),(1357,55529364168745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2533216,get4 s2533216 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2533216 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32401f8455025d 0x154412a42cb93c2 0x1c8a12ac3d50e42 0x752167c7331302) (w 0x168c17e835900ce 0x177c12a82cb059e 0x24400685150456 0x63c0cb82e707c2)) (q (w 0x99c114888902de 0x58403580210416 0x1544145406786d6 0x8a403381978ca2) (w 0xf541a6820b04ce 0x19e0b0806b0042 0x234c22f80d711bd 0x35e1fa83030b3e))) (q (q (w 0x9542a885bb04a5 0x75633286b30e42 0x17442e985b701ad 0xfc44540d79342) (w 0x35c19f83530542 0xf74048800d0a2a 0xdac1f0831b05ce 0x1afc2a881b281af)) (q (w 0x3540a688388367 0x1d0c2be826d10b2 0x8a4119822b059e 0x18c212ac5c50ba2) (w 0x95413381fd0ede 0x35c1f085151342 0xdac1ee838103aa 0x1ac0b0802100ce)))) (q (q (q (w 0xa8443a862684ab 0xcfc1aa835300be 0x75406b81b304aa 0x5840358021001a) (w 0x19c1b583dd0702 0x8431980670c22 0x912033c16100d6 0xc6c1c086a70aa2)) (q (w 0x19c18283e107ba 0x5841b5800d0042 0xcfc507402180d6 0xfd41a987610802) (w 0xb2436582a1052a 0xfc22a84d1058e 0xb9c04886c90d52 0x11a2033c3e10636))) (q (q (w 0x19c3c582370f7a 0x165c4668091047a 0x19e1b582e707ba 0x2224133816f0b45) (w 0x26206bc3a90416 0x16742df8743127a 0x2662c4858b0b02 0x2a242648415101d)) (q (w 0x4404c806d00ba 0x28241aa8353046a 0x11a419f85070f7a 0x19c31d88e901ae) (w 0xf842cb88cd0122 0x461b582e707ba 0x1a7415083f501e9 0xfc22a84d1058e))))) (q (q (q (q (w 0x166408a869b0d1e 0x233404883a90b82 0xf8418d82e70b2e 0x58403585150022) (w 0x185c010836b001a 0x58400685150022 0x1752008c02100d6 0x18cc010c6a9112a)) (q (w 0x58403580110136 0x176053861a8023 0x27aa033c56702f1 0xc6c035c44b053a) (w 0x1b61b5800d07c2 0x97c34840998022 0x3403580f70636 0x264056801106d6))) (q (q (w 0x55412e805c81af 0x23e4193883a80bb 0x17c414e806b0666 0x1b402e861081eb) (w 0x441b5800d01ae 0x2ac0eb802080bb 0x3d2010c09b0142 0x18cc0108611014a)) (q (w 0x34008805d0132 0x1c050863e8023 0x8604d8a51112a 0x7f41f18a0d04d9) (w 0xf942a8885b0702 0x18ea02ec4770a16 0x17204cc639093e 0x2bc0d140d78896)))) (q (q (q (w 0x3d62858551131e 0x3de00883af074a 0x18da0b0c4d90535 0x3de00883b101ee) (w 0xe04285855106ad 0x5e60df836b07c6 0x18441fe88cb1111 0x191c16483f5052a)) (q (w 0x14542a8898f08aa 0xe9c1d683a50122 0x441d8803f0a16 0x19140bc831b001a) (w 0x35c00883b101ee 0x35e1b580f7001a 0x4406b83b10c25 0x1b6c00840d781ee))) (q (q (w 0x441a689f901ae 0x184411489b081af 0xebc1ea834d032e 0xec406b809904b6) (w 0x8431b8011074a 0x27e406b80110762 0x240a008c34d0022 0x154404cc53106d6)) (q (w 0x2bc35340d78822 0xdac0aa40af8822 0xb140c388d481ef 0x1f0414e803f0faa) (w 0x159c208842f1422 0x5fc3ea4179836a 0x291423b8593007e 0x340bc80f70c8a)))))) (q (q (q (q (q (w 0x159c0088431085e 0x34008842f0f72 0x1207bc0d7015e 0xc9419885d511f2) (w 0x3dc364806b053a 0x3de0088431001a 0x1b52057c0d7015d 0x2bc34886a901ea)) (q (w 0x2be07b83a5075e 0x2662aa81cb0131 0x1ad432381550e55 0x6d44f489f90052) (w 0x44217836b069a 0xa60578099001a 0x35e29885510345 0xb1c08c82a11445))) (q (q (w 0xc6c1b7803f0bce 0x4c1f083dd05ce 0x35c36a83af0b2e 0x1b3434886a9037e) (w 0x341b580af0052 0xa60468011085e 0xf943b789ed1421 0x23620886f10702)) (q (w 0xec402e84310c89 0x44217836b011a 0x2954035405d8052 0x17453a84670732) (w 0x1044298800d0a2a 0x154449b80110862 0x1ad40a2864680bb 0x12e2046c02906d6)))) (q (q (q (w 0xe94135818f134e 0x12444c0898f0452 0x442178551011a 0x101a046c50b0052) (w 0x232057c2f505e2 0x71c508405d80ba 0x236208836b1142 0x1afc07ac9950c61)) (q (w 0xa4046806d075e 0x71c353406d8022 0xa41b5806d0d1e 0x71c395406d80ba) (w 0x1942046c36b0d6a 0x10bc0df81450682 0x17b207bc36b0022 0xf8418d82c70566))) (q (q (w 0x3dc35f83af007e 0x44217800d011a 0xa41b5806d00ba 0x1a741188a56811b) (w 0xdac046868f0d4e 0x1740148011085e 0x60c1ed402980da 0x1b2202ec1b50ace)) (q (w 0x172036c6cb0862 0x55431d405d8f72 0x1a4406b86d5075e 0x10bc006836b00ba) (w 0x176014809b0022 0x17432c80670d51 0xa43198029001a 0x140b088b48053))))) (q (q (q (q (w 0x23e416283090576 0x17614e803f00d6 0x7b425281df0965 0x159c04c80fb0b26) (w 0x1b401f87d5036a 0x34008842f14f6 0x341a6805d0052 0x1752033c011085e)) (q (w 0x19c08183db020a 0x101a046c00d0052 0x11dc1fb88a714f2 0x34033808d0133) (w 0x19e0148011085e 0xd3413382290ec5 0x2362a884ed04b6 0x1a1c29584971509))) (q (q (w 0x154404681fd0416 0x23612d81d30a16 0x172c4f981ab01c5 0xc6c164828d01af) (w 0x23445083af0eee 0x19c21783d514ea 0x44010803f14f6 0x86006802903a6)) (q (w 0x44217834d00b9 0x29da010c00d0042 0x442178a7d020a 0x26400680290042) (w 0x44217800d0042 0x25b4364400d8052 0x15dc4b487b30cee 0x278c34c401188ea)))) (q (q (q (w 0x8633f86b10e12 0x3423a80110081 0xa61218a368023 0x19cc30a889f0c69) (w 0x6fc3d4864480cf 0x18da046c56512da 0x19c046869d0066 0x1acc4b6868e8067)) (q (w 0xcc04cc5650cea 0x86535800d0042 0xa2019c35111e5 0x29ac008402981da) (w 0x11d2010c02101ef 0x19fc53686b10066 0xce006870b0082 0xcc1ce8913129d))) (q (q (w 0x2a6a010c02108ee 0x41600680339246 0x1194064813b0c45 0x1a640828709053a) (w 0x3402084750cfe 0x1a341df876e8083 0x17e44b68604820b 0x112432e41198aca)) (q (w 0x3dc09dc477053a 0xd3402085650672 0x15941ce810481ef 0x2a5c43d41058ce6) (w 0x1e4c33981050136 0x792082c39d0aca 0x14ac26584d700f2 0x9b413581fd0452))))))) (q (q (q (q (q (q (w 0xe7405981190336 0x1e4c082809b0aca 0x2a1a082c39d0aca 0x41407b4155873a) (w 0x159419c813b14d6 0x861a680210082 0x6e164801b0581 0x1b1c23a84a10f8d)) (q (w 0x3de0108041801a 0x115419c87cb0f49 0x3423a89690cb6 0x3de07b80210277) (w 0x1ac422a80d70c3d 0x3434c8a9301af 0x34549869882c3 0x82c4b040d781ae))) (q (q (w 0x840b080f682f3 0x15943f8878e81ef 0x1db44a487c882c3 0x1f2c00187a482ff) (w 0xe7422a833902fe 0x3dc010834d0aca 0x5fe467808081ef 0x841a6844f00b9)) (q (w 0x484363402181ee 0x7ea020c041001a 0x27c10f405d8492 0x39c135826513be) (w 0x1f4411784c5038a 0x149c02040e78f52 0x35c02040f7801a 0x7d2006c00d01ee)))) (q (q (q (w 0x154c298825b13fe 0x39c31b404191ea 0x34c046819b0d36 0x2cc1d280670232) (w 0x14542b285770eda 0x340088041073a 0x41404c40418042 0x460208011001a)) (q (w 0x106008813b0019 0x84298885d02c1 0x50c1124067801a 0x1f2c28687a50a56) (w 0xce43e4830f07a6 0x19c1ce85650eda 0x10412d844500cf 0x34010834d0022))) (q (q (w 0x1fc147886c8023 0x26ec2b287930d86 0x25a40334041873a 0x44020842f069a) (w 0x82006c021001a 0x1b42006c00d01f2 0x14e2008c5610ace 0x1e0a010c5090476)) (q (w 0xf1c1af404180ea 0x108c401814680cf 0x134c2888513120a 0x1574248862b04de) (w 0x344469408d849e 0x24242e340998e32 0x35e35b86ff0686 0xd7a073c9410d99))))) (q (q (q (q (w 0x39c34f40f78686 0x3e62b7876481cf 0x7aa041c08303dd 0x1ba438f410580ea) (w 0x130c1a941198e26 0x432090c93b05fe 0x4362128423004a 0x1db209dc00d0d89)) (q (w 0x2a44ed4161872e 0x31406384de8307 0x194439e86be830f 0xf040b041978daa) (w 0x11f4111852e8347 0x7161e1854c8367 0x2d42b483970f25 0x72e154835e838f))) (q (q (w 0x72a0eac3c5112d 0x13cc4a541cb878a 0x7b6170852283af 0x2254424839d0f76) (w 0x71e05a81c70ad2 0x7b2033c4eb00cd 0x1f3c0d18849000a 0x22920f6c569016a)) (q (w 0xad435641ef8996 0xc5402741f5893a 0x7ee10b8a62809f 0x135427f894d06c5) (w 0x2ac490421f8996 0x8d60c985c88157 0x285a11dc22f1429 0x83450b42458416)))) (q (q (q (w 0x9760e4860884ab 0x25cc26c843d03a1 0x147428d838108d6 0x31c214425f853a) (w 0x198427782af0186 0xf341e5870084d7 0xb044bb828c8517 0x1a5a14dc2af09de)) (q (w 0x111c35542b3801a 0x6fc10682008597 0xb6e1188536859f 0x17b427382570969) (w 0x50e0a1813d0006 0x15842e682cf0cdd 0x114400187650f72 0xc32f85d50286))) (q (q (w 0x214a0a1c66d1366 0x30c27184250946 0x31c06084470812 0x17344e2867084af) (w 0xa0c22b89390bda 0x19c2141c4470006 0x17bc14184e1023e 0x11dc337820d04ae)) (q (w 0x1994223840908d6 0x175406380c10286 0x50e001866d0cbe 0x195a0c3c343030d) (w 0x142c0c34257841a 0x8c408285ec8507 0x30c00180c50452 0x41621f826a818b)))))) (q (q (q (q (q (w 0x173c06884550ca5 0x7340e884c104be 0x19bc12b80030cbe 0x97e00185d5001a) (w 0x74406887b90ca5 0x95c3f1865f0b9e 0x19bc06380c104be 0x50c00185d5001a)) (q (w 0x63c3f0863e8287 0x194c01f84550252 0x95c06180c113c6 0x147c2f640c38006) (w 0x30e00185eb0186 0xc27987db0bd9 0xc15488008253 0x14c20d866284af))) (q (q (w 0xc2c03d807904ce 0x3141b28947078a 0x19c412b835f05c2 0x4a40c382830a1a) (w 0x26fc02380070416 0x4f409b80c30cde 0xc2f583430baa 0x1ec50d866480f7)) (q (w 0x50c32b80c70182 0x31c0608a1a80f7 0x1e10c80068187 0x278c062c9270ca5) (w 0x1ec00180c30b9e 0x4de1cd88468253 0x2a6a09ec94500f5 0x19bc2e68007800e)))) (q (q (q (w 0x19844938003001a 0x4f437785ed0a3e 0x199209ec07b0006 0x195c094813d0186) (w 0xf041ca83ea8253 0xe6c1ca82e0827b 0xe943a2863e8287 0x95e1e089b8830f)) (q (w 0x58212fc0b50ee9 0x1c42f541618aa6 0xa0e3f6820084d7 0xba167c9f907b9) (w 0x3bc20f811b054a 0x1bd4399868d14de 0x864516402f8e56 0x58c4d640ef871a))) (q (q (w 0x113208dc13502ae 0x270a0abc0e107f6 0x58c0ab84fb099a 0x1fda06ec0e101ba) (w 0x37439c4157841a 0x1e640ab86be81bb 0x55c477873a82af 0x114c4a141578192)) (q (w 0x37439c81570daa 0x242435f40dd8d4e 0x1a9c3ca85e502af 0x1e1a152c3430192) (w 0x8643b442eb8686 0x4dc09e88bc85e3 0x534136413d8f9e 0xa8c1a9415382a6))))) (q (q (q (q (w 0xe1c2d2858d0772 0x1474395814d05de 0x130426388790a36 0x53637a8733037a) (w 0x23dc0a6835b0d4d 0x8a406486bf0ca2 0x84c136826702de 0xa94383800d0e76)) (q (w 0x74c0cb414d81ba 0x3439d821304b6 0x3741528707032f 0x23ec376414d829a) (w 0x1afc13382290f4e 0x5341b58715032e 0x1c1c006873b0426 0x17920a6c0dd054a))) (q (q (w 0xc063748197806e 0x66c30780b3017d 0xc0406f826d031e 0x172205fc68d0672) (w 0x28841f183ad05d2 0x14740cd85030a42 0x1c541b5838d04da 0x1a3437a8733017e)) (q (w 0x534006873b0426 0x18c406e82a50e0e 0x18c404f8650817f 0x1f0c0bf40bf817e) (w 0x37c3ca86a681bf 0x2fc36a80c9016a 0x1a9c0778630817f 0x1cec05f871501bf)))) (q (q (q (w 0x3741528707001a 0x3406f873a817f 0x1c5406e82a50e0e 0x37418080e081bb) (w 0x22c445e40bf817e 0xce43c983950692 0x17942b88137006e 0x2a413640dd816a)) (q (w 0x60c34640df8426 0x8a4278810a81df 0x1f0c0c88265005e 0x13140e081c30d7e) (w 0x3bc2bd80cf037a 0x7440e687db0016 0x9d410685e50c62 0x1cec06e86d50d4e))) (q (q (w 0x1a3437a8733001a 0xdf40a08720805f 0x1a3435385e50c62 0x4f206ec02f0e0e) (w 0x37436a80b50ae2 0x2902017c02f0e0e 0xca44be40dd8ad6 0x1afc4c986a681df)) (q (w 0x13ec2b684e70daa 0x42e3b2881308a2 0x4f61a189090bc9 0x6dc4fa80b90509) (w 0x115401f812f036a 0xc9419888bc8283 0x5361a582c306e6 0x53414e8a250e41)))))))) (q (q (q (q (q (q (q (w 0x1a9c15881bf06c2 0x27d409e86bf0bca 0x50434681970686 0x42c39c836b0e0e) (w 0x243a085c3d5017e 0x1144221413d852a 0x28e05189b48283 0x27520a6c55b11c1)) (q (w 0x2d43c9417f88fe 0xbcc38041918736 0x185a0cbc3730616 0xe5438041b7871a) (w 0x62c02841bd8652 0x62e039865e80a3 0xfba0e1c82b0d49 0xacc3528931074a))) (q (q (w 0x9d62588487069a 0x11ac16b83810f25 0x1a9405a833904ea 0x21fc351834d0566) (w 0x75438042758ae2 0x97413d4285873a 0xc064d986a2854b 0xb02181c9450d45)) (q (w 0xabe46282af032e 0xe616280390cbd 0x195c19882dd0e01 0xa7401c82b11356) (w 0x1a7421a867300d6 0x10bc14e8983055e 0x1ae0c587828073 0xe61a1803914ea)))) (q (q (q (w 0x2552028c31700a1 0xbcc0de42af89e6 0xc160128832837b 0x2952186c55d131d) (w 0xac416e431585e6 0xd8218ac3150cae 0x1a5c18a83178316 0x1a6218ac19706d6)) (q (w 0xf8a0dec315037a 0xce42fc8699014a 0x6f431b831b0676 0x129c27b40a58702) (w 0x29435184e10a86 0x1d6a0cbc375032e 0x1a9c0dec3811126 0x1a4435181c3032e))) (q (q (w 0x3da0cbc0a50606 0x65c52a40f789ca 0x271c347419785e6 0x6f40e143158d4e) (w 0xc0c34881971052 0x18da052c0a50d46 0x228c0974197876a 0x6d434d869d07ea)) (q (w 0x24b433980810172 0xf0431b82430676 0xafc15e80390e02 0x1a8c34782950532) (w 0x1394279834b0d4e 0x1a741d2830b09d6 0x62c3c1836106ca 0xe61a180a51306))))) (q (q (q (q (w 0x3ca0c5c03f1116 0x164c35040f391b6 0x128c29541bd8ace 0x15cc0d142bf8a5a) (w 0x70c35182b30d32 0x1e841b0430b8a2a 0xcb601b82c2864f 0x70c35189bf0565)) (q (w 0x13ac468433f8a2a 0xacc158865e8683 0xd4628a81c30d46 0x15cc185833f0509) (w 0x70c35182b30d32 0x2a3c33542858a2a 0xd0445481890cae 0x1a9c2a8850b0566))) (q (q (w 0xc2e28a81c30d46 0x1a9c18589bf0515 0x14540e186a30566 0x24b40c586728517) (w 0x19ca185c69d0317 0x242422a868f0052 0x197c31b8a650d3a 0xd0c0cb803900d6)) (q (w 0x1a8c14583510566 0xa614285150386 0x1a8c1598351062d 0x273201cc5150386) (w 0x70c35182b309e6 0xc2a0cbc0290a2a 0x1a3c12183a506a2 0x18dc1e686a7032e)))) (q (q (q (w 0x1a8c15980290072 0x247201cc5150386 0xe4277843f0536 0x70c35182b30cae) (w 0xa601483250a2a 0xe624b83cd0681 0x1a8c15983430051 0x20c2014c5150386)) (q (w 0x2941f54197871a 0x13ac2ff40a587de 0xa2e15c899c850b 0x249214dc5670c05) (w 0x62a15cc1b90ae2 0xe9435386370486 0x1a741b2836109d6 0xac4347806b00e6))) (q (q (w 0x1ae32f83431212 0x3de07b83f9051d 0x91a0c5c39b0e01 0x5ec22c858d0422) (w 0x16c428085391262 0x157447642118b7a 0xc2e2a88936848f 0x151c33581890fe5)) (q (w 0xc5e2a881898a16 0x4820c5c3950315 0x8ac2be412185fa 0xdb42f042fd8466) (w 0x14e429b8173060e 0xbbc28a88c104ca 0x8343ad85011282 0xe541cd886a82e7)))))) (q (q (q (q (q (w 0x6060e4818084cb 0xa3c146843f0589 0x5bc174858c860f 0x141413682670a42) (w 0x4a4125417182e2 0x11dc22484088497 0x24c2060c0c70182 0x1baa063c1e902f6)) (q (w 0x9aa19fc3950736 0xf0c0b0426b80ea 0xd0612687b082c3 0x26f2197c39b065d) (w 0x154447f43518ae2 0x71628881c486a7 0x292a12bc34704ad 0x159c35043478aaa))) (q (q (w 0xd5e2a8880c86ab 0x882046c4ed0119 0xc2f142218ace 0x168c098823486b7) (w 0x84646682108263 0x25ea0b8c8c302e1 0xd762b88235816a 0x2692073c45b01cd)) (q (w 0x1e4a1afc55b0a22 0xd8e05a835d06e6 0xdb6125807b04a5 0xdc20a6c62b0299) (w 0x5443fb4087810e 0x17b20a8c217023e 0x75e147829103ae 0x187a148c90f0e41)))) (q (q (q (w 0x15944ba436f80e6 0x72438d814686eb 0x34345437d89b6 0x193c33d86d28717) (w 0xbde17b89168727 0x224407f84790495 0x238207fc1b50aba 0x8bc05143a98aba)) (q (w 0xee621888e28147 0xdc21dfc0370cbd 0x86c2368841010a 0x140416b8931018e) (w 0x81c17d83c90d4e 0xe040c583a50c6e 0x2d43c980a50c2e 0x1a7c2b8806b0d2e))) (q (q (w 0x1a7401486a50d26 0xebc0634029887e 0x81e0358696818f 0x29a4052421b86d6) (w 0x19ca052c55b026e 0xa6437683718ee2 0xacc38086a51126 0x1a8c1e383c30792)) (q (w 0x17e43d9809b10fe 0x1ba21fcc6990166 0x156c3b643bf877e 0x101605887dc8803) (w 0x69a13cc86504f1 0xc0418a41a78362 0x21fc34c84510f2e 0x1a5c27a83030d22))))) (q (q (q (q (w 0x18da0d8c1c300d6 0x10fc04641c390ee 0xacc0e186a48603 0x1ac34b81b10d46) (w 0xc0e5058a588387 0x1a9410d8a210c2d 0xec40d886a30566 0xc5631b806b0d2e)) (q (w 0x84c0b8c17107c5 0xc5434c4407871a 0xfa422a8370862b 0x26c2fc818b1126) (w 0x2944e083bf0802 0x2920c5c6a50ab6 0x70c35383d507f2 0x70c353818b062a))) (q (q (w 0x1a8c03582b3062a 0xba428c406b8362 0x185a0c5c38907b2 0x1a8c10d83dd0142) (w 0x1a940db83b10362 0x6c4351834d0566 0x6de51582ae8363 0x6c631b81b1040d)) (q (w 0x70e1a0837d03c9 0x1ac34880b50149 0x1a6a052c1b10d32 0x1a9c13a80290892) (w 0x1a640358691014a 0x101a014c2070362 0x11041d4406b815a 0x88429440a5836a)))) (q (q (q (w 0xfdc21c810c8363 0x213a086c4e90922 0x97a103c27f04ba 0x8861ca821b8786) (w 0x53619c843f0299 0x241a12ec33910ad 0x241a12fc397073e 0x22aa13ac3c30792)) (q (w 0x1cc14542b3879a 0x3c445c817c8517 0x5d612081750916 0x5f627583cb0805) (w 0x78a156c2ad0581 0xf1418c41e3854a 0x6bc0bf42a58552 0x97405a8206862b))) (q (q (w 0xb84002814d051a 0x13b412781c5132e 0xf4c1ae414d8ae2 0x5c0f041c5829a) (w 0x7f413e40198032 0x14040f482290a3a 0x19bc44a82d884bb 0xfbc1c083a504ba)) (q (w 0x71c01780b50f26 0x7141a883390ae2 0xbe2b88363029a 0x1dc12b83670009) (w 0x74c0eb407789e6 0xf043b6407780ee 0x72c1708143029b 0xbc27980770686))))))) (q (q (q (q (q (q (w 0x11fc4c5402f8ae2 0x924437824d0c12 0x644017407785a6 0x170c239402f8ae2) (w 0x1da0c8c2e90642 0x93c198817f087e 0x5a4058804480ef 0x1824437807701c2)) (q (w 0x9340de864b0492 0x1de2b3886f08fa 0x5fe1e883250625 0x1dc22a84a91359) (w 0x159c437860908fa 0x198203bc24d0492 0x1da0dec00d0a3e 0x1de12681bd0b26))) (q (q (w 0x1be20e2c00d0df9 0xddc14d41c7801a 0x78c30484cb00ba 0x159c03b879f04f6) (w 0x161c03e83bc80bb 0x159c325827b035e 0x17603b805d087e 0x7ac00e833b0099)) (q (w 0x120426d818d0972 0x13c448284950212 0x69413d401d887e 0x1dc2b3805d009b) (w 0x6942b3801c80bb 0x1bec50e88dc803b 0x1f60e2800d0cfa 0x42603a87a106c9)))) (q (q (q (w 0xdcc513418d89e6 0x6320bfc17f03ca 0x164c00e807d1456 0x6dc03a817e803b) (w 0x1f627981a50ace 0xf841b588f9120d 0xc6c1928331057a 0x5fe0e384b3096e)) (q (w 0x8020c6c00d0df5 0x1c1c33e85350982 0x5fc243818d001a 0x1f404d81c713f2) (w 0xbc00e846b0c96 0x6940fe80770ace 0x76014805d0b26 0x12cc26684db04f1))) (q (q (w 0x112423b840f12d6 0x88c03b8567003a 0x98402e8593034a 0x760de805d0b26) (w 0x68a02ec3890245 0x21fc38940778ac6 0x48e19c82f680fb 0x2a420bfc2550c81)) (q (w 0x6fc08b41a3874e 0x62208bc231041a 0x1d6434541898a9e 0x56c02341a58cee) (w 0x1eb2023c05900a6 0x144e940538542 0xe9c1c283dc80b3 0x6de0ff80bc82b7))))) (q (q (q (q (w 0x19ca0dec23105f1 0xf0443541cb9326 0x7ae21d852a83cb 0xf343a483110fe5) (w 0x19540f5420189d6 0x19f427583430402 0x194c2aa850b001a 0xcb20f5c9450d12)) (q (w 0xd2c2e682f30562 0xf2c43582990686 0x26e42e642018d1a 0x1a34100834309d6) (w 0x80634683431166 0x1a2c31a836b032d 0x19f44a2868903d6 0x7ae30a868d0402))) (q (q (w 0x992100c38d0c29 0x9261f783f10792 0x99443583c307d5 0x92609b82490652) (w 0x19fc346855f016a 0x211431a41eb83d6 0x19d40f5867d0716 0x9364a28689005e)) (q (w 0x55419788d70d15 0xbc33a81eb0486 0x15c431a89450d12 0x5540f2876c82ab) (w 0x556126857104ca 0xa940428049012d 0x121c245846d08de 0x1a0c345887305ae)))) (q (q (q (w 0x26ac462839d0d02 0x18d412186850cf2 0xbc33a81eb0672 0xf1417d89450d12) (w 0x17c0ea83810136 0x5543e7861506ce 0x1782024c24d0ae2 0xdac3e981a30826)) (q (w 0x25410083dc810b 0x1a2433e81e906d6 0x7ac2988825128a 0x31c0c580850c6a) (w 0x19e41c58501131a 0x14c441282fb0d0a 0x19fc0f5867d06d6 0x2164a286890092))) (q (q (w 0x21604281f70b99 0xc9416380370b99 0x216042830f085e 0x14ac04ac9ed0051) (w 0x13fc440801d0cea 0x96c0f485390d16 0x7ac4a286890a62 0x19d400e8952812f)) (q (w 0x1a241c080970486 0x19fc1da8531128a 0x1852063c1eb0092 0xed406383dd0142) (w 0x5560f580490cfe 0xff400482e5052d 0x28423583df07fe 0x12f444086150362)))))) (q (q (q (q (q (w 0x14e43de868b09fe 0x194c342867903d2 0xed419282fb04b6 0x7ac024867f010a) (w 0x1d42798966810b 0x31c04282430cea 0x19f415489ab0d02 0x12433f815506d6)) (q (w 0x18d40f589450d12 0x19d448485cc810b 0x19fc1da80970486 0x25e1a181eb0092) (w 0x2864157874b0ce9 0xd0c04b843b0d16 0x12433f80850a62 0xdac0aa408583d6))) (q (q (w 0x251434480850cfa 0x842024c0490cfe 0x18d2042c1e90d82 0x5c4ad40498092) (w 0x259c14c85cd0696 0xd0c45984eb10d6 0x12433b40178f5e 0x3ba063c1cb012f)) (q (w 0xe3440e4155878a 0x72e4d9868c8363 0x7320eac20d0eb5 0x9b40b78a8914be) (w 0xe0c1ee41e584ce 0x19dc12a81ca83d7 0x1a2c31a8029128a 0x7de23d83748397)))) (q (q (q (w 0x1e8a100c1fd034a 0x8a444d8029103e 0x185439f867504ce 0x96c10088870d1a) (w 0x846006872e8403 0x1cc20d9c5670365 0x54c13689410292 0x1cc4e541538412)) (q (w 0x15c45338792849b 0x169212bc0b50672 0x162c0378239047e 0x1be2000c0010afe) (w 0x3e4381406f805e 0xa3a037c6f900de 0x217c00240f98252 0xa3403982b106ce))) (q (q (w 0xbac1a181290696 0x98610c881c84bb 0xd241618a0705b1 0x9741e281290552) (w 0x86401442798672 0x19c45e85010a3a 0x50c39a883b051e 0xe541cd8279000a)) (q (w 0xd0c12e8381073a 0x14441e5854280cf 0x1940ed414389d6 0x293410740eb81d6) (w 0x1fec51287950382 0x10dc08e802d0056 0x12ac49f402b81a2 0x82c310402d899a))))) (q (q (q (q (w 0x7061068a9a823b 0x14744a082ef08e5 0x157402641db841a 0x83e4a286c4809b) (w 0x1aba08ec11d04d1 0x19f42b5811d0f3a 0xa438188bf0df6 0x1c0c06e8703041e)) (q (w 0x1c14415870281bb 0x9764d98702823b 0x474381817f041d 0x37437c825d0e0e) (w 0x26a450e40dd8052 0x19842ae870e823b 0x1c1408e81ce82ff 0x18840bf87db0432))) (q (q (w 0x2541258029037e 0x5dc0bd87e8823b 0x5fe4bf862082f7 0x4742ae89ed04f9) (w 0xc0208ec0290e0e 0x2874178420f8cc2 0x107212ec4550892 0x9e64f383f501ca)) (q (w 0x25cc13584870df6 0x36428883790a8a 0x83c37e824f079e 0x9f62ae898509da) (w 0x1b8c2888315120d 0x9744c2827d0a9a 0x1954382838d0052 0x1bc2ae866104ee)))) (q (q (q (w 0x188406e84ed005e 0x1e7c0f1425d8d8a 0x1bec13581c283c7 0x97421a84310cfa) (w 0x83c0f186fd01ba 0x1b142ae824f09da 0x267c10341c38cc2 0x93c276820f0386)) (q (w 0x70e362855d0cc2 0x47635785310239 0x9440868a1d0f29 0x13fc3ec410d8d5e) (w 0x4344c0826f0e0a 0x1ed401484910aba 0x436362811d0c42 0x1e5406580cf0001))) (q (q (w 0x28fc40d80eb00c2 0x1bf40768029037e 0x190436b86ff021a 0x287a065c6af0cfa) (w 0x20f4241848502c6 0x124407f88910882 0x3fe0da855d0cc2 0x206c086c0610001)) (q (w 0xffc07280d50fd2 0x1154259846b024e 0x10c41fa85b501e6 0x157436b86ff0df6) (w 0xa40df81b50c82 0x1b1407f86fd01ba 0x241c06c888c81e7 0x11e4125854913ae))))))))) (q (q (q (q (q (q (q (q (w 0x112c25984b9107a 0x6d405a855d01e6 0xc1448d40d98d8a 0x112c14e83db007e) (w 0x3941ed40f381fe 0x121c07986fb13a2 0x32c07f86fd01b2 0x3740e186af023a)) (q (w 0x86435e40cb8d8a 0x257c37240d98c32 0xc9402c40f38186 0x3fe1a280f305e6) (w 0x33208ec2190361 0xc2402c40cd81fe 0x113c3c082c505ea 0x257c1a284d9053a))) (q (q (w 0x33606680f30186 0x1be4310811d0e09 0x18b408e873681e7 0xa3a08ec71101ff) (w 0x49e16482c1006e 0xa4c162803f0595 0xa74061828f0dde 0x12bc09241b18892)) (q (w 0x13ea06dc0db0ef6 0x30c09380db005a 0x112401b82c5004a 0x141cc811d053a) (w 0x25cc17980290362 0x112409383250672 0xb6061829d019a 0x280c1f1836b01e5)))) (q (q (q (w 0x464130862281b7 0xb141cc82b101b6 0xe041fd8037000a 0xce44b982f30636) (w 0x112409383250676 0x334014802d0186 0xfc205402d853a 0xb7414982c50746)) (q (w 0xbcc19c802d051e 0x3344b98449024e 0x1ce2016c29d0186 0xab2061c62d1042) (w 0x6a066c005064a 0x16200dc0cd0662 0x157449a4059868a 0x36e1298544819b))) (q (q (w 0x3ce285853f1109 0x11a08cc02d14d5 0xb6405980310096 0xc619582d30ca6) (w 0x296a023c55b132d 0x1a343ad838f070e 0x99c0cc8229008e 0x19dc0d280a901be)) (q (w 0x185417d86790d0a 0x19f41c5800d0092 0xc601885f700ce 0x140402484170ced) (w 0x12e033867d0716 0xf0c31a820110d5 0x156c124809b0802 0x12433b804b0d1a))))) (q (q (q (q (w 0x672018c03104ca 0x5bc2d4858d063a 0xb9c0f588f705fa 0x258c0a9880b04ce) (w 0xdac10680a70097 0x1a1431a80970762 0xc433f838b0cf2 0xed411e40978052)) (q (w 0x1ac17f8a208153 0xe3428e850307c6 0x19fc122802880d7 0xc602486770062) (w 0x19f432987a1002d 0xc430a4017812e 0x5e31a80170d1a 0x1a22018c4e10311))) (q (q (w 0x19d2024c0171056 0x1e74024868b018e 0x19fc2b580170d12 0x5c34480490396) (w 0x1260a487f6802f 0x3e3f4800f0ea5 0x32a04bc4c10b29 0x1dcc37340c784b6)) (q (w 0x8e43aa40df8dd6 0x4961188172823b 0x49e120815113c9 0x5a0a4c3810fad) (w 0x13d406e4173917e 0x12c418887c88313 0x69622a83290aca 0x11ac1fe82950dd9)))) (q (q (q (w 0x69601686fb034a 0x204407287df0d5d 0xaac24984270e0e 0xfcc1fa81c511ea) (w 0x1bec22a81a5098a 0x1c0c4b486c5005a 0x11ec4d141898312 0x5860b0825f120e)) (q (w 0x10c40518189002d 0x27040e286af0c02 0xa241e488f509da 0x1bec2b2864102c2) (w 0x221a051c0dd005a 0xa20b0c6410136 0x1c1c320809f111e 0x1c1a051c6210146))) (q (q (w 0xdbc1bd40cb8196 0x4be09780168313 0x184430c87450c61 0x4160828306834b) (w 0x1bba0d8c02d0e39 0x2c421041c380e6 0x3f60cf80fc8397 0x18e20cfc8450c85)) (q (w 0x5a0f5c61912ae 0xb43594035806a 0x8641c685208403 0x83e3d08966840f) (w 0x4a40eb807309d6 0x75c039820e8483 0x177c015420f8252 0x243c334853305da)))))) (q (q (q (q (q (w 0x5ac07180fd002e 0xae0148091026a 0x11541cc83490035 0x1de4087801b8536) (w 0x8f435e802b009e 0x1ad41a680d71042 0xb450882010c32 0xa41da87a106c2)) (q (w 0x1ac431c81cb0bf6 0x251435d8081016a 0x43e09481d700e6 0x3f609a80e301f9) (w 0x55c10784f3021d 0x43e09481d70482 0x4d62f6851f03ad 0x43e09a828b021d))) (q (q (w 0x6a095c12b002d 0x3f4027413581fa 0x39416f8027002e 0x90c3a78a3700c2) (w 0xe9400580290122 0xac00d8016804f 0x191c2f9864513c6 0x80c3ca80d3004e)) (q (w 0xa401681cb0fb6 0x259c2758361074a 0x145403980030f42 0x206c2da810c8037) (w 0x1f6c07282150fd2 0x24407e804f0ef2 0x72c00581bf069a 0xc3d08361005a)))) (q (q (q (w 0x5a015c02900e6 0x1c84015804f93c6 0xb400d87330ca2 0x1e844b384eb0052) (w 0x5a00dc0730006 0x28dc49680e50faa 0x18c431386110486 0x1cec01387948057)) (q (w 0x864101864f0e5e 0x72c015801b0fb6 0xd841d28029005a 0xc3d0896709d6) (w 0x29243db401b80e6 0xa400d842f0232 0x1cdc01681348037 0xe94326824303d2))) (q (q (w 0x259c275873906c2 0x251403980030f42 0x9c51f8016804f 0x1c9c32687390486) (w 0x1e844b384eb0036 0xa400180730516 0x206a001c10f128a 0x1154027401b80be)) (q (w 0x4a4146828f058a 0xa401680030b9e 0xae1a68104804f 0x13e146828f1065) (w 0xf340fa84d30619 0x29422082f50b1e 0x50c331862b1122 0x10b2052c4910aba))))) (q (q (q (q (w 0x93c2698369148e 0x91c186874d04a2 0x13a424883cd056a 0x10ac2c740fd8aba) (w 0x1244052814301fa 0xa2052c6630aba 0x190c03482290ea6 0x93c35880a50df2)) (q (w 0xea44eb858e814b 0x1444331862b107a 0x124427480a50a8a 0x1a430e40a58aba) (w 0x29621f80a481fb 0x14aa082c1af02d1 0x241a086ca7f1502 0x188208cc3730742))) (q (q (w 0x343574135801a 0xe5410d82588287 0x13e01f804e82af 0x342f589e303ad) (w 0xa320b4c0170b9e 0x13c0b4416b8252 0x251437785d70252 0x5ac149877d0052)) (q (w 0x23f40eb404f8bae 0x5a602785d50252 0x138407687ff0bc9 0x1e7400b84f90bda) (w 0x1bac06f856111de 0xb640b485eb001a 0x175c09482d505ba 0x13e014804f0baa)))) (q (q (q (w 0x9d206fc455002d 0x3041aa4169878e 0x39e23080e68183 0x332026c2510099) (w 0x13b406d40cd84a2 0x6be22d848881b7 0x205dc0cf0175 0x61c02740018122)) (q (w 0x72e2298016830f 0x5a0d4c1a9002d 0x6d400b41ab8356 0x75e2258016836b) (w 0x5a0fac441002d 0xec00b41a18342 0xfe01f80168077 0x5a07dc0fb002d))) (q (q (w 0x40400b41038206 0x5e09680168203 0x382088c1150221 0x4540dd40e1822a) (w 0x2164668084822b 0x5a096c3830755 0xb436441bb836a 0x1aa408085d4841f)) (q (w 0xfc06f82c48437 0x78e12781e2847b 0x3c60bd80f10839 0x8f203dc0c500f5) (w 0x1ee0b5807b051e 0xb42e78007009d 0x1792003c02900f6 0x13a03dc187078e))))))) (q (q (q (q (q (q (w 0x15b42ea820d0eb6 0x13c48f87c50bca 0x11440b589710702 0x31601f812a809f) (w 0x28ca0b5c3391229 0x2514365417b89e6 0x6840a341878ee6 0x19b419341a18356)) (q (w 0xfc06f82c68483 0x16c00a8056848f 0x2040388006802b 0x16c00c800680b7) (w 0x8a426d87f88033 0x18f402f81e103ce 0x16a124c4f10206 0xd4001425d807e))) (q (q (w 0x98601d808084bf 0x1b1a132c36f12cd 0x133c311878b0006 0xd82132c03704ca) (w 0x198c3d0858f079a 0x26cc388426f82fa 0x9de10c8a9a84eb 0x9f601687090e26)) (q (w 0x62627581890c3d 0x39426b886313a1 0x93c27689e7043a 0x135c03c821c8513) (w 0x6240e3827c80f3 0x9d601482750c46 0x1ac406481010189 0x9f630f87db03a2)))) (q (q (q (w 0x5a146c1cb1271 0x9b430f818f0202 0x1cfc35880df007e 0x27c0e387130426) (w 0x1c420c4c1890c46 0x1520c4c189051a 0x9d40c44055866e 0x4044f341898c86)) (q (w 0x24bc259407180e2 0x4bc07180e502c6 0x37c3858791002e 0x1c24052855d036a) (w 0x1c4413a802d007e 0x6260c486c7128a 0x44c18a807304dd 0x294127824b04a2))) (q (q (w 0xac4089424b8aba 0x7cc2c78a290f56 0x21c414282270796 0x92c13d865502be) (w 0x37c4c28017025e 0x2942758663007e 0x3e20f9c55d036a 0x257400140f98562)) (q (w 0xd0c12f40038686 0x1c5413286428497 0x94615880290312 0x187a12fc1b5025d) (w 0x90c51f425184a2 0x187a137c64304cb 0x67c38a4275806e 0x1be40e387130312))))) (q (q (q (q (w 0x1b1c4a2871104a2 0x4ac0d480e2833f 0x6a60fa8103002e 0x6ec142c1010c3d) (w 0x9d40cf86b101be 0x864311419f8d8e 0x1c4c384819f1536 0x1c4412881c7005a)) (q (w 0x67e3638029128a 0x70410680df04f9 0x1c240cf800d0e26 0x10408187be838f) (w 0x7240d0425180ea 0xa140bdc17b002e 0x71c37c866301be 0x684019819e8343))) (q (q (w 0xce01680290e12 0x67c0198a930d61 0x6f401440338052 0x62438a80810136) (w 0x8c0034081833e 0x39400b84af048e 0x1c4441587128047 0x72c27e41a18066)) (q (w 0x6820e3c561037b 0x8c0ee40818102 0x8c427e808100be 0x62438a87970d62) (w 0xcc38881cb033e 0xcc3cb87108047 0x206019871108a2 0x1ac41188a3f0051)))) (q (q (q (w 0x1c2c0cf80230102 0x1c5401987110ee6 0x72c27d40238312 0x187c01b80228067) (w 0xce27380328047 0xde09789990255 0x7840f38181002d 0x78407d81468103)) (q (w 0x3ee2d782530392 0x5a0c0c895000d 0x1a0c4c10303ea 0x243ca407180e2) (w 0x1f6c10280ba8013 0x704363419f8f2a 0x206040812a8343 0xffa0eec101006a))) (q (q (w 0x10320f3c46f01aa 0x29c41448709053e 0xf340af8167049e 0x3342a681470796) (w 0x1d410e84d70392 0x1c2c33180950d62 0x1e5204ac4eb014a 0x7ec000c001019e)) (q (w 0x18403281bf147e 0x1c2c386864303e6 0x9ea067c34d014a 0x1d4c4ac8229036a) (w 0xa4052870b019e 0x33c0f186b0819f 0x1c4c33184eb012a 0x4040dd4095814a)))))) (q (q (q (q (q (w 0x1c7a01ac03501be 0xa8445640a5805a 0x6c1fa84eb06ca 0x44200dc34301da) (w 0x135c06685450922 0x93c4048075043a 0x21c402640cd89d6 0x88c12c827a809b)) (q (w 0xd0c01f8026819f 0x4460168720804f 0x77c0ac8115096d 0x56605a8280822b) (w 0x2134002c005000d 0x4dc0f8822702ae 0x6d405a81591312 0x4dc110800482af))) (q (q (w 0xf0c1f64159816a 0x11fc25b41bb872a 0x99432741c9866a 0x7c639d87290d7a) (w 0x5620f9c0b504b9 0xf0c00241598792 0x88609b897b0792 0x5760ae8163025d)) (q (w 0x12073c0e70e5d 0x16a40ce416388f6 0x4ac01280368447 0x2d40918256806f) (w 0x6da091c0df007e 0x5b4133800f0296 0x20b4053822f056e 0x52e19a80048257)))) (q (q (q (w 0x36c0b481ab0391 0x40c21284d30a86 0x156c0fa849109d2 0x27e04f888881b7) (w 0x28fc4ac80610001 0x7e2000c1bf01d6 0x157404a4169849e 0x5b60df81fa812b)) (q (w 0x93c0668a2b1211 0xd0c08440cd8aba 0x2b4109806a8213 0x18bc36c873e80d7) (w 0x2b635e86d30c9e 0xd0c27589b9000d 0x18940e0861a836f 0x1c2404a81a083f3))) (q (q (w 0x6860538a72812b 0x1f9a0fdc2fd0445 0x14109c0df007e 0x6dc1e683cb0447) (w 0x8ac2ef83fe844f 0xfd4133826d0466 0x34405680410e52 0x193c38f86d9086e)) (q (w 0xd0c4df802d0da6 0xf341e5800505c6 0x83441a4041836e 0x6540d7872c815b) (w 0x99c13682330456 0x7e41c681c10c8a 0x14056802d05c6 0x1040db83cd0796))))) (q (q (q (q (w 0x3441c682f0835f 0x1040d7820f0c36 0x6c35e4041844e 0x1c7c21580cd0e52) (w 0x1041858227005a 0x6dc1e683cb000a 0x5b4000401b8252 0x191438b86b302db)) (q (w 0x18920d7ca9b1182 0x6bc10c80d913c6 0x6c016842b019a 0x1041858227069a) (w 0x6dc1e683cb000a 0x10ac488401b8252 0xf2c002801b005a 0x10411381b7079a))) (q (q (w 0x3e4161401b8252 0xa64501803d0666 0x6dc1e683cb000a 0x25200dc0290036) (w 0x144df8713005a 0xf1c00d83cd0796 0x6e0148227036e 0x118422e82db01ad)) (q (w 0x73409981ce807b 0x126c05780048083 0x25625d84b309a6 0x13ac18b830b0565) (w 0x91432640af8252 0x2bc06bc739019b 0xa2c00340f98c5a 0xe0407c41338686)))) (q (q (q (w 0xc41e5816281f3 0xc609480390eba 0x18b207cc14101f1 0x3e439b8163871a) (w 0x6be0e5887c81f3 0x95431841b781f2 0x191c4878644839f 0x260c14a89b3039e)) (q (w 0xe34316877312e2 0x1aea0e7c381036e 0x50439441f993c6 0x89e07c8773039e) (w 0x6dc113813d12e1 0x504052413d8702 0x3e609e81cf01f2 0x52c09ec56b0299))) (q (q (w 0x77c0d381c88297 0x4fc08a850f028e 0x11ec19a81f7129e 0xc43b98155000a) (w 0xc609480770ac6 0xf1c1f380ef0295 0x111c43e40778ab2 0x1dcc385890f0e12)) (q (w 0x3be4b881af052a 0x18e2018c25b0061 0x99c11882370f3a 0x1419a83f10136) (w 0x1b640aa856b027a 0xa42018c0ef0062 0xf141e08295053e 0xc439580f712e2)))))))) (q (q (q (q (q (q (q (w 0x4a407780770ee6 0x3e41c080ef02e6 0x3e403387108063 0x2cc13040318062) (w 0x254423b809480ef 0x6d44a881d70a1a 0x25609480110536 0x5a077c24b000d)) (q (w 0x70c4d740f79106 0x1354286834b053e 0xe0423b89510ebe 0xc0fc40f98022) (w 0x1c7401886d1000e 0x1b4439b80ef01f2 0x19c38881630062 0x13944e4804e8063))) (q (q (w 0x1e7435440318062 0x11dc4c38a7e809f 0x440da809503ae 0x29fc057409584b6) (w 0x4a40a340398072 0x3e609483bc815f 0x21ba08ac1290359 0x4a4325413d8252)) (q (w 0x51e0948346827f 0xa6a0a5c1290ca9 0x4a41ab414d8252 0x236094808c82ab) (w 0x3ca0d3c129062d 0x4a40f140f38252 0x6de0948a52835b 0x36a0bdc12902f5)))) (q (q (q (w 0x4a407d40db8252 0x426094810881f7 0x5402b80510571 0x9fc09e816502ce) (w 0x15c419e80b7022a 0x1461e68240802b 0x193202bca7f0365 0x2de316820b0e7e)) (q (w 0x2e40d5804300a9 0x10e03a884301f6 0x1b4202ac4f30211 0x2a3451f40b981de) (w 0x2e439387390d76 0x42613481b081df 0x1b4407780030ddd 0x1c7413b873681df))) (q (q (w 0x3bc316802d0072 0xa0c39b40b98172 0x35c31640ef8e3a 0x7c02186ea81af) (w 0x1d40bd805102fa 0x37c01f80b70d76 0x1c4405c80d704b6 0xb401c80ee803f)) (q (w 0x7c316820b0062 0x7e38880b901ae 0x19c00f824d0ddd 0x1940308578803f) (w 0x10e076882c8073 0x18e2028c39b0009 0x994365406584aa 0x45c39440b98ee6))))) (q (q (q (q (w 0x191c122862681af 0x6bc05c863a81df 0x251435489450daa 0x271439d40b99256) (w 0x10c32841158e52 0x1dcc08a81170e56 0x10e0d780b90282 0x10c35f81d50d79)) (q (w 0x247c0a0892b0172 0x7e018801f08a2 0x38a018c8770c99 0x46c0714043819e) (w 0x37c09780430312 0x6d40088531007e 0x38a05cc6d1012a 0x37c4c2812f00ae))) (q (q (w 0x25405c8739007e 0x15e00886d1036a 0x4341a483251161 0x9cc003835b0a56) (w 0x4fc03f813f0dee 0xebc084807f8d76 0x6b204ac01f0e06 0x1aea05cc4ed0296)) (q (w 0x51c39380b912b2 0x4402b80950e72 0x12ca04ac6d10e6e 0x6d424886b902ba) (w 0xd241bf40b98aba 0x44c012808b047a 0x12cc13d824f0a82 0x38c09c815d02be)))) (q (q (q (w 0x1bac02c85110172 0x4bc00b802d0426 0x37c0da8985007e 0x1b44061804d0aba) (w 0x5a200bc0950a2a 0x1bdc13c40258372 0x1e42198545090e 0x1c9c01680190e3a)) (q (w 0x1aea00cc24f09da 0x6435d404d84d2 0x1574016871d04d2 0x10fc046804c80f3) (w 0xb438e80c300f2 0x5e3688095002e 0x1a437780350d75 0x1b4400f87030c9a))) (q (q (w 0x41c377404d802e 0x6cc0a6813d03c2 0x9c423e810480f3 0xd3c167408b827a) (w 0x1c9a04ac3f50866 0x784072809513de 0xe84022808b14e2 0x4fc03c838114fe)) (q (w 0x280c32680690d76 0xb4202871d01c2 0x7c381805f0e6e 0x14040b1851c808b) (w 0x5c36880450e72 0x152c00c4045809a 0x1aec10e824f09ae 0x1142ae864d00d2)))))) (q (q (q (q (q (w 0x1c0c00b805f009a 0x1cda00bc6d1003e 0x123c326401980ae 0x7c3818739008b) (w 0x1c0c39c83af00fe 0x1b4439b801f0022 0x11ac2c187268023 0x6400888c7028e)) (q (w 0x1b4439b80c10e3a 0x16a008c01703fa 0x8643164019947a 0x202008c0170022) (w 0x13c40fa8103007e 0x1ce40668010802f 0x125c53f404d8c5a 0x154428581a70a86))) (q (q (w 0x24a42c280ae80af 0x16424c83e50b76 0x260451a881914fe 0xc2c2a8850b09da) (w 0x4405b86ba80f3 0x1fe0ee80068023 0x3cc1a9815514fd 0x13b402b807906da)) (q (w 0x46026801101fe 0x48a026c55f0441 0x4438880578ae2 0x1c0c35d8a8b0da2) (w 0x20fc0714079803e 0x1c08080c503c2 0x1c4403c8057005a 0x26da045c0df0022)))) (q (q (q (w 0x13b407d81dd0356 0x7c00b808b0ab6 0xce412380df00f2 0x1e437b80110e22) (w 0x7c0228702802f 0x560dc801480f3 0x156c09b890d1381 0x223c368408b8166)) (q (w 0x1ce4008871112d2 0x182c316864d013a 0x6403c86ba812b 0x1cdc43b86d1016a) (w 0x44388864d012a 0x6600f87030e72 0x1c0c39c80450d75 0xc43684045803e))) (q (q (w 0x1cdc3818045002a 0x1c4400c80b30aee 0x5639c801f0022 0x1b4400cc0b50099) (w 0x7c38186bb0cf6 0xc600a80110e22 0xcfc023822904c5 0x27419c855b07ce)) (q (w 0x2d4368819b0416 0x54316864d002e 0x1e1a022c0110e22 0x98c11487a309ba) (w 0x243437b820b013a 0x1b440cd8031008a 0x543268017016a 0x88431680110e22))))) (q (q (q (q (w 0x4438880150ab6 0x5c045860a802f 0x460088711002a 0x1b4a00ac9450da9) (w 0xb438b4017928a 0x2cc01d805a8063 0x1164a2863a8077 0x208a026c02d0df5)) (q (w 0x21dc31c40798ac2 0x1f6415807c8117 0x11c24b880506d9 0x193c4fe86bc808f) (w 0x2763cb86be812b 0x2be008877301dd 0x2de31c82450c31 0x30600885610f3a))) (q (q (w 0x1e4354874b0089 0x54019c1bd0066 0x27ea022c011128a 0x30e00f80dd0762) (w 0x1cea066c1c70021 0x74c06680cf812a 0x1af2066c01f01ba 0x72c0668797038e)) (q (w 0x12bc12340cd8022 0x2fc01f812f006e 0x1dcc0e984fd1216 0x33402280110396) (w 0x1e5c31c40378186 0x33401b809d04aa 0x24e400881cb008a 0x9a201bc0110396)))) (q (q (q (w 0x13dc2c184cb1096 0x5c107804588a2 0x444a2818700f2 0x1dcc057872a802f) (w 0x1fbc088409d8022 0x11401b801f01ba 0x4400b809d0ac2 0x3740e980cf006e)) (q (w 0x1e40274017803e 0x1e7406086be808b 0x5c4a280450ac2 0x24ac35e40458022) (w 0x5e0088017008a 0x2514022c9e3041d 0x35c395404f8022 0x44203cc0110ee6))) (q (q (w 0x83403c89c504d2 0x1aa2057c515009e 0x802061c9451256 0x3361068a9b1256) (w 0x4400b80af0186 0x5e00889b3006e 0xde00881730045 0x3b40df87df0221)) (q (w 0x9a401b851500f2 0x5c43f8022806f 0xcc01140178022 0x4400a894502e6) (w 0x4402780c2802b 0x5600889b3002a 0x8343ad83d704cd 0x71c3aa864e8067))))))) (q (w 0x8c400f80dd0022 0x5c1188033002a 0x440b98023002a 0x1e5c03286bc8067) (w 0x8c0e3810b0066 0x5c00881cb02e6 0x33802a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,262474421341443402777422536735),(1,118210453495943),(2,14631420108),(3,134),(4,37936842579973),(6,16979533911),(7,34088551882759),(8,16643981365),(9,36573585135079029607907335),(10,8053588021),(11,8053784629),(12,17114603713),(13,17114521721),(14,1144053406526529657),(15,14429388853),(16,69825297080375),(17,1835104),(18,1153061705292898449),(19,118210452447272),(20,52),(21,127008022528134),(22,229),(23,123708011634809),(24,15435874404),(25,139646030225448),(26,106115154108456),(27,5152041560608662288819318902136873),(28,14647012062339440762884),(29,123707340234792),(30,69826169716801),(31,1122344),(32,307041168638461093199873425436),(33,633902076238739657828106371237),(34,864726316518645801),(35,77380661339772681620938935),(36,270246217769164845),(37,11419163613188379750834852371817402961977720176671),(38,14362116182),(40,123709890969806),(41,77380661366797576711749703),(42,1761463),(43,15101075496),(44,14161658060),(45,12282232968),(46,2576175538225075449395465035399212),(49,423386749323370515),(50,55010810828463633773019189),(51,1843415),(53,4612122915974184181789),(54,8486529200182671515712),(55,963876435411075158),(56,140200686051368),(59,123705125642280),(61,1013432526134362167),(62,16711123040),(63,1108013063964114984),(64,74357498019799896817729576),(65,36874525164759746403885085),(66,21104029967045927035778136684175392798),(67,5719953972808401096545890828779538),(68,79327204186965461012833467434564999974414723166814212),(69,6715186868708268580918),(70,1148545463832027319),(71,571992890495377430),(72,67),(73,418865005472260125),(74,9297978738109106028631),(75,563017579560869933),(76,1026879545892315177),(78,9371486477481339789365),(79,292763116058697757),(81,1139534415144861761),(82,16912449636),(84,69825498406943),(85,4612122919274195165201),(86,105561505374261),(87,9371509005372262621225),(91,6715186853313629306933),(92,631425590922509368908993069096),(93,2150150837085366486082543937691666),(94,262474118076930293647676858374),(95,17047003262),(96,76469244104105303487201333),(98,127554490236968),(99,140202095419478),(101,117656200593472),(102,9187041534398530232361),(105,17046528094),(108,1135007165749575733),(109,9408879932813133660200),(110,14362280022),(111,1908776),(115,16913006699),(117,247725470047789063),(120,3837386691972967079983),(122,1143983578947182645),(123,8560316162186811605032),(124,127555630981256),(126,3468384250457051414559),(129,127005875298344),(133,139646433239129),(135,968389381558698038),(136,17046683748),(140,9335056925524334592086),(142,391845606865674271),(143,69827377856572),(144,3837386686477556654159),(146,38388006918186353922859061),(147,122106193817080500637327413),(149,262474119515861905838128300063),(150,4612122917624927748127),(151,1044931881580167208),(152,2150158271677774314969489882955825),(153,1892567),(154,139102583201820),(155,140752589529248),(157,1139528366354800704),(161,1139528365683712054),(162,3579064714899979952159),(164,995364245313331229),(168,572025875844210733),(169,562985691106353184),(171,77380661429844673161510952),(172,1153061707440709825),(173,3579078226250094084125),(176,7895931612912455000124),(181,1044962122244219016),(182,309517050155981475390159134751),(184,20771155055679036032582681970187141152),(186,572013781216280623),(188,292768064196567069),(191,963839045505835061),(192,1499296),(193,292763115588919313),(194,860240859504279581),(197,4612235510914550005837),(198,1139536064412590180),(200,4021840612566875078672),(203,4612122915975593189405),(207,309517049565546052343023607826),(208,105559626096671),(209,436899197540294678),(210,1144014369299611676),(212,8523422688884007436328),(218,12953460776),(219,1148557008771539127),(221,9445881507354026573984),(224,563005483121025065),(226,1139537163924217958),(237,110016861820443816769265708),(242,2150158270771006118245676798615584),(243,4612154448320548741165),(244,69827377741886),(245,6715186868708939857974),(246,139103322169537),(247,138003139313814),(248,76776087740470080383131689),(249,123708011634728),(250,15638257704),(253,2150096369234573811413553359609872),(256,12214632502),(259,563009333559205917),(263,12885721152),(264,68177841971287),(265,1679400),(269,864782941971464232),(271,1130521714037350462),(272,140754602959008),(273,14631419944),(282,140752589668545),(285,436884902009823263),(292,69822218163084648164024360),(294,15503908999),(296,127008022913064),(302,12282232872),(303,1044941227429003304),(309,12282159190),(311,67704531835337497878372393),(323,17614360282430403414693036235013111826),(339,554003234286264358),(347,436884901674221599),(349,1035945575865442438),(351,1139548160719028412),(358,1157525168114368566),(360,15053020595190753755202),(367,21103644531929143198848045331077283846),(371,436900846807654432),(385,1416263395516112242652503687298147957785083948),(389,17114833101),(430,15101313217),(431,140203236532443),(432,122060220711062),(456,262472305979671133941301526556),(457,9298023772453628993589),(473,572024229798355023),(476,544994935452770372),(498,140204712960220),(500,9408974512256620175567),(512,140202833854684),(583,572004985123282975),(677,1153061709118496958),(683,35737685082141),(701,262463237818372264576912957446),(702,1751958533056086060),(710,262470492037476332793191841836),(712,3318043),(718,1769972931565568044),(720,1783483730447679532),(723,1842030525603495980),(729,1148541615004549255),(730,55528894382085),(733,1153061709319733421),(820,486445941139087401),(865,15503990919),(876,138542827675701),(889,3468384250458058186783),(928,8265105215405815439414),(933,572025878662799391),(935,572008833413799958),(936,9408979012556504391863),(937,34088551882774),(938,391847256133115935),(941,69827377725500),(955,4464548966684452061216),(965,571992890360979485),(969,140752589652128),(970,3691421732),(971,16712007863),(974,17181909175),(980,391848905400533023),(990,69825498669118),(1004,563017030140600349),(1005,4026982453),(1007,571992890495352870),(1013,562979093835186205),(1018,9445881522749001416894),(1022,123705863176220),(1023,571992890495377446),(1027,563017029805056045),(1029,562985691106377760),(1036,9445881522749001547966),(1037,30240126844950),(1040,572025878662783005),(1043,8523260544995784310824),(1056,314470321470415540720478142508),(1058,572025877991710751),(1062,1153061707440578720),(1076,292768064666312721),(1083,572025877991792671),(1111,572017632325591071),(1115,864791188107345973),(1124,37480722203628425615786028),(1132,127008492937366),(1134,486445391383175204),(1140,69825297129531),(1147,562985691508899871),(1152,1153060609606910013),(1160,1035953266741813289),(1168,4612122919274195189789),(1172,15436906723),(1177,17614339905927684190041041413173665798),(1188,1035950524204638342),(1201,3579064714900986667039),(1204,16980385985),(1207,562985691710218269),(1212,4612122917624928198688),(1215,68723168157725),(1216,140204712976574),(1222,572025879535558743),(1225,68723839262773),(1226,35737819324445),(1229,3579082729849721454623),(1241,2089209),(1250,4685936901221664596009),(1253,15503909014),(1255,571992890830938160),(1260,436884902144081949),(1265,55529028624425),(1276,139652338819167),(1278,572005537026596895),(1280,4464548966684452077590),(1288,8486529194685113376822),(1306,9445881522749001294014),(1311,463904850171043881),(1323,574473998380409084658464571447),(1357,55529364168745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2533216 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8c40198a3f0139 0x13e00b810b002a 0x11443cb80c10d79 0x5400b810b009e) (w 0x2bc06640178022 0x540198011002e 0x13e008807d002f 0x83400b80370065)) (q (w 0x1afa019c015009e 0x1e7402780330116 0x4400b80230ad6 0x26cc00a801f01ba) (w 0x3c05e40118022 0x6fc0208a3e802b 0x7e0e28728802f 0x1b12019c1350c5d))) (q (q (w 0x1cea01bc70512d2 0x6c35f4041801a 0x6c37e404f8d5e 0x11bc08f40798e56) (w 0x6c328407d842e 0x6c362409d8c82 0x6c38a40af8daa 0x50c35e40bd8df2)) (q (w 0x30e09d86d28183 0x3363ed814f0f29 0x1261048049139d 0x1ffa01bc0370df1) (w 0x1bea00ac231002a 0x1aba067c7210036 0x8a00ec6c5003a 0x10fc0db406780ce)))) (q (q (q (w 0x37610886fe81af 0x122c07482a70a69 0x18c400d862081c3 0xeb409083e081c7) (w 0x25e04b880681d3 0x10041f4839500a1 0x1682028c0df005a 0x9ac04040398072)) (q (w 0x3b608184f1007e 0x8c38280a3006d 0xaac19182c68147 0x3ce3c5864081df) (w 0x1b1406d86210e0e 0xd7c11140db80ae 0x36c35781250e0e 0xfc02b80ef0d8a))) (q (q (w 0x28c37e81f50122 0xfc0b540db8046 0x7b435440ef83ea 0x3bc06d40fb8d7a) (w 0x3fe11b864681df 0x3fc313820b10d1 0x1d603a80770c0e 0x1d435a89950c4d)) (q (w 0x1b2a03ac01100f2 0x36c077807500ae 0x1b0c00340758046 0x1f6a03cc02300ef) (w 0x157c0ab40db8db2 0x3fe4bf861a81df 0xb1c02385b30575 0x37c109855b00a2))))) (q (q (q (q (w 0x1cac023c03f0672 0x8c0e2864710ee 0x1d41a68079003e 0x211432341018022) (w 0x1ad41a68011003e 0x1442d98948820b 0x84c16381050e56 0x1e40e2833901be)) (q (w 0x1d4011834d0022 0x1caa080c101007e 0x1ad4323884501de 0x7c08086cb03e6) (w 0xd340118079038a 0x1aba00fc01100ea 0xaa03ac1f501da 0x1d4015c03f049a))) (q (q (w 0x29c1d8804a80eb 0x244060820d0c72 0x7c073836b069a 0x96c03a800d0822) (w 0x3e4040404b8022 0x12c08184f100eb 0x7a025c1f5007e 0x23644fc40798256)) (q (w 0x540bb853b074a 0x1f7c01e81cd03fe 0x7c3a9805f0092 0x8c429881bf0822) (w 0x260438340158096 0x104400f820b030a 0x20600880e30056 0x1c14106823b0139)))) (q (q (q (w 0x12c208801f0102 0x193a040c02b0022 0xdac00681451326 0x44208801f0102) (w 0x5600a80818096 0x8c400a836b14ad 0x4402581f50102 0x32a00ac411003e)) (q (w 0x206a025c0150056 0x4c03487551266 0x4400f81bf0762 0x20605f812e8027) (w 0x184205cc1b50172 0x85c10286290026 0x1b4a009c97f0fb6 0xfc0fa80130172))) (q (q (w 0x44025800d005a 0x1d2025c0150822 0x1b5441386a909d2 0x7d405c81f5007e) (w 0x54025802d007e 0x1c1a03ac011001a 0x13c057807104a2 0x54008804b00ea)) (q (w 0x27f44bf86108097 0x25403ac01106d6 0x7c1b5804b03a6 0x256008800d0822) (w 0x441b582490d51 0x104400f804b075e 0x7aa05cc015012a 0xdac016803f0352)))))) (q (q (q (q (q (w 0x104400f804b0022 0x1af205cc0b9012a 0xebc04a80b90492 0x104400f836b001a) (w 0x1b1204ac0110096 0x2e604a80150056 0x18843f580c904bd 0x2e4015803f03ea)) (q (w 0x4ba05fc1bf012a 0x1c140da85670086 0xb4015803f03ea 0x14c40e980bf0172) (w 0x1aa2021c0950096 0x1aba025c6c504a2 0xb4015803f0352 0x5404a80430096))) (q (q (w 0xae1d886f2802b 0x5439489930d95 0xb4425f818a8087 0x169c50081a30546) (w 0x4741d880690056 0xfd407881e70c76 0xb4048806d041e 0x4400680e706d6)) (q (w 0x3402180151326 0x156c110404b8022 0x36c36a897f0ffa 0x12c0118011001a) (w 0x12e008800d0726 0x3400a80130e51 0x62c2c640138022 0x8e415181e7097e)))) (q (q (q (w 0xac11f8a010346 0xfd41d880690eaa 0x189430886290862 0x44048836b12fe) (w 0x15e02b802280db 0xb9c143404b8096 0xac050806302b6 0x294327862f0762)) (q (w 0x12c1b5806d01ba 0x6fc008800d0026 0xae0bf8013805a 0xac025c9950065) (w 0xae00880130d8a 0x4c015825b0195 0x202c07481308027 0x1b6490861a8057))) (q (q (w 0x34369836b0762 0x16e02d809b0022 0x18ec02d80470045 0x4c00a86d50d52) (w 0x16e01f8011001a 0x4b447b82e70055 0x18e41d880a712c6 0x4435b809106d6)) (q (w 0x16cc4a482c68057 0xac01180510672 0x284435f80df0426 0x3400980150d6a) (w 0x16c01f802d0022 0x5c41c481e48057 0x1842028c20d0122 0xeb43bb831d03f6))))) (q (q (q (q (w 0x54c073816f00a2 0x1ac4bc880b04ce 0x44006809106d6 0x14612e809b041a) (w 0xfc06f80470101 0x834006826d031e 0x144011825d0136 0xac008801500b6)) (q (w 0xfc07c807e8057 0x1cec023c4ed01be 0x4c015805b8182 0x65a015c011001a) (w 0x6400880230e82 0x1fe35f86390c32 0x27e431880ab0c1d 0xdac12e80b100e2))) (q (q (w 0x4c03f81f30046 0x3402d80110056 0x1d42015c0130022 0xf942dd82251252) (w 0x28d408c82bf00b2 0x276411487f51032 0xc2c2a886210416 0x16628586c509da)) (q (w 0xac35780470e0d 0x24c1c840138026 0x116c17783bb076e 0x47c3ad81e904ce) (w 0xae118820d0122 0x1740428591010d 0x1f6c01081270766 0x10c422815100c6)))) (q (q (q (w 0x14e44c6836b0122 0x861d785010022 0x23a403e805d0eb5 0x1ad43548201041a) (w 0x39c4c6818b0042 0x2441b583af0fb2 0x44280800d002a 0x84015863a8043)) (q (w 0x1aa2010c013108a 0x8600980210116 0x441b5807503d5 0x86009802100ae) (w 0x84060848f0c9d 0x86008800d0026 0xdac02883af00d9 0xae12e809b0022))) (q (q (w 0x37c10d80f70189 0x8401f802d03a6 0x11b41c383028087 0x1d6c0c98199045a) (w 0x2441368267023e 0x18442f986450a02 0x2b402188770c92 0xac00f80230076)) (q (w 0x4c016825d0136 0xd4003401f8042 0x7e010801f0057 0x1b4c317878b0c9d) (w 0x44006801f0026 0x97200fc0210056 0x8344c986af02c2 0x5fa010c01f0026))))))) (q (q (q (q (q (q (w 0x2084310402b803e 0x1b1401586af00de 0x8600f80130042 0xe2015c0110096) (w 0x16d4054874f01aa 0xdc32089f90f2a 0xb437d81750056 0x4c2988091037e)) (q (w 0x8400a86fd0dfe 0x3cc009402b803e 0xac00e801f0c42 0x14c400f80210e0a) (w 0x2ba009c0110026 0xd34027801b01ea 0x1d3a00fc0110026 0x18ec1da80a90072))) (q (q (w 0x5d42da879501aa 0x1b34354820f037e 0x7c00a80910d96 0x544c98064802b) (w 0x26543084021803e 0x11dc312402b802a 0xbbc1dc80a50a5a 0x67418f83df0702)) (q (w 0x21042ce80090b56 0x22bc03081750112 0x68403c82b7076a 0x87c0fe81ff0056) (w 0x3c3de805f039a 0x8c44ca8049011e 0x5401e8091037e 0x44009834d003e)))) (q (q (q (w 0x7c00a80b70042 0x1892004c01300ce 0x9c009400f805a 0xd0c08740158012) (w 0x4c00a8009007e 0x189a004c01300aa 0x2430c861b138a 0x82c02288b68027)) (q (w 0x34410040158012 0x4c00a87db03a2 0x404e40138012 0x1cac399804f019a) (w 0x4400d834d0026 0x1a000c9cb0012 0x602a800100e6 0x20a009c1830011))) (q (q (w 0x18416f85090406 0x90c07581d90f2a 0x560048091037e 0x7e21a84370061) (w 0x2f4385826f0d61 0x5a010c0090022 0x5e004874b002a 0x11ac0f882cd1201)) (q (w 0x34446e88210af6 0x2404886b30c32 0x412d80110036 0x278c00b8644804f) (w 0x84000825b004e 0x34c0f7800b069a 0x6c00480e1005a 0xac40398361074a))))) (q (q (q (q (w 0x278c027400b8022 0x241a6800b019e 0x189a005c02d0022 0x191c39586b5002a) (w 0xd841d280d30016 0x4400d82b100e6 0x692005c133000e 0x15c41d287930292)) (q (w 0x2d4008801b06ba 0x5e28080010016 0x24008801b03e2 0x86000800b03da) (w 0x274395816d009d 0xd340f880210e66 0x7b400880090036 0x1ea00dc0010016))) (q (q (w 0x86000835d0d86 0x3ea013c00b0036 0x412d8027002e 0x8402740178016) (w 0xd34005801b002e 0xc003400b8022 0x2400f800b0002 0x193a000c1330022)) (q (w 0x40088641001a 0x406180108007 0x8bc0bc8032800f 0x1c00180110002) (w 0x1e00880010182 0x406e80150065 0x2ec3ca400b8022 0x4741d8823f00c6)))) (q (q (q (w 0x374004875506d6 0x2c06580110002 0x632005c25b0002 0x2c0014015805a) (w 0x400880c1000e 0xdc24780028017 0x10200bc00104b6 0x8c01b80170032)) (q (w 0x304003825b0016 0x67a003c0110002 0x1d541d8823f00c6 0x5e0e082008017) (w 0x66003899301fd 0x2400c80170d51 0x1d2c0654017800e 0x96c00086410002))) (q (q (w 0xdac00580088033 0xb4322400b8022 0x7e00489e30037 0x262005c0190016) (w 0x2e004800b005a 0x2401689e30df5 0x123c00f40198002 0x56408840198032)) (q (w 0x244f18571046a 0x5c00c800b0046 0x36454d400b800e 0x1c28a80090402) (w 0x405140078016 0x5e3c580028017 0x1c0e9801d0c42 0x4429880010e0a)))))) (q (q (q (q (q (w 0x31c06b80588033 0x1c00c87070002 0x6600080230e0a 0x2e00c83d50015) (w 0x2200cc0010c41 0x4026801d8382 0x2084065401f8016 0x1b1403780190016)) (q (w 0x2e00f8001000e 0x6600880010065 0x3e00c801d001d 0x213409b81bb0009) (w 0x266c30840058ab6 0x19a428b81810136 0x1c01686251536 0x2c011836b0012))) (q (q (w 0x6600880010066 0x3c00c87fd0301 0x2a6c052400f800e 0x24048820b00d6) (w 0x2c1b5800f001a 0x232433440198022 0xe1418e8a9b042a 0xec41ee83e105ce)) (q (w 0x26c05880030c1a 0x24436980a50302 0x3c0068009000e 0x64008800b06d6) (w 0x181c09081908007 0x152c1d280ab07b2 0x157412780250a8e 0x44427f820f09da)))) (q (q (q (w 0x20843ec8a9b012e 0xc10c838d040e 0xdac0078009000e 0x8c00c80110016) (w 0x1400b80408007 0x4c19c860d0166 0x3c005800d0da6 0xc0038011005e)) (q (w 0x76c2608556800b 0x8cc0ca857d0bb2 0x6c4b7809f0456 0xbc107800d01ce) (w 0x1410c80031536 0x44004800b001e 0x400a4003800e 0x240088003086e))) (q (q (w 0x10dc000804c800b 0x600480110006 0x1405288210c49 0x24008802d086e) (w 0x157402940078006 0x83c1ac822901ca 0x1a43aa83b101fa 0x1244000836b0f52)) (q (w 0x244421b80070222 0x440048003005a 0x10dc100801b037e 0x2e00180090022) (w 0x234107806b0c49 0x244400381110016 0x10bc048836b005a 0xc21b8005014a))))) (q (w 0x600080090022 0xc01680771221 0x401180090022 0x52) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h74 h76 h79 h92 h100 h106 h108 h120 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u73 := (R u106 (R u76 (R u74 Z489 74) 76) 106)
  have u78 := (R u106 (R u76 (R u74 Z498 74) 76) 106)
  have u66 := (R u106 (R u76 (R u74 Z500 74) 76) 106)
  have u90 := (R u106 (R u76 (R u74 Z501 74) 76) 106)
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2533216 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1504,(R (R Z2565 u58 58) u178 178),Z3908⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z1658 u92 92),Z2796,Z4026⟩,⟨Z970,(R u37 Z1961 37),(R u57 Z3106 57),Z4128⟩,⟨(R u85 Z1157 85),Z2329,Z3326,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1530,Z2630,(R Z3951 u78 78)⟩,⟨Z781,Z1765,Z2858,(R Z4045 u90 90)⟩,⟨Z1021,(R (R Z2034 u36 36) u56 56),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4147⟩,⟨(R u120 Z1215 120),(R u106 Z2372 106),Z3521,(R u120 Z1215 120)⟩⟩,⟨⟨Z261,Z1571,(R u120 Z2680 120),(R Z3971 u79 79)⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u100 Z1865 100) u108 108),(R u57 Z2925 57),Z4065⟩,⟨(R u85 Z1068 85),(R u57 Z2080 57),Z3257,(R u85 Z1068 85)⟩,⟨(R u57 Z1242 57),Z2409,Z3665,(R u57 Z1242 57)⟩⟩,⟨⟨Z524,Z1614,(R u37 (R u21 Z2720 21) 37),Z3998⟩,⟨(R (R Z933 u66 66) u90 90),(R u101 (R Z1904 u69 69) 101),(R u121 Z3026 121),Z4088⟩,⟨(R u85 Z1108 85),(R Z2218 u108 108),(R u120 Z3301 120),(R u85 Z1108 85)⟩,⟨(R Z1388 u92 92),(R (R Z2460 u64 64) u176 176),Z3820,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1511,(R Z2589 u122 122),Z3913⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1677 1) 37),Z2823,Z4031⟩,⟨Z980,(R u101 Z1985 101),(R u57 Z3118 57),Z4133⟩,⟨(R u85 Z1170 85),Z2343,Z3424,(R u85 Z1170 85)⟩⟩,⟨⟨Z141,Z1553,Z2644,(R Z3955 u78 78)⟩,⟨Z791,(R u100 Z1796 100),(R u120 Z2898 120),Z4050⟩,⟨Z1038,(R u120 Z2045 120),(R Z3206 u122 122),Z4152⟩,⟨Z1219,Z2385,Z3545,Z1219⟩⟩,⟨⟨Z300,Z1580,(R u120 (R u100 Z2685 100) 120),(R Z3975 u79 79)⟩,⟨Z883,(R (R u100 Z1870 100) u108 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4071⟩,⟨(R u21 Z1077 21),(R u106 (R u74 Z2161 74) 106),Z3261,(R u21 Z1077 21)⟩,⟨(R u121 Z1274 121),Z2416,Z3689,(R u121 Z1274 121)⟩⟩,⟨⟨Z531,(R (R Z1630 u64 64) u160 160),(R u101 (R u85 Z2746 85) 101),Z4007⟩,⟨Z943,(R u37 Z1908 37),(R u121 Z3036 121),Z4093⟩,⟨Z1128,Z2222,Z3306,Z1128⟩,⟨(R Z1392 u92 92),(R Z2483 u108 108),Z3825,(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1515,Z2594,(R (R Z3940 u78 78) u79 79)⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u101 (R u65 Z1703 65) 101),(R u120 Z2837 120),(R Z4035 u90 90)⟩,⟨Z985,(R u101 Z1996 101),(R u121 Z3143 121),Z4138⟩,⟨Z1187,(R Z2351 u42 42),Z3447,Z1187⟩⟩,⟨⟨(R u76 Z172 76),Z1560,Z2649,(R Z3960 u78 78)⟩,⟨(R u76 Z820 76),(R u100 Z1800 100),(R u120 Z2906 120),Z4056⟩,⟨(R u21 Z1052 21),(R u120 (R u100 Z2049 100) 120),Z3211,Z4159⟩,⟨(R u120 Z1224 120),Z2389,Z3611,(R u120 Z1224 120)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1588,(R u120 (R u100 Z2690 100) 120),(R Z3980 u79 79)⟩,⟨Z898,(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z4076⟩,⟨(R u21 Z1083 21),Z2188,(R u120 Z3292 120),(R u21 Z1083 21)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2432 u79 79),Z3742,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u76 Z546 76),Z1635,(R Z2774 u56 56),Z4016⟩,⟨Z954,(R u101 Z1932 101),(R u121 Z3040 121),Z4099⟩,⟨(R u21 Z1132 21),(R Z2299 u173 173),(R u120 Z3310 120),(R u21 Z1132 21)⟩,⟨(R u85 Z1475 85),(R Z2487 u108 108),(R Z3896 u78 78),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1519,Z2613,(R Z3945 u78 78)⟩,⟨(R Z748 u143 143),(R u106 (R u100 Z1749 100) 106),(R u120 Z2841 120),(R Z4041 u90 90)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2009,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4142⟩,⟨Z1196,(R u106 Z2361 106),Z3501,Z1196⟩⟩,⟨⟨(R u100 Z177 100),Z1565,(R u120 Z2674 120),(R Z3965 u79 79)⟩,⟨(R (R Z827 u78 78) u79 79),Z1811,(R u120 Z2910 120),Z4060⟩,⟨(R u85 Z1062 85),(R u120 (R u100 Z2054 100) 120),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4166⟩,⟨(R u120 Z1228 120),Z2395,Z3645,(R u120 Z1228 120)⟩⟩,⟨⟨Z404,(R Z1605 u79 79),Z2700,Z3986⟩,⟨Z906,(R u101 Z1894 101),(R u121 Z2942 121),Z4084⟩,⟨(R u85 Z1104 85),(R (R Z2195 u59 59) u171 171),Z3296,(R u85 Z1104 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2456 u64 64) u176 176),Z3810,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 (R u74 Z592 74) 76),Z1652,(R u120 Z2792 120),Z4020⟩,⟨Z962,(R u101 Z1937 101),(R (R (R Z3101 u92 92) u108 108) u122 122),Z4124⟩,⟨(R u21 Z1143 21),(R u101 Z2313 101),Z3321,(R u21 Z1143 21)⟩,⟨(R u85 Z1493 85),Z2537,(R Z3901 u90 90),(R u85 Z1493 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1506,(R (R Z2566 u58 58) u178 178),Z3909⟩,⟨Z621,Z1659,Z2797,Z4027⟩,⟨Z971,(R u37 Z1969 37),(R u57 Z3111 57),Z4130⟩,⟨(R u85 Z1166 85),Z2332,Z3327,(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1541,Z2641,(R Z3952 u78 78)⟩,⟨Z785,Z1782,(R u120 Z2887 120),(R Z4047 u90 90)⟩,⟨Z1022,(R u100 Z2042 100),Z3193,Z4148⟩,⟨Z1216,(R Z2379 u78 78),Z3522,Z1216⟩⟩,⟨⟨Z289,Z1572,(R u100 Z2681 100),(R Z3972 u79 79)⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u100 Z1866 100) u108 108),(R u57 Z2926 57),Z4066⟩,⟨(R u85 Z1069 85),(R u121 (R u106 Z2093 106) 121),Z3258,(R u85 Z1069 85)⟩,⟨(R u57 Z1245 57),Z2411,Z3666,(R u57 Z1245 57)⟩⟩,⟨⟨Z528,(R (R Z1627 u28 28) u160 160),(R u101 (R u85 Z2736 85) 101),Z4000⟩,⟨(R (R Z934 u66 66) u90 90),Z1905,(R u121 Z3027 121),Z4089⟩,⟨(R u85 Z1109 85),(R Z2219 u108 108),Z3302,(R u85 Z1109 85)⟩,⟨(R Z1389 u92 92),(R (R Z2461 u64 64) u176 176),Z3821,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨Z88,Z1512,(R Z2591 u122 122),Z3915⟩,⟨(R (R (R (R Z665 u69 69) u73 73) u78 78) u79 79),(R u37 (R u1 Z1678 1) 37),Z2824,Z4032⟩,⟨Z982,(R u101 Z1986 101),(R u121 Z3132 121),Z4134⟩,⟨(R u85 Z1171 85),Z2344,Z3427,(R u85 Z1171 85)⟩⟩,⟨⟨Z147,Z1556,Z2645,(R Z3956 u78 78)⟩,⟨Z792,(R u100 Z1797 100),(R u120 Z2901 120),Z4051⟩,⟨(R Z1039 u92 92),Z2046,(R Z3207 u122 122),Z4153⟩,⟨(R u120 Z1221 120),Z2386,Z3546,(R u120 Z1221 120)⟩⟩,⟨⟨Z333,Z1583,(R u120 Z2686 120),(R Z3976 u79 79)⟩,⟨Z894,(R u37 Z1873 37),(R u121 Z2935 121),Z4072⟩,⟨(R u21 Z1078 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3262,(R u21 Z1078 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2420,Z3690,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z532,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753,Z4008⟩,⟨Z944,(R u37 Z1910 37),(R u121 Z3037 121),Z4094⟩,⟨Z1129,Z2229,(R u120 Z3307 120),Z1129⟩,⟨Z1393,(R Z2484 u108 108),Z3854,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1516,Z2600,(R Z3942 u78 78)⟩,⟨Z687,(R u101 (R u65 Z1704 65) 101),(R u120 Z2838 120),(R Z4036 u90 90)⟩,⟨Z988,(R u101 Z1998 101),(R u121 Z3144 121),Z4139⟩,⟨Z1190,(R Z2354 u42 42),Z3488,Z1190⟩⟩,⟨⟨(R u100 Z174 100),Z1561,Z2651,(R Z3962 u79 79)⟩,⟨(R u76 Z821 76),(R u100 Z1801 100),(R u120 Z2907 120),Z4057⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u100 Z2050 100),Z3231,Z4160⟩,⟨Z1225,Z2390,Z3613,Z1225⟩⟩,⟨⟨Z401,Z1592,(R u120 Z2691 120),Z3982⟩,⟨Z899,(R u101 Z1889 101),(R u121 Z2939 121),Z4077⟩,⟨(R u21 Z1085 21),(R (R Z2191 u59 59) u171 171),Z3293,(R u21 Z1085 21)⟩,⟨Z1341,(R Z2434 u79 79),Z3746,Z1341⟩⟩,⟨⟨(R u76 Z547 76),Z1640,(R Z2776 u56 56),(R Z4017 u90 90)⟩,⟨Z956,(R u101 Z1933 101),(R u121 Z3041 121),Z4100⟩,⟨(R u21 Z1133 21),(R u101 Z2304 101),Z3313,(R u21 Z1133 21)⟩,⟨(R u85 Z1478 85),Z2488,(R Z3897 u79 79),(R u85 Z1478 85)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1520,(R (R Z2615 u59 59) u179 179),(R Z3946 u78 78)⟩,⟨Z777,(R u100 Z1750 100),(R u120 Z2842 120),(R Z4042 u90 90)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2011,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4143⟩,⟨Z1199,(R u106 Z2366 106),Z3506,Z1199⟩⟩,⟨⟨(R u76 Z184 76),Z1566,(R u100 Z2676 100),(R Z3966 u79 79)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1817,(R u120 Z2911 120),Z4062⟩,⟨(R u85 Z1064 85),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4167⟩,⟨Z1229,Z2399,Z3649,Z1229⟩⟩,⟨⟨Z405,Z1606,(R u37 (R u21 Z2710 21) 37),Z3988⟩,⟨Z922,(R u101 Z1896 101),(R u121 Z2943 121),Z4085⟩,⟨(R u85 Z1105 85),(R (R Z2196 u59 59) u171 171),(R u120 Z3298 120),(R u85 Z1105 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2457 u176 176),Z3814,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),(R Z1654 u92 92),(R u120 Z2793 120),Z4021⟩,⟨Z967,Z1958,(R (R (R Z3102 u92 92) u108 108) u122 122),Z4125⟩,⟨(R u21 Z1144 21),(R u101 Z2317 101),Z3322,(R u21 Z1144 21)⟩,⟨Z1496,Z2541,Z3902,Z1496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1507,(R (R Z2567 u58 58) u178 178),Z3910⟩,⟨Z622,(R u37 (R u1 Z1666 1) 37),Z2804,Z4028⟩,⟨Z972,(R u37 Z1970 37),(R u57 Z3112 57),Z4131⟩,⟨(R u85 Z1167 85),Z2333,Z3328,(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1547 u78 78) u90 90),Z2642,(R Z3953 u78 78)⟩,⟨Z786,Z1785,(R u120 Z2889 120),(R Z4048 u90 90)⟩,⟨(R Z1036 u92 92),(R u120 (R u100 Z2043 100) 120),Z3204,Z4149⟩,⟨(R u120 Z1217 120),Z2382,Z3524,(R u120 Z1217 120)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u78 78),Z1573,(R u100 Z2683 100),(R Z3973 u79 79)⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u100 Z1868 100) u108 108),(R u57 Z2927 57),Z4069⟩,⟨(R u85 Z1073 85),(R u121 (R u106 Z2096 106) 121),Z3259,(R u85 Z1073 85)⟩,⟨(R u57 Z1248 57),Z2413,Z3668,(R u57 Z1248 57)⟩⟩,⟨⟨Z529,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 (R u85 Z2742 85) 101),Z4002⟩,⟨Z936,(R u37 Z1906 37),(R u121 Z3028 121),Z4090⟩,⟨(R u85 Z1110 85),(R Z2220 u108 108),(R u120 Z3304 120),(R u85 Z1110 85)⟩,⟨(R Z1390 u92 92),Z2476,Z3823,(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z1513,(R Z2592 u122 122),Z3916⟩,⟨(R (R (R (R Z666 u69 69) u73 73) u78 78) u79 79),(R u101 (R u65 Z1692 65) 101),(R Z2829 u56 56),Z4033⟩,⟨Z983,(R u101 Z1987 101),(R u121 Z3137 121),Z4135⟩,⟨Z1180,Z2345,Z3428,Z1180⟩⟩,⟨⟨Z153,Z1557,Z2646,(R Z3958 u78 78)⟩,⟨Z793,(R u100 Z1798 100),(R u120 Z2903 120),Z4052⟩,⟨(R Z1040 u92 92),(R u120 Z2047 120),(R Z3209 u122 122),Z4157⟩,⟨Z1222,Z2387,Z3560,Z1222⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z1584,(R u100 Z2687 100),(R Z3978 u79 79)⟩,⟨Z896,(R u37 Z1875 37),(R u121 Z2936 121),Z4073⟩,⟨(R u21 Z1080 21),Z2170,Z3263,(R u21 Z1080 21)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2425,Z3692,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z533 u12 12),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2770,Z4012⟩,⟨Z945,(R u37 Z1911 37),(R u121 Z3038 121),Z4097⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),(R u120 Z3308 120),(R u21 Z1130 21)⟩,⟨(R u21 Z1449 21),Z2485,Z3866,(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1517,Z2606,(R Z3943 u78 78)⟩,⟨Z730,Z1712,(R u120 Z2839 120),(R Z4037 u90 90)⟩,⟨Z989,(R u101 Z1999 101),Z3158,Z4140⟩,⟨Z1193,(R u106 Z2356 106),Z3491,Z1193⟩⟩,⟨⟨(R u76 Z175 76),Z1562,Z2656,(R Z3963 u79 79)⟩,⟨(R u76 Z822 76),Z1808,(R u120 Z2908 120),Z4058⟩,⟨(R u85 Z1060 85),(R u120 Z2051 120),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4161⟩,⟨(R u120 Z1226 120),Z2392,Z3635,(R u120 Z1226 120)⟩⟩,⟨⟨Z402,Z1597,(R u120 (R u100 Z2692 100) 120),(R Z3983 u90 90)⟩,⟨Z901,(R u101 Z1890 101),(R u121 Z2940 121),Z4078⟩,⟨(R Z1102 u150 150),(R (R Z2193 u59 59) u171 171),Z3294,(R Z1102 u150 150)⟩,⟨Z1358,Z2435,Z3747,Z1358⟩⟩,⟨⟨(R u76 Z548 76),Z1641,(R Z2777 u56 56),Z4018⟩,⟨Z957,(R u101 Z1934 101),Z3052,Z4101⟩,⟨(R u21 Z1141 21),(R u101 Z2310 101),Z3317,(R u21 Z1141 21)⟩,⟨(R u85 Z1481 85),(R u57 Z2490 57),Z3899,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1524,(R (R Z2616 u59 59) u179 179),(R Z3947 u78 78)⟩,⟨Z779,(R u106 (R u100 Z1752 100) 106),Z2849,(R Z4043 u90 90)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2020,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4145⟩,⟨(R Z1205 u56 56),(R u106 Z2367 106),Z3517,(R Z1205 u56 56)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1569,(R u120 Z2678 120),(R Z3967 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1856 100),(R u57 Z2923 57),Z4063⟩,⟨(R u85 Z1065 85),(R u120 Z2057 120),(R (R Z3237 u59 59) u191 191),(R u85 Z1065 85)⟩,⟨Z1235,Z2400,Z3661,Z1235⟩⟩,⟨⟨(R u1 Z420 1),Z1608,(R u37 (R u21 Z2716 21) 37),Z3991⟩,⟨(R (R Z930 u66 66) u90 90),(R u101 Z1898 101),(R u121 Z2944 121),Z4086⟩,⟨(R u85 Z1106 85),Z2214,(R u120 Z3299 120),(R u85 Z1106 85)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2458 u64 64) u176 176),Z3816,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u76 Z596 76),(R Z1655 u92 92),(R u120 Z2794 120),Z4024⟩,⟨Z968,(R u37 Z1959 37),(R (R (R Z3104 u92 92) u108 108) u122 122),Z4126⟩,⟨(R Z1154 u151 151),(R u101 Z2322 101),Z3323,(R Z1154 u151 151)⟩,⟨Z1500,(R (R Z2562 u58 58) u178 178),Z3904,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z1510,(R Z2588 u122 122),Z3911⟩,⟨(R Z639 u5 5),(R u37 (R u1 Z1672 1) 37),Z2806,Z4029⟩,⟨Z979,(R u37 Z1972 37),(R u57 Z3117 57),Z4132⟩,⟨(R u85 Z1168 85),Z2339,Z3351,(R u85 Z1168 85)⟩⟩,⟨⟨Z139,(R (R Z1551 u78 78) u90 90),Z2643,(R Z3954 u78 78)⟩,⟨Z787,(R Z1788 u36 36),(R u120 Z2891 120),(R Z4049 u90 90)⟩,⟨(R Z1037 u92 92),(R u100 Z2044 100),(R Z3205 u122 122),Z4151⟩,⟨(R u120 Z1218 120),Z2383,Z3525,(R u120 Z1218 120)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u78 78),Z1574,(R u120 Z2684 120),(R Z3974 u79 79)⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u100 Z1869 100) u108 108),(R u57 Z2928 57),Z4070⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2102 121),Z3260,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1256,Z2414,Z3670,Z1256⟩⟩,⟨⟨Z530,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u101 (R u85 Z2745 85) 101),Z4004⟩,⟨Z941,(R u37 Z1907 37),(R u121 Z3029 121),Z4092⟩,⟨(R u85 Z1111 85),(R Z2221 u108 108),(R u120 Z3305 120),(R u85 Z1111 85)⟩,⟨(R Z1391 u92 92),(R Z2482 u108 108),Z3824,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1514,(R Z2593 u122 122),Z3917⟩,⟨(R (R (R Z669 u69 69) u73 73) u78 78),(R u101 (R u65 Z1698 65) 101),(R Z2830 u56 56),(R Z4034 u90 90)⟩,⟨Z984,(R u101 Z1995 101),(R u121 Z3138 121),Z4136⟩,⟨Z1182,Z2349,Z3445,Z1182⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1559,Z2647,(R Z3959 u78 78)⟩,⟨Z797,(R u100 Z1799 100),(R u120 Z2905 120),Z4055⟩,⟨(R Z1041 u92 92),(R u100 Z2048 100),(R Z3210 u122 122),Z4158⟩,⟨(R u120 Z1223 120),Z2388,Z3602,(R u120 Z1223 120)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z1586,(R u100 Z2689 100),(R Z3979 u79 79)⟩,⟨Z897,(R u37 Z1879 37),(R u121 Z2937 121),Z4074⟩,⟨(R u21 Z1081 21),Z2179,Z3291,(R u21 Z1081 21)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2430 u79 79),Z3694,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z534 u12 12),Z1634,Z2771,Z4014⟩,⟨Z946,(R u37 Z1913 37),(R u121 Z3039 121),Z4098⟩,⟨(R u21 Z1131 21),(R u37 Z2281 37),Z3309,(R u21 Z1131 21)⟩,⟨(R Z1470 u157 157),(R Z2486 u108 108),Z3868,(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1518,Z2610,(R (R Z3944 u78 78) u90 90)⟩,⟨(R Z745 u143 143),(R (R Z1734 u36 36) u42 42),(R u120 Z2840 120),(R Z4040 u90 90)⟩,⟨Z990,(R u101 Z2000 101),Z3178,Z4141⟩,⟨Z1194,Z2358,Z3500,Z1194⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1563,Z2662,(R (R Z3964 u79 79) u90 90)⟩,⟨Z823,Z1809,(R u120 Z2909 120),Z4059⟩,⟨(R u85 Z1061 85),(R u120 Z2053 120),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4165⟩,⟨(R u120 Z1227 120),Z2394,Z3637,(R u120 Z1227 120)⟩⟩,⟨⟨Z403,(R Z1603 u79 79),(R u100 Z2693 100),(R Z3984 u90 90)⟩,⟨Z903,(R u101 Z1892 101),(R u121 Z2941 121),Z4083⟩,⟨(R u85 Z1103 85),(R (R Z2194 u59 59) u171 171),(R u120 Z3295 120),(R u85 Z1103 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2448,Z3756,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z558,Z1646,(R u120 Z2790 120),Z4019⟩,⟨Z959,(R u101 Z1936 101),(R (R Z3099 u108 108) u122 122),Z4102⟩,⟨(R u21 Z1142 21),(R u101 Z2311 101),Z3318,(R u21 Z1142 21)⟩,⟨(R u85 Z1490 85),(R u121 Z2516 121),Z3900,(R u85 Z1490 85)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1525,(R (R Z2618 u59 59) u179 179),(R Z3948 u78 78)⟩,⟨Z780,(R u106 Z1755 106),Z2850,(R Z4044 u90 90)⟩,⟨Z1016,Z2026,(R (R Z3183 u58 58) u190 190),Z4146⟩,⟨Z1213,Z2369,Z3519,Z1213⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z1570,(R u120 (R u100 Z2679 100) 120),(R Z3968 u79 79)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1857 100),(R u57 Z2924 57),Z4064⟩,⟨(R u85 Z1066 85),(R u57 Z2076 57),Z3247,(R u85 Z1066 85)⟩,⟨(R u57 Z1239 57),Z2401,Z3663,(R u57 Z1239 57)⟩⟩,⟨⟨Z512,Z1609,(R u37 (R u21 Z2719 21) 37),Z3992⟩,⟨(R Z932 u66 66),(R u101 Z1901 101),(R (R u121 Z2945 121) u122 122),Z4087⟩,⟨(R u85 Z1107 85),(R Z2217 u108 108),Z3300,(R u85 Z1107 85)⟩,⟨Z1384,(R (R Z2459 u64 64) u176 176),Z3817,Z1384⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),(R Z1657 u92 92),(R u120 Z2795 120),Z4025⟩,⟨Z969,(R u37 Z1960 37),Z3105,Z4127⟩,⟨(R u85 Z1156 85),Z2325,Z3325,(R u85 Z1156 85)⟩,⟨Z1501,(R (R Z2563 u58 58) u178 178),Z3905,Z1501⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
