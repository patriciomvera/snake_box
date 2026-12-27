import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2614024 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 1387141674136125476) (lf 9445746397716005191888) (lf 116558702215196)) (node (lf 15944596496389) (lf 140200686117051) (lf 679987) (lf 15944596496389)) (node (lf 85837127663781805736280084) (lf 7449862223) (lf 3252619) (lf 85837127663781805736280084)) (node (lf 10920940888539839889416) (lf 1810525) (lf 3424599) (lf 10920940888539839889416))) (node (node (lf 13221666949) (lf 12752044182) (lf 13208364209916567142438) (lf 126456722931776)) (node (lf 86321931657349) (lf 141300197744801) (lf 8523833403) (lf 86321931657349)) (node (lf 6509830169) (lf 1728595) (lf 3522841) (lf 6509830169)) (node (lf 3288703013) (lf 105180088500219139439820828) (lf 3424615) (lf 3288703013))) (node (node (lf 1122313) (lf 68723839311925) (lf 8389500973) (lf 139652339056726)) (node (lf 47830433718279) (lf 56630687883271) (lf 1153060609606910172) (lf 47830433718279)) (node (lf 123705863938193) (lf 117112149942421) (lf 3375413) (lf 123705863938193)) (node (lf 12819226791) (lf 69825498701915) (lf 3375485) (lf 12819226791))) (node (node (lf 113261375774854) (lf 106115557073053) (lf 131407076245678) (lf 113261375774854)) (node (lf 1261025489527685128) (lf 6241755205) (lf 1153061709118423230) (lf 1261025489527685128)) (node (lf 12148121765) (lf 999917878962176198) (lf 3211591) (lf 12148121765)) (node (lf 106114751766673) (lf 140202833862871) (lf 105562780467216) (lf 106114751766673)))) (node (node (node (lf 9798992004) (lf 1387141674136010772) (lf 15906709701) (lf 139648446742556)) (node (lf 46730922074117) (lf 17114325179) (lf 1728691) (lf 46730922074117)) (node (lf 8117414155484147122316) (lf 14027448463) (lf 3350935) (lf 8117414155484147122316)) (node (lf 792726454291169416) (lf 68725718605909) (lf 3178845) (lf 792726454291169416))) (node (node (lf 1543626759) (lf 12685107379) (lf 131407143297191) (lf 1753174)) (node (lf 117110136316053) (lf 1153027620231151792) (lf 17114816731) (lf 117110136316053)) (node (lf 35736342732825) (lf 5839151123) (lf 3359007) (lf 35736342732825)) (node (lf 12684992677) (lf 139103322218709) (lf 3309933) (lf 12684992677))) (node (node (lf 92918464454791) (lf 33538661785629) (lf 15906480301) (lf 138553901154406)) (node (lf 10268893319) (lf 127007486173319) (lf 1153060608667254972) (lf 10268893319)) (node (lf 123708011454609) (lf 990909030104334484) (lf 3522869) (lf 123708011454609)) (node (lf 16040452239) (lf 6510338135) (lf 3506557) (lf 16040452239))) (node (node (lf 7674638256168252833928) (lf 139100905971885) (lf 7315726417) (lf 7674638256168252833928)) (node (lf 119307817394325) (lf 14027432077) (lf 141304359002305) (lf 119307817394325)) (node (lf 1368103) (lf 999917328870719638) (lf 3195211) (lf 1368103)) (node (lf 1466419) (lf 1144037465621479630) (lf 92369177608216) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 99517749035156) (lf 129757943185604) (lf 117659019165736)) (node (lf 46732801122309) (lf 1441187619047702576) (lf 2097368) (lf 46732801122309)) (node (lf 10551960982613844508686) (lf 16040845519) (lf 3547567) (lf 10551960982613844508686)) (node (lf 1044931881915941000) (lf 53332555767837) (lf 3375457) (lf 1044931881915941000))) (node (node (lf 11208302727) (lf 1548349) (lf 1908841) (lf 2080894)) (node (lf 117110136283269) (lf 1613893) (lf 68727732019261) (lf 117110136283269)) (node (lf 35736342700049) (lf 14698602707) (lf 3408169) (lf 35736342700049)) (node (lf 8707709976289488437388) (lf 121510330736797) (lf 3441009) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 106115557187741) (lf 8523735143) (lf 92919001325701)) (node (lf 14429642887) (lf 181425459019852) (lf 1720444884831944766) (lf 14429642887)) (node (lf 29139809902597) (lf 1540282755446358038) (lf 3408193) (lf 29139809902597)) (node (lf 4362477613) (lf 69825364451415) (lf 3408255) (lf 4362477613))) (node (node (lf 14161191059) (lf 9298023808194401632412) (lf 1657385143260282928) (lf 14161191059)) (node (lf 972861642219094152) (lf 15906611405) (lf 17249050849) (lf 972861642219094152)) (node (lf 127005338443943) (lf 14564384921) (lf 3342667) (lf 127005338443943)) (node (lf 12550840499) (lf 1585320401457348640) (lf 123155503644696) (lf 12550840499)))) (node (node (node (lf 11074084997) (lf 12013854871) (lf 1892455) (lf 1572928)) (node (lf 117108257235091) (lf 1441187618913386528) (lf 8523849851) (lf 117108257235091)) (node (lf 4362346525) (lf 6510223437) (lf 3408153) (lf 4362346525)) (node (lf 1532077) (lf 68725718556749) (lf 3490145) (lf 1532077))) (node (node (lf 11208417415) (lf 68723570860085) (lf 15638257833) (lf 139652204838996)) (node (lf 1677910035) (lf 14295801989) (lf 1711436586065559612) (lf 1677910035)) (node (lf 88521223381137) (lf 1531274456545771588) (lf 3244331) (lf 88521223381137)) (node (lf 91277957943850287122137102) (lf 8265136760400524181660) (lf 3252619) (lf 91277957943850287122137102))) (node (node (lf 86321394720901) (lf 139100906021021) (lf 8523735087) (lf 86321394720901)) (node (lf 18143619751945) (lf 14631420108) (lf 140204578824415) (lf 18143619751945)) (node (lf 11611218085) (lf 119311441748119) (lf 3522881) (lf 11611218085)) (node (lf 106114751783081) (lf 8523604047) (lf 3539327) (lf 106114751783081))) (node (node (lf 29138736029715) (lf 4362592303) (lf 1007699) (lf 29138736029715)) (node (lf 10404369013426366930962) (lf 7449747535) (lf 1157564759124213952) (lf 10404369013426366930962)) (node (lf 15503515783) (lf 15101272217) (lf 3490133) (lf 15503515783)) (node (lf 1482805) (lf 123710025179297) (lf 92369446043676) (lf 1482805))))) (node (node (node (node (lf 1106053) (lf 1387141674136125460) (lf 9445746397716005191840) (lf 123155772080156)) (node (lf 29139004497941) (lf 12953575599) (lf 2056403) (lf 29139004497941)) (node (lf 103914654638229) (lf 14027448519) (lf 3260675) (lf 103914654638229)) (node (lf 10920940892388331929608) (lf 53332555817045) (lf 3473751) (lf 10920940892388331929608))) (node (node (lf 13221798021) (lf 104465551376534) (lf 131407277777063) (lf 138551351017536)) (node (lf 99516339658901) (lf 141300197728433) (lf 17114833147) (lf 99516339658901)) (node (lf 4362346513) (lf 5839167571) (lf 3244315) (lf 4362346513)) (node (lf 11879686309) (lf 105181121517887267174711324) (lf 3457383) (lf 11879686309))) (node (node (lf 22541666164743) (lf 35738221912093) (lf 1639378441399271468) (lf 126458870415456)) (node (lf 5838659603) (lf 1468220762757849094) (lf 1153060609606910140) (lf 5838659603)) (node (lf 123708011454621) (lf 990910679573217476) (lf 3391797) (lf 123708011454621)) (node (lf 11745419407) (lf 6510338139) (lf 3391869) (lf 11745419407))) (node (node (lf 6493974569610265067656) (lf 139101174472877) (lf 139654017433774) (lf 6493974569610265067656)) (node (lf 1261025489527668744) (lf 7315497029) (lf 1153061708313116862) (lf 1261025489527668744)) (node (lf 11611185285) (lf 999917878962176150) (lf 3227975) (lf 11611185285)) (node (lf 106114751733905) (lf 140202699612375) (lf 1179664) (lf 106114751733905)))) (node (node (node (lf 1409359877) (lf 103915996881045) (lf 15906709669) (lf 98967321215016)) (node (lf 46732801155093) (lf 17114325167) (lf 137454121795762) (lf 46732801155093)) (node (lf 8117414157133615890572) (lf 14966972615) (lf 3416479) (lf 8117414157133615890572)) (node (lf 1044931881915957412) (lf 68725718605853) (lf 3277149) (lf 1044931881915957412))) (node (node (lf 2617434119) (lf 12685107355) (lf 1071984270166999238) (lf 1835104)) (node (lf 99516339626117) (lf 1153027620231151776) (lf 17114816699) (lf 99516339626117)) (node (lf 53328528777241) (lf 14430150867) (lf 3522847) (lf 53328528777241)) (node (lf 15906218149) (lf 123709890928797) (lf 3342701) (lf 15906218149))) (node (node (lf 92919001325703) (lf 68723570810925) (lf 139104127393965) (lf 139653412798566)) (node (lf 118207768879239) (lf 127008023044231) (lf 2089087) (lf 118207768879239)) (node (lf 1008911880453062800) (lf 990910679573102740) (lf 3391803) (lf 1008911880453062800)) (node (lf 1450033) (lf 69825498701903) (lf 3539325) (lf 1450033))) (node (node (lf 1204243) (lf 139100905971869) (lf 7047094321) (lf 1204243)) (node (lf 119307280490633) (lf 14832738501) (lf 17249067233) (lf 119307280490633)) (node (lf 56628003282983) (lf 14564384981) (lf 3244363) (lf 56628003282983)) (node (lf 3959857203) (lf 1843297) (lf 98966247473176) (lf 3959857203)))) (node (node (node (lf 4630683653) (lf 846776247694688404) (lf 129757943185572) (lf 123156577386536)) (node (lf 83418980840616371454885892) (lf 1441187619047702560) (lf 1900760) (lf 83418980840616371454885892)) (node (lf 10551960982613844475918) (lf 16040714383) (lf 3383707) (lf 10551960982613844475918)) (node (lf 385069) (lf 68725987057741) (lf 3408225) (lf 385069))) (node (node (lf 13355786375) (lf 35738222026805) (lf 7047274537) (lf 123159530176596)) (node (lf 6641530511650192507012) (lf 178125984538628) (lf 68726792364093) (lf 6641530511650192507012)) (node (lf 53328528744465) (lf 14430134419) (lf 3424553) (lf 53328528744465)) (node (lf 4228259887) (lf 139103053717661) (lf 3457393) (lf 4228259887))) (node (node (lf 92919001391241) (lf 139101174472891) (lf 7449927759) (lf 92919001391241)) (node (lf 963853893275631750) (lf 1695949) (lf 1720444884026638398) (lf 963853893275631750)) (node (lf 29140078338053) (lf 1540278906820018198) (lf 3440961) (lf 29140078338053)) (node (lf 4362477609) (lf 6376087639) (lf 3441023) (lf 4362477609))) (node (node (lf 14161207443) (lf 1564735) (lf 1657385142991847472) (lf 14161207443)) (node (lf 972865490711134344) (lf 15906480269) (lf 17249050817) (lf 972865490711134344)) (node (lf 11342766215) (lf 15101272277) (lf 3375445) (lf 11342766215)) (node (lf 12148170899) (lf 12986944728738600452128) (lf 126454038577176) (lf 12148170899)))) (node (node (node (lf 13221568645) (lf 12752142502) (lf 57731273252903) (lf 116561118134336)) (node (lf 99516339626131) (lf 106115691421873) (lf 8389615707) (lf 99516339626131)) (node (lf 6509830173) (lf 6510223377) (lf 3424537) (lf 6509830173)) (node (lf 1532079) (lf 51132995575837) (lf 3514795) (lf 1532079))) (node (node (lf 13355901063) (lf 68723570860061) (lf 1908905) (lf 123159664394326)) (node (lf 47830433718291) (lf 116561924366468) (lf 1711436585126035516) (lf 47830433718291)) (node (lf 106113677893785) (lf 1531274456545771540) (lf 3309867) (lf 106113677893785)) (node (lf 11879702695) (lf 9298167940976811278492) (lf 3449251) (lf 11879702695))) (node (node (lf 95118293082253) (lf 106115557138605) (lf 140203773452495) (lf 95118293082253)) (node (lf 10330320810210796666888) (lf 5436448837) (lf 140204578824383) (lf 10330320810210796666888)) (node (lf 99517145063557) (lf 122610110881991) (lf 3547567) (lf 99517145063557)) (node (lf 106114751783057) (lf 123710025195735) (lf 83572547584016) (lf 106114751783057))) (node (node (lf 46730922074131) (lf 69823350956079) (lf 1007667) (lf 46730922074131)) (node (lf 119859250946194) (lf 5436465167) (lf 3162371) (lf 119859250946194)) (node (lf 1035923583082487942) (lf 1008925627905638552) (lf 3539285) (lf 1035923583082487942)) (node (lf 33538661834773) (lf 141302345490593) (lf 98966515908636) (lf 33538661834773))))) (node (node (node (node (lf 1204357) (lf 1387137825643986964) (lf 9445746396616225063072) (lf 126454307012636)) (node (lf 46731190542357) (lf 17114341567) (lf 2056371) (lf 46731190542357)) (node (lf 8117288054694580748428) (lf 14966989007) (lf 3293443) (lf 8117288054694580748428)) (node (lf 10920940892388331913224) (lf 68725987057755) (lf 3490135) (lf 10920940892388331913224))) (node (node (lf 1105927) (lf 94905178124558541550665754) (lf 128108608413863) (lf 139650862661696)) (node (lf 117108525703317) (lf 141300197728417) (lf 16980599003) (lf 117108525703317)) (node (lf 6509830161) (lf 6107603027) (lf 3326235) (lf 6509830161)) (node (lf 12685025453) (lf 139103053766869) (lf 3506535) (lf 12685025453))) (node (node (lf 22541666164741) (lf 68723839311917) (lf 16980484301) (lf 138553498501216)) (node (lf 5838659591) (lf 1468229558850871302) (lf 1153060609606779068) (lf 5838659591)) (node (lf 106113677861009) (lf 990910679573217428) (lf 3424565) (lf 106113677861009)) (node (lf 16040452263) (lf 53332690001999) (lf 3416479) (lf 16040452263))) (node (node (lf 7674638247921714299016) (lf 139101174472861) (lf 7449976913) (lf 7674638247921714299016)) (node (lf 88520954929301) (lf 14027432133) (lf 1148555359906676926) (lf 88520954929301)) (node (lf 12148056197) (lf 972895731106496662) (lf 3342663) (lf 12148056197)) (node (lf 864788446912544936) (lf 140202699579599) (lf 139647641436176) (lf 864788446912544936)))) (node (node (node (lf 2483101701) (lf 103366241173668) (lf 15637979301) (lf 1376296)) (node (lf 29139004465157) (lf 1144019871287689390) (lf 17181769944) (lf 29139004465157)) (node (lf 6375858203) (lf 16040714439) (lf 3449251) (lf 6375858203)) (node (lf 1044928033423917192) (lf 53332555767885) (lf 3293533) (lf 1044928033423917192))) (node (node (lf 4764917767) (lf 16845873339) (lf 1071984270166999206) (lf 1884262)) (node (lf 117108525670533) (lf 1153027620231053472) (lf 1144052860663316666) (lf 117108525670533)) (node (lf 53328528777233) (lf 14698586323) (lf 3309861) (lf 53328528777233)) (node (lf 15906349229) (lf 139103322218653) (lf 3285391) (lf 15906349229))) (node (node (lf 84122371432581) (lf 68723570810909) (lf 138554371571884) (lf 139654889193596)) (node (lf 14429659287) (lf 117661570228358) (lf 1720444884832075870) (lf 14429659287)) (node (lf 1351717) (lf 1761367) (lf 3350935) (lf 1351717)) (node (lf 3288719401) (lf 6510338127) (lf 3359103) (lf 3288719401))) (node (node (lf 10134659219) (lf 139100905906333) (lf 1657385143260479568) (lf 10134659219)) (node (lf 720660063086346376) (lf 15906480325) (lf 17249067201) (lf 720660063086346376)) (node (lf 56627600613383) (lf 119311441764505) (lf 3260747) (lf 56627600613383)) (node (lf 3557187603) (lf 53332555735073) (lf 1245208) (lf 3557187603)))) (node (node (node (lf 4630814725) (lf 103366241058964) (lf 127558517031076) (lf 1474612)) (node (lf 86321931657363) (lf 11806208975238779502624) (lf 17181769944) (lf 86321931657363)) (node (lf 1318945) (lf 1712209) (lf 3277077) (lf 1318945)) (node (lf 163831125229612) (lf 53332555702301) (lf 3440993) (lf 163831125229612))) (node (node (lf 11208351879) (lf 35738222026781) (lf 1908967) (lf 126458065109076)) (node (lf 7822122132367603810436) (lf 14295867589) (lf 1711436586065690716) (lf 7822122132367603810436)) (node (lf 53330676293657) (lf 981902380739747986) (lf 3457321) (lf 53330676293657)) (node (lf 3288719375) (lf 139103053652125) (lf 3482023) (lf 3288719375))) (node (node (lf 684626317392527492) (lf 103916399665309) (lf 7449927727) (lf 684626317392527492)) (node (lf 1253401) (lf 1794253) (lf 141304358887615) (lf 1253401)) (node (lf 1315075283132653572) (lf 1540282755446259734) (lf 3473729) (lf 1315075283132653572)) (node (lf 3288670225) (lf 6376054863) (lf 3473791) (lf 3288670225))) (node (node (lf 1220629) (lf 4362592315) (lf 1657384043480219696) (lf 1220629)) (node (lf 972865490711117960) (lf 1695823) (lf 141304224555201) (lf 972865490711117960)) (node (lf 15503532199) (lf 123709622493337) (lf 3391829) (lf 15503532199)) (node (lf 1532083) (lf 1585320401457250336) (lf 138548666662936) (lf 1532083)))) (node (node (node (lf 13221601413) (lf 12752142486) (lf 13208364209916567371846) (lf 117660629778496)) (node (lf 117108525670547) (lf 141300197744829) (lf 8389615675) (lf 117108525670547)) (node (lf 2214797329) (lf 123709085556881) (lf 3473689) (lf 2214797329)) (node (lf 12483674284) (lf 68725718556701) (lf 3539297) (lf 12483674284))) (node (node (lf 13356032135) (lf 35738221977645) (lf 1941613) (lf 126458199326806)) (node (lf 1677910023) (lf 1630279) (lf 141304224768237) (lf 1677910023)) (node (lf 123705863938201) (lf 1531270608053633044) (lf 3326251) (lf 123705863938201)) (node (lf 12819243183) (lf 1826911) (lf 3187075) (lf 12819243183))) (node (node (lf 918828892453707908) (lf 106115557138589) (lf 140203773452463) (lf 918828892453707908)) (node (lf 1261025489527685140) (lf 6241787981) (lf 1153061709118554334) (lf 1261025489527685140)) (node (lf 12148088997) (lf 122610110881943) (lf 3178821) (lf 12148088997)) (node (lf 106114751766697) (lf 140202833862875) (lf 85771570872336) (lf 106114751766697))) (node (node (lf 29139004465171) (lf 8523358271) (lf 811091) (lf 29139004465171)) (node (lf 1286173) (lf 6375989319) (lf 3187075) (lf 1286173)) (node (lf 1384489) (lf 6241869851) (lf 3359063) (lf 1384489)) (node (lf 29140480991253) (lf 141302345474265) (lf 105563585773596) (lf 29140480991253))))) (node (node (node (node (lf 1204359) (lf 11363464594523139899412) (lf 1892579) (lf 138548935098396)) (node (lf 29138736029701) (lf 140200686117039) (lf 1859763) (lf 29138736029701)) (node (lf 8117414157133615939724) (lf 16040730831) (lf 3326211) (lf 8117414157133615939724)) (node (lf 128104447402121) (lf 53332555816989) (lf 3539287) (lf 128104447402121))) (node (node (lf 1543577607) (lf 12819341499) (lf 127008828350631) (lf 1736788)) (node (lf 99516071190661) (lf 869299194305052832) (lf 16980598971) (lf 99516071190661)) (node (lf 6510092321) (lf 6107619411) (lf 3522845) (lf 6510092321)) (node (lf 15906250925) (lf 139103053766813) (lf 3539303) (lf 15906250925))) (node (node (lf 22541666230281) (lf 68723839311901) (lf 16980484269) (lf 139653010145376)) (node (lf 10268893331) (lf 127008023109831) (lf 1139548160517701820) (lf 10268893331)) (node (lf 123708011454617) (lf 972894631594852500) (lf 3506485) (lf 123708011454617)) (node (lf 16040583343) (lf 69825498701911) (lf 3441021) (lf 16040583343))) (node (node (lf 7674638256168252850312) (lf 103915996946589) (lf 7449944145) (lf 7674638256168252850312)) (node (lf 119307817394327) (lf 15906513101) (lf 17249067261) (lf 119307817394327)) (node (lf 810742502202318980) (lf 999917878962077846) (lf 3162443) (lf 810742502202318980)) (node (lf 797232803100295312) (lf 1008928926708973774) (lf 85772107743256) (lf 797232803100295312)))) (node (node (node (lf 4630585349) (lf 103366241173652) (lf 15906414757) (lf 116559507521576)) (node (lf 46732801187861) (lf 1581121) (lf 2097384) (lf 46732801187861)) (node (lf 10551960982613844508694) (lf 13893165199) (lf 3514795) (lf 10551960982613844508694)) (node (lf 1044931881915957384) (lf 68725987057749) (lf 3318163) (lf 1044931881915957384))) (node (node (lf 10134560903) (lf 16845889723) (lf 1044962122311188646) (lf 2064508)) (node (lf 117110136348821) (lf 1153027620096835744) (lf 2072701) (lf 117110136348821)) (node (lf 53330676293661) (lf 14295916691) (lf 3375401) (lf 53330676293661)) (node (lf 15906218125) (lf 139103053717709) (lf 3375473) (lf 15906218125))) (node (node (lf 92918464454789) (lf 106115557187765) (lf 1957999) (lf 92918464454789)) (node (lf 14429642899) (lf 126457663250566) (lf 1720444884832075838) (lf 14429642899)) (node (lf 29140078370853) (lf 1540282755446358086) (lf 3375425) (lf 29140078370853)) (node (lf 4362477615) (lf 8523620447) (lf 3383707) (lf 4362477615))) (node (node (lf 10403094675) (lf 7084401006900703232156) (lf 1657385143260479536) (lf 10403094675)) (node (lf 972865490711134356) (lf 13758931085) (lf 141304358772929) (lf 972865490711134356)) (node (lf 11745435815) (lf 15101272279) (lf 3293515) (lf 11745435815)) (node (lf 1482931) (lf 1585320401457348688) (lf 116558433779736) (lf 1482931)))) (node (node (node (lf 10000343173) (lf 12819259543) (lf 129757942939812) (lf 123157382692916)) (node (lf 99516071190675) (lf 1441187619047604256) (lf 2056315) (lf 99516071190675)) (node (lf 2214830105) (lf 6510223439) (lf 3375385) (lf 2214830105)) (node (lf 1433773) (lf 68725987057693) (lf 3473761) (lf 1433773))) (node (node (lf 13355835527) (lf 68723839311931) (lf 15638257833) (lf 138552693194836)) (node (lf 1237015) (lf 13758931077) (lf 1711436586065690684) (lf 1237015)) (node (lf 53330676293649) (lf 1744981) (lf 3506473) (lf 53330676293649)) (node (lf 7449468943) (lf 9298167940976811344076) (lf 3539313) (lf 7449468943))) (node (node (lf 756688309476966532) (lf 139100906021045) (lf 8523735119) (lf 756688309476966532)) (node (lf 18143619768341) (lf 1794255) (lf 141304358756543) (lf 18143619768341)) (node (lf 99517413531813) (lf 119311441748167) (lf 3506497) (lf 99517413531813)) (node (lf 4362477585) (lf 8523604055) (lf 3506559) (lf 4362477585))) (node (node (lf 15944596496403) (lf 69823350956091) (lf 1007715) (lf 15944596496403)) (node (lf 3959660571) (lf 5436465223) (lf 17248821441) (lf 3959660571)) (node (lf 15503581351) (lf 14564368537) (lf 3424597) (lf 15503581351)) (node (lf 1466515) (lf 1585320401323032608) (lf 139648178307096) (lf 1466515)))) (node (node (node (lf 11074183301) (lf 11946737814) (lf 13208364209916567371814) (lf 123158187999296)) (node (lf 117110136283283) (lf 141300197744817) (lf 8523833435) (lf 117110136283283)) (node (lf 4362346521) (lf 123159329751244) (lf 3490073) (lf 4362346521)) (node (lf 1417261) (lf 68725718491165) (lf 3359079) (lf 1417261))) (node (node (lf 7305658333200028598407) (lf 35738221977629) (lf 8389501005) (lf 138552827412566)) (node (lf 5838675991) (lf 56630687948871) (lf 141304224653533) (lf 5838675991)) (node (lf 106113677893777) (lf 1531274456545656852) (lf 3457327) (lf 106113677893777)) (node (lf 16040468655) (lf 53332690034775) (lf 3219847) (lf 16040468655))) (node (node (lf 1171471) (lf 139101174472885) (lf 131407143362735) (lf 1171471)) (node (lf 1261021641035644936) (lf 7315529805) (lf 1153061709118554302) (lf 1261021641035644936)) (node (lf 11342749829) (lf 119311441649815) (lf 3342661) (lf 11342749829)) (node (lf 97318390276241) (lf 123710025162959) (lf 92368640737296) (lf 97318390276241))) (node (node (lf 46732801122323) (lf 12953575611) (lf 811059) (lf 46732801122323)) (node (lf 51129237069845) (lf 7449731143) (lf 3227907) (lf 51129237069845)) (node (lf 10920688686960707141640) (lf 14967087323) (lf 3408215) (lf 10920688686960707141640)) (node (lf 33538661720085) (lf 141302345441441) (lf 1277980) (lf 33538661720085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193e15f83c5069d 0x146c2cac5bb0b29 0x194e0f7821c8ca3 0xd4232ac49909a1) (w 0x11e419c46578646 0xa1c0ce4659896a 0x11e426842818502 0x144c2be83548cb7)) (q (w 0x19761e480e10a2e 0x80a32fc3c906a9 0xf941b046618116 0x19962e7857c8cc7) (w 0x164c333c5c50b85 0x19ae1f884b50cd3 0x19b602180450001 0x133a337c4870859))) (q (q (w 0x120c26e467188a2 0x42c11580fa8ce7 0x199428b4105820a 0xd4233ac3510457) (w 0x27400446778902 0x130424183448cf3 0x19f625184c08cf7 0x2233fc3230675)) (q (w 0x1732340c097014e 0x13442e086838b9e 0x1a1624c83d70972 0x197a343c0830405) (w 0x139c33e465f817e 0x1a2e1bb86268d13 0xde4315468d8bda 0x1312348c5ed0d1f)))) (q (q (q (w 0x15ca349c4a309d2 0x154234ac57d0b9e 0x139c31146978b8a 0x13cc312469989da) (w 0x131234cc6990c9a 0x173c2c8469b8946 0xfd434fc5cd0d3b 0x1a8e273848c8d43)) (q (w 0x15d2352c5bb0a89 0x1aa62c986a78b8a 0xd3c34ec69d0af9 0x1ab62cd85988d57) (w 0x1ac61fa86af8aae 0x15da359c6970a85 0x11e426646b58b76 0x1ae625184c28d6f))) (q (q (w 0x67235dc5cf0a9d 0x2a430a41dd83ba 0x16ba35fc6270d7b 0x16441fa46c18b9e) (w 0x14ec2c7856e8d87 0x83a362c19505a2 0x27c00446c783e6 0x654284853c8d93)) (q (w 0xfe0b9803e8a7b 0x672365c26b0989 0x9cc14b46cd894e 0x1b461d983448d9f) (w 0x150a369c1a30339 0x166c2a346d58b8a 0x1b66135820e8daf 0x67236dc16f0441))))) (q (q (q (q (w 0x1aec2e642898512 0xa6236ec2970d77 0x166c2bc46df8d66 0x1b8e273848e8dc3) (w 0x187a372c38f0be9 0x167a373c13d0276 0x127c268459f8b9e 0x1bae244821e8dd3)) (q (w 0x652376c4810679 0x1b042e6453b8a76 0x1b2e1d686ca8d83 0x1b62377c6bb0ce1) (w 0x31c00446d983de 0x99415746f18192 0xb1c31446f38276 0x1b2605886c88deb))) (q (q (w 0x12e237bc2b505b1 0xb9c20846f9872e 0xd0a37dc31f05ca 0x18e237ec2d9056a) (w 0x170a37fc61b09da 0x171429846978d2e 0xbb422645318a86 0x1c0e0e982988e03)) (q (w 0xfc2382c06d0011 0x16ec2c04707824e 0xd3c385c5d30e13 0x1c3e13e82968e1b) (w 0x128c26e4711824e 0x1c562dc84fe8e27 0x113238bc0010a72 0x1c6620884150356)))) (q (q (q (w 0x11340d381ab0321 0x9a6134819c8e37 0x16c438ec5bb0a65 0x95e12b82688e3f) (w 0x1c542b54269841e 0x12b238ac2d10002 0x7dc245821d045e 0x1c8e33484b88e43)) (q (w 0x842392c2b90e31 0xf1c1a7472783de 0x1cae1e783f48e53 0x672396c1610419) (w 0x18212cc25904da 0x1a7c268472f8386 0x9f409383cf07ea 0x141e28485068e63))) (q (q (w 0x64420a81a70e01 0x122a284c15d0826 0x1ab41f7473383ea 0x119426647358bae) (w 0x17042e983ef096a 0x1604289850d0b22 0x166c2c245818afa 0x13f42ae82b28b83)) (q (w 0x1ce616885670e6f 0x672363c09b0d8d 0x23c19d473b83ea 0x111416c473d8722) (w 0x1d0624c84b88e7f 0xfc23a1c66907ed 0x1aa41f846ab8d56 0x14342e384b48e8b)))))) (q (q (q (q (q (w 0xa4a3a3c33b0aee 0xfc23a4c2030d66 0x1a741f8474b8e46 0x1d3e090865f0e9b) (w 0x12321adc35b09b9 0x1094247475186d6 0x1d56255819c8ea7 0x90414c8697096d)) (q (w 0x144c2be865e8eaf 0x197605f865c8eb3 0xfd2290c5110a41 0x2142fd475b8636) (w 0x1d7e35a85c68ebb 0x10f415884b5067e 0xcea3b0c413082a 0x15e43b1c4b908f2))) (q (q (w 0x151c286850f0b8e 0x13fc00045458a8a 0x15dc19d45478a02 0x80c2e384810a1a) (w 0xaa22bcc5450972 0x382154c1c10376 0xa3c27c4765808e 0x22c12085788ecf)) (q (w 0x1dae17184b48ed3 0x1db60bb873b0439 0x2415d82d50e41 0x1c8620884130046) (w 0x14ca3b7c1ef0419 0x122a299c3f70b2a 0x6743b681f5045e 0x7cc004459582ee)))) (q (q (q (w 0x5c60b8819c8ee3 0x6ac3b0808b0c29 0x124c1af87210b2a 0x109c212803d0642) (w 0xcdc24c84cb095e 0xd7c1ab87208ec3 0x12d421e87218926 0xce42bb850d0b8e)) (q (w 0x109c212803d0ec2 0xcdc24c84cb095e 0xd7c1ab85948ec3 0x104420a84930356) (w 0x109c21287610562 0x14442a44761871e 0x1c5e38b81948a93 0x1dc23b0c7610bd9))) (q (q (w 0x1dc610a820f02ca 0xaea3b9c1610edd 0x105400d877585da 0x14260ae85090826) (w 0x1652390c03d0e41 0x5940048333019e 0x1c9a3bbc41502c2 0xac4207833f00ea)) (q (w 0x171c28685770eee 0x109401e843d096a 0x1d8424c838f084e 0x109c21284cb0e42) (w 0x5fa19fc4af066e 0x74c023831b0a66 0x186430681350bc6 0x70e0e181bb00ca))))) (q (q (q (q (w 0x1c8425584ed033a 0x7cc17282ef0916 0x2415d80570666 0x8c0a6815d02c2) (w 0xf40b484110826 0xbcc17381c285cb 0x13b4255844d033a 0x7cc245863102d2)) (q (w 0x59400480570666 0x12bc01e814d02c2 0xaec010872680af 0x142402b841505da) (w 0x80a02bc4af05ca 0xb9623d81c38a8a 0x12ae3b482410116 0x18c427686150c32))) (q (q (w 0x109419f8057071e 0xe3c19b85ed084e 0x14e40ca40578ea6 0x14260ba860c867f) (w 0x672286c56b05a1 0x9540ce424f849e 0x1a5c25d425584ce 0x151623c84b88a67)) (q (w 0x142c2ba85c30672 0x16ce2da85b28aef 0xd6c24645978b2e 0xd6e318862f0946) (w 0x18bc390c4e70c61 0x150c2e285188ec3 0x10943b0835a8ed3 0x2142ff435b8852)))) (q (q (q (w 0x11d428885b68ec3 0x58c00445118ab2 0x8722dbc59503ee 0x122c2538177051a) (w 0x16de27984cb0b6e 0x16da3bbc01f041d 0x1d4c249835f06ae 0x1094213805706b6)) (q (w 0x6a41074357807a 0x1de604582048b6f 0x178a3aec08b0eb9 0x484395477b8636) (w 0x1df6279848e8e57 0xcf23bfc4470825 0x185404584150562 0x1e04135876e8f03))) (q (q (w 0x196c1f883910bfe 0x143c2e685750b32 0x15442ab85130a16 0x9f41e782970a9e) (w 0x1df430c813503a6 0xd6c21384250c1a 0x5d41ab85ed00ae 0x4d409585fc86af)) (q (w 0x143e23d84d086b7 0x22ccc6a70a31 0x18ba27ec4fd09f6 0xcea02bc05706ae) (w 0x124a1abc50b0aea 0x10941f5857586f6 0x16d429a4781866e 0x13ea3c1c51d0a6b))))))) (q (q (q (q (q (q (w 0xfc227dc0010e6e 0x4ac1f847378722 0x1d3e1e4874e8f0b 0x166619d859901b9) (w 0x146a02bc0570f01 0x3742a9851b8b76 0x1c3a3c3c2970f03 0x1d34394478983a6)) (q (w 0x128c26f474d878e 0x1e3619187288f17 0x1e262a787890c19 0x54407187690409) (w 0x13fc000866d010e 0x18540ca85390a02 0xdac3144195826a 0x189a3c7c6270a73))) (q (q (w 0x9ec0ca479180ae 0x1ca432d848104ee 0x30405d857d0b9a 0x17340cf85948b9b) (w 0x15f439483550642 0x109c15e87890a26 0x16560ba860d026a 0x9dc13d823d0329)) (q (w 0xa64021807903f6 0x153c07080dd052e 0xd542be85130a2e 0x18340e98595016e) (w 0x5d415e81350c2a 0x67425e8732832b 0x1656279861883f7 0xf3c1b58629032a)))) (q (q (q (w 0x124c2f687530f22 0xf243204195884a 0x139c0ca86308b9b 0x7bc13441958ea6) (w 0xf4364817704d3 0x220cac791032a 0x1e26245832f02ca 0x1e223c9c2b90829)) (q (w 0x83c0d4819d045a 0x1b240bb81ef0e4e 0x15c3138427007a 0xa643ac854e80af) (w 0x1b2609a824103a6 0x12e23c4c3c907e9 0x150c2e1820308f6 0x1b5c101450b8a16))) (q (q (w 0x1a741fa45438a3e 0x1d3c37a45c386aa 0x1e406e46d7857a 0x144c27f85170cda) (w 0x19742b5857d0a02 0x183437a82d10cbe 0xaf436b8393070a 0x2fc37a44ff85ea)) (q (w 0xdac166812109fe 0x17b4212803d0926 0x65431781750f22 0x13fe15c834a832b) (w 0x122a280c36b0925 0x1852289c32f03ee 0x124a02bc057032a 0x15c212819586ee))))) (q (q (q (q (w 0x122c06383348ad7 0x674113822d0ca6 0x5dc393820f0352 0xb5c30a868103de) (w 0xf42498371059a 0x15ac02b8427084a 0x19761b884928ad7 0x7ea336c057084a)) (q (w 0x14209877f066a 0x122a0fdc2bb0046 0x59c0fa8005066a 0x105425e8447033a) (w 0x7e431781fb0822 0xb3416b82d302ee 0x5d4213866d007a 0x109424784250ad6))) (q (q (w 0x7ee02b8425032a 0x19c03182e9063d 0x109e2e7852e85d3 0x70e126808f0385) (w 0xe3c24c85810f19 0x15ae19583628a5f 0x1606220824b096d 0x7ec15e852f0c4d)) (q (w 0x15c2128195079e 0x15c212865d0c52 0xf2409386aa8a5f 0x14be29786308cdb) (w 0xaf4191866d0c31 0x7ec1c7852f09da 0x1a2c24941fb8c52 0x19740fd8057084a)))) (q (q (q (w 0x93a02bc057084a 0x6a413841fb84b6 0x9c60b28210849f 0x73426686c108dd) (w 0x15c3a9442588b2 0x14be38f818280af 0x18c427580570c55 0x1e0414c466d8ea6)) (q (w 0x1b5e19583468d03 0x13420e1c39d0385 0x12e237ac3d704fa 0xe7433f871f8ebe) (w 0x107233fc24d011e 0x76c0fd474f88fa 0xa023a9c2ad0556 0x1e3615582af03c2))) (q (q (w 0x1c7e1ce871f0675 0x114426647918932 0x1e5e1ce833a8f2b 0x13343ccc6c108e5) (w 0x1e761b984908f37 0x1e7e0cb81990519 0x1e8621a8407085d 0x1e8e13f82830339)) (q (w 0x1e96002800301a5 0xaac0df81a503cd 0x1ddc3b747a7855a 0x33c004477783de) (w 0x109e213857c8f53 0x15f632b86950675 0x169234ac0470bc5 0x16162c284210b36)))))) (q (q (q (q (q (w 0x6722d2c435091d 0x87a128c25104c2 0x118a3d5c03b007a 0x101c21647ad861a) (w 0x1ec601880f28f5f 0xab4157828304a1 0x11442c2834e8f67 0x1ed623b841c8b0b)) (q (w 0x168a3cdc4990f35 0x10341a345a38b6a 0x137c211821a8f6f 0xf5c3264423850a) (w 0x5c077463f8c7e 0x10d424947b981e6 0x83c113824e8f77 0x6ec156424f8422))) (q (q (w 0x1efe242820e8f7b 0x86a3e0c27f0339 0x114431a47c3850a 0x1b4e0de86d28f8b) (w 0x8423e3c4870419 0x6fc26f47c9890e 0x1723e5c281055a 0x141c00047cd85e6)) (q (w 0xa0c3de821a8a0f 0xa36113828c8f9f 0xa22342c27d0d09 0x71410d42898516) (w 0x128c14584df0fa3 0x194c0e0821e8fa7 0x1aec26947d583de 0x1f6622882950faf)))) (q (q (q (w 0xa3632987d50519 0x1f622dbc5b70421 0x9cc11047d983a6 0x114423747db82d2) (w 0x1f7e0ea85e08fbb 0x1a123f0c44f09c9 0x1562342c247073a 0x1c2c1a845598ab6)) (q (w 0x1264385c3d70dea 0x68e0d181e48fc7 0xa360f7828d041d 0x95a3f2c1d50bb5) (w 0x1e423f3c1ef0fa6 0x178a3c8c0850646 0xe410d47e983aa 0x16862dd85a08fd7))) (q (q (w 0x94e13182530339 0x1e2a2ddc08f0f2d 0x137a3f6c253037e 0xc8c2be47ef890a) (w 0x19fe24c867e8afb 0x1302295c55b0a55 0x126437a47f18812 0x18bc12385fe8deb)) (q (w 0x1bd413e86dc8fe7 0x1cbe01a872e8feb 0x2151c2a30fd9 0x140c00045058a0a) (w 0x6e629f81b88003 0xb42112c54b0449 0x15a416845038ace 0x152e2b682d08a7f))))) (q (q (q (q (w 0xb422b3c56f05a1 0x173c29442d18ae2 0x8962e282248a53 0x147a0dcc5b50371) (w 0x156c293451f8b36 0x140e2de85028a4f 0x158a29fc5bf0a7d 0x16b4000455b8b72)) (q (w 0x152e2d6854a8003 0x14122b1c58f0b19 0x163c2b345058b1e 0x14962a685248acf) (w 0xa8a2a6c76d0441 0x904303429b8536 0x7ac38b42a3847e 0x824101815103da))) (q (q (w 0x15b628585508ad3 0x13122b7c175085d 0xa2410e4571835a 0x7bc0ad82108b1b) (w 0x166e0b980088b1f 0xab22d6c32f0011 0xa1e129829b050e 0xaac0ed81e10f81)) (q (w 0xa0c156429b855e 0x16d614d825303b6 0x80a143c2870555 0x16e636a86a70dda) (w 0x132426281a70d99 0xb9617285788b7b 0x15e60b5816d0e2d 0x6722dfc4a309c1)))) (q (q (q (w 0x1ba20f0c1e103b6 0xc6416845c58782 0x20407145cf862e 0x1b361e183f08103) (w 0x16a62b385a90885 0xf042e2869f07e1 0xf041f846e98706 0x1b32376c3830783)) (q (w 0x2e406e47178706 0x196c19d476d80f6 0x164c2c886a70d06 0xf8c16c465b87e2) (w 0x600085148f83 0x13121e0c3870781 0x16403442f185e2 0x145627485be80b3))) (q (q (w 0x3823f6c31907ed 0xfda3fbc043017a 0x127425c47f9871e 0x1ea211dc23b0ff7) (w 0x7bc10747a981a2 0x1ffe0e282568ffb 0x38a000c0010125 0x1072049c0450112)) (q (w 0x1ff217ec2fd0602 0x3e4088480184be 0x201612f876e9007 0x162c03d80770745) (w 0x201e286854b0a8e 0x202613b84a109a1 0xf2c1fa82f90999 0x202e01180088797)))))))) (q (q (q (q (q (q (q (w 0x8de11b82750525 0xf2a0dac1b51005 0xb7c32c43cb88ee 0x156c28642db85b6) (w 0x19662ac82928ab7 0xa4a401c8090d89 0xa5a404c51b0aa6 0x2bc3fe47d78fae)) (q (w 0xaf41b3480d84ba 0x1db40498546901f 0x12643a540938fee 0xdac1a2476d879e) (w 0x1abc1f847f78656 0x204627386b88d5f 0x60c3c1c78301c1 0x20561c783f09027))) (q (q (w 0xa6240bc65107e9 0x14ce12284410a66 0xfc4354c6a90675 0x206e0e384609033) (w 0xa5a178c2f11021 0x1332377c4990dde 0x1f5a34fc3f10d3e 0x207e1e7881d84fa)) (q (w 0x107217ec2fd07e9 0xbde17e82f905ee 0xd8217ec3cd07e9 0x19b421643cd87c6) (w 0x19b6265841d8856 0x1242410c241096d 0x4bc39b482386e2 0x2096051820e8e6f)))) (q (q (q (w 0x1242413c4f10921 0xde4413482989d6 0x20b61d4834a9057 0x134a143c285050d) (w 0x334077482f8bae 0x20ce01982ce9063 0x124241ac3791051 0x19a41f9483789da)) (q (w 0x87c01880f087e7 0xfc434e835081e3 0x20ee06683629073 0x16ec12684790e95) (w 0xe3c1f885930d4e 0xa1e27482868b77 0xf40e2842902f5 0x20f6274878a8853))) (q (q (w 0x196a41fc4f30921 0x1bac1b248418722 0x1f2c1284843819a 0xc2c167426184c2) (w 0xd94422c3630f97 0x114426948478666 0x11cc2cb83f69093 0x213606580f29097)) (q (w 0x213e077802f01e9 0x21463a584791071 0x1b123a1c7430975 0x134417f84590942) (w 0x1994341834f09a6 0x214e1de84e085ff 0x1224263840f0691 0x130a1a4c20f090a))))) (q (q (q (q (w 0x15c216440f8816 0x49c3c448558856 0x215e33283508f13 0x216621a84070821) (w 0x9c23e8c1c70fa1 0xcac1b2485b8162 0x217e0bc87a090bb 0x1fae0f787eb0ca5)) (q (w 0x1cc42c8847910ad 0xbc032473187ea 0x11743f787c290af 0xe40bd47ef82ee) (w 0x1b401c800890c3 0x2152431c21d0436 0x1d52432c435080e 0xa2427184e10fa2))) (q (q (w 0x1cb612d872c90cf 0x9fe3b7827f0da5 0x16d2369c3a90991 0x99c3b945b58292) (w 0x21a6068885c84cf 0xd12435c4070915 0x372436c3430042 0x113c432486f8106)) (q (w 0x1cde1e3873690e3 0x1322439c1ab02cd 0x98c261487584ca 0x1b2a261c4470946) (w 0x10ec24a46cb89e2 0xd8c1858364892b 0x21e61b5836290ef 0xd1a43dc4e70b7d)))) (q (q (q (w 0x21e2175c34505d6 0xec1b1487d87ca 0xcac1b5887f86c2 0x220e01c83649103) (w 0x20b4442c4090919 0x206c270482d8cf6 0x4cc3ad44dd89ba 0xdb405286d09037)) (q (w 0x120c43f48878656 0x222e08f82929113 0x1302446c32f0689 0xcc443f488f8906) (w 0x22460e9847290ff 0x1fda449c6a109a5 0xf241f84895814a 0x22661678360912f))) (q (q (w 0x3c244dc1750319 0x74c14840f18192 0x227e2738490913b 0x882450c3770921) (w 0xea41a148a3850a 0x229e0ba821e914b 0x210a454c0a90421 0xfa2421c0310066)) (q (w 0x57439348ab85aa 0x22be1208292915b 0x832458c1bf08c5 0x7720f8c15d03e2) (w 0x46c3a241d983b2 0x12320eec3910e7a 0x1264335420d86e6 0x8c0b3466b871e)))))) (q (q (q (q (q (w 0x22ce203856e8e8b 0x22d60f780af0421 0xe3c45bc4990d3d 0x1fc04885069173) (w 0x22f61c785769177 0x67245fc2890f15 0x131426081ad044e 0x21be08b886e9183)) (q (w 0x1be2198c3310799 0x22ca1e6c499049a 0xc4c23046f9886e 0x12143e748b38392) (w 0xaac12882611187 0x1d2a130c28509de 0x372277c397048e 0xf3c34f48099012))) (q (q (w 0x642462c49908a2 0x163a00bc0170876 0x5dc3d7458f814e 0x1ade35b83508f5f) (w 0x123a421c84301e5 0x5843bf48c78876 0x232e21d84929193 0x123a466c36f1051)) (q (w 0xf1c26648cf89d6 0xc3416648d18932 0x48444b48d3885a 0x23561c687ec912f) (w 0x101246bc3ad0989 0xb741d14305860a 0x20f6142883c91b3 0x88246dc05301d9)))) (q (q (q (w 0x21e246ec0f30542 0x13a426148798656 0x21f6195887c8987 0xbc2423c007108d) (w 0x49c40f42f18946 0x13d627a85b4903f 0x1cc2299c1d10a65 0x139c17845b5878e)) (q (w 0x1cc614587ee85e3 0x17b216dc39905b5 0x214c32b47ef8d2a 0x85e24280b7042e) (w 0x8ae06e822b0cad 0x120425c875f0f2d 0x2ec1a8475f88f6 0x12c0b9818c90a7))) (q (q (w 0x1c5615f871491bf 0x13ec16883890671 0x1dac19c48e18a0e 0x1dae33386a70732) (w 0x8822e6c3cf0b99 0x4942ee48e381ce 0xc1420145dd8236 0xfbc34e8656860b)) (q (w 0x1a843ca469d871e 0xe401e83668d43 0x1e663cc84d291cb 0xf4624f83d10999) (w 0x133605f83d306a1 0x19822b2c5650589 0x111c260466183d6 0xfd416e83f091cf))))) (q (q (q (q (w 0x222e13e888a91d3 0xf3c28781270e91 0x152c2c548eb84fa 0x8022c5c8d90a97) (w 0xa428346b38d66 0x3fc03e810f0222 0xa4088407d811a 0x1fc45d80f9021e)) (q (w 0x14942c4807d11b2 0x23a417c82d10a06 0x153c29483f107ea 0xfa2014c5570d5a) (w 0xa4149407d86fe 0x171432a84d3024e 0x9f41e784d10942 0x3141a8402991d6))) (q (q (w 0x3e6337821e811b 0x101c0ba84370859 0x43e32c85d881ff 0xa6093827d0052) (w 0x4460aa85050a59 0x151c29d85230369 0xdbc41341558a0a 0xefc1c18818836b)) (q (w 0x1286041860087d3 0xe82268c0cd0ad5 0xdf61be85030b12 0x80410180110221) (w 0x4460b184168023 0x58e08f80bf0455 0x66e0cb819b04dd 0x1432115c0bd0a8d)))) (q (q (q (w 0x1cea1d0c3c5077e 0x105e110858d02de 0x1392281c0a704e1 0xe3c38345238512) (w 0xf5c05f83508a4b 0x14b601982cc8a53 0x37a2b5c4990ce1 0xcac44c45898a42)) (q (w 0x203c21045c59102 0x196622086c48843 0x872383c4ed09bd 0x159239dc21b10c2) (w 0x8415d45658a0e 0x104c3a28410901f 0x28605080ec8823 0xb3201cc0390f61))) (q (q (w 0x1bac1b1474586de 0x8cc11e853c86c7 0x1ec6228881e8dd7 0x1b12413c38f0955) (w 0x5f40f24861848a 0x236609a829683cb 0x23ae24d83890969 0xb3a441c03d1105)) (q (w 0x1154362403d807a 0x23be0e886c491db 0xa62478c2410051 0x1c343ca46af8d5e) (w 0x15ac35d82908e1b 0xde01b82ce91e7 0x80247ac27d11e5 0x24c286420183d6))))))) (q (q (q (q (q (q (w 0xfd41c285ce91ef 0x30428348f987e2 0x8e425b48fb8176 0x12643ca48fd893a) (w 0x24062e783f491ff 0x1e12457c135115d 0x9dc29d4785872e 0x1ed4338490384f6)) (q (w 0x1dae191876a8f6b 0x107a27fc0ad09fd 0x11443ca890588ee 0x28602880a0920f) (w 0xb62484c25d0ff9 0x28c36c490b87ba 0x243e0f7821e921b 0x244615f816b0d89))) (q (q (w 0x2122489c2850439 0x10ba3edc9070fb6 0x1e8c10e490782f2 0x53c11e8208922b) (w 0xcf417084fa922f 0xe2428642e18676 0xeb42ff44fb8732 0x8e410049198c56)) (q (w 0x9d413c833e8403 0xce417184ba867f 0xb8e2a384fb11c2 0x107a28ac2850a29) (w 0x11fc0f681eb0af2 0x53c124820888ff 0x246e14284e08493 0xa02484c9090c05)))) (q (q (q (w 0xa04155491d84b6 0x24861a685cc923f 0x14ea491c2410975 0x185a492c233047a) (w 0x1dba30bc5f10116 0x5cc10f492782ba 0x230614588c09253 0xc441f344e189c2)) (q (w 0x105a1f3c5bf0f16 0x5417044178512 0xb8609b875a802b 0x1d6e04d80ab0011) (w 0x7bc494492b8bce 0x62601781889253 0x178a496c1f7114d 0x5410448db91b6))) (q (q (w 0x24be1c88608802b 0x1d404286d90c11 0x24ce22a84729263 0x133a49ac0bf0bd9) (w 0x1eb407f493788b2 0x116423749398df2 0x10e4469842e9277 0x24f621d88ce91a7)) (q (w 0x17c249fc59708e5 0x1eb24a0c603010a 0x24541464943838e 0x231a4a2c1ef0b6e) (w 0x2fc3f1494789da 0x168c2eb87da8fc7 0x2fc32b85830b82 0x1cdc1c886a88b07))))) (q (q (q (q (w 0x91c38f45a38646 0x1bc43ea46a98932 0x2094393825502b6 0x34a38fc1ef0146) (w 0x5bc10d81bd0312 0xd3410581ef04aa 0x87a0c4c9270136 0x2ac0c482558b36)) (q (w 0x7bc38f88ad0136 0x2405387a48137 0x2ae1a688ad00da 0x1b400180c90169) (w 0x2ae19b88ad0156 0x95c12740b58136 0xa3c3cf4189841e 0x10ec49e8574849f))) (q (q (w 0xcdc04b824f0b37 0x5c12a424f869a 0x89c0ce81a5049e 0x194c3ea81890416) (w 0x2d449381ef051e 0x1e8c36d40178136 0x245205ac25b03f6 0x186405a876f02ae)) (q (w 0x7bc00b809b0156 0x139c34d40178c2a 0x2ae27888d68137 0x10e433789430add) (w 0x2d610f84870442 0xcec3538593112d 0x49c41c4157871e 0x48441c41898792)))) (q (q (q (w 0x93e223819c8417 0x7c43e3877f0339 0x6340c881bb04ae 0x6ee09f82a68323) (w 0x6420f8c5470741 0x16242c3419182ba 0x1b2c13587be84ab 0xa9e03a80850bfe)) (q (w 0x105420981ad0e01 0x57421d87c9042a 0x104c01087748743 0xafc2e14589882a) (w 0x19622e1c3c5062e 0xf241054659887e 0x13c41bc84948417 0x11d417c846e892b))) (q (q (w 0x1a6e15d871885f3 0x187c365c37b106d 0x47c06e46db8c8e 0x1c7e0e7893a8e03) (w 0x18fe1a6863f02c5 0xb423bac1750169 0x19dc10147bf91f6 0x16c635285b08f8f)) (q (w 0x101c352c17511a5 0x1a423e4c6f90076 0x10ec24983230fc6 0x209627583eb0c62) (w 0xde42fa808b0c7d 0x209400b843b0926 0x2dc0c445f589d6 0x19ba31fc38f0646)))))) (q (q (q (q (q (w 0x5d4453822109aa 0x225e3b480dc904b 0x168a469c7ab0011 0x10e441245a3811e) (w 0x10ec3478492904b 0x235c3f185f091af 0x166a3f1c3230c8e 0xd3419b87e30d1e)) (q (w 0x166e2fa843b0926 0x2417680510e35 0x121c0fb84150826 0x4c0aa471b91be) (w 0x1a9c45e82950676 0x126c24e85590a56 0x16742c980c3018a 0x14940c485bb0e96))) (q (q (w 0x87413983c9024e 0x105c0cf81590e36 0x90421d83230ece 0x166c2fa863f071e) (w 0x4c1714155802e 0x1a9c33388bd0676 0x164c06180c5057e 0xf2429281890d56)) (q (w 0x17dc41285f3024e 0x90419188f102aa 0x166c31f8827071e 0x58a009c62f002e) (w 0x13dc30c40c38792 0x226a0aac0130c56 0x115c36242e3886e 0x166e0098618882f)))) (q (q (q (w 0x178c02881e300b1 0x32406385ff0012 0x234423284b480b3 0x175c02c85f70932) (w 0x45418a831b0cce 0x1a74047857f0b82 0x17342be86571072 0xe3c191834d016e)) (q (w 0x12643ca85f280b3 0x175c46d85f70eea 0x1d42e081150636 0x15f432b88390d3a) (w 0xe3c27683230792 0x115e22b85648beb 0x3143a688b90d42 0xc8c46d831b024a))) (q (q (w 0x17fa2b2c499071e 0x1594318463f8276 0x1fc04780910c7e 0x1d1a2b2c4ed00ea) (w 0xc8c24c88d108ca 0xfbc3188465871e 0x15cc35386830b26 0x5c19185650676)) (q (w 0x5541c7859b09da 0x1fc04888e08acb 0xb4353876b0676 0x1e5438682bf0ba2) (w 0x17dc3ba84990be6 0x1642fa83c90aca 0x166c27680170646 0xfba02cc155071e))))) (q (q (q (q (w 0x1a9c341859308ca 0xe3c191833b0ae6 0x16602c862e88cb 0xfda232c3c708c9) (w 0xc8c0ab45658636 0xc5c39c41578116 0x48406d83f5001e 0x14843538591067a)) (q (w 0x15fc332838d0706 0x2dc32b857d0b0e 0x1a641e3808b0646 0x4c00b805902ae) (w 0x160c324457d82aa 0x1a641e3857d0eea 0x166c276805902ae 0x4e00b801302aa))) (q (q (w 0x231a02cc3bd0ced 0xb0438a40138026 0xbec0db880282ab 0x14ac2eb811309a6) (w 0x195c16e85870b82 0xf1c19185b50312 0x44e13e81270dd2 0x44a0abc31b08e5)) (q (w 0x2122089c029047a 0xa241f3418984fa 0x1ae42628447074e 0x58e1eb8162836f) (w 0x1b5435380150b71 0xbee1c08818802b 0xe9e00984f10c55 0x4c1d384e71241)))) (q (q (q (w 0x5c08983a687cf 0x44e00984f30c32 0x14ec22c81cf103d 0x31411e82330a0a) (w 0x1fc1d3852b8052 0x186408980170122 0x1c7a089c01309e6 0x173c18b853d0b52)) (q (w 0xbfc2c885af07ea 0x196c11e8233071a 0x49c014827d07d2 0x4c25780170646) (w 0x186408983e7074e 0x139c318801309e6 0x20ac32140138026 0x4e00988c68227))) (q (q (w 0x13121d3c0bf0e01 0x165c1fa43e784b2 0x1694321446d88da 0x15fe1f5837a8afb) (w 0x2dc3ed4583866e 0x19942cf868306a2 0xd342c1883e8b2f 0x115a2c1c83f0d22)) (q (w 0x1aac41c8799005a 0xe042f1831b024a 0x9cc0de85bd0536 0x1bcc09d81cb0556) (w 0x1fc1e385ff04ca 0xc8c2c1808f0122 0x115e2c1882b0afa 0x178c2de812505f5))))))))) (q (q (q (q (q (q (q (q (w 0x4ec155829b037a 0x17fa092c2650de6 0xf1c191812503ba 0x49421a8112824b) (w 0x4962c1848f08ae 0x16bc0eec77b08e5 0x4ec2cb81cb0536 0x17fc22882650de6)) (q (w 0x15ca0e5c323078e 0xc8c0e5873d0b2e 0x4960928583078e 0x18640928691107d) (w 0x99409d891e824b 0x72e31885ff0986 0xbee24784350c59 0xee416b837f09b9))) (q (q (w 0xbc625182f10d26 0x7140df88e30559 0x98c129828109be 0x128c17d841905e2) (w 0xcdc41f882b0c62 0x4942f681cb01fa 0x137c18885be824b 0x49430c41cb8946)) (q (w 0x83c242840e824b 0x185412f8253842a 0x9fc1574263891e 0x1854074825f0556) (w 0x4942f6883f04c6 0x1d92092c5950c32 0xdec24842638266 0xd3419b83eb04ff)))) (q (q (q (w 0xa06279812501aa 0x1a5212ac2550cad 0xf5c12a42af89ea 0xdec12ac2af017e) (w 0x22c06a834d066e 0xabe30684f30922 0x16f2178c4f304fd 0x50c3d984850f9e)) (q (w 0x17ec13280ab075a 0x13cc03a80851002 0x5843d140ab84aa 0x2004402877710c6) (w 0x2ac305825f03de 0xd3419b82af05e2 0x2ae09280d50026 0xa1a12ac1c50441))) (q (q (w 0x124436d851507f2 0x3541a683370c62 0xa0405584f3024a 0xc5c40340ab8c32) (w 0xfd446a86ed0086 0x22419180e11072 0x19942c885870a42 0x1182092c3c70cae)) (q (w 0x10c43be425f838a 0x63a055c6190156 0x117421641d983b2 0xa1e3b482088503) (w 0x5c60ce81710501 0x143a140c50f0409 0x49c40c42af8d76 0xbee22e88be85e3))))) (q (q (q (q (w 0x153a1bfc4610f15 0x1c4413e823d05fe 0x105a1dcc3c70052 0x129c127440f88b2) (w 0x2ac19182f0849f 0x11bc2d8820285e3 0x1f4c218844f03d2 0x96421e848f117e)) (q (w 0x13042ff823104da 0xbc41c08391098a 0x2ac0e986310946 0x16443d42f18792) (w 0x239c11882890406 0x1b543328381098a 0x47c28c85170b32 0x18c425183a7017e))) (q (q (w 0x17b202cc0ab0646 0x115e31584179056 0x16639082f100b2 0x8820dbc4a3036d) (w 0x153c0e28665042e 0xa6414587d3117e 0x6dc118825904da 0xfac1a685ff024e)) (q (w 0xed426041b78156 0x23c0db4217888a 0x6de055863103a6 0x9b6182890b0805) (w 0x17fc48c813d042e 0x18c425185ed0c56 0x23c04581b70d22 0x166306872100b2)))) (q (q (q (w 0xe341c183170b51 0x245c19d889108de 0x165c2a085730b5e 0x10c421a862d08a2) (w 0xf1c30681d3091e 0x6de05584af0646 0x16120b1c1630155 0xbc6219816d0582)) (q (w 0x6dc1dac16308ad 0x109c0bf41b780b2 0xb401580270e52 0xae3d8862c804f) (w 0x2ac0e9848f086a 0x6dc04584570c1a 0xfb41ab402d80b2 0x21243cc87d70ba2))) (q (q (w 0x5fe0e9843308a2 0x6de432844f103d 0x18b21abc53d1201 0xf1c191817f036e) (w 0x2ac13e80ab03a6 0xb7c2d4417f8c1a 0x13c40bf862a836f 0x249422c881e82ff)) (q (w 0x100e03f80910a0a 0x21942e0844f105d 0xbc4013862d06a2 0xf1c19181ff0806) (w 0x2ac13e802903a6 0x13c4315817f0c1a 0x382013c059005a 0x9c30a402d8086)))))) (q (q (q (q (q (w 0x131412784c8804f 0x111c144405984b2 0x72c1bf417f9022 0x93e113826e83ff) (w 0x224212cc1d3103d 0x73c49241b7836e 0x49c29585b484df 0xdfe22e87ae85e3)) (q (w 0xa62201c45311d9 0x1d2209bc1370d62 0x143c10142af855e 0x153c2a886830daa) (w 0xdb426842918522 0x11160f78502884f 0x171222bc3270999 0x13b4247445d86d6))) (q (q (w 0x13061ce875e88df 0xd221f4c32707d1 0x9ac05782150766 0xd26278879c84d7) (w 0x18c2105c0bf0415 0x133621a84c38dc6 0x5fa268c0bf0d01 0x139c3e9873b0fce)) (q (w 0x1334013863103de 0x30e06180aa82ff 0x22266c3231031 0x1ddc253873300e2) (w 0x1e8413487ff033a 0x23243e887ad10be 0x132c21a840710ca 0x9c0bf83b503de)))) (q (q (q (w 0x165c2c8873684d3 0x17b448685ff0866 0xc8c1e380c30c5a 0x9c13483b50156) (w 0x130a061c60d02fe 0x9a6061817f8876 0x123a1dac4310025 0xfc00444c389e2)) (q (w 0x2840dc809500be 0xb1405b841b01da 0x1ca41a8808d057a 0x15842e985d50e12) (w 0x1b1426980530272 0x119c23585e30a7e 0x16443c482e1062e 0xfa440c838d05fe))) (q (q (w 0x49c13e823d0466 0x17b42ff80130052 0x168c1e381630646 0x1a44249403f8156) (w 0x14c01f861480a7 0x9a406183b502c6 0xcdc06a8574807f 0x14e1da84c3069a)) (q (w 0x1bc44a280eb0321 0x14c2f6858f0926 0xfc029c3b50dc6 0xf5c0c4403f8186) (w 0x1a0c36a828080bf 0xa4a046c54f0aa2 0x4942fc40a1855e 0x1b642578931010a))))) (q (q (q (q (w 0xe4441c408580ea 0x2142fb85e7078e 0x21603a86d90646 0x21409781350bcd) (w 0x1b6414680b71282 0x9c055828f00ea 0x11140044085807e 0xa3c14680c70192)) (q (w 0xfc03a80ab004e 0x1f9c1294085810a 0x9c01f8075091e 0x19b2042c08509ce) (w 0x30e203843508b6 0x17b2075c2a70bd9 0x3ac01f41258ec2 0x2144158027010a))) (q (q (w 0x21622c87d6804f 0x19c2075c0bf0e15 0x119c3eb4163920a 0x17dc178827d08d6) (w 0x1fc04884310dc6 0x49c01385eb0026 0xfc30b83c90156 0x62404580168313)) (q (w 0x123a0c4c027007e 0x62427880130862 0x5fc0134189804e 0x11ac18c83b882ff) (w 0x49c13e82f10dd2 0x9c191862b0026 0xfc048807f0156 0x62424a861502fe)))) (q (q (q (w 0x14c0134013804e 0x73c29e40138026 0x7d40b8402783a2 0x5d4144821b090e) (w 0x14e0e38938807f 0x2ae313820d0c55 0x23620b8c67501b9 0x225c102408d811a)) (q (w 0x245a0bfc1ed0176 0x9ec48189250dbe 0x4d40bf808d0a0a 0x2360228043078e) (w 0x21648180850a75 0x2ee19480bb02e1 0x240c04282330521 0x114046814f0a0a))) (q (q (w 0xf1c05d81d30086 0xecc2ff408d826a 0x13c41064171898a 0x18ac27880aa82ff) (w 0x245c1e883568157 0x148436a86830b3a 0x9dc13d85190a2e 0xf1c04687d701c6)) (q (w 0x5c2046c1d3026a 0x139c2688231047e 0x189c04686310946 0x4d4432844f03a6) (w 0x10d400980ab0026 0xe941d782d8811b 0x1854046860c82e3 0x24fc1fa408d8bda))))))) (q (q (q (q (q (q (w 0x27419786d08313 0x6e614281ca8323 0x23421a877d0c31 0x73e1d98874811b) (w 0xae43c9801f0695 0x128c2b8867c840b 0xa4c1378296841b 0x189a134c90304a7)) (q (w 0x10e4247426f8026 0x5d441280b48503 0x1a9401d856e816b 0x1f2405a42918872) (w 0x234140c281069a 0x6f60de819c811b 0x240a153c27d0141 0x14c07f41d183a2))) (q (q (w 0xa4c0e8829880a7 0x3fc0c9892481ff 0x746282819384d2 0xa62134c1eb0405) (w 0x68611e82090342 0x742149c3b307cd 0x1e404380d90086 0x74601d822081b3)) (q (w 0x123a016c0c10059 0x2aa05ac439016a 0x1ada157c013086a 0x1a0c33283c710e2) (w 0x36430642c5817e 0x145c2a7813501c2 0x23405f82c50c32 0x169206cc2af0502)))) (q (q (q (w 0x21206cc0d909e6 0x3fc0e98243046a 0x18c406c8614810b 0x83417d829281b3) (w 0x20c2ff84a30766 0x9bc04680d909ce 0xc9c1a8408d8c2a 0x23604685ec81b3)) (q (w 0x3fe0e981d70bbd 0x82211ac0c71259 0x22104c1850a62 0xcb41a1424380a2) (w 0x150c06e426f874a 0x1b5433287c68503 0xa4e06e85190a2e 0xcb424542af8106))) (q (q (w 0xa1e14380e2858b 0x2ca149c0bf0525 0x120c45242e180da 0xdcc1d4882c85e3) (w 0x12943f8826e85f7 0x131420482f084df 0x2292178c3a90da6 0xea437b873f111e)) (q (w 0xdcc178817e85ff 0xcb6219862c85e3 0x159a1abc39507ed 0x21647480850782) (w 0x165a0e5c2890395 0xd5a1cac79508f2 0x152c1d143578632 0xed602288fa875f))))) (q (q (q (q (w 0x60a040c0450101 0x1a0c1ca43b9808a 0xfc41c385ce872b 0x11441e8438787ea) (w 0x21c03c85068783 0x304160835487a3 0xca619488528183 0xe1a1f3c8ad0c29)) (q (w 0xc3423043878a0e 0x10e4412848e87d3 0x88426a848e8837 0xf411044398cde) (w 0x1dbc205881088b3 0x134a205c48f0fce 0x8841b18273077a 0x172c2ac888a86c7))) (q (q (w 0x1242230c8210482 0x12561b7846789ee 0x130e1cb824d0e95 0x52268c1c10f79) (w 0x86a00ac48103da 0x11c06f41ed8552 0x37e18182d8808f 0x372269c307063d)) (q (w 0x110a005c0e10016 0xa2221c53d0b56 0x10d420a4029847e 0x1d54114842289eb) (w 0xab415581a5033a 0x3e2114c2850e62 0x65c0bb854d038e 0x12e424d86588847)))) (q (q (q (w 0x97a11dc3970476 0x119a281c7070622 0x7d40f0450586f2 0x143e345849083c3) (w 0x34a28ac1d311e5 0x237c121452b80da 0x8d611a8175031a 0x1f02121c3230b31)) (q (w 0x139c0ff453187ca 0x14fe15a844c8a7b 0x33421387cb06c9 0x22721b6c36d0656) (w 0x156c16144278482 0x150e1d5834a8587 0x4c60eb81310531 0x1d422a5c3890971))) (q (q (w 0x714231454d89ce 0xd1a2adc42f0856 0x121410e434786d6 0x20a22b0c2851236) (w 0xdd42a1457186e6 0x48e09187f48a87 0xb122b9c11f0fe9 0x32449442c58952)) (q (w 0xa4e04582928aeb 0x19322c1c6970e05 0x161e0098585871e 0x163e1a588850cf5) (w 0xfda2cac7830309 0xc2403145978726 0x76c128406380d2 0x94621d819483b7)))))) (q (q (q (q (q (w 0xcac011801f068d 0x10ac1888360803f 0xd1e20384f48613 0x3ba27ac0a50a85) (w 0x101c20e40ef86ee 0xd1400d85ac883b 0xeac27a884f01ea 0xcfc14b4345827a)) (q (w 0xb4c16b83ba852f 0x224c23587d68777 0x1860e4806088d7 0x3e227ac7a709bd) (w 0x3e61af84230f5a 0x73a059c0030165 0x1c3a0e7c7510812 0xe3c2664543823e))) (q (q (w 0x166e24b874a899b 0x205a2d1c72307dd 0x98e09982630636 0xa6a2d4c3230415) (w 0xb3a0edc7b303b6 0x18214dc33110fe 0x19cc33140618626 0x1b12183c3070606)) (q (w 0x1a0c3da43138c9e 0x6e2198c4510b3e 0x8641b441b989d2 0xb4c45544e98912) (w 0x7dc067821e8b57 0x16c605686788b5b 0x16d6440870510f1 0x1cfa059c0070165)))) (q (q (q (w 0x12a426e45b987c6 0xa6413c88608b7b 0x16fe09a823711b2 0x1fda270c4a309c1) (w 0xcac1b5886d0b6a 0x130e24c84c28b8b 0x194033813900b9 0x19e0e3846280bb)) (q (w 0x7600e82ef0575 0x18542ff80a30bd9 0x17ae242821a8bbf 0x6f611381a50379) (w 0x17d643b883306c9 0x8aa277c12f09dd 0x71c11140b98172 0x1ff2115c1770f5e))) (q (q (w 0x1cc3294227844e 0x194a039c071044e 0x8b411787fd00da 0x7bc20380730916) (w 0x84c04f858880e7 0x6740b08413035a 0x1cc0f7840702ee 0x122c26d8066844f)) (q (w 0x7bc03680710446 0x89c216842f061a 0x6b41094067880e 0xb32036c1610826) (w 0x1b40ce822b019e 0x10bc216830d00ce 0x101c0038073044e 0x1624138406783de))))) (q (q (q (q (w 0x5e4004407182ca 0x101c03888d3085e 0x17fa038c06703de 0x1ce30c86310d0a) (w 0x240b287930011 0x101c21681790427 0x1052113c07100ce 0x122c0b0806d0682)) (q (w 0x88c3d684db0512 0x5e4217803b0456 0x19c0f784070426 0x241a033c22700e2) (w 0xb5c231406d8596 0x7ec3b94071895a 0xf5c3eb41618f46 0x116c16282d88427))) (q (q (w 0x16dc2c6828c844f 0x4c308422d83de 0x74c3ef422f8c1e 0x60e3f78183051b) (w 0x88a033c43500cd 0x22111c48b09b6 0x23c26042c590be 0x13ac2d241c38386)) (q (w 0xd1c43988588683 0xdec05a84158dee 0xec16580670682 0x1eaa162c009058a) (w 0xec0bc84350872 0xbcc17788588597 0xbce21a841c85df 0xbea1a0c4f31045)))) (q (q (q (w 0x13c417842fb89e2 0x1076276856085e3 0x582183c3e5060d 0xe9413741618506) (w 0xe96273840a84df 0x210a163c2c70611 0x9340e143098192 0xb7616e858a8387)) (q (w 0x14ea042c12f0109 0x1852205c567126e 0x1aec445443980ce 0x1c241a8445b8dea) (w 0x1e5434f85d301ae 0x86a256c3c708a2 0x93434344c18f46 0x18a421d865c89b7))) (q (q (w 0xe8200bc627002e 0x185427880170152 0x3d400c8008802f 0x177c09e8215109e) (w 0x8c412387f30d8e 0x186430a837901aa 0x2a6278862f09ee 0x2a43dd88f50c59)) (q (w 0x18bc00b860d03a6 0xde427b84f10c32 0xde424888350c62 0x27604e888c802f) (w 0x3f41ce81250485 0x18bc05f81170bda 0x2262054c0d50026 0x45e24182d31112)))))))) (q (q (q (q (q (q (q (w 0x1f0a092c27d0425 0x32411487cf02f6 0x84e166855a8193 0x14b210ac4330fb9) (w 0x15bc0ec830d01f2 0x121c0fa866f0926 0x79a0ecc17508de 0xaac0d284f51186)) (q (w 0x141a0d2c285055a 0x25c46941e782a2 0x140a114c1ef014e 0x107448988a3090a) (w 0x7840644243850a 0x90c07382ad034a 0x231c2d28837091e 0x38a064c4ed050a))) (q (q (w 0x165a073c0dd076a 0xf141df82d10b9e 0x4d43fc41a591f2 0x90e049829683c3) (w 0xa5e22a816b083d 0xaae1c783230671 0xab620d835f0df1 0xd7e1df83270d55)) (q (w 0x8d621b81590469 0x69c02a801b0221 0x8d40c582e303be 0x10dc01d803f02b2) (w 0x1cca01dc1750df2 0x55201fc19d0eaa 0xb7c25a40558016 0x152088c39307de)))) (q (q (q (w 0x48432f80bf0652 0x6bc3e640558792 0x77e16b85bc835f 0x185201bc30f006d) (w 0xe4431b41fb83f6 0x133c180840a846b 0xec02942e38caa 0xee0ba821b114e)) (q (w 0x194a029c1ef1151 0xa84152820f01ca 0xcea072c49103de 0x1dc0f842a5871e) (w 0x18543ae84a083e3 0xc401782208603 0xe8640686148677 0xed61c783970c01))) (q (q (w 0x118a1f7c7590a81 0x1264230440b89da 0xd1c29f84128837 0x10760b38435080e) (w 0x217a21bc2330cc1 0x17da0e8c17903a2 0x115630a837711e2 0x18a2230c2b90c4d)) (q (w 0x11be21a840700da 0xfbc10180790021 0x1692008c2410d92 0xfac42f82cb09f2) (w 0x135427c42cb851e 0xfac06385a5043a 0x7dc21a840710aa 0x12a4061841487df))))) (q (q (q (q (w 0xdec28984550187 0x19c165800907de 0x1eec147840707d6 0x2d614880b48597) (w 0x101c05a82cb0c5d 0x144c06180708523 0x10740cc8197080e 0x4431740c380ce)) (q (w 0xb1416a822703d2 0xb2423782bd0f5a 0x30c004802510be 0xdec20e8197033e) (w 0x185405a829101aa 0x101c42a83eb00ce 0x1042008c7bb086a 0x15c1b4419f889a))) (q (q (w 0xb4c231822309b2 0xccc115848b0d36 0x1b43d4800903ee 0x101c42a801106d6) (w 0x872008c7bb086a 0xfc144848906b2 0x15e21a840706fe 0x209c3ab84990c71)) (q (w 0x17b407f862f026a 0x118c45881c900ca 0x21541b8836b00ae 0xb4c37d82ef0f76) (w 0x10f4203843507d6 0x57c00c88590892 0x185400882b7068e 0x11ec35941c980ce)))) (q (q (q (w 0x18bc12087570532 0x10f407f85ed026a 0x18541a3815f029a 0xfc19a837700ce) (w 0xadc42c84490ab6 0xb4c166842f02ee 0xb5420384350006 0x1eec00880050392)) (q (w 0xfc3978064807f 0xb3421781770346 0xd1c0af80190392 0xb4c17782b70df6) (w 0xa3c1f58435080e 0x215200cc0110006 0xc21a840700c2 0x101c42a84d300ca))) (q (q (w 0x118201fc3eb086a 0x1c642f6862f104e 0x4421a84070032 0x18a2030c0670c2a) (w 0x171c35a83390646 0x18bc313838f1246 0x104c21e806106e2 0x1c6439282b11016)) (q (w 0x101c03386150032 0xc00287bb086a 0x96432040118022 0x2d415680f88033) (w 0x101c0ba88cb0df2 0x10a407c4061886a 0x183412c8630816b 0x10d42038855089e)))))) (q (q (q (q (q (w 0x6a440840ff80c2 0x1a8c02b877f088e 0x10d4203862901fe 0x15e0338011011a) (w 0x18411780130031 0x124c1b886270dc6 0x101c42a844f00ae 0x2200cc011086a)) (q (w 0x12f425f8513040a 0xb1c23181970822 0xdac3a8806d0656 0x101c21a806700c2) (w 0x236046862880af 0x15a07fc0670022 0x640ca80ff0a9a 0x4421a840710aa))) (q (q (w 0x7dc199886a8023 0x10d4203806d1016 0x4600886188033 0x217c39280c30011) (w 0x101c20587ad05a6 0x169427684f3086a 0x1e840e882cc80af 0x15c0bb845f038e)) (q (w 0xb3202bc7bb06d6 0x71c3d081d101f2 0x13b43dd817708be 0x10d420388550b4a) (w 0x3542bf87ba80db 0x38c3f785088187 0x189c19e857b0a42 0xfc08485dd0602)))) (q (q (q (w 0x3ec19081ad034e 0x122c20980050036 0x6434d801d101e 0xac403880c309d2) (w 0x67c38c83b70332 0xb4c16b8311085e 0x15c036840b0f5a 0x101c42a83eb00ce)) (q (w 0x169427684f3086a 0xea00cc0d50022 0x17b201dc43503b2 0x1a6a01fc4350cba) (w 0x122c01f8335000a 0xb5c0cf819900e2 0x19c3e8840b05a6 0x215401d805709da))) (q (q (w 0x10d42d284f3080e 0xb4c0018212807f 0xd1c38c81ab02ce 0xe21a840710b2) (w 0x173433585bb0c11 0x86407681150276 0x65c21e87ad085e 0x8400d819f0826)) (q (w 0x19c30a82b70046 0x13cc21a840710aa 0x8601d85a509da 0x1bc4169842308c5) (w 0xdec00180210d36 0x13b43dd83eb00ce 0x101c42a803b00ae 0x10d42d284f30c5e))))) (q (q (q (q (w 0xc442744021807e 0x8405a842f0ab6 0x15c00c803f0c4e 0x1eec2d284ed0076) (w 0x10d420388550022 0x169427b862a8023 0x1eec1b7862a8033 0x1f9409140218022)) (q (w 0x90422d85e90bb6 0x189c08281c30bfa 0x1942d283ff07fa 0x8c00d8413034e) (w 0x203c00e819f000a 0xb5c181830f0576 0xdcc3a2800305a6 0xbcc21580670c2a))) (q (q (w 0x101c21a842d02f2 0x17c40e985728037 0x1eec00d86130c3e 0x1ca00dc2f30032) (w 0xffc1fe8627020a 0x1a6c40780050b4a 0x101c2ad82d305ae 0x19c001801d086a)) (q (w 0xbb40cf400586e6 0x143d681970822 0x19c21a84070006 0xc27c857c8007) (w 0x18bc3dd84190036 0x233c31540038032 0x4401084350006 0x1eec34780210c52)))) (q (q (q (w 0x4c31d40038022 0x2341bc81950c4e 0x10d401087bb0006 0xe030801100ce) (w 0x1b12002c78111b1 0xc742024011884a 0x6e0a182608033 0x69200ec37308cd)) (q (w 0x39c0d240218a0e 0x31c02680088047 0x4e407780f5109e 0xa9a01dc0a506ee) (w 0xb6c362403f823e 0x15e1df80d8809b 0xd0a030c3db0ded 0x4da032c32b06d6))) (q (q (w 0x126c2d1406783ae 0x8f4207406d870a 0x1e3448e875280e3 0x23627384e080e7) (w 0x6205ac2470f21 0xdbc30e40198282 0x8cc3a440c38c3e 0x6600c826c81b3)) (q (w 0x15aa04ec3ab0139 0x3be13e888b0d76 0x13c424640f98482 0xc8c256846481f7) (w 0x185207fc499071e 0xf740ef410584ba 0x1cd447f41098006 0x5c437b80648247))))))) (q (q (q (q (q (q (w 0x50e23c869e826f 0xf94331830d0e25 0x59e15c86d682bf 0xd7a057c0af0c29) (w 0x6cc1894175870a 0x22bc14c848103d6 0x155c10181a1070a 0x147c36a850b0cca)) (q (w 0x4d412085190a2e 0x28e051861482ef 0x18520bcc24105c9 0xe4c28541998ca6) (w 0x1d0a0bbc51902ee 0xa6a0cfc319087e 0x18520d0c2d707c6 0xe143a541a383e6))) (q (q (w 0x1ddc30a41a78936 0x15ec2e587628353 0x6b610886148357 0x18520e1c20f0c29) (w 0x25c30a41c784b6 0x27e04f8614812f 0x1852053c0a70c29 0x56c30a40b18162)) (q (w 0x7260f7861482b7 0x18520aec15d0c29 0x1c9c30a416582ca 0x7662db861483a3) (w 0x18520efc2570c29 0x9c430a41e98faa 0x7ce400861483df 0x1852102c8050c29)))) (q (q (q (w 0x1fac30a420f8ffa 0x84e13386148423 0x185210cc8b50c29 0x7e40cd4223888a) (w 0x89e48686148337 0x1852115c90f0c29 0x249c30a422f9256 0x91e48486148467)) (q (w 0x93a12bc26b0c29 0xe9430a424f83f2 0x96e0fc82e084b3 0x185212ec5750c29) (w 0x8b430a416182c2 0x9863ad8614845b 0x1852059c1f90165 0x216c30a41f98ee2))) (q (q (w 0x8a6114861484cf 0x1852029c0530c29 0x1cc30a40e581ca 0x9ae396861480e7) (w 0x3419e84810ef1 0xc31a400d801e 0xe40c3817a801f 0x1c0a079c0f3043e)) (q (w 0xdd41a241878ada 0x67e1c9819e84db 0x9c61cb83f30799 0x13ba03bc0770175) (w 0x4c317429188f2 0xa9e11186f08537 0x24ca096c12d0ac9 0x164c09642ad839a))))) (q (q (q (q (w 0x9c61e78270825b 0xac633286830d6d 0x66215bc241030d 0x114445b42bb8f52) (w 0xf2442842bd878e 0xb41e842c5817e 0xc9c10540e781ce 0x15622b8054858f)) (q (w 0x10fc25a84790415 0x69607381a48417 0x19942cf874f069d 0xb261e28453057e) (w 0x147c356800b0041 0x861c9820a8017 0x2e2e080c10015 0xf2447486690041))) (q (q (w 0xf1c22882b08043 0x128c26b88c08417 0x6ce0d988ee8563 0x4da165c3e50ded) (w 0x9f4087415f82be 0x9f4235410f8dea 0xb561f285b8859b 0xd84200811701bd)) (q (w 0x66c26240df8906 0x58a08bc4a303fe 0x58e228859f0d06 0x18320cdc2b90f51) (w 0x126c2a541ff8466 0xae643480088467 0x8d61da82350c0d 0x21e0438045050d)))) (q (q (q (w 0x20620aec15d0c19 0x14ac0cc41438286 0x22c14042878422 0xaee0b082ba8503) (w 0xb5e04b81a30359 0x334170c1610331 0xe442ff42e58c52 0x3340f442ed8c4e)) (q (w 0xbce465860c85df 0x22180c3d506a1 0x66410880c70446 0xc0e10781c70f46) (w 0x4b42f1430d8d7e 0xbb43cb80730d4e 0x1d42ef86310c56 0x35418186bd0146))) (q (q (w 0xb9418683230536 0x11943154073802e 0xc0c03a8073025b 0x5c172830d0536) (w 0x18c4096829a80e7 0x3a4072412d89da 0xc0c03a812d00e6 0x1ce172830d002e)) (q (w 0x18b2025c04b0c19 0x251c30640e58006 0x18ac1bc849081d3 0x76c3bd8122825b) (w 0xc3168631078e 0x4ec096838f0192 0xacc155412d8bfe 0xc6445d86a70abe)))))) (q (q (q (q (q (w 0x1e5409182c10ba2 0x12641c783230e1a 0x3942328091078e 0x18ac06480730c62) (w 0x19fc091c12d09ee 0x1414323412d80e6 0x18c2096c0c9025a 0x1cf437085c9079a)) (q (w 0xc8c0398123025a 0x1ee400440c98192 0xc0668309108e 0x48e064862906e2) (w 0x1dec41b82710c61 0xdc4039862b0bfe 0x4540a3813b028a 0x32606486290246))) (q (q (w 0x48e27b84ed0c8d 0xa6c31483410c5d 0x220c46e40c98192 0x4b619580cd06da) (w 0x4ee31784f31141 0x4ec064c0c90c4d 0x51612880c88277 0x3240a3c01d0c55)) (q (w 0x3342fa812c84a3 0xcac41183770006 0x1fa43cd412d8192 0xf342ff803b0ef6) (w 0x23441e385d10cce 0x10cc128812d0c52 0x1cc22881450c1a 0x1ce07280c90276)))) (q (q (q (w 0x1832096c0a504d9 0x1cc318413b8876 0x1ce0648377106e 0x32612683970975) (w 0x7420a2c18d0c19 0x8b2053c0a702b6 0x29c00480c7012e 0x25e2f6825d051e)) (q (w 0x180a053c2a70bd9 0xe407680a306f2 0x7a4115817b0062 0x17b404b8119014e) (w 0xe608f8115024e 0x25e093811f0be1 0x1aa201cc4390071 0xf9c30640a38646))) (q (q (w 0x31e2758108814f 0x44a076c00308b9 0xc29e41098006 0x56e3c8829a8227) (w 0xa6a0c6c00309b9 0x4fc0ed41e98ed6 0x946266829a83b7 0xa5a12ec1c90981)) (q (w 0x2d414d426d8866 0x9c621982ac816b 0x19a00cc1410031 0x48401040678636) (w 0x1609a80048043 0x1832006c0890019 0x144306414183c6 0x13e027860c80a3))))) (q (q (q (q (w 0x1832024c0490c19 0x564306416f82de 0x5ce0b9860c82b3 0x18320c5c18b0c19) (w 0x5f40bd418f831e 0x5de120817682f7 0x18820bec3850d99 0x78e00185f300e6)) (q (w 0xaca14bc38f1245 0x25400442a7887e 0x25641887b90612 0xcac42e887708b1) (w 0x88426b84908557 0x33441d8365007a 0x5ea01ec8770006 0x4ec14584d711ca))) (q (q (w 0x124432e821f043a 0x197210fc003019a 0xec437e42ad8276 0x68443e82b385b2) (w 0xaca172c32b0006 0x16d2159c32b07ca 0x66c36b4303815a 0x68415983030337)) (q (w 0x1402159c2e50006 0x33415542e58276 0xcbc07880088607 0xcac0af40f18912) (w 0xc26422885c82bf 0xb4c17580b3059d 0xef40b48420859f 0x167c34187db06c6)))) (q (q (q (w 0x3c43db42d388a2 0x14e24986bd00a6 0x742078c8d30571 0x133a00fc0b1003e) (w 0xcac18440b18dba 0xbc019885c8573 0x8740e0817a805f 0xce0fb80cf0b5a)) (q (w 0x672029c22300a5 0xa240fa822102de 0x4ec24740cf8b1a 0x9a611c826883eb) (w 0x10fc10081e705a1 0x6f40c541e78cb2 0xe640d942018436 0xf4c0f588090d02))) (q (q (w 0xa04045817907aa 0x5e612080bf0526 0x6ce02281510411 0x972104c3c70181) (w 0x71e0e381fb02de 0x12e02580510011 0x1460b980d10455 0xbf2013c02705a1)) (q (w 0x75c0ab41fb862e 0xbe4026847482af 0x10fc25d404d91d6 0x75e27d82330a1a) (w 0x1a9c33385450549 0x5040dd4233871e 0x97609583568377 0x18c0d882e7063d)))))))))) (q (q (q (q (q (w 0x148a031c05b00d2 0x1a60cb828b04aa 0x87427283e909d1 0x90a034c0690442) (w 0x121403441b1812e 0x7ec38b88f680d3 0x7e2121c6ad11aa 0x1fb212ac10504c2)) (q (w 0x3340cc42818726 0xa2e11c87fa8333 0x126024804f0011 0xba2027c237004d) (w 0x1a410e4237827e 0xa040fd85be80d3 0x180a140c17d03a6 0x90411f8645110e))) (q (q (w 0xa9649786388527 0x44a0eec7e903b9 0x362067c0cf032e 0xd7406740d983d6) (w 0x85c29840cf8562 0x65e04684e70946 0x18c404680cf113d 0x146c00680e2819f)) (q (w 0x154c05c86d50d4e 0x9c12980050aa2 0x4d406c85670a1a 0x54c10340058116) (w 0x2f405c86d5002a 0x1bac14c86810aa2 0x173c28680270d8a 0x3609a808b062e)))) (q (q (q (w 0x9a00ac381019d 0x1c444987d7062e 0xf3c13e80d90142 0xe341c1808b026a) (w 0xab42f64015802a 0xf2c17b4015802a 0x1c62ce85a70bb2 0x64a050c43d08d9)) (q (w 0xe8c03885630ab2 0xb540464071875e 0x5431340b98d12 0x112c127401585ca) (w 0x26c2738531022e 0x2f60018689011a 0x2ce12d80b30571 0xdac00181a10595))) (q (q (w 0x1942e28631019f 0xe0408bc8f101c7 0xe3c31341538c5e 0x18bc00a81530327) (w 0x45c3134015802a 0x25208bc381071e 0x65c318409586e2 0x7ae0e987b082a7)) (q (w 0x54e1c0862f02a6 0xa3c05e81eb0c61 0x540a9862f0702 0x25200ac0e5022e) (w 0x9d40064095819a 0x1618b800504f2 0x33410f84890079 0x21b4059400d86e2))))) (q (q (q (q (w 0xc195836b0fee 0x4dc1858868807b 0x2ce1b5875104de 0x74c22880971039) (w 0x13c432383bd09e2 0x1fdc2d881970166 0x189c001862d0b8a 0x2ce44a8626812f)) (q (w 0x4ec07d4097812e 0x25c172863306de 0x17c204bc0150702 0xfe1de8241007e) (w 0xfe01f82b30c8d 0xfc030c3df00c1 0x1fdc03a80650b8a 0x63201fc62f06d6))) (q (q (w 0xf84200830701be 0x18e406fc4eb018e 0x18cc2f7836f01f2 0x18bc001803f001e) (w 0x541c080970166 0x25e00a862a807f 0x1c01940b3836a 0x9f428a40078006)) (q (w 0xb8a07dc2410067 0x3642a784410d06 0x47c13e85430836 0x3ec2f9808b03a6) (w 0x11fa06cc4990006 0x245c10180fb8806 0x15442cf86d5086e 0x74c14c81b30a9e)))) (w 0x45e045811f0866 0x37e1b7800301bd 0x90406f81170bed 0x22f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(1,231),(2,240187571588616428373106139161),(3,14429610025),(5,71282386830211538155563355019491328018),(6,17114521753),(7,14227914836),(8,172883715313530216542085374716099277717545),(9,16979255381),(10,968327252440260661),(11,15100747828),(12,77380661308244735986737297),(13,140202833617053),(14,15101239489),(15,118211795263540),(16,563003285574361113),(17,7140101464689898725326547042115604),(19,3320765255824458596401),(20,572010483352510493),(21,1035897739793670192),(22,10330568516987066195975),(23,972895731307323527),(25,4686036001304858820649),(27,15436669071),(28,4362502177),(29,117108525703313),(30,8117535783460545953845),(31,7932807067969532731445),(35,10330361342607443001361),(36,80274080735272),(37,84122438541352),(38,517290349103961353490706702832027484667948),(39,792319407395271588921607594016),(40,118206560108584),(41,118761551241268),(42,103373488217656165558485017),(43,1540284404982276118),(44,1153060607593136285),(46,4219246330294658315468693994274948),(47,1720444883556819009),(48,1013432526135009477),(49,4543725269871864853119043906969736),(50,120960709206212),(51,436900845264011281),(52,9408875427566387183766),(54,4612122919274396909628),(56,11602052034090931229056670772295322371312633249820),(57,1581209),(59,3468379716619109343251),(62,1144037465621504206),(64,10330361346456203501573),(66,7140200500497504497101394130837533),(67,18135842833758628912242693),(70,140204712902876),(73,14647975849153043628057),(74,118208238690457),(75,1008924520272633909),(77,140204712886460),(78,1013428677709635731),(79,117107988783156),(80,71632913564290688572063776),(81,38388006850642804872552468),(83,9932537896),(84,47834460299289),(85,139103790956628),(87,117108525670452),(88,38387896273750158727315488),(89,1139528909466378293),(90,4685864854623413837849),(92,140204712886487),(93,3468379716618840866835),(94,77078356043844035328311349),(96,12618036868861837647879),(97,977386678698819648),(99,17114603739),(100,14020088505352818434077),(103,1148540514956124357),(108,3083240734307285050767990132744233),(111,140202833838295),(113,120960709206142),(114,102),(115,123622995624119417853706265),(116,17114341416),(117,4686022481711024578585),(118,122060220833998),(119,4686036001304858820633),(120,7969961830872345886852),(121,576949579511410225524986028182),(124,4686036001304858763289),(125,487301631484040124940824243159449825779716),(127,38388006922706997457100825),(130,106115556941876),(132,139098489405536),(135,4686035992508765798432),(136,114860939934234693262360653),(137,140204712640686),(139,20554820149605754095605005072262526352944739557417),(145,141300197212256),(146,4685968438514355142688),(150,123709353599129),(152,1441187618913198097),(155,1139530566922313934),(157,1908776),(160,106114751537192),(161,314470019017617731374547206164),(162,1044926384022028328),(163,14295769184),(170,31133160660864922755940356),(171,13577299091390355480593),(172,11611185192),(173,4685864854623078293529),(174,11073388584),(175,77380661434344426041958613),(176,12953575476),(177,15237582619218283053094),(178,11074052148),(179,972895731307413637),(183,11745419304),(184,139103053717710),(185,11208286248),(186,4612122917624860950560),(187,5699666614769359649473808560234516),(188,37782141979267693182976025),(189,1035923583015108649),(190,1585335794821455904),(191,139103792013525),(193,89467594885833178573250598),(195,309512817513543179895493099540),(196,33249297399070480161701920),(197,1044931881714614312),(199,1044931881714384936),(200,1139529467276009619),(201,116556621946973),(202,15571001497),(203,1148557007966101661),(204,118210251923508),(205,972895731307438228),(207,563003284903133216),(208,1148544363515281623),(209,12013690932),(210,7140101464689898725333144715919385),(211,4612122919274396745760),(212,12617556020),(213,15938549880221713530900),(214,97867541938228),(215,130302598029444),(216,53174799460728737301105959602655404057),(217,257509664014224383753630941189),(218,16980386007),(219,61147003097276738669403987538239389737),(220,140204712779969),(221,7121298999745717608488),(222,12819341489),(225,103366039601204),(227,106115556081704),(228,1466420),(229,1153061709319626924),(231,77380587476228595309355165),(232,11007066164),(235,14611532742961547296828),(236,97868145918004),(237,140750441652369),(238,13577452217076690985001),(239,139100905914420),(240,106390084249001693230407705),(241,6845628440),(242,864788446912544809),(243,51177813408817849838684585882103726086),(244,1878068120661958733),(245,572013784034975785),(246,9445602264933595496623),(247,97866468073524),(248,1967628966458616865710637108477956),(249,139101174136884),(250,2097192),(252,103364026220596),(253,193520556695584),(255,12616892456),(256,8560140528398481260584),(258,139101174267956),(260,103367843513969610435272711),(261,15237582618668124790806),(262,1153061709319733421),(263,12617678900),(264,12751790132),(265,11611119668),(266,13577375654783446548521),(268,117108995498036),(273,10268745780),(274,126035017979635242799349786),(275,139098758258740),(276,109411675840564),(277,11141300276),(278,105563183808564),(279,5608481308422950846488),(281,15385147560759206051860),(282,1135023664799686749),(283,554659404400796448865003880584),(285,940872212810579066202561560605),(289,129667624767246152186986521),(291,8265010621120264962076),(292,11363433064927097757716),(295,7084410015748688412725),(296,3579091736499086163988),(298,106113409269812),(299,139102516387892),(300,17114832948),(302,1585320400315981849),(303,131407076245671),(304,86321663098932),(305,3579091711206292111377),(307,117109934825524),(308,1387177408666705940),(309,106114818875444),(310,1612345298024521769),(311,9445872504552818409685),(312,1657381293090267177),(319,1153044664272191640),(320,871606506334599787191082418201),(323,963874784063692852),(324,17114325164),(325,1711436584052023349),(326,105562780344361),(328,4612122919273859915805),(329,554662125221656728397125492789),(331,114852565035850290759737397),(333,8322211925),(337,1134992872366907445),(338,9371900838335818244189),(339,1459235006060208132),(340,1153027620096827559),(341,8486475169637701501078),(342,14429659176),(343,232759023736076107085114449942),(347,37782326356629839856009236),(349,118210453078068),(350,38388006922706997792661536),(353,3320801285721727492102),(354,37782510945686459863269401),(355,436899747497435161),(356,15237479035876695269455),(358,38387453529391985894891552),(359,4665489063319903932123921270374453),(360,224306412503116),(361,124829560837006696595128423),(363,90170222338100),(365,14021056788617746849869),(366,37480131907821365780660252),(368,12953239604),(370,14430150696),(374,116558702321757),(375,118209245290548),(376,139103322153148),(377,1769512),(381,139103322153108),(383,77380587521267341637361870),(384,1540278906820091926),(385,8486475169637701501081),(386,9445746396616225054880),(404,1540282755445891091),(406,15435898921),(408,15237582619218283118654),(413,12751806599),(415,217707664891948),(420,16980386005),(429,864776896871931929),(446,29017651143494064922656795),(451,871539107576165385276068249604),(458,15237582619218283315287),(464,117110941655092),(467,1261055728781828116),(476,89464347790445215167488005),(477,1135030266232430748),(480,1720444883556851799),(488,1842001386330562566),(523,16980385816),(531,11806479192865823432745),(545,4575283464424686731308),(555,188022595969049),(557,4686035992508765798425),(563,15101264065),(586,15101255873),(597,4612100396326712680473),(609,38388006895683748143300637),(616,1153027619224346784),(621,11363757328498918924313),(638,213856219611140),(639,990910679572783237),(640,15571017941),(647,17181122644),(648,1445714860993806384),(653,3449113),(655,3514649),(656,3547417),(658,12987070831177568526401),(659,3547421),(660,1540300897388216345),(661,963853893275656326),(663,13614165527149926465544),(664,140202699579596),(665,563000535318634528),(666,3481897),(668,14564368470),(673,1441221704109391897),(675,218254266122244),(676,3547445),(684,3547457),(692,762589200042650530363560067078),(696,17114603733),(697,4686035992508765700121),(699,15385147558010427047996),(700,31131979875570177766735876),(704,1711436586065240109),(705,1715907196182929440),(706,9372080965826292457557),(707,9371513496330056687701),(711,9445872497405791477908),(714,257506036793989633953746829320),(716,27808430166941764950343700),(717,75864707303737255176667168),(719,3383655),(720,3449191),(724,436899747228983321),(725,139653010940109),(728,117108525670534),(729,3481969),(733,37782510954692559136620573),(737,3800466176182080241686),(738,122060556394709),(742,139652338819167),(751,81917106159640),(757,16845881510),(762,8486475169637499846793),(808,2892057),(814,15571017881),(818,3383639),(819,3416445),(832,19647258394216945212899348),(833,3383679),(836,140204713017564),(837,14563876948),(838,14563311640),(840,14563409944),(843,3121473),(844,141295700901952),(851,3416405),(853,29319919527919614859722784),(854,3514721),(855,29319919527907518755242016),(864,3137905),(865,1855536379099480096),(866,3320765255823988736044),(869,9408848401570375147672),(871,1441256888481480736),(874,3416373),(882,9297843613625530097688),(883,725165861937872960),(887,38388006922689403593031712),(888,10268893316),(891,119861063303365),(895,1157541660923166784),(897,1441187618913329184),(899,1148555359906439358),(900,3449175),(910,3449129),(917,1585336894332993561),(928,1711437685778513980),(933,37783433305411993916112928),(950,4686035998008135876640),(957,9664471121),(958,16980443329),(962,12987070831177568067609),(963,19647332181193240051105812),(965,1153061709319880894),(967,14563328084),(972,38387453524886736060530736),(975,139650863194285),(977,12953575596),(978,117657945956485),(980,14429642884),(984,572013784034975792),(987,8597155632980245651604),(991,27204041026120535947534340),(993,140200686010534),(994,1035944471051493460),(1000,16040476847),(1001,1153061709319389359),(1003,38387453479834795660148768),(1004,314467903286622320447688351776),(1008,1148555358832672879),(1012,9664077865),(1015,83572547723273),(1017,138548934615101),(1018,4686035992508765700128),(1019,120960709206164),(1033,257506036793998641153001570312),(1034,12987070831177568526368),(1036,29319919527918515347783700),(1037,1585320401456799761),(1041,17181630617),(1043,4612122914324849532953),(1044,17114603736),(1045,16980385945),(1050,17114603673),(1051,17114529985),(1054,140204713033921),(1055,16980312257),(1056,314466089897982970494594555924),(1061,33249297399069380650074144),(1062,7969961801733609947271),(1064,309514329740872988338164072470),(1067,62870636553997930703454343),(1070,972895731307823254),(1075,1153061707239014572),(1078,990910679573217413),(1079,1261037034668236822),(1083,972895731106570390),(1086,1148536116775346326),(1098,990910129816969369),(1102,1441187619047702569),(1103,17114833112),(1104,17181614233),(1113,16040902799),(1116,38388006954232195318456352),(1122,4686036001307006566432),(1126,17114603735),(1127,17114661089),(1128,14093884498193632993367),(1140,1585320401457225760),(1146,4686036001304858820656),(1150,1711436585125765173),(1151,1720444885033345118),(1160,2089311044680134223620899460161575),(1163,11363487112520941248532),(1165,1153061709118423233),(1178,10201260055)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2614024,get4 s2614024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2614024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x36408b80df0c95 0xe641c480030702 0x25c01f80b30c5e 0xfc09e8094807f) (w 0xdbc179403f812e 0xfe04b803f0167 0x18bc01e81b50c65 0x37c0778638812f)) (q (w 0x3c31985ef0482 0x18ba007c03d012e 0x181204bc62b036a 0x18241ce800301f2) (w 0x37c04b839d0bce 0xe0400783810c56 0x1f62007c03f002a 0x14c4323811904fa))) (q (q (w 0x180c0018643056a 0x19415683bd0526 0x19204bc6330b8a 0x18d4030c5c500c2) (w 0x6d431782a30066 0x18e206cc0970006 0x25c06f80d900c2 0xfec025884c81b3)) (q (w 0x21b445080990012 0xdc419585c50fee 0x25e04b80d90c4e 0x85413b827b0885) (w 0x15042d7889d0492 0x10cc06682d30a9e 0x8fc047837103a6 0xab400186430c8e)))) (q (q (q (w 0xe6c1ce862f017a 0x23e14783810c06 0x20ac31782a30065 0x4243174033811e) (w 0xc0198605073a 0x366415862e8067 0x37c0198609073a 0x25c1568381011e)) (q (w 0x541c0803f001e 0x563cf824e801f 0x186c30f838f0c45 0x186427981ce8067) (w 0x3c1c08065007a 0x131415485ea807f 0x16613280590506 0x162047c28303d9))) (q (q (w 0x186417684f30702 0x16201fc00f007e 0x23c0ce405989e6 0x132424284a7088e) (w 0x18aa047c4f3098a 0x3c30c403f807e 0x37e1b58490812f 0x1dec22887e90f31)) (q (w 0xa8420680630c5a 0x9cc3d1829f053a 0x1ea428082ab065a 0x17141de886d0006) (w 0x1fdc2d8802f00ca 0xf4195836b0702 0x18ac04b80df0702 0x18ba017c36b05e6))))) (q (q (q (q (w 0x1b942f740978326 0x41c037810a81bf 0x564031805b0092 0x4fc0a081bb0f46) (w 0xbc04b862a8093 0x65c05e402f807e 0x73c01e403f8c4a 0x164152405b80ca)) (q (w 0xfc02d83810172 0x3c25786990702 0x17140678064807f 0x1661c086250066) (w 0x18e202dc38101c5 0x5ec3e140638b0a 0x138c06884850fa2 0x13b400180691236))) (q (q (w 0x97c26f4069850a 0x1be10e8221090a 0xf94037835d0921 0x13b4001828500d2) (w 0x16e02d806300d3 0x16c17280e900c5 0xbc007803f00b2 0x48c03481f4807f)) (q (w 0xbc01f861f0c8e 0x3c30c8495001e 0xc0a01fc2ad005f 0x4dc25284c7002a) (w 0x19400185010812 0x32c43b8073017a 0xdc4195886d0012 0x186c31187f70132)))) (q (q (q (w 0xe042fe8391072e 0xbc039800f0c3e 0x16bc06682d2802b 0xdc4312845108e6) (w 0x3540f180730866 0x4e42f0828d0636 0xe0405c809500e6 0xfc00a88950066)) (q (w 0xbc03983810c3e 0x18430d4015801e 0x1cc06c8381073a 0x252019c0730bfa) (w 0x541f580330dce 0x16ba007c00f005e 0x56228847305a6 0x109a017c23d0885))) (q (q (w 0x90413e87410d2e 0xf3c09081428067 0x18b40458451007f 0xc1b586270bda) (w 0x18c41b7862b001e 0x7340b5852e80b3 0x139c0fa405b84e2 0x1862031c05900c3)) (q (w 0x18c317882701d2 0x1641b585ed0c4e 0x3a425580c280c7 0x17c431980610c8a) (w 0xdac007834d00c6 0x1e2a031c05906de 0x167422785590d9e 0x206204ac3f71096)))))) (q (q (q (q (q (w 0xc6400283c3064a 0x186409a81d3012a 0xc19684e700d2 0x1a430c40058116) (w 0x143178095904e 0x18ac1b585ed0c4e 0x3c1b7805900c6 0xeec03e80ec80b3)) (q (w 0x164179403d807a 0x1f6056816680c7 0xb3a04bc4e702bd 0x1bdc16c80650762) (w 0x684195885d10fa 0x7ac30c40658006 0xc3168059107e 0x14313409980c6))) (q (q (w 0x26431881a1012e 0x17b402c8003001e 0xa7c11b400580c6 0xaac43b85f5006e) (w 0x1ea201bc32b10ba 0x16cc0ee803700fa 0xf41e788ff0baa 0x18bc19683eb0922)) (q (w 0x18c4001862d08a2 0x9042c18740806f 0x22c01f403d826a 0xf430c80370c4e) (w 0xc316863108a2 0x1a401bc62f0bda 0x61c03a819a807b 0xf430c81350482)))) (q (q (q (w 0xdc31785ed00ca 0xf404a8626807b 0x18c002862f006e 0x1602c800f0bda) (w 0xde00281b50c55 0xdc019c0330c5d 0x18ac31884670c32 0x18c0028059001e)) (q (w 0xdc466862a806f 0xde1568005800a 0x1ec4315882b0065 0x74c001862d0c62) (w 0xdc00680730c32 0x42002c00f000a 0x12641e383850726 0x174c3848528801f))) (q (q (w 0x4619183d711fe 0xaba019c17701b9 0x1b0a01bc135047e 0xa6201ec2c9062e) (w 0x4d4019403f8a22 0x3e259800e8067 0x125c25887e108e1 0xe5c14886aa80b3)) (q (w 0x15741534063825e 0x199c2bb84fd052e 0x164c03f8091018a 0x49c292825110a2) (w 0x19614d8241071e 0x21ba03ec119021d 0x18b449a83950a2e 0x18c203fc5ed0006))))) (q (q (q (q (w 0xf1c31785ff0986 0x22e31880050c52 0x1fa048c0290c31 0xf1c279848f0862) (w 0x1431485ff0122 0x1fe045862b0c62 0x17fc03f812b0bd9 0xa4318407f8c56)) (q (w 0x18ac2ff80730c32 0x284344402980fe 0x123c0b8844f0862 0x6e441e837b077a) (w 0x128c27388371236 0x34c0d7885680ff 0x6fc0fb86890f4a 0x1f4c0b8806f1166))) (q (q (w 0x20f418a877b0226 0xc03f82850372 0x24d401b406f89ce 0x4ac03786190792) (w 0xa42f685ff0c4e 0x143c00286290026 0x18a4009802909ce 0xb12009c62b000a)) (q (w 0x1431485ed0256 0xbca014c397049a 0x167c064823b04da 0x164423b82bf0cce) (w 0x1d2c031868b0b26 0xc31685bb07e2 0xe5c12680050c52 0xf240398619025e)))) (q (q (q (w 0x18a431785ff0052 0x4e3158013000a 0x17da014c151010d 0x18a201bc62500e6) (w 0xdcc1794063800a 0x1fe27581f480df 0x186400e80a90c4d 0x17b2043c01300c6)) (q (w 0x21c045c61900e6 0x24627881f4810f 0x11441e081b70429 0x8340e5409583a6) (w 0xbfc17a80950c62 0x189c1b983a904de 0x16cc48b862d0156 0x15442aa86830daa))) (q (q (w 0x24419687030a9e 0xc317829b09e2 0x4a4041823f07d6 0x1bc313409180c6) (w 0x18c204ac23f02b6 0x1fe031809500fe 0x245c26d826901f5 0x153c2a8859f0daa)) (q (w 0x1c0c0d9838b073e 0x1fc19681d3056e 0x8fc00180910c5a 0x21c00981290106) (w 0x20e20b862e80ff 0x18c2048c69105e5 0x20c348882900fa 0x21c11f801307d6))))))) (q (q (q (q (q (q (w 0x17fc002807f0c52 0x9941d9808e8027 0x189c30c80130c5e 0x1f600286290536) (w 0x1c4193849f01d5 0xe542c883f111d2 0xf1c09a829b01fa 0xf1c09a8451059a)) (q (w 0x18c2038c0e50c56 0x18a403e807100c2 0x1863178013000a 0x178c0ab86c100bd) (w 0x65409c84510862 0x12c44f80f50c62 0x1a342f68191014a 0x4c31480e50536))) (q (q (w 0x1f400280610c56 0xbc10a404b8c5e 0xc6413d82770e06 0x6243eb854f0b5e) (w 0x74c22883c70416 0x15a017c433026a 0xfc2a782dd0cca 0xef421e87030d5e)) (q (w 0x26c04686890462 0xbc0e9829b0c62 0xecc09a80fd0b86 0x4c49a80e50866) (w 0x35402580050c52 0xbe315862f00fa 0x3940e987b10c55 0x163a01fc07d0096)))) (q (q (q (w 0x17b431880a509ce 0xa6c346803f0766 0x14314802f0026 0xa6c313402f8c5e) (w 0xbe01780050c52 0x9bc081830505fd 0xdcc27883ad05e2 0xbc31782fb02fe)) (q (w 0x18a414d86270026 0x1040c7402f800a 0xf440b480db0276 0x7ec23e82d1083e) (w 0x24d41a880570242 0x44410485a101aa 0xf1c24c85d10cce 0x174c38485d70d5a))) (q (q (w 0x114446885d90a42 0x12dc1188048807f 0x2314395838108d2 0x178c0a0803f0242) (w 0x175c33386ad1036 0xf1c30c88d10ba2 0x39431584510932 0xfe01780630026)) (q (w 0x186401f80e90c61 0x1061e48062807f 0x1644290866500a9 0x90409a819f0b3a) (w 0x155c02782988093 0x24d401980790016 0x39402483f5062e 0x18c0cf8041034e))))) (q (q (q (q (w 0x4d4017824101aa 0x39a005c62b007e 0xce2a982d10a36 0x15a415f80d706a9) (w 0xe141f6827103ce 0x12e419480c1034a 0x16cc3568581096e 0x14842a486670e12)) (q (w 0x17442e985d50bae 0xfe24c88ff0bb2 0xf4014819f0f7d 0x1dec099826300da) (w 0x18c427681db0bc6 0xf24001832d007e 0x3e00782bc8053 0x2ec29a83b902a9))) (q (q (w 0x39c1e881cd0a3a 0xb0416886c51222 0xe14163403f857e 0x92c11c8021007e) (w 0xf24001832d0242 0x1dec02d403f8052 0x840ed86c50fde 0xf4007863109da)) (q (w 0xc19680d502ea 0x8e4125803f0242 0xca007c3c90052 0x1c0c01e819f034e) (w 0x3c30c8241026a 0xc19680e50792 0x2c031802f0026 0x1cc30c400b8c56)))) (q (q (q (w 0x3c00585ec801f 0x19c01d85e2801f 0x18a42f682410792 0x14315800f005e) (w 0x1bc005c0130016 0x2c00e86188043 0xbd421f837c803b 0x127414588fd044a)) (q (w 0x151c2bc86f7067e 0x7f403a80790696 0x614023814f02a2 0x199c38e851b0306) (w 0x1fbc09885510aa6 0x31c00c89350bc6 0x9407c863109d6 0x18c07284ff0012))) (q (q (w 0x74147824103a6 0xcdc01780fd01aa 0xdcc04e83ab07d6 0x84196800b0026) (w 0x4b42f640198006 0x2e009800b0032 0x2c31383c900c9 0x14314862b001e)) (q (w 0x3e08f8178800b 0x18c2005c00b0c4d 0x39430c801b0022 0x14017801300c6) (w 0x2a008c08b0016 0x18c0178011001e 0x2c1f580908017 0x23d4072400f800a)))))) (q (q (q (q (q (w 0x440e9802f0482 0x20d42f6400f801e 0x14005800f0c62 0x141bb8052800b) (w 0x3e00380f08017 0xb941b581c9003e 0x59415d4011800a 0x17b2009c005040a)) (q (w 0x70410040198016 0x7fc053828703be 0x1409d815d0392 0x6e31780110016) (w 0xe542a785910109 0xd6c2ff832d007a 0xc3be82570c32 0xe1a00ec005078e))) (q (q (w 0x4ac03b8081005a 0xe542ff85170b22 0xf1c00e843104ae 0x18ac001862d000a) (w 0x18a400c801b0692 0x18c2008c62f0022 0x4400cc00504b2 0x58414340118c5e)) (q (w 0x6b200dc00503e6 0x7600281a3013e 0x20401681f10045 0x7e095878504ba) (w 0x62c0a281bd0675 0x74004802182e6 0x724133815d03fe 0x8c422d401d800a)))) (q (q (q (w 0x140e480af0386 0x7609d801c8047 0x72429c800f0c51 0x844004400f800a) (w 0x84c3db8289065e 0x7241338219015e 0x3a012c0050926 0x1400e81c904ce)) (q (w 0x146c356801e801f 0x17fc38185530aae 0x7e25785ed0fe6 0x12bc24884f9004a) (w 0x2c00783eb003a 0x140088039051e 0x34c0358000804b 0x16541088043008a))) (q (q (w 0x2dc11882890d02 0x53411681c30c62 0x86405782130046 0x1a3400f81d301fa) (w 0x7419681c9066e 0x2c007834d0006 0x940088039051e 0xf242cd4001800a)) (q (w 0xaf411886310e0e 0xe5c0fc817b038a 0x844143821b0256 0x18641d081610bfe) (w 0xc008808b0c5a 0x2c1a6801d0392 0x60078001000a 0x74c2f685730c61))))) (q (q (q (q (w 0x74008800b001e 0x2c2b8862a8017 0x40a386190002 0x48428f82428003) (w 0x3e14d86288017 0x155c14086510361 0x74c06a83eb0016 0x2e09a838f0a66)) (q (w 0x722008c0050385 0x140e8401d800a 0x8e00281a8803f 0x77a012c00503b1) (w 0x140f74029800a 0xbe002820e805b 0x88a019c0050421 0x14113403b800a))) (q (q (w 0xfe002822e807b 0x962020c005048d 0x140b04043800a 0x11e00285de808b) (w 0x5a024c0050459 0x141154017800a 0x13e00282288097 0x412029c00504d5)) (q (w 0x141304055800a 0x16e002815c80af 0xe202fc00505c1 0x141774039800a) (w 0x18e00282d680c3 0x29a032c00503fd 0x1415d4067800a 0x146002805080d7)))) (q (q (q (w 0x952036c005038d 0x140cc406f800a 0x41bd82f2800b 0x5e00b85ec80e3) (w 0x204a03bc0010c4d 0x2203cc1d5023a 0x18e02d803b00c6 0xbca02bc05700cd)) (q (w 0x18ba03ec34d0f1e 0x16c100816f0052 0xa609d8065003a 0x3dc08680270529) (w 0xc5c2ff810102fa 0x164c29381e1102a 0x8cc0cf81ab0aa2 0xa42f6862b071e))) (q (q (w 0x1d4032823100fa 0x15c031803900ce 0x3c013c0b300a2 0x9c038402980ee) (w 0x16c09d802100c6 0x28c2fb405180ca 0x19c03a8629007e 0x18c0148077004e)) (q (w 0x233c02d80650042 0x17fa014c13b00a2 0xa43148631016a 0x8402b8051119e) (w 0x16c01380770276 0x1b430c402180ca 0x122010c02100ca 0x9e00e802d0f52)))))))) (q (q (q (q (q (w 0x85423982df0585 0x58c19885b302da 0x153c2aa849f07b2 0x9f42a180b10fae) (w 0xa6228843303a6 0x21041478047004d 0x1d403b8039079e 0xb613e828f004e)) (q (w 0xc540f285ab00b9 0xd9c01a80310296 0x12c07980150f3e 0x14030804f0012) (w 0x1974378803d06e2 0xb432185f10076 0x1c00e80430032 0xcb4147802703a6))) (q (q (w 0x17b2002c0030042 0x1414784f91046 0x1400685ec800b 0x74c001802a800b) (w 0x191a003c6310042 0xc00386430052 0x14010834d0072 0x18bc005862a800f)) (q (w 0x1dc00280070086 0x1bbc31640058042 0x140da862f04fa 0xc01c802103a6) (w 0x1600288cd0c62 0x12411880b710a1 0xe3c40c80750022 0xf24313829b0646)))) (q (q (q (w 0xa3c00e80010c56 0x1e00286290072 0x1fd4092829b0f89 0x18a401c80030002) (w 0x2601081d3000a 0x132003c017000d 0x91435386670b66 0x147413c82750966)) (q (w 0x1e1c2cc86810a32 0x2e19180bf074e 0x75c0f482db00b1 0xc040498155077a) (w 0x16cc22b835106a6 0x199435386670a36 0x153c2a885530aaa 0x18a2006c323017e))) (q (q (w 0x243184015800a 0xa2400687028013 0x1ec00880250462 0x7400580750112) (w 0x3c0e980070072 0x842198077000a 0xc3168009002a 0x1e11a876c800b)) (q (w 0x18ba004c0050c31 0x4c1e7811b1172 0x18a42f885e708a2 0x1bc039800503c6) (w 0x1dc00480450066 0x18a4009862e8017 0x484003400d8012 0x8c118862b095e))))) (q (q (q (q (w 0x1e004800100d6 0x11442e681211171 0xc003863d0c76 0x114019806f0996) (w 0x3403b800b0012 0x1c24a8628800f 0x1a431840078012 0x2e00480070042)) (q (w 0x400586cb0c81 0x2e003800900e6 0x190443383f909a1 0x14c24a846709ee) (w 0xc00e821b02f6 0x2402280330042 0xaf2003c00b000e 0x17c42f380df0236))) (q (q (w 0xbc02a800503c6 0x17c02280330a56 0x24039801b0c5e 0x2e0008007069a) (w 0x56c02080ff0c09 0x18bc00180770016 0xbc02a82310036 0x1c1a680730a56)) (q (w 0x2402f80450066 0x147c070808a8017 0x5243f781810a6e 0x13dc19684d1022a) (w 0x14ac00f814d0016 0x17c05b8073000a 0x7410d817b02d2 0x11401980210006)))) (q (q (w 0x2e003834d0012 0x24039800104fd 0xda006c007069a 0x13b437f85870b52) (w 0x24002800d0246 0x60058001000e 0x219c01b80790bc9 0x13440a483f90fde)) (q (w 0x423384f7065a 0x2dc0b4817b0016 0x14c02f80330436 0x140048073008a) (w 0xe80030042 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h28 h36 h44 h56 h58 h59 h64 h91 h92 h100 h114 h120 h122 h123 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2614024 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1310 u28 28) u58 58),Z2482,Z3950⟩,⟨Z470,Z1583,(R u57 Z2928 57),Z470⟩,⟨Z694,(R u37 Z1972 37),Z3322,Z694⟩,⟨(R Z1013 u28 28),Z2329,Z3719,(R Z1013 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2619 u59 59),Z4072⟩,⟨Z496,Z1642,(R u57 Z3118 57),Z496⟩,⟨(R u15 Z784 15),Z2064,Z3439,(R u15 Z784 15)⟩,⟨(R u21 Z1077 21),Z2351,Z3787,(R u21 Z1077 21)⟩⟩,⟨⟨Z141,Z1513,(R u56 Z2768 56),Z4132⟩,⟨Z521,Z1785,(R Z3205 u122 122),Z521⟩,⟨Z818,Z2152,Z3563,Z818⟩,⟨(R u85 Z1166 85),Z2385,Z3873,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1540,(R (R Z2855 u117 117) u120 120),(R (R Z352 u69 69) u79 79)⟩,⟨(R (R Z590 u28 28) u44 44),(R u37 Z1910 37),(R Z3260 u123 123),(R (R Z590 u28 28) u44 44)⟩,⟨(R u114 Z927 114),(R Z2217 u123 123),Z3644,(R u114 Z927 114)⟩,⟨Z1222,Z2414,Z3903,Z1222⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z1314 u28 28) u58 58),(R u114 Z2579 114),Z3960⟩,⟨Z474,(R u91 Z1592 91),(R u121 Z2944 121),Z474⟩,⟨Z722,(R u101 Z1988 101),Z3328,Z722⟩,⟨(R Z1036 u92 92),Z2335,Z3742,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1478 85),Z2639,(R (R Z4104 u36 36) u100 100)⟩,⟨Z501,(R Z1654 u92 92),(R u121 Z3143 121),Z501⟩,⟨Z789,(R u57 Z2080 57),Z3460,Z789⟩,⟨(R u85 Z1107 85),Z2367,Z3816,(R u85 Z1107 85)⟩⟩,⟨⟨Z173,Z1517,(R u114 Z2798 114),Z4152⟩,⟨(R u91 Z546 91),Z1810,(R Z3210 u122 122),(R u91 Z546 91)⟩,⟨Z823,(R Z2168 u122 122),Z3570,Z823⟩,⟨(R u85 Z1171 85),(R u15 Z2389 15),Z3878,(R u85 Z1171 85)⟩⟩,⟨⟨Z405,Z1544,(R u56 Z2871 56),Z405⟩,⟨Z604,(R u101 Z1935 101),Z3294,Z604⟩,⟨Z936,(R Z2222 u123 123),Z3663,Z936⟩,⟨Z1235,(R Z2432 u79 79),Z3922,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1338 u92 92) u122 122),(R (R u114 Z2588 114) u122 122),Z4024⟩,⟨Z479,(R (R Z1628 u28 28) u64 64),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z479⟩,⟨(R u15 Z748 15),(R u101 Z1998 101),Z3339,(R u15 Z748 15)⟩,⟨(R Z1041 u92 92),Z2342,Z3758,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1500,Z2647,(R (R Z4113 u36 36) u100 100)⟩,⟨Z505,Z1712,Z3167,Z505⟩,⟨Z794,(R u121 Z2102 121),Z3509,Z794⟩,⟨Z1128,Z2373,Z3828,Z1128⟩⟩,⟨⟨Z181,Z1529,(R u56 Z2811 56),Z181⟩,⟨(R u91 Z558 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3234 u59 59) u64 64),(R u91 Z558 91)⟩,⟨Z897,(R (R Z2193 u44 44) u59 59),Z3615,Z897⟩,⟨(R u56 Z1197 56),Z2394,Z3882,(R u56 Z1197 56)⟩⟩,⟨⟨(R u65 Z441 65),Z1550,(R (R u56 Z2883 56) u64 64),(R u65 Z441 65)⟩,⟨(R Z615 u92 92),(R u101 Z1939 101),(R u124 Z3302 124),(R Z615 u92 92)⟩,⟨Z969,(R u124 Z2259 124),Z3670,Z969⟩,⟨(R u121 Z1268 121),(R (R Z2458 u44 44) u64 64),Z3931,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u91 Z1381 91),Z2594,(R (R Z4067 u36 36) u100 100)⟩,⟨Z489,(R (R Z1632 u28 28) u64 64),(R u57 Z3106 57),Z489⟩,⟨(R u15 Z780 15),(R u56 Z2025 56),Z3433,(R u15 Z780 15)⟩,⟨(R u85 Z1062 85),Z2346,Z3762,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),Z1507,(R u124 Z2682 124),Z4123⟩,⟨(R u15 Z513 15),(R u114 Z1758 114),(R (R Z3181 u58 58) u64 64),(R u15 Z513 15)⟩,⟨Z814,(R (R Z2138 u44 44) u58 58),Z3521,Z814⟩,⟨Z1154,Z2377,Z3854,Z1154⟩⟩,⟨⟨Z284,Z1536,(R u56 Z2815 56),Z284⟩,⟨Z576,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3251,Z576⟩,⟨(R u114 Z922 114),Z2200,Z3619,(R u114 Z922 114)⟩,⟨Z1213,(R u15 Z2402 15),Z3886,Z1213⟩⟩,⟨⟨Z462,(R u15 Z1561 15),(R u57 Z2924 57),Z462⟩,⟨(R Z643 u5 5),(R u37 Z1961 37),(R Z3314 u120 120),(R Z643 u5 5)⟩,⟨(R u91 Z982 91),(R u124 Z2268 124),Z3713,(R u91 Z982 91)⟩,⟨Z1288,Z2468,Z3943,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1311 u28 28) u58 58),Z2484,Z3952⟩,⟨Z471,(R u91 Z1584 91),(R u121 Z2940 121),Z471⟩,⟨Z709,(R u101 Z1985 101),Z3323,Z709⟩,⟨(R Z1014 u28 28),Z2330,Z3721,(R Z1014 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R (R u91 Z1393 91) u123 123),Z2627,Z4077⟩,⟨Z497,Z1647,(R u121 Z3132 121),Z497⟩,⟨(R u15 Z785 15),(R u57 Z2067 57),Z3445,(R u15 Z785 15)⟩,⟨(R u85 Z1103 85),Z2354,Z3789,(R u85 Z1103 85)⟩⟩,⟨⟨Z149,Z1514,(R (R Z2778 u50 50) u53 53),Z4134⟩,⟨(R u15 Z525 15),(R (R Z1787 u33 33) u36 36),(R Z3206 u122 122),(R u15 Z525 15)⟩,⟨Z819,(R Z2164 u122 122),Z3564,Z819⟩,⟨(R u85 Z1167 85),(R u15 Z2386 15),Z3874,(R u85 Z1167 85)⟩⟩,⟨⟨Z400,Z1541,(R (R Z2856 u117 117) u120 120),Z400⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1911 37),(R Z3262 u123 123),(R (R Z591 u28 28) u44 44)⟩,⟨(R u114 Z928 114),(R Z2219 u123 123),Z3645,(R u114 Z928 114)⟩,⟨Z1225,Z2420,(R (R Z3906 u36 36) u100 100),Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1331,(R u114 Z2580 114),Z4017⟩,⟨Z475,(R u91 Z1597 91),(R (R (R u121 Z2945 121) u122 122) u123 123),Z475⟩,⟨Z723,(R u101 Z1995 101),Z3331,Z723⟩,⟨(R Z1037 u92 92),Z2339,Z3746,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1481 85),(R Z2641 u123 123),(R (R Z4105 u36 36) u100 100)⟩,⟨Z502,(R Z1655 u92 92),(R u121 Z3144 121),Z502⟩,⟨Z790,(R u121 Z2093 121),Z3467,Z790⟩,⟨(R u85 Z1109 85),Z2368,Z3817,(R u85 Z1109 85)⟩⟩,⟨⟨Z175,Z1518,Z2799,Z4153⟩,⟨Z547,Z1811,Z3211,Z547⟩,⟨(R Z827 u79 79),(R Z2169 u122 122),Z3591,(R Z827 u79 79)⟩,⟨Z1182,Z2390,Z3879,Z1182⟩⟩,⟨⟨Z406,Z1545,(R u56 Z2878 56),Z406⟩,⟨Z606,(R u101 Z1936 101),(R u124 Z3296 124),Z606⟩,⟨Z943,(R u124 Z2252 124),Z3665,Z943⟩,⟨(R u57 Z1242 57),Z2435,Z3923,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1339 u122 122),(R (R u114 Z2589 114) u122 122),Z4025⟩,⟨Z484,(R (R Z1629 u28 28) u64 64),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z484⟩,⟨(R u15 Z749 15),(R u101 Z2000 101),Z3341,(R u15 Z749 15)⟩,⟨(R u21 Z1044 21),Z2343,Z3759,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1501,(R u56 Z2654 56),Z4115⟩,⟨Z506,(R (R (R Z1735 u33 33) u36 36) u50 50),Z3178,Z506⟩,⟨Z795,(R u121 Z2106 121),Z3510,Z795⟩,⟨(R u21 Z1131 21),Z2374,Z3829,(R u21 Z1131 21)⟩⟩,⟨⟨Z184,Z1530,(R u56 Z2812 56),Z184⟩,⟨(R Z560 u79 79),(R u101 Z1889 101),(R (R Z3236 u59 59) u64 64),(R Z560 u79 79)⟩,⟨Z900,(R (R Z2194 u44 44) u59 59),Z3616,Z900⟩,⟨(R u56 Z1200 56),(R u15 Z2395 15),Z3883,(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z447 65),Z1553,(R (R u56 Z2884 56) u64 64),(R u65 Z447 65)⟩,⟨(R Z616 u92 92),(R u101 Z1941 101),(R u124 Z3303 124),(R Z616 u92 92)⟩,⟨(R u91 Z970 91),(R u124 Z2261 124),Z3707,(R u91 Z970 91)⟩,⟨(R u121 Z1271 121),(R Z2459 u64 64),Z3933,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u91 Z1389 91) u92 92) u123 123),Z2604,Z4068⟩,⟨Z491,Z1634,(R u57 Z3111 57),Z491⟩,⟨(R u15 Z781 15),(R u56 Z2031 56),Z3434,(R u15 Z781 15)⟩,⟨(R u85 Z1066 85),Z2347,Z3763,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z129 65),Z1510,(R u124 (R u114 Z2688 114) 124),Z4124⟩,⟨Z516,(R (R Z1760 u97 97) u100 100),(R (R Z3184 u58 58) u64 64),Z516⟩,⟨Z815,(R (R Z2140 u44 44) u58 58),Z3524,Z815⟩,⟨(R u85 Z1156 85),Z2379,Z3861,(R u85 Z1156 85)⟩⟩,⟨⟨Z287,Z1537,Z2849,Z287⟩,⟨(R Z587 u44 44),(R u37 Z1906 37),Z3252,(R Z587 u44 44)⟩,⟨Z923,Z2201,Z3620,Z923⟩,⟨Z1216,Z2409,Z3895,Z1216⟩⟩,⟨⟨Z463,Z1562,(R u57 Z2925 57),Z463⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1962 37),Z3317,(R (R Z670 u69 69) u79 79)⟩,⟨(R Z985 u81 81),(R Z2271 u100 100),Z3715,(R Z985 u81 81)⟩,⟨Z1294,Z2471,Z3944,Z1294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1312 u28 28) u58 58),Z2487,Z3954⟩,⟨Z472,(R u91 Z1586 91),(R u121 Z2941 121),Z472⟩,⟨Z719,(R u101 Z1986 101),Z3325,Z719⟩,⟨(R Z1015 u28 28),Z2332,Z3722,(R Z1015 u28 28)⟩⟩,⟨⟨Z88,Z1470,Z2630,Z4078⟩,⟨Z498,Z1648,(R u121 Z3137 121),Z498⟩,⟨(R u15 Z786 15),(R u57 Z2070 57),Z3449,(R u15 Z786 15)⟩,⟨(R u85 Z1104 85),Z2361,Z3791,(R u85 Z1104 85)⟩⟩,⟨⟨Z155,Z1515,(R u114 Z2796 114),Z4139⟩,⟨(R u15 Z530 15),(R (R Z1788 u33 33) u36 36),(R Z3207 u122 122),(R u15 Z530 15)⟩,⟨Z820,(R Z2166 u122 122),Z3566,Z820⟩,⟨(R u85 Z1168 85),Z2387,Z3875,(R u85 Z1168 85)⟩⟩,⟨⟨Z402,Z1542,(R u56 Z2862 56),Z402⟩,⟨Z592,(R u101 Z1932 101),(R Z3263 u123 123),Z592⟩,⟨(R u114 Z929 114),(R Z2220 u123 123),Z3651,(R u114 Z929 114)⟩,⟨(R Z1230 u120 120),Z2425,Z3917,(R Z1230 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1336 u92 92) u122 122),(R u114 Z2583 114),(R (R Z4022 u36 36) u100 100)⟩,⟨Z476,(R Z1603 u79 79),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z476⟩,⟨(R u15 Z740 15),(R u101 Z1996 101),Z3333,(R u15 Z740 15)⟩,⟨(R Z1039 u92 92),Z2340,Z3747,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1482 85),(R Z2642 u123 123),(R (R Z4107 u36 36) u100 100)⟩,⟨Z503,(R Z1657 u92 92),(R Z3155 u117 117),Z503⟩,⟨Z792,(R u121 Z2096 121),Z3495,Z792⟩,⟨(R u85 Z1111 85),Z2371,Z3823,(R u85 Z1111 85)⟩⟩,⟨⟨Z178,Z1519,(R (R Z2803 u117 117) u120 120),Z4167⟩,⟨(R u91 Z548 91),(R (R Z1813 u97 97) u100 100),(R (R Z3232 u59 59) u64 64),(R u91 Z548 91)⟩,⟨Z883,Z2170,Z3613,Z883⟩,⟨(R u56 Z1189 56),(R u15 Z2391 15),Z3880,(R u56 Z1189 56)⟩⟩,⟨⟨(R u65 Z434 65),Z1546,(R (R u56 Z2880 56) u64 64),(R u65 Z434 65)⟩,⟨(R Z612 u92 92),(R u101 Z1937 101),(R u124 Z3297 124),(R Z612 u92 92)⟩,⟨Z946,Z2253,Z3666,Z946⟩,⟨(R u57 Z1245 57),Z2450,(R (R Z3928 u36 36) u100 100),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1340 u92 92) u122 122),(R (R u114 Z2591 114) u122 122),(R (R Z4038 u36 36) u100 100)⟩,⟨Z486,(R Z1630 u64 64),(R u124 (R (R Z3104 u92 92) u122 122) 124),Z486⟩,⟨Z777,Z2011,Z3417,Z777⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2344,Z3760,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z126 65),Z1503,(R u124 (R u114 Z2675 114) 124),Z4117⟩,⟨Z507,(R u114 Z1755 114),(R (R Z3179 u58 58) u64 64),Z507⟩,⟨Z796,(R Z2112 u97 97),Z3512,Z796⟩,⟨(R u21 Z1132 21),Z2375,Z3830,(R u21 Z1132 21)⟩⟩,⟨⟨(R Z189 u100 100),Z1532,(R u56 Z2813 56),(R Z189 u100 100)⟩,⟨Z565,(R u101 Z1891 101),Z3246,Z565⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z2195 u44 44) u59 59),Z3617,(R (R Z906 u17 17) u50 50)⟩,⟨(R u56 Z1201 56),(R u15 Z2400 15),Z3884,(R u56 Z1201 56)⟩⟩,⟨⟨Z459,(R u15 Z1556 15),(R (R u56 Z2885 56) u64 64),Z459⟩,⟨(R Z617 u92 92),Z1958,Z3306,(R Z617 u92 92)⟩,⟨(R u91 Z971 91),Z2262,Z3708,(R u91 Z971 91)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2460 u44 44) u64 64),Z3938,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R u91 Z1390 91) u92 92) u123 123),(R Z2615 u59 59),Z4069⟩,⟨Z492,Z1636,(R u57 Z3112 57),Z492⟩,⟨(R u15 Z782 15),Z2052,Z3436,(R u15 Z782 15)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2348,Z3764,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1511,Z2753,Z4126⟩,⟨(R u15 Z517 15),Z1765,Z3186,(R u15 Z517 15)⟩,⟨Z816,(R (R Z2141 u44 44) u58 58),Z3525,Z816⟩,⟨(R u85 Z1157 85),Z2382,Z3866,(R u85 Z1157 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1538,Z2850,(R Z298 u69 69)⟩,⟨(R (R Z588 u28 28) u44 44),(R u37 Z1907 37),(R Z3258 u123 123),(R (R Z588 u28 28) u44 44)⟩,⟨(R u114 Z924 114),Z2203,Z3632,(R u114 Z924 114)⟩,⟨Z1219,Z2411,Z3896,Z1219⟩⟩,⟨⟨Z465,(R u15 Z1563 15),(R u57 Z2926 57),Z465⟩,⟨Z671,(R u37 Z1969 37),Z3318,Z671⟩,⟨Z989,(R u37 Z2285 37),Z3716,Z989⟩,⟨Z1296,Z2473,Z3946,Z1296⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1313 u58 58),(R u121 (R u114 Z2516 114) 121),Z3959⟩,⟨Z473,Z1588,(R u121 Z2943 121),Z473⟩,⟨Z721,(R u101 Z1987 101),Z3327,Z721⟩,⟨Z1025,Z2333,Z3724,Z1025⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1475 85),Z2636,(R (R Z4103 u36 36) u100 100)⟩,⟨Z499,(R Z1653 u92 92),(R u121 Z3138 121),Z499⟩,⟨(R u15 Z787 15),(R u57 Z2076 57),Z3458,(R u15 Z787 15)⟩,⟨(R u85 Z1106 85),Z2365,Z3792,(R u85 Z1106 85)⟩⟩,⟨⟨Z158,Z1516,(R u114 Z2797 114),Z4140⟩,⟨(R u91 Z541 91),Z1808,(R Z3209 u122 122),(R u91 Z541 91)⟩,⟨Z822,(R Z2167 u122 122),Z3569,Z822⟩,⟨(R u85 Z1170 85),Z2388,Z3876,(R u85 Z1170 85)⟩⟩,⟨⟨Z404,Z1543,(R u56 Z2865 56),Z404⟩,⟨Z598,(R u101 Z1934 101),(R u124 Z3291 124),Z598⟩,⟨(R Z930 u81 81),(R Z2221 u123 123),Z3661,(R Z930 u81 81)⟩,⟨(R Z1231 u120 120),(R Z2430 u79 79),Z3918,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1337 u92 92) u122 122),(R u114 Z2586 114),Z4023⟩,⟨Z478,Z1606,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),Z478⟩,⟨(R u15 Z747 15),(R u101 Z1997 101),Z3337,(R u15 Z747 15)⟩,⟨(R Z1040 u92 92),Z2341,Z3756,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1488 85),(R Z2644 u123 123),(R (R Z4112 u36 36) u100 100)⟩,⟨Z504,(R Z1658 u92 92),Z3158,Z504⟩,⟨Z793,(R u121 Z2100 121),Z3508,Z793⟩,⟨(R u85 Z1112 85),Z2372,Z3826,(R u85 Z1112 85)⟩⟩,⟨⟨Z179,Z1527,Z2806,Z179⟩,⟨(R u91 Z554 91),(R (R Z1814 u97 97) u100 100),(R (R Z3233 u59 59) u64 64),(R u91 Z554 91)⟩,⟨Z894,(R (R Z2191 u44 44) u59 59),Z3614,Z894⟩,⟨(R u56 Z1191 56),(R u15 Z2392 15),Z3881,(R u56 Z1191 56)⟩⟩,⟨⟨(R u65 Z437 65),Z1547,(R (R u56 Z2881 56) u64 64),(R u65 Z437 65)⟩,⟨(R Z614 u92 92),(R u101 Z1938 101),Z3300,(R Z614 u92 92)⟩,⟨(R u91 Z967 91),(R u124 Z2255 124),Z3668,(R u91 Z967 91)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2456 u44 44) u64 64),Z3929,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u91 Z1379 91),(R (R u114 Z2593 114) u122 122),Z4041⟩,⟨Z488,(R (R Z1631 u28 28) u64 64),Z3105,Z488⟩,⟨(R u15 Z778 15),(R u56 Z2019 56),Z3432,(R u15 Z778 15)⟩,⟨(R u85 Z1060 85),Z2345,Z3761,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),Z1504,(R u114 Z2677 114),Z4122⟩,⟨Z512,(R u114 Z1757 114),(R (R Z3180 u58 58) u64 64),Z512⟩,⟨Z797,Z2117,Z3514,Z797⟩,⟨(R u21 Z1145 21),Z2376,Z3832,(R u21 Z1145 21)⟩⟩,⟨⟨(R Z191 u100 100),Z1533,(R u56 Z2814 56),(R Z191 u100 100)⟩,⟨Z566,(R u101 Z1895 101),Z3247,Z566⟩,⟨Z920,Z2198,Z3618,Z920⟩,⟨(R u56 Z1202 56),(R u15 Z2401 15),Z3885,(R u56 Z1202 56)⟩⟩,⟨⟨Z460,Z1557,(R u57 Z2923 57),Z460⟩,⟨(R u15 Z621 15),(R u37 Z1959 37),(R u124 Z3309 124),(R u15 Z621 15)⟩,⟨(R u91 Z980 91),(R u124 Z2265 124),Z3710,(R u91 Z980 91)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z2461 u44 44) u64 64),Z3939,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R u91 Z1391 91) u92 92) u123 123),(R Z2616 u59 59),Z4070⟩,⟨Z495,Z1641,(R u57 Z3117 57),Z495⟩,⟨(R u15 Z783 15),(R (R Z2058 u100 100) u120 120),Z3437,(R u15 Z783 15)⟩,⟨Z1076,Z2349,Z3784,Z1076⟩⟩,⟨⟨Z139,Z1512,(R u56 Z2767 56),Z4131⟩,⟨(R u15 Z519 15),Z1782,Z3198,(R u15 Z519 15)⟩,⟨Z817,(R (R Z2143 u44 44) u58 58),Z3540,Z817⟩,⟨(R u85 Z1159 85),Z2383,Z3868,(R u85 Z1159 85)⟩⟩,⟨⟨Z300,Z1539,Z2851,Z300⟩,⟨(R (R Z589 u28 28) u44 44),(R u37 Z1908 37),(R Z3259 u123 123),(R (R Z589 u28 28) u44 44)⟩,⟨(R u114 Z925 114),Z2205,Z3641,(R u114 Z925 114)⟩,⟨Z1220,Z2413,Z3900,Z1220⟩⟩,⟨⟨Z469,(R u91 Z1580 91),(R u57 Z2927 57),Z469⟩,⟨Z678,(R u37 Z1970 37),Z3321,Z678⟩,⟨(R Z1010 u28 28),(R u101 Z2304 101),Z3718,(R Z1010 u28 28)⟩,⟨Z1305,Z2480,(R (R Z3949 u36 36) u100 100),Z1305⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
