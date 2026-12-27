import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2742961 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449468967) (lf 14430134419) (lf 17114816731)) (node (lf 86321394720901) (lf 855785096552431766) (lf 6376054863) (lf 3309863)) (node (lf 1253401) (lf 1459221259950268420) (lf 1044962122311188646) (lf 100066027552796)) (node (lf 30239724216359) (lf 15906513101) (lf 140203907735783) (lf 131956697071716))) (node (node (lf 1351813) (lf 11216124826914795126800) (lf 122060220809366) (lf 2089087)) (node (lf 7674638256168252850312) (lf 1531963) (lf 53332622934096) (lf 3342661)) (node (lf 51131384602653) (lf 56629748359175) (lf 136904835899593) (lf 138549740404776)) (node (lf 127005875298439) (lf 7449731087) (lf 62129722499121) (lf 127005875298439))) (node (node (lf 13355901063) (lf 3959873587) (lf 53332555702301) (lf 1153061709118554302)) (node (lf 1286277) (lf 68723570810925) (lf 1153045214430625952) (lf 3309933)) (node (lf 6509830169) (lf 1035945575865442438) (lf 68727060930637) (lf 139650191573046)) (node (lf 8560118009301034123428) (lf 53331750395977) (lf 9445818464107209818288) (lf 8560118009301034123428))) (node (node (lf 110510650499207) (lf 12416622757) (lf 16980353181) (lf 1157564758855909600)) (node (lf 47832446984211) (lf 69823216705591) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 55528894308389) (lf 1044949476249731208) (lf 130307497500845) (lf 138551887888456)) (node (lf 7315234853) (lf 114912724066449) (lf 137454121795762) (lf 7315234853)))) (node (node (node (lf 1204359) (lf 11879702671) (lf 1810629) (lf 68726792364093)) (node (lf 918828892453707908) (lf 136901614297269) (lf 140202833862875) (lf 3244331)) (node (lf 2147688456) (lf 15369576645) (lf 136904835916005) (lf 123155772080156)) (node (lf 56627600613383) (lf 15906611405) (lf 140203907735727) (lf 131956831289446))) (node (node (lf 2617319431) (lf 97318390276241) (lf 1794139) (lf 69827176546398)) (node (lf 1237139) (lf 12819341499) (lf 53332622835744) (lf 3195211)) (node (lf 103914654638235) (lf 12027736546106405347334) (lf 136905372803241) (lf 123157382692916)) (node (lf 1384489) (lf 16040730831) (lf 62129655382064) (lf 1384489))) (node (node (lf 22541666164743) (lf 12148170899) (lf 12839492372788972978204) (lf 141304359002361)) (node (lf 1237015) (lf 11658900734477227884572) (lf 15504023779) (lf 3342703)) (node (lf 53328528777233) (lf 43985364631620) (lf 68726792429613) (lf 1867876)) (node (lf 483373) (lf 53331750363153) (lf 1007699) (lf 483373))) (node (node (lf 92918464454789) (lf 34638307581975) (lf 69825498701915) (lf 3195139)) (node (lf 47832446984199) (lf 8523341879) (lf 56631493189671) (lf 98966247473176)) (node (lf 55528894275589) (lf 1794253) (lf 1135037413527748780) (lf 126458199326806)) (node (lf 11879686285) (lf 132506252353737) (lf 17181909176) (lf 11879686285)))) (node (node (node (lf 4630585349) (lf 16040583343) (lf 47834326425623) (lf 68726725247036)) (node (lf 44533509529617) (lf 136901614280873) (lf 140202699612375) (lf 3178801)) (node (lf 10805780617) (lf 13758931077) (lf 132506789404873) (lf 136349911810076)) (node (lf 10847144907794660253702) (lf 1695823) (lf 131407143362735) (lf 136355548954736))) (node (node (lf 4765048839) (lf 797232803100295312) (lf 14832853147) (lf 141304358985967)) (node (lf 12147957907) (lf 12550824091) (lf 141302345490641) (lf 3342667)) (node (lf 6375612439) (lf 127008023060679) (lf 8855486620552901755048) (lf 1490998)) (node (lf 22542538801160) (lf 13893165199) (lf 141303419363537) (lf 22542538801160))) (node (node (lf 40133852209157) (lf 1482805) (lf 14832853149) (lf 141304358969569)) (node (lf 1677910023) (lf 139100905971869) (lf 59380406698020) (lf 83572547584016)) (node (lf 123705863938193) (lf 128106595147973) (lf 139104396091621) (lf 2064508)) (node (lf 1532077) (lf 101553901350691461298487312) (lf 679987) (lf 1532077))) (node (node (lf 110512261111941) (lf 34088551759894) (lf 6510338135) (lf 3326211)) (node (lf 118207768879239) (lf 105015844192430) (lf 56631426072614) (lf 117657945423896)) (node (lf 125906229469349) (lf 5436448837) (lf 62129856897071) (lf 139652339056726)) (node (lf 15906218149) (lf 8855446076609906966672) (lf 8523849851) (lf 15906218149)))) (node (node (node (lf 13221568645) (lf 62125695688721) (lf 51682885550102) (lf 1153060609606910140)) (node (lf 6493974569610265067656) (lf 1116994424628740264) (lf 1144037465621479630) (lf 3350935)) (node (lf 3959660571) (lf 47834058006599) (lf 128108608430249) (lf 117659019165736)) (node (lf 100616656707719) (lf 6375989319) (lf 1144045712428351662) (lf 139654620758136))) (node (node (lf 13355786375) (lf 1466419) (lf 68725987057755) (lf 141304358756543)) (node (lf 1286297) (lf 33539064504349) (lf 1013431976714698912) (lf 3318163)) (node (lf 1318945) (lf 127007486173319) (lf 1941613) (lf 125356540198966)) (node (lf 101716168335497) (lf 1712209) (lf 132507057660081) (lf 101716168335497))) (node (node (lf 40134926016521) (lf 3557179428) (lf 139103322218701) (lf 141304224686305)) (node (lf 47830433718279) (lf 1135011022429847708) (lf 130307766132901) (lf 1179664)) (node (lf 1351717) (lf 936859236700815496) (lf 139104396091565) (lf 125357748158536)) (node (lf 3288703013) (lf 132506252353743) (lf 2056371) (lf 3288703013))) (node (node (lf 110512261243017) (lf 101717107859607) (lf 69825364451415) (lf 3227941)) (node (lf 819738705199775878) (lf 1613893) (lf 127008828350631) (lf 131951596797976)) (node (lf 810742502202318980) (lf 7315497029) (lf 69826438291503) (lf 136354475212896)) (node (lf 3288719399) (lf 1761491) (lf 8523833403) (lf 3288719399))))) (node (node (node (node (lf 141838207991812) (lf 7449600047) (lf 14698569875) (lf 17114816699)) (node (lf 95117487743109) (lf 855784546461073558) (lf 8523604055) (lf 3326247)) (node (lf 2147688470) (lf 13758963909) (lf 1071984270166769830) (lf 1277980)) (node (lf 56628003282983) (lf 14832738501) (lf 132507192058063) (lf 136354743648356))) (node (node (lf 1613957) (lf 97318524493969) (lf 118211594469526) (lf 69827243663455)) (node (lf 7674638256168252833928) (lf 4228358203) (lf 436900847076114464) (lf 3211591)) (node (lf 270233571774644236) (lf 56630687948871) (lf 136904835899561) (lf 139649252048936)) (node (lf 819750800968704134) (lf 4058707078566841466894) (lf 62129789829200) (lf 819750800968704134))) (node (node (lf 13356032135) (lf 3691405331) (lf 68725987057693) (lf 1153061709118423230)) (node (lf 1482909) (lf 68723570810909) (lf 1859683) (lf 3211631)) (node (lf 6509830161) (lf 1646665) (lf 68727060930605) (lf 1638472)) (node (lf 8560081976655523119240) (lf 62127843418185) (lf 9445818464106941382832) (lf 8560081976655523119240))) (node (node (lf 92919001325703) (lf 12685058213) (lf 9298167940976811278492) (lf 1157563659344281824)) (node (lf 3691175943) (lf 8523341883) (lf 1062975421309026468) (lf 138548129792016)) (node (lf 55528088969221) (lf 745549) (lf 139104127393965) (lf 139651399532616)) (node (lf 7315365933) (lf 132506252353741) (lf 2039929) (lf 7315365933)))) (node (node (node (lf 9798992004) (lf 16040468655) (lf 14765670596) (lf 68727664902236)) (node (lf 96216999387271) (lf 101717107875993) (lf 123710025162959) (lf 3260715)) (node (lf 10805780631) (lf 13490495621) (lf 128108608659657) (lf 125354795368476)) (node (lf 56628540203047) (lf 14832738445) (lf 132507191861423) (lf 136354877866086))) (node (node (lf 4764803079) (lf 132503030833321) (lf 6376104027) (lf 69827176546366)) (node (lf 1269907) (lf 12685107379) (lf 53332488618016) (lf 3244363)) (node (lf 12684894365) (lf 118211393167559) (lf 132506789159081) (lf 126455917625396)) (node (lf 26940786663461) (lf 14027448463) (lf 132507192107241) (lf 26940786663461))) (node (node (lf 40133852209159) (lf 12550856883) (lf 15101305051) (lf 141304359002353)) (node (lf 1677910035) (lf 139100906021045) (lf 15436906723) (lf 3252619)) (node (lf 53328528744465) (lf 40136872591368) (lf 13429734148748914294828) (lf 1884262)) (node (lf 483375) (lf 62127843385361) (lf 1007667) (lf 483375))) (node (node (lf 110510650499205) (lf 34088551858214) (lf 6510338139) (lf 3227907)) (node (lf 100615582834835) (lf 8523341871) (lf 61029808136231) (lf 100065759117336)) (node (lf 10773348923201055662084) (lf 1794255) (lf 1957999) (lf 131955757547606)) (node (lf 15906250925) (lf 123709085524113) (lf 16712007864) (lf 15906250925)))) (node (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 51682885648454) (lf 141304224768221)) (node (lf 114910844559503) (lf 136901614280857) (lf 140202699579599) (lf 3178813)) (node (lf 12416458905) (lf 15369543813) (lf 132506789404841) (lf 138548935098396)) (node (lf 10847144912193109417990) (lf 5436465223) (lf 1144046262788341966) (lf 138554572243056))) (node (node (lf 9597689991) (lf 1080961229026328720) (lf 16846151899) (lf 141304358985951)) (node (lf 1253523) (lf 16845856923) (lf 141302345490593) (lf 3178833)) (node (lf 6375858209) (lf 118210990497927) (lf 9150634525732254580904) (lf 109963377180726)) (node (lf 26391030841352) (lf 16040845519) (lf 141303419347177) (lf 26391030841352))) (node (node (lf 40134925950981) (lf 33538661834789) (lf 15101305037) (lf 141304358904033)) (node (lf 3691192343) (lf 139100905906333) (lf 55531914428452) (lf 85771570872336)) (node (lf 123705863905425) (lf 114912455614601) (lf 132507057823949) (lf 2080894)) (node (lf 1532079) (lf 123709085573321) (lf 67076786634802) (lf 1532079))) (node (node (lf 92919001391241) (lf 105015777091763) (lf 69825498701903) (lf 3350935)) (node (lf 118209782161559) (lf 139650796044470) (lf 60480052314150) (lf 123155503644696)) (node (lf 125905424130181) (lf 6241787981) (lf 69826572574799) (lf 125359358771296)) (node (lf 15906349229) (lf 1728595) (lf 8389615707) (lf 15906349229)))) (node (node (node (lf 1155205) (lf 62125695672361) (lf 118211661586583) (lf 1153060609606779068)) (node (lf 7674566190327676371080) (lf 1116994424628740248) (lf 1144037465621446862) (lf 3178821)) (node (lf 102265051635858) (lf 56630151028807) (lf 136905372803301) (lf 123156577386536)) (node (lf 127005875314855) (lf 7449731143) (lf 1974385) (lf 127005875314855))) (node (node (lf 10134610055) (lf 3691421747) (lf 53332555816989) (lf 140204578824415)) (node (lf 12147957893) (lf 68723570860085) (lf 1153045214564941984) (lf 3309923)) (node (lf 2214830105) (lf 127008023044231) (lf 68727060930661) (lf 126456051843126)) (node (lf 97318121808009) (lf 53331750412361) (lf 9445818464107210014928) (lf 97318121808009))) (node (node (lf 40134926082057) (lf 32988906012708) (lf 139103322218653) (lf 141303956250849)) (node (lf 47832447000599) (lf 1135011022027194524) (lf 128108474179749) (lf 117657408552976)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 132507057627309) (lf 126457259802696)) (node (lf 4094042157) (lf 123709085573265) (lf 1859795) (lf 4094042157))) (node (node (lf 6198790635083801870468) (lf 855785096552530086) (lf 6376087639) (lf 3309861)) (node (lf 963853893275631750) (lf 55530505183301) (lf 131407143297191) (lf 138548666662936)) (node (lf 1026915284316102788) (lf 7315628109) (lf 13503521126143398363182) (lf 138553498501216)) (node (lf 4228259887) (lf 1794259) (lf 17114833147) (lf 4228259887))))) (node (node (node (node (lf 1106053) (lf 11879702695) (lf 1810643) (lf 1144052860663316666)) (node (lf 95118293082253) (lf 101717107974313) (lf 8523604047) (lf 3162411)) (node (lf 1677901832) (lf 125907840344261) (lf 1071983720075411622) (lf 109961632350236)) (node (lf 30239321546759) (lf 15906480325) (lf 132507192058031) (lf 138553766936676))) (node (node (lf 13221798021) (lf 132503030849705) (lf 122060220711062) (lf 69827243532351)) (node (lf 1204243) (lf 4094124083) (lf 53332622934048) (lf 3227975)) (node (lf 414364153214640154) (lf 56630687883271) (lf 128108474212521) (lf 1474612)) (node (lf 1035927981531660455) (lf 14027448519) (lf 62129789829168) (lf 1035927981531660455))) (node (node (lf 7305658333200028598407) (lf 12282405043) (lf 68725718491165) (lf 1153061708313116862)) (node (lf 1482885) (lf 68723570745373) (lf 6913040483) (lf 3244399)) (node (lf 18143888220177) (lf 44535120453641) (lf 62129722466349) (lf 1753174)) (node (lf 8560118005452542083208) (lf 62128917192781) (lf 9445818463007429755056) (lf 8560118005452542083208))) (node (node (lf 110511187370119) (lf 846777897163571364) (lf 1826911) (lf 3162371)) (node (lf 5838659591) (lf 4228309039) (lf 1062977070777794724) (lf 139647641436176)) (node (lf 29140078338053) (lf 181425459019852) (lf 1080994217999302828) (lf 123159664394326)) (node (lf 11879686309) (lf 123709085556881) (lf 17181909224) (lf 11879686309)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 1761367) (lf 68727664902204)) (node (lf 113809185431687) (lf 136901614297257) (lf 140202833862871) (lf 3309867)) (node (lf 88520954929289) (lf 125907571875973) (lf 128108608659625) (lf 126454307012636)) (node (lf 56628540137479) (lf 15906480269) (lf 140203773452495) (lf 138553901154406))) (node (node (lf 2617434119) (lf 132503030833297) (lf 14967087323) (lf 69827176415294)) (node (lf 1466515) (lf 12685107355) (lf 141302345490653) (lf 3260747)) (node (lf 14832345229) (lf 127007486189767) (lf 136904835670185) (lf 131953475846196)) (node (lf 22542605918217) (lf 14966972615) (lf 141303419363565) (lf 22542605918217))) (node (node (lf 40134925950983) (lf 12282388627) (lf 139103322218715) (lf 141304359002337)) (node (lf 30238247673875) (lf 139100906021021) (lf 1876069) (lf 3187075)) (node (lf 88521223381137) (lf 43985364631560) (lf 13429788193594314162220) (lf 1966192)) (node (lf 163831125229612) (lf 62128917192721) (lf 811091) (lf 163831125229612))) (node (node (lf 92919001325701) (lf 34088551858198) (lf 53332690001999) (lf 3252619)) (node (lf 118207768879251) (lf 140200551866551) (lf 60480052543558) (lf 1245208)) (node (lf 10773348927599370608644) (lf 14631420108) (lf 69826572574823) (lf 136353804124246)) (node (lf 12684992677) (lf 132505178546321) (lf 140754200363192) (lf 12684992677)))) (node (node (node (lf 1122437) (lf 1450033) (lf 51682885648406) (lf 139104127525053)) (node (lf 97317584773257) (lf 136901614182553) (lf 1008928926708973774) (lf 3277117)) (node (lf 12416393353) (lf 1026932878649892996) (lf 136904835915977) (lf 139648446742556)) (node (lf 100617059377319) (lf 6376005711) (lf 1080995317645164718) (lf 139654083887216))) (node (node (lf 10134560903) (lf 1080961229026295952) (lf 9224371956933029675162) (lf 141304358887647)) (node (lf 1286291) (lf 9224227824150620029082) (lf 141302345474209) (lf 3178845)) (node (lf 4228079639) (lf 127007083520135) (lf 9150666052579047833768) (lf 117659958689846)) (node (lf 26391030824968) (lf 14966972559) (lf 141303419347153) (lf 26391030824968))) (node (node (lf 22541666230281) (lf 32988906012708) (lf 16980386013) (lf 141304224751857)) (node (lf 5838675991) (lf 851282596235411612) (lf 59380406452260) (lf 98965710602256)) (node (lf 88521156264080) (lf 128106595131529) (lf 132507057823917) (lf 117661166649416)) (node (lf 12483674284) (lf 132505178595529) (lf 2056419) (lf 12483674284))) (node (node (lf 110511187435657) (lf 101717107957927) (lf 6510338127) (lf 3178761)) (node (lf 118209782145171) (lf 139650796044462) (lf 131407277777095) (lf 125354526933016)) (node (lf 125906229502117) (lf 7315529805) (lf 69826572574767) (lf 126458870415456)) (node (lf 15906218125) (lf 6107619411) (lf 8389615675) (lf 15906218125)))) (node (node (node (lf 11074117765) (lf 62125695672337) (lf 122609976533143) (lf 1139548160517701820)) (node (lf 7674638247921714299016) (lf 1116994424628641944) (lf 1144036915530088654) (lf 3227973)) (node (lf 119857237680274) (lf 56630687899719) (lf 132506789388489) (lf 131952670539816)) (node (lf 127004935774343) (lf 5302181903) (lf 62129856946257) (lf 127004935774343))) (node (node (lf 13355835527) (lf 3959857203) (lf 68725718605853) (lf 140204578824383)) (node (lf 1253509) (lf 68723570860061) (lf 9445746397716005126304) (lf 3342691)) (node (lf 6509830173) (lf 963883583378350214) (lf 62129722662989) (lf 131953610063926)) (node (lf 101716168319113) (lf 62127843434569) (lf 9445818464107210014896) (lf 101716168319113))) (node (node (lf 79791760605864921497911300) (lf 4026966052) (lf 16980353229) (lf 1157564759124410608)) (node (lf 3691175955) (lf 1564735) (lf 1062977070778040516) (lf 123154966773776)) (node (lf 55528357437477) (lf 1044945627757707400) (lf 139104127590605) (lf 131954818023496)) (node (lf 7315267629) (lf 123709085556937) (lf 1859763) (lf 7315267629))) (node (node (lf 7379454317793297612932) (lf 855785096552530070) (lf 8523604059) (lf 3211559)) (node (lf 963870386017198226) (lf 55530236715013) (lf 1071984270166999238) (lf 139648178307096)) (node (lf 1026919682631049348) (lf 14027432133) (lf 13503584177088541343790) (lf 139653010145376)) (node (lf 7449485359) (lf 1728659) (lf 16980599003) (lf 7449485359))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 1728709) (lf 2072701)) (node (lf 112710479126669) (lf 101717107974297) (lf 123710025195735) (lf 3195179)) (node (lf 17593863946248) (lf 112713432342661) (lf 132506789404901) (lf 117658213859356)) (node (lf 56628540153895) (lf 13758931085) (lf 140203907735759) (lf 139653278580836))) (node (node (lf 1105927) (lf 132503030849681) (lf 999917328870719638) (lf 69826438225983)) (node (lf 3422740499) (lf 4501284810151336230938) (lf 436900847076114464) (lf 3162443)) (node (lf 10805813403) (lf 12027664488512367419398) (lf 136905372803273) (lf 109963242962996)) (node (lf 1035923583082487942) (lf 14966989007) (lf 62129789599792) (lf 1035923583082487942))) (node (node (lf 1122313) (lf 12550840499) (lf 12839366271999406604316) (lf 1148555359906676926)) (node (lf 810733705035399300) (lf 11658617006051033448476) (lf 194620404039779) (lf 3285391)) (node (lf 53328528777241) (lf 44535120437257) (lf 68726792429645) (lf 1835104)) (node (lf 8560118009301034123400) (lf 62128917192777) (lf 1007715) (lf 8560118009301034123400))) (node (node (lf 110512261111943) (lf 1499191) (lf 53332690034775) (lf 3187075)) (node (lf 5838921751) (lf 69823216672815) (lf 1892455) (lf 85772107743256)) (node (lf 55528894341157) (lf 1695949) (lf 1135039063399170220) (lf 125358687682646)) (node (lf 12685025453) (lf 132505178579089) (lf 140754200363192) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 16040452263) (lf 52232641470487) (lf 68727664771132)) (node (lf 113261375774854) (lf 136901614297241) (lf 140202833862863) (lf 3326251)) (node (lf 101715631349911) (lf 15369609413) (lf 136905372803303) (lf 131951865233436)) (node (lf 10846928735012546469894) (lf 8707854109071898083468) (lf 140203773452463) (lf 139653412798566))) (node (node (lf 4764917767) (lf 132503030800529) (lf 16846135515) (lf 69826371108926)) (node (lf 10537345171) (lf 16845889723) (lf 123710025212065) (lf 3293515)) (node (lf 4228128791) (lf 113812943986823) (lf 9150666052579048063176) (lf 139650057355316)) (node (lf 26391030841380) (lf 16040714439) (lf 132507192107217) (lf 26391030841380))) (node (node (lf 22541666164741) (lf 837769598330101906) (lf 16980353243) (lf 141304358969585)) (node (lf 47830433718291) (lf 139100905971885) (lf 59380406698052) (lf 3219847)) (node (lf 123705863938201) (lf 43985364615176) (lf 13429788191944442740780) (lf 2031736)) (node (lf 1433773) (lf 101553901283135817486237712) (lf 811059) (lf 1433773))) (node (node (lf 110511187370117) (lf 30239925518358) (lf 69825498701911) (lf 3293443)) (node (lf 100615582834823) (lf 140200551833775) (lf 60480052543526) (lf 109961363914776)) (node (lf 125905692598437) (lf 1679437) (lf 62129856897103) (lf 138552827412566)) (node (lf 11611185293) (lf 132506252353681) (lf 2056315) (lf 11611185293)))) (node (node (node (lf 11074084997) (lf 62125695688745) (lf 47834259308566) (lf 1153060609606910172)) (node (lf 114910844690577) (lf 833265998702641304) (lf 1144037465621479638) (lf 3309885)) (node (lf 828750302635278472) (lf 1630279) (lf 136904835915945) (lf 1376296)) (node (lf 127005338443943) (lf 7449747535) (lf 1144046262788145326) (lf 138555109113976))) (node (node (lf 11208302727) (lf 1080961228892078224) (lf 1810525) (lf 141304358887615)) (node (lf 1482899) (lf 1548349) (lf 1153045214564942032) (lf 3277149)) (node (lf 6375858199) (lf 127008023109831) (lf 9150666052578913616040) (lf 123157516910646)) (node (lf 92919941079177) (lf 16040714383) (lf 141303419347121) (lf 92919941079177))) (node (node (lf 40133852274697) (lf 4026966066) (lf 15101304989) (lf 141304224751841)) (node (lf 30238247673863) (lf 1135011022429913244) (lf 130307766132933) (lf 100065222246416)) (node (lf 123156108116112) (lf 1044949476249747652) (lf 139104396091597) (lf 123158724870216)) (node (lf 1417261) (lf 114912858284177) (lf 2056403) (lf 1417261))) (node (node (lf 110512261177481) (lf 105015777091735) (lf 8523620447) (lf 3178789)) (node (lf 118209782145159) (lf 139650796011694) (lf 128108608413863) (lf 126454038577176)) (node (lf 125906229436549) (lf 6241755205) (lf 69826438291535) (lf 131956428636256)) (node (lf 1433647) (lf 5839151123) (lf 8523833435) (lf 1433647)))) (node (node (node (lf 13221601413) (lf 62125695639569) (lf 122060220809414) (lf 1153060608667254972)) (node (lf 7674638256168252850316) (lf 1116994424494424216) (lf 1843297) (lf 3293509)) (node (lf 1286173) (lf 47833655336967) (lf 132506789388457) (lf 136350717116456)) (node (lf 127005875364007) (lf 7449862223) (lf 62129856716849) (lf 127005875364007))) (node (node (lf 11208417415) (lf 3557187603) (lf 68725987057741) (lf 1153061709118554334)) (node (lf 1482905) (lf 33538661785629) (lf 1153045214564843680) (lf 3178861)) (node (lf 2214797329) (lf 1035941177416278150) (lf 62129722662957) (lf 138550679928886)) (node (lf 6789194545579406164104) (lf 62128917192783) (lf 8892402629997261095088) (lf 6789194545579406164104))) (node (node (lf 92918464454791) (lf 12685090997) (lf 14832738461) (lf 1157564759124345056)) (node (lf 5838659603) (lf 4228341815) (lf 1062977070778040484) (lf 125353990062096)) (node (lf 29139809902597) (lf 1044949476249747592) (lf 139104127590573) (lf 136352864600136)) (node (lf 4094009381) (lf 132505178579145) (lf 1728691) (lf 4094009381))) (node (node (lf 24740957888517) (lf 828762948696850582) (lf 69825364418639) (lf 3227943)) (node (lf 963870386017198214) (lf 1459208065542299652) (lf 1071984270166999206) (lf 92369446043676)) (node (lf 1368103) (lf 14832771277) (lf 13503584176538181550126) (lf 126459138850916)) (node (lf 4228243495) (lf 14698602707) (lf 16980598971) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x104a3cdc31d0825 0xdb23cec32308da 0x91413e479f8922 0x1e8e2f8862c8f43) (w 0x172431647a585d2 0x194037800a8f4f 0x1eae23884188f53 0x10623d6c493083d)) (q (w 0x11dc3d247af863a 0xb9c0c0826a8f63 0x19dc344816b039a 0x199433586670cda) (w 0x177427f47b38006 0x1ede2b6862a8f6b 0xc523dcc5d70c7d 0x102c2a887bb8046))) (q (q (w 0x1ef61fd85fd0c2e 0x49e09380ab0235 0x1efe31685cb04d9 0x2a3e0c5d10829) (w 0x102c01187c3816a 0x1f1e11d826c8f8b 0x17ec30b47c981ce 0x1f362f8860e8f97)) (q (w 0x1f3e245832b0849 0x1c5a3d5c0d50f55 0x1f4e3a787d1852a 0x1d1a3eac6490f95) (w 0x1f663a887d78cae 0x1d423edc4c509d9 0x1f7e3a987dd8c92 0x1f2a3f0c7d30bd9)))) (q (q (q (w 0x1d4c3a687490aa2 0x1b3c35447e38ea2 0x1f9e2fd861a8fcb 0x186a3f4c5150bd5) (w 0x1fae32685fb059e 0x1d3a3f6c6490bc9 0x148c3a447ef8fbe 0x13723f8c7170e9e)) (q (w 0xa2c39847f38a4a 0x1fde37687f58e2e 0x1bb23fcc3310845 0x172431447fb8fa6) (w 0x102a3ffc4130ffb 0x17ec30c48018606 0x201632687e69007 0x962403c3e90981))) (q (q (w 0x154430f48098476 0x1a3435c86ae9017 0x2a406c1cd06ca 0x2dc005480f815a) (w 0xe741d087fe9023 0xe86199800a873b 0x1a3e0e686730d1d 0xa02409c0430389)) (q (w 0x173c26948158332 0x20662ac81d4902f 0x206e228845f06d9 0x20761ae837d06bd) (w 0x12a240fc1e503a9 0x934005482188de 0x209617681d49047 0x1d1a413c6490bcd))))) (q (q (q (q (w 0x12cc30d4829829e 0x20b629c861e9057 0x9fa417c5f70c59 0x116425b48318bbe) (w 0x1a3634681cc88b3 0x9fa419c56d0c5d 0x208e0cd83351046 0xeb4216838306d9)) (q (w 0x171241ac4bf0982 0x10522e2c5590456 0xb0c30748378f4e 0x206c3e248398886) (w 0x20f611d82569077 0x314408483f8586 0xff4060800a9083 0x2cc00548439076))) (q (q (w 0x11c1b04845817a 0xfe421048478772 0x212e0b082549093 0x1382426c0431089) (w 0x172c307484f8612 0x214e16e826a90a3 0x12a242ac46f0825 0x21662378857878e)) (q (w 0x1b0a42dc0a90015 0x1f962bd83650fca 0x9aa42ec2970bd5 0x17ec31f485f8476) (w 0x218e365866a90c3 0x159a432c0030d12 0x219e26e84e103e2 0xb2e16582cf03a9)))) (q (q (q (w 0xd9400188630d55 0x21a62ae84dc90c7 0xb3616682d303a9 0x1782338c6730ce1) (w 0x92c0ea46738496 0x21b62fe85e090d7 0x12aa437c15904b1 0x156c1b64871878e)) (q (w 0x21ce2e185bd074a 0x21d62e181eb0b75 0x75243bc5bb0ad2 0xf1c1a648798c06) (w 0x16c1a6487b80b6 0x21fe06d841890fb 0x21fa440c23b04dd 0x221639e888388de))) (q (q (w 0x504443c0d5020d 0x222e38b888980b6 0x1cc2446c05b110d 0x324083488f90fe) (w 0x224e1e684a89123 0x19ae336866b0005 0xd2a336c055020d 0xde4305489580b6)) (q (w 0x9961228264912f 0x73244cc19703a9 0x52c255486590ca 0x1a2634481cc9137) (w 0xd9244ec5cf04d5 0x21ec3a646ab8d56 0x99244fc7430e2e 0xa243d048a18512)))))) (q (q (q (q (q (w 0x22962af84de9147 0x1c0a453c0d304e1 0x172c31648a9828e 0x199c33280029157) (w 0x199e17488a68ccb 0x1062453c0db082d 0x32408148ad8192 0x22c62fd8640915f)) (q (w 0x1792459c0510211 0x113c1b648b589ee 0x227a45cc45d116f 0x1bb445a8655062e) (w 0x20041b6489f8336 0xfcc2f085fd0c26 0xcc4196874510aa 0xc5c2f58275113e))) (q (q (w 0x13e645a84f909ee 0xcc43a28317111d 0x215c3a1461388ee 0x11dc32a88a90e9a) (w 0x1f141fc8744913f 0x184c021889f08c2 0x13e423b8317111e 0x181c3ef86ed116a)) (q (w 0x10c42044f9916a 0x105c2e8826e8c27 0x1eac3a247c581b6 0x1382447c6ed062e) (w 0x94005489f8626 0x22f602d81069177 0x6c245fc2890bd5 0x20ec38148c182c2)))) (q (q (q (w 0x231602188429187 0x95a463c085013d 0xc5c3e248c990a2 0x95a465c6ed02fe) (w 0xfe446188cd8586 0x1d444658745066e 0x1cc411d84f90086 0x20e62f8883889f3)) (q (w 0x16c461c8a90211 0xcc419b8743118a 0x66c3768717111e 0x16c08444f989f2) (w 0x230602d88c0911f 0x23161fe824d0bc1 0x13e630984f90e49 0x1cc4309c19b0e2d))) (q (q (w 0x233e14987249197 0xa3c2f548d18bd6 0x13e642684f891a7 0x129214ac2950bd5) (w 0xac42f0484d827a 0xb0430642b18566 0xb0c38142b38a86 0x235e14985ea91ab)) (q (w 0xb5e16b81d105b5 0x1d1a16dc2890bcd 0x22d43a988d98ca2 0x173c26848b589f2) (w 0x106246ec25911b7 0x13b246fc31d0906 0xd32470c4170b9a 0x15b431448e38796))))) (q (q (q (q (w 0x239e1f5835891cb 0x23a60e781d105e9 0x1424475c4c90a01 0x23be2c781d491db) (w 0x107a16cc2a905b1 0x8445048f18916 0xffc243841e91e7 0x3d4200842291eb)) (q (w 0x23e61fc842291ef 0x13ba47dc0f50015 0x14842f548fd898a 0x104021827e91ff) (w 0x240e1d785969203 0x24162bb85791019 0x13fa483c5cd09e1 0x61c27949098992))) (q (q (w 0x243601b81169217 0x13b2487c4830f49 0xf7426049118b8e 0x245629c86189227) (w 0x12fa48bc5f10c51 0x183248cc3d90916 0xc5c282491b8a76 0x108c27b827e923b)) (q (w 0x5fc064827e923f 0x248e00a81169243 0xd3a492c5090bd5 0x24a602c89278796) (w 0x187a495c907082d 0x154430c492d88aa 0x24c624187a2925f 0x140240fc207103d)))) (q (q (q (w 0x15b448b49338072 0x24de1c084c0926b 0xa49cc38d0111 0x121c21246718ce2) (w 0x24f62f8860a9277 0x140249fc48d0849 0x138a4a0c4c90a0e 0x1641a7494383d6)) (q (w 0x251e0d0827e928b 0x25263ca821f0dc9 0x20924a5c31d082d 0x83c13d482585de) (w 0x17ec1778641129b 0x1e84106827e929f 0xcd41af4951848a 0x2556246842092a7))) (q (q (w 0x5fc4abc2dd0501 0x256e2b685a492b3 0x28a4aec3cb0b51 0x1314278495f87de) (w 0xb2a4b1c31d12c3 0x3f24a7c245129e 0x9ea07ec0ff0012 0x132427e40ff807e)) (q (w 0x259e0f584de92cb 0x185a4b4c21f0e99 0x17c4315496b89ae 0x25be073873e92db) (w 0x25c630b85d509c5 0x237a3f0c5e30fc1 0x11fc1ce48df81aa 0x2136221884c873b))))))) (q (q (q (q (q (q (w 0xa337c66f0005 0x1a140e640038cd2 0x1a1634381cc8cd3 0xd920e6c68b0399) (w 0x1aa41b246878d4e 0x1a9e35683648d17 0xd92354c6af06c9 0x1af426343658d62)) (q (w 0x131e35d84c68d5b 0x1a1a334c6cd0cd1 0x1b3c00146878d9a 0x1a1636786848007) (w 0x19e2345c6cf0d15 0x1b2c33f46798d96 0x1a76365869c8cff 0x732352c6cb0d49))) (q (q (w 0x1b1c35341cd8d8e 0x1a7e35c869e8d4f 0x1aa2337c6b90cdd 0x1a6434146a98d72) (w 0x1a661b487bc8d07 0x2a357c16111b9 0x1352358c0ef01d6 0x123c1b646b982c2)) (q (w 0x1af6185800a8d77 0x1b1e11f823d10c9 0x1b2e12e825702be 0x1474366c30906c1) (w 0x66c28046cf87d2 0x154c1f185ba8f7b 0x1aee24486ba91bb 0x15944b9c1f30c35)))) (q (q (q (w 0x25de17487c892eb 0x2a4bcc82504f9 0x14ac1af497b817a 0xc74395497d87d2) (w 0xc7c335497f8e4e 0x105420c83f71303 0x1cb42b6872a9307 0x1cb6077800a8e57)) (q (w 0x261641881990015 0x12da4bac9750c2d 0x2626247898787b2 0x262e205838512e9) (w 0x263610f80550369 0x263e48d85cb1095 0x17bc282856b0c55 0xee405149918baa))) (q (q (w 0x13442e3860a9327 0x265e1e284aa932b 0x26660c1818910c9 0x19aa4cdc5fb0c85) (w 0x11a4417499d819a 0xefc1e28364905f 0x26862eb8422933f 0x18fa4d1c46b0949)) (q (w 0x153a4d2c56b08ca 0x9b22a7c6a90d82 0x11a425249a78486 0x26ae2e8826c9353) (w 0x26a24d6c5ff0c35 0xe1c04449a98876 0x20461998810935f 0x40a4d8c0c50015))))) (q (q (q (q (w 0x61c27849b381a6 0x18ba4dbc4c5136b 0xd624dcc2e908ee 0xe2430d49bb865e) (w 0x26fe19587ac937b 0x13b24e0c45d1001 0x9ba4e1c4c50ada 0x14e42d149c5830a)) (q (w 0x2726171862c938f 0x9b24cec0d71339 0x17c448d49cb81a6 0x19a434982c6939b) (w 0x1a4e2fa860e858f 0x273e2b8818309dd 0x18aa47dc0f711f5 0x15324e8c1fb03fa))) (q (q (w 0x1a4235fc6870d7e 0x1aca110c2210cd2 0xf3e1e786698d0e 0x107a348c2e104d5) (w 0xcac1b646b38662 0x1a46120869093a7 0x275617f86710d41 0x4224ebc64b10c1)) (q (w 0xf243a149d9809e 0x27760a084a493b7 0x13424efc02f09e1 0xe7c27649e1898a) (w 0xb44ef49e38732 0xbfe1b882fe93bf 0x133a4f2c5810b85 0xeec35549e7898a)))) (q (q (q (w 0xddc1bd84d493d3 0x27ae02a810889ab 0x1d324f6c5f90c59 0x27c63a989ef8c96) (w 0x97c4a749f38ea2 0x27de19884fc93eb 0x18a24fcc5390c2d 0x27ee23984a9072e)) (q (w 0x13e0b1804f0369 0x9ba4fec3f90ff1 0x204421149ff835a 0x20463a183f9018a) (w 0x204407b80f51361 0x5044d9888f0e62 0x280616e862c9023 0x18aa501c6c50af5))) (q (q (w 0x34c1374a058bf2 0x28262ac8802940f 0x192c3f34a0b859e 0x3240bf8282941b) (w 0x1aa4360854a941f 0x284e364857a9423 0x13fa50ac3b906bd 0x282a50bc585033e)) (q (w 0x20443a24a198c96 0x224602d88909023 0x191a50dc05b069d 0x3dc2114a1d8baa) (w 0x20943214a1f8666 0x17ec3258a0b1443 0x288e17c834a9417 0xd2a512c5d70815)))))) (q (q (q (q (q (w 0x13142694a2785fa 0x28ae0c381b09453 0x18a2359c3f90d65 0xc5c2124a2d8ad6) (w 0xf541ef836c945f 0x994479817a9463 0x1614281417b8512 0x23ce23b84a48b0b)) (q (w 0x1aa2519c4430949 0x1aaa51ac47308d2 0x179251bc47308d2 0x19244014a398c9e) (w 0x28f623284a89477 0x109a51fc3c90951 0x1d4a520c0c9062e 0x83c0d14a438c9e))) (q (q (w 0x1cc2522c50109fa 0x20741f84a478512 0x641ab4a4986be 0x8442ca401986be) (w 0x26f64de8a3a9497 0x2452526c03506b1 0x291c2f44915856e 0x23f40d585a4948f)) (q (w 0x10040054a4f89a2 0x21de2c3887694a3 0x294e2ab845d0f95 0x2956144894f02f5) (w 0x295430c81f11141 0xa2432485fb129e 0x295e18b835e94ab 0x293e262856d149d)))) (q (q (q (w 0x133a52cc3a90b2d 0xc5252dc2fb0a8e 0x278c2544a5d870a 0xe5c1c984ec93c7) (w 0x2a4f1c9e314bf 0x15f2530c05f00d2 0x11d42544a638d86 0x29960ca827a88eb)) (q (w 0x183a533c491083d 0x22d427f4a698b92 0xcfa45ac62109fa 0x29b627a8a6b875e) (w 0x29be229844b06d9 0x1812538c4710949 0x51c5194a73855e 0x28fe0a58a3e94eb))) (q (q (w 0xbda53bc6570bd1 0x17a2179c2f303a6 0x4b404442f78ca2 0x2840f4801b0716) (w 0xeb41a0401b8136 0x7a629d85a4825b 0x185a1c5c4af1055 0xbd413e44af8cb2)) (q (w 0x29e62a886169057 0x108c2458039067d 0xdc4994a7b8842 0x29f607984209267) (w 0x17a253fc4771099 0x20c42114a818caa 0x1940054a8381e6 0x2a1e1d6833e950b))))) (q (q (q (q (w 0x1004544c4230842 0x15bc18d84ec9517 0x2a3e0788116951b 0x1e6a548c4710941) (w 0xa040bf8a93920e 0x1e8c3d782dd0192 0x5d426f4a95863a 0x14ec49e4a978aaa)) (q (w 0x2a6e28785e69533 0x2a7627e84f909fd 0x137a54fc4710951 0x132426e4aa18992) (w 0x8444a64aa38a12 0x2a960d088ec929b 0x3fe12280ff1145 0x2a9e28484c91539))) (q (q (w 0x19c2554c1e10d7d 0x260c555c0cf01b2 0xe8a556c6ab06ca 0x15cc18c839d873a) (w 0x2abe19883568747 0x102a558c2f90815 0xc242054ab387f2 0x249e02b8926956b)) (q (w 0x23e255bc05711c5 0x13242f04ab981ee 0x2af6011840a9577 0x40a55fc1470955) (w 0xfa425b4ac1828e 0x2b161f784bc9587 0x1634563c32d09f9 0x2b2e2c0863e9593)))) (q (q (q (w 0x161c566c48f0c89 0x28a60b08a28959f 0xd72568c1f102f1 0xeb42114ad38662) (w 0x149c51c4ad58842 0x2b6611d89ca95af 0x108256dc5150bc9 0x145440e4add8926)) (q (w 0x15ac2764adf8662 0x2b8e32d85e895c3 0x1792572c50f0bc9 0xba456c4ae78a12) (w 0x2ba632885e495b3 0x1082575c3f9083d 0x1592576c41f0082 0xfe45764aef870a))) (q (q (w 0xe9c1ff836c95e3 0xd7c40e8423084a 0x179240ec037007e 0xfc2114af38cb6) (w 0xee423284b695eb 0x15442ab831495ef 0x2bee241893495f3 0x2bf631f8a4b0c85)) (q (w 0xd8257fc3f91381 0x161c3224b0187aa 0x2c1619a835c9607 0x12f2583c5d715d9) (w 0x13242704b0988ae 0x122430084349617 0xe9c1d48644961b 0x2c461fc88f0961f)))))))) (q (q (q (q (q (q (q (w 0x102c589c5d70c2d 0x130258ac37d0702 0xffc5764b1788a6 0x2c6e28b85ea9633) (w 0x17a258ac37f1629 0x10dc2554b1d8526 0x291440e8500963f 0x132440ec5150662)) (q (w 0xf9c04380a29643 0x42442384aa87cf 0x14741848356908f 0x16f2591c32b07aa) (w 0xe9c1ac458b8b16 0x2c96078842500ca 0x2aca593c33f083d 0xb741414b298612))) (q (q (w 0x2cb61ff84209657 0x9fa597c0f31091 0x2b4426e4b31849a 0xd82568c5db09c2) (w 0x19408b4b3387d2 0x5fc2784b3581de 0x2ce632c880a966f 0x17ec2a8864b0c2d)) (q (w 0x2cf6100857c9677 0x179a59fc6490bd1 0x143c2f54b418caa 0x2d1622a840a9687) (w 0x2d1e22a864d0f95 0x2a0a5a4c19b04fd 0x1262541c0370072 0x18e424c4b4b86d2)))) (q (q (q (w 0x2d3e33f8192969b 0xd620f7c1ef02f1 0x36c3fd4b5180d6 0xf6443b4b538e62) (w 0x9ba43bc65306ce 0xcec5284b558f82 0x234a528c4250842 0x82c2cb4b578a36)) (q (w 0xebc01c834096b3 0x5e25adc35706c2 0x13740f68025804a 0xb46168870296bb) (w 0x13b42788201031d 0x2d8626487bc96bf 0xf0c30583770691 0xf741b64b638a82))) (q (q (w 0x20944584b6587a6 0x2da63e0826c96cf 0x185c0f982a903a9 0x4ec08141f38c36) (w 0x1b1e363825696d7 0x12a2533c3ff14cd 0x10925b6c3c90286 0x15842714b6f81e6)) (q (w 0x2d862868b6096e3 0x176c400c4531001 0x265629d899496e7 0x282484c19f1211) (w 0x1ff420a4b7582a6 0x2dde2c088b08ffb 0xd224fbc4c913ed 0x193c2f34b7986f2))))) (q (q (q (q (w 0x2df62eb842696f7 0x18a25bfc46511c9 0x12aa5c0c5f108de 0x65c2c24b838886) (w 0x16160a28108832f 0x1ef427f83af0679 0x2e1e1c084dc970b 0x22d25c4c0db16a9)) (q (w 0xa342f54b8b8b02 0x20b615b882c971b 0x21fa5c7c28f14ed 0xe9c260487f863a) (w 0x2e4e1b984489723 0x27ec1c985c910a9 0x2a6e3278a9a93f7 0x12fa5c5c50f1715))) (q (q (w 0x3fa5cac15307de 0x192c5bb40ff8512 0x2626329898896ef 0x65a56ec3f915b9) (w 0x113c34c41978a26 0x2a2e0048a8a8d33 0x17924dec5fb1379 0x27cc3f14b978cae)) (q (w 0xe8e23f83a28fc7 0x8d611a81cf046d 0x8de24b836b0935 0xe8a24bc6491379) (w 0x58440443a3877a 0x26f635685d28937 0x6c25ccc16904b1 0x2b125cdc1890092)))) (q (q (q (w 0x61c1374ac58ca6 0x2e7e11386d8973b 0xc545d0c3850c3d 0x2d1422a80c504be) (w 0x17a437688110e8e 0x2e8e3a28b1d07f2 0x17a25d2c18712c5 0x2e945234ba78512)) (q (w 0x195428d8ba30e92 0x149c3a1850f0e96 0x2d52523c5290e2e 0x291c2f24ba3830e) (w 0xfac2604a478caa 0xfdc06784169753 0xa941354bab863a 0x227427742a58546))) (q (q (w 0x13b20fdc1fd03f6 0x2eb6262889d863a 0x17825d7c0db0209 0xb3c30f4bb18bf6) (w 0x33c20a4bb38ab2 0x18c0cc81c4819f 0xbec29e84ce976b 0x90c1374bb78b9a)) (q (w 0x7640b6424381c2 0x2ee618e834882db 0x1dc25ddc1490955 0x18425dec47708e2) (w 0x17825dfc53b0886 0xba441b4bc18c62 0x2f0e0738483106f 0x1b4a5e2c139094d)))))) (q (q (q (q (q (w 0x14125e3c13d0286 0x2e4425d48ef91de 0x2f2632488609723 0x2f2e0fc82010b4d) (w 0x168c2d381dd0a9d 0x2f3e32f85e8979b 0x13441bc853f1019 0xcc447a4bd189a6)) (q (w 0x2d461858b5091eb 0x2f4e2fb84790c51 0x2f5606a84830ff9 0x11ee06a847b0829) (w 0x2f5e23c847f1019 0xf6e1f283db06d9 0x2f6625483730949 0x12525edc6550bc9))) (q (q (w 0xeec4064bdd885a 0x2e362918b8c97bf 0x2f860318199038d 0x2f8e40682fb099d) (w 0x1ada5f2c1671209 0x2e4e5c98be78d4e 0x27da5f4c42d0931 0xc8427849f78a16)) (q (w 0x2fb63da827e97d7 0x13240cd850d09fd 0x7c40f285be97df 0x174332867497e3) (w 0x1a2433f818e80bb 0x100407a84208ceb 0xe0e1c18ba097e7 0x185a5d0c16104b1)))) (q (q (q (w 0x146427f4bf58bb2 0xa1c4a84bf78bba 0x1a1c35a844692a3 0x18a41ca85a297f3) (w 0xc642094bfb8ae6 0x74c16a4bfd88fe 0xa141324bff839e 0x67419d850084cb)) (q (w 0x11b423386aa9803 0x25e40ca886a9807 0x2094323486b8502 0x1ede2f887b6980b) (w 0x301e11d80db04d9 0x302624180d50829 0xcf2605c1610369 0x141c27f4c0d8072))) (q (q (w 0x304602d8bae981f 0x304e35586a50651 0x9aa60ac0f304fd 0x45a60bc23b030e) (w 0x61c0d94c198152 0x307609f81069837 0x2c9a60fc0590369 0x13ca610caf107f2)) (q (w 0x150c4064a2f945e 0x30960c388809847 0x9c2613c1871711 0x6ca614c18705d2) (w 0xc5c2814c2b80aa 0xa0c18b88ac985b 0x229a617c505115b 0x302a618c26f0ba2))))) (q (q (q (q (w 0x9426e4c3380b2 0xfdc2e9402589be 0x30de0708414986b 0x45a486c03f1219) (w 0x2ac0054c3981e6 0x2bc00540238046 0x36c4d588a68157 0x30ee1fc8b44815f)) (q (w 0x115461ec3f91579 0x31064188420987f 0x310e0ef81e309a1 0x311611e823f1331) (w 0x24aa549c31d1525 0x1e9a495c32501d2 0x6d24abc0c912ae 0x10c57a4c4780b6))) (q (q (w 0x312634786c895eb 0x17a2625c043067d 0x5844f04c4d851e 0x1832628c53b189f) (w 0x36c4704c538be2 0x21f262ac31d0ada 0x19bc3404c57863a 0x56412e468196be)) (q (w 0x316e18e89c298b3 0x13ba62ec3150815 0xbf42694c5f8356 0x2032630c66b02c6) (w 0xcfa631c53f0a7a 0x15c1a64c65807a 0x31a616e8c0698cf 0x1282635c02102f1)))) (q (q (q (w 0x11bc54a4c6d8872 0x31be11e8254952b 0x18a2348c6910441 0x104a638c4730aee) (w 0x31ce18e83f508f2 0x25821e8c66907a1 0x12aa334c189064a 0x31d61e0834f06ee)) (q (w 0x6ae47e81ab13c1 0x182a63bc3eb0971 0x9622f9c5f30856 0x10e44cf4c798f82) (w 0x183263dc4a50952 0x20342fac5f50576 0x31fe2ba868898fb 0x168a640c1db1019))) (q (q (w 0xa46184c8386f6 0x19f2642c0db0056 0xdcc2d14c878d0a 0x642644c5410c16) (w 0x198c31f4c87990e 0x32362e384ee9917 0x24aa647c56d11ca 0x80c277492b831a)) (q (w 0x5640df4c9183fe 0x32560bf885e9927 0x41264bc17d0385 0x6ca024c04901b2) (w 0xae194802b0062 0x266a194c0d50205 0xc9420b4c998c9a 0x23f264dcaab0ce2))))))) (q (q (q (q (q (q (w 0xe6c48b41ad835a 0x6d40fc8192993b 0x17bc3144c9f8362 0x5b40d94ca18c3a) (w 0x73434a416d8362 0x12241b641cd8592 0xc8c0c1880c8d2b 0x2d3e5a786889947)) (q (w 0x256664789591065 0x327a652c1a10a01 0x17e44e44ca78cfa 0x7760ee81b49393) (w 0x1abc12e81e30a99 0x56c3d9454d82c2 0x18b23d9c1610476 0x2592654c5f90546))) (q (q (w 0x131a4b2c5070b02 0x131c2e94cab8d52 0x86c10b8688898f 0x32be4128282995b) (w 0x32c62a8851d09c9 0x25c2637c2bb18dd 0x154440582b718b2 0x32ce32c874698b3)) (q (w 0x138c00ec01d03dd 0x32d6326874683df 0xafc12e4cb78ea6 0x8fc3384cb982b6) (w 0x305c31384f29977 0x18944de4cbd830e 0x1896137826d030e 0x26f62648581181d)))) (q (q (q (w 0x131e311856d098d 0x1372311c69f0cf5 0x141c26e4c0f8baa 0x269e07089a6997f) (w 0x32fa660c55f02f1 0xb7c4064cbf8992 0x1e42958b329987 0x2d7e4ef8b5e9667)) (q (w 0x2c2a662c5cb04a9 0x1e44be4b0b8a1a 0xc7e18f841692fb 0xc7a663c56b0c89) (w 0x5c4585431f81d2 0x29964128a649993 0x332e32682cd0fcd 0x75240ac0ef1029))) (q (q (w 0x2daa666c2250456 0x53c3814ccf81aa 0x9960b8826499a3 0x266c45883b30929) (w 0x21ae412886a99a7 0x1bb266ac8751049 0x15741b64cd781aa 0x160411585bc99b3)) (q (w 0x15c42d34cdb8a26 0x2d242ee87bc99bb 0x5f266fc5190f7b 0x33860df81c70a3e) (w 0x18aa671c00d0ce1 0x240c5f74ce58aea 0x78412a4ce796c2 0x33ae32c875099d3))))) (q (q (q (q (w 0x1ef2676c5750b49 0x154460747bd8a26 0x337a607ca790a3e 0x19fc35548239046) (w 0x33c61b9834899df 0x7ca679c90309fd 0x8444814cf585de 0x337c5a48bf70502)) (q (w 0x78c1634bf78336 0x19243f34cdf8406 0x33de60681c68fcf 0x40a452c16f1149) (w 0xfbc2604cf981b6 0x33f632c8a7899f7 0x1e44be852b1025 0x33fe031800a9027))) (q (q (w 0x340626f83850acd 0xda41c0849d096d 0x340e4ba861706ce 0x3416315856b09fd) (w 0x18aa676c9d119d9 0x62c2774d078b96 0x15046114d098ae2 0x271e2b589c69847)) (q (w 0x342e2a9830509c9 0x2b141dc8c670da9 0x333467b44bd897a 0x1ef412587b5075e) (w 0x104a36ac19b1692 0xe941a047bd862e 0x140a562c35d06c2 0x163419e4b498ad6)))) (q (q (q (w 0x5bc4b381c299ef 0x3436480800a92cf 0x17aa687c17f04dd 0x20d45994d118a46) (w 0x1302689c3e912fa 0x3ac13f4d1587c6 0x34660b3880c9a2f 0x300e5af867f1805)) (q (w 0x346e192832310c5 0x2d220c6c18d10c9 0x88c0ea4b49862e 0x116c6654d1d8452) (w 0xa8c0ef81cc9997 0x348615b88049a3f 0x104a3d9c15f0f65 0x3244ac4cbd997a))) (q (q (w 0x148439c4d23882a 0xecc4cd4d258e66 0x346a693c5fb0c82 0x19b268dc85517a6) (w 0x52c4f5466d8296 0x34ae65c86ca9a53 0x1aba696c8e50e95 0x140a416c25d105a)) (q (w 0x7b40bc4d2f8b06 0x291e523872483db 0x330626e8cc109c1 0xc36186817709c1) (w 0x1b5201fc03f0a01 0x66c0e38079021a 0x34c62c784fe8dab 0x1402699c20b1211)))))) (q (q (q (q (q (w 0x1542c24cf399e6 0x34de2e388e49a6b 0x9ea697c32d1a5d 0xaae66682ab0552) (w 0x34c266dc55919b5 0x21a2698c1d51132 0x164427f4869860a 0x17fc1b681d51132)) (q (w 0x206430f4d398bfa 0x186c2ea85ff142e 0x15640f385bc9a77 0x34fe2c18ac69a7b) (w 0x2d9a6a0c55706d9 0xb4e16682d30b12 0x5e22d5c5ab16cd 0x79426f4d43800a))) (q (q (w 0x5fc5a44d45804a 0x16ae2ac85aa9693 0x17542ff8a1703a9 0x2a862838aa09a8f) (w 0x22c26a4c58f16cd 0x24dc4ba45958b2a 0x1ecc12a49378c2e 0x35361c089749a97)) (q (w 0xb522cacd270b29 0x353430b4d4f8552 0x35462c789089a9b 0x26ba6a9c15b04a9) (w 0xa2c40a401f803e 0x26be28e8d0a902b 0x2ed2685c5111a5d 0xa2c5f04bb58516)))) (q (q (q (w 0x34be2888d3e97c3 0xb4a23dc3f508f5 0x16cc2d542d38c96 0x62e0c581fa8b57) (w 0x2b6a0fdc5d51a71 0xa4c3f445b38cae 0xf0c02988628527 0x187c2ff881890c7)) (q (w 0x16ea166c2cd0c36 0x1764141481996b6 0x34fe020886a9a73 0x169252bc04714ad) (w 0x218c1a54d5583c6 0x31242bf48638692 0x355e0af82589893 0x1324284858d1169))) (q (q (w 0x165415482f09ab3 0x19545724d5b97fe 0x357e41387629abb 0x20942ac8d3d0c31) (w 0x17ec3258b770b02 0x13245ae8aa08c33 0x358619a800a96bb 0x192c5bb8cdb1049)) (q (w 0x33344398d3099b7 0x21ae145886a90e7 0x15ac14182dd0c5d 0x32428085030bba) (w 0x11bc42a8415062e 0xb2c4d681d49ac7 0x35962ea861a935b 0x34c62ee824b1a61))))) (q (q (q (q (w 0x12a2673c21119cd 0x5844164d67868a 0x35a611f8258905b 0x33926b5c5390d5d) (w 0xa40c94d6d8b96 0x64e2fe89748053 0xc2442780211981 0x2ce26b7c4c90a16)) (q (w 0x35c6283855116ba 0x2a7a6b9c88f0e85 0x1d0c1e38d758282 0x8444f4d778e9a) (w 0x17ec4b987ca9af3 0x2ab41fa885492e7 0x35ee02883bb068a 0xca26bec9fb0951))) (q (q (w 0x67c0ea4d7f8282 0x360e6bf86ec9b03 0x327a6c2c2dd19c9 0x119463c4d8782be) (w 0xfac3a484b902c2 0x1d0c36c84551ade 0xca409c8d830e8e 0x354082805500b6)) (q (w 0x213a63cc7170e4a 0x138a6c1c4c90a16 0x1bb26c4c55d061e 0xa3458d4c7998f2) (w 0x81e10381d49b17 0x325a5c2c19b1709 0x227a64bcb59039e 0x22b26c6c4c902e6)))) (q (q (q (w 0xb742b585030f6a 0x358c2e487a70c52 0x35fc3a348ad88de 0x13441bc8bd69ac7) (w 0x94c4558ce509a6 0x2fba129c5cb0b9e 0x8f41294bd799ce 0x3522129c25d04b2)) (q (w 0x11543268ccb12e6 0x15ac61684189997 0x332c3a98bd50906 0x66c06a8ccf0e06) (w 0x2fd2616cd6318f2 0x339e2ec85df1316 0x2ab26a4ca5d0c39 0x41420a8051176e))) (q (q (w 0xe8c06a847b0906 0x1d343818ccb0ea6 0x1d2428c87430a26 0xafc3464ccb8a1a) (w 0xbf440b42bf8572 0x332a40bc1691732 0x2edc3554b99999e 0x2ede20a898307ea)) (q (w 0x3522665c37d0629 0x2e646b14d49856e 0x215a5cccc79185a 0x442694c2d8282) (w 0x2e665cc873098f3 0x363e412824b0505 0x1bb26c8c23d04ad 0x177413d4b999732))))))))) (q (q (q (q (q (q (q (q (w 0xc5c2b582dd0a0a 0x105420c87fd0f4e 0x15ac48e84129b27 0x321a48ec62f0f4e) (w 0x7fc64281df0546 0x301c1378baf107a 0x321606d823b1012 0x220c5aa8b490ff9)) (q (w 0x20244ff8c849693 0x2ebc39280db0476 0x2d224ffcb9909ce 0x1bb25a4c46f01b6) (w 0xc420c49ff93fe 0x2f325ccc0e904de 0x17bc6824baf9906 0x28b46174bcd8baa))) (q (q (w 0x28042ea85d90bde 0x15ac3ff4a018bde 0x1ffe5b08bef062e 0x22b2516c30f06d9) (w 0x320e2898c2f8336 0x1ff44c1839b1405 0xc6534a038832 0x329e34d83008007)) (q (w 0xf3a682c3710695 0x10543fe839b07ea 0x365623784190cda 0x1e9a500c19f1401) (w 0x280c3fe84150406 0x365e1d4836c9407 0x1f226ccc2f91129 0x50445e4d9b85ba)))) (q (q (q (w 0x366e6cd8b76917b 0x36761b383690929 0x10526cfc2ad05a9 0x151463f4da187ea) (w 0x32b41e185a90b4e 0x3944c145458d56 0x146461740e58cd6 0x30de1fb8c36985f)) (q (w 0x2f6425489a913d1 0x31fe220880c93d3 0x2fda656c2f91689 0x2cac1294bf78516) (w 0xedc02242538472 0x2f5c6a48256876f 0xa045a282390bb2 0x66c145883104fe))) (q (q (w 0x28b25ebc0bd08aa 0x2f344c885370672 0x132452e49918bfa 0xb744c885e10c3a) (w 0x2624c8c1a10506 0x24cc36c808b1a66 0x1c5c494801f03aa 0x187452e855f09ae)) (q (w 0x26442ec85dd0496 0x7e17c834308aa 0x172c6958d850505 0xadc12b87170472) (w 0x2d140d08027003e 0xce41db8504803f 0x157435787488117 0x35b469543398a72))))) (q (q (q (q (w 0xce430e82b704ae 0x1fd416e808b06da 0xfec4188283022a 0x7c2eb85df0bb6) (w 0x2e438182670ea6 0x684013834317ae 0x115405980bd0016 0x20c46568928803f)) (q (w 0x54c08986d90e2e 0x6841a18bd7003e 0x1d3405980bd0016 0x22e5fb8bd6803f) (w 0x5845d082530e99 0x1c5c6b78cb90e92 0x68404587530e86 0x2f405c87030016))) (q (q (w 0x1ac400f89ff0166 0x1d4a00fc9ff017a 0x7c3a3408b8906 0x2f0c3a9401f8e4a) (w 0xdf46cb41158e62 0x7e00f811484a7 0x30dc31281ff0d1d 0xfdc0708243134e)) (q (w 0x77c11d849b0f66 0x2712070c809107a 0x8ec07080e981d2 0x103c33784c681c3) (w 0x32a413689a7030a 0x38417082a5140a 0x8ec404849b02be 0xa961f1836c81c3)))) (q (q (q (w 0xce62608b910d32 0xede32c84551a26 0xedc69d82ab0da9 0x1154289819b0516) (w 0x20b43a442ab8cb2 0xaac6b88717076f 0x27fc206865908aa 0x201c19c401f803e)) (q (w 0x45219cc65908aa 0x236c425401f803e 0x103e0b0825c822b 0x1d1a263c68f1425) (w 0x2d122ecc725003e 0x2c542eb8625862a 0x44c28484c11a06 0x115432b85b3017a))) (q (q (w 0x1b566ae8a77172e 0x27fc20685d90e8e 0x20c611d884a8bb3 0x236e22783fb0815) (w 0x2b02494c3a70b81 0xb94643499181aa 0x50408149a79732 0x2aa2509c0e7138b)) (q (w 0x128c26784d30882 0xbe418483b90e92 0x1c0c1ae835f027a 0x1d0c05c80790a56) (w 0xc8c18e84e907ea 0x2d5420c8415062e 0x39c238859b0c0e 0x128c5d187168947)))))) (q (q (q (q (q (w 0x11c40738a130dda 0x1ac443544a38e96 0x113c1fd8973157a 0x18540f389289553) (w 0x161c0f9882510c2 0x18562fd836d19a6 0x1f8c17c8a290e2d 0x181c22788db1552)) (q (w 0x185440149298c42 0x334c41282ef0ab2 0x10346bf86ed1252 0x1d2c529859b093e) (w 0x366c251c4a30e62 0x33840598cfe8c2b 0x141c5ae4929957a 0x17342094b5d8aa2))) (q (q (w 0x2f360a38cf89733 0x2f5e3cd85d104ad 0x278208ec11d0569 0x16244584bf782b2) (w 0xb745b44c878596 0x39c2388c87195b 0x22c2643c74d0e4a 0xdb42c380e7195a)) (q (w 0x321c5298a0d089e 0x1782506c4710e9a 0x79c2e04c8787f6 0x33861d38cad8ab2) (w 0xbc60e781d105e1 0x33fe13d817f12c5 0x212a681c5270bc9 0x245611d8c4f122a)))) (q (q (q (w 0x29e460785fd1459 0x9bc2e8894a981f 0x36744ba4d13830e 0x1dcc627877492eb) (w 0x20b2394c7290e36 0x31ac2714c4f88aa 0x2d9c67088609a77 0x12245654ce18b0e)) (q (w 0x1b940a983389a93 0xd2c02d80590dfa 0x1d8c18e8c5905f2 0x2cec39787230f1e) (w 0x29e42eb8ab51ae2 0x39c41b472388aa 0x35b609c8102906f 0x258a6b7c455100e))) (q (q (w 0x248618e84191242 0x752504cce11411 0x17fc4528ccd0b16 0x162e28f85510baa) (w 0x20f2666cd411259 0x1a646668d71856e 0xc0c35d8752999b 0x361622a8ac31666)) (q (w 0x361437e8a530d29 0x333622a8ccd1586 0xb541fd82ad1619 0x294c402897306da) (w 0x1ba43978339029e 0xdb2374cccd08aa 0xf8c25b4ccd94a6 0x333424ec36d093a))))) (q (q (q (q (w 0x266a666c4550d32 0x25cc412836d0912 0x115437e86eb14a6 0xaac5da83409b0b) (w 0xc0c0be86bb0e82 0x25f459980bd0b8a 0x33341f4852b1586 0x115420686e91b0a)) (q (w 0x162463486448dd3 0x122458682ad03aa 0x12f24bec36d07f6 0xab44bf82d50252) (w 0xfec2448b0d1596 0x25cc4be872706da 0x11542fd8a53100a 0xb5416987308253))) (q (q (w 0x20141fd8b0d055a 0x294c1b6845512e6 0x2dc08d42d38ea6 0x294c1b683fb161a) (w 0x2ecc4d681d30186 0x127225ec75308aa 0xb3224ec4550d32 0x1c0c3a58317032e)) (q (w 0x237c3a541978832 0x1884206849c859b 0x44c409800a893b 0x1c9e05e817d0166) (w 0x1c9c409c3290dd9 0x201c29581390b8a 0x127622a849d07d2 0x201e22a89890ea5)))) (q (q (q (w 0x65430d85d71251 0x24a60e7822517fe 0x189622a8abd0c49 0x175c2ef81f319fd) (w 0xaac3a589290c4a 0x53c5e187310fee 0x6a420681010672 0xaae3a4874308aa)) (q (w 0x237c66780d5032d 0x115415586ed0906 0x65e3a1880706ce 0x2192155c58b181d) (w 0x90c4958d090482 0x13144f0816304de 0x41a121c0db030e 0x35409d856b035a))) (q (q (w 0x574121873116ce 0x2e46cf41ad93c2 0x20141fd8b0d017e 0xc743e2424388aa) (w 0x2fc6a7458b830e 0x2e4425b814f161e 0x8cc0df4865891e 0x2ffc0be8d5b033a)) (q (w 0x44400581530226 0x130405c80bd0166 0x17ec6a68973100a 0x44c6a7827d08aa) (w 0x339c26080b90216 0x35344b98805017e 0x1c0a119c4550bf6 0x24ae0618929999e))))))) (q (q (q (q (q (q (w 0x11943e082570e49 0x17ec3988a2101aa 0xb74663497d92e6 0x25fe06d80af11c2) (w 0x31a1e9c3d3096d 0x36c0834b0f8152 0x303e62687309667 0x17ec49b4ccd8dda)) (q (w 0x29dc22a86d50226 0x24de2eb86248dab 0x2974673c5d71689 0x31467fc92d0c36) (w 0x356e22a8d0984be 0x11546a68b15126d 0x17f44b588da9b0b 0x186c26b8ce692d7))) (q (q (w 0x3362673c455125a 0x2d126cbcb47091e 0x11545168cd91626 0x2d166738b969627) (w 0x4ac6a78bff0b29 0x336622a880512e6 0x278417d8c430d7d 0x13140b08a291096)) (q (w 0x1afe5d989ac85f7 0x32f25d9c4650831 0x241e0c3831d120e 0x25fe06d8bb312fd) (w 0x15ac4018d3d16cd 0x2eb429987310a72 0x178c273849b13c2 0x1c5c3a1874902c2)))) (q (q (q (w 0x125450488249767 0xb743e486990e62 0x2ecc3a58acb16ee 0x97224ac5fb081a) (w 0x278429c8803056e 0x2d9c3984a0982c2 0x156615b88030ab2 0x334a5d9c59b1419)) (q (w 0x2ecc39888250d32 0x1d1c20687251432 0x15dc17d4495892a 0x1e6c5d685d107ea) (w 0x1d4c30387430d33 0x166c2068bbd0e2e 0x129421b882c997b 0x1c0a673c13d19a7))) (q (q (w 0x339c4ff8d3d8172 0x9442068bbd0e96 0xbea65eccbd0e2e 0xbf423c83651976) (w 0x28a4334869906f2 0x17641c887750e52 0x1d5c41688b90efa 0x166c3038cbd0e36)) (q (w 0xbee3a48251092a 0x1c0c376813d1119 0x1c5c39280bf0186 0xbee3a3874305f6) (w 0xf0424ac4410955 0xadc29c81148cd3 0x17ec0b0861b0f96 0x160466a8730822b))))) (q (q (q (q (w 0xee43a5851116ee 0x282408a84370942 0x1c9424d84710ea6 0x9445d945118e2e) (w 0x16245ee86be8d33 0x282c4128b671a4e 0x1d4c50c86990e62 0x144617d840d0a22)) (q (w 0x1c0c2c4c0b90dd9 0x334c394c13d0282 0x3546ca4a0988de 0x2f6425480bf0dda) (w 0x1c9423783430b36 0x144439487171412 0xbee3a3874905f6 0x13144f089e31a31))) (q (q (w 0x166c30387e28a23 0x10dc5384a09899a 0x128a5bbca091417 0x2ece2a8880316ba) (w 0x11845d9813d0e29 0x2dde3928b771412 0x200c1b68ce10e61 0x2ddc2a887530d32)) (q (w 0x1a66504844f08ba 0x3a461b82e11a95 0x283c3d748038476 0x1cc43a587431526) (w 0x31645ae83091006 0xadc2a88bf504a2 0x17bc31682dd1016 0x202e34c846f14f2)))) (q (q (q (w 0x22a4504c0bf0dd9 0x14744ed86d8941f 0xee42e085bb044e 0x30c35f8a0f0952) (w 0x18a42b5880b0e4a 0x11bc2a88a790bde 0x27b43d9480b8d32 0x30dc401825501d2)) (q (w 0x4f438148038476 0x12924f6c46113b7 0x10dc2308a7993b6 0x1a64237880b16ef) (w 0x28217dc2fb0e2e 0x98c4b84699842a 0x89e11381d484c7 0x6ba17dc2fb0e8d))) (q (q (w 0x86c4f081b50052 0x20dc4e4868f02ba 0x1c5c1db87248053 0x16940d5874a9017) (w 0x1bb20d5c56b0b1e 0x1cc450780bf19f2 0x1f2c29c81ab16ce 0x26b43a680c30ea6)) (q (w 0x1a0c01441ab8e92 0x7dc4d484a9133e 0x14e409e802988de 0x6ac3a489ad0e9a) (w 0x25c616882cf0e2e 0x11bc254859d0051 0x185c2f78629027a 0x26b40d5846f12e2)))))) (q (q (q (q (q (w 0xb3c3a487170e9a 0xa617d880b05a2 0x10dc230847114f1 0x186a014c0290357) (w 0x6ae3a985fb0356 0x52637381490da1 0x1344267816305fd 0x1a9401588550b9a)) (q (w 0x26a42cf86ab0d3a 0x11bc2548bd910ae 0x30c3818a0f149e 0x20b43148bfb0e4a) (w 0x187c30d85390bde 0x1d345bb874908de 0xa438b81ab08de 0x1ef41ac402985f6))) (q (q (w 0x58e4e0807507e6 0x1cc20d5c2fb0e99 0x15ac5b384cf907a 0x14e44b982b70b4a) (w 0xa84406459d8f96 0x86c08f897305aa 0xefc5ec859d042e 0x1c94252843b0952)) (q (w 0x16764128d268543 0x16743988d710e49 0xa845c9842906da 0xefc5ec84a50c0e) (w 0x1f2c2ae89730952 0x33e44fa87308543 0x1d4c15080bf0dda 0x1a9616887248543)))) (q (q (q (w 0x1c5c0d584710541 0x1a920d5ca0b0052 0x1ca40d542a1827a 0x17ec505861a8357) (w 0x186c23089db0356 0x6ae3a981ab0bf6 0xdb2368c5ef13f1 0x236c1ac800b065e)) (q (w 0x1d40598163017a 0x348a03ac7430612 0x1d2c0b1c8e50b92 0x200c39889ff053e) (w 0x204a394c5e304a2 0x224c1dc86d900ea 0x1ef623788570952 0x1ca43e5c13d1a79))) (q (q (w 0x1d343de82b708de 0xbec01481ab0e2e 0xbec3a687bd0542 0x1e6a150c0290356) (w 0x200a394c8e50b92 0x186a070c46f01c2 0x61c64747bd944a 0x15ac2858ac69007)) (q (w 0x2394314836d0e96 0x35942ae85ef0bfa 0x1d0c21b861f0c36 0x1c92405c857094a) (w 0x1cc40708813817e 0x23940ea874b1402 0x186c2af85ef0bfe 0x202c4f6846f0c3e))))) (q (q (q (q (w 0x17bc69640e188de 0x1184061861b13fe 0x202c07086ed1152 0xa8438b874d08de) (w 0xa601482fb0356 0x38647286d112b5 0x169c1ba8cb90a9d 0x6ae2b6895b17a6)) (q (w 0x1ff2014c0290e8d 0x15b44e18d230822 0x10462b68bd48543 0x12522a7cd7b0211) (w 0x1b042a64495878a 0x2f6425489fb0d52 0x3922a6c9a908de 0x204a072c98301be))) (q (q (w 0x27cc3a487170a9a 0x127c01486070b36 0x2f9c224454d827a 0x34f2368c4d50893) (w 0x34a41e7454d8a9a 0x12a44fd854f079f 0x11bc0a389a917b2 0x27ec23d84488a9f)) (q (w 0x11bc5ec84a50952 0x27cc2a686ed0a9e 0xa438b859b0c0e 0x30c392480b893e) (w 0x202a4b8c7031127 0x15362a686ed0282 0x103c15b8d6b0c39 0x19842fd8813086e)))) (q (q (q (w 0xa42f184a50e92 0x4f42a68717093e 0x1be2405cd3d08e2 0x40a4c1c9f30a9e) (w 0x267c4d6c9d91556 0x27b625284a90876 0x181c4c186ed028e 0x27e64d6836493eb)) (q (w 0x27cc3768147092a 0x11b423389fb8c0e 0x27d64fa8a0188de 0x282e2b783230fb5) (w 0x278417f85a1009d 0x27fc0b0874b1452 0x1a6c1e380c312e2 0x181c22486870942))) (q (q (w 0x15344fa87030e9a 0x1bb424f80290e2e 0x30c4ff42ff9016 0xbfa224ca0b0e96) (w 0x1c0c22486ed08f6 0x127c014871713ea 0xbfe2a6880b0e9a 0x1284368816112e1)) (q (w 0x112417f8363078a 0x27d4303874d0e06 0x127c01487171016 0xbfe23887490a9a) (w 0x60c01682bf1a55 0x16fa1b1ca930f5e 0x2d746a28ca10ad6 0xf162a885070992)))))))) (q (q (q (q (q (q (q (w 0x112605e8ad10815 0xd8c3a183090a3a 0xbfc39283c50e96 0x181c2cd89f308de) (w 0x1aa405f849f0052 0x10dc6be87171352 0x11bc25483b9094a 0xa4303859b13e6)) (q (w 0x2e4a1b1cd3d093e 0xd8c376854f08f6 0x11bc6be84a50952 0xa4303859b13e6) (w 0x1b621b1c717093e 0x78c091407580ea 0x1a3410d807f12b6 0x17e406f81351a36))) (q (q (w 0x23943fe81830b92 0x1aa42b68c8f1066 0x129421d84a9077e 0x10540178c1280ff) (w 0xf3403a402f8826 0x12a41dc874d10ae 0x142c1b040df88e2 0x129421d89fa8247)) (q (w 0x6bc13486ea878b 0x27fc13081590f42 0x27e437786f71b06 0x167c01584190192) (w 0x17243d3862905ba 0x1fc345802f0d46 0x10ec1e383bf078a 0x181c25284a91306)))) (q (q (q (w 0xae06f8a0101be 0xfd420a807519ad 0x215c1df83cd1726 0xbe1dc860713e6) (w 0x12a401786210cc1 0xd8c01585e3094a 0x127c01482ff0e2e 0x11c45ec402b88e2)) (q (w 0x132429a402b8056 0x14e40ac84e309ca 0x25142d481b505f2 0xbe1a1821f00b2) (w 0xdb203acab10695 0x37e1f0807f87ae 0x1bb20d7c7cb0055 0xac0d782ff8282))) (q (q (w 0x17345af84188057 0x22b20d7c79b063a 0x10ec4cf43638342 0x18ba1e2c4a9094a) (w 0x28343a943e185d6 0x153430a87528a9b 0x166c4f8454d8b36 0x2f5a2a6c8370a9a)) (q (w 0x9142b587250ab2 0x336c3a58921175a 0x1d243a989f30e62 0xac0d486070fea) (w 0x255a2a7c54d0b36 0x2a4c3cd87af02fe 0x1fd43988c830e96 0x1534015854f0352))))) (q (q (q (q (w 0x167450c87248a9f 0x2aa466d836d0946 0x1d4c4f9873114a6 0x15342cd802b0c0e) (w 0x134c1fa8be48947 0xbe426284130fb6 0xd7c1b0874b062e 0x1cc403c852b185e)) (q (w 0xee45ec87490e86 0xac40989c90952 0x128e251854f0a9a 0x1e459a8c1912f5) (w 0x6a43fa87430e62 0x153c25185598272 0x1d32251c02b0a9a 0x153e251854d90ae))) (q (q (w 0x318c05f85110e49 0xb9416f83f51826 0x2da420a84190062 0xefc5ec80e716aa) (w 0x128c3a4874d0952 0x324c26942e58a9e 0x1d4c41282f90452 0x13140cc88150816)) (q (w 0x1d2c00589850542 0x1ac436c88230166 0x1d3403c80bd079a 0x1fd43a487430e62) (w 0x10dc172854f0352 0x128c01584a9094a 0xc645db42a18f96 0x181c41b87e285cb)))) (q (q (q (w 0x1334252843710ae 0x1f8a251c13d0542 0x181c41b870308c2 0x128c15084cd0b36) (w 0xf1c5d784a08947 0x1a0c364857f0e9a 0xfd418e83190322 0x1064136803103fe)) (q (w 0x39c5aa84150f82 0x13340d48607106e 0x646150802b0946 0x1cc43f187ff0e95) (w 0xd9434181af099a 0x2f641dd84370876 0x6a430384a9094a 0xa84015813d0b36))) (q (q (w 0x34fc3ca44a38322 0x1ffc5b08b85114a 0x6bc3c484c90a1a 0x1cf414583650d06) (w 0x2f6442b83bb0876 0x6a420684a9094a 0xac251813d0686 0x64669e81910542)) (q (w 0x10541f98ab50e85 0x14941b044a381ce 0x129421b84a28a23 0x1442251c1910542) (w 0x128a288c30900f2 0x1d0a251cd3d027a 0xac25483b90a22 0x128c2ac81910542)))))) (q (q (q (q (q (w 0x1c0a015c02b0322 0x804531419188c2 0xa865d689630d16 0xd341a480110601) (w 0xae238802a8023 0x21a2251c40d1779 0xc744bf454f8bb6 0xae01586ec8ab3)) (q (w 0xa141678a650595 0x5a463c42cf848a 0x132c5d841698212 0xb3c132861b080a) (w 0x17ec4f78731048a 0xca6194802a8aff 0xca22cec525109d 0xd72015c02b0282))) (q (q (w 0x1e405983091ac2 0x101c2f043299b1a 0xdb42a789c08b3f 0x144446d835d074a) (w 0x1d222a7c30900f2 0x1c9438b85a1989e 0x2824330ccb30c2b 0x1a0e0158cb305f6)) (q (w 0xac659861505f5 0x1d2c2c587428c2b 0x1a0c38b87310da3 0x1d2c6138a088d07) (w 0x119430a87170e62 0x32cc17d84551586 0xa217dc6830056 0x1d0a341c02b1966)))) (q (q (q (w 0x1c943a58717120e 0x154425785d7156a 0x196417d872308aa 0x1bb2391c7310d06) (w 0x1cc43a587430b16 0x2ad439180bf0e2e 0xbec2a884af0bae 0x225217dc68308aa)) (q (w 0x42c4154723863a 0x2fd45ff85ff0226 0x154459c8cfd1676 0x115419c88290cc2) (w 0x288c62c46618cb2 0x1d0c392831d00b6 0x198437687170c2a 0x196422a82fb0056))) (q (q (w 0x5145cf42fb8d06 0xee42b5888f0b86 0xc7402d834d175a 0x1d2438b87430e06) (w 0x30c2f185330dda 0x2fc22a86590d7e 0x3662330c68305f6 0x1d0c3768263063a)) (q (w 0x19842a88b390e2e 0x196422a82fb017e 0x2062131c74b0d06 0xbee2a883090a3a) (w 0x1bb4330c0d51add 0xfa417d8615017e 0x1034341865904c6 0xbee241872884c7))))) (q (q (q (q (w 0xac3ab8029196e 0x98c01587750eee 0x316c08a87528053 0x11543a687490e4a) (w 0xa4131874b0e86 0x338c66046158e2e 0x13cc261818906ca 0xbe41b883a3113a)) (q (w 0xc743918bab10fa 0xdb20c4c56d17a6 0x25cc2ae88650486 0x90e22a8b47100a) (w 0x1a0e3a9808b0e51 0x34844be46bf8486 0x1bb42c581890ea6 0x11543a687430d7e))) (q (q (w 0x98c29a86150e96 0x62638b80290bc6 0x1d2c3a682fb0e85 0x98c0158189196e) (w 0x15ac3f58b668313 0x2e945d687530e62 0x12246cb453598b6 0x11542fd87eb1442)) (q (w 0x1cf646f87528c2b 0x1bb42c587310c2a 0x1d0c29a87490d7e 0x98c38b874b0e9a) (w 0xa60c4802908aa 0x171c0bf8b2b0c55 0x238444e84f30192 0xc744858731048a)))) (q (q (q (w 0x1d2c3a687430ada 0x6240148cb70e2e 0x1302014c2630056 0x193405f8d4d19b2) (w 0x1d1a0c4c4550bf6 0x34dc52f45358056 0x15b40d585a708fe 0x18562088cb68357)) (q (w 0x20b435fc8130dd9 0x1c923d0c4550e92 0x2fc50282a3081e 0x270c47e8bd31946) (w 0x15b4527853f0a7a 0x1e8465b86ed0e92 0x14d438b802b0e9a 0x6b4168453d84c6))) (q (q (w 0x25cc40285390e4a 0x6b63a68455168e 0xb46397872b17a9 0x14fe0618ccf0e29) (w 0x15b40708af70b4d 0xb44208853e81c3 0x115438b882d035a 0x98c29a853d0e9a)) (q (w 0x18543a641ad8e92 0x98c01581ad05a3 0xe41ab41ad8a7a 0x90c376453d86c2) (w 0x173c62f80e08487 0x14fe2b6825d04ae 0x328c09a83730249 0x20cc20984150bf2))))))) (q (q (q (q (q (q (w 0x119409c8c8f11ca 0x168c1dc84b70982 0x38410d856d17a6 0x3863a9853f0d4a) (w 0x185c15b85390486 0xfcc2eb83090f7a 0x4963a68455156a 0x87c01e8b750db1)) (q (w 0x2d940d58359042a 0x2c392870300ca 0x1bb405e80bf0172 0x181c3a68125196e) (w 0xc2446d84cd0056 0x49622a8ab507fa 0x236c6cb83d306d9 0x175c30b855d0612))) (q (q (w 0x1d340708455156a 0x1ef430b82b70a72 0x2ad41f985d70612 0x10443a640e188aa) (w 0x49416880e0826b 0x1c5c29a81ad0056 0xa63a5802904c6 0x7fc33a816717a1)) (q (w 0x2f4c41989c9064a 0x120c4bb89c311fa 0x1ba2070c4c50ada 0xac6598197093a) (w 0x17143934125817e 0x49429583e9017e 0x1bb40158cb30672 0x1d4a092c5350052)))) (q (q (q (w 0x282c07041ab98b6 0x1d4c3a4874d0352 0x14d401481891026 0x1d4a070c6ed024a) (w 0x65c24e82d30252 0x1d4a092c02b1966 0x2bc4bf87af0c4e 0x1cf2094c31d01b6)) (q (w 0x2eb409281290afe 0x32cc2cd80290e86 0x1d2407085350056 0xac6598660824b) (w 0x4960708535024a 0xadc128883d12f9 0xac3a38455100a 0x4a449587248253))) (q (q (w 0x62420887528313 0x4943a686150e9a 0x252a070c02b01c2 0x201c37441259356) (w 0x201c25e41898cb2 0x289a0c4c1890cb2 0xc9420c419780a2 0xfdc06740d981b2)) (q (w 0xc745d58680819f 0x98e0a88c76835b 0xaae22a82ab19f9 0x32dc29a82430ea5) (w 0x13ca168c0e10056 0x1dda169c8e104d2 0x32cc155432585f6 0x104617482d08673))))) (q (q (q (q (w 0x1d34398808b02c5 0xa407083390c42 0x6a420887f70056 0x22e014853505a2) (w 0xce43a684831065 0x22c015802901c2 0xaaa045c2d10a6a 0x176c2ce42ab8cb2)) (q (w 0xb3c13242d1956a 0xce64bf8752859f 0xac65b81290ea5 0x4a629a82ab026a) (w 0x1cc43a1831d0671 0x1d4c0b882cf05a2 0x11540158cb70e4a 0x38404581290a6a))) (q (q (w 0x189c20c41358052 0x2be06d80af11c2 0x14d415582fb0e99 0x1d0c0b882d08557) (w 0x4a409a82ab0e4a 0x384045853508aa 0x6f41b040298052 0x386014874a8117)) (q (w 0x41a094c64d0465 0x8ce06a81358276 0x452155c2e50831 0x1d24392801f196a) (w 0x115401585e30e2e 0x4a200fc53501c2 0x14d408086210312 0x3844ff802b0bb2)))) (q (q (q (w 0x45605f801f803e 0x30c08a89290dd9 0x16c119401f803e 0x22cc33741158e06) (w 0x62609d888e8253 0x17640808cb50485 0x7c070802b13fe 0x1c5c08a86ec8057)) (q (w 0x14d401580bf0186 0xac29a41158e86 0x1ed410581c28057 0x2c44c81d51266) (w 0x7ec2cf8249048e 0x362466488a51b1a 0xac28684c902e2 0x456070801f022a))) (q (q (w 0x2c5b2833506ad 0x5dc29a88db016e 0x360c184850b0056 0x7e070801f022a) (w 0x1d32015c6550e9d 0x2e943c540e18e52 0x45600f87830e3e 0x1d2c0fdcba50e91)) (q (w 0x4563a181150fc2 0x11bc3a580e10e85 0x1fbc3a787d701c3 0x454015c02b0c0e) (w 0x303c3a74115803e 0xae00f802b022a 0x1d2c3a48ba50e85 0x195460741158e2e)))))) (q (q (q (q (q (w 0xac2998531022a 0xac44486ec8057 0x1ca2015c7470e2e 0xac3a1411588de) (w 0x1e6462d87908057 0x1682119c7830417 0x90e01587170cb2 0x1794123c01f0e9d)) (q (w 0x195c32682328493 0x7c12185310492 0x1c943a1874b0056 0x91c6ad8a768467) (w 0x1e2a119c02b0466 0x19343af87830416 0xac11986570cb2 0x28f44cd402b803e))) (q (q (w 0x8ce0a384a88417 0x90e06180b913fd 0x34f4124c13d10b1 0x1d0c30387df0e9a) (w 0x22a425442cf848e 0xb3c4ff86ed0186 0x1d0c3a6846f078e 0x91c01586070fbe)) (q (w 0x29544108752859f 0xb44599873085a3 0x1bb41e3814700b6 0x1c5c3a1874d0e06) (w 0xac123824313fe 0x9b416e820a85a3 0x4f4073823b078e 0x1d3438182490ea6)))) (q (q (q (w 0x313439287310e86 0xb3c12182d1163a 0x35743a3802b048e 0x27fa105c02b048e) (w 0x29dc5728d5b0daa 0x82c015840d0cae 0x1464280402b848e 0x1234424420b8662)) (q (w 0xa0431b85e68487 0x143c51c42478f6a 0xb3e62582808493 0x13640f885ab0ac9) (w 0x253c4508a3b092e 0x119431742d185b6 0xb961408c4105ba 0x40a19cc40114f5))) (q (q (w 0x2a099c133026e 0x145427e41378032 0xf7c2cc8bf08823 0xa9a24bc1cf06ce) (w 0x1b3c3b041198232 0x2e62153c77b0f0a 0x1b1a24eca5f072a 0x7c3a244bd857e)) (q (w 0x10d4156812689b3 0x186c22685fd07f6 0x49e22684bb0bfa 0xab60838a410699) (w 0xd9406580d10ce1 0x14ce0648104889b 0x31a29ac13f0db1 0x4e4084453f987e))))) (q (q (q (q (w 0x15fe1d785c08acb 0x167e2648d810a09 0x30722d0c2eb19c9 0xe941b645ab80aa) (w 0x49e24381268b8b 0x13f22ecc00501f1 0x1d1a30ac58d066e 0x55a313c7430a9a)) (q (w 0x123464c46378172 0x259402189bc8c9b 0x1a06229840a8cc3 0x354a352c36d145a) (w 0xf2c01746d58582 0x1ba628484e0805f 0x1c7e47089a50831 0x18da07dc0a901f5))) (q (q (w 0x2b145f08b35012e 0x149418483290a22 0x1e7a145c0790516 0x196c57243298926) (w 0x1c9e2a88aa08c6f 0x1cae1fa842b0825 0x108a397c37719e1 0xfe40798b2f150e)) (q (w 0x17ec325892e8e7b 0x1e0e1cc880c8ebf 0xcfa3c2c3c71705 0x114c489478b874a) (w 0x1e7e0a084a88f23 0x305a3d0c2c3131d 0x2ba448147a785d2 0x1f8628488ed09fe)))) (q (q (q (w 0x31c260812b19fd 0x21423f1c4551b0a 0x83c2cb47eb886e 0x30b23ffc50109fa) (w 0x123420f480588ee 0xb040b38cc4900f 0x7944a1480b8566 0x206616188c8902b)) (q (w 0xaf41628ced1019 0x41215ec445087a 0x66c29b482181aa 0x104a29bc50509fa) (w 0x1282411c3f50be6 0x122c576482b88ce 0x213e2438aec906f 0x1804301887309f9))) (q (q (w 0x2b2c2c085130baa 0x172420b48598ca6 0x21ce3008c8690cb 0xd5c44ccb8710cd) (w 0x5e400b835a9167 0x219c26e81f10702 0x308c162860c91bf 0xaf448d42c58d1e)) (q (w 0x14ec2f8893d17f6 0x23b62c58740857b 0x6b6028804b0359 0xf0447ec43f0955) (w 0x244e161825c920f 0xeae05183ab0131 0x107a490c55309b9 0x1092495c4fd0766)))))))))) (q (q (q (q (q (q (w 0x28aa497c3af0766 0xb4083494380b6 0xfc52249458096 0x23c619b88f0807f) (w 0x1f1a4a7c4531a29 0x1841ad495785ba 0xdc4180435b866a 0x145c54587e292e3)) (q (w 0xa5c32b85e50a52 0x1f214dcc3f0536 0x23c04e82830372 0x5540f388e90012) (w 0x4ac16a853f17fe 0x187c5fa88350bfe 0x30fc52e84550c2e 0x18941c3837d06ce))) (q (q (w 0xfe414d84231876 0xa6e2438b2c80fb 0xb561ec865b096d 0x12e21bec4c90dd1) (w 0x149c5ed453f88ae 0x76c0ec825c8c3f 0x1ba6010880e8c4b 0x1403781230681)) (q (w 0x48e53b875080df 0x24fa407c65313c9 0x190c31f827709ea 0x9dc3224835891a) (w 0x2c1c4aa880714da 0x194456d88350bae 0x118a403c2f7091a 0xfc241ac36706d6)))) (q (q (q (w 0xe94212493f874e 0x122c5c884b7021e 0x25f6229836c821f 0x23924bfc5210bc9) (w 0x1406349838bee 0x266e1ec82a4930b 0x1f43f180b5161d 0x1f653b8657187e)) (q (w 0x12ec26084871335 0x1f8c48c897c8fc7 0x182a3f1c7e30896 0xb8c1628c23088e) (w 0xd9435386b705d6 0xcec55c46a78be2 0x246610f8c2a8d6f 0x16a24cdc3c70b45))) (q (q (w 0x10cc2f0421b8436 0xfe405480ad0842 0x32fa4d2c4c90867 0x270e51689ab8aa6) (w 0x34c17484770f7d 0x27be0a0888e93cb 0x27c65338b19067d 0x27ce028804b0cd5)) (q (w 0x25964b286610679 0x191a4fac3b91521 0x1ee43d649f995c2 0x2baa4fdc3a9074a) (w 0x1a740084a01874a 0xdac2438c209413 0x1e7e23b879e941b 0x1402507c31709d9))))) (q (q (q (q (w 0xcc4264850b041e 0x2d2a107c5930b2e 0x124c4eb459386ce 0xe6c1a449d78b0e) (w 0x11ce23983bb0c52 0x245a50cc64b14a5 0x1f34151860b19be 0x3002510c5f10f46)) (q (w 0x108a511c4c90a1a 0x3d413f4a258676 0x28f42104a27849a 0x28ee235880c9457) (w 0xc5251ec4651269 0x3043e14a4f8b26 0x2bc442d884894a7 0x28860a38a2090b7))) (q (q (w 0x10dc4eec47713b9 0x288651084a494bf 0x10d24c2c0091309 0x27a2011c40b0046) (w 0x180457e4435946e 0x7cc108886093d3 0x216a0f9c5fb0c86 0x12e251bc3f9157a)) (q (w 0xeec23a4a6382a2 0x299632581f28777 0x165a536c9f30d55 0x23ec4fe4a798422) (w 0x14344524a7b8616 0xe4c24e48a58992 0xaa40f382068727 0xfd41fb886283cf)))) (q (q (q (w 0x7be0f7838e840f 0xaa606580d10cd5 0xe3e0a884571751 0x12760c3823b140d) (w 0xdb2431c3351949 0x8441414a879a5e 0x24260cf89090423 0xfec516892106d9)) (q (w 0x10414182af0bc2 0x75412284fb067a 0x160c2648a17152e 0x6840bb800a855f) (w 0x248644f800a89f7 0x140427dc1a109f6 0xabe26480b7055e 0x5de00581771241))) (q (q (w 0x2dc26484fb09fd 0x5d420384e089f7 0x240c31e88250bc2 0x140402089090506) (w 0x91426481770342 0x2a203c4fb016e 0x101c1578863061a 0xabe05b84c909f6)) (q (w 0xc3626480b702ed 0xc34203c33b1949 0x21b2157c4c9055e 0x345c686430d87fe) (w 0x13ee12280bb050e 0x18f615785070e99 0xc040008013193d 0x1a2c343867d0d36)))))) (q (w 0x21f41e183bd08f6 0x1d0c3a2805b112a 0x99c31e86ed0e2e 0x143428584e7099a) (w 0xabc27b84fb062e 0x9ef 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,252556090025577527100190015492),(8,11953940563712092479558),(12,1044949476249747589),(13,8154397717272777048200),(14,98967322140813),(15,16979533911),(17,9224371956933029675142),(18,71335183677961894102401192),(20,1139537157682946135),(21,1139536063473451095),(23,614090803484090946724127121425),(31,70126220951332925597876375),(36,47831507476487),(39,454889953395154949),(46,21762140573662811898560516),(55,4645201700444790253693602452676741),(58,990907371641946120),(62,42208120932367486363338113207359668376),(63,981899631423725713),(69,70125372288514444963946661),(85,86321931534468),(87,4685936913317299150873),(103,51682885181459),(108,463922444504342535),(111,119860794826897),(112,8855473093254566387799),(114,1787980734951661572),(116,391843407506776071),(125,117657945956486),(126,117659959230615),(127,1121500773102297223),(135,77379554481079565893968025),(138,4685981958111478079561),(140,4501284810151336230941),(142,619035913110468662295442718866),(145,136904298659964),(146,3800421132488084480022),(147,1153060607929049303),(148,14942191480071398768646),(150,1035950524204638342),(153,6375858201),(154,15944596504584),(155,8560226109437932355718),(164,5756068777312087449624),(177,55617339782623201728381015),(180,3726683684792017559557),(182,88255274414892394825711620),(187,8560320698772861632646),(189,75264044833085625088704680),(196,40134926114841),(197,56628540219439),(198,255033179546521786635035754500),(200,16980353052),(201,77380587588826833874542796),(203,454903699236659205),(213,9371454952833972625481),(214,255045269985431156331758428169),(215,88859848194340627136561192),(230,4575067281746162974748),(238,490917101146767368),(243,12819341489),(244,563012083211083824),(246,851279296895164548),(247,4787215711312213236697871265726632),(249,1153061709319749852),(253,8412179216206829903913),(259,2292127711867563191954186176897030),(261,8523413693780588830886),(263,76775645059170552631640265),(264,8818367923833254756502),(269,508966136889843753),(272,4132331908230449299472),(275,1085469776657350801),(281,436900846270390297),(282,131953274978448),(283,139653010940118),(289,140202833797270),(291,5172631013196960839656943551561878),(292,140204444623079),(297,131406270963909),(305,8302034753246343700625),(306,1031427681043259561),(325,69219268278163375589236889),(329,1121523314298626201),(330,136904768299161),(333,123709756727446),(336,2555860939762476901350322098241609),(338,1085491219885859022),(339,76171218578922891765350472),(340,218254736023556),(341,34155881069802362142638084),(342,549710364953505967435875033096),(343,1044962122512392373),(344,124258908332187),(345,563017031214342189),(350,572025879736918045),(351,1819487788119474205),(354,8295815049779761416236850053759005),(355,2250764014361342476316),(357,139100905971886),(358,1035897739122647065),(359,569514685130579030131716055190),(360,77380661434361466324443317),(361,4058747614811174461495),(362,9187564039927511089359),(363,138551150149788),(364,1135012122142802076),(365,1153058409375260853),(370,64986552030355444596727918),(376,12819284141),(377,17047216310),(379,140204444491960),(381,572019281995948105),(383,10201341985),(390,1139534965237276850),(399,391858252457369607),(402,72543813890236556329541705),(404,140202699579596),(412,69521536631058227958800521),(429,70126220870269782511984775),(433,70126220757643503313100887),(434,224306412503116),(446,1121523316177797284),(449,1153060606586691772),(453,9335178524913900683425),(455,1153045213155139729),(457,56630687965263),(462,38387453479846891496267846),(464,968384434159108228),(465,572019280922140745),(469,7637744768020833730696),(475,9445872501804105113641),(477,53331616145440),(482,15053052124237509427229),(487,2271870063180428116447077161312281),(488,33853465129440271045066768),(489,9445746397716005118153),(493,123709689569425),(496,69826371108911),(499,72845344589573134576918664),(515,8560329705974398378119),(519,55529364168745),(520,9187550532427432140998),(537,124259512541331),(538,119688342051733960718024733),(548,70126147137333933349601433),(550,3320765255821773955076),(556,9445872500154973159629),(569,4686022487208381456452),(570,53331683303456),(573,6107619353),(586,508960089374457885),(587,628946386297930151885490462885),(589,55529028624425),(590,463901001746030617),(593,139644487065687),(599,9335178533710866424028),(606,122103463343139133918855172),(611,33854018585804027250196524),(615,12214304821),(618,55531578957860),(620,16980295801),(635,8523427204029581025461),(636,1121523314164293729),(648,1031438677367398553),(665,10133643272),(666,9663946777),(667,5030631864864080937448332884230327),(670,1044949476249731207),(671,1013431975908999325),(674,980486898678163469707078221865),(678,1080917243191697440),(679,9335097462318154719385),(684,77380660758732454326886425),(690,10804731912),(703,77380144848943670346965168),(706,15944596463624),(708,1286168),(709,3800421132487614603289),(713,139653010940109),(714,77380661434356521609183406),(718,1031448572972048548),(719,71939609694265668510605484),(720,69827176570927),(725,22541666271249),(729,1139547610426384585),(738,119860794851527),(748,819738705199775877),(761,68726725271643),(762,68726724976693),(777,127005875298344),(778,9408884439714182652111),(780,9408979020804318355639),(783,139104932995273),(785,2662693),(786,3557171245),(787,1080987069293772832),(795,136905372786913),(806,1148557008301646014),(816,1148550411634647175),(818,213856219611140),(819,69822679662617),(820,436891499951816733),(821,218254266122244),(822,436871705521209361),(823,222652312633348),(824,224851335888900),(825,1126024165750956215),(826,17531416839961858464342022),(828,3252517),(831,3252519),(832,123709152665796),(833,1143976434672001097),(834,216057927548972),(835,213861052039244),(836,217707194990636),(837,216060075294796),(838,222105241501740),(839,224854020571180),(840,314470621930798349222781698064),(841,68725651243067),(842,1148541615004565708),(844,7674566190327676338225),(846,3252549),(847,3318085),(850,1031448024357421262),(851,314474553079746102691931717695),(852,222657145061452),(853,217709342736460),(854,224307217989731),(855,59380406329385),(856,100615582834820),(857,127008492937417),(859,127008022913159),(860,486444289657053225),(861,140202833862860),(862,110514140233862),(863,426008),(867,2213848004917117108228),(869,2213848004917117394950),(870,1044961021591625864),(871,1085493419378811016),(872,8486403041664314974233),(874,562979093835259945),(884,12013838470),(911,77380661420770396583018518),(913,3800421132488487018521),(915,1139543212379906212),(916,4685981958111276752969),(917,51133398310982),(918,824242854582960260),(919,51132458672198),(926,8486470657789723353222),(943,1148557009375502524),(961,28715308972093318854197292),(962,4612194978516493926429),(965,1035942826683719814),(968,1153045213423935648),(973,463922444504809545),(974,463924093772251215),(975,69825498578969),(976,4612194980714175078429),(977,69827377741886),(978,69827377741879),(979,572013781216305193),(980,110511187443849),(981,53332152991769),(982,1148536116574019782),(983,463922444504735766),(984,69827377766455),(985,314454301432251563378183651334),(986,1071984270166614182),(987,572025879736934462),(988,1153061708313116883),(989,125358017413317),(990,1153060607593316540),(991,572008833883758614),(992,51682885394454),(993,10537189508),(994,391851654179504153),(995,34088551882774),(996,47832917008437),(997,10268450849),(998,69827377725500),(999,1013428127551529110),(1000,136901614051368),(1001,101715094208552),(1002,1148557009912430812),(1003,141304224751712),(1004,141303955292256),(1005,60480052568134),(1006,141304358969468),(1007,141303955308668),(1008,616566683636723465278641782950),(1009,1153054010859249824),(1010,33854018585810625662386222),(1011,1148557009912299708),(1012,136904701452472),(1013,121504423968819),(1014,140204713124072),(1015,141295700902008),(1016,128101158518824),(1017,8707894651363880632489),(1018,101715093667880),(1019,101708449775640),(1020,1040449725517078678),(1021,101712878960664),(1022,572017632124526614),(1023,76775645027646455489872070),(1024,123709152665801),(1025,4685981958111276490793),(1026,572019281593180185),(1027,77078208528447039115813047),(1028,3691421732),(1029,563012082606710829),(1030,3320765255823988736044),(1031,77077913376038260135559344),(1032,815204864639705113),(1033,1253428),(1034,1031448572636569773),(1035,55530236583941),(1036,68725651185693),(1037,14832746653),(1038,75264155684704446714396840),(1039,105015844151461),(1040,5838675976),(1041,563009333156831302),(1042,140200551833772),(1043,1148557009912398008),(1044,88521223381088),(1045,436899747497435216),(1046,9445872497398072647721),(1047,69825498669118),(1048,454896551404675113),(1049,572019281996005438),(1050,1135030266232430748),(1051,1013428127752904839),(1052,572025878662783005),(1053,115462546628742),(1054,4026982453),(1055,68723168157725),(1056,1482886),(1057,13825712262),(1058,1253510),(1059,70125114011524982825549849),(1060,14899929238),(1061,454896551270432809),(1062,68725987065885),(1063,1013430327111729287),(1064,68725651243059),(1065,105007051849766),(1066,572010484829143110),(1067,508960090515644448),(1068,9408924972110761935017),(1069,14899929220),(1070,9187523483888545759384),(1071,34088551882790),(1072,1153061709319880926),(1073,8560329705973458854023),(1074,67625804152854),(1075,76171182117838041390874820),(1076,9335097462319832735945),(1077,9408663730893022765206),(1079,11073396786),(1080,508960090381426720),(1081,140202900938930),(1082,9445818464106941382829),(1083,77078319244940828349309135),(1084,140204578291884),(1085,4169401049959085973529),(1086,360328107062009881),(1087,3800452665382795665433),(1088,30240126844950),(1089,4685909891719534927897),(1090,594266229667752448791673356313),(1091,47830903496712),(1092,436896997510029337),(1093,756658069551259673),(1094,391853302507372569),(1095,40134926139417),(1096,680083678659084313),(1097,1286196),(1098,328801260268757017),(1099,563017029805252677),(1100,76171182117838041390915780),(1101,436899746758729745),(1102,495452590436966473),(1103,1044961022799282309),(1104,1121499673590669476),(1105,1121500773102297238),(1106,1139537714687090857),(1107,391858252256043033),(1108,85768416796697),(1109,69825297104947),(1110,70126220757660545743331415),(1111,10133700633),(1112,1153061709319880894),(1113,623994323909329235073845215428),(1114,9408961004756541432034),(1115,139103053660364),(1116,16980353230),(1117,108312969494662),(1118,436889298781020182),(1119,136904768413877),(1120,3726571094801937383449),(1121,85768416731144),(1122,137454121574547),(1123,62870636653085369849487502),(1124,68725651243061),(1125,127004800630824),(1126,68723033915421),(1127,136901614051380),(1128,136904768167988),(1129,136904768413849),(1130,85770296074293),(1131,136904768397465),(1132,141304358969440),(1133,16980336836),(1134,77380144857964065217847501),(1135,343044507402265591544174252189366915236005),(1136,495452589698629654),(1137,508946894765039624),(1138,572024230469492830),(1139,8301940165559205372040),(1140,17047216301),(1141,1044962122512515238),(1142,628928550730809070446285496345),(1143,77077544414117043620905126),(1144,1040455223410835663),(1145,69825498677280),(1146,1040455223679312073),(1147,118210789040275),(1148,14430027926),(1149,118209782145156),(1150,563003285104599072),(1151,136904567234744),(1152,896317493198864519),(1153,1144046262788087982),(1154,38387490413869084560539692),(1155,563003284903239712),(1157,495452588557656105),(1158,828754151395762311),(1159,69827377684535),(1160,67627347927110),(1161,68723033800733),(1162,633901773896041289189075361833),(1163,69827377872990),(1164,508929300431577105),(1165,563017031214735420),(1166,69823804758733514997424190),(1167,576949881706115761722038304918),(1169,828750302635278469),(1170,136904701681848),(1171,508946894630887441),(1172,10469695513),(1173,70126220951342273326080198),(1174,1153060608667295932),(1175,131406069620886),(1176,69827377684542),(1177,1044962122310688903),(1178,572025879736934494),(1179,9335183030162929844424),(1180,1067447680156934276),(1181,1013430327111630998),(1182,69827377856604),(1183,8855446084306689687696),(1184,1085494519158849702),(1185,3800358072196287201305),(1186,328784215422476295),(1187,8523224525002509566087),(1188,9372026932528314458153),(1189,463918595878494230),(1190,1076461478293684399),(1191,1153054010859167904),(1192,824258249356419222),(1193,8560329696077853819015),(1194,1148541614467727510),(1195,105007051874326),(1196,55617339886213690410459230),(1197,572019282331623472),(1198,508966136420106257),(1199,72846082459336082153635976),(1200,56631627399206),(1201,463926292795432998),(1202,77077913371533560258347208),(1203,70126147164342885991891080),(1204,131944684003345),(1205,9445872504553489531099),(1206,69827377872958),(1207,1135007169977704471),(1208,1459221260285812740),(1209,1153061709319733421),(1210,5192923331761425220963174599852246),(1211,69824827285557),(1212,9408668240540568223894),(1213,10268852358),(1214,123709890969806),(1215,140754200338633),(1216,14647106647829904506884),(1217,572019281996005467),(1218,98966516727943),(1219,9445818456959444811983),(1220,1148550411231920335),(1221,633901773896658357116427010258),(1222,508929300297359377),(1223,4612194980714644938793),(1224,53332152655897),(1225,6493974569610130817105),(1226,563012082607030308),(1227,508960090381459488),(1228,31131979875570177766735876),(1229,508967238280945737),(1230,1787959290313760772),(1231,1837530776884428881),(1232,138003139313814),(1233,53332488708128),(1234,1040457422702567571),(1235,16949563708181030193928527322701692967),(1236,572010485097168925),(1237,1085494519158907076),(1238,1842020079102066713),(1239,1085493418036633764),(1240,12147900550),(1241,3691249689),(1242,463924642386993193),(1243,463926291654434857),(1244,69826371133495),(1245,7674777890300112208007),(1246,1148550411634647206),(1247,1148536116574019785),(1248,139102315454665),(1249,8892371100950639263949),(1250,6509764630),(1251,131407545245776),(1252,8523595835),(1253,34088551858201),(1254,572025879736918076),(1255,508963389318750249),(1256,69827176046639),(1257,981902929958609095),(1258,2804229396311381688324),(1259,1148557009375387855),(1260,22542136057861),(1261,10469777441),(1262,69825498677273),(1263,56631425687559),(1264,59380540940324),(1265,463924644199129120),(1266,69825498374169),(1267,59380540940356),(1268,77380661375804228358594766),(1269,22542136057873),(1270,279803768798001318451801727001),(1271,53331213230105),(1272,77077507502626044510847176),(1273,1787969185918369801),(1274,114905475416151),(1275,1071983720276877513),(1276,77078245372373042457231430),(1277,9445881505704490705103),(1278,127008023060630),(1279,1139537711398584407),(1280,122060220801231),(1281,314470623664994976676645617668),(1282,69826370846779),(1283,30239925518361),(1284,14647165198473687015494),(1285,508963389520404559),(1286,1035951624051941576),(1287,109408789782626),(1288,33853944789827131569438764),(1289,53332152868889),(1290,1044945627757215825),(1292,140204713058509),(1293,360328106927792153),(1294,1148548762098712766),(1295,968389382095954055),(1296,38388006895683750760710169),(1297,1040457422433755271),(1298,1040449725516660871),(1299,968375087236694163),(1300,463926291520200745),(1301,7933045790086737297440),(1302,125908712800453),(1303,8191322725117680476198),(1304,132505782591689),(1305,563003286043754525),(1306,1824027674583752780),(1307,14899970263),(1308,140204444623080),(1309,29319956358351318570876972),(1310,1004372544281518183),(1311,436900845800595473),(1312,999917328869679127),(1313,141303956250750),(1314,70126220951332925597876358),(1315,139104932995124),(1316,594281344819589377503037358216),(1317,1080995317645164735),(1318,7674750867053080666247),(1319,76775202269755489650253956),(1320,1040453574142902404),(1321,1286278),(1322,77078356174455570743861416),(1323,1044949476248707081),(1324,1144046262788169902),(1325,563005485335814217),(1326,1067478469435760772),(1327,121504558489625),(1328,92918531629193),(1329,8302034753246813462673),(1330,1148557009375445212),(1331,140202431144134),(1332,68725651431484),(1333,1076486768202145926),(1334,27203708975718360653381641),(1335,15101305038),(1336,53332488675360),(1337,1144052860663316671),(1338,563003286043729945),(1339,139104932864184),(1340,1144046262788145343),(1341,1040449724913066167),(1342,999917328870596761),(1343,69827377766429),(1344,139104932995256),(1345,7932928714642126086279),(1346,905307647540011140),(1347,8892371099301371805897),(1348,8486470663288422318214),(1349,1035946125218201747),(1350,508963389319012425),(1351,7932928701997742358663),(1352,53332488675408),(1354,455617247499303311754627047497),(1356,572025879736918108),(1357,1148554810352263352),(1358,9187550532977523703905),(1359,53332153073696),(1361,1121526065091354820),(1362,9187519006128649724039),(1363,1121527164602982497),(1366,232759931426677612220204130308),(1367,8560329699926614810820),(1369,14765711556),(1370,125908847050953),(1371,508946894765105169),(1372,118210789040263),(1373,1126026915805282482),(1374,14765670533),(1375,436899746758762521),(1376,53328260309014),(1377,9445818456959444811977),(1378,70126184003803232857030790),(1380,9408884439714182586569),(1381,9445881521099398504670),(1382,9445881514501254799550),(1383,9445881516150522241214),(1384,70126147096801536703266948),(1385,8560329699926145007752),(1386,118211594543254),(1387,140204444623049),(1388,69822679785497),(1389,140754200355017),(1390,140202162643094),(1391,9187518998432538239112),(1393,136905372737720),(1394,140754200436967),(1395,140754200355045),(1396,140204444549345),(1397,14899929286),(1398,122060220809351),(1399,1080994217999245484),(1401,136905372795105),(1402,118211594215559),(1404,9335137999112780685444),(1405,572025879736934487),(1406,77380661420845722727334094),(1407,139102650998985),(1408,8892375592454497796232),(1409,9445881516150320914622),(1410,8560329692229227577479),(1411,138003609215111),(1412,9445746397715199426717),(1413,1040457421158686884),(1414,9408852908469007302810),(1415,810733705035440260),(1416,123709488226502),(1417,9445872502354197823694),(1418,140754468610253),(1419,1153045213625295008),(1421,136904701313193),(1422,140754199945369),(1423,121502545084448),(1424,75264155698215245596508328),(1425,1085493418707771593),(1426,64987400661665223802036359),(1427,69521425950599287018160262),(1428,125908847091913),(1429,824256599484973119),(1431,122060220588185),(1432,828762947891413139),(1433,391843406298685448),(1435,91816133935174),(1437,1148557009375502556),(1438,13503584177088541343783),(1439,140204713124024),(1440,1139547611097530552),(1441,136905372786872),(1442,9445872513349582594236),(1444,70126220505421030774726681),(1446,9482635382813418438847),(1447,30829748465705265861550086),(1448,936859236700397701),(1449,6826115028381251993623),(1450,423386197419933718),(1451,1121528813735829657),(1452,1144046262788145329),(1453,72241878047169870420320452),(1457,4612235519709502054470),(1458,123709689569481),(1460,423386197889835030),(1461,1946361878),(1462,53332622778385),(1463,999917328065290393),(1464,8449626711987856973988),(1465,124809670926537),(1468,490936345016475718),(1469,1148554810352271544),(1470,1130525566690705558),(1471,1004372544080191591),(1472,572025879535558743),(1473,563003285104230429),(1476,423386197419933721),(1477,1148554810352263394),(1478,136904567087273),(1479,1139547610023387289),(1480,1153045214430617760),(1481,37480131907819716311875612),(1482,9445818456959444263057),(1483,139104932921569),(1485,463893304023654407),(1486,463901001544704022),(1488,55528894382121),(1489,3800452665381587591190),(1491,140754199961781),(1493,463918595274121235),(1494,495452590638293065),(1496,1148557008368713906),(1498,8560113501852780404871),(1500,463918595744276548),(1501,436899746758762513),(1503,4612194980717128024093),(1504,9482775003198496850098),(1505,8523538487),(1506,725132872629583952),(1507,85771571437601),(1508,1148557009912447198),(1509,62127776063527),(1510,436896996301971481),(1511,9372081033455855206584),(1514,69826371051545),(1515,3800452665382795706421),(1516,53332622811168),(1517,139104932995304),(1519,240187571441019956135555612716),(1521,2190750330704319398414422263578668),(1524,1144037465621504206),(1525,463924642588180487),(1526,71939646596753318401589398),(1527,1071983720276615337),(1528,8892402627796626940069),(1529,122060220588179),(1531,90716957892709),(1532,3542193746400837730332),(1533,572024230469533775),(1534,572004986935435337),(1535,103915929854108),(1537,17115798362061032546993464388738154519),(1538,9408965508355497320620),(1539,391847256133115929),(1540,69824827506713),(1541,454892702644117512),(1542,963883583378350217),(1543,140754199715894),(1544,391853303446970393),(1546,7932928714643804045465),(1547,463904850171043881),(1548,828750302635253896),(1549,463901001410486280),(1550,13745371881480),(1551,328789163828871185),(1552,1035949974515990728),(1553,37783101318059662709833774),(1554,463901001746030614),(1556,572013781216206870),(1557,216195324652494865),(1558,508960090515644441),(1560,3210048751038498021398),(1561,3726571094802407170065),(1562,549493036447842323),(1563,51682885427219),(1564,7932928714642595979400),(1565,139103322169540),(1566,14765711493),(1567,139103322169477),(1569,55531914371117),(1570,31131795439656287464644612),(1571,328789163828871193),(1572,38085258954455229361668140),(1573,1035941177416278183),(1574,140754199961753),(1576,4612194981816908029993),(1577,69827377856572),(1578,38387564200843729929953305),(1579,3800421136337113260057),(1582,8412706204991989809284),(1584,119989614280447733327347718),(1586,1035941177416278159),(1587,360328107061878801),(1588,860235361274994713),(1589,98967590600869),(1590,563003286044237904),(1591,68723436593188),(1592,572024229798355023),(1593,572013783632502857),(1594,436891499951816712),(1597,15053106176229332729888),(1598,309517654139239919536151314476),(1599,240188478467435059386320781341),(1600,27203708975711765798461486),(1602,3763527634444456624153),(1604,563017031214809165),(1605,631425591586668723356292612318),(1606,67627347927078),(1607,572019281996005414),(1608,56631426015279),(1610,91813382119477),(1611,2832521351001025697565294186248716243516326020),(1613,123616465476733266517180420),(1614,572025878461669447),(1619,1747451636101980164),(1620,69825297096763),(1621,3763586205431351590988),(1622,77380587593335930254500013),(1623,9408663734191759081622),(1624,9335137994714801275044),(1628,29140078370845),(1631,1085497268072390852),(1633,27203708975712865108738092),(1635,1153061707239112815),(1637,1026935627428962436),(1638,140754198904856),(1639,5838708761),(1640,123705863905308),(1642,633902378027517761154866208951),(1646,508963388110798895),(1650,572024230469156911),(1652,490925348289396781),(1653,141303419248764),(1655,162184005533772),(1657,76775645027646455489609894),(1658,77380661434362018496241847),(1659,77077839584549018143350918),(1660,47832447057945),(1661,9445818456959310102673),(1664,623994323909329235073576566948),(1665,140754200436937),(1666,364833905914200072),(1667,69826370846771),(1668,633901773084934054531068010677),(1669,1085494517682479270),(1670,7342632904285098229892),(1671,91812912316438),(1672,136904567095465),(1673,3800421132487614603286),(1678,102266461036689),(1679,4575076290594685100060),(1682,9187527987482803634230),(1684,53329065615377),(1687,1085494518957596873),(1688,77077581330114942369890473),(1689,8560329707621518287023),(1690,22541934731281),(1692,1130507972356915350),(1693,71335072983970160288563368),(1694,1253404),(1696,1139543212782469326),(1697,810742502202318983),(1699,76473819441645366543835308),(1700,77380661420846272550281435),(1703,860291444757594268),(1704,9408884439714383716527),(1706,508967235126427693),(1707,29140413915141),(1708,1148554809681158351),(1710,139104932995303),(1711,76473745614119079718666312),(1713,15033098265),(1715,3579091728801565245449),(1716,3557064723),(1718,10804731926),(1721,109953914503193),(1722,53332153073689),(1723,1080973868241969177),(1724,127558718603397),(1727,6510272537),(1729,127008962584740),(1730,77380587588826834210005192),(1731,727939572700690847966047551493),(1732,1139536614974398628),(1733,136904701305001),(1734,1044962122512277637),(1735,9408681751339047633046),(1736,4027015221),(1737,571983915489803958286568579094),(1744,51683154124822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742961,get4 s2742961 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742961 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13de27b833b1081 0x18ec53c44fb91ee 0x109c28282830766 0x2a31dc0f70342) (w 0x178431d80c509f6 0x141c12284c907f2 0x84227dc4f7055e 0x9140ea859f033e)) (q (w 0x2f543a9419f89ee 0x165a108c6ed0e8a 0x18722cfc60506d6 0x5d45b8463b88ba) (w 0x9ec12f811c82eb 0x74c2cb8603104a 0x40a08ec1a1048a 0xe3404e86ed0a6a))) (q (q (w 0x253413084e30702 0x2d6406480350076 0x474477819f03aa 0x30c00581a10a0a) (w 0x141c12280c5017e 0xd9c05b84f7055e 0x1324187817506d2 0x14142b58210823b)) (q (w 0x68427d84f70992 0x1634439836c82eb 0x13dc0d0850502ea 0x4762648245023a) (w 0x47414380ef128d 0x3be05b89b1048a 0x4766c481ed0c75 0x1d1a0bac8d50ea1)))) (q (q (q (w 0x28b426e419f978e 0x363c0ea41d38ac2 0x2c2c6a8816f03db 0x91c48042118a1a) (w 0x1040d0828f0a12 0x21ac0b78bb4848f 0x74c1b642af8a1a 0x35440f684c903a7)) (q (w 0x7b600580410342 0x26c1c683871a75 0x198a1c6c4b30962 0x84c11a838d1b12) (w 0x191c320824b03aa 0x5e44128d390506 0xe41b680ef0992 0x1041578247007a))) (q (q (w 0x7b427a800b0342 0x3bc264811c8427 0xdb41098561055e 0x2c02081a11a72) (w 0x12b418781ee823b 0x190408e86630962 0x3bc2648d390c8e 0x6840208247055e)) (q (w 0x84c2b081ed09ea 0x26208ec00b06da 0x25a460f41ed8226 0x7b438b87430db2) (w 0x138c40a8159003a 0xe407784c91a1a 0x10419a82af007a 0x55a0f6c5610016))))) (q (q (q (q (w 0x2e4229837f013a 0x205408b801d0816 0x7b42ef827309c6 0x84c2b0811d061e) (w 0xdb407784c9055e 0x2c01e80410072 0x102c22f8984803b 0x1584551411d8bbe)) (q (w 0xa0c6868825053e 0x6840778a2d023a 0x74005804106da 0x745168210803b) (w 0x7600581a10082 0xfec20584511309 0x7b63288ba6823b 0x5e2108c24b103d))) (q (q (w 0xf7c1b0406f80de 0x196c57342138606 0x91e2e8831e846b 0x1d1c3a688590e2d) (w 0x258459e87da84e7 0x12a421c8bde853f 0x27e2157cbd9094a 0x2de218fc5ef0b8e)) (q (w 0xe36397893d06ea 0x12963d18203122d 0xa2254c50d1b19 0x195c5a2402989ce) (w 0x13d61ff884e8963 0x25aa27bc49313f5 0x192416844fb889e 0x17be19b892a85a3)))) (q (q (q (w 0x1f8231ec3a71401 0xdcc5c9467d8992 0x1a6e02b8c1c86e7 0xba0d6c05b0359) (w 0x824047402f8352 0x26aa04dc0a30136 0x18046a44209860a 0x81427f47e18ca6)) (q (w 0x174a102c5d510f2 0x111c49e45d39956 0xd942f88c23058a 0x33ea162c6870d6a) (w 0x29641ab44478cb6 0x145454e832d0b22 0x207e2468aec8d6b 0x2bca427c6591259))) (q (q (w 0xa4458d48598a36 0x107c1ee833e90d7 0x175c1b384b7160e 0xe661cc8c9c867f) (w 0xe561cb8395122d 0x2a7a1cbc0f70505 0x1c4a436c3cd0286 0x80c27940298052)) (q (w 0x25c41a5487383fe 0x2c7439248ef869a 0x24860dc835e9213 0x2ad2495c2f91451) (w 0x29124a3c3fb0896 0x11bc5d1494d867a 0xc2446f496181b6 0x343246fc4c91b06)))))) (q (q (q (q (q (w 0x25a612280bb0162 0x1efa4b5c24504fd 0x10044aa47bf85d2 0xba44e5495581da) (w 0xd944cf88fc92e3 0x23f663d846d08ce 0x267e2a48c4318a5 0xd324d5c46f0949)) (q (w 0x1b1434589f31a0a 0x2b0a4fcc57d0d86 0x145455749fb8ca6 0x89e11682269403) (w 0x28e2116c00701f1 0x173c4da4a178a36 0x7c41c0806e948b 0xdf455188671166))) (q (q (w 0x22ce5a18bce80df 0x2afa52cc56b1701 0x19ca549c3c70886 0x182a339c1d510f2) (w 0x2a5e21f84a106ea 0x86a550c0d50831 0x142c46f4aa98a86 0xefc23684a091bf)) (q (w 0x7d60fa893888db 0x27a249cc45714c5 0xec463249e986d6 0xdde1bb889694c7) (w 0x20de27a883706d9 0x3a244bc6010c85 0x196422c40e9848e 0xa0c6a38a78848f)))) (q (q (q (w 0x93407a88c51762 0x136451183f90016 0x2fbc28684c9114a 0x3d414144598952) (w 0x2296511800b049a 0xb7445284830e89 0x15ac2f886290c56 0xebc22c87510952)) (q (w 0x34c4657445997de 0x132401c804112ce 0x28b458548a58a1a 0x2314339860102de) (w 0x3544452800b07fa 0x2fbc1d7850d0992 0x270c1b644a98952 0x362c22c874e914b))) (q (q (w 0x2a22cc4a90ea6 0x14ec35c44a9944a 0x270e0788a2492cf 0x27a2441c4eb1105) (w 0x1ecc4044a238922 0x309417080cd01ae 0x1a4a066c18710be 0x34c4e246938576)) (q (w 0x9bc0ff818c94f3 0xd5a0c6c23b0f8e 0x110c42841ff865e 0x30d2428c8cd0586) (w 0xdc1ac4aab847e 0xe242b44aaf8086 0x15a61618c528713 0x2c42400c3f91001))))) (q (q (q (q (w 0xd41404ab18656 0xa6c4e94037806e 0x2b0a55fc0f511ee 0x78412e4ac3890e) (w 0x2b861608c53158f 0x1d92578c0150015 0x34041be4af7803e 0x2c2e0bc85090992)) (q (w 0x2c4628484c91af1 0x2c6626488c50016 0x2aea58dc5670049 0x101c45d824d0802) (w 0x22ea200c5090992 0x2e043a28407134a 0x2b9c2d684dd09be 0x15ac6ae88a50ea2))) (q (q (w 0x2a745c587530b06 0x16b639885090992 0x197a13cc2790845 0x218c56d8b190c62) (w 0x222a431c5090992 0x27fc4318743171a 0x132454e80ef0202 0x74a431c49f0a12)) (q (w 0x1bb20e9c8790c02 0x1424431888b91a6 0x14e44cd874290c7 0x163c2c88025041e) (w 0x1d342b584c9039e 0x165c0e98b188b23 0xfe45c685ef0b22 0x3bc4318745080e)))) (q (q (q (w 0x14242648a9d0e62 0x195c09341d38b5a 0xdf40f88c6a8b23 0x23ea2d6c0ef1546) (w 0x197a189c5ad0626 0x9d4516830d0536 0xc4c2d68ae7124a 0x13f419b88b509fe)) (q (w 0x240a13ac4c90a12 0x10040e789a10c62 0x142426484df004a 0x240a186cae701de) (w 0x2ba458d87ff039e 0xc341c287470cae 0xc4c13a8ae7125e 0x3bc28484c90b5a))) (q (q (w 0x2c6213ac73103a6 0x744481859f154a 0x195c58d830d839e 0x2b9c07785090992) (w 0x1d944ff865e8627 0xc4e1c283128803 0x195c189830d0049 0x234c57384c90802)) (q (w 0x2b9c46c80ef0a12 0x27fc32b8764804b 0x7443028b18861b 0xcf41b3836b1636) (w 0xc2428480ef0992 0x13f445a81a10b5a 0xc342d6802509fe 0x142426488d315ce))))))) (q (q (q (q (q (q (w 0x122444b402581de 0x74c13a8024861b 0x18dc3a340258e62 0x2e340e9802504eb) (w 0x362c39840258e62 0xc4e35e835c83a7 0xfa19ec3e50981 0x122c47884250bb6)) (q (w 0xb0c69e403f866e 0x1bb22cfc98f0803 0x14ec35745ad851e 0x94302c7490bdf) (w 0x224c318c1d30e2e 0x23a416c817a8d7b 0x2dc0f689b101fe 0x1af40e980250c0e))) (q (q (w 0x263c3a4417b8e62 0x5ec318872483db 0x2e3c403807c82f7 0x195c5d38b970b66) (w 0x1c64416876685b3 0xac5d3872505b2 0x1d442d9865708aa 0x74c398802502f6)) (q (w 0x23ec254417b8e9a 0x118405a8abd05b3 0xb64126891e8953 0x17bc3a8463191f6) (w 0x1d343a4874513fe 0x1cc41448725051e 0x1af60e98717004a 0x95c3ffc5cb0c19)))) (q (q (q (w 0x218e0e98716900f 0x1cc244bc9ad11f9 0x164c1f848a58b5a 0x107c005806b074e) (w 0x287c5698a0111ee 0x22ee2ed85150662 0x35ca254c3f90951 0x22ec35a48d993fa)) (q (w 0x223c1b6874314f6 0x23ec55e844f08ba 0x5ec0e9871711b2 0x1af425488a907f2) (w 0x1c5a35ac8a50e62 0x192456d88a91ae6 0x1cc40e984a90d6a 0x2652254c8a50d7a))) (q (q (w 0x1ad63a4875102c2 0xb6405a88a911b1 0x1ad421b8abd11f6 0x2294254871707f2) (w 0x1d3414487250d7a 0x12a601281d30e62 0x2d3235ac8911455 0x13e455e8281085a)) (q (w 0x21242118ad50c62 0x1cc41fc85e90bd6 0x1bb2318c4a902f6 0x18c6398863101e6) (w 0x1ad235ec8110e49 0x1d0c1e3814107f2 0x12a43f486310e9a 0xc45a7463190c6))))) (q (q (q (q (w 0xd3446081b503f2 0x6d60b083c700b6 0x18c43b388890eb1 0xb040da46b5804a) (w 0x1d34273898f0576 0x9444ff8750836b 0x1ad40da87450202 0x1d120dac7430c62)) (q (w 0x2efc69e46b58056 0x1ad437687510802 0x1d3401281d30c62 0x1fa40128749036a) (w 0x6d60e987170952 0x10063f4802b1165 0x100440880bf0de1 0x1c0a200c7250e2e))) (q (q (w 0x2fc37687431526 0x29543a887e90186 0x18c40da87250802 0x1cc40e980250952) (w 0x1d1a012c74d02f6 0x1902012c02502f6 0x2fe5c585810baa 0x140a0bdc2750049)) (q (w 0x19c0ce835f0b62 0x5ec27c8278836b 0x251400141d38e62 0x9e6572802484eb) (w 0x140a200c81b1579 0x1d12254c583066e 0x20ec0d086b7115a 0x16c39888c30a1e)))) (q (q (q (w 0x1d1227cc17b004a 0x176c1fc8a9d14b2 0x5ec32a87510a1e 0x12a22c1c02504f2) (w 0x13e4444874503a6 0x5ec012850f0b06 0x12a45a180248953 0x1c5c1468b428953)) (q (w 0x12a639880250952 0x16c400583071401 0x2a742038d2f06da 0x5ec28785db07fe) (w 0xcc447b802504f2 0x74c28143078e62 0x2c00c85b10bd6 0xcc447b8307143e))) (q (q (w 0x9413c87310a1e 0x74e1cd84c68033 0x1c0c06083630f85 0x643a2846f14ea) (w 0x5ec28784a90e86 0x9e432a87510e62 0x16b45a14019804a 0x6601287310032)) (q (w 0x640128a4304f1 0x962338da08033 0x35d20bdcd0f0a05 0xcd4033835f0772) (w 0x22a467c427994a6 0xc1c13c8d76860f 0x1d4c12480190a2e 0x140c129835e84f3)))))) (q (q (q (q (q (w 0xcd4033819d06ba 0xa54376425394a6 0xacc63e42958a2e 0x10fc5c085750ae6) (w 0x17c41e384a10872 0x2a1b1c53b08de 0x342414b439b81e2 0x16cc22a8a7715ce)) (q (w 0xffe00c82670cae 0x101e00c82e90ea5 0x16458e8c0b0e49 0xf943a186d9043e) (w 0x1c5c3a4865107ba 0x1944573836d162e 0x2b321eec2490e9a 0x30cc46744a18b1a))) (q (q (w 0x1d2456d85e90e86 0x1d3410f865115ce 0xf740a986d90492 0x1944250830d0e2e) (w 0xa54203874705ba 0x310c5f1430d8dda 0x11546c284c087bb 0x16cc254c113080f)) (q (w 0x13e65738d5d14ee 0x1c5a1cdc39b14a1 0x160e37682950b3e 0x1d1c2c186370e99) (w 0x73c64a867c8b07 0x1d2411a8b111616 0x181c18680190b06 0x204c3a3829504a2)))) (q (q (q (w 0x1f6427c42358dda 0x1bb43a382350ea2 0x119409e84a6846b 0xdb4186c33715d6) (w 0x8d421b844f08ba 0x2cc4e1800a866f 0x6227cc3f9157a 0x1fa446785838936)) (q (w 0x1d2427c87450056 0x167e3a882950e2e 0x1d24149849b0e49 0xa4e00c82950e2e) (w 0xac1b6830d0e89 0x10dc14a844f08ba 0x8d41498743078e 0x1d442cf81910e9a))) (q (q (w 0x645e187448057 0xf1c19b84f88323 0x1c0c0c88b210e86 0xac57387ef0172) (w 0x6413385e30ea2 0xae3a68235052a 0x64600c82350f62 0x132428a88d700dd)) (q (w 0x1c943028d590612 0xa5438b851511ae 0x1d4c3a6802b0c0e 0x35643dd406f8322) (w 0x1eea149c75306ce 0x744127430d899a 0x253446b8b0b0012 0x13242848b111576))))) (q (q (q (q (w 0x18041fd830d0e92 0x181c00c826706da 0x64403782930ea6 0x204a0e8c2950056) (w 0x744187874912ce 0x1d3401582950e2e 0x15846a141d185f2 0xdf4433894d11ae)) (q (w 0x13242848d591546 0x1c5a127c01904ce 0x1d24409853b0d5e 0xa5403781d1049e) (w 0x1d4c3a6802b0c0e 0x160c38b402b8322 0x2494409806f8e92 0x3b452841d1852a))) (q (q (w 0x18d4588824f8736 0x233c0378aa715ce 0x1d4c11a829503a2 0x8d2015c02b0322) (w 0x1d4c6ae87510f62 0x1bb400c802b0492 0x1be49989528057 0x2b520c8c64903e5)) (q (w 0x2dcc1b641d181f2 0x99c40e88f5007e 0x1d1201fc5150032 0x21ac01f8235921e) (w 0x16cc3a88ae90ea6 0xfe00c87250a2a 0x1d34149ca990e91 0xcd4499835c852b)))) (q (q (q (w 0x1c0c5e68810861b 0xac00c87170186 0xfc061c74710d6 0x1e9400c403f8e4a) (w 0x1d4c08083ff0ea2 0x8d2187c02b08ca 0x1d4400c830f10b6 0x21ac015810107fe)) (q (w 0x1c9400287530186 0x8d639280b71362 0x216a187cc110e85 0xc3c3a28337891a) (w 0xac00c8717018a 0xfc11a80c310d6 0xa543a9403f8e4a 0x8d60a8833c8187))) (q (q (w 0x1d1214ac46718d9 0x2b6400c430f9692 0x1d4a19ec02b007e 0x145c14b436795b2) (w 0x6413385e50bd2 0xfc128802b0202 0xdf4324836686fb 0xdf6015803f0032)) (q (w 0x1d1a1cdc8db06d9 0x1d4c0158019061e 0xc1c3a2430f8492 0x1454198830e860f) (w 0x6e42d8835e87ff 0xa5c1ff84110a02 0xac080801904ce 0x17ac56d803f04a2)))))))) (q (q (q (q (q (q (q (w 0x9e43a243ff8a2a 0x1dbc46687068823 0x13e6466870888cf 0x160e23382790ea2) (w 0x197c45a80ad1781 0x14541ff840306fa 0x1d1a1ffc36d15b6 0x197c233862104f2)) (q (w 0x6401f823b0b62 0x1d1a201c37d0056 0xd840608403153a 0xcd400580710616) (w 0xa5c1ff8adb0662 0xfc128801904ce 0xac08085150bd6 0x6740dc83128807))) (q (q (w 0xffc14b84030a02 0xac080801904ce 0x14542f5803f04a2 0x34bc564865e8627) (w 0x14541be8adb0626 0x8ec1d9817a8627 0x32428a8019007e 0x5ee198841f0ff2)) (q (w 0x5ec1b68a6706cd 0xac00c803f0662 0x11442c1417b8bb6 0xac00c803f0476) (w 0x21bc0e143ff86fa 0xd7c0228a490126 0x92414b819d00ce 0x17ac00c823b04ce)))) (q (q (q (w 0xac08083350a2a 0x197a049c03f04a2 0x24c19a8297036a 0x17ac1be801904ce) (w 0xac0808adb0a2a 0x13e2049c03f04a2 0x24a0dac46704f2 0x64080826701fa)) (q (w 0x24e189817b0056 0x6401f823b0369 0x2c05a837d0056 0x99c14b83ff157a) (w 0x94401581010032 0xc3c32f41b5807e 0x17ac0da862106fa 0x176c28a836d0126))) (q (q (w 0x24e189817b15b6 0x18843a384110055 0x40413382970cbe 0xac00c803f04a2) (w 0x2b6c28a85eb06fa 0x5ee2cd831302f6 0xcb468583d51241 0x6413382970e9a)) (q (w 0xfc128802b0202 0x5ec04985150bd6 0x2802049c37d0ea2 0x5ee1818ab306fe) (w 0x6d610581b915bd 0x1c400580b5060d 0xc0c186802b0032 0x145404987e9036a))))) (q (q (q (q (w 0x197c31084108373 0xc0c0dc836107be 0x14541be802b036a 0x6d656d87e90126) (w 0x5ec205845f060d 0x24c01580190606 0x21743a381b50bb6 0xfc128810104ce)) (q (w 0x24e28a802b0032 0x251c2818c970b2d 0xcd40ce806706d6 0x5ee0608a5304a6) (w 0x8ec0bd88cd0e05 0x99c3f482970c6e 0x40401f82510032 0x1d4428a8ae90056))) (q (q (w 0x28da049c37d0126 0x5ee1fc88f114de 0x8ec1be88cd0ea1 0x10020dac03f0032) (w 0x99c003800503a2 0xfe401581010032 0x74606489c48373 0xac05a800b144a)) (q (w 0x6d438181b907f2 0x6e606988bc836b 0x640bd848d06cd 0x6d43a3803f0056) (w 0xac67c817b8e8a 0x24c3a141b58032 0x94e22b87028417 0x6d2183c687194d)))) (q (q (q (w 0x1d4a0dac02b0282 0x643a38bc315d2 0x6d43a4850902f6 0xac1b18278836b) (w 0x1d4a186c17b007e 0xc343a38ae912ee 0x404133885c861b 0xfc00c802b04a2)) (q (w 0xfc0bd8019061a 0x2e4434a430d836a 0x1c5a11ac2350976 0x2e84186830f8a2e) (w 0xfc00c823b036a 0x6d61be87510416 0x82e1608ce90c19 0x1e02186c33d0ea5))) (q (q (w 0x143c284830f1742 0x6d400c803f0476 0x9e40dc871c861f 0xac00c830d0c42) (w 0x2a6a189c1b502f6 0x99c13c8313052e 0x6401f82510202 0xac0bd830d0c42)) (q (w 0x193c63480be84f3 0x5ec1868019007e 0x2ba43bb40198056 0x6d418782790032) (w 0x9243ae4019861a 0x24c0da830d0032 0xae14887248033 0xfe366894716c9)))))) (q (q (q (q (q (w 0x26ba049cad90e61 0x22e1ef83050116 0x8a05fc30b1589 0x1762011c5fd089e) (w 0xda40c94007800e 0x6424489e882f7 0x5ee227817a8327 0x2aca0dac56d1371)) (q (w 0x9e645c8249945a 0x124c3d683af10c1 0xc3615481028523 0x1a6a187c0510209) (w 0xcac592431381a6 0xcb61548b6a8657 0x2c7219ac3090891 0x122c16a433d8ca2))) (q (q (w 0x91e1f1824686bf 0x1c921b1c4371191 0x12444f843699146 0x1744105436b86d6) (w 0xffe2ab884e86fb 0x10062ba89d10b4d 0x256a057c31d015d 0xf1c55441e183c2)) (q (w 0xd3a162c80d058a 0x105a1a7c3770786 0x21cc10385d3014e 0x7a41a283470cd6) (w 0x339420085451912 0xe8c2f8857513a2 0x2aaa053c053009a 0xb1c34786b90d5a)))) (q (q (q (w 0xf0c222856d0436 0xb1433583771912 0x308c629893d0a8a 0x1341d185f1014e) (w 0x394344404d80a6 0x104c25283451552 0x14c02683f508f2 0x70c13081c6809b)) (q (w 0x7a61448724814f 0x1c92063c251018d 0x2dc39240b18162 0x2ee05d8724816f) (w 0x1c92103c25f0e49 0xa1439240c5818a 0x97e14387248437 0x1c92122c2450e49))) (q (q (w 0x94414b417182e2 0xa16128829884c3 0x5f20bcc25102f1 0x94416b417d84a2) (w 0xa264508724850f 0x1c9214bc2db0e49 0x210439242998596 0x3fe07f8724858b)) (q (w 0x1c92163c25115a1 0x9445ff42cb92a2 0x996132872485af 0x353a16dc25113fd) (w 0xb44392434784a2 0xe8e5d3872485a3 0x1f2201c251161d 0x3bc392407d84a2))))) (q (q (q (q (w 0x5de0bb872481df 0x4720f7c25103dd 0x9444c2411d84a2 0x104e4b587248823) (w 0x1c9220bc25111bd 0x22fc392444992d2 0x946128833488cf 0x1c9219ac33d0e49)) (q (w 0xe641a640a7814e 0x56c12e433d872a 0x13e602b858488f3 0x17cc15189d11901) (w 0x25b46298bfb0b4a 0x140e2f88c89122e 0x142623e84850d4d 0xd5c1b080390589))) (q (q (w 0x14562378c8e8a1f 0x2bc228bc3f9137d 0x2ad401f83fd0822 0x160e4008abe807f) (w 0xfe450f8c3d0015 0x293447c45838b06 0xa6c4e984228b2f 0xdb207cc83701f2)) (q (w 0x167e19987cf1276 0x20042c183f901f1 0x1f3c14d836c81f3 0x3e607c88010152) (w 0x2cc00580f10b3d 0x3e607c8801017a 0x114c2258ab106d9 0x291413540f981f2)))) (q (q (q (w 0x1804248863e84d7 0x30fc57c8c3a8b07 0x28b22cfc0f9109e 0xfe461d8ad50536) (w 0x16ce07c87468b63 0x23ec5b580c10e05 0x1f0a2e9c8490192 0x1d4441f8703045a)) (q (w 0x1cc43e382dd0c9a 0x3241fc8aed0ba6 0x1d4a116c1011092 0x176611685d38126) (w 0x24e425d83ef0cb9 0x2dac381845702a2 0x2c61f869b0db2 0x1d0c11685d917e6))) (q (q (w 0x3241fc8aed01f2 0x1d2116c0191092 0x3e43a1871700b6 0x23c4243836d08a6) (w 0xfe40648423062e 0x121c340836c80eb 0x1d422ecc3f911e2 0x5443d18347125a)) (q (w 0x26c16e88e90966 0x15c12686d90506 0xe1c1a5800b008e 0xbe41888a5d1996) (w 0x1d40cd84590bb2 0x108c5128731062e 0x3e43a180c901a6 0x23c4243836d08ca))))))) (q (q (q (q (q (q (w 0x1d6246875307f2 0x21c04d80b514c1 0x1cc438186b702a2 0x1b641f28ad916d6) (w 0x1d4c07c87430d36 0x23c4243836d091a 0x412043c07507f2 0x21c38b809b80b6)) (q (w 0x1d607c874300ea 0x289438180c916d5 0xfe403a82c51126 0x2bb411682c480eb) (w 0x27da03ac3f900ea 0x61c1354087841e 0xb74663890a8337 0x38c137419b8336))) (q (q (w 0x56c0ee40e3830a 0x154c28e84dc830b 0xdec2a541dd860a 0x14940b884e4845b) (w 0x1474518836084d7 0x22c40f385bc860b 0xdee32789088623 0xe1e05c883f0e0d)) (q (w 0x31bc2fa81610459 0xcbc422422d8392 0xc2405987a906b2 0x95c3ff873e87cb) (w 0xb0c39f4459907a 0x39c440454b8e02 0x1c3437f8553830e 0x22021c3c3870586)))) (q (q (q (w 0x1c843c6818712de 0x11642a583870ede 0x1d421c3c11304fe 0xb743a987451262) (w 0x45c1428283195e 0x15741fc85df070e 0x7bc05c85390ac2 0x2abc0208813080a)) (q (w 0x142c1f2836d0682 0x14441b083590a42 0xfe41fd85db0612 0x118a0f7c0b30f52) (w 0x11c4253428586fe 0x1c442218387827a 0x94429087970ef2 0xa141fc87450772))) (q (q (w 0xf961fd81ef16ca 0x5bc51883810acd 0x176c184859d0fe6 0xf92202c1ef07f6) (w 0x1dea1f2c4050172 0x1dbc3c986e310da 0x20340ac8c6e880b 0x15042b8846b09c6)) (q (w 0x169c25385390a86 0x1da410f81430b52 0x50e3a6886d0e32 0x50e0a18a910db5) (w 0x169c2b68c8b0ea5 0x1dd43bb86dd043e 0x105c20281430e36 0xea41eb83a5074e))))) (q (q (q (q (w 0xdfc1b6839107aa 0x176c2eb8309086e 0x7bc5b283b907f2 0x50e1f285e307f6) (w 0x95c36585cf139d 0x1ddc38482c31972 0x1b1a1c8c71b0eea 0x56c0af85cf139e)) (q (w 0x33721f2c25d04ae 0x20ac6114217842e 0xdbc03f44058c12 0xa5410f880d0da6) (w 0x1e7410b84050b52 0xb0c15d82c10e0e 0x1c3c1dc83f307ca 0xe44428870d0dfe))) (q (q (w 0xa5609e84aa80ff 0xae414a843b18fd 0x32e43ce83e5042e 0x1c843c687130ef6) (w 0x9c03f876f0f26 0x2e4005851d0a16 0xfcc0a180bd04a2 0x7bc5b283b907f2)) (q (w 0x171203fc0b307f6 0x14943f9835d0702 0x1ea41fd85db0612 0x17120a1c1ef0166) (w 0x9462ed835d10d2 0x14841fc84d90e9d 0x1ea4184807f04a2 0x50c05983fb03de)))) (q (q (q (w 0x136441a407f9026 0x1dba0a1c37f07e2 0x7be3b2870710a2 0x87c10b84050b51) (w 0x1c3c369846d079a 0x214415d870d0dfe 0xf345dd42179192 0x85c3c986e30e26)) (q (w 0x87e1c8877a842f 0xcbc45c81ef042e 0x9c21b814306b2 0x2d944dd836c8287) (w 0x2ad4184894708a6 0x2f4059800b00ca 0xf5c4dd421780fe 0xa5609c8a7084a3))) (q (q (w 0x27d41ac803d0035 0x22e40f7821f052a 0x9c21b814304a2 0x142c582401b80ca) (w 0x22e42168284804f 0xccc195842506b2 0x6c0a1c06501e2 0x45c04b81c68037)) (q (w 0x2640b78088812f 0xbcc15a8d1d0386 0xa1c4f480970226 0x10c421785dd0cc6) (w 0xf41f88867085a 0xdfc14280410086 0x153c288835d106a 0x178c00d85250516)))))) (q (q (q (q (q (w 0x50c03280271026 0x2f4059800b042e 0xc2403f80b9156a 0x1e5c41c87988037) (w 0x1c42013c7790e22 0x1d1a01ec779070e 0x22e4381875110a2 0x2e410b8813074a)) (q (w 0xf2044c07f156a 0xd7429083b9086e 0x6c3a280650112 0x2cc00582170286) (w 0x1fc05c8ab5017a 0x14843a7403d8612 0x19400d803d06c2 0x2f418480b30016))) (q (q (w 0xf654283608037 0x1c22044cbc70955 0x113c04482a71032 0xd0c266806506da) (w 0xdfc1dc84370172 0xf541f683e9156a 0x2cc05e851d007a 0xc2403f88130036)) (q (w 0x6e05980bd0016 0xf6373889b0da5 0x19637185850df5 0x1c2436e85850de5) (w 0x25e0a484aa80ff 0x11c00d885100c9 0xdb4227807f007a 0xdfc1f483ed07aa)))) (q (q (q (w 0xd741ab80470772 0x10dc28e801b0612 0x10bc3748aba807b 0x360c104846307f6) (w 0x103400f88350682 0xe6a032c49f007a 0x1fe591830915fe 0x1bec04cc147108d)) (q (w 0xc24381885100fe 0x50e21b851d0036 0x50c38380990de1 0x147400d830900ca) (w 0x115457b4065886e 0x50e0ac89128133 0x1c2441a83411b06 0x19404c803d0ef6))) (q (q (w 0x1dc29a81088133 0x5262648a8680ef 0x6dc13f88090e61 0x5645f88179037a) (w 0x1de0238076836f 0x25625f80950b85 0x2542db84b5013d 0x13940fa807700f6)) (q (w 0x2c05480ad036e 0xfa45ad812d0036 0xd041d883090a3a 0x1b3c4a384530292) (w 0x54376803d0132 0x1de00d80990d9e 0x26ba03dc1bb02f1 0x25621684630286))))) (q (q (q (q (w 0x1dec00a84031092 0x3e400d870900fe 0x212204cc06500ee 0x15a43be40a98152) (w 0x14e42d785b50b06 0x2a4005802109ca 0x2641b08285085a 0x3e403f877b0e12)) (q (w 0x1474184806500ee 0x17942c1802680cb 0xd8427285af0b6a 0xc2400a8021060a) (w 0x1082013c0f90a3a 0xfe400d80270806 0x3e403f8094804f 0x125c045817880ef))) (q (q (w 0x26bc28e8ad70bd6 0x1e5c03b87108117 0x26bc1b080170116 0x9c2168463050a) (w 0xc2407c833100fe 0x5e032803d0a3a 0x1e5c0ac89130e21 0x1ec2df402780ca)) (q (w 0x841d78ac517e2 0x154445c82db1462 0x1474184802711b6 0x1943b6801b007a) (w 0xb0c1b14027802e 0x9c658879700ef 0x9e03283090e22 0x16ea032c65b1a05)))) (q (q (q (w 0x19441a85510caa 0x2b141a08353075e 0xf400b80270032 0x6c208851d0612) (w 0xff46bc80c6802f 0xc2400b840b0bb6 0xdb200bc51d0036 0x2c0ee80671602)) (q (w 0x2d42ed83fb058e 0x1474184840b0182 0xf540ff4027802e 0x11443e1803d86da) (w 0x147400b802708be 0x54182407b8612 0x5c013845100f6 0x9e44980178612))) (q (q (w 0x1ee00b80b70015 0xf601e83df0a79 0x5c062830900f6 0x25c379407b8a3a) (w 0x1b7469a871a80ff 0xee403f80890e12 0x10dc4a380270036 0x314005853d07da)) (q (w 0x5c20580b70a3a 0x22603d83fb0612 0x22e06a80d30e69 0x22413585b9014d) (w 0x2c29e80390086 0x147400b80b7018a 0x2f1c36e40438612 0xee403f8109027e))))))))) (q (q (q (q (q (q (q (q (w 0x6c021835d008e 0x102c21b8947004e 0x2c29e83ed07f6 0x5c05b80c500f6) (w 0x1bb200bc3090a3a 0x214437340278036 0x1ee03082508087 0x1ff203fc46f0ff9)) (q (w 0x33d2044c46f0ada 0xb4204ac5fb0c72 0x99c3fa409783d2 0x29e3298ace8133) (w 0xab2054c4771391 0x9e2056ca3f08ca 0xc433a412d8522 0x10045e58c8c8063))) (q (q (w 0xcfc2e241438ada 0x5262eb841f096e 0x6de4e881f91919 0x1f1a0ddc0191419) (w 0x101a0dec85f005a 0x1fec5a985291ada 0x1d1432b8a770bca 0x99c0d483430e9e)) (q (w 0xe0c49b41dd89b2 0x7be22a87bd0c36 0x7760ee83430d69 0x17ec2ca82d70c35) (w 0x1aac1e88a0883eb 0x15dc23f839c83f3 0x99438b41ff872a 0xabc1dd8a3a8413)))) (q (q (q (w 0xf944cc8bea842f 0x173c11e823f02be 0x108210fc25704ba 0xbdc24682770f72) (w 0x24bc52542518ca2 0x6417b825104ee 0x99620d828284a3 0x9ae27f8cf70a01)) (q (w 0x19a4028899d0869 0xda2143c1090206 0x1c5a07dc0ff01f6 0x3cc16540ff82e2) (w 0x164c49f835882e3 0x29ac323428b883a 0xa9e6888716852b 0x2a2a031c0630e2d))) (q (q (w 0x185a157c01901da 0x6c39942b59316 0x71438b42c78e72 0xb2e0738b54838b) (w 0x13fc18b817f1861 0x2812168c0db09fa 0x8c4e942a38546 0x8e19983f915fe)) (q (w 0x279a16dc1e905ed 0x1cd2179c54706ee 0x14ac38b4305803e 0xcbe00c874a8657) (w 0x30820c9c6510325 0x115c131433f8032 0xd0600c8afc84c7 0x14da1a9c25f0891))))) (q (q (q (q (w 0x54411a43578032 0x6de0fe81b6846b 0xc421b4c4a914ed 0xc8c0ff43118c96) (w 0x1f607c807c83ff 0x1c5a191c5290e2d 0x8ac38b42298452 0xdfe29187168457)) (q (w 0x1c5a1c0c52d0e2d 0x143438b43838a3e 0xe462928716870f 0x1c5a1cdc5130e2d) (w 0xa3438b439d8a32 0x8be1178716851b 0x1c5a112c2250e2d 0x1cc38b42238446))) (q (q (w 0x1e603c871680e7 0x1c5a036c06d0e2d 0x17c38b406980d2 0x19e033871680bf) (w 0x1c5a10dc21b0e2d 0x67438b4195832a 0x5be0b78716833b 0x1c5a0b9c1730e2d)) (q (w 0x66438b407180e2 0xae01587168333 0x1c5a0e0c1c10e2d 0x71c38b41bf837e) (w 0x70e0e18716838f 0x68a0d2c1a90349 0x6a40d341a38352 0x5e60d48178834f)))) (q (q (q (w 0xa72118c1a90461 0x6a4298429d8352 0x6a60d482608763 0xba11bc28b046d) (w 0x614629402f8b36 0x10e44d141858582 0xeec15486ab04c3 0xa2e4ec810718ea)) (q (w 0xc4c50382410441 0x6cc0c5894303b2 0xf3607f84e08317 0x137427081f102f1) (w 0x7c606589f282f3 0x1d0a1eac7d10bd5 0xf7e3a483d78036 0xf9639881990015))) (q (q (w 0x1b220d1c20d0345 0xa8414f83f51936 0x257a150cbab063a 0x206040822f02a2) (w 0x3e082800f04b1 0xfa6309839b0385 0x2a1f8c16f0385 0xff604c806d144e)) (q (w 0x100604c80790389 0x1d0a202c0991829 0x105e3a687510c3e 0x896115822503a9) (w 0x4205fc005017d 0x19c435586a1077a 0x106e028804b13e6 0xce0518033013d)))))) (q (q (q (q (q (w 0x36c45384e91101 0x1cb408b409f8b9a 0x1346c340a39832 0x3943a1404d8002) (w 0x1a2406a87c1001e 0x27242f882b3094a 0x1d4220ec6ed0906 0x107620e842d803e)) (q (w 0x9fc16e85dd1239 0x184c6c980c90502 0x10c604c8483085f 0x1a2433f804d01c9) (w 0x1d442f884a50566 0x103424189c909b2 0x40298d86809b 0x10c2029c67f01ca))) (q (q (w 0x1cc2026c267009a 0x1d0c20e804d12ee 0x7c3b0404d8e96 0x120c2b689170e52) (w 0x3224284404d809a 0x17c42b687b7126a 0x171c5078424883b 0x20cc31580c908ca)) (q (w 0x10c62b682e90f8e 0x10d60cc80f70501 0xfe447c8ad5059d 0x45c54180aa859f) (w 0x1d2a055c92301e6 0x1bc09b444980ea 0x142c264820f0752 0xa037c33113ee)))) (q (q (q (w 0x41411f8c45005a 0x16c0b08ba1102e 0x13c4ea40039182 0x287c3e1404f988e) (w 0x18e42f4413787f2 0x108c625820f8502 0x640798a7d051e 0x17941d887d08663)) (q (w 0xf521d4c0190bd2 0x30442d43d586fe 0xb3e07982ce88a3 0x191a096c3f90259) (w 0x26d42b585cf10a6 0x227a229c1871216 0x5ce1c384c902e6 0x1166199803511f1))) (q (q (w 0x117e1748d071395 0xb94232817f145d 0x892172c56d12b2 0x2f405144638496) (w 0xeb61d68c4a8147 0x11ae6868ab90015 0xb12236c3810bd5 0x125e1fc847f943e)) (q (w 0x5e2253c28d08d9 0x47401e41798bb6 0x4761fc8a88807b 0xd601a803911f1) (w 0x289c13e820d034d 0x25fa07ac24d01ea 0x8440e341a78cbe 0x752108c28104fe))))) (q (q (q (q (w 0x20941258281032a 0xc943ba419592f2 0x184c1cd81c684fb 0x12a615d8d90864b) (w 0x23aa25acb631985 0x712270c613070e 0xc8c5bd42118422 0x9ec0f381c089c7)) (q (w 0xc240bc840a89cb 0x32443c141798a42 0x241431587db122e 0x1342274c5f1098a) (w 0x15fa0b3c54902ce 0x5c3a144d1874a 0x140623882ca89fb 0x14262c384f70b85))) (q (q (w 0x2c47b83ad17e5 0xeb6031806d07fa 0x17021fec48b130d 0x8c62cc8cad0462) (w 0x1436246881f164d 0x65c1a683930541 0x131418e81ad14b6 0xa8628388dc832f)) (q (w 0x160440788750409 0x19141d7850c840b 0x144624683f915d6 0x144e3c6883f0e19) (w 0x14661f1855b0b81 0x2ab228ec24d018d 0x1e6c2e883f51aae 0x12ec2258b648a3f)))) (q (q (q (w 0x112e3c886bb097e 0x12fe2af816f09bd 0x148e031806d0015 0x17c0df424d849a) (w 0xc5c39745258332 0x66407b84128a53 0x2141d540f78436 0x2c1c535841e8757)) (q (w 0x14ae32186450bae 0xf72296c0991871 0x131429d85711046 0xf7618e8bad1416) (w 0x11d2298c2010ce9 0x51c24a43bf877e 0x19cc2ef826488eb 0x354426484bf104a))) (q (q (w 0x996309838711d6 0xc9224ac0750dd9 0x3ac1768523044a 0x1ed404c8bed04f6) (w 0xc962c0839b0c26 0x175410286150549 0x1f84329848d1596 0x3bc1688736897f)) (q (w 0x8a41d542d18992 0xe402082108757 0x13241c388eb04d6 0x8544c940398c26) (w 0x190a10ac5a50b46 0xb74064831716fa 0x66e60b8c250336 0x10942eb831708a5))))))) (q (q (q (q (q (q (w 0xb7661280c90842 0x265a10bc907042d 0x11340814425887e 0x27641df8261089b) (w 0x412212c141084a 0x19840d1453781a6 0x78c30541a3937a 0xa841b641e38c1e)) (q (w 0xa862c086530fc2 0xa2e0a0805b0515 0xfe45758aed0529 0x20f415b863a852b) (w 0x150622e840b070a 0xa542a3c0c912ad 0xfe42a083290842 0x198c39888130bf6))) (q (q (w 0x151c21042958bc6 0x1d1a210c3f90a56 0x108423286270f96 0xa564098731052a) (w 0x2bfc194802315d5 0x2bb4076897a8047 0x10861fc80ed9092 0x2e40ba883d1025)) (q (w 0x8c409873102eb 0x29e43764295852a 0xa5439887470a8f 0x109c29486aa852b) (w 0x1cc2294c0c90552 0x1a400545499366 0x29e4398405f80be 0x2c03383588a97)))) (q (q (q (w 0x2dc40d82850742 0xc0c1fc80c50816 0x151c398435986da 0x153e04c82ce8a8f) (w 0xfe41df85290205 0x2cbc376874d10e2 0x21c4156842b00a2 0x1d0c1e383f90c4e)) (q (w 0x2cbc37687470e9a 0x2cbc37687470282 0x4e4313442b852a 0x1cf40798035022e) (w 0xd613386ed0fee 0x119401a81410c4d 0xd614a87470856 0x2f421180b30741))) (q (q (w 0x4da215c3f901e6 0x1d4442887030182 0x178c3318a2306b2 0xa5401a80230a2e) (w 0x22dc53240358e8e 0x1bb209bca1913ae 0x1bb2076c3f901da 0xd41fc881f108a)) (q (w 0x1c0c49c86d8852b 0x1d0c0648b6b0d36 0x2bac1d28243052a 0xa5601a83f90a1a) (w 0xd6639b88510e01 0x21c415680510a51 0xfe40a089c504c2 0x3e401a42ad878e))))) (q (q (q (q (w 0x2b0437d4295852a 0x2f412743a58e26 0x151c2adc295049f 0x156c37645478e8e) (w 0x151c14a80750ab7 0x109c19d87c28abb 0x1bb219dc3f911f6 0x10ec294455f965e)) (q (w 0x10ee4388b6b077e 0xcec38188a9102e 0xcee359874307f2 0x30438188a90875) (w 0x1d0c3a4833b001a 0x9942ad86b307f2 0xd2a006c2950aba 0x343a3426593e6))) (q (q (w 0xab2006c74d0ea2 0x1acc3a18141077e 0x1d1c3a6855b052a 0x15745978495001a) (w 0x29e43a3400d852a 0x289c062800a855b 0xcee309821b01ee 0x151c1fc881f0589)) (q (w 0x3614a800d0676 0xa563a3854b01d9 0xcee06080b50741 0x109a21dc2c3099d) (w 0x1d42267c317115e 0x151e0068529826e 0x17d22adc4c309d9 0x82a2aec1c91422)))) (q (q (q (w 0xc7c276820b8b9e 0x13bc646820a863f 0x209418f8321031e 0x188410b857d03ae) (w 0x1b0c355867f04ce 0x98448383bb0d16 0x75e1fc84ce831f 0x1784105c56b0ab5)) (q (w 0x75443c824b180a 0x16fc10584de842f 0x85c115855502de 0x7dc0eb80110772) (w 0x1aac34e855d031e 0x166c1fc83bb04c2 0x241c0068383099a 0x75c14f87488023))) (q (q (w 0x342cd86210022 0x241c1dd868b0d86 0x1d2c3a1814104c2 0xa5459785470dda) (w 0xe943bd40118e8e 0x110c08186e6831f 0x1d1c1dc8b2f0956 0xd841f6819f031e)) (q (w 0x2c19d830b00e2 0x2bb420f8bf30192 0xfe4008832b1092 0xa54597800d026e) (w 0x5a41dd844c8023 0x1d2452d814104c2 0x1d4437687470e86 0x184c4de84ff0986)))))) (q (q (q (q (q (w 0x442c0839b0d66 0xa54597800d026e 0x3de07b82c48023 0xe22008c2950022) (w 0x1424268838305e2 0x262431f8603044a 0xfe428685110b0e 0x194c57580f9026e)) (q (w 0x7de1cd84be83af 0x100c04180690139 0x2094597822502aa 0x1f8c12181d705da) (w 0x1e2c53186530a22 0x262422b8aeb103e 0x3e41fc81f70a1a 0x34008881f058a))) (q (q (w 0x2904229400d87f2 0x17ec398874b184a 0x463a8800d07f2 0x34398819b0e95) (w 0x4430385e30cc6 0x1a602d85368023 0x20e1ac82dd0a25 0x276376824f0021)) (q (w 0x16c18b8533084d 0xfe404e815590f6 0x443598743001a 0x1d0a008c7470e9a) (w 0x341fc855f02aa 0x63a04ec0110e9a 0x212420f80c90676 0x4459783f90046)))) (q (q (q (w 0x55404e874682ab 0x2144212870e82ab 0x27420f833b0086 0x44597800d07f2) (w 0x14a4008c74702aa 0x1d0c145800c8087 0x1e32021c04301da 0x4dc041873f05ba)) (q (w 0x107c19d800d0022 0x20e1fc80430d66 0x63c04ec8510e05 0x212420f80c90676) (w 0xfe40418b2f0086 0x463a38011026e 0x103435e40438d7e 0x224c4544083801a))) (q (q (w 0x44041804281db 0x10e0a081088023 0x4d2008c0110e8d 0x25544bd408381a6) (w 0x1bb400883f9103e 0x90c064800d0136 0x4407c87430022 0x4617f8856801b)) (q (w 0x1cc43a885fb0a81 0x124c248836d07f2 0x1234156409b801a 0x28643a84135801a) (w 0x153c3098280826f 0xa0a0aac09901e6 0x1adc52988fb0a3a 0x55401a8613157a))))) (q (q (q (q (w 0xfe450c845d012a 0x124c248836d091a 0x26c3a88343001a 0x46008874c812b) (w 0x119450c88130e8e 0x124c248836d091a 0x25604a8751001a 0x1d3404dc7cb10ad)) (q (w 0x123423286ed0e8e 0x4d63988135001a 0x1c0a0a6c14d07cd 0x8bc039814d109a) (w 0x11943a38b6d0db2 0x124c1b68095026a 0x1bb4006848d0922 0x342468731055a))) (q (q (w 0x2f451382d8826b 0x1bb401a80990c26 0x4d4006848d07f2 0x11940a0854c806b) (w 0x12343a3800d006a 0xc9439e4035801a 0x28cc381414d8dda 0x4e4031852c82ab)) (q (w 0x3423281550dda 0x5342c48135012a 0xd601a81350686 0x1aac02180510619) (w 0xdbc0a083bb04c2 0x124c248803506da 0x12343a38095001a 0x11942a64035801a)))) (q (q (q (w 0x119400887cb001a 0x4dc1b64011801a 0x4400684930922 0x10e20787488023) (w 0x1194031c0b902a9 0x4600886ed001a 0x4404ac7cb0dd9 0x12343a3803513de)) (q (w 0x1e41094011801a 0x443a141358656 0x1d0c57f8750826f 0x34249849106da) (w 0x11940aa40118022 0x1bb400680b90022 0xa142cb4011812a 0x102c44982c50742))) (q (q (w 0x31457f8303016e 0xcec04e8750812b 0xfe408180c90846 0xdb409b8aff0022) (w 0x53600684930922 0x5040a68095026d 0xdb424683f90022 0x4600684930922)) (q (w 0x44006848d0e8d 0x461c1817c801b 0x22aa04ac2a30399 0x244209bc2391656) (w 0x53663885770636 0x55648283e11019 0x63e12b8d1f04b1 0x284434f830108e5)))))))) (q (q (q (q (q (q (q (w 0x31bc42586c102be 0x8f42fa82bb045a 0x10e421f85f10392 0x66e19185e482bf) (w 0x1f540c884911a81 0x158c1a341c993ae 0x1f9c324832903ea 0x72400c87d50322)) (q (w 0x75e1918bda8393 0x7d61b684cb0865 0x47456a8aff1652 0xfe42018411018e) (w 0x82e1c384de83ef 0x83e14688fb041d 0x179418183290cbd 0xdfc2f342138702))) (q (q (w 0x2ae14780aa842f 0x2aa115ccb91019 0x24ac55940ab81e6 0x2af40fb422d886e) (w 0x6ea127c01907f2 0xa94142c65b1586 0x13dc0a483408517 0x19440c9848d096e)) (q (w 0x3cc14782e48293 0x6400480f4852b 0x52600c814881eb 0x2b54594830303e9) (w 0x104420180c7023a 0x641fc8ab3157a 0x16641138518818f 0xb5c11885ff03aa)))) (q (q (q (w 0x155c1f183ff095e 0x72400c835f06da 0xa2a08ec5910cae 0x12340a484b705aa) (w 0x28b41b441498ca2 0x43c2c88ab301f2 0x2a3a087ca770cae 0x2cc00584b30a46)) (q (w 0xfe451b8abd0bd2 0x4ac3f141f58fa2 0xd1a113c59f0cb2 0xff41b6423191d2) (w 0x49e32c8247024e 0xc8c123c28d0bd5 0x1d0c3768317112a 0x2acc17c8ab9143e))) (q (q (w 0x2af406380b50016 0x1bb2145c3f9086e 0xd0c527429f8126 0xa2e145829e8547) (w 0x2ca414fcc2d0e85 0xa963a68465086e 0x1cc2151c6210545 0xa8c3a18a1f1372)) (q (w 0x1d343a5856d054a 0x28dc00c87470dda 0x10dc1fc8abd1566 0xa2c21b824f14a6) (w 0x17c45bf8a36849f 0x1d443a6874b0547 0xa2c1278019086e 0xa2e1608478849f))))) (q (q (q (q (w 0x1d24514820f0a91 0xbe40058a2d15ea 0x2d40a084910926 0x28dc5598abd018e) (w 0x10dc3a9874b07f2 0x1d1c12786ed0032 0x2af453d81f6841f 0xc02127c3f90816)) (q (w 0x83c3a742a58026 0x121c2458248841f 0x2e5c1bf807c8493 0x1d3c21b81490ea2) (w 0x10dc51b42ad841e 0x1d2c3a682ad147a 0x1d3c0a480190ea6 0x28da156c437041e))) (q (q (w 0x2e5c00c83b10492 0x1d4a16ac75101f2 0x643a581490546 0xab43a682d50547) (w 0xab621b820f0e9e 0x75c1ff812b0239 0xa141b683e30982 0x1d220ebc65b06be)) (q (w 0x66c00c874b045a 0x1d3c15688590cb6 0x7940be420f841e 0x2cfc527417d838e) (w 0x28dc5598abd08da 0x10dc221875107f2 0x1d3c1ea87d10e8e 0x7961078d3d041e)))) (q (q (q (w 0x18743988231059d 0x135c13c85fd0f4e 0x642f58a810762 0x7243a98ab3065e) (w 0x3c447c833315aa 0x2cc1fc8abd0016 0x8c63d38730845b 0x7243a9822d051e)) (q (w 0x10dc38184430ea2 0x83c3a78747065e 0x72610780b903ca 0xa8a0f2c43703e9) (w 0x43c3a8422d886e 0x43e21b874d045a 0x1d4446a8831181d 0x216432d811d0e92))) (q (q (w 0x43e0f28437021e 0x43c41480ab0461 0x127c0a4875303ca 0x83c3a7832f0392) (w 0x50447980ab886e 0x4762498b02821f 0x49e22a8249024d 0x52615a82911171)) (q (w 0x6ca0e4c0b30a45 0xcfa0d9c183036e 0x796063883517d2 0x21c2107c37f0bc9) (w 0x1bb43a680ab0282 0x17ec1fc8148845b 0x4b6324812c8293 0x83a116c22d0e85)))))) (q (q (q (q (q (w 0x1f43a342798fae 0x4b40a4407d84f2 0x6403e836b0c92 0x174a03ec22d0e9e) (w 0x1d4a13cc2a7051a 0x1d4413c87491532 0xcda13cc74d0dda 0x1d1c003c243000e)) (q (w 0xa34398424384ce 0x9e4121874705ee 0x1d3c055822d00fa 0x1154124885a80fb) (w 0x1142121c747187e 0x1dd43a881e5147a 0x90c3be87770032 0x122c4be824883cb))) (q (q (w 0x115c46a88c88493 0x7940dd8249146e 0x8b405582430ea2 0x2a643ec41e58e9e) (w 0x9e63bb877d0ee6 0x9e45cb80c30ea1 0x2ac0f283b10bca 0x1d3c00c807d045a)) (q (w 0x79613381a88187 0x6a2116c22d0e8d 0x194429585e904a2 0x30c1168019091a) (w 0x45a03ec74f00fa 0x30e4248465178a 0x148c06180f112f5 0x30e1e387d1055e)))) (q (q (q (w 0xfe40798add0661 0x1d1c061874c81e3 0x30e03e874f0156 0x17a40fa84ad0841) (w 0x1f43a780c30fa2 0x1e9c3a540c38e86 0x7d414a873083eb 0x8b63a980190e96)) (q (w 0x30a128c249165d 0x1d343a7807d045a 0x192409683a88187 0x20f2096c01906d6) (w 0x5d2116c0b911aa 0x3c4398412d825a 0x1d3c03e80c3025a 0x1d2c0da874680fb))) (q (q (w 0x1cc2061c0190ea6 0x3e4061812d894e 0x30e3a6874f00fa 0x206c57582130815) (w 0x1d4446687030676 0x1fb4574851707f2 0x1d3c03e83810186 0x1d3c03e812d0476)) (q (w 0x6456c878e8187 0x1e9c37e412d893a 0x1d3c00c812d0dee 0x18f429e412d8186) (w 0xc9a109c81b14a6 0x2d4411b40d781ae 0x23ec1d380150616 0x22e44e98ad515d6))))) (q (q (q (q (w 0x287c52980c7089e 0xfe424f89c10e62 0x148410940158ea2 0x69a063cb290612) (w 0x1d341498607093e 0x562d980150ea6 0x520d3c0f90ee9 0x1f43a780ab025a)) (q (w 0x1f74063809c802b 0x12743c6409d92fe 0x1ce2055c0190e7e 0x31e00c877f093a) (w 0x31c628849b0e75 0x8c3a680190156 0x287c42140ab813a 0x263c28b83f911aa))) (q (q (w 0x27405587490ea2 0x1bb42d9874d0046 0x1d3c03e80c3002a 0x8e3e8846c802b) (w 0x3cc04ec2e50e99 0x1d4c3d38731051e 0x1d42055c023065e 0x1d2462887dd0292)) (q (w 0x1d3419780ab0036 0x1d3c03e80150046 0x1f61238730802b 0x17ac055c3670ff5) (w 0x1f43a780150646 0x1f63a780150646 0x1d3c03e83231471 0x43c3a9407d802a)))) (q (q (q (w 0x11540eb40c38dda 0x43e4898702818f 0x8e42f08a73072d 0xff441d8ba115ea) (w 0x31c3a8810f08ae 0x17a40b083f90352 0x216432d84cb0e92 0x6406187470376)) (q (w 0x30e03e80150e9e 0x31e4eb8a1906d9 0x17a408e827715b9 0x27bc3a3410f8c9e) (w 0x17a40d4810f0a1a 0x193c3a186ed07f2 0x1d3c00c807d0186 0x2ac398407d802a))) (q (q (w 0x2ae3a784a708da 0x287c4898a530e05 0x17ac3a481a902c2 0x105c293801707f2) (w 0x5405583430b36 0x149c51c807d0e9e 0x1f600a874f00fa 0x2ae3e883230bd5)) (q (w 0x3172061c01903e9 0x2b54002859317d2 0x641fc873d165e 0x30c3988b5701e6) (w 0x2ae24f87530156 0x196c3f1811315c5 0x952055c0ab0e8e 0x58411d80b911aa))))))) (q (q (q (q (w 0x3c43a487310ea2 0x285c51c80c70646 0x2ae00c80ab06d6 0x8e3a980c30046) (w 0x1cc2061c52711a5 0x28e405580c30046 0x5403e80ab0a4e 0xa9413240158e9e)) (q (w 0x1a744668913047e 0x412011c4450d56 0x82a03ec41914ae 0xe1c27f40ab8992) (w 0x172061c4c90c26 0x934108405d81b2 0x2641cd861304fe 0x3660758522818f))) (q (q (w 0x3ae0df815904b5 0x12ec260848907b5 0xac4462811a81e3 0x43e1fd8601161a) (w 0x2144638033011d 0x68400e85048067 0x253c35d8b94811f 0x1c1208dc1530ca6)) (q (w 0x1c3c3868715022a 0x1dd462a8736822b 0x4b60b1875c823b 0x1d14070c0e10ea5) (w 0x1d1c3a78019002a 0x1d141e38a9e8293 0x333c37c4163802a 0x4f400a874502c6)))) (q (q (w 0x17ec324871e827b 0x1b9c06a8163863a 0x543a280190e1a 0x1d0c0a4813d0e9e) (w 0x686197874e827b 0x17a43e980e71739 0x1d3c00a87450c92 0x1cc409e81490476)) (w 0x192409e8c4d0342 0x4f63a3874f0292 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,30528070413127668145135641),(3,1148541614467498136),(6,17114521721),(7,238718269719232517),(8,72846377589229610902921256),(10,14429388853),(11,16175112393),(12,2040039),(13,15369576601),(14,42374010715946587046437488984683856004),(15,16979533911),(17,20771215905383726697207317087629058073),(18,53332421566486),(19,15369576472),(20,5755942663878540451868),(21,136901613223976),(23,9150616447001911697425),(24,21460573363691889757585447),(25,515045322516465983159952187537),(26,1148536110600233000),(27,855785096552194183),(28,631419243951199351076136869928),(30,72846340826362896450641973),(31,574473397533615120672154124341),(33,125348352532521),(36,47831507476487),(38,7379269653164534194229),(39,2048711557710531551071264036765702),(41,982955222269371850474635305001),(46,17115717207656864096917723884449505284),(47,80274080735272),(49,689119468974751776),(50,136905372737737),(51,110510113611816),(52,40135865737241),(54,84121834528808),(55,76775645023141755612635282),(56,110510113595432),(57,84122371432488),(58,127008694263833),(59,121504423911453),(60,110511187370024),(61,932355636938809479),(62,70125372288458363293081622),(63,572017632325853206),(64,72846082373759442292351016),(65,30238516125704),(67,76775645023141755612676297),(68,4685981958111478079510),(69,117659958190103),(71,2843671723434117229735270019362643175768383620),(73,100064081387545),(74,38387970060724253468491804),(75,1148557009911996468),(76,101717107744808),(77,689112871904985161),(78,72543482105592392407048295),(79,3800475183379724541977),(81,828762947488784520),(83,1148550411231813822),(84,8523620411),(85,1062976521021718568),(86,4361238028921011934351034335502344),(87,4685936913317500477465),(88,10268860468),(91,1204276),(93,10268745780),(95,8560325195776761331845),(97,1071983720276615208),(98,1089588),(99,8892371075657509290024),(102,4685936895723972141081),(103,51682885181459),(107,807162900397206027469699883031),(108,824242854582886440),(111,119860794826897),(112,9372026979812280901719),(113,30239925542919),(114,1787980734951661572),(116,391853303446970375),(117,455615133318014539856364322856),(118,53329803878425),(119,127008962437172),(120,9445881507354093289617),(122,9187446923794593243177),(123,118209781334056),(124,15101255881),(125,9187442423493500796980),(126,117659959230615),(127,125905154768936),(135,77077359942184803740606620),(138,628946083992553136999522557980),(140,4501284810151336230941),(141,1148550411231371409),(142,4665508860988294822290912568746009),(145,136904298659964),(146,3800421132488084480022),(147,1139543212245655767),(148,14942191480071398768646),(150,4868273536509454836475003524538440),(153,6375858201),(154,1085480223628271656),(155,6752256010987735072819),(158,76473413536696954048675893),(161,572019281995890735),(166,572013784035090505),(170,314467903286734919235539517484),(175,2576175538527085525344843718893609),(177,77078356174386844823789590),(179,563005485335617581),(180,3726683684792017559557),(182,88255274414892394825711620),(183,125905692565544),(184,968374536943902772),(185,127008962027560),(186,138548733206581),(187,8560320698770512724020),(188,75264081870698852899004457),(189,1153060608935755995),(190,4706083584321814436235244072247336),(194,4686035973815725793288),(196,40134926114841),(197,277329701333252613562291134472),(198,255033179546553311831286497284),(199,4575076286196907098140),(200,1148557009912316124),(201,1148554810285105371),(202,9408668240540165390376),(203,2555893128923655251886275522117657),(204,100616522227752),(205,140754200436776),(206,127004801294376),(207,123155772473377),(208,983142),(209,77077913371533558714646569),(210,1035927981531652137),(211,1035946125284917344),(212,833265996822650921),(213,9371454952833972625481),(214,31133455808768451700531209),(215,88859848194340627136561192),(217,572013780679335944),(218,572019281996030007),(219,69825900978223),(220,436889299720675353),(221,1121520016971981000),(222,34088551882759),(223,6789194543930004275240),(224,8560118009300832780328),(225,8560081975006121230376),(226,8560118003803140194344),(227,8560118009300832550952),(228,10268778536),(230,4575067281746162974748),(232,10134233113),(233,33854018585800178959499308),(238,9335079445721493610551),(240,4685981958108189401125),(241,68727664771117),(242,833249497638674473),(243,12819341489),(244,136901614297140),(246,8412278309691410784297),(247,9445872501804441862332),(248,1787969185918410761),(249,1153061709319749852),(251,626467181230566012400698425397),(252,2271877492634384599543997157392400),(253,8412179216206829903913),(255,572025879065714767),(258,633902378396466153429483135184),(259,12685090868),(260,1031427681042202664),(263,140754200338472),(264,70124486763717618589302824),(266,48362382970945264964976748),(267,1153058409173942312),(269,101717106917416),(271,34155954762188220057092137),(272,4132331908230449299472),(273,97318524297256),(274,132503634845736),(275,1139543211977138333),(276,97318390079528),(277,222852783929017271873133944861),(278,84121028583477),(279,132503030603816),(280,819724958082441257),(281,436900846270390297),(282,9445881507354093265041),(289,139103590604896),(290,12282388532),(292,1031448024693031127),(295,626464158731486499539558531125),(296,8449622215536330334361),(297,15101304860),(303,101717107744820),(304,68725987041312),(305,1013431975439212689),(309,631419546256495281921452195974),(313,9408879931159101571112),(314,138847336004556071919163742092154506379268),(318,72544035688027798838632521),(323,38386973769907787465465881),(324,1121499673590530100),(325,68723033874473),(326,136901614297128),(331,1153058409375260724),(332,139100905914420),(333,123709756727446),(334,1116994424628510761),(335,900782054391398425),(336,9408924972111030395086),(338,1459221259950268453),(339,136904567095336),(340,218254736023556),(341,34155881069802362142638084),(345,563017031214342189),(350,572025879736918045),(351,1819487788119474205),(354,1097780),(355,819739251532431414),(357,51682885427238),(358,1035897739122647065),(360,4827787959671241677736691741655065),(361,4058747614811174461495),(365,1148554809278128180),(377,563017030543646797),(379,140204444491960),(381,572019281995948105),(386,1139528365683712054),(387,3689754181594427990020),(391,40133852315653),(392,77078356138432274840223933),(393,40135865606161),(401,136905372803112),(402,9408924972107942797352),(405,132506789158952),(406,218255004475396),(407,2039910),(410,1148554809277882420),(412,69521536631058227958800521),(414,572025877454987272),(423,4612235519709502054408),(425,109413689139252),(427,594283158466672309414565298359),(429,70126220870269782511984775),(433,121504423968821),(434,224306412503116),(441,4575211414528773963804),(443,68727664648261),(445,1148554810351624244),(446,563017029201076269),(447,136904835899432),(448,136904835670056),(449,132506789388328),(451,128108608659496),(453,9335178524913900683425),(454,572025877320769606),(455,1153045213155139729),(456,128108474212392),(457,56630687965263),(458,69827377635407),(460,69827377619015),(461,132506789404712),(462,128108608430120),(464,968384434159108228),(465,140754199961652),(469,62568294459168825069862952),(470,69521167628613413709619240),(472,8855486620552901754921),(475,9445872501804105113641),(477,53331616145440),(479,62128917176352),(482,15053052124237509427229),(486,8560320698773867495464),(487,2271870063180428116447077161312281),(488,33853465129440271045066768),(489,9445746397716005118153),(490,136904566841384),(491,15369183304),(493,123709689569425),(494,309519165776233372579153813562),(495,10268475464),(496,69826371108911),(498,752181410978512936),(499,72845344589573134576918664),(500,72846303851798961427906600),(504,70126146939162904421793832),(512,70125113953016125653721128),(514,7932924208294592192552),(515,77380587588826834209931424),(519,55529364168745),(521,828762947891413044),(525,2292159900424131009190636885786633),(526,572025879736934496),(530,563012082338177049),(533,118210990366873),(534,8322490455),(535,69822255308792517060386856),(536,7932671970977102880821),(538,7932955736791659372584),(541,100063947169821),(547,9187564039927376380049),(548,123709487366169),(549,1153061707440529568),(556,118210989990023),(559,69826370789401),(561,1085468127524167720),(563,136904768413748),(565,7932928714643803881604),(566,136902688047144),(570,508960089374433305),(573,6107619353),(575,968389382095953972),(586,127008694263960),(587,118210990366772),(589,55529028624425),(592,9445881510652964102334),(593,139644487065687),(594,69827377741871),(595,136902688038952),(596,8389091381),(600,1139547610292166844),(602,170161456479540089695206235535717343543340),(606,122103463343139133918855172),(611,33854018585804027250196524),(618,55531578957860),(620,16980295801),(624,1040457421293019176),(625,1148554810351878184),(626,574461306762619314506298589224),(628,314474552710833739215743172652),(634,123709756727431),(636,40134120775697),(637,1153060608466002139),(638,16175112264),(640,53332152868902),(641,572025879736991852),(647,1044949476249731124),(650,4685981958111478079526),(655,2089320948200522316165638569402393),(657,84122438541352),(658,55617340003327623834951720),(664,33549831559837081724575750),(666,9663946777),(671,1013431975908999325),(674,980486898678163469707078221865),(677,12214607897),(679,69521167628617264013713448),(681,463918594066391081),(684,77380660758732454326886425),(686,309518863434048459936100737077),(690,10804731912),(706,15944596463624),(708,1286168),(709,3800421132487614603289),(713,139653010940109),(719,1139543211977138364),(720,69827176570927),(725,22541666271249),(726,136901614297112),(728,1139536614907371670),(729,14430052448),(745,139650190975001),(759,563012082606710825),(762,68726724976693),(777,127005875298344),(780,9408979020804318355639),(785,2662693),(786,3557171245),(818,213856219611140),(819,69822679662617),(821,218254266122244),(822,436871705521209361),(823,222652312633348),(825,9408857406568660320428),(828,3252517),(833,1143976434672001097),(834,216057927548972),(836,217707194990636),(838,222105241501740),(839,224854020571180),(840,314470621930798349222781698064),(841,68725651234869),(844,7674566190327676338225),(847,3318085),(850,1031448024357421262),(852,222657145061452),(853,217709342736460),(856,100615582834820),(859,127008022913159),(861,140202833862860),(862,436896446344929305),(867,2213848004917117108228),(869,2213848004917117394950),(872,8486403041664314974233),(874,562979093835259945),(913,3800421132488487018521),(915,1139543212379906212),(916,4685981958111276752969),(917,51133398310982),(919,51132458672198),(926,8486470657789723353222),(943,1148557009375502524),(962,4612194978516493926429),(973,463922444504809545),(975,69825498578969),(976,4612194980714175078429),(977,69827377741886),(978,69827377741879),(981,53332152991769),(983,463922444504735766),(985,314454301432251563378183651334),(987,572025879736934462),(990,1153060607593316540),(991,69825297047574),(992,51682885394454),(994,391851654179504153),(996,47832917008437),(998,69827377725500),(1004,141303955292256),(1006,141304358969468),(1007,141303955308668),(1008,1148550411634614491),(1009,1153054010859249824),(1010,33854018585810625662386222),(1013,121504423968819),(1014,140204713124072),(1016,128101158518824),(1019,101708449775640),(1021,101712878960664),(1025,4685981958111276490793),(1026,572019281593180185),(1027,68726724984885),(1028,3691421732),(1029,563012082606710829),(1030,3320765255823988736044),(1033,1253428),(1034,1031448572636569773),(1035,55530236583941),(1036,68725651185693),(1040,5838675976),(1042,140200551833772),(1043,1148557009912398008),(1044,88521223381088),(1046,9445872497398072647721),(1047,69825498669118),(1049,572019281996005438),(1050,1135030266232430748),(1054,4026982453),(1058,1253510),(1060,14899929238),(1064,68725986730013),(1066,572010484829143110),(1067,508960090515644448),(1069,14899929220),(1074,67625804152854),(1079,11073396786),(1081,56629546967087),(1083,77078319244940828349309135),(1086,360328107062009881),(1087,3800452665382795665433),(1089,314470321470447071964445335577),(1090,594266229667752448791673356313),(1091,47830903496712),(1092,436896997510029337),(1093,136904768413720),(1094,391853302507372569),(1095,40134926139417),(1097,1286196),(1098,328801260268757017),(1099,37783101264014815430705177),(1100,76171182117838041390915780),(1102,495452590436966473),(1107,391858252256043033),(1108,85768416796697),(1109,69825297104947),(1115,139103053660364),(1116,16980353230),(1120,3726571094801937383449),(1122,137454121574547),(1124,68725651243061),(1125,127004800630824),(1126,68723033915421),(1127,136901614051380),(1128,136904768167988),(1130,85770296074293),(1133,16980336836),(1136,495452589698629654),(1137,508946894765039624),(1138,572024230469492830),(1139,8301940165559205372040),(1140,17047216301),(1142,628928550730809070446285496345),(1143,11953940559863398596612),(1144,1040455223410835663),(1148,14430027926),(1149,118209782145156),(1151,136904567234744),(1152,896317493198864519),(1154,38387490413869084560539692),(1155,563003284903239712),(1158,828754151395762311),(1159,69827377684535),(1161,68723033800733),(1162,633901773896041289189075361833),(1163,69827377872990),(1164,508929300431577105),(1165,563017031214735420),(1171,508946894630887441),(1172,10469695513),(1174,1153060608667295932),(1176,69827377684542),(1178,572025879736934494),(1182,69827377856604),(1184,1085494519158849702),(1185,3800358072196287201305),(1187,125909182669001),(1188,9372026932528314458153),(1189,463918595878494230),(1198,508966136420106257),(1200,38387195238940656766623769),(1201,463926292795432998),(1202,77077913371533560258347208),(1206,69827377872958),(1208,69822679760921),(1209,1153061709319733421),(1210,5192923331761425220963174599852246),(1211,69824827285557),(1215,140754200338633),(1216,14647106647829904506884),(1217,572019281996005467),(1222,508929300297359377),(1224,53332152655897),(1231,572025878931587117),(1232,138003139313814),(1235,16949563708181030193928527322701692967),(1236,572010485097168925),(1237,572025878663061551),(1238,1842020079102066713),(1241,3691249689),(1243,463926291654434857),(1244,69826371133495),(1249,1040449725516685447),(1251,131407545245776),(1252,8523595835),(1254,572025879736918076),(1260,22542136057861),(1261,10469777441),(1262,69825498677273),(1263,56631425687559),(1264,59380540940324),(1265,463924644199129120),(1266,69825498374169),(1269,22542136057873),(1270,279803768798001318451801727001),(1271,53331213230105),(1273,1787969185918369801),(1276,20937612838337926415639070233078210578),(1277,9408924968812025708745),(1278,127008023060630),(1281,314470623664994976676645617668),(1288,33853944789827131569438764),(1289,53332152868889),(1290,1044945627757215825),(1291,140204444623077),(1292,140204713058509),(1293,360328106927792153),(1294,1148548762098712766),(1295,968389382095954055),(1296,38388006895683750760710169),(1300,463926291520200745),(1306,1824027674583752780),(1315,139104932995124),(1321,1286278),(1325,563005485335814217),(1327,121504558489625),(1332,68725651431484),(1334,27203708975718360653381641),(1335,15101305038),(1339,139104932864184),(1340,6510010393),(1343,69827377766429),(1350,508963389319012425),(1353,4612194978516493901849),(1354,455617247499303311754627047497),(1355,563017030140936269),(1360,51682885550105),(1366,232759931426677612220204130308),(1370,125908847050953),(1371,508946894765105169),(1372,118210789040263),(1376,53328260309014),(1378,70126184003803232857030790),(1379,59927410679853),(1381,9445881521099398504670),(1386,118211594543254),(1387,140204444623049),(1388,69822679785497),(1392,69827377405997),(1396,140204444549345),(1399,1080994217999245484),(1401,136905372795105),(1405,572025879736934487),(1407,139102650998985),(1412,9445746397715199426717),(1417,9445872502354197823694),(1418,140754468610253),(1423,121502545084448),(1428,125908847091913),(1431,122060220588185),(1432,828762947891413139),(1433,391843406298685448),(1435,91816133935174),(1437,1148557009375502556),(1439,140204713124024),(1440,1139547611097530552),(1450,423386197419933718),(1457,4612235519709502054470),(1458,123709689569481),(1460,423386197889835030),(1461,1946361878),(1463,999917328065290393),(1473,563003285104230429),(1476,423386197419933721),(1479,1139547610023387289),(1480,1153045214430617760),(1483,139104932921569),(1485,463893304023654407),(1488,55528894382121),(1493,463918595274121235),(1500,463918595744276548),(1505,8523538487),(1508,1148557009912447198),(1514,69826371051545),(1515,3800452665382795706421),(1516,53332622811168),(1524,1144037465621504206),(1531,90716957892709),(1532,3542193746400837730332),(1534,572004986935435337),(1537,17115798362061032546993464388738154519),(1539,391847256133115929),(1540,69824827506713),(1542,963883583378350217),(1544,391853303446970393),(1549,463901001410486280),(1556,572013781216206870),(1557,216195324652494865),(1563,51682885427219),(1565,139103322169540),(1567,139103322169477),(1569,55531914371117),(1571,328789163828871193),(1572,38085258954455229361668140),(1574,140754199961753),(1576,4612194981816908029993),(1577,69827377856572),(1579,3800421136337113260057),(1584,119989614280447733327347718),(1587,360328107061878801),(1591,68723436593188),(1592,572024229798355023),(1593,572013783632502857),(1602,3763527634444456624153),(1606,67627347927078),(1608,56631426015279),(1620,69825297096763),(1628,29140078370845),(1631,1085497268072390852),(1633,27203708975712865108738092),(1638,140754198904856),(1639,5838708761),(1640,123705863905308),(1642,633902378027517761154866208951),(1653,141303419248764),(1655,162184005533772),(1657,76775645027646455489609894),(1660,47832447057945),(1665,140754200436937),(1673,3800421132487614603286),(1682,9187527987482803634230),(1684,53329065615377),(1689,8560329707621518287023),(1692,1130507972356915350),(1694,1253404),(1704,9408884439714383716527),(1706,508967235126427693),(1707,29140413915141),(1711,76473745614119079718666312),(1713,15033098265),(1715,3579091728801565245449),(1716,3557064723),(1727,6510272537),(1729,127008962584740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742961 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d420a4c0150e89 0x276c09e83c71706 0x1d1c3a187030e9a 0x14541348832827b) (w 0x1fec2f687df0112 0x2260d0874f0702 0x68404488030ea5 0x5244c887310946)) (q (w 0x1d22044c74d027a 0x17ec3f68381122a 0xcbc3ee875112fe 0x4f404487310e9e) (w 0x1d4c23789ec8113 0x75e3a7874d094e 0x23920fac4a70e9d 0x82e2378ba10b96))) (q (q (w 0x1d343a988ff0e92 0x75c253832f0b5a 0x2cfc3a841d78e9e 0x1d3c0eb8ccf0b5a) (w 0x52409e808913b6 0x75e3fd846c8113 0x26440eb802703d9 0x4f4161874f0e9a)) (q (w 0x1d22013c1490112 0x9c381408998a2 0x83c0ee40278e8e 0x543ec87430e62) (w 0x1d3c013849f0ea2 0x1d4453b81010352 0x4f621d874f004e 0x13ec58985651721)))) (q (q (q (w 0x1d0c14683b100b6 0x1f6422a8a770bca 0x6a624f80190ea2 0x17ac17b81ab0fe1) (w 0x1d3c00c874b051a 0x75e0a487430357 0x1d0c0f6c05b1041 0x4f43a6814903ae)) (q (w 0x200c3a6413d804e 0x119458a86bb0ea6 0x1bb408984bb0982 0x115453b87fb0e62) (w 0xcbc24f87510fb2 0xb4c3db41138e9e 0x10ec08941d78ada 0x1d42089c027027a))) (q (q (w 0x1d4c3a78b8f15f6 0xcbc00a874505ee 0x1d3c37685ad0e9a 0x44e013813d0226) (w 0x1ce0a980730145 0xe0209ec28b043d 0x11542f28521076e 0x9c3a787510cae)) (q (w 0x1e841ef42138226 0x1dc01f421f8dda 0x1d2c04481010a42 0x1d3c1a1821f0032) (w 0x44c3a6843b03ea 0x1792013c213004e 0x9c381403f8702 0x640708746804f))))) (q (q (q (q (w 0xa340ca40778e8a 0x58c06480db0e62 0x3843fd85e881c3 0x1d0c3a8846112e6) (w 0x9c19780770fba 0x1de00a874f0e8a 0x1ee46d807b06d9 0x1cc43f681b50ea5)) (q (w 0x129c19787470ea2 0x1de3a780770702 0x1d2c1e38c570b11 0x9c00c87470e86) (w 0x1dc00a874f0e8a 0x17ec4ba819081c3 0x1d1410587df0ea6 0x5400c874b0e8e))) (q (q (w 0x1d3c06081790e92 0x1d44230807701c2 0x5e203bc74d004e 0x1fb43a940e18182) (w 0x1d0c0ee8bc306fe 0x195c1468731007e 0x6a4398411394ee 0x58c07083b682c7)) (q (w 0x543a2811303ca 0x40432b802708b6 0x1d3c03b875114ee 0x7bc09584068227) (w 0xfe32b803f041e 0x13ec0958b911625 0x4ae32b845b0962 0x2e5c095882d0de9)))) (q (q (q (w 0x195c22d803f0172 0x1d3c03b81130ea2 0xc740eb403f804e 0xa7c238814880ef) (w 0x1c4033800a8227 0x44c253854a80e3 0x44e3a687470e9e 0x44c0a48141112d)) (q (w 0x44e3a68747007e 0x44c095c589004d 0x58e16386ea8227 0x12dc36c83b918cd) (w 0x1dc3a98651046a 0x1d143a58743063a 0x1d3c01f8019002a 0x1de013811308ae))) (q (q (w 0x1d3c0a4887f065d 0x1cc403b84650e86 0x1d0c00a87450356 0x1de01385890226) (w 0x1b620bcc2fb065d 0x1d4c328823511c6 0x115c02d831d02f2 0x543a28743065e)) (q (w 0x1d3c03b8113004e 0x5e62a9832e80ef 0x1de01380770b11 0xe042538ae90ba5) (w 0x64603b874f0226 0x38401f8089065d 0x44c22b80770322 0x1d34095874f004e)))))) (q (q (q (q (q (w 0xfe32a8750804f 0x11bc03f888316a9 0x1da03fc75300ef 0xc743d5407781b6) (w 0x22600c87470e96 0x1d0a070c74f0292 0x9c3a780e11a06 0x1d3c00c82cc81c3)) (q (w 0x1cc2089c1490ea6 0x44c3a184a700ee 0x193c3a3874b0ea6 0x9c3a7801901c2) (w 0x9c1918af30292 0x161c45b40778e9e 0x38650c8bc903e6 0x1c0436b8457088d))) (q (q (w 0x44e09c813b027e 0x4ae0a4888900ed 0x14d409d8253088d 0x4ac3a3888d0272) (w 0x1d3c03b8149004e 0x2b1402381088257 0x5426982f9007a 0x58429381010032)) (q (w 0x5c3a484c500ee 0x9c09587430342 0x196c3a381410e9e 0x9c09587431a06) (w 0x804278403d8e9e 0x29c2c38cd480ef 0x25dc4458730814f 0x5401e87450ea6)))) (q (q (q (w 0x4ae3a780270646 0x34f20a4c03d0dd9 0x1cc4626803f14fe 0xcbc2a980270292) (w 0x1d4c00a87450e9e 0x1fec271403f8256 0x1d3c013803f007a 0x1d140bc874e8257)) (q (w 0x7ec3984179802a 0xcbc0a48c4d142e 0x9c32780150e8a 0x56095874f007e) (w 0x4ae37780170de9 0x9c01f8ad70e85 0x66a00ac0150e9e 0x1d1c013803f8cb6))) (q (q (w 0x5e466641498e9e 0x5243a780270cb6 0x5601e80150e8e 0x3552013c147050d) (w 0x10b400a403d83b6 0x1d4c402874c8293 0x4240658a6c82f3 0x6460a38ac11352)) (q (w 0x5e637681790e8d 0x17dc6ab82a90a89 0x18b445589c90ae6 0x66e09781310c5e) (w 0x68600a800d0e89 0x5e63a381791afe 0x2a341fa82b30969 0x27c45388651922))))) (q (q (q (q (w 0x27e18e80db180e 0x8e40c843d0045 0x11240bcc1790dd9 0x6ae24a874a8353) (w 0xe1c06189c709b9 0x6a43a241d78992 0x32418b88f88353 0x30ec17c8105112a)) (q (w 0x7c434441db80b6 0x77625481090206 0x12f20f2c4490e89 0x32c06880510252) (w 0x1b1a065cb6b0212 0x254084804b00a2 0x972065c56d0196 0xf601e862503c2))) (q (q (w 0xd1408440d18ada 0x50c2d085c709da 0x6a406880cb0ada 0x13b401884ee8197) (w 0x25412b85cf047a 0x1aa434b82c88063 0xf0c2e585f704ae 0x72c0a185a1077a)) (q (w 0xf456c856d0062 0x6a4065813b0ada 0x10743a9403d8ea6 0x6a40bc803d093e) (w 0x223c0cd8104807b 0x68401e875300b6 0xd0c0268752807b 0xd2a04ac03d002a)))) (q (q (q (w 0xd3c18386ab1302 0x4a61a1804c8197 0x12042e681ad0195 0x354550894b10ca) (w 0x10b401e40cb863a 0x2ac3a44143802a 0x246c30685390e96 0x95c12e85cb02b2)) (q (w 0xbe40eb419b91aa 0x1b643a483cb124e 0xc6410c8c488343 0xf2c55b895d0b46) (w 0x68429d880b0db2 0x3214254874b0e62 0x19cc11483f08343 0x3034004801d07f6))) (q (q (w 0x13841358d510b1a 0x13240b983870186 0x21410a40098c26 0x92c2b5858f03aa) (w 0x7669c82830c8e 0x168c2d283b90d31 0x15ac50e835682e7 0x74020803b02e6)) (q (w 0x7f42d4401d94a6 0xcc10a83b91892 0xbbc11480850756 0x1194240801d104a) (w 0x35408282ab008e 0x1d2429d880b102e 0x1d2c39886130012 0x32140cd81a102a2))))))) (q (q (q (q (q (q (w 0x10340bc83430952 0x50c04a8621007a 0x2fe2004c03d03da 0x2a34011401d951a) (w 0x233440385cf0a76 0x8e46a8703063a 0x173c395872f0039 0x7618e82571192)) (q (w 0x35418783dd0195 0x2eac254801d08f6 0x8c08f849f013e 0x240a1803d02f2) (w 0x4c43d140098e9a 0x760848105025e 0x2414406887312d9 0x7fc639838d15c2))) (q (q (w 0x1bb2011c4a9063a 0x23ec2d840098012 0xf240564033987e 0x1d1c3a283f90296) (w 0xd43b4403b80ae 0x343a940358f1e 0x54020c745007b 0x21ba042c09300af)) (q (w 0x11c06483e9026e 0x8bc30981090206 0xec0a084770db2 0x214004874b0e8e) (w 0x5201dc7450892 0x18643b84093807a 0xd41cd80930ede 0x343b44035802a)))) (q (q (q (w 0xec01a40958f1e 0x542168009010a 0x5fc18b8940806b 0x56417c81b1112a) (w 0x16c2a88727197e 0x1cc424d87488077 0x276413a4085806a 0x5846b488c100b6)) (q (w 0x2401d87490282 0xec042874704ce 0xee3a580350012 0xd401d81db0e89) (w 0xc3c50140358ea2 0x5421680348077 0xe5410187e4806b 0x2a5c48b87a30872))) (q (q (w 0x17c423b89dd0f3e 0xd400487470b36 0x2160af8692806b 0xea01ac1e50069) (w 0x166c01a80d50906 0x5402080358012 0x5046b381068077 0x27e06a87ab08e2)) (q (w 0xdb418c836f1559 0x9cc232848f0832 0x27c3a3874b0fc2 0x11ec06a830f0ea6) (w 0xec01a80090b36 0x64201ac03b03da 0x50423b8bd90776 0x173c59b81368077))))) (q (q (q (q (w 0x4240c780c9068a 0xdcc41782eb0206 0x1e7c1dd87310076 0x2b640a0847713ba) (w 0x7da01dc747006a 0x1d441138c3f08aa 0x139c004803b0e8a 0xee00a8041006a)) (q (w 0x11dc130890702a9 0x2b62f88c710282 0x3262bc82eb12d9 0x2b657084a90159) (w 0x296c1b6842909d1 0x2c0b5808d098a 0x2946b483e70142 0x1c0c11783ef0102))) (q (q (w 0x4ec29a867913e6 0x1a2402380510272 0x1d1c064801d03ba 0x242548ae1015a) (w 0x54020803b006a 0x20600f877a8077 0x23600a80230859 0x1d42050c3050e7d)) (q (w 0x2b600a80a589b2 0x199434f804b11dd 0x14c2025c6770cf6 0x2274278894b005a) (w 0x5ac12c85cf0ba2 0x77c0c6402d863a 0x36c404883d061e 0x13c2064c4a91756)))) (q (q (q (w 0xb042e7889d0a62 0xd2c009825d04b2 0x12a418e800100a2 0xb0456388068003) (w 0x65c000804b005a 0x2eac18e84a90192 0x6046859b0292 0xfd41cf807713f1)) (q (w 0x1ebc4a588e10b9a 0xea016cbab063a 0x601a80090002 0xee0ad8625188d) (w 0x12e0e681311951 0x1b2c082888f0312 0x16c0d9803b0642 0x95c2e789de80a3))) (q (q (w 0xa9462340778d96 0xae415f82210d3e 0x41401d807709f2 0x225443e837100b6) (w 0x1dc001888f0096 0x41401d80cd0366 0x16c00e805100b6 0x2400a859b0082)) (q (w 0xa2001c001006a 0x161409c8ceb1612 0x8c1e889ad0102 0x166c639846f06ca) (w 0x147c23283b900b6 0x21f41c9872306e2 0xb2011c015063a 0xc2cd802301aa)))))) (q (q (q (q (q (w 0x1bb400480350002 0xe26281668003 0x10fc1a483790c21 0xdf442a40098782) (w 0x29c0d140238be2 0x259428383d90942 0x21434640298ca6 0x6cc406402d9356)) (q (w 0xe340fc855d00b2 0x58463784e8806b 0xe34354802d006a 0xb618e8c7303fe) (w 0x614011805903f1 0x7fc1c6802d0006 0xf82001c31d18e6 0xae412b402388ee))) (q (q (w 0x28d41e2402d847a 0x11d4016868f0d1a 0x15d4011402d828e 0x7444fe87428047) (w 0xd63a580010e8a 0x1d1401dc5b30e85 0x14600080350097 0x14203bc0f90eb9)) (q (w 0xb2028c015085a 0x206068802d8046 0x2163808a5f049d 0x20406880230061) (w 0x8e0288a790ada 0x277419684410d55 0x278c0b481471352 0x5c3a484c5028e)))) (q (q (q (w 0x28543cf40318e9a 0x2d406080710742 0x1d341958031010a 0x14453c87430046) (w 0x8e00a80410002 0x1e7c1df898306e5 0xc60a089dd08ee 0x5400f80230e89)) (q (w 0xc465c802c8047 0x882016c0510046 0x34a45d081b7047a 0xde4207804f1886) (w 0x13145cd8d6913c2 0x5c3a481611452 0x8c016874d0e86 0x7c020800100a2))) (q (q (w 0xec26c4023802a 0x1d440008023002a 0x60c64686288047 0x343b1402d8af2) (w 0x35fc01a40318eaa 0xee00b874c806b 0x98421f8ae102a9 0x5044ee84770152)) (q (w 0x8c01a85f118e2 0x3a01ac0150082 0x35fc01a400f8f82 0x13e07c8744806b) (w 0x12e00080350095 0xfac131846500f9 0x1c0c1ce81030a6a 0x1463a387430e96))))) (q (q (q (q (w 0x1194067800f00b9 0x41409f853504c6 0x333c3a187030206 0x354028874701aa) (w 0xd4000804b199e 0x27ec43b8a6e806b 0x1d0a028c32b002e 0xf3a02ec001009e)) (q (w 0xe544ee843f0872 0x43a384250f3e 0x176011805d006a 0x1b5434680490cdd) (w 0x1f041fb82e305d6 0x30244988483001e 0x17401a802301aa 0x126329838e801f))) (q (q (w 0x16ac36c87530e06 0x584489874d01aa 0x1c2c02486de80bb 0x16ac01d87870f02) (w 0x1d0c02e80d5199e 0x8c01a800f0096 0x4e429f400f8002 0xfcc20a810308ca)) (q (w 0x2d943818457156a 0x3546678749128e 0x12c01a80230bde 0x358c0008743001e) (w 0x201a000c6ed0096 0x269c3e4400f8a76 0x8e11d84710596 0x211201ac2051595)))) (q (q (q (w 0xee00083f91386 0x12e3a580498e8a 0xd61ec848f0069 0x71201cc0990071) (w 0x31c358806d0042 0x408087f70c26 0x863a687310736 0x7c010890f0ea1)) (q (w 0x842010c0150096 0x184c02ec0a30216 0x1cc4036c39d00f2 0x40400a87f7009a) (w 0x8402589770002 0x419287528043 0xbf4072404d8e62 0x312418c84810692))) (q (q (w 0x8742fa85a30d12 0x14ec1e5895d0432 0x1d243a886d90e86 0x4043fb807300da) (w 0x5400f804d0e9a 0x402587470042 0x5d4000404d8e62 0x12c00f804d00db)) (q (w 0x34cc0e3404d802a 0x138467983af181a 0xe1c04c86130186 0xd415040718992) (w 0xe403840358ca6 0xe1c01a87528073 0x40e4811680e3 0x1c401c873080fb)))))))) (q (q (q (q (q (q (q (w 0x13400d87470042 0x86000804b081a 0x8201cc22d0001 0x54025801f00da) (w 0x4d435d80508043 0x86010874a809b 0x82028c6b71089 0x20f415d82c10046)) (q (w 0x5402b801f0ea2 0x11c404d402389ce 0x1d0c39883250e9a 0x8400080230ea6) (w 0x174398405789ce 0x1e408087f71196 0x40118057073a 0x2f0c011c0150082))) (q (q (w 0x11bc217873080af 0x1fdc27380210046 0x124000810100ae 0x1b2024c74b0047) (w 0x15e3a28015003e 0x300a02ec0b90001 0x183c3cd894b0b8e 0x2354221800914d2)) (q (w 0x1d2c18e805d0e06 0x36403e40098046 0x2cc2036c0010146 0x1c60008523021a) (w 0xbb4297822501d5 0x542f182810422 0x42c00040818046 0x9fc11c8080810b)))) (q (q (q (w 0x258c0bf8071010a 0x2038c06d099a 0xf2c5dc40818222 0xe0c40a874d05f2) (w 0x9fc10881bf0bba 0x2f40b780b307ca 0x1cc408087f7032a 0x1c43a480810216)) (q (w 0x1b64036882911aa 0x1d0c004874700e6 0x1d2c3a987f70e62 0x15c01180010202) (w 0x2600a801f0ea2 0x7c3a8847100c5 0x40518139002a 0x2354007874c80c7))) (q (q (w 0x18c3a38829009a 0x1cc43a883df0146 0x15c08087530fee 0x1e41a18015003e) (w 0x263a280010012 0x282007c731121e 0x54004800f12ee 0x26454a8742801f)) (q (w 0x33bc0d7404d8002 0xe343e6843d03fe 0x1d0c668831d0906 0x1b40a788d504ce) (w 0x1343a380010132 0x12600780090092 0x404c807900c5 0xf940be8400809b))))) (q (q (q (q (w 0x1d3419580bf0166 0x2641338483126a 0x13401080790036 0x402480230012) (w 0x5400f8751001e 0x5401e80098e8a 0x1aac0b2866a801f 0x15dc48280dd1012)) (q (w 0x1efc4d48bd9037a 0xba423b89b90152 0x1cc405c870313b6 0x3c01180010e96) (w 0x167c218874c8037 0xe43a8883d056e 0x6c02587310e8e 0x3e0078009081a))) (q (q (w 0x24007842b0001 0x88c26d85248037 0x2e417a831502ae 0x84412585930816) (w 0xeb40cc890117d2 0x2cbc47c80bd15aa 0xfe403e873d0a9e 0x540068023093e)) (q (w 0x400780f30132 0x23a400840218012 0x66421a81bf0422 0x26400a800d000a) (w 0x24000800f01e6 0x142318404800b 0x3c00480010332 0x2401180010e7a)))) (q (q (q (w 0xce42914005801e 0x400780f30046 0x843a380050012 0x3cc04c809d0036) (w 0x10340258001001e 0x5420680410012 0x8c43a540058012 0x1034020803b000a)) (q (w 0x42158009802a 0x1c0c5ec822a801f 0x2a421480b913b6 0x119400280010932) (w 0x343a5802d029a 0xfe456a8015000a 0x4597846501e6 0x14400787430012))) (q (q (w 0x24c3a380010012 0x17e415c81188013 0x9b440480dd0f66 0x1411d82e901c6) (w 0x23541288042801f 0x3cc14d805d000a 0x1d2a008c0010012 0x1adc17c87491452)) (q (w 0xa6c0028c3b04a2 0x1d44000800901e6 0x1c0c00787310022 0x54006875300ba) (w 0x2b4004c001108a 0x460048744801f 0x3a00dcd3d0001 0x2ff2010c7310072)))))) (q (q (q (q (q (w 0x1a242bd86d50ba2 0x129400180530d8a 0x143d182e3122e 0xb0c20783de8007) (w 0x6c0028001001e 0x7c42887508047 0x5400887470036 0x99c2418002805b)) (q (w 0x3c01180110042 0x445eb80228007 0x1d4a01cc01b0586 0x1fac25b40038006) (w 0xe41dc846504ae 0x1b6418e8059069a 0x8c01680050e96 0xa400d82c30022))) (q (q (w 0xc329811b0e92 0x103c01183430012 0x3c1618001005a 0xe3a680050036) (w 0x4400181290045 0x4f40024009802a 0x2314047800a8023 0x12e43198635091e)) (q (w 0x1d2c264810f07b6 0x47c07880bd0022 0x54c00d800f0586 0x166c00487530db2) (w 0x542f1802f0042 0x401180050006 0x3c1618363005a 0xb0c20787490036)))) (q (q (q (w 0x6002801b001e 0x226428740039026 0x426483090a16 0x21c4498834800b) (w 0x2600080f91652 0xe44199806706b9 0x3e0008309058a 0x1d0a008c0030dd9)) (q (w 0x27943a3400f801e 0x5600f8041024e 0x444980270e05 0x1d342b6845e8037) (w 0x5400d87470892 0x104008800f0ea2 0x3da007c751003e 0x6e39880158002))) (q (q (w 0x3e3a884d9001e 0x91407f839109c9 0x8600082090436 0x2dc03781b50ded) (w 0x4ac07c86f90de6 0xc26686fd0dde 0x27aa011c001001a 0x224c03d86dd033e)) (q (w 0x3e457f8309058a 0x29e43a180278002 0x8e00787510046 0x1334377847f02c5) (w 0x1b5a016c00107f2 0x287c03d80271a52 0xfe457f8309058a 0xc01687430002))))) (q (q (q (q (w 0x8e3a8800f0046 0x8c00789ef0021 0xb60008892804f 0x3c01180690021) (w 0x1cc40198746801f 0x2943a88027001e 0x401582a6801f 0x148422c835c8047)) (q (w 0x418482c50666 0xbe07a846a804f 0x8c007c00f0e9d 0x223c01387428067) (w 0x90c00088931152 0xcc3a88011001e 0x13940cc82c48067 0xac07f82450412))) (q (q (w 0x71201cc00106fe 0x1f141a6817f008e 0xdfc0158b408077 0x81c258403d8002) (w 0x22e2021c00114ee 0x2cec07083110766 0x19242a8851b0ebe 0x4015846c808f)) (q (w 0xa6410684e48093 0x3fc122820901f6 0x12e000837f0056 0x11bc394831d1109) (w 0x13442b8788809b 0x18842378115028e 0x13408e8776809b 0x224c024804b0e86)))) (q (q (q (w 0x4400c8003007a 0x3c02180330e8a 0x291a026c0010ea2 0x8cc38040518002) (w 0xc24287802d0772 0x11bc23380010e66 0x4b2029c00112c2 0x14c692852103d2)) (q (w 0x423784cd12c2 0x36c33686e080a7 0x119c46d873b01be 0x1d6c18485210a1e) (w 0x14e000801900a6 0x37c0c389190db9 0x143c23388db0e6e 0x1d5c3ba83090a42))) (q (q (w 0x10c00c80530eee 0x222413e40538002 0x64026805100a6 0x10c01987450022) (w 0x1e3a026c751001e 0x11c3b1829711da 0x5c32a851b007a 0x357a01ec0010032)) (q (w 0x4015837f0092 0x252461586e4808f 0x143c46d87ed01be 0x1d0c00083090a42) (w 0x11e023803d030e 0x148423387ed0e81 0x25c39940518002 0x14600080510ec6))))))) (q (q (q (q (q (q (w 0x1d6c3c7864912fd 0x11e00c8051008e 0x1e5401dc3c70075 0x3fc015837f104e) (w 0x418e803d0b16 0x209c0258740807b 0x2224000802b06fe 0x1340238003007a)) (q (w 0xcc3a287510022 0xac10b403d801e 0x192404b87370b16 0x11c021803d0efa) (w 0x1d143a88011009a 0xf6000800f0066 0x1dd43248889041d 0x134023803d0f1e))) (q (q (w 0x1d143a880430022 0x3e019800f0032 0xce4a38b650a1d 0xf600083090722) (w 0x1043a389e50021 0x11e27e874c8087 0x1d1c0088a130085 0x12e03b876a8087)) (q (w 0xe340fc404d89fa 0xc4c242847d09d6 0x11243d2845f0cce 0x127c26680410e8a) (w 0x3c0088043009a 0x14600080c4809b 0x14e27e803d0eb9 0x224c67c81210e05)))) (q (q (q (w 0x2ac29c893d18a6 0x3fc00780af0e96 0x15643a540578002 0x15c3a980350ca6) (w 0x1343a680530706 0x3a01ac0430022 0x1040f2849f083a 0x330c5fc81e2809b)) (q (w 0x2d8c43983f50ade 0x4944a582d310ca 0x17c36c4053863a 0x249c0f5819d0386) (w 0x2dc17c856702ee 0xe1c05583cd070a 0x3fc00786070992 0x1d2a02bc0010b36))) (q (q (w 0x106c041405380a6 0x252c4328b6307ea 0x1d2c06d831d1756 0x36c3a1805700a6) (w 0x127c01a803d009a 0x4400784cd0086 0xf600080b6806b 0x1c3201ac0350e9d)) (q (w 0x160416840439126 0x13600085070efa 0x1a42029cc290eb5 0x250c60d81b303b2) (w 0xc0202bc05b030e 0x4c1bb816d0c46 0x306c02b80911436 0x17c402d81871286))))) (q (q (q (q (w 0x11c44780430002 0x4e00084cd001e 0x4c04a81870315 0x102009c04700b6) (w 0x4c0a2874b00ae 0x1d1a009c047111e 0x1044f2874500ea 0x69c02940138026)) (q (w 0x4c4f280d3083a 0x1a8c06b4043801e 0xe642e7868504de 0x140c27984ef0a86) (w 0x1edc2b682e105ce 0x4c0218769030e 0x2a021c041001e 0x14435280b709ea))) (q (q (w 0x244f2875711e2 0x166c007860707f2 0x431080430026 0x181c00287548013) (w 0x10c00780130b36 0xd40048011006a 0x2dc0bb40098022 0x263400686db06b6)) (q (w 0x142c0ac87531132 0x2401883091b06 0x166c30380430992 0xd400780110026) (w 0xa6c12440098002 0x16c00e40139092 0xd4004800f003b 0x286a004c0410022)))) (q (q (q (w 0x78c508837506ee 0x22021c5f1127a 0x27c02340539786 0x1d4a02bc0110012) (w 0x1d34206804d0052 0x11c2c5874b0686 0x44004803500ae 0x4cc138402980a6)) (q (w 0x11e06d81871712 0x11c3a580050e85 0x242cd800f0c0e 0x304401a80290022) (w 0x1d3c01a80110012 0xf5c37640058e62 0x288423480428013 0xa6000805b067a))) (q (q (w 0xd63aa8ccf0e09 0x7040e281e7006d 0xde00081990436 0x1c3a021c0150e89) (w 0x79c13d4047999e 0xc7455b86d30a4a 0x66410d82450e1a 0x10c0238ccf0002)) (q (w 0x6640108893006a 0xdc1c180ef002a 0x824062803d0016 0x1d0a010c00101fe) (w 0x10743b4403581f2 0x12c077800f006a 0x29fc00740378002 0x125a021c7030082)))))) (q (q (q (q (q (w 0x1d5a023c7450002 0x10c0238031006e 0xa4020403189fa 0x23ea014c4cd0886) (w 0x1d143a3801300a2 0x4c54980288027 0x3c01680310e06 0x1600880050042)) (q (w 0x44009c02d1251 0x163a780050043 0x6e43a140238046 0x216a014c005004e) (w 0x14401381bb0492 0xa43a34027800a 0x1cc40118011004e 0x148401940278e8a))) (q (q (w 0xa600080050612 0x22642ed8b1f0815 0xc24290850f0772 0x4002800f0c0e) (w 0x141ea86ec8063 0x240738d128067 0x14013832f0066 0x138c03f874a8013)) (q (w 0x2406d80190056 0xce0008005004e 0xca01bc58b0e95 0x1400c80170da2) (w 0x1d0a00bc0270012 0x1d32019c0050092 0x24019831d0076 0xdfc0158017004e)))) (q (q (q (w 0xcbc000800501fe 0x3b40184033800a 0x242c587430002 0x260198017004e) (w 0x1d2a00bc8ff0009 0x2600280190012 0x233c17b890f0ea5 0x4002800f0dda)) (q (w 0xa43a3400f8e8e 0x3c2c580298e86 0x1d2c0048023004e 0x2639880050032) (w 0x240f4851b0bd5 0x12007c001000a 0x91401740238072 0x8c3a2800103d2))) (q (q (w 0x40028009018a 0x7a400b8742804f 0x4200bc001000a 0x8c01380171112) (w 0x1a0c01440178012 0x3c3a68027065e 0x1d1a007c005002e 0x2400b800f05b6)) (q (w 0x2a002c001000a 0x2ea004c06100d6 0x4103400f8002 0x8e0008244802f) (w 0x2342013c0010511 0x414c40298002 0xc600086bc805f 0xe8a019c0010161))))) (q (q (q (q (w 0x420940398002 0x10600083528077 0x7a2021c00104bd 0x419a40478002) (w 0xae000802a8097 0xdea026c00105b5 0x40b840538002 0x444f287308003)) (q (w 0x14400540578e8e 0xc43764059807a 0x1d1c3a28003002a 0x144235405780ae) (w 0x1d22011c0f50046 0x10b43a74051800a 0x17e016870280bb 0x15e02b8d7f0021))) (q (q (w 0x1d1a014c5270051 0x13540f1405780ae 0x18634486ab02ba 0x26ca031c2f31019) (w 0x15c67587e30272 0x18c26340678022 0x8042e78241133e 0x199c4b8848508fa)) (q (w 0x17c4028845f0f4a 0x6a031c0670022 0xd43f18139111e 0x6a01ac05719d6) (w 0xd40278743003a 0x1d14031801100ae 0x196c01c401b8e9a 0x11ec4e48154803b)))) (q (q (q (w 0x7fc4cf801b0906 0x1442f884c505e6 0x12940e940358036 0x120c5ea8aa11392) (w 0x17344cf40398036 0x6c01a8c090072 0x4400d805d00a2 0xe602b803f006b)) (q (w 0x1d0a014c0290dd9 0x6c028802912c6 0xe401a832f030e 0x19401a40298e62) (w 0x6401b403f80ae 0xdc0898886806f 0x6c01f874300b6 0xa401c8057006a))) (q (q (w 0x1d3402b8035003a 0x26841c5890c8037 0x3c020800b16de 0x4019803b005e) (w 0x6021805701e6 0x2e02380230029 0x42000c0010dd9 0x1cc400d856d08be)) (q (w 0x15c0f28010801f 0x43a8400f801e 0x1d1455c80588003 0x15b426284ed062e) (w 0x6ac028801b001e 0x1d1400780010202 0xaf402f400180ae 0x400d8749001f))))))))) (q (q (q (q (q (w 0x562168001800a 0x5400d800f00a1 0x564878000801f 0xed40d280fd0089) (w 0xdb41a88355039e 0xc0c2f28aef096e 0x7bc49687bd16ca 0x195c00b805902f6)) (q (w 0x6c2cd829d0032 0x15c22a8001081a 0xac53b4001800a 0x3c02b87510e9e) (w 0x200bc731002a 0x1d443a78a770006 0x5400b800f00ae 0x3c3a740018e62))) (q (q (w 0x11c0918056801f 0x9a00ac001001e 0x3c4e682b717ee 0x6c3a4853b0002) (w 0x643a58005002a 0x3e3a98001801e 0x3c00680210e89 0x5e02480158e9e)) (q (w 0x5401587df0bd1 0x22a43c2401b8002 0xb438180030dda 0x1d3400b87430036) (w 0x54015875309c6 0x1d4c17b80010e8e 0xe00080150056 0x440018d7f0061)))) (q (q (q (w 0xc400140178e8e 0x7602a8b328037 0x4407c80130e89 0x182009c743002e) (w 0xc642e485cd18c2 0x106420a8c3705be 0x11c40c0802516d2 0xc074850101ce)) (q (w 0x1d1c3a2801f0ea2 0x143a48731001a 0x1d3c02986ec803f 0x7e0078013003e) (w 0x343a2809f0e8d 0x1d1c04f801a8043 0x1d3a00fc013003e 0x2243a7400b8016))) (q (q (w 0x44010800b0e8a 0x1d34009800f003e 0x16c04581048017 0x3c0018101000e) (w 0x1e008800b0026 0x16c00688210e89 0x3c026874f0006 0x2c0098011000e)) (q (w 0x19441d885e4800f 0x2e00180050032 0x1d1400d87470b66 0x54003859b0ea6) (w 0x1b62006c0010022 0x36001800d003a 0x1d244738317136d 0x3400480190e96))))) (q (q (w 0x1bb4328844b0272 0x2c01e804d0e62 0x5c3a980150096 0x1400180070b36) (w 0x1aec1e940038002 0xc181840906da 0x5c32881930016 0x54003859b0ea6)) (w 0x2 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := Z1042
  have u85 := Z1043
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
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742961 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1142 21),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨Z284,(R Z1392 u123 123),(R u15 Z2400 15),Z3505⟩,⟨Z565,(R (R Z1737 u33 33) u42 42),(R Z2644 u123 123),Z3945⟩,⟨Z941,(R u101 Z1934 101),Z2837,Z4144⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R Z1206 u32 32),(R (R Z2219 u108 108) u123 123),Z3211⟩,⟨Z404,Z1447,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3641⟩,⟨Z687,Z1775,Z2687,Z4032⟩,⟨Z982,(R u37 Z1974 37),Z2875,Z982⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1248 57),Z2344,(R Z3259 u123 123)⟩,⟨(R u106 (R u74 Z503 74) 106),Z1518,(R Z2487 u108 108),Z3816⟩,⟨(R u15 Z784 15),(R Z1817 u97 97),Z2767,Z4064⟩,⟨Z1037,Z2022,Z2909,Z1037⟩⟩,⟨⟨Z174,(R u74 Z1328 74),(R u106 Z2374 106),(R Z3315 u96 96)⟩,⟨Z528,Z1566,(R Z2591 u122 122),Z3911⟩,⟨Z898,(R Z1870 u108 108),Z2798,Z4112⟩,⟨(R u21 Z1083 21),Z2050,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1158 85),(R u106 (R u74 Z2161 74) 106),Z3178⟩,⟨(R Z298 u69 69),Z1424,Z2411,Z3521⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R u106 Z1752 106),Z2675,Z3952⟩,⟨Z946,(R u101 Z1939 101),Z2841,Z4150⟩⟩,⟨⟨(R u1 Z91 1),Z1220,Z2276,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u74 (R u65 Z434 65) 74),(R u85 Z1475 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨Z700,(R Z1788 u33 33),Z2691,Z4041⟩,⟨Z989,(R u101 Z1987 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z989⟩⟩,⟨⟨Z149,(R u121 Z1271 121),(R Z2354 u42 42),Z3291⟩,⟨Z512,(R Z1524 u32 32),(R u121 Z2516 121),Z3825⟩,⟨Z792,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2771,(R (R Z4071 u32 32) u96 96)⟩,⟨(R u21 Z1046 21),Z2029,(R u57 Z2924 57),(R u21 Z1046 21)⟩⟩,⟨⟨Z179,Z1358,Z2385,Z3319⟩,⟨Z532,(R u15 Z1572 15),Z2610,Z3923⟩,⟨Z903,(R u101 Z1891 101),(R Z2804 u117 117),Z4126⟩,⟨(R u85 Z1105 85),Z2054,(R (R (R Z3101 u108 108) u122 122) u123 123),(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1170 85),Z2185,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z373,Z1435,Z2420,Z3545⟩,⟨(R u74 Z602 74),(R u106 Z1756 106),Z2679,Z3958⟩,⟨(R Z959 u17 17),Z1958,Z2851,Z4162⟩⟩,⟨⟨(R u1 Z104 1),(R Z1229 u96 96),(R u101 Z2311 101),Z3239⟩,⟨(R u74 Z488 74),(R u85 Z1490 85),Z2469,Z3670⟩,⟨(R u15 Z731 15),Z1799,Z2696,(R (R Z4050 u32 32) u96 96)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1997 101),Z2893,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z156,Z1288,(R u106 Z2362 106),Z3296⟩,⟨(R u15 Z517 15),Z1545,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3895⟩,⟨Z818,Z1847,Z2790,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u85 Z1062 85),Z2035,(R u57 Z2928 57),(R u85 Z1062 85)⟩⟩,⟨⟨Z183,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u15 Z2389 15),Z3327⟩,⟨Z547,(R (R Z1600 u79 79) u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3930⟩,⟨Z924,(R u37 Z1906 37),Z2813,Z4132⟩,⟨(R u85 Z1109 85),Z2061,(R u57 Z3106 57),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1192,(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨Z400,(R Z1442 u96 96),(R Z2432 u79 79),Z3613⟩,⟨(R u15 Z621 15),Z1770,Z2683,Z4024⟩,⟨Z970,(R u37 Z1969 37),(R Z2858 u117 117),Z4166⟩⟩,⟨⟨(R u65 Z118 65),Z1235,Z2332,Z3247⟩,⟨(R u106 (R u74 Z498 74) 106),Z1506,(R Z2483 u108 108),Z3756⟩,⟨Z777,Z1810,Z2753,Z4057⟩,⟨Z1023,Z2011,Z2901,Z1023⟩⟩,⟨⟨Z160,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2369,Z3304⟩,⟨Z521,(R Z1550 u96 96),Z2580,(R (R Z3903 u32 32) u96 96)⟩,⟨Z883,(R Z1866 u108 108),Z2794,Z4106⟩,⟨(R u21 Z1077 21),Z2045,(R u121 Z2941 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z187,Z1375,Z2394,Z3491⟩,⟨(R Z559 u79 79),Z1712,Z2636,Z3936⟩,⟨(R Z930 u81 81),(R u37 Z1911 37),Z2824,Z4138⟩,⟨(R u21 Z1130 21),(R u121 (R u106 Z2093 106) 121),(R u57 Z3118 57),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1144 21),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨Z285,(R Z1393 u123 123),(R u15 Z2401 15),Z3506⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),(R u106 Z1749 106),(R Z2645 u123 123),(R (R Z3946 u32 32) u96 96)⟩,⟨Z943,(R u101 Z1936 101),Z2838,Z4145⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),Z1214,(R (R Z2220 u108 108) u123 123),Z3225⟩,⟨Z405,(R u21 Z1449 21),(R (R Z2457 u44 44) u176 176),Z3644⟩,⟨(R (R Z692 u10 10) u142 142),Z1782,Z2688,Z4033⟩,⟨(R Z983 u81 81),(R Z1983 u167 167),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1251 57),Z2345,(R Z3260 u123 123)⟩,⟨(R u106 (R u74 Z504 74) 106),Z1519,Z2488,Z3820⟩,⟨(R u15 Z786 15),Z1818,Z2768,(R (R Z4067 u32 32) u96 96)⟩,⟨Z1038,Z2023,Z2910,Z1038⟩⟩,⟨⟨Z175,(R u74 Z1331 74),Z2379,(R Z3316 u96 96)⟩,⟨(R u15 Z529 15),(R u15 Z1569 15),(R Z2592 u122 122),Z3916⟩,⟨Z899,(R u37 Z1875 37),Z2799,Z4113⟩,⟨(R u21 Z1085 21),Z2051,Z3052,(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1159 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z332,Z1428,Z2413,Z3522⟩,⟨(R u74 Z592 74),(R u106 Z1753 106),Z2676,Z3953⟩,⟨Z954,(R u101 Z1940 101),Z2842,Z4151⟩⟩,⟨⟨(R u1 Z92 1),Z1221,(R u37 Z2278 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u74 (R u65 Z437 65) 74),(R u85 Z1478 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u74 Z709 74),Z1796,Z2692,Z4043⟩,⟨Z990,(R u101 Z1988 101),Z2886,Z990⟩⟩,⟨⟨Z150,(R u121 Z1274 121),(R u106 Z2356 106),Z3292⟩,⟨(R u15 Z513 15),Z1533,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3854⟩,⟨Z795,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2776 u53 53),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u21 Z1050 21),Z2030,(R u57 Z2925 57),(R u21 Z1050 21)⟩⟩,⟨⟨Z180,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u15 Z2386 15),Z3321⟩,⟨Z541,(R u15 Z1573 15),Z2613,Z3924⟩,⟨(R Z906 u17 17),(R u101 Z1895 101),Z2806,Z4129⟩,⟨(R u85 Z1106 85),Z2055,(R (R (R Z3102 u108 108) u122 122) u123 123),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1180,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3187⟩,⟨Z389,Z1436,Z2425,Z3598⟩,⟨(R u74 Z603 74),(R u106 Z1758 106),Z2680,Z3959⟩,⟨(R Z962 u17 17),(R u37 Z1959 37),(R Z2853 u117 117),Z4163⟩⟩,⟨⟨(R u65 Z115 65),(R Z1232 u96 96),(R u101 Z2316 101),Z3240⟩,⟨(R u106 (R u74 Z489 74) 106),(R u85 Z1493 85),Z2471,Z3689⟩,⟨(R u15 Z734 15),Z1800,Z2697,Z4053⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1998 101),Z2896,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z157,Z1293,(R u106 Z2366 106),Z3298⟩,⟨(R u15 Z518 15),Z1546,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3896⟩,⟨Z821,Z1851,Z2791,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u85 Z1066 85),Z2042,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1066 85)⟩⟩,⟨⟨Z184,Z1368,Z2390,Z3328⟩,⟨Z548,(R (R Z1602 u79 79) u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3931⟩,⟨Z925,(R u37 Z1907 37),Z2814,Z4133⟩,⟨(R u85 Z1111 85),Z2064,(R u57 Z3111 57),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z1195,Z2211,(R Z3207 u122 122)⟩,⟨Z401,(R Z1443 u96 96),(R Z2433 u79 79),Z3632⟩,⟨(R (R Z665 u69 69) u79 79),Z1771,Z2684,Z4025⟩,⟨Z971,(R u37 Z1970 37),Z2859,Z971⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1239 57),Z2333,Z3251⟩,⟨(R u74 Z499 74),Z1507,(R Z2484 u108 108),Z3773⟩,⟨(R u15 Z778 15),Z1811,Z2764,Z4058⟩,⟨Z1027,Z2016,Z2906,Z1027⟩⟩,⟨⟨Z161,(R (R (R Z1313 u10 10) u58 58) u154 154),Z2371,Z3307⟩,⟨Z522,(R Z1552 u96 96),Z2583,Z3908⟩,⟨Z894,Z1867,Z2795,Z4107⟩,⟨(R u21 Z1078 21),Z2046,(R u121 Z2942 121),(R u21 Z1078 21)⟩⟩,⟨⟨Z188,(R Z1389 u123 123),(R u15 Z2395 15),Z3495⟩,⟨(R Z560 u79 79),Z1724,Z2639,Z3938⟩,⟨(R Z932 u81 81),(R u37 Z1913 37),(R Z2829 u53 53),Z4139⟩,⟨(R u21 Z1131 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z3132 121),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1156 85),(R u106 (R u74 Z2150 74) 106),(R Z3155 u117 117)⟩,⟨Z287,Z1422,(R u15 Z2402 15),Z3517⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1750,(R Z2646 u123 123),Z3949⟩,⟨Z944,(R u101 Z1937 101),Z2839,Z4146⟩⟩,⟨⟨(R u65 Z71 65),Z1215,(R (R Z2221 u108 108) u123 123),Z3227⟩,⟨Z406,(R u21 Z1452 21),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨(R (R Z694 u10 10) u142 142),Z1785,Z2689,(R (R Z4035 u32 32) u96 96)⟩,⟨(R Z984 u81 81),(R u101 Z1985 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z984 u81 81)⟩⟩,⟨⟨Z139,(R u121 Z1265 121),Z2349,(R Z3262 u123 123)⟩,⟨(R u106 (R u74 Z505 74) 106),Z1520,(R u57 Z2490 57),Z3821⟩,⟨Z788,Z1825,Z2769,(R (R Z4069 u32 32) u96 96)⟩,⟨Z1039,Z2025,Z2911,Z1039⟩⟩,⟨⟨Z176,(R Z1336 u122 122),Z2382,Z3317⟩,⟨(R u15 Z530 15),(R u15 Z1570 15),(R Z2593 u122 122),Z3917⟩,⟨Z900,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2802 u117 117),Z4124⟩,⟨(R u85 Z1103 85),Z2052,(R (R (R Z3099 u108 108) u122 122) u123 123),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),Z2170,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z333,Z1429,Z2414,Z3524⟩,⟨Z596,Z1754,Z2677,Z3954⟩,⟨Z956,(R u101 Z1941 101),Z2849,Z4152⟩⟩,⟨⟨(R u1 Z102 1),Z1224,(R u101 Z2304 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u74 (R u65 Z440 65) 74),(R u85 Z1481 85),Z2464,Z3666⟩,⟨(R u74 Z715 74),Z1797,Z2693,Z4046⟩,⟨Z992,(R u101 Z1995 101),Z2887,Z992⟩⟩,⟨⟨Z151,(R u121 Z1277 121),Z2358,Z3293⟩,⟨Z515,Z1536,Z2541,Z3866⟩,⟨Z814,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2777 u53 53),(R (R Z4075 u32 32) u96 96)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2031,(R u57 Z2926 57),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z181,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2387,Z3322⟩,⟨Z542,Z1592,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3925 u32 32) u96 96)⟩,⟨(R Z908 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2811,Z4130⟩,⟨(R u85 Z1107 85),Z2056,(R (R Z3104 u108 108) u122 122),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1182,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3204⟩,⟨Z396,Z1440,(R Z2430 u79 79),Z3602⟩,⟨(R u74 Z605 74),(R Z1761 u97 97),Z2681,Z3960⟩,⟨Z967,(R u37 Z1960 37),(R Z2855 u117 117),Z4164⟩⟩,⟨⟨(R u65 Z116 65),(R Z1233 u96 96),Z2325,Z3245⟩,⟨(R u106 (R u74 Z492 74) 106),Z1496,Z2477,Z3742⟩,⟨(R u15 Z736 15),Z1801,Z2698,Z4055⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1999 101),Z2899,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z158,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3301⟩,⟨(R u15 Z519 15),(R Z1547 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3901⟩,⟨(R (R Z824 u79 79) u96 96),Z1860,Z2792,Z4104⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2043,(R u121 Z2939 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z185,Z1369,(R u15 Z2391 15),Z3351⟩,⟨Z554,(R (R Z1603 u79 79) u96 96),Z2626,Z3932⟩,⟨Z927,(R u37 Z1908 37),Z2815,Z4134⟩,⟨(R u85 Z1112 85),(R u57 Z2076 57),(R u57 Z3112 57),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1198,Z2214,(R Z3209 u122 122)⟩,⟨Z402,(R Z1445 u96 96),(R Z2434 u79 79),Z3635⟩,⟨(R (R Z666 u69 69) u79 79),Z1773,Z2685,Z4030⟩,⟨Z972,(R u37 Z1971 37),Z2862,Z972⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1242 57),Z2339,Z3252⟩,⟨(R u106 (R u74 Z500 74) 106),Z1510,Z2485,Z3774⟩,⟨(R u15 Z781 15),(R Z1813 u97 97),Z2765,Z4061⟩,⟨Z1029,Z2017,Z2907,Z1029⟩⟩,⟨⟨Z164,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u106 Z2372 106),(R Z3312 u96 96)⟩,⟨(R u15 Z524 15),Z1553,(R Z2588 u122 122),Z3909⟩,⟨Z896,(R Z1868 u108 108),Z2796,Z4110⟩,⟨(R u21 Z1080 21),Z2048,(R u121 Z2943 121),(R u21 Z1080 21)⟩⟩,⟨⟨Z191,(R Z1390 u123 123),(R u15 Z2398 15),Z3500⟩,⟨(R Z561 u79 79),Z1728,(R Z2641 u123 123),Z3939⟩,⟨(R Z934 u81 81),(R u101 Z1932 101),(R Z2830 u53 53),Z4140⟩,⟨(R u21 Z1133 21),(R u121 (R u106 Z2100 106) 121),(R u121 Z3137 121),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1157 85),(R u106 (R u74 Z2152 74) 106),Z3158⟩,⟨Z288,Z1423,Z2409,Z3519⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1751,Z2674,Z3951⟩,⟨Z945,(R u101 Z1938 101),Z2840,Z4147⟩⟩,⟨⟨Z88,Z1218,(R Z2222 u123 123),Z3231⟩,⟨(R u1 Z420 1),(R Z1470 u157 157),(R (R Z2459 u64 64) u176 176),Z3661⟩,⟨(R u74 Z698 74),(R Z1787 u33 33),Z2690,Z4038⟩,⟨(R Z985 u81 81),(R u101 Z1986 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z985 u81 81)⟩⟩,⟨⟨Z141,(R u121 Z1268 121),(R Z2351 u42 42),(R Z3263 u123 123)⟩,⟨(R u74 Z506 74),(R Z1521 u32 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3823⟩,⟨Z790,Z1831,Z2770,(R (R Z4070 u32 32) u96 96)⟩,⟨Z1040,Z2028,(R u57 Z2923 57),Z1040⟩⟩,⟨⟨Z177,Z1341,Z2383,Z3318⟩,⟨(R u15 Z531 15),Z1571,Z2594,Z3918⟩,⟨Z901,(R u101 Z1889 101),(R Z2803 u117 117),Z4125⟩,⟨(R u85 Z1104 85),Z2053,(R (R Z3100 u122 122) u123 123),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1168 85),Z2183,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z352 u69 69) u79 79),Z1430,Z2416,Z3525⟩,⟨Z597,(R u106 Z1755 106),Z2678,Z3957⟩,⟨(R Z957 u17 17),Z1957,Z2850,Z4153⟩⟩,⟨⟨(R u1 Z103 1),Z1227,(R u101 Z2310 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u74 Z486 74),(R u85 Z1488 85),Z2465,Z3668⟩,⟨(R u15 Z730 15),Z1798,Z2694,Z4049⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1996 101),Z2888,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z155,(R Z1282 u81 81),(R u106 Z2361 106),Z3295⟩,⟨Z516,Z1544,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3868⟩,⟨Z816,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2778 u53 53),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u85 Z1060 85),Z2034,(R u57 Z2927 57),(R u85 Z1060 85)⟩⟩,⟨⟨Z182,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2388,Z3325⟩,⟨Z546,Z1597,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3928⟩,⟨Z922,Z1905,Z2812,Z4131⟩,⟨(R u85 Z1108 85),Z2057,Z3105,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1189,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3205 u122 122)⟩,⟨Z399,(R Z1441 u96 96),(R Z2431 u79 79),Z3603⟩,⟨(R Z616 u108 108),Z1765,Z2682,(R (R Z4019 u32 32) u96 96)⟩,⟨Z969,(R u37 Z1961 37),(R Z2856 u117 117),Z4165⟩⟩,⟨⟨(R u65 Z117 65),(R Z1234 u96 96),Z2329,Z3246⟩,⟨(R u106 (R u74 Z495 74) 106),Z1500,(R Z2482 u108 108),Z3746⟩,⟨(R u15 Z743 15),Z1808,Z2699,Z4056⟩,⟨Z1018,(R u101 Z2000 101),Z2900,Z1018⟩⟩,⟨⟨Z159,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u106 Z2368 106),Z3302⟩,⟨Z520,(R Z1549 u96 96),Z2579,Z3902⟩,⟨(R (R Z827 u79 79) u96 96),(R Z1865 u108 108),Z2793,Z4105⟩,⟨Z1076,Z2044,(R u121 Z2940 121),Z1076⟩⟩,⟨⟨Z186,Z1373,(R u15 Z2392 15),Z3488⟩,⟨Z558,(R (R Z1604 u79 79) u96 96),Z2630,Z3933⟩,⟨Z929,(R u37 Z1910 37),Z2823,Z4137⟩,⟨Z1129,(R u57 Z2080 57),(R u57 Z3117 57),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1201,(R (R Z2217 u108 108) u123 123),(R Z3210 u122 122)⟩,⟨Z403,(R Z1446 u96 96),Z2435,Z3639⟩,⟨Z671,Z1774,Z2686,Z4031⟩,⟨Z980,(R u37 Z1972 37),Z2869,Z980⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1245 57),Z2343,(R Z3258 u123 123)⟩,⟨(R u106 (R u74 Z501 74) 106),Z1517,(R Z2486 u108 108),Z3810⟩,⟨(R u15 Z782 15),(R Z1814 u97 97),Z2766,Z4063⟩,⟨Z1036,Z2019,Z2908,Z1036⟩⟩,⟨⟨Z173,(R u74 Z1326 74),(R u106 Z2373 106),(R Z3314 u96 96)⟩,⟨(R u15 Z525 15),(R u15 Z1565 15),(R Z2589 u122 122),Z3910⟩,⟨Z897,(R Z1869 u108 108),Z2797,Z4111⟩,⟨(R u21 Z1081 21),Z2049,(R u121 Z2944 121),(R u21 Z1081 21)⟩⟩,⟨⟨Z264,(R Z1391 u123 123),Z2399,Z3501⟩,⟨(R Z563 u79 79),(R (R Z1734 u33 33) u42 42),(R Z2642 u123 123),Z3943⟩,⟨Z936,(R u101 Z1933 101),(R Z2832 u53 53),Z4141⟩,⟨(R u21 Z1140 21),(R u121 Z2102 121),(R u121 Z3138 121),(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
