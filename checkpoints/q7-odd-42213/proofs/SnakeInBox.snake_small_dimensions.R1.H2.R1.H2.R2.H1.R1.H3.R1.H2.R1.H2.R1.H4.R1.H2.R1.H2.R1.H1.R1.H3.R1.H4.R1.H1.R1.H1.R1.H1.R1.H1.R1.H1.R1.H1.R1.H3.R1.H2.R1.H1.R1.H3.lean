import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2753257 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040452263) (lf 999917878962077846) (lf 3227955)) (node (lf 7674638256168252850316) (lf 35738222026805) (lf 69825364418639) (lf 126453501706256)) (node (lf 1286173) (lf 35738289045536) (lf 128108608659625) (lf 117659958689846)) (node (lf 56628540137479) (lf 15906513101) (lf 68727664902236) (lf 56628540137479))) (node (node (lf 11074183301) (lf 97318524493969) (lf 6376087635) (lf 3195211)) (node (lf 99516339658901) (lf 95507501207548606221221916) (lf 53332622934048) (lf 138548666662936)) (node (lf 53330676293661) (lf 6778560517) (lf 16980484269) (lf 123159530176596)) (node (lf 468396903785332744) (lf 4058707078566841466894) (lf 69827176415294) (lf 468396903785332744))) (node (node (lf 22541666164743) (lf 3691405331) (lf 68725987057741) (lf 3211615)) (node (lf 47832446984199) (lf 139100905971885) (lf 486445941139456036) (lf 1474612)) (node (lf 123708011454617) (lf 12027736550504854511622) (lf 130857723101360) (lf 139653010145376)) (node (lf 483375) (lf 14027448465) (lf 3178765) (lf 483375))) (node (node (lf 84122371432581) (lf 34638307581975) (lf 139103322218709) (lf 3285391)) (node (lf 119307817394327) (lf 11732696719620923932718) (lf 495453140528414758) (lf 125355600674856)) (node (lf 99517145063557) (lf 57179973910536) (lf 2089143) (lf 99517145063557)) (node (lf 12684992653) (lf 121510599237829) (lf 3309861) (lf 12684992653)))) (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 136904298930389) (lf 3326269)) (node (lf 1812127763) (lf 68723570860085) (lf 140202833862875) (lf 85772107743256)) (node (lf 270233571774644236) (lf 869299194305052832) (lf 15638241449) (lf 136351656640566)) (node (lf 100617059377319) (lf 15906611405) (lf 139104127525053) (lf 100617059377319))) (node (node (lf 1543577607) (lf 106114751766697) (lf 14832853147) (lf 3342667)) (node (lf 117110136316053) (lf 106115557187741) (lf 1013431976714764448) (lf 98966515908636)) (node (lf 53330676293649) (lf 125908377247941) (lf 69826438291503) (lf 138552693194836)) (node (lf 128104447402149) (lf 16040845519) (lf 3162371) (lf 128104447402149))) (node (node (lf 1140924421) (lf 32988906012708) (lf 51132995575837) (lf 3162467)) (node (lf 100615582834835) (lf 9298023808194401632412) (lf 130307766132901) (lf 1753174)) (node (lf 1351717) (lf 126457663250566) (lf 1007699) (lf 136354877866086)) (node (lf 1532079) (lf 5839167571) (lf 3293463) (lf 1532079))) (node (node (lf 756683911430455428) (lf 34088551759894) (lf 139103322218653) (lf 3187075)) (node (lf 7969714099905612644488) (lf 140200686117051) (lf 1908841) (lf 139649252048936)) (node (lf 125906229436549) (lf 181425459019852) (lf 2039929) (lf 125906229436549)) (node (lf 4228259887) (lf 120960776315028) (lf 3309863) (lf 4228259887)))) (node (node (node (lf 2483101701) (lf 35737416622097) (lf 1117015867454570708) (lf 3326271)) (node (lf 10134659219) (lf 68723839311925) (lf 1008928926708973774) (lf 100065759117336)) (node (lf 103914386137229) (lf 106115624206496) (lf 1941613) (lf 117660629778496)) (node (lf 127005875314855) (lf 6376005711) (lf 139104060407996) (lf 127005875314855))) (node (node (lf 4764917767) (lf 106114751733905) (lf 68725987057755) (lf 3277139)) (node (lf 7822122132367603810436) (lf 139100906021021) (lf 6913040483) (lf 117658213859356)) (node (lf 88521223381137) (lf 1630279) (lf 16040911023) (lf 126458199326806)) (node (lf 792726454291169416) (lf 6510223439) (lf 3227907) (lf 792726454291169416))) (node (node (lf 22541666230281) (lf 103915996881045) (lf 105181121531399715726917660) (lf 3178861)) (node (lf 118209782161559) (lf 69823350956091) (lf 127558718357668) (lf 2031736)) (node (lf 55528894308389) (lf 4765294601) (lf 679987) (lf 139654889193596)) (node (lf 7315267629) (lf 5839151123) (lf 3326235) (lf 7315267629))) (node (node (lf 113809185431687) (lf 8254890043) (lf 9298167940976811278492) (lf 83572547584016)) (node (lf 972865490711117960) (lf 1144019321196298414) (lf 8121032807) (lf 123157382692916)) (node (lf 1368103) (lf 14631420108) (lf 8389615675) (lf 1368103)) (node (lf 7449468967) (lf 1761367) (lf 3244331) (lf 7449468967)))) (node (node (node (lf 10000343173) (lf 35737416572945) (lf 1794139) (lf 3342661)) (node (lf 99516071190675) (lf 33538661785629) (lf 53332690051105) (lf 123155503644696)) (node (lf 35736342732825) (lf 6778626117) (lf 1639378441399271468) (lf 136352327729216)) (node (lf 22542605918217) (lf 5302181903) (lf 69827243532351) (lf 22542605918217))) (node (node (lf 11208302727) (lf 3691421747) (lf 68725718605853) (lf 3244381)) (node (lf 30238247673863) (lf 106115557073053) (lf 59930162520101) (lf 136349911810076)) (node (lf 123705863938193) (lf 5839052807) (lf 15906709713) (lf 125359358771296)) (node (lf 1044931881915957384) (lf 6510223377) (lf 3318163) (lf 1044931881915957384))) (node (node (lf 79790579942186610048679940) (lf 103366241058964) (lf 123709890977949) (lf 3342701)) (node (lf 2147688470) (lf 69823216705591) (lf 61029808365607) (lf 100066832859176)) (node (lf 10773348923201055662084) (lf 57179973926980) (lf 2040023) (lf 10773348923201055662084)) (node (lf 7315365933) (lf 50583239802948) (lf 3326241) (lf 7315365933))) (node (node (lf 44533509529617) (lf 12819341499) (lf 53332690001999) (lf 105562780467216)) (node (lf 102814874558611) (lf 35738356162593) (lf 66527500738601) (lf 138550545711156)) (node (lf 30239321546759) (lf 6241755205) (lf 2072701) (lf 30239321546759)) (node (lf 11879702695) (lf 51682885648454) (lf 3178801) (lf 11879702695))))) (node (node (node (node (lf 155653) (lf 12819226767) (lf 123709622509781) (lf 3309875)) (node (lf 7674638256168252850312) (lf 35738222026781) (lf 12913153249393756520526) (lf 136349106503696)) (node (lf 33537319477275) (lf 35738154827808) (lf 16712016103) (lf 123157516910646)) (node (lf 10846928735012546469894) (lf 14832738501) (lf 68727664902204) (lf 10846928735012546469894))) (node (node (lf 13221666949) (lf 11879702697) (lf 8255168603) (lf 3244363)) (node (lf 117108525703317) (lf 95509714830349899919622172) (lf 53332622835744) (lf 139648178307096)) (node (lf 35736342700049) (lf 55531042086981) (lf 1135037413527748780) (lf 125358553464916)) (node (lf 468400752277372936) (lf 14027448519) (lf 69826371108926) (lf 468400752277372936))) (node (node (lf 1677795335) (lf 11289668611578937106450) (lf 53332555702301) (lf 3277151)) (node (lf 10256632912558071889926) (lf 139100905971869) (lf 468429893160960036) (lf 1490998)) (node (lf 123708011454609) (lf 118211393151111) (lf 130857454665904) (lf 126459138850916)) (node (lf 163831125229612) (lf 15101206733) (lf 3211543) (lf 163831125229612))) (node (node (lf 92919001325701) (lf 34088551858214) (lf 123709890928797) (lf 3309935)) (node (lf 119307280507017) (lf 11732696719620923899950) (lf 468430992672604198) (lf 126455112319016)) (node (lf 125906229469349) (lf 647245) (lf 1892567) (lf 125906229469349)) (node (lf 15906349229) (lf 121510599237781) (lf 3326245) (lf 15906349229)))) (node (node (node (lf 1204357) (lf 1450033) (lf 123709622493337) (lf 3211583)) (node (lf 3422740499) (lf 68723570860061) (lf 123710025162959) (lf 1245208)) (node (lf 103914654638235) (lf 106115624304816) (lf 136904835899561) (lf 138550679928886)) (node (lf 96218610196615) (lf 15906480269) (lf 16980476124) (lf 96218610196615))) (node (node (lf 2617319431) (lf 11879686313) (lf 122060556427418) (lf 3211601)) (node (lf 117110136348821) (lf 139101174472891) (lf 1013431976714698912) (lf 100066027552796)) (node (lf 10625612834976674545680) (lf 125908377182341) (lf 69826438094895) (lf 139652204838996)) (node (lf 97318121808009) (lf 16040714383) (lf 3187075) (lf 97318121808009))) (node (node (lf 22541666164741) (lf 4026966066) (lf 68725718556701) (lf 3228003)) (node (lf 118207768879251) (lf 9298010295745849426076) (lf 128108474179749) (lf 1835104)) (node (lf 29140078370853) (lf 126458200121478) (lf 1007667) (lf 138553901154406)) (node (lf 12483674284) (lf 6107603027) (lf 3326231) (lf 12483674284))) (node (node (lf 9887797121271134789636) (lf 104465886920854) (lf 139103053717709) (lf 3219847)) (node (lf 972865490711134356) (lf 106115691372719) (lf 66527500755045) (lf 100067638165556)) (node (lf 810742502202318980) (lf 1695949) (lf 16712007896) (lf 810742502202318980)) (node (lf 7449485359) (lf 118761551593620) (lf 3326247) (lf 7449485359)))) (node (node (node (lf 4630585349) (lf 35737416605737) (lf 1008925627905638552) (lf 3350935)) (node (lf 10403111059) (lf 35738221912093) (lf 1144037465621479630) (lf 105563317338136)) (node (lf 8117414157133615890572) (lf 106115489988768) (lf 68726792429645) (lf 123158187999296)) (node (lf 1035927981531652230) (lf 7449747535) (lf 139104060407996) (lf 1035927981531652230))) (node (node (lf 4765048839) (lf 12953460905) (lf 53332555816989) (lf 3342675)) (node (lf 1237015) (lf 106115557138605) (lf 194620404039779) (lf 123155772080156)) (node (lf 106113677893785) (lf 5839118407) (lf 17114718415) (lf 136353804124246)) (node (lf 1044931881915957412) (lf 6510223437) (lf 3252619) (lf 1044931881915957412))) (node (node (lf 1677860873) (lf 12617949348) (lf 105181121517887267174711324) (lf 3195245)) (node (lf 963853893275631750) (lf 35738356211759) (lf 1062977070777794724) (lf 2064508)) (node (lf 55528088969221) (lf 7047094343) (lf 67076786634802) (lf 55528088969221)) (node (lf 4094009381) (lf 6107586579) (lf 3178785) (lf 4094009381))) (node (node (lf 113811198697607) (lf 4228341811) (lf 1826911) (lf 85771570872336)) (node (lf 1270064574820999186) (lf 1581121) (lf 66527500754985) (lf 125356405981236)) (node (lf 30239724216359) (lf 5436448837) (lf 8523833435) (lf 30239724216359)) (node (lf 4228243471) (lf 52232641470487) (lf 3260715) (lf 4228243471)))) (node (node (node (lf 11074084997) (lf 11215841098488869093392) (lf 6376104027) (lf 3227975)) (node (lf 117108257235091) (lf 68723570810925) (lf 53332689952801) (lf 125354526933016)) (node (lf 53328528777241) (lf 5167947781) (lf 16980484325) (lf 138551351017536)) (node (lf 26940786663433) (lf 7449862223) (lf 69826438225983) (lf 26940786663433))) (node (node (lf 13355786375) (lf 3959857203) (lf 53332555767885) (lf 3277149)) (node (lf 47830433718279) (lf 139101174472877) (lf 55531981545509) (lf 138548935098396)) (node (lf 123708011454621) (lf 6912794631) (lf 130857723298000) (lf 126458870415456)) (node (lf 1044931881915941000) (lf 12396644407632502292496) (lf 3326211) (lf 1044931881915941000))) (node (node (lf 84122371432583) (lf 103366241058964) (lf 139103053766869) (lf 3162479)) (node (lf 1677901832) (lf 69823216672815) (lf 56631493189671) (lf 105564391079976)) (node (lf 10773348927599370608644) (lf 43985163288584) (lf 2039991) (lf 10773348927599370608644)) (node (lf 12685025453) (lf 6174711890) (lf 3178789) (lf 12685025453))) (node (node (lf 2951695233922430500872) (lf 12685107355) (lf 69825498701911) (lf 116557896908816)) (node (lf 102265051635858) (lf 35738221944865) (lf 7047258153) (lf 139650057355316)) (node (lf 56628540153895) (lf 7315497029) (lf 68727732019293) (lf 56628540153895)) (node (lf 12819243183) (lf 51682885648406) (lf 3211569) (lf 12819243183))))) (node (node (node (node (lf 155655) (lf 16040583343) (lf 119311441764505) (lf 3178813)) (node (lf 7674638256168252833928) (lf 68723839311931) (lf 12913288357932669026382) (lf 138548129792016)) (node (lf 51131384569883) (lf 106115691421857) (lf 15638257833) (lf 125356540198966)) (node (lf 10847144907794660253702) (lf 15906480325) (lf 68727664771132) (lf 10847144907794660253702))) (node (node (lf 13221798021) (lf 106114751783057) (lf 4501428942933745877018) (lf 3260747)) (node (lf 99516071190661) (lf 95509714816837451367415836) (lf 53332488618016) (lf 1277980)) (node (lf 53328528744465) (lf 55531042021381) (lf 1957999) (lf 126458065109076)) (node (lf 468400752277356552) (lf 14966989007) (lf 572024230268092478) (lf 468400752277356552))) (node (node (lf 2751537159) (lf 1482805) (lf 68725987057693) (lf 3293535)) (node (lf 10256777027746147745798) (lf 139100905906333) (lf 486445941139210276) (lf 1572928)) (node (lf 864779649611399312) (lf 126458200178887) (lf 129757943038128) (lf 136354743648356)) (node (lf 1433773) (lf 15101206673) (lf 3227927) (lf 1433773))) (node (node (lf 92919001391241) (lf 34088551858198) (lf 139103322218701) (lf 3342703)) (node (lf 119307280490633) (lf 11732696719070832541742) (lf 495453140528185382) (lf 136350717116456)) (node (lf 125905424130181) (lf 745549) (lf 1892535) (lf 125905424130181)) (node (lf 1433647) (lf 119311307415701) (lf 3211559) (lf 1433647)))) (node (node (node (lf 1204359) (lf 35737416622121) (lf 136903762026649) (lf 3277119)) (node (lf 5570224147) (lf 35738221977645) (lf 140202833862871) (lf 92369177608216)) (node (lf 103914654638229) (lf 106115624304800) (lf 16712016041) (lf 139650191573046)) (node (lf 127005338443943) (lf 1695823) (lf 16980476092) (lf 127005338443943))) (node (node (lf 4764803079) (lf 106114751766673) (lf 1810525) (lf 3293521)) (node (lf 117110136283269) (lf 103916399665309) (lf 1013431976446263456) (lf 105563585773596)) (node (lf 10625756950164750401552) (lf 116561924366468) (lf 1648378493358686254) (lf 123159664394326)) (node (lf 128104447385737) (lf 8781650092566125265038) (lf 3195139) (lf 128104447385737))) (node (node (lf 1677795333) (lf 3557179428) (lf 68725718491165) (lf 3309923)) (node (lf 100615582834823) (lf 1564735) (lf 129757943210180) (lf 1867876)) (node (lf 55528357437477) (lf 5436399685) (lf 811091) (lf 139653412798566)) (node (lf 3288703013) (lf 5704933395) (lf 3162395) (lf 3288703013))) (node (node (lf 86321394720901) (lf 4228358203) (lf 139103053717661) (lf 3309947)) (node (lf 972861642219094152) (lf 140200686117047) (lf 7047274597) (lf 105565196386356)) (node (lf 1026915284316102788) (lf 1794253) (lf 8523849851) (lf 1026915284316102788)) (node (lf 4228243495) (lf 120960574849172) (lf 3162411) (lf 4228243495)))) (node (node (node (lf 4630814725) (lf 26941055115281) (lf 1117012018962530456) (lf 3227973)) (node (lf 84672462880915) (lf 68723839311917) (lf 1843297) (lf 116558433779736)) (node (lf 1318945) (lf 1613893) (lf 68726792429613) (lf 125357211287616)) (node (lf 1384489) (lf 6375989319) (lf 2089087) (lf 1384489))) (node (node (lf 9597689991) (lf 11879653521) (lf 68725718605909) (lf 3178845)) (node (lf 30238247673875) (lf 106115557138589) (lf 1876069) (lf 125354795368476)) (node (lf 123705863938201) (lf 6912860231) (lf 17114718383) (lf 138552827412566)) (node (lf 8560081976655523119240) (lf 5436448785) (lf 3260675) (lf 8560081976655523119240))) (node (node (lf 2751602697) (lf 12617949332) (lf 123709890978005) (lf 3244397)) (node (lf 1253401) (lf 69823350956087) (lf 1892455) (lf 2080894)) (node (lf 55528894341157) (lf 5436399625) (lf 2089209) (lf 55528894341157)) (node (lf 3020201997) (lf 12470404365078758055954) (lf 3211553) (lf 3020201997))) (node (node (lf 113261375774854) (lf 4228341787) (lf 53332690034775) (lf 1179664)) (node (lf 1270064576834273307) (lf 35738356260913) (lf 7047274537) (lf 126455917625396)) (node (lf 25841275035655) (lf 6241787981) (lf 8523833403) (lf 25841275035655)) (node (lf 7449600047) (lf 47834326425623) (lf 3309867) (lf 7449600047)))) (node (node (node (lf 13221568645) (lf 11215908654132681342992) (lf 6241869907) (lf 3293511)) (node (lf 117110136283283) (lf 68723570810909) (lf 53332555735073) (lf 126454038577176)) (node (lf 35736342732817) (lf 6778691653) (lf 15906676909) (lf 139650862661696)) (node (lf 26940786647049) (lf 6375989263) (lf 69827176546398) (lf 26940786647049))) (node (node (lf 7305658333200028598407) (lf 3557187603) (lf 68725987057749) (lf 3293533)) (node (lf 47832447000599) (lf 139101174472861) (lf 59930162274341) (lf 139648446742556)) (node (lf 106113677861009) (lf 56630687948871) (lf 130857723297968) (lf 136354475212896)) (node (lf 385069) (lf 15101206735) (lf 3350935) (lf 385069))) (node (node (lf 92918464454791) (lf 1499191) (lf 139103053766813) (lf 3211631)) (node (lf 17593863946248) (lf 11732417495893935570990) (lf 61029808136231) (lf 117659019165736)) (node (lf 99517413531813) (lf 57179302821896) (lf 2089191) (lf 99517413531813)) (node (lf 15906250925) (lf 5704925252) (lf 3195173) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 104466222637210) (lf 69825498701903) (lf 117657408552976)) (node (lf 119857237680274) (lf 35738289143856) (lf 8121032745) (lf 105565330604086)) (node (lf 56627600613383) (lf 7315628109) (lf 68727731888189) (lf 56627600613383)) (node (lf 12819226791) (lf 47834259308566) (lf 3244337) (lf 12819226791))))) (node (node (node (node (lf 141838207991812) (lf 16040452239) (lf 123709622509721) (lf 3277117)) (node (lf 1204243) (lf 33539064504349) (lf 123710025195735) (lf 139647641436176)) (node (lf 51131384602653) (lf 106115557105825) (lf 16712016101) (lf 126456051843126)) (node (lf 10847144912193109417990) (lf 13758931085) (lf 68726725247036) (lf 10847144912193109417990))) (node (node (lf 1105927) (lf 12953460911) (lf 14967087323) (lf 3293515)) (node (lf 117108257235077) (lf 106115557187765) (lf 1013431976714764496) (lf 92369446043676)) (node (lf 53330676293657) (lf 11953940565911115702276) (lf 69826438291535) (lf 136353669906516)) (node (lf 97318121824421) (lf 16040730831) (lf 140203706269886) (lf 97318121824421))) (node (node (lf 13745036271621) (lf 33538661834789) (lf 68725718556749) (lf 3318163)) (node (lf 10256777044238822162438) (lf 7084401006900703232156) (lf 130307766132933) (lf 1736788)) (node (lf 1008911880453062800) (lf 117661570228358) (lf 1007715) (lf 139653278580836)) (node (lf 1532077) (lf 1008921229322190992) (lf 3277079) (lf 1532077))) (node (node (lf 684626317392527492) (lf 30239925518358) (lf 123709890863261) (lf 3252619)) (node (lf 720660063086346376) (lf 106115691405495) (lf 1071984270166769830) (lf 138549740404776)) (node (lf 125906229502117) (lf 745551) (lf 1761463) (lf 125906229502117)) (node (lf 3288719399) (lf 120960776315076) (lf 3227943) (lf 3288719399)))) (node (node (node (lf 9798992004) (lf 26941189333009) (lf 136904298930329) (lf 3309887)) (node (lf 369322658980085779) (lf 35738221977629) (lf 140202833862863) (lf 98966247473176)) (node (lf 121508719763613) (lf 869299194305052832) (lf 1117020816129425576) (lf 116561118134336)) (node (lf 100616656707719) (lf 5436465223) (lf 16980345020) (lf 100616656707719))) (node (node (lf 2617434119) (lf 12953460909) (lf 53332555817045) (lf 3227987)) (node (lf 6641530511650192507012) (lf 139100906021045) (lf 1013430876934635680) (lf 116558702215196)) (node (lf 10625756967207516209168) (lf 125358017388676) (lf 1648386740299874350) (lf 125358687682646)) (node (lf 128104984289417) (lf 1712209) (lf 3219847) (lf 128104984289417))) (node (node (lf 2751537157) (lf 4026966052) (lf 105180088500219139439820828) (lf 3342691)) (node (lf 118207768879239) (lf 35738356244535) (lf 129757943210148) (lf 1884262)) (node (lf 29139809902597) (lf 7047012421) (lf 811059) (lf 139654620758136)) (node (lf 4094042157) (lf 6107619411) (lf 3277083) (lf 4094042157))) (node (node (lf 918828892453707908) (lf 4094124083) (lf 139103053652125) (lf 3342715)) (node (lf 972865490711134344) (lf 140200686117039) (lf 57731273498665) (lf 116560312827956)) (node (lf 1026919682631049348) (lf 1794255) (lf 8389615707) (lf 1026919682631049348)) (node (lf 3154436111) (lf 990910679573102740) (lf 3195179) (lf 3154436111)))) (node (node (node (lf 9463472261) (lf 35737416605713) (lf 1117015867454570648) (lf 3293509)) (node (lf 86321931657363) (lf 68723839311901) (lf 53332690051153) (lf 117657945423896)) (node (lf 18143888220177) (lf 5704884293) (lf 1639370194458083372) (lf 126456722931776)) (node (lf 26940786663461) (lf 7449731143) (lf 69827243663423) (lf 26940786663461))) (node (node (lf 10134560903) (lf 12953460881) (lf 51133398294557) (lf 3195229)) (node (lf 47830433718291) (lf 139101174472885) (lf 59930162520133) (lf 126454307012636)) (node (lf 106113677893777) (lf 6912925767) (lf 16040714415) (lf 139652339056726)) (node (lf 1044928033423917192) (lf 53331750395921) (lf 3293443) (lf 1044928033423917192))) (node (node (lf 2751668233) (lf 12148048020) (lf 139103322218715) (lf 3309933)) (node (lf 18143619768329) (lf 69823350956079) (lf 61029808365639) (lf 98967321215016)) (node (lf 55528894275589) (lf 5436383241) (lf 2040039) (lf 55528894275589)) (node (lf 7315234853) (lf 1744981) (lf 3293473) (lf 7315234853))) (node (node (lf 1187857) (lf 4501284810151336230938) (lf 69825498701915) (lf 100065222246416)) (node (lf 1270064576834265106) (lf 35738356260897) (lf 8121032805) (lf 136351522422836)) (node (lf 56628003282983) (lf 7315529805) (lf 13946306041455445753914) (lf 56628003282983)) (node (lf 4058562945784431820814) (lf 52232641372183) (lf 3326251) (lf 4058562945784431820814)))) (node (node (node (lf 13221601413) (lf 106114751783081) (lf 8255152219) (lf 3162443)) (node (lf 86321931657349) (lf 68723570745373) (lf 53332622934096) (lf 136349643374616)) (node (lf 53328528777233) (lf 5704818693) (lf 16980484301) (lf 117661971955796)) (node (lf 468400752277372964) (lf 7449731087) (lf 69827176546366) (lf 468400752277372964))) (node (node (lf 1122313) (lf 3959873587) (lf 53332555767837) (lf 3342685)) (node (lf 47832446984211) (lf 103915996946589) (lf 486445941139456068) (lf 1376296)) (node (lf 123705863905425) (lf 56630687883271) (lf 1071986469257216176) (lf 138553498501216)) (node (lf 483373) (lf 123709085573265) (lf 3211529) (lf 483373))) (node (node (lf 92919001325703) (lf 30239992635415) (lf 123709890928845) (lf 3244399)) (node (lf 2147688456) (lf 11732696719620923932726) (lf 495453140528414790) (lf 123156577386536)) (node (lf 125905692598437) (lf 57179973926920) (lf 2089175) (lf 125905692598437)) (node (lf 12684992677) (lf 6174711876) (lf 3227941) (lf 12684992677))) (node (node (lf 7674638247921714299016) (lf 1548349) (lf 69825364451415) (lf 125353990062096)) (node (lf 119859250954395) (lf 35738289143840) (lf 15638257893) (lf 116560447045686)) (node (lf 56628540203047) (lf 14027432133) (lf 68726792364093) (lf 56628540203047)) (node (lf 11745419407) (lf 51682885550102) (lf 3309873) (lf 11745419407))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16823a9c33707f1 0xf241fd47558ada 0x16042a483d88eaf 0xba417781ca8eb3) (w 0x1d6e2a485a085d3 0x9523aec2390495 0x153c133475f856a 0xcdc1ff476189c6)) (q (w 0xb6c0b982628ec7 0x176c2f881590386 0x16a42d885ab0b66 0x2f406c4765800e) (w 0x1bc038807e8ecf 0x8c197407186e2 0x162c1f383e90a36 0x1da62a5826480ff))) (q (q (w 0x9923b5c55107f5 0xf241ed476d8472 0x264052800e8edf 0x1dce147824a8ee3) (w 0x12c426f47758aa2 0x1de605483e88eef 0x1c543bdc51b0b15 0x19ac310477d8e36)) (q (w 0x1e060a086ca8eff 0xadc2c7478381de 0x1e1e160858e8f0b 0x130a3c4c1410d89) (w 0x15242ce478b8a9a 0x16823c7c3f90f1b 0x4cc352479185aa 0x30a3cac6c50f27)))) (q (q (q (w 0x2a435747978b86 0x28436047998d52 0x1e762e180c48f37 0x98a3cfc2290395) (w 0xc4a0f9c1f303de 0x8e412647a18466 0x1bdc05487268f47 0x1e9e28d85928f4b)) (q (w 0x189a2dcc5b90b91 0x70c1b485f50c8e 0x1ea604e800e8b93 0xe661cc839f0f1d) (w 0x17da1cfc2330615 0xfe22fbc1c30b7a 0x63c135478f8eb6 0x1eb62a784c28f57))) (q (q (w 0x17123d7c2c30b1d 0x28c37745c58cce 0xfa2377c7990142 0x16f42e5479988da) (w 0x164a3d8c0c30b97 0x11be23787b38a3e 0x9523dac46d0f5d 0x62413547b78586)) (q (w 0x1eee21e86a08f73 0x1ef637881410dd9 0x1b2a3dfc2330375 0x14442c947c1826a) (w 0x1f161e483dc8f87 0x129a3e3c5730b41 0x15441ee47c988ca 0x17d62fa81c28f97))))) (q (q (q (q (w 0x1f3613c81fd05e1 0x3a3e7c75b07f5 0x3c23e8c0cf0196 0x3a3e9c1330142) (w 0xc4a3eac0cd0192 0x16123ebc133057a 0x1ea23ecc445053a 0x54412747a9815a)) (q (w 0x29c04d800e8fb7 0x1f7e10c86748fbb 0xc023f0c56d0b09 0xb5413147e385aa) (w 0x1f9e04b800e8fcb 0x27c07847e9813e 0x1fb62a8824a8fd7 0x1fbe1b4877f0cb9))) (q (q (w 0x152c3c847f18a5a 0x1fd623d87e50fe7 0x16c23fbc0550ce1 0xb040e547f98cce) (w 0x1fe431147fb855e 0x1e5a3fcc369000e 0x16be00385ad0b5e 0xfe23cbc2390491)) (q (w 0x8e413147fd88f6 0xac416281ca8fff 0xb160a884c28563 0x12fa2ddc5bd0b75) (w 0x20061ec85bd8a9a 0x1ffa401c3c907f1 0x10fc1ed480585aa 0x20261d78542900f)))) (q (q (q (w 0xc32405c51f06e1 0xc7438a480d85ce 0x204616687fe901f 0xffa409c27f061d) (w 0x37240ac47b017a 0x13ec0d048178166 0x206e18e83d89033 0x160240ec3af0949)) (q (w 0xa443ae481f8ada 0x208e14885849043 0x16cc2f8c5f10385 0xf7a412c0070b62) (w 0x16c40034827863a 0xf6a2d9c5b30b63 0x8bc0e548298aa2 0x20a6414824c9057))) (q (q (w 0x14f42a183810a45 0x15c27d835c905b 0x20c618e835c905f 0x5aa419c3c90ff9) (w 0x17dc332416b804a 0x20de18e8704906b 0x68a41cc37b0b01 0x6340e5483b80ae)) (q (w 0x59e0b38252907b 0x92a41fc3850659 0x208c14888418a96 0x210e2a782629047) (w 0x21161ed85490b01 0xd72423c547097d 0x188c1b4484980ae 0x213615381ca9097)))))) (q (q (q (q (q (w 0xafe15f82ad0395 0x1612427c3b90d0d 0x214e1ec88518a92 0x133a42ac43f07bd) (w 0x1f2c12648578a36 0x216e010825490b3 0x1ab242ec1df04a9 0x168242fc1270236)) (q (w 0x10ec1ec48618a96 0x16ac2d4800690c7 0x12822d5c0b90b53 0x46c2504865887e) (w 0x21a605e83fc90cf 0x2e406e486b8792 0x14b4168883490db 0x21be2ce85a103ea))) (q (q (w 0x99a438c04d01bd 0x54440c48738472 0xff42a882669033 0x21de19584d090eb) (w 0x37243cc55107f9 0x152c2c2487b80ae 0x173243fc24b10fb 0x2f443a45cd8cd2)) (q (w 0x220e02b80de9103 0x1ba240cc0571031 0x16c236ec6dd08f6 0x37433380b70176) (w 0x12822d8c3690c46 0x194428c462388f6 0x221e3f086d4910b 0x7d4444c8350a59)))) (q (q (q (w 0x1dfc320488b8726 0x7fc03e477f86d2 0x7fe14e86ac80fb 0xb22426c2b31099) (w 0x103c2b5488d83be 0xa5c08c8302911f 0x9342a784c09123 0x2256225876e9127)) (q (w 0x225e2a183810a79 0x22661fe854d09bd 0xc4418682251099 0x163426482529137) (w 0x7742c6489d8ad6 0x227e113831083bb 0x72a450c44b07b5 0x34a451c2e705d6))) (q (q (w 0x94a069c00b0012 0x1e2c1ee485b90b6 0xae40e548a5863a 0x8bc18942a98552) (w 0x71c0b682528573 0x22a609d8312914f 0x22ae29385290b91 0x15aa456c54d09c5)) (q (w 0xbac15445038a06 0x2032457c3110626 0x8bc11381cb0552 0x89c426480d915e) (w 0xae615982b8915f 0x12b2458c3bd0959 0x12a2459c3bd0916 0x1d5222cc48708b2))))) (q (q (q (q (w 0x6407548b5859a 0x9e444648b781de 0x96a446c25704aa 0xbac41548b98142) (w 0x20ae186831305ce 0x1f8245dc8ad07f9 0xcc427148bd8896 0x230617381ca917f)) (q (w 0x6600c801b04b5 0xff2461c51b0b19 0x2a41f548c5866e 0x2326174889e918f) (w 0x1a1c0c381095d 0x8142a045bb8b76 0xd82465c2270622 0xbac42648cd80aa))) (q (q (w 0x1392467c3130622 0x72416448d1866e 0x234e0b482568593 0x95a46ac4b109c1) (w 0x7e4135485d90ba 0x236625884e291af 0x11841f448db866e 0x72c175889e91bb)) (q (w 0x72a44fc2bb0556 0xc4246fc2bb0556 0xfaa46bc2eb11ae 0x29c07888e1803a) (w 0x23962b6859e91c7 0x239e38582970d55 0x23a63a582970d6d 0x22be46788af1055)))) (q (q (q (w 0x231a467c2b704a9 0x2843af48eb880a 0x236e27688da8ebf 0xe620eec2c103b9) (w 0x16dc00343998902 0x16b62d680068b6f 0x70a003c5b5000d 0x17bc0e145b58bda)) (q (w 0x70e2f981c28bdb 0x90a2f7c6010485 0x187c1b442438c06 0x180631083688be7) (w 0xda2301c62506d1 0x18a41b4461f8c4e 0x188631783d486d3 0xf52312c63107a9))) (q (q (w 0x192c25943d58c66 0x18a632784b28c4f 0x12ca317c64d0965 0x19bc2bb44b38c92) (w 0x15de33685768c63 0x16d2319c6690cb5 0x19a42f945b58cd2 0x12ce33484b28be7)) (q (w 0x18da2eec66b0bb9 0x19ac32946378cd6 0x16b633585ac8c93 0x18022f6c66b0bd9) (w 0x199c2ef46018cd6 0x179e33385e68bbf 0x186a30ac6670c29 0x199c2f7461b8cce))))))) (q (q (q (q (q (q (w 0x188633386208bdf 0x1a313c6670c4d 0x19840e140078cc2 0x180e33086028387) (w 0x185a2ebc6470bad 0x191c30e46178c8e 0x18b6323862c8c3b 0x191231ec6470c79)) (q (w 0x191c2db46458c8e 0x187e323861e8b6f 0x178a308c6130c21 0x184c2e845e38c26) (w 0x17ae30985ea8ba3 0x1762304c6130c11 0xdb403f45d98c26 0x1c6004807080ff))) (q (q (w 0x1312309c1511125 0x1eb4124464782a2 0x123c1b8464b82a2 0x8f411d88248c9b) (w 0x93c125814f0c9f 0x1936244864c8ca7 0xc0a32dc16304ad 0x29c0074661851e)) (q (w 0x7441bd85c88ccf 0x1bd2334c4c10986 0xce42d9466b866e 0x19b61fd83ff07a2) (w 0x1b32337c16104ad 0x13dc382489389ee 0x23be1de84a691db 0x2302177c2ef0621)))) (q (q (q (w 0xc4c1868225045a 0x23c617583109183 0x23ce46088df044a 0x94a47ac31507d9) (w 0x72c010c8a70042 0xc4c18681dd03f6 0xf2c3fc41dd919e 0x1f2c12548a7879a)) (q (w 0x5dc0be882491ef 0x77615b81dc91f3 0x72a010c02104a9 0x16ca112c22d044a) (w 0xb34184422d816a 0x1f1e23b87c691f7 0x3ca2cbc5970aa5 0x1c2e340898112))) (q (q (w 0x2d406c40f3818e 0x23fe120826491fb 0x11dc2504901816a 0x1f0a482c42f1207) (w 0x7041714907885a 0xbb436a42df85be 0x154413242e38d86 0x12de25b85529213)) (q (w 0xa94303c1c30c0d 0x240e2198902854b 0xcba1c3c38700dd 0x138a485c385004a) (w 0x2ac1f4490d82f6 0x244622d8370921f 0xd82489c54b04c5 0x245e02b8915863a))))) (q (q (q (q (w 0x1a9248cc17904cd 0x4dc33a491b8236 0x8b605c822c923b 0xa8248fc43d0949) (w 0x1832150c5b50c0a 0xb8613682e10386 0xa2c490c5710b09 0x24962db85e09247)) (q (w 0x249e0f481eb0b3d 0x24a60f481eb0b45 0x1502495c5210b19 0x18aa496c59f0a4a) (w 0x1484174492f8c02 0x22162f988849263 0x7a40f38913124d 0x24ce2da85f89227))) (q (q (w 0xb641314935843a 0x24e60e88518926f 0x186249bc23f126d 0x157c386493b8b76) (w 0x24fe2a784e2927b 0x250617182b50611 0x161a4a1c1e904c5 0xc8c4004945839e)) (q (w 0xa1449049478a26 0xdcc42385809293 0x12e42a9494b8a26 0x253601884e28973) (w 0x253e0f581e711a9 0x13024a8c04b01bd 0xc8c45349538962 0x96a4aac3db07be)))) (q (q (q (w 0xe6c26f4957909a 0xad435d4959872a 0xbc4a6495b856e 0x17f62d985fc929b) (w 0x12fa4aec2cd04c5 0xec4425495f8962 0x258e15b825292c3 0x19624b2c39706bd)) (q (w 0x24e649c89678bee 0x16824b4c3b10b91 0x12fa4b5c2d10aea 0x12c44a6496d86fa) (w 0x25c6093888292df 0x16724b9c05706bd 0x25d623e84a30726 0x12e24bbc2d105fd))) (q (q (w 0x9400744b98af6 0x25ee1dc836092f3 0x21b24bec52102d9 0x12c2db497f8082) (w 0x25160e889449303 0x128a4c1c19904cd 0x89c0e549858762 0x262609386c4930f)) (q (w 0x20024c5c2cd0b41 0x1682400c37306ee 0x15d42cf498d88fa 0x264623686a4931f) (w 0x1a12160c2c11255 0x1d624c9c67308da 0x145a4cac37306ee 0x7644cbc61f0cae)))))) (q (q (q (q (q (w 0x266e332852c9333 0x17d24bbc28512ed 0xc024cec20d0426 0xbac185499f85ae) (w 0x268e17282fe9343 0x1f824d2c60d05c9 0xb4c18049a784fe 0x26ae14985f49353)) (q (w 0x17224d6c2d105ae 0xf2c1ec49af92d6 0x1fce3f982649363 0x9524d9c32106b9) (w 0x6824dac2b50156 0x8fc13249b782f6 0x2cc19884009373 0x26f6166830a9377))) (q (q (w 0xfa41f58383065d 0x2706005809d137f 0x5b24e1c2d50ea9 0x5d40d149c590b6) (w 0x272621684a0938f 0x272e22282970b09 0x273623e84770c3d 0x212a4d4c20d1351)) (q (w 0x98a4e7c47d08ee 0xecc25249d1847e 0x152c3f249d38876 0x275e21e84a093ab) (w 0x12821dbc3b70949 0x8bc4c349d9888a 0x261e1dc867a845f 0x1c2a160c2c105d1)))) (q (q (q (w 0x8dc18949db887a 0x4543528675056a 0x220c4c481250236 0x1fce16a87f293bb) (w 0x16724efc17b033d 0x11ac2c549e18ada 0xafc12a49e38a3e 0x25f412949e58156)) (q (w 0x25ea42dc58d10b6 0xd5406e497b80a6 0x253e4a7830092fb 0x279e18c8513097d) (w 0x128a4f4c385065d 0x185c32b49eb92b2 0x144c191875893db 0xb4c0bf82628647))) (q (q (w 0x27be0c082668eb3 0x17d42f885b7045a 0xe4c1c784de93e3 0x14ba4f5c9eb13e7) (w 0x85c18149f58cba 0x27de2888586842f 0xdc24fcc2910b05 0x145a4fdc45f08aa)) (q (w 0x27fe2da89fd8ca2 0x612500c3b90945 0x5c0374a038182 0xbfa00bc0810106) (w 0x2cc135406f85aa 0x227c4154a0582e2 0x281e1e18370913f 0x164a504c511097d))))) (q (q (q (q (w 0x1840784a0b8a42 0x283e283856a941b 0xae4508c2e90619 0x285627886e29427) (w 0x285e01284cb02d9 0x2866075803701e1 0x5c4456c8ad0ea5 0x1d8c16680b304d6)) (q (w 0xcdc27887551437 0x287e1e48752943b 0x288604f806101cd 0x288e15e846d0b1d) (w 0x289605b80bb0b75 0x289e42583690cda 0x212a1ccc3990741 0x217450b43a18bbe))) (q (q (w 0x28a618e84c2942f 0x5b2515c40307d1 0x11842c94a2d8a0e 0x23ce0a188f2945f) (w 0x28c621884750941 0x28ce14a89450605 0x28d620d842107b5 0x28de1f3802307d1)) (q (w 0x36251cc1410951 0x49c06c4a3b8236 0x28fe29a85a6947b 0x12aa520c40b0ef1) (w 0x58c12d4a43878a 0x291e15e8592948b 0x29261f4838307d5 0x1f82525c2190601)))) (q (q (q (w 0x117c1f74a4d852e 0xd0e1a1840087df 0xcba527c3c3095d 0x1fd2528c51b0a3e) (w 0x8d42a147f582f6 0x295623d89c294a7 0x1dca52bc05f0371 0x28c3cc4a598472)) (q (w 0x92a52dc4050f33 0x4542504a5d853a 0xe042c94a5f885a 0x298608c82fe8703) (w 0x1512531c23914b9 0xadc3d04a658466 0x32c04c809494cf 0x6cc0fe831094d3))) (q (q (w 0x33c1a141fd8446 0x10aa535c48b0687 0xfc0744a6d890e 0xb5417e4a6f8166) (w 0x10ae244842a94e3 0x29ce1d283a70b4d 0x99253ac50d0ad5 0xb0c3d34a7785aa)) (q (w 0x29ee0ca850e94f3 0x150253ec12105fd 0x10141f44a7f94e6 0x4d40754a818152) (w 0x2a160f8852e9507 0x9aa543c98b04d5 0x11841f34a8985da 0x2a36230858a9517)))))))) (q (q (q (q (q (q (q (w 0x95a547c0a904ad 0x61a548c1630132 0xf942684a938bce 0x2a563b5826687cb) (w 0x1e7a54bc16304a5 0x88c0dc479f843e 0xf241fe4a99831a 0xdf420d83689537)) (q (w 0xb6416d85c8953b 0x2a8616186ac953f 0x137c27181f10305 0x2a9609486749547) (w 0x252553c1270d15 0x115c5364aa9813a 0x2f43b5826494db 0x78c13c81ca9557))) (q (q (w 0x92a556c58f0b16 0x15b43ec464f8c9e 0x2ac614d8584955f 0x16ba559c41101d5) (w 0x93c11c823d002a 0x24640ac4ab58496 0x17c42db85df0182 0x75c2c34ab78bea)) (q (w 0xff255cc29b0492 0x2aee06082670066 0x231255ec61f0aed 0x10b43f04abf8792) (w 0x95413f83ed1583 0x2b43374ac38152 0x2b1614b82fe8cdf 0xfea563c5110981)))) (q (q (q (w 0x1184540478d8f1a 0x2b2e13f85909593 0xcba566c37b06b1 0x11cc2d34acf8012) (w 0xc42569c52515a3 0xacc1744ad58282 0x15b423d859c95af 0x2b6e21e876e95b3)) (q (w 0x37a56ec5170b05 0xd3424f4adf822e 0xae4464884c95c3 0x1fbc29742b99426) (w 0x4de09b830e9193 0x2372509c27f0f85 0xe942574ae38816 0x2b9e2b9855295cb))) (q (q (w 0x1ff2229c37508a5 0x2ba64ba838f0a92 0x241a575c06301e1 0x94196490784fe) (w 0x147c1e1854495db 0xe06232838095df 0x2bc609f83c50959 0x2362579c40311b9)) (q (w 0x13ac46a48d989d6 0x25be275896e95eb 0x1fa54cc5051531 0x13ac4a9407f88b6) (w 0xc8e223832292a7 0x281a48bc4fb122d 0x48c5254af7877a 0x251e223894695f3))))) (q (q (q (q (w 0x252a400c3751001 0x111c4ca494b86ea 0x13cc27c8742932b 0x2bf60a887a295f7) (w 0xda257fc15d12c5 0xb12580c42f0876 0x11a453c42c58962 0x285627e8a1494f3)) (q (w 0xb123fbc0570fed 0x241c3234b0389d6 0x13dc323c64b1036 0x241e0ab824c8c97) (w 0x1d5a582c17b04cd 0xf2440d4b07817a 0x231c50b8a8e9613 0x244250bc40d0152))) (q (q (w 0x1494404491188d6 0x2c2e02b80da9013 0xe0c5764b0d817a 0x146c3bd84cd099e) (w 0xf4405b83fc95db 0x10542544b0f866e 0x9b41378262882b 0x7a442184e09623)) (q (w 0x132c197484383d6 0x231c52484cb804a 0x17c00748c78152 0x2c5619b84de9627) (w 0x23d41ac4b178962 0x2c6605e80da91eb 0x2c6e22b846506e1 0xfea58ec54d07b5)))) (q (q (q (w 0x19042424b1f816e 0x9041334b218c02 0x20e41ec4b23817e 0xe441af4b25888e) (w 0x56a593c3331006 0x2945064b29839a 0x32c04c80ea941b 0x2cb605e8a949657)) (q (w 0x2cbe205814101e1 0x11141dc811f0949 0x2cce19783ec9663 0x1b2459ac47b0da9) (w 0x111415c8886966f 0x1b4c15a827f0d4a 0x2132070c0e1056e 0x39c18381b10316))) (q (q (w 0x2a440b1800f00be 0x2ce6070866f0152 0xad425084450d49 0x2cee59b82b70da6) (w 0x81c29b83450079 0xdb42138b32807b 0x169c59d43458922 0xf41048073068a)) (q (w 0x10140078a990316 0xa9c337879f109a 0x39c18281151672 0x2cca01ec0a901c2) (w 0x2aa407f836d0852 0x19bc054803d00e7 0x2ce407082b5054e 0x17c039800e807b)))))) (q (q (q (q (q (w 0xad40708b39007a 0x95433780a9054e 0x3a01ec6cb0152 0x3c2039c66f14ae) (w 0x1ca070c3070356 0xf407081631382 0x80441640738152 0x58c15b82a70396)) (q (w 0x2a3c0d481a702ba 0x952070c0a904aa 0x231c03941a78152 0xf454780e1034e) (w 0x19d408f86a4807b 0x38657284a880e7 0x18920d4c4031515 0xa542c242098842))) (q (q (w 0xd160918216860b 0x994131802f0189 0xdc01d84008c4b 0x15cc23f859c918f) (w 0x2b963b4859e9383 0x2ce623f84810b91 0x92a59dc4f706b1 0xdd42504b3d8476)) (q (w 0x296c35b4b3f8946 0x18ee301863a9683 0x5625a1c55b0d21 0x179c0c14925924a) (w 0x107c55e41838be2 0x168a4aac55312aa 0x17c0774abd88f6 0x12c45144b45801e)))) (q (q (q (w 0xc0c167899c968f 0x4844ec4b4985fe 0x22a615488a893b3 0x236a5a5c39f0d19) (w 0x1a4434b8b4d82f6 0x2d2c34e85610abe 0x1a6c15b82c10aba 0x9325a5c2b71186)) (q (w 0x101c2574b4f82a2 0x20f42734b518282 0x33c46380e896a7 0x17cc31a844e96ab) (w 0x2d5e18e83dc889f 0x2d66240833307f1 0x9224d2c1c31349 0x11d44254b5b82aa))) (q (q (w 0x7ac2964b5d88f2 0x2d86225887e96bf 0x1fe25b1c0a511a5 0x2b41f64b65862e) (w 0x8e405e826496cf 0x2dae59b875496d3 0x6925b6c03b068d 0x13641314b6f82a2)) (q (w 0x2dce0bd87fe96e3 0x9a25bac17b0345 0x29c5974b778b36 0x2dee05380f096f3) (w 0x139a5bec143095d 0x15444344b7f8662 0x5ac2664b8184ce 0xf442a9416b899e))))) (q (q (q (q (w 0x2e1631385529707 0x12925c3c0bf07f5 0x26c0764b89885a 0x2f43f94b8b8196) (w 0x16bc1fe4b8d88f6 0x2e461c887f8971f 0x98a5c9c4630955 0x24244344b9590c2)) (q (w 0x118451b4b97817a 0x17940e985ec9733 0x2e761fb82689737 0x2e7e0e981d90981) (w 0x2e86140828d0bed 0x23e25d1c75b0ea5 0x208a5d2c23b047a 0x49c1804ba7887a))) (q (q (w 0x5ec49f87e49753 0x9042d6879c9757 0x22b619b88ac8f3b 0x22ee19f80c11175) (w 0x16025d6c5df0be1 0x98a5d7c56f086a 0x9aa49fc17b127e 0x11cc5ca4bb181a2)) (q (w 0x2ed60bd82689767 0x2e525dbc0570349 0x5ec16a8bab173a 0x2ee62b68582973b) (w 0x2a8c5ddc5b70bd1 0x2efe21888aa977b 0x1d4a5e0c47b093d 0x28c0754bc38aa2)))) (q (q (q (w 0x2f1e0a88248978b 0x209a5e4c2cd16d1 0x11ec50e4bcb887a 0x2f362dd83d4943b) (w 0x24d25e7c23b0491 0x149c2ce4937926e 0xc7447b4bd188fa 0xc7421a89b097a7)) (q (w 0xf3c23f83f897ab 0x8f40794bd7866e 0x53410981a497b3 0x24be49783ba829b) (w 0x2f6e0be833f11b1 0xecc18c896d0949 0x13402185fc92db 0xb444c745fd8436))) (q (q (w 0x2f7e0f885f697bb 0x37a59ec2891679 0x15c1b049819302 0x17c40bc85b297c3) (w 0x15bc20d858097c7 0x15c4144858297cb 0x219e222886697cf 0x2e025f4c31906b1)) (q (w 0x2e0605e802d0056 0x179207ac27501e9 0x17d213ac1850bda 0x2a6a5f5c2d705a2) (w 0xf245924bed92de 0x2fc61cb836897df 0x15025f9c17104d1 0x8643304bf5878a))))))) (q (q (q (q (q (q (w 0x2fde2a384e08cc3 0x22b25fcc05506bd 0x11d42e44bfb82f6 0xede22083b697fb) (w 0x16ca5ffc47506d1 0x65c3ff4c018182 0x60445d4c0385fa 0x7b40fa84e09177)) (q (w 0x301e284816e980b 0x1e2a5e2c1331789 0x4a4525478b863a 0x1dcc2a888069497) (w 0x10405d80da9813 0x26b64d683029817 0xff2606c0150349 0x303e51285bb067e))) (q (q (w 0x30461b4847f12d5 0x1142609c41f0aa5 0xe5c4f0463b8c76 0x305e24083f9182b) (w 0x11425f6c33f17d9 0xf245ab4c1986ce 0x15be2b785849837 0x14542c14c1d886a)) (q (w 0x2a8615b8aa0983f 0x308635e85610d55 0x6840d281e7030d 0x19e452187129847) (w 0x3645128b00984b 0xf241ed849908f2 0x30a602080da984f 0x682615ca250b76)))) (q (q (q (w 0x18d42284c2d8066 0x56c0df8242985f 0x178420f8c230aa6 0x15c1998a270bca) (w 0x28942d685b70c52 0xfe405d80b7017a 0xcdc18f8c3186f2 0x2b762b88adc9867)) (q (w 0x10d42f985c90ca2 0x30de2b88582986b 0x9141ed8c3307b9 0x30ce3ab83c907f2) (w 0x56c0d181bd030d 0x1b2a61ccc231652 0x1a94161858f08d2 0x30ce60d8c329877))) (q (q (w 0x30c261ec2b70625 0x3082618c3f9066e 0xe441b449419282 0x30861fb8a2512e6) (w 0x154a61fc4991875 0x30d46174c4189b2 0x22413b4c2f8be6 0x145c32885cd0b6a)) (q (w 0x1b4c2a785470b06 0xbe4617839b09be 0x30fc36282fb0426 0x17360f3849907ee) (w 0x173408c81171849 0x6940d0842d08e6 0x126408a8013002a 0x28d41bc8c2112a2))))) (q (q (q (q (w 0xf241ed8c1b07ba 0x30ec36945cd9866 0x145c2f68c370232 0x192436282fb0426) (w 0x2f42e68c230bca 0x6840f389510932 0x30840098015034a 0x28d460583db06f2)) (q (w 0xf241ee8c1b1866 0x309621687848b9b 0x9b41378c4111c9 0x8542b685c9185e) (w 0x190c611812f090a 0xda430185eb0bb2 0x6840f384990792 0x1b4c4a08481034a))) (q (q (w 0x6941058115184a 0x30f4369421585e6 0x82c2e682151142 0x544a881a5022a) (w 0x306c05e8c210026 0xde46058c33146a 0x2c2c1e483db07ba 0x17361428adc842b)) (q (w 0x167a321c13b0d95 0x15dc2a9494185aa 0x17942f08c388aef 0xda256ec5ad0b6e) (w 0x2ca40d14c0b88fe 0xd4406d4b298342 0x4c06f4c2587fa 0xf741ed8c270932)))) (q (q (q (w 0x85435f4c278792 0xf2461283dc842b 0x20ec0f682fc9867 0x91c2fa86c5133a) (w 0x114420f85530476 0x18bc0808c2b0c7e 0xcdc611814b0b6e 0x2dc1a885ad0bca)) (q (w 0x2f41bc83f90176 0x1d5c1ee83db1862 0x10d451342478792 0xfe460d8333048e) (w 0xf241ed83dd06f2 0x26744d68300848f 0x544147824e935b 0x30ee21b8a269857))) (q (q (w 0x1a941e483f90666 0xf6c1ee8379048e 0x181c15142478792 0x1b0261fc1cf0c0f) (w 0x93a620c2fb049e 0x31043624c43820e 0x4c00a8951034a 0x8541e483dd048e)) (q (w 0x93c0ec8518848f 0x1b04620c61302a2 0xde43ab8a250cb2 0x31161e483db07ba) (w 0x83c0d181ef00f5 0x107c2a9823b0bea 0x30ec228806b025e 0xccc3178c230296)))))) (q (q (q (q (q (w 0xd4406f8337069a 0xbcc05e8c451862 0x1754512863f0b6e 0x16a42e085ad0bca) (w 0x1d5c05d83f9016e 0xf241ed83dd06f2 0x10d41998a2680d7 0xf6c1ee837900d6)) (q (w 0x30fa035c3c907f2 0x934127823b020e 0x172203dc2f30d82 0xc220f7c9e1072e) (w 0x9fc14d81ef05c6 0x1b04126824f0476 0x82c0f3807b086a 0xde400a81a1034a))) (q (q (w 0x25441ed83dd022a 0x2f4123806b0096 0x8541e4875707f2 0x28d46108c2480d7) (w 0xf241ed83dd06f2 0x16dc121407b80d6 0x15b45f783688487 0x1b02123c47f0902)) (q (w 0x137c61145c1842a 0x17242f6839b0bca 0x30860d081a503ce 0x93c2a7823b039e) (w 0xfdc0d285c1049a 0x2c6406d8379002a 0x12c1ed83dd146a 0xf24035807b0002)))) (q (q (q (w 0x2894199836880d7 0x73c0f3860680f7 0x93c0d081a50476 0x49c03d8015049a) (w 0x10ec21e835101be 0x201c1ed83dd085e 0xf243ab83f90d82 0x1ae10a806b184e)) (q (w 0x8561468155049d 0x16842d1841f17e1 0x7ba2e0c5b717d6 0x7be4f0875503ea) (w 0xb725f8c06b0d7d 0xe5c0fa83690c22 0x307e14a8c1e984b 0x30e2618cbf10d15))) (q (q (w 0x17cc42585db0bce 0x1ede05087b69877 0x30fe2a9825f1651 0x18a42ed85eb1871) (w 0x107c61d44b38966 0x2b7404584b30aa6 0x178420f8c3e95bb 0x16ec2db83690c52)) (q (w 0xd4419b8add017e 0xc41bc83c90666 0x1be43bd86f2883f 0x2b762dc80c28df3) (w 0xc7c20f45e98bd2 0x107e1e483f90eae 0x10d42e48285185d 0x30ee1428c36985f))))) (q (q (q (q (w 0x173632485cd0bd9 0x30bc19e8c230bca 0x6940d081e70426 0x19261bc8013002a) (w 0x1fe618f83330ff1 0xf241ed841f07b9 0x2b5c188441f9836 0x16ec2e04ad78626)) (q (w 0x30be21687ae8b83 0x30fe19e81770b91 0x154a549ca930be1 0x4c6064c4584e2) (w 0x1a845a586a2981b 0x2b744ce4b4b8d1e 0x1ebe3d786a495bb 0x308a623c13f0ce9))) (q (q (w 0xc42d74c498bca 0x1692626c3f91897 0x16961b385730a5a 0x31363ab83c91899) (w 0x93a61ec1411879 0x2182627c14b051a 0x93412781a505ea 0xde42e08013002a)) (q (w 0x93a2e0c3dd189e 0xda2628c14b039e 0x16841cb8c538ae6 0x7440d24c558b46) (w 0x31663d3871498af 0x83417a85f718a9 0x15cc1cb863a85eb 0x68a62ac5a10b46)))) (q (q (q (w 0x179c1a88337030e 0xbd462a82d70be2 0x31640c3c96b0ee6 0x92c0a8814b04fe) (w 0xc4626823d049a 0x10b42bc875707f2 0xf241ed83dd06f2 0x70416c85a485eb)) (q (w 0x199419b87650ff2 0x1e8c2dd81510296 0xfe40188239017e 0xf6c1ee83790eae) (w 0xbd617a85a58792 0x93c38a827f0f4d 0xc0a783250b82 0xf6c1ee842d05ea))) (q (q (w 0x1d5c1e483f90062 0x169217acbf1083e 0x1c122d2c7a3029e 0x9fc0a087a71056) (w 0x93412581511057 0xf6c2168c4d047a 0x20ac1274c598792 0xf7462c814f064a)) (q (w 0x16941e483db085a 0xd4419b8c229057 0x192a62cc5ad0bca 0x52c3b2464b863a) (w 0x20ac61847658472 0xbd620f82f517e2 0x1b2a3b2c1510ec9 0x61c38d42f585ea))))))))) (q (q (q (q (q (q (q (q (w 0xde43ab83f90062 0x92c1e483db07ba 0x10d414481ee830f 0x8f412581871057) (w 0xfe40a7814b189a 0xf241ed83dd06f2 0x10d414d81ee830f 0x8f411d85c10e36)) (q (w 0xc40c3824d049e 0xf741bc875707f2 0x1b4a0c3c3c907b6 0xfe411e824b1056) (w 0xf241ed83dd06f2 0x278421b82a283df 0x181461184dd187e 0x31442f885b50bce))) (q (q (w 0x6840d2823b03ce 0x53c009824d049e 0xde43ab83f90062 0x20ae1e483db07ba) (w 0x8f4126814b03dd 0x61c179882b189a 0x2fc417a841f0b4a 0x30fc2f38c22830f)) (q (w 0x16820f7c1a10be2 0x168a17ac57504da 0xa8c0d18beb03e2 0x172430483511252) (w 0x10ec2178b010c3e 0x92c19982f5087a 0x53c0a58c4d047a 0xf6c1ee880707f2)))) (q (q (q (w 0x20ac62646098792 0x1824126823d0b82 0xf241fc803107b6 0x2fc420f85a50eae) (w 0x1dec41b4187830e 0x1dec2b087468b4b 0x53c2d745a58b4a 0x2b740d245c18062)) (q (w 0x93411d8c4b0026 0x1c2a2e0c0310b82 0x10d42d287510ac2 0xde421681510ff2) (w 0xc462c83dc8b4b 0x18263ab83c907f2 0x181421b84350545 0x31440f385b503de))) (q (q (w 0x182400981a1034a 0x1694126824f0476 0xf6c1ee83790b82 0x1d5c1e483f90062) (w 0x18d419985f28b4b 0x18ba228c37908a2 0xccc19b85c18c3e 0x15f4304c5530be7)) (q (w 0x1b4a31ac37908a2 0xf2431a84350b1e 0x15da415c27f085a 0x15de19985f30c3e) (w 0x20ac4508437050e 0x8f4126824b02a2 0xf6c1ee83790b4a 0x2fc420f83c907f2))))) (q (q (q (q (w 0x10d442545a5830e 0xa245e7482b888e 0xd8e1b18c1895bb 0xde43fc862f1825) (w 0x1e8c1ed83dd02a2 0x2f3e19b83c90472 0x2f3a60cc14f0f45 0x2fc0608c190b6e)) (q (w 0x308e1bd8586979f 0x107a61fc7850d81 0x16943ab83f9179e 0x2b841ec45a58792) (w 0x15dc622824a95c3 0xf242f987f9047a 0xf24217843b07ba 0x1d5c1fc803115c2))) (q (q (w 0x10f457045778792 0x61c1e483f90aee 0x230a0c3c41f0b4a 0x19646204577856e) (w 0x10f4192823d0b76 0xf6c1ee824d0876 0xfe43ab803102a2 0x4cc4064ae18792)) (q (w 0x61c57085a4979f 0x16964ab86c0830f 0x1b320c3c187083d 0x255e369841f8ef6) (w 0x2b861e483db085a 0x310618b83390ff1 0x191a616c02d1859 0x1b3a323c3c9063a)))) (q (q (q (w 0x31363618c4b8aca 0x1b4a628c0290341 0xbc62846478c8e 0x2b82616cc2d07fa) (w 0xa6412746478c8e 0x8f42dd4c518296 0x9341928a9d18b3 0x5441ed83dd0c26)) (q (w 0x8f41ca8b8e953b 0xf741268a9d064a 0x23a54ec1510792 0x2fc1fe408f817e) (w 0x313c2d489fc98b7 0x92c11e824f029e 0x1144ce89c693fb 0x16d24e3c61f0b92))) (q (q (w 0x145c0d18651041a 0xe541fe8029005e 0x8ec2c189fd138e 0xa44627824b0a96) (w 0x8f43fc8b8e938f 0x22ac27247f98792 0x189c3208177090a 0x27f642586010b92)) (q (w 0x18a4272819906bd 0x6740cc81f6971f 0x18442fb82df06be 0xe741cd8481171e) (w 0x18d42a989fd0722 0x92c0a582890afa 0x10f445087f9049a 0x28d41ed8447138e)))))) (q (q (q (q (q (w 0xeea0cec3c907ba 0x5d41af81a3041e 0x172419c80450c56 0xa41af41758c02) (w 0xe761c883fd05bf 0x8ec0ba87f9872a 0x5d24e3cc2d0296 0x92c1448635073a)) (q (w 0x674616814b138e 0xf6c223843d1142 0x5d61e483dd146a 0xa6c0f381ef1841) (w 0x6840d2854f0476 0x53c009824d049e 0x28d422381750002 0x5d61e483db07ba))) (q (q (w 0x30d20cec37b0a2d 0x12120f7c447041a 0x19040f782fd17d6 0x106c21e861f0c02) (w 0x4b44d141ef888e 0x17d40e185d70c1a 0x145c3138654873b 0x5d232ac5530b06)) (q (w 0x5d6323818717e2 0x5d40a88c2d1539 0x5d60c38bf10792 0xe441cd85bb171d) (w 0x154c1fe89fd017e 0x52c144857d0c6a 0x28d4125843d088e 0x22841ed83dd0f46)))) (q (q (q (w 0xf2411c8abb1832 0x268e0bd84e48c6b 0x271e1ca839106b1 0x5d43238635030d) (w 0x30e20bac17515fa 0x22c1fe88c506a2 0x105434c46358b76 0x191e216877a882b)) (q (w 0x185c2f04a9d8d9a 0x2ca401783fc971f 0x187c2f08339008a 0xf6a3fcc0010ff2) (w 0x1b0a54ec3c9153a 0x15843754c218ac2 0x30d62cc8552985b 0x23fa61cc4ff0999))) (q (q (w 0x90461a88ff817e 0x30d418f85ba986b 0x68261ac3c90c5e 0x2c8c2dd80150026) (w 0x31740bd8c3498bb 0xff40168b28986b 0x17742d680c102f2 0x31760ba86c08bbb)) (q (w 0x14942a7895d0b4d 0x25760bd89a309c6 0xd6262fc45706e1 0x8fc2a9437586ea) (w 0x318e11f8c4498c3 0x3196060833907f9 0x1a42630c57118c1 0x1e043454c678ac2))))) (q (q (q (q (w 0x4cc0a086b298d3 0x31b645786c298d7 0xfc1af4c6f98d2 0x1af2638cc6b01ce) (w 0x2cc63880a10572 0x2c841ca839107fa 0x31ac2238187146a 0x6541e483db15b6)) (q (w 0x1052635c8950d8a 0x31ac34c86890276 0x1ac2b483f107ae 0x1b140ca818708e6) (w 0xf6c216889515b6 0x65462e44158792 0x105654e86d3082a 0x30d254ecc6f0d81))) (q (q (w 0xf24123861f0ff2 0x61c240847f02ea 0x2a7461ac447032a 0x1ac1e4876f07ba) (w 0x105423d86c502ea 0x10565708195030e 0x30e06185cd0b85 0x15f42e6cb850be1)) (q (w 0x175c4ce4a9d850a 0x195417f8571025a 0x2e1612f8261153a 0x7b462ec12d0601) (w 0x17640ad819f00aa 0x2a74314820d0bc6 0x15f42a982950966 0x1540cd8c5c8967)))) (q (q (q (w 0x175c30682e506be 0x13940bb85f50386 0xff42d7808b0966 0x2c841ca83910736) (w 0x12ce14a82850ff2 0xe7610682190739 0x175c2bec0550259 0x67c0d1815b0bc2)) (q (w 0x56c0f68a9282b7 0x15c41ce82fd0606 0x4b4181415b8caa 0x17641af80550336) (w 0x151c2c185170cb2 0x56e0ad84df09ca 0x183c2eb8bf90259 0x84c17e830305ca))) (q (q (w 0x22c0ad81bf037a 0xe441cd83fd0b5e 0x12cc3fc8b21072a 0x61c51a806b02ea) (w 0xf6c223889515b6 0x56e0ca84150792 0xff410682130185 0x540098649034a)) (q (w 0x1fe444a8adb0006 0x28d41ed844707ba 0x1ac0c38175082a 0x27f2061c3c9032a) (w 0x6920cdc285052a 0x84c0eb83030afa 0x17cc0cd81ef0b06 0x17ac2ec86350aa6))))))) (q (q (q (q (q (q (w 0x12042b682470bc6 0x5d43fc80c302b6 0x61c51a83dd00d6 0xf6c223889515b6) (w 0x30e0ca84150792 0xa540adc2d30be9 0x4b44ce8b490602 0x1754317805518c2)) (q (w 0x22542ee85b7164e 0xe6c4d181750ff2 0x2c841ca83fd017e 0x2b6c51a83dd186a) (w 0x61c03583db088e 0x30c1e48195082a 0x84c10c8b84825b 0x4c0d281a1041a))) (q (q (w 0xff44d1812d002a 0x30d459083950736 0x225456d8a3507ba 0x30c1e483db088e) (w 0x6540358187082a 0x7b4472406b95c2 0x15ec25b40c383e2 0x1ae60d806a825b)) (q (w 0x160a0baca9f1641 0x4ec3d041878a96 0x1ac35f419b856a 0x7be11c8aba837b) (w 0x87c114884d1421 0x190c35242e595ae 0xc4c11482e8873b 0x233c3604229861a)))) (q (q (q (w 0xadc160839e882b 0xba43cf83108583 0x8a611482bb0556 0xb9c3cf44b38f26) (w 0x23c2173c313061a 0xb9c15588df0f3e 0x15ee4a68aa2896f 0x1b322bec4bd02b1)) (q (w 0x152c12445d59036 0x17ce434868a8bbb 0x183659083950d86 0x17ce1e483950be5) (w 0x17d226dc4db0309 0x1b32307c281051a 0x17742c246359612 0x1ddc54288d88c87))) (q (q (w 0x142428d84d28c93 0x1e7e29285a68cab 0x19d23e0c7c10d49 0x163a3fcc6a50262) (w 0x1ebc36942b18562 0x1dbc21f843d085a 0x106c1e4860c8f5f 0x1836369876f088e)) (q (w 0x2c82467cc2f0edd 0x233c35284490be6 0x18343b7841b0d86 0xde41ee45f38f5e) (w 0xf24467cb210c1b 0x23c63d7876f0836 0x284073803f164d 0xe5454d80b30f82))))) (q (q (q (q (w 0x17cc3d788f10d4a 0x1b3c3bb89568be7 0x10ac1b848f18aba 0xe6c478495781f6) (w 0x112c2248b21072a 0x1dbc20d842d0be6 0xa1417f45f38f5e 0x17ce2b085f28f5f)) (q (w 0x106c21e84471641 0x21ae43583950ede 0x1b2a2f9c5f30d81 0x1eaa478c76f087a) (w 0x3d404747ab819a 0xf7400a85b311fe 0xf240f78239049a 0x309c34540f58ba2))) (q (q (w 0x27f605e8c329347 0x1c1a4d1c9a30d95 0x1c2c20f8bed0aba 0x12c414089549423) (w 0x157411e87070496 0xf7420f83250b66 0x1bf421683c90e16 0x1c2c03586d90966)) (q (w 0x10ec42580f511e2 0x10fc4d184791602 0x28442f9876f0836 0x212c07a88f1085a) (w 0x10fc23c8b010876 0x15843b7841b0be6 0x106c467441f8d96 0x18fc07a86388967)))) (q (q (q (w 0xf2420d84b306c6 0x18e609d86c481eb 0x1c5a467c5db02b1 0x271c25948f18aca) (w 0x16a414d88ce8967 0xc7418f8ab50f46 0xe541fe80bf0966 0x125420d806b1642)) (q (w 0x21ac22383c903de 0x107c3b785f31842 0x136e26d85528967 0x12543b784b301e9) (w 0x3d62f98c21083e 0x176c2a984bb02b1 0x23c2dd85a90c62 0x5414381050532))) (q (q (w 0x112c3d1824b07ba 0x30840f7823901ea 0x106c03583c90be6 0x12c4551408f8ede) (w 0x23e04786d481eb 0x41609d82bd05cd 0x1a4a20fc1630ca9 0x2c1c34544b39696)) (q (w 0x18c6290858a8be7 0x1b3a435c43d0da5 0x255619b88cf8aba 0xfe24d1c0a10d49) (w 0x1b324aac3c912aa 0x23c4aa49c796ae 0x25562b2873a811f 0x92c1ee823d1881)))))) (q (q (q (q (q (w 0x28461488c1d0792 0x1d2a542c28d16b5 0xa3c55a4a938aca 0x2a4e549870a953b) (w 0x1b52551c27f0b1d 0x10fc35e408f811e 0xb9c46b88de9577 0x235e0f6818485cf)) (q (w 0x2b1a56bcb2311fe 0x258c2c884b10292 0x1594350869d0d36 0x1a4c348895b152e) (w 0x11ec5ac831f144e 0x10b41ee837915b6 0xf241ed843f085e 0x17cc36081bd011e))) (q (q (w 0x31b22f9c08f08f6 0x256e44a85f3073a 0x1b144ad89fd0d15 0x1d9c361495b8d82) (w 0x2b6e53386a0958f 0x15943668b470d9d 0xadc4b18a970292 0x45463486d3158e)) (q (w 0x22bc533870a958f 0x6f42f9895b158e 0x256c5638adb13fa 0x1b0436281bd0be6) (w 0x166416d84da8be7 0x18ba26dc26504ce 0x9cc096855309ae 0x15b42ce82f5186e)))) (q (q (q (w 0xfe4612859c825b 0x2fc620462f8792 0xe5c30f812d0c5e 0x10d41ee83f90b3a) (w 0x1d543b78757088e 0x18be04783c90ada 0x1a924adc03f0361 0x1b2c2ea844b0336)) (q (w 0x1a920cdc3c9148a 0x66c13f82b5117a 0x1b4a0cdc08f08f6 0x11ec3c085d594ce) (w 0x268c0cd48bd811e 0x17cc0de88bd112a 0x1e4a0cdc6c10d8a 0x17cc3c0876f087e))) (q (q (w 0x96c0d58308917b 0x10d419b87f09347 0x7d44d1827f0fc2 0x39c1fc89e1072e) (w 0x1d5c16680b317de 0x23c1e4856d0eaa 0x6f42f9819b117a 0x17560de88bd0baa)) (q (w 0x310419b80bf1525 0xf741fc86bb086e 0x299c1e487570ede 0x22f42ea80a10c5e) (w 0x1b140cd85f3037a 0x301c0dc419b8d82 0x17ac4cd45d58362 0x7c401985f3830a))))) (q (q (q (q (w 0xff4572826909ba 0x23c16a84810792 0xc7c1ee462f80d6 0x268e18f8b64917b) (w 0xe5c26e81f10be5 0x1ac16a85a3172a 0x1d5c1e483f90062 0x196c4e349fd811e)) (q (w 0x1a2a4e3c3c9037a 0x268c1ee4ac79866 0x2b6a570c3c915b7 0x2b1c34580b70176) (w 0x23c240847f0792 0x2b6e05e868a958f 0x1a92583c5650d39 0x7ec0d84b27912a))) (q (q (w 0x17c3d5818f0ff6 0x1b340078163152e 0x1eae05280990da6 0x1eac41b841f0e15) (w 0xf241ee8315063a 0x6f44e380a1164e 0x2b8220fcac7037b 0x66c04782d511fe)) (q (w 0x120420f862f0182 0x107e047819b08fe 0x1822317c1f50a59 0x18261e4856d086a) (w 0x2b9a3d5cb070d21 0x289412189c78c52 0x2dc18f831d1882 0x25ac19b87ab0f8a)))) (q (q (q (w 0x1d5c1e483f90062 0x6f4047819b083e 0xb343dc87fa837b 0x107c4fe81bc8487) (w 0x227a0cdc6c10336 0x6f636986c50f02 0xbf220fc1d70491 0x12aa3d5c59f16be)) (q (w 0x75c0ac49fd877a 0x2b1e148824f0b06 0xa408e83bb06bd 0x3dc0ea83fd0212) (w 0x8ec0ac89a31882 0xa3c3b9824f047a 0x11ec0cd806b0792 0x180c2e786010c56))) (q (q (w 0x11fc1bc83690bc6 0xc7418f808f0902 0x42640686c481ef 0x1ac18f831d158e) (w 0x1a94047856d0336 0x178c23d844b0f82 0x120423f837906d2 0x3dc0de41d5811e)) (q (w 0x11fc1bc84810c76 0x3de04781d508f6 0x1f120dec92705f9 0x182207bc76f01ee) (w 0x75618e8c41047a 0x15f207bc0f70d85 0x160c12781d7002a 0x18e4406457d8522)))))))) (q (q (q (q (q (q (q (w 0xf2445086a50d8a 0x15b412385e30afa 0x1ac0cd87c5011e 0x91e047847b0d96) (w 0x4c00a8c4301bd 0xda40cd8c33144a 0x23c240847f06f2 0x11ec1bc863b0d16)) (q (w 0x1f14047848108fe 0x1b0c3b7824701ee 0x4b42be82dc81ef 0x180430f85df0c16) (w 0x15b45f784351056 0x27841cb83dd03ea 0x1d541ed83c907f2 0x66c047806b0792))) (q (q (w 0x4143a5412d81ee 0x4160c886b70e2e 0x16bc146823d0b99 0x114416b8573156a) (w 0xc41bc83c918aa 0xcdc18e831f12d6 0x4142b98a868323 0x2702082c49508a2)) (q (w 0x114416b8a251336 0xc7c1bc8c550322 0x1ec54e4191866e 0xc7c0188379086e) (w 0xfe40478b590322 0x66c07b87570792 0x31a20c8c49500f7 0x41421b82e7144e)))) (q (q (q (w 0x2d6419b8a9311e2 0x2cc24a8379063e 0x1d5c0c883c907f2 0x1f1409680f7011e) (w 0x8f40ac824c820b 0x2ad42d785e3051a 0x66c035807b1602 0xc7418f87570062)) (q (w 0xf241fc808f16b2 0x22dc5a2407b81ee 0x3542d78793010e 0x23c44aa843f0166) (w 0xc7c19b841100f6 0x4b42b483f107ae 0xc406a81050f8a 0x3dc3ab83c907f2))) (q (q (w 0x10bc5138b06810f 0xfe45ac833712aa 0x23c1bc831f0792 0x3dc3e28087020a) (w 0xf72043c76f0d86 0x2fc40cd8a1100f6 0x3dc04383c907f2 0xf7421a81d480f7)) (q (w 0x4161e4856d17de 0x504082889f0dcd 0x66c047807b0db6 0xf241fc86d91862) (w 0xf6c07b806b010e 0x74c0ac407b8792 0x178c126824b020b 0xc746208b01047a))))) (q (q (q (q (w 0x10bc1e48b59063e 0x3dc1fc808f0f8a 0x66c1e4807b0dbe 0xf241ed806b010e) (w 0x154c5ab862880f7 0x136c13285eb0b32 0x8e41e483f7066e 0x268c1ba8368810f)) (q (w 0xff445e80bf0b76 0xf240f7806b010e 0x120423f819b00f6 0x16ec4e3406b811e) (w 0x1f1418f831d1346 0x8e40478b59066e 0x2fc40183c903de 0x1ac03d819b0eae))) (q (q (w 0x2032035c3c907b6 0x6b4078407b8276 0x4d420780ea810f 0x3de33583f8811f) (w 0x7d4096c1d90541 0x66e1bc863a8323 0x2c20eac43d0c45 0x2c60488009019a)) (q (w 0x7be12a87fb1119 0x1292123c47b0ead 0x2f4093886912fa 0xff629b854085cf) (w 0x133a208c37706b1 0x22e2228c51b0a12 0x50453344db8586 0x7e43fd8a968afb)))) (q (q (q (w 0x29d20fcc1b70376 0x11cc3a94599881e 0x173e0318b128b9b 0x28605082bf04b5) (w 0x7e62e7816303f1 0x20fa123c0bd048d 0x8e26884cf0046 0x11ec3aa44d184ae)) (q (w 0x1aa415e86ec8b9f 0x180e0f8859e8bc7 0xcb209cc1391485 0x12041fc416582ca) (w 0x14240fc432d867a 0x8c52241f99522 0x6f616b81bc8c13 0x139a315c04301b5))) (q (q (w 0x28941b444e78a4a 0x1aa616a876c8c77 0x20ca373c5550da9 0x10d42e44773866e) (w 0x12ec1ee4803888e 0x203613f88fa8977 0x20ce13381ed05c1 0x20fe2a183bd16d9)) (q (w 0x1b0a446c0bd0d51 0x228636282910eba 0xc4a45bc2051059 0x2da2154c1330552) (w 0x22e63ae827f137a 0x139a47dc1811049 0xa340ac44e78662 0x5624aac24b049a)))))) (q (q (q (q (q (w 0x66c1ed497d975a 0x16dc5f5499b87ba 0x56e167815a937b 0x181a4e3c011049d) (w 0x29161368a1183a6 0x1b0a543c55b0e0d 0x306c3664a918ab6 0x2a762cc86ca9527)) (q (w 0x1d9255acb9b0309 0x155c3674765829e 0x10bc62083f8958f 0x11ec05f83db07ba) (w 0x2b8623d87570792 0x2a1a573c3b306c1 0xee44664a878aae 0x12c40a884c0919b))) (q (q (w 0x2c4e5ab8704960f 0x1b02593c2b710b5 0x2f44394b45856e 0x93c5098612968f) (w 0x15f444e81dc8c27 0x15f615b8141081e 0x284e36f84f90e71 0x1afa5a5c53111bd)) (q (w 0x1b5a5adc6cd09f2 0x11425b2c6f309f2 0x295c1a3445182c6 0x2d4c28d83a30d36) (w 0x237c29885430a7a 0xaac15d883d0466 0x20f6278806a868f 0x228a52bc17b168d)))) (q (q (q (w 0xdc0334aff95fe 0x2db605e86c2968f 0x2e163d181050eb9 0x230a304c1630c11) (w 0x146c267816b03be 0x117622e858e9737 0x2dca583c4ef160d 0x14dc29d4bad85aa)) (q (w 0x2e6e2838b9a97db 0x133a5f8c17109cd 0x16dc3074bf989fe 0x306e30f8bea980f) (w 0x3ba020c04101b9 0x8ec2e44c1d8faa 0x309e13c82c6984b 0x68a124c14b0491))) (q (q (w 0x7c1c34c2f808a 0xe1e2018b98803f 0xb123cac1010f29 0x10145c542c589de) (w 0x24e60e8893889df 0x2bb25bac4f316e9 0x5fc4214aed8a0e 0x2b5e0028ad69087)) (q (w 0x15ac2638a37065d 0x162c20483e7070a 0x13b458b438588c2 0x2c5e14e8b60898f) (w 0x2a4e1eb8aed1525 0x48c576c05301bd 0x2a4e54986d096c3 0x9322c8c42d0b21))))) (q (q (q (q (w 0xabc0104b8b829e 0x48c52186729733 0x7ec2a14c31822a 0x2d6c0354c33955a) (w 0x13ac3714c359526 0xf6a370cafb0dc2 0x21022c8c3c90b22 0x2fc42d1484185ee)) (q (w 0x2bee23d87fd172a 0x133418a864707b1 0x77c0b546478a36 0x191c61a416b97f2) (w 0x2a4c03584e90792 0x30d62ae86d48c8f 0x30de37984eb0de9 0x2a4c620c89300d5))) (q (q (w 0x310e27887429527 0xc0c105881d0a89 0x93c0a48654903b 0x16441ee827f062a) (w 0x2a4c28d86470792 0x13c438345918d82 0xb9e1e482e68cab 0x1f1406f83510ff9)) (q (w 0x163a62ac3c9024e 0x13dc6214c5d8ff6 0x31a627b869a9887 0x14c454c883f16a5) (w 0x20fe62e81c90446 0x191c2c884511525 0x191e140824a8b23 0x932309c1510c25)))) (q (q (q (w 0x2dc06c4a93847a 0x93c0ab864e9533 0x16443634b53842a 0x289c1e787fc98d7) (w 0xd5602683b106aa 0x1aba0fdc1fb0395 0x2d4a636c46108d2 0xbdc5a94c6f8c1e)) (q (w 0xa0c4d54c7185ae 0xf3c2b984249357 0xa642fa442588fe 0xc843d64c73850e) (w 0xcba3d6c157120e 0x4c261437f86fe 0x31de2b286c298eb 0x290e521811d0ce1))) (q (q (w 0x2b942928b7f172d 0x2dfe05e8bf3017a 0x2e040e9826d04e9 0x99c58c875d03da) (w 0x2f411c87a316d2 0x2a545f8878c9703 0x260c5c04bf1902a 0x1b0405e82390f46)) (q (w 0x260e63b84d51632 0xa3412781cd0605 0x11ec05e8bf097e7 0x31e6155822e97e3) (w 0x2bea4c1c9830d15 0xffa57dc47b0eb6 0x31ee06082670066 0x280e3548a031009))))))) (q (q (q (q (q (q (w 0xdc2618cc3105fd 0x49c17f4c7d8652 0x320602180dc98ff 0xd72624c5ad1891) (w 0x2ec0204c8386e6 0x320605d8c808083 0x2ade0a8814b156d 0x2ada504c3151411)) (q (w 0xdb42484ab78472 0xf3c1fd4c8586d6 0x280a644c47f190f 0x290a501c5f10bce) (w 0xf445c34a43822a 0x128c4818960970f 0x139c3fe4961967e 0x1f943ad85a302e2))) (q (q (w 0x1ffa273c2d508f6 0x1b0a645c2db02e6 0x2462646c6a514b2 0x1fc50349198182) (w 0x102c23084af01c2 0x1f0614787c0991f 0x1afc3e087df0605 0xa3c03747c1822a)) (q (w 0x1b0c3c486a50daa 0x323c09a81150aca 0x1e2636086cb1306 0x31aa3efc32f1515) (w 0x3841b847898f12 0x9fc147838118da 0x324611c8bc698db 0x2c1250bca170ad5)))) (q (q (q (w 0x24c41854c938472 0x9fc3ae49318b1a 0x325e1198931192b 0x230c64ccafd0d99) (w 0x2b444564c9b84fe 0x1b3446188df0a6a 0x2dcc1668c9b178e 0x325c35f84f302f6)) (q (w 0x2b4636286cf0472 0x116c2c48a7f0921 0x5444a944918b4e 0x2b465688c2094ff) (w 0x13fc0b54c978aba 0x15341fc416b8a36 0x327609e83109937 0x19d264fc3b90d01))) (q (q (w 0x5b42d24ca18772 0x8bc13e80fd0016 0x24c41748233044e 0xf8c2c685211186) (w 0x288c5a2858f08b6 0x30dc2588a0881fb 0x1dec37c858b07ce 0x72c17485350922)) (q (w 0xaec15586f5045e 0x9f62ae8579056e 0x230c36082c110b5 0x3f41f8849504fa) (w 0xee01d807081fb 0x1c60e281c705e1 0x1b3c35f8b070d99 0x155c64a858d0a22))))) (q (q (q (q (w 0x220a0e3c55b0d86 0x2e6c0e3427d8236 0xbc60298676838f 0x146c3bd83e10999) (w 0x12462068a7487c3 0x1a8a266c40d142d 0x169626685218aaa 0x1be615b889d164d)) (q (w 0x1be4593850707c1 0x29fc39d46f98d8a 0x1bc439e86df0e72 0x22760a08c8e90b7) (w 0x25ca498c4610c25 0x1bd433584c71012 0x2d9437986d70a1e 0x13e449846f78dee))) (q (q (w 0x202635f86d10d9a 0xff21d4c3a90a81 0xff615588df045e 0x15742d3850f1865) (w 0xef4230848f0a66 0xadc4e289629413 0x271658686c292c7 0x285e230878712c5)) (q (w 0x1a8a53fc0a915c5 0x2c1e53f8ae398ce 0x11841f6890b04ad 0x28244ab490b951a) (w 0x2744f184610f6a 0x242e36a8b991216 0x130a4abc1970cd1 0x220a0a9c1530642)))) (q (q (q (w 0x237c2c74a098232 0x2d961e78752964f 0x11842c7827f0495 0x2e6e263869c9733) (w 0x2e6636082391731 0x1ee40698b470ba9 0x8cc47988a30312 0x2e6436140d3838a)) (q (w 0x22742308b2701a6 0x202c51748f387e2 0x1a2c205807f192a 0xb1c13d842a9017) (w 0x278c2c7863106e2 0x1a3c37d8c8f026a 0xdc2163c80b08c2 0x202e205807f13c6))) (q (q (w 0x169a163c2c715c6 0x9ec0e585351792 0x1d32571c4890856 0x15042828525098e) (w 0x308436a4b4795de 0x2c04e8b329733 0x278c1b8842b01f6 0x118462e81c90f6a)) (q (w 0x9444ad80de8017 0x19bc0c4832f07da 0xdb42c787670e1a 0x2d1a0e4c22308c2) (w 0x7241b8851f0786 0x1af440586a30232 0x1ed400587470e3a 0x2e2308c5d0446)))))) (q (q (q (q (q (w 0xfb20e4c5e70cbd 0xeb4086834b159e 0x27f45568203184e 0x18c4247855d0b4e) (w 0xdac230858f0a66 0x9461f886d5077a 0x80c1d6803b0695 0x123c2d389fd028a)) (q (w 0x14dc1de836f06d6 0x19b201dc78718ba 0x18045128c0f0842 0x14bc32e86650cbe) (w 0x2c3c3bb83210632 0x1d342588337097e 0x141401d87470d46 0x15042a1851109d2))) (q (q (w 0x31740f282230a6e 0x29fc1de838d07e2 0xee23082510f6a 0x9462308a370fbd) (w 0x2202197cad31131 0x3821a5c17b066e 0x1e7a1b5c40b0282 0x2f45cb8899059a)) (q (w 0x24604880ae86db 0x1cea1d6c40d0ad5 0x24c437643ed866e 0x19b6230877a8857) (w 0xffa337cc7d1515 0x2e7c442479f88e6 0xb145e389530632 0xb1625884f702a2)))) (q (q (q (w 0xdb605e879f06d9 0x2b423cfc2d90be9 0x26442c747df85e6 0x233c5a686be9103) (w 0x1d6a4adcc210d9a 0x22b43b1875304c2 0x28de57e86be93fb 0xb12545c13d113d)) (q (w 0x131c2a883cf0a4e 0x1b542bc8aad8ea6 0x2b3e1f88b370d7e 0x2a2c08a8ca10945) (w 0x1b3c4c186c3113e 0x1b1412283f1166e 0x31641624acf959e 0xdec190847f06d2))) (q (q (w 0x216c5818bdb155a 0x1d043c4838d0e76 0x1b7c50986131222 0x15a42bc8a37159e) (w 0xb16366824512b6 0x60a309cafd0dd1 0x284e2a8885b950a 0x30ac3ed827f1101)) (q (w 0xb1636682c50d7e 0x7763c28a5f03b9 0x220635b811b0d39 0x1b0423d81dd0d89) (w 0x1b2c4ad82c50daa 0x28de4d58b4883bb 0x110e1d984430949 0x28da52fc20d0601))))) (q (q (q (q (w 0x187c4d649a99352 0x15343fe49ad9206 0x73426284c1069a 0x17244d583031272) (w 0x10b430f8c5d03ca 0x110c25184a10762 0x1a9c4b581211206 0xfc42bc86e90dba)) (q (w 0x26b4352434d89ee 0x1ed459f84a30762 0x48435244c588f6 0x11ec4b584c50d4f) (w 0x1b043da834d0daa 0x7764ad82c503ba 0x16b42f6804f0299 0x2d640f8852d0cba))) (q (q (w 0x3043ad85a3172a 0x2d343f982d5170e 0x77436542c592d6 0xd364d5830283bb) (w 0x227a0eec1dd0d99 0x3f436244c5822a 0x24e636a86dd848a 0x1b020cbc19715e9)) (q (w 0x2a644c0495b8f6a 0xd364ce834c9303 0x25ac1a680411301 0x166c0cb8668869b) (w 0x12c418182ff05a2 0xfdc0cc88d8832f 0x144406c80df12a6 0x12040cb827f0b26)))) (q (q (q (w 0x297a1a6c34d08fe 0x5ac56843f785ae 0x1b0436a851b0b1a 0xff4488416b9272) (w 0x5a49cc51b1186 0x1b1200bc08103c2 0x10b424f83af1272 0x7740b5847b0ef6)) (q (w 0xdc429986d482d7 0x129410583af0a82 0x2644090827f0606 0x10b4235845b0a36) (w 0x116e28d858d0ef6 0x116c23d86a70941 0x5ac3bd846d085a 0x178a0b5c6cb03ba))) (q (q (w 0xd5406f41dd9542 0x289222dcb3f0946 0x2ba4251404b8096 0x84c181446b88f6) (w 0x18bc2ce45e38526 0x24e62a4875b0c5f 0xffa4c0c61f0cc6 0x1d4c19b854d0af6)) (q (w 0x11d421984a09323 0x26b624a816a8867 0x15341e788c91629 0x28de456875302fe) (w 0x2a861798ad10e99 0x2ab62a18531164d 0x1bd2567c2330a0a 0x10b451b8acf1542)))))))))) (q (q (q (q (q (w 0x128459f83af0762 0xc4a550c9ad0946 0x26b41198115192a 0x125401e8aa10d82) (w 0x10b45564aa1935a 0x2ab625184a1075e 0xb3455681150621 0x27f4367850515f6)) (q (w 0x2a864d682331542 0x1b52567c7df0da9 0x1d72574c1150452 0x14145564b03820e) (w 0x26b41198ae9159e 0x179c4c88c4c959f 0x19ca574c19512c2 0xee457486ab1516))) (q (q (w 0x2a2e25182330fae 0x9fc16688610495 0x2a2c08a83130622 0x26b41198aa1159e) (w 0x26b424a803d0d82 0xc4410188de9517 0x1b0a041c0830626 0x1b5225bc115096e)) (q (w 0xec451b8acf919e 0x2d4a51bc4a3167e 0xac42c781e504fe 0x1b3409086a508da) (w 0x31ec5458a370d8a 0x1ed43524ae98472 0x1b1436081211667 0x28de5748a371516)))) (q (q (q (w 0xa342d181f11405 0x25ac3ae880505aa 0x26061e789809407 0x7c43a98b590be5) (w 0x2e542d1875b0182 0x65436282d50fe6 0x17ce51b8a8b135a 0x1d8c01783d10bd1)) (q (w 0x17a645687531322 0xf3c2f2863708a5 0x212a229c7531322 0x15241e785e717a2) (w 0x313231bc7531322 0x3544d681950bd2 0x1df22f9c5f30bd3 0x15e4284851b14ca))) (q (q (w 0x10b425183af096a 0x17cc4d6877d8942 0x7e452c86c0946f 0x28de2f989ad146e) (w 0x2c0c24f83af0a89 0x2a8433c86ed046a 0x26b4284851b03f2 0x28dc08f81210be6)) (q (w 0x10b43bd85f2946f 0x2a843624a8b8942 0x27f64fe8a029543 0x1af41e0853314a5) (w 0x1dec23689111326 0x3da299c5090af2 0xb544fe8afb0eb6 0x7e455081290a66))))) (q (q (q (w 0x17cc4d681950a12 0x3de2f48a8b146e 0x1c52299c03d0d81 0x2e243bd403d807a) (w 0x146c2848a65075e 0x17ce05f8c008bd3 0x12c40bf896d1191 0x157436788db098e)) (q (w 0x11ec1f88b370d9a 0x232607b847508f2 0x236c30081f113e9 0x9fc40e496d898e) (w 0x146c3bd88c3085a 0x14242f486c5103b 0xc9a2f4c8c9135a 0x23261af83590026))) (q (q (w 0x3dc1f88c21166d 0x142440e45e98bd2 0x232430a8b5c9327 0xcdc5f4896c93eb) (w 0x1b124fec55d0d9e 0x27f436642298452 0x126c23a847908f6 0x316a4fec0f70bd2)) (w 0x11b43bd4a0387a2 0x8a409086a5146f 0x27f42f48115135a 0x453)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,42041460313224997640678509976753258583),(11,515044718533180521813973803150),(12,103366240837765),(15,108313439338637),(16,1026924081684324520),(17,1044961021859758229),(29,5132014198391723349312987246608471),(30,564568365619160044439608262720),(32,391835709717291015),(37,15089828488003660734473),(53,66527433515093),(55,571992890830938144),(56,139650796011693),(57,85771571437601),(61,123708011634845),(62,53199193175658590463164552),(63,139102919524565),(65,76472232805451454317994120),(67,70427898747191049426509972),(68,1270064574820999191),(71,9187491944945446731924),(72,6641530511650326749316),(80,815247201072816281),(88,7822243731756700311687),(97,69827377356839),(105,5132006767426203655235171515703448),(112,1013430876934627488),(121,3173083187703512612868),(122,727940178971597763232290635782),(123,626462040823545577393659560023),(126,631425892452816802149168767028),(130,10773348932546904498180),(132,100616052645952),(150,32945590042491546430193692),(155,7121298999746992775313),(156,1013431976714281105),(166,3837377666631099293704),(169,468429893160738821),(173,1819489987813892140),(178,8449563661043385049253),(179,125906699329709),(181,9335061424722827747415),(186,237713202851774116047855476780),(193,17531416839961858464342022),(195,68726724984883),(200,274855634311405921422960656412),(203,11602018582973133514256548643260326144429311467552),(205,37480242601799905253564444),(206,1639370194458026028),(211,117110606307481),(212,1139534415213011140),(222,572024227247915055),(225,220455974060076),(227,1139547607003365429),(228,3006759),(234,4686035998007800537120),(238,1139514613868953628),(247,7084410011350776119444),(249,30239925592079),(252,1139536611954204825),(253,105015844151468),(254,8560158541147924627616),(255,7084252354570109820981),(260,14757823148216879308818),(266,55529699713069),(267,292766964148076561),(274,106115355779217),(276,631425892452636658164543791191),(278,1787959290313760772),(279,12953534641),(289,76471531784143406464417855),(291,4685909891720541560857),(292,270245118056177705),(296,9335079445721628975308),(314,30829748429675369062522886),(318,53329065648153),(336,19345063877848428137775132),(338,37478951172067865758367772),(340,869291496783978649),(344,139102986289309),(348,140200686035104),(351,103915996954781),(352,1148557006153883817),(354,314468205776462259270340501545),(355,626465669814996564478738284568),(356,9298023808193663434908),(367,468418346409451527),(368,4648867771589669011500),(369,106115690905654),(370,1148524019999645856),(371,29319845718424221232062489),(372,140200686117036),(375,1148524019664150688),(376,819734300642713609),(378,69825297096763),(386,563017029805154349),(401,68726255427661),(406,572013783364026447),(407,631406847849362325410199158806),(417,8191327264457945718919),(418,292766964148019217),(419,5132024103725463192213233569923096),(421,463918594066292761),(422,189337173157071174381895406344287610059348850340241433),(426,314466089897991988142162518025),(433,12839492374438441771036),(436,224306412503116),(437,8302025742199201210521),(438,77072858387118536547295257),(442,468425493705179204),(447,125358352932996),(448,9335065929974206136480),(450,139104932864213),(451,1139534415213011077),(460,38387453479846891496267846),(462,106113677393948),(463,106115624304809),(464,161084493905996),(468,1062972121566273712),(470,136904768659609),(475,563003284902903825),(490,15052948535398095282194),(496,1139538264443265237),(498,8560320693827206938773),(502,1035951066040688711),(503,8302007727800557535380),(507,571992889958408224),(510,9335115465172194959549),(520,490949539155984452),(522,139101174136884),(527,490925348289396781),(530,572007736318550042),(533,5132006767123935293290781512040489),(537,436899197472735261),(545,53331481591837),(551,29017651170518961356374044),(552,139103590326441),(553,168797336046051631798424677792044913328156),(556,8302021240249377882269),(557,4685909895568966287385),(558,139102919295133),(565,572010484829118496),(567,139101979771037),(584,136903493230745),(601,5608377720134768689176),(603,1139516819938656289),(604,37782953708079925550268453),(605,454917993894920229),(610,139101174423585),(611,60480052568151),(613,128106796458149),(614,1121513417351692441),(616,1044961021859897508),(621,1139510222534189209),(627,574473998380409084107232305202),(631,968391028141875336),(641,16711999704),(656,136899399237656),(665,8265100717856723771444),(695,68725651497020),(699,139103590424757),(701,727940178971584252433408524311),(702,9335174021312259989657),(712,16979255381),(715,4685972948162437439538),(716,136904298537113),(722,9187437914945064255512),(724,213856219611140),(725,14351814601070975533060),(726,216055242866692),(727,1992356458997280194564),(728,222855504085979434330626260996),(729,218254266122244),(730,213858904293420),(731,222652312633348),(732,3318039),(733,224851335888900),(734,486445941139333188),(736,3763586205431351590988),(738,3252503),(740,3320765255823988736044),(741,3350807),(742,122602459422802),(743,572025878663061566),(744,3350811),(746,54408155911284314405404804),(747,3318049),(748,3350817),(750,67623992074276),(751,3252517),(753,292758717542432797),(755,3252519),(757,3350823),(758,216057927548972),(759,14646976032994075500562),(760,217707194990636),(761,1787976884513071108),(762,222105241501740),(763,224854020571180),(766,121332028120386471392262094857),(768,216060075294796),(769,572024227046481959),(771,37479061866046405432672284),(772,8560320691076750287017),(774,51132995616845),(775,1819489987679658030),(776,3350847),(777,9371702663457861460021),(778,3252549),(779,3318085),(781,3252551),(782,3318087),(783,222657145061452),(784,14647120165776485146642),(785,572010485164728352),(786,84023517582450822507331602),(787,218259904036963),(788,224307217989731),(789,1677901831),(790,3318097),(791,110621398517228527652814911),(792,16980345005),(793,3187055),(794,125350500294741),(795,2576123542325352449751679662211112),(796,123705863938112),(797,27204041026120535947534340),(798,3318109),(801,563000534983155748),(802,3318111),(803,35738087759922),(804,906210194384796718875747663942),(805,76469022657601430123618345),(806,140202833862860),(807,2213848004917117108228),(809,2213848004917117394950),(810,1035927977974374454),(813,125906229469332),(816,2398315442904628437009),(819,959350843269857414),(820,2109620692289712716710386317246500),(821,1035926876180766772),(822,139103590686933),(823,76473007712840831697854670),(851,85768417058849),(852,571992890495377430),(878,631425892452762758953640321088),(880,1035953269896061033),(883,2039934),(887,689132662241525788),(891,5030607103039098878691669545746457),(892,9335174014714384810048),(937,56631157776466),(938,69827377741886),(939,51682885672982),(940,463906499438460975),(941,69825297276990),(942,4026982453),(943,106115020071065),(944,3837386676579804168214),(945,56631157776406),(946,314454301432251563378183651334),(947,47832447057945),(948,67624126308374),(949,51682885394454),(950,34088551882774),(951,6174728277),(952,99516071190662),(953,572013784035156053),(954,45634095063069),(955,495453140528439366),(956,990910679572979865),(957,16980418780),(958,76473007460572723923124256),(959,192970331111500),(960,106113677860960),(961,7969862718693315772512),(962,139102986444981),(963,139102986346669),(964,9372085527155850346583),(965,468429892288667684),(966,572017632124526614),(967,572008835561603134),(968,572024229194113079),(969,106113677860892),(970,88521223381056),(971,32989040255012),(972,1139529467276009625),(973,86321931657268),(974,25993934493259411985842180),(975,14905541203348301398060),(976,106115489931424),(977,3691421732),(978,9150274193224595308596),(979,139103590645948),(980,117110136283270),(981,906210496653136089734894305340),(982,57181383073797),(983,562985691710447648),(984,15089679859869974413318),(985,139102986543292),(986,139102516584605),(987,139100368904345),(988,855784546259771542),(989,9297843613625530097688),(990,6641553030194527731764),(991,1044941227764777096),(992,50780824964536074081148981),(993,139102986403949),(994,5839167556),(995,69825498669118),(996,9335065933273479381197),(997,5704810547),(998,1144019321397624999),(999,572008835561537558),(1000,118207768879236),(1001,7969862734086948462728),(1002,100615582834820),(1003,1139516820409262233),(1004,563017030140600349),(1005,55529364168745),(1006,117108257235078),(1007,77078356088867932208816181),(1008,69827377725500),(1009,571992890495336480),(1010,571992890495352870),(1011,707149264137011332),(1012,86321931657350),(1013,7969714102104837128325),(1014,5570527285),(1015,201766424133708),(1016,4095636601008770613294),(1017,572008834085085206),(1018,38387195238940657437827113),(1019,83572547723273),(1020,88520953921552),(1021,139100905971886),(1022,572010484829143110),(1023,34088551882790),(1024,468429892288651341),(1025,37782363340203724858834988),(1026,571992890495377446),(1027,53332018872349),(1028,76473708702630279631929397),(1029,1139534415078736025),(1030,869291495843684413),(1031,1026926273861558336),(1032,105007051874342),(1033,869299193499615293),(1034,4685909891719534927897),(1035,83015275585544),(1036,454892702174330905),(1037,55531511914578),(1038,9335097462311174545440),(1039,69827377856604),(1040,68723839262773),(1041,68725651284021),(1042,2140029502323630850052),(1043,6778749013),(1044,50583239565348),(1045,1783494178157273166),(1046,9298230997419579277484),(1047,454902049835130905),(1048,468429892288561160),(1049,311980235037594166445973274646),(1050,201764276387884),(1051,1026920776303419446),(1052,563017029805252677),(1053,468400752277372953),(1054,66527366406229),(1055,5132024103725869142193789820305577),(1056,553978492522766369),(1057,468430989786751023),(1058,68726725247061),(1059,554002134774620228),(1060,468412848717242393),(1061,217709342736460),(1062,106115557138606),(1063,1143993478645817425),(1064,68725651431484),(1065,563000536661000252),(1066,53332018757661),(1067,139103792046244),(1068,46733808017444),(1069,16782821947026167265237107175562993670),(1070,12148121748),(1071,864776896871931929),(1072,69825297104947),(1073,436895898602676292),(1074,436900846605959197),(1075,563003286043729945),(1076,391858252256043033),(1077,138544975421525),(1078,247715573369208839),(1079,38387896237737305700835372),(1080,2147688453),(1081,30240126844950),(1082,391851654179504150),(1083,1044961021926867077),(1084,47833453846550),(1085,22542136057878),(1086,68725651243059),(1087,68725651243061),(1088,8486204919017993150497),(1089,2751725593),(1090,4575283472122610548780),(1091,139646366089276),(1092,4095636594410358423596),(1093,4095636596059961507884),(1094,4685864843627626668057),(1095,136904768757913),(1096,562985690770677785),(1097,15301812329),(1098,68725315903517),(1099,130857454641328),(1100,4058752127208035762198),(1101,869299193835159697),(1102,1139534415078629529),(1103,139101174423712),(1104,105565331103797),(1105,106115691372716),(1106,57181383335972),(1107,3136320334185749331972),(1108,1013416030843027613),(1109,38387490413869084560539692),(1110,468430992404308006),(1111,106115154485408),(1112,1013431976446255264),(1113,1013428677844263072),(1114,105011884302430),(1115,76170886951897569451958444),(1116,7121235893818751361049),(1117,468430991934283783),(1118,5704925189),(1119,896273507364388902),(1120,869298094457749649),(1121,16980418748),(1122,56630687973398),(1123,999917878961578119),(1124,97926828761958442332684358),(1125,1062963874222170272),(1126,468427692124217361),(1127,2089062),(1128,495453140528324646),(1129,125906229297285),(1130,495453140528439334),(1131,10847144917140509089798),(1132,544992186539229222),(1133,56631627538470),(1134,1139534415280119956),(1135,139101174472878),(1136,972894627433619589),(1137,972894628239057029),(1138,69827377872958),(1139,9297978754048064987190),(1140,9298194926832661831741),(1141,968391031027835033),(1142,1026920778719633462),(1143,1013431976714764495),(1144,105565398024256),(1145,76472860084831300181368919),(1146,8117526740523673059398),(1147,46733808074805),(1148,31131979875570177766735876),(1149,255033179546521786635035754500),(1150,30238717452307),(1151,47832917008403),(1152,34088551653395),(1153,572010485097168925),(1154,572010485097603104),(1155,55528894382085),(1156,45633893752854),(1157,626472621691947250745638977662),(1158,3837386691973973729321),(1159,990910679572979869),(1160,139103053717710),(1161,69822679752751),(1162,468429892288643080),(1163,454910296977645593),(1164,391843407506776071),(1165,85768416796697),(1166,106113677893648),(1167,563003285440167968),(1168,68725651243067),(1169,68725651234845),(1170,30224768984008543076139012),(1171,69827176046639),(1172,69825296998447),(1173,16980082861),(1174,8707800048278948495422),(1175,3542180230654153293840),(1176,76472860084782366611382313),(1177,167679415926828),(1178,2361444477154332344336),(1179,314456114820962973672685223952),(1180,13503588675189469765710),(1181,178671847522308),(1182,118209714831414),(1183,3837386676580274069545),(1184,572024230267854903),(1185,247725470584791078),(1186,68725651152941),(1187,563007134804648013),(1188,68725651284027),(1189,563007134804615245),(1190,468430992672219143),(1191,31435871794158843363450912),(1192,22542136057861),(1193,544994935452770340),(1194,88255274473445787856863236),(1195,17282012711237326575291484710883368999),(1196,468430992672809039),(1197,139102516387892),(1198,77077211823232327721869353),(1199,486445941273698372),(1200,14610393316863263375389),(1201,9335079428127093784744),(1202,499956738612125704),(1203,200664764760108),(1204,29319771904421380357472300),(1205,69825297129531),(1206,38084963802053049397657676),(1207,544992186538844167),(1208,53330676359193),(1209,468418346409599001),(1210,572024229395554336),(1211,572025876515348512),(1212,108312969494662),(1213,468427692124086289),(1214,30225285519868054475153412),(1215,247720521641435143),(1216,38387158331941712344760396),(1217,127005673848919),(1218,53332622827552),(1219,954842292349993041),(1220,105559626096665),(1221,105011884277854),(1222,572024229395554366),(1223,69826370846779),(1224,88859885128365020432220200),(1225,9335083918526943600672),(1226,68725181653069),(1227,4021840617514677665836),(1228,4021840617514677665853),(1229,37480242588286357860892700),(1230,1819489987478298665),(1231,571992890025566240),(1232,869298094457880751),(1233,3320796782121629925382),(1234,4648863265240792809516),(1235,103912372674652),(1236,14905261975772418277405),(1237,1819489987679600669),(1238,9335011860384760733783),(1239,314465183056012789434441646124),(1240,50583642480708),(1241,468429891281420293),(1242,117110941851805),(1243,3837386668332527419400),(1244,34088820334614),(1245,999917878961037335),(1246,38385793133245025526792196),(1247,1026939476591673476),(1248,69826371084375),(1249,572025878461554743),(1250,100061396934681),(1251,32988905676805),(1252,121502545199136),(1253,563017030140698653),(1254,1824027674583752780),(1255,1783495277937418316),(1256,34088820334630),(1257,53332018831392),(1258,572024777003687974),(1259,563003286044188704),(1260,563003286044024861),(1261,9297978721614351212598),(1262,99512312209433),(1263,3837386668332997222436),(1264,69827377872990),(1265,16980287693),(1266,117110136488093),(1267,563007134804754509),(1268,130307430326404),(1269,3837386691975785865248),(1270,2990405),(1271,463901001544548359),(1272,2089231806845254059076751080964100),(1273,468430992672694351),(1274,2109618216107587199033608698953798),(1275,130300517253180),(1276,563017030878896181),(1277,123709890928846),(1279,4021840609816753848364),(1280,53332622442513),(1281,47833453879315),(1282,104465885880343),(1283,123709689569486),(1284,35736879603737),(1285,139102986404013),(1286,7969808679346279424133),(1287,16711983320),(1288,37479061866046405432614940),(1289,16783187047731402508026675650149801990),(1290,126455112474729),(1291,76472970819349933955915944),(1292,972865490711117959),(1293,55312193634059060834254911),(1294,55313042283380487756718167),(1295,56631157776469),(1296,5903665252851260727429),(1297,139102516682909),(1298,1842020078028251140),(1299,28413077566733106960080900),(1300,468429893161099300),(1301,1013430876867567764),(1302,9187527981989809660036),(1303,1139540463198052540),(1304,563003285842878496),(1305,563000535318634528),(1306,6376087637),(1307,139103590588573),(1308,8302034753247350628505),(1309,53328260309014),(1310,53330676228118),(1311,140202632265903),(1312,1013430876733087897),(1313,557140121178661710935707852824),(1314,37479061875055253954797596),(1315,1139540462862344349),(1316,118761551667348),(1317,436884902143926289),(1318,572025878327336989),(1319,1013430876934611104),(1320,139104127328388),(1322,4686035998007800373303),(1323,3800421122591875735577),(1324,35737819324445),(1325,1139528917520195737),(1326,68723033915421),(1327,292768063793995808),(1328,292768064666312729),(1329,68723168157725),(1331,1139516820744904864),(1332,968373436022988947),(1333,8302007728900203028615),(1334,1139534415481462938),(1335,7969714099905477402633),(1336,571992890830938160),(1337,140201759989950),(1338,16711876777),(1339,571992890495352854),(1340,1139536614907093149),(1341,1117020816129425449),(1342,436884902144081949),(1343,1139534415078531225),(1344,990910129817165977),(1345,8302007697010741919892),(1346,454899300049502253),(1347,16710942774),(1348,1148524020133838998),(1350,139104060448981),(1351,117110136406169),(1352,2039862),(1353,3557064723),(1354,423386197419933718),(1355,125906699329705),(1356,47830903496723),(1357,47834460635158),(1358,136900540309600),(1359,38386715538020300621275180),(1361,16980344893),(1362,79171347292193),(1363,83569393803297),(1364,959366236768223379),(1365,423386197889835033),(1366,626467786099205121136518742048),(1367,572025878662783005),(1368,563017029805056045),(1369,614085967227608350223638904980),(1370,252558206272996199300352745478),(1371,1764713253186938012756388855562244),(1372,563000534513369133),(1373,9371648620262064889941),(1374,572017632325853246),(1375,56630687997974),(1376,121504558719036),(1377,7859195780443304616061),(1378,562985691710226461),(1379,2039910),(1380,9335065929424987136153),(1381,139104060407869),(1382,490949539357368390),(1383,1032294),(1384,77078356088828347508326453),(1385,140200484135007),(1386,1013416031782568089),(1387,10847144930335655264275),(1388,572025879535558743),(1389,83568722632727),(1390,68723436593188),(1391,15944596463624),(1392,572010484829167671),(1393,42373706452564828022489386911470624793),(1394,572017629976780822),(1395,468427692728418312),(1397,7969754636150751002757),(1398,2147688465),(1399,1139538264174731440),(1400,1013431976445812881),(1401,1139534415213011092),(1402,544996034964398118),(1403,15101280465),(1404,292768063391211537),(1405,70126220505421030774784055),(1406,55529028624425),(1407,9334921801040758481065),(1408,1837521980522930254),(1409,418865005472260125),(1410,463901001544704022),(1411,76472860084824699486781464),(1412,55531511930965),(1413,2751668246),(1414,47832447131673),(1415,56630687506451),(1416,33539064520742),(1417,1026920776303525942),(1418,495453140528414807),(1419,68725181423645),(1420,47832447000584),(1421,139103322218702),(1422,6644531285),(1423,423386199231766547),(1424,4649011904371877331020),(1425,47832447107091),(1426,563017029335531597),(1427,139102986444974),(1428,722988418703555085364703068164),(1429,7969961813278951940243),(1430,423386197419933721),(1431,8301994206003069091976),(1432,68725986533393),(1433,139102516584476),(1434,139644487065687),(1435,139652338819167),(1436,38386900045993434027507756),(1437,544991085618315332),(1438,8389091381),(1439,53332622811168),(1440,76473044561290229835415580),(1441,136899398647832),(1442,139101174472756),(1445,1139542112867983549),(1446,463926292795285545),(1447,55528894382121),(1448,8302025743298779947161),(1449,3726535069854014488582),(1450,67103352950413652806238343),(1451,6778691666),(1453,125355600846953),(1455,1648378493358686257),(1456,4362280977),(1457,125906229338245),(1458,56631157809239),(1459,990909029164687493),(1460,391847256133115929),(1461,9371909829592087273534),(1462,100061396803607),(1463,3837377660034230853640),(1464,4095641109555126394930),(1465,463904850171043881),(1466,4464575966839121977352),(1467,4685972946511357853718),(1468,8301994206003068993669),(1469,7969952794534355206277),(1470,8302025743848535761041),(1471,70126220505415531538866201),(1472,3763527634444456624153),(1473,549493036447842323),(1474,10773348929249242054660),(1475,51682885427219),(1477,29140413915141),(1478,4685909891719199383577),(1479,2662693),(1480,28715308994614063085436932),(1481,8302034749398522790045),(1482,572008833883758630),(1483,391851654649405465),(1484,1032246),(1485,8486186881529672294424),(1486,38387232159450402621153321),(1487,468429893160902701),(1488,1842007985816510510),(1489,572013783833829438),(1490,31131795439656287464644612),(1491,563003285440045109),(1492,436884902143983641),(1493,38387232159441056772317225),(1494,4685936901221664596009),(1495,68726725238869),(1496,968378385771577497),(1497,1004372540053184550),(1498,463904850170945558),(1499,468400752277356569),(1500,69827377856572),(1501,162179173105668),(1502,2109625644049131880372248789434372),(1503,2576175538225075449395465706487852),(1504,572010485164728400),(1505,56631157776435),(1506,7969952812676565639318),(1507,454896551270432809),(1509,68726255525973),(1510,27204004159657834113449988),(1511,106115154288793),(1512,572024229798355023),(1513,55531041947701),(1514,68726255476821),(1515,69825901322327),(1516,25993897608793307228454916),(1517,4464575992130506661895),(1518,69826370871355),(1519,1842033274382549031),(1520,468418346275381273),(1521,143617668984422448746939432964),(1522,68726725271643),(1523,68726724976693),(1525,1819524072808636460),(1526,1062977069368598703),(1527,563017029469773901),(1528,70126220505421030774726681),(1529,35737685041184),(1530,1071986468787191953),(1531,554003234286264358),(1532,129757876101284),(1533,3837386689776091324457),(1534,240189082819664412155060797484),(1535,15052980065543490486348),(1537,19647332235249081842475045),(1538,468430992672546863),(1539,19647295310230786880356356),(1540,436895897461628957),(1541,15053115173532311601228),(1542,468412297619251205),(1543,123616465476733266517180420),(1544,123315119465542951681663035),(1545,441403896880578610),(1546,572025878461669447),(1547,572025877991931983),(1548,30240126869509),(1549,38386715538020300755558444),(1550,7969817686545534091396),(1551,563017030409134125),(1553,563000536124137532),(1554,27203708975707367282163756),(1556,22541666271239),(1558,140199812579380),(1559,468400752277372935),(1560,4564091872695744309953853405757465),(1562,1892478),(1564,129757876101316),(1565,68726725025851),(1566,9335065917328211706009),(1567,139102986444852),(1568,125352446451797),(1569,126459139006569),(1570,441397847553171506),(1571,123705863905296),(1572,2109623154869799301617614323761156),(1573,1499238),(1575,35737685041193),(1576,29140078370845),(1577,1837538475210555468),(1578,4685909891720541642777),(1579,4021858607171692167176),(1582,139102986346670),(1583,1139534415615606988),(1584,563003834994483255),(1585,441397847553171511),(1586,47834259185671),(1588,1026904286045216792),(1589,16980279383),(1590,5132006768635977921441615959269429),(1591,14905424110857367175174),(1592,38387121307835979578744838),(1593,1819487788119474205),(1594,3837377684772436910085),(1595,1892406),(1596,139101174472881),(1597,423386197420032007),(1598,1031444175731146949),(1599,436884902144081945),(1600,47830903496711),(1601,468418896635412488),(1602,123160269340877),(1603,51683154124822),(1604,69825095983126),(1605,571987392802971689),(1606,100066027642933),(1607,1139534415078359193),(1608,454896551404675113),(1609,463901001746030614),(1610,12684025909),(1611,9408978954823888535605),(1612,125348016988201),(1613,54432134520902),(1614,869299193499558033),(1615,1035907085978312785),(1616,9664471121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753257,get4 s2753257 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753257 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1642df8a030b59 0x22ec1ac835f0026 0x8a459a4059866e 0xa3c17f40f781ee) (w 0x46c51186a48453 0xdb22dfc68b0d8a 0x16fc3b345e9866e 0x3dc2bc8c970966)) (q (w 0x3dc34544b38b2a 0x27f605e8a3c8b7f 0x1b02259c4b30b7e 0x7240c24a039666) (w 0x1e341cb84dd1272 0xfec4d681950daa 0x7b405e83ff0066 0x2f42598aab152a))) (q (q (w 0x7262598b350b7e 0x30b407b898315a1 0x18dc38644b38392 0x65431b86d49447) (w 0x12cc59f81c9135a 0x18de3ef87168967 0xbac3dc8355102d 0x1c1c4d68717164e)) (q (w 0x10b42518b3f0392 0x18dc3a685bf0942 0x12cc07b89830dea 0x12ce0e486c286ab) (w 0x114e3a9877508a5 0x31d231bc5610965 0x114a3bac0df02ae 0x128c4d681950392)))) (q (q (q (w 0x1b042bc85910942 0x116c3a6435586aa 0x16fc1aa863708a7 0x2e6207bc0f71306) (w 0x3de07b847b0392 0xb062b082c10df9 0x12fc4f580150c75 0x10cc36684b112a6)) (q (w 0x264c2c585111406 0x72407b82c1048a 0x2cfc06c85bf135a 0xb062df84a1085a) (w 0x72437e89c90f09 0x2bfc1cf435581ee 0x3dc362839f856e 0x288a1aac355135a))) (q (q (w 0x6541608b3f0392 0x90c63f41c9935a 0x2cc0e4858f04fe 0xd5425080d9085a) (w 0x3de07b85bf135a 0xfc407b8637166d 0x15842b2845281ef 0x3de25980f70b7e)) (q (w 0x12cc07b8561166d 0x131436240f787e2 0x12cc2df80f7024e 0x3f63ef80fc81ef) (w 0x3f20e4c4f101ed 0x2ab436740fd8aba 0x13a41f88233166e 0x72407e89ad01ee))))) (q (q (q (q (w 0x13dc3be871481fb 0x1c7423d80f7135a 0x72407e87170aba 0x90e27586cc81fb) (w 0x3f407b84e9103a 0x139c36a42c1919e 0x23b407b84e90472 0x3f416080f71886)) (q (w 0x128c1a9878e86ab 0x1c1c3a6847b05aa 0xd4c4c083f88867 0x11ec23584a3167e) (w 0x2fe40a487a30e1a 0x3dc1aa851b0866 0xd4e0e482c101fa 0x1bd41aac2d515f5))) (q (q (w 0x13a41a986eb0df6 0x72416080fd01ee 0x114401e869a81fb 0x224a01ec49509ee) (w 0x3f407b89ad08a2 0x1c5c275871481fb 0x7260e486ce8583 0xc4a1a9c89301ed)) (q (w 0x1bb21a3c233068e 0x2fe40a483470f46 0xfc41a984b50a36 0x3f401e811509d2) (w 0xf60e489ad01ee 0x26b401e84b70df9 0x2fc4361403d81fa 0x3544c186dd0daa)))) (q (q (q (w 0x3dc27481c9007a 0x13c451b86b6807b 0x3dc07e8c430242 0xd5437d4347807a) (w 0x146c5fc81490f46 0x3dc27483530aba 0xd1e1a3803d0d86 0x11443da84f70d69)) (q (w 0x26b401e8121068e 0x1c5a01ec0fd01ee 0x13c43a640f789e2 0xf42b281c881fb) (w 0x7264e380de807b 0x1ef436d89310e29 0x1a3a1a3cc8f113a 0xd1c346869b1262))) (q (q (w 0xd4e44e86c4868f 0xd1c1a98a170d25 0x1bda1a3c03d02d6 0x118459382271012) (w 0x1b841a3856902d6 0x1b6c215871486ab 0xd56370816b06aa 0x1c5a215c4610f09)) (q (w 0x10ac36d86fd0696 0x1b840b5834706aa 0x1ce457e86f0868f 0x1d1a215c6df0e06) (w 0xf43e044338c26 0x1bca228cc8f027e 0x1b5c37586f5169a 0x1a34498869a88a7)))))) (q (q (q (q (q (w 0xdb4354843288b7 0x1b8c36c8337017a 0x295c38244338dc2 0x116c21989310e86) (w 0xf4215845308a2 0x2d3434d442b8dc2 0x10ce34686910d3a 0x114619b82d5172d)) (q (w 0x1ada229c6e30db2 0x116e5ce82d514c2 0x1aac08c834d0e09 0x242c229845b0e0e) (w 0x29fc2c7843304fe 0x5ac3da84610ad2 0x31740f2842b0dc2 0xd1c215816b08c2))) (q (q (w 0x1b0449886cc868f 0xd2c367434d8d7e 0x10ce08a82fe8857 0x5aa229c3371091) (w 0x5ae1a3851b151a 0x1d4c3b183d10b5d 0x116e01e86ca868f 0x116c230877b06a9)) (q (w 0x1e1c4b186c486ab 0x116c1aa846b88c2 0xd5622d84610ef6 0x28541a6c34d08b5) (w 0x12ce22d84610ef6 0x11cc23f8a43032d 0xc041418956832f 0x11fc2cd81971486)))) (q (q (q (w 0x149c0a9834708e6 0x2f6c5cd88db03ca 0x2c1c3448c5d0962 0x118412e869d0d36) (w 0x12cc53f87b506aa 0x1afc50a845b02d6 0x23e42dd8c1082a7 0x236c0a6832113e6)) (q (w 0x5361b984b117b6 0x37419380bb1275 0x53435a811912a2 0x2c3c229897306e6) (w 0x2ee2c8833700ae 0x242c05d8a090d6d 0xd542b486bf02a6 0x285422d84b30f6a))) (q (q (w 0x2ee22d84610ef6 0x37622d83530d15 0xdb20a6c24511e5 0x4543b341538cd6) (w 0x2ec0a686c114ce 0x34e06986ea82d7 0x5ac069839f0d85 0x53459380d507e2)) (q (w 0x116c23080bb01ba 0x166c3b140d38d8a 0x242446240dd898e 0xb5401d880a829b) (w 0x2a8c17f416b85e6 0x454230816b032f 0x116c06980bb191e 0xb1e01d82c682d7))))) (q (q (q (q (w 0x1a2a005c03b0015 0x2c163416b82d6 0xcdc2bd80dc858f 0x281406e43478962) (w 0xb3436186cd11b6 0x11cc57b84a686ab 0x102c230807f1746 0x2ec163868b06aa)) (q (w 0x5ac22d80d305e6 0xcfc2a5885a82d7 0xb4446a87770b3a 0x25bc509435585ae) (w 0xdb626e83ff07f2 0x1ddc19f82150305 0xb5c168859b11aa 0x25bc05b8824842b))) (q (q (w 0x21843e78529150a 0x8a21cfc5a312d6 0x241c1cf42298232 0x1eb44f8439f90c2) (w 0x34c11c8a85161e 0x54c37d44b382d6 0xb3c25981538016 0x301405d845b05e6)) (q (w 0x2e64069816b0962 0xbcc5b481528967 0x2ec069816b08b6 0x2e620a9cb990966) (w 0x18c4379837115c6 0x1d1c00589e30b1e 0x1184179803b02a6 0x2ec069816b08b6)))) (q (q (q (w 0xf4454289bc8017 0x31ba01dc3fb0ed6 0xcfc01d80b70b6e 0x11441aa836d09c6) (w 0xee16b82d10962 0xec0008c710ee9 0xee2588451042a 0x48c35281390ce9)) (q (w 0x11841cf8473032e 0x2eea01dc03b0452 0x2c3c06e834712de 0x54e02689b281bb) (w 0x3760ca833701ba 0xa0c12981490cd1 0x46418082ff04fe 0x14a4293847f0d4a))) (q (q (w 0x1b043da84c71746 0x65401d80dd0962 0x34c22d800b08a2 0x90c36680bb02d6) (w 0xee1e88b1e8017 0x2ee19b8b0f1779 0x34e44c826109c9 0x2e005866d08b5)) (q (w 0x2e5c44c859b07fd 0x8ec32340dd817a 0xc6c026835c82d7 0x121459086410b5a) (w 0x22641ff83cf0736 0xcdc05e88bb10d2 0x2c3674197961e 0x8a616a8b7e842b))))))) (q (q (q (q (q (q (w 0x260a121c2d705f9 0xcfe22d821506a6 0x116c06a8595058d 0x260c01e82c78f12) (w 0xcfc179834d042a 0xd1e22d8a7f067f 0xd3619f846b08b5 0x1a2416284731485)) (q (w 0x30c2162c68d0d36 0xb14555811908e6 0x242a162c2d505fe 0x1aaa1a9c45b0ad2) (w 0xd5634886d91412 0x163c13f82c506a5 0x116c3da834708c2 0xd52162c34d067e))) (q (q (w 0x1ed41a682c50aca 0xb161a3833f042a 0x20fa1a3c8710b6d 0xd3623087870a0a) (w 0xcfc22d821507e2 0x9fc21942c5858a 0x260c44e82c6867f 0x2d6c22d8215007a)) (q (w 0x8541f8834d058a 0x1dec1628b5b08b6 0x1b4401ec45b08c2 0xb1616a8ba2842b) (w 0x71e36081c70429 0x1a32163c9330435 0x2d0a1a6c6e5099a 0x1a642d283538fea)))) (q (q (q (w 0xd3410a84cd0df2 0x1ba21a6c1c7007a 0x156c36c43558aaa 0xcdc36f8355102a) (w 0xd544b886ca86ab 0x71c10a86f9069a 0x1cec44080de869b 0x133434e80570f6a)) (q (w 0x71c371803d0e92 0xe1410a41c7869a 0x8542ab81c7069b 0x15d416c85a0838f) (w 0x88403e81b086ab 0x4c403681610142 0x13ec514407d80ca 0x2b4469422182a2))) (q (q (w 0xdb621e8584815b 0x137a1cfc08d01e5 0x1fb41ed443389e6 0x116e008819e88a3) (w 0x326a235c17317c5 0x128a242c9f30722 0x5fc46a44b38252 0x9ec08580fa896f)) (q (w 0x13b44af40938126 0x1cc439784c5863a 0x1444281877b0ab2 0x1c7a266c4570b16) (w 0x1336266855900fe 0x3ec200800d0691 0x158c2c7827b0126 0x12a409a809394da))))) (q (q (q (q (w 0x1644364845706de 0x19f4576869681f7 0x29b4085858e89bf 0x137a085c4570952) (w 0x4540a2810b0b22 0x129c1e280fb0952 0x24c34b44df88ae 0x137c09d859106de)) (q (w 0x3ee07d84570952 0x12a409d836f0125 0x13dc48a44e788ae 0x139c33e872f00a6) (w 0x1dec1e284df01f6 0x164422b84a7075e 0xf14273814481f7 0x42c22b84a70952))) (q (q (w 0x42c26687328217 0x15aa085c0fb0b22 0x24c399858b0a72 0x164407d810b026a) (w 0x115c25384a906de 0x24c03f86c68127 0x1c3c01e87108127 0x13411c8bd881f7)) (q (w 0x36406f824b0052 0x51601e86c68217 0x19821b7c40b0d8d 0x48c33a44cd823a) (w 0x139e15d8a0a89bf 0x1b1a281c5910289 0x159c364434d869a 0x1b221a6c34d0a73)))) (q (q (q (w 0xd361a6857b8b22 0xd322c7c5590da1 0x14442de434d8ace 0x23dc13f859307ba) (w 0x11bc1b845a5863a 0x15de2bb86c088df 0x2c6a2d7c29902b1 0x16fe20381411166)) (q (w 0x121c0708a0716a1 0x101c0a085bf0952 0x184e24583708b7f 0x24a318c3c316a1) (w 0xa7c1704093890e 0xa5418142e1852e 0x18ee09386378426 0xdc463e845f07cd))) (q (q (w 0x92614d82488c83 0xda20b4c16910ed 0x4c45346478862 0x37c1ef83db0052) (w 0x2ac515466181b2 0x1c042c886fe8cd3 0x1a3603587108cd7 0x9fc14b86ef04a9)) (q (w 0xf4390468f848a 0x15345ab46d78b22 0x146c5fc42218442 0xf3c20d83f88db3) (w 0xdd61bc83748db7 0x1d8a36ec77f0905 0xcd41ac46df84c2 0x149c36e46e193e6)))))) (q (q (q (q (q (w 0x1b961ca85c88dc7 0xf6a374c3cd0c49 0x47c50046eb879a 0xd261d183488ddb) (w 0xf6a378c27f1581 0xb644c746f390a2 0x121c22a84a88deb 0x19a623186688def)) (q (w 0x21f237cc7c3097d 0x2f941fc46fb885a 0xf145be4775879e 0x1dfe22588268efb) (w 0x1e162588c05129d 0x132e52484cb07d5 0x1d423c3c87d178d 0x1e2c1ec4789887a))) (q (q (w 0x10e422685c88f1f 0x13402180ba8f6b 0x1ee622286bc8177 0x1ef61d984410949) (w 0x26da3e0c47907fd 0x117c52747c380ae 0x117c37b837088bf 0xc0a3e7c8b30def)) (q (w 0x21b23efc1d903a2 0xa7412748098086 0x205e5ff84a09017 0x2eda40ec28908d5) (w 0x20cc132483f89fa 0x86010822e9067 0xc0a424c373064d 0x30e242dc297023a)))) (q (q (q (w 0x93a0b2c6d902ca 0xfa2434c1cf039a 0x2654252486d88c6 0x27342fa4871887a) (w 0x111437783e890ef 0xfba377c3d7085a 0xd2420043298652 0x1d610380748693)) (q (w 0xdc2057c009015d 0x4f40424207949e 0x21f653984ac87df 0xaa609982ef0551) (w 0xa8616c82db0541 0xbbe11388df1185 0x16ca03ac3ab00e9 0x99a1d5c04d0086))) (q (q (w 0x11ae2a883cd08d6 0x259a150c2d50541 0x75c44285190a56 0x27ba261c4bf0986) (w 0x1da44a04519929a 0x1da642385a08a57 0x218a423c237026d 0x18bc2d04863862e)) (q (w 0x16741cb83588c5f 0xd02442c47d0762 0xd061ac8361005a 0x226623e83b1093d) (w 0x9b42c0819113c1 0x6462b687550fc2 0x2fd2037c12700dd 0x29c47048d5846e))))) (q (q (q (q (w 0x4f411b808491c3 0x23de602859e91e7 0xc02006c00d015d 0x273c4b040af839e) (w 0x12161c7848491f3 0x76e13c81db03f5 0x7ee06f80110f45 0x12f40ce89ed1091)) (q (w 0x20d2484c01503ae 0x1d5431782f503ea 0x242e2b6847f1382 0x245602b84fd06b9) (w 0x59e451884d02cd 0x24c634a85910d2d 0x24ce39385910e65 0x7ac1cd841b0fe1))) (q (q (w 0xdf417e85a10b3e 0xa443f0856d13f2 0x253e10c885a9277 0x21d2096c26d0259) (w 0x16ca015c02d0056 0x1fba43ac9510082 0x1f842c187ab06fa 0x15b42c2841b0ada)) (q (w 0x1eae47287550736 0x25a2334c6690d81 0x2cfc25084a30862 0x99446b82668fdf) (w 0x2d7c489883491af 0x207c18d8410906b 0x22ac2fa83750b6e 0x7442c1431b8a52)))) (q (q (q (w 0x3182208c29505fa 0xc6c1f9823f16e2 0x1d5447f814d08fe 0xc6a1f9c8bb066e) (w 0x166c5c38753079e 0xcdc45d83f305b2 0x145c19083588637 0x2b32190c61f0726)) (q (w 0xdd61ba881f06ee 0xc841c982df0b65 0xfe41e783d10b92 0x2ce432c89e107fe) (w 0xb7e2fa85f70be2 0x1d54190c1f513c1 0x2e26a800a87a3 0x59a09cc4690271))) (q (q (w 0x13dc418416785d6 0xfce27a845285d7 0x1f020b2c51b02c9 0x13d43e143f98666) (w 0x11fe18e878e88a7 0x1d2a05dc0570175 0x1644369459b89e2 0x1f062888c388f1f)) (q (w 0xd123e1c44b0d49 0x20f43674345852a 0x13c435b48318aba 0x17062e08552907b) (w 0x18ba45dc4fd00d5 0x268a47fc6651816 0x10d454d85c10116 0xf243e283db069e)))))))) (q (q (q (q (q (q (q (w 0xd3e03584f717de 0x1f161e48c6518ed 0xf2460b856d069d 0x1b521a7c7c509aa) (w 0x23fa1a7c34f1062 0xd3c36947c598a6 0x1ac27886cf0b22 0x2ee40eb8796869f)) (q (w 0x8cc5ad48318536 0x7160e282c891ff 0x16ea164c5910e45 0x37c026804311fa) (w 0x255e0e684c092a7 0x1c64387834f0e21 0x250e4a1819e92c3 0x222a4b1c0a515d5))) (q (q (w 0x1d544f0849f1156 0x9bc13682649117 0x164401e872484df 0xdc424588ee92cf) (w 0xe561ca8c1492d3 0x26061c9839113c1 0x2e357800b0d75 0x264e0f681f509c9)) (q (w 0x26561af884906b9 0x1d824d6c4fb16dd 0xa4015476182f6 0x26ce22a8a408057) (w 0xcdc23d8a1b1745 0xf2c1e689a2936f 0x16da4d1c3df07b6 0x4644a889a911fa)))) (q (q (q (w 0x37c023821a91fb 0x16dc4dec5f9008f 0x1f8c48989ab0b6a 0xa0c14980b9016a) (w 0xa4e093806f147a 0xa4a4e0c1fb180d 0xa4e51e80b911fa 0x6142f5866516bd)) (q (w 0x9c45888bdd131a 0x263441a48fd854a 0xb542b688e5050a 0x27040e788fd039e) (w 0x1f8c4898a3d0172 0x49c03782d51202 0x13ac4af48358526 0x2d5c1be88a691fb))) (q (q (w 0x24ba4afc31d07be 0x18924e0c435088e 0xf341b48a9f0b96 0x37a2e5c5510796) (w 0x2ee2025c0d90096 0x6424e3c515173e 0x109425087e10206 0xf42081c47b0862)) (q (w 0x2f7c332419188f6 0xeac641835e87a3 0x14bc32e865f0c02 0x197e328819c884b) (w 0xd8248fc127123d 0x99218cc3191296 0x1114252487990f2 0x254c1b4494b8242))))) (q (q (q (q (w 0xda428b8bae93c7 0x1f7c5dc49ed8cb2 0x207c096858493df 0x13f44b949f38ada) (w 0x280e242836892e7 0xc040f381eb09c9 0xddc2c044e59326 0x27b2502c441093e)) (q (w 0x15443744a078bee 0x1b7e36f88ac8dd3 0x13cc5d589bb04d1 0x64a4ddc2d502f6) (w 0x2e431541938072 0x2cb2505c9a30c57 0xf72509c0bd16ee 0xe4c54f4a17914e))) (q (q (w 0x1d743ad859d0532 0xf7c2a483cb06e6 0xe4e21f849f100e 0x299c010c2ef0041) (w 0x286e0a082b7187a 0x8611982b70041 0x22c24a1c1731285 0xae436048b1891e)) (q (w 0x11542448a388573 0x122642686c088ab 0x21361b884570ef5 0x167a1bcc3791071) (w 0x20e616a817b13aa 0x27c24eac03d0da5 0xb6413b4a23816a 0x96a13bc575047e)))) (q (q (q (w 0x10fc394425b87ca 0xb2601e82c887cb 0x2382514cc030f2d 0x8418940e381c6) (w 0x137440a4021856e 0x28ae2bd86d2856f 0x28de1248bc713fd 0x1e8a51cc5251059)) (q (w 0xb6405a80b90eca 0x1d960bd87ff1926 0x14a40bf884303ed 0x8b20bfc2db03e6) (w 0xa2449041f383f6 0x4ec23184a883ef 0x9bc0f68a1088c7 0x23ea421c26704ca))) (q (q (w 0x8e43b6826703da 0xdcc05c8b9083db 0x37c1e683cb0026 0x215443280d9094a) (w 0x99e08d843f100e 0xf6a42ac23d1705 0xe2429148fb9006 0x290e14e86a49243)) (q (w 0x1b24527c34f0d8d 0x6600c86c094a7 0x295e39b834f0e55 0x2996358834f0d5d) (w 0x9aa457c8af0d81 0x1c9201bc039006e 0x1f3a533c731069e 0x26d436047cf8806)))))) (q (q (q (q (q (w 0x182e30582dc936b 0x2ee4536c1d7049d 0x28144454a7f8536 0x1f8414f828b0206) (w 0x1f82081c4450ada 0x1aba145c755101a 0x1b22406c43d088a 0x259c398488b98d6)) (q (w 0x2a2e01e86c8950b 0x1cba546c6d70e59 0x11045df4a9b8592 0x182e2f6860a9543) (w 0x152c4fc4aa38eaa 0x20dc2de8b129557 0xa542fb45bd8e0a 0x2aae555824a955b))) (q (q (w 0x1aaa4eec9dd0d81 0xccc16f4acd93b2 0x208436942df90de 0x2b4604e825890df) (w 0x1eba571c475190d 0xce41ff42cf859e 0x71c36340c18182 0xa4451443ff8b22)) (q (w 0x95612a86c095d3 0x2ba240ec29b1039 0x10f43634ae985aa 0x16440e3872295d7) (w 0x2c1e05e86c895ff 0x1b7257cc2d515f1 0x2c7e4a08b138736 0x2c9e38785910e21)))) (q (q (q (w 0x24044bf89511049 0x209616a897707ee 0x2a7a596c4450d61 0x107c2c14b33862e) (w 0x45406c441f8536 0x2cfe15a86c0966b 0x1b025a3cc7d07cd 0xad613f82b50eba)) (q (w 0x27ea5a4c04d01b5 0x12b625684af091e 0x27ee1888c790619 0x153c2a684bb0499) (w 0xdb44cc881e8977 0x11dc2b6843d06ea 0x27bc5f5499988fa 0x14ae16a852a93df))) (q (q (w 0x1f22055c0ab0d81 0x11e44c247c98786 0x2fcc612824a96a3 0x2d6617f830303d2) (w 0x107a5aec4310941 0x1ac363441f8aa2 0xcdc27880dc96d3 0x1d6c26e87fc81bb)) (q (w 0x4645f94abd957a 0x27e40e685dc96df 0x177614687df0606 0x1b02304c5010c11) (w 0x94c360415d82ba 0x95e12b86c084a7 0x1b02153c2a70d81 0x2a436042b38566))))) (q (q (q (q (w 0x96612c86c08153 0x1b0204cc0990d81 0x294360409d813a 0x5860b086c0814b) (w 0x1b02165c2450595 0xabc36042ad855a 0x58e0b186c0855f 0x1b020b7c24502dd)) (q (w 0x1de436042c38586 0x1f4e3e986c08ef3 0x1b0215fc2bf0d81 0x217436047df91d6) (w 0x1fee3fd86c090bb 0x1b02469c8d30d81 0x196c360489b9136 0x1ea63d486c08cb7))) (q (q (w 0x1b02475c9e50d81 0x29a436049e59482 0x29a656486c09483 0x1b023b8c7710d81) (w 0x2a3c3604ac39586 0x2aa655486c0951f 0x1b02540ca810d81 0x2cac3604a7994f2)) (q (w 0x283650686c09593 0x1b02595cb670d81 0x1edc3604b6396c6 0x1d7e3af86c08f6f) (w 0x1b022eac2450ba9 0x2a5c36041ef83de 0xb9617286c0952f 0x1b02050c0a10d81)))) (q (q (q (w 0x136c36044d189a2 0x7e60fc86c089b7 0x1b022bec57d0d81 0x1f436041a7834e) (w 0x1a3e34786c080fb 0x260a0b4c1690d81 0x9140484983848a 0x59e0b386c08123)) (q (w 0x1b02006c2450019 0x26cc36040ad815a 0x258e4b186c0848b 0x1b02010c0210d81) (w 0x96c36049b39436 0x286e56886c084b7 0x1b02487c90f0d81 0x26ac53046098c12))) (q (q (w 0x46416a87e31226 0xc943e589068d83 0x4c0088858864b 0x1c9c2ab87248027) (w 0x216605c8c288f97 0x15b42cf8b130ea9 0x26041ca835e95a3 0x2d9e11680da9627)) (q (w 0x93a51aca350db9 0x112c3794b718296 0x2df60298ade96ef 0x21f624782ed10f9) (w 0x2e0e3e585910e61 0x3fa5c4c2ad04b1 0x100c5a344298852 0x21b6205886c968f))))))) (q (q (q (q (q (q (w 0x2faa556c2851559 0x48430f8a7d0bc6 0x10454c85b29723 0xfdc4a882d10be2) (w 0x2e660908a7d0bc6 0x290e3698a430eb9 0x19442db81530a2d 0x22ac2da85f517ca)) (q (w 0x13740c0823f06ea 0x2394294826904ca 0x2e6e27887551202 0x23943aa84390dc5) (w 0x11343f046e38fc2 0x255a371c2970dc6 0xa74321495783a2 0x2e7e54f88e48c87))) (q (q (w 0x6a25d7c13d0571 0x28be517838714a2 0x1b4c365834d0d85 0x4fc5064bbb85b6) (w 0x299653286b8977b 0x172a5dfc14b18ad 0x172e1ed83df06f6 0x17225e4c37d0a2d)) (q (w 0x132c12b4bd992ea 0x7c40fa87fe97b7 0x2f7e3cd80f097bb 0x9a401882410189) (w 0x5ec279893f0fca 0xb542f888890b8a 0x2f9c0a88bc88b8b 0x2d5a5e4c1bf15ba)))) (q (q (q (w 0xa743854be3914e 0x1f843a04be98d56 0x2db4583870097df 0x27de4fb84d2960f) (w 0x1fea5b5cb6b0da9 0x11ec3c64bed97da 0x40e23d81028f1b 0xb724f7c9ef05fd)) (q (w 0xf3c30883fb017a 0x12ca16ec7f10f8a 0x25dc5ec43fb8772 0xc0c220843103a2) (w 0x1f844fc8127037a 0x2d720e8c56d0522 0xc843e344b388ee 0x195c4cb85b5139a))) (q (q (w 0x15fc28b88990ca2 0x207c502826d03b2 0x15b43aa836d087a 0x1724401856e8643) (w 0x15be0e687968a2f 0x15fe08c83470d81 0x268a057c0af05fd 0x11f421e89990676)) (q (w 0x79c5fb461189e2 0x9c4d141e7924e 0x1b0629488e48ca3 0x5641e583170741) (w 0x20a41ed83df002a 0x1ffc017876c8743 0x200e2a58ab88f8b 0x1ba23e0c3150f81))))) (q (q (q (q (w 0x18042e18267153e 0x244c4d546e98796 0xf7c1b986609573 0x2d7652a878e8cc3) (w 0x1be25ecc8851095 0xe3c17546f98a8e 0xb0c2c942eb86c2 0x2fc627e8c2e871f)) (q (w 0x5123d9c4650f65 0x3fa2bdc6c90af6 0x2cd204ac0950556 0x384245825d160e) (w 0x24420040e188c2 0x118407088ee8123 0x38420486d081c3 0x38607084031516))) (q (q (w 0x129c1f483a30121 0x122c1c3840308c6 0xe1434f803d0d2e 0x246230836b01c2) (w 0x1a2c04885bf1115 0x163c048888a81c3 0xdae56386d081ff 0x167c2d184230905)) (q (w 0x24604886c68747 0x146c17783fd0625 0x2bb433a43fd877a 0xff4211c1150286) (w 0x18ac4af43fd81c2 0x1e8c25d8157097e 0xff43668893063a 0x3fc048838d01c2)))) (q (q (q (w 0xdc447f8aee8123 0x38620180930c82 0x8cc57781651125 0x3fe27484fd0d7e) (w 0x2bbc07f884d1885 0x1afc27480910466 0x19b454d40ff89fa 0x24427b80ff01c2)) (q (w 0x3fe2c780e189d2 0x59628d8b1b0b15 0x3fc1c2c3851115 0x1d24205898287fb) (w 0x1d141b884ed00fe 0x2bbc1fe89330e66 0x3fc0b284e90466 0x1cba070c09101c2))) (q (q (w 0x38435f84fb15fe 0x38604880ff02ca 0x3fe2c783850da1 0x2bbc2a08b4b0a1d) (w 0x164c1e184af060e 0x164a0b2c4650a3e 0xe16232851f192a 0x1b3418e84bb097d)) (q (w 0x9fc2c987a70a22 0x24462f80e10eba 0x1bda070c3850d8e 0x8042ea43858806) (w 0x27a40e580670a82 0x34128816506fe 0x1df415582bd060e 0xe1446e80930cde)))))) (q (q (q (q (q (w 0x6a41c38403145e 0xf4273889d0d92 0x3fc2b480e108c2 0x2a4363400d8122) (w 0x38600689b28123 0x1b1c0068461187d 0x5960b0825881ff 0xf7c505831d0d35)) (q (w 0xe3421680ff01c2 0xdc40068b451186 0x3461f846508ae 0x2024480857e81c3) (w 0x1b442048a7481ff 0x1b241ff857b1116 0x80619b895c8353 0x1ffa128c065038d))) (q (q (w 0x2322155c2db0c06 0xc1e425892f0c2a 0x260429384810731 0xe161d283a886ff) (w 0x24ea1c3ca970d7d 0x2d42d5439985aa 0xb6c418879e874b 0xf0e4ed86fe8753)) (q (w 0xf9640683e50d75 0xff639585910e6d 0xffe37f834f0e01 0x110c026822d11f1) (w 0x1c0222bc0df01b2 0x267a231c0e1069a 0xda44f78aad124e 0x4a41db84b30c3e)))) (q (q (q (w 0x1e0407844658ada 0x101405489bf11c2 0x10a452044bb8d92 0x9540078b3f054e) (w 0x11c2214c0a91502 0x231c2138255168a 0x28640768bc50282 0xe0c20280a9019e)) (q (w 0x12ea076ca810fbe 0x1f7c07684290656 0x6ec35f43838d92 0x11c63e18886884f) (w 0x101c078801b04ad 0x1b2405286cb0282 0x10b44d387a08977 0x11cc57884a900d2))) (q (q (w 0x3a254c1410eaa 0x12fe20381411592 0x1b2a273cb3f04b1 0x12ee36484bb097e) (w 0x112c3f082b90e81 0x2c9450342b98d66 0x13b6278893e897f 0x1cec35f86090e71)) (q (w 0x13ee27884fd09ee 0x2d1459f82b90da5 0xae6390830d04fe 0x682287c2330d7d) (w 0x94c0a483dd06a2 0x5ec27682630aa2 0x1cf416687a10d7e 0x158c39d43518ab2))))) (q (q (q (q (w 0x1cf427d835109db 0xd4639082b90ab2 0x229228fc1630d7d 0x59c39c82530292) (w 0x1cf427d83510e06 0x1e0415c87210ab2 0x2fba0b3c6c90706 0x1b4c35982e90896)) (q (w 0x9fc5a28b3f0566 0x1c843c082b902ce 0xe2446541678706 0xae62448af7095e) (w 0x1d32113c2270625 0xfc3aa8b750ac6 0x1d54386805f0d7e 0xc3418982cd0416))) (q (q (w 0x123424583710572 0x159c4638473090e 0x101c36980cf01de 0x59c2c781410b7e) (w 0x1a1a0b3c6c90976 0x128424f828b00f2 0x16c50c879b101a 0x1a1a15cc20b01da)) (q (w 0xa2c03c800f00c2 0x2bac10584a1093e 0xd464708428861b 0xae656482b9061a) (w 0x20343f084710e55 0x3c00c827f167e 0xae423988c706a2 0x2cc435e42b99592)))) (q (q (q (w 0x2034186c7e10d0e 0x64030827f167e 0x248c0f2893486a3 0x1d7c12a86bd0912) (w 0xbcc395843d128a 0x17e4319852c8707 0x167c0d0821d02f6 0xc2412c82cd0292)) (q (w 0x25143f0889904fe 0x244c2b6820b05e6 0x1a403b838315d6 0x10141a880e5007e) (w 0x95203bc6bf0572 0x2bac10ec7e104fe 0x2cc43af86bc86a3 0x1dc02d83510d0e))) (q (q (w 0x1de15c840501ca 0x1e4c072cb310ce9 0x1b242af8077027a 0x26412b407782ce) (w 0x1b1a1a8c1490573 0x75c1c883770a2e 0x161c25084a50ae2 0x1f7c40680730b0a)) (q (w 0x74030827f167e 0xd4400740198032 0x6940d181730032 0x327a00cc6bf007e) (w 0x7602d84a50ac6 0x720ebc79b09cd 0x3b402d880d00e6 0x5240eb8b750032))))))))) (q (q (q (q (q (q (q (q (w 0x1dc01f86bf034a 0x1afa00cc1670d92 0x1c3200cc01909fa 0xf0c5d78099043a) (w 0x15e42148069001e 0x19dc59886aa803b 0x7400d806103ae 0x1d7c355401d8ace)) (q (w 0x16c2b386771662 0x59c3648019003a 0x16a432f85808033 0x209c18f8549079a) (w 0x1bcc14f83df07b6 0x1b2401385670d56 0x59c3cd80a9101a 0x9bc235401d8ee2))) (q (q (w 0xc7c00385c7018a 0xf341ef80d5004e 0x161400781d907b6 0x7442283db0a92) (w 0x2a44068099014a 0x2a436381670f36 0x157c18640078d7e 0x1f4c078827f027a)) (q (w 0x7620282550dde 0x45409e89870949 0x7600e86c680ef 0x2f2c00788d30d99) (w 0x7407380cb019e 0x4f465084a481db 0x7421e80ed022a 0x3b62b386c2803b)))) (q (q (q (w 0x1b2400c80070039 0x10fc339400782ce 0x1b3418e83df119a 0x105200cc1670d7e) (w 0x1c36980190f36 0x1c3698b451186 0x7604c84148033 0x1b4c00c813d0041)) (q (w 0x69c3634019800e 0x1e00386d3168a 0x1afc00384fd0031 0x662af86c8800f) (w 0x21443a3881b0e55 0x1424406821d8fc2 0x5943df81d704fe 0x125429980a502c2))) (q (q (w 0x248c14f88aa82cb 0x1d0c1e5831709c2 0xf7c58e86b50e8e 0xa2a137c82707b6) (w 0x2bd4289852910ee 0x1dc40f8923053e 0x1cac35787230e4a 0x5c410e880d04de)) (q (w 0x1efc0d885050a12 0x14cc40680190466 0x1de0b38495000e 0x203436388270d99) (w 0x14cc03b81630363 0x1de0b38007092a 0x13a40dd81631125 0x1de003823300ee))))) (q (q (q (q (w 0x1e6c09987d101cd 0x59c00c816500ee 0x19ea03bc6c9000e 0x13dc25283b908fe) (w 0x125429981f90d9a 0x1b4c010813d022a 0x30fc21682530292 0x59c03b86d3168a)) (q (w 0x740074077800e 0x1b4c07286a4803b 0x18c02f8133003a 0x14cc0d8401d80ca) (w 0x39604c865b092a 0x2484291838b0225 0x81425283af0a7e 0xc240ae81ad0396))) (q (q (w 0x39459f81d701f2 0x3c04c8a410cb6 0x74031805f0466 0x59c364800700ee) (w 0x2cfc12a40e58da6 0x39400780730132 0x1dc032806300be 0x740108167000e)) (q (w 0x7603b800702ce 0x10b461f8aeb0da5 0x12540038533003a 0x1b242ac86d102ce) (w 0x7652786d0800f 0x6c5164077800e 0x223c20780f104ae 0x6e0a082550566)))) (q (q (q (w 0x292463e83bf002d 0x914547816d07d6 0xd3c3684017977a 0x80c00b801c8133) (w 0x1c24482251136 0x95415382b3167e 0x1da00bc1410036 0x5e00d80170816)) (q (w 0x102c4708a1900d1 0x72034c141165e 0x5c03480070036 0x6e04c8006802f) (w 0x223c207808704ad 0x22dc18840698282 0x58c0d681ab0912 0x122203bc2b3168a))) (q (q (w 0x12a436a408783fa 0x5044b18b450da6 0x21c0d78311059a 0x50450c80f100ee) (w 0x6c1b78255002e 0x5c172801700d2 0x29cc1e340178282 0x14d444b85430037)) (q (w 0xacc24482e9175e 0xa9c117801704aa 0x321400d406984aa 0x148c26482568037) (w 0x28fc642801b0a82 0x12241748baf0a6a 0x2d14159800707e2 0x8bc034801704aa)))))) (q (q (q (q (q (w 0x1b2a00dc255054e 0xb345b5406980e6 0x1c1f8889b0d96 0x5c12a8b450da6) (w 0x128203bc13d0036 0xfc459b85cf0f72 0x2d1436980070d96 0x5c03b80690036)) (q (w 0xc441668255167e 0x21e12a82a7045e 0x1b4c31184450f25 0x1b2c36a8007168a) (w 0x1dc034801b010e 0x5e12a8b3f002e 0x1b5200dc98111e9 0x293c00340698ac2))) (q (q (w 0x18d203bc0170152 0x1b4c50786c70f86 0x1e6c003857d081e 0x1e92043c0170152) (w 0x5c00380870132 0x24400b407780ee 0x1e3c406876e810f 0x5c054879b0d96)) (q (w 0x1e0038077010e 0x1afa00bc05f0d7d 0x2c1435f405f8a1a 0x166435f40778472) (w 0x1a945e786c2810f 0x2b8436a4091912a 0x2a7404880e58aaa 0xcb4415876e81f3)))) (q (q (q (w 0x22f436780770be6 0x1c07c83c90aae 0x18c203bc0910dce 0x1b22048c37108ce) (w 0x1de03b80f98ab2 0x1de03b878f01f1 0x15643648491038d 0x3e603b86c70da6)) (q (w 0x26fa03bc0770d8d 0x103409980a311c6 0x44e03b83ad0a0e 0x1c3668c910d85) (w 0x103453a86bf0ab6 0x58e03b83ad0a0e 0xa745f48b4d0d69 0x1afc364850702c6))) (q (q (w 0x29d40898559075a 0x3e42bc80070ab6 0x1de5638077081a 0x161a07cc0a310d9) (w 0x1e4a089c29d088a 0x1afa0b1c75d053a 0x29442c54165836e 0x59c0b186d282cf)) (q (w 0x3b406780ef000e 0x33c3c1416387ce 0x59c4e4816282cf 0x33c077811508e6) (w 0x58c4888a4282cf 0x3b400381670686 0x263a0b1c0cf178a 0x84c2fb416784da))))) (q (q (q (q (w 0x2e8417f830305a2 0xe6c44441ab87ee 0x152c4308941035b 0x2dbc0f4864e835f) (w 0x364181802905fe 0x2b420d8c28f01be 0x3a0dbc435088e 0x19d203ec6a500fa)) (q (w 0x7436441bb823a 0x23141e486c6803b 0x75e2aa86d0838f 0x7e635281190d15) (w 0x1b2a0fecaa70d95 0x101c00e4203954a 0x19d2102c40b081e 0x1a94007811d00c2))) (q (q (w 0x3ac50c80f10192 0x6ec5324061822a 0x3bc2b3805b0ab6 0x18405487710162) (w 0x7202dc115040a 0x23c07584070816 0x7602d879b022a 0x1b443ea80e314a5)) (q (w 0x7600e80d10ab6 0x102c07380d114a5 0x1e6c08a801d01e2 0x3c420786d100b6) (w 0x45402d879b003a 0x16e0e386ce803b 0x2cc3688557081a 0x2b0a030c0d10d92)))) (q (q (q (w 0x1ac3638a8f12f2 0x140c03e86d316b6 0x1b5436586c90242 0x2d8c1018a0d00c2) (w 0x34406680c9001e 0x18600e8561022a 0x1a9a03ec01d0d95 0x1a9c03e408f8f36)) (q (w 0x173c17c81a48163 0x19436486bf142a 0x287433e40cd807e 0x39c09480cd0d02) (w 0x3ac20287b70da6 0x2a3c0a486d5022a 0x158403080b10aca 0x156c368807d011e))) (q (q (w 0x156c2b38ab28163 0x45403e808f0162 0x222a00ec061003a 0x186369895b0ace) (w 0xdf41bf86db089d 0x9fc3f08bb9066e 0xd3c36380ab04aa 0x15942b386cf0d92)) (q (w 0x4042b086d500c2 0x18600e81fd092a 0x7e4030855b0da1 0xd94241401d803a) (w 0x144c1bc88fc80c3 0x6e199801a80fb 0x4e4243848b08dd 0x2c600e8882811f))))))) (q (q (q (q (q (q (w 0x156c36885030a71 0xf433540cd8da6 0x1f144d140e38e02 0x25d425989ae8273) (w 0x6ee4af84c4834b 0x2a0e3ca851705 0x4c4510400b8f1e 0x7560ea878e8263)) (q (w 0x1e3a0fcc469071d 0xa44347420393ae 0x87629484b6840b 0x79a112c4f517f5) (w 0xa4455541e783d6 0x8ce2758648845f 0x6f2129c43d1381 0x16245f641bd8ada))) (q (q (w 0x9be27b82ea84db 0x2ada145c33d06fd 0x13c418d429f829e 0xb9627b8318854f) (w 0x1afa174c3671215 0x57435f422b8456 0x87e10f86be82bb 0x1afa118c2310d7d)) (q (w 0x142435f42eb8a16 0xc3628086be8607 0x1afa18cc5050d7d 0x88c35f4235846a) (w 0x19603286be8447 0x1afa031c0630d7d 0x58435f405d80ba 0x6260c486be82c3)))) (q (q (q (w 0x1afa0c5c18b0d7d 0x57c35f418d831a 0x63e0c786be82bf 0x1afa0d9c1b30d7d) (w 0x6d435f41b98372 0x5b60ca816c836b 0x168c2a388630985 0xc743c8875b12d6)) (q (w 0x8fc2e2419585aa 0xa6c5df8bb88637 0xcce29488f6865b 0xaa219ec18f001d) (w 0x9e416542a98a1e 0xb1e49382c684f3 0x9a411f81f1035d 0x303c33241af84ca))) (q (q (w 0xcdc4b68233079e 0xe5c16e42cb961e 0x2b6440a8a0506aa 0x11ec52a85cf0322) (w 0x307c0d742dd8ada 0x6be2b682d51282 0x1baa1a8c3350375 0x16a406c8843020e)) (q (w 0x6c21b7c62b074a 0x4640d8c28f0392 0xdde37585b68393 0x1c5a1bfc2bd08b9) (w 0xe0e2ab869d00ee 0x8ae11582230395 0x3142ed800302b1 0xa0414685b90b6a))))) (q (q (q (q (w 0x604125824d0c1e 0x60611c826304ca 0xd604280350101 0x3aa042c0ab09cd) (w 0x18c5bc409b8136 0x26e064809a84cb 0xe26350803d0d29 0xfc44c1803d038d)) (q (w 0x307400b800e8717 0xe5e59e85ec871f 0x1a420b1c01702c5 0xbc62443bf869a) (w 0x1eb406d823d174a 0x206402b8151169e 0xb401880da878f 0xf9e0b08a8e805b))) (q (q (w 0xfaa214c05f0ad5 0x24442c5444f8656 0xe1424943438686 0xbbe28d82ef0686) (w 0x1f7a004c00902c5 0x7c413a41638656 0xd0e5d989ba8657 0x15aa1c2cb7b1839)) (q (w 0x2a3a22ec0a917b6 0x58412c44678a3e 0x5c3ee40a5814a 0x1fa20b0c0eb01de) (w 0x11ae07580ef002e 0x1e8a237c2d50f55 0xa2414f4471802a 0x274214fc7a30eba)))) (q (q (q (w 0x56e109899d02b6 0x1b02246c37d13fd 0x14327449185ae 0x278460286e48927) (w 0x12c4455859f0eee 0x55426044a98ada 0x13c439d41558a2a 0x1460288ade895f)) (q (w 0x20a2259c50f0fad 0x249225bc151087e 0x57421344bb863e 0x5760c580390396) (w 0xc2a0b7c1df02dd 0x77e15d807180e2 0xaee0a8878b0c95 0x146c228827f0b19))) (q (q (w 0x12de25b843f0e8e 0x2dd2260cb450b19 0x1bfa10cc0550432 0x130e38780e1069a) (w 0x14ec2a08a7b0455 0x14445658bd28457 0x13263bd85bd0e0a 0x1386181851f10ad)) (q (w 0x114441382990741 0xd7c24282ca89cf 0xcdc05d89e702a6 0x8ca165c4b109e2) (w 0x8ce46c877707a2 0x19a1e8c1410625 0x5740d940678316 0x117c22a837082bb)))))) (q (q (q (q (q (w 0xe3a22ac40b0282 0x102c0a0809b04ca 0xf3c5c58a268137 0x2421c7c7530aa2) (w 0x2460a088b308b2 0x26c0d987cd15a9 0x116618c850f07a2 0x57e0af851d17f1)) (q (w 0x5c031c063001d 0x13ee2a78954802f 0x1c02280c68d0e1d 0x6ea282c6ff00d6) (w 0x12c418e83250dc2 0x8e43ac81bb8302 0x2e141b785da864b 0x14265f98a2286df))) (q (q (w 0x109a20ec41d1825 0x2e24111815d00c6 0xae4181879b0142 0xd3c00c40a18a3e) (w 0x7c40c142b98d8e 0x143658b86a48a17 0x1a8228bc5670d21 0x8e41b743bf877e)) (q (w 0x1faa1b7c7a30eba 0x7cc06c451d8266 0x2cf44ff822e83e7 0x1a2c13386a4845f) (w 0x134c18a83de8a47 0x4d45ef44d38a22 0x214c18a89f68a5b 0x4de11881368a67)))) (q (q (q (w 0x1e8c59e829b12f9 0x6340dc45358eba 0x1b4a0c6c3190446 0x23b428241b99116) (w 0x179c56b85b28a7f 0x15f60be8bf08a83 0x15c6144857106d9 0x1bac2d981f70be1)) (q (w 0x9041e685528aff 0x161e1768c9c8483 0x1a4222dc45b0345 0x12922c5c6fd000e) (w 0x16361ab80550256 0x164e38582ed0e35 0x1602124c2390491 0x1a6a0ecc58503b2))) (q (q (w 0x2d451e4599800e 0x166438a45ab8b6e 0x16f65b385f08b33 0x8e43ac85091479) (w 0x14c2fe4509824e 0x1d7414085088b8f 0x6d20fdc12703f6 0x1bf20dac51f0606)) (q (w 0x1aac08c86ab0362 0x142611688728363 0x17560df899717cd 0x3c22f9c0070d15) (w 0x1cc03284ef0cce 0x1aca039c405022a 0xa44147873f14b6 0x7fe14881fe851f))))) (q (q (q (q (w 0x13be40f8ab1132d 0x1c743958c090d79 0x17f655d872a8bf3 0xbfc18081e71741) (w 0x2a4a301cbf317d6 0x2f8c2ef83ab020a 0x10c009847d139e 0xec41ab8a168027)) (q (w 0x157c36a41058946 0x25542a582c686af 0xc7c18e83010422 0xd045f582810c1e) (w 0xda43018bf316b2 0x1b4a108c9d3120a 0x182636286038966 0x27342ef861b0422))) (q (q (w 0x11f44e983f1139e 0x20a2108c4a5087a 0x18564138bf302b2 0x4e230dc0d101cd) (w 0x177c30a463185aa 0x274c4e789a30002 0x1856108849708fa 0xf6c2a484ef0c05)) (q (w 0x1854362847d104e 0x84424b89d3120a 0xc02108c3570d16 0x187c4d78beb1252) (w 0x241425183b117e6 0x28443ae460393a6 0x44418946158f46 0x23cc03687d101ce)))) (q (q (q (w 0x4cc259868500ca 0xebc362806d8a1e 0xc743b440e78946 0x211c288869b059a) (w 0x1a8415e8a470f4e 0x180c07386930ce2 0xee41d8842d04a6 0xd5c10884a30942)) (q (w 0x25dc23282c681cf 0x39e07386c68223 0x274c1f880130215 0xd5c009c10501be) (w 0x274c06f804d0086 0x1a92073c0e70d8e 0x1142082c4a5087e 0x1a9441388290b5e))) (q (q (w 0x1b4c55786a48423 0x15b45e584ee8967 0x842277c47708fa 0x41424b89a30002) (w 0x11f44e9861f0bc2 0x416073835708ee 0x19411a813d0105 0x1a2433986ad0d76)) (q (w 0xebc1dc83b104a6 0x128c43284a10c06 0x20e0738357020a 0x17f44d183b10949) (w 0x13402189d30026 0x39c2af808301be 0x1f9c30d40138d8e 0x1d72041c0650262)))))))) (q (q (q (q (q (q (q (w 0x168c1928bdd156a 0x1e8c40282d5005e 0x39e4b5823914ee 0x4161f8849901da) (w 0x1b0c06886510105 0x4a408a86310cea 0x12540fe81051132 0x168a041c01306ae)) (q (w 0x1822068c2db17ba 0xd02082c083087a 0xea430883170c3a 0x4c644c84ef1796) (w 0xfc424d81390c12 0xea4036413d9132 0x4e409586c50bae 0x4f424f83af0772))) (q (q (w 0x3b41ab88990202 0x1a2c0418013020a 0xf7c23885ac80db 0x8e43e286250b86) (w 0x74c1d040838dd6 0x13243854105904e 0x4f444f86d2827b 0x4c08a842d087a)) (q (w 0x20a40828450827b 0x1b544c4813d1132 0x41603680130abe 0xd8418f831d06dd) (w 0x127421e884301ae 0x1e8c3ae8239024e 0xf7c41384ba827b 0x74c09e81fd8dd6)))) (q (q (q (w 0x1d743d1813d8c56 0x1b40808013020a 0xd54068861480db 0x1b1a068c499087a) (w 0x62446f406d80da 0x8c45d88309020b 0x1a8c38e868705c6 0x46c090811f0ea2)) (q (w 0x157c35e870d162e 0x21042d14211822a 0x227c36242538b3a 0x1a9c36181150966) (w 0x84603680130422 0xb5407384990105 0xfc417981270bf2 0x84403680130abe))) (q (q (w 0xb34118830881cf 0x1d74041868704fe 0x1af42fe85f9023e 0x47e08a855f07e2) (w 0x1b41088b030d49 0xa6459942318026 0x1d7409c83df0796 0x4e63568899100e)) (q (w 0x1ba214cc9fb0da5 0x4c414c42e3862e 0xb3424d811507e2 0x47c11881390106) (w 0x4c036821101ce 0xe4c35240e787e2 0x1b4108811f01ce 0x4f4126406d8026))))) (q (q (q (q (w 0x8e4036811b0eba 0x4e36380130422 0x13c4036c5630d9d 0x158c41e40138026) (w 0xb34287830881cf 0x181a08fc79304fe 0x6ac580413182ce 0x22aa09cc47d0932)) (q (w 0x94c21d842f189e 0x4f609c860312d6 0x10ca0b3c15108fd 0x2f4429383350a8e) (w 0x1140be81a08357 0x2c5c25b8750808b 0x12744b2417d8d7a 0x168c0cc86030fe2))) (q (q (w 0x201409c87a3027a 0x4c1ab8c8b05aa 0x4f621d842f01da 0x2dcc3e288a70b81) (w 0x3442ba82d912ea 0x10f460c82390c2a 0x346645843b085e 0xaec64a87a70e8d)) (q (w 0x88406841998ea2 0x10f409e819901a3 0x3b4009855f085a 0x2264318413d8202) (w 0x5e4588419986ae 0x8463ae86151346 0x15fc40e803110e5 0x1f8441883211332)))) (q (q (q (w 0x322c44c82108443 0x3064110810106ae 0xd5c64581670dd6 0x3b4009813d0332) (w 0x28a43e28c06827b 0x1ad20b3cc8b05aa 0x6540a486b70db2 0xb5409c87a316e6)) (q (w 0x10fc068843f085e 0x157c2fe83e5101a 0x34609e801301da 0x314440382e307bd) (w 0x3440be86a51132 0x4c076855f07e2 0x4e636380d1827a 0x4f61258a450499))) (q (q (w 0x265c30b83271109 0x2b745e38657029e 0x8ec5f382891792 0x10c4220856d037e) (w 0x6564a680c682fb 0x133a0ccc1eb1111 0x43451741bf861a 0x25a2086caf30f9e)) (q (w 0x1c6a0f5c7c90126 0x1c3c108c713087a 0x8c63dd86948443 0x1caa14cc29b16e1) (w 0x87c4d042bb8f12 0xb8e00a8326843f 0xc26243848b168d 0xc36352844b0d8d)))))) (q (q (q (q (q (w 0xc2a048c4070121 0x17c2082c26b020a 0x265a18fc2890536 0xf7c2c083cb062e) (w 0x1d446a431787b6 0x7840f180350102 0x50c46083111146 0xc240f54035878a)) (q (w 0x113a03ac40308c2 0x101c5354081814e 0x5dc0f381a2814f 0x6cc0c9842683c3) (w 0x78e03b86c48327 0x28920f5cae90e95 0x4bc4058b0b029e 0x87c15843098096))) (q (q (w 0x278210fc2bd08da 0x8dc2c342b18fe2 0xaf627a88ac846f 0x2bc2064c0c9002d) (w 0x4fc205845f0c9a 0x1c7403b86a2827f 0xd2c2ad866a8623 0x1e3c3948557038e)) (q (w 0x163c36441c78d92 0x2c140f18ada864b 0x1dc34541e38472 0xadc54a40778d8a) (w 0x1c7415bc47b0f1a 0x143c45c83248683 0x1b14368855b0d86 0x155444686d486df)))) (q (q (q (w 0x1b0c1b786d1064a 0x1b0a1b7c6d10ab6 0x155c19286cf0696 0x1b442ad836f0da2) (w 0xe4e0de865286df 0x15aa1d0c7ed0ea5 0x11ec16243c587c2 0x1da1e5c58f0d92)) (q (w 0x1b0a1f0c6d106de 0x1b54368855b0796 0xf2e1f086d1158e 0xe0a1f0c49713e9) (w 0x163c36486d103c6 0x75c1e541e386de 0x11d423c896c8797 0x155c0f5874c885f))) (q (q (w 0x21c34541eb8da2 0xdbe368836f0d96 0x163c36581a90da5 0x7ac5d686d48867) (w 0x10cc548857903c6 0x15541e5836f0da2 0x18845ec41e38da2 0x110421884b9097a)) (q (w 0x8e43f08bb90ada 0x46c22b41eb8f2e 0x7040c28b1086df 0x18142d682a30bca) (w 0x74c42183a5016a 0x70613a8508830b 0x15b414482ab063e 0x241c0e9836f030a))))) (q (q (q (q (w 0x61611c862b049a 0x9d20e0c1c10be1 0x10c1af42a38f8a 0x2a143a543a58676) (w 0x10ce23c84248797 0x113e00180c71691 0xcbe19b832f0ec5 0x702228c4630e21)) (q (w 0x7063ae862b0536 0x8e45c58b3d0b79 0x10c026864e88af 0x130c394445f81be) (w 0x1146228873488c7 0x19da227c44f02b1 0x92a236c6ab16fa 0x6c437e4187830e))) (q (q (w 0x11de2a48b568363 0x239223fcc8b08ad 0x122e3058755035a 0x22ac2e4899311c9) (w 0xa2c5eb837514fe 0x78c59e833709e2 0xefc07086a0892f 0x235c1fa835c877f)) (q (w 0x423880110aa6 0x1e8c11c85350c4e 0xfd63ae831f0bce 0x78c39080130e3d) (w 0x14c09280de893f 0x3600686d2896f 0x1184236877d0361 0x1cc20d8c403021a)))) (q (q (q (w 0x1b22230c74d0abe 0x24f4380446d86ae 0x1b1c2d286cc8973 0x1b436444bb8ef6) (w 0x1d442af87348987 0xd45be868489df 0x143c01ac07b0d76 0x130c1c586d28a13)) (q (w 0x344392438b83c6 0x158c364457583c6 0x8241b389388aff 0xc0e042098c42) (w 0x70c31385530412 0x19743ae8289063e 0xaac4188239072e 0x6140f541c18ada))) (q (q (w 0x2d60f184f7016a 0xd7c4e689810c5d 0xf5c0e0418586ea 0xcc33281848383) (w 0xea413a85f70086 0x2d43b6887305b2 0x20c41eb81c109ee 0x15b40f182ab0732)) (q (w 0x10f431581fc8067 0x20c4019849f0f46 0x2ee2019c38b0d96 0x1b0a05ac29b0a2a) (w 0x11fa019c5390066 0x78c27e8057065a 0x616019838b0d86 0x15b449380c30345))))))) (q (q (q (q (q (q (w 0x7dc2b8817c8187 0x30c19681d10916 0x1b2c0f184fd00ae 0xcc0c2838b04ba) (w 0xc3c13a88108067 0xad459e862b030b 0x18ac13f81848383 0x1d74287839d167a)) (q (w 0x20c453184950d5a 0x6161c5856d0556 0xaac418850f0381 0x61431c86c50ada) (w 0x1b0c1c580330732 0xb41ae40338a72 0x12f41d584f716a6 0x93c2f889ff047a))) (q (q (w 0xdf40de8a7f0496 0xa443f0856d13f2 0x2cf4245402d83c6 0x30c1968457030b) (w 0x15c0f184fd0716 0xcb40c241c18066 0x61627e80570186 0x27fc4d682f91105)) (q (w 0x24ec3f0837d05a2 0x30c0e0829113f2 0xcc27e8057065a 0xce0f1838b0ada) (w 0x312c0198b810d85 0x78c58681848187 0xce019838b0186 0xb2061cb3d0059)))) (q (q (q (w 0xe2c019893b05a2 0x1c742af8710805b 0x1cb42af87408067 0x157401686d4830b) (w 0x24443bd402d8d9e 0x146c29e8545074e 0x2f3463141c18606 0x92c3d689010f8e)) (q (w 0xdbc11c8615027a 0x13c40bf84b10a32 0x70436681e30472 0x1b2c287801307ae) (w 0x78c36986c50d92 0x24ac451413d805a 0x42c059827f020a 0x1b0c352811b1476))) (q (q (w 0x1b22082c50f0da6 0x87c361410b8026 0x78c082810b0da6 0x416365813d0d8a) (w 0x2c6c355838d09cd 0x118c264842d08d2 0xb4278834d0362 0x1424385410b83c6)) (q (w 0x414364800d0216 0x1d72006c46d0d8a 0xf4c25441058512 0x14d425889e70aa6) (w 0x20c42b68b4903da 0x78c11c84f102fe 0x12744ff881e8217 0x11c448383610766))))) (q (q (q (q (w 0x7cc085822d01ae 0x8e4278817f0be2 0x4160f181051062 0x207c4f084d70839) (w 0xed430f89ff17ca 0x241c1ae8361066a 0x8b406b812f08e2 0x17c408585d703e6)) (q (w 0x13c40bf8b3d0bea 0x78c53188310472 0x12ca082c10501af 0xe94227410b923a) (w 0x273440f83b30a26 0x177c47287551542 0x17d42f8860b0b72 0x78c53f8b3d09e2))) (q (q (w 0xeac0ca80da827b 0xccc2fa85f10b72 0x13c4549824d0a9e 0x204c125419583c6) (w 0xccc472854f059a 0x42c0ca813d0a52 0x143c2b6857909e2 0x29fc59e84b7020a)) (q (w 0x1b2c0f1800d005a 0x35e24a80d6820b 0x2f942888af71259 0x191429384830832) (w 0x182c2fa88e50eaa 0x204a085c4950ada 0x153c52e824b073a 0x14a447282cd180a)))) (q (q (q (w 0x29fc59e84950216 0x35c28781e309e2 0x1b14006802d020a 0x184129400d88da) (w 0xd7419a84dd0776 0x7cc1d5847106c2 0x17c44f8862d0c8a 0x74c140860f03f6)) (q (w 0x1e8c3ae88051202 0x13c411c817f05aa 0x2ea2030c1e316c2 0x86c2588af50b2e) (w 0x60c2ef85fb12aa 0x35e0f185f10bda 0x4160f382d71751 0xa0411e808d01ad))) (q (q (w 0x1845b0845f01e6 0x1340218bf301b2 0x13c4082812701be 0x13ec4a640d783c6) (w 0x36c063800112de 0x177c0f184f10756 0x1b2c51786c6818f 0x3d41a881058da6)) (q (w 0x8f4249895504fe 0x179c0638003000a 0x17d42f885b90bbe 0x78c006802d09e2) (w 0x25644cd81048007 0x151c2a4857304fe 0x2eec2d1859f05fa 0x35c278852903ce)))))) (q (q (q (w 0x78c006802d0392 0x5ac06b80610006 0xe364802d001a 0x16352810d0da5) (w 0xf6c21684bb0da5 0x154436580050d8e 0x78c01684f10496 0x724001828d0d92)) (q (w 0x30c016800d01ae 0x1cfa001c46d001a 0x38c38540058dae 0x1860a286d2801b) (w 0x78c278806b092e 0x31e07d871a8187 0x16a430b80431329 0x142a021c5db0bc2))) (q (q (w 0x2c5427188c5005e 0x564126854f0aa2 0xbe0f1833709e2 0x1d745a481d303d9) (w 0x2cf458780bd0f46 0x2c5428584e281af 0x93c126829b0a9e 0x4026835d002a)) (q (w 0x78c59e833709e2 0xa6c53681868003 0x4021802f009b 0xcdc59e80d70596) (w 0x78c58784f100d6 0x78c278806b00c2 0x601680030186 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,83566440808473),(2,1008874494372872279),(3,12953264180),(4,65289927318514504312086568),(5,5755942663878540451868),(6,963870384137904182),(9,7933054781343073214504),(11,84122438541352),(12,2089046),(13,544757998046270071656327864399),(14,100609676443681),(15,108313439338637),(16,139101174235188),(17,1044961021859758229),(21,47832446869511),(22,83569729249305),(25,105561572687936),(26,76170628539850152513339417),(27,104465886683271),(29,51682885181459),(30,139102516093015),(32,391835709717291015),(34,468430988847120391),(35,752682354924100121503320973317),(37,1842020079102066713),(38,8389042221),(40,22541934731281),(44,257522661221307960915172458512),(45,126458064986134),(46,79723788034088),(47,16712015912),(49,689131016531525672),(50,84122371432488),(51,52896666505286962776145960),(52,1499262),(53,66527433515093),(54,1761382),(55,4685909879624235933721),(56,9371815287538842992813),(57,532378597948681272624333258785),(58,1139536614907371733),(59,16710631448),(61,123708011634845),(62,4612235524109293625421),(63,139102919524565),(64,1031443076219084933),(65,27808467073957205939494936),(66,959372834509135924),(67,136904298405928),(68,1270064574820999191),(71,9335065929423309217937),(72,1013428126611644569),(73,1139534415481471191),(74,626463553456865894942412800147),(76,16643711061),(77,8301994206005082398760),(78,117107988783156),(80,1031410636598706216),(82,846760851511083048),(83,1013428127551135879),(84,117108257234996),(85,117108525670452),(86,125908376657972),(87,35738289020960),(88,824194469426700313),(90,572025878931218477),(93,31435871780660138572193801),(96,51682885427207),(99,7896071222853985009728),(100,824242854582886440),(102,1499260),(104,64987584768766307017072693),(105,33249297426088228964261943),(110,4686017986907825692697),(112,139103321989175),(114,1121449639368368183),(115,968359689912655900),(118,1761334),(121,3173083187703512612868),(123,1035933475532513344),(124,123709353599129),(126,1144040757646008425),(127,38385793128747474153087001),(129,38388006895679900590964765),(132,100616052645952),(136,21104030036372684855894208736691290144),(137,563009333559205917),(143,7121132297833584853020),(150,32945590051500394952376348),(152,314474250737466603459238527004),(155,7121298999745717608488),(156,7933054781343543337013),(159,1148541614333042833),(162,139096341798996),(166,463918594536169494),(169,468429891281559557),(170,4612154448320548741165),(173,14905261975772955222054),(174,70124560519167615516966952),(175,127008962355240),(176,7969952794534355320872),(177,8449577176787116400692),(178,1044926384022028328),(179,38385793097221177853755396),(180,1044961021926613044),(181,4362559541),(182,1026915284114505769),(183,1026924629963341877),(186,237713202851774116047855476780),(190,2576175536109233886121632683434025),(191,4685941425712012869679),(192,17115838899636491119977047892611629080),(193,17531416839961858464342022),(194,123153758814294),(196,100617059360808),(197,96218475716648),(198,127005338173480),(199,100616522227752),(200,572025878663061551),(201,70126183859674299409661992),(203,38085000704551694606196761),(204,4095636594410358448172),(205,37480242601799905253564444),(206,1639370194458026028),(210,21104030036372685446239567487525290016),(211,117110606078004),(212,16980386006),(213,4686017986908496977961),(214,4095636603756207259692),(215,38388006918205595376345110),(217,1044931881714614312),(218,8449401510561984184360),(219,38388006891179600975142974),(220,14363033724),(221,1159778960949688950461905772901964770034515974),(222,572025876515356719),(223,1062976521021718568),(226,1135012671898640540),(227,9187442435584168370201),(228,35737684910105),(234,572010484829167648),(235,2089080),(236,68727664771117),(237,12819341489),(238,1139514613868953628),(239,9372085506265264292013),(240,4685941425711475925000),(241,983093),(243,572014334193311791),(247,7084410007501277397044),(251,68725651234869),(252,1139540463197593652),(255,864776898751209525),(256,77077211823232328862720041),(257,436900846740611104),(258,689119468102099005),(259,8302025744948584366240),(264,9298167925025503092800),(266,139104865656919),(267,292766964148076561),(268,4464575972337149878289),(270,4685941425715099918383),(272,9298167936027263213632),(273,11879702568),(274,463922444504588329),(275,106115489980576),(276,70126220505415531740192793),(277,74962182529262065777508538),(278,1787959290313760772),(279,37782621554081212985098284),(280,9298113859840010592280),(281,2555883222985489329609869976092716),(282,11879456808),(283,1148524020133732497),(288,549493036313665555),(289,571992890830880815),(290,1013430326977044532),(291,4685909891720541560857),(292,562980193548214313),(296,9335011852140034465879),(297,4685968442362645880865),(298,12617678900),(299,11007066164),(300,103365100077108),(301,70126147123832480853164084),(306,8301994206003068969000),(307,436895896790343705),(310,76473118375285377283366964),(311,4464566976134622248968),(315,571990141984759834),(316,9298019304593834606645),(318,53329065648153),(325,572025879065714767),(327,554662125221656728397125492789),(329,4685909879623900176409),(332,68723033874473),(335,37782141844153106822406162),(336,38385719337267581029810204),(337,2068959301668795535373010177687591),(338,37478951172067865758367772),(339,314474553374961569013124489260),(340,1148524018388901928),(341,572024226576769071),(342,103916399468596),(343,139100906020916),(344,314474552673908725871066841134),(345,106115557072948),(347,38387195238940656766492694),(348,17114497145),(349,9372081013107238641757),(350,463922444504473638),(351,103915527053364),(352,8486529200182671515712),(353,139100905775156),(354,4685936917166730780727),(355,38387896039554180803002384),(356,1139536058171293783),(357,311998673296354778566795640857),(359,562985691509088288),(366,38388006918203397829484569),(367,11602063208964857975671800951727438177526618636332),(368,4649142491166938611741),(369,11953940565911115702309),(370,563016480653418504),(371,29319845718424221232062489),(372,38388006918200099294650412),(373,136904835899432),(375,345768926272266639111528692324196594950279),(376,819734300642713609),(378,69825297096763),(385,15638241320),(386,563017029805154349),(387,2109618215805171263175116624281616),(388,67962622927983702934326780931600490512),(390,116558702551133),(392,1144051203006005272),(395,37783433318921692816982060),(396,15638257704),(397,1416262035217067225583749366279567945563971608),(399,1783494176009527342),(400,4686035999657739141205),(401,68726255427661),(402,983126),(404,8449622214436684669076),(405,33551454891329966674599942),(406,38388006927186405009727496),(407,9408695218702589288470),(414,824250550828695592),(415,103914653884478),(416,5152207439436028788983519636561942),(417,35893516918730857462395918892006711334),(418,562985690569318417),(419,1823975442948964358),(420,69521425955105635625517190),(421,463918594066292761),(422,16980385975),(423,8120885333),(425,5050696363468403930107092341694488),(426,69825297080375),(427,1761406),(433,12839492374438441771036),(436,224306412503116),(437,983142),(438,563017030140862524),(439,572010482681225241),(442,572025879132741702),(443,1824008432324231172),(444,68727664648261),(447,139102919336093),(448,9335065929974206136480),(449,136896043286552),(450,7969952807179208827016),(451,125906698272808),(452,5608368711287790272536),(455,255044061059634071796221026329),(457,314474551308696521685982322694),(458,69827377619015),(460,4686036000755102965813),(462,106113677393948),(463,3173213809135472132100),(464,463922444504629301),(465,105785695184723516353790014),(470,136904768659609),(475,563003284902903825),(479,1013416029232005144),(481,9298113876332685008950),(482,1139547610493526229),(483,31435797795506767761055769),(485,1035945570361876582),(488,1013416031648350361),(490,15052948535398095282194),(496,2109618216107587226056855999053894),(498,1135023664799686749),(499,959350842195345448),(502,1035951066040688711),(503,62871263855890825760309384),(505,463918594938707993),(506,20771662145633315487413635254128590888),(507,571992889958408224),(508,53332153065494),(509,53332622712849),(510,1144053407936053374),(511,963886880704634934),(520,563017027993190445),(522,139101174136884),(526,53882311630898),(527,563017029201076269),(529,123708011454489),(530,2555858464184223903071264458350610),(531,1044931881580167208),(532,16711876648),(533,1035875746742345753),(535,38084963802056898225299532),(537,171520758076205289155981451964781326180370),(545,53331481591837),(552,1013427572224737344),(553,463901000940683289),(554,9408852904619844051097),(556,628943363725050130487401717800),(557,468400752277372933),(558,1121515068766494772),(560,126452293746774),(561,1013426472713093184),(562,4686035998007196393489),(563,1031441422924283944),(565,7969714102104837242920),(566,1032278),(567,4686036000755103006775),(568,37936842579973),(571,8255217749),(578,468430991934496847),(580,106115557081140),(582,4021840619162602684460),(584,572025879065534511),(587,572025879065714741),(591,8265096155427519242280),(596,2576175536109455283082613892792364),(598,9408852906269581377696),(599,1035951067718557792),(603,6509764625),(604,100064014549046),(607,2535603288052326241976796079046700),(608,139104060186676),(609,835670),(610,59380540940373),(611,60480052568151),(613,1049457474728665236),(614,292763115588919313),(616,1044961021859758132),(617,8560320664683168890965),(621,1139500876215558196),(623,79169199546393),(624,139103589269544),(626,3837386676580475330592),(630,123159731552352),(631,138546921832534),(640,7896161332229927927872),(641,16979533911),(642,7896161326732369788982),(646,85770296270901),(647,12953460776),(651,118207700975640),(654,7969862720892540354693),(655,125905154768936),(656,136899399237656),(657,702645111263764535),(661,572017630178107414),(662,8302007697010741805108),(665,70126146885093315647807548),(671,8412679184492260171830),(672,119989651124386389173518340),(695,270246217769164845),(698,69521167682613175105888309),(699,139103590424628),(701,16980295801),(702,544992182982221831),(703,1892438),(709,819690320177823768),(710,5841574154027142235941699756163081),(711,1761400),(712,16979255381),(713,9408974489709651165238),(716,1026875694917255192),(717,1135033558257049705),(724,213856219611140),(725,122407318197095717618630660),(726,216055242866692),(728,222855504085979434330626260996),(729,218254266122244),(730,213858904293420),(731,222652312633348),(733,224851335888900),(735,1139534415212847257),(738,1416262035217067225583749476978046786330763288),(739,14811038588914364183625737),(740,3320765255823988736044),(741,2576135918400793430707230954848280),(742,122602459422802),(743,572025878663061566),(744,3350811),(746,37782621617138756137476149),(747,3318049),(748,3350817),(750,562985691106353184),(753,292758717542432797),(756,9408307908583805607961),(757,3350823),(759,14646976032994075500562),(760,217707194990636),(761,12952436760),(762,222105241501740),(763,224854020571180),(766,9371900838335818244189),(768,216060075294796),(771,37479061866046405432672284),(773,2361467000100808409132),(774,51132995616845),(775,1819489987679658030),(777,1013432526336352460),(779,3318085),(783,222657145061452),(785,572010485164728352),(787,218259904036963),(788,224307217989731),(790,3318097),(791,13503588686185123004494),(795,562985690569449504),(797,4612122903328390979609),(798,3318109),(801,563000534513254429),(802,3318111),(803,15053106167432971141196),(809,2213848004917117394950),(810,1035927977974374454),(816,3394583760066339667993),(820,1013428127953821748),(852,571992890495377430),(876,139103724937380),(877,51133398310982),(878,3542202753600629358668),(879,3837386689776091390007),(881,314474552710811219017844899869),(885,6174711827),(886,53332622417937),(887,65289853261284844677865524),(888,121508719485053),(890,69826370822199),(892,76472675504762084393787460),(893,121504423968819),(938,69827377741886),(939,51682885672982),(941,69825297276990),(942,4026982453),(944,3837386676579804192790),(945,56631157776406),(946,4685936895723972141081),(947,47832447057945),(949,51682885394454),(953,572013784035156053),(954,563009333156831302),(956,990910679572750388),(959,68726255427613),(962,3837386693622905561120),(963,4612140932571314167849),(967,8322211925),(969,106113677860892),(970,88521223381056),(972,1139529467276009625),(973,86321931657268),(974,25993934493259411985842180),(977,3691421732),(979,139103590645948),(980,117107988676660),(981,4686036000755103023164),(983,562985691710447648),(984,15089679859869974413318),(985,139103322087612),(986,37782363308667531545640989),(987,139098758258740),(990,68725986926624),(992,127008961830981),(994,34088551882759),(995,69825498669118),(997,116556286443604),(999,123709488275616),(1000,118207768879236),(1002,100615582834820),(1004,563017030140600349),(1005,55529364168745),(1006,117108257235078),(1008,69827377725500),(1009,571992890495336480),(1010,571992890495352870),(1015,37782510954677715259981856),(1016,4095636601008770613294),(1017,572008834085085206),(1018,38387195238940657437827113),(1019,83572547723273),(1020,88520953921552),(1021,139100905914420),(1022,572010484829143110),(1023,34088551882790),(1024,468429892288651341),(1025,563017579560869933),(1026,571992890495377446),(1031,1026926273861558336),(1035,123314012683421475182051360),(1039,69827377856604),(1040,68723839262773),(1041,68725651284021),(1042,314474551308673998739841744921),(1043,6778749013),(1046,9298230997419579277484),(1047,454902049835130905),(1048,572025875844210733),(1049,38083524775852071021019158),(1050,38387158345440414719606809),(1051,1026920776303419446),(1052,4685968447310448222249),(1053,468400752277372953),(1055,544961945942655001),(1059,869299194304897169),(1060,11953940565911451246596),(1063,1143993478645817425),(1066,549493036447866899),(1068,30239321432071),(1069,562985690770677777),(1070,11611045940),(1071,864776896871931929),(1075,563003286043729945),(1076,3557171245),(1077,138544975421525),(1079,138542827626549),(1080,563003285440143392),(1082,14647106630235101274130),(1084,391851654649405462),(1085,22542136057878),(1086,77077323008157111104757920),(1087,68725651243061),(1088,8486204919017993150497),(1089,2751725593),(1091,139646366089276),(1092,4095636594410358423596),(1093,16980295892),(1096,562985690770677785),(1097,15301812329),(1100,69825498677327),(1104,105565331103797),(1108,1013416030843027613),(1109,38387490413869084560539692),(1111,106115154313268),(1112,1148541614534811808),(1113,1013428677844263072),(1114,105011884302430),(1117,66526292647977),(1119,896273507364388902),(1121,16980418748),(1123,999917878961578119),(1124,97926828761958442332684358),(1127,2089062),(1128,495453140528324646),(1133,56631627538470),(1136,972894627769163909),(1138,69827377872958),(1139,9297978754048064987190),(1140,9298194926832661831741),(1141,117109666586676),(1144,105565398024256),(1149,37782068178787746623897644),(1152,34088551653395),(1153,572010485097168925),(1154,572010485097603104),(1155,55528894382085),(1156,490938544308133925),(1158,3837386691973973729321),(1159,990910679572783156),(1160,139103053717710),(1161,69822679752751),(1162,544974042382540825),(1163,454910296977645593),(1164,391843407506776071),(1165,85768416796697),(1167,4612122914325856264217),(1175,3542180230654153293840),(1176,1139528367697231896),(1178,2361444477154332344336),(1179,314456114820962973672685223952),(1183,3837386676580274069545),(1184,572024230267854903),(1185,3837170492802037260324),(1187,563007134804648013),(1188,68725651284027),(1189,563003285104500765),(1190,468430992672219143),(1191,562985690300915729),(1192,22542136057861),(1193,224853819129881),(1195,468429893160804397),(1197,139102516387892),(1200,1117010369560707136),(1203,1139537157682937943),(1205,69825297129531),(1206,38084963802053049397657676),(1208,53330676359193),(1209,544979540074897433),(1210,572024229395554336),(1211,572025876515348512),(1213,468427692124086289),(1215,247720521641435143),(1216,69827377635407),(1218,53332622827552),(1221,105011884277854),(1222,572024229395554366),(1224,88859885128365020432220200),(1225,468430990793498671),(1226,97926828761958441661038596),(1227,4021840617514677665836),(1229,37480242588286357860892700),(1230,1819489987478298665),(1233,50583239770118),(1234,4648863265240792809516),(1236,14905261975772418277405),(1237,1819489987679600669),(1240,50583642480708),(1242,117110941655092),(1243,6752080345311889596503),(1244,34088820334614),(1245,4503229787092090940668270696914985),(1246,960656281524044007686373842949),(1247,1026939476591673476),(1249,572025878461554743),(1250,100061396934681),(1251,4686036001857030864941),(1253,563017030140698653),(1254,1824027674583752780),(1255,1783495277937418316),(1258,117106310848599),(1259,563003286044188704),(1260,563003286044024861),(1262,53329803943961),(1263,3837386668332997222436),(1264,69827377872990),(1265,3320765255823787294745),(1266,1013430876732858420),(1267,563007134804754509),(1269,3837386691975785865248),(1270,123315045737117300424278060),(1273,314474552304838721562902642716),(1278,436896996973273113),(1279,4021840609816753848364),(1280,53332622442513),(1281,123314270987379752888311884),(1282,563017030140936269),(1284,35736879603737),(1287,16711983320),(1289,4685972942113311342617),(1293,959370085729984564),(1294,55313042283380487756718167),(1295,56631157776469),(1300,2398355985748178935849),(1301,14362312789),(1303,1139534415213011132),(1304,563003285842878496),(1305,563000535318634528),(1306,3542202751401538994252),(1307,2535571094356827459098052686889001),(1308,9298203973619302105199),(1317,436884902143926289),(1318,572025878327336989),(1319,14228070487),(1321,14363033721),(1322,4686035998007800373303),(1323,1144031967324389497),(1324,35737819324445),(1325,1139528917520195737),(1327,292768063793995808),(1328,292768064666312729),(1329,68723168157725),(1331,1035945576267456614),(1332,9335065929424986906676),(1335,7969714099905477402633),(1336,571992890830938160),(1339,571992890495352854),(1340,1139536614906896436),(1341,1117020816129425449),(1342,436884902144081949),(1344,990910129816936500),(1345,8302007697010741919892),(1347,16710942774),(1348,1148524020133838998),(1350,1139533865389334624),(1351,117108995465268),(1352,2039862),(1353,3557064723),(1356,47830903496723),(1359,38386715538020300621275180),(1360,314474553005990655443782287404),(1361,314474552378625695109095997484),(1364,959351393092788276),(1366,1842040971433844782),(1367,572025878662783005),(1368,563017029805056045),(1372,122106193546839783446552605),(1374,38387195238944507204976679),(1375,56630687997974),(1376,121504558719036),(1378,562985691710226461),(1380,7969961801733610037300),(1382,55011880739619910873260086),(1383,1032294),(1384,38388006891177951707627582),(1385,140200484135007),(1386,1013416031782568089),(1388,572025879535558743),(1389,83568722632727),(1390,68723436593188),(1391,15944596463624),(1392,572010484829167671),(1393,53332421566486),(1394,572017629976780822),(1395,468427692728418312),(1403,15101280465),(1404,4685765758937326624785),(1405,70126220505421030774784055),(1406,55529028624425),(1412,55531511930965),(1414,47832447131673),(1415,56630687506451),(1416,33539064520742),(1417,572025879132758024),(1418,495453140528414807),(1420,47832447000584),(1423,2576168106051072734124731871535159),(1424,4649011904371877331020),(1425,47832447107091),(1427,1139528367697559616),(1428,722988418703555085364703068164),(1429,990909029164294196),(1430,7895909093815544946774),(1432,68725986533393),(1435,139652338819167),(1436,38386900045993434027507756),(1437,544991085618315332),(1438,8389091381),(1439,106115556941876),(1440,76473044561290229835415580),(1441,136899398647832),(1442,139101174472756),(1446,463926292795285545),(1448,53332153065504),(1450,67103352950413652806238343),(1451,6778691666),(1454,4685909891720541642807),(1455,1648378493358686257),(1456,4362280977),(1458,56631157809239),(1460,116556353568855),(1462,100061396803607),(1466,4464575966839121977352),(1467,68725181480989),(1470,1946361873),(1471,70126220505415531538866201),(1475,51682885427219),(1476,842263300809064500),(1477,29140413915141),(1478,4685909891719199383577),(1479,2662693),(1480,2576106207235092483328596299292701),(1481,8302034749398522790045),(1482,572008833883758630),(1483,391851654649405465),(1484,314466089639638480371205775385),(1485,2576175541247389840785158816604182),(1486,38387232159450402621153321),(1487,314474552969038610054706028588),(1488,1842007985816510510),(1489,572013783833829438),(1491,563003285440045109),(1492,436884902143983641),(1493,38387232159441056772317225),(1494,4685936901221664596009),(1498,463904850170945558),(1499,468400752277356569),(1500,69827377856572),(1504,572010485164728400),(1505,56631157776435),(1509,68726255525973),(1512,572024229798355023),(1514,68726255476821),(1515,69825901322327),(1520,468418346275381273),(1522,68726725271643),(1525,1819524072808636460),(1532,129757876101284),(1534,240189082819664412155060797484),(1542,468412297619251205),(1547,572025877991931983),(1548,30240126869509),(1549,38386715538020300755558444),(1551,563017030409134125),(1553,563000536124137532),(1562,1892478),(1565,68726725025851),(1567,139102986444852),(1568,125352446451797),(1569,126459139006569),(1570,441397847553171506),(1571,123705863905296),(1573,1499238),(1575,35737685041193),(1578,4685909891720541642777),(1585,441397847553171511),(1588,1026904286045216792),(1590,5132006768635977921441615959269429),(1591,14905424110857367175174),(1593,1819487788119474205),(1595,1892406),(1597,423386197420032007),(1600,47830903496711),(1604,69825095983126),(1605,571987392802971689),(1606,100066027642933),(1609,463901001746030614),(1612,125348016988201),(1614,869299193499558033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753257 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec0f388690c0d 0x53c5c58bb7049e 0x220c093827d09e2 0x135c622400383c6) (w 0x52c017c1310c0e 0x8f4549808d0496 0x1d9406d800301e6 0x9f4278805703c2)) (q (w 0xcec0f18883024e 0x68c26e88e48007 0x2cf414c89350c16 0x15c0f087650006) (w 0x220c09384b709e2 0xbd4125400383c6 0x15f44a689350a9e 0x181a021c1e309e2))) (q (q (w 0x10e021865305ea 0x1860a58869176d 0x126c0218b3d1545 0x12dc093800312e6) (w 0x18406d888304fa 0x13c402b81e10eca 0x15cc241400383c6 0x68c26e83a28087)) (q (w 0x31cc49a860b0c8a 0xcd40018b7d050e 0x784030833b0ca6 0x78c278876500ae) (w 0x2e2c1cf802e811b 0x36c04686070476 0x784030833b0ca6 0x78c278876500ae)))) (q (q (q (w 0x94c021859e805f 0xbec322883b09ba 0x194c017860f05ee 0x184441833b066a) (w 0x78c278805703c2 0x153c4a6402f8006 0xb8a021c6530496 0x20fc2be8c0d06ee)) (q (w 0x31cc08389350c2e 0x10c4418b7d050e 0x13c402b80db00c2 0x78c48a897306e6) (w 0x4bc03c81a2811b 0x18642a985d909b2 0x28d436e88490842 0x8ec13882f51716))) (q (q (w 0x23409886070a4e 0x10c00183c71106 0x36c030876503c2 0x25cc1b984f100ae) (w 0x2360f1802f122a 0x26541dd83630dd5 0x18f42be8c0d0b66 0xbec2f886170c5a)) (q (w 0x7245b0816b0c1e 0x25cc48a8373011a 0xc1e38883005e 0x1843b281e10086) (w 0x78c278805701b6 0xd944ff8be4805f 0x167c32285270906 0x15b42fa860b0b42))))) (q (q (q (q (w 0x10c01782910512 0x1d940f083c70006 0x13c4030805701b6 0x4016846d03c6) (w 0x118c5c9800a8007 0x1456f81150246 0xda424b892f0096 0x1ac02b8bd708f6)) (q (w 0xdcc1c78473075e 0x13c44b9848507e6 0x118a017c1e3066e 0xc22002c00513aa) (w 0x2cf44ff85d9041e 0x6744848659176e 0x78c03580050eea 0x1ca2002c06106e6))) (q (q (w 0x1b2c00581451726 0x1b6c00281c91046 0x45424d83c71642 0x1ac1a5888300c2) (w 0xdcc1c78473075e 0x13c44b9848507e6 0xc0f1802f066e 0x187a000c02d0002)) (q (w 0x110c48189cd130a 0x6000868a8007 0x29c2001c1210005 0x5d2002c28d0ade) (w 0x1f14172848108f6 0xba42a0802b0182 0x1d741fa81570be2 0x15b415587a3167a)))) (q (q (q (w 0x13dc16f400b83c6 0xae2b689ff1672 0x2e7a016c4b102a9 0xcdc1ba828b054e) (w 0xbe0f184f117ae 0x21fc12583e11785 0x78c278806b066e 0x110461183588087)) (q (w 0x107c3fe404b8766 0x5f40fb40618ada 0xaa046c1e309fa 0x1f840de82d106fa) (w 0x17d2060c7ab1772 0x13f40358191011a 0x7842e440c383c6 0xdd418385d500aa))) (q (q (w 0x12a206bc1e309fa 0x30c06b815115ba 0x2f5c14583750c3e 0xcdc0f184fd00d6) (w 0x23243ba8a028187 0xcdc0f1806b13fe 0x163206bc5f70c32 0x12c1ac835f053a)) (q (w 0x175c06b83b30882 0xcdc0f184fd0bea 0x234456982bc81af 0x15342e685a681c7) (w 0xcdc46884e30a4a 0x18402a830681e7 0xdd4061802d065a 0x13f40358bd70516)))))) (q (q (q (q (q (w 0xbf2016c33703c6 0x1cb2030c20d1326 0xa8c40240c388a2 0xd3435940f585aa) (w 0xd3c01e846281f7 0x1ac2061ca8d0186 0x1caa082c6bd0abe 0x1104323410b8572)) (q (w 0x2ac2091c817021b 0xae436a412f9006 0x4f614883928263 0x78a026c04d045d) (w 0x1e3c1c44145949e 0x54644981e28297 0x3e456a827907a1 0x1f3a0abc0010a1e))) (q (q (w 0x147400741598282 0x11ac06580cf002e 0xf440b78458802f 0x2cea065c50f04ca) (w 0x20b7c3951302 0x2d40604017802e 0x130c14885650e0a 0x130c01e86d303c6)) (q (w 0x130c1a786c703c6 0x32c37e40b583c6 0x42ca86cb0aca 0x3042b283fe8183) (w 0x78c26183f1016a 0x3061cc86d2816b 0x5d626181e3007a 0x2d426188310015)))) (q (q (q (w 0x32e06580008017 0x32c38d81510015 0x2d42ca86cb02ea 0x1b1c0f184c3007a) (w 0x2e0f184c3069e 0x21bc2b2855d0e19 0xd3c005810b007a 0x1c7205ac1e30986)) (q (w 0xd3c085855d0196 0x1b2c00580b503c6 0x304361400b8986 0x78c261803d0aca) (w 0x57c0ab86c4816b 0x1b2c00581e3007a 0x2e61a80b50986 0x51205ac1610001))) (q (q (w 0x2e36784c30016 0x21ba060c0ed0d91 0x11b463b81e3007a 0x168c2b18b368197) (w 0x92c14080f503e2 0x135400580050fca 0x31dc16a85950472 0xc6457d40cb8196)) (q (w 0x78c4ea846c82a3 0x58606586c482af 0x298c3c9850f0625 0x5840ab875d04fe) (w 0x4320abcc770002 0x1245e0835b072a 0x3543f7812b0772 0x17d42eb85f70002))))) (q (q (q (q (w 0x11ec1aa88310322 0x1d7418f854108e2 0xf438d8a630322 0x2c23d823918f6) (w 0x47c3ae404983c6 0x423d8a630eaa 0x32c02486d3023f 0xf426a800b02ae)) (q (w 0x1262b286c303c6 0x15fa00bc133002d 0x2b8438740498092 0x2e9c38e40cb94aa) (w 0x78c15c80cb0e56 0x12426a800b0d92 0xaac23b872e8197 0x5ac0a480f50db2))) (q (q (w 0x1457d849f0f46 0x1b4c59383fd05aa 0x125415c83190196 0x78c02484d50016) (w 0x135400580490026 0x4c40f1400583c6 0x47c00540cb8092 0x32c26a80050d92)) (q (w 0x2c00980490372 0x160f1804909aa 0x1bfc29f84b50641 0x11ec0f180050aca) (w 0x1b4c26a800b0196 0x159437f40cb8092 0x32a002c0050092 0x4c36480050b22)))) (q (q (q (w 0x78c26a800b0092 0x2e41086c4800b 0x1260f1803d0da6 0x298c00082a90d49) (w 0x78c01e86d30daa 0x2d2024c6c90092 0x2d600083850192 0x1d8a064c0050d9d)) (q (w 0x8ec0c140cb885e 0x7c4065894d0496 0x55426388db13ce 0x10a065c2910962) (w 0xa4406583370096 0x1b1406481e309e2 0x9cc12540438092 0x177417f84e5134a))) (q (q (w 0xcdc36180b5022a 0x2d6000840b0522 0x1954065c56101f9 0x32402186cb016a) (w 0x1240f180050d8a 0x10e0f1803d0da6 0x1a0205ac0490d85 0x3ca07ac6b71662)) (q (w 0x3ce1768a8902e2 0x3ce07980b3065d 0xbb41548c9d01ea 0x1b542878001000a) (w 0x10c05a809b0d96 0x78c05a80cb0002 0x164c079409b800a 0x166c1e5800d0ea2))))))) (q (q (q (q (q (q (w 0xf402480050136 0x1b2402182f303c6 0x10c24b80c88087 0x1b240f1803d0da6) (w 0x12628186d28087 0x51204dcabd1729 0x13c44db40438086 0x10e02186c8816b)) (q (w 0x1b4c0008a5b0d49 0x228402186c514b2 0x4c02140c98d86 0x31b2065c0c903c6) (w 0x101c09a824b0126 0x8e400086af0e42 0x3540dd872881e7 0x10c3e283f10002))) (q (q (w 0x20c1b1899a81eb 0x18f41e682410ae6 0x12c44838c6f0b6e 0x1f1407a80f30302) (w 0x8e416a8a5902fe 0x130c064800101aa 0x1b0c02183f10196 0x32645982068107)) (q (w 0x322041c0830d89 0x24e23481350126 0x61452c8407020a 0x20c25c803309de) (w 0x10c1f880cb0002 0x13c40f140839142 0x1604180050d9e 0x7c33a806507dd)))) (q (q (q (w 0x12940ef83af0772 0xfac039842d0a1e 0x1f743698a5b07d2 0x157c00984050012) (w 0x78c00080050086 0x10c00b80008013 0x4c20280178d4a 0x402181e3155e)) (q (w 0x10c1ab80050012 0x1b4c2df86ca8013 0x1b2a009c0430002 0x298c00b401f880e) (w 0x10c0008013003e 0x159c36180050012 0x1aa436140058086 0x1bfc5d6870e8013))) (q (q (w 0x78c002857501a2 0x29645a0874a8027 0x140008bad1042 0x158c36280130d86) (w 0x66a009c3f108da 0x18a41ee8363083a 0x59c57e83cd0dd6 0x2e84390863f1832)) (q (w 0x208452c8a29051e 0x8e46458bad05aa 0x438181850e26 0x159c009800507e2) (w 0x1410682428027 0x5e0028c4f0ca6 0x3ac059800908d9 0x4c09a840707e2))))) (q (q (q (q (w 0x1b4a004c5670002 0x231c24383710702 0x29c09a840701de 0x4f400b827f019e) (w 0x14627800f004e 0x240008097013e 0x261f8846d0026 0x3232009c4cd0009)) (q (w 0x13f436280090ace 0x12004c1e3000a 0x25446140179932 0xbbc04087dd001e) (w 0x1464980170166 0x43cc85bf0abe 0x5e367800900fe 0x5a00fc13903c5))) (q (q (w 0x16fc365801f080a 0x5e00480010da6 0xfc18a8ae713fd 0x43407483eb103e) (w 0x324c57e85f70166 0x1b3c05181ab011a 0x455787930d4a 0x1464582490012)) (q (w 0x1b2a013c3d703c6 0x24000802702b2 0x14343634027802e 0x400f86cb0122) (w 0x9a004c0170012 0x11b40008009080a 0x159c2b186c307e2 0x260f1800509fa)))) (q (q (q (w 0x78c00bc9d50d91 0x2954362401f8012 0x2e005801e804f 0x305c01887b10219) (w 0x154411e876b0ffa 0x2ee450282d1146e 0x15b42e7847b0fc2 0x1400080d50322)) (q (w 0x1f6c00240318522 0x2e00586c28087 0xa7a004c0090d91 0x14645847b170e) (w 0x20cc05f829e80e7 0x1d7400282490472 0x2d44091407380e6 0x68c02a812b0f7a))) (q (q (w 0x16ec2d481e90ba6 0x250c59187ff029e 0x406a807302e6 0x298c00282391232) (w 0xa7a039c2f30012 0x2cf42f8862710aa 0x924017856d1916 0x240028afd000a)) (q (w 0x1b544588454805f 0x1b2c000840b0282 0x7c005802f00e6 0x2da4004400b8d86) (w 0x132005c1e30016 0xa4419b80610096 0x12d456780050012 0x974365801f0062)))))) (q (q (q (q (q (w 0x1b32017c0090016 0x7c148802f0086 0x1a9400080f9005f 0x43ca81088063) (w 0x1152018c0310016 0xc4352404390fa 0x35c0bb84e28063 0x2fe438b8061866e)) (q (w 0x14440fb812f01aa 0x5243ec85470226 0x11143c387150c86 0x4040ff80010d96) (w 0xf438d80050062 0x1ce01781e30012 0x1a04071817701ad 0x19fc3438bf905da))) (q (q (w 0x1cc017800b01aa 0xa743c38b31155e 0x44c28881f7025e 0x1b2c22286430292) (w 0xc4002801f0002 0x354030407f8012 0x18600280090002 0x8dc3a38bf90e99)) (q (w 0x2abc039800b00fe 0x190c0a481130a22 0x7dc3ec854700c2 0xa742228787025e) (w 0xbc00f80050062 0x132017c0010d96 0xa743f081bd089a 0x1414e87db0daa)))) (q (q (q (w 0x19d2026c031003e 0x13409f80310026 0x2a009c001005e 0x1400f802d1896) (w 0xe84004402d8012 0x1b52026c031053a 0x1bec253402d805a 0x1341d784730496)) (q (w 0x19e419b805506be 0xbc20580050e2e 0xc414e80090002 0x102c0a080428063) (w 0x157401840438002 0x4c016813f0086 0x7c000802f0016 0x131c5eb88aa8003))) (q (q (w 0x1ac00086c68017 0x78a000c1e30012 0x6000800509fa 0x11cc4dd400589c2) (w 0xb540bd83428013 0x7e35586b70027 0x240c00189ab1721 0x48425283b307ee)) (q (w 0x10b452d8405003e 0x1b4c5408911071a 0x1b142af86d50002 0x1b4c0038563000a) (w 0x4233401f8002 0x1d04009873a805b 0x158c00f87130e06 0xb42af8a69080a))))) (q (q (q (q (w 0x159c00080070da6 0x116c2d6401f8b1e 0x3142e285c30426 0x9a419d823f0116) (w 0x5ec5d585290fca 0xb5427e88390a4e 0x7e00f8016805f 0xc6000840d08b9)) (q (w 0x109200fc01f0da2 0xb4c0698b0f15c6 0xfe42788337172e 0x46407f4043817a) (w 0x1ea412b404d85aa 0x6cc213803900ab 0xe628f83030a1e 0x6d2030c0050da5))) (q (q (w 0x4111818b00ba 0x7e00f868a80bb 0x44ad827d0d59 0x7c00089710aee) (w 0x1aca039c6d300c2 0x1fe000804d12b6 0x1fc040c5770e25 0x4058407f8002)) (q (w 0x1fc38180810107 0x7c03980750e82 0x4369855f00c2 0xf1200bc6d1002e) (w 0x5e36980170a0e 0x428f8a8f0d15 0x109c0a18066803f 0x1f3c0b481b30326)))) (q (q (q (w 0x147c2b183030a1e 0x17ca033c001005a 0x286c00740738002 0x11cc13f87f916aa) (w 0x2a43aa87e11496 0x15b44e584050dde 0x158c1a440758002 0x132c5aa87d10a76)) (q (w 0x11cc29285110ff2 0x239440f8a4b00ea 0x2a42b689cb0eaa 0x5c20286ef02c6) (w 0x7c36482d50002 0x19a447440758d8a 0x1f8423989bb0e76 0x416a85790eaa))) (q (q (w 0x2a0421685630da2 0x1b240008017080a 0x1d63628075003e 0x1fc203fca55002d) (w 0x6e21684310036 0x89416d8a0513e6 0x13f408185cf13c2 0x15b423d807f0e32)) (q (w 0x1fe00080a9002e 0x5cc0cf814904b1 0x9fc14281991112 0x23945ce87ab0822) (w 0x13f400082d50ada 0xca41228371071a 0x400b840b0152 0x1b14368807f0d96)))))))) (q (q (q (q (q (q (q (w 0x1d6345801f00ea 0x1a244f980ab0035 0x40c0c88ad9140a 0x42b6847b0b9e) (w 0x1d6039807480ff 0x12a01cc0010071 0x19743328601155a 0x11d449f82d30a5e)) (q (w 0x89419b88d108f2 0x2b3c040c4fd02f6 0x4b2045c01708da 0x1104025858105c2) (w 0x151c297865d0c02 0x11d449f890d1326 0x89419b88d108f2 0x12e00084fd02f6))) (q (q (w 0x1c74025855d0e2d 0x5c23680070116 0x12e03a802d0002 0x86462384ad0da9) (w 0xdc456783bd0816 0x914054840b0652 0x80438b408b8002 0x22c38e848f0aba)) (q (w 0x102c1948371000e 0x427e82450152 0x1d4236804b0d96 0x15743a4404b805a) (w 0x1a2c02586d080eb 0x11943d782c68097 0xb545d481270822 0x12c00b86c50ada)))) (q (q (q (w 0x23604e82568117 0x6cc0c9818b00a9 0x974181808b0a1e 0x2f4402ac0010a3e) (w 0x1b2c26a80170ada 0x1c5c04288808117 0x158c02a883512ea 0x15b4025851f01aa)) (q (w 0x13b4000808b002e 0x2cb440f40558116 0x6fc3888511010a 0x1543968731106a) (w 0x5c025851f0116 0x4445d440558002 0xb540938411131a 0x15423640858ada))) (q (q (w 0x2f415b82dc80ab 0x24600b86cb0117 0x1d8c06989930865 0x1c5c19b8b0f029a) (w 0x2b8c38e855d01ee 0x25604889fd017a 0x143c213803f1631 0x25e000851f0606)) (q (w 0x2560258055012a 0x157425781970e75 0x12c04880950e82 0x19a4364405580aa) (w 0x2f9456840918002 0xcc426783750a22 0x24435884030802 0x10442398b9b0166))))) (q (q (q (q (w 0x147c2b682d51386 0x41818017092a 0x96405586a48123 0x147c04887ab04fe) (w 0x400b846d05aa 0x30ec0f288888123 0x6fc0af85110396 0x19a40558b890e62)) (q (w 0x256000851f002e 0x13c404a80e70d61 0x2504208839b0122 0x11b42b682d51386) (w 0xb542364091802e 0x5c048829714c2 0x24602580550d8a 0x97404880670d91))) (q (q (w 0xce4195406780aa 0x21e42088269047e 0x37416a894114ee 0x65a048c0bd0ada) (w 0x244567809589e2 0x1ab2048c495002e 0x9640558767020e 0x144440f8bb904fe)) (q (w 0x5c06e8717037e 0x1c5a04ec0010a3e 0x1c742ae80f70bd2 0x19c04b8091013a) (w 0x15636880550096 0x160a033c0010119 0x152c11f8585091a 0x83417c82fb04c6)))) (q (q (q (w 0x5ec2298b75039a 0x19a435b408d80ae 0x234398873b0123 0x2360008119024e) (w 0xbec44481731075 0x25045898411050a 0x11b42b682d508de 0x23426a84fd00ae)) (q (w 0x1544418017096a 0x2f443d408d8096 0x13fc1148ace812f 0x12c046834b0856) (w 0x73449b408d80aa 0x5ec2298b7503c2 0x1b3c04ec05709fa 0xc9a04fc883024a))) (q (q (w 0x541bc8b29171e 0x2dd404e807917c2 0x15c27e817b08a6 0x1cc200ac0010ada) (w 0x27c36580150122 0x12d41eb80171106 0x1cea03cc46d0002 0x612048c7310f9e)) (q (w 0x24404e86c90f9e 0x45403c811b022e 0x220a03cc57f1106 0x1e40254015802a) (w 0x15203cc08d00aa 0x1b440258079161a 0x1fc427889908097 0x64408684310bd6)))))) (q (q (q (q (q (w 0x2b6450284a116a2 0x2b0202ac56d08f6 0x162c25c877911ce 0x1e600085790d22) (w 0x1b0a046c04b0181 0x281400d404b8096 0x64423d80b50fc2 0x2a427e856d15b2)) (q (w 0x1a400081a704fe 0x7c365868b002e 0x221a00dc08d0096 0x9fc4f28561085a) (w 0x6c3458001034e 0xda00dc0170096 0x63c0d9816503b6 0x2b4033800f0606))) (q (q (w 0x7e000851f070e 0xde3f0848d1771 0x445781151105 0x7c041808d8d8a) (w 0x6e368801b0096 0x15aa00fc47b10cd 0x6a025c01b05d6 0xafa048c6c90ab2)) (q (w 0xfec344867100ba 0x3c16a847b14fa 0x96c13f816900ce 0x1b2c01682eb0a3e) (w 0x1484000801b0812 0x12c01680910d22 0xfb443c405d8036 0x1be05e82d500de)))) (q (q (q (w 0xafc156822302b9 0x213c4a5409f8002 0x1af40e28193046a 0x15e42aa8741013e) (w 0x102412d8557002e 0x19c00782f30096 0x6c17581690a3e 0x155c03780a38002)) (q (w 0x102402e827f0122 0xbac025851f04b6 0x1aaa02ec0010036 0x28c23d89d9013e) (w 0x1024007805d0e06 0x12c033825b02d2 0x24400b851f05d6 0x1a2a007c0010036))) (q (q (w 0x10aa00bc00108ba 0x6c00780170aae 0x2f45da40178122 0x2b6c19b87608097) (w 0x155c007869d09ea 0x24400d8017081a 0x1b3c048800f0696 0x3e361801b0aae)) (q (w 0x2ab417f863b17d5 0x1ef4294861f06d2 0x49c56c8bd11462 0xe434940178ada) (w 0x11ec112402d805a 0x1742aa831080bb 0x3c1c18091005a 0xd0438b402d8036))))) (q (q (q (q (w 0x3c2ab80390aaa 0x6c048802d017a 0xb400d85570856 0x1024507400f8122) (w 0x1b0c007801b0d96 0x207a007c01b0ab6 0xa5c299401b89a6 0x1342016c72b0d7a)) (q (w 0x4181851f001e 0xb5400487548073 0x17627989de8013 0x19e395802f0e49) (w 0x12441828bd10b89 0x11b44a4856d1072 0x3c3698067087a 0x226414a85ca80df))) (q (q (w 0x1bc230846f103e 0x3c3698067087a 0x48400189a880df 0x27e15c86d08123) (w 0x3c15c856300dd 0x28e017846c80df 0x28c23080910d6d 0x428d8bf909b6)) (q (w 0x28e00087b68123 0x17f4022804f06ed 0x6840ad80a3005e 0xae4033817b00ba) (w 0x5242b186cf09fa 0x1b0c007806f0122 0x1a2c36480390da2 0x1c3c110801a808b)))) (q (q (q (w 0x1a8a027c495001e 0x1760008033000e 0x19e00080070d89 0x1be44c81d9062d) (w 0x125425a870f0442 0x24600786d30ada 0x1c34a823100dd 0x12d4369856d0122)) (q (w 0x1a4a037c001001e 0x17403780670aee 0x114000800f0572 0x1a7c003871880bb) (w 0x4022805d00df 0x11ec52a8acc808b 0x1436983e5005a 0xae428f83030142))) (q (q (w 0xb60008045001e 0xb545ce8afb12cd 0x1fd427e896709fe 0x141202eca550da6) (w 0xfc4007805d09fa 0x17445d872a80bb 0x11400782b9005a 0x1a8c52a814a805b)) (q (w 0x3c15c802d0d22 0x13a016c6d1008a 0x14042748b270a3e 0x1e3c15c871d07e2) (w 0x400780070e1e 0x207c3e08716809f 0x140402784f307b2 0x1e3c1e482b90e3a))))))) (q (q (q (q (q (q (w 0x2c9c24a870f0422 0x400783f1000e 0xae457086a2809f 0x114027800f0d2a) (w 0x1bc000802d0b16 0x1b1a016c001005a 0xfc06f4045801e 0xa945888171036a)) (q (w 0x244c0e78267010a 0xb543f182ff0416 0x13e0008045024e 0x28cc1c8895313d9) (w 0xaec48f89d710e2 0x11402780050ea2 0x49c00782b9096a 0x3c00283c2809f))) (q (q (w 0x129423e866080bb 0x12e402e806f8942 0x49c007804f0dfe 0x2e34395404f805a) (w 0x91c15d405d8572 0xae402e859105ce 0x1bfc62a870c80bb 0x2d7a02ec2b900ba)) (q (w 0x9c437a817b12ea 0x1f8c17f899d02b6 0x11b4331812705aa 0x49c4bf89510b56) (w 0xb4007805d009e 0x17fc023404f8d86 0xd544e789cd0b66 0x73c21e843b054a)))) (q (q (q (w 0x244c05c806f0002 0x36417f890104ce 0x11e09382d50fc6 0x1e9a02ecb130fe1) (w 0x10b421f886b03ba 0x1be000804f008a 0x26344cb837b07bd 0x76440f82a10f8e)) (q (w 0x99c369856d06da 0x1bc0168045096a 0x13c362402d8002 0x4016851b0982) (w 0xb40078130805b 0x24144f1402d8d86 0x8e0118258809f 0xc0c28f800f167e))) (q (q (w 0xb4368406f8002 0x2465ae8076805b 0x156436480e50089 0x1dcc38640a1805a) (w 0x155402280a10e0e 0xb42ab85590d92 0x28642c89a2805b 0x8e000800f0045)) (q (w 0x29e36985630af5 0xaca056c00104a9 0x405540b18002 0x2fe00082ae8157) (w 0xb0a060c0011689 0x424440c58002 0x32e00088ae8193 0x1fea067c00110b9))))) (q (q (q (q (w 0x42f740d18002 0x35e000841481a7 0x277206ec0010549 0x447540e38002) (w 0x39e0008aa881cb 0x29e2074c0011501 0x454740eb8002 0x3ce0008ac881df)) (q (w 0x2caa07ac00112b5 0x40f740f78002 0x3fe0008c3e81fb 0x19a2080c00109a1) (w 0x40d341078002 0x44600082a08213 0x82089c00113e5 0x408140218002))) (q (q (w 0x45e00089b48207 0x29a208dc001121d 0x4122411f8002 0x496000879a8247) (w 0x2cfa054c0010151 0x4136412b8002 0x4be000851e825b 0x7e2003c001000d)) (q (w 0x400e41338002 0x4e600089e4803b 0x29209ec00108b9 0x429640a58002) (w 0x51600083e68283 0x162a0a5c0010b31 0xbc39e40018002 0x101c00986d0829b)))) (q (q (q (w 0x1e3c3648559029a 0x1b14030802d008a 0xbc34f414d800e 0x24c41df85590d26) (w 0xb4007814d0d32 0x184022878f0da6 0x1143c7846c805f 0xb4365402f805e)) (q (w 0x101c009835680c3 0x5362ac86d100ce 0x149c3f284110635 0x15b416a88390a52) (w 0xae41a78a5712c2 0x1b420a7c17b0ad2 0x103c3684155941e 0x1c0a7815582aa))) (q (q (w 0xe4030814d001e 0x12fa017c045005e 0xe542088551047e 0x2eac16a87e50922) (w 0x536279856d02f6 0xc3c3fb820b0345 0x53e09d812b108e 0x2e72017c02f0d15)) (q (w 0x29c367415789ea 0x1b242ac85630e92 0xa540d640a78f1e 0x1eac3aa88e5050a) (w 0x68c537826882b3 0x8340b98135024a 0x13f43d5815911d2 0x101c2b182d50af2)))))) (q (q (q (q (q (w 0xbc03080a70072 0x1141a7846d008a 0xd3c36480070d8a 0x55403040a7808a) (w 0x158c34b40a7814e 0x1a742ab869f069e 0xbe0178045014e 0x29e51a860d07b5)) (q (w 0xde16c8111006d 0x98c2a8823f11f5 0x10d416a8ad08223 0x143944155888e) (w 0x3ac369415b801e 0x15cc20d85a082bb 0x5760ae806082bf 0x13bc0ae804d0d75))) (q (q (w 0x136002802f07e2 0x3c36381b70035 0x1340aec2d5005a 0xd5c1f8812f0606) (w 0x154405386c6809b 0x20e42938b950fca 0xb541f8802d001e 0x412053c06d02f6)) (q (w 0x29c27780eb1412 0x53436740a787e2 0x3c25a86c70ac6 0xbc030804d014e) (w 0xc041098824809b 0xbec41d40a785aa 0x163a075c56d0b0a 0x524080404d809a)))) (q (q (q (w 0x40602b800f0342 0x222a026c04d06ad 0x12440884149801e 0xe6c2b6841102f6) (w 0x53616a88e51386 0x576097830302b9 0x56427f81730201 0x5740a684fd14ce)) (q (w 0x52436986c7069e 0x3c15c8a5705aa 0x1f2a080c04d005e 0x1b242c8815b0696) (w 0x1c7a0a4c00f0da6 0x3ac053414d8696 0x5ec01684f502aa 0x12c007802f029a))) (q (q (w 0x155c36782d5005e 0x4040a480390da2 0x1d2025c02f009a 0x1d6399874f0696) (w 0x1d42ab842b0d91 0x134080804b0072 0x1bc362404b805e 0x4bc00d800f061a)) (q (w 0x1436980450606 0x9fc5bb401b8096 0xcc0378023020a 0x12c02286d30036) (w 0x14181812f07e2 0x1b4c07086c4800b 0x8e02580610037 0x44200ac4b50029))))) (q (q (q (q (w 0x2dd40f081cd006e 0x15c2298adf1626 0x540bd84f3013a 0xbc002804b096a) (w 0x158c38b40158046 0x268c2238a348067 0x734088403782f2 0xdc0d181a11226)) (q (w 0xde02b8b130eaa 0x1adc0a7826101b5 0xb3402b84fd01aa 0x13422580a0809b) (w 0x13f402b8b13006e 0x5402280330ac6 0x12c1f880050046 0x11b4016802f00c2))) (q (q (w 0x162ac86d107e2 0x1b22007c00f14a5 0xbc00280390696 0x16002800f06d6) (w 0x111c21a86dd0561 0x1600286c2801f 0x14c1a28b130b91 0x17440448a76802b)) (q (w 0xda411f828504ee 0x42c39340238b92 0xbe2b38004805b 0x1b22019c55f0e9d) (w 0x264022402f805e 0x16002855b005e 0x51c29b83c10455 0x3c406880bf0b12)))) (q (q (q (w 0x2a44df88e1014a 0xbe00280e91222 0x4b407883c1028d 0x26fc53d80ad11c2) (w 0x2a40748911005e 0x24368402f800a 0xde36786c50d86 0x2384052810f01e1)) (q (w 0x3a420280a9137e 0x29343524039800a 0xda022c0e9085a 0xde20280390ac6) (w 0x1b4c01b80450d89 0x1e642b1802e806f 0x1b243458405006e 0x214361402f8d8e))) (q (q (w 0x13740a985ba806f 0x2c4463186f507aa 0x310c258829301ba 0x1f1c48989010d9e) (w 0x2e45d482ff039e 0x49c36682d501b2 0x135441a4039800a 0xdc36886c30072)) (q (w 0x1b2c01786c501c6 0x29f455c8300805f 0xe16a81210006 0x17c42da89bd0459) (w 0x244c0e7828301b2 0xde16a87e305fe 0xbe3648567005d 0xe00180a30d49))))))))) (q (q (q (q (q (q (q (w 0x1a2c0018bcb0da5 0xbc36180050d9a 0x152458f875a8007 0xb54224815f16ae) (w 0x2f541918ad08073 0xe00186ca808b 0x11e07180470d85 0x2bc48985c701bd)) (q (w 0x12e16a89010fc6 0xbc00180470d95 0x126402740038d8a 0x1b32017c47d0876) (w 0x159c0014047800a 0x45c35240038d92 0x1341b786c2809b 0xc03986c70ace))) (q (q (w 0x38c039404d8d96 0x14e0398002809f 0xbc09b86f91315 0xf7c3698675085a) (w 0x4ac18e8bcb12f6 0x1c29186cd1126 0xc0268053000a 0x1b2a017c6cb01da)) (q (w 0x1b240178003009e 0xe36485590da2 0x1c541648a550da5 0xa017c0050e8a) (w 0xb5404d404d842a 0xc23d83f1164e 0xa026c6d3009a 0x2a84089404f94aa)))) (q (q (q (w 0x278410e82d9138e 0x1c6416087550206 0x12c426a800308f6 0xbc026804f000a) (w 0x344084402f8006 0x2804341404d831a 0x1d24090804d04a2 0x3d401e86b90e32)) (q (w 0x136001802f08f6 0x2c9c39282d502a1 0x1a7a027c00307e2 0xbc027803d009a) (w 0xbe001878f0da6 0xa026c18d01c9 0x31a013c02f004e 0xbe3c783f1171a))) (q (q (w 0xba027cb8d0e31 0xc013804f0116 0xfc405a800c804f 0xbc2b283ca805f) (w 0xc36883f1001a 0x2874382402f804e 0x2814005404f800a 0x12c43aa82d1138e)) (q (w 0x2e2b6847b09d6 0x4a402a404f809e 0x1c1c02680650cee 0x13400e8054809b) (w 0x1aac2b286b6809b 0x13623d89d9009a 0x159423d82030e49 0x1a2c02686c3003a))))) (q (q (q (q (w 0x2874478404d809e 0x9aa026c04d0dfa 0x13e23d8189116a 0x9ec13580e70679) (w 0x13c0e580e501fa 0x51408480cf0faa 0x754393404f8152 0x1c2400e869f009e)) (q (w 0xc017804d0e32 0x49c02a404d804e 0x13401386c50006 0x105c1f44027805e) (w 0xfc40558623085a 0x275c393404f8006 0x49c4ec86b9009e 0x35401780270e32))) (q (q (w 0x9e001847b009a 0xeb416a8ba30d39 0x155c23d805f0d8a 0x1b12017c0270006) (w 0xc05e847b0fe6 0xb14387402f805e 0x15a423d802f0f96 0xc1f880271456)) (q (w 0x17c1d68b42809b 0x334385404f8d8e 0x150c29284c680a7 0x1bb41d78677046a) (w 0x2a1c38286ab0946 0x14c07a885f0ab6 0x14001847b00be 0xfc4515804d009e)))) (q (q (q (w 0x1bfa027c003004e 0x28ac026804f0ab6 0x136013800307e2 0xc52a80910e1d) (w 0x29543ab870e809f 0x13c001847b017a 0xbe0268027005e 0x33c1118a3915b1)) (q (w 0x2ac02f857901ca 0x156c566404f800a 0x1bf2027c47b009e 0xc027805f8ab6) (w 0x13e017804d004e 0x11ec361801d0941 0xe0a030c6c7087a 0x11ec3638061143e))) (q (q (w 0x49c0ea86c680cb 0x13c362800300ca 0x9e013804d005e 0xbe00182150da5) (w 0x17c2026c1270bc5 0x49c5cc828314be 0xbc363404f809a 0x692032c0030f1e)) (q (w 0x15b450281910c6e 0x307c015406f88f6 0xbdc3828bb90016 0x25ac502806f003a) (w 0x11ec52a81910eaa 0x1b44002856d0006 0x5b401280f68017 0x44c21680ef019e)))))) (q (q (q (q (q (w 0x1d5408189e103ea 0x11ec00586930152 0x140328003004e 0x9603780028017) (w 0x9c00586c5024e 0x13e4282400b80ca 0x2954012801d0e0a 0x1b44002800307e2)) (q (w 0x1c6427c8500804b 0x2c01280050e2a 0x9c00183f100ca 0xc41a9869c8017) (w 0x2c2ab80270006 0x49c04b8002804b 0x21d45f5804e8057 0x320454c804d068e))) (q (q (w 0x3d42ad81270d56 0xc012802b00a6 0xae362800b004e 0x156c52a80170e0d) (w 0x155c0138003004a 0x17a00bc02b0016 0x1c542ab8717169a 0x9c0018017000a)) (q (w 0xfc40dc400b8016 0x5c52a8060802f 0x2e36280030016 0x31a403f86df0ea9) (w 0x1c179847b0d3e 0xbc001808b000a 0x13dc03f40178016 0x1a7c0a58001143a)))) (q (q (q (w 0x6002800705e6 0xa012c01f0d71 0x45c368891b00aa 0xc00580170002) (w 0x15c02e4027805e 0x13f408d86ab143a 0x44c2168431082e 0x6443aa8867140a)) (q (w 0xbcc23d83f115b2 0x4013856d000e 0xc005802f002e 0x9c08b8024804f) (w 0x2c01780170002 0x12439340018006 0x5e00080030f1e 0x960028c410e45))) (q (q (w 0x945e585650e49 0x141f8853f143a 0x5c039808b0da2 0x600580030002) (w 0x1b4c07f83e301ad 0x1cc2ab842b0852 0x104c0e38428802f 0x1cc00383f1002e)) (q (w 0x5e00580010006 0x45c3b1801f0d6d 0x1cc05e855708f6 0x1f2c1a58428803f) (w 0x2b8400b801f0826 0x1cc2b4800707e2 0x2a44001800b0002 0x21ea000c6cb0002))))) (q (q (q (q (w 0x46401b4003816e 0x28bc19f87ce800f 0x41c352400b8d92 0x424a86e30d92) (w 0x3e434b401785aa 0x158c358401f820e 0xa5c3d540258d6e 0x1b4c00b801f004a)) (q (w 0x2e00082d50016 0x1b4c364811f0a2d 0x1c042018078802f 0x2b0200fc701020e) (w 0x159c34b8139040a 0xf5c0058017003e 0x101c049400b8002 0x1a9401c8826802f))) (q (q (w 0x400b84950d8e 0x1b4c34580470016 0x5e36480ed0d92 0x5045aa80f300c5) (w 0x7e2038125026a 0x7c363877f0d49 0x4023875508e6 0x5c00580ed05aa)) (q (w 0xa43ce400b8d92 0x68c0cf87e50022 0x5640d7820d02e6 0x13e400b82d50012) (w 0x420380ed008e 0x2634586c90016 0xc92005c1251505 0x1c2004c0670012)))) (q (q (q (w 0x2434540118162 0x12c04784de8013 0x1c36986a5018a 0x1b2003c0010012) (w 0x4e00084030026 0x2004497815f1361 0x15c48b831d04de 0x13e400986c715f2)) (q (w 0x240008495000e 0x28d2003c2d5008e 0xe6c00084950646 0xb5402388e50eaa) (w 0x100412f88be8027 0x2e6c21080b30aa6 0x1b8c248807d0046 0xe6c23984950962))) (q (q (w 0x15b420888e50eaa 0x1b1c201804705aa 0x5e00080090026 0x5c3d5856311d1) (w 0x400986c7020e 0x1c27b857905aa 0x3343614007808e 0x10e400a4013800e)) (q (w 0x6f44bb82c7089a 0x239c08c88910fc2 0x437f81070d4a 0x11c2b68c1f0af2) (w 0x5bc60d40158ace 0x125441b804517aa 0xc8c2b68c1f0002 0x5bc2e44017800a))))))) (q (q (q (q (q (q (w 0x11418e8bd505ae 0x15b460f8001092a 0x5c00e89770646 0x4c0238015002f) (w 0x1ed200ac009000e 0x4643f081bd12ee 0x41c58986a511ce 0x15e400086ff00ae)) (q (w 0x11c2b68c1f0106 0x11c00a80170012 0x144498013000e 0x4e000801b000f) (w 0x1b1436384230f9d 0xb6425440158002 0x1f4000849515a2 0x5e25889c70ada))) (q (q (w 0x5600480070029 0x5c007877f0225 0xc745ea82db02de 0x11c0008495008a) (w 0x13dc0038013002a 0xbc406f400f808e 0x1c2c01081150286 0x4c1a680348027)) (q (w 0x23c2009c6c50a1e 0x3ec0998511098a 0x10dc4974017892a 0x5c00dc051104e) (w 0x15c48b826f1002 0x125438d86fd101e 0x1400080470026 0xdfc30984aa802f)))) (q (q (q (w 0x3043d9813b08d2 0x1aea00fc70b0d56 0x6c00f834d00f6 0x245c13783af1002) (w 0x4c00b831d00ae 0x3c0038001092a 0x4e0048015008e 0x22a2003c0070d89)) (q (w 0x143c09d812b044e 0x4c000877f0d4a 0x5e00a8007008e 0x18bc35584dd029d) (w 0x1b7406582cd13c2 0x180432e839d008a 0x245c0b7882f0036 0x1c00b831d17aa))) (q (q (w 0x54009856d128e 0x2406a8001092a 0x11c27b800f008e 0x1b242ac86d10d92) (w 0x42437886d2800f 0x1b1c000803d0272 0x263458007069e 0x1b42007c0670d15)) (q (w 0x13745cb40138012 0x14ac16a8a13035e 0x2db402386c3002b 0x1c3628049000e) (w 0xf2c18c8228802f 0x2b941348b9709ba 0xfc400680bd05aa 0x1c05e8014801b))))) (q (q (q (q (w 0x3340064015808e 0x34c2a9400d800e 0x2ce42f883cf0076 0x1f4248828b0b92) (w 0x15944bb86cf0962 0x541798017003a 0x11c003856d183e 0x30c369400d801a)) (q (w 0x26e200ac3f1092a 0x11c10e85c9153e 0x1f414589c70d86 0x11c644856d0962) (w 0x324185401b800e 0xfc166818d003f 0x1b3c58c831916fe 0x2db400d86c30a1e))) (q (q (w 0x7a00dc017000e 0x239436782cd0a62 0x13a4275882d0a4a 0x5c28780110036) (w 0x142bc80470b2a 0x4540a985b08023 0x32c05d833717ae 0x12c412e80070d8a)) (q (w 0x15b403e828b008e 0x6e6258007008e 0x4400d84eb1895 0x3400a800d008e) (w 0x1b4400980070002 0x460248006801b 0x17c400189510b65 0xfdc4bb80070082)))) (q (q (q (w 0x11c2b68c1f003a 0x4400482f3002e 0x260078003801a 0x234008c9c5000d) (w 0x1b4400680030012 0x1a4456d8abe8007 0x155c003869d0d2a 0x156c2148409010e)) (q (w 0x16a004c0030002 0x10a4204855716da 0x1c00180090ab6 0x2d3434840098002) (w 0x11c204813d0d3a 0x40018557000e 0x55c367400d8012 0x240018557000e))) (q (q (w 0x112c00586aa8027 0x103c55f8b090166 0x4c34886c70e0e 0x400681a90da6) (w 0x155c00383f1008e 0x1dc00140018006 0x4400440018002 0x156c00140018002)) (q (w 0xe23680018002 0x4c4003c6d3042a 0x401940098002 0x1c0168a2b0012) (w 0x436a40078002 0x172455682168013 0x2ff2005c431021a 0xedc00584a11466)))))) (q (q (q (q (w 0x12c4167878513d6 0x2d92005c12909d6 0x1641d8896d085e 0x13ac25889e70016) (w 0x3e4345400b8002 0xb4003800b0d96 0x11c275800300d6 0xe6c3b1400d8002)) (q (w 0x2b144ab82610466 0x19d408e885b059e 0x236c35286d5027e 0x13ac19b84b1162a) (w 0x2c365868b0002 0x1ac0168007001a 0x402384eb0006 0x402140078d86))) (q (q (w 0x1c3618001012a 0x1a2003c6d10006 0x11b2003c0070002 0x1c467400b80d6) (w 0x155400440078012 0x1b3a003c007001b 0x3c361855d0bd2 0x157c364804709ee)) (q (w 0x15843688009000e 0x233a003c00d0012 0x6401e86d30102 0x1b0c00080070d96) (w 0x158400481d70012 0x38c00340118012 0x4400740138d96 0x564e280068023)))) (q (q (q (w 0x4636380130021 0x4e00085550059 0x4d4352894f188d 0x102c57b84ad000e) (w 0xf4369868b0246 0x2400981d70032 0xa007c00f0022 0x1b32008c00f002a)) (q (w 0x97406686cf0596 0xc2ae80050002 0x75c0088009001e 0x261eb80038012) (w 0x43a384f90015 0x1d3c00280070006 0x34004809f0002 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h28 h36 h44 h58 h59 h64 h79 h92 h120 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753257 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1168 85),(R Z2218 u105 105),Z3557⟩,⟨Z403,Z1501,Z2399,Z3911⟩,⟨Z671,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2677,Z4055⟩,⟨Z956,(R u101 Z1934 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z956⟩⟩,⟨⟨(R u65 Z69 65),Z1214,(R u37 Z2287 37),Z3663⟩,⟨Z497,Z1521,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3938⟩,⟨Z793,(R u36 Z1728 36),(R u120 Z2794 120),Z4115⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z1983 u167 167),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨Z149,(R u57 Z1251 57),Z2343,Z3752⟩,⟨Z532,Z1544,(R (R Z2563 u58 58) u178 178),(R (R Z3964 u15 15) u79 79)⟩,⟨Z822,(R Z1791 u33 33),(R (R u120 Z2909 120) u128 128),Z4140⟩,⟨(R u21 Z1050 21),(R u120 Z2047 120),Z3372,(R u21 Z1050 21)⟩⟩,⟨⟨Z178,Z1358,Z2367,Z3823⟩,⟨Z598,(R Z1577 u15 15),(R (R Z2616 u59 59) u179 179),Z4026⟩,⟨Z923,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u123 (R u121 Z3038 121) 123),Z923⟩,⟨(R u85 Z1110 85),Z2154,Z3495,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1180,Z2261,Z3604⟩,⟨(R u1 Z417 1),Z1507,Z2411,Z3918⟩,⟨(R (R Z692 u10 10) u142 142),(R Z1653 u92 92),(R u120 Z2686 120),Z4062⟩,⟨Z967,(R u101 Z1939 101),Z3204,Z967⟩⟩,⟨⟨(R u1 Z90 1),Z1219,(R u101 Z2311 101),Z3670⟩,⟨Z501,Z1529,(R Z2484 u128 128),Z3944⟩,⟨Z797,Z1755,Z2824,Z4122⟩,⟨Z1019,(R u101 Z1998 101),Z3317,Z1019⟩⟩,⟨⟨(R u36 Z154 36),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2347,Z3765⟩,⟨Z541,Z1550,Z2580,(R (R Z3971 u15 15) u79 79)⟩,⟨Z883,(R (R Z1814 u97 97) u100 100),(R u57 Z2924 57),Z4151⟩,⟨(R u85 Z1066 85),(R u57 Z2067 57),Z3428,(R u85 Z1066 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2371,Z3866⟩,⟨Z613,Z1583,Z2647,Z4033⟩,⟨Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3052,Z929⟩,⟨(R u21 Z1131 21),(R (R Z2166 u105 105) u122 122),Z3505,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1190,(R Z2270 u100 100),Z3612⟩,⟨(R u65 Z434 65),Z1513,(R Z2430 u79 79),Z3924⟩,⟨Z714,(R (R Z1657 u92 92) u128 128),Z2753,Z4069⟩,⟨Z971,(R u37 Z1960 37),(R (R Z3209 u122 122) u125 125),Z971⟩⟩,⟨⟨(R u1 Z103 1),Z1225,Z2332,Z3703⟩,⟨Z507,Z1536,(R u57 Z2490 57),Z3951⟩,⟨Z814,Z1765,(R u120 Z2839 120),Z4126⟩,⟨(R Z1036 u92 92),(R u36 Z2016 36),Z3321,(R Z1036 u92 92)⟩⟩,⟨⟨Z158,Z1331,Z2353,Z3810⟩,⟨Z548,Z1557,(R (R Z2591 u113 113) u122 122),(R (R Z3978 u15 15) u79 79)⟩,⟨Z898,(R u36 Z1822 36),(R u57 Z2928 57),Z4167⟩,⟨(R u21 Z1080 21),(R u57 Z2080 57),Z3449,(R u21 Z1080 21)⟩⟩,⟨⟨Z333,(R u21 Z1456 21),Z2379,Z3895⟩,⟨(R Z617 u92 92),(R Z1605 u79 79),(R u36 Z2655 36),Z4041⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3112 57),Z936⟩,⟨(R u21 Z1142 21),Z2170,Z3521,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1199,Z2276,Z3641⟩,⟨Z488,Z1517,Z2439,Z3931⟩,⟨Z789,(R u36 Z1724 36),(R (R Z2777 u53 53) u56 56),Z4076⟩,⟨Z992,(R u37 Z1971 37),Z3227,Z992⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1239 57),Z2339,Z3745⟩,⟨Z520,Z1540,Z2548,Z3958⟩,⟨Z818,(R u36 Z1774 36),(R u120 Z2897 120),Z4133⟩,⟨(R Z1040 u92 92),(R u36 Z2029 36),Z3326,(R Z1040 u92 92)⟩⟩,⟨⟨Z162,(R (R Z1339 u89 89) u122 122),Z2359,Z3817⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1566,Z2607,Z4018⟩,⟨(R Z906 u17 17),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u123 (R u121 Z3028 121) 123),(R Z906 u17 17)⟩,⟨(R u21 Z1085 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3475,(R u21 Z1085 21)⟩⟩,⟨⟨Z373,(R u85 Z1475 85),Z2387,Z3903⟩,⟨Z650,Z1614,Z2662,Z4048⟩,⟨Z944,(R u37 Z1910 37),Z3158,Z944⟩,⟨(R u85 Z1156 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3545,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1169 85),Z2250,Z3560⟩,⟨Z404,Z1503,(R Z2404 u15 15),Z3915⟩,⟨Z674,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2678 120),Z4056⟩,⟨(R Z957 u17 17),(R u101 Z1936 101),(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z957 u17 17)⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1215 120),(R u37 Z2290 37),Z3665⟩,⟨Z498,Z1524,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3939⟩,⟨Z794,Z1729,(R Z2804 u117 117),Z4116⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1985 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z150 36),(R Z1256 u17 17),Z2344,Z3754⟩,⟨(R Z533 u15 15),Z1545,(R (R Z2565 u58 58) u178 178),(R (R Z3965 u15 15) u79 79)⟩,⟨Z823,Z1809,(R (R u120 Z2910 120) u128 128),Z4141⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2051 120),Z3424,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z181,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2368,Z3824⟩,⟨Z600,(R Z1578 u15 15),(R (R Z2618 u59 59) u179 179),Z4027⟩,⟨Z924,(R u37 Z1873 37),(R u123 (R u121 Z3039 121) 123),Z924⟩,⟨(R u85 Z1111 85),Z2156,Z3496,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1182,Z2262,Z3608⟩,⟨(R u1 Z420 1),Z1510,Z2413,(R (R Z3919 u15 15) u79 79)⟩,⟨Z700,(R (R Z1654 u92 92) u128 128),Z2688,Z4063⟩,⟨Z968,(R u101 Z1941 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z968⟩⟩,⟨⟨(R u1 Z91 1),(R u120 Z1221 120),(R (R Z2325 u105 105) u125 125),Z3690⟩,⟨Z504,Z1530,(R Z2485 u128 128),Z3945⟩,⟨(R Z798 u15 15),Z1758,Z2826,Z4123⟩,⟨Z1027,(R u101 Z2000 101),Z3318,Z1027⟩⟩,⟨⟨Z155,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2348,Z3769⟩,⟨Z542,Z1551,Z2583,(R (R Z3972 u15 15) u79 79)⟩,⟨Z894,(R (R Z1815 u97 97) u100 100),(R u57 Z2925 57),Z4152⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u57 Z2070 57),Z3430,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R Z272 u5 5),(R (R Z1388 u89 89) u92 92),Z2372,Z3868⟩,⟨(R Z614 u92 92),Z1584,Z2649,Z4034⟩,⟨(R Z930 u81 81),(R u101 Z1889 101),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z930 u81 81)⟩,⟨(R u21 Z1133 21),(R (R Z2167 u105 105) u122 122),Z3506,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1193,(R Z2271 u100 100),Z3613⟩,⟨(R u65 Z443 65),Z1514,(R Z2432 u79 79),Z3925⟩,⟨Z723,(R (R Z1658 u92 92) u128 128),Z2770,Z4070⟩,⟨(R Z988 u81 81),(R u37 Z1961 37),(R (R Z3210 u122 122) u128 128),(R Z988 u81 81)⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1226 120),Z2333,Z3706⟩,⟨Z512,Z1537,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3952⟩,⟨Z815,(R u36 Z1770 36),(R u120 Z2840 120),Z4130⟩,⟨(R Z1037 u92 92),(R u36 Z2022 36),Z3322,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2354,Z3811⟩,⟨(R Z560 u79 79),Z1558,(R Z2593 u122 122),(R (R Z3979 u15 15) u79 79)⟩,⟨Z899,(R u36 Z1824 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z899⟩,⟨(R u21 Z1081 21),(R u57 Z2083 57),Z3469,(R u21 Z1081 21)⟩⟩,⟨⟨Z345,(R u21 Z1458 21),Z2382,Z3896⟩,⟨(R (R Z640 u5 5) u15 15),Z1606,Z2656,Z4042⟩,⟨Z941,(R u37 Z1906 37),(R u57 Z3117 57),Z941⟩,⟨(R u21 Z1143 21),Z2183,Z3522,(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1205 u56 56),(R u37 Z2278 37),Z3645⟩,⟨Z489,Z1518,Z2444,Z3932⟩,⟨Z790,(R u36 Z1725 36),(R u120 Z2790 120),Z4077⟩,⟨Z995,(R u37 Z1972 37),Z3231,Z995⟩⟩,⟨⟨(R u65 Z118 65),(R u57 Z1242 57),Z2340,Z3746⟩,⟨Z521,Z1541,Z2551,Z3959⟩,⟨Z819,(R u36 Z1775 36),(R (R u120 Z2906 120) u128 128),Z4134⟩,⟨(R Z1041 u92 92),(R Z2035 u56 56),Z3327,(R Z1041 u92 92)⟩⟩,⟨⟨Z172,(R (R Z1340 u92 92) u122 122),Z2361,Z3818⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1571,Z2610,Z4019⟩,⟨(R Z908 u17 17),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u123 (R u121 Z3029 121) 123),(R Z908 u17 17)⟩,⟨(R u85 Z1104 85),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3488,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z376 u136 136),(R u85 Z1481 85),Z2388,Z3907⟩,⟨(R (R Z665 u69 69) u79 79),Z1620,(R u36 Z2663 36),Z4049⟩,⟨Z945,(R u37 Z1911 37),Z3166,Z945⟩,⟨(R u85 Z1157 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3546,(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1170 85),Z2253,Z3598⟩,⟨Z405,Z1504,(R Z2406 u15 15),Z3916⟩,⟨Z681,Z1635,(R u120 Z2680 120),Z4057⟩,⟨(R Z959 u17 17),(R u101 Z1937 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R Z959 u17 17)⟩⟩,⟨⟨(R u65 Z71 65),Z1216,(R Z2299 u173 173),Z3666⟩,⟨Z499,Z1525,(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3940 u15 15) u79 79)⟩,⟨Z795,Z1732,Z2806,Z4117⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1986 101),(R (R Z3237 u59 59) u191 191),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u36 Z151 36),Z1288,Z2345,Z3755⟩,⟨(R Z534 u15 15),Z1546,(R (R Z2567 u58 58) u178 178),(R (R Z3966 u15 15) u79 79)⟩,⟨(R Z824 u79 79),(R (R Z1812 u97 97) u100 100),(R (R u120 Z2911 120) u128 128),Z4145⟩,⟨(R u85 Z1060 85),(R u120 Z2057 120),Z3425,(R u85 Z1060 85)⟩⟩,⟨⟨Z184,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3825⟩,⟨Z606,(R Z1579 u15 15),(R (R Z2619 u59 59) u179 179),Z4031⟩,⟨Z925,(R u37 Z1875 37),(R u123 (R u121 Z3040 121) 123),Z925⟩,⟨Z1129,Z2158,Z3500,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1187,Z2265,Z3610⟩,⟨(R u1 Z421 1),Z1511,Z2414,Z3922⟩,⟨Z709,(R (R Z1655 u92 92) u128 128),(R u120 Z2691 120),Z4064⟩,⟨Z969,Z1958,(R (R (R Z3206 u122 122) u125 125) u128 128),Z969⟩⟩,⟨⟨(R u1 Z92 1),Z1222,Z2329,Z3694⟩,⟨Z505,Z1532,(R Z2486 u128 128),Z3946⟩,⟨(R Z799 u15 15),(R (R Z1760 u97 97) u100 100),(R (R Z2829 u53 53) u56 56),Z4124⟩,⟨Z1031,Z2009,Z3319,Z1031⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2349,Z3773⟩,⟨Z546,Z1553,(R (R Z2588 u113 113) u122 122),(R (R Z3973 u15 15) u79 79)⟩,⟨Z896,(R u36 Z1819 36),(R u57 Z2926 57),Z4153⟩,⟨(R u21 Z1077 21),(R u57 Z2074 57),Z3441,(R u21 Z1077 21)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),Z2374,Z3871⟩,⟨(R Z615 u92 92),Z1586,(R u36 Z2650 36),Z4035⟩,⟨(R Z932 u81 81),(R u101 Z1891 101),(R u57 Z3106 57),(R Z932 u81 81)⟩,⟨(R u21 Z1140 21),(R (R Z2168 u105 105) u122 122),Z3517,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1194,(R Z2273 u100 100),Z3635⟩,⟨(R (R Z455 u89 89) u105 105),Z1515,Z2435,Z3929⟩,⟨Z777,Z1712,Z2771,Z4071⟩,⟨Z989,(R u37 Z1969 37),Z3211,Z989⟩⟩,⟨⟨(R u65 Z115 65),(R u120 Z1227 120),Z2335,Z3742⟩,⟨Z515,Z1538,Z2541,Z3953⟩,⟨Z816,(R u36 Z1771 36),(R u120 Z2841 120),Z4131⟩,⟨Z1038,(R u36 Z2024 36),Z3323,Z1038⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2356,Z3813⟩,⟨Z565,Z1560,Z2594,(R (R Z3980 u15 15) u79 79)⟩,⟨Z901,(R u36 Z1825 36),(R u123 (R u121 Z3026 121) 123),Z901⟩,⟨(R u21 Z1082 21),(R Z2086 u33 33),Z3470,(R u21 Z1082 21)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u21 Z1461 21),Z2383,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R Z642 u5 5) u15 15),Z1608,(R u36 Z2657 36),Z4043⟩,⟨Z942,(R u37 Z1907 37),(R u57 Z3118 57),Z942⟩,⟨(R u21 Z1144 21),Z2185,Z3524,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1206 u56 56),(R u37 Z2281 37),Z3649⟩,⟨Z495,Z1519,Z2450,Z3933⟩,⟨Z791,(R u36 Z1726 36),(R u120 Z2792 120),Z4078⟩,⟨Z1001,(R u37 Z1973 37),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1001⟩⟩,⟨⟨Z139,(R u57 Z1245 57),Z2341,Z3747⟩,⟨Z522,Z1542,Z2560,Z3960⟩,⟨Z820,Z1782,(R (R u120 Z2907 120) u128 128),Z4138⟩,⟨(R u21 Z1044 21),(R u120 Z2045 120),Z3328,(R u21 Z1044 21)⟩⟩,⟨⟨Z173,Z1341,Z2365,Z3820⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1574 u15 15),Z2613,Z4024⟩,⟨Z920,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u123 (R u121 Z3036 121) 123),Z920⟩,⟨(R u85 Z1106 85),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3489,(R u85 Z1106 85)⟩⟩,⟨⟨Z400,(R (R Z1496 u89 89) u125 125),Z2390,Z3908⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u36 Z2667 36),Z4050⟩,⟨Z946,(R u37 Z1913 37),Z3168,Z946⟩,⟨(R u85 Z1166 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3547,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1171 85),Z2256,Z3602⟩,⟨Z406,Z1506,Z2409,Z3917⟩,⟨Z687,Z1646,(R u120 Z2684 120),Z4058⟩,⟨(R Z962 u17 17),(R u101 Z1938 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z962 u17 17)⟩⟩,⟨⟨Z88,(R u120 Z1217 120),(R u101 Z2304 101),Z3668⟩,⟨Z500,Z1527,(R Z2482 u128 128),Z3943⟩,⟨Z796,(R Z1737 u33 33),Z2823,Z4121⟩,⟨Z1016,(R u101 Z1987 101),(R (R Z3261 u125 125) u128 128),Z1016⟩⟩,⟨⟨Z152,Z1293,Z2346,Z3756⟩,⟨(R Z538 u15 15),Z1547,Z2579,(R (R Z3970 u15 15) u79 79)⟩,⟨(R Z827 u79 79),(R (R Z1813 u97 97) u100 100),(R u57 Z2923 57),Z4147⟩,⟨(R u85 Z1062 85),(R Z2059 u100 100),Z3427,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z189 u100 100),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2370,Z3854⟩,⟨(R Z612 u92 92),Z1580,(R Z2643 u113 113),Z4032⟩,⟨Z927,(R u37 Z1879 37),(R u123 (R u121 Z3041 121) 123),Z927⟩,⟨(R u21 Z1130 21),(R (R Z2164 u105 105) u122 122),Z3501,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1188,Z2268,Z3611⟩,⟨(R (R Z429 u10 10) u137 137),Z1512,Z2416,Z3923⟩,⟨Z713,(R Z1656 u128 128),(R Z2697 u100 100),Z4068⟩,⟨Z970,(R u37 Z1959 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z970⟩⟩,⟨⟨(R u1 Z102 1),(R u120 Z1223 120),Z2330,Z3701⟩,⟨Z506,Z1533,(R Z2487 u128 128),Z3950⟩,⟨(R Z801 u15 15),(R (R Z1761 u97 97) u100 100),(R (R Z2830 u53 53) u56 56),Z4125⟩,⟨Z1034,Z2011,Z3320,Z1034⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2351,Z3774⟩,⟨Z547,Z1554,(R (R Z2589 u113 113) u122 122),(R (R Z3974 u15 15) u79 79)⟩,⟨Z897,(R u36 Z1821 36),(R u57 Z2927 57),Z4166⟩,⟨(R u21 Z1078 21),(R u57 Z2076 57),Z3446,(R u21 Z1078 21)⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1452 21),Z2375,Z3872⟩,⟨(R Z616 u92 92),Z1588,Z2651,Z4039⟩,⟨(R Z934 u81 81),(R u101 Z1895 101),(R u57 Z3111 57),(R Z934 u81 81)⟩,⟨(R u21 Z1141 21),(R Z2169 u122 122),Z3519,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1196,(R Z2274 u100 100),Z3639⟩,⟨Z486,Z1516,Z2437,Z3930⟩,⟨Z788,(R u36 Z1723 36),(R (R Z2776 u53 53) u56 56),Z4072⟩,⟨Z990,(R u37 Z1970 37),Z3226,Z990⟩⟩,⟨⟨(R u65 Z116 65),(R u120 Z1228 120),Z2336,Z3743⟩,⟨Z516,Z1539,Z2547,Z3954⟩,⟨Z817,(R u36 Z1773 36),(R u120 Z2842 120),Z4132⟩,⟨(R Z1039 u92 92),Z2026,Z3325,(R Z1039 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2358,Z3816⟩,⟨Z570,Z1562,Z2606,Z4017⟩,⟨Z903,(R u36 Z1831 36),(R u123 (R u121 Z3027 121) 123),Z903⟩,⟨(R u21 Z1083 21),Z2117,Z3473,(R u21 Z1083 21)⟩⟩,⟨⟨Z353,(R Z1470 u157 157),Z2385,Z3902⟩,⟨(R (R Z644 u5 5) u15 15),Z1609,(R u36 Z2661 36),Z4047⟩,⟨Z943,(R u37 Z1908 37),(R Z3129 u53 53),Z943⟩,⟨(R Z1154 u151 151),Z2188,Z3525,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1213,(R u37 Z2284 37),Z3661⟩,⟨Z496,Z1520,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3937⟩,⟨Z792,(R u36 Z1727 36),(R u120 Z2793 120),Z4114⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1974 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨Z141,(R u57 Z1248 57),Z2342,Z3749⟩,⟨Z528,Z1543,(R (R Z2562 u58 58) u178 178),(R (R Z3963 u15 15) u79 79)⟩,⟨Z821,Z1785,(R u120 Z2908 120),Z4139⟩,⟨(R u21 Z1046 21),Z2046,Z3352,(R u21 Z1046 21)⟩⟩,⟨⟨Z175,Z1355,Z2366,Z3821⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),(R Z1576 u15 15),(R (R Z2615 u59 59) u179 179),Z4025⟩,⟨Z922,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u123 (R u121 Z3037 121) 123),Z922⟩,⟨(R u85 Z1107 85),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3491,(R u85 Z1107 85)⟩⟩,⟨⟨Z402,Z1500,Z2394,Z3910⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2674 120),Z4054⟩,⟨Z954,(R u101 Z1932 101),Z3178,Z954⟩,⟨(R u85 Z1167 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3550,(R u85 Z1167 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
