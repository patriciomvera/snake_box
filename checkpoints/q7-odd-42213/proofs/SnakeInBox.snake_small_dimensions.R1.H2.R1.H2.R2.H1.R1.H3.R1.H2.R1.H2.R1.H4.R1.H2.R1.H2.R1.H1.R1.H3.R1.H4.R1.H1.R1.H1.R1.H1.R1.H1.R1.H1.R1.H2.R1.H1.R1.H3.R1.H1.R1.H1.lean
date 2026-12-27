import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2713900 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 16644866148) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12953575611) (lf 139103322218709)) (node (node (lf 84122371432583) (lf 3244363) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 127008023060679) (lf 1908841)) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (lf 97318390276241) (lf 15906480325) (lf 16040960177)) (node (node (lf 1270064574820999186) (lf 15772057652) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 136901614297241) (lf 120960574963908) (lf 17114718399))) (node (node (node (lf 2483101701) (lf 3178801) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 12953559201) (lf 14967038159)) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 44535120453641) (lf 136904835915977)) (node (node (lf 83418980840616371454885892) (lf 100065759117336) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550856883) (lf 13893165199) (lf 679987)) (node (node (lf 10478020865789331144716) (lf 125357211287616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 4094124083) (lf 9076798002144061472918) (lf 3162371))) (node (node (node (lf 2617319431) (lf 3522871) (lf 2617319431) (lf 2617319431)) (lf 127004935774343) (lf 55531042086981) (lf 55531981545509)) (node (node (lf 9731956871) (lf 3375461) (lf 9731956871) (lf 9731956871)) (lf 3288719399) (lf 7969930299079227113608) (lf 1007723)) (node (node (lf 12282175639) (lf 16644276252) (lf 12282175639) (lf 12282175639)) (lf 103916265447589) (lf 114912724066449) (lf 16712130743)) (node (node (lf 855771900466610318) (lf 2064579) (lf 855771900466610318) (lf 855771900466610318)) (lf 33539064504349) (lf 136904298930329) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 3260741) (lf 13745036271623) (lf 13745036271623)) (lf 10920940892388331929636) (lf 8412634141899923931268) (lf 61029942616103)) (node (node (lf 7674638247921714299016) (lf 3244397) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1450033) (lf 1925327) (lf 130307497500845)) (node (node (lf 1261021641035644936) (lf 2064419) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105015642841255) (lf 14430134419) (lf 16980598971)) (node (node (lf 319523) (lf 16913170516) (lf 319523) (lf 319523)) (lf 103915996946589) (lf 16846151899) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 95119098552453) (lf 16644882534) (lf 95119098552453) (lf 95119098552453)) (lf 12819292335) (lf 121510330736797)) (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (lf 483375) (lf 118211393151111) (lf 57731139051561)) (node (node (lf 15944596496389) (lf 3441023) (lf 15944596496389) (lf 15944596496389)) (lf 12953460905) (lf 15906480269) (lf 16040730801)) (node (node (lf 12550643867) (lf 105565330604086) (lf 12550643867) (lf 12550643867)) (lf 101716973658265) (lf 188022327492630) (lf 17114833089))) (node (node (node (lf 4630683653) (lf 3277107) (lf 4630683653) (lf 4630683653)) (lf 56627600613383) (lf 680003) (lf 193520556802128)) (node (node (lf 9887797121271134814221) (lf 3277149) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7315365933) (lf 12101532530700077023300) (lf 15638241481)) (node (node (lf 30238247673863) (lf 117657945423896) (lf 30238247673863) (lf 30238247673863)) (lf 1482805) (lf 8781650092566125265038) (lf 2023635)) (node (node (lf 103914386186381) (lf 16913006656) (lf 103914386186381) (lf 103914386186381)) (lf 12819341499) (lf 119311441764505) (lf 3252619))) (node (node (node (lf 4764917767) (lf 3277117) (lf 4764917767) (lf 4764917767)) (lf 6715398561535624495238) (lf 97926681115943859833552900) (lf 13134550210374361710628)) (node (node (lf 113811198713999) (lf 3539301) (lf 113811198713999) (lf 113811198713999)) (lf 7449468967) (lf 8560262142083443753096) (lf 2056427)) (node (node (lf 118209782161559) (lf 12886237248) (lf 118209782161559) (lf 118209782161559)) (lf 103366241173668) (lf 14027399313) (lf 16577781975)) (node (node (lf 999903581216882830) (lf 123158724870216) (lf 999903581216882830) (lf 999903581216882830)) (lf 33538661785629) (lf 9150593986187843240088) (lf 3293455))) (node (node (node (lf 40134925950983) (lf 3211591) (lf 40134925950983) (lf 40134925950983)) (lf 101716168335525) (lf 56630151028807) (lf 13208364209916567371814)) (node (node (lf 1204243) (lf 3244399) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 1679437) (lf 69826438291503)) (node (node (lf 101715631349911) (lf 105564391079976) (lf 101715631349911) (lf 101715631349911)) (lf 9076626847213796245654) (lf 51132995510293) (lf 16980598973)) (node (node (lf 1368227) (lf 15772336214) (lf 1368227) (lf 1368227)) (lf 7084401006900703232156) (lf 1810525) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 1335431) (lf 1335431)) (node (lf 125905424130181) (lf 2031851) (lf 125905424130181) (lf 125905424130181)) (lf 35738356260913) (lf 9298167940976811278492)) (node (node (lf 110510650499205) (lf 3424597) (lf 110510650499205) (lf 110510650499205)) (lf 1433773) (lf 7896134315035445444742) (lf 1621353596925313064)) (node (node (lf 46730922074117) (lf 100065222246416) (lf 46730922074117) (lf 46730922074117)) (lf 3959857203) (lf 7449747535) (lf 1908945)) (node (node (lf 12550627475) (lf 117659958689846) (lf 12550627475) (lf 12550627475)) (lf 136902151184553) (lf 122610110881991) (lf 2072825))) (node (node (node (lf 11074084997) (lf 3473717) (lf 11074084997) (lf 11074084997)) (lf 88858040197222780681601030) (lf 1728707) (lf 193520556802128)) (node (node (lf 95118293082253) (lf 3375457) (lf 95118293082253) (lf 95118293082253)) (lf 12684992677) (lf 12101532530700077006856) (lf 128108474212521)) (node (node (lf 47832446984199) (lf 16912678936) (lf 47832446984199) (lf 47832446984199)) (lf 11363464594523139899412) (lf 53331750395977) (lf 2056371)) (node (node (lf 8117414157133615939724) (lf 14228676692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819325083) (lf 136903762043033) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3408193) (lf 13355786375) (lf 13355786375)) (lf 26940786663461) (lf 125908377215173) (lf 130307497435301)) (node (node (lf 927837190414786694) (lf 3457383) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819243183) (lf 876623) (lf 16980484325)) (node (node (lf 12282159239) (lf 14228414548) (lf 12282159239) (lf 12282159239)) (lf 34638307581975) (lf 5704933395) (lf 16712016057)) (node (node (lf 10805780625) (lf 16913072200) (lf 10805780625) (lf 10805780625)) (lf 103916399665309) (lf 6241869907) (lf 3178773))) (node (node (node (lf 40133852209157) (lf 3375433) (lf 40133852209157) (lf 40133852209157)) (lf 128105521160359) (lf 56630687948871) (lf 127008828350631)) (node (node (lf 82814444134824463330082835) (lf 3482023) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11215841098488869093392) (lf 6241755205) (lf 17114718439)) (node (node (lf 119309428007049) (lf 123156577386536) (lf 119309428007049) (lf 119309428007049)) (lf 101717107974313) (lf 1531270608053633044) (lf 2089087)) (node (node (lf 29140078370853) (lf 126458870415456) (lf 29140078370853) (lf 29140078370853)) (lf 35738356244535) (lf 53332555767837) (lf 3277083)))) (node (node (node (node (lf 873787397950718084) (lf 3244331) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6641602578041397330052) (lf 17047576702) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1441187619047702576) (lf 15101321431)) (node (node (lf 92919001391241) (lf 3359063) (lf 92919001391241) (lf 92919001391241)) (lf 1053944579064430754) (lf 44535120453701) (lf 128108608659625)) (node (node (lf 46732801187861) (lf 16644177936) (lf 46732801187861) (lf 46732801187861)) (lf 92484965266054652776169490) (lf 16040730831) (lf 1007699)) (node (node (lf 1286173) (lf 13087801408) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 9076798002144061571270) (lf 16980385985))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (lf 96218610196615) (lf 55530505183301) (lf 106993846205060452603936802)) (node (node (lf 918828891648401540) (lf 3490145) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906349229) (lf 119310502125705) (lf 136904835670185)) (node (node (lf 10268893331) (lf 105563585773596) (lf 10268893331) (lf 10268893331)) (lf 1387141674136010772) (lf 14027448521) (lf 1126035161941164210)) (node (node (lf 14966595739) (lf 876611) (lf 14966595739) (lf 14966595739)) (lf 9224227824150620029082) (lf 119311307448473) (lf 3457285))) (node (node (node (lf 13355901063) (lf 3522881) (lf 13355901063) (lf 13355901063)) (lf 26940786647049) (lf 117111747289221) (lf 1062975421309026468)) (node (node (lf 10035389090457605750792) (lf 3228009) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819226767) (lf 1794253) (lf 16980484269)) (node (node (lf 7896026202252887867526) (lf 15436374118) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036613654) (lf 14430150867) (lf 8523833435)) (node (node (lf 106113677893785) (lf 126458065109076) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138589) (lf 14967087323) (lf 3227927))) (node (node (node (lf 40134926016521) (lf 3490121) (lf 40134926016521) (lf 40134926016521)) (lf 6789194545579406164104) (lf 98531217821735768159698950) (lf 8781695141208057757862)) (node (node (lf 14161240211) (lf 3252619) (lf 14161240211) (lf 14161240211)) (lf 11879702697) (lf 100344827939109294114897932) (lf 140203773452495)) (node (node (lf 972878684850667656) (lf 139649252048936) (lf 972878684850667656) (lf 972878684850667656)) (lf 106115288719513) (lf 121510330785989) (lf 210015244632126)) (node (node (lf 55528088969221) (lf 139653010145376) (lf 55528088969221) (lf 55528088969221)) (lf 69823350956079) (lf 139103053766869) (lf 3522845))))) (node (node (node (node (node (lf 155653) (lf 3227943) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 16913301604) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12953575607) (lf 123709890928797)) (node (node (lf 92918464454791) (lf 3260747) (lf 92918464454791) (lf 92918464454791)) (lf 8560118009301034107016) (lf 118210990497927) (lf 57731273498697)) (node (node (lf 29139004465171) (lf 3359103) (lf 29139004465171) (lf 29139004465171)) (lf 11879686313) (lf 13758931085) (lf 1958121)) (node (node (lf 1270064576834273307) (lf 16644472884) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 106115288703145) (lf 120960776315076) (lf 9408965512754617893054))) (node (node (node (lf 4630585349) (lf 3211569) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 7121298999747529801888) (lf 17114587351)) (node (node (lf 7379454317793297612932) (lf 3539287) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 4094009381) (lf 57729259986953) (lf 136904835915945)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 12282388627) (lf 16040845519) (lf 1666398938913718322)) (node (node (lf 10478164998020038606868) (lf 126456722931776) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 8254890043) (lf 9076798001593970114710) (lf 3187075))) (node (node (node (lf 4764803079) (lf 3391803) (lf 4764803079) (lf 4764803079)) (lf 100617059360903) (lf 55531042021381) (lf 57731139018789)) (node (node (lf 113809185431687) (lf 3391845) (lf 113809185431687) (lf 113809185431687)) (lf 4228259887) (lf 8560226109437932765320) (lf 1941739)) (node (node (lf 14429659287) (lf 16912711708) (lf 14429659287) (lf 14429659287)) (lf 846777897163571364) (lf 15101206733) (lf 17114783975)) (node (node (lf 999887088542466190) (lf 17046683715) (lf 999887088542466190) (lf 999887088542466190)) (lf 35738221977645) (lf 136903761928345) (lf 3178761))) (node (node (node (lf 22541129293831) (lf 3293509) (lf 22541129293831) (lf 22541129293831)) (lf 10920940888539839889416) (lf 8412670172895966150788) (lf 57731273252903)) (node (node (lf 7674638256168252850316) (lf 3309933) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 35737416622121) (lf 1794243) (lf 9298226494919463764140)) (node (node (lf 153933305790472) (lf 2064547) (lf 153933305790472) (lf 153933305790472)) (lf 7010591510958326464662) (lf 14698569875) (lf 16846119099)) (node (node (lf 417827) (lf 139652204838996) (lf 417827) (lf 417827)) (lf 139100905971885) (lf 14967070875) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 16913317990) (lf 125905692598437) (lf 125905692598437)) (lf 17114325175) (lf 139103053717661)) (node (node (lf 110512261111943) (lf 3178833) (lf 110512261111943) (lf 110512261111943)) (lf 876591) (lf 127007486173319) (lf 1621353597059760200)) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (lf 11879653521) (lf 8707854109071898083468) (lf 1941737)) (node (node (lf 14698127515) (lf 13087719478) (lf 14698127515) (lf 14698127515)) (lf 136901614280873) (lf 1540278906820018198) (lf 2089209))) (node (node (node (lf 4630814725) (lf 3375413) (lf 4630814725) (lf 4630814725)) (lf 30239724199943) (lf 811075) (lf 193520556802128)) (node (node (lf 86321394720901) (lf 3293533) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 12101424440460528091144) (lf 15638241449)) (node (node (lf 47830433718279) (lf 123155503644696) (lf 47830433718279) (lf 47830433718279)) (lf 33538661834789) (lf 1712209) (lf 2023603)) (node (node (lf 846764701413228684) (lf 139650862661696) (lf 846764701413228684) (lf 846764701413228684)) (lf 12685107379) (lf 123709622509721) (lf 3260675))) (node (node (node (lf 4765048839) (lf 3162431) (lf 4765048839) (lf 4765048839)) (lf 8486285992611741450374) (lf 117111747322053) (lf 13134568226422339960868)) (node (node (lf 11745222791) (lf 3359079) (lf 11745222791) (lf 11745222791)) (lf 4228243471) (lf 647245) (lf 1941613)) (node (node (lf 12282159251) (lf 548899) (lf 12282159251) (lf 12282159251)) (lf 103366442524836) (lf 1728595) (lf 16577781943)) (node (node (lf 10805813401) (lf 125357748158536) (lf 10805813401) (lf 10805813401)) (lf 11658617006051033448476) (lf 9150593986187843141784) (lf 3490065))) (node (node (node (lf 13745036271621) (lf 3227975) (lf 13745036271621) (lf 13745036271621)) (lf 92919941079177) (lf 56630687899719) (lf 13208337187768711561254)) (node (node (lf 1543675923) (lf 3285391) (lf 1543675923) (lf 1543675923)) (lf 26941055115281) (lf 5436448837) (lf 69826438094895)) (node (node (lf 119307280507017) (lf 13087604776) (lf 119307280507017) (lf 119307280507017)) (lf 9076653869361651826838) (lf 1531274456545771588) (lf 16980484317)) (node (node (lf 1466531) (lf 16644751446) (lf 1466531) (lf 1466531)) (lf 9298023808194401697964) (lf 53332555817045) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 2064491) (lf 125906229502117) (lf 125906229502117)) (lf 1441187619047702576) (lf 123710025195735)) (node (node (lf 92919001325701) (lf 3473749) (lf 92919001325701) (lf 92919001325701)) (lf 1433763) (lf 8486430125394151096454) (lf 15638257893)) (node (node (lf 46732801155093) (lf 105562780467216) (lf 46732801155093) (lf 46732801155093)) (lf 3557187603) (lf 7449731143) (lf 1908913)) (node (node (lf 14698111123) (lf 126456051843126) (lf 14698111123) (lf 14698111123)) (lf 136902151184537) (lf 135804653084887) (lf 16980582593))) (node (node (node (lf 13221568645) (lf 3506485) (lf 13221568645) (lf 13221568645)) (lf 88859811084653856798556166) (lf 1859779) (lf 8302034753247350751392)) (node (node (lf 112710479126669) (lf 3408225) (lf 112710479126669) (lf 112710479126669)) (lf 11611185293) (lf 114912455614661) (lf 16712016073)) (node (node (lf 10256632912558071889926) (lf 10940022812) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1387141674136125476) (lf 53331750395921) (lf 1859795)) (node (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (lf 16845889723) (lf 123709622493385) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (lf 22542605918217) (lf 117111478853765) (lf 1062977070778040516)) (node (node (lf 1187857) (lf 3539303) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 12175328519692063703106) (lf 15906676941)) (node (node (lf 14429642887) (lf 14362632278) (lf 14429642887) (lf 14429642887)) (lf 1396149973036711974) (lf 6107619411) (lf 16711884985)) (node (node (lf 12953329817) (lf 139651399532616) (lf 12953329817) (lf 12953329817)) (lf 139100906021045) (lf 8255152219) (lf 3277077))) (node (node (node (lf 40134925950981) (lf 3408201) (lf 40134925950981) (lf 40134925950981)) (lf 97318121808009) (lf 56630687883271) (lf 131407143297191)) (node (node (lf 12013723795) (lf 3359091) (lf 12013723795) (lf 12013723795)) (lf 11215908654132681342992) (lf 7315497029) (lf 16040911055)) (node (node (lf 828750302635278472) (lf 11275165736) (lf 828750302635278472) (lf 828750302635278472)) (lf 101717107974297) (lf 12544200348022960848916) (lf 210015244730478)) (node (node (lf 55528357437477) (lf 15772418144) (lf 55528357437477) (lf 55528357437477)) (lf 69823350956091) (lf 53332555702301) (lf 3391773)))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 8412490009117514285188) (lf 2064632) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 175926223028272) (lf 15101321423)) (node (node (lf 110511187435657) (lf 3408215) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 57729259987013) (lf 16712016103)) (node (node (lf 46732801122309) (lf 16912613392) (lf 46732801122309) (lf 46732801122309)) (lf 12282405043) (lf 14027448463) (lf 1007667)) (node (node (lf 33537051025429) (lf 109964048269376) (lf 33537051025429) (lf 33537051025429)) (lf 9150449853405433495704) (lf 8191327264458147414166) (lf 2040033))) (node (node (node (lf 882795696314450053) (lf 3424567) (lf 882795696314450053) (lf 882795696314450053)) (lf 127005338443943) (lf 55531042054213) (lf 15504023779)) (node (node (lf 918828892453732493) (lf 3514795) (lf 918828892453732493) (lf 918828892453732493)) (lf 15906218125) (lf 128107668906181) (lf 893035)) (node (node (lf 100615582834835) (lf 13087506460) (lf 100615582834835) (lf 100615582834835)) (lf 103916265447603) (lf 114912858284177) (lf 17114800375)) (node (node (lf 14966595727) (lf 2031683) (lf 14966595727) (lf 14966595727)) (lf 1548349) (lf 136903762026649) (lf 3482023))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (lf 57727649128485) (lf 125907840311429) (lf 1062977070777794724)) (node (node (lf 10035389090457605734408) (lf 3309929) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 16040583343) (lf 1925325) (lf 15906480301)) (node (node (lf 1253401) (lf 1925283) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 14698586323) (lf 8523833403)) (node (node (lf 123705863938201) (lf 14227955796) (lf 123705863938201) (lf 123705863938201)) (lf 139101174472885) (lf 14832853203) (lf 3277079))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034123428) (lf 118211393167559) (lf 9076843046387410583718)) (node (node (lf 945853788618670227) (lf 3449251) (lf 945853788618670227) (lf 945853788618670227)) (lf 106114751783057) (lf 14027432133) (lf 131407143362735)) (node (node (lf 7969822190145161576584) (lf 100067638165556) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184567) (lf 990910679573217476) (lf 1720444884832075838)) (node (node (lf 55528894341157) (lf 126459138850916) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705591) (lf 121510733455517) (lf 3178789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 139653278580836) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12953575599) (lf 123709890863261)) (node (node (lf 110510650499207) (lf 3293515) (lf 110510650499207) (lf 110510650499207)) (lf 385069) (lf 127007083520135) (lf 57731273498665)) (node (node (lf 46731190509587) (lf 3383707) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766673) (lf 15906611405) (lf 1958097)) (node (node (lf 1270064576834265106) (lf 16912908340) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 106115288703129) (lf 1761367) (lf 17114833145))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (lf 30239321546759) (lf 565315) (lf 9371954918371161194702)) (node (node (lf 1155085) (lf 3359067) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 57729796874309) (lf 128108608430249)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 12550824083) (lf 14966972559) (lf 2056439)) (node (node (lf 10478164998020038557708) (lf 15772155968) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 4228341787) (lf 119311441764553) (lf 3195139))) (node (node (node (lf 1543626759) (lf 3178813) (lf 1543626759) (lf 1543626759)) (lf 127005875364007) (lf 97926090784102505085681668) (lf 13134568226422340206660)) (node (node (lf 11745239183) (lf 3457381) (lf 11745239183) (lf 11745239183)) (lf 7449485359) (lf 8560262138234951729288) (lf 1958123)) (node (node (lf 100615582834823) (lf 11275624488) (lf 100615582834823) (lf 100615582834823)) (lf 103366442524850) (lf 14027432081) (lf 17114783959)) (node (node (lf 999903581619568790) (lf 116561655005256) (lf 999903581619568790) (lf 999903581619568790)) (lf 35738221977629) (lf 9150593986187843240136) (lf 3178765))) (node (node (node (lf 22541666164743) (lf 3342661) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929608) (lf 1630279) (lf 61029808136231)) (node (node (lf 7674638256168252850312) (lf 3342701) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 26941189333009) (lf 1925339) (lf 1957999)) (node (node (lf 153933305774088) (lf 17046986878) (lf 153933305774088) (lf 153933305774088)) (lf 9076653869361651925158) (lf 8043744303020015894674) (lf 9372081034554964132026)) (node (node (lf 811043) (lf 123159664394326) (lf 811043) (lf 811043)) (lf 139100905971869) (lf 14698569883) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 99517145063557) (lf 139653412798566) (lf 99517145063557) (lf 99517145063557)) (lf 9371810785588751548590) (lf 139103053652125)) (node (node (lf 84122371432581) (lf 3375445) (lf 84122371432581) (lf 84122371432581)) (lf 876603) (lf 127008023044231) (lf 1621353597059760168)) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 1695823) (lf 1941713)) (node (node (lf 102814874558611) (lf 109963377180726) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280857) (lf 188022327394326) (lf 17114800321))) (node (node (node (lf 78582687194285503361908741) (lf 3391797) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 1614019) (lf 23623114844)) (node (node (lf 95117487743109) (lf 3342685) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 12101532526851584983048) (lf 136904835899593)) (node (node (lf 47832447000599) (lf 126454038577176) (lf 47832447000599) (lf 47832447000599)) (lf 29140480991253) (lf 53331750412361) (lf 2056419)) (node (node (lf 990879889489084556) (lf 13422362691) (lf 990879889489084556) (lf 990879889489084556)) (lf 12685107355) (lf 136903762043081) (lf 3293443))) (node (node (node (lf 10134560903) (lf 3350935) (lf 10134560903) (lf 10134560903)) (lf 8486322024707295297670) (lf 125907840344261) (lf 125909316706469)) (node (node (lf 13892706439) (lf 3408231) (lf 13892706439) (lf 13892706439)) (lf 7449600047) (lf 745549) (lf 1639370194860933164)) (node (node (lf 14429642899) (lf 1597603) (lf 14429642899) (lf 14429642899)) (lf 1499191) (lf 5839167571) (lf 16577650871)) (node (node (lf 10805813393) (lf 126457259802696) (lf 10805813393) (lf 10805813393)) (lf 106115557187765) (lf 9150593986187708924056) (lf 3522833))) (node (node (node (lf 22541129293829) (lf 3293511) (lf 22541129293829) (lf 22541129293829)) (lf 101716705222823) (lf 47833655336967) (lf 13208364209916567142438)) (node (node (lf 1812127763) (lf 3309935) (lf 1812127763) (lf 1812127763)) (lf 35737416605713) (lf 6241787981) (lf 13503516619794991923246)) (node (node (lf 119307817394313) (lf 116559507521576) (lf 119307817394313) (lf 119307817394313)) (lf 9076653868811560468630) (lf 12544200348022960848916) (lf 16980353213)) (node (node (lf 1859747) (lf 16913186902) (lf 1859747) (lf 1859747)) (lf 9298023808194401632412) (lf 53332555816989) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 2064619) (lf 125905692565637) (lf 125905692565637)) (lf 1441187619047702576) (lf 15101321435)) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (lf 1532079) (lf 8486466157489704943750) (lf 136904835916005)) (node (node (lf 29139004465157) (lf 116557896908816) (lf 29139004465157) (lf 29139004465157)) (lf 3959873587) (lf 14027448519) (lf 1071986469257216176)) (node (node (lf 14698373275) (lf 16644489270) (lf 14698373275) (lf 14698373275)) (lf 136901614182553) (lf 122610110881943) (lf 2072801))) (node (node (node (lf 11074117765) (lf 3522869) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 1613893) (lf 1859683)) (node (node (lf 112710479093893) (lf 3440993) (lf 112710479093893) (lf 112710479093893)) (lf 15906218149) (lf 119310502125765) (lf 16712016041)) (node (node (lf 10256777027746147745798) (lf 92369446043676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1387141674136125460) (lf 53331750363153) (lf 1859763)) (node (node (lf 990895282853224588) (lf 15033983072) (lf 990895282853224588) (lf 990895282853224588)) (lf 12550824091) (lf 123709622493337) (lf 3416479))) (node (node (node (lf 13355835527) (lf 3473729) (lf 13355835527) (lf 13355835527)) (lf 26940786663433) (lf 125907571875973) (lf 1062977070778040484)) (node (node (lf 44533509398537) (lf 3178857) (lf 44533509398537) (lf 44533509398537)) (lf 11745419407) (lf 1695949) (lf 15906676909)) (node (node (lf 14429905047) (lf 15033720928) (lf 14429905047) (lf 14429905047)) (lf 1396149973036711958) (lf 5839151123) (lf 1121531562716496056)) (node (node (lf 15100813465) (lf 123159530176596) (lf 15100813465) (lf 15100813465)) (lf 139100906021021) (lf 6241869851) (lf 3162391))) (node (node (node (lf 22541666230281) (lf 3424585) (lf 22541666230281) (lf 22541666230281)) (lf 101716168319113) (lf 98530627489893313900199942) (lf 9076870068535266394310)) (node (node (lf 14161207443) (lf 3391859) (lf 14161207443) (lf 14161207443)) (lf 106114751783081) (lf 5167947789) (lf 16040911023)) (node (node (lf 972865490711134344) (lf 16644374568) (lf 972865490711134344) (lf 972865490711134344)) (lf 136901614297269) (lf 1531274456545656852) (lf 1720444884832075838)) (node (node (lf 29139809902597) (lf 16644833376) (lf 29139809902597) (lf 29139809902597)) (lf 35738356211759) (lf 12839352759550854397980) (lf 3440925)))) (node (node (node (node (lf 872488965) (lf 3309867) (lf 872488965) (lf 872488965)) (node (lf 8412526037914533249156) (lf 17047683198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 175926223011888) (lf 140202699612375)) (node (node (lf 110512261177481) (lf 3424599) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 40136939708425) (lf 15638257865)) (node (node (lf 83417800140907063963435012) (lf 92369177608216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550840499) (lf 14966972615) (lf 811091)) (node (node (lf 33537050976269) (lf 116561118134336) (lf 33537050976269) (lf 33537050976269)) (lf 9150449853405299277976) (lf 9076798002144061571222) (lf 2040001))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 46734143692805) (lf 8634112179769926238370)) (node (node (lf 918828892453707908) (lf 3539297) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 119310502109321) (lf 909419)) (node (node (lf 118207768879251) (lf 126454307012636) (lf 118207768879251) (lf 118207768879251)) (lf 101716973740197) (lf 14027448465) (lf 16712130791)) (node (node (lf 10403111055) (lf 2031811) (lf 10403111055) (lf 10403111055)) (lf 35738222026805) (lf 136904298930377) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 3178821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 57727649128457) (lf 125908377182341) (lf 1892455)) (node (node (lf 6493974569610265067656) (lf 3342697) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16040452239) (lf 1695939) (lf 139104127590605)) (node (node (lf 13745439023113) (lf 2031651) (lf 13745439023113) (lf 13745439023113)) (lf 105015777091751) (lf 14295916691) (lf 8255135803)) (node (node (lf 8265006124671490523280) (lf 15772319828) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557073053) (lf 16846135515) (lf 3293463))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8560081976655523119240) (lf 127007486189767) (lf 9076870068535266164902)) (node (node (lf 15944596496403) (lf 3187075) (lf 15944596496403) (lf 15944596496403)) (lf 11879702673) (lf 14832771277) (lf 9372022478413690945710)) (node (node (lf 972878685320454280) (lf 105565196386356) (lf 972878685320454280) (lf 972878685320454280)) (lf 101717107875993) (lf 120960776315090) (lf 17114816751)) (node (node (lf 55528357404677) (lf 15301697636) (lf 55528357404677) (lf 55528357404677)) (lf 69823216672815) (lf 139103053766813) (lf 3309861))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 99517413531813) (lf 15435915366) (lf 99517413531813) (lf 99517413531813)) (lf 12819325111) (lf 139103053717709)) (node (node (lf 92919001325703) (lf 3342667) (lf 92919001325703) (lf 92919001325703)) (lf 483373) (lf 127008023109831) (lf 57731273269289)) (node (node (lf 46732801122323) (lf 3408255) (lf 46732801122323) (lf 46732801122323)) (lf 11879686289) (lf 14832738445) (lf 1958065)) (node (node (lf 10537361555) (lf 139650057355316) (lf 10537361555) (lf 10537361555)) (lf 136902151184565) (lf 188022327492678) (lf 2089213))) (node (node (node (lf 2483200005) (lf 3326257) (lf 2483200005) (lf 2483200005)) (lf 56628540153895) (lf 581699) (lf 1843297)) (node (node (lf 9887797121270329483268) (lf 3178845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4094009357) (lf 44535120437257) (lf 16712016101)) (node (node (lf 47830433718291) (lf 116558433779736) (lf 47830433718291) (lf 47830433718291)) (lf 6863008549520194945170) (lf 16040714383) (lf 2023651)) (node (node (lf 121506840682651) (lf 16644571200) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665754) (lf 136903762043093) (lf 3227907))) (node (node (node (lf 2617434119) (lf 3244349) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 97926681079912863791333380) (lf 13134568226422340206628)) (node (node (lf 13892722831) (lf 3506533) (lf 13892722831) (lf 13892722831)) (lf 4228243495) (lf 8560262142083443769480) (lf 1925347)) (node (node (lf 118207768879239) (lf 12215148598) (lf 118207768879239) (lf 118207768879239)) (lf 101167217918116) (lf 15101206729) (lf 17114783927)) (node (node (lf 999903581619536014) (lf 117661166649416) (lf 999903581619536014) (lf 999903581619536014)) (lf 35738221912093) (lf 8265118743802991411352) (lf 3326221))) (node (node (node (lf 40133852209159) (lf 3162439) (lf 40133852209159) (lf 40133852209159)) (lf 10920940892388331913224) (lf 47834058006599) (lf 13208364209916567371846)) (node (node (lf 7674638256168252833928) (lf 3211631) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622097) (lf 1053962173398220994) (lf 69826438291535)) (node (node (lf 88520954929289) (lf 98967321215016) (lf 88520954929289) (lf 88520954929289)) (lf 9076653869361651925142) (lf 1744981) (lf 16980599005)) (node (node (lf 1351843) (lf 126458199326806) (lf 1351843) (lf 1351843)) (lf 139100905906333) (lf 9224371956933029675162) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 2031723) (lf 125906229469349) (lf 125906229469349)) (lf 1581121) (lf 8265136760400524181660)) (node (node (lf 92918464454789) (lf 3391829) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318609442) (lf 8486466157489772093634) (lf 1621353597059530792)) (node (node (lf 29138736029701) (lf 85771570872336) (lf 29138736029701) (lf 29138736029701)) (lf 3691421747) (lf 5436465223) (lf 1941681)) (node (node (lf 120407060603027) (lf 116560447045686) (lf 120407060603027) (lf 120407060603027)) (lf 106115288604825) (lf 119311441748167) (lf 2089153))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (lf 56628540137479) (lf 1630403) (lf 23623114832)) (node (node (lf 112709673787525) (lf 3318163) (lf 112709673787525) (lf 112709673787525)) (lf 11879686285) (lf 12101532530700077023240) (lf 136904835899561)) (node (node (lf 47832446984211) (lf 16644243480) (lf 47832446984211) (lf 47832446984211)) (lf 33538661720085) (lf 53331750412305) (lf 2056403)) (node (node (lf 990895282853224602) (lf 14227767363) (lf 990895282853224602) (lf 990895282853224602)) (lf 16845873339) (lf 119311441666201) (lf 3318163))) (node (node (node (lf 11208302727) (lf 3375425) (lf 11208302727) (lf 11208302727)) (lf 1384489) (lf 112713432342661) (lf 128108474179749)) (node (node (lf 13892968591) (lf 3424615) (lf 13892968591) (lf 13892968591)) (lf 11879702695) (lf 745551) (lf 1639370194860736556)) (node (node (lf 118209782145171) (lf 14227767331) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 6107603027) (lf 16712016089)) (node (node (lf 15100813469) (lf 16644636744) (lf 15100813469) (lf 15100813469)) (lf 106115557187741) (lf 1794139) (lf 3391763))) (node (node (node (lf 22541666164741) (lf 3342663) (lf 22541666164741) (lf 22541666164741)) (lf 101716168335497) (lf 56629748359175) (lf 128108608413863)) (node (node (lf 5570224147) (lf 3342703) (lf 5570224147) (lf 5570224147)) (lf 35737416572945) (lf 7315529805) (lf 13503584176538449985582)) (node (node (lf 119309428072601) (lf 117659019165736) (lf 119309428072601) (lf 119309428072601)) (lf 106115288719541) (lf 1531274456545771540) (lf 1139548160517701820)) (node (node (lf 1351717) (lf 125359358771296) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 53332555767885) (lf 3244315)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 17046683755) (lf 125906229436549) (lf 125906229436549)) (lf 175926223028284) (lf 123710025162959)) (node (node (lf 110512261111941) (lf 3539285) (lf 110512261111941) (lf 110512261111941)) (lf 1925295) (lf 1646665) (lf 128108608659657)) (node (node (lf 46731190509573) (lf 15771762704) (lf 46731190509573) (lf 46731190509573)) (lf 3691405331) (lf 14966989007) (lf 1007715)) (node (node (lf 981886983818403986) (lf 16912924726) (lf 981886983818403986) (lf 981886983818403986)) (lf 7084382990303170461848) (lf 119311441649815) (lf 2072769))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (lf 100617059377319) (lf 46734412161093) (lf 6913040483)) (node (node (lf 112711552966797) (lf 3473761) (lf 112711552966797) (lf 112711552966797)) (lf 12684992653) (lf 110514274869385) (lf 15638012073)) (node (node (lf 10256777044238822162438) (lf 100066027552796) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 1387137825643986964) (lf 12396576851988690042896) (lf 1728691)) (node (node (lf 10805797007) (lf 15301640259) (lf 10805797007) (lf 10805797007)) (lf 16845856923) (lf 136903762026697) (lf 3449251))) (node (node (node (lf 11208417415) (lf 3506497) (lf 11208417415) (lf 11208417415)) (lf 57727649128487) (lf 125908377247941) (lf 1044961022799544484)) (node (node (lf 10035244958226898321416) (lf 3211625) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16040452263) (lf 1679555) (lf 16980484301)) (node (node (lf 118209782145159) (lf 15301640227) (lf 118209782145159) (lf 118209782145159)) (lf 1396146124410372118) (lf 6107586579) (lf 2056315)) (node (node (lf 88521223381137) (lf 125358553464916) (lf 88521223381137) (lf 88521223381137)) (lf 106115557138605) (lf 12765696388745191374874) (lf 3211543))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (lf 128104447385737) (lf 98531217785703672605851654) (lf 9076870068535266394278)) (node (node (lf 12013756563) (lf 3539315) (lf 12013756563) (lf 12013756563)) (lf 97318524493969) (lf 7315628109) (lf 16040714415)) (node (node (lf 972878685320454294) (lf 16912810024) (lf 972878685320454294) (lf 972878685320454294)) (lf 106115288719529) (lf 119311307530437) (lf 210015244730430)) (node (node (lf 55528894308389) (lf 16913268832) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956087) (lf 123709890977949) (lf 3490077)))) (node (node (node (node (lf 1409359877) (lf 3326251) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 17047715966) (lf 1368103) (lf 1368103)) (lf 106115557105825) (lf 14967070935)) (node (node (lf 110512261243017) (lf 3473751) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 57729796874311) (lf 15638257833)) (node (node (lf 83418980732527781374738436) (lf 98966247473176) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12148170899) (lf 16040714439) (lf 811059)) (node (node (lf 51131384569877) (lf 117660629778496) (lf 51131384569877) (lf 51131384569877)) (lf 4228358203) (lf 9076770979996205891734) (lf 1144052860462039232))) (node (node (node (lf 1543577607) (lf 3506487) (lf 1543577607) (lf 1543577607)) (lf 127005875314855) (lf 55530236715013) (lf 1876069)) (node (node (lf 1216014783430647814) (lf 3342691) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1433647) (lf 8560262142083443769540) (lf 876643)) (node (node (lf 10268893319) (lf 15771861020) (lf 10268893319) (lf 10268893319)) (lf 103915996995749) (lf 14027432137) (lf 16712130775)) (node (node (lf 14966841487) (lf 2064451) (lf 14966841487) (lf 14966841487)) (lf 35738222026781) (lf 123709622395033) (lf 3547567))) (node (node (node (lf 1122313) (lf 3227973) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 7822338331541218279556) (lf 61029942616135)) (node (node (lf 7674566190327676371080) (lf 3178861) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8781505959783715618958) (lf 1794255) (lf 139104127590573)) (node (node (lf 153933305790484) (lf 2031779) (lf 153933305790484) (lf 153933305790484)) (lf 101717107859607) (lf 14698602707) (lf 16980599003)) (node (node (lf 303139) (lf 16644735060) (lf 303139) (lf 303139)) (lf 139101174472861) (lf 14832853147) (lf 3326231))) (node (node (node (lf 79791760605864921497911300) (lf 3195211) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118005452542083208) (lf 113812943986823) (lf 9076870067985174806694)) (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 14832738501) (lf 1958125)) (node (node (lf 1269787) (lf 117659824472116) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 118761551708356) (lf 17114718431)) (node (node (lf 55528894275589) (lf 15772450916) (lf 55528894275589) (lf 55528894275589)) (lf 11732696719070832541742) (lf 123709890928845) (lf 3326245))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x161a510c46b0b0d 0x182c4a04a2388e2 0x28961dd83c50ede 0x289e040808d0031) (w 0xd8e1b1872b06d5 0x1f941b5c8fb1169 0xd9a515c62d1453 0x8341a54a2d8636)) (q (w 0x28c62a68588945f 0x28ce15882b30355 0x230a51ac7190eed 0x22642c64a379202) (w 0x58c51cc7e10f82 0x28f608983349477 0x241444c4a3f861e 0xd5a521c8711483))) (q (q (w 0x234441f866b0e3e 0x227c45087bb0f7a 0x11ac34382270b1a 0x291e4828836948b) (w 0x57c1aa8a498fc2 0x29360898a4b861e 0x293e28184ff0365 0xa3c1fe822106a5)) (q (w 0x1ea43fd88190406 0x143d087a70f46 0x294e16e80d094a3 0x295639587350ced) (w 0x38252bc12d02bd 0x30e27380bd0186 0x162452cca410fc1 0x1ddc38d835494b7)))) (q (q (q (w 0x1ef4484883f14bb 0x297e44e88a10f6e 0x15f2530c7210b11 0xc3c1aa4a638e5e) (w 0x299e2a6856e94cb 0x50c534c7450b39 0x29b6482890294d7 0x166e2cd87290b41)) (q (w 0xcd2537c4530afd 0x29c639083c50216 0x29ce1918321032d 0x29d64d3839512d1) (w 0x101620084050531 0x199a53bc1d302f5 0x16dc4ce4a798c6e 0x271253dc9a71336))) (q (q (w 0x277a53ec5bb0b86 0x29f653e89cf0b72 0x24bc49285b7124d 0x17044e4492794fa) (w 0x16fc4e745c18b86 0x24aa2e0c5c113ea 0x170449789250b7a 0x170648087f28b7b)) (q (w 0x22643f9c9051119 0x20bc47d87f49257 0x2a0619881a514ff 0x29d2541c90110a1) (w 0x1e144d44a858726 0x1e4c4d5478d8f1a 0x21fa3c6c78d143e 0xe3c4ba4a8791fe))))) (q (q (q (q (w 0x22c253aca75150a 0x2a264818a85920a 0x24ac2b84a8b8c5e 0x1f044798722951b) (w 0xe241c6897491e7 0x20be47d882e951f 0x172534c62314d1 0x1e244d34a918906)) (q (w 0x1e263c68a1b143a 0x1e3646888f1113d 0x1922549ca471055 0x24044474a958e3a) (w 0x194a54cc8b3152f 0x226254dc4510da2 0x2a763158a85950a 0x22e254fca850b0d))) (q (q (w 0x2a8642b88b99176 0x106620c8aa38c5e 0x167a552ca831059 0xe444974aa78902) (w 0x247653a891d1246 0x1fd4448c8fb1121 0x1dca2b9c1a50ae6 0x1ef448549238e32)) (q (w 0x2aa6225857a94eb 0x2a3c4b383951305 0x15b62a6856c92cf 0x1d1431184830b41) (w 0x2aae241859a8b43 0x172556c3f70eed 0x24144274aaf8482 0x2ace3eb81329563)))) (q (q (q (w 0x70255aca47109d 0x20bc19c4ab78396 0x17543154ab990a6 0x2aee10382988bab) (w 0xa623ebc7d70269 0x112c2c142ff85fe 0x2afe0e581c2957b 0xcda560c83706a5)) (q (w 0x1e444d44ac3861e 0xcc61878330958b 0x1c6c188877307fd 0x1ebe3d787dc87ff) (w 0x1fda3eecab50835 0x22c431747f78f7a 0x20744578884958f 0xd12564c28f09a6))) (q (q (w 0x1ae43aa4acb863e 0x2b3e2418018959b 0x207e14787b3103d 0x161a568c5590af9) (w 0x8f41b14ad3946a 0x1c7c3244ad58806 0x2b663b0829895af 0x5d2535c62314d5)) (q (w 0x23e43ec4adb8396 0x2b76305857c8fb3 0x2b7e2fd860909cd 0x2b8626284fb098d) (w 0xa623efc7b30fbd 0x24044164ae38556 0x257c4de801895cb 0xdf41ca8994937b)))))) (q (q (q (q (q (w 0x2ba645d883295cf 0x2bb619b8aeb912a 0x2bc61878aef8ae2 0x2bce2d785c313d5) (w 0x2bcc4e785b1138d 0x2314478889295e7 0x2bde324857115eb 0x167a57cca990c61)) (q (w 0xf941a24afb8906 0x2bfe11b836295fb 0x1072558cab11205 0x2be42ba4b01954a) (w 0x225645d889495f3 0x167a567c42f159d 0x7a413f4b038e6e 0x18642cd4b0583ce))) (q (q (w 0x2c2648288ca960f 0xda2585c7590eed 0x179a586c7290e6e 0x74c0b94b0f8ebe) (w 0x2c4e39085709623 0x1bf240ec81d051d 0x13fc2734b158a3e 0xc0c1414b178bb2)) (q (w 0x2c6e51a85889633 0x251c58ec74d06d1 0x2bf258fc1e903d6 0xc241404afd8636) (w 0x2ad420b4b218d6e 0x1f0441b83569647 0x2b7e56f857c964b 0x2742593c62313a5)))) (q (q (q (w 0xc41a44b298f22 0x181c27e83ed0992 0x139c00c844b0b06 0x2cae39b855b0aba) (w 0x139c18f85dd0e71 0x15f4229844b0032 0x2af2595cb2b0afe 0x156c2738b2d8c12)) (q (w 0x1b8c38a4b2f95be 0x2cce04d81749663 0x15f259ac09b02f5 0x289a58bc57f162e) (w 0x11645984a27830e 0x53400c857f08ba 0x167259bc559085e 0x248259cc559162e))) (q (q (w 0x25ea59dc91f06ea 0x2cee59d8381071a 0x15f419387670e71 0x2ce62ac8b39027a) (w 0x105a59ec3f706a5 0x2c8c1a94b3f909e 0x23ec4294b2387ee 0x178c3124b41901a)) (q (w 0x71c0e0851d1687 0x1ce43b3857c968b 0x2d262288656968f 0x13225a5c7630e71) (w 0x2d3e2258b4d8a7e 0xa4414a8b2f1655 0xf145914b2b8492 0x2d4e3c8893096a3))))) (q (q (q (q (w 0xe1c1c583751655 0x2cae2db875503d2 0x15f25aac7210669 0x239a5abc5590bba) (w 0xfe437684d3150e 0x12442ac8ade950f 0xe5a5acc05b085e 0x22845694b5b8f3a)) (q (w 0x20fc3db87bd1212 0x2b4e1fb83531076 0x242444ec8fb1139 0x1c84556858716bb) (w 0x21d2569cad30e36 0x2d7e45a887591f6 0x2d8e3178b61895e 0x23ec41d4b6580f2))) (q (q (w 0x1ddc1a98b679212 0x2dae47c87a696d3 0xa625b6c0051032 0x23ec4064b6f87c6) (w 0x2dbe1e98b6e96e3 0x134c0028b6b1101 0x7240e68a7296d7 0x1d925b9c367038e)) (q (w 0xc8c39c83670766 0x2dde1db876496eb 0xcca55dcabb068d 0x23e44404b79861e) (w 0x2df618d834696f7 0x2dfe0c585fd0bcd 0x194a5c0c31d0531 0xfdc20d4b838dba)))) (q (q (q (w 0x2e1e1878352970b 0xf561ea83e70531 0x1dda5c4c1f70c91 0xec42064b8b9512) (w 0x1ec25c6c1c70386 0xc7c07d47b18f66 0x195438782828f67 0x19125c7c38b041e)) (q (w 0x223c461856b0e3a 0x2e4643988c38f6a 0xd1420382b10531 0x2e4e18d8a2d068e) (w 0x195a5cac3210e71 0x22ec4504215842a 0x625ccc83f172f 0x9825cdca2f1596))) (q (q (w 0xc8414c4b9d83ee 0x2e861fb8b86973f 0x15ba5d1c75f0e71 0xcda5d2c5f10232) (w 0x1a243244ba783de 0x2a8420b4ba983ee 0x18b25d6c62d1757 0x2a643164a9f953e)) (q (w 0x2ec63698652975f 0x105a5d9c54d0b0d 0x2ede19a8bb5954a 0x9225dcca850c59) (w 0xd5a136c2cf04da 0xc3c2c68bbb9732 0x2ddc39c4bbd825a 0x2efe45d887896ef))))))) (q (q (q (q (q (q (w 0x1efc3f54bc19022 0x2f0e30f859c8fd7 0x125e2c43b0ad5 0x2b025e3c7a90f4e) (w 0x24ac2c34ac18f82 0x15ba5e4c54d0ade 0x223c19b8bcb8e42 0x28ac0b24bcd905a)) (q (w 0x2f462018366979f 0x7125e9c6890959 0x1d40b14bd58312 0x2f662af8b4a97af) (w 0x1b54369829909ce 0x1ec5e94bdb8d86 0x2f7640f88ee97a7 0xd9a5efc52b0e29))) (q (q (w 0x2f860f48245173e 0x9145f0836117b5 0x2f8e36186d503d2 0x117c26c84db16e9) (w 0x194c32a80390032 0xc6c1a14b7597c6 0xdae1b5880c97c7 0x2102406c7bf1025)) (q (w 0x21061a988138f7e 0x2b0a5f2c23b0531 0x62414c4ac38226 0x1efe3df883497cf) (w 0x117a41acb6d051d 0x195432b80330a02 0x2df25b6c20f171e 0x2d7c3184be986ea)))) (q (q (q (w 0x2fb63c5898697d7 0xd4a40cc819051d 0x1ec2564bef8e3e 0x2fce44084d297e3) (w 0xa625fac3cd0531 0x2e6c5fbc3e107a2 0xebc55d4bf98716 0x12a255dc6c90e62)) (q (w 0x287a5fdc63116be 0x2ffe3c58bfd8f22 0x25da600c18b0bcd 0x44c03d89850716) (w 0x2e6a601c15f02c6 0x1b4432a4c058716 0x20b448087e2980f 0x223c58983369813))) (q (q (w 0x7340734c0b905a 0x303e51b880a981b 0xd12608c9011815 0x44c19b4c138562) (w 0xfdc3ee8b3c982b 0x305e47888768fbb 0xaf207bc0f7064d 0x1c6c55643278162)) (q (w 0x20dc4818b3d1833 0x22c460ec7c11837 0x2ac0da4c1f8c5e 0x1ed444785749843) (w 0x59451486309847 0x309e1ba8a2c984b 0x15c2614c6df0ca9 0x1c6c3bb4c2b886a))))) (q (q (q (q (w 0x2daa617cb3d185b 0x40408881290bd6 0x22c40b281630c5a 0x14b460d87c10fc2) (w 0x58a618cc1f0a62 0x2a5c3f14c339492 0x59461bc571186b 0x15aa61cc11100e2)) (q (w 0x87c60d4c3b8bde 0x1e840024c1b932e 0x21140948c3d8f46 0x4341a283cb1806) (w 0xc341dd89bf12c2 0xc3c4c28317062a 0x25dc5b68a029807 0x5942b8807b0876))) (q (q (w 0x1c8418789851806 0x18c2601c9d10ace 0x98c0b284a50ad2 0x26145b6897700f6) (w 0x280c32b81ef182a 0x27442b384350876 0x25dc03d8c30987f 0x27442b3821f16da)) (q (w 0x265c4df89611426 0x2f4c602897696db 0x11942178b6d1406 0x2db64e8805b03d2) (w 0x26140898a350ae1 0x1edc4848c3f16da 0x87c2178b3d1076 0x30e241dc99707ee)))) (q (q (q (w 0x20ec3908c03087a 0x106c20b829f0776 0x213c438888d1162 0x1f043f088091056) (w 0x19c4337842f1836 0x265c1fb848113a2 0x2f6c32a483b97fe 0x2f4c6058a0303de)) (q (w 0x2db60898465085e 0x10ec5018bdb0ca5 0x1eec43b8b6d086a 0x5943f187e70f6a) (w 0xdd41ad89850226 0x2db603d81e9085e 0x2dd60f4873d16e9 0x44c0f78be91309))) (q (q (w 0x1f9c408816504c6 0x21dc43c87bb0f7a 0x280c21d868917a6 0x1d542cb858f16ea) (w 0x9144bb807b16da 0x1194217883b047e 0x19bc02d821f0e7a 0x1dc424385670ce2)) (q (w 0x20ee24089d117fe 0x20ec43bc79d1351 0x2ffa41dcb530f22 0xf644d4887987ee) (w 0x57c08683451286 0x15240724b6d932e 0x246c0868943039a 0xb54167815f13a2)))))) (q (q (q (q (q (w 0x25dc124807b00ea 0xd5c1868b6d0716 0x1ef43f0883f06b2 0x162c44c88a10f82) (w 0x7a42328997025a 0x17c2a6805b043e 0xd145fb89428f7b 0xd125b6ca15021a)) (q (w 0xc6c1ba8b7597ee 0x250c2f88bc897b7 0xdd418d8b6d17b6 0x2d4c0f48465048a) (w 0x2db650a883b13da 0x1f045edc7e102c5 0x1ef4096858b1132 0x2d4c2328b6d132e))) (q (q (w 0x1ef641d89ed0a9a 0x162c5b6ca411055 0x300e2a6812d1586 0x1f9c602c8f1101d) (w 0x30c60b2825f1837 0x132261cc4650b0d 0x274448d85490ea6 0x10d402f807b00ea)) (q (w 0x1ed43f08c0b02ca 0x30e444c889b0f82 0x300c4cb823f12ee 0x44c2a6866f08ca) (w 0x295c52c858a9807 0x712605c54d025a 0x63c0e687390bc2 0x139c00c89430ac6)))) (q (q (q (w 0x107423e8455078a 0x1d412c89d11236 0x1f8c428816500f6 0x14042b8888f0f6a) (w 0x280c32b8655086a 0xd741ad897703ee 0x302c4cb823f06be 0x7a439e8465085e)) (q (w 0x2854338866f00b6 0x300c0f781130a9a 0x20ec4f687bd130a 0x302c4cb425996a6) (w 0x119412c89a906f6 0x2614089883b13da 0x1dca12ccb530f7a 0x161c28888a114ea))) (q (q (w 0x30545ff862f0e36 0x220422384d303ee 0x1e9c3d187a910ba 0x1bc09380050f42) (w 0x5940af857100ca 0x1f84415888d1162 0x17ac2f781130a9a 0x7dc32b8a0286f7)) (q (w 0x153461c45e183de 0x1ed41bd8bcc8f43 0x1e8444c889b0f82 0x265c11f89770bc2) (w 0x171c25a84971816 0x261408982590eaa 0x189c39e84650f7a 0x159c5a986710cde))))) (q (q (q (q (w 0x2584509883b13da 0x17c43164259937e 0x1e865dd858a86f7 0x30523d1c1230b19) (w 0xfbc61347a98f7e 0x30d40af47bd8246 0x2fe4124483b8ade 0x4a40b148a183d2)) (q (w 0x2f3647d87e494eb 0x300e0af8bf990a6 0x962605c1ef04bd 0x7a413642598f22) (w 0x223e541888e84db 0xb3437683f317b9 0xcda541c7730eee 0x5925eec1651812))) (q (q (w 0x1ef451a4c3f80e2 0x226448185870b1a 0x10bc23e8b2a8f7b 0x19c4337805b0e7a) (w 0x31062db87549657 0xc7c2c080330031 0xab41a382830e6e 0x62621cb9b040e)) (q (w 0xd1c39c820d0aba 0x22843088c431702 0x124426a84df09c2 0x1d5455d85a70b6e) (w 0x8fc11d838b1736 0x16c338866f0e7a 0x18b2450c42f03d2 0x22844bb4b819162)))) (q (q (q (w 0x1d925cdc6270f22 0x137c3c88c438f16 0x311602d842f0922 0x2cc4623c45d0cad) (w 0x1ce42ae8c498032 0x1cf419d8341188a 0x7a433886730cde 0xb3c14a82910f22)) (q (w 0x10bc248851509aa 0xcee02d82971656 0xd1c622c31f1891 0x10bc248851509aa) (w 0x2cc610b8b309893 0x1ce42ae8c4b8032 0x10bc248851509aa 0x2cac19d8c49067e))) (q (q (w 0x1e441488297059e 0x16c33786730ce2 0x1e44621873d03d2 0x10bc24884df052a) (w 0xcee02d82971656 0x2b7c3aa838707d9 0xcec24385a70ab2 0x1e44337873d085e)) (q (w 0xcee14b82950522 0x22d4318852b166d 0x48c0b187e50f6e 0x15f42ce807b0bd2) (w 0x169c2ac8b171652 0x19cc337873d090e 0x7a402d879116a6 0xb3c1488b9b085e)))))))) (q (q (q (q (q (q (q (w 0x312a3dbc2971656 0x1f961a2834b063e 0x1c5258bc33d1889 0x86c2ae857f0ca2) (w 0x2c5c1a48b310032 0x19cc33787e50ea6 0x1e4445081e90ce2 0xcec16782910c4e)) (q (w 0x1edc248851509aa 0x16c14b8b2b085e 0x10745fc8162852f 0xcee4e3899f00f6) (w 0x107403d8b4104bd 0x58a3dbc9ab13a6 0x107453d47e580f6 0x1f043f0884f0fca))) (q (q (w 0xb8419d87b70f7a 0x6410b86e30e2a 0x1ce4613855d0246 0xf341d783a90f06) (w 0x138428a851d0532 0x16dc1dd849109aa 0xd140f782b10b4e 0xdd418d8be90eaa)) (q (w 0x22845cd82970492 0x189c39e8465085e 0x19bc02d821f03d2 0x9645a986710ce6) (w 0x1e4412c89e10f22 0x1e4412c89e0852f 0xcee087816484b3 0x1ede0fb868904c5)))) (q (q (q (w 0x28541e28adf1285 0x21dc4cb830f1646 0x15642d3821f085e 0x1ef612c8791090e) (w 0x22864f68bbd132d 0x2cba4d5c187035d 0x16c21784910b6e 0x11943de88a0938f)) (q (w 0x1ef63c88b53043e 0x1fb2450c851082d 0x169c5ac47ed91fa 0xcd24e3c9c70902) (w 0x2ffa53dc7e915d2 0x2a1431747bd8f7a 0x38a574c58d15bf 0x1e4443b4b17860e))) (q (q (w 0x1a2422e8a029657 0x69c29a8b650b02 0xc8c539891b0032 0x2d140e48b730e6e) (w 0x189c232842f06ce 0x1edc10a8a02834f 0x6444c87c11012 0x152c2ae85770b0e)) (q (w 0x101c3b282990e72 0x10bc3aa81a706c2 0x16c10f81e908ca 0x160a0d3c9ed142a) (w 0x1edc501821588ba 0x22642f487c11012 0x15742c38a9f0032 0x1ec232842f0a96))))) (q (q (q (q (w 0xd741ad81c916ee 0x28ec09181a70ea6 0x14744e8807b0f16 0x119426f852108fa) (w 0x16c10f81e90e7a 0x91412c86710cde 0x8fc4bb8a1516a6 0x69e3c889ed0f7a)) (q (w 0x22644168a710b0d 0x1f843f187c10f6a 0x1c7412e864886c3 0x21444628587083a) (w 0x1f043da87bb1132 0xce4415882d1062 0x10d42288a0303ee 0x1d448d85490992))) (q (q (w 0x16dc1b0816500be 0x12444a1810b078a 0x10bc4f681a7138e 0x964337805b08ca) (w 0x25dc50a8b531656 0x69e3c887bd047e 0x1edc2f084571405 0x1eec416880f0672)) (q (w 0x1f8c3f384e70f6a 0x42c39c816516ae 0x1ec4a1835b078a 0x15644e889c70eaa) (w 0x69c24084870b4e 0x1cf42178a1512ee 0x1e44338866f043e 0x2cac3de823f04b2)))) (q (q (q (w 0x1ec3db41a796a6 0x1574191873884b3 0x15de0c380fa86c3 0x1e4414b81a71309) (w 0x25fc2438b38834f 0x1e1414a898715a6 0x26144c0824912fa 0x2cec1c683950726)) (q (w 0x87c2dd87550702 0x10bc232873d03d2 0x56c338866f00b6 0x1e444c24297834e) (w 0x69c3dac38d0f0b 0x1e7456989a88f77 0x119410f899717fe 0x1ce409d85648f7b))) (q (q (w 0xa641d483af145a 0x9145f483450562 0x1e444f687bd0636 0x124427084df0f0a) (w 0x1eec3aa85b10b86 0x16c217873d03d2 0xa5c0d386710cde 0x13862f88942852f)) (q (w 0x19bc39e85b10ea9 0x5ca3ddc1a70702 0x2b7c5d947bd8282 0x98a3e0c9ed08ca) (w 0x10d425284a70bc2 0x39404682188bc3 0x194c32b870f0daa 0xdc04680de901f)))))) (q (q (q (q (q (w 0x1edc501880f08be 0x23e43d3800500d2 0x41c08d84d31102 0x17842b585710bd6) (w 0x22345d2894303ae 0x2ecc44c89051012 0x1f0429a85311236 0x27b44e889770a9a)) (q (w 0x7a44b089bf1426 0x148428a84d50652 0x16c21784910a1a 0x8fc33786710f76) (w 0xa5c10f8465034e 0x1e444f045e18f22 0x1d522f0c5e10ce3 0x170c3aa47a78b76))) (q (q (w 0x19bc0d383810f77 0xe043d385e10e7a 0x17860d3866f0e7a 0x6ba3e0c9051011) (w 0x289c0ba480f8316 0xbbc48d81430382 0xfdc21781e90836 0x213c2328ad313da)) (q (w 0x87c5d08837120a 0x22061878b50905b 0x75c20d82ef1235 0xb4c4408943105a) (w 0xe54124897705aa 0x16c44828755109e 0xfdc5d089ed106e 0x87c3ce89a915a6)))) (q (q (q (w 0x265c02d846503d2 0x69c337873d17fe 0x69e2f08791052e 0x1e9a14bcbb50665) (w 0x15642ce45e1872a 0xedc1da87388cdf 0xeb61d683ea876f 0x170c1ca809f02f9)) (q (w 0x20b6177841c87d7 0x2fd2440c38d0ea9 0xac41f6497f87ae 0x106c55a83589303) (w 0x289e2808654938f 0x2f042564adf8cae 0x2cbe03d843b04ca 0x18ca598c4350b05))) (q (q (w 0x1e6c4fc4b378a2a 0x15642bf49f9834e 0x2cee48288c09673 0x1e2c4fc4837906e) (w 0xe040a0836693f3 0xcdc38f864696a3 0x2d662d3875496af 0x1d525b2cc1b02c9)) (q (w 0x1c5c3bd4b738d66 0x314072477b8cce 0x2e6e59d890296ef 0x19ea5dac8fb1211) (w 0x2ef639e86950c76 0x1d340a785610b3d 0x2fd60a789bc9783 0x15ba621c7c11131))))) (q (q (q (q (w 0xa62622ca311256 0x1d521e7c3cf07ba 0x1e342c543dd8d5a 0x16402d83689893) (w 0x313615981b49897 0x313e37386e91591 0x12b2628c71d0cd5 0x18ec33b4c539486)) (q (w 0x315e350875498ab 0x31660be8031068d 0x191262dc8bb118d 0x2ed44674af595ea) (w 0x1fce3f98902976b 0x232a468c8f111a1 0x2540be47c18f82 0x87c09183689197))) (q (q (w 0x231647888c49207 0x317639e86950ea9 0xd1c1a283a91301 0x317e06282de9303) (w 0xd92630c12306cd 0x6241dc4c63848a 0x319e21a864898cb 0x162c3248b3b1131)) (q (w 0x226631b846b0876 0x19ea571c2d115c5 0x1cd41a14b3b80a2 0x31ae39a834698d3) (w 0x28223d8c7b10009 0x1d0c33b4c6d844e 0x1a4c3a4867a98df 0x1e42584c718c76)))) (q (q (q (w 0x31d606281c698e7 0xd1a63bc0c101c9 0xb4c1b44c79842e 0x19a263dc31b145a) (w 0x1d2c5164c7d8c6e 0x31fe24284c6945b 0x1ce2609cc13068d 0x216c42c4c81875e)) (q (w 0xd8c16a81c690b3 0xd40da4c838812 0x11ac31b866a990b 0x2e4e63d8b92990f) (w 0x86a644c2ef1231 0x322e1a3857f08a2 0xd9262dcc5b0fd1 0x23ec4674c8d80ae))) (q (q (w 0x23ee300857c919f 0x323e369844d0ca5 0x3112648c63b0ce9 0xcc2bf4c458a9a) (w 0x32560a081769927 0x111c2698b7b10bd 0x2dee42c841a90bf 0x280a64bc72d0cb1)) (q (w 0x86a64cc9d10876 0x294a64dc0350566 0x79c64d4a538a4e 0x1b2636487649937) (w 0x125237ec6c50df9 0x10bc2474495885e 0x124e2178492891f 0x124231ec4330c79))))))) (q (q (q (q (q (q (w 0x10c42b24491885e 0x118e21684628acb 0x118222fc42d08bd 0x7a41244461885a) (w 0x9360f4824c8493 0x1b8a125c1e90495 0x79c10d46c38d86 0x8660f382188437)) (q (w 0x2c5210ec1e70439 0x1d0461346c58d8a 0x3de1da80f68dc7 0x2ce21dac73f16b1) (w 0x79c57147658b52 0x1b3e35d86ce95c7 0x8c2366c6bb0d99 0x78411a423183c2))) (q (q (w 0x8ce0f08232846b 0x112218cc1e30631 0x10942234449884a 0x11d62138474888f) (w 0x11da23cc42708f1 0x77c1004477884e 0x1bbe35e86ee8403 0x1bb2222c4250889)) (q (w 0x1afc31c46ed8d7a 0x80e0ef82028c73 0x2b52102c1df0409 0x54c2d04ad582a2) (w 0x2c563a08b508b43 0x2f825a8c683190d 0x1a245974b598e96 0x2f8635e8c4e965f)))) (q (q (q (w 0xffa061c0130185 0x77c52843ff861e 0x1eb63d6800494a3 0x123d2c7a50009) (w 0x1ee401640058f56 0x3c63e780f0805b 0xa3a3d5c815051d 0x206c14747b9902e)) (q (w 0xc664148318851f 0x134a1d3c843074d 0x21fc26947cf90fa 0x205e44184d2902b) (w 0x134a40dc88509a5 0x222427c44d3910e 0x175e45285d689f3 0x1c8a31cc8bf0c71))) (q (q (w 0x23dc391482991ea 0x175e48285d68e47 0xe9a078c90101e1 0x240427c43a79202) (w 0x20a6480882889f3 0x1f2a016c8f10059 0x22ec3f447cb9176 0x1fe642d87f88fd3)) (q (w 0x212a3e6c85b0f99 0x23f43ea484391fa 0x212e47e88668fab 0x1f3a3d5c8fd0f55) (w 0x23fc3d247cf91fa 0x1ee647f87b88f4b 0x200a40ac8ff1029 0x23e4435480391f2))))) (q (q (q (q (w 0x219e47c88d890b7 0x12430c8eb10c1 0x23ac147400591d6 0x205e4758816851f) (w 0x218a3e4c8af0f91 0x22bc4364863915e 0x21b645788aa90d7 0x206a3d6c8af0f59)) (q (w 0x21343ff481b915e 0x201e42688068fff 0x209a3e3c84d0f8d 0x137400c4827909a) (w 0x10c6218801889bb 0x62216c42d0031 0x10cc00c442f885e 0x135e26b80188867))) (q (q (w 0x62271c4e30031 0x26c400c484d92d6 0x21fe4cc801890fb 0x62441c9c10031) (w 0x262c00c48859366 0x22264da8018910f 0x139a00cc93b0031 0x25342734017802e)) (q (w 0x3600684e6914b 0x2292009c01309cd 0x7b431e44e792b6 0x3de0f580f68c7b) (w 0x2b52219c1ed0865 0x79431c48a586ee 0x21364a2884c8c73 0x21fa43ec95110f9)))) (q (q (q (w 0x258c441487f9292 0x22164a988849107 0x2222443c947110d 0x24cc00c488992aa) (w 0x22ae5ac83628033 0x30a457c6af171d 0x1a0c44c40c3800e 0x22ee0fb8b569133)) (q (w 0xcca45fc1f70c95 0x250a46cc1f715ae 0xc4441a48eb878a 0xcd40fa88f18626) (w 0x114426448f58672 0x23e62a388f78d52 0xd1c60980310435 0x2b9451b88d891fb))) (q (q (w 0x4c00b89bc91b3 0x26f247fca11001a 0x19ea480c1450276 0x24ce11f89058e96) (w 0x243449dc81306a9 0xc7436a83ec928b 0x31ac1a583470caa 0xd1a4a6c6ab041e)) (q (w 0x2b224a8c20f063e 0x192435d82a109e6 0x11b45e349558c8e 0x256e2c4858d0aaa) (w 0x25ae18d820d068d 0x160c2be855d0859 0x266652f8a309317 0x10724d8cb010665)))))) (q (q (q (q (q (w 0x217422249b38776 0x270664d81b4936b 0x153c5b54ad58696 0x30d42ba4ad78aa2) (w 0x17c40868b0182ca 0x2d665f584b096af 0x2b9454b8b130669 0x88c11488349627)) (q (w 0xc1417d8298971f 0xc160928bc685f7 0x5925f5c25506b1 0x89c63e4c278212) (w 0x7e418a8834986b 0xee2627c26306a6 0xa640c3831f0ebe 0x31c06289bd11fe))) (q (q (w 0x2ac05980b10182 0x28444af80e701ca 0x187c2af8b7e990f 0x150447f4b7f8ebe) (w 0x1ec64389cf0a76 0x53407d4c8780be 0x61c18f8c9d8ac2 0x32862f584d2993f)) (q (w 0x328e09b80050fb5 0x44408081290f61 0x57a652c16502c6 0x1ec2653c1250202) (w 0x3294654c06f00ca 0x2a243164cab994e 0xd52656c5eb1616 0x207c3d88315024a)))) (q (q (q (w 0x7e40f982250442 0xd52657c26704ca 0x32ba658c125062e 0x2f42654ccb11952) (w 0x1d3418d836f02aa 0x17ac2b5436f932a 0x32be2f5862c97a3 0x9941a786411051)) (q (w 0x15ba1a7c16304ce 0x22c454b8a6d146a 0xd22659c62d1166 0xa3c4244cb583de) (w 0x32d4133428f8796 0x143e9484996e2 0x32de2f6862c8fa7 0x19aa65cc5030179))) (q (q (w 0x32a42694cbb844e 0x167c0918a5c9953 0x32fe27f88fe997b 0x23fa554c6071551) (w 0x1674660c6210c3e 0x1694554874d02aa 0x3f43d64cc38ab2 0x4c00b887e998b)) (q (w 0x1c6c1a94cc7801a 0x1ec21d84b09993 0x2ac04880e69997 0x31de0428c76999b) (w 0x333e06080b101b9 0x1bc08884430059 0x4a4182402d83f2 0x2fae5f58162860b))))) (q (q (q (q (w 0x15f2555c1531555 0x334e2ac8cd18b4a 0x22c44098a6d14b9 0xdc2304a5d917a) (w 0x33560da85810a06 0x166a57dc15315f5 0x31dc4de4cd78c42 0x54c4de4c77999a)) (q (w 0x55c5fa4cd9829a 0xb0c162877497eb 0x10a4212856a99b7 0xb0c162877899bb) (w 0xd2418d839a99bf 0x11c1314ce18696 0x20343f5806502c6 0x1f3c46f86ce99c7))) (q (q (w 0x339e2a78bc499cb 0xa84672c6bb19c9 0xb046648cda99d3 0x1eac4104cc98586) (w 0x222a179c2f319d7 0x1662676c5370f9e 0x1b3a677c7490902 0x1ec44324cf18542)) (q (w 0x33ce2128029088a 0x33d62ac85a50b39 0x2f4a62fc40918bd 0x134a67bc427084a) (w 0x1c7c3354cf98fbe 0x55c0a7888299f7 0x209e41384d299fb 0x33fe0f081df04c5)))) (q (q (q (w 0x3382090c7d30241 0x12433547d383de 0xb141608c7c9a03 0x1bc08881649a07) (w 0x15d42208ad69a0b 0x340266eccdd0ade 0x2f1c4124d01808e 0x11162758444904b)) (q (w 0x1912277c4ef19e1 0x14b45f94d078c6e 0x133c26685369a13 0x40407e85f4899b) (w 0x2fcc40b8bc71152 0x1d340aa836c8a6f 0x343627b8ce89a17 0x1aec678881f11c9))) (q (q (w 0x1b0435e87729a1f 0xfcc3ad87769a23 0x345627b86449a27 0x340268bc4810ce9) (w 0x15642c04d198c6e 0x18bc28887729a37 0x26bc66989ac9a3b 0x3ac09049af99ee)) (q (w 0x347e01c842c8243 0x12c2690c07b02c9 0x169466a4d238a6a 0x15641f28add039a) (w 0x32d665a8ce29a4b 0x98a53ac06514e9 0x182c6924d27804e 0x404077856e9a4b))))))))) (q (q (q (q (q (q (q (q (w 0x34a621a8d1a81df 0x34ae0fc806f04cd 0x34b62ac85a5154d 0x99a697c7e902bd) (w 0x118a60dc1651836 0x3472698c4c30a06 0x1f4c1334d338e2e 0x27064e08ce08fa7)) (q (w 0x347a69ac3ef0eed 0x20343e94d1f83ce 0x331a3e9c24f02b6 0x23a43764cc7934a) (w 0x1aec35f86449a6f 0x34ee3ad87749a73 0x34f62bf84ff0c21 0x34fe063853d01c5))) (q (q (w 0x14f437984870a51 0x10ba6a0c621018e 0x23bc3764d43802e 0x2c436c82bc9a8b) (w 0x35263b08c649a8f 0x20726a5ca2902c5 0x19da6a6c2e305d2 0x22126a7c6f5048a)) (q (w 0x27a400b800d0026 0x35460e6891893d3 0x2d7e3178b5f0961 0x354e4278a6d0eed) (w 0x327c6aac1cd18ed 0x246417085491aaf 0xc1c5f34d5985de 0x257c0e68c77038a)))) (q (q (q (w 0x2d041324be79422 0x8841fa8d5b8836 0x1d345fa859c9abb 0xc7c6098c8a9abf) (w 0x55c2cf4c8b94de 0x32fa6b0c74d0906 0x15f42bf85e308f6 0x26f40a780fb1782)) (q (w 0x29bc18d8d5f1ac2 0x26cc3e94cbf8ab2 0x2d8431847d390b2 0xfe41e3881c9367) (w 0x2d8620d841d07e6 0x105a6afc7871435 0x358e1df8d539aa6 0x229c1f9875b0bea))) (q (q (w 0x25026b2c7cf1592 0x35a62f68d679a4a 0x35ae276852d1aca 0x35ac6b6cd2916bd) (w 0x26ec507895d0ace 0x17a450086891436 0xb8c17482ef1232 0x273c03d8d5f143a)) (q (w 0x341429b4d6b934e 0x35be3f58cb502ca 0x35bc6b8c90d0eed 0x14b456483f30eb6) (w 0x10ec4a08b5f07ca 0x277c2f785f10bd6 0x257417182e91ad6 0x1a2450d89bb141e))))) (q (q (q (q (w 0xc6c4e7807b1402 0x35ae4d38d5f143a 0x34ac13280470a6d 0x2f345b8816302ca) (w 0x229c2fa8b6110a6 0x1ec34487cf1036 0x283c4ae85671ad2 0x2d865008a1b1376)) (q (w 0xf2c0f982a90c95 0x214c20d841d07e6 0x1f3c1f288451092 0x17c42f5843b1282) (w 0x14b448c8b6113be 0x232431784ed0a6a 0xca46b587d3117a 0x1a2450d89bb141e))) (q (q (w 0xc6c4e7807b1402 0x1f3e4d38d5f143a 0x26cc21f80491945 0x594075868916b2) (w 0x18b445e87eb02c6 0x344c564484580f6 0x19043358a089093 0x1245b784ad048a)) (q (w 0x328c10f8ce3196a 0x25744af83ef06da 0x1d3434489bb1422 0x48c4ca831b13d6) (w 0x1fac0b1816501d6 0x66c2eb464180f6 0x4243208a35082e 0x5945368b0910b2)))) (q (q (q (w 0x66e3ac807b0fd6 0x277a2ebc54f0ad5 0x66c4a08d2519ce 0x211429685311092) (w 0xbbc17182e91232 0x1f4c54b8a6d10ea 0x22f445988b1116a 0x357c50e87cf0c5a)) (q (w 0x26ec507895d132a 0x1a2450d89a713d6 0x66e4e7807b1402 0x19065e68853082d) (w 0x2d7c6b6843b13bd 0x24343f58caa8f9f 0xb8c42484d31aca 0x359c4ef484585d2))) (q (q (w 0x246442285eb0bda 0x26ec507895d05de 0x2d866af8a1d1436 0x32a65238b711951) (w 0x243442788531616 0x14b45b087d30836 0x25742f487cf09da 0x280434489bb141e)) (q (w 0x28744d383f700f6 0x4243d647cf9abe 0x2ab43ad828f1a9a 0x29d40b282e305d2) (w 0x1f4c53684171962 0x22c442c88130fd6 0xfdc3e7862d117a 0x1ec0cd8d5f143a)))))) (q (q (q (q (q (w 0x257419489cf0d12 0x27ac50089bb141e 0x101c14c419b934e 0x31dc18382fd17ce) (w 0x28444af8549039a 0xd240238c0a8f9f 0x58c0b28d050a6e 0x1f3a3e9cbcd16e2)) (q (w 0x5923e7c155193e 0x169465f4b6197f2 0x302e1708d5697cf 0x2b643b74c779282) (w 0x1b5c65ac2fd15b3 0x73414d8cc1190e 0xfe414787cf16fe 0x106c20e83ef07e6))) (q (q (w 0xca445e885918ee 0x2844507895d12be 0xf9403a89190a92 0x1de263bca1b1282) (w 0x302c48c4cbf94da 0x2ac43bc4c0b80ea 0xc1c65a4ce38836 0x7346608c870dae)) (q (w 0x257c1f787cf16fe 0xf9403a89191422 0x14446058ce2990f 0x24642a48c770c5e) (w 0x17c44a08c8700ea 0x286c2f48be713be 0xb8c17488489817 0x22c442c8a6d0836)))) (q (q (q (w 0x302c676862f117a 0x17bc2f88941190e 0x283c4ae85e90bd6 0x277c24b8a1b1376) (w 0x328a605c07517ce 0x1fac2b7815f0aa2 0x18b44598a97117a 0x18342fe88fe98ef)) (q (w 0x24641708c0c996b 0x183466087ce981b 0x326c606841b190e 0x4344a083e50692) (w 0x18b445e885918ee 0x1d448c85491816 0x257402f806f00ca 0x287418d8a1b1376))) (q (q (w 0x277c4d3824f1abe 0x27ac0cd899517ce 0x302e3f58d048f9f 0x97a606cd591281) (w 0xdb4147821f03e6 0xfbc1f983f90246 0x203420d841d02c6 0x1dba63bc8590fd6)) (q (w 0x1c3c56c4c878ec2 0x24646ab830705fa 0x22f4317852b0a5e 0x25041f28c0d18ee) (w 0x257c19485e90be2 0x286c5088a0f12ba 0x2f9c4ef831b0e9a 0x4346068c7695b3))))) (q (q (q (q (w 0x18b445e87eb02ca 0x25741948ad919cf 0x277c18d874d141e 0x2a2c4244ad997ce) (w 0xbbc17182e919da 0xa9c02280d69a27 0x594682841d0a6e 0x1f2c3f4885502c6)) (q (w 0x7cc12f8811180a 0xfe41b6881f043e 0x55426983ef07e6 0x33b43e988530836) (w 0x344c63b88bd0c5e 0x17bc2f8894107ca 0x283c4ae83290bd6 0xc6c3a68a1b1376))) (q (q (w 0x277c3e78ad919ce 0x26543a6831b17ce 0x2804507895d0652 0x269c4f58d5f143a) (w 0x334a022c19b092e 0x31b459e40d78bd2 0x2ab465e871b0e92 0x22f4458881314da)) (q (w 0x26f424180d70c5a 0x15642d28c8b14de 0x35e1fb895f049e 0x35c4ef85f11819) (w 0x18bc28884d2854f 0x215c5e688b91956 0xa9c20d8ce310a6 0x26ec507895d0bde)))) (q (q (q (w 0xfdc06b89df195a 0xba43ad828e854f 0x106c20b8aad05c6 0x22c4086885914da) (w 0xa9c3168cb3117a 0xfdc1cd80d713be 0xca40cd8045069a 0x357c50e8a0f12ba)) (q (w 0x269c0ad824f13d6 0x3364660859a808b 0x29b460c835481af 0x305c258419b948e) (w 0x303c13142a78fce 0x14de31b82270c92 0x1bb23e5c22704c5 0x1e5c50d47cf91da))) (q (q (w 0xd62022c0450fa7 0x144c33548559866 0x89c31b8685186a 0x2f9e150864695b3) (w 0x30362d2855919dd 0x306634e8481098d 0x30ce29c853f11fd 0x1182636c7d3134d)) (q (w 0x31de2be857f09fe 0x73406f4cbd8012 0x137c063853d0c22 0x33be5248cb099cf) (w 0x2fcc2698bc71956 0x1ec59480449957 0x349637a867c9a27 0x2e4a5b0cb610835))))))) (q (q (q (q (q (q (w 0x5541ba8791142a 0xdd40aa8b1f0e7e 0x15fc21a84ac963f 0x11940b187e7182e) (w 0x169c2ce85990246 0x265a695c73f0ab2 0x11458f8d578f22 0x35660068460963f)) (q (w 0x35962be857f09fe 0x274c6b3c6891a55 0x192421289549ad3 0x88412b82511a3a) (w 0x78c38d871f062a 0xd541ac8b0b0836 0x1f8c51b8d6907ee 0x214c3f08a6d148e))) (q (q (w 0x48c0b18bcd116a 0x156439f85a70b3a 0xd6412b841a83c7 0x272c5028d2b07ee) (w 0x214c3f08a4703c6 0x16740918163179a 0x1e2c2ac873f0b4e 0x95e40988d283c7)) (q (w 0xd3a4aac2e31ab9 0xc543f5880d1a9a 0x2da448689070e42 0x14b45f987591616) (w 0x10e418287ad183e 0x4a40928689087e 0x313a1a7c3f710aa 0x203451b864903e6)))) (q (q (q (w 0x2434483871f1026 0x2b224e5c77716d2 0x1d6459187dd053e 0x14c44e5871b0eb6) (w 0x4a41a78c1f0a5a 0x25541fb8855024a 0x33bc0b1434f8d12 0x19c23eec305178e)) (q (w 0x26720f1c04503c6 0x78c4d0899b1ace 0x78e58f8d13008a 0x266e3ad831516d1) (w 0x26863ad828f1645 0x313e2f8810d1965 0x15c2677c30502c5 0x153c5e84d2b952e))) (q (q (w 0x14b4298881b17a3 0x305c1328ccb1a9a 0x1f8c3f38a97180a 0x285a6aec43b0d12) (w 0x332a6b3c3f70f16 0x28dc60b864509de 0xc541a98839107a 0x7e43ee88e11032)) (q (w 0x10ec34486370a6e 0x2022277c8550252 0x99418a8ac19582 0x1f740f984ef1032) (w 0x10ec344853703f2 0x104a277c8550252 0xb8c1e582651682 0x1f7442384ef0512))))) (q (q (q (q (w 0x1a2429b81f903e6 0xa2642a81290876 0x49421d86891395 0x26821e5c8550252) (w 0x356c17483cb0e36 0x1a241948bff12aa 0xf2e43c843b16ae 0x11e2209c791137d)) (q (w 0x3294256886f18fa 0x231c3f58b09177e 0x1af469c88c91182 0x10ec34483cb09a2) (w 0x104c43c88550252 0x33fc60786488797 0x99a0efc1df03ca 0x21ac3dc8d4d03e6))) (q (q (w 0x12b4296847910d2 0x1f9c6028c171996 0x77c1f8835102c6 0x88411386890876) (w 0x14b442241e5844a 0x10ec0ef85ef16be 0x44465544d18d12 0x2d64580852d0a62)) (q (w 0x14b465444ef995a 0x106c5af884f10a6 0x32b427785ef09a2 0x1346344843b03be) (w 0xf2c0f2822517fe 0x13be344843b03be 0x28dc20d82510c91 0x33dc43d887310b2)))) (q (q (q (w 0x79427787dd8856 0x1a2421d81df0796 0x29b43ba8a168797 0x34e46b388c10f16) (w 0x10ec1e586c10d7a 0x280a1e5cb290d12 0x32fc45844ef8f22 0x211e2778044908b)) (q (w 0x2b1402283cb09dd 0x2c7c689804503c6 0xf2e2d3857e83c7 0x188c4f149a18ab2) (w 0x187c3108d649397 0x169c3118a1913c7 0xfdc5acc9cb0ab2 0x147430f8d64981f))) (q (q (w 0x188c2cf8a191953 0x1cfc4e585590b4e 0x291c5368c2e9397 0x15642d3857c9433) (w 0x253c4ed834e985f 0x17a44d78c2f138a 0x286443888b10c5a 0x303c42a81231396)) (q (w 0x188c502434f808a 0x167a4d7c3f7129f 0x26bc42a81231952 0x27fc4eb85590b4e) (w 0xd3e022873f069e 0x1bb44d7c90d0ef1 0x48c47481630fd6 0x119423c859f10b6)))))) (q (q (q (q (q (w 0x1d6c0cf828e938b 0x1ddc688862d05d2 0x22dc20d841702ca 0x305c42c87eb14da) (w 0x27145e9887b10e2 0x10d43448b5f0a5a 0x15642d389a11652 0x19c4022873f0652)) (q (w 0x784110822516b2 0x1141a78227181e 0x278a1a7c04509de 0x26742ac85a7134a) (w 0x2c7c6898045069e 0x28dc69c434f83c6 0x2f4c6a68873134b 0x1eb44378479165e))) (q (q (w 0x29d46538d05194a 0x271621d868903be 0x27143f189a51ab9 0x269621d868903be) (w 0x33c42f58b9117a5 0x21bc47284d308f2 0x1f9a4e2c6890876 0x32943d880a9005a)) (q (w 0x49409489c50f8e 0xa341f888551ab6 0x77c5ab89a5050e 0x285a016c43b0d12) (w 0x33bc40c40a98c46 0x10ec34481df1aba 0x1f1c1f882888f8f 0x14dc0fc81f30152)))) (q (q (q (w 0x14d42968531005a 0x2d5c5af895503be 0x2c9c21d84130d12 0x2a84316402d8652) (w 0x27142f5841b0513 0x14c42968ca51956 0x3414344843b16be 0x255631189c28f8f)) (q (w 0x89411381e10f8d 0x343432541e183ca 0x106c31682510bd6 0x2f3451b8853116a) (w 0x14b44aa81e10fc6 0x10ec34481e516be 0x253c0168b270152 0x34e4655402d808a))) (q (q (w 0x4a4209868903be 0x26dc65540a990aa 0x14b405489fd12ae 0x18b42b485ef1652) (w 0x22c446081651a0a 0x215450c81290fc2 0x2a61fb8cad183e 0x34420efc6890fb9)) (q (w 0x77c2688d391736 0xfdc594843b0d12 0xb40548847044a 0x1884663402d808a) (w 0xb456240a98c3e 0x11458f81e3069e 0x17a4316402d9a26 0x78629a8b5e83bf))))) (q (q (q (q (w 0x78e0f581e70685 0xb6022879d0059 0x7960b28a290c5d 0x9462d187330cf5) (w 0xd3e23d84831a85 0x13464278a4706a9 0x13223e3c55914dd 0x211e2a087dd889e)) (q (w 0x16624a7c4810b35 0xd3a4aac47b0c42 0x33d42cf85e30896 0xc7c0a680fb0afe) (w 0x131a4abc7c70ab2 0x118c26249a5810a 0xdd46ab49c395c2 0x139c21649c5808a))) (q (q (w 0x187c0a6857f0896 0x25543e385990b3e 0x17ec27349cb8ab2 0x255a00cc019085e) (w 0x24fe00a8c9f127e 0x15fc617844b0031 0x15644aa87c71396 0x6639f85ad127e)) (q (w 0x167c0a687911105 0x136c308493f8e7e 0x255c6178cf50bc6 0x5418f814d01f6) (w 0x6643e386271106 0x16b42ac8afb0032 0x2e8c27340198e7e 0x136e219842f03d6)))) (q (q (q (w 0xc7c4ab86c7168d 0x6455484db002a 0x1f1c4aa8afb127e 0x662d6873f0ab2) (w 0x131a0cdc3f70335 0x92226dc5490122 0x1f1e33d867505ae 0x136e44184db1235)) (q (w 0x62c17e8bf70355 0x344a181cd199a 0xdc227800b142a 0x246c2a480910992) (w 0x272e50a800c92af 0x136c23d89571105 0x255c64f894292af 0x48c52e862e92af))) (q (q (w 0x211e048884693af 0x1d442d6879112ad 0x2142a484c692af 0x120c3c8891b13b7) (w 0x158449f49e38b5a 0x278c2d684db0012 0x245c00b44db8f22 0x10d426485490a7e)) (q (w 0x2a5c0b2857500be 0x18b445e88b30fd6 0x15840a6859d0c3e 0x24fe2af89ca922f) (w 0x132421a8baf0ae9 0x220c48d85490122 0x27842f8810d122e 0x1cfc3c884db08f6)))))))) (q (q (q (q (q (q (q (w 0x278c4ab89e30b5a 0x1143a8802d0032 0x18f6363863c89b7 0x12fa050c0a11385) (w 0x12fa363c4c70066 0x213c20d491788c6 0x287c4abc3f70336 0xbbc49f859f0246)) (q (w 0x331c2af8598927f 0x14e429f893f0152 0x93c0ad80a10d8e 0x89c50540a181a6) (w 0xfdc20d884f1432 0x2a64d482ef143e 0x270c399804f0cf6 0x286050800715f6))) (q (q (w 0x1e2c05084810151 0x2862d6873f0f22 0x2712054c36b04c9 0x1d4426d80190142) (w 0x356a00cc045005a 0x2a642b740a1844e 0x2dca26dc62d01a7 0xb42d6873f0032)) (q (w 0x22e43164019808a 0x1d4654b8c3a805b 0x10c2364c5dd0d91 0x1e7400c493f8ac2) (w 0x2cc0da4019808a 0xbf406280e2938b 0x272e2048c6281c7 0x1144f1c79113d9)))) (q (q (q (w 0x30406e40198032 0x326c39b8348808b 0x27fe03b8d2293fb 0x15aa50bcd030835) (w 0xbc258fc8c7112a 0x8b41a94b2799d6 0x8bc1ab4b2f87ea 0x20643d68305168f)) (q (w 0x143c3334b59903a 0x1bba5b9c62f0a22 0xbb420e46ef91ce 0x19d44fc86769723) (w 0x86a4fcc73b0ee2 0x14d43174b9b88a2 0x70c16c80d097a7 0x20a44834c0f838a))) (q (q (w 0x307e2408bc09053 0x5da631c6010b05 0x1442494ca58292 0x2cee0278b3a994f) (w 0x1622654c6d30cb5 0x2a142c44cab8e32 0x1b2c3224ccb8c5a 0x33be0a4859c99d7)) (q (w 0x10c267ac69b0ea9 0x14742494cf78112 0x344e2cf8cff8b3a 0x332a691c73f0ac2) (w 0x114c5cd4d398bd2 0x350e63586569737 0x217661e885d088d 0x35761a38c130435))))) (q (q (q (q (w 0x16026b3c6df0edd 0x31445104d698ab6 0x1b54109865498a3 0x35be5208a309ad7) (w 0x35ce33a81a70ced 0x2f126bac4091629 0x1952495ca211256 0x2340b94d778c76)) (q (w 0x1a5431d86529af3 0x35f62ac859e9af7 0x2e6e2db8b9b0b05 0xc6c3a08c8d0dc5) (w 0x35fe368876e991b 0xd8a6c0c46b0b19 0x2e2c3164d83843e 0x1a5431d8d729717))) (q (q (w 0xa946724d858e7a 0x49c09587b09b0f 0x36265f984d312b6 0x362e2c6878d0ccd) (w 0x12fa6c6c78d0cd5 0x15ea6c7c5ad0902 0x16b43aa4d91886a 0x315a6cac6ad1b27)) (q (w 0x10ec57b4c578b5a 0x2bd657a85709b2f 0x15d26ccc1571af9 0x154c6654d9b8876) (w 0x367e096858a9b3b 0x20ca6d0c63b0e71 0x2a5c2b54d2f9a5e 0x3696049817c9b47)))) (q (q (q (w 0xd2c1a2831f1a3d 0x15d26d4c5811b4f 0x297a6d5c10d0be2 0xb740e34dad87ee) (w 0x36c652085869b5f 0x19d26d9c4530b05 0x83c1a54db588fa 0x29aa6dcc3891b6f)) (q (w 0x2cda6ddc5590b52 0x1d2468b46178c2e 0x36f608c8334966f 0x8626dfc7490b3d) (w 0x74c0be4dc1856a 0x371604f81789b87 0x1602553c749154d 0x11442bf4dc788ba))) (q (q (w 0x372e24084c49b93 0x245a6e6c60b0edd 0x24ec45149178d8e 0x2b361ca8acc9277) (w 0x373e21584251711 0xbe0da802f02e9 0x167a6e8c7bf1191 0x16726e9c59d0a3a)) (q (w 0x2cca6eac73f0b4e 0x29fc0d14b3383a2 0x20ac19a4dd7866a 0x216420e4dd991e6) (w 0x74404c81729bb7 0x15f427f857e9bbb 0x378618582809bbf 0x105a69ecd3d0af9)))))) (q (q (q (q (q (w 0xbbc20d44d189a2 0x12043508ae09bc7 0x379e60b84ac9bcb 0x166a6f4c7bf066d) (w 0x9f26f5c1530912 0x157c0094ded8616 0x2b842cf859b0a2e 0x15c39f85ad098e)) (q (w 0x54c2d14def809e 0x37ce22f86569be3 0x8626fac0570b3d 0x1bc44fc46e18dc2) (w 0x37de03b816293f3 0x37e646988131679 0x2b32569c22715a5 0xe3c1404acd8b86))) (q (q (w 0x16945544dfb810e 0x12242d14aa98ab2 0x15642d48adc9bfb 0x108e20284229bff) (w 0x118c700c5390991 0x17942ef857c9c07 0x12341208c709c0b 0x382622885829c0f)) (q (w 0x4f418f856101f5 0x38362ae857c9c17 0x195a707c55d1b91 0xfdc1aa4e118c76) (w 0x385635187549c27 0x26ba70bc87510a5 0x158455349af9026 0x1f1c6f7867a9c33)))) (q (q (q (w 0x37be35084810e7e 0x37ba545ca8b0ef1 0x27c47e4e1b8c76 0x151405980e69c3b) (w 0x26e44a58b269c3f 0x104e20989ba9297 0x38224dcc451097d 0x16a45684b278b72)) (q (w 0x2f0e2af8bc295a3 0xdb2704c3810ea9 0x157c2ce4e2187de 0x389639986529c47) (w 0x370632b8dc10ca5 0x2240bd4e278e66 0x38ae36a865a9c53 0x194a716c74d06d9))) (q (q (w 0x8fc1b44e2f8dfe 0x38ce01981789c63 0x38d63a083810f4d 0xcd2337c74d0cdd) (w 0x1ab47044e37861a 0x195271cc5c30e82 0x83c1a34e3b8dfe 0x38fe04f817a9c7b)) (q (w 0x86270ece1d02f1 0x1b5432a4e418566 0x1d1c205836c9c87 0x391e1b883449c8b) (w 0x39261b8820f16f9 0xd5a725c0910981 0x5c43e4e4d94c2 0x21f64ee8013001a))))) (q (q (q (q (w 0x166c2ce848d127d 0x304557493f8e92 0x2cc0d649dd891a 0x1a9c2d88e08955f) (w 0xc741a14e4f8e9a 0x11c45d94e51841e 0xbd617a82fe9ca7 0xbfe11d82f90501)) (q (w 0x1eea72ac74b06c9 0x94c25647bb8e7a 0x34b272bcb5108d6 0x1d2c5ca4d2d8e92) (w 0x1bc43a1867c972b 0x396601c82188e87 0x396e14182cf04fd 0x199c33582c90461))) (q (q (w 0x397631d89328463 0x397e14c83d5190d 0x3986083811b0f61 0x65a731c55d0f65) (w 0x29841aa43b18762 0x39965208a47025a 0xcd2733c3a90531 0x4fc56d48f191e2)) (q (w 0xec61d881c295b7 0x34424385250b45 0x149634c8e5c81a3 0x2c6a72ec50f08ed) (w 0xb44194e6987ee 0x22662a68898805b 0x11ac5a8878d0b19 0x1906320815e9cd7)))) (q (q (q (w 0x2d82624cc490cd5 0x15fa5b0c07505de 0x10ec3244e6d8b76 0x31561228c549cdf) (w 0x31c24e5c74b1395 0x248c2c44c718902 0x39c603a81649247 0x1622739c737068d)) (q (w 0x84c6144bbb9776 0x15642d28dc89ceb 0x277604189dc9cef 0x257268bc63b1a2d) (w 0x2d9c3ba495d8f22 0x39ee39583469cf3 0x25744b047a78f4e 0x258629a863092bb))) (q (q (w 0x168a692c23b1a49 0x15746454e7d8246 0x108e0e984229917 0x19dc73fc51f0921) (w 0x3a0e22885809d03 0x3a163a0837f0ea9 0x1712743c7bf0665 0x3a260bb8173013e)) (q (w 0xdc2818d7f08c5 0x10d42b585e9036a 0x1cbc2c04d7f8ace 0x38263a08e089d17) (w 0x2dda746c19101f5 0x27c0ba4e8f85ee 0x3a4e27685f49d23 0x347428787190b0d))))))) (q (q (q (q (q (q (w 0x31563a58c549d2b 0x15ba74bc32118c9 0x1a6c4fc4e9995d6 0x386609e8e1893f3) (w 0x117a74dc05f04c5 0x1b945ef4e9d8072 0x10ae215863897bf 0x375231cc3751919)) (q (w 0x16e47074c8d8ab2 0x383e2d78e189bab 0x25aa47cc5b311f1 0x1cf46b9496b86e2) (w 0x315e39e8c569ae7 0x36826f2c5ad1bc9 0x1d346cc4e198e7a 0x27760a989dc9b33))) (q (q (w 0x1eea17fc69f05fd 0xe2471e47bb8d42 0x1e9e1c687a69c7b 0x322a692c69f1a49) (w 0x3c6914c8b802a 0x3463a480d09a47 0x339a29bc6850a6d 0x1c9c33e4ce789aa)) (q (w 0xc7c71e46798cf2 0x30d63428c348cfb 0x246265ec55d1979 0x26f271ec975013a) (w 0x6c274fc9750116 0x15aa750c4ff0a06 0x1a456b8e611942 0x12a425685310a5a)))) (q (q (q (w 0x134a650c95d0236 0x2e22751c5eb0bde 0x4246624b898c6e 0x340441a4cc592ba) (w 0xccc161839f01d6 0x2e1c1ab8261066e 0xc3c409880d0f7e 0xcca41ac95d044e)) (q (w 0x1efc41a8261053e 0x20d6113830f101a 0x340c1668ac104c1 0x2b0661a82270d0a) (w 0xa468080eb0f59 0x291c19b864906ae 0x202c4048ae5146e 0x7dc31b8413061e))) (q (q (w 0x340e4ae82270d0a 0x1efc41a801f066d 0x33c241ac413061e 0x2324324864709e6) (w 0x340c1318261106a 0x1a1440e87ab11be 0xc3c5608637044e 0x257461a86bd03ee)) (q (w 0x1d742ab87229583 0x340e2798ce48aaf 0x1c8c61e854f1369 0x2b04681875d0aae) (w 0x191c24e84f30542 0x104c41a88c90c92 0x98461a86bd15b2 0x1a1433582630086))))) (q (q (q (q (w 0x13ce4ae8637044e 0x98a2abc1ff066d 0x2172391c22900ca 0x395c324483592ba) (w 0x224c5848c17118a 0x18dc2a68bc5111a 0x291c5208e4c90bb 0x2b6627f8e9c936b)) (q (w 0x2f142b88e611d45 0x49c2c54c3592ba 0x1922681c46b0aaa 0x28c2726c3371ba2) (w 0x209272bc15f14b2 0x20964ae82f11296 0x252e1cf83a106a5 0x11825f7cbef0cd1))) (q (q (w 0x10c2327c0390c9e 0x1cdc01888fd010e 0x11ac3334ea583ce 0x1622754c6371d4f) (w 0x1a742624eab824e 0x49c2388b6a9d5b 0x2dae4ae8a310b0e 0x65a757c46b0b15)) (q (w 0x65e0e381c90396 0x3ac6097831706ad 0x257461e87d10239 0x3ace1c48e88823b) (w 0x5da102c29d0409 0x48c7354eb5827a 0xe140498dc29cd7 0xd2c1ed8a1a9d6f)))) (q (q (q (w 0xe1475b85bb041a 0x3ae630885809d6f 0x138e26b84e3085a 0x138c02b830904f1) (w 0xd1c0f58737063e 0x138a75dc3d907b6 0xf641ed813f0272 0x3adc0b58ebb03ce)) (q (w 0x4fc2184ebd870a 0x3aec0f38ebd0aba 0x3aee0b58eb7070a 0x1cdc27180871621) (w 0x19f4107834703d6 0xf641ed8eb7070a 0x10840b94ebd9d76 0x1cdc18f84e3010e))) (q (q (w 0x3adc1c2834703d6 0x2842210c3d907b6 0x123c02e4ebf8b76 0x2c4216ec2dd0dee) (w 0x138a247cebb070a 0x3ae2588c1e71d4a 0x18946d74ea588c2 0x13f46d7c78f0e2a)) (q (w 0x36ba282c4d50a0a 0x14142c0850109f6 0x64c2028ea509aa 0x21c588855d1cc6) (w 0xbd4247816d04ee 0x10840f38ebf12fe 0xf341ec8ebb1d7a 0x3adc1c283d707b6)))))) (q (q (q (q (q (w 0x108a0b6c5a90b72 0xd2c10383091d7e 0x5b61c2816d03c6 0x5ca210c23904f1) (w 0x1bd433c442384d6 0xa046fd8b10891f 0xf641ed8eb7070a 0x9cc0be4505841e)) (q (w 0x27c65e4273883e 0x9cc10782810a0a 0xa62139c38502da 0x139404382f50842) (w 0x1cdc18f8d3d09c6 0xf6c1e683d903d6 0xe141a5834707ae 0x370a1e6c16d1d6e))) (q (q (w 0xf340b6838504d6 0x11840438b2087af 0xc7c6ef857f085a 0x3adc1c283450e6e) (w 0xf3410781e702da 0x9dc6e1441f87ae 0xf341eb841f04e6 0x1b3a0b6c16d070a)) (q (w 0x1c743248645054a 0x4bc098811c84e7 0xddc1b14277825a 0x28dc45d43cd8806) (w 0x107e18d8e4687af 0x6bc16c82b71ccd 0x10860e28abf035a 0xd541a980470269)))) (q (q (q (w 0x15c02d859a89c7 0x134028859a89cb 0x19162298e4a8a0b 0x11da4bfc7590ee5) (w 0xc4451e4b1190de 0x36be39985809643 0x370e31784ed0c59 0x2f82541c95d1505)) (q (w 0x257447a4be192ba 0x2e3e4ae8b8e91eb 0x1261ec95d1879 0x25743d2400592ba) (w 0x2b5e4ae8ad68f4b 0x2f1a3d8c95d0f61 0x25743d64bc792ba 0x20764ae881c8f5b))) (q (q (w 0x206240fc95d103d 0x25743d5481992ba 0x1ee64ae87b88f57 0x33724adc95d12b5) (w 0x25746514cdd92ba 0x21264ae88489947 0x3532564c95d1591 0x25741794d4d92ba)) (q (w 0xa3e4ae828e85e7 0x33ca090c95d0241 0x25746874cf392ba 0xc164ae83049a1f) (w 0x36225acc95d16b1 0x25744784d8992ba 0x25764ae8e6091e3 0x27aa6fdc6af1d09))))) (q (q (q (q (w 0x24a2723c92f0b52 0x24a672385a70b76 0x134a723c4530989 0x20141194e4b9b86) (w 0x19863308e618f5a 0x3a4c40bc8171151 0x345e34b8d169ccf 0x23a2752c6a91691)) (q (w 0x144c23686ed178e 0x2b22474ca210b0e 0x2eda75bcced05da 0x14d448d4eb98226) (w 0x149c0704ebb93a2 0xace36c82b30e2a 0x1c5275ec6fd0e29 0x1f0a75fc2b50556))) (q (q (w 0x1fe03f87c3987a 0x3b0610187ad0ff9 0x3b0e35c85ad1d09 0x365a762c5eb09b5) (w 0x4b472b4d978c6e 0x3400988889d8f 0x134a4f9c9f3002e 0x1242878ec98f62)) (q (w 0x18a4014844101d6 0x15bc2b585871462 0x242c54b889d1172 0x3b2e2a689071212) (w 0x1074766c3f11a99 0x119c2544ecf882e 0x39e45c34ed18a5a 0x39e611686e907fa)))) (q (q (q (w 0x15843a6814f0b39 0x6cc0dc81b49da7 0x3b560fb83368373 0x9ea76bc4fd0981) (w 0x6d276cc2810062 0x2f9215dc2bb0572 0x3b6e33c8be583d2 0x2a4263dc37318f5)) (q (w 0x13960a384e50a0a 0x3b02282c1490cdd 0x19be1998335004e 0x2aca325c32f0c95) (w 0xa541f44ab38f4a 0xdc45f14ec18522 0x904246867a9dbb 0x3ac08e4edf8e92))) (q (q (w 0x3b8616286ec823b 0xd8c1b38237173d 0x31e25cfc37f0e82 0xf146de4ee386e6) (w 0x3b9621b8ec89b7b 0x160a718c74b1c61 0x35ca773c4530b72 0x1c7c5d44ee98d36)) (q (w 0x3bb602884909dd7 0x19d2777c1f704cd 0x11da778c67700b6 0x37c242dcbf310b6) (w 0x5241b44df1891a 0x3bd61138b869de7 0x3bde09781311d91 0x2b026cac73f1b29)))))))))) (q (q (q (q (w 0x3bd419983fb0552 0x2c245238ae5061e 0x202c51b86471012 0x2b06342863703ee) (w 0x4b42c64ef984c2 0x2c463d88b109df7 0x1e8a6a2c81f1a89 0x27ca3d1c36d08ca)) (q (w 0x39643294efd9ae6 0x4bc2c44e598caa 0x183e307876e9dff 0x255a1bcc3791949) (w 0x36b42c64957825a 0x3c0e0eb81749e03 0x3c1618d83731ab9 0x3c1e5368c2d06a5))) (q (q (w 0x802633cc670b01 0xaa43234201804e 0xf0c40f4f098546 0x28d45104f0b877a) (w 0x1052786ca4114da 0x7dc77c4f0f954a 0x2e3a77cc685044e 0x356a788c3110626)) (q (w 0x1ba440c4f1380f6 0x3c5e21d8b889e2b 0xdb23ebc7a50fad 0x314278cc3ef0246) (w 0x1f0c03e4c5188d6 0x1f0e67d835280fb 0x5d267dc07b04cd 0x2aca653c59f194e)))) (q (q (w 0x16c6fa4f1b820e 0x29045848c509beb 0x3c76197841c98a3 0x31f242ec68710b9) (w 0x1de278fcb9d0f82 0xfdc6d68a61128a 0x110c5b54945825a 0x1e4450a4f218ae2)) (q (w 0x8c43d68804942b 0x29843328b689e47 0xfdc4a28dad1e02 0xa2420e4f25825a) (w 0x1e4f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,8412530502476195242009),(22,20737433692),(23,544758906216522944908151144581),(34,6493974569610130817159),(62,178283313818643190094904737796),(63,178283314408939000453610389508),(80,257522660409570156879196528648),(84,13023869716791220813832),(97,38884340957047103400135936313234882695),(104,571993285661066193087746924678),(105,1589821251701587988),(107,9150557956290641444996),(113,936844940499099788),(119,12544200348019135275027),(120,126033542186047456325828627),(123,100067639189659),(142,163423802254450953630540414980),(144,207993875794555024665588318212),(182,8265100717857529208985),(203,549711270910478341008260219022),(205,1860056469454905366),(211,1121523314164293729),(220,1004423675800428684),(239,23624130657),(240,3837359656632179630088),(241,103366442524835),(242,436893145997934600),(256,10773132750418941878293),(257,10773348923201055662084),(258,10773348927599706152964),(266,1031445275444158597),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(280,7261830578286269596025549368918022),(281,10847144907794660253702),(282,10847144912193109417990),(292,819750800968704134),(293,1035923583082487942),(294,1035927981531652230),(296,609136625549340423124380074134),(299,2941239),(300,89464237222577360865640473),(310,833265998501306502),(313,110025384135141628253405252),(315,215421516141055859897210675204),(324,21542740060),(327,32038784983802034472189980),(331,2398355985748044693540),(339,10367538587771379154952),(345,5132024096773881398442093855252616),(349,1067474069577007261),(366,4848065412375731341483195644313735),(377,32038895664264827462058000),(378,8633945523490613698722),(381,8633945523490613641361),(383,1040432680737775752),(386,14647012062339038109700),(396,14757656497436332810258),(403,71333560125763489279221905),(408,11363464595622852853780),(413,1261037034399662085),(423,579421832775745762476176982148),(432,9224480046622218576019),(433,855785096552431766),(437,2892073),(439,1117010918041362486),(444,7969961819877565268121),(445,193520556744733),(467,126035017979635242799349786),(470,9298023808193998979227),(472,549711270947254737214635131022),(474,1121523864994226360),(475,1108009767241474203),(485,1121514519011147972),(486,869295344739205270),(487,8633945525139679756445),(490,9335106447525364908189),(491,1032535084037082625523725967380),(494,9187586560124268388536),(501,1121506819476553881),(511,115464148397858562643484718),(514,1053948428495978658),(521,67),(524,3579028674008131797040),(527,103366375415977),(528,4746633559128831132592460893724822),(529,55616823453961714083766422),(533,224307217989731),(534,887298196832829572),(535,896305396087570564),(536,950348591616016516),(537,124804368744580),(546,11953868506667541897220),(547,11953940561512800755716),(548,11953940565911115702276),(559,954875284611965060),(560,1026932878649892996),(561,1026937276964839556),(570,12027664488512367419398),(571,12027736546106405347334),(572,12027736550504854511622),(583,1044962120431952038),(584,963883583378350214),(585,1035941177416278150),(586,1035945575865442438),(614,1513259508011958288),(616,2398355985748178911254),(617,15053020595190753755202),(619,923326993851793540),(621,436899747094741012),(622,932334193106534532),(624,1134992874514653269),(625,767606847874518221259964350482),(626,67103352950436192794558599),(627,119860593524899),(631,16711975012),(633,59488956659663841706005026728650768388),(636,126034501605920164077404172),(642,8191327264458348617881),(658,1040457421293019305),(667,31133566403654604560826376),(683,11363649242107861958661),(690,981902380739747986),(694,12544200349122673803284),(697,227806659927749087301724176396),(699,945853788819996819),(717,999917878962077846),(720,1148536666665328775),(734,119303454654488),(736,3416349),(746,1585320401255923739),(747,1531274456948449348),(752,9187586561773334241433),(775,5132068671078403787905528015323292),(779,68010194893611054185111712),(796,1121500773102297223),(798,15436906723),(800,2398355985746165415956),(802,65289853509024612403519621),(805,881445952805698018997334089749),(807,1049450876786745509),(816,2251607453362558651177463149805572),(823,51177306242105847302383458256748167174),(824,16711843924),(828,1071984270166769830),(830,1031423831812808851),(865,1135037413527748780),(866,1144045712428294318),(867,8560262142083443769477),(868,1144052860663341242),(870,200118431940652),(871,200118431744044),(880,71637304344289428509073540),(881,1121500773102297238),(886,1648378493358686254),(887,1765480330611507246),(894,1144045712428351662),(913,89464348038143194538647559),(929,1148545463832068262),(936,15385021453372368724036),(946,118211795779737),(957,945894393560854487196821405758),(962,16711581748),(964,1032256),(966,2941271),(976,26297162157928486757777430),(977,846825343151766333608108015703),(978,1769950938648330244),(979,9187523500931043066009),(980,15975263202941212065817),(981,1751958533056086060),(982,1823994134176776196),(983,3318039),(984,1842008532686258180),(985,945855437886111891),(986,136901614051380),(987,89464237222577360865640456),(988,1769972931565568044),(989,1121523314298650777),(990,828762947488784520),(991,3547445),(992,2941225),(993,886458763716739087169086742566),(995,609136625549358428175966994566),(996,3318031),(997,89464348038150891455676424),(998,3547409),(999,1819515279198765102),(1001,2031809),(1002,3186967),(1003,25994340200031293565616132),(1004,3252503),(1006,70125667467949770584162437),(1007,3350807),(1010,1261048030589820950),(1012,3514649),(1013,3547417),(1014,3186971),(1017,3137877),(1019,3514653),(1020,3547421),(1023,3350821),(1025,3252519),(1027,3350823),(1030,3547433),(1031,990912327162527901),(1033,3547447),(1034,14499618272979467206722),(1035,12876304794493026664514),(1036,1783483730447679532),(1037,14942340130748496445506),(1038,1819512527466643500),(1039,1842030525603495980),(1042,1176501089039917271056484411686916),(1043,11252991316006586122306),(1044,1724945734069534770),(1046,1441187618913329169),(1047,3449141),(1050,247610980104290664207699984388),(1051,2924855),(1053,3394583760612538630164),(1056,1950092727203282982),(1057,3187007),(1058,194072326029374),(1059,8560262140434175893637),(1060,63473212927219888730776961222961381420),(1061,3187015),(1062,756685010740740136),(1066,2287643984011888607240),(1068,3547457),(1069,2150187984958800258232302042628102),(1070,255046176864326375480163336233),(1071,2150183033198643116711202311913476),(1072,3285317),(1073,3318085),(1075,3252585),(1077,3318087),(1078,3318109),(1082,3449161),(1083,16913473600),(1084,136893560250423),(1086,981901280825409620),(1087,864771401797632064),(1088,9187586561773535666329),(1089,138548264091780),(1090,963850593599782998),(1091,819735405523927094),(1092,1008886589873487968),(1095,2793793),(1096,3449173),(1098,3514709),(1100,31133566489239492302766102),(1102,3449175),(1104,228702781161532),(1106,106115154387079),(1109,70730683699002957085638806),(1111,9187509997278986576008),(1116,3514721),(1117,881506399244266231986032812052),(1119,107598382910851808959569961),(1121,126034501659974905484714052),(1122,3481957),(1125,7969898764533436194949),(1127,3449191),(1128,3481959),(1132,126034354072493372836585513),(1140,6936858933434754810856320230637572),(1141,1134992872366907445),(1144,51177427936563469212387987540404125700),(1145,1860053722890649650),(1146,51177427936563469212387987541813526534),(1147,8449581680390435315848),(1148,1031448024021803144),(1149,1139534415280120018),(1150,8412544059460740776073),(1151,136354073264332),(1152,1116993323170717828),(1153,9076626847213795205143),(1154,8560329705973257527462),(1163,574473094970082798742581878982),(1166,101709120864280),(1169,14094852773213029195798),(1171,119302649348120),(1172,119311306506264),(1173,31133566511758590756929609),(1177,8560329705973257527465),(1181,1544768760739938326),(1183,69823657410009289765077124),(1186,4685968438514355200025),(1189,1396149423549374502),(1190,76170776109299692654108828),(1191,8523395679932774949014),(1192,1031425481885687955),(1194,9076770979996205965513),(1195,4685864843627626627097),(1197,119998505561551667107905540),(1198,15089819494550180372486),(1200,1585320401322975249),(1203,101715093651496),(1205,100617462030469),(1215,210015244632155),(1216,76169411045734638519992476),(1221,8117540287060575830148),(1228,4685864854623212724246),(1229,571991241496387622),(1232,136903627808964),(1234,70125667467947571359654023),(1237,990895282853224595),(1239,170982581846078),(1240,2398346974700297912356),(1241,31435650392705809278091272),(1242,1860034478551121942),(1244,70126147119328882568274118),(1246,136349240836228),(1248,41210692803473677302574517615045353624),(1249,574473094970082794893887996036),(1250,8117490733720645378193),(1251,2398355982998929981462),(1253,1040432681274720431),(1259,5571488720744643805239),(1261,8560262138234951311495),(1262,1040449722765156487),(1265,16711860310),(1268,981902380337037398),(1273,1008926177124515936),(1276,140204444541154),(1278,8412665660499171803277),(1279,99135754568056224505602065),(1290,2040043),(1291,886461786031288140784655122479),(1292,15237582597775054790694),(1296,1540287703248683081),(1297,1540287703248683087),(1298,626473226892776360596723966005),(1299,8560320698774472663204),(1300,2892057),(1301,18858385500),(1302,8523251547150365401238),(1303,846777897163497605),(1304,188022327517206),(1305,779213455983091866),(1306,210015244410942),(1307,3416421),(1308,154487222747158),(1309,391851652166107144),(1310,11363577188362316300313),(1311,11363577188362450542617),(1312,3383639),(1313,2810185),(1314,3800421132487614603286),(1315,3383607),(1316,2547993),(1317,2287643992258225815572),(1318,3136225745947647483926),(1319,923346238124040346),(1320,28318010464902690997973752619012672195767316824068),(1321,131401304367238),(1322,1071984270166614182),(1323,1261055728110739476),(1324,2810137),(1325,154487222845462),(1326,1589840491611349014),(1327,1544804495337644054),(1328,188022327238678),(1329,138003475005653),(1330,1396149973036736534),(1331,1531274456680013844),(1332,1148536666665402518),(1333,1148536666665402521),(1334,3383679),(1335,972894631594893445),(1336,11363568183911840456729),(1337,981885336094474395),(1338,1261038134985170951),(1339,7969862735735947444360),(1340,13208364209916567396422),(1341,1265544484197122068),(1342,119307279958088),(1343,2531613),(1344,227799103071384261606796066828),(1345,945824577910286286125187735596),(1346,2892119),(1347,21103746043025664075431042373938323519),(1348,3137889),(1349,572017632325795902),(1350,1544781406935744532),(1351,101716973527080),(1352,64987179143083960426365063),(1353,2548021),(1354,13134550210373355077668),(1355,3416405),(1356,2892117),(1357,9335097462319832801481),(1358,188572754477136),(1359,436899747228958790),(1360,2892097),(1361,21542740048),(1362,2629941),(1363,8523368657784919367830),(1364,1139528917520589001),(1365,999917878962102407),(1366,1720444884831707191),(1367,8117490718327281238161),(1368,3137857),(1369,19949268380100378662846468),(1370,2629943),(1371,7010469897823791005838),(1372,1445688469291827220),(1373,75867068878839691840135330),(1374,990910679573176521),(1375,8191061518541202309262),(1376,89767428043307229095829545),(1377,11363577185613537116185),(1378,16711680064),(1379,27649646672),(1380,262470492037476332793191841836),(1381,103366442524819),(1382,1121531560635736217),(1383,7933005284632488460420),(1384,120960709206169),(1385,38387195193895315315286057),(1386,564567155771016743521914978461),(1387,262468981064678267941168398340),(1388,995412079304810661),(1389,972863841443577991),(1390,1139529467276443805),(1391,1044961022799618212),(1392,8560262140434176327816),(1393,1053947328648847525),(1394,3416373),(1395,101716168220726),(1396,436896997980028950),(1397,2793781),(1398,1535756613347213332),(1399,25692699239112873404039188),(1400,25692699239113973116993556),(1401,119307279974472),(1402,267426484283635822124312592404),(1403,257522057164249056065618214932),(1404,3579082728199984545812),(1405,9076770979996205916295),(1406,1139511873076895901),(1407,7010591510958125162646),(1408,3394583752915957219336),(1409,9076770979995400429718),(1410,1044936279962443912),(1411,1013428677844189334),(1412,3383655),(1413,210015244476478),(1414,950360688727212182),(1415,9335052421375286984858),(1416,252563344724350999821138575364),(1417,15384967400829514850324),(1418,1121500773102272665),(1419,7674624745369370738828),(1420,8560118007651766665352),(1421,14094852773211485487126),(1422,7932928714643804045462),(1423,1607835650211070020),(1424,11363577188362718978073),(1425,4685765761687045423142),(1426,1860016886029533206),(1427,1031445275242733721),(1428,16711745608),(1429,2039872),(1430,972894631259349149),(1431,11437445232199360462895),(1432,120960776314949),(1433,972888030699503761),(1434,65289410679057909309161617),(1435,8781695141208057897161),(1436,118761685950660),(1437,9076843046387410083975),(1438,11437553318590417354790),(1439,226503757905980),(1440,2629929),(1441,9371954918370892693659),(1442,628941247698974383220416757902),(1443,11437445226701466550279),(1444,8560320698775009566884),(1445,9076816018191502762162),(1446,8560262140434176311432),(1447,8560262144832491298952),(1448,13208332683068834390054),(1449,16711352344),(1450,1387154318989631508),(1451,3579051193653321211912),(1452,3456759802610970293228846808983953707041439748),(1453,9187311814706059346072),(1454,3137879),(1455,3837359660480806289416),(1456,2398355975300804935697),(1457,3837359660480806305800),(1458,163279154610184),(1459,3137847),(1460,4686022467965317169190),(1461,3813571725787947113133496344362408688987717636),(1462,2810165),(1463,9335106447525834768546),(1464,3449129),(1465,108211847831768195333365839),(1466,70728949664524332602507421),(1467,7674638264415596716168),(1468,1387141674270367780),(1469,238048629997616),(1470,101167352160420),(1471,139102919516317),(1472,27649646684),(1473,9335097462319832735940),(1474,1441221704109449264),(1475,1396149973036736550),(1476,107598235332395619655786537),(1477,572024229395660862),(1478,628940642424331266672850813070),(1479,2150190453584585897409895756611588),(1480,1441187618913361937),(1481,74357571811289139212730518),(1482,9224412492627606724791),(1483,3514711),(1484,2810167),(1485,75263749797780331420778661),(1486,89464348029142593159110694),(1487,616564868735153834017265303702),(1488,11437553318590417379366),(1489,9335160511064878760114),(1490,12544222866021097578525),(1491,1387199398496583700),(1492,107598124629397786098835497),(1493,194068164886588),(1494,436899745752399932),(1495,22884917340),(1496,1044961022799618244),(1497,188022327517254),(1498,3137895),(1499,2398355985748044693524),(1500,23019135068),(1501,3210102794234831880214),(1502,1121523316177813670),(1503,3514697),(1504,972895730301067411),(1505,1108005919353659542),(1506,12544240884268099321929),(1507,1787965337157812228),(1508,414379000178720788),(1509,1531274456545517588),(1510,3449113),(1511,436899743067701256),(1512,1531277205727518788),(1513,193520556646417),(1514,8191210155471317213334),(1515,1261030437330010129),(1516,9076816018191838306482),(1517,226501073223688),(1518,1955580071587468181512),(1519,1062977067220328529),(1520,314470321470415540720478142508),(1521,846777897297813668),(1522,8634116660276118233255),(1523,107598235323386769858469924),(1524,136901480063140),(1525,767607451451952784539962777622),(1526,136901278285876),(1527,886458763938104537795170590758),(1528,99135754459968184181399577),(1529,14610298737421724516418),(1530,1117010917370028164),(1531,8633927506343123763357),(1532,2629913),(1533,31435650392705809278091332),(1534,17047691390),(1535,2039934),(1536,9224371956933029675165),(1537,176473294159892),(1538,3481897),(1539,1139538264443338916),(1540,2531609),(1541,1950105370647273477),(1542,1040453574143418569),(1543,67102983767830900373586054),(1544,15384967400829044949012),(1545,101167217918125),(1546,11363577184513824161817),(1547,3481929),(1548,8523368657784785150088),(1549,31433842382078812268691464),(1550,1860056469454905382),(1551,8523368657784315240595),(1552,8117414157133615865989),(1553,1878051627853185044),(1554,3579082725447514095624),(1555,1261023840260128773),(1556,9335097462319832473764),(1557,1531332180906229780),(1558,210015244238899),(1559,136903963369685),(1560,14508622639546173006970888),(1561,136354073288905),(1562,3791270980257251462960290220463081835398078470),(1563,1265558230038773780),(1564,188029843726418),(1565,12544222866021097775172),(1566,1751936540138848260),(1567,1261048029516038149),(1568,9187586561773334503608),(1569,2810153),(1570,414379000178327572),(1571,8560320698775009263749),(1572,257522661627167870579594543126),(1573,9076694401758298259591),(1574,8117414164280978440349),(1575,4685909890619486216217),(1576,15237479035876024066086),(1577,12654934849062871531528),(1578,8781695141208258961583),(1579,1121523315238314168),(1580,65288783476258500376731781),(1581,2924825),(1582,1121523316177961144),(1583,8781474434586324025489),(1584,9076653869361651925015),(1585,1139534415280120004),(1586,9224227824150620029085),(1587,881479806750528348836185522212),(1588,1022420481855627428),(1589,124806919266468),(1590,2031680),(1591,9408911461862038323366),(1592,1040457422434017446),(1593,99135754491495030840434705),(1594,8191210148874247389329),(1595,8412688192243150422148),(1596,1031425481885761669),(1597,9076622342514455814294),(1598,13208364209916567396390),(1599,70126220906302428157116551),(1600,9076816013242291151026),(1601,8191183131675536392342),(1602,8117414159882596360325),(1603,1139540462862303419),(1604,1116971876787560489),(1605,65289853477490068022427795),(1606,1121518367436087446),(1607,1044961022799618249),(1608,9076870068535266418886),(1609,972894631594369157),(1610,972878686864015513),(1611,1130533264211607716),(1612,1135032463845400645),(1613,125355601207437),(1614,118209446625427),(1615,118209647976595),(1616,31060567259791251540050830394205915729809016954901),(1617,25994340335139282386731012),(1618,7969961814929762943129),(1619,40878426359450087458638502489129951382),(1620,1044961021390258340),(1621,188024743452694),(1622,572010485097603134),(1623,193520556793941),(1624,1396149973036507155),(1625,4685909894469320687636),(1626,1139547059999326365),(1627,193520556793885),(1628,887303695062114436),(1629,108202698242201285109932073),(1630,1026939476592099475),(1631,227057674862654),(1632,136354408882380),(1633,9335169512216416821431),(1634,14942159953224739758086),(1635,981897982156210240),(1636,14094708658021262041135),(1637,436899747228958742),(1638,62871559003799854209179781),(1639,53199119357155448965890183),(1640,990910129817403593),(1641,120960709206217),(1642,564567156693471051244406833309),(1643,972895730905170070),(1644,136353871487108),(1645,1720444884831576111),(1646,6896281739058667973788143892611076),(1647,210015244132399),(1648,74960485212607560323203224),(1649,572017630178164784),(1650,4021795574921199894572),(1651,76170591772475986719899784),(1652,4021795574921199894577),(1653,13135149190774271000644),(1654,262470492148165809933201719312),(1655,74357129233564152391721113),(1656,200118431744049),(1657,25390246441303524251942918),(1658,1121531562649387192),(1659,63778253305456582278062212),(1660,10293760624173689438274),(1661,89464347903039054343864345),(1662,1135025315879510148),(1663,4990042280206309504225034221305990),(1664,13208337187768711176199),(1665,12618036865012607426579),(1666,1261054627659587589),(1667,13134568226422474448964),(1668,980480551227314684194674253890),(1669,968378385771675814),(1670,4021809092317285990449),(1671,4021732513529488326700),(1672,25636626539),(1673,609136020532996765652469596294),(1674,107598235323386772811522116),(1675,9076870067985376272585),(1676,13208337187768912502791),(1677,120960709206212),(1678,14094897809210108289103),(1679,108312969494662),(1680,1261048030589820948),(1681,75264118746180302954217619),(1682,1108012515215138985),(1683,89464347758918367367462917),(1684,120960709206085),(1685,1878047779361161236),(1686,1040449725718405270),(1687,169876224393236),(1688,4706083592785844862203511947985028),(1689,14094897809208564785231),(1690,210019539738746),(1691,1783486482179801134),(1692,995348849801969686),(1693,1720444884026376251),(1694,76170591758970140204089500),(1695,932341890627543180),(1696,127008023109777),(1697,8560320682280388829348),(1698,33551602663459632861003820),(1699,76471494859125663271723153),(1700,9334908288592877338781),(1701,194065480204296),(1702,14905446628855839596585),(1703,9076843046387410460847),(1704,136350247657488),(1705,572024227247931452),(1706,74961075566961964667256977),(1707,16711598134),(1708,70730573144651400432124101),(1709,31434469665959508711882760),(1710,8412544059460740776068),(1711,2089208),(1712,7969961829224622252167),(1713,4686022469615054446621),(1714,579424855201029313284707827912),(1715,9335178527112722612397),(1716,120960977641668),(1717,1044961022799421613),(1718,544758604907153010366953889800),(1719,227054990303254),(1720,237503035424830),(1721,9187550532977523703905),(1722,1121496924476006553),(1723,1062977070912282788),(1724,6789122479188201316485),(1725,1121526065091354820),(1726,9076770979996407218326),(1727,6896645738466578936405230789238866),(1728,1540287703248609302),(1729,855785096552300583),(1730,1121527164602982497),(1731,4021795574921199894565),(1732,56826646978078644729682147108987281412),(1733,33249297426094277419122710),(1734,12654934865557425012774),(1735,75264192600710592740270276),(1736,990910679573217349),(1737,9187586561773468721336),(1738,1121522215726686392),(1739,257522661737839327822798422036),(1740,7969961830873688367239),(1741,12544240884268099248148),(1742,436899747497435158),(1743,12617964804669589348377),(1744,9224480049372071608498),(1745,1878051627853299780),(1746,7969822195093433688197),(1747,887312493034512518),(1748,66498779337639293068157062),(1749,12544222866020157857817),(1750,1544804495538970646),(1751,124809335447748),(1752,227054990278726),(1753,990910679573143685),(1754,74357719601440902302261449),(1755,1031427681110368425),(1756,1031427680908943513),(1757,140202162692249),(1758,11363577191111095369757),(1759,8523368657784919343254),(1760,70126147164355531113824388),(1761,23623114829),(1762,7969898764534040174742),(1763,1031445275242807429),(1764,1031443076219551945),(1765,70126220906306276448305288),(1766,9335178530960543547549),(1767,13134550210372281212969),(1768,2924853),(1769,9076770979996205965462),(1770,1031441426146336915),(1771,27807507699143586152136724),(1772,36875853429412795251048468),(1773,238048629981232),(1774,828755250437603473),(1775,118761551708365),(1776,8560118005452541927560),(1777,1441187619047546897),(1778,9187518998432538239112),(1779,15680200877151237996552),(1780,1950087779065298964),(1781,999917878962151559),(1782,8560050449808729710728),(1783,616564870247980526487073112232),(1784,9076838537839242788999),(1785,574473397570472581674774593668),(1786,9076770979996205637767),(1787,1261048029516054545),(1788,13245334237813953413158),(1789,1121522215793647785),(1790,74357129229057803783684231),(1791,1139528917520195737),(1792,8560262141533687939208),(1793,4706083593994918282795631124742276),(1794,120411020501147),(1795,1040457422433755271),(1796,1121523865061089433),(1797,968373436022988947),(1798,120960776315027),(1799,1040449724912705683),(1800,1044962122512498852),(1801,11437553318590417354774),(1802,9187586561223779877033),(1803,2695489),(1804,9224493560170953719986),(1805,616564870247994037285955223720),(1806,564565947324812474809859645590),(1807,7563957791726800871560),(1808,9076622340864584368191),(1809,9076798003793396162710),(1810,1062977070777917636),(1811,70126147096801536703266948),(1812,65289410679057909309161607),(1813,1044961020786090148),(1814,7932955736241568268438),(1815,1076487869660152004),(1816,8523224525002509721750),(1817,7969880750134456926341),(1818,1121523864859762841),(1819,1387207095547764756),(1820,1121522214787014809),(1821,1076487869660151972),(1822,1117003217700716560),(1823,65289410679062857581273238),(1824,810740302977540228),(1825,1044961022799356068),(1826,1148518522240155798),(1827,70125667490465569496432773),(1828,125906363785385),(1829,123323420585954960200024130),(1830,257522057164172478927826354196),(1831,1121522215726538905),(1832,8449455565305607004329),(1833,1540287703248707663),(1834,8523251547150365376678),(1835,391859898503315476),(1836,71335183677961894102401192),(1837,8560118008751278293128),(1838,12027736547755672788998),(1839,626468995135826796303411855517),(1840,252559716987521837668862312452),(1841,959366236768223379),(1842,1860034479021023257),(1843,2150165702038314504837535380291612),(1844,115465033918148489312133142),(1845,5571380636553080021030),(1846,1121513419298078873),(1847,107598235323386772274618404),(1848,1261030437329993745),(1849,116010826244260),(1850,9335097462319832539309),(1851,125908511531209),(1852,4686022490505305563183),(1853,135802035544228),(1854,9076798001593970114583),(1855,1076477972109123718),(1856,4990047236500344315685013342699654),(1857,1031445275242807497),(1858,1121523865061089449),(1859,1950091627557437476),(1860,5030592243528567713127237730640022),(1861,138003474981060),(1862,945858738031607955),(1863,7674633757517434462344),(1864,7969898756287098986646),(1865,12839352759550854438940),(1866,945892588104301574292467490895),(1867,9224227824150620070045),(1868,1391662868097286164),(1869,10921089541962360733732),(1870,954875284611965093),(1871,9150490364358582894632),(1872,7564052382712339865754),(1873,123314344747336099095494722),(1874,1031448573777617060),(1875,108202919607636519910301769),(1876,108202919607636520111628361),(1877,1540278906819649555),(1878,8523368650087532626056),(1879,12618036865013211799574),(1880,1396163716931960851),(1881,5030592243528567699616438848528534),(1882,7969961814928219381907),(1883,144294679032498808326202026140991415001134),(1884,25692072022796618007199769),(1885,1135017066924613713),(1886,628944875140655635248625090734),(1887,1071984268623061157),(1888,864795044384989340),(1889,1121514518205620393),(1890,436899197338927124),(1891,391859900516605972),(1892,262470492037476332790507159556),(1893,7768425352015874300990411751727170),(1894,122105418783589787157012521),(1895,122113314174702019414515753),(1896,99135754568063921825587268),(1897,999917878961954963),(1898,11363649242107862130708),(1899,66801121450496542247518344),(1900,8560118009301034123397),(1901,589330189420618157237992784041),(1902,846777347407683748),(1903,8560329705974398263431),(1904,1648378493358686257),(1905,8449433044008532385925),(1906,17614096571487847391846150224063021060),(1907,990909029500002437),(1908,1121527164602957921),(1909,107598124516805045628854313),(1910,963883583378350217),(1911,89464348029142593159110664),(1912,9076870068535266394247),(1913,74356870835014338048475289),(1914,11437445230550093045801),(1915,2150158273491163044391432973639684),(1916,38387195256937462955900969),(1917,1540278906014588953),(1918,5050909320894186727920939218616524),(1919,1540278906819895315),(1920,4685864846377076842518),(1921,7969700589106730508424),(1922,8412539555860442194052),(1923,15238406790591724052518),(1924,13134550210374361653293),(1925,15089914069593136472110),(1926,15237582618667453587518),(1927,1391648023146627120),(1928,2150190453584401461496005454520324),(1929,257513593465923043311625748505),(1930,119688342114800850189107244),(1931,881444743842984925567394422825),(1932,9076622340864583655447),(1933,1724168240718031684000146964660228),(1934,11806208970290171781141),(1935,272378244514577812723161440294),(1936,255945840795063414916773389475138302356661185565327366),(1937,487301631484059930168359232224634370834436),(1938,38387896242237056165011481),(1939,436899745752383536)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2713900,get4 s2713900 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2713900 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcca794ca750f59 0x7dc1994a939526 0x2861fb80a09e57 0x124a796c2570cd9) (w 0x10ec2b84f2f80aa 0x3cce092815e9e63 0x1dca79ac31506a5 0x10ec5894f378dce)) (q (w 0x154c2c34f398226 0x19aa79ec46b1e77 0x1eb46a64f3f971e 0x7cc17482669e83) (w 0xc8c0a585769e87 0x19227a2c55d0aef 0x18c27a3c1f90886 0x3d2629884b109e2))) (q (q (w 0x14c421c8d150c61 0x19c3d288229e97 0x34ea7a6c2f100e2 0x3bc6514f4f87e6) (w 0x20641128bc69ea3 0x49c09587b09ea7 0x3d5e2f786309eab 0x8cc7acc7b91001)) (q (w 0xfe41f9881c9eb7 0x3d7e10f83589ebb 0x33927b0c29d0665 0x1c5c3344f63995e) (w 0x3d9e0988bc69ecb 0x3da616382cd0cd1 0x1f6e27180050fb5 0x2b227b5c03308bd)))) (q (q (q (w 0x14ac2604f6d8a5e 0x2a5621d8a948983 0x2f1a748c5af1d21 0x28545084f6f8236) (w 0x28560f9881c9423 0x3dc6032812b02c1 0x15aa7b9c1310f61 0x23ca68ac4411a2a)) (q (w 0xa36360828d0632 0x2daa18cc5d311e5 0x29042a68005051a 0x14840608494851b) (w 0x161a2e9c4c301ca 0x29b43b946c19cba 0x123e122848e9eeb 0x98c13382c10469))) (q (q (w 0x3de67aa8ea29eef 0x1dca7bdc04b04c5 0x20627bec76f0eae 0xfdc3ba4f7f85d2) (w 0x98c10282649f03 0x8c24e8834840b 0x3e160c481c09f07 0xce27c3c2c70829)) (q (w 0x3e2e0fb8f89878a 0xaa619c82a90d9d 0xce27c6c8e50d9d 0x1f3a7c7c3c303f6) (w 0x22444147cf90d6 0xe141ec8ad49f23 0xf661b98afc870b 0x2b5621e84671d91))))) (q (q (q (q (w 0x23ca7c9c73506d9 0x7641c243a38746 0x1ec475143859286 0x3e5e123867a9f2b) (w 0x1c943ab8d3506cd 0x349e00f8d269a6b 0x20627bbc8011eed 0xf0c19c42e585ca)) (q (w 0x46c78d4f9983e2 0x1d642694f1b8826 0x1de43bb85131f37 0x3e7e2098ab29f3b) (w 0xaa445d4fa18092 0x7c452842a983ee 0x1727d1c1f7061e 0xe7c3bb4fa58182))) (q (q (w 0x143c3174fa78eb6 0x1d1e3a3836c9f53 0x196a172c2eb05c9 0x98a175c6d10d52) (w 0x206417282c100fa 0x2e3c1308413178e 0x3ac7cf407d8826 0x20643ae88f285cb)) (q (w 0x134c40382348ebb 0x20d27d5c46708d6 0x3eb62b7857109e2 0x2b5205fc2cb017d) (w 0x3dea165c43708da 0xfc1314ad58086 0x2b5656a858b008e 0x39027bdcbc711c1)))) (q (q (q (w 0xf0c20a4faf806a 0x23ce19588f29f63 0xf260f883c90671 0x3ece23680690959) (w 0x194a7dac72d0ca5 0x67c20b4fb78d26 0x3ede31d8fb69f73 0x30a14cca110531)) (q (w 0x284420240c39422 0x22ae50888aa880b 0xf525c9ca111725 0x28445fb43d59422) (w 0xf3e50883ce97ef 0x2dba571ca1115c5 0x28440064b6f9422 0xbee50882fa801b))) (q (q (w 0x5a009ca110025 0x28446b240179422 0x35665088d589acb 0xd3a5baca1116e9) (w 0x28446f7434f9422 0xbd650882f49bdf 0x397a70dca111c35 0x28442104e5f9422)) (q (w 0x2e7e5088b9e8843 0x2f9276dca111db5 0xc541d14a119422 0x2f9609c88828747) (w 0x20726c1cd8304c5 0x5c4434fbb87ea 0x1bd462f4fbd801a 0x1dba62fc24505fa)))))) (q (q (q (q (q (w 0x23f43de4fbf8db2 0x220a3dec3730636 0x1eb450a48fd802e 0x3f06232858a942b) (w 0x390a7e1ca971789 0x38aa721c6ab0416 0x191a715c6ab0416 0xec40e34fc58c6e)) (q (w 0x350a1d8c13f019a 0x38426a1c20f0d62 0x4c47e4e118d32 0xa7420a48fd801a) (w 0x20727e3c3330cde 0x196a7e4c3bd0786 0x11b42c54fcb8da2 0x7ac0f383468b17))) (q (q (w 0x3f3e31b86489f9b 0x243a2c5c1310b15 0x5e2487c1cb03a2 0x3722dfc09f0b7e) (w 0x6f41ea8fd185ee 0x6f605581ad036a 0xa627e9c0c501b9 0xa627eac2f90606)) (q (w 0x6bc0588fd78312 0x15c27ecc3d5036a 0x83c76e4fdb92ba 0x102420382989dbb) (w 0x3f7e72e862e9fbb 0x594317805f0981 0x3ace0e58eb28983 0x3f8611c80cb00b9)))) (q (q (q (w 0xf527f1c2bb0edd 0x2cc07381b505ee 0x118c2e94fe58a82 0x61c21045d3999a) (w 0x33360158fac8843 0x3f9e1e181fb0665 0x3fa633783bd1039 0x24ca7dec0131f79)) (q (w 0x3fae3528e310e6a 0x134a163c2c70465 0x32bc6e18f550a1e 0x3fb621381110c5e) (w 0x2bfe5b78fdd15fd 0x10827f7cfd50501 0xb2411944218272 0x3b9621e8ee49fe3))) (q (q (w 0x3fce08081110f61 0x1bb2210c0150841 0x18dc68a4ff5859a 0x1dda7fbca37152e) (w 0xc847f74ff98e2e 0x8fc7f58e310972 0x2f5414c4feb8d6e 0x336c20a4bd59fba)) (q (w 0x3f741ea8fe29fdf 0x1cb439a836d0812 0x3fee62985869fc7 0x25660f58e3112b1) (w 0x1de27fdc46b1ff5 0x3e727f8cb871fe2 0x1ec45e3881907fa 0x13c47d3802b0546))))) (q (q (q (q (w 0xc3c2b88337066a 0x5045c942a38826 0x5440a589bc9ffb 0x3abc3c68b509fff) (w 0x3a06740867aa003 0x43449750038d46 0x1e144c150059282 0x402621a84c2a00f)) (q (w 0x1922805c6af0ea9 0x161a806ca031932 0x2e5c45c8a311fda 0x3d42184fed8a9a) (w 0x34a807c63d0e72 0x34e2a6837b0be2 0x286c1a28c1315fd 0x25ac4af831b1ffe))) (q (q (w 0xc6c6098fdc95ff 0x8fc55d900ea023 0x404431c8365046e 0x39245f48345041a) (w 0x18e657f87410636 0x18e255dc79b13ed 0x7a45c946399f9a 0x1d0418d863906d2)) (q (w 0x1e2c50f463995fe 0x1ad417c8ed895ff 0x18e631c90069c93 0xc0c7f58eed0501) (w 0x1d5416d851f0532 0xd8c3518a551266 0x1d041b483210e6a 0x38fe2e18e3e9fd7)))) (q (q (q (w 0x403e1bf83711305 0x4fc4de46398c72 0x1bd433b50118272 0x40562fb88fea027) (w 0x367a80bc05f0959 0x8e41404d8d9b1a 0x232c808501985f2 0x189c49785bd03aa)) (q (w 0x1e5450d45bd939e 0x273c2de85bea037 0x16fe80d89f48b7b 0x27d280ec61b11fd) (w 0x56c2de501f8f2a 0x3acc51790108b7b 0x1e1c50e502187ca 0x17c42a68ccaa047))) (q (q (w 0x161431390211282 0x21c4de50258ace 0x28dc68a8f9ca04f 0x22cc38b87b1152e) (w 0x3b2c54f8777022e 0xfdc069837b195a 0x408c814c5f10a9a 0x2504812812f0262)) (q (w 0x159c2c286272042 0x40966d68a30a043 0x40b6096902ba046 0x104c2df9021125e) (w 0x269a810ca1b132a 0x4084636502f8f2e 0x20c66750218c72 0x1b443558654999f))))))) (q (q (q (q (q (q (w 0x40ce1078c6b2063 0x286a81ac3e50695 0x40cc500502ba056 0xb440e350339436) (w 0x30a66148298a06f 0x30a2810d0212065 0xb3c5b78e5118d2 0x221a614c27f0506)) (q (w 0x1e6c8104c698272 0x40ce31c89969ca3 0x220a72dc6b51cb5 0x396c81cc093010e) (w 0xd2c1a38bf7063e 0x72c211503b92c6 0x18d423281230cf6 0x227432485871462))) (q (q (w 0x2ab44838909146e 0x153439e879d1352 0x9da81ec6b503de 0x22646cb8ffb003e) (w 0x108c33c42778a9a 0x119409186e50396 0x29b42c38a310ef2 0x40341fb88c11482)) (q (w 0x40f43ce87171352 0x18fc64c854d0d6a 0x7bc13b8a0b03de 0x32644e884132076) (w 0x9de57f81990c7e 0x108e54b88b306f5 0x250c6cbc5f1178a 0x40cc4e889f704ee)))) (q (q (q (w 0x9de810854d1ca2 0xc7415c879d07d9 0x36e463583470caa 0xd2a1f6c20f0d5e) (w 0x9fc16783ed17ee 0x83c33e90390506 0x9dc4b18a030d5e 0x13547014277a042)) (q (w 0x2b326dcc49507db 0x16470e4e039cf6 0x8344e183ed092a 0x1cac39e88af1c06) (w 0x2b3404f85c30e4e 0x16142b382770d72 0x2c7c3244277a042 0x40843c8827687db))) (q (q (w 0x22be54c8bc484ef 0x2a661078b051851 0x3aa258fc21f04fd 0x1cf470a4c298f1a) (w 0xc544148d3a9c07 0x95c63e48298eb6 0x9de13b89309a77 0x41481481311995)) (q (w 0x9da70ac54d0be2 0xa6213bd0210f22 0xd141a5831d040e 0x409273dcbf71ca3) (w 0x40a643b900d825a 0x9dc8108639132e 0x333e1808cce84ef 0x9de810827715fd))))) (q (q (q (q (w 0x130c40384650461 0x2dcc21a852b1d46 0x234445885710c5e 0x226c44f8a41152e) (w 0x2bd40fe8ce48463 0x394c5b5844315ee 0x153476285ef0462 0x1e4413b41fd8c6e)) (q (w 0x409457f4231a042 0x40040f78b1e84ef 0x261244cc54d1132 0x8c44c187910462) (w 0x2bd63c889828463 0x269a58fcd5f1439 0x24bc09683832056 0xe2c4ca824f12ce))) (q (q (w 0x37b2729c6390462 0x37b612789191c7a 0x314a800c6791411 0x367a2c5c58b08da) (w 0x17c42a4c5398a6 0xa9e15381629b3f 0x25f4096902517d9 0x259c48f89830722)) (q (w 0x394c4bd824f0462 0x242c3bd42318c72 0x161c44f8b9711a2 0x2f1231cc4710dce) (w 0x21c219477b912a 0x1aac54c90310126 0x405248fc20f0cfa 0x113432d46058c0a)))) (q (q (q (w 0x405c44c497b8da6 0x305c2358a031932 0x15344e88eaf113e 0xa6450890129133) (w 0x28460ff8af092fb 0x7fc47883f91fdd 0x225c3df83391f1e 0x15c45898851120e)) (q (w 0x2f9609f8be497db 0x3faa729c6e50cf1 0x23cc4464fef847e 0x362a479c57115ee) (w 0x1e6c50d4d8b88e2 0x82c25e8b18a02b 0x115432d4b199c56 0x130a80bc6b10422))) (q (q (w 0x1540668013089a 0x3f1a74fc9bd1d3e 0x400a810c8590f7e 0x3f745cf5003847e) (w 0x31a609f8c68973f 0x226c01f8f1b1625 0x10ec51088991ff6 0x2266501854d092e)) (q (w 0x226478dce3f13a1 0x22661ca815b0396 0x10ba614cc291441 0x2b344e8502b9896) (w 0xf0c1de8be11852 0x17bc2f589431132 0x280c4df854d0be2 0x34a44cc741069a)))))) (q (q (q (q (q (w 0x15344954acd8232 0x27442e18dc49257 0x3fbc50588991256 0x161450f86b50282) (w 0x258c80a89f70462 0x1e2c50d83951406 0x119c5b148999436 0x3a8c75d805f1257)) (q (w 0x8c44ae8ddd02e6 0x2eca6eec497137e 0x242c52087b11f3a 0x2bc444a888d03fe) (w 0x15342f78ddd0ae2 0x4bc09183f7137e 0x250c0e590250262 0x40ce21d8231159a))) (q (q (w 0x18a416485311091 0x3f9c3bc8b0b1da2 0x29b460b88b3167a 0x224c54b88130f7e) (w 0x40cc5e28897111a 0xc3c4df854d0876 0x72c78d83f70462 0x409456681231286)) (q (w 0x280c80a89f7143e 0x22644cb8a1b072a 0x2bac6de48998462 0x2262575c30f174a) (w 0x395a44cca1b0f16 0x24c411881130246 0x2a345104dbd9132 0x3c82546c54d0876)))) (q (q (q (w 0x1f8c3f08a971482 0x17bc0fe805f02ca 0x4ac2a68ec5049e 0x7f611881131cae) (w 0x2a344e88f1b89b6 0x16147f786b51416 0x280c4df89630a9a 0x226449882310226)) (q (w 0xdfc1a6901513ee 0x265a546cdbd1436 0x8c40898a8d1d8e 0x2e7a44cc8991262) (w 0xb3c1264a8d9632 0x61c2b28e18849b 0x72c0e280f70316 0xa0c02f8ffa81ef))) (q (q (w 0xc0c715820b086a 0x2c661e18be0838b 0x258c35781c5173d 0x71671c89d106fe) (w 0x5040e28fef1415 0x258c44c854d0b0a 0x220a0e2ca1b06fe 0x6c6dec14b02a2)) (q (w 0x26fc2a68a2310be 0x282c7e085249e43 0x2a5c52085711e42 0x57c2f787e30fc2) (w 0x18fc2a681231076 0x258c54645258226 0x14943578e8506fe 0x171c08984971d8a))))) (q (q (q (q (w 0x159c74281c51262 0x1abc118854d0b0a 0x40544fb8a1b1132 0x9de0918276838b) (w 0x207c7728ea30ad5 0xf0c1de8b2f1616 0x40844098a971216 0x4c4451889b172e)) (q (w 0x3c045d98639025e 0xc3c127854d07ee 0x162a292c46b0462 0x15a40b98ddd00be) (w 0x8c457589430396 0x10d4695458b8a9a 0x1bfc3bc8d7b120e 0x1b942a68bff07ee))) (q (q (w 0x1e0407b4a8d9b0a 0x241a07bc77f0efa 0x1de42c584351b46 0x1bfc1fb8a8d1af6) (w 0x361437280f7143e 0x250c19485850ace 0x9dc1ca854d15d6 0x7144cb8a1b1132)) (q (w 0x3de118901513ee 0x3dc505852517fd 0x7144cb89bf0c7e 0x286c44c901513ee) (w 0x27c0e5817a81ef 0x9dc07b89d10b86 0x2bac4a18a1b072a 0x40544fb81c5132e)))) (q (q (q (w 0x3b1a07bc54d0462 0x3dc49882778226 0x26a411881c5132e 0x7162118ba481ef) (w 0x3de50d879d01ed 0xdb2211c6c10c51 0x1d04801458b8812 0x35bc446415182a2)) (q (w 0x1df60c581ac8d83 0x8c4089854d1e35 0x24cc25c82808eff 0x11c476444b9847e) (w 0x1194729447188e6 0x226680f80f68f03 0x2a366d290111d11 0x3a22695c79501ed))) (q (q (w 0x368e0a08d6f8396 0x2b344a085850ace 0x34ac1188da593ea 0x40940918d6e9bbb) (w 0x2b344a08ddd132a 0x27d411885850ace 0x34ae07b902f1a56 0x17f42b58c332011)) (q (w 0xac2b84d6f8bd2 0x2b9454b83371f5a 0x1b9433290009bbb 0x2ecc3bc821f08ca) (w 0x60c3f687fa9e37 0xf0c1de82030bd6 0x15bc001812f01e2 0x2a5c6ee8335066e)))))))) (q (q (q (q (q (q (q (w 0x1534575830f15ca 0x3dc695902281e3 0x394c5044183925e 0x2640f089188fdb) (w 0x72c21d817500be 0x48c2a68aeb1282 0x9d40ba41e1a04a 0x1494504863b2062)) (q (w 0x409409181e11402 0x17144e789bb01ee 0x16140e585670c4e 0x2b9c44c8aeb1282) (w 0x93c0c1891d125e 0x80a0f0c54d0462 0x80e19a83370786 0x408a292c5eb0595))) (q (q (w 0x28420f0c0f703c2 0x19946d84a118886 0x15ac3bc8ff1111a 0x1052695c54d1d96) (w 0x216451b86cf0c96 0x243448382850582 0x3a8c31c8ff11cc2 0x15345d08d2b0bde)) (q (w 0x257447283f7049e 0x409409887a51002 0xa1611881070236 0x15ac5d985ef1f39) (w 0x204c54b8b97121a 0x192e2a68839107e 0xa1458587f317a1 0x4c44ae83f70c96)))) (q (q (q (w 0x161a142c231204a 0x18e47ce8ff11732 0x93c2a684d31d96 0x15a46568d2b8462) (w 0x1e9440082850882 0x40941fb813112ba 0x26ec07b8787143a 0x24744978ae71132)) (q (w 0x46c083824f0306 0x24ec51842858462 0x18dc116875c9277 0x22cc1a98fe70846) (w 0x2a5c40987bf1482 0x108e1878897111a 0x2ecc3bc86651fe1 0x3a7a3aeca4114da))) (q (q (w 0x61c3128b8d1866 0x6bc28682bf0ebe 0x17a47518fe90ede 0x3f1c2b583bb0786) (w 0x1d74427882b111a 0x189c4dd864b1742 0x48c2a68aeb1282 0x1614187893b0262)) (q (w 0x192e50e8a010da2 0x22c4409875d1741 0x13ac3148e53917a 0x405c3258569106a) (w 0x93c3c386d1143a 0x257450086b1092e 0x4c43d288010f5a 0x26ec08d830f1276))))) (q (q (q (q (w 0x2bac4a081cb020e 0xfdc81144eb8a9a 0x3dc118828509d6 0xdf4127891d071e) (w 0x784497818315ce 0x20043ae42859132 0x7fc40987a51742 0x15c45788897111a)) (q (w 0x4bc09883f70a9a 0xb04671438fa04a 0x93c5d08e610dd6 0x2eca275c9bb07ee) (w 0x2a5c5cb890d0546 0x20e441f881315ca 0x134c695863909d6 0x1ec422083f70a9a))) (q (q (w 0xe3c22187a51002 0x26ec098824f0462 0x15ba151d025025e 0xa8c2f584238846) (w 0x110c3d88bc710de 0x8c4127854d071e 0x4c41fb84971376 0x2e82151d025025e)) (q (w 0x20e444d89071e36 0xfdc09882a301e2 0x1e1c35b8a1d204a 0x78424b89bb01ee) (w 0x24bc57382311132 0xa141278183123a 0x1c6c4798bec8307 0x1eb47ae41e18e3e)))) (q (q (q (w 0x3de2151c06b050b 0x15342b8856f0886 0x155c7bc862c89d7 0x225c54b87bf1166) (w 0x338a325c11309d6 0x37b4375875d85ce 0x3d741de81ef103a 0x44c7c78335182a)) (q (w 0x119426048f38d6e 0x29043f488b91766 0x8fc479882b1066 0x1eb435b81fd1412) (w 0x10d421d8443139e 0x17242a685710ade 0x159c0ad85850c4e 0x49c50e8ec7132a))) (q (q (w 0x1e1c72b864b0256 0x60c44c811301ee 0x2eca0fec2311376 0x290445984c19f52) (w 0x192c0fe888d152e 0x44c44c8e571376 0x105a0fec2310306 0x216451b86470656)) (q (w 0xa6c48689070d9e 0xdb41f78fdd185a 0x1dfc504874b047e 0x273c7aa86b711ca) (w 0x78421d84410886 0x4ac0fe830d0e3e 0x1e1c50e8e570246 0x257c4dd80f70a9a)))))) (q (q (q (q (q (w 0x44c44c8ec7132a 0x3dc81782310306 0x7f60898e5683c3 0x14ac25084c7139d) (w 0x2ecc317805f08ca 0x1fac52088b302ca 0x172444b888d152e 0x159c0ad85850c4e)) (q (w 0x1cd411b836c8eff 0x194c7ee8e5f0e4e 0x15bc21a85e91c56 0x1aac368877f0ae2) (w 0x2504089895f0a9a 0x48c500854d038a 0x7160fe812d132a 0x8c40c1889903c2))) (q (q (w 0x11cc3d0418381ee 0xc3c70941e1845e 0x2b340e5894083fb 0x23963068fe49133) (w 0x6d2479c3f11f75 0x2264744493b8776 0x2bc6809829895d7 0x3f741b687350642)) (q (w 0x333419c4d2b8e96 0x33365728a971626 0x3fba6f6c1ef1829 0x6f46344e2b86fe) (w 0x60a0dec099128e 0x10aa07bc0f70f22 0x10ec1c7442b8f62 0x3a8c21184d298d3)))) (q (q (q (w 0x1ec45e3844110d2 0x1534508838f0f4a 0x4094097813107ee 0x3a267658f9c8847) (w 0x13ca542ca851441 0x7d47d14e9f9612 0x78609881e09d8f 0x3b2e0fb843b15dd)) (q (w 0x161c2b785250ae1 0x20ac4198a41112a 0xe8c76345258a9a 0xe8e44b888d1026) (w 0xe8a576caed0add 0xcd419b81f50856 0xe8e18788970f7e 0x12421b5c36b04cd))) (q (q (w 0x149c5c6405580aa 0x18a2215c6fb0a46 0x17a426d48af915e 0x31ce29a8c729d8f) (w 0x2324460880d1d3d 0xc3c31b81f70c8e 0x39fe73f87c69d3f 0xaa65728a370551)) (q (w 0x3b2c78dc71f15ed 0x3b92765c1f70876 0xf2447a4ee5884a 0x3c860c38a3291eb) (w 0xa627d1c6f30cf1 0x9146954fad98ca 0x3f0632185709f77 0x3a6608d8e990aad))))) (q (q (q (q (w 0x194c01a876b0369 0x8945dd4fc78cae 0x17c44a04fe58262 0x26f404a81729fd3) (w 0xd8c1b382470646 0x133c7444fef8e96 0x46c4ae8b110996 0x3f1e22a8fc69d13)) (q (w 0x3fc60bb84bd02e5 0x195a7fdc0891379 0x19ea801c455042e 0x844708405780ae) (w 0x3d1c279500988aa 0x20f451b8c0511a2 0xc3c0fb86371072 0xdb41228faca023))) (q (q (w 0x14ec6aa4fad8e96 0x62c0c380b311fe 0xce229dc1af036a 0x1a2476550179812) (w 0x3e8e23e8fa29d97 0x1efc58986430671 0x269a819c8a31136 0x40f63cb903b8f22)) (q (w 0x161a5c1c44d1705 0x3e9c40e503f9f3a 0x2e841998fe70442 0x2e5c40987bf1216) (w 0x2bb474485871146 0xfdc0fb8e990f5a 0x4bc2a6830f1fca 0x1a744e74e89a04a)))) (q (q (q (w 0x3ea42754e998d36 0x22e42c38d110826 0x20cc5208a6d112a 0x44c19c8e571056) (w 0x3eea7d4c54d03ee 0x25041ea83e70282 0x2dda7ddc95f159a 0x1bac6714b7785fa)) (q (w 0x1eb46a68f5d103a 0x49c27585710886 0xf0c1de877f0256 0x15340898fa91cae) (w 0x3eb2820c9bb141e 0x9141ad82990ec2 0x257c0a08fdd1a56 0x41044978acd1282))) (q (q (w 0x1e544fa8787143a 0x3eb63c8903d1402 0x5040e58fdd1fdd 0x11946d84fef92be) (w 0x25047d68fee9b63 0x2874820892f159a 0x28043ca89f50f0e 0x23fa7d6c791207a)) (q (w 0x6bc0da818b016e 0x3b1c0da4fef996a 0x14e43798715055e 0x153436c81cb1fde) (w 0x2c42821cacd1282 0x17a454f8ccb0092 0x1bcc38a82af036a 0x72c7f7850d0a72))))))) (q (q (q (q (q (q (w 0x1534821811b020e 0x25044e789bb0cba 0x3a64820892f159a 0x273c7d686d9207a) (w 0x1e544fa8787143a 0xabe3c88e991402 0x20ac5208a6d207d 0x153450883370f62)) (q (w 0xfdc4cc812f061e 0x3eb604a8ffa9423 0x6bc0b98ffb830e 0x3a2409185e90396) (w 0x26541cc83f71332 0x283c32e840f055e 0x2b344a089cf1376 0x1e1c50e9041125e))) (q (q (w 0x260c500879513ea 0xabe3c8903d1d32 0x265418783f7052d 0x24bc15783bb1f76) (w 0x27d450e81f72082 0x1e543c389831402 0xabe74c903d0f22 0x136a6dac6f31b69)) (q (w 0xb942b74e898226 0x290444a8ad51462 0x232446088c7101a 0x3bd27ddc54d1d12) (w 0x40fe1fb86852022 0x161a7e2c6851f89 0x29042f785eb08e2 0x46c2a688c11f76)))) (q (q (q (w 0x3a6c0b94fbb820e 0x227c4688b729d37 0xa345b58bf31162 0x2bda146c54d178e) (w 0x17bc14681f90886 0x3b1426d812b024e 0x18dc342854d1cae 0x2ac65588c2c851b)) (q (w 0x41061fb8b23082e 0x3f12821c7912045 0x20c42f588c519ca 0x1f4189833715da) (w 0x110422183c3077a 0x1a1431b81f715ee 0x34043c6858680fb 0x3c7a3c6c2e50092))) (q (q (w 0x2f845c787ad1a9a 0xf0c1de812b024e 0x110c7d48e571d8a 0x15340fb8af70882) (w 0x33927d4c6850c6e 0x28dc45d856f0bd6 0x1f44058ae5152e 0x11042c38a230092)) (q (w 0x18dc2a681f715ee 0x1f681e83c30d0a 0x237c68083131879 0x1efc15488d1066e) (w 0x7dc451889b113e 0x1072154c6370d0a 0x2bb47e287591a1a 0xc4c46288511bb2))))) (q (q (q (q (w 0xce4559883115ca 0x161c511807d0092 0x2bdc22084430552 0x1a1431b854d03ee) (w 0x339203ed03d1f52 0x22ec1de8be11b16 0x1efc51b83391f32 0x3114451889b0bd6)) (q (w 0x2bdc220807d1462 0x1a140fb903d0a9a 0x15a4665407d8c6e 0x46c7dd8b890f1a) (w 0x1e544fa807d0226 0x7dc4dd8a0f0a9a 0xd3482186370d0a 0x1e445048a011306))) (q (q (w 0x2e84811407d855e 0x1f44ca82272022 0x260c5008a090d0a 0x1f681e82af0f22) (w 0xaa672c82ab0ca9 0xaae3af85fd0edd 0xabe3ca8ec713e9 0x15c43728f751119)) (q (w 0x194c32a84351d7e 0x1dbc39687571cb2 0x1b441558c33055e 0xabe3c38a1d0d52) (w 0x56c72b839d18c1 0x62c61945fd881e 0xb5416b8ab70e2a 0x5041b6878d859e)))) (q (q (q (w 0x1cd47ee85fd125e 0xf9c1ea8e590e4e 0x257c368854d055e 0x40f456689410d52) (w 0xabe4c1879513ea 0x10b41ae808900b9 0x149c2918187038e 0x3fc475f8a330a3e)) (q (w 0x194c32a8fc71fde 0x504354895f1cb2 0x1b441558c330396 0x28ce16787148bfb) (w 0xdb463282990dee 0x1b046b74ab39fba 0xf4044805b05ca 0x1b06497854d0496))) (q (q (w 0x1b143bc87f31add 0x378a3f9ca1d0dca 0x196c48c8d7f111e 0x1b4438a8ebf060e) (w 0x1fcc7fd8abe911f 0xfbc44785270a46 0x2acc14886c106da 0x18ec3b7860d11fe)) (q (w 0x17f4393872d0e6a 0x1b442a682ab1866 0x46c1a686a912be 0x44c49781cb0282) (w 0x1e1c1578acd1282 0x40f44c1879513ea 0x1c9c3c68fe28a4f 0xf9c1ea8e591fba)))))) (q (q (q (q (q (w 0x5040e585270eda 0x1b441578113125e 0x2b344a086a912be 0xabe4c1879513ea) (w 0x862293c21f0f01 0x22417589bd1e42 0x72c0b98ff1012a 0x9dc812892f0246)) (q (w 0x250415789950732 0x1e1c4fa8a1d159a 0x1e444c189cf0f2a 0x1f681e840f00fa) (w 0x192c19a8b6d1445 0x25d2157c1130a9a 0x1f603e85fd8f22 0x1ddc325c3ef1629))) (q (q (w 0x1e0610f87b68d83 0x2b4a3c6ca6d1559 0x87c33c47f388d6 0x1de42328b3d0dca) (w 0x29045368587185a 0xfdc44b888d1026 0x2ace6a78298911f 0x71a576c72d0ec2)) (q (w 0x3ecc61a4b159fba 0x15345df88951da2 0x3b425b6c43b0d12 0x2a0c37588e91486) (w 0x3f9c3c38a1d0ee6 0x2ea478b871f0e2e 0x2db44858833118e 0x10ec34489bb141e)))) (q (q (q (w 0x40f476581070236 0x119c3764b6d8a9a 0x2db65b6901e8ddb 0x226c54b8ca11625) (w 0x3e5261ac89f182e 0x46c083846d08ce 0x22742b8856b0b0e 0x3df44838909152e)) (q (w 0x13ec30687150dca 0xf9c21a803908be 0x396432986550552 0x15342b386930c76) (w 0x2a7a622c6d1092e 0x2122630c54d0bd2 0x2f247cc85ef0bd6 0x6d40178e409a03))) (q (q (w 0x10d40a086590396 0x34040898ca1125e 0x3df439686e70dd2 0x17143688c610ede) (w 0x1a1c24b85850ace 0x1efc3f9899508d6 0x305c44d8a971146 0x28845cb890b113e)) (q (w 0x2b344a08c451412 0x25d45b68a01207a 0x287450789bb1306 0x1f43c889f50f0e) (w 0x1c6c79b402f8a9a 0x2a7a630cd01066a 0x30d415f8c610ad2 0x242c01783bb07aa))))) (q (q (q (q (w 0x28844518b970f7e 0x3114504868708d6 0x1e1c50e8acd1282 0x26ec507854d13ea) (w 0x2db4500903d12be 0x1e4403e898312ea 0x1a4c6bb402f8f2a 0x22ae7ee88aa80fb)) (q (w 0x32525b6c0751835 0x226c56a4c358702 0xafc5644ad59016 0x206c7ae4c458a1a) (w 0x32566ee883898c3 0x58a621cc4304bd 0x1ec0f24ca180ca 0x2e665cc8a209a03))) (q (q (w 0x2eda2c5c2450b15 0x1d2c2c54ab19562 0x3e42f285648b17 0x3e61908b950772) (w 0x32e22f2c0811379 0x1d2468b4b95806e 0x14162d485049973 0x25ea686c31b1dc5)) (q (w 0x1a747d1497b8d52 0x2e263428b889a2f 0x38fa272c5af09c9 0x1d2c6a74d77872a) (w 0x362e34e8db49a9f 0x343a56bc42915ad 0x109441a4d0f8542 0x36d63448f16906b)))) (q (q (q (w 0x472128c74904a1 0x109c588411d8826 0x37662138f829623 0x247a71fcfcd1cf5) (w 0x78c728491f8712 0x2e4e7e68b929c83 0x216a42fc42510bd 0x109c165485b884e)) (q (w 0xec600783b08597 0x10aa2dec3890b79 0x1a9425c442b8df2 0x11c621384708973) (w 0x3b1216ec6f505b9 0x1a1478f46f98aa6 0xace18382b29ca3 0x3a7a69ac7311a69))) (q (q (w 0xfec4144e598d0a 0x239604e88e49053 0x3eaa279c1f709e5 0x109c7ce4e7b88da) (w 0x6f60e681bc9d3f 0x2a0a29dc1cd0a75 0xf945654a839a22 0x12f425d90189d8b)) (q (w 0xa642be850108c2 0xad410d81e3063a 0x16043288da9000e 0xd14398876f0e6e) (w 0x78e1f2834b0c16 0x37626d4c6831d51 0x7346674dd98086 0x217621d885c999f))))))))) (q (q (q (q (q (q (q (q (w 0x40421d8c4df0761 0xb5c16e4ea98d0a 0xace29e82b285bb 0x3a7a73dc4271cf5) (w 0x5040de4e9f9a22 0x2dae2a68b6a837b 0x3b1e21a8465097d 0x2852765ca971e61)) (q (w 0x2cf47a38af70442 0x285638d87170eb6 0x29b43d88e9f1765 0x4c40978ed19482) (w 0xfdc20a8999109e 0x1c6c2218bec9dc7 0x1be481982af16d6 0x4ac2a68e890bde))) (q (q (w 0x132c50842af9cae 0x104c211838f0c86 0xcda1c7d0250262 0x1efc54b8ddd1f82) (w 0x592211c8a31136 0x30ac708464380ee 0x13ca508c54d111e 0x30b25b5cb09180a)) (q (w 0x2e5c2118f5d1216 0x1a3c1578a230786 0x110c7aa87ad11ba 0x4ac2b881c509d6) (w 0x287472b877f024e 0x93c4dd854d0f0e 0x1e4450781830d02 0x24ca157d03d092e)))) (q (q (q (w 0xabc4fa44eb9872 0xbc3ca8791125e 0xdb2157c7911306 0x40725f6c7250e62) (w 0x3cc40e24c398c2a 0x260c2a689f50efe 0x24bc01781830d02 0x1e4415789cf141e)) (q (w 0x36944c141c58f2a 0x714017837d0f22 0xe3c81141c58f2a 0x26544c1824f092e) (w 0x283c0178183038a 0xabe81e879113ea 0xabc4e78c692045 0x2654017824f1376))) (q (q (w 0x1e444c1903d038a 0x87c33187ec855f 0x161c5d0877908ca 0x3c42118839120e) (w 0xc3c34089bb0a9a 0x4094097813107ee 0x17a4396876e81e3 0x11ac5e486d12062)) (q (w 0xeec0f78a111412 0x3c42928335066e 0x93c4dd9025025e 0xc3c50781830d02) (w 0x408c3c88a01207a 0xbc4c189f5055e 0x1e543c881c5132a 0x30cc38682aa81e3))))) (q (q (q (q (w 0x59452c8586838b 0x132425f805f08ca 0x1dfc2b88435038a 0x28244a0869d07ca) (w 0x283c2a6828d01a6 0x1e4407883291376 0x3f7407c8298838b 0x162c73a8b6f15da)) (q (w 0xa3618d863b0e96 0x17a421a8fb50edd 0x2a7a157c4db0ae2 0xe3e2a6856d1d8e) (w 0xa645f682d71465 0x1cb43b08e751fba 0x30cc1c785e90ede 0x1e444af83e50556))) (q (q (w 0x108e35486d101e2 0x15243f58e711231 0x17c41bd838f117a 0x1aa43bf84231282) (w 0x1e444ca81c51402 0x2824349828c838b 0x3cc45108a01071f 0x1f8c3f08a971482)) (q (w 0x7144e7807b02ca 0x257c2a685670b0a 0x48c3c8899501e2 0x161449785c91cae) (w 0x7163c889f50ace 0xf64211c0d31281 0x2502292c79101e2 0x3c41b880d315fa)))) (q (q (q (w 0x14940e2879112ea 0x7163c8899513ea 0xe3a292c089098d 0x16142c48a210246) (w 0xe3e4af854d0ace 0xa320e2c7950389 0x31d45ea428d8d2e 0x403450e456d9fba)) (q (w 0x1e440e2903d125e 0x143400d8f948b17 0x1b5c29d88ff0172 0x1cc43b7870f0db2) (w 0x6bc64d818b0692 0x26ec50785e9036a 0x1f3c72e40b987ca 0xd4c28982c90cca))) (q (q (w 0x22cc61687790c52 0x223454b881314da 0x2e45e4856f112e 0x4bc09889410396) (w 0x3c42a6902501a6 0x162c24b8a1d07ee 0x40f40e287910c7e 0x25022e4c791203e)) (q (w 0x409406981231d66 0x19962b3858513ea 0x26f22dec4970b79 0x28bc5658e412032) (w 0x34c4a0877f87ca 0x1adc04f85bd13ea 0x1e4407885c90712 0x285455645bd8b16)))))) (q (q (q (q (q (w 0x17264098a6d118a 0x18ec4478c2b0ca5 0x1d5c55647cf8a9a 0x17a4446876f14da) (w 0xfdc2a68cb3055e 0x287435481c5207a 0xf942de8a010da2 0x1e44211879101e2)) (q (w 0x224a157c791203e 0x1a2444b888d0b92 0x1f3a211c43b1e62 0x108c50086d10d26) (w 0x19944ba87f31412 0x3c44dd8a0f0a9a 0x4bc2c582af139e 0x40f450e90250262))) (q (q (w 0x3c63ca81c50f22 0x3c20e2c2570cd5 0x2c943f040f18f0e 0xabe558841684af) (w 0x29b458884cb1d3d 0x1ec434288b1153e 0x45c70a837b0be2 0x363438f87a08847)) (q (w 0x5045c9458b825a 0xba47d3828e8b7b 0x172620d841705c6 0x1eb410f8d4d04bd) (w 0x48c0ae812b06da 0x6d45eb8d508ccb 0x332c45185e90fd6 0x1a147a147cf8b12)))) (q (q (q (w 0x2f1c3a588191412 0x1f3c0ae812b0cca 0x26ec5078a011936 0x2a7a3f6c1ef12ea) (w 0x1dbc12f85e90cc6 0x19943d687251a9a 0x33b2332c15d0256 0x3df45eb862f0dce)) (q (w 0x17ac2f787eb1162 0x332c4518a410bd2 0x99a508c54d0b12 0x4ac33287ad1a9a) (w 0xa345048a1102ba 0x15342b38585092e 0x2044080811112be 0x265418d83f307de))) (q (q (w 0x215c48585c907ee 0x44c4c1810d1fda 0x26ec078903d0da2 0x14b4751428d941e) (w 0x58c317862d1eaa 0x228c52087eb1162 0xa344e7807b071e 0xc6c3f682171ffe)) (q (w 0xfdc1f983f9132a 0x33840f785c907de 0x215c408890b07ca 0x4340808fed1306) (w 0x24bc80281110226 0x26ec50780f10a9a 0xa3681e840f12ea 0x17c454f8fa11995))))) (q (q (q (q (w 0xf644a08117020a 0x56c078854d069a 0x282434e888e871f 0x7e400f856b0a6e) (w 0x72c08e80b90886 0x56c4ba854d0332 0x3c4075802f0652 0x40f41fb89990262)) (q (w 0x108c4a040b99402 0x283c2a684970172 0x4c407880eb1376 0x265481e83f71332) (w 0x25d4146802f071e 0x1c5c3c640b99402 0x10ec5e283ed111a 0xfb6385876e87b3))) (q (q (w 0x1cac39887351676 0x326c0c38349137a 0xf642f481b5035e 0x72c00d81f902ea) (w 0x38544a0811d07ca 0x17143f986891412 0x159c2c280b9139e 0x26ec50780f10a9a)) (q (w 0x4c4091832902b6 0xe3c4ca83f71332 0x25d450e828d005e 0x1e4450089f5207a) (w 0x161c1708c428173 0x345c23b8715043e 0x23fc425850d0856 0x18ec3458b8311aa)))) (q (q (q (w 0x125c368863f0cba 0x14ea1eccc330d52 0x2464170809b1ade 0x203454b8de304be) (w 0x1de4486890710b2 0x89c569865f08ca 0x48c2a683d91412 0x1aa41fb89990262)) (q (w 0x40f420789950396 0x35fa1ecc6d10556 0x194c47f8d8b0e4a 0x153431d888f1706) (w 0x1b4415586a9207a 0x20245238f068847 0x108c504822704c6 0x474013801f07b2))) (q (q (w 0x3c40cc83e50396 0x2664098832902b6 0x40f41c7899507ee 0xefc6a6841a804f) (w 0x1eb445e8bad10b2 0xf6608b837b0be2 0x117c30685030369 0x2824349863b0ca6)) (q (w 0x1b4401389cf0fe6 0x25040e583e50ace 0x3ac1ec811d0036 0xca40ad8a0f1376) (w 0xfdc4cc80f10262 0x2e481e838f132a 0x27d450e828d005e 0x9e3c3879112ea))))))) (q (q (q (q (q (q (w 0x1922017c08d02e9 0x202451b8a6d1ff2 0x40dc5c640b99016 0x204c46887c281d7) (w 0x9a08ec8a3113e 0x11043a840278f2a 0x153420a8ee310a2 0x26bc597428d87ee)) (q (w 0xe9a1c7c3f70dd2 0x20640c088510eb6 0x1fbc1768cad082e 0x27447285d28303) (w 0x18ba04ec549039a 0x10b21d3c5351ca6 0x254454c84550116 0x4c481243d99a86))) (q (q (w 0x1e1c46b8a1d0f4a 0x60c4dd824f0d1e 0x40f408d8107141e 0x44c497802715ce) (w 0x2462211c79101e2 0xa341708181013a 0x257c4dd85671402 0xfdc2c2811b020e)) (q (w 0x25041878787143a 0x283c0c186810232 0x24bc0138ae7207a 0x2763c880f10226) (w 0x3f2404e863f0d21 0x23743c38a1d071e 0x7844ae8bc70f5a 0x93c2a684230cba)))) (q (q (q (w 0x273c50781831376 0x40f4187811b020e 0x44c497802715ce 0x260c4fa879101e2) (w 0x48c575409d8f22 0x44c49785670b0a 0x7f44ca418193ea 0x16244518da31026)) (q (w 0x16143c38a1d0302 0x9c81e854d0ace 0x44c49781191282 0x2743c880f11306) (w 0x24bc8168994813b 0x40f41278a8f06e2 0x2743c88181804e 0x403457e8994851b))) (q (q (w 0x1e44078892f200a 0x3f5411b828086e3 0xf4e20f83d316de 0x15ac3d884411d3d) (w 0x332c54b8a6d0262 0x17c445988b1153e 0x250408b810506f6 0xf4c4ca83f70efe)) (q (w 0x1e1c50e8371013e 0x153414683d91402 0x40f44af89bb01e2 0x283c01381830d02) (w 0x2743c889cf13ea 0x20141d38918813b 0x4c40ba87ad0132 0x93c81283f70246))))) (q (q (q (q (w 0x2b9c0e590231376 0x17144fa8027207a 0x159c2c2809d092e 0x4644a0811b020e) (w 0x1e440788113125e 0x27d444c8a8c822f 0x159c2c284970b8a 0x3c408b8113125e)) (q (w 0x3c604e8791004e 0x1e4407881811305 0x3b145179026822f 0x25020c0c3e50efe) (w 0x247c50081811b2e 0x1a0481e854d06e2 0x27d450780270306 0x1e440788983013a))) (q (q (w 0x1e543c89023022e 0x12cc27d845e804f 0x1c9c39a8366813b 0x45e0ca85e681e3) (w 0x1b941b683ef0ef1 0x48c33d86790e6a 0x29b42c3858908ca 0x31ba0c0c74b1482)) (q (w 0x7a40f689650de2 0xbfc7768eda8307 0x10ca0cac2950dea 0xa360098017001a) (w 0xdc614383bd0cdd 0x130a1d3cbff1439 0x1fac0b2805f0e0a 0x1dba1e9c62d117a)))) (q (q (q (w 0x1e4437f89df1d16 0xf4e1ea83d30bd2 0xaac1ecc44b11fd 0x362c33a83d30dfe) (w 0xf4e3c889df07aa 0x49c03782851859 0x5947b883371f32 0x1fac3df890b02be)) (q (w 0x11942c388a3172e 0x28040fb83d31376 0x1e44507898312ea 0xa163a580271a9e) (w 0x277c6e686d91155 0xf521e9c791073a 0x48c23283d3091e 0x107e01385890b0e))) (q (q (w 0xf5420b82451c41 0x57c09183d30776 0x107c45188590fd6 0x9c142872d0e6a) (w 0x2502142c74b081e 0x1e444fa43d38f22 0x22e44358fde883f 0xce414d88331eba)) (q (w 0xf140fb88ab055e 0xe744c189751402 0x108e207865d141e 0x25d41e2825d0839) (w 0x1fac0b287911306 0x108a215c8a310b2 0x161c091812b0f22 0xa141e9842b0b12)))))) (q (q (q (q (q (w 0x7dc6f4442b8d02 0x370c676862e88ef 0x1fa445c8d1d1ce2 0xcdc415883314da) (w 0x260c4ba8a0103ee 0x154c3c8848f941e 0x10ac39087190852 0x10ae3c383a7092e)) (q (w 0x10ac29dc795083d 0x17163c8895e8857 0x108a2e9c791125d 0x2b542c485870246) (w 0xce44158ae51482 0xe9c14285d28847 0x1e5420f85c50f0e 0xf1421142858d3a))) (q (q (w 0x7dc215828507a6 0x1e444c18a0112ea 0x1e5420f84970ba6 0xa162e28787074e) (w 0x1c8438c8553091d 0x1e544dd841f050a 0x1e1c2e983a70f22 0xef46874285892e)) (q (w 0x22f419c88bb1e92 0xb8c5728a37182e 0x306c3f187e70fd6 0x1ec0fb868902ca) (w 0x274c4bc8a05130e 0x1dcc68e8a8687a7 0x24346e18d11146a 0x108e2148719117a)))) (q (q (q (w 0x29b419b871b1505 0x1f8c3f082e915ca 0x7dc0b2852d1836 0x273c03d8d010d12) (w 0x1e444c189751402 0xf4e3c3865d07a6 0x14ea215c1f717b9 0xa162e9828507a6)) (q (w 0xa141e9c7911329 0x123e52d815e850b 0x34bc19b453b8246 0x123a332c313024e) (w 0x57a247c555024e 0x7fc478466f9472 0xf5a378cf8f0672 0x10411a43d795ca))) (q (q (w 0xad43b58b9a8083 0xad62288b490ca6 0x1de46e1852d18c1 0x1f84536897f1a02) (w 0x1ec0b287eb117a 0x18ec34b8a9a8ea3 0x34023bfc02713be 0xaa450e875117be)) (q (w 0x18ec34986d10f0e 0x2b947cc89bb141e 0x273c03d81650fc6 0xa143c8901f0efe) (w 0xa162e98af50bfa 0x2b722fec75f06c1 0x22f40ef47518aba 0x1dfe514815e83bf))))) (q (q (q (q (w 0xa163c88285205d 0x3efa3c6c3bd1a99 0xda23e1c8ab07aa 0xdb20f5c1eb03d2) (w 0x7ac45547ed861a 0x145c07241eb8e96 0x277a3f7c0c7038e 0x212e01388058f22)) (q (w 0x3faa3f6c3ef0fd9 0x8fc351837f160a 0xcd43f6841690d7 0x17c43589a7144a) (w 0x1d2c42c87eb02ca 0x25647f547ed847e 0x21ae11f865d06fe 0x1dac3f688bd0c59))) (q (q (w 0x17a42c281230ece 0x1d9c515815e8ecf 0x1b4450047678bd2 0xafc7e487ad03fe) (w 0xcdc19a86d90532 0x2fb418683210ede 0x26ec507874b06da 0x2e9a3b5c9a712be)) (q (w 0x2dc27582bd0e42 0x147c48488ff113a 0x1d7c49986770eee 0x1dbc4a0872d0eae) (w 0x1b6434f8fd5078a 0x3f742038a1d055e 0x4ac3b583ef0816 0x8fc3a58123024e)))) (q (q (q (w 0x108a275c9a712be 0x1fb62c4876b8aa6 0x1e1c447c9a7143a 0x57c3f087eb1482) (w 0x19743b3879109d6 0x23fa275c2851096 0x28723b3c5f90c0e 0xdb472283ef055e)) (q (w 0xcd418687210a76 0xb4616882988a77 0x1cd40f68e550752 0x310413d8151055a) (w 0x1d2c351837f10d6 0x1d2c29d4151847e 0x7bc0a889a7047e 0x161427583bb0672))) (q (q (w 0x57a0a8c2851096 0x13ae2c2886b0246 0x287434f876b0301 0x1e1c4d3823f0cba) (w 0x20cc3df87e909d6 0x107c14281511056 0x17a4016415195ea 0x1e540a883d2805b)) (q (w 0xcc68f827882a3 0x3b6435285cb0afe 0x3ffc39b832105ea 0x100c1e683650296) (w 0x8fc3a58377114a 0x1e4c4ef858512be 0x26520a5c799004e 0xa140a8814b0f26)))))))) (q (q (q (q (q (q (w 0x57c78c84168297 0x311a0a8c3c51c6e 0x1e8a13cc63b0422 0xfbc372867914aa) (w 0x60438c8a350ee6 0x6065368a410e96 0xa161df83c71039 0x60217ac4fb08c1)) (q (w 0x174a1bbc23f0d3e 0x149c491414b8296 0x10721e6cefb136a 0xa761e18339053a) (w 0x1f8452381fd2045 0x290453683cc87a7 0x204c6b843cd825a 0x269c1e9815e8807))) (q (q (w 0x1a8462043d3825a 0x52c3c883d2883f 0x1e444978af50f2e 0x24cc25a85808297) (w 0xf4e352872d0e5e 0x10b2275c2ef04cd 0x115c2738013002e 0x10c42c0452788ba)) (q (w 0x4c0068d59002e 0x10a42c3453b89ce 0x144c69b4427884e 0x10a62c6892312b6) (w 0x1dae033846d1475 0x1dba20ac32f0829 0x1e661ea87938dfe 0x1cbc39990130cee)))) (q (q (q (w 0x34943cc86788f47 0x2b742e583d3096a 0x250430587a30b02 0x16143a5823f12be) (w 0x42c4ca869f0c4e 0x23a21e9c02713be 0x154c4bf8b0b07f2 0x1f3a3ccc52d1b12)) (q (w 0xf540918fff006e 0x152c4af89cb0f86 0x160c2be872f0e6e 0x182c31385850b96) (w 0x58c0328b108f47 0x163449187eb0a26 0x1dc45208a6d111e 0x229c2668e928f9f))) (q (q (w 0x18bc0328c3d1116 0x22c40b18bd70c5a 0x26ec01387cf0fc2 0x362c1ec8580899b) (w 0x1f0c155872d0e5e 0x7ac14886d907ce 0x48c305895f0e96 0x25d43d18497099a)) (q (w 0x43c085865d1282 0x277c1e9899501fe 0x9c80f83d3073a 0x1e947bb414b8296) (w 0x36c3e688bc83d7 0x52e3cb814a81b7 0x1daa1e9c12b1941 0xb3451a43d98256))))) (q (q (q (q (w 0xb3621489230b12 0x30020a5c14b1305 0x10a6305875f0ab6 0x2434266c12d1cd1) (w 0x7f441f8813172e 0x52c4c1812d134e 0x99a0a5c7910f2e 0x1e64317476b9e3a)) (q (w 0x34445df88b91e92 0x156c273842e8f33 0x1214229844b0aba 0x131c264857d08fa) (w 0x10c23d1c6a10b6e 0x157433d8b3b03d2 0x160c01984b70e66 0x1a842db87a30afa))) (q (q (w 0x2d9c58d47a38e7a 0x1f0e1fb81fd1b5a 0xb365208a6d0599 0xfcc6a647cf97b6) (w 0x149a425c41d082e 0x112c2c0486b8ab6 0x223e0a590229117 0x1dae42c880d0ed5)) (q (w 0x52e0a58bff111d 0x47a447c5530b11 0x47e2098c3d0fa2 0x155477f47d1803e) (w 0x22960e68fd89133 0x370c3178cb71a11 0x22ee39083329157 0x16220a5c14b125d)))) (q (q (q (w 0x235608f82e50aaa 0x2e1a0a5c7910295 0x2b2246bc3fd0442 0x30406f48e58be6) (w 0x13ec28c801281bf 0x23a659888d88a33 0x3caa478c3951c05 0xc3c795491f9e1e)) (q (w 0x1aa47128dc89247 0x15ea4a8c6d108a2 0xcd24acc5f90ab6 0x1f845728a4114c2) (w 0x42c4adc15f0fc6 0x152c38e8c6692cb 0x7045a181c692f3 0x2f5a4c3c0c50fde))) (q (q (w 0x1dc4e749af825a 0xf1449b49d39232 0x349c76a49899312 0x3f14464880d0f7e) (w 0xc3c34281f71cb2 0x1c842c34a05844e 0x23043df8a411e56 0x87c7354a119192)) (q (w 0x1eda50ac36506ce 0x5923e0cb510f82 0xf140858a2fa02e 0x42c53d815e9467) (w 0x71251cc30f078a 0x7163d083570e3a 0xce22c5c58b0e42 0x10fc32447a19ba2)))))) (q (q (q (q (q (w 0x2966344843f83f2 0x2c242c6890316a1 0x162a481c46b1482 0x162e113846b025a) (w 0x10c252dc1f71465 0x1a1c2c544e789ce 0x29ee1428ece8b17 0x2a1e29885f30c61)) (q (w 0xfd4546c2e30835 0x7443de43f594f6 0x13ae03c84ea8f7b 0x15f40ba855d19ed) (w 0x10b253dc5b91dce 0x29ec2c1813f0272 0x149253dcee70b72 0x182c53d45258b72))) (q (q (w 0x2a3e229858094f7 0xa62546c3f91519 0xdcc7fe4a9985fa 0x33544fe81b49537) (w 0x205e40b85f493fb 0x3dca558c08102e5 0x309a56ac4271132 0x1bc19d4ae780de)) (q (w 0x290474a862e95d7 0x1d2c54d4afd94da 0x182c1f289c0960b 0xf1c174841c9383) (w 0x2c6e05584609623 0x28d4592cff50ee5 0x12442d4b318e32 0x12b242dc5870b12)))) (q (q (q (w 0x2884235854b1b22 0x2d9e17e89869687 0x37125cdc53109a5 0x4bc7b34ba78b72) (w 0x1af46d48a069793 0x205416486ee97ab 0x1bbe5ea8da916a2 0x12bc25480230891)) (q (w 0x29ee0e58a7a8893 0x2f5608780ff0f61 0x2f5e35884510985 0x1072496c14b1259) (w 0x42c0a84bdb9ec2 0x2f762358bf082a3 0x27025efc5551f3d 0x331414249c1839a))) (q (q (w 0x132402884be97e3 0x1eb45e48b469803 0xfc61f888f31032 0x2d1e29c853f0019) (w 0x309e09584730b19 0x3c8a615c5551d55 0x3a9a621c46b1a06 0xc441b84bb5976a)) (q (w 0x331461f87ac86e3 0x319e280876e987f 0xa5a328c6510691 0x1fcc8114c69878a) (w 0x1e444e789751412 0x1cc5ef4c6fa07a 0x99c510858d1a32 0x29045848f0d0822))))) (q (q (q (q (w 0x23244608a11101a 0x2846235868503ee 0x228c3738ce91bb5 0x2a7c2c38c290bda) (w 0xb42c04bdf88d6 0x2f7c390854b0666 0x1a140fb8413078a 0xc4c114811e805b)) (q (w 0x2344795833916a2 0x228c44f8a250f7e 0x25e42c085870e5e 0x1b2c01689410c16) (w 0x10fc7e284350872 0x1e1c50e8a110c92 0x18dc0fb868508d6 0x28044ba8a091306))) (q (q (w 0x56c01389f5139e 0xb681e8c6f0f22 0x310a08fc12d0f85 0x1c44588a411612) (w 0x11ac5b1862f00ce 0xbc43d58820887f 0x48c5868adc8c93 0x1f0451d8941043e)) (q (w 0xe740fb807b1466 0x28044ba85cb132a 0x11ac20785850f22 0x31bc016903d0ba6) (w 0x1f063c88a08805b 0x11cc51d402d805a 0x273a410c12b00ca 0xb601689798f22)))) (q (q (q (w 0x28462a985ed153d 0x2c360848f5509a6 0xb63ca802d15e9 0x285448183ef167d) (w 0x2bd60968f009207 0x1db42c087291205 0xd1c1a280390776 0xc6c5008f0506e6)) (q (w 0x290460b8b429207 0x1fac0ef87e10fce 0x27044a08b0d02ca 0x14b429885351232) (w 0x172c03d8a3b16c6 0x2b4c4ca8903125e 0x28044ba8a1d0d0a 0x1e1c4fa89bb141e))) (q (w 0x11ac01685850f22 0x2122016d03d081e 0xb43e041df8a5a 0x3c946d68caa805b) (w 0xfcc56447c1825a 0x1e5401689789207 0x1e41b5862e805b 0x6d7))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,8412530502476195242009),(19,16979255381),(22,76473044619837028145889367),(23,7969714099905612619909),(32,10847144912193109417993),(34,6493974569610130817159),(42,963883583378350223),(43,74357498236005667501695111),(62,129757876101284),(63,178283314408939000453610389508),(78,954878033323925636),(80,314468205850118613582657953800),(84,13023869716791220813832),(92,89767428047810829595688996),(95,1216014784571498502),(97,4422080338314117699579800034803847),(104,571993285661066193087746924678),(105,436896998315237396),(107,9150557956290641444996),(109,13023761630398553096200),(111,7674566190327542120583),(113,936844940499099788),(117,628940642424331268322118254734),(119,12544200348019135275027),(120,1022421581367271574),(123,761166618121920597),(124,5071174397523272421231499501068471),(139,9224371956933029675195),(142,103669226418631032005124134),(143,4685864843627626668057),(144,207993875794555024665588318212),(165,1139537711398584407),(168,53175367506875337320618076055888175129),(182,8265100717857529208985),(192,124830151204892793898000471),(193,127558852305022),(202,4706091021030469692804887165108393),(203,549711270910478341008260219022),(205,1860056469454905366),(211,1121523314164293729),(220,1004423675800428684),(222,626464157034187869881665462326),(226,257522661221262924919569956886),(239,4259615213975983417508141735832522805509210156),(240,3800421137435417001991),(241,1139527816062607517),(242,436893145997934600),(245,402911604467305548626650698080924291088388),(254,11437553318590417379350),(256,10773132750418941878293),(257,6247705145133200958469876819853316),(258,6004316231099598000573751083728900),(266,1031445275444158597),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(280,6235476935654773530676),(281,10847144907794660253702),(282,10847144912193109417990),(292,819750800968704134),(293,1035923583082487942),(294,1035927981732978822),(296,70126220933327874010955926),(299,1265541735216627734),(300,89464237222577360865640473),(310,833265998501306502),(313,110025384135141628253405252),(315,391859900516835353),(316,8560329707623531487365),(322,14905446628856040898589),(324,21542740060),(326,124809201172684),(327,32038784983802034472189980),(331,2398355985748044693540),(332,102266259734690),(334,11807303351597028188180),(337,172881056005580874663032708443925809012742),(339,31435023117832309941911560),(340,71335183677961894102442152),(341,1139540462795194525),(343,4685765762786892619796),(345,76473118312215738227761288),(346,626472924070994128540091883688),(349,1067474069577007261),(355,10847144917140509089798),(357,262470492369558262365773406226),(358,1022576859608024515883907072004),(360,860289795288826018),(366,72241213829253783685759111),(370,1992356458997481521156),(373,1139536613296603300),(377,32038895664264827462058000),(378,1026935627428962436),(381,869296994543485073),(383,1040432680737775752),(386,14647012062339038109700),(396,15237452008780970213426),(403,71333560125763489279221905),(408,11363464595622852853780),(413,1261037034399662085),(423,65894390187793823386845316),(432,9224480046622218576019),(433,855785096552431766),(437,257520847574292592893861593105),(439,1117010918041362486),(440,6247229765882245932743214602797062),(443,15238051037014668599383),(444,7969961819877565268121),(445,193520556744733),(450,623990696688986379089479933980),(455,4685936901221664571439),(465,31149669887231648398653689182141701081080587763718),(467,2080894),(470,9298023808193998979227),(472,8191286701821307068551),(474,1121523864994226360),(475,1108009767241474203),(484,11363433064927097757716),(485,1121514519011147972),(486,124830151204862002270232601),(487,869298643609600157),(489,1261055727171215367),(490,1139514621251829917),(491,126034501659974902867107860),(492,47833654960135),(494,9187586560124268388536),(501,1121506819476553881),(502,1139548160316375228),(504,28317776302992558027903688022702974432708674076676),(506,122113314174702019078856733),(511,115464148397858562643484718),(513,170982581944382),(514,106115691282594),(521,67),(522,96716463925152233394839573),(524,3579028674008131797040),(527,9187586561223578689720),(528,8191345248616529993875),(529,130568674450795167440592961),(531,22951944259),(532,1139532766214004893),(533,30527332525343722908581896),(534,887298196832829572),(535,896305396087570564),(536,950348591616016516),(537,124804368744580),(543,141574580437472459415200922996716125618201),(546,11953868506667541897220),(547,11953940561512800755716),(548,6653432566578965862614287772098630),(559,954875284611965060),(560,1026932878649892996),(561,1026937276964839556),(568,262474421489161483201370275844),(570,12027664488512367419398),(571,15975335260535250034708),(572,12027736550504854511622),(583,47830433693715),(584,963883583378350214),(585,1035941177416278150),(586,1035945575865442438),(604,571996610465446166234165280937),(608,12988048112296238161999),(614,115465033918148489312133145),(616,2398355985748178911254),(617,15053020595190753755202),(619,923326993851793540),(621,436899747094741012),(622,932334193106534532),(624,1134992874514653269),(625,767606847874518221259964350482),(626,8191322753158112985223),(627,65894242622850078675615876),(629,89464347903048400192700433),(631,16711975012),(633,7261835529744121302002566739337220),(636,126034501605920164077404172),(642,999917329071923353),(652,1076480171736342663),(658,70125556787483129102409863),(659,1031444175731146949),(667,31133566403654604560826376),(669,68916889267328125742186696),(683,11363649242107861958661),(690,981902380739747986),(694,549700692145365843807141281937),(697,227806659927749087301724176396),(699,115461003124883),(709,3800421132487614603289),(717,999917878962077846),(720,1148536666665328775),(734,1107986675685302425),(735,2031712),(736,3416349),(738,2072739),(740,7748672788607386520599952282165276),(745,16979787800),(746,1585320401255923739),(747,1531274456948449348),(752,9187586561773334241433),(754,9150274191577006022788),(766,76473634906643487004221587),(770,1117016417478754461),(775,5132068671078403787905528015323292),(779,68010194893611054185111712),(796,38387232159450403762200638),(798,15436906723),(800,2398355985746165415956),(801,1261048029516038161),(802,65289853509024612403519621),(804,32038674262801896899411984),(805,1121496924475826239),(807,1049450876786745509),(808,8744788123567508594866),(816,2251607453362558651177463149805572),(818,3209972179398599802899),(823,391851652166107156),(824,16711843924),(828,1071984270166769830),(830,1031423831812808851),(864,115461603076002392153514106),(865,1135037413527748780),(866,1144045712428294318),(867,8560262142083443769477),(868,1144052860663341242),(870,200118431940652),(871,200118431744044),(880,71637304344289428509073540),(881,1121500773102297238),(886,110620808131337928653201454),(887,487322567291501352247799435107966036549698),(888,51177428023221085793878941840464576518),(892,436899197473169428),(894,1144045712428351662),(913,89464348038143194538647559),(929,1148545463832068262),(931,9408695262138332397718),(936,1139529467276009619),(942,4685968426419525902353),(946,118211795779737),(947,1139547059999383758),(949,1072087508490764745174706987016),(957,15827761329388399509577),(958,990912325283455116),(959,194065480204308),(960,89466672318906876014436360),(962,16711581748),(964,1032256),(966,122105418783588687511167017),(969,1139548160719028412),(972,321050808801649749157839027412987179789640644811620356),(976,1607818055877165076),(977,9187519001181854236873),(978,1769950938648330244),(979,9187523500931043066009),(980,15975263202941212065817),(981,1751958533056086060),(982,1823994134176776196),(983,3318039),(984,1842008532686258180),(985,945855437886111891),(986,136901614051380),(987,89464237222577360865640456),(988,1769972931565568044),(989,1121523314298650777),(990,8412539555860442194065),(991,3547445),(992,4685936913316963606553),(993,4685864843627626668054),(995,609136625549358428175966994566),(996,3318031),(997,89464348038150891455676424),(998,3547409),(999,2576118585728606459921647257321476),(1000,25388475337673277540737030),(1001,2031809),(1002,3186967),(1003,25994340200031293565616132),(1004,3252503),(1005,51509329287318229683920247373133037572),(1006,70125667467949770584162437),(1007,3350807),(1010,1261048030589820950),(1012,3514649),(1013,3547417),(1014,1069683561786078023523651559446),(1015,62568921720526574835605640),(1017,38387195193896964582727721),(1019,3514653),(1020,3547421),(1023,3350821),(1025,3252519),(1026,16980279380),(1027,3350823),(1030,3547433),(1031,990912327162527901),(1033,3547447),(1034,14499618272979467206722),(1035,262471399174598936929398964252),(1036,1783483730447679532),(1037,14942340130748496445506),(1038,1819512527466643500),(1039,1842030525603495980),(1040,463918593126637575),(1042,1176501089039917271056484411686916),(1043,11252991316006586122306),(1044,4685968444562810036279),(1046,1441187618913329169),(1047,3449141),(1050,30225949719762040749342724),(1051,2924855),(1053,3394583760612538630164),(1056,1950092727203282982),(1057,3187007),(1058,194072326029374),(1059,8560262140434175893637),(1060,63473212927219888730776961222961381420),(1061,122113314269300151913250857),(1062,756685010740740136),(1066,2287643984011888607240),(1068,3547457),(1069,6936846558568128991572803021537352),(1070,31133566511758590756855849),(1071,262473514794756239832910438404),(1072,3285317),(1073,3318085),(1075,3252585),(1077,1031441426817859781),(1078,3318109),(1082,3449161),(1083,16913473600),(1084,136893560250423),(1086,981901280825409620),(1087,864771401797632064),(1088,9187586561773535666329),(1089,138548264091780),(1090,963850593599782998),(1091,819735405523927094),(1092,1008886589873487968),(1093,990909030104408265),(1095,188022595969046),(1096,3449173),(1098,3514709),(1100,188022327271443),(1102,3449175),(1104,228702781161532),(1106,9335043388883439165585),(1109,119696643127111071534956573),(1111,30528956027997586780192841),(1116,3514721),(1117,1387154318989631524),(1119,107598382910851808959569961),(1121,126034501659974905484714052),(1122,3481957),(1125,7969898764533436194949),(1127,3449191),(1128,3481959),(1130,6936799511405141527538950803079172),(1131,11437553313092724973609),(1132,126034354072493372836585513),(1138,17614238568165740544017971682778382365),(1140,8458309563629885174702225714749481),(1141,1134992872366907445),(1144,1121523315305160857),(1145,14905446628856175190060),(1146,51177427936563469212387985891740778502),(1147,8449581680390435315848),(1148,1031448024021803144),(1149,1139534415280120018),(1150,138553096519884),(1151,136354073264332),(1152,1116993323170717828),(1153,21103644591356310488466182758950354988),(1154,8560329705973257527462),(1159,88520953921552),(1163,574473094970082798742581878982),(1166,101709120864280),(1167,250083535267882063511752671273),(1169,11363649245956488470569),(1171,119302649348120),(1172,119311306506264),(1173,31435650370187811543916552),(1174,9334863232799689334808),(1177,8560329705973257527465),(1181,990879889488969789),(1183,69823657410009289765077124),(1186,4685968438514355200025),(1189,1396149423549374502),(1190,76170776109299692654108828),(1191,8523395679932774949014),(1192,1139536614303375561),(1194,9076770979996205965513),(1195,4685864843627626627097),(1196,1139531116745236676),(1197,3210003713941840248852),(1198,15089819494550180372486),(1200,1585320401322975249),(1202,3210003713942108708886),(1203,101715093651496),(1205,100617462030469),(1212,16980181064),(1213,125907840344228),(1214,609136625549358421578226147490),(1215,210015244632155),(1216,76169411045734638519992476),(1219,42207532655818064223487422742362464392),(1220,7084369465202650300469),(1221,8117540287060575830148),(1228,4685864854623212724246),(1229,571991241496387622),(1232,136903627808964),(1234,70125667467947571359654023),(1237,990895282853224595),(1239,10330568524684251570193),(1240,2398346974700297912356),(1241,31435650392705809278091272),(1242,1860034478551121942),(1244,70126147119328882568274118),(1246,136349240836228),(1249,574473094970082794893887996036),(1250,8117490733720645378193),(1251,2398355982998929981462),(1253,1040432681274720431),(1257,1117002668414541833),(1259,5571488720744643805239),(1261,8560262138234951311495),(1262,1040449722765156487),(1265,16711860310),(1268,981902380337037398),(1273,1008926177124515936),(1276,140204444541154),(1278,4624934147632545862865663305187485),(1279,99135754568056224505602065),(1282,3984960646211910934569),(1288,436899197473046557),(1290,4989943235330579381096770515427401),(1291,886461786031288140784655122479),(1292,15237582597775054790694),(1296,1540287703248683081),(1297,1540287703248683087),(1298,626473226892776360596723966005),(1299,8560320698774472663204),(1300,2892057),(1301,18858385500),(1302,8523251547150365401238),(1303,2213847999418284015624),(1304,188022327517206),(1305,2398315440155648008200),(1306,210015244410942),(1307,3416421),(1308,2398324456700751585302),(1309,391851652166107144),(1310,11363577188362316300313),(1311,11363577188362450542617),(1312,3383639),(1313,2810185),(1314,3800421132487614603286),(1315,3383607),(1316,2547993),(1317,2287643992258225815572),(1318,3136225745947647483926),(1319,923346238124040346),(1320,28318010464902690997973752619012672195767316824068),(1321,131401304367238),(1322,1071984270166614182),(1323,1261055728110739476),(1324,13134536697924534214661),(1325,30527775260712291088408584),(1326,1589840491611349014),(1327,1544804495337644054),(1328,188022327238678),(1329,138003475005653),(1330,1396149973036736534),(1331,1531274456680013844),(1332,1148536666665402518),(1333,1148536666665402521),(1334,3383679),(1335,972894631594893445),(1336,11363568183911840456729),(1337,981885336094474395),(1338,1261038134985170951),(1339,7969862735735947444360),(1340,13208364209916567396422),(1341,9335011878529454547097),(1342,119307279958088),(1343,2531613),(1344,227799103071384261606796066828),(1345,115457101795687043277791276),(1346,1589827299149758537),(1347,1585320400316342301),(1348,3137889),(1349,572017632325795902),(1350,1441221704109383721),(1351,990909030104375429),(1352,64987179143083960426365063),(1353,1400652473018236964),(1354,107598235323379625314820132),(1355,3416405),(1356,837766849014022289),(1357,1107986125795115161),(1358,188572754477136),(1359,436899747228958790),(1360,2892097),(1361,21542740048),(1362,2629941),(1363,8523368657784919367830),(1364,1139528917520589001),(1365,999917878962102407),(1366,1720444884831707191),(1367,8117490718327281238161),(1368,6789122479188201316487),(1369,609136625549358421578964369570),(1370,2629943),(1371,7010469897823791005838),(1372,1445688469291827220),(1373,16913473632),(1374,990910679573176521),(1375,8191061518541202309262),(1376,89767428043307229095829545),(1377,11363577185613537116185),(1378,16711680064),(1379,27649646672),(1380,262470492037476332793191841836),(1381,103366442524819),(1382,436896998315434013),(1383,7933005284632488460420),(1384,120960709206169),(1385,38387195193895315315286057),(1386,15090976931199420915716),(1387,32039670540121858879045636),(1388,995412079304810661),(1389,972863841443577991),(1390,1139529467276443805),(1391,1044961022799618212),(1392,8560262140434176327816),(1393,105015844151461),(1394,3416373),(1395,1261030437598470149),(1396,436896997980028950),(1397,1261037035473543173),(1398,626473529050426283464194359458),(1399,25692699239112873404039188),(1400,609136625549358421578226122914),(1401,119307279974472),(1402,4685864846377076842521),(1403,257522057164249056065618214932),(1404,3579082728199984545812),(1405,9076770979996205916295),(1406,15238595941778422685775),(1407,16913473662),(1408,3394583752915957219336),(1409,9076770979995400429718),(1410,1040432131384557721),(1411,1013428677844189334),(1412,3383655),(1413,210015244476478),(1415,9335052421375286984858),(1416,1441187617906696221),(1417,15384967400829514850324),(1418,67102135271651103980306574),(1419,7674624745369370738828),(1420,21103746035594396545697033529974014005),(1421,68916298890444174362026125),(1422,7932928714643804045462),(1423,2031742),(1424,11363577188362718978073),(1425,4685765761687045423142),(1426,115465919361883271307313215),(1427,1031445275242733721),(1428,16711745608),(1429,2039872),(1430,972894631259349149),(1431,11437445232199360462895),(1432,14094960859603549184078),(1433,972888030699503761),(1434,65289410679057909309161617),(1435,8781695141208057897161),(1436,118761685950660),(1437,9076843046387410083975),(1438,11437553318590417354790),(1439,226503757905980),(1440,2629929),(1442,628941247698974383220416757902),(1443,119860794826885),(1444,8560320698775009566884),(1445,9076816018191502762162),(1446,8560262140434176311432),(1447,8560262144832491298952),(1448,13208332683068834390054),(1449,16711352344),(1450,1387154318989631508),(1451,3579051193653321211912),(1452,3456759802610970293228846808983953707041439748),(1453,9187311814706059346072),(1454,3137879),(1455,3837359660480806289416),(1456,2398355975300804935697),(1457,3837359660480806305800),(1458,163279154610184),(1459,5152286701149666038394332898271368),(1460,4686022467965317169190),(1461,8621046651157975999391358970568708),(1462,31433842382078812268691473),(1463,1139514621721690274),(1464,3449129),(1465,108211847831768195333365839),(1466,6789217068525882196125),(1467,936844940499099784),(1468,1387141674270367780),(1469,238048629997616),(1470,101167352160420),(1471,139102919516317),(1472,27649646684),(1473,9335097462319832735945),(1474,1441221704109449264),(1475,1396149973036736550),(1476,13134545706772720951337),(1477,572024229395660862),(1478,628940642424331266672850813070),(1479,2150190453584585897409895756611588),(1480,1441187618913361937),(1481,1107986675685302422),(1482,108313439338637),(1483,3514711),(1484,1400676114800197705),(1485,1010191112170163810792387452994),(1486,89464348029142593159110694),(1487,9187302802008508219542),(1488,11437553318590417379366),(1489,9335160511064878760114),(1490,12544222866021097578525),(1491,7859218300091782865046),(1492,107598124629397786098835497),(1493,194068164886588),(1494,436899745752399932),(1495,22884917340),(1496,1044961022799618244),(1497,188022327517254),(1498,115758705980227952252215369),(1499,2398355985748044693524),(1500,23019135068),(1501,3210102794234831880214),(1502,1121523316177813670),(1503,3514697),(1504,972895730301067411),(1505,1108005919353659542),(1506,12544240884268099321929),(1507,1787965337157812228),(1508,14647106643980540108804),(1509,1531274456545517588),(1510,3449113),(1511,436899743067701256),(1512,1531277205727518788),(1513,193520556646417),(1514,15089733919008555704326),(1515,69218862422772157221511304),(1516,9076816018191838306482),(1517,96725429056286703745384493),(1518,812120101642940573180854870041),(1520,314470321470415540720478142508),(1521,846777897297813668),(1522,138548733993092),(1523,107598235323386769858469924),(1524,136901480063140),(1525,767607451451952784539962777622),(1526,1130507972356915350),(1527,886458763938104537795170590758),(1528,2150098845719558013830939430526982),(1529,14610298737421724516418),(1530,1117010917370028164),(1531,851279847053607069),(1532,2629913),(1533,31435650392705809278091332),(1534,17047691390),(1535,2039934),(1536,8560262142083443753095),(1537,176473294159892),(1538,3481897),(1539,1139538264443338916),(1540,2531609),(1541,1950105370647273477),(1542,1040453574143418569),(1543,67102983767830900373586054),(1544,15384967400829044949012),(1545,101167217918125),(1546,11363577184513824161817),(1547,3481929),(1548,8523368657784785150088),(1549,31433842382078812268691464),(1550,1860056469454905382),(1551,8523368657784315240595),(1552,8117414157133615865989),(1553,1878051627853185044),(1554,3579082725447514095624),(1555,1540287703248216071),(1556,33249297426095926686662729),(1557,188022327025683),(1558,210015244238899),(1559,136903963369685),(1560,14508622639546173006970888),(1561,136354073288905),(1562,1121515066753286297),(1563,1265558230038773780),(1564,136354543165644),(1565,12544222866021097775172),(1566,1751936540138848260),(1567,1002816059322052934992117514246),(1568,9187586561773334503608),(1570,512560070679870683213390626860),(1571,8560320698775009263749),(1572,257522661627167870579594543126),(1573,9076694401758298259591),(1574,8117414164280978440349),(1575,4685909890619486216217),(1576,15237479035876024066086),(1577,2109586025132282222282367259844616),(1578,8781695141208258961583),(1579,1121523315238314168),(1580,65288783476258500376731781),(1581,2924825),(1582,1121523316177961144),(1583,127005875363985),(1584,2576128490155799620174094575067180),(1585,1139534415280120004),(1586,9224227824150620029085),(1587,9335178522163913728188),(1588,2398355981899552555037),(1589,124806919266468),(1590,2031680),(1592,1040457422434017446),(1593,99135754568056224505733137),(1595,8412688192243150422148),(1596,1031425481885761669),(1597,9076622342514455814294),(1598,13208364209916567396390),(1599,70126220906302428157116551),(1600,9076816013242291151026),(1601,8191183131675536392342),(1602,8117414159882596360325),(1603,1139540462862303419),(1604,1116971876787560489),(1605,65289853477490068022427795),(1606,1121518367436087446),(1607,1044961022799618249),(1608,9076870068535266418886),(1609,972894631594369157),(1610,423327881523802620236784059633297164222470),(1611,1130533264211607716),(1612,1135032463845400645),(1614,118209446625427),(1615,118209647976595),(1617,25994340335139282386731012),(1618,7969961814929762943129),(1619,40878426359450087458638502489129951382),(1620,1044961021390258340),(1622,572010485097603134),(1623,193520556793941),(1624,1396149973036507155),(1625,4685909894469320687636),(1626,1139547059999326365),(1627,193520556793885),(1628,1071983720276877513),(1629,108202698242201285109932073),(1630,1026939476592099475),(1631,227057674862654),(1632,136354408882380),(1633,9335169512216416821431),(1634,14942159953224739758086),(1635,981897982156210240),(1636,14094708658021262041135),(1637,436899747228958742),(1638,567607605098280528745254924711213544914950),(1639,779215654804922503),(1640,990910129817403593),(1641,120960709206217),(1642,564567156693471051244406833309),(1643,972895730905170070),(1644,136353871487108),(1645,1720444884831576111),(1646,6896281739058667973788143892611076),(1647,210015244132399),(1648,74960485212607560323203224),(1649,572017630178164784),(1650,4021795574921199894572),(1651,76170591772475986719899784),(1653,13135149190774271000644),(1654,262470492148165809933201719312),(1655,74357129233564152391721113),(1656,200118431744049),(1657,25390246441303524251942918),(1658,1121531562649387192),(1659,63778253305456582278062212),(1660,10293760624173689438274),(1661,89464347903039054343864345),(1662,1135025315879510148),(1663,4990042280206309504225034221305990),(1664,3579028678404768735252),(1666,1261054627659587589),(1667,13134568226422474448964),(1669,968378385771675814),(1670,1031424932129742981),(1671,490934144717955118),(1672,25636626539),(1673,609136020532996765652469596294),(1674,881516070503235683983752314957),(1675,127007486189734),(1677,120960709206212),(1678,14094897809210108289103),(1679,108312969494662),(1680,1261048030589820948),(1681,75264118746180302954217619),(1682,1108012515215138985),(1683,10920940888539839766533),(1684,120960709206085),(1685,70126220757663846895992982),(1686,1040449725718405270),(1688,4706083592785844862203511947985028),(1689,14094897809208564785231),(1690,14094442976987919335551),(1692,995348849801969686),(1693,11474370266987869544486),(1694,76170591758970140204089500),(1695,932341890627543180),(1696,127008023109777),(1698,33551602663459632861003820),(1699,76471494859125663271723153),(1700,9334908288592877338781),(1701,194065480204296),(1702,14905446628855839596585),(1703,1044962122311065775),(1705,572024227247931452),(1706,74961075566961964667256977),(1707,16711598134),(1709,31434469665959508711882760),(1710,8412544059460740776068),(1711,2089208),(1712,7969961829224622252167),(1713,4686022469615054446621),(1714,68916815471344631917691080),(1715,9335178527112722612397),(1716,120960977641668),(1717,1044961022799421613),(1718,544758604907153010366953889800),(1721,9187550532977523703905),(1722,1121496924476006553),(1723,9187383865151929393302),(1724,6789122479188201316485),(1725,1121526065091354820),(1726,9076770979996407218326),(1728,1540287703248609302),(1729,6004063715513162776193889242218504),(1730,1121527164602982497),(1731,4021795574921199894565),(1733,1108012517094449353),(1735,75264192600710592740270276),(1737,9187586561773468721336),(1738,1121522215726686392),(1740,7969961830873688367239),(1741,12544240884268099248148),(1742,436899747497435158),(1743,5054687129612434219030),(1744,9224480049372071608498),(1747,887312493034512518),(1749,12544222866020157857817),(1750,1544804495538970646),(1751,124809335447748),(1752,227062506512466),(1753,990910679573143685),(1754,107598198429891477224464425),(1755,1031427681110368425),(1756,315820256432433954840263435291243008016516),(1757,140202162692249),(1758,138550747259012),(1759,8523368657784919343254),(1760,70126147164355531113824388),(1761,23623114829),(1763,1031445275242807429),(1764,1031443076219551945),(1765,70126220906306276448305288),(1766,9335178530960543547549),(1767,13134550210372281212969),(1769,9076770979996205965462),(1770,1031441426146336915),(1771,27807507699143586152136724),(1772,3689691127350883926025),(1774,567607605098280528745254893184366885879814),(1775,118761551708365),(1776,8560118005452541927560),(1777,1441187619047546897),(1778,9187518998432538239112),(1779,15680200877151237996552),(1781,999917878962151559),(1782,11363937490076401287193),(1783,75264155684704446714396840),(1784,9076838537839242788999),(1785,574473397570472581674774593668),(1786,9076770979996205637767),(1787,1261048029516054545),(1788,13245334237813953413158),(1789,1121522215793647785),(1790,74357129229057803783684231),(1791,1139528917520195737),(1792,8560262141533687939208),(1793,1121523315305283753),(1794,120411020501147),(1795,1040457422433755271),(1796,1121523865061089433),(1797,968373436022988947),(1798,120960776315027),(1799,1040449724912705683),(1801,11437553318590417354774),(1803,2695489),(1804,9224493560170953719986),(1805,75264155698215245596508328),(1806,564565947324812474809859645590),(1807,7563957791726800871560),(1809,9076798003793396162710),(1811,70126147096801536703266948),(1812,65289410679057909309161607),(1813,75264155630643656852258966),(1814,7932955736241568268438),(1815,1076487869660152004),(1816,8523224525002509721750),(1817,7969880750134456926341),(1818,1121523864859762841),(1820,1121522214787014809),(1821,1076487869660151972),(1822,1117003217700716560),(1823,828761848916811933),(1825,125909249401001),(1827,70125667490465569496432773),(1828,9187307307257403064453),(1829,123323420585954960200024130),(1830,257522057164172478927826354196),(1831,1121522215726538905),(1832,33249260523574189116170278),(1835,391859898503315476),(1837,9187307307257403048072),(1839,76473265944715673285705885),(1840,252559716987521837668862312452),(1841,959366236768223379),(1842,1860034479021023257),(1843,2150165702038314504837535380291612),(1846,1121513419298078873),(1847,107598235323386772274618404),(1848,1261030437329993745),(1849,116010826244260),(1851,125908511531209),(1852,4686022490505305563183),(1853,2150158273491089243907087965470759),(1854,9076798001593970114583),(1855,40878608940755437874414784485063458950),(1856,609136625549358436973267959942),(1857,1031445275242807497),(1858,1121523865061089449),(1859,1950091627557437476),(1861,138003474981060),(1862,945858738031607955),(1863,7674633757517434462344),(1864,7933005268139679883414),(1867,9224227824150620070045),(1868,15638257736),(1869,6004048852978029629298392831410212),(1870,954875284611965093),(1871,15054263609028738867262),(1872,7564052382712339865754),(1873,123314344747336099095494722),(1874,1031448573777617060),(1876,93997782959226897801060393),(1878,8523368650087532626056),(1879,12618036865013211799574),(1880,1396163716931960851),(1882,7969961814928219381907),(1883,144294679032498808326202026140991415001134),(1884,25692072022796618007199769),(1885,1135017066924613713),(1886,628944875140655635248625090734),(1887,1071984268623061157),(1888,864795044384989340),(1889,1121514518205620393),(1890,1139511872942481555),(1892,262470492037476332790507159556),(1893,15385039467770878173204),(1894,122105418783589787157012521),(1896,68623971363843205014328230355623002116),(1897,999917878961954963),(1898,11363649242107862130708),(1899,66801121450496542247518344),(1900,8560118009301034123397),(1902,1031427681043259561),(1903,8560329705974398263431),(1904,1648378493358686257),(1906,262470492295739760873408970758),(1907,990909029500002437),(1908,1121527164602957921),(1909,107598124516805045628854313),(1910,963883583378350217),(1911,89464348029142593159110664),(1912,9076870068535266394247),(1913,74356870835014338048475289),(1914,11437445230550093045801),(1915,2150158273491163044391432973639684),(1916,38387195256937462955900969),(1918,5050909320894186727920939218616524),(1920,4685864846377076842518),(1921,7969700589106730508424),(1924,13134550210374361653293),(1925,15089914069593136472110),(1926,15237582618667453587518),(1928,2150190453584401461496005454520324),(1929,257513593465923043311625748505),(1930,119688342114800850189107244),(1933,257522056684620191652565516308),(1939,436899745752383536),(1940,1002816059063748984961352482820),(1941,11363649245956354228265),(1942,11474370266987869290534),(1943,1035941177416278159),(1944,12544240880419607224340),(1945,1261038133911388179),(1946,1396149973305188390),(1948,126034243319974085320417305),(1949,188022595969094),(1950,1540287703517159497),(1951,3991977687542609296293890848450006720660520964),(1952,2150098845719447346883892655210500),(1953,89464348029149190027550728),(1954,117110270566547),(1955,107598235323386772274356229),(1956,106397573658627413568462856),(1957,881519697280694527872081698889),(1958,12130544221903226470881691335905116169),(1959,1720444884026400827),(1960,56494056015493839418056447216622551044),(1961,17613609726801645310645872814238875652),(1962,15089828501747556081668),(1963,1585320400853270605),(1964,1328620168083259436),(1965,262474118076930293647676858374),(1966,14905541226988472623148),(1967,1396207697866973206),(1969,871542734464543411328028000300),(1970,13208422760010325221414),(1972,13208337187768711503919),(1973,954875284611965065),(1974,17614238560735380151424580822902341649),(1975,119989023840511190087385094),(1980,17614238568164834107961725334996574212),(1981,1643850149081956356),(1982,115461750888668854173556846),(1983,119687567144357779625852969),(1984,14093884496544365289527),(1986,7010605009111415439502),(1987,11806208974138462560295),(1988,11363487112520337170452),(1989,93091014645392451370721300),(1990,224307687555116),(1991,11363649248705133256724),(1992,9298064320797154025604),(1993,9076820505846399418518),(1995,74357498236005667501957255),(1996,11363487112520941248532),(1997,123315119627687931564097602),(1999,1992356458997280194564),(2002,7305658333200229924999),(2003,210015244230715),(2006,1117003218775326857),(2007,98967322140813),(2008,11806208975238309740589),(2011,129757876101316),(2012,11806335077677747380245),(2014,981897982156128310),(2017,15385039471619370270793),(2018,13134568225872583925796),(2020,14905446628856040955950),(2021,1139538264443093156),(2023,13134550211474074664996),(2024,52896740328292604724740232),(2025,6494042131851214160008),(2027,783720904035377307),(2029,1012737713966424133435226759174),(2030,105015642783906),(2032,7305698876042572267655),(2034,3210102794234831904775),(2035,11363649248705133297709),(2036,1116978476005171285),(2038,129661205300309603727384597),(2041,15089819494548301324294),(2043,126034354081518715711144013),(2047,136351724003460),(2048,9150657044827889516646),(2049,8560320698774204096645),(2050,1116978479696093205),(2051,1474612),(2052,1040457421494231173),(2053,9187586560124268249257),(2054,4685864854623414050841),(2055,101717107875892),(2057,9076843046387410395302),(2058,2064609),(2060,8560118008751278063751),(2061,2031841),(2063,16980574304),(2064,589385676195812714953657517110199597547526),(2065,16980574334),(2066,4685864854623414050838),(2068,76171513686275332499759129),(2069,609126650177158998776142250116),(2074,1139511872942538909),(2076,1135000025098764425),(2077,16980115520),(2078,2072640),(2079,314467903544966811121101479977),(2080,571992890830938150),(2081,2072702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2713900 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x108e3908e870845 0x1fb24e0c95f1535 0x58c3f087eb1482 0x2c3662f88a48fdb) (w 0xdae177853506d5 0xfcc02083c31eb1 0x106c1338b9d083a 0x2164546880d03ee)) (q (w 0x30b446a8ed48083 0x22f43df83c50822 0x1cc4588a6d1482 0xb9419c48d580d2) (w 0x1cc03482cd11aa 0x22f43df88b103ee 0x39ec3ac8a8291ab 0x2d8c3db843908ce))) (q (q (w 0x10417488d516be 0x203442c8689151a 0x18bc4588a6d117a 0x2a0c3ac884891ab) (w 0x29b454682e91507 0x22f445888590082 0x2f7e4af8b0c9687 0x2d0c3168c438bd2)) (q (w 0x56c46a852d0a62 0x26ec507834d004e 0x7dc1b589190cba 0x52c4e78a010d12) (w 0xc4414b4c5f8652 0x31be1748d4d1eba 0x228c46c84990b0d 0x31bc20e804110a2)))) (q (q (q (w 0xf1465b84231036 0x14c45a18c5f1282 0x9c1a688d50a5a 0x56c50789bb0cba) (w 0x1a240fb83290296 0x1182020c9cf1402 0x61c2c081ad0166 0x23404089bd0aba)) (q (w 0x31a44a0860b02e6 0xc3c3e1812303a2 0x1044ca839907ee 0x7dc0a5836b1232) (w 0x2804344802d0652 0x160a020c9cf12ea 0x7bc21a8ce102de 0x14d403c836b16be))) (q (q (w 0xf944fe81cd1232 0x2804344860b03c6 0x2a0a0b7c9cf12ea 0x108e42c8a6d151a) (w 0x22f4458843908ce 0x2d7c5b181f30873 0x14d403c836b0c5e 0x10e45b148d58d12)) (q (w 0x10e6344862f16be 0x108e45e84231161 0x27f65468285082d 0xb3456a87bd1329) (w 0x3d744fe884f1482 0x108c65b881b09a6 0x7cc21c852d0a62 0x25d446a891903f2))))) (q (q (q (q (w 0x1ef64dd8a0f1402 0x18bc65b82e303bd 0x22e41338f43150e 0x214c42b8a6d16e2) (w 0x27f2133c689109e 0x108c65b881b1eba 0x2c4421c852d0a62 0x26ec3de82670847)) (q (w 0x10e64ba8a01141e 0x257c1fb8b051329 0x1d2c4e047bd943a 0x22645e48dac91ab) (w 0x105c3d683bf1032 0x257e5468b1113fa 0xb3445c8bc91155 0x26544af884f10ae))) (q (q (w 0x1cc03487bd11aa 0x283c4dd865d0872 0x1e6221cca1d12ea 0x99c5208a6d03f2) (w 0x1ec344884f10ae 0x1ec3f681270846 0x5bc4a08439125e 0x283c4dd802d0cba)) (q (w 0x28744ba8a01139e 0x40f450e80411306 0x1e444fa87970f0e 0x10745528f2a805b) (w 0x1e540164041878a 0x1d6c1fd8776805b 0x1204352867a82df 0x108e2d88e0884cf)))) (q (q (q (w 0x10ec726872115ed 0x5e221cc1f70d12 0x1e445094799812a 0x32423f6ca0f0f7b) (w 0x2d542b748d58de6 0x260e089815e92bf 0x3afa4e0c6a10ce9 0xa4426a853f0dfa)) (q (w 0x2a0e1108f5293fb 0x124a56ac14906d9 0x124257bc59f0c42 0xda437985971896) (w 0x922582c6770cf6 0x2d0e33b867500b6 0x1032625c03f02c9 0x16c1b6440d85b6))) (q (q (w 0x317e21d8d0680b7 0x27a64f4802710f9 0x31be28a80130925 0x15d263ac07b1a95) (w 0x1fac08881650046 0x32464598a97117a 0x326e0ab814f0859 0x32862a4830701cd)) (q (w 0x84432b803304f9 0x18ec34a86749957 0x176c3084ce18e7a 0x311a674c5830afe) (w 0x33b2681c21718d6 0x9c4c74d0985ce 0x1a5432b498f9322 0x34be29a8b629a33)))))) (q (q (q (q (q (w 0x58c69bc1231725 0x135427d8ebc9a87 0x29045388eae9a97 0x57c3f187e115ca) (w 0x1b0c38a4d518216 0x35be00c896e9ab3 0x35c621c871d1e61 0x35fe0f481ed0cf5)) (q (w 0x36264a987490902 0x258a6c6c6a71b81 0x1bfc33b45c58b8a 0x365e368807c9b23) (w 0x7b40f480111d01 0x362634e8d888023 0x368e0f681e70ca9 0x1d340a48af70a09))) (q (q (w 0x118257bc5a90ab2 0x46c3ed4da59bbe 0xe626d4c30f020e 0x3dba6e0c1771d22) (w 0x14840e14dc5820e 0x3a926e8c59b181e 0x124a6edc1ed03ce 0x79c56f4de98a2a)) (q (w 0x44c6b84adf83da 0x20ac5b588309ae3 0x2b041314b6b861e 0x99e3a482669c23) (w 0x2c1a2b6c1550ad9 0x1eb2583c5ab0286 0x1f1a70ac1010222 0x3132710c73d0d42)))) (q (q (q (w 0xaee15d86590562 0x75630d81d50761 0x319a1d8c5410985 0x221230dc72d09fe) (w 0x1e9209dc13b028a 0x3da450b414581fe 0x21406f4a178c6e 0x377c327857e810b)) (q (w 0x1cc43b483448c9f 0x28dc54a856a8ed3 0x36947364a95952e 0x1ad46f04c4d8b76) (w 0x107e39e841e98cf 0x348a6d2c48711a9 0x11447134e258d2a 0x39c28d80dc9c6f))) (q (q (w 0x39063538bb08a37 0x132271bce371b91 0x11ac0e24e45968e 0x14b457441c5844e) (w 0x8bc12b81629ca7 0xe41e5425780ce 0x1b4472f43cb8ab2 0x176428e85269cab)) (q (w 0x1d242ac893f0b3e 0x19d429185989cb3 0x148c2cd4e5d8e92 0x1ec3e54e698a3e) (w 0x19c02381628f97 0x15e02b87c69cd7 0x39d630485fb0019 0x39ee07081bb01cd))))) (q (q (q (q (w 0x15fa740c6371c99 0x16cc3194e878aba 0x10860e584209d13 0xeb60d683ad0369) (w 0x388a740c1f71d01 0x18ec68c46138c26 0x3a462d888809a33 0x1322749c61f0a4d)) (q (w 0x17ec2be4e958e1a 0x372439986569d4b 0x3a9e2db84510d5a 0x2eda301c6031d11) (w 0x167a744c30f0216 0x137c3084eab827a 0x1ab44dc4eaf89aa 0xd3c23d800c9373))) (q (q (w 0x31d663a862e869f 0x2d5a759c4951dad 0x2c0c1b64ec780f6 0x19a4333821f08ca) (w 0x19a62a280e28ccf 0x23c2581c123054d 0x233c5f748f18b62 0x9cc7984bef9026)) (q (w 0x306a139ca97146e 0x2422767c1f90222 0x2fbe3ba890d17de 0x1ce276bc32501f5) (w 0x15fc2ee8e5901e6 0x18ec3a485590afa 0x17763a48da481e7 0x149c6d2c6d31f6d)))) (q (q (q (w 0x1dfe3bf86309cb3 0x168a76dc00901e5 0x2f1a771c1550e9a 0x33ba77dc07100ce) (w 0x388a677c5af0e9a 0x3bfe39f85b10286 0x1cfc2d385590b31 0x3c1e36a8fb69e0b)) (q (w 0x1ccc59b872f0f25 0x3c5e0a18b329e1f 0x142a67bc09519ed 0x361a78cc44f016a) (w 0x28dc7378c5f1fee 0x30ee21b8c3a9b0f 0x1dda2eec6930bb9 0x20406f4777964a))) (q (q (w 0x12c40218478964b 0x7342b64f1d8952 0x18a629686288adb 0x36fa78fcee50ad5) (w 0x53c1b44dbf891a 0x2f5a790c74d0646 0x2d8a5ebc08b08fe 0x1672791c59f08ca)) (q (w 0x54c6df4f258e92 0x64464e4f2b8ab2 0xb26164881c8323 0x333c7f08fd70385) (w 0x333e0e681530182 0x37a3bec5fb0ef9 0x117468d40df8a8a 0x3d4e1fb8de29e6f))))))) (q (q (q (q (q (q (w 0x4645aacb551749 0x22cc54b88bd0f7e 0x3d86494857c9eb3 0x326e2298c9b1a59) (w 0x34b601b850308bd 0x3d9e4bb83951261 0x9d433d84b71a31 0x1cf431d86ad04de)) (q (w 0x5160878144896f 0xab61d482ad05a1 0x3e12042c5410109 0xb460e682fb0802) (w 0x356217dc65d0ddd 0x34940ca84d50a2a 0x35cc39a8b7505f2 0xe2c20f86b5076a))) (q (q (w 0xe546f041958e7a 0x55471844018132 0x1eac46f86cc8a83 0x1164057850a8d9b) (w 0x15bc2788834815f 0x1c7472646ef8ae2 0x1d2c2428f968f57 0x2d2e2b18b4a91bf)) (q (w 0xc6c1a2835f0f65 0x315416d836c9ab3 0x124216dc74b048a 0x147c647c017191e) (w 0x1584007863b120a 0xd741a24de18ac6 0x5a1aec31b0752 0x1954280845f1b16)))) (q (q (q (w 0x3e451683410cae 0x1cbc004863b0e96 0x158c07a85610aba 0xd746f0867681eb) (w 0x3d631d874b01ea 0xdb428f814f191d 0x1d8c00789050cee 0xc6c07a87390766)) (q (w 0xebc6ac874b0c76 0x1d2c07a8739076e 0xa6207ac31b0c76 0x5431d82451ad6) (w 0xae41a440f981ea 0x2bc415cc2130caa 0x1d2c00a80f501f2 0x320207ac31b0c76))) (q (q (w 0x137c1a482990aca 0x400c32a84910daa 0x365a07cc007042e 0x10ba1aec96303ce) (w 0x31540f4824701f2 0x18ec3a586770cea 0xae207cc0f50636 0x38ba15cc31b0c76)) (q (w 0x1ce42b284d908be 0x241402c836d0766 0x18ec3a588df048e 0xebe07c80f50636) (w 0x18ec1d7842d1c5d 0xae414c80f901ea 0xebc10b8e3a875f 0x12421d7c0f90c76))))) (q (q (q (q (w 0x241402c842f2006 0xebc12286fb05b6 0x3e407a831b0c76 0xb6c0f38e3a85b7) (w 0x4207cc63b01f2 0x2ec400942db9bb6 0xecc39c855b0a4e 0x19cc248805906da)) (q (w 0x353c6b582990636 0x1d2c07c82db0c76 0x311c21643af8de6 0x347c71745658cae) (w 0xebc33d82470aca 0x3e416d80f50c76 0x85c2b243af8e96 0x19dc33a8247085e))) (q (q (w 0x3e416d80f50c76 0x114471742db8e96 0x18ec07c82db075e 0x194c37f867481f3) (w 0x159410b8d1f085e 0xb6e3a5863b01ea 0xb6c0f48d911b45 0x3e5a16dc74b0c76)) (q (w 0x321d7c74b091a 0x38bc216845b0de6 0x91415c829917b2 0x1d2c33d86751afe) (w 0x3e41d780f50636 0x2f6455942458c76 0x85c32b845b001a 0xc6c3a582b9085e)))) (q (q (q (w 0x121c31d83af01ea 0x37ca07ac0f9048a 0x3d400581e715be 0xebc16d82450902) (w 0x2e8a07ac63b01f2 0x1a4c07a40f98abe 0x84c1f1834881eb 0x25b4013896e848b)) (q (w 0xb6e29386528573 0x15964ef802713d5 0x346237dc55b0afd 0x18ec29382db0dc2) (w 0x140c6bd46e18d2a 0x2d7455645098a12 0xc8457147399766 0x35cc399857e920b))) (q (q (w 0x16dc34e84bf0e0a 0x1e662dc879892db 0x3ab2516c4511e0d 0x1892559c42f085a) (w 0x2f1a571c4d509b2 0x365a578cae707a6 0x2b663688fb715b2 0x1952558c13f1561)) (q (w 0x79c5d1c6d10d52 0xb1c1ab4bb183da 0x1a6413c42c786aa 0x1a6639f8e9084f3) (w 0x3bfa09dc1490275 0xc940c84c478c3e 0x31560eb8c208323 0x2b524e0c73d1381)))))) (q (q (q (q (q (w 0x1a4c46a4ad58e9a 0x26e62db89b891ab 0x1002640c5611d55 0x121c72e44018d6a) (w 0x2f763438bdc991f 0x3512366c6bb0d99 0xc3c2794d458d7a 0x2bb63928aec89e7)) (q (w 0x394a6a5c5011a95 0x1a1c3e54d5988ce 0x2a5621d8a948f97 0x2db26c8c6851d01) (w 0x3fc3324b6d85de 0x13b62768e668ccb 0x712145c28b1a11 0x374c65341c58d0e))) (q (q (w 0x2c163a58b04994f 0x95a684c5af1b81 0x1bc76742578252 0xa2e1458eb69b83) (w 0x36a2333c74d0ccd 0x44c4c24da98826 0xac40da4de19262 0x3692158cfaf075a)) (q (w 0xb3c5a14df3889a 0x1dda717c7150cee 0x3fca718cf9b11de 0x394e0b281630252) (w 0x3cca72ec5311ead 0x1c403387b11fe6 0x1b6c2854e539ca6 0x16c47124e67816e)))) (q (q (q (w 0x38961c686991b2a 0xe7e1d0839f06a9 0x27944f8858b1391 0x11744d08d191d4e) (w 0x122c46a43a1842e 0x1cf431d8e410026 0x21605980848b17 0x2dac011801f1c99)) (q (w 0x89c5608b7904c6 0x27c60fb8637061e 0x85c107809d1c5d 0x1f431d87490cea) (w 0x380a04ec6931f6e 0x390c14c4e2f8716 0x3a0639a83211c83 0x24ea748c3d51b99))) (q (q (w 0x311c47e493b8bd2 0x3aae3448eee9d4f 0x1a1c235811d1441 0x39ba08ec54d044e) (w 0x2540ba4ead946e 0x3b5408784f29d6f 0x2344602883915ca 0x1c7c3d44ecf907a)) (q (w 0x7dc6b88439112e 0xdd45c947a98226 0x2aea6b8c7411bc2 0x3c6c5774eef8c4e) (w 0x62c2fb85e69dff 0x17de0478dbc8bcf 0x3c5a4a7c5af129d 0x12e45824f078b5e))))) (q (q (q (q (w 0x227451144b9847e 0x2a2c3bc828b1212 0x282c3418be119c6 0x26fc50980f71c56) (w 0x27dc50f858512c6 0xcea44ec54d1dde 0x2c160378443186e 0x1f843f588bd15f9)) (q (w 0x228c45e84c09e2f 0x1b8c76a89848983 0x8c50d86ef00fe 0x1de438d83ef0ae2) (w 0x2ecc5cb890b1a3a 0x1444297852d111a 0x26fc3178afd0a1e 0x1fe26087bf0a9a))) (q (q (w 0x38ac4c28ed512ed 0x15c46ec8a1b0dc6 0x2a2c3b983ef0e36 0x288c28785131416) (w 0x2a5c5208a6d1766 0x1efc03f88b31162 0x15342c289630982 0x2e7c0588ca080ff)) (q (w 0x25dc48d8a1b039a 0x3bec037806b13a2 0x1fc7518bf31eaa 0x17ac2f885ef1286) (w 0x17c4b189bf1426 0x49c0918a57132e 0x136c50f815f0256 0x49c41a44c18a9a)))) (q (q (q (w 0x15c44c183d31a0a 0x21444298a97179a 0x2ffc50d4ca18a9a 0x11c45d94dd98ee2) (w 0x11c63f1889b1a0a 0xef45648f171a09 0x2a5c6668f990dde 0x3284546847115ca)) (q (w 0x395c24785ef0256 0x11c62a684db0df2 0x26fc50989851bc2 0x3286498901513ee) (w 0x395c6b88c791b79 0x32841ba831b1a6e 0x38e4498879d1352 0x1a143438a0313a2))) (q (q (w 0x1d046ec8a1f12ee 0x302c44b4c799436 0x378472b85711eaa 0x1a2c71c88dd1262) (w 0x286c2a689bf13a2 0x32865058a0301ea 0xc3438d8a6d0d81 0x1b062b88aef111a)) (q (w 0x4644a181cb0561 0x171c22f84ff0d82 0x7bc01c8ca1092e 0x1bfc6bd807d086a) (w 0x15342b3858518ba 0x376450f840f12ee 0x40544fb8a1b1b0a 0x282c50180f5130a)))))))) (q (q (q (q (q (q (q (w 0x30da360c99718f2 0x1ec6808165094a 0x20d400d8d8c986f 0x4ac61b8ca1086a) (w 0x136c72b848f0bde 0x1b041c089311bc2 0x1534501863b01ea 0x31e450589771436)) (q (w 0x1b0680a89f7132e 0x123c78b807f02c9 0x27dc72b812b0246 0x302c451407fa02a) (w 0x1fc269885b1eaa 0x136c37c8e570bde 0x27dc2a689bf1426 0x170c7044c0ba02a))) (q (q (w 0x286c6058931186f 0x30dc50d4c0b93a2 0xd144e58bf69943 0x4341ba831b1286) (w 0x302c65089311bc2 0x287c340897712c6 0x31e45058a1b1bb2 0x25dc360868913a2)) (q (w 0x1b0650d8877132e 0x3b4263cc79d1435 0x2bbc41584430882 0x11060fb854d1daa) (w 0x213c7e48a4711ad 0x1eb448d8f53052e 0x7dc220811b1666 0x4bc4408985061e)))) (q (q (q (w 0x26642e181230262 0x26a480683f71262 0x282c4e8873d18f2 0x26fc50986850d12) (w 0x287c34089771436 0x1a2a14bc6c11bb2 0x235c5d987790dda 0x291c5208a6d1dea)) (q (w 0x11061fb88ef11ba 0x1a2c2518b971765 0x235c1c7825f107e 0xf0c7e48d4d1506) (w 0x1eb446e8333077a 0x20ac40481070236 0xc3c7f2895d0882 0x96c20a44a38a9a))) (q (q (w 0xfdc220884f0946 0x15341878fe512ba 0x286c4df8a1310ee 0x325477a425b930a) (w 0x346220ac30f0d0e 0x15c42f484350562 0x105450583a30ade 0x24c409789430396)) (q (w 0x40341fb87c301a6 0x3f9412d8c791352 0x26fc5098985061e 0x287c4bb8a1b0a9a) (w 0x1b0480a89f71bb2 0x3a82069c2971406 0x243c4a18bf70312 0x22e422f8f5306f6))))) (q (q (q (q (w 0x2434485803910b2 0x1de414c8d7b00fa 0x1bd46b586ff0b86 0x361431d8c5d0dca) (w 0xe341fb856712c6 0x40544fb900d1262 0x243c59a425b9436 0x22e47a9837b1236)) (q (w 0x170c486890b10b2 0x1a1c32f89d10ef2 0xe3412d8a0b15a6 0xfdc81289310246) (w 0x27dc3408a1b201a 0x280c0698877202a 0x287c4bb8a1b052e 0x2b0a069c6c11bb2))) (q (q (w 0x1fac3df816104a6 0x44c5188bbb1146 0xa5e187854d025a 0x2daa158c4910f8d) (w 0x8c37743a38886 0x301444a8eb104c6 0x20ac4188833148e 0x7841138aef066e)) (q (w 0x2eea20ac54d061e 0xfc2220c2270a9a 0x20e44d48ef5165e 0x15340f08ddd0f3a) (w 0x110409781f103ea 0x286c0fb8a13137e 0xfec52843f1861e 0x284c77a878b143e)))) (q (q (q (w 0x7d40fb81f1061e 0xfc45cc81f1937e 0xc3c0f08441025e 0x12fa1f8ca1b0a9a) (w 0x11ac4e885c30e1a 0x196c31a866b08ca 0x3a8c2b584350cae 0x2a5c4688b971446)) (q (w 0x7c441c883d107e 0xfc46f0810712ba 0x7bc0fb8a030d4e 0x34c50d89bf1426) (w 0xc3c0f08977044e 0x153480a89f7130a 0xfc63c689a883e3 0x48c0e581730726))) (q (q (w 0x250c02f84410f5a 0x98c13089310236 0x2b0c1998337174a 0x20f45728a97180a) (w 0x286c4df8a131072 0x7844bb822701a6 0x40544fb8985061e 0x23ca220c1f10a9a)) (q (w 0x284c3ce89a90786 0xe4c76689a88947 0x98c130805f02e6 0x128c5bc8831180a) (w 0x46c4a187ad0396 0xe4e4df8a130232 0x98c20a802309e5 0x20c45848c0518a2)))))) (q (q (q (q (q (w 0xe4c57783371056 0xd5c091812d1262 0x34c50d84411dea 0xc3c0f08977044e) (w 0x7860f8854d130a 0x41c0e28ea90829 0x7c40f0812f1d62 0xc3c0698977044e)) (q (w 0x290444c41c5930a 0xc3c08383371056 0x170c38284be83c3 0x1194165867913a2) (w 0x28c409689311766 0x290444a856f0bd6 0xcdc21a882b1066 0x27dc2a68a1315de))) (q (q (w 0x286c34d830f202a 0x1de20f8ca0b03c2 0x1d0c33c8a1f0dca 0x29045368bb308ca) (w 0x21da165ca1b0d36 0x20ac1abc3331f92 0x286c50983510596 0xd5a1a8c21f061e)) (q (w 0xd4451888a30f7e 0x8840f8811b0f5a 0x26fc509821f044a 0x282c0f0830f1436) (w 0x1e741f84225930a 0x2b94602833304c2 0x1eb41a98839107a 0x26fc509811b0726)))) (q (q (q (w 0x170c2624351861e 0x98c02f849d13a2 0x69c5208c051766 0x7c421a882b1062) (w 0x48c1a88aef066e 0x34c0f082251776 0x15347f28a1b0d36 0x282c14b8931061e)) (q (w 0x27dc4bb8985038a 0x1bfc03e41e1a02a 0x7dc50181f19b0a 0x71450581e103de) (w 0x286c80a89f7130a 0x2a0c59e41c592ee 0x228c38d875b1026 0x40940978bb30e72))) (q (q (w 0x14c45368e9e83c3 0x3a8c5e288af111a 0x7cc3d881e108ce 0x4c41fb854d03f2) (w 0x38c20f0d025025e 0x2a5445789070a62 0x20a20fcc54d1d46 0x19e440f86350dca)) (q (w 0x3d0c10f82210cf6 0x7e43d8807304c6 0x4c42a6846508ce 0x1ce0f09025025e) (w 0x1ce444d87171d59 0x78405c80731766 0x96c1fb8a031932 0x287c3ce89d11352))))) (q (q (q (q (w 0x284c440878b0b86 0x25dc80a89f7137e 0x1a6c39e81c501a6 0x2ffa039ca0b1436) (w 0x24c40f0ca1b2052 0x17c41c2407380e6 0x11341d841f98bd2 0x191c67882608443)) (q (w 0xd647b4881d03e6 0xc5440988d10f5a 0x2eec451889f062e 0x89c4df8a131462) (w 0x15344468d151012 0x34c4bb88c11e8e 0x2f9a112c0730c6e 0xfec3c4425b83e6))) (q (q (w 0xb0c12d88f31032 0x170c4e8425b9426 0x7e453b885d052f 0x17c0f988f31352) (w 0x284c12d826504c2 0x89c069901513ee 0x784498838d12ee 0x280c31b81c51436)) (q (w 0x7ce460880900e6 0xc7c0fcc0951f21 0x27442e18e1d02f2 0x1eb40f9811d04b7) (w 0x26fc091812f1792 0x23047a38a1b071a 0x1cc31b80d312ee 0x7140f089311406)))) (q (q (q (w 0x89418b8f7a823b 0x15344df811d1776 0x25dc4608f47044e 0x1cc501863701a6) (w 0x11cc0988c48823b 0x3144091825a83e7 0x24c41c6811d136a 0x7cc0e28a1b03c2)) (q (w 0x25dc1138a030c6e 0x4762a680d300e6 0x356a0f9c1d302ed 0x246c02f822585de) (w 0x26a41fb8b3302f2 0x220439d8a1f03e6 0x89c06985c30d5a 0x24c41c6897700e6))) (q (q (w 0x4740e28a1b03c2 0x2b4c57f41f38246 0x274443b846b1436 0x286c4bb807303e6) (w 0x96e43b8a1a83e7 0x274439d85c307b9 0x96c8128a45143e 0x1cc4bb811d03e6)) (q (w 0x286c0f08931071a 0x17ac6c34073838a 0x30a442e889b0dce 0x282c50186371442) (w 0x15344df869b0d4e 0x27dc06989771436 0x16f42e3411da02a 0x16144e8811d0eaa))))))) (q (q (q (q (q (q (w 0x1e141ba87410ace 0x286c5ff8073132e 0x13040b241c5a02a 0x22f409187eb1ae2) (w 0x286c2a6862d1996 0x27dc4988073132e 0xdd469b41e1a02a 0x1cc4cb87410f0a)) (q (w 0x38546a641f39436 0x17241e9841d07e6 0x215c48587eb0776 0x28c47f688a3068a) (w 0x7842f881f31cae 0x1acc3aa85c31262 0xc6c3c58bff038a 0x26fc509878506ea))) (q (q (w 0x1d044bb901513ee 0x96c50d8073132e 0x2c1403f8f78838b 0x302c26d84710bde) (w 0x378472b878b143e 0x15344df8a131262 0x1cc4cb901513ee 0x25dc12d81c50652)) (q (w 0x30dc50d86b3092e 0x286c3598073132e 0x24c46f08e5683c3 0x5040f9c1c50652) (w 0xb0e03989970246 0xc1c058804f01b9 0x35d47ee824b00a6 0x1cd431d80f106d2)))) (q (q (q (w 0x352a18ac3810e82 0x10840738d1f1676 0x13ec15486551906 0x117c28084ff15c6) (w 0x1d0418a8d8d1a5a 0x1e02154c3811af2 0xc8c32583690172 0x5cc02f80811106)) (q (w 0x4644a181d71af2 0x7dc1b58eff1236 0x27443a08a031932 0x346450540b98702) (w 0x2d7c0f7846b086a 0x3aec03c836b16c6 0x286c80a89f71236 0x27444bb825b01a6))) (q (q (w 0x75c154431583c2 0xca42b3858512c6 0x78416180b9062a 0x34c0398997038a) (w 0x1dc42a68a1b12ee 0x2e680a89f704b6 0x27dc05c8acd1285 0x286c5ff81c5202a)) (q (w 0x1fc2f58ee48173 0x30ec2b88a67143e 0x4ac3f18a970f16 0x7cc03d8165024e) (w 0x284c05c89311bc2 0x286c80a89f70a9a 0x7141948073132e 0x1ce0f089d112ee))))) (q (q (q (q (w 0x29045848a2305f5 0x217446085eb0bde 0x4745058a031b6a 0x2744039869b0d4e) (w 0x15344df81c503c2 0x25dc50d901513ee 0x2e61ba875480e7 0x5ca069c3eb1261)) (q (w 0x93c7b389310272 0x2b1a08eca1b00e6 0x1a0c091852b059a 0xd4501817301ce) (w 0x3dc4df801b0422 0x40544fb8bff1426 0x93c7b3830b0506 0x274435a89310132))) (q (q (w 0x71650d807301a6 0x265c5058b991741 0x714441823d0482 0x87c06989d1023a) (w 0x1cc2a680990802 0x2ffc3ce89a91262 0x3f6c71840d39436 0x2ecc51084670936)) (q (w 0x2a5c5208a6d1876 0x14d431788b31162 0x4c46bb89d10a9a 0x26fc50987c30246) (w 0x1cc50d901513ee 0x282c542862e823b 0x35dc71589d11d76 0x27dc2a6858512c6)))) (q (q (q (w 0x5040398a1b202a 0x34c48d811d132e 0x1e745ff80f71352 0x286c03989311426) (w 0x2ecc24f862a81a7 0x223454b8a411166 0x129454e8bb2823b 0x153408e856b0936)) (q (w 0x1cc50980f6823b 0x17c40e58942838b 0x27dc4e8811d03c3 0x48c0bc41f3a02a) (w 0x1cc1278f671262 0x784665425b9436 0x7cc04f85c304b6 0x27dc2a680d3038a))) (q (q (w 0x24c40398a1b202a 0x1cc35a8a1a81a7 0x227424b8690838b 0xabc3aa83bd0b8e) (w 0xa6c40d88db1eba 0x48c2f78b9f00fe 0x287c37c8e5709b6 0x265c3a0837f0f16)) (q (w 0x26fc50980f704ee 0x15342b3858512c6 0x93c50d901513ee 0x44c0e2815b00e6) (w 0x1fe50d887701a6 0x1a0c45882cb1415 0xd1c501862f04d6 0x274418f867d1d76)))))) (q (q (q (q (q (w 0x24c404f90390132 0x284c118900d07ee 0x1e2c50f8c791352 0x1fc03987850716) (w 0x34e80a89f71436 0x2e4a07bc16b1725 0x3dc2e380971b7a 0x40543c2838b0e82)) (q (w 0x265c74285670b0a 0x284c118868101a6 0x34e0398a1b00fe 0xe2c5c9896b1b79) (w 0x286c03f87850e82 0x36e44e140f780e6 0x280c34189d10b86 0xbfc107820d1416))) (q (q (w 0x1a041c590191cb6 0x47414b817882d7 0x250c2f88ccb0246 0x4034498816b1c7e) (w 0x287c06980f7132e 0xe2c63c89a90f16 0x1cc03f87850462 0x153480a89f71436)) (q (w 0x1ce2c28a130ace 0x8346268be51c39 0x17843d387290e56 0x3bbc0b686b5129a) (w 0x1cc4f083890b76 0x1cdc62c407f9436 0x5dc0be8be51926 0x234040888281a7)))) (q (q (q (w 0x1d8c2ad8da081ef 0x362c14c88fd0642 0x18ec4b1874b1a9e 0x220a08ecdf3145a) (w 0x35720b5c147027a 0x107c62e8c4d0e6e 0x7161c68a1a82db 0x34a0f0d01513ed)) (q (w 0x322c0fc40d3838a 0x2fa0f9c179174e 0x378c1fa80d90f92 0x11b445e88590f9a) (w 0x35641778ae90c5e 0x284c4e88ebb00f2 0x2fe48d89a91286 0x1eec7578eb319d1))) (q (q (w 0x189c05f8ee708a6 0x4fc09181d103c2 0x265c5f2816702d2 0x27b403f89770282) (w 0x34c0e981cb0286 0xc473940bf9436 0x1fcc5ff40d99926 0x286c06c816d1416)) (q (w 0x2fc0bc81f313a2 0x1fc4bb81d31352 0x1fe0e280d30396 0x265c54d87411435) (w 0x286a03fc96300fe 0x27b42ac8d3d188e 0x189c06981cb00fe 0x16ec50d407f83c2))))) (q (q (q (q (w 0x21646f1407f80fe 0x34e0e88ab0817f 0x1a6206cc709166d 0x1cc4f68a1b0d6a) (w 0x3b920b4c07f13c2 0x15d42b7854f0aa2 0x51c2d78e2882db 0x74e18d8b1c838b)) (q (w 0x5da0f0c6a71931 0x27b450d85b1071a 0x50c03f89e100e6 0x1fc4f0807313da) (w 0x3aec0f08b5e83e7 0x1a643408eef13ee 0x1cc4f6805f13a2 0x35720f0c07f13c2))) (q (q (w 0x3dc046831f1c4a 0x1cc4f6816703c2 0x7cc0b4807f13c2 0x5e207bca1b071a) (w 0x1cc4f685b1071a 0x3dc0a1807f13c2 0x278403989ed1436 0x286c34c86b300fe)) (q (w 0x1fc4f0807313da 0x3de3058d1a80ff 0x2f3a0b3c69b0f8d 0x12144d2416980f6) (w 0x7ce3508d8e83c3 0x20720fcc3071531 0x26c78142319c2a 0x9ae05f88bc84b7)))) (q (q (q (w 0x1ccc71380311691 0x215c45c8afc84ef 0x2cec3e34297909e 0xfdc20b42a99dda) (w 0xb2e54b8f1e8587 0x2fea17dc52d1255 0x2c5a18ac52d08d2 0x34b415e43518162)) (q (w 0xd66296862e86af 0xe1616082c50cd9 0xee21c4c5211e5d 0x4646cd438d8ec6) (w 0xec61ed90068727 0xee631d86931ad5 0xe621edc5f113c1 0xf760ba81770132))) (q (q (w 0xfae6d68a6109a1 0xaf21f8c5fb101d 0x1b5c28543fb83de 0x2ac07044018a8a) (w 0x11060a38dbe882b 0x119e18d8373068d 0x11c64f6807313c1 0xc3c76a83a31b21)) (q (w 0xbce03a82f28747 0xbca24dc5b71b91 0x1aec15088d71296 0x2b0476789f104c6) (w 0x7dc3428a051df2 0x3bd2150c227061e 0x20ea179c30f1d9e 0x1c645c5449d8e42))))))))) (q (q (q (q (q (q (q (q (w 0x18542f3449f9996 0x1d1430e8e228947 0x136e2ff8abc8983 0x2ce227fc47f097d) (w 0x188477145019b4e 0x1a7424086c68a17 0x153e14886c28a9b 0x24c226dc5b309b5)) (q (w 0xd3c2d145bd80fe 0x179e6e188168b93 0x15e24680571b7d 0x34022ffc059038d) (w 0x18565468ac90a5a 0x185430ec3bd1641 0x22f47cc8e5d195e 0x1fa43f58ae510ae))) (q (q (w 0x1ec08981650fc6 0x3d3c546881e8c2b 0x29b442b8e311f32 0x1fa478b853115ca) (w 0x59468087e30fc2 0x3f24425464b80f6 0x370c718466b951a 0x215c14b8a6d1172)) (q (w 0x1eb43d8866b109e 0xf64325810f01fe 0x18544f085a713da 0x307a336ca13137e) (w 0x237c238842d0b5a 0xd7434a863b023a 0x19f62ad8ea4823b 0x18544a189e105b6)))) (q (q (q (w 0x197403d866d1466 0x284c4df86f30dca 0x27440f789f9143e 0x194c32a8039023a) (w 0x1a5431d8d730dfe 0x4764bb80f5200e 0x382471a85b108e1 0x37ec74084b88d23)) (q (w 0x1a44498811d06fe 0x353c6b9835d0e0e 0x5a08ec63b0d2a 0x1a44498435d9696) (w 0x1a462d68dca8973 0x2cac6ab87910239 0x1ab61af859e823b 0x3224dc55b0935))) (q (q (w 0x176c70c445b88b6 0x1e4455d45db8ec6 0x106a08ec11d0d77 0x2ee42c646c19806) (w 0x1b0e6158af08b1b 0x1e4639876b10f5 0x1bbe3bd88328ddb 0x18bc2f4852b0f45)) (q (w 0x18842d146f98c5a 0x48c63a4709890e 0x401a39cc07b1e46 0xfcc48f473b8032) (w 0x3bfa3a1c311077a 0x2a9a21cc4390e3a 0x2ae4416477b8e66 0x1bd40ca47818226))))) (q (q (q (q (w 0x9242a787148f0b 0x1dc0f2426d84da 0x1cf40d386ac8a9f 0x10e2356cd570d76) (w 0x10e621d868903ee 0x22e43d88f4b1c61 0x20440878a3714da 0x33ec60d880b1012)) (q (w 0xbec1ec81f70cca 0x3a8a3c4c07b0d12 0x15bc5468d1d103e 0x29b442b88bd1f32) (w 0x1fa43f58ae5152e 0x1c8418887e30fc2 0x44c21581650e36 0x1edc73581ea8f1b))) (q (q (w 0x15f23d1c07b0d12 0x121c33c47a79cea 0x3b6421747bb8de6 0x35cc49983af0e0e) (w 0xdfc79086bb0d36 0x113c0f947c99aae 0x355c34d842283e7 0x150439a87c8889f)) (q (w 0x202c20987a28a83 0x31da3d1c1f70fc6 0x1ab43dd87c98f4e 0x27841da85a70ab2) (w 0x401c52d87a91286 0x280c34d801900f6 0x27b42278931023a 0x113e35d879113a2)))) (q (q (q (w 0x25dc1bf823f0a81 0x355c4b189ed089e 0x319a227cb2b0f22 0x22c45e9891b0bee) (w 0xdfc11f83771c56 0x16144e8873d0022 0x1e446ab869b089e 0x6c3e743778d76)) (q (w 0xc6c5c98d5d0246 0x26fc39e811d0cba 0x12e41bb897700f6 0x27446ab869b089e) (w 0x5145db45418f22 0x239c18883bd07e6 0xba41718ee11a8a 0x1b946b986350f12))) (q (q (w 0x1d542a090070cda 0x284c4df873d0cba 0x280c34482fb07b2 0x25dc03d8b2b023a) (w 0x355c34d84b906ee 0x1aec3c889d1089e 0x10ac1888d44828b 0x1ec34482fb0c96)) (q (w 0x2362215c2e305d2 0x1e8c3d684351f92 0xb8c215810f0afe 0x1a2439986350f12) (w 0x10ae0fb866507b2 0x1eb40f58b410cd5 0x35cc372864b021e 0x401c0fb86650856)))))) (q (q (q (q (q (w 0xf640a283750ea6 0xddc4bb807b0d12 0x284c4e884710972 0x47432e8a03137e) (w 0x2cac3c88d570d36 0x51635d844f0b0a 0xdd462b841f08e1 0x7ae0a287911aae)) (q (w 0x1d460c85491235 0x12e44bb878d00be 0x1a6c08e8a03137e 0x1fb42d687910d76) (w 0x401c6ab81451d86 0x10c208ecb2b03d6 0xebc43e870503e6 0x166c39986211ae6))) (q (q (w 0x4740aa8aa71786 0x16b42408d891782 0x1a6c39e84710b0a 0x5143c88d570d76) (w 0x362464d896c823b 0x355c35d85850902 0x7ae0a2811d13c6 0x6060c088b10df1)) (q (w 0x1a6c08e8d57048e 0x7ce35d81eb028a 0x51434d81810239 0x60635d81eb1aae) (w 0x3ec7028f451a79 0x114c216855d0c4e 0xd7c1ad81f312da 0x7a46ab873d1882)))) (q (q (q (w 0x1aec0c081a70f22 0x51408e85b70d36 0x9c039411d97fe 0x51639e8cf480e7) (w 0x13c0c0c705098d 0x4741a68bbd1c42 0x8ec80941e98c76 0x7ce25b818083d7)) (q (w 0x5d401780810861 0xd7e1c88e0286b7 0xdde2ac85a70af5 0x38ea1c8c519098d) (w 0xebe31d8d85041e 0x1a8c39e85e116a5 0x11c6d4441f8ce2 0x7f45d083370857))) (q (q (w 0xc3c1fb88130f7e 0x80e7988202889f 0x159c2a0c79108e1 0x243220fc41f0bc3) (w 0x10ac1a945f7889e 0x1de2215c30f06aa 0x23c45a9464b8bee 0x9c4ea441f883e)) (q (w 0x1404803466d805a 0x401c3c885bc8a03 0x1be601389a88d5b 0x1bcc73f82a915b5) (w 0x4741a6873d1ae6 0xaa634d86bb083e 0x11f468b852504d9 0x335a136c6f30a72))))) (q (q (q (q (w 0x188478247898286 0x744592478d890e 0x7c60f886ba8f47 0x31fa3e6ca271a31) (w 0x21e408e47cf9676 0x48c7af480f9656 0x37ba408c59f0cf2 0x4741a685ad0ef6)) (q (w 0x368419f876e8ef7 0xcfe3af85f90ab6 0x1aec3798d8509dd 0x149c2ac8e6c903b) (w 0x13bc40e8b530ce2 0x1e8c7a989149053 0x35ec48684fb10b2 0x11c415c86dd0ef2))) (q (q (w 0x2d4c5958bff07ee 0xac435d8d850dca 0x207420f863b0d2a 0x142439e811d069a) (w 0x16ec44086e08573 0xac400380130572 0x4741a6873d1052 0x18ec40e8b53083e)) (q (w 0x178415cc4ef0d2a 0x19540f7864a89f7 0x2ffc08e83f70dfe 0x3614372863b1656) (w 0x1a6480385850d76 0xae427d869516a6 0xad44f442b989de 0x7a428f8df311fa)))) (q (q (q (w 0xd3431d8d851c36 0x1a8435d841f023a 0x2d4c15c85c309de 0xad424d8540856b) (w 0x1e8c48d42b989de 0x3ebc48688591ea6 0x25dc0f887790e0a 0x2ffc1fb88810f22)) (q (w 0x36143728b531656 0x1a5415c82b10d76 0xad426f84ef0c76 0x1cf408e834d083e) (w 0x117c3688d7a83e3 0x1c0f885bb08e2 0xd3439e82b90562 0x137c5a9811d083e))) (q (q (w 0x1a5431d82b509b2 0x3cc22f41f189de 0x19546bd80391a3e 0x386c2af80570dfe) (w 0x1a546c281f10b62 0xad426c84ef0c76 0x4741a6873d16a6 0x15e2e286bb083e)) (q (w 0x23220f8c6f31d4d 0x1a244f08e6f089e 0x2042158c1f713a2 0x10d42438ba9106e) (w 0x18d41588b390f92 0x1cf40f88d730e66 0x250c34d89d10c7e 0x203c5958bff18d2))))))) (q (q (q (q (q (q (w 0x401c0fb811d061e 0x107c4bb805700fe 0xac20f8c5850d76 0x18fc39986351aca) (w 0x1c5c2fb8774856b 0xac60fb89e10562 0x1b9415885590f91 0x1a6c31f82b51ae6)) (q (w 0x2cac5ff8c691286 0x7dc08e830f101e 0x1aec20f897700ae 0x7c426a84d90b0a) (w 0x31da0f8c07f200e 0x48c154802f0e66 0xdac3e1891b121e 0x250c0f8847113da))) (q (q (w 0x1aec4078bff18d2 0x2744344863f1656 0x401c0fb811d061e 0x107c4bb805700fe) (w 0x16ec2a041f18f22 0x7c65a981f10b62 0x19f4596826d11f9 0xd344078c691286)) (q (w 0x31042db863f1656 0xc3c0f8873d0d42 0x1fc80381f7023a 0x1e444bb80571262) (w 0x50c3bd4057883e 0x7c420f893108e2 0x338202bc79100ae 0x15320f4c6a103d2)))) (q (q (q (w 0x53430f8889168e 0x37bc399859902a6 0x1dec39e8481069a 0x644bb41f1823a) (w 0x16143c8805704db 0x38bc08e834d1c36 0xaa43cd81f08553 0x7c68038e2f0a82)) (q (w 0xaa62428b3b0989 0x1a8429f87051df9 0xad600684e68563 0x2440ee8a531719) (w 0x15c08e815b069a 0x1a846b986f51106 0x56c08e834d02b2 0xad43048abb00ae))) (q (q (w 0x1e2c31282b10992 0xaa4710847d0f22 0x156c2ac855d0af2 0x38bc08e834d0e66) (w 0x1cf43508755070e 0x221457a81828123 0x566232842f10fe 0x48c08e8f0117fd)) (q (w 0x60e02b8e2f1ade 0xe1c0c1858d133d 0x48c39e86a10eaa 0x17e42ef8e631576) (w 0x112c2288159002e 0x11f424084850afe 0xe1c02b811d08ca 0x17a439e86a10eaa))))) (q (q (q (q (w 0x2aea0c1c09114de 0x1e4475742a98bf2 0x112c15480170563 0x182c55d42b99d0e) (w 0x5343bd42b98572 0x38bc02b801912de 0x127a1b5ce8708a2 0x17a45ff841f87ee)) (q (w 0x126e08e8057025a 0x1a843aa83871589 0x2e0224dc49b0e7a 0x13665ff849f879a) (w 0xae615c849b06d5 0x17a402b84d90239 0xe44348436b8d42 0x37d402685d90cf2))) (q (q (w 0x25bc426877b181a 0x38bc02b81e90032 0xdac350873d14de 0x1e6c15c81830122) (w 0x4a0f4d00703e2 0xe4627e836b8a72 0x13c24dcd170025 0xe4425f84c70896)) (q (w 0x7a444482a90d42 0x24453781830572 0x2463cd81f1200e 0x126a0c1c55b0af9) (w 0x19ec399857b0896 0x7a635081830e7a 0x13c2638ae106d5 0x60e0c186a103d2)))) (q (q (q (w 0x22240f4c73314dd 0x4741a681831c42 0x22242428e0d1c5e 0x2ffa0c1cdb31c1a) (w 0xae63f082a9879a 0x1ccc2ad85190ce9 0x1a8439e857d0b06 0xe464a28bfe86d7)) (q (w 0x126e02b811d12de 0x47424d83910031 0x126e3728e2f00ae 0x244c4cf82b9135d) (w 0x1dec33c849b12d2 0x784263804d009e 0x15c08e836b1372 0x1a843aa83871c5e))) (q (q (w 0x3882026c1830e7a 0x36cc706804d0866 0x13608e834d1c5e 0x134240848502b1) (w 0x1e6c0488e0d1b66 0x1a843aa838703e2 0x401c02b811d0e7a 0x1bfc6d18018809b)) (q (w 0x1a6c00886770b0a 0x2134219842f034e 0x38bc02b873d1112 0x1ec3448c528123) (w 0x25c44e489e513de 0x117428f8ee90307 0x15642c18491086a 0x2442be854b0e66)))))) (q (q (q (q (q (w 0x38bc02b811d08ca 0x1ccc0b340919c1a 0x4741a6873d0afa 0x2aea048c0911c5e) (w 0x59e71789e50cda 0xf343f087e513a1 0x35bc0168bff025a 0x25dc02b8e2f023a)) (q (w 0x38bc02b8d6f005a 0x3cac34d8167034f 0x149c2c541678122 0x1cdc32841e18de6) (w 0x15f42ad81e083e3 0x59e048816719c2 0x60a15cc5270b05 0x156c15c8435034e))) (q (q (w 0x1194048848d0916 0x474717854b02ce 0x15f42c1869b00ae 0x59e24686788123) (w 0x134803879b0121 0x60e0cd87e08123 0xb6c14c833d0bb5 0x1bd437f8da300fa)) (q (w 0x69e1dc863b0d36 0x3abc0d38d851575 0xcf624f826c8573 0x1e445ff82b91576) (w 0x1e6c2f481450d36 0x401c71780570122 0xcf402b4145823a 0x2ffc34d8e2f023a)))) (q (q (q (w 0x386215cc5e91576 0xa5418f855d0d92 0x1bcc7788b431112 0x1cf44b883a113e6) (w 0x1a6c02b811d069a 0x1bcc0d3433d8c76 0x1d5415c833d1b0a 0x38bc39e869b0f16)) (q (w 0x4b420f41a78f36 0x17ec30481a68573 0x401c04881450c16 0x85c22d8d188123) (w 0x134c2968a8a828b 0x69e65684131ca6 0x69c1fb8cbf0fc1 0x9b455d433d87ee))) (q (q (w 0x1e4404884710b0a 0xdae8038e2f00ae 0x10b448d8b3b1cf5 0x48c5f543878322) (w 0x204c3f58387127e 0x1de4671890d05de 0x25dc69689a907ee 0x1f40f382170532)) (q (w 0x1bd438286ff1af6 0x1aec6c286e50e0e 0x1cf434d879d0f22 0x4745ff8e2f00ae) (w 0xdac23883b90c76 0x401c02680910f22 0x1a5431d87cc809b 0x24673e885480fb))))) (q (q (q (q (w 0x83c4be83ab068d 0xdae31d83b91b6e 0xe1e3f087e512ed 0x15c3a782a90239) (w 0x1d4c0f18387009a 0x171c08e812d200e 0x13402b815b0b0a 0xe8624b86bb0c4e)) (q (w 0x1e121d5c75303c5 0x38fc008829106d6 0xeac39e86a30716 0x15c0ad85850b8e) (w 0x13424b86bb0c4e 0xe32008c3a1200e 0xa642ad831d076e 0x39fc37a81e117ee))) (q (q (w 0x35bc31d83b91b0a 0xd3439e85a712a6 0x1348038057023a 0x293a0f0c69b0d76) (w 0x4c2c58bf7076e 0xa6418e8bd90bba 0x361437a90070772 0x13402b815b0b8e)) (q (w 0x1cf424b86bb0c4e 0x1cbc632436b8c76 0x78418e8bf706d6 0xee414c84970022) (w 0x1aec6c286f5200e 0x10bc1db80fa86d7 0xdac3e3858f0b2e 0xa6418e8bd9028a)))) (q (q (q (w 0x1a6c08e834d0e7a 0x177480383b90c76 0x56c00881e10b8e 0x125c313804d00ae) (w 0x51635d8d850dea 0x79c56f845f1a31 0x78434d81450016 0x401c13684970022)) (q (w 0x1e4400880570d76 0x171c64f84328017 0xbfc724819500a2 0x8ec69281eb0dea) (w 0x1340ad82910526 0x1cf43c884970c4e 0x1a8c02b90070716 0x59a008c6bb0016))) (q (q (w 0x1a8c6b984330482 0xe2c0088e3e828b 0x1aea008c00b200e 0x59e3519007075e) (w 0x512005c00b0022 0x65410685c7193e 0x1cd40f68c6b1826 0x13402b815b1ae6)) (q (w 0x1e4435186bb0c4e 0x460b390070716 0x125c00886f51c7d 0x171a008d0070716) (w 0xad20a2c55b0abe 0x38641ae81958026 0xc741d98bd909d2 0x2784372840d067a)))))))) (q (q (q (q (q (q (w 0x169c2ee863b1b0a 0x25dc50989ed0032 0x2c02690070e7a 0xd343ce80570022) (w 0x1e2c5ff8b2b023a 0xe1a0f0c7910d76 0x4b42e38e650756 0xfbc00881e10b0a)) (q (w 0x15c0ad811d0016 0x1aec313804d200e 0x1a6c154400b892e 0x15c09687e50fc2) (w 0x13345ff4011823a 0x47402b8a4114da 0x3bea0f0c79d12d2 0x1f8452b816301fa))) (q (q (w 0x4b42098bf303c2 0x24d44b9811d00ae 0x17b46ce41e18016 0x17cc15c8bfe83cf) (w 0x24d46ac81e703c2 0x474096801112d2 0x1aec02b879d0016 0x10dc19e401193c6)) (q (w 0x250c50989e116ae 0x2c08e8bff00f6 0x1aec6c286e500ae 0x6402685a70f22) (w 0x401c02b80110b0a 0xc745ec41e18d76 0x1bd46d28cc70532 0x10d468c82130de6)))) (q (q (q (w 0x252449c899d16ae 0x6431d8d8503c2 0x2c803873d00f6 0x161435d80570f3a) (w 0x4602680110b4e 0x4400cc79112ed 0x7865d78d9a8023 0x13840f0810d1285)) (q (w 0x3c044d441e79406 0x22c40b1862f0942 0x27b409683cd0fc2 0x2ffc0f386710b4e) (w 0x13408e81670f22 0x1aec02b879d0016 0x57a005c0110d46 0x16dc4e840119f72))) (q (q (w 0x2784005804d02cf 0x16b44e841e78f22 0x159c3c881ed88e2 0x2e0f3804d0016) (w 0x7b2026c8450c59 0x9547ad416782ce 0x2e140b283c31992 0xfdc59e8417077a)) (q (w 0xf1474441e7861e 0x30547c0899c83db 0x1f8c3f08ae514da 0x2a5c0b6426d861e) (w 0xcec60485568527 0x3b2c41c42a980e2 0xc145e382c70aa2 0x2bba15ac4131006))))) (q (q (q (q (w 0x1bac54542c78f56 0x206419ec52d05ff 0x7fc163436b97e6 0x20fc3f48160858f) (w 0xc1415a81fd00ce 0x1ea4089830f0826 0xaa608782a882c3 0x2e8215ac3bd176d)) (q (w 0x21440f343879eb6 0x32e20f3ca6d0fd2 0xd342408e1b03e6 0x7ce62e86a1023a) (w 0x12dc3508e951af5 0x4741a6879d072e 0x15c0ad800b0652 0x1c14670438d98ba))) (q (q (w 0xc941ae43a18966 0x56400a897d06bb 0xe341d087cf098e 0xe5c25b90091c86) (w 0x7cc3ce8df31b16 0xd3439e863b18ba 0x474005832902b6 0x27b200ac6a100ae)) (q (w 0x15f42f48abb093e 0x2ffc3c88057023a 0x7ce2b186a10902 0x270433d826f0301) (w 0xd343ce839703e6 0xca402b815b023a 0x1a8439e87550016 0x5c004801508c6)))) (q (q (q (w 0x6062b1857e8013 0x1a84133826f0d21 0x4741a683970a82 0x2c194805702b6) (w 0x5c00481810f3a 0x26350873d0eaa 0x1a844e08705122d 0x60424085408303)) (q (w 0x35cc55d4015802a 0x25c22984c90e0a 0x1e44240848502b2 0xd343ce83970012) (w 0x1d540058329023a 0x15c0ad86a10e7a 0x391c5594159802a 0x35fc33d824104de))) (q (q (w 0x1e741cb801502b2 0x56c08e834d0012 0x1d54005832900ae 0x1cf46c586a10e7a) (w 0x5630f89f28013 0x19e4263826f16b5 0x56c1a685230a2e 0x15c08e800b0652)) (q (w 0x12042cc86a10eaa 0x187c14641598e7a 0x1cf4240859902b2 0x1f0c5ff41598e66) (w 0x4b40c0c79d1352 0x474004815913da 0x263c8800b00ae 0x1b941c841599bbe)))))) (q (q (q (w 0x1ccc2ac8d7313da 0x1a8402b811d02b2 0x5663c889a91576 0x135c399814d154d) (w 0x9bc04b808b04ce 0x1d540ac84711bca 0x258c00486a10e7a 0x310423840098f22)) (q (w 0x1cf4004839718ae 0x15c0ad811d069a 0x1a843c8800b0652 0x125c3c881670f3a) (w 0x26a41fb81ec8013 0x474005879d17fe 0xb6a0acc79100ae 0x381c44186ff01e6))) (q (w 0x18ec13c8d850bba 0x1e741cb879112c6 0x2c194811d069a 0x1cf42d3869b0eaa) (w 0x79c05702b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1805979735667294212),(4,16711999689),(5,16711999540),(6,119860593524869),(8,792366253381403565750231441430),(9,119860593524871),(10,8265145765950108827744),(11,119860593524883),(12,16711483432),(19,16979255381),(22,9335079439123485098071),(23,7969714099905612619909),(32,30527775260717240165933085),(34,6493974569610130817159),(38,572017632325894206),(42,963883583378350223),(43,16711999512),(45,74356280566225577106915463),(57,712789),(62,1121523316177871012),(63,16912916633),(66,7564070381717485133959),(72,40878264097695866566059376236701097992),(78,589330793846625478553500041397),(80,314468205850118613582657953800),(84,13023869716791220813832),(87,71334740884036637108084869),(92,9187586561773535682741),(95,1950094376940412945),(97,4422080338314117699579800034803847),(104,571993285661066193087746924678),(105,101165338599559),(107,9150557956290641444996),(108,70126220951342273258922161),(109,13023761630398553096200),(111,7563885725885284810887),(113,936844940499099788),(117,628940642424331268322118254734),(119,12544200348019135275027),(120,1022421581367271574),(121,9187519006129790820449),(122,127008962437301),(123,1139528917520515229),(124,9335160511064878801074),(139,9224371956933029675195),(142,16711999542),(143,4685864843627626668057),(144,207993875794555024665588318212),(157,824242854582845526),(162,8265127752651446485144),(165,1139537711398584407),(168,53175367506875337320618076055888175129),(172,16711999517),(176,540389502233939234672094438806726587392004),(179,138555176984648),(180,3579082721600297181204),(181,1135025313866244228),(182,841831266642862133021270769670),(183,210015244214327),(192,9298280457289276497942),(193,1265581318641999894),(200,14429937811),(202,981900731069595794),(203,549711270910478341008260219022),(205,1860056469454905366),(211,381137354677211693628061569974134729269273),(220,1004423675800428684),(222,626464157034187869881665462326),(226,7933005276386017091719),(233,7932928714644005372054),(234,1013423726082072711),(239,4259615213975983417508141735832522805509210156),(240,3726679202636424093716),(241,1139527816062607517),(242,436893145997934600),(243,39191151768134109178305239920273292413908849688582),(244,1022435876964737157),(245,9076843046387410395305),(248,8744788131264694026421),(252,102266460979345),(254,11437553318590417379350),(256,10773132750418941878293),(257,3791545960144798584258030474167350529907392516),(258,6004316231099598000573751083728900),(266,1031445275444158597),(268,810742502202318980),(269,1026915284316102788),(270,1026919682362613892),(272,70126147069782688925884552),(274,31434469665955660219686920),(280,2150145887743171632728846970822662),(281,10847144907794660253702),(282,10847144912193109417990),(290,1139536611954278573),(292,819750800968704134),(293,1035923583082487942),(294,1035927981732978822),(296,70126220933327874010955926),(299,3800358072196891090951),(300,89464237222577360865640473),(301,7969898749689559433361),(309,1589806406750773265),(310,46693433698188507171735870031448539161),(313,8458666056507144258757132888342548),(315,4706086068968265568331064403099785),(322,14905446628856040898589),(324,21542740060),(325,17614096561584327188257083269163991089),(326,124809201172684),(327,32038784983802034472189980),(329,1032474032692810695355735900166),(331,1445725305884565583),(332,102266259734690),(334,11807303351597028188180),(336,314467903544872230031234244633),(337,172881056005580874663032708443925809012742),(339,31435023117832309941911560),(340,3726571094802541256709),(341,1139540462795194525),(342,105016045478050),(343,4685765762786892619796),(344,1121519467350319260),(345,76473118312215738227761288),(346,2398355985198288879636),(348,38386973855493774786355225),(349,69219342092158518741434525),(353,1441221704109490231),(355,257522056684557133011377881093),(356,14905469169393964777511),(357,69288159443514898147943011749539758086),(358,1022576859608024515883907072004),(360,58337201673477412225163406),(365,71335183677961896652873934),(366,72241213829253783685759111),(370,1992356458997481521156),(373,1139536613296603300),(377,31133566376633007601950745),(378,1026935627428962436),(381,3837359664329499680776),(383,4685909887871848267823),(386,14647012062339038109700),(394,31435871776159289402007620),(396,15237452008780970213426),(403,71333560125763489279221905),(408,11363464595622852853780),(413,1261037034399662085),(414,4685909887321689800751),(415,5132058767558347808823805551747237),(423,8043748802220925706402),(424,7674624745370176069774),(427,584371778990724007074964283556),(428,193520556695625),(429,534853873785734690390368469137),(430,9076816011044274528403),(431,1121523315305357481),(432,9224480046622218576019),(433,855785096552431766),(437,539028372847375217223801330048162989555756),(439,1117010918041362486),(440,6247229765882245932743214602797062),(443,1121517267924459716),(444,7969961819877565268121),(445,193520556744733),(450,13208337187766832341039),(451,3456788386828982334556920073784169579965382662),(452,126457260597391),(455,4685936901221664571439),(457,102762421323924269041098781),(463,1396149423549374486),(465,31133566480215799031472148),(467,2080894),(470,623988277804270929959900651660),(472,139101174472756),(474,1121523864994226360),(475,1108009767241474203),(476,127008962420909),(484,11363433064927097757716),(485,1121514519010779269),(487,869298643609600157),(489,1261055727171215367),(490,1139514621251829917),(491,126034501659974902867107860),(492,47833654960135),(493,1135023660840230941),(494,5030572429837740316498609529077905),(501,38386604799001366425427990),(502,1139548160316375228),(504,986405429000274077),(506,122113314174702019078856733),(509,8707709976289488240677),(511,115464148397858562643484718),(512,9335043405928150999180),(513,170982581944382),(514,106115691282594),(518,9372022455321329352886),(521,67),(522,62870636581019528467644549),(524,3579028674008131797040),(528,999920074092650643),(529,1121523864993980569),(531,22951944259),(532,1139532766214004893),(533,767548819398283230912360677397),(534,887298196832829572),(535,896305396087570564),(536,950348591616016516),(540,3726625148993387438100),(543,141574580437472459415200922996716125618201),(544,8523368657784918974599),(546,11953868506667541897220),(547,11953940561512800755716),(548,6653432566578965862614287772098630),(551,8782597821146193141130257970266136),(557,1031444175261311109),(559,954875284611965060),(560,1026932878649892996),(561,1026937276964839556),(563,100617461989529),(568,16913187028),(570,12027664488512367419398),(571,15975335260535250034708),(572,12027736550504854511622),(583,47830433693715),(584,963883583378350214),(585,1035941177416278150),(586,1035945575865442438),(590,3394583743570108399636),(593,1126023616599310493),(604,1135044010865778712),(608,1148538315999994006),(616,2398355985748178911254),(617,15053020595190753755202),(619,923326993851793540),(621,123709353992393),(622,932334193106534532),(625,767606847874518221259964350482),(626,8191322753158112985223),(629,89464347903048400192700433),(630,262471399174598938578800623644),(633,886454532439467932373360123908),(636,126034501605920164077404172),(639,70125667467950870096281735),(640,65289927318511757613383732),(642,999917329071923353),(645,968389382498730167),(653,7637744768020833730696),(658,70125556787483129102409863),(659,1031444175731146949),(667,31133566403654604560826376),(669,68916889267328125742186696),(672,16711860436),(679,3579028678403694952465),(690,139104865665236),(694,67103315912816914985099409),(697,227806659927749087301724176396),(699,115461003124883),(710,436899747228860438),(717,999917878962077846),(720,1148536666665328775),(734,16912916504),(735,2031712),(736,3416349),(738,163),(740,4990022473770143847950149580243094),(745,16979787800),(746,1585320401255923739),(747,1531274456948449348),(750,127008962699471),(752,16711860309),(754,9150274191577006022788),(755,7139670653093599115270329716981788),(766,76473634906643487004221587),(767,8191250689517230866567),(769,68010268667072701447536797),(770,1117016417478754461),(775,5132068671078403787905528015323292),(777,9076811514592278274198),(778,21103644608689586547965367765665390617),(779,68010194893611054185111712),(781,1139535514053419196),(782,11363577191111498047513),(788,1585320401323024457),(796,38387232159450403762200638),(798,15436906723),(800,2398355985746165415956),(801,1261048029516038161),(802,65289853509024612403519621),(804,32038674262801896899411984),(807,8597155632980245938341),(816,2251607453362558651177463149805572),(818,391842307055493139),(819,59487334344221021694586083048166318178),(820,923334141616988300),(821,122113314269300151913193513),(823,391851652166107156),(824,16711843924),(828,1071984270166769830),(830,120411020501149),(854,16710533144),(861,2039904),(864,2398355979149095649300),(865,983027764680737519795907567641),(866,1144045712428294318),(867,8560262142083443769477),(870,490947338857463852),(871,200118431744044),(881,1121500773102297238),(886,17281931519695260432695030251784413201),(887,11400542751698107121737),(888,51177428023221085793878941840464576518),(892,105558955434048),(893,120411020501188),(894,1144045712428351662),(900,9076838533990616522902),(913,89464348038143194538647559),(924,40878142403238241188206586428999933977),(925,8412152194057900466201),(929,38387121307833780555612201),(931,9408695262138332397718),(936,1139529467276009619),(942,4685968426419525902353),(946,118211795779737),(947,1139547059999383758),(948,139105066746037),(949,1072087508490764745174706987016),(955,14094960859604891517006),(958,986405427121201292),(959,3579082725447514112020),(960,210469453936931386624741416977),(964,972895730905170073),(966,1121523315238412495),(969,1139548160719028412),(972,7859218300090709098629),(976,1607818055877165076),(978,1769950938648330244),(979,7969952822025702842501),(980,3726625148993387438105),(982,1823994134176776196),(983,3318039),(984,1842008532686258180),(985,945855437886111891),(986,136901614051380),(987,89464237222577360865640456),(988,1769972931565568044),(989,1044962121573064870),(990,2039915),(991,3547445),(992,4685936913316963606553),(993,4685864843627626668054),(996,68916741670855888661446813),(997,89464311009554755215458329),(1000,25388475337673277540737030),(1001,2031809),(1002,3186967),(1003,25994340200031293565616132),(1004,3252503),(1005,51509329287318229683920247373133037572),(1006,70125667467949770584162437),(1007,3350807),(1010,1261048030589820950),(1012,3514649),(1013,3547417),(1014,107),(1015,62568921720526574835605640),(1017,38387195193896964582727721),(1019,3514653),(1020,3547421),(1023,3350821),(1026,16980279380),(1027,3350823),(1030,3547433),(1033,3547447),(1034,14499618272979467206722),(1035,262471399174598936929398964252),(1036,1783483730447679532),(1037,14942340130748496445506),(1039,1842030525603495980),(1040,463918593126637575),(1042,1176501089039917271056484411686916),(1043,11252991316006586122306),(1046,1441187618913329169),(1047,3449141),(1050,30225949719762040749342724),(1056,1950092727203282982),(1057,3187007),(1059,8560262140434175893637),(1060,63473212927219888730776961222961381420),(1066,2287643984011888607240),(1068,3547457),(1069,6936846558568128991572803021537352),(1071,262473514794756239832910438404),(1072,3285317),(1073,3318085),(1075,3252585),(1077,1031441426817859781),(1078,3318109),(1082,3449161),(1083,16913473600),(1089,138548264091780),(1091,819735405523927094),(1093,990909030104408265),(1095,188022595969046),(1096,3449173),(1098,3514709),(1104,228702781161532),(1106,9335043388883439165585),(1109,119696643127111071534956573),(1116,3514721),(1117,1387154318989631524),(1119,107598382910851808959569961),(1121,126034501659974905484714052),(1122,3481957),(1125,7969898764533436194949),(1127,3449191),(1128,3481959),(1130,1108012517295775942),(1132,126034354072493372836585513),(1138,17614238568165740544017971682778382365),(1140,8458309563629885174702225714749481),(1141,1134992872366907445),(1145,14905446628856175190060),(1146,51177427936563469212387985891740778502),(1147,8449581680390435315848),(1148,1031448024021803144),(1149,1139534415280120018),(1150,138553096519884),(1151,136354073264332),(1152,1116993323170717828),(1153,21103644591356310488466182758950354988),(1154,860288146155643045),(1159,88520953921552),(1166,101709120864280),(1169,11363649245956488470569),(1171,119302649348120),(1172,119311306506264),(1174,9334863232799689334808),(1181,720662261438062653),(1186,4685968438514355200025),(1189,1396149423549374502),(1191,8523395679382079217814),(1192,1139536614303375561),(1194,9076770979996205965513),(1195,4685864843627626627097),(1196,1139531116745236676),(1197,3210003713941840248852),(1198,15089819494550180372486),(1199,102770058275970783923052564),(1200,1585320401322975249),(1202,3210003713942108708886),(1203,101715093651496),(1212,16980181064),(1213,125907840344228),(1215,210015244632155),(1216,76169411045734638519992476),(1217,1261054628464893974),(1219,42207532655818064223487422742362464392),(1220,7084369465202650300469),(1221,8117540287060575830148),(1223,1139528367697477686),(1229,571991241496387622),(1232,136903627808964),(1237,990895282853224595),(1240,2398346974700297912356),(1241,31435650392705809278091272),(1246,136349240836228),(1249,574473094970082794893887996036),(1250,8117490733720645378193),(1251,2398355982998929981462),(1253,1040432681274720431),(1257,1117002668414541833),(1259,5571488720744643805239),(1261,8560262138234951311495),(1262,1040449722765156487),(1265,16711860310),(1278,76775349870719781553152165),(1279,99135754568056224505602065),(1288,436899197473046557),(1290,4989943235330579381096770515427401),(1291,108210667240147478123126831),(1292,15237582597775054790694),(1296,1540287703248683081),(1298,626473226892776360596723966005),(1300,2892057),(1301,18858385500),(1303,2213847999418284015624),(1306,210015244410942),(1307,3416421),(1308,2398324456700751585302),(1309,391851652166107144),(1310,11363577188362316300313),(1311,11363577188362450542617),(1312,3383639),(1313,2810185),(1315,3383607),(1316,2547993),(1317,2287643992258225815572),(1318,3136225745947647483926),(1322,1071984270166614182),(1324,13134536697924534214661),(1325,30527775260712291088408584),(1326,1589840491611349014),(1327,1544804495337644054),(1329,138003475005653),(1330,1396149973036736534),(1332,1148536666665402518),(1333,1148536666665402521),(1334,3383679),(1335,972894631594893445),(1336,11363568183911840456729),(1337,981885336094474395),(1338,1261038134985170951),(1340,13208364209916567396422),(1341,9335011878529454547097),(1342,119307279958088),(1343,2531613),(1344,227799103071384261606796066828),(1345,2150098843603716459575852614696964),(1347,1585320400316342301),(1348,3137889),(1349,572017632325795902),(1350,1441221704109383721),(1351,990909030104375429),(1352,64987179143083960426365063),(1353,1400652473018236964),(1354,126034354072506568654004260),(1355,3416405),(1359,436899747228958790),(1360,2892097),(1361,21542740048),(1362,2629941),(1363,8523368657784919367830),(1364,1139528917520589001),(1365,999917878962102407),(1366,1720444884831707191),(1367,8117490718327281238161),(1369,571993587560425658023180025988),(1370,2629943),(1371,7010469897823791005838),(1373,16913473632),(1375,8191061518541202309262),(1377,11363577185613537116185),(1378,16711680064),(1380,262470492037476332793191841836),(1381,103366442524819),(1383,7933005284632488460420),(1384,120960709206169),(1386,7932955736241568268441),(1387,32039670540121858879045636),(1388,9335092958719869878472),(1389,972863841443577991),(1390,1139529467276443805),(1392,8560262140434176327816),(1394,3416373),(1395,1261030437598470149),(1396,436896997980028950),(1397,1261037035473543173),(1398,76473819401112416920371362),(1399,25692699239112873404039188),(1400,983009019209995691254937231378),(1401,119307279974472),(1403,69521167687169556727668870),(1404,3579082728199984545812),(1405,9076770979996205916295),(1406,15238595941778422685775),(1407,16913473662),(1408,3394583752915957219336),(1409,45640786973547689859555336),(1411,123709488152729),(1412,3383655),(1413,210015244476478),(1414,76473081477279883321385105),(1415,9335052421375286984858),(1416,1441187617906696221),(1417,15384967400829514850324),(1418,67102135271651103980306574),(1420,21103746035594396545697033529974014005),(1421,68916298890444174362026125),(1423,2031742),(1424,11363577188362718978073),(1425,4685765761687045423142),(1427,1031445275242733721),(1428,16711745608),(1429,2039872),(1430,972894631259349149),(1431,11437445232199360462895),(1432,14094960859603549184078),(1433,972888030699503761),(1436,118761685950660),(1438,11437553318590417354790),(1439,226503757905980),(1440,2629929),(1442,628941247698974383220416757902),(1446,8560262140434176311432),(1447,8560262144832491298952),(1448,13208332683068834390054),(1449,16711352344),(1450,841892317581220102634742194196),(1451,3579051193653321211912),(1452,3456759802610970293228846808983953707041439748),(1453,9187311814706059346072),(1454,3137879),(1455,3837359660480806289416),(1456,2398355975300804935697),(1457,3837359660480806305800),(1458,163279154610184),(1459,5152286701149666038394332898271368),(1460,4686022467965317169190),(1462,31434469571377318393446417),(1463,1139514621721690274),(1464,3449129),(1465,108211847831768195333365839),(1466,6789217068525882196125),(1467,936844940499099784),(1469,238048629997616),(1470,101167352160420),(1471,139102919516317),(1473,9335097462319832735945),(1474,1441221704109449264),(1475,1396149973036736550),(1476,13134545706772720951337),(1477,572024229395660862),(1478,628940642424331266672850813070),(1479,2150190453584585897409895756611588),(1480,1441187618913361937),(1481,1107986675685302422),(1482,108313439338637),(1485,1010191112170163810792387452994),(1486,89464348029142593159110694),(1488,11437553318590417379366),(1489,1139536614974365860),(1490,12544222866021097578525),(1492,107598124629397786098835497),(1493,194068164886588),(1494,436899745752399932),(1496,139103590490275),(1498,115758705980227952252215369),(1499,2398355985748044693524),(1503,3514697),(1505,1108005919353659542),(1506,12544240884268099321929),(1507,1787965337157812228),(1509,1531274456545517588),(1510,3449113),(1512,1531277205727518788),(1513,193520556646417),(1514,15089733919008555704326),(1515,69218862422775455957721223),(1516,9076816018191838306482),(1517,96725429056286703745384493),(1518,99135717629532080812924953),(1519,76473708716138327721615505),(1520,314470321470415540720478142508),(1521,846777897297813668),(1524,136901480063140),(1526,1130507972356915350),(1527,314473646274736963220564008998),(1528,2150098845719558013830939430526982),(1529,14610298737421724516418),(1530,1117010917370028164),(1532,2629913),(1534,17047691390),(1535,2039934),(1536,8560262142083443753095),(1538,3481897),(1539,1139538264443338916),(1542,1040453574143418569),(1543,67102983767830900373586054),(1544,15384967400829044949012),(1545,101167217918125),(1546,11363577184513824161817),(1547,3481929),(1548,8523368657784785150088),(1549,31433842382078812268691464),(1550,1860056469454905382),(1552,8117414157133615865989),(1553,1878051627853185044),(1554,3579082725447514095624),(1555,1540287703248216071),(1558,210015244238899),(1559,136903963369685),(1560,14508622639546173006970888),(1561,136354073288905),(1562,1121515066753286297),(1564,136354543165644),(1566,1751936540138848260),(1567,1002816059322052934992117514246),(1568,9187586561773334503608),(1569,76473708716117985011572829),(1570,512560070679870683213390626860),(1571,136903896260761),(1573,1261021641102753799),(1575,4685909890619486216217),(1576,15237479035876024066086),(1578,8117414155484079988869),(1581,2924825),(1582,1121523316177961144),(1583,107598382910852910686052425),(1584,2576128490155799620174094575067180),(1585,1139534415280120004),(1588,2398355981899552555037),(1589,124806919266468),(1590,2031680),(1591,8486484173537817460935),(1592,1040457422434017446),(1593,99135754568056224505733137),(1595,8412688192243150422148),(1596,2064577),(1597,9076622342514455814294),(1598,13208364209916567396390),(1600,9076770979995400216723),(1602,8117414159882596360325),(1603,1139540462862303419),(1604,1116971876787560489),(1606,1121518367436087446),(1607,70126220951342823417462991),(1608,1589821251701121029),(1611,1130533264211607716),(1614,118209446625427),(1615,118209647976595),(1617,25994340335139282386731012),(1618,7969961814929762943129),(1619,4990042280206309504225031604084886),(1620,1044961021390258340),(1621,70126147164344535259332741),(1622,572010485097603134),(1623,193520556793941),(1624,1396149973036507155),(1625,4685909894469320687636),(1626,1139547059999326365),(1627,193520556793885),(1629,108202698242201285109932073),(1630,1026939476592099475),(1632,136354408882380),(1633,9335169512216416821431),(1634,14942159953224739758086),(1636,14094708658021262041135),(1639,4503227306075627347725015414014087),(1640,990910129817403593),(1641,120960709206217),(1642,564567156693471051244406833309),(1644,136353871487108),(1645,1720444884831576111),(1646,6896281739058667973788143892611076),(1647,210015244132399),(1649,572017630178164784),(1650,4021795574921199894572),(1651,76170591772475986719899784),(1653,13135149190774271000644),(1654,262470492148165809933201719312),(1655,8191322758109136871577),(1657,25390246441303524251942918),(1659,7785431311701242953865),(1660,10293760624173689438274),(1662,1135025315879510148),(1663,4990042280206309504225034221305990),(1665,8560320691626237665413),(1666,1261054627659587589),(1667,13134568226422474448964),(1668,5030569956678113783770644405756054),(1669,968378385771675814),(1670,1031424932129742981),(1671,490934144717955118),(1672,25636626539),(1673,609136020532996765652469596294),(1675,127007486189734),(1676,1121523316177797284),(1677,120960709206212),(1679,108312969494662),(1680,1261048030589820948),(1681,75264118746180302954217619),(1683,10920940888539839766533),(1684,120960709206085),(1685,70126220757663846895992982),(1686,116561655931021),(1687,3837359656632313847816),(1688,4706083592785844862203511947985028),(1689,14094897809208564785231),(1690,14094442976987919335551),(1692,995348849801969686),(1693,11474370266987869544486),(1694,76170591758970140204089500),(1695,932341890627543180),(1696,127008023109777),(1697,84633883999871256225849352),(1698,4095636594410358423596),(1699,76471494859125663271723153),(1700,9334908288592877338781),(1701,76775349870719781284741294),(1702,14905446628855839596585),(1703,1044962122311065775),(1704,255041944922882352690147565590),(1705,572024227247931452),(1706,74961075566961964667256977),(1707,16711598134),(1708,436896997912944662),(1709,31434469665959508711882760),(1711,2089208),(1712,7969961829224622252167),(1713,4686022469615054446621),(1714,68916815471344631917691080),(1715,9335178527112722612397),(1716,120960977641668),(1718,544758604907153010366953889800),(1724,6789122479188201316485),(1726,9076770979996407218326),(1728,1540287703248609302),(1729,6004063715513162776193889242218504),(1730,1121527164602982497),(1732,127007083225174),(1733,1108012517094449353),(1737,9187586561773468721336),(1738,1121522215726686392),(1739,139103724937380),(1740,7969961830873688367239),(1741,12544240884268099248148),(1743,5054687129612434219030),(1749,12544222866020157857817),(1751,124809335447748),(1752,227062506512466),(1753,990910679573143685),(1754,107598198429891477224464425),(1757,140202162692249),(1760,31435797935115607229014021),(1761,23623114829),(1762,14647097636781151133702),(1763,1031445275242807429),(1764,1031443076219551945),(1766,9335178530960543547549),(1767,13134550210372281212969),(1768,549710667369788644338594611334),(1769,9076770979996205965462),(1770,1031441426146336915),(1771,27807507699143586152136724),(1773,125908377215139),(1775,118761551708365),(1776,1135006072345108501),(1779,15680200877151237996552),(1780,1035942826683719814),(1781,999917878962151559),(1782,11363937490076401287193),(1784,9076838537839242788999),(1785,127008962617545),(1787,1261048029516054545),(1788,13245334237813953413158),(1790,74357129229057803783684231),(1791,1139528917520195737),(1792,8560262141533687939208),(1795,1040457422433755271),(1797,968373436022988947),(1798,120960776315027),(1799,1040449724912705683),(1800,21103604058730494755186195042805252104),(1801,11437553318590417354774),(1802,14942245541958624911366),(1803,2695489),(1804,9224493560170953719986),(1806,564565947324812474809859645590),(1807,7563957791726800871560),(1811,70126147096801536703266948),(1814,7932955736241568268438),(1817,7969880750134456926341),(1818,1121523864859762841),(1819,574473397201542202149601345668),(1821,1076487869660151972),(1822,1117003217700716560),(1824,8449626701541020082338),(1826,70125741290952663082532997),(1829,123323420585954960200024130),(1830,257522057164172478927826354196),(1831,1121522215726538905),(1832,33249260523574189116170278),(1833,123622995615123215393153049),(1834,76473007690298641351983261),(1836,8523427206229543993549),(1839,76473265944715673285705885),(1840,252559716987521837668862312452),(1843,8117504253867792375965),(1844,1076479072627450006),(1845,1261048030455603207),(1847,107598235323386772274618404),(1848,1261030437329993745),(1850,995412629462950021),(1851,125908511531209),(1852,4686022490505305563183),(1853,8228184702363708260488),(1857,1031445275242807497),(1859,118761551593619),(1861,138003474981060),(1862,945858738031607955),(1863,7674633757517434462344),(1864,76473782525628771802038429),(1865,8449613206687674122437),(1867,9224227824150620070045),(1868,15638257736),(1869,6004048852978029629298392831410212),(1870,954875284611965093),(1873,123314344747336099095494722),(1877,89464237222577361335427080),(1882,7969961814928219381907),(1883,7969898751338826875013),(1884,25692072022796618007199769),(1885,1135017066924613713),(1886,628944875140655635248625090734),(1887,1071984268623061157),(1888,864795044384989340),(1890,1139511872942481555),(1891,29319587400947447055491097),(1892,262470492037476332790507159556),(1897,999917878961954963),(1898,11363649242107862130708),(1899,945858736420995219),(1901,571997517233665424539738456211),(1902,1031427681043259561),(1903,8560329705974398263431),(1904,1648378493358686257),(1905,999917328870719671),(1906,262470492295739760873408970758),(1907,990909029500002437),(1909,107598124516805045628854313),(1912,9076870068535266394247),(1913,74356870835014338048475289),(1914,11437445230550093045801),(1915,2150158273491163044391432973639684),(1916,38387195256937462955900969),(1917,14647043593583743614985),(1923,118210990121105),(1924,13134550210374361653293),(1925,15089914069593136472110),(1926,15237582618667453587518),(1927,626467786099326739774585774268),(1928,2150190453584401461496005454520324),(1929,257513593465923043311625748505),(1930,119688342114800850189107244),(1931,1265581320789745743),(1932,71334740861516989435453573),(1934,6653437518339196800118881595760708),(1936,968375087236694163),(1938,8523395679932775022742),(1939,436899745752383536),(1940,1002816059063748984961352482820),(1942,11474370266987869290534),(1944,12544240880419607224340),(1945,1261038133911388179),(1946,1396149973305188390),(1947,1031445275377049733),(1948,126034243319974085320417305),(1949,188022595969094),(1950,1540287703517159497),(1951,3991977687542609296293890848450006720660520964),(1952,2150098845719447346883892655210500),(1954,117110270566547),(1956,106397573658627413568462856),(1958,12130544221903226470881691335905116169),(1960,56494056015493839418056447216622551044),(1961,11806488200064608313361),(1962,15089828501747556081668),(1964,13023838211936069525533),(1965,262474118076930293647676858374),(1966,14905541226988472623148),(1968,990909030103433240),(1969,871542734464543411328028000300),(1970,13208422760010325221414),(1971,1135044007710490648),(1973,954875284611965065),(1974,17614238560735380151424580822902341649),(1982,115461750888668854173556846),(1983,119687567144357779625852969),(1987,11806208974138462560295),(1988,11363487112520337170452),(1989,93091014645392451370721300),(1990,224307687555116),(1991,11363649248705133256724),(1993,9076820505846399418518),(1996,11363487112520941248532),(1999,1992356458997280194564),(2002,7305658333200229924999),(2003,210015244230715),(2006,1117003218775326857),(2008,11806208975238309740589),(2011,129757876101316),(2012,11806335077677747380245),(2014,981897982156128310),(2017,15385039471619370270793),(2018,13134568225872583925796),(2020,14905446628856040955950),(2021,1139538264443093156),(2023,13134550211474074664996),(2024,52896740328292604724740232),(2025,6494042131851214160008),(2030,105015642783906),(2035,11363649248705133297709),(2036,1116978476005171285),(2047,136351724003460),(2048,9150657044827889516646),(2049,8560320698774204096645),(2050,1116978479696093205),(2051,1474612),(2053,9187586560124268249257),(2055,101717107875892),(2057,9076843046387410395302),(2061,2031841),(2063,16980574304),(2064,589385676195812714953657517110199597547526),(2065,16980574334),(2069,609126650177158998776142250116),(2074,1139511872942538909),(2077,16980115520),(2078,2072640),(2079,314467903544966811121101479977),(2080,571992890830938150),(2081,2072702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2713900 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15642d3878d0f4d 0x169c0048c7683db 0x3ce07981ed0ab2 0x56c08e834d16b5) (w 0x7b6005832900ae 0x2ffc13683f7034d 0x1f470c81ef0eae 0x1cf41ae832509d2)) (q (w 0x1b9431d811d0016 0x7ac72080571b0a 0xd7c76f89a91106 0x258c39e8c8f03da) (w 0x2784509800913a2 0x317434a863b0f22 0x10c470381ec834f 0x1e444b181a70ac2))) (q (q (w 0x7b462e41a798ba 0x7ac1088e3a83d7 0x18ec34a8d85034e 0xef41e1836a834f) (w 0x78475c8cad0bde 0x44c20983f702c2 0x5865ff830f0552 0x2744509811d0cba)) (q (w 0x2c02b87910012 0x7841af89a883c3 0x274450187a912ee 0x1e4402b800b0012) (w 0x69e3c889e1034e 0x274450981611405 0x15c00587910012 0x1e444d4865d023a)))) (q (q (q (w 0x3cc3c889e10f3a 0x2b9452381e682c3 0x168a0f0c82b1066 0x51430f8cab0ce6) (w 0x195422f88fd0e02 0x2b0c0f78d1900fa 0x48c094897703c2 0x2ffc1fb8a4d0c2a)) (q (w 0x104c39e865d0de6 0x284c313811d02b6 0x2784089800913a2 0x18ec0d3800b0f22) (w 0x26a402b8d850d2a 0x250c07981610f3a 0x278c35d81590f22 0x1e440c0800a8013))) (q (q (w 0x47402b8009025a 0x2e1c590068013 0x15e2b0814d0b39 0x1f618783f7176d) (w 0x36ca079cd3b1741 0x17e42be411d8c16 0x157c30f8116828b 0x5664098b86822f)) (q (w 0x58622181ff1c99 0x172a0c0c345200d 0x8c20d3cddf1116 0x1e220f0c22d045e) (w 0x166a0f3c47b0b5e 0x1514073414d829a 0x11643be853a83d7 0x39d40558d1b1e6e))))) (q (q (q (q (w 0x149c7db41ed839a 0x1b8c80341f38da2 0x8c60e8802e8423 0x2cfa133c31f200d) (w 0x38c1ea426d9e1a 0xf84803426f8166 0x81e103900684f3 0x401a18fc343200d)) (q (w 0xdd48034325868e 0xd161a490068687 0x401a1a3c34b200d 0x83480343498706) (w 0xd2e1b99006841b 0xfa218dc31b200d 0xc74803435d8652 0xd7e1e89006863b))) (q (q (w 0x401a107c20f200d 0x85c80342138426 0xdae194839c842f 0xe621b9c329072d) (w 0xca410c43758652 0x876194821c8433 0x401a1a0c341200d 0xf8c803438387ca)) (q (w 0xe365f190068717 0x401a1c8cb93200d 0x304c803439797d2 0xe764c090068733) (w 0x401a1d0cb6f200d 0xdbc80343ab98d6 0xebe64f900686df 0x401a1d9cb75200d)))) (q (q (q (w 0x387480343cd9c16 0xf863d9900687a3 0x401a1f1c3291c4d 0x31ec80343e596fa) (w 0x107e686900687d3 0x401a219c3291d81 0x3b74803447b9596 0x122e81a9006890b)) (q (w 0x401a0f1c1e3200d 0x400c803448d9d8a 0x127e194892c8937 0x401a259cd43200d) (w 0xca40a544b79a06 0x13361948d088297 0x401a1d6c3290759 0x3d480344d98ed2))) (q (q (w 0x13861948de081eb 0x401a122c245200d 0x74c803409d813a 0x1fe03f900683a7) (w 0x401a13bc32904ed 0x2e4803446788ce 0x139e2de90068173 0x38da1eec32907b9)) (q (w 0xee480343298652 0xcfe19f90068773 0x30520f8c1f1200d 0x84277c5710e42) (w 0x244ec44fb8046 0x9c4f3450993be 0x2c2465d45178a12 0x148e1d586568a33)))))) (q (q (q (q (q (w 0x318229dcd21139d 0x67c7388b611e2e 0x67e2f985ed078e 0x214c5208bcd0d85) (w 0x2c447ae454d909e 0x206c5f9854d082e 0x123a2abc5f30bda 0x20641e98bc7198a)) (q (w 0x2a3457383f31eba 0xa5c78b84171622 0x370c42443d38aae 0x3c5c53688bd196e) (w 0x2a3458887e10fd6 0x158e07e848e8aaf 0x15345788557163d 0x15362b189bb141e))) (q (q (w 0x2c241a9871f1975 0x2f1c6e18bf286a7 0x1cac1924557821e 0x162e3448a948af3) (w 0x163e5728a9712bd 0x113436986a90ca5 0x16bc0a381748b2f 0xf0c7ad45bd8112)) (q (w 0xdc63df83712042 0x105c0fe839f051d 0xe7e1fb88591026 0x170e18783c509a1) (w 0x171e358820f0cb5 0x3d922ecc6a91c89 0xfdc5f7871b1bf2 0x17de4688f648bb7)))) (q (q (q (w 0x27aa30ac83d17de 0x3f3a312c9ed0f22 0xa4279464b918a 0xa61878ed51712) (w 0x105c5468b111205 0x19b61c181808ca3 0x3bd22fbc5f71079 0x23da30ac2270c2a)) (q (w 0x37546ed8cf70b72 0x13f429c81948ce7 0x19ce6ea855b0ce6 0x2c9a33ac5ed11c9) (w 0x19ce2dc8dc90ce6 0x184414686d105b5 0x19de2ad8dc8851b 0x13f42a38539051a))) (q (q (w 0x13f63548451097e 0x114404b82771b91 0x1a464a88a1a84ef 0x2424a879b0561) (w 0xac627e8e770d22 0x22c2cb88f90c21 0x37244a883290e66 0x114415880070df6)) (q (w 0xac622885830d52 0x165c0458e010025 0x1ccc2ad83e30862 0x376c2bd82151c1a) (w 0x2f5a194c6a908a2 0x6541f184310a72 0x1aa42288ddb0aba 0x4c29c84fe87c7))))) (q (q (q (q (w 0x17ec1f18dc8892b 0xf8e15883290c12 0x17ec1f182770bb1 0x1aa422882b10652) (w 0x125424d84dc84ef 0x372433e8733032a 0x3a1c3548ddb165a 0xa32158c45104ee)) (q (w 0x10c425f857b0a8e 0x376c21784d709ba 0xac42288e870d52 0x125429f8c00851b) (w 0x7a60f4849a8563 0x7a422882b10519 0x7a633b86a904ee 0xf4a02cc05900b5))) (q (q (w 0x89c800405b833e 0x3e9c20b419f843e 0x1534546881907e6 0x2164536903d1622) (w 0x287431688bd1162 0x17a430589410f0e 0x171c39989751d06 0x114450d86d10ca6)) (q (w 0x159c24b89270d52 0x27ac2d989f5141e 0x9de0f485a50b6e 0x1efc0858f892079) (w 0x7bc4a0862d117a 0x249c22882eb0c16 0x16cc4fa8567092e 0x17a413b81e90b6e)))) (q (q (q (w 0x9de0f485b71436 0x194a145c28b0839 0x114450d86d11b5e 0x9dc0f485b70d52) (w 0x684012833883d3 0xcda012c5c115ca 0x1ec20d0c2531e22 0x84c1a240438086)) (q (w 0x9de5ac8f5a84a7 0x2e200cc01912e9 0x28f41c140b98e82 0x1dcc7be871b0776) (w 0x27607a809c851b 0x195421a81ef09dd 0x39a158c1130ca6 0x51c0b943299a5a))) (q (q (w 0x44c21543e38102 0x10dc29884a88857 0x10c608c858e885f 0x114666d82c11ec9) (w 0x1cbc3af85970b91 0xf1403e44958e5a 0x15840a785a2897f 0x8ac5c344d78e9a)) (q (w 0x33402e43fd87fa 0x13be1a58390819b 0x1d5c38b8ceb0edd 0x13fe06a841c89fb) (w 0x16ce4e78d8113d5 0x170604c809b0059 0x10ec341864b1125 0x3b7c00c45c79b36))))))) (q (q (q (q (q (q (w 0x268a2ecc6810d12 0x19aa308c0090f3a 0x26f2325caeb0f5a 0x19de00c808f0106) (w 0x55c12184091c59 0x77e0ef862e8487 0x892242c4850031 0x1a0c62f422580f2)) (q (w 0x12a400f80428d23 0x4a461e401f8962 0xf6c4a14043824a 0x247f4850887b7) (w 0x116c65445098cba 0x124651445b801a 0x43c0378a2e8d2b 0x2034391864a80df))) (q (q (w 0x111a34cc8590fd6 0x17bc5778be118fa 0xba412e825510c6 0xc4c077855107e6) (w 0x105c20e866b195e 0x1ec032806f0c96 0x22544158b09145e 0x57c57288511172)) (q (w 0x19619c88330fd2 0x3be03d8b650f95 0x57c03883051155 0x9563f488b902ca) (w 0x1a412ec04b0959 0x19ae0628fd0888f 0x602141c2830031 0xc2400c469b8e6a)))) (q (q (q (w 0x83e10780188613 0xc92350c7370301 0x362455946a384ce 0x1b0e3cb807e8d63) (w 0x16bc0e28eb51379 0xfa60a483e8838b 0x1b2621d853515f1 0x1b7609e81471379)) (q (w 0x5e402886a10b3d 0x14f447f46a1828e 0x19fc381867a8dc3 0x1b8e80580188cff) (w 0x62043c0870031 0x4f469146b58d6a 0x62379c5b10012 0x17e4009427f84fe))) (q (q (w 0x383c35846fb8c0e 0x52358c5af0b0a 0x5141a740158c42 0x207a0a2c5591552) (w 0x105c20e83f305d2 0x299237fca8d1e16 0x3f746c144038806 0xc6c1f2839903de)) (q (w 0x1c0e18382bc8e03 0x71c06e80b10809 0x221c04080c105a2 0x75c4a383df18aa) (w 0xf8c44340dd8842 0x10840eb83751af2 0x167206ec14301ba 0x75c2d8873f06b6))))) (q (q (q (q (w 0x3e92168c4210286 0x65c7de82d30912 0xa5406280b30102 0x308445281b5110e) (w 0x108416880dd0706 0x50c5bf81d7128e 0x65e64b876e81bb 0x20405981d701bd)) (q (w 0x37e5bf86211f7a 0x16c41c1866b06e9 0x35e40178c55011a 0x221a017c14303ae) (w 0x22940d6802f030e 0x2cc0eb894701be 0xbe5bf86211f7a 0x2cc01783df0371))) (q (q (w 0xbe5bf86211f7a 0x19ac74780b318dd 0x139406e89dd199e 0x2040eb8b7f005e) (w 0x37e4a388a50182 0x37c4c785bb1329 0xb206fc08115b6 0xd6c443845d037a)) (q (w 0x16ec56e8e0d0b06 0x26444c78a7b132a 0xb606f81d7128e 0x264055866b1149) (w 0xbc21080dd110e 0x75c4a380df005a 0xbe3c889bc805b 0x220a06ec5c50859)))) (q (q (q (w 0x2c2450b402f805e 0x1adc00c40df90b2 0x6f61c78fc8835b 0x45a0cac0170329) (w 0x18846f541178ec6 0x5630c801485a3 0x2121efc1d71af1 0x135472c4085839a)) (q (w 0x10b62dc8a6e880b 0x96a244c3e71a8d 0xfdc1f5425b8b5e 0x58608d816087d7) (w 0x92228c2c508a1 0x75c1ad4025822a 0x12565d8849486b7 0x1bb2272c11109f5))) (q (q (w 0xe5400c44fb85de 0xc061808018872b 0x62181c3030031 0x81c00c42098412) (w 0x19ae3578018840f 0x62357c6b90031 0x1a7c00c46ab8d56 0x1a9635280188d3f)) (q (w 0x621bfc37f0031 0xc2c00c43498692 0xbe617c80188617 0x6217bc2f70031) (w 0x27c00c40998132 0x24e0498018813f 0x62047c08f0031 0x22c00c40838106)))))) (q (q (q (q (q (w 0x83610680188117 0x621bec37d0031 0x9c400c46b7a01e 0x8de11b801884e3) (w 0x6211cc2390031 0x90400c423b8476 0x8fe11f80188483 0x62105c20b0031)) (q (w 0x9a400c4097812e 0x9d613a801884d3 0x6211ec23d0031 0x9ec00c400b8016) (w 0xa06140801884f7 0x92200cc27d0031 0x93c1254249849e 0x86e127821a8497))) (q (q (w 0x87210cc24f0431 0x93c1cd421d849e 0x28e12780a284fb 0xdca1b5c24f06d5) (w 0x93c1ba4373849e 0xdd61078656849f 0x1cfc2d883950ea9 0x195e11f867a8737)) (q (w 0x19ee2d7809f0989 0x131604f81ad0989 0x60235cc0691e81 0xdd2376c31b0696) (w 0x1d2c32b43758d56 0xc0c10580188caf 0x1d341be8ef28e0f 0xc0404780e68e47)))) (q (q (q (w 0x8f401740ad815a 0x7ae18581ea8e7b 0x33042d184b50b39 0x196c32a844d0e4e) (w 0x1d3e32d845519b2 0x328a3a9c6ab0e29 0x594189803f0042 0x260c51f8339066a)) (q (w 0x9c1dd83830226 0x408a3b1c7bf0fd6 0x28fc1d889a70586 0x1efc42c80271946) (w 0x68c07681a5003a 0x25042f883bb0ff2 0x40140af8165007e 0x9e3f5815b0ec6))) (q (q (w 0x175466e84a71069 0x143f88185099e 0x29a002c0ed007e 0x14143862b0a5e) (w 0x36ac5d284f515ae 0x28fc3e28833112a 0x59401f8ca3187a 0x44c7ac858f0fc6)) (q (w 0x29fc51f400581da 0xfc0028ca3034a 0x44c2c787e302ca 0x1c842b9400581da) (w 0x84011801d1502 0x22444178b54803b 0x7400281a30fea 0x44c2c787e302ca))))) (q (q (q (q (w 0x283c0048a06800b 0x863738a78803b 0xa62011c3030505 0x2362053c30305f2) (w 0x7dc21d858b1276 0x13cc23c41858d12 0x3c844ae899510de 0x12b410f804b0a1e)) (q (w 0x21cc46682630962 0x1a240fb843b1016 0x2cc0c2404b8236 0x6bc286818f002e) (w 0x17bc1dd83c319ca 0x23645e888bf0bd2 0x12c54b8a370b16 0x5c40468081005e))) (q (q (w 0x16ac4fa841300be 0x1a240fb843b0c4a 0x10e408c894103ae 0x56c49489df15e6) (w 0x93c5ef8a1a8097 0x75c62a86dd02e6 0xeec50484fb1232 0x162c46c8db50bd2)) (q (w 0x10ec4fa840f146e 0x4644a0868903ee 0x1ae45ce41858872 0x25020c7c6890f6e) (w 0x13ac48c81191886 0x265450d868903ee 0x63c5c78a091506 0x41c1de83c31016)))) (q (q (q (w 0x69621c811b141e 0x2fcc2868cb517bd 0x13ac48c81191282 0x265450d868903ee) (w 0x63c5c78a091506 0x41c1de83c31016 0xec621c811b141e 0x224c46286cf117d)) (q (w 0x10ec0d283b10bae 0x371447083c30d12 0x14c478e41a58872 0x257443781a50996) (w 0x2e3c43986890876 0xef41e1880b031e 0x10e408d8a0f020e 0x283c1de818f088e))) (q (q (w 0x46c08386890876 0x696439880b0872 0x202c034825d04c5 0x1bbc199425d90e6) (w 0x143c1888ad71d46 0x12c42568d4d0a62 0x1a240fb843b1d56 0x41c08d87ad12ba)) (q (w 0x132c36743b18872 0x23146da88bf08f2 0xa1c18883331062 0xa1e34481f70876) (w 0x23145d486350cfd 0x8d2223c43b1062 0x1d2422389231f0e 0x214431284691412)))))))) (q (q (q (q (q (q (q (w 0x353423287a51002 0xa1c0c7821f0f5a 0x3714470895d10de 0x10ec0fb868904ba) (w 0x41c08d880b034a 0x8d62098a0f0872 0x224c41888bb1789 0x3a8c78e8b89118a)) (q (w 0x257443784a1046a 0x1a2412e83b10872 0x21cc0d2843b03ee 0x8d62098a0f1016) (w 0x1efc4628eeb0665 0x3a8c2b588971126 0x12a4217852d15ae 0x69412e895d046a))) (q (q (w 0x10ec507841310e6 0x10e408d868903ee 0x12c27d89188237 0x10e4344811b030a) (w 0x24a44ef8af30876 0x18942d589f502b6 0x16bc0a481788097 0x27a0c2c37d013e)) (q (w 0x6960bb8175049e 0x277c2ac84590b01 0xba11ac4d5196a 0x3600b8013001a) (w 0x5e36984570cb5 0x263212ec0350431 0xa1e4c889931b02 0xde2199c087005d)))) (q (q (q (w 0x55c1b1437983b2 0xfdc17943b1847a 0x39d46d942f38542 0x4fc09c802e885f) (w 0x111e2b08576827f 0xba0c6c18d1dad 0x1584045c0970116 0x35f204bc59f15c2)) (q (w 0x117459c445999fe 0x12b64fe8218894f 0x1c8c1408321014d 0x1aa45a644b186fa) (w 0x11743b244cb889a 0x13ae3c889f6899f 0xba279c20d068d 0xe5a27ad02b1b32))) (q (q (w 0x1abc3aa43cb8796 0x87c0f780188a1f 0x143e1bf850e8ae7 0x35f222cc55908b1) (w 0x242ac8d1300a2 0x83c19245778e7e 0x162e4b38cbd04ce 0x3c841b382d30495)) (q (w 0xd422eac323029e 0xaba0dfcfdd037e 0x93413f45d787de 0x2414140424d8506) (w 0xa62315c36306d2 0x1ad40114635846e 0xf9610783e48cff 0x3cd235cc4eb13e9))))) (q (q (q (q (w 0x1bbe1748d4d11e6 0x1123b1c6af1881 0x18ac13f40458106 0xd94156827a84ff) (w 0x1d042db850e855b 0x10be217802e86cb 0x13c14c82070505 0x8ec809450f8472)) (q (w 0x8bc0b647698d3e 0x276368809c82db 0x10c64a188eb0861 0x1952287c50f04f5) (w 0xba32ac6df0416 0x1cf23b9c0870126 0x1dca315c62b0412 0x81c1c6473d8646))) (q (q (w 0x8f40ab81d28eeb 0xe2c3ba41578d6e 0x3c2c26941d38d6e 0x41c2b4801e8717) (w 0x41e2e88318803f 0x5f218cc0c70019 0x130400645d183b2 0x13062d781e70286)) (q (w 0x1ac2011c2070045 0x1a9404f867b08aa 0x81e63882410902 0x90611f8a550e45) (w 0x1dca2a1c5430019 0xc7a09cc17d0272 0xc04073431f863a 0xa02180c1cd0162)))) (q (q (q (w 0xa0634f82f90476 0x1e0c3a382d70495 0xb54125467b80b2 0x19ee39b867a85ab) (w 0x2e0a352c1d71389 0xd1234bc63b0d2e 0x9e412946b1990a 0x9e618e8bd884a7)) (q (w 0xe0c10986df064d 0x33bc33d859a864f 0x81233dc1490e8a 0x349c021815d0ff6) (w 0x14e02982d48087 0x104c3d68e151e65 0x81678c821882bb 0x2b443b686a10a01))) (q (q (w 0x54c6fe42d58b52 0x140603b8f4c82a7 0x112350c5f90019 0x7b4006802f0166) (w 0x17fc2494045839a 0x6dc07045ff8712 0x2cc0f540ad815a 0x1b7e2938d1a83d7)) (q (w 0x377a391c1d71c3d 0x2d3a3a3c5590b52 0x135a3bac1ad013e 0x17c3b984af08ca) (w 0x12c47908772895f 0x5ca26bc69f047e 0x3923bdc37d0292 0xc660e68e1f0632)))))) (q (q (q (q (q (w 0x1e1604c87838616 0xc643c4c53d0019 0x24423c6c30b1c3e 0x1dea016c997005a) (w 0x1d341b383230ee6 0x61c3b947a386fa 0x3e9c59047a5835e 0x1eae32a8e5e8f4f)) (q (w 0x18840d486690019 0x1024062856d0382 0x7340aa83d507ce 0x2c520d4c5c516fe) (w 0x14f406383510c42 0x7062e281cd02aa 0x65a1a8c6ff1d45 0x1cb469682bb04ba))) (q (q (w 0x6d20cbc76f036a 0x3edc6a78d2d07aa 0x171436b863b0d26 0xaee0fb8a9484bb) (w 0x1b4412e8e9d1f6d 0x1a9212ecad91b2e 0x6a45bf800d0c1a 0xdf449746698382)) (q (w 0xc4415a47b386fe 0xa6c1908634856b 0xe12188c36706c6 0x1fac46781650942) (w 0x14b448689091592 0x2f845458ce30ef2 0xe1615a82af0786 0x1d34357837f1b25)))) (q (q (q (w 0x12840c2892e8943 0x72c0a1817a8c6b 0x1abe379877302f7 0x1bce7298a49165d) (w 0x17bc2f581130709 0xac42f47c587ee 0x338c29786488057 0x1f1e1fb8a8b071e)) (q (w 0x1f2e42c87bf0539 0x17c3e6c1cd0f19 0x105c55a842a8f9f 0x3bec0f247f187ee) (w 0xf0c56488190a5a 0x1f9c23c8de68feb 0x3b9472988691df6 0x17ac751881517e6))) (q (q (w 0x1f143fa833d0bde 0xc3c75c85ef0bd6 0x4a40928113056a 0x58219ec3f7149a) (w 0x2da45008f5b0c6e 0x1dbc39687570b2e 0x58636b830f141e 0x23fa163c443058d)) (q (w 0x2b243d6850d02c2 0xfdc4dd8a0f1f92 0x3cb20b0c3c30776 0x110e5f08b2f045a) (w 0x168c50086971981 0x120478782c70e92 0x21a423a84431412 0x161475188150f62))))) (q (q (q (q (w 0x283c2f785eb0bd2 0xb1e4e7830f1376 0x338c48682c102b1 0x5661fb86eb0ef2) (w 0x273c0d68161058e 0xeec1e18b7f067a 0xad409181250252 0x16140898a4d1d72)) (q (w 0x17bc3c889bb141e 0xfdc18785e90bd6 0x204c01f838682c3 0x144c45e8a5d16c6) (w 0x14b4545862f17c2 0xf0c1fb82b51592 0x17dc73c42c780fa 0xc3c5f08b2f045a))) (q (q (w 0x2b9454b8202867b 0x2464173841b10a2 0xc2a887730f1a 0xc3c0e5813501d2) (w 0x18ec3d54003925e 0x80e2e2869f0da2 0xfc0248de71079 0x2dfc001404987fa)) (q (w 0x10ec1fb85850092 0xd5413988388007 0xfdc187843b0006 0xc1018a008007) (w 0x1f7c471833d1412 0x564751881b0ffe 0xad41e182c7057e 0x1e444dd8a0f00fa)))) (q (q (q (w 0xfdc2f485eb0bde 0x22f4317400382c2 0xf0c564844f0a5a 0x243466f4203877a) (w 0x8ac0248813138e 0x564751895d07fa 0x15a43f8832f0406 0x26ec50785850006)) (q (w 0xfdc2f585ef0f22 0x2f843e3400382c2 0x253c04b8cc08093 0x275a04bc4810e92) (w 0x282460c80970a56 0x26ec5078ac90092 0x27c0d683f7061e 0x178c2cc40978786))) (q (q (w 0x30cc01b855f0366 0x81c60c84c51386 0x27c0d687490902 0x2e842b98336806f) (w 0x243417088130f7e 0x28245f0877919c6 0xad41dd83c3006e 0xfdc18789bb00fa)) (q (w 0x2822103c09f035a 0xef401b8097067a 0x81c3f883bb0786 0x24bc0018af3139e) (w 0x26ec2b3858502c2 0x17a42f585ef0f22 0xe3c889952046 0x190c0b287cf1231))))))) (q (q (q (q (q (q (w 0x7bc3558fca806f 0x2c4c19c8a01086a 0x25e57281131e72 0x22f414e83591591) (w 0x1fa43f58ae510ae 0xfcc5bf80370fc6 0x58608989bb141e 0x25e20b809710a1)) (q (w 0x1dc45e82f116f5 0x14b441181e50c5e 0x25c1e18ac90f72 0x26ec5078161056a) (w 0x30b46f640978226 0x2dc5728a6d057a 0x34ac3f187e10606 0x23fc0898155006e))) (q (q (w 0x171434f823f0f76 0x8fc3dd88ff0dae 0x44c1c28a090d3e 0x25c1fc82bf07aa) (w 0x26ec0018787143a 0x17ac2f78791141e 0x1e444e78b7f0b8a 0xfbc0e587a282c3)) (q (w 0x1a7c12042078292 0x2a2c3728be11412 0xabc1e18ac90a5a 0x8ae15a89bb141e) (w 0x14d41738aa30835 0x90610386691232 0x8aa139c5c509ad 0x1e1c50e82070482)))) (q (q (q (w 0x17ac2f787910006 0x246429a801e8457 0x105c429866910ea 0x7e4dd8a0f1e16) (w 0xa7629686e71515 0x3a8c1158241003d 0x81c1398a09053a 0x283c0018787143a)) (q (w 0x1dba00fc7911376 0x1e943bd42078e62 0x72c3d1840907aa 0x24ba115c5c50292) (w 0xc0b087b3003e 0xaa00fc791139e 0x2b9458983391f1e 0x38f418c89188057))) (q (q (w 0x10745c882e102c3 0x2b24785802b10a2 0x283c2f785eb1d46 0x30cc08984971376) (w 0x24346998b728483 0x34aa15ec8bd11a6 0x8fc71e89190602 0xaf43178a090a5e)) (q (w 0xb1e2e281ad117a 0xc0611e80e9005d 0xfc68587af026e 0x5944c182071eba) (w 0xb1c3f580270f96 0x143447f86d71e32 0x5545bf8c330482 0x16141f783f307f2))))) (q (q (q (q (w 0x28741a689bb141e 0x7c31a81130f0e 0xcde00185e90f22 0x2b24785802b1141) (w 0xad42f785eb1d46 0x14bc3728a8a8057 0x106c17082f10e2a 0x23fc16386d710b2)) (q (w 0x6b40aa8b7f1866 0x208c3c38a1d0a1a 0xac15783c30f72 0x1e1c50e89bb141e) (w 0x44c19b82b5092e 0xc3c8801f0c6a 0x4dc5e68c4a858f 0x105c320831310a6))) (q (q (w 0xb9c0b04339976e 0x3c620b0cc3305c2 0x130c1a78acf0dae 0x2b5c0748571086a) (w 0x17c01f84e5026e 0x2b9454b8bcd02ca 0x106c360885110a6 0x16145bf8c3302c2)) (q (w 0x171408981ad141e 0x17bc2f48ea30fbe 0x18d41a689bb141e 0x5865bf8160826f) (w 0x4de09b86eb19c6 0x287400f8337058e 0xe3c880030f0e 0x2a5c5368a351e61)))) (q (q (q (w 0x18bc34688b31162 0x2b2446e852d0092 0x1f415a83c31e16 0xfdc18789bb141e) (w 0x1fc41978202803f 0x7e4dd8a0f003e 0x1d5c5008d671ca9 0xafc1ea8e790d06)) (q (w 0x3b845bd42038b8a 0xb1e3178a8b117a 0x14ac29a87851231 0x2dfc10182c7065f) (w 0x7c0ac881b11da 0x17bc2f58585125e 0x28741fb89bb141e 0x26542f480030f0e))) (q (q (w 0x236c154868c803f 0x80c751881b0f62 0x25c092812902b2 0x28741fb801f149a) (w 0x17ac4ca830f0f0e 0xc4dd8a0f0bde 0x8ac497401f8bd2 0x17bc2f580970407)) (q (w 0x7c3c38a1d0bd2 0x7c2f48202812f 0x397c39686548407 0xf5450086d10ede) (w 0xfec60842c78b8a 0xc0c36c87e3016e 0x2dfc695803711fe 0x44c11f87bb02aa)))))) (q (q (q (q (q (w 0xf5400f82030b8a 0xb1c3418a090876 0x17a43408097057e 0x1f200fc5c50006) (w 0x12434740978fe2 0x17ac7858ac911ba 0xc3c4dd8a0f0bde 0x161404b83bd0786)) (q (w 0x213c0b0841a8093 0x236c3478b2f148e 0xfdc02481591036 0x26543c3830f143a) (w 0x26ec50785ef0bd6 0x12600f89cf0006 0x338c29783c30c91 0xac3738a8b055e))) (q (q (w 0x1e0c48c402b856a 0x342a0b0cc331c7a 0x260c1038ca30602 0x18403587eb004e) (w 0x14bc31781e5117a 0x23fc36b8f1902c2 0x2dfc61982410a1a 0x26ec2c283ef07e6)) (q (w 0x1e1c50e834d0bd2 0x273c02486350226 0x3c2c46e4027803e 0x9c015868f055e) (w 0x287400189bb141e 0x12431a81130f0e 0x4da001c01f139e 0x1e1c50e800307f2)))) (q (q (q (w 0xe00f89cf0092 0x1fb414e8cf90671 0x1fa4272833a803f 0x20fc3d88ae5152e) (w 0x5645978ea31072 0x293401581250252 0xe3c88002804f 0xef4015c10f1049)) (q (w 0x106c5e980370786 0x21643f588b9082e 0x100c486890b024a 0x173c3ac8b0b071e) (w 0x273c187825707ee 0x3f9c2808f488093 0x22e420d8b2f1962 0x216440987bf177e))) (q (q (w 0xc3c68388c9118e 0x105c3928a24826f 0x21ec09188590b46 0x24644e989ff054e) (w 0x1bdc3a9853d18de 0xbe45bf8cc111fe 0x280435586d1058e 0x13a427884f7026e)) (q (w 0xa74024881709da 0x26ec50781991412 0x37fc49789cf0ab2 0x277c3c38a1d07ee) (w 0x2eaa024c5e90006 0x564456862f1e16 0xfdc40b85f50a5a 0xef4160802a826f))))) (q (q (q (q (w 0x106c01b8bd30786 0x21643f588b9082e 0x243448581250252 0x1d64585840316d2) (w 0xfdc18789cf0b9e 0x274c58185a28057 0x330447f8d41090e 0x14c43a489cf16fe)) (q (w 0xac09b84e909e2 0x26ec50781990092 0x273c3c38a1d0ab2 0xc4ef8dff125e) (w 0x11a401084488093 0x55414d8d2a8043 0x171450784171eba 0x3c2c7ae82fe82b3))) (q (q (w 0x56611f81590786 0x21d40108a090d3e 0x22c445a88591612 0x21b43178861117a) (w 0x17d429688a9115a 0x864dd8a0f102e 0x2f4c1e183bd0c91 0x216445c84170836)) (q (w 0x80e585890d1216 0x3d1418581c10089 0x274c29a8d6c808b 0x114120c9cf1232) (w 0x277c6ff892f0b9e 0x305c45b8bd2854f 0x2dfc022891913fe 0x277c6ff892f139e)))) (q (q (q (w 0x2654153802109e2 0x28740cc89cf0092 0x862f480030f0e 0x3d741ff8f0b17b5) (w 0x216414e86e707f2 0x22c453688bd0f7e 0x2822024c52d0c5e 0x22f442c804902b2)) (q (w 0x22b4436862f1086 0x17d44ca852d114e 0x26ec5078137102e 0x214c43a84aa8093) (w 0xfdc59184170cc6 0x194c01c8cd8826f 0x1c9439685a3180e 0x31bc4e98137144a))) (q (q (w 0xbe437b87150a7a 0x1a0c50082c70da2 0x37fc49785591412 0x334c4e78787143a) (w 0x23fc660830f0d02 0x87c048413796fe 0x121c3dd874913a6 0x330447f81371a82)) (q (w 0x28742ac83f716fe 0x37fc497878719a6 0x145438a40918d02 0x330447f85a30dee) (w 0x1b4417c8b7f02aa 0x15643418a01058e 0x23fa09bc74d0d02 0x282411f87bb16fe))))))))) (q (q (q (q (q (q (q (q (w 0x14c40488995026e 0x1a044e784e909e2 0xc4ef8cd30042 0x135409b40918bd2) (w 0xfbc685873505b6 0x1b4415f82370406 0x283c3418a01058e 0x1e1c66989cf143a)) (q (w 0x3a4209bc5cf0d02 0xbc14885d90e5a 0x2fd45008f451a56 0x23fc36b8235080a) (w 0x4dc504823f0f76 0x1242e7802b132a 0x273c01086810122 0x17a43c38a1d19a6))) (q (q (w 0x277c6ff892f0332 0xe3c885c50006 0x86161825510ad 0xd9c11b82711d79) (w 0xd8415783ef17da 0xae1918a1d0c7a 0x1cb437e84330f25 0x12635582db0ea6)) (q (w 0x246041823d1f49 0xf1420780490055 0x175c685402b9282 0xbc191802b047e) (w 0x151418580af0122 0x16442ca82410dae 0x33042c9861f0c42 0x24a40858021132a)))) (q (q (q (w 0x1e1c50e89cf0b0a 0x250450789bb078a 0xa6411b8e2c8057 0x72414d8a73076e) (w 0x18f400f83ef1eba 0x1d3408583c50b0a 0x28244a0899502aa 0x26ec286881b09be)) (q (w 0x2c52024c5c5141e 0x1714185830303ba 0x12436887528123 0x273c2498de90a3e) (w 0x1264ca8ee30712 0x3841f781dd0bfd 0xbd42308503003e 0xf144dd8627081e))) (q (q (w 0x28244a0810b139e 0xd743b741378712 0x1b7c383875f022e 0x346c09b86ab0da2) (w 0x1c0a9823d00a2 0x16141c480910092 0x3b8c0aa874d0c4e 0x273c0858021132a)) (q (w 0x283c4dd83c5081e 0x25043c38a1d0ab2 0xbc1918d0a800f 0xabc2a280af07de) (w 0x23c05640498482 0x81c0178705056e 0x342c587832314aa 0xabc02483ef11fe))))) (q (q (q (q (w 0x34ac18186d90482 0x1a7c11f8df1090e 0x1d340aa8ee3000e 0x42c01089950056) (w 0x283c2c289290b52 0x28742ac83c51376 0x17144e789410f0e 0x156466885590afa)) (q (w 0x1fac3df81508057 0xac4ef404990b2 0x195c39a8d0a8057 0xabc50483ef047e) (w 0xd9a048c6810d06 0x1cd47ee8d0b04d2 0x280400b82db0416 0x187c31086d70122))) (q (q (w 0x273c3408cc10b22 0x17140aa874d0b4a 0x24341fc81de802f 0xa6c02482af117a) (w 0x5c003823f1a56 0x844ca874d02aa 0x16942d4810b139e 0x26ec50785851252)) (q (w 0x1e1c50e8681078a 0x15642be85c51282 0x17cc2f689df0056 0xc2f489410be2) (w 0x1e50d80038f22 0x5e2ac85851ec1 0x3d9c49885b10d5d 0xfbc1888f5c8057)))) (q (q (q (w 0xd5c32d40498b8a 0x24618186d50416 0x19fa056c5e9185d 0xa640f2820900be) (w 0xc8411b852d005e 0xd9c1b1881b0646 0x1cfc1f780490762 0x2302057c5c506fe)) (q (w 0x37e34888c901be 0x3f7414c832106cd 0x1a0c06f41178b8a 0xafc08b80911406) (w 0xeec1e18ce51592 0x2bc00f829d056a 0x16144cb837f02aa 0x284c4df86b50e7e))) (q (q (w 0x44c4e880091416 0x1bcc564401f93c2 0xa7415a83c31d46 0x7c18783f7012e) (w 0x27842f585ef0226 0x284c4df8585015a 0x2ffc4e880091416 0xed401583da803f)) (q (w 0x7e35a801f1ece 0x265c18783f7004d 0x27840898bff0942 0x284c4df85e9185e) (w 0x7c24b80091416 0x27c0bd83da804f 0x9c7b389310ec6 0x1c39f801f0b5a)))))) (q (q (q (q (q (w 0x101447f40038006 0x3cdc50040078bba 0xf4735802f04b2 0x1f940b280ff1946) (w 0x16145b88bcd15d6 0x2e2200fc07b1376 0x32013c1f70f42 0x399c102402b8c3e)) (q (w 0x11344bd86d3007b 0x2b63108e928123 0x2cc2a280e31149 0x28043448241039a) (w 0x17145bf89cf000e 0x1a240038a00815f 0x25040578cc081bf 0x17a40018a1b1412))) (q (q (w 0x3209bc5e919a6 0x37c1208d41015e 0x4dc60689cf16fe 0x286c00185e91412) (w 0x1fac32540af9282 0x87438140df90b2 0x2b409bc3d51cbe 0x1b5c2a2840101c6)) (q (w 0x33040e681ed0166 0x286c2f482410c42 0xc4e786871282 0x28a0a8c5c5015e) (w 0x1bdc18c852900a2 0x3cdc17e80cf0a7a 0x17145bf88a50dbe 0x7dc29b899480a3)))) (q (q (q (w 0x10d41488a010ada 0x171468d88a500a2 0x286c0ad85e90482 0x544343807b1282) (w 0x334c00180af139e 0x365c50040518bd2 0x1ec5178a5b03de 0x334c08583c5139e)) (q (w 0x287415e8650815f 0x1fa43f5878710ae 0x273c03d868702ca 0x9a067c9bb141e) (w 0x1694500857b086a 0x2bc50480cf03d2 0x17cc2f683c50216 0xc2f4855900a2))) (q (q (w 0x1b4415840279436 0x2a5c028c63b0d26 0x1ea43f18a0115ca 0x2be08989cf0a76) (w 0x2cc78c80e3026d 0x7346a088ff0dae 0x18fc0fb8b6d1232 0x33e2e28b7f1866)) (q (w 0x28046f988d50019 0x12043a48b7f019e 0xba067c0af0226 0x21478c81b1030e) (w 0x73447f86d70166 0x3db209bc54916fe 0x1d0c1e181e507f2 0xbbc3c0807516c2))))) (q (q (q (q (w 0x320a8c1f70226 0x350409b81cd04de 0x5662e28b7f1866 0x1a2c297886717e5) (w 0x246403a815103ca 0x44c4dd8a0f02b2 0x2bc3c38a1d092e 0x17bc2f58a09019e)) (q (w 0x9c4ef85f11282 0x2be2f480031436 0x2874067cbe10519 0x1e1c368861d1f32) (w 0x1f845008ae514da 0x273c29d87a90fc6 0x17bc2f589bb0bd2 0x5662f889410226))) (q (q (w 0x24641dd81c1026d 0xbcc0a88065132a 0x1e1c50e811303ee 0x25ea0a8ca0f1376) (w 0x33a01ec44d007a 0x29b457287a71f32 0x3a8c37f884f10a2 0x1b4401e88ff0a1a)) (q (w 0x44c2f481511402 0x1e1c50e8b7f1866 0x283c4dd85eb0bde 0x2bc0ac85f11282) (w 0xc50d802713be 0x277c2ac8f60804f 0x2be01385e90b0a 0x5dc48c8669049d)))) (q (q (q (w 0x1614344804b09f6 0x12e0a181cb081e 0x65c01c83e70431 0x28046cb86d11f6e) (w 0x286c4e781cb0096 0x3adc017404b8ace 0x16bc0e581430b7a 0x17a42b4804b1c1e)) (q (w 0x2504013892f0006 0x2652067c0af0be2 0x246455681518cd2 0xf9c6b38bd30eae) (w 0x304410c88b3120e 0x7bc50e84350072 0x365c3c386d11f6e 0x17a44e784391402))) (q (q (w 0x9c4978a1b0006 0x33c05785f11282 0x2a9c67b8c18819f 0x16bc5bf81431866) (w 0x24bc50d80cf1c1e 0x2bc2f88941004e 0x3302067c5c51412 0xbc2108187155e)) (q (w 0x19a412780d307be 0x13ec48c81d70286 0xc20785e90d0e 0x2504013892f1436) (w 0x2bc2b480cf0be2 0x694223802e82b3 0x72c0a185bd1d6e 0x16140ac89cf15e6))))))) (q (q (q (q (q (q (w 0x2504013892f081e 0xd420acc0af0be2 0x2d8c45e846910b2 0x14d403c868717a6) (w 0x26ec50786691232 0x17c44a08027125e 0x2bc3c38a1d019e 0x2c620bdca1b0006)) (q (w 0xfdc30a807d056a 0x17ac4dd817b132a 0x287406786870bde 0xc0ac80af0f0e) (w 0xc3423b417b9436 0x87c3338ad511a6 0x1a146718e5107de 0x2a9437f41978c6e))) (q (q (w 0x1b9c5f08ea31f1e 0x1d0c0cb85ef0bd6 0x2654334891905de 0x1b5c01e8a010746) (w 0x50c0f38c33001a 0x2bcc3c38a1d16fe 0x16140ac817b139e 0x26ec50780030bd2)) (q (w 0x2504013892f1436 0x9e06780af0be2 0xf62d883811949 0x2be00487911415) (w 0x72c01e40cf804e 0x2f841748fb082b3 0x213c486816f0ef2 0xfdc5d08a471026)))) (q (q (q (w 0xaf4564417b844e 0x39440d082230f7e 0x1a140fb8dc11836 0x241c3bc419797c2) (w 0xb8c687841107ae 0xf0c1de8be1032e 0x19634281f700ca 0x1fac42b82bd06a1)) (q (w 0x30bc33841978fd2 0x5920d0c0270bd2 0x65e343807b032e 0x17c0e084cb0019) (w 0x69673881651236 0x14ac28680910019 0x3e64546862f1592 0x2b9442b88bd0c3a))) (q (q (w 0x6943f187e90fd6 0x36541b981551786 0x17a40cb89d102ce 0x17bc2f5873f081e) (w 0x280c2708a13137e 0x2465ff87911262 0x1384498806515fd 0x2443c889bf1426)) (q (w 0x287a032c5ef0bd6 0x393c3c5899702f6 0x19420985ef0bd6 0x5644cb40918f22) (w 0x2445018aff207e 0xf6a032c0650f22 0x6842b380650f22 0xe0018027019e))))) (q (q (q (q (w 0x2fe441640278d76 0xc8c0df8d0a80cb 0x38c125802f1da6 0x340598847010a) (w 0x17142a481c1039a 0x1960328e70810b 0x240aa8bc30109 0x1752042c6b30e7e)) (q (w 0x3e39f8009001e 0xd8c32a8237022d 0xc80f409181e2 0x20c0174003804e) (w 0x9c0018a1a8107 0x184c39284a28007 0x18cc30b85430abe 0x16ac30c8b070286))) (q (q (w 0x2640f5402783b6 0x56c3d98ca4819f 0x5ee001903c82b3 0x21da0cbc5350a9d) (w 0xd8a001c17b0006 0x3f4a0d0c117046e 0xc140b141a585ee 0x274c69741b19df6)) (q (w 0x286a0dfc9cf1232 0x23fa001c00302f6 0x5ee6e9859d0bc6 0x35a0e4c40f2079) (w 0x17e40a28c330d8e 0x1c45ab414599a6 0x2aa40a241db887a 0x17ec00641458b8a)))) (q (q (q (w 0x14d461241df8c12 0x7ae4e7891913a6 0x3d420f6cd3f11fd 0x80e4598c91152e) (w 0x26ec5078021163d 0x250408589a7078a 0x3b46eb4205925e 0xfc0388ca30626)) (q (w 0xf14515815f02ca 0x26ec00185850216 0x1f4c4a08205134e 0xfe4e789f5125e) (w 0x18a416085310715 0x2c2c20b8b850c62 0x29b442b88bd1742 0x1f843f487eb148e))) (q (q (w 0xfdc5d640ed87ee 0x33240948276840b 0x29b45c281fd1742 0x22f445888591026) (w 0x8141e183bd0c5a 0x2dfc01b810f01fe 0x283c00180ed1436 0x269c58f830f1376)) (q (w 0x11201bc9cf13ea 0x7ac50d804596fe 0x1a5425542098006 0x22d43f588751bee) (w 0x274c4b08535117a 0x26ec2c280451232 0x182c6948995139e 0x82408780ff0f3e)))))) (q (q (q (q (q (w 0x26544fa80030ee2 0x1002022cb1f006e 0x17c0598b01086a 0x7043c68cb511fe) (w 0x286c0aa8bc3039a 0x277c2e6811303d6 0x1d344fa8003008a 0x1f4c01f8037132a)) (q (w 0x29a450e4037925e 0x169451c807d0246 0xfe08583c50ab2 0x277c022cf590c59) (w 0xf14001803f03d7 0x330c50d403f934e 0x7ac01f89950413 0xfe4d383c50006))) (q (q (w 0x6b42d281451435 0x7ae1fb8cb2828b 0x18b210ec1130006 0x260c0b280610406) (w 0x16145bf81611456 0x286c08989bb0006 0x286c3c38a1d043a 0x25044d3814513be)) (q (w 0x27d44978037007e 0x1f8c4c140378fa6 0x16089858f000a 0x2b9454b8bcb1da9) (w 0x8760b489ce828b 0x27d401b82358006 0x282212cc92f0216 0x33044ca8c0d0542)))) (q (q (q (w 0x2aa40f48a011986 0x250412c892f006e 0x2652137c787143a 0x9bc1e2807d1986) (w 0x24bc0858787143a 0x96650d894104b2 0x3d146b08955085d 0x9be2d285590e9a)) (q (w 0x9c650d860b19a5 0xdc4fa892f046a 0xa24325423584b2 0x26ec50780ed14ea) (w 0x22d43164277939e 0x9dc4ca8f45003e 0xc3c3860b143a 0x31b41388a1b139e))) (q (q (w 0x24bc12c823501fe 0x3cfa00fc03713ea 0x1c742a884a50932 0x15bc1e086311412) (w 0x2c2445e80510792 0x28045728a970b1e 0x76c3f187e10fd6 0x273c29d87a91d8e)) (q (w 0x286c08989bb141e 0x31b4207803e80a3 0x27d401b800300a2 0xfe497801f13be) (w 0x704028cbc30019 0x44c10e42358e9a 0x4de65a8136843b 0x24640d4c1a90382))))) (q (q (q (q (w 0x287403e8065132a 0x7bc3a740658f0e 0x15bc390854b182a 0x44c0018ae5152e) (w 0x4dc0e0899484b3 0x39c440c8919060a 0x1f8c5468d051306 0x28744dd8a0f10a2)) (q (w 0xef41e183bb0f0e 0x286c001821d00ca 0x1b4412c40658226 0x1940a28a010d52) (w 0xc10e8a1b0226 0x277c01f894118da 0xdc4fa892f003e 0x1cdc0298e2c803f))) (q (q (w 0xa6201bc3891dc6 0x17141ea403f8b8a 0x1962e283ce80a7 0x137209bc5c50741) (w 0x17141d941458b8a 0x9662e2834e843b 0x3f72138c5c51cbd 0x171457642778b8a)) (q (w 0xa362e288a48513 0x2c3214cc5c514f5 0x171476d42a18b8a 0xac62e28cf6854f) (w 0x17220fcc5c503f1 0x17141ad42b58b8a 0xb062e2898a856f 0x1c0216dc5c5159d)))) (q (q (q (w 0x171427a42f38b8a 0xbde2e284b085eb 0x143a053c5c5014d 0x171415642ff8b8a) (w 0x286c3ca801e855b 0xa9e153802e803f 0x1dba0e3c037038d 0x19ea180c75f0bbe)) (q (w 0x188c2058a6b0e5e 0x15646b243118b5e 0xc4e2c2815b1252 0x110400384a7054d) (w 0x15642c2815b1252 0x40c08a87da800f 0x8bc52384bf061e 0xfdc1618b23109e))) (q (q (w 0x26ec2c28787143a 0xc3c1e2801f02b6 0x31b4117ca1b1282 0x1bec7b042a79412) (w 0x161400f815b0ab2 0x56c4948dd31436 0x1d340a485590b0a 0xa9c4ca801f15ee)) (q (w 0x14c47b18d06854f 0x2be418a88c51166 0x1a0c0fd8893152e 0xc562e38d9b0876) (w 0x196c0498d4b08bd 0x9dc181820b0506 0xdf435580910812 0xf1402243218da2)))))))) (q (q (q (q (q (q (w 0x27d400189df008b 0xa9e4a082a718da 0x1c3dd8bc30625 0x277c10f81430b52) (w 0x161450e80971646 0x25e1878749003e 0x250415383c50f0e 0x9ca19bca1b18da)) (q (w 0xcdc4ca827386fa 0xce6153801f0d3e 0x28741c98dbb13bd 0x2b9444a88510586) (w 0x1a4c50089231066 0x273c00f8003066e 0xce41538941078a 0x1474189433798da))) (q (q (w 0x14140038d7d1786 0xc02289df0b52 0x1d244fa894118da 0xcdc4ca8149054e) (w 0x1e50d8795003e 0x1bf436d83030e29 0xdf417b8237022e 0x79c0a181ad013e)) (q (w 0x82400342a78e9a 0x25ec04a84ac8413 0x343a04ac6a90996 0x68c20b841d074a) (w 0x1fdc4288a171f8a 0x20cc5728b09118a 0x1a147c5882b1062 0x46404a8a0103ee)))) (q (q (q (w 0x13a4153820913be 0x1d345e18c3311fe 0x50c0f3822f132a 0x7c00385af0006) (w 0x2564a083c51412 0x15c29f87dd1379 0x16bc31185a10982 0x1c04f81ad0e8a)) (q (w 0x4666368095003e 0x46411783111329 0x1c5048c6d012a 0xac460c4095803e) (w 0x50c5e18aa71866 0x46670787490b5e 0x1e00f8007012a 0x5dc09e87730ba1))) (q (q (w 0x25600f800703b2 0x68e6538561056d 0x2e8414e842b02d9 0x1a0c257416d87ee) (w 0x32d450086210ef6 0x26543a6822b0642 0x204c54b887502da 0x18c445e88b3116a)) (q (w 0xc2c28b7f065e 0x28744e78a09141e 0x72c2d489df18da 0x286c00f8143000e) (w 0x330427488488413 0x122401f80c50386 0x7bc2b0818d030e 0x98c4de82e105d2))))) (q (q (q (q (w 0x17c040808d04ca 0x258458581731232 0x1ba460288b9121a 0x20f441f88130dce) (w 0xfdc1278b3d0c2a 0x72c1a68227061e 0x28742078143000e 0x7c00189bb141e)) (q (w 0x1dac14940c58d0e 0x22f4459846f08d2 0x14d417789611366 0x542115c68700f2) (w 0x2464003801f018a 0x286c0018a0f0456 0x16a44ef8209018b 0x282463689cf003e))) (q (q (w 0x33040c38dd082a3 0x18241ee8773010e 0x50c00b815902ea 0x1c00f815b0396) (w 0x2a5c0b64017881e 0x18c445e88b31026 0x265450d8b7f065e 0x5c4ef81cb02b2)) (q (w 0x7c50780030b0a 0x286a00bc9cf000e 0x566003801f1bfe 0x5c0ac80c513bd) (w 0x273c5048a1d02a2 0x5e4fa8d5f18da 0x7c0ad891d0129 0x111c4de4095934e)))) (q (q (q (w 0x1a1470840898112 0x33042cb8a0103ee 0x61c64e8c0f0e6a 0x16f40ba89bd00be) (w 0x50c0f38eb71666 0x265411381d9143a 0x25400389a706f2 0x282400f80170b5e)) (q (w 0x133204ac9a70f1e 0x7c00381cb0286 0x280436882aa818b 0x7c0c280c482a3) (w 0x75c0be40c5881e 0x213c7a989190136 0x89c1278b3d148e 0x16bc003834d061e))) (q (q (w 0x5d20acc40f003e 0x1c0e58eb70112 0x265400f81490b5e 0x2540628a1d02b2) (w 0x1332044ca09002e 0x1c0e581430622 0x254062840f003e 0x5e80d8089002e)) (q (w 0x6ac0e180b71981 0x1da4032803f01a2 0x6340c38c9d0e6a 0x1dcc04380990ac2) (w 0x269c0ec874902e6 0x1c00b815b123a 0x19600f8143003e 0x2cf466480471eb5)))))) (q (q (q (q (w 0x204c536841b03fa 0x18c445e88b110b2 0x2dfc1e183bd065e 0x28741fb8a1b012e) (w 0x19740038a0f0006 0x273c032830f0d3e 0x7c00b8273132a 0x15d2032c9f51abe)) (q (w 0x113c21a88970096 0x26540f78a1d1f6e 0x9746cb87870da2 0xc2c28a0115b2) (w 0x72c032801702b6 0x37fc4ef87d3134e 0x12e4fa801f000e 0x161434482bb0235))) (q (q (w 0x27d44e780650006 0x7c6ff89df0096 0x286c3e989a7000e 0x2c1c24386048097) (w 0x5c003801f004e 0x46400b40078096 0x12003c01f000e 0x19c1014005878a)) (q (w 0x1fac54b816d02ca 0x18c445e88b31026 0x5540e340178efe 0x88c2288264803f) (w 0x15c1688144804f 0x51c6e9404b815a 0x75c01e4057828a 0x1961e282c2807b)))) (q (q (w 0x265c48d803d1285 0x196c6a58f6a807b 0xc0c36a820b0506 0x2cac00340678522) (w 0x8143d681bc8113 0x292c0b2812500e2 0x287c50983f701da 0x149a038c30f04ae)) (q (w 0x129c4a1867d0096 0x1cfc038810b1342 0x282c20989970b4e 0xdfc4e88abb0012) (w 0x12e35383b50f22 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,14429167669),(2,17614238565688651797882017384499486745),(3,16644759605),(4,2040039),(5,136901613223976),(6,14631420108),(7,9187446923794593243177),(8,792366253381403565750231441430),(9,119860593524871),(10,122609976574048),(11,95042366062772371155668367113908083313274769717272596),(12,8560081975006121230376),(14,876646),(15,569519521387264314459261501481),(16,172881056634355380324332343279085395582996),(17,8560118007649551155240),(18,15384854802590412783621),(19,7748766923128263027132948168384520),(20,7261984144513478249273217291558953),(21,122609976590540),(22,8117387133886315020304),(23,9798992004),(27,4665503919204469264050269549879337),(30,76171514082628381511483408),(31,12483674284),(32,30527775260717240165933085),(33,402911604426740729721984663035303086448661),(34,3579082728198977789981),(36,67131003715517998240429095559614685224),(37,345768261658246462221136979222945673314329),(38,572017632325894206),(40,9076770979995937505430),(41,139100905914525),(42,963883583378350223),(43,609131789255712106652380577924),(44,9076694405056833142919),(45,172881056634404904272801227465333502320657),(50,11806488200064608411677),(51,5152306513027436895630176055304232),(55,2213848002167801323525),(56,2832537661955023512211585937879191427544719380),(57,712789),(62,4685765761687045447700),(63,16912687156),(65,657605269384101928),(66,616559429491383842711257882665),(67,84121834545192),(68,14428930101),(69,110510717607976),(71,79723788017704),(72,5132058766349348026573252604379176),(73,84121834528808),(76,84122371432488),(78,76473339781261803480842292),(79,110511187370024),(80,314468205850118613582657953800),(81,7379382251952721133609),(83,12483698728),(84,13023869716791220813832),(86,1031446924644491461),(87,2039910),(92,1121523865061089332),(95,1950094376940412945),(97,4422080338314117699579800034803847),(102,7637843850511506276487),(103,7563885732483227066408),(105,101165338599559),(107,9150557956290641444996),(108,70126220951342273258922161),(109,13023761630398553096200),(110,108311694327940),(111,71947041400341473385902101002742546438),(113,936844940499099788),(117,628940642424331268322118254734),(118,46691709480437441972046045952963174453),(119,31132533327431984753090580),(120,1022421581367271574),(121,2576138397908276721660621614391334),(122,127008962437172),(123,1139528917520515229),(124,9335160511064878801074),(131,1860040528415645746),(139,9076626847213527859350),(140,1117019715610943641),(142,9335025395928023670917),(143,4685864843627626668057),(144,207993875794555024665588318212),(155,139100905914420),(156,7969822190145161584680),(157,824242854582845526),(159,10268893316),(165,1139537709519003701),(166,999917878962077843),(168,9335169514413761994852),(169,9076798001593970188423),(171,968374534258720808),(174,122414069795498687861932036),(176,9150566955790159380496),(179,138555176984648),(180,3579082721600297181204),(181,1135025313866244228),(183,210015244214327),(189,614092616393416745269033394326),(192,103366442500148),(193,1265581318641999894),(199,3300654585889090928969156612836980741860638724),(200,14429937811),(202,119860929085644),(203,436889297707237393),(205,1860056469454905366),(207,74962182511230063470780455),(208,74355948497810652168110120),(209,40878426359450087089496431792110092433),(210,6457081081462711713832),(211,614085967448978315448292057240),(212,76473708644070288323223697),(214,15638011944),(216,983009018693486864887382687748),(220,1004423675800428684),(223,74960780162312020108558361),(224,968387731620339857),(226,74961333821383394848874628),(228,2072769),(233,1139511322648936488),(234,1013423726082072711),(237,3579051196402100281349),(239,121510330744989),(240,17614360242809067532637432951517421589),(241,1139527816062410804),(242,436893145997934600),(243,118211393167513),(244,15369674953),(245,38386973855492675274727444),(246,74961444515354237941719180),(248,8744788131264694026292),(249,9335092958719668560078),(252,12483698833),(256,10773132750418941878293),(258,4685909894467978494007),(259,1139540462862303411),(262,90718635196456),(263,125905154768936),(264,1121500773102043188),(265,125905692565556),(266,1031445275444158597),(267,125905155432500),(268,774709854475821097),(269,1026915284114505769),(270,828760199649271860),(272,70126147069782688925884552),(274,31434764827383183528214545),(277,17614360272527487489519310958152196113),(280,972861642219069573),(281,10847144907794660253702),(282,65289927277976610376171665),(283,100617059360808),(284,96218475716648),(285,127005338427432),(286,100616522227752),(287,127005875298344),(288,5030582340310521850520689634451481),(289,968374537145409671),(290,1139536611752910900),(292,819750800901324841),(293,1035923583015108649),(294,574473698252265853157117050920),(295,9150449853405432553513),(296,70126220933327874010955926),(297,1031422182813835316),(298,8701416192574039760048982419775508),(299,3800358072196891090951),(300,981902929958609095),(301,7933005261542140330129),(307,12013690932),(308,101716034101288),(309,1589806406750773265),(310,38387195193896964582785084),(311,968391031363395741),(312,9335115471767049961629),(314,101715899654184),(315,12819292332),(316,9076816018191838306356),(317,8560118009300832780328),(318,9150449853405433364521),(319,609136623815170812868958421032),(320,1040432680737505320),(321,8560118009300698333224),(322,14905446628856040898589),(323,103371644043204984465440790),(324,9335183032362355581100),(325,435579043755362817560307754595932474671162),(326,1139531663682019473),(327,32038784983802034472189980),(331,1445725305884565583),(332,1139527817203261593),(334,4685936918815461417022),(336,9335092953769516966033),(337,172881056005580874663032708443925809012742),(340,3726571094802541256709),(341,1139540462795194525),(342,4990047223805073543605530114949160),(343,4685765762786892619796),(345,76473118312215738227761288),(346,609133602755144512689227243670),(348,38386973855493774786355225),(350,15938558894019246301263),(352,990910679572594820),(353,1441221704109490231),(355,626472621839498663895090626600),(356,14905469169393964777511),(357,69288159443514898147943011749539758086),(358,1022576859608024515883907072004),(360,118761685901447),(362,76473634857100590621859892),(365,968384434159108228),(366,72241213829253783685759111),(370,1992356458997481521156),(373,1139536613296603300),(377,732916120596831323782214131720),(378,4990007617582904154594447344156804),(380,11879702568),(381,3837359664329499680776),(383,574460400068223070638363279400),(384,1139540462795194523),(386,14647012062339038109700),(388,12953460776),(389,11879456808),(394,2089338282383903409892521480200212),(396,8043717261627418091656),(397,12282388532),(398,12550823988),(399,846779546632224820),(402,101167016476724),(403,76473007492139706985095220),(404,524949448179206132652487876744),(408,11363464595622852853780),(409,689131016531509288),(415,5132058767558347808823805551616052),(416,103916265316404),(417,136901614297140),(418,103366039732276),(419,103366442385460),(420,106115287646248),(421,101717107744820),(425,8377402720568368475406257415856166),(428,193520556695625),(431,103916399468596),(433,855785096552431766),(434,1121513418693992488),(437,9150449853403419287593),(439,1117010918040322100),(440,324018750575533299625196843059971100861293675057135622),(441,7084382990301290471465),(442,1031448572635545640),(443,1121517267924459716),(445,193520556744733),(446,101717107744808),(447,136901614297128),(449,139100905775156),(454,846777897297674292),(456,1107986675685048372),(458,136901614051368),(459,136901479923764),(460,101167016550452),(461,1121523864993734696),(462,76169411045734638318485556),(463,8782597827190084324399510781657110),(467,2080894),(469,124806919127092),(470,623988277804234894565610455093),(471,118208037281844),(474,1121523864994226360),(476,127008962355252),(485,9187446939737511731252),(486,968358592548855860),(488,564565947324812473158914457652),(489,172881056634404904272801227475779668123673),(492,47833654960135),(495,6789108968389319204997),(496,945840594210676788),(497,7932928701997742432391),(498,1031425482018947112),(500,9076766458802043297844),(501,4685864843627962228758),(502,1139548160316375228),(504,986405429000274077),(506,122113314174702019078856733),(518,9372022455321329352886),(521,67),(522,62870636581019528467644549),(524,3579028674008131797040),(527,1031424930250530868),(529,1121523864993980569),(531,22951944259),(532,1139532766214004893),(534,959382182840967301),(536,126039814556450366186594357),(543,141574580437472459415200922996716125618201),(544,8523368657784918974599),(546,11953868506667541897220),(556,609136020532996767301737037958),(557,8560320694376492990597),(559,954875284611965060),(560,1026932878649892996),(561,1026937276964839556),(563,100616321048628),(568,16913187028),(573,103366442246196),(578,1031427681042202664),(581,1139511871801630772),(582,1139511871331786804),(583,47830433693715),(584,963883583378350214),(586,626473529050412767719657644182),(589,8560320698774203703348),(590,3394583743570108399636),(591,9334737104521325355032),(592,1121514518205620264),(595,1031443076353794181),(601,84633883999871247568805896),(603,8560320691626237272116),(604,1135044010865778712),(607,4685765758938131963924),(613,1031443075682607240),(615,1031442526463271045),(616,2398355985748178911254),(617,15053020595190753755202),(620,139105066745908),(621,123709353992393),(624,1134990674685763605),(625,767606847874518221259964350482),(627,16911859736),(629,16711942240),(630,262471399174598938578800623644),(631,1107986123915968564),(633,846777893941313576),(636,126034501605920164077404172),(638,881489780646695517812570234948),(639,11806281034482084618249),(640,1480779323962796200058800211902473),(644,1040448072624906333),(645,968389382498730167),(651,1139537163924963430),(652,124825428261902436262141993),(653,7637744768020833730696),(657,8560320682280388689972),(658,70125556787483129102409863),(659,1031444175731146949),(669,10331293683938851233812),(672,16711860436),(678,982999348172468244482850267161),(683,479135186863242091029519513687367696400390),(689,47830702170131),(690,139104865665236),(699,75263602232841539947774089),(700,135802035404852),(709,65289853472969423682175016),(710,436899747228860438),(715,125909249663177),(717,999917878962077846),(729,12618689956786087976982),(735,2031712),(736,76472970765273749857050711),(737,2398355982999265452054),(745,16979787800),(748,69823804979414295523401801),(749,38387453524891682856165414),(750,127008962699471),(752,16711860309),(754,9150274191577006022788),(755,7139670653093599115270329716981788),(766,76473634906643487004221587),(769,68010268667072701447536797),(775,5132068671078403787905528015323292),(776,16710942784),(781,1139535514053419196),(786,1753174),(789,40878466845031459475914359228731555880),(796,38387232159450403762200638),(802,65289853509024612403519621),(805,435607955214782188190436114303638191620102),(807,8597155632980245938341),(808,435582533303392589543607963695422059651101),(810,9335097462319832473640),(816,2251607453362558651177463149805572),(818,391842307055493139),(821,136904835899432),(822,1139511872741154868),(823,391851652166107156),(824,16711843924),(825,125908377215129),(826,2150175606465101724096830399414301),(827,1116972981668618280),(828,1071984270166769830),(830,120411020501149),(844,4828284216538656316666435257155900582643572754),(845,124807187726388),(847,15638257704),(848,1139532216055480524),(849,101166076813364),(850,8117490733720444018833),(853,15638241320),(854,16710533144),(856,66497856856305024539598900),(858,16712015912),(859,101717106917416),(860,1835104),(861,2039904),(865,12953264180),(866,1144045712428294318),(867,8560262142083443769477),(868,30528956027997586175721489),(870,490947338857463852),(871,200118431744044),(878,1117010915356762244),(880,1117012568382734481),(881,9187586560124268249128),(886,103366375186484),(887,1000349247404609903721594560550),(888,51177428023221085793878941840464576518),(892,105558955434048),(894,1144045712428351662),(895,123624471543818438381576233),(900,9076838533990616522902),(913,7563957790077264994440),(924,40878142403238241188206586428999933977),(925,8412152194057900466201),(926,824257148368265256),(931,118211795853465),(935,614089594669226572198767567012),(936,1139529467276009619),(942,4685968426419525902353),(946,118211795779737),(947,1139547059999383758),(948,1108012517094187048),(953,84122438541352),(954,7969952819276588195880),(955,14094960859604891517006),(958,986405427121201292),(964,119860794851473),(972,7859218300090709098629),(982,1823994134176776196),(983,3318039),(986,136901614051380),(987,89464237222577360865640456),(990,2039915),(991,3547445),(992,4685936913316963606553),(993,4685864843627626668054),(996,68916741670855888661446813),(997,1950094376336465940),(998,981871040161447976),(1000,25388475337673277540737030),(1001,2031809),(1002,3186967),(1003,25994340200031293565616132),(1004,3252503),(1010,1261048030589820950),(1012,3514649),(1013,3547417),(1014,107),(1015,62568921720526574835605640),(1017,38387195193896964582727721),(1026,16980279380),(1027,3350823),(1030,3547433),(1033,3547447),(1034,14499618272979467206722),(1035,262471399174598936929398964252),(1036,1783483730447679532),(1037,14942340130748496445506),(1040,463918593126637575),(1043,11252991316006586122306),(1046,1441187618913329169),(1056,1950092727203282982),(1066,2287643984011888607240),(1068,3547457),(1069,6936846558568128991572803021537352),(1077,1031441426817859781),(1095,188022595969046),(1109,119696643127111071534956573),(1116,3514721),(1121,126034501659974905484714052),(1125,7969898764533436194949),(1128,3481959),(1130,1108012517295775942),(1140,8458309563629885174702225714749481),(1141,1134992872366907445),(1146,51177427936563469212387985891740778502),(1149,1139534415280120018),(1151,136354073264332),(1152,1116993323170717828),(1159,88520953921552),(1171,119302649348120),(1172,119311306506264),(1186,4685968438514355200025),(1189,1396149423549374502),(1194,9076770979996205965513),(1195,4685864843627626627097),(1196,1139531116745236676),(1197,3210003713941840248852),(1200,1585320401322975249),(1202,3210003713942108708886),(1203,101715093651496),(1212,16980181064),(1213,125907840344228),(1215,210015244632155),(1219,42207532655818064223487422742362464392),(1220,7084369465202650300469),(1229,571991241496387622),(1237,990895282853224595),(1240,2398346974700297912356),(1246,136349240836228),(1251,2398355982998929981462),(1253,1040432681274720431),(1257,1117002668414541833),(1261,8560262138234951311495),(1265,16711860310),(1278,76775349870719781553152165),(1288,436899197473046557),(1290,4989943235330579381096770515427401),(1292,15237582597775054790694),(1296,1540287703248683081),(1300,2892057),(1301,18858385500),(1307,3416421),(1309,391851652166107144),(1312,3383639),(1313,2810185),(1315,3383607),(1316,2547993),(1324,13134536697924534214661),(1325,30527775260712291088408584),(1326,1589840491611349014),(1327,1544804495337644054),(1329,138003475005653),(1334,3383679),(1335,972894631594893445),(1336,11363568183911840456729),(1338,1261038134985170951),(1342,119307279958088),(1347,1585320400316342301),(1348,3137889),(1349,572017632325795902),(1350,1441221704109383721),(1351,990909030104375429),(1352,64987179143083960426365063),(1353,1400652473018236964),(1354,126034354072506568654004260),(1355,3416405),(1359,436899747228958790),(1360,2892097),(1361,21542740048),(1364,1139528917520589001),(1365,999917878962102407),(1366,1720444884831707191),(1371,7010469897823791005838),(1373,16913473632),(1375,8191061518541202309262),(1378,16711680064),(1380,262470492037476332793191841836),(1384,120960709206169),(1388,9335092958719869878472),(1390,1139529467276443805),(1394,3416373),(1396,436896997980028950),(1400,983009019209995691254937231378),(1405,9076770979996205916295),(1406,15238595941778422685775),(1407,16913473662),(1408,3394583752915957219336),(1412,3383655),(1413,210015244476478),(1416,1441187617906696221),(1421,68916298890444174362026125),(1423,2031742),(1425,4685765761687045423142),(1428,16711745608),(1429,2039872),(1432,14094960859603549184078),(1433,972888030699503761),(1438,11437553318590417354790),(1440,2629929),(1442,628941247698974383220416757902),(1448,13208332683068834390054),(1449,16711352344),(1454,3137879),(1455,3837359660480806289416),(1457,3837359660480806305800),(1459,5152286701149666038394332898271368),(1462,31434469571377318393446417),(1464,3449129),(1467,936844940499099784),(1471,139102919516317),(1474,1441221704109449264),(1476,13134545706772720951337),(1477,572024229395660862),(1478,628940642424331266672850813070),(1480,1441187618913361937),(1482,108313439338637),(1485,1010191112170163810792387452994),(1488,11437553318590417379366),(1489,1139536614974365860),(1493,194068164886588),(1494,436899745752399932),(1498,115758705980227952252215369),(1505,1108005919353659542),(1507,1787965337157812228),(1510,3449113),(1513,193520556646417),(1514,15089733919008555704326),(1518,99135717629532080812924953),(1526,1130507972356915350),(1528,2150098845719558013830939430526982),(1529,14610298737421724516418),(1530,1117010917370028164),(1534,17047691390),(1535,2039934),(1538,3481897),(1539,1139538264443338916),(1547,3481929),(1548,8523368657784785150088),(1550,1860056469454905382),(1552,8117414157133615865989),(1553,1878051627853185044),(1555,1540287703248216071),(1559,136903963369685),(1560,14508622639546173006970888),(1561,136354073288905),(1562,1121515066753286297),(1564,136354543165644),(1567,1002816059322052934992117514246),(1568,9187586561773334503608),(1570,512560070679870683213390626860),(1571,136903896260761),(1575,4685909890619486216217),(1576,15237479035876024066086),(1581,2924825),(1585,1139534415280120004),(1588,2398355981899552555037),(1590,2031680),(1593,99135754568056224505733137),(1595,8412688192243150422148),(1596,2064577),(1600,9076770979995400216723),(1603,1139540462862303419),(1604,1116971876787560489),(1606,1121518367436087446),(1608,1589821251701121029),(1622,572010485097603134),(1624,1396149973036507155),(1625,4685909894469320687636),(1626,1139547059999326365),(1627,193520556793885),(1632,136354408882380),(1636,14094708658021262041135),(1641,120960709206217),(1642,564567156693471051244406833309),(1645,1720444884831576111),(1647,210015244132399),(1649,572017630178164784),(1651,76170591772475986719899784),(1654,262470492148165809933201719312),(1657,25390246441303524251942918),(1662,1135025315879510148),(1669,968378385771675814),(1672,25636626539),(1675,127007486189734),(1679,108312969494662),(1686,116561655931021),(1688,4706083592785844862203511947985028),(1690,14094442976987919335551),(1692,995348849801969686),(1694,76170591758970140204089500),(1698,4095636594410358423596),(1700,9334908288592877338781),(1701,76775349870719781284741294),(1702,14905446628855839596585),(1704,255041944922882352690147565590),(1705,572024227247931452),(1706,74961075566961964667256977),(1707,16711598134),(1708,436896997912944662),(1709,31434469665959508711882760),(1713,4686022469615054446621),(1716,120960977641668),(1733,1108012517094449353),(1738,1121522215726686392),(1739,139103724937380),(1743,5054687129612434219030),(1751,124809335447748),(1752,227062506512466),(1761,23623114829),(1763,1031445275242807429),(1766,9335178530960543547549),(1767,13134550210372281212969),(1769,9076770979996205965462),(1775,118761551708365),(1780,1035942826683719814),(1787,1261048029516054545),(1791,1139528917520195737),(1801,11437553318590417354774),(1803,2695489),(1807,7563957791726800871560),(1817,7969880750134456926341),(1818,1121523864859762841),(1829,123323420585954960200024130),(1833,123622995615123215393153049),(1840,252559716987521837668862312452),(1844,1076479072627450006),(1847,107598235323386772274618404),(1848,1261030437329993745),(1853,8228184702363708260488),(1861,138003474981060),(1862,945858738031607955),(1867,9224227824150620070045),(1868,15638257736),(1869,6004048852978029629298392831410212),(1873,123314344747336099095494722),(1885,1135017066924613713),(1887,1071984268623061157),(1892,262470492037476332790507159556),(1905,999917328870719671),(1906,262470492295739760873408970758),(1907,990909029500002437),(1912,9076870068535266394247),(1914,11437445230550093045801),(1915,2150158273491163044391432973639684),(1916,38387195256937462955900969),(1917,14647043593583743614985),(1923,118210990121105),(1924,13134550210374361653293),(1925,15089914069593136472110),(1926,15237582618667453587518),(1929,257513593465923043311625748505),(1930,119688342114800850189107244),(1931,1265581320789745743),(1938,8523395679932775022742),(1939,436899745752383536),(1940,1002816059063748984961352482820),(1949,188022595969094),(1950,1540287703517159497),(1952,2150098845719447346883892655210500),(1954,117110270566547),(1961,11806488200064608313361),(1962,15089828501747556081668),(1965,262474118076930293647676858374),(1966,14905541226988472623148),(1971,1135044007710490648),(1983,119687567144357779625852969),(1990,224307687555116),(1993,9076820505846399418518),(1999,1992356458997280194564),(2002,7305658333200229924999),(2006,1117003218775326857),(2011,129757876101316),(2012,11806335077677747380245),(2017,15385039471619370270793),(2020,14905446628856040955950),(2023,13134550211474074664996),(2047,136351724003460),(2050,1116978479696093205),(2061,2031841),(2063,16980574304),(2065,16980574334),(2077,16980115520),(2080,571992890830938150),(2081,2072702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2713900 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32b414e8e531735 0x44c1fb80ed002e 0x104c4f08a1f1426 0x68200bc0af0f22) (w 0xdfc033827702aa 0x1a9c39f8009132e 0x12c2c280170f22 0x5e5a986bb1652)) (q (w 0x377c4a18cfd0469 0x3aec0b4810b094e 0x282c34387390ab2 0x1e442ac873f0012) (w 0xdcc3c889d10b4e 0x103c00b86a7076a 0x32346ef80148097 0xed41b9804b02aa))) (q (q (w 0x1a9c20785590b4e 0x44c0b44015802e 0x5c3c8804b93c2 0x2d4c35d8b29002a) (w 0x1ba411680f2802b 0x3fc10287ad1f92 0xc3c12b80710552 0x280c4cb8a130d06)) (q (w 0x5e0048a0b0826 0x1e441bf89d1143e 0xc52038c6b5076a 0x27840898a03137e) (w 0x1c43c889d1015e 0x1c65a986bb002a 0x1f2204ac791000d 0x3aec52d89430382)))) (q (q (q (w 0x282c34387391406 0x24001807b002e 0x1c2d385590e7e 0x1c400a809513a2) (w 0x2ff40448003000e 0x12c4e84015800e 0x1c0448071012a 0x2aea00ac0150006)) (q (w 0x5600a8007012a 0x1e2c00a80951261 0x42c03e4015800e 0x265c0ef894311d6) (w 0xd943c88a1f185e 0x1cfc2ac85ad12aa 0x287c27081ea802f 0x265a025c79113c2))) (q (q (w 0x1e4400b804b0942 0x34f200bc7911576 0x1e440aa826f1786 0x1cfc3598c4106e6) (w 0x5c2ac85ad0f3a 0x28ac73840718c4e 0x144a180851236 0x16b44df89e109c2)) (q (w 0x265c2c287ed002e 0x2aec03887910096 0x543c880030112 0x1e2c0038b53000e) (w 0x1ad43aa4005800e 0x562d8873f072a 0x11646e98ddf0025 0x16c439f80090ab2))))) (q (q (q (q (w 0x246a009cc470286 0x8ac218890f0346 0x27445098839008a 0xfdc5058ef513c2) (w 0x243c88a1f132e 0x2cac00a85b10e7e 0xf200bc0130286 0x1fb44e880450456)) (q (w 0x19c41a680091416 0x5400980170f22 0x4e3c586bb1656 0x5600986b30735) (w 0x5aa00bc6b30845 0x1524264825b08aa 0x280c48d89430136 0x213c0148f5300ca))) (q (q (w 0x2b9451b8c0511a2 0x2e8441c883d148e 0x245058a1f044e 0x4c35987910b62) (w 0x5c4cb80151656 0x143c580130f22 0x2592001c003000e 0x28a45e94005878a)) (q (w 0x52c50d40079bee 0x3552009c00313d6 0x1cc4ef40158a92 0x5600a8918802f) (w 0x2b945208a711441 0x3c32014c7e30fc2 0x22f445887cb1eba 0x59461f8efb1156)))) (q (q (q (w 0x49c095810b0052 0x26ec81180299aa2 0x24bc4e78c6d141e 0xf650d800313d6) (w 0x9d460387271f25 0x32c16f836305ba 0x3ffc0178409046e 0x18fc3558215058e)) (q (w 0x1162b2860b0ea2 0x39c70f8b1b12b1 0x73429586770632 0x1a0c31b81bf087e) (w 0x11ac4dd80451402 0x15943a889eb139e 0x101c74b4045932a 0x29c02987610097))) (q (q (w 0x1f044ca804505f2 0x11650d902313d6 0x1c602f87cd13a5 0x250203ec6770f99) (w 0x27d42e5803d008a 0xc504892f18da 0x2f540b440138026 0x11629884ed09a6)) (q (w 0x11479e80df1145 0xf6451d8b63024e 0x1a1c17d846b00e6 0xf4811804580f6) (w 0x26ec50d814b1412 0x273c63689eb141e 0x4c4fa892f0006 0xfcc7a04013a036)))))) (q (q (q (q (q (w 0x2bf465b828a807b 0x22e4428862f1b86 0x1bc4415883315ca 0xf1415783f907e6) (w 0x15940f48a012046 0x4c24b8a0f1376 0x2504002812b0216 0x24bc00189eb18da)) (q (w 0x21650d901f1436 0x13fc40b85cf02c1 0x370c3168afd0c96 0x22e442881650c5e) (w 0x20ac4198ae50fd2 0xabc09583f90de2 0x66450789bb12b6 0x7a45008073010a))) (q (q (w 0x31b424780130aca 0xc4f58a1b125e 0x3c2c7c686468113 0x161c19586e90cbe) (w 0x205c2a9810712fe 0x290453688bd0c5a 0x1f8c3f087eb146e 0x7940b2852f0a66)) (q (w 0x2561e1863700e6 0x246404bc30b1aa9 0x28040f280950a56 0x3d14044801303d2) (w 0x2144dd8a0f0332 0x28243e089950aca 0xc4f58a1b0296 0x58204ac92f18da)))) (q (q (q (w 0x205c2e78b0b0546 0x22f46138dc30c5a 0x1fac78b8a4114da 0x66450789bb0fc2) (w 0x1ba43ae40b780e6 0x2f1c3d688191eba 0x152404b406b80d6 0x4ac0358919012f)) (q (w 0x4c04a80b702be 0x2241de83c3091e 0x2144dd8a0f1e8a 0x28243e089950aca) (w 0xc4f58a1b0296 0x12a04ac92f18da 0x35547ff81f91a6a 0x24342a481cd1842))) (q (q (w 0x1a145b686991232 0x3d1404a836b03ee 0x1f044ca80890776 0x182c2078a0f1376) (w 0x7a45008a09010a 0x31b424780130aca 0x27ac50d814b125e 0x407c50d90230006)) (q (w 0x223c725404b9436 0x11cc52088bd17aa 0x28ec3f087eb1e2e 0x216427f408982c6) (w 0x11942c48ae91146 0x17c2c084c30a96 0x2de23f80cc812b 0x6ec065805307e1))))) (q (q (q (q (w 0x10a433e84b500ba 0x3ffc11e80b711fe 0x3d14225845301ba 0x30cc04a816080a7) (w 0x17c02985810ab6 0x182c50789bb0112 0x214025811313be 0x52c50487c1132a)) (q (w 0x31b450e800313d6 0x17600981ad125e 0x25620b8b911eb9 0x161c196865f1f9d) (w 0x11142a9810712fe 0x22e4317862d0aae 0xa5c5208a6d146e 0x44c427885110ae))) (q (q (w 0x2194095863701fe 0x5205bc10f1eaa 0x2dc20e809505c2 0x26ec02e812b0f5a) (w 0x3fc0878497141e 0x3d1400981e91402 0x28243e08995010a 0x287400189eb0296)) (q (w 0x12c08989df18da 0x1840354015925e 0x14c2c0855b02c2 0x182c50789bb00be) (w 0xa34173891880a7 0x20647ae82bf0836 0x4ac05b8bc70f5a 0xf0c1de80530112)))) (q (q (q (w 0x125c50789bb002a 0x7a450080ff021e 0x44c4ef860b0026 0x1f044ca80850096) (w 0xc4f5814b1412 0x564978c6d143a 0x309c6e18cf31711 0x1a6445188bd1192)) (q (w 0x3fc08981f70d0a 0x52c504801500a7 0x280424b8a0f1376 0x12c08989df03d2) (w 0xc4f58a1d0026 0x5650d8c6d125e 0x136c0e78c390c05 0x4c00a89f50a8e))) (q (q (w 0x12c08989df010a 0x4e50d8787125e 0x565a2852100a9 0x2d8a025c9870519) (w 0x314202ac46b0d0e 0x2a8c032405d8d0e 0x4543ac8ec880c3 0x12fc6a982970a62)) (q (w 0xfdc1e2806500c2 0x1863e18131025e 0x12aa035cbab17a5 0x20ac43883310fa2) (w 0x2161fb846b1e1a 0x2561878a931741 0x1a34254837110f5 0x254119880711ba))))))) (q (q (q (q (q (q (w 0x214504867908ca 0x18fc355801903de 0x156c2c0843508c2 0x103416980ab0a56) (w 0xafc0d28b770f9a 0x33c04c804b052a 0x1ac48c830b051a 0xfdc187834d02b6)) (q (w 0x4c4097812300e6 0x286c2b2860b0f86 0x273c03089410396 0x27ac31389bb141e) (w 0x2874636840f0006 0xb9c7ad40198026 0x204c786841b1742 0x2f4c45e88b110b2))) (q (q (w 0xfc43b987cd1232 0xeec1e183bd1356 0x1f0c09883f70032 0x72c50d85650c16) (w 0x283c4e780611282 0x31b400189eb1376 0x365a00cc013143a 0xf7c2e082910432)) (q (w 0x72c0b9860b051a 0x24641358bd28097 0x1fcc1278a090096 0x48c03089410032) (w 0x283c4dd89cf0f86 0xd344f5840f0026 0x159450e8c6d07ee 0x1de200cc0031436)))) (q (q (q (w 0x1d6c53687ad0592 0x7fc0fd8103008e 0x41042e18d53109e 0xf140328c69097e) (w 0x2502025c3f7061e 0x7a4500804b0532 0x26ec50d85650032 0x28746368013141e)) (q (w 0x1cf413f40198006 0x1d2c34f823f06d2 0x2640b9406586fa 0x2f4c035c91903a2) (w 0x287478680859162 0x3a3468f4095939e 0x301c329872b007e 0x280436880910caa))) (q (q (w 0x28845a886810a96 0x3c45208b0918a2 0xd8c11b823d043e 0xfbc042814106fa) (w 0x5040328a09012a 0xc4f589cf1436 0x4c00c899506fa 0x1e429a805480cb)) (q (w 0x7d46a689b080ab 0x15540998f9f0f5e 0x2884042c2290e42 0x283c5208c510b66) (w 0x1a1c00c801302b6 0x1941e2826d07e6 0x31b400189eb139e 0xd642694091943a))))) (q (q (q (q (w 0x22c437f8a87196e 0x2a844164095909e 0x40c099409997a6 0x162438d846d066a) (w 0x2cc43bb8ae50b0e 0x1f6432888e710a2 0x22ac65b8359102a 0x29b452083c5150e)) (q (w 0xb9447a40b7812a 0x152c6e38a00818b 0x1a402385870f6e 0x6c16680c508da) (w 0x290454687bf101a 0x105c1f787ef0ece 0x107417089950282 0x24405b88bd10b2))) (q (q (w 0x283c0ad8019012a 0x26448c81d11376 0x4c4e78065078a 0x31b450d807313be) (w 0x11e00189eb143a 0x2802062c2471f49 0x87c0128527031e 0x16041b6817f0326)) (q (w 0x3a42ae832301f6 0x1d9c02380c5005e 0x1cc50d89df0fde 0x20344598a090e96) (w 0x5420e82e107e6 0x22f442c841707de 0x56c04a8091016e 0x26540a089bb141e)))) (q (q (q (w 0x26448c81d10032 0x27ac4e78065078a 0x189c0098a1d18da 0x17f401740258006) (w 0x3edc31d88d50a4e 0x170404680810da2 0x105c1f78015004a 0x74405b88bd10b2)) (q (w 0x28243a580991232 0x286c0a080950122 0x26ec1e2807313be 0x2874009815b141e) (w 0x27ac4e78019132a 0x31b403286270006 0x9604685e4802b 0x7b2023cce703bd))) (q (q (w 0x1df41d683071c3e 0x2362048b668103 0x202048c60b0519 0x31b42078627008e) (w 0x3040c48ab6808f 0x2c44de8277007e 0x23404880470156 0x1cc4ef8f45004a)) (q (w 0x26448c890f0282 0x273c00c89950026 0x194313800313d6 0x11e00a894118da) (w 0x14d45e982ef01b5 0x6d448c80a500f2 0x644ca81cb0542 0x182c1dd8065139e)))))) (q (q (q (q (q (w 0x31b40238a1b0aca 0x4c00a89410006 0x7e420489868103 0x6bc0c48091004a) (w 0x182c0a081cb1356 0x282402a89190aca 0x11c1dd8a1b0102 0x273c03280151282)) (q (w 0xc4f586270026 0x5e200ac019132a 0xc4f5807314fa 0x5404f837d092e) (w 0x644ca80130282 0x23a4342885a808f 0x17a42f985ed1482 0x213c42882970e42))) (q (q (w 0xbbc41680411e4e 0x2ccc48c4041878a 0x29f40f48a010082 0x2874507807313be) (w 0x5424b800313d6 0x4c0a08c6d008e 0x5d2020c019132a 0x277c53e8f451f5a)) (q (w 0x1cc0e58141092e 0xc4f580411282 0x5400c89950026 0x4e2df8a1b0f0e) (w 0x27ea00ac1f500dd 0x283430886730096 0xc5038517093e 0x282c00980090826)))) (q (q (q (w 0x280a00cc0130012 0xf2020c9310ce6 0xf65d68f270256 0x11e0e5813902ed) (w 0x4a032c5e70c59 0x4a037c00313c6 0x18ac08b40819656 0x2361858283011a)) (q (w 0x20e046808f0105 0x17c03b87cd1235 0x20408f899680ef 0x2ffc009806f0f22) (w 0x3d14041408d8026 0x65c091891b039a 0x20e4a184710cde 0x2ba403b85cf09d9))) (q (q (w 0x1cc6ac80890b1a 0x250c23589bf1426 0x337c5ae8f3c80ef 0x22c47e4841b0aae) (w 0x3c3414e826d109e 0x43c3d681230092 0x20c03b83d901fe 0xd944e8846b0052)) (q (w 0x282c50989bf08e2 0x1ad400480031576 0x1e6c3c8878b0102 0x2341bf874100de) (w 0xa60098bff0026 0x4a024c7910025 0xf4c0b44077815e 0x116022810b078a))))) (q (q (q (q (w 0x10942138a4317b9 0x1afc5da8d108107 0x20c02280898d7a 0x151400640458d0e) (w 0x23e0248aba8107 0x1dc04080450026 0xba022c06f0052 0x2462a4864513b6)) (q (w 0x158c1e980150079 0x33b2002c3c5000a 0x18bc6e184651e76 0x228c45e82bd0122) (w 0x19945b686991236 0x3d140fb868500a6 0x250c35981e91406 0x1402489d102ce))) (q (q (w 0x1dc04680290026 0x16040806f008a 0x26dc51b86851b9d 0x26b421381e91136) (w 0x543de8004802b 0x11403b806f0052 0x16009808f0026 0x4c00ac0730ce1)) (q (w 0x4a002c00500de 0x12450f40298ce2 0x1e2c0094005800a 0x1844a14005800a) (w 0x284c2dd8997008e 0x2ffc4988f670972 0xc00286250826 0x20400987910d6a)))) (q (q (q (w 0x24c201ec0130ce2 0xb2022c0050092 0x161a016c9970c16 0x290402e8287010a) (w 0x2624136809507e6 0x4c004802d126e 0x11ac20784970826 0x1a1c04480550fe6)) (q (w 0xb600180050c4a 0x1e4448d81d11869 0x15400985bb005a 0xf403b80030c4a) (w 0x4c33880450102 0xb45ff8012805b 0x1e4402089d0805b 0x12c0238942807b))) (q (q (w 0x24c47b38a1f1426 0xf404084130092 0x248201ec013000a 0x355a023c92506ca) (w 0x1401e80471c6a 0xb449380130d6a 0x1e2c0098671000a 0xa6449e403d8026)) (q (w 0x244e68a0b0032 0xc00286250026 0x48c599891a8033 0x10477c87c305de) (w 0x6402489d1143e 0x11400186250102 0xb40028927007a 0x265c3598e34800b)))))))) (q (q (q (q (q (q (q (w 0x114002804913a2 0x4c3c5802d0026 0x1cc00986bb0052 0x952001c0030c4a) (w 0x332473040058826 0x32dc1ac881a8027 0x17740f94019950e 0xb630386a08053)) (q (w 0xba01ec2771a15 0x5340174041829e 0x114c12c862105a2 0x334c2bf85f9005a) (w 0x3c92022c5590b4a 0x142023c5a90ab2 0x1262d7814303ce 0x12e31d87490b2e))) (q (q (w 0x23ea022caa90089 0x301a028cc6310d6 0x1aac4b380538756 0x194202ec003041e) (w 0x15a030c019050a 0x83c4b3858b0af2 0x133c2ac85a90ce6 0x320401740578006)) (q (w 0x1be3a48441090e 0x4d203bc14909dd 0xb844e380a100d2 0xd143d7864f0e2a) (w 0x1a1c11383bb050a 0x213a034c00307ee 0x2c8c161871f0a32 0x64401f82bf00d2)))) (q (q (q (w 0x11946f489bd01d2 0x15642c280d705a2 0x273c3438227141e 0x1cac12289a71412) (w 0x1b744ca8dd31cd2 0x1e1c3c88941143a 0x19cc361815b0da2 0x1bc02b8dff0e8e)) (q (w 0x15642678ad1005a 0xb5202bc0030b52 0x1a600187b50e7e 0x1b746e9874d00ad) (w 0x2b44267802d00d2 0xc03f85a90ab2 0xc1c18dcc80af 0x1a41c181f080d3))) (q (q (w 0x3bc468f406f8006 0x72c4d587250dea 0x1a4305838304e2 0x216454640818006) (w 0xf1c1df88bd1a8a 0x2eb4026862d0a1a 0x36c2042c5e9005a 0x1bd4427819f0e32)) (q (w 0x4dc16190411aa6 0x22600183f70776 0x17b41e383bf1889 0x354c47f803f0be6) (w 0x1d5c3af87611716 0x250404280890ede 0x365c7db84570102 0x2824349863b0772))))) (q (q (q (q (w 0x741fb86d10826 0x17433989790fe6 0x17c179401d8006 0x74462881731012) (w 0x9b41f78363043e 0x1a1c20f89010696 0x3d450480551232 0x265437683bb0006)) (q (w 0x19cc4bc8791003a 0x1894821800300ba 0xb0403781d4803b 0x318c47d8a63042a) (w 0x1ae42da860100a2 0x1fc02b903b003a 0x9e200ec0030d86 0xdd4293803f0006))) (q (q (w 0x18ec1dc85dd0ed2 0xba028c0030e92 0x9ec141804f0d46 0x83c3558309096e) (w 0x15e4d480030692 0xf9202ec0030689 0x1fe001806f8d6e 0xe0c56e87370689)) (q (w 0xcfc6cb40818006 0xc36887490052 0x2e5407081dc8053 0x28c12583af059e) (w 0xdc02c8de9005e 0x11740568ee3003e 0x9dc0aa874d0ab2 0x166001831b007a)))) (q (q (q (w 0x2263058a6300d1 0x236001800b0dc5 0x39ec006850706ed 0x32342bb8dd3015a) (w 0x3aec17081231786 0x1ce478988550a56 0x15644e8807b0d0e 0x169c39f808d044e)) (q (w 0x7449880091416 0x7a41fb8a1b1576 0x23e50d8aff1352 0xd0c1e5800f05e9) (w 0x31e404789970636 0x286c2d3873f011a 0x1cfc046400f8006 0x744978929011f))) (q (q (w 0x6c45f940918b0a 0x2f3445c8b0b150e 0x215c07e810914da 0x105c010884f10a6) (w 0x1a402e89410776 0x28243968735053a 0x1b443558051180e 0x83c50789a707ee)) (q (w 0xc0f489790826 0x23e2d3808e80a3 0x26543c380511439 0x3c048807f011e) (w 0x23c80f800f0f2e 0x742e94051801e 0x2fc4591407f801e 0x6040f7830d01de)))))) (q (q (q (q (q (w 0x1a1c05082e3068e 0xfdc11388550252 0x10a047c00300f6 0xeec01082c31682) (w 0x21540f18941011e 0xd3411383f704fa 0x26ec507801d0c7e 0x287403f89a700f6)) (q (w 0xa450486870f0e 0x1440f489cf001e 0x94c02c407f8006 0xa4313801d01ee) (w 0xc6c02881e9001e 0x23e001807f132a 0x92c0ee82fd01c1 0x7c01b8de90146))) (q (q (w 0x330405e850b02a6 0x9dc2c08607005a 0x85c5fa8059007a 0x156400e8345048a) (w 0xa431381e900a2 0x265418d874d001e 0x7e001808f00fe 0x9c65b8a8700c1)) (q (w 0x301442b88bd057a 0x1fa43f58b0914da 0x9e34387e10fce 0x7c02c876d0b01) (w 0x1fc4ca831b048a 0x3c2ac801d0052 0xc0f4862700a2 0x3c3c8800f203e)))) (q (q (q (w 0xa63a48708803f 0x3e00f81c9001d 0xc3e0806f1329 0x7c6cb8a08803f) (w 0x744978003041e 0x2c7c50d800f13d6 0x28445f9401f934e 0xde4dd8a0f0a9a)) (q (w 0x2fc47ae875b1aa5 0x2a340b28c3f1032 0x22f442c87eb1622 0xf642a685631156) (w 0x408c03d89bb141e 0x273c36880891282 0x7a431385cb03d2 0x3c4f5801d125e))) (q (q (w 0x407c00f89a71436 0x7e50d81c91436 0x146001800b07c9 0x2450587c115fd) (w 0x278c028899700ae 0x7c00e8931001e 0x28ec091839080a3 0x7a44e8846b00f6)) (q (w 0x265c1a1874100a2 0x282c00789e30f82 0x26a400e89310012 0x7a007c003003e) (w 0x1e74007401d8f16 0x3e00f801d143e 0x3e0078791003d 0x764e687c11319))))) (q (q (q (q (w 0x1b8200fc1830fc9 0x3ac0c58b770e46 0x1460e88abf171a 0x213c02bca4706a5) (w 0x1da02cc227082e 0x24ba030c0030e9a 0x14a037c00312ce 0x14e00186ab041e)) (q (w 0x1de01780930499 0xc037805309cd 0x1fe00184e680a7 0x2dda047c01907e9) (w 0x74414686a50f12 0xfa048c0030706 0x1bd41a08093990e 0x2b6404e8d970772))) (q (q (w 0x25600186d1001e 0x5ec2cf83cd05b5 0x1c9c39984550dba 0x16bc5d1897b05d6) (w 0xc041f040998006 0x131c16d82590ac2 0x1b4404d85490996 0x26e00186a90b5e)) (q (w 0xc5c031806d0fad 0x291c5b88b3d04be 0xbbc4278853138e 0x26c031c9191ea6) (w 0x7bc10b83410dba 0x12c50482270132 0x1b60018a1d07ee 0xcc48c81d70a35)))) (q (q (q (w 0x34b422f8c1718e6 0x183465a883d086a 0x2cf460386590e26 0xd141868735040e) (w 0x3c4e786d10706 0x1c44194409b8006 0x301c32c802503f2 0x3c39a8267063a)) (q (w 0x23a050c0030da2 0x308a051c8591172 0x23c40d88b3086e 0xfdc65685f107ea) (w 0xc0508344814b 0xc5c23782ca8143 0x2c8c02c88510e42 0x74405083bb0586))) (q (q (w 0x32b414e82251232 0x283c04d89410be2 0x89c00789df07ee 0x39202cc9cf0d0e) (w 0x1c9429e81a302e2 0x1dbc00682fd0192 0x26e0eb86a504e2 0x3043068cc100a1)) (q (w 0xebc017809b004a 0x84c368863f02a2 0x16410b86dd0682 0x89c34382251232) (w 0xfdc4e780951412 0xc2078995143a 0x10dc29884f880a3 0x206c36688b3033a))))))) (q (q (q (q (q (q (w 0x23c54680a5077e 0x17c416183f51622 0x1bba04dc3f7195a 0x2dc445c82610032) (w 0x213c4298857148e 0x1444a0829d0136 0x89c343805903de 0x1b404a89cf1412)) (q (w 0x283c4ca8a1d07ee 0x3c31f807f13be 0x2582028c0530826 0x1b603c82ef0152) (w 0xc028878709cd 0x1bd409b809280a3 0x89c0e8806280f3 0x85c1fb8a09038a))) (q (q (w 0x26450e804b03de 0x12e00184e70f0e 0x1b448c81d707c5 0x2b6450482270d0e) (w 0x85c103802f0bd2 0x122c1c1866d091a 0xc368800f139e 0x7445b88e9a80c7)) (q (w 0x26c48c86dd10a6 0xa7403681ef042e 0x18fc113868700b2 0x28741fb89cf141e) (w 0x3c4ef85f10f0e 0x16600180631282 0x2b6404e83b900f1 0x1fc36880591412)))) (q (q (q (w 0x3c02889950096 0x27ac00180530826 0x1b0c4d3404b925e 0x12e001804b125e) (w 0x12c028c00f002d 0x301c39a83448097 0x83c3558a1b0706 0x13643b740538006)) (q (w 0x17a450d86d10706 0x5bc6a640598006 0x29b45c28a7502ba 0x22c464888590fd6) (w 0x1e1c50e862d117a 0x103c13e80591436 0x14c507800f13be 0x31b4025815b132a))) (q (q (w 0x2e8c399874e80a7 0x83c50d80598da2 0xc35482b913d6 0xfd46588f2880c7) (w 0x324442c88130fd6 0x283c031837b117a 0x3c4ef85f107ee 0xc1424e8e1280c7)) (q (w 0xefc5c28cc91032 0x215c41f890b078e 0x273c0ed82550042 0x277c2f88a0f00c6) (w 0x26546368b1f001e 0x14c80289410826 0x3c4ef804b02b6 0x14e00186ac8097))))) (q (q (q (q (w 0xb4401540638096 0x165c24d802f1556 0x3c338402b8006 0x48c6cf84c880db) (w 0x116c32d8bc30e1a 0x2554017821708aa 0xc015873315f6 0xebc62789428057)) (q (w 0x282c11383f70056 0x16b43c5800b143e 0x2cac39f8d950f22 0x24036807313c6) (w 0x12c6ab80030d4e 0x87c4a5402b80c6 0x332414f827b1592 0x215c20d841705c2))) (q (q (w 0x1f843f48a4714da 0xfdc2f78ea31ca6 0xc1af831e80f3 0xbc01985228127) (w 0x24c05382ff0506 0xce001820f075e 0x43401083bb068d 0x284c0b380331286)) (q (w 0x2c046879117fe 0x278c39f86a7041e 0x86001806d00e6 0x206c7298a490ddd) (w 0x10a019c5ef1d46 0x18b458088bd101a 0x4940948ee50066 0x1a1c14e88551e26)))) (q (q (q (w 0x1ec5058a13044e 0x1e4400183f7195a 0x2ffc59480090c7e 0x1e74562802100da) (w 0x18c209802b1aae 0xc19240218096 0xce001831a8057 0x84a021c0030639)) (q (w 0xc10b404b8006 0x236001834080c7 0xe32049c0030705 0xc10840958006) (w 0x26e00183908133 0xe6204ec003072d 0xc1ce40a18006 0x2a60018136814b))) (q (q (w 0xdba055c0030755 0xc1d740ad8006 0x2c6001828e815f 0x1cea05bc0030241) (w 0xc10e40bd8006 0x31600181808183 0x107a064c00307a1 0xc24540cb8006)) (q (w 0x33e001848c819b 0x11ea068c0030965 0xc12240d78006 0x37600180f481b7) (w 0x2e206fc00308cd 0xc0f140b98006 0x39e001834a81cb 0x2a074c0030685)))))) (q (q (q (q (q (w 0xc107400b8006 0x3b6001896681d7 0x832077c0030d35 0xc35b40f18006) (w 0x3d600183e881e7 0x1bb207dc0030909 0xc27940fd8006 0x40e00181d281ff)) (q (w 0x802011c0030045 0xc0ab41078006 0x43600183268217 0x1ae2001c0030d61) (w 0x89c02b40218042 0x232c09f817680af 0x44e0f7805c821f 0x8408ac79b2035))) (q (q (w 0x11c42f085648043 0x47e11b82ac8237 0x1aac60380a90e4e 0x3ac019800f13c2) (w 0x48601080fb01e6 0x286c355811f0151 0x3ec07980eb0066 0x55404c411f8042)) (q (w 0x8dc033803f0752 0x19ac6ca82ad0f16 0xcc007874d023e 0x3ec07980eb01ba) (w 0x3c090811b0042 0x254025811680cf 0x39c09d80f50152 0x843a685850196)))) (q (q (q (w 0x3c40289e0812b 0x137c06d80c28133 0x1b1437e804f0442 0x6a438a82d70496) (w 0xb8417789190a92 0x19c01080dd0066 0x162027c6a90da2 0x352401f40598d52)) (q (w 0xcc057802f0486 0x3e424a860e8187 0x130c110864d1982 0x30c35486d1001e) (w 0x1d340198367011a 0x12c031827702aa 0x32e2a4802100b2 0x92c17e82d70e29))) (q (q (w 0x24642a480cb0906 0x19c06e805f00ea 0x12c01e86a90da2 0x30c4010803300b2) (w 0xd9c04680c3200a 0xf413b821f009e 0x1640f7804b00c6 0x1d34033803302aa)) (q (w 0x25449787710042 0x38c138404b8132 0x4342a2860d0166 0x5543688235039a) (w 0x9c29d404f8042 0x1ec4dd90051282 0x2462013c92f139e 0x19c17082ef009e))))) (q (q (q (q (w 0x87c06d803c809f 0x1a1c03d80331ab6 0x8406e8a09139e 0x18c061403d80ce) (w 0xf41f780db00ba 0x17340138093009e 0x19c019800f0096 0x8406e8a090fda)) (q (w 0x286c04a892f13ea 0x9e80d8b1f0132 0xf6070853d0105 0x3a43a681550135) (w 0x189401080270097 0x1cc0368051004f 0x2b44f54027804e 0x9c010834d134e))) (q (q (w 0x12c00bc00f002e 0x1be4013899f0042 0x1e74013800f133a 0x362c006400f802e) (w 0x12439580c8802f 0x16a40a18e3318ee 0x3c2ac87650e8e 0x3c419981728043)) (q (w 0x50c06680af0396 0x8c463b402781da 0x213c7a989191e0e 0x2824232868500ae) (w 0x330407680470b36 0x24a43a381430042 0x280449783f70ab2 0x86007899513be)))) (q (q (q (w 0x2ec07884530075 0x8c0e581d1027e 0x6b43ba810f02f2 0x189201dc5b9013e) (w 0x2f4a010c9a70042 0x11450d4047917a 0x33540e68240808b 0x3c50d85590c16)) (q (w 0x58c00083048093 0xa142808819187e 0x204c3f58cb11992 0x105c1df8b85053e) (w 0x41c323400187ee 0x332438b883f000a 0x238c14286cf19b6 0x232400c8a870ffa))) (q (q (w 0x2e1414f8001117a 0x18b2025c3f7082e 0x242c45c80051f72 0x1244a0804b009f) (w 0x1144e78a01141e 0x3c1fb84170776 0xbc30d85d88093 0x3984014801b001a)) (q (w 0x32c44a581230252 0x2c40238813073e 0x33540e6891905ce 0x2bc3058b7f01ee) (w 0x286c50785590332 0x1a0c50483bb053e 0xfdc02289cf1402 0x13c0004029801e))))))))) (q (q (q (q (q (q (q (w 0x337c142400187ee 0x445e890d0032 0x105c02480291282 0x1144e78a0f170a) (w 0x6c4455400187ee 0x1645c80050212 0x33540e68bd31231 0x144a0860b0126)) (q (w 0x291c5e688b91962 0x4427885310ae 0xfdc02289cf1436 0x104c2ac8995141e) (w 0x277c0078021017a 0x182c66a400193d6 0x600089a6800b 0x1600780930009))) (q (q (w 0xaa000c00113e9 0x2fd404d401981e2 0x24bc05e80f30032 0xcc3a6802180c2) (w 0x312000c00f0002 0x9dc1b182370152 0xa607980330206 0x64fa800113d5)) (q (w 0x18840638b771719 0x27c0bc402b8a7a 0x1f543fd40458b5e 0x1544152810709c6) (w 0x15d44618a950e42 0x11e21d8a970ad6 0xa0c05580d91831 0x4f436e80f100ee)))) (q (q (q (w 0x27c02281ad028e 0x2462022c5af01da 0x1264ca8f531e0e 0x89c0248a19109d) (w 0x26541fb81191412 0x1fa022c92f008a 0x11a013c92f004e 0x11e45e88b31026)) (q (w 0x17c4023896100d5 0x3b450080271282 0xfdc007892f0286 0x1c647e14027932a) (w 0x32d404840479166 0x1fc057802516fe 0x31ca012c0250056 0x92015cf531c2e))) (q (q (w 0x24640e88143015e 0x2654500843b0056 0x960078771125e 0xae5c580470c59) (w 0x11e42888b3011d 0x944a085f10055 0x9c500899507ee 0x17640174025801e)) (q (w 0x24c06780ff01de 0x24bc03f868901da 0x3c50086831412 0x1c843d784e2804f) (w 0x105c2b582e7050a 0x21644098a970836 0x1b2445e88b3020a 0x50c035843b12c2))))) (q (q (q (q (w 0x282401389410a12 0x94344868301da 0x26541fb8a0f0ace 0x273c007892f1402) (w 0x964fa8001008a 0x9e00782db1a61 0x1cdc022ccc10569 0x9c00180b50e56)) (q (w 0x352a024c0af036a 0x6dc0538a910472 0x130c0d984630312 0x6b416d802f004e) (w 0x12e00780af0116 0x1cdc10386d70089 0x6e412840458e56 0x3c416d80270096))) (q (q (w 0x6b4024805d04d2 0x11461980af0116 0x58a013cb7f0126 0x1f84317841b01aa) (w 0xfdc0cd8a5d109e 0x11401380c48093 0x2dfc0b080490246 0x273c4ca85670ee2)) (q (w 0x9e50d80930bd2 0x332478481e11cc1 0x28dc5368c1d0836 0x40409488591026) (w 0x22f445988b11922 0x32cc02487170eb6 0xfdc5d68b8b0c5a 0x9c05780971232)))) (q (q (q (w 0x27d45008a0f0826 0x11600789cf132a 0x307420d8cc90cc1 0x4a442c881314da) (w 0x22f44588c910202 0x18b40268cb30092 0x2bc04b891907ee 0x27d42098045004e)) (q (w 0x106a013c9cf132a 0x204c5368c1d0026 0x404094868310b2 0x2d7c45e88b10222) (w 0x14d45e98197000e 0x2462003c43b07ee 0x2dfc038800700fa 0x3c24b8a01015e))) (q (q (w 0x1e4ca84131436 0x4e3178a8902dd 0x1e4fa8007004d 0x2f40038c4f1281) (w 0x26544fa83f7004a 0x64d3800f0002 0xcc3a6802113e9 0x64f5800f0002)) (q (w 0x1e06b80ff005d 0x2010c0390435 0x280a000ca1b0f2e 0x316c7374025801e) (w 0x1e475181ef1ca6 0x284c31b8683053a 0x32b401589a91416 0x26a2012c0250826)))))) (q (q (q (q (q (w 0x27840b3802507ee 0x435a800b0012 0x2c39f8755076a 0x96000807f0d6a) (w 0x27404d80f10081 0x9e39f800b0216 0x40138025132d 0x944f18000804b)) (q (w 0x43c880011576 0x943ce8000804b 0x3c05e807e804b 0x960008791004a) (w 0x601284eb0001 0x1a012c2270bb5 0x7440698b770152 0x2f4c29589190b82))) (q (q (w 0x273c78688b10c5e 0x1bc4d383f70076 0x277c497800f0002 0x9e000807f00e6) (w 0x401387c1134d 0xfc02180c4804f 0x1a7c14080230152 0x351428684908047)) (q (w 0x8ec37a82ed0cf2 0x4c5458419057e 0x273c29a83bb0152 0x21c04f8919000e) (w 0xfdc34f80230b82 0x9c2c289a71412 0x24bc007800100de 0x4039807f13be)))) (q (q (q (w 0x223c2888826800f 0x297c31782f11b86 0x12414f82c514ba 0x255c4a283f707d6) (w 0x4b42098a0f134e 0xa2003c001000e 0x3cc01980191ffe 0x1e0038a1b132a)) (q (w 0x1f04505401380a6 0x4c00cc7911352 0x4e00380090002 0x29401984090181) (w 0x1d041b289d1142a 0x280c4cb8a0b0066 0x1e44007800b0012 0x150400380130002))) (q (q (w 0x1e00380010b0a 0x92402e82910435 0x14e4005c5250eda 0x29bc0168d1708fa) (w 0x3c394872b0afa 0x8e36c821a8027 0x3c08e80890102 0x156c2258016804f)) (q (w 0x5e2be85830e66 0x14e439a86c70015 0xb468b847d1b16 0x3a640078013002e) (w 0x210445e400b9412 0x19d45c5862d0e36 0x410437486e7078e 0x89c34280251336))))) (q (q (q (q (w 0x9c4a0800b07ee 0x280450784970b72 0x82005c00f069a 0x22404085830db2) (w 0x8a009c00f0c16 0x1cdc034805d0006 0x24c30580050e5e 0x1cdc0894005801e)) (q (w 0x10d436585810c8e 0x1d5c38b84fd0ede 0x160e58004802f 0x13442f982971ded) (w 0x29641dd8bad082e 0x1c6c38b8759002e 0x11c51b868907ee 0x2434051890a802f))) (q (q (w 0x25040428017155a 0x2c4e787f3000a 0x45008a0f07ee 0x48c69c4005801e) (w 0x10b43cc8ee70a96 0xf416c8a148017 0xcc2c08d690e52 0x24643b682fd01ce)) (q (w 0x3f40548a0100aa 0x282200bc00f139e 0xc400580171396 0x2a410d8039006a) (w 0x39c07e80df0142 0x24bc00289950066 0x1c209807f134e 0x2502002c00f0002)))) (q (q (q (w 0xfdc42787e10022 0x286c0cd80e50572 0xd34096827d134e 0x2bc45f9400b82b6) (w 0x466e1807300ca 0x1b941598c8919c5 0x30cc7458ebf097a 0x27f41558069001a)) (q (w 0x182c04987710db2 0x2fc48c4017804e 0x14842c384151146 0x1c3c261800d08ca) (w 0x152c0348c330dae 0xc45478e8b1ad2 0x182c00b821b0072 0x2d041314017801e))) (q (q (w 0x2fb403a882d043e 0xa3405880691232 0x3ffc148829b0db2 0x182c0cc8a0f0436) (w 0xcc049805d03de 0x2dc51d4021801e 0x130c03a8b6d08ca 0x35a40e68c331232)) (q (w 0x6c01c80030062 0xfbc1fc83f30042 0x19744dd8073002e 0x6644108a010d0a) (w 0x24c02e81ef0c16 0x1a2001c00f0066 0xc38584bb1d16 0x3dfa001c60b004e))))))) (q (q (q (q (w 0xafc5d68f2707e6 0x5e1dd80a907a6 0x12f402d82b31231 0x3a2c5318b8b001a) (w 0x27f43b787570ebe 0x153400b87710db2 0x2a7a00dc9bb141e 0x130c23280370be6)) (q (w 0x35a42a58c330c72 0x86c01c8031151e 0x2804342865d0036 0x12ec531401b801e) (w 0x3c9a010c3ed1d16 0x8e17483c707a6 0x153400b80210035 0x3c5200dc9bb141e))) (q (q (w 0x17a45d6804d077e 0x283c011854d0036 0xfcc40c401b9376 0x8c00d802187f2) (w 0x25042a6801700ba 0xcc50789bb0006 0x1b5c6c581948007 0x2a3c0348daf1ad2)) (q (w 0x1d2c10d82890072 0x24c02e860b0d3a 0x3200bc00f0066 0x1cb43978d8b034e) (w 0x5c36c82ab00d2 0x363a580930c16 0x4200bc75b1ac5 0x29b45e688b91616)))) (q (q (q (w 0x213c4298857052e 0x158c00b8819151a 0x153401180210046 0x2822008ca0f1376) (w 0x56c2c28003001a 0xe00080111282 0x250400185cb0025 0x161450d89950022)) (q (w 0x2c4d3800102b6 0x277c0038001000a 0x14c001c00100e6 0x355c0048018800b) (w 0x2e2db86b30172 0xd34096801f0039 0x3c343f0400d8002 0x1ec50a80d107de))) (q (q (w 0x2744019874101d2 0x245018a0b132e 0x2c0068791001e 0x240038001000a) (w 0x160018ac50006 0x1400180150001 0x43ce87d30003 0x2c7c000c1150d72)) (w 0x1e2c00083a68007 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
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
  intro h15 h16 h28 h44 h47 h58 h59 h62 h64 h74 h79 h120 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2713900 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,(R Z4145 u60 60),Z904,Z904⟩,(R u79 Z1582 79),Z2367⟩,⟨⟨Z172,Z3665,Z172,Z172⟩,Z1040,Z1799,Z2647⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,Z1220,(R u101 Z1937 101),(R u120 Z2889 120)⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4045,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,Z1430,(R (R Z2168 u74 74) u122 122),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,(R u1 Z38 1),(R u1 Z38 1)⟩,Z941,(R u128 Z1648 128),(R u79 Z2426 79)⟩,⟨⟨Z188,Z3722,Z188,Z188⟩,(R u21 Z1080 21),Z1825,Z2681⟩,⟨⟨Z484,Z3924,Z484,Z484⟩,(R u121 Z1274 121),(R u101 Z1997 101),(R u57 Z2928 57)⟩,⟨⟨(R Z692 u16 16),Z4071,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u21 Z1452 21),Z2221,Z3317⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R u1 Z91 1),(R u1 Z91 1)⟩,Z972,Z1729,Z2551⟩,⟨⟨(R u79 Z331 79),Z3775,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1130 21),Z1866,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z544 79),(R Z3958 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,Z1325,Z2050,(R u121 Z3029 121)⟩,⟨⟨(R u79 Z771 79),(R Z4100 u62 62),(R u79 Z771 79),(R u79 Z771 79)⟩,Z1506,Z2268,Z3341⟩⟩,⟨⟨⟨Z146,Z3637,Z146,Z146⟩,(R Z1011 u28 28),Z1761,Z2601⟩,⟨⟨Z402,Z3813,Z402,Z402⟩,Z1182,(R u101 Z1896 101),Z2798⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4013 u62 62),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1378,(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4122 u62 62),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1543,(R u101 Z2316 101),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,(R Z4151 u60 60),Z921,Z921⟩,(R u79 Z1596 79),Z2373⟩,⟨⟨Z176,Z3672,Z176,Z176⟩,(R u21 Z1050 21),Z1809,Z2663⟩,⟨⟨Z470,Z3883,Z470,Z470⟩,(R u120 Z1226 120),(R u101 Z1941 101),(R u120 Z2895 120)⟩,⟨⟨(R u79 Z647 79),Z4050,(R u79 Z647 79),(R u79 Z647 79)⟩,Z1434,(R (R (R Z2193 u44 44) u47 47) u59 59),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3559,(R u1 Z44 1),(R u1 Z44 1)⟩,Z946,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩,⟨⟨(R Z271 u5 5),Z3746,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1085 21),(R Z1839 u44 44),(R u120 Z2685 120)⟩,⟨⟨Z520,Z3930,Z520,Z520⟩,Z1288,Z2009,(R u121 Z2937 121)⟩,⟨⟨Z705,(R Z4077 u62 62),Z705,Z705⟩,(R u85 Z1475 85),Z2253,Z3322⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3602,(R u1 Z103 1),(R u1 Z103 1)⟩,Z983,Z1737,(R Z2565 u58 58)⟩,⟨⟨Z336,Z3783,Z336,Z336⟩,(R u21 Z1142 21),Z1870,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z548,Z3988,Z548,Z548⟩,(R (R Z1339 u74 74) u122 122),(R u120 Z2056 120),(R u121 Z3039 121)⟩,⟨⟨(R u79 Z776 79),Z4105,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1517,Z2272,Z3388⟩⟩,⟨⟨⟨Z151,Z3644,Z151,Z151⟩,Z1017,Z1771,(R Z2616 u59 59)⟩,⟨⟨Z406,Z3821,Z406,Z406⟩,Z1193,Z1905,Z2824⟩,⟨⟨Z597,Z4019,Z597,Z597⟩,Z1391,Z2135,(R u128 Z3188 128)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4128,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1547,Z2329,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z925,(R Z4157 u60 60),Z925,Z925⟩,Z1608,Z2379⟩,⟨⟨Z180,Z3710,Z180,Z180⟩,(R u85 Z1060 85),Z1813,(R (R Z2673 u56 56) u60 60)⟩,⟨⟨Z474,Z3902,Z474,Z474⟩,(R u57 Z1242 57),(R u37 Z1961 37),(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u79 Z656 79),Z4055,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1438,Z2201,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,(R u65 Z64 65),(R u65 Z64 65)⟩,Z957,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨⟨Z287,Z3758,Z287,Z287⟩,(R u85 Z1107 85),(R Z1844 u44 44),Z2689⟩,⟨⟨Z532,(R Z3938 u62 62),Z532,Z532⟩,(R Z1309 u28 28),Z2022,(R u121 Z2941 121)⟩,⟨⟨Z721,Z4082,Z721,Z721⟩,(R u85 Z1487 85),Z2259,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3615,(R u65 Z118 65),(R u65 Z118 65)⟩,Z990,Z1752,Z2586⟩,⟨⟨(R Z349 u69 69),Z3789,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1157 85),(R u37 Z1880 37),(R u120 Z2790 120)⟩,⟨⟨(R u79 Z555 79),Z3996,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1358,(R u57 Z2074 57),(R u128 Z3096 128)⟩,⟨⟨(R u79 Z808 79),(R Z4112 u62 62),(R u79 Z808 79),(R u79 Z808 79)⟩,Z1532,(R u37 Z2281 37),Z3412⟩⟩,⟨⟨⟨Z156,Z3652,Z156,Z156⟩,Z1024,Z1782,Z2636⟩,⟨⟨Z429,Z3830,Z429,Z429⟩,(R Z1205 u56 56),(R u37 Z1910 37),(R u120 Z2837 120)⟩,⟨⟨Z611,Z4025,Z611,Z611⟩,Z1422,(R (R Z2141 u44 44) u58 58),Z3211⟩,⟨⟨Z894,Z4134,Z894,Z894⟩,Z1554,Z2342,Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3521,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z930,Z4161,Z930,Z930⟩,(R (R Z1630 u16 16) u64 64),(R u79 Z2415 79)⟩,⟨⟨Z184,Z3716,Z184,Z184⟩,(R u85 (R Z1075 u69 69) 85),Z1819,Z2677⟩,⟨⟨Z478,(R Z3915 u60 60),Z478,Z478⟩,Z1256,(R u101 Z1987 101),(R u57 Z2924 57)⟩,⟨⟨Z671,Z4066,Z671,Z671⟩,Z1442,Z2217,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,Z1724,Z2511⟩,⟨⟨(R Z296 u69 69),Z3762,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1111 85),Z1853,Z2693⟩,⟨⟨(R u79 Z539 79),Z3946,(R u79 Z539 79),(R u79 Z539 79)⟩,(R (R Z1314 u28 28) u58 58),(R u120 Z2043 120),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u79 Z754 79),Z4091,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1496,Z2264,Z3334⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3619,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1001,Z1756,(R Z2592 u122 122)⟩,⟨⟨(R Z378 u16 16),Z3795,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1169 85),(R u101 Z1891 101),(R u120 Z2794 120)⟩,⟨⟨Z562,Z4004,Z562,Z562⟩,(R (R Z1366 u28 28) u59 59),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨⟨Z815,Z4117,Z815,Z815⟩,Z1538,(R u101 Z2304 101),Z3425⟩⟩,⟨⟨⟨Z160,Z3658,Z160,Z160⟩,Z1036,Z1791,Z2643⟩,⟨⟨(R u65 Z450 65),Z3854,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1215 120),Z1931,Z2849⟩,⟨⟨(R Z615 u74 74),Z4033,(R Z615 u74 74),(R Z615 u74 74)⟩,Z1426,Z2148,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z899,Z4140,Z899,Z899⟩,Z1562,Z2361,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R Z4146 u62 62),Z906,Z906⟩,(R u79 Z1585 79),Z2368⟩,⟨⟨Z173,Z3666,Z173,Z173⟩,Z1041,Z1800,Z2650⟩,⟨⟨Z465,Z3880,Z465,Z465⟩,(R u120 Z1221 120),(R u101 Z1938 101),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4047 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,Z1431,(R (R Z2169 u74 74) u122 122),Z3263⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3546,(R u1 Z39 1),(R u1 Z39 1)⟩,Z943,Z1653,(R u79 Z2427 79)⟩,⟨⟨Z191,Z3724,Z191,Z191⟩,(R u21 Z1081 21),Z1828,Z2682⟩,⟨⟨Z512,Z3925,Z512,Z512⟩,(R u121 Z1277 121),(R u101 Z1998 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R Z694 u16 16),Z4072,(R Z694 u16 16),(R Z694 u16 16)⟩,(R u21 Z1456 21),Z2222,Z3318⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R u1 Z92 1),(R u1 Z92 1)⟩,Z979,Z1732,Z2557⟩,⟨⟨Z333,Z3776,Z333,Z333⟩,(R u21 Z1131 21),Z1867,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z545 79),(R Z3959 u62 62),(R u79 Z545 79),(R u79 Z545 79)⟩,(R Z1336 u122 122),(R u120 Z2051 120),(R u121 Z3036 121)⟩,⟨⟨(R u79 Z772 79),Z4101,(R u79 Z772 79),(R u79 Z772 79)⟩,Z1511,Z2269,Z3351⟩⟩,⟨⟨⟨Z147,Z3639,Z147,Z147⟩,(R Z1013 u28 28),Z1763,Z2604⟩,⟨⟨Z403,Z3816,Z403,Z403⟩,Z1187,(R u101 Z1898 101),Z2804⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4014 u62 62),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1388,(R u121 Z2109 121),(R u121 Z3150 121)⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4123,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1544,(R u101 Z2317 101),Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z4152 u62 62),Z922,Z922⟩,(R u79 Z1598 79),Z2374⟩,⟨⟨Z177,Z3689,Z177,Z177⟩,(R u21 Z1052 21),Z1810,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,(R u120 Z1227 120),Z1957,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u79 Z648 79),Z4052,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1435,(R (R Z2194 u44 44) u59 59),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3563,(R u1 Z45 1),(R u1 Z45 1)⟩,Z953,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩,⟨⟨Z284,Z3747,Z284,Z284⟩,(R u85 Z1103 85),(R Z1840 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z521,Z3931,Z521,Z521⟩,Z1293,Z2011,(R u121 Z2938 121)⟩,⟨⟨(R Z718 u74 74),Z4078,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u85 Z1478 85),Z2256,Z3323⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3606,(R u1 Z104 1),(R u1 Z104 1)⟩,Z985,Z1749,(R Z2567 u58 58)⟩,⟨⟨(R u79 Z343 79),Z3784,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u21 Z1143 21),(R u37 Z1873 37),Z2753⟩,⟨⟨(R u79 Z550 79),Z3989,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z1340 u74 74) u122 122),Z2064,(R u121 Z3040 121)⟩,⟨⟨(R u79 Z804 79),Z4106,(R u79 Z804 79),(R u79 Z804 79)⟩,(R Z1525 u62 62),Z2274,Z3397⟩⟩,⟨⟨⟨Z152,Z3645,Z152,Z152⟩,Z1018,Z1773,(R Z2618 u59 59)⟩,⟨⟨(R u1 Z408 1),Z3823,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1194,(R u37 Z1906 37),Z2826⟩,⟨⟨Z600,Z4021,Z600,Z600⟩,Z1392,(R (R Z2138 u44 44) u58 58),(R u128 Z3198 128)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4130 u60 60),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1548,Z2330,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z927,(R Z4158 u62 62),Z927,Z927⟩,(R (R Z1627 u16 16) u28 28),Z2409⟩,⟨⟨Z181,Z3712,Z181,Z181⟩,(R u85 Z1065 85),Z1814,(R u120 Z2674 120)⟩,⟨⟨Z475,Z3903,Z475,Z475⟩,(R u57 Z1245 57),(R u37 Z1970 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u79 Z657 79),Z4058,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1439,Z2202,(R u128 Z3303 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3569,(R u65 Z65 65),(R u65 Z65 65)⟩,Z959,(R u101 (R u65 Z1704 65) 101),Z2483⟩,⟨⟨Z288,Z3759,Z288,Z288⟩,(R u85 Z1108 85),Z1845,(R u120 Z2690 120)⟩,⟨⟨(R Z533 u15 15),Z3942,(R Z533 u15 15),(R Z533 u15 15)⟩,(R (R Z1310 u28 28) u58 58),Z2026,(R u121 Z2942 121)⟩,⟨⟨(R Z722 u74 74),Z4084,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u85 Z1488 85),Z2260,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,Z992,Z1753,(R Z2588 u122 122)⟩,⟨⟨Z353,Z3792,Z353,Z353⟩,(R u85 Z1166 85),(R u37 (R Z1888 u5 5) 37),(R u120 Z2791 120)⟩,⟨⟨(R u79 Z556 79),Z3998,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1363 u28 28) u59 59),(R u57 Z2076 57),(R u128 Z3097 128)⟩,⟨⟨(R u79 Z809 79),Z4113,(R u79 Z809 79),(R u79 Z809 79)⟩,Z1533,(R u37 Z2284 37),Z3417⟩⟩,⟨⟨⟨Z157,Z3653,Z157,Z157⟩,Z1027,Z1785,Z2639⟩,⟨⟨(R u65 Z446 65),Z3833,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1206 u56 56),(R u37 Z1911 37),(R u120 Z2838 120)⟩,⟨⟨(R Z612 u74 74),Z4028,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1423,(R Z2142 u58 58),(R (R (R Z3232 u47 47) u59 59) u64 64)⟩,⟨⟨Z896,Z4136,Z896,Z896⟩,Z1557,Z2344,Z3452⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z932,(R (R Z4165 u60 60) u62 62),Z932,Z932⟩,(R (R (R Z1631 u16 16) u28 28) u64 64),(R u79 Z2417 79)⟩,⟨⟨Z185,Z3718,Z185,Z185⟩,Z1076,Z1821,(R u120 Z2678 120)⟩,⟨⟨Z479,(R Z3916 u62 62),Z479,Z479⟩,(R u121 Z1265 121),(R u101 Z1988 101),(R u57 Z2925 57)⟩,⟨⟨Z677,Z4067,Z677,Z677⟩,Z1445,Z2218,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3575,(R Z87 u74 74),(R Z87 u74 74)⟩,Z969,Z1726,(R u121 Z2516 121)⟩,⟨⟨(R Z297 u69 69),Z3763,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u85 Z1112 85),Z1858,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z541,Z3948,Z541,Z541⟩,Z1315,Z2044,(R u121 Z3026 121)⟩,⟨⟨(R u79 Z759 79),(R Z4097 u60 60),(R u79 Z759 79),(R u79 Z759 79)⟩,Z1500,Z2265,Z3335⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1002,Z1757,(R Z2593 u122 122)⟩,⟨⟨(R Z379 u16 16),Z3799,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u85 Z1170 85),(R u101 Z1892 101),(R u120 Z2795 120)⟩,⟨⟨Z565,Z4008,Z565,Z565⟩,Z1369,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨⟨Z816,Z4118,Z816,Z816⟩,Z1539,(R u101 Z2307 101),Z3427⟩⟩,⟨⟨⟨Z161,Z3660,Z161,Z161⟩,Z1037,Z1796,Z2644⟩,⟨⟨(R Z455 u74 74),Z3861,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1216,(R u101 Z1932 101),Z2851⟩,⟨⟨Z616,Z4034,Z616,Z616⟩,Z1427,(R Z2164 u122 122),(R (R Z3237 u47 47) u59 59)⟩,⟨⟨Z901,Z4141,Z901,Z901⟩,Z1566,Z2362,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z908,Z4147,Z908,Z908⟩,(R u79 Z1587 79),Z2370⟩,⟨⟨Z174,Z3668,Z174,Z174⟩,(R u21 Z1044 21),Z1801,Z2651⟩,⟨⟨Z466,Z3881,Z466,Z466⟩,Z1222,(R u101 Z1939 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R Z4048 u62 62),(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1432,Z2170,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,Z944,(R u37 (R u1 Z1666 1) 37),Z2429⟩,⟨⟨Z247,Z3733,Z247,Z247⟩,(R u21 Z1083 21),Z1830,Z2683⟩,⟨⟨Z515,Z3928,Z515,Z515⟩,(R u121 Z1280 121),(R u101 Z1999 101),(R u121 Z2935 121)⟩,⟨⟨(R Z697 u16 16),Z4074,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u21 Z1461 21),Z2251,Z3319⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3598,(R u1 Z99 1),(R u1 Z99 1)⟩,Z980,Z1734,(R Z2562 u58 58)⟩,⟨⟨(R u79 Z334 79),Z3780,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1133 21),Z1868,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z546,Z3982,Z546,Z546⟩,(R (R Z1337 u74 74) u122 122),(R u120 Z2053 120),(R u121 Z3037 121)⟩,⟨⟨(R u79 Z773 79),Z4103,(R u79 Z773 79),(R u79 Z773 79)⟩,Z1512,Z2270,Z3372⟩⟩,⟨⟨⟨Z149,Z3641,Z149,Z149⟩,(R Z1014 u28 28),Z1765,Z2613⟩,⟨⟨Z404,Z3817,Z404,Z404⟩,Z1188,(R u101 Z1901 101),Z2806⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4016,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1389,Z2112,Z3155⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4124,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1545,(R u101 Z2320 101),Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z923,Z4153,Z923,Z923⟩,Z1601,Z2375⟩,⟨⟨Z178,Z3707,Z178,Z178⟩,(R u21 Z1057 21),Z1811,(R (R Z2669 u56 56) u60 60)⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,Z1235,Z1958,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z650,Z4053,Z650,Z650⟩,Z1436,(R (R (R Z2195 u44 44) u47 47) u59 59),(R u128 Z3297 128)⟩⟩,⟨⟨⟨Z61,Z3564,Z61,Z61⟩,Z954,(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩,⟨⟨Z285,Z3749,Z285,Z285⟩,(R u85 Z1104 85),(R Z1842 u44 44),Z2687⟩,⟨⟨Z522,Z3933,Z522,Z522⟩,Z1296,Z2016,(R u121 Z2939 121)⟩,⟨⟨(R Z719 u74 74),Z4079,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u85 Z1481 85),Z2257,Z3325⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3613,(R u65 Z116 65),(R u65 Z116 65)⟩,Z988,Z1750,Z2577⟩,⟨⟨(R u79 Z344 79),Z3786,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u21 Z1144 21),(R u37 Z1875 37),(R (R Z2775 u56 56) u62 62)⟩,⟨⟨(R u79 Z551 79),Z3992,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1341,(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨⟨(R u79 Z805 79),Z4107,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1527,Z2275,Z3399⟩⟩,⟨⟨⟨Z153,Z3649,Z153,Z153⟩,Z1020,Z1774,(R Z2619 u59 59)⟩,⟨⟨(R u1 Z417 1),Z3824,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1196,(R u37 Z1907 37),(R Z2829 u56 56)⟩,⟨⟨Z609,Z4023,Z609,Z609⟩,Z1393,(R Z2139 u44 44),(R u128 Z3200 128)⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4131 u62 62),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1550,Z2333,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z928,(R Z4159 u62 62),Z928,Z928⟩,(R (R Z1628 u28 28) u64 64),(R u79 Z2412 79)⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,(R u85 Z1066 85),Z1817,Z2675⟩,⟨⟨Z476,Z3907,Z476,Z476⟩,(R u57 Z1248 57),(R u101 Z1985 101),(R u120 Z2908 120)⟩,⟨⟨(R u79 Z660 79),(R Z4062 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1440,Z2203,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3570,(R u65 Z67 65),(R u65 Z67 65)⟩,Z962,Z1712,Z2488⟩,⟨⟨Z291,Z3760,Z291,Z291⟩,(R u85 Z1109 85),Z1846,(R u120 Z2691 120)⟩,⟨⟨(R Z534 u15 15),Z3943,(R Z534 u15 15),(R Z534 u15 15)⟩,(R (R Z1311 u28 28) u58 58),Z2029,(R u121 Z2943 121)⟩,⟨⟨(R Z723 u74 74),Z4086,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u85 Z1490 85),Z2262,Z3331⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3617,(R u65 Z127 65),(R u65 Z127 65)⟩,Z995,Z1754,(R Z2589 u122 122)⟩,⟨⟨Z372,Z3793,Z372,Z372⟩,(R u85 Z1167 85),(R u101 Z1889 101),(R u120 Z2792 120)⟩,⟨⟨(R u79 Z557 79),Z4000,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1364 u28 28) u59 59),(R u57 Z2080 57),(R Z3102 u122 122)⟩,⟨⟨(R u79 Z810 79),Z4115,(R u79 Z810 79),(R u79 Z810 79)⟩,Z1536,(R u37 Z2285 37),Z3422⟩⟩,⟨⟨⟨Z158,Z3654,Z158,Z158⟩,Z1029,Z1787,Z2641⟩,⟨⟨(R u65 Z447 65),Z3835,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1213,(R u37 Z1912 37),(R u120 Z2839 120)⟩,⟨⟨(R Z613 u74 74),(R Z4031 u60 60),(R Z613 u74 74),(R Z613 u74 74)⟩,Z1424,(R (R Z2143 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z897,(R Z4138 u60 60),Z897,Z897⟩,Z1558,(R Z2354 u62 62),Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3524,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z933,(R Z4166 u60 60),Z933,Z933⟩,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2420⟩,⟨⟨Z186,Z3719,Z186,Z186⟩,(R u21 Z1077 21),Z1822,(R u120 Z2679 120)⟩,⟨⟨Z480,Z3922,Z480,Z480⟩,(R u121 Z1268 121),(R u101 Z1995 101),(R u57 Z2926 57)⟩,⟨⟨Z688,Z4068,Z688,Z688⟩,Z1446,Z2219,(R u128 (R u120 Z3308 120) 128)⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,Z970,Z1727,Z2537⟩,⟨⟨(R Z298 u69 69),Z3764,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,Z1859,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z542,Z3954,Z542,Z542⟩,Z1316,(R u120 Z2047 120),(R u121 Z3027 121)⟩,⟨⟨(R u79 Z761 79),(R Z4098 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,Z1501,Z2266,Z3337⟩⟩,⟨⟨⟨Z139,Z3632,Z139,Z139⟩,Z1008,Z1758,Z2594⟩,⟨⟨Z400,Z3800,Z400,Z400⟩,(R u85 Z1171 85),(R u101 Z1894 101),Z2796⟩,⟨⟨Z567,(R Z4011 u60 60),Z567,Z567⟩,Z1372,(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨⟨Z829,Z4119,Z829,Z829⟩,Z1540,(R u101 Z2310 101),Z3428⟩⟩,⟨⟨⟨Z163,Z3661,Z163,Z163⟩,Z1038,Z1797,Z2645⟩,⟨⟨Z460,Z3866,Z460,Z460⟩,(R u120 Z1218 120),(R u101 Z1933 101),Z2858⟩,⟨⟨(R Z617 u74 74),Z4035,(R Z617 u74 74),(R Z617 u74 74)⟩,Z1428,(R (R Z2166 u74 74) u122 122),(R u128 Z3239 128)⟩,⟨⟨Z902,Z4142,Z902,Z902⟩,Z1571,Z2365,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z920,Z4148,Z920,Z920⟩,(R u79 Z1591 79),Z2372⟩,⟨⟨Z175,Z3670,Z175,Z175⟩,(R u21 Z1046 21),Z1808,Z2657⟩,⟨⟨Z469,Z3882,Z469,Z469⟩,(R u120 Z1224 120),(R u101 Z1940 101),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨(R u79 Z645 79),Z4049,(R u79 Z645 79),(R u79 Z645 79)⟩,Z1433,(R (R (R Z2191 u44 44) u47 47) u59 59),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3551,(R u1 Z43 1),(R u1 Z43 1)⟩,Z945,(R u37 (R u1 Z1672 1) 37),Z2435⟩,⟨⟨(R Z270 u5 5),Z3742,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1084 21),Z1831,(R u120 Z2684 120)⟩,⟨⟨Z516,Z3929,Z516,Z516⟩,Z1282,(R u101 Z2000 101),(R u121 Z2936 121)⟩,⟨⟨Z701,(R Z4076 u60 60),Z701,Z701⟩,Z1470,Z2252,Z3321⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3601,(R u1 Z102 1),(R u1 Z102 1)⟩,Z982,Z1735,(R Z2563 u58 58)⟩,⟨⟨(R u79 Z335 79),Z3782,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u21 Z1140 21),Z1869,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z547,Z3986,Z547,Z547⟩,(R (R Z1338 u74 74) u122 122),(R u120 Z2054 120),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z775 79),Z4104,(R u79 Z775 79),(R u79 Z775 79)⟩,Z1514,Z2271,Z3380⟩⟩,⟨⟨⟨Z150,Z3642,Z150,Z150⟩,(R Z1015 u28 28),Z1770,(R Z2615 u59 59)⟩,⟨⟨Z405,Z3820,Z405,Z405⟩,Z1190,(R u101 (R Z1904 u69 69) 101),Z2823⟩,⟨⟨Z596,Z4017,Z596,Z596⟩,Z1390,Z2117,(R u128 Z3187 128)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4126,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1546,Z2325,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z4156 u60 60),Z924,Z924⟩,Z1606,Z2377⟩,⟨⟨Z179,Z3708,Z179,Z179⟩,(R u21 (R Z1059 u5 5) 21),Z1812,(R (R Z2672 u56 56) u60 60)⟩,⟨⟨Z473,Z3896,Z473,Z473⟩,(R u57 Z1239 57),(R u37 Z1959 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z651,Z4054,Z651,Z651⟩,Z1437,Z2198,(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,Z956,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨⟨Z286,Z3756,Z286,Z286⟩,(R u85 Z1105 85),(R Z1843 u44 44),Z2688⟩,⟨⟨Z528,(R Z3937 u60 60),Z528,Z528⟩,Z1305,Z2020,(R u121 Z2940 121)⟩,⟨⟨(R Z720 u74 74),Z4081,(R Z720 u74 74),(R Z720 u74 74)⟩,(R u85 Z1482 85),Z2258,Z3326⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3614,(R u65 Z117 65),(R u65 Z117 65)⟩,Z989,Z1751,Z2583⟩,⟨⟨(R u79 Z346 79),Z3787,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1156 85),(R u37 Z1879 37),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z554,Z3995,Z554,Z554⟩,Z1355,(R u57 Z2070 57),(R u128 Z3095 128)⟩,⟨⟨(R u79 Z807 79),(R Z4111 u60 60),(R u79 Z807 79),(R u79 Z807 79)⟩,Z1529,Z2276,Z3403⟩⟩,⟨⟨⟨Z155,Z3651,Z155,Z155⟩,Z1023,Z1775,Z2630⟩,⟨⟨(R u1 Z421 1),Z3825,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1199,(R u37 Z1908 37),(R Z2830 u56 56)⟩,⟨⟨Z610,Z4024,Z610,Z610⟩,Z1421,(R (R Z2140 u44 44) u58 58),(R Z3209 u122 122)⟩,⟨⟨Z883,Z4133,Z883,Z883⟩,Z1553,Z2340,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z929,Z4160,Z929,Z929⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2413⟩,⟨⟨Z183,Z3715,Z183,Z183⟩,(R u85 Z1068 85),Z1818,Z2676⟩,⟨⟨Z477,Z3913,Z477,Z477⟩,(R u57 Z1251 57),(R u101 Z1986 101),(R u57 Z2923 57)⟩,⟨⟨(R Z669 u69 69),(R Z4063 u62 62),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1441,Z2205,(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,Z967,Z1723,(R u57 Z2490 57)⟩,⟨⟨Z293,Z3761,Z293,Z293⟩,(R u85 Z1110 85),Z1848,(R u120 Z2692 120)⟩,⟨⟨(R Z538 u15 15),Z3945,(R Z538 u15 15),(R Z538 u15 15)⟩,(R (R Z1312 u28 28) u58 58),(R Z2034 u56 56),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z752 79),Z4087,(R u79 Z752 79),(R u79 Z752 79)⟩,(R u85 Z1493 85),Z2263,Z3333⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3618,(R u65 Z128 65),(R u65 Z128 65)⟩,Z996,Z1755,(R Z2591 u122 122)⟩,⟨⟨(R Z374 u16 16),Z3794,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u85 Z1168 85),(R u101 Z1890 101),(R u120 Z2793 120)⟩,⟨⟨Z558,Z4001,Z558,Z558⟩,(R (R Z1365 u28 28) u59 59),(R u57 Z2083 57),Z3105⟩,⟨⟨Z814,Z4116,Z814,Z814⟩,Z1537,(R Z2299 u47 47),Z3424⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,Z1031,Z1788,Z2642⟩,⟨⟨(R u65 Z449 65),Z3841,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1214,(R u37 Z1913 37),(R u120 Z2842 120)⟩,⟨⟨(R Z614 u74 74),(R Z4032 u62 62),(R Z614 u74 74),(R Z614 u74 74)⟩,Z1425,Z2145,(R (R (R Z3234 u47 47) u59 59) u64 64)⟩,⟨⟨Z898,(R Z4139 u62 62),Z898,Z898⟩,Z1560,Z2359,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3525,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z936,(R Z4167 u62 62),Z936,Z936⟩,Z1646,(R u79 Z2421 79)⟩,⟨⟨Z187,Z3721,Z187,Z187⟩,(R u21 Z1078 21),Z1824,(R u120 Z2680 120)⟩,⟨⟨Z481,Z3923,Z481,Z481⟩,(R u121 Z1271 121),(R u101 Z1996 101),(R u57 Z2927 57)⟩,⟨⟨Z690,Z4069,Z690,Z690⟩,(R u21 Z1449 21),Z2220,(R u128 Z3313 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3578,(R u1 Z90 1),(R u1 Z90 1)⟩,Z971,Z1728,Z2541⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3774,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1129,Z1865,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z543 79),Z3956,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1319,(R u120 Z2049 120),(R u121 Z3028 121)⟩,⟨⟨(R u79 Z770 79),(R Z4099 u62 62),(R u79 Z770 79),(R u79 Z770 79)⟩,Z1503,Z2267,Z3339⟩⟩,⟨⟨⟨Z141,Z3635,Z141,Z141⟩,(R Z1010 u28 28),Z1760,Z2600⟩,⟨⟨Z401,Z3810,Z401,Z401⟩,Z1180,(R u101 Z1895 101),Z2797⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z4012 u60 60),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1375,(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4121 u60 60),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1542,(R u101 Z2311 101),Z3430⟩⟩,⟨⟨⟨Z164,Z3663,Z164,Z164⟩,Z1039,Z1798,Z2646⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,Z1219,(R u101 Z1936 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z618,Z4040,Z618,Z618⟩,Z1429,(R (R Z2167 u74 74) u122 122),(R u128 Z3245 128)⟩,⟨⟨Z903,Z4143,Z903,Z903⟩,(R Z1579 u15 15),Z2366,Z3496⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
