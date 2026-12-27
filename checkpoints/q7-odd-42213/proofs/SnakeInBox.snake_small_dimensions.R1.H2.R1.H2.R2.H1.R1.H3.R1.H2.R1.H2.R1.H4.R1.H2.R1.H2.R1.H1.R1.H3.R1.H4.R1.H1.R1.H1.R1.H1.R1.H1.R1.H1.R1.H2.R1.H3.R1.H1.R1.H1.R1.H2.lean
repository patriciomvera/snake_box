import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2751536 : Store4 := (node (node (node (node (node (lf 57349) (lf 3288719399) (lf 14631420108) (lf 1892535)) (node (lf 13892722831) (lf 846777897163456660) (lf 1744981) (lf 3293463)) (node (lf 33537319477275) (lf 139100906021021) (lf 53332690034775) (lf 3342687)) (node (lf 30239321546759) (lf 11953868503918762827780) (lf 468430992672604198) (lf 109963242962996))) (node (node (lf 10000343173) (lf 8781505959783715618958) (lf 5436465223) (lf 8389607484)) (node (lf 7674638256168252833928) (lf 106115288719529) (lf 52232641470487) (lf 3326247)) (node (lf 855771900466610318) (lf 35738356211759) (lf 15101321423) (lf 3252619)) (node (lf 1035927981531652230) (lf 47834058006599) (lf 68726792429613) (lf 109964048269376))) (node (node (lf 13355786375) (lf 11879702673) (lf 13893165199) (lf 69827176415294)) (node (lf 46732801122309) (lf 8254906427) (lf 1008925627905638600) (lf 3309885)) (node (lf 15100813469) (lf 140200551866551) (lf 1013431976714764496) (lf 1638472)) (node (lf 828755251310133384) (lf 118211393151111) (lf 1648386740299874350) (lf 139651399532616))) (node (node (lf 110510650499205) (lf 11289668611578937106450) (lf 14027448465) (lf 3211529)) (node (lf 12282159251) (lf 68723839311925) (lf 139103053766869) (lf 3293511)) (node (lf 10773348927599370608644) (lf 106115557171361) (lf 468429893160960036) (lf 125354795368476)) (node (lf 4094009381) (lf 114912455614601) (lf 15839396016) (lf 139653010145376)))) (node (node (node (lf 1106053) (lf 3154436111) (lf 7315497029) (lf 16711884985)) (node (lf 13892968591) (lf 30239992635415) (lf 46734747664404) (lf 3178785)) (node (lf 270233571774644236) (lf 106115557073053) (lf 69825498701903) (lf 3309923)) (node (lf 56628540137479) (lf 125907840344261) (lf 66527500755045) (lf 136351522422836))) (node (node (lf 11074183301) (lf 35737416622097) (lf 7449731143) (lf 16980476124)) (node (lf 5570207763) (lf 136902151184565) (lf 51682885648406) (lf 3260715)) (node (lf 999903581619536014) (lf 69823216672815) (lf 14967038159) (lf 3342715)) (node (lf 26940786663433) (lf 56629748359175) (lf 15906676941) (lf 125357211287616))) (node (node (lf 22541129293831) (lf 12953460909) (lf 53331750412361) (lf 3162371)) (node (lf 117108525670547) (lf 12685107355) (lf 1117015867454554312) (lf 3309887)) (node (lf 123708011454621) (lf 17114325167) (lf 1013431976446263456) (lf 1867876)) (node (lf 483373) (lf 1035945575865442438) (lf 17114718415) (lf 126458065109076))) (node (node (lf 900812293645844612) (lf 33538661720085) (lf 15101206733) (lf 3244301)) (node (lf 14429905047) (lf 33538661785629) (lf 139103322218709) (lf 3244363)) (node (lf 125906229469349) (lf 869299194305052832) (lf 15369535652) (lf 139648446742556)) (node (lf 7315365933) (lf 7969930299079227113608) (lf 811091) (lf 136354877866086)))) (node (node (node (lf 1089541) (lf 4058562945784431820814) (lf 15906513101) (lf 8389615675)) (node (lf 2951623176328392572936) (lf 30239925518358) (lf 119311307415701) (lf 3195173)) (node (lf 8117288054694580748428) (lf 139100905971885) (lf 12913288357932669026382) (lf 3244397)) (node (lf 100617059377319) (lf 125908377247941) (lf 66527500754985) (lf 116560447045686))) (node (node (lf 1543577607) (lf 35737416572945) (lf 7449731087) (lf 139104060407996)) (node (lf 84672462880915) (lf 1116998273120780468) (lf 123709622509781) (lf 3244337)) (node (lf 53330676293661) (lf 12953575611) (lf 53332622835744) (lf 126453501706256)) (node (lf 468400752277372964) (lf 12027736546106405347334) (lf 139104127590605) (lf 139650862661696))) (node (node (lf 40134926016521) (lf 11879653521) (lf 53331750363153) (lf 3227907)) (node (lf 117110136348821) (lf 35738222026805) (lf 6376087579) (lf 3195205)) (node (lf 55528357437477) (lf 35738356260897) (lf 1876069) (lf 2080894)) (node (lf 1532077) (lf 57729796874311) (lf 16040960209) (lf 123159664394326))) (node (node (lf 95118293082253) (lf 32988905898004) (lf 14027399313) (lf 3227925)) (node (lf 10537361555) (lf 95507501207548606221221916) (lf 139103322218653) (lf 3211601)) (node (lf 125906229436549) (lf 46734412161093) (lf 61029942616135) (lf 109962437656616)) (node (lf 15906250925) (lf 972891882211803272) (lf 2089209) (lf 139654620758136)))) (node (node (node (lf 2483200005) (lf 12819226791) (lf 15906611405) (lf 13946306041455445753914)) (node (lf 6493974569610265067656) (lf 855785096552431766) (lf 118761551593620) (lf 3326245)) (node (lf 10805797015) (lf 9298023808194401632412) (lf 15101321435) (lf 3244399)) (node (lf 127004935774343) (lf 1026932878649892996) (lf 66527500509225) (lf 126456051843126))) (node (node (lf 4764917767) (lf 97318524493969) (lf 16040730831) (lf 69827243532351)) (node (lf 46732801122323) (lf 4228358203) (lf 123709622493385) (lf 3178813)) (node (lf 1297089473536073756) (lf 12953575599) (lf 123710025212121) (lf 1376296)) (node (lf 101716168319113) (lf 127008023060679) (lf 69826438291535) (lf 125357748158536))) (node (node (lf 92918464454791) (lf 3959857203) (lf 123709085573321) (lf 3318163)) (node (lf 47832446984211) (lf 68723570860085) (lf 122060556427418) (lf 3162439)) (node (lf 55528894341157) (lf 35738289143840) (lf 57731139018789) (lf 105563585773596)) (node (lf 3288703013) (lf 360328107062231048) (lf 15973843120) (lf 138552827412566))) (node (node (lf 918828892453707908) (lf 103366442524836) (lf 5704933395) (lf 3162391)) (node (lf 14698373275) (lf 106115557187741) (lf 139103053652125) (lf 3244383)) (node (lf 1368103) (lf 46734143692805) (lf 56631493189671) (lf 136350717116456)) (node (lf 12684992653) (lf 181425459019852) (lf 2089191) (lf 12684992653))))) (node (node (node (node (lf 155653) (lf 4228259887) (lf 1679437) (lf 1761463)) (node (lf 113811198713999) (lf 1499191) (lf 46734814781461) (lf 3326231)) (node (lf 33537051025429) (lf 106115557138605) (lf 69825498701915) (lf 3162467)) (node (lf 56628540153895) (lf 11953940561512800755716) (lf 495453140528185382) (lf 123157382692916))) (node (node (lf 13221568645) (lf 1450033) (lf 6376005711) (lf 68727664902204)) (node (lf 1204243) (lf 136902151184567) (lf 47834326425623) (lf 3162411)) (node (lf 999887088542466190) (lf 69823350956087) (lf 17114603743) (lf 3187075)) (node (lf 1384489) (lf 56630151028807) (lf 1639370194458083372) (lf 116561118134336))) (node (node (lf 13356032135) (lf 106114751766697) (lf 16040845519) (lf 69826371108926)) (node (lf 10182836931262867980292) (lf 8254873627) (lf 1117015867454570708) (lf 3326269)) (node (lf 12953329809) (lf 17114325179) (lf 8302034753247350751392) (lf 1736788)) (node (lf 828759099802173576) (lf 127008023044231) (lf 17114718439) (lf 117661971955796))) (node (node (lf 110512261111941) (lf 1482805) (lf 123709085556937) (lf 3227913)) (node (lf 14429642899) (lf 35738221912093) (lf 121510733455517) (lf 3342663)) (node (lf 99517413531813) (lf 7121298999747529801888) (lf 486445941139210276) (lf 126454307012636)) (node (lf 3020201997) (lf 119311039013061) (lf 1007715) (lf 126459138850916)))) (node (node (node (lf 1204357) (lf 7449468967) (lf 5167947789) (lf 16711876792)) (node (lf 927837190414786694) (lf 34638307581975) (lf 5704810516) (lf 3244321)) (node (lf 103914386186381) (lf 139101174472877) (lf 69825364451415) (lf 3342691)) (node (lf 10846928735012546469894) (lf 125908377215173) (lf 57731273498697) (lf 139650057355316))) (node (node (lf 13221666949) (lf 35737416605737) (lf 5302181903) (lf 16980476092)) (node (lf 3422740499) (lf 136901614280873) (lf 47834259308566) (lf 3309867)) (node (lf 1318945) (lf 11732417495893935570990) (lf 17114587343) (lf 1179664)) (node (lf 26940786647049) (lf 56630687948871) (lf 15906676909) (lf 126456722931776))) (node (node (lf 40134925950983) (lf 11879686289) (lf 53331750412305) (lf 3187075)) (node (lf 117110136283283) (lf 12819325083) (lf 1794139) (lf 3326271)) (node (lf 123708011454609) (lf 9371810785588751548590) (lf 1013430876934635680) (lf 1884262)) (node (lf 483375) (lf 1646665) (lf 17114718383) (lf 136353669906516))) (node (node (lf 24740957921293) (lf 32988906012708) (lf 14027432081) (lf 3211535)) (node (lf 1270046982634954770) (lf 68723570810925) (lf 123709890928797) (lf 3293515)) (node (lf 125905424130181) (lf 869299194036617376) (lf 129757741613220) (lf 98967321215016)) (node (lf 3984766962290204639244) (lf 936859236700815496) (lf 811059) (lf 138553901154406)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 14832738501) (lf 8523833435)) (node (lf 2951695233922430500872) (lf 34088551759894) (lf 121510330671253) (lf 3227941)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 12913288357382577635406) (lf 3309933)) (node (lf 96218610196615) (lf 117111747289221) (lf 57731273269289) (lf 117659958689846))) (node (node (lf 2617319431) (lf 11215841098488869093392) (lf 4058707078566841466894) (lf 2089087)) (node (lf 1220629) (lf 1116994424628740264) (lf 119311441764553) (lf 3277107)) (node (lf 53330676293649) (lf 140200686117051) (lf 6510329888) (lf 138548129792016)) (node (lf 468396903785332744) (lf 118211393167559) (lf 139104127590573) (lf 116561655005256))) (node (node (lf 9740061023700435124228) (lf 12953460881) (lf 12396644407632502292552) (lf 3252619)) (node (lf 117110136283269) (lf 35738222026781) (lf 8255135771) (lf 3227973)) (node (lf 29139809902597) (lf 35738356162593) (lf 59930162520133) (lf 92369446043676)) (node (lf 1532079) (lf 57729796874309) (lf 16040960177) (lf 125358687682646))) (node (node (lf 112710479126669) (lf 103916265447589) (lf 15101206673) (lf 3277077)) (node (lf 12550643867) (lf 95509714830349899919622172) (lf 139103053717709) (lf 3293521)) (node (lf 810742502202318980) (lf 55530505183301) (lf 57731273252903) (lf 123156577386536)) (node (lf 12684992677) (lf 647245) (lf 2040039) (lf 139654889193596)))) (node (node (node (lf 4630683653) (lf 12819226767) (lf 15906480269) (lf 2072701)) (node (lf 7674566190327676371080) (lf 106115288719541) (lf 120960574849172) (lf 3211559)) (node (lf 10805797007) (lf 1564735) (lf 123710025162959) (lf 3285391)) (node (lf 127005875364007) (lf 1026937276696404100) (lf 13282196222757367775272) (lf 136351656640566))) (node (node (lf 4765048839) (lf 11879702697) (lf 14027448463) (lf 69826438225983)) (node (lf 29139004465157) (lf 4094124083) (lf 136904298930389) (lf 3195197)) (node (lf 1297089473536073744) (lf 140200686117039) (lf 123710025212065) (lf 1474612)) (node (lf 101716705222793) (lf 118210990497927) (lf 69826438291503) (lf 126457259802696))) (node (node (lf 110510650499207) (lf 3557187603) (lf 14027448521) (lf 3326211)) (node (lf 47832446984199) (lf 68723570860061) (lf 123709890978005) (lf 3211591)) (node (lf 55528894275589) (lf 35738289045536) (lf 59930162274341) (lf 109961632350236)) (node (lf 4094042157) (lf 468414498119122952) (lf 130857723101360) (lf 125359358771296))) (node (node (lf 1216014783430647814) (lf 103366442524820) (lf 6107619411) (lf 3211543)) (node (lf 981886983818403986) (lf 139101174472891) (lf 8265136760400524181660) (lf 3277151)) (node (lf 30239724216359) (lf 55530236715013) (lf 61029808136231) (lf 139649252048936)) (node (lf 15906349229) (lf 1695949) (lf 2089175) (lf 15906349229))))) (node (node (node (node (lf 155655) (lf 7449485359) (lf 5436448837) (lf 1144050660230742198)) (node (lf 11745222791) (lf 34638307680295) (lf 5704925252) (lf 3244315)) (node (lf 33537319477269) (lf 106115557138589) (lf 53332690001999) (lf 3195235)) (node (lf 56627600613383) (lf 11953940565911115702276) (lf 495452590436827174) (lf 125356405981236))) (node (node (lf 11074117765) (lf 35737416622121) (lf 7449747535) (lf 8389492796)) (node (lf 1543675923) (lf 136901614297257) (lf 52232641372183) (lf 3195179)) (node (lf 999903581619568790) (lf 69823350956079) (lf 14967070935) (lf 3219847)) (node (lf 26940786663461) (lf 56630687899719) (lf 1639378441399271468) (lf 117660629778496))) (node (node (lf 7305658333200028598407) (lf 11879686313) (lf 8781650092566125265038) (lf 572024230268092478)) (node (lf 10182981046450943836164) (lf 4501284810151336230938) (lf 1117012018962530504) (lf 3211583)) (node (lf 15100813457) (lf 12819292335) (lf 1013431976714764448) (lf 1753174)) (node (lf 828759099802157192) (lf 963883583378350214) (lf 16040911055) (lf 123159530176596))) (node (node (lf 110512261177481) (lf 33538661834773) (lf 14027432137) (lf 3293449)) (node (lf 12282159239) (lf 68723839311917) (lf 139103053766813) (lf 3162443)) (node (lf 125905692598437) (lf 869299194305118384) (lf 15839568068) (lf 136349911810076)) (node (lf 7315234853) (lf 119311039013001) (lf 1007699) (lf 136354743648356)))) (node (node (node (lf 1204359) (lf 4228243471) (lf 14027432133) (lf 8523849851)) (node (lf 26940249612297) (lf 34088551858214) (lf 121510599237829) (lf 3293473)) (node (lf 103914654638229) (lf 139101174472861) (lf 69825364418639) (lf 3342697)) (node (lf 10847144907794660253702) (lf 117111478853765) (lf 57731273498665) (lf 105565330604086))) (node (node (lf 13221798021) (lf 26941055115281) (lf 7449862223) (lf 16980345020)) (node (lf 10134659219) (lf 136902151184553) (lf 51682885550102) (lf 3326251)) (node (lf 35736342732817) (lf 11732696719620923932718) (lf 1843297) (lf 85771570872336)) (node (lf 57727112224777) (lf 56630687883271) (lf 16980484301) (lf 136352327729216))) (node (node (lf 22541129293829) (lf 106114751733905) (lf 53331750395977) (lf 3195139)) (node (lf 99516339626117) (lf 104466222637210) (lf 6376087635) (lf 3350935)) (node (lf 1351717) (lf 1581121) (lf 6913040483) (lf 2031736)) (node (lf 163831125229612) (lf 44535120453701) (lf 16040714415) (lf 138552693194836))) (node (node (lf 9887797121271134789636) (lf 32988906012692) (lf 15101206729) (lf 3244303)) (node (lf 1270064574820999186) (lf 68723570810909) (lf 139103322218701) (lf 3342667)) (node (lf 99517413499013) (lf 869298094524989600) (lf 129757741613220) (lf 100066832859176)) (node (lf 11879686309) (lf 972888033719779464) (lf 679987) (lf 139653412798566)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 15906480325) (lf 8523833403)) (node (lf 2951695242168969052172) (lf 12416639143) (lf 120960776315076) (lf 3260709)) (node (lf 8117414155484147122316) (lf 139100905906333) (lf 123710025195735) (lf 3342701)) (node (lf 127005338443943) (lf 125908377182341) (lf 66527500738633) (lf 123157516910646))) (node (node (lf 4764803079) (lf 11215908654132681342992) (lf 14027448519) (lf 69827243663455)) (node (lf 29139004465171) (lf 1116998273120780456) (lf 123709622509769) (lf 3309875)) (node (lf 1297071879269613584) (lf 106115691372719) (lf 53332622835744) (lf 139647641436176)) (node (lf 468400752277372936) (lf 127007486189767) (lf 1135037413527748780) (lf 117661166649416))) (node (node (lf 9740205138888510980100) (lf 7084346957107568115856) (lf 12396576851988690042896) (lf 3260675)) (node (lf 810733704834072708) (lf 68723839311931) (lf 549490837693284378) (lf 3293509)) (node (lf 55528894308389) (lf 35738221944865) (lf 55531981545509) (lf 98966515908636)) (node (lf 12483674284) (lf 44535120437257) (lf 15906513073) (lf 126458199326806))) (node (node (lf 112711552966797) (lf 103916265447573) (lf 5839167571) (lf 3293461)) (node (lf 14698127515) (lf 95509714816837451367415836) (lf 121510330736797) (lf 3342673)) (node (lf 1026915284316102788) (lf 42336097181701) (lf 61029808365639) (lf 125355600674856)) (node (lf 11611185293) (lf 745549) (lf 2040023) (lf 11611185293)))) (node (node (node (lf 4630814725) (lf 16040583343) (lf 8707854109071898083468) (lf 8389607532)) (node (lf 7674638256168252850316) (lf 101717107974313) (lf 990910679573102740) (lf 3227943)) (node (lf 12819112091) (lf 35738356244535) (lf 15101321431) (lf 3309935)) (node (lf 819750800968704134) (lf 1026937276964839556) (lf 1941613) (lf 138550679928886))) (node (node (lf 10134560903) (lf 106114751783057) (lf 14966972615) (lf 69827176546398)) (node (lf 46731190509573) (lf 8254890043) (lf 136903762026697) (lf 3244349)) (node (lf 10805813393) (lf 17114341567) (lf 123709890961617) (lf 1490998)) (node (lf 828759099802173604) (lf 127007083520135) (lf 1648386740300070990) (lf 136352864600136))) (node (node (lf 110512261111943) (lf 3959873587) (lf 114912858284177) (lf 3350935)) (node (lf 1252030384766599174) (lf 35738221977645) (lf 139103322218715) (lf 3227975)) (node (lf 10773132750418941878276) (lf 35738154827808) (lf 486445941139456068) (lf 117658213859356)) (node (lf 3288702989) (lf 468418346611163144) (lf 130857723101360) (lf 126458870415456))) (node (node (lf 9731956871) (lf 101167217803412) (lf 5839151123) (lf 3227927)) (node (lf 1286173) (lf 103916399665309) (lf 9298167940976811278492) (lf 3293535)) (node (lf 25841275035655) (lf 55531042086981) (lf 495453140528414790) (lf 100067638165556)) (node (lf 15906218125) (lf 1794253) (lf 2089143) (lf 15906218125))))) (node (node (node (node (lf 141838207991812) (lf 4228243495) (lf 7315529805) (lf 2039929)) (node (lf 13892706439) (lf 34638307680279) (lf 5704925204) (lf 3277083)) (node (lf 33537050976269) (lf 139101174472885) (lf 69825498701911) (lf 3228003)) (node (lf 56628540203047) (lf 117111747322053) (lf 130857387475110) (lf 126455917625396))) (node (node (lf 13221601413) (lf 26941189333009) (lf 6375989319) (lf 139104127525053)) (node (lf 3422724115) (lf 106115288703145) (lf 51682885648454) (lf 3244331)) (node (lf 999903581619568782) (lf 69823216705591) (lf 17114587355) (lf 3309947)) (node (lf 22542605918217) (lf 47833655336967) (lf 16980484325) (lf 123158187999296))) (node (node (lf 1122313) (lf 106114751766673) (lf 1712209) (lf 140203706269886)) (node (lf 99516339626131) (lf 12819341499) (lf 1117015867454570696) (lf 3277119)) (node (lf 15101075617) (lf 17114325175) (lf 1013431976714698912) (lf 1835104)) (node (lf 385069) (lf 1035941177416278150) (lf 16040911023) (lf 125358553464916))) (node (node (lf 756683911430455428) (lf 29140480991253) (lf 114912724066449) (lf 3178765)) (node (lf 14429642887) (lf 68723839311901) (lf 123709890928845) (lf 3195211)) (node (lf 99517145063557) (lf 869299194305118368) (lf 15839568036) (lf 138548935098396)) (node (lf 4094009357) (lf 972891882211819716) (lf 1007667) (lf 139653278580836)))) (node (node (node (lf 9798992004) (lf 7449600047) (lf 14832771277) (lf 8389615707)) (node (lf 1771031555610981269512) (lf 34088551858198) (lf 121510599237781) (lf 3178789)) (node (lf 6936696433977169445004) (lf 103915996946589) (lf 12913153249393756520526) (lf 3178861)) (node (lf 10847144912193109417990) (lf 125907571875973) (lf 66527500755017) (lf 109963377180726))) (node (node (lf 1105927) (lf 35737416605713) (lf 6375989263) (lf 139104060407996)) (node (lf 10403094675) (lf 864792845495992488) (lf 999917878962077846) (lf 3178801)) (node (lf 53328528777233) (lf 106115691405495) (lf 6510329936) (lf 125353990062096)) (node (lf 216195324652584968) (lf 12027664488512367419398) (lf 16980484269) (lf 138551351017536))) (node (node (lf 40134925950981) (lf 12953460905) (lf 53331750395921) (lf 3219847)) (node (lf 117108525670533) (lf 1548349) (lf 8255168603) (lf 3178821)) (node (lf 29140078370853) (lf 35738356260913) (lf 194620404039779) (lf 2064508)) (node (lf 1433773) (lf 40136939708425) (lf 1144045712428351662) (lf 139652204838996))) (node (node (lf 86321394720901) (lf 29140413874196) (lf 123709085524113) (lf 3178773)) (node (lf 1270064576834265106) (lf 68723570745373) (lf 123709890863261) (lf 3178833)) (node (lf 125906229502117) (lf 1613893) (lf 1892455) (lf 105564391079976)) (node (lf 12685025453) (lf 972891882211819656) (lf 67076786634802) (lf 138555109113976)))) (node (node (node (lf 4630585349) (lf 16040468655) (lf 13758931085) (lf 8255135803)) (node (lf 2951695242168969052168) (lf 12416639127) (lf 120960776315028) (lf 3309861)) (node (lf 8117414157133615890572) (lf 7084401006900703232156) (lf 140202833862875) (lf 3211631)) (node (lf 100616656707719) (lf 954875284611965060) (lf 66527500738601) (lf 125356540198966))) (node (node (lf 2617434119) (lf 106114751783081) (lf 14966989007) (lf 69827243663423)) (node (lf 46731190509587) (lf 1531963) (lf 136903762043081) (lf 3326259)) (node (lf 1297089471455658000) (lf 12953575607) (lf 6510215200) (lf 1277980)) (node (lf 468400752277356552) (lf 113812943986823) (lf 1957999) (lf 123158724870216))) (node (node (lf 9740205152082650513412) (lf 3691421747) (lf 12396644407632502292496) (lf 3293443)) (node (lf 1237015) (lf 33539064504349) (lf 14967087323) (lf 3342661)) (node (lf 55528088969221) (lf 35738289143856) (lf 59930430971973) (lf 100066027552796)) (node (lf 1417261) (lf 468418346611163204) (lf 15973843152) (lf 136353804124246))) (node (node (lf 918828891648401540) (lf 101716973625493) (lf 6107603027) (lf 3326229)) (node (lf 14698111123) (lf 106115557187765) (lf 139103053717661) (lf 3211615)) (node (lf 1026919682631049348) (lf 55531042054213) (lf 61029808365607) (lf 126455112319016)) (node (lf 15906218149) (lf 745551) (lf 2039991) (lf 15906218149)))) (node (node (node (lf 9463472261) (lf 16040452239) (lf 1695823) (lf 68727664902204)) (node (lf 7674638256168252850312) (lf 136901614297269) (lf 1761367) (lf 3309863)) (node (lf 14966595739) (lf 69823350956091) (lf 140202833862863) (lf 3342703)) (node (lf 1035927981128999046) (lf 1630279) (lf 68726792429645) (lf 139650191573046))) (node (node (lf 11208302727) (lf 12953460911) (lf 16040714439) (lf 69827176546366)) (node (lf 46732801187861) (lf 4228341787) (lf 136904298930377) (lf 3277117)) (node (lf 12953329821) (lf 12819325111) (lf 123709890961569) (lf 1572928)) (node (lf 792726454291169416) (lf 127008023109831) (lf 1648378493358686254) (lf 138551887888456))) (node (node (lf 92918464454789) (lf 3691405331) (lf 15101206735) (lf 3178761)) (node (lf 1252047976952643590) (lf 35738221977629) (lf 123709890977949) (lf 3260743)) (node (lf 10773348923201055662084) (lf 106115691389105) (lf 486445941139456036) (lf 123155772080156)) (node (lf 7315267629) (lf 468418346611146760) (lf 15973613744) (lf 136354475212896))) (node (node (lf 11745239183) (lf 103366241058964) (lf 6107586579) (lf 3277079)) (node (lf 18143888236565) (lf 139100906021045) (lf 1826911) (lf 3318163)) (node (lf 56628003282983) (lf 55531042021381) (lf 495453140528414758) (lf 105565196386356)) (node (lf 1433647) (lf 1794255) (lf 1892567) (lf 1433647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x129a3fac3a5094d 0xa023fbc3ab0a0a 0x5b6066816d061e 0x1fe606681670501) (w 0x12a23fdc60d0c81 0x179424247fd88ea 0x752400c61d0fff 0x1902199c3330676)) (q (w 0xe9425648038bca 0xca40bd828c900b 0x1a3c353815f039a 0x1924328864b0ca6) (w 0xac1cc4807800e 0x18a424a84970b4e 0x202e2f3828e9013 0x12a2406c5190801))) (q (q (w 0x324007480f8bda 0x204e12b828e9023 0x9ea40ac475090d 0x12ba40bc27f0372) (w 0x9ea40cc51b0766 0xe3424c4297852e 0x75240ec0d31037 0x15f240fc3310672)) (q (w 0x12f43a148218a9a 0x1d1a411c74d0e82 0x20963a68741097e 0x882413c475094d) (w 0x169c31448298b96 0x20b639286e69057 0x18b2417c46d0a81 0xd240ea4831860e)))) (q (q (q (w 0x20d62f485609067 0x1cf439c82a10e7d 0x134c16180ee906f 0x1cfc156874c8587) (w 0x179431e44d38e72 0x1cfa41dc4a71073 0x125241ec739054e 0xeec257483f870e)) (q (w 0x210e19186409083 0x1f6a422c2ab0c15 0x19ec06e48478b12 0x212e33d80de9093) (w 0xa32426c24303a9 0x1272104c20d0412 0x93c1b6484f870e 0x214e236854a90a3))) (q (q (w 0x18c242ac25704dd 0x196434048578b4e 0x1aac37f86ea8cb3 0x9ea340c1cd07f2) (w 0x32c00748598196 0x10ac218883a90b7 0x20ee12783648863 0x1ab21ddc3bb001d)) (q (w 0x129a356c1cd0cba 0x17ac2b0485d9006 0x2186189862c90bf 0x125a33ec7210cf9) (w 0x13d4200486389ee 0x10341f7486589c6 0x1974341486787da 0x21a62d686308d07))))) (q (q (q (q (w 0x64414c486b89f2 0x21be12781c490db 0x1222438c59d0c61 0x184c320487388ea) (w 0x21de2d385d690eb 0x100243cc4ed0a81 0x17b4244487b89ca 0x1aae35581cc90fb)) (q (w 0x173a43fc4f110c1 0x10542eb4881887e 0x135c20984009107 0x22162a4854b087a) (w 0x712443c24f0bbd 0x1782444c24302c6 0x12a2445c5af048a 0x93c0e1488d9006))) (q (q (w 0x224616f826c911f 0x216a449c2ed0c41 0x95c136489581a6 0x22663068620912f) (w 0xa7c39e489b8ea2 0xc8c1ad429f8e76 0x227e191828c913b 0x15a2450c2e11131)) (q (w 0x11941f848a38716 0x179c31048a5870e 0x22a62f6826c914f 0x129a455c31b0519) (w 0x20b438b48ad8a0e 0xf5a457c5bf07f2 0x179c42148b186de 0x22ce283889f1087)))) (q (q (q (w 0x14d245ac2df06b9 0x14439548b78266 0x22ee39086509173 0x75245ec0070d4e) (w 0x1ba245fc2ff0622 0x22ee1fc80071176 0x2122460c59d0c3d 0x193e003864d0c9e)) (q (w 0x1ba2424c25704d5 0xddc24248c38e42 0x231e23a88ac918b 0x232607a84e509b1) (w 0xa322d8c5b10ac9 0xc540ea48cb84ae 0x13e443d48cd8602 0x23460aa8560919f))) (q (q (w 0x4a409182cb0695 0x196e32e865a8697 0x157232ec0b30915 0x752469c4850bd2) (w 0x31c00748d583e6 0x31c13d48d7819a 0x236e0aa81b091b3 0x121a46ec3231195)) (q (w 0x16742eb48df817e 0xa32470c60d0c3a 0x18743a748e38bce 0x239e111835c91cb) (w 0xd9a474c2e10c41 0x4fc39b48eb865e 0x177c0f885d691db 0x23c62eb85b511df)))))) (q (q (q (q (q (w 0xdb41b58309103d 0x111c29b48f3827e 0x23de306861c91eb 0x19463298651000d) (w 0x122a329c5ed090d 0x194c13748f986ee 0x177c20885b491f7 0x3cc09248fd8bb2)) (q (w 0x240606b829291ff 0x1872481c6ad0e3d 0x6540ea49058812 0x22f645e81cc920f) (w 0x732484c4510a6d 0x17ac14646a78d4e 0x121c2f2861c9217 0x243e2f3861c921b))) (q (q (w 0xfe2488c5e30ab9 0xbdc0ea46e98dd2 0xc3c17e81d49227 0x245e2f28620922b) (w 0x3d426c4919890a 0x159a48ec5271237 0x7cc13d491f8b4e 0x248e1b784889243)) (q (w 0x1a492c5e70c81 0x12aa324c64b0c92 0x95c148464b88ea 0x12ac2f68290924f) (w 0xe561ca85689253 0x2302495c5070a65 0x229c13648c185c2 0x224e3068892925b)))) (q (q (q (w 0x22da497c24b0139 0x3c405848b788a2 0x2fc40a49318192 0x24d607a81129267) (w 0x24de17680bf04d9 0x1bda49cc23106b9 0x144c416c3f9105a 0x24f62f284a69277)) (q (w 0x150a489c3031225 0x17ac2af493f8a3a 0x17624a1c26f1283 0x15f2208c5df0822) (w 0x18aa4a2c4ab0bd2 0x8fc1b541f183e2 0x252603f809e928f 0x252e197833503a9))) (q (q (w 0x253617c830903a9 0xdb24a7c24903a9 0x1c9436849518492 0x7440ba82788da3) (w 0x16e42dd868083a3 0x25562f4858092a7 0x182a4abc46d07e1 0xcd44a64959897e)) (q (w 0x23aa4adc36b06da 0x92411f81d5129a 0x8fc48948eb92b6 0xc0e181895092b7) (w 0x254627684630a95 0x207a4aec59d0c55 0x257e1b3836d0492 0x15224b0c45f0a91))))) (q (q (q (q (w 0x146c2a449638a3a 0x137c2a2496588be 0x91c40f49678a2a 0x8824b4c36706da) (w 0xcd44a7496b80fe 0x253e1b3836d065e 0xb324b6c9550955 0x3cc089496f81e6)) (q (w 0x16642c887ba92e3 0x25d62d3862a92e7 0x251a4bbc3a50955 0x11b42ef49798666) (w 0x196e32d800692f7 0x244a4bec05107bd 0x25fe1b6836b066a 0x4a24c0c3a50b05))) (q (q (w 0x1f404f498380fe 0x261e2a6857e930b 0x1602490c92104f9 0x262e1d289898a9a) (w 0xfba4c6c0810889 0x207c1b5498f88da 0x13a424b4991828e 0x75419a89469327)) (q (w 0x15924a3c30b05f6 0x7524cac5a90712 0x18fa4cbc30b05f6 0xef44c749998c1a) (w 0xfe446186d29337 0x256c4a748c38706 0xc1c13d497f92fe 0x940fa8174933b)))) (q (q (q (w 0x7d625a8818804b 0x262a40cc2a71111 0xc440f848898b16 0x25a60a1896883e3) (w 0x1a218c50d0861 0x193400346578cae 0x1e32a80068c9b 0x73232ac6a30399)) (q (w 0x1aa40e646a38d4a 0x1a963598260839b 0x982354c6b504c1 0x1b941fc42618d6e) (w 0x1ad637383f88d67 0xfe235bc6eb07f1 0x1c1c2a743f98dda 0x1b9e385854e8dcb))) (q (q (w 0x153a375c7050a9d 0x1c0c2a746ed8e12 0x1c0e39486188a9f 0x19e230cc7270c31) (w 0x1c8c36c46798e46 0x195639186548db3 0x153a359c7230d65 0x1c94348454f8e46)) (q (w 0x1aee39286ba8d23 0x1a8a326c7250c99 0x1c9435a46a38e4a 0x1bae39286ea8d6b) (w 0x19c2331c7210cc5 0x1c8434946718e42 0x1a76390869c8d27 0x1b72369c7210da5))))))) (q (q (q (q (q (q (w 0x1c8437246dd8e42 0x1a5638d86948dcb 0x1a36fc71b0dbd 0x1c6c0e640078e36) (w 0x199637f8664839b 0x1a3233ac6ff0ce9 0x1bfc36a468d8dfe 0x1b8637f86e08dab)) (q (w 0x1bf2379c6ff0de5 0x1bfc32b46fd8dfe 0x1ade37f86b68caf 0x1a62365c6cd0d95) (w 0x1b3435046998d9a 0x19de36686768d43 0x982361c6cd0d85 0xff440442618d9a))) (q (q (w 0x1bfe0aa89428d9b 0x15ae312859d0ad5 0x1c160aa885f04d5 0x3a383c51f0801) (w 0x165c3dc4709871a 0x96445e470b8b32 0xe2c1f8471b84b6 0x145c383472188da)) (q (w 0x1c8e0b4827c8e0f 0x77c392c4090d01 0x1942393c55f0ac2 0x12a4256847d074e) (w 0x20260b3827c8e53 0x147c4a1c45f0a81 0xcd619a836a9317 0x9e24cfc36f0935)))) (q (q (q (w 0x7460e889a18052 0xd9c0f8821503aa 0x45a0f8c99d06da 0x178c30e4025804a) (w 0x11dc45d49a38abe 0x5342b049a588f2 0x121405985e90502 0x21f413649a78916)) (q (w 0x5fc0c288bc90fb 0x7c618381f09353 0x7520e8c1d104f5 0xd8a11ec247047a) (w 0x140c43a42478636 0x26ae0c1898690eb 0x2c2464c5251191 0x31c07880b181c6))) (q (q (w 0x26be0a1872e935b 0x122a4d8c0070cfd 0x97c14749b38812 0x26de2a985ee936b) (w 0x6c24dcc5030a65 0xcf43cf49bb831e 0x17b414749bd866e 0x1afe0e686be937f)) (q (w 0x60c2c042f585ea 0x125a4e1c54d1383 0x13cc41f49c581a2 0x27262928400938f) (w 0x2824e5c1810521 0x2612030c06f00c2 0xcf41b4498580b6 0x21060738840939b))))) (q (q (q (q (w 0x1b1a4e7c6b905e1 0xae4363c32d039a 0x105c013839893a3 0x9e06881170936) (w 0x17ba20bc4b3092d 0x184431049d384ba 0x18fa4ebc2db13ab 0x17724ecc203040a)) (q (w 0x4fc4e649db8b6e 0x1acc38785a493bb 0x277a4f0c40713bf 0x238c4ec49e383be) (w 0x1aba471c2030402 0x279e11a89e58caa 0x1154377c6b30ddd 0x27ae193828c93d3))) (q (q (w 0x27aa4f6c1df0b49 0x196c36b49eb84ba 0x9ea4f7c01b0702 0xd144b549f18536) (w 0x27ce2f5858092d7 0x27d610182010525 0x18924fbc2030519 0xdf446949f983b6)) (q (w 0xb544ea49fb8b3e 0x1014488861c93fb 0xe42c049118b3e 0x814100898693ff) (w 0x280e2a6855e9403 0x121c245837d1349 0x2816216857c934b 0xc1c4f84a07884e)))) (q (q (q (w 0x27fe01b89fe9413 0xcb2505c4050701 0x15342ae4a0d8582 0x284645f827e941f) (w 0x1902509c5af103d 0x191a50ac31f0c2a 0x15344ff45c38b86 0x286623883ea942f)) (q (w 0x5d250dc4250c79 0x640d94a1d8b5e 0x27e60ef89f8943f 0x234a012c02504fd) (w 0x16fa510c405080e 0x156c3124a238e32 0x289e2848640944b 0x13f2514c6150c7d))) (q (q (w 0x18aa515c4990826 0x28be1888a2d8b5e 0x11842e283bf0889 0x1cca1dfc5290102) (w 0x2002399c72d09ee 0x168a518c405080e 0x7a4519c6b70e26 0x28de38f85be946b)) (q (w 0x178251cc2e51179 0x188251dc3691426 0x8ac3554a3d8c1e 0xc941ad4a3f844a) (w 0x290e22685369483 0xd6a522c2cf1131 0xc741ac4a478642 0x40c26a4a4985aa)))))) (q (q (q (q (q (w 0x292e23b84848207 0x1582421c843051d 0x3444f84a4d8a9a 0x1c742df49f1860a) (w 0x293e203861c8e3b 0x2946129814306d1 0x94c23881431475 0x26ac21485809477)) (q (w 0x294e0c1854d0b1a 0x295622d84650801 0x234a52bc3230ff5 0x22fc5164a598b3a) (w 0x5f40da4a2d83aa 0x2976173862094b7 0x297e28485030d6d 0x1ba2523c225148d))) (q (q (w 0x227a530c5090a06 0x112429a4a638bce 0x299e3068a5c94cb 0x14da534c31310d5) (w 0x8fc0ea4a6b889e 0x28bc19942498492 0x269c167891894db 0x29c61d9840094df)) (q (w 0x1872539c2e706b1 0x38c0074a758c1e 0x210e191884294ef 0x29e61f7802307cd) (w 0x126253dc39d07cd 0x268413d4a7d8196 0x29fe0c181b09343 0x2572480c901095d)))) (q (q (q (w 0x183431e4a81859e 0x2a162e488f09507 0x18a2543c073022d 0x272544c5ad09e6) (w 0x9e2545c24100fe 0x268631589a1143a 0x11241eb84270a69 0x2a36172835c943b)) (q (w 0xd6a547c5570909 0xe8c5024a919402 0xdcc2cf855c940b 0x2a5620a83989527) (w 0x14d254bc3a307ad 0xec1d74a07940e 0xe0c36a87129533 0x7a400d8a9b8b46))) (q (q (w 0x155c5254a9d890e 0x167c1be8800953f 0x2a8e0d081be9543 0x2a9619081870519) (w 0x15f2553c1890521 0x281c554c4250842 0x2aae38b85c0940f 0x2ab604f801f0139)) (q (w 0x168a557c1e502b9 0x182a558c6550e1e 0x7c03c4ab3897a 0x14ca00fc09d013e) (w 0x11642a44ab58262 0x22a55cc521156f 0x146409281230436 0x10f41e4408b87fe))))) (q (q (q (q (w 0x2aee0fb862a8437 0x18824a3c947129d 0x16a42f0494f859e 0x15342ce855c957b) (w 0xc0c1998366957f 0x1dc42c787768667 0x192436783829583 0x2b1603880a09587)) (q (w 0x5e44aac9550fe9 0x201418d80d70532 0x16ac0b78566958f 0x112433b83f89593) (w 0x2b3623a87f49597 0x2b3e07080e5001d 0xbe617c823d11e5 0x10ca568c1e513bd))) (q (q (w 0xbe44b444318862 0x191c10b894c85f3 0x23cc09f833d06ce 0x2b4e1bb85608867) (w 0x12e456ac38b0929 0x2b66258849695af 0xd7256dc46d0bc1 0x152256ec2e513f2)) (q (w 0x2b8625a8adf88da 0x2142266c4cd090d 0x18342f74851854e 0x1254015849695c7) (w 0x2b9e0c1829095cb 0x191a574c5071569 0x87c0944aeb8b96 0x12d42a0421f8c8e)))) (q (q (q (w 0xe3424e4aed88da 0x11cc2a34aef819e 0x2bce12b85ee95e3 0x2242571c25715c5) (w 0x7dc0b94891817e 0x2bde186863095eb 0x126257cc30d0c59 0x148c3234afb8716)) (q (w 0x1724295864695fb 0x29ee53c8a7a95ff 0x2b6c23684b50b5a 0x2c0e19183569603) (w 0xd62582c2a904f5 0x12ec4c94b078646 0x125c20984989613 0x28ae51584969617))) (q (q (w 0x151a586c23106b5 0x5142a44b0f8292 0x39c1e084ae9623 0x2c4e234854a8783) (w 0x159a58ac1410a89 0x22ca58bc62b04e6 0x141c52b48b38306 0x2c6e25989c69633)) (q (w 0x14ca58ec2ed04d9 0x111c2974b1f8256 0x2c8e28e88409643 0x151a58ec2571639) (w 0x93c2f04b2588da 0x2ca61838850964f 0x150a595c12d06b9 0x145426c4b2d8a42)))))))) (q (q (q (q (q (q (q (w 0x2cc628b84d8965f 0x2cce21b84390c8d 0x150a206c40d0929 0xa3a59ac4ef0282) (w 0x148c5884b378646 0x2ce633e80de9623 0x2cee23580730141 0x177a59ec31312e9)) (q (w 0x19c435e4b3f88b6 0x2d0e05988969683 0xecc22d838b07cd 0x2d1e0a6856c968b) (w 0xfba5a4c5cd0bb1 0x4c41ac4b4b876a 0x2d3e59985dc969b 0x2bd62b48af50ac9))) (q (q (w 0x17025a8c5ab0ad9 0x13a424a4b538416 0x2d5e14e827a96ab 0x15a25acc29d0e45) (w 0xb841ac4b5b8922 0xfec22f8a8496bb 0x2d7e4078290950b 0x75448a834312dd)) (q (w 0x2d8e125824116c3 0xa4418e80a51179 0x9e25b2c28d154a 0x8dc4264b6782d2) (w 0x65411d81c2909b 0x10fc02083c896d3 0xe725b5c3e707e2 0x1a025b6c02b0926)))) (q (q (q (w 0x5ca5b7c3270652 0x15940f98b71805a 0x82c0c54b738ace 0x26325bac57d0b02) (w 0x30432d498d88ba 0x13745974b778172 0xb2e16580fa965f 0x18a40fd82c703a9)) (q (w 0x1c6c1364b798c5a 0x2dee17586208e37 0x57a41fc4e7107d 0x195c34980db1396) (w 0x18925bec6ab0d4e 0x2dfe175826b03ca 0x36c148803b0955 0x2e0e21083b09703))) (q (q (w 0x2e1619185071119 0x20225c3c5070ff9 0x12cc40e40d381a6 0x2e262ce855e903b) (w 0x2bea41cc8390951 0x10241eb4b8b8966 0x16dc27f8646971b 0x2e4620a8396971f)) (q (w 0x2e4e30685070c79 0x29ba5cac5a30c3d 0x2d9a5cbc3770b2a 0x14ba5b3c2a705ee) (w 0x25e44894b99879a 0x126a199c3330606 0xb3c4ee49798716 0x2cfe2e48b3e9737))))) (q (q (q (q (w 0x18b2438c2cf10e1 0x8e44a44b9d89ee 0x10de21b854a973f 0x152a5d0c6130bdd) (w 0xe5a5d1c46d0972 0x11a42f04ba5805a 0xc344ba4ba78b5a 0x2eae23985489753)) (q (w 0x2db25d6c30d10d5 0x12d45914b6d8826 0x1c8625c87209647 0x2622404c29d1011) (w 0x16244c349898b12 0x285e2c48a16975f 0x2d12206c40f0819 0x13843664b458966))) (q (q (w 0x264e25c89928d9b 0x25fa5d8c5891405 0x16344d5497f8536 0x16442cb87e29357) (w 0x1cbc2c487309767 0x1cc60aa88548e5f 0x2e72468c54d11a1 0x25cc5604bb58626)) (q (w 0x22e645c874092e7 0x22f2560c58911a1 0x80c15c80a513fe 0xa440d8826f04d6) (w 0x2ede0c182571196 0x2edc0d881db04d5 0x6c25dbc18304ae 0x4c1374bb99402)))) (q (q (q (w 0x2ede0d98257176e 0x2eee2a681830b1a 0x1c642e04bbd82aa 0x196c37385ee977f) (w 0xe9c1d280d9050e 0xde425384a90ff6 0x11d4242847506ee 0x2f060ad826e850f)) (q (w 0x17825e1c4751189 0x2182125c5af0496 0x1bcc389486189ca 0x2f1e20a8630978b) (w 0x2e925e4c1831111 0x20ac2b285670826 0x11b42624ba58b4e 0xa325e5c5450a8e))) (q (q (w 0x15fa15dc2b90576 0x242e10282031216 0x15345e6c3a50af9 0x2f464cf83d6979f) (w 0x2f4e2d783110c61 0x2f5626e84ed0801 0x2f5e23684b90a81 0x12e427581490a95)) (q (w 0x1bdc2884bd988da 0x2b0c2424bdb8d6a 0x36412f829097bb 0x2f86482848497bf) (w 0x1214310801b1471 0x19bc0614a39890e 0x108c1ee4be38c92 0x5825f2c3a1104e)))))) (q (q (q (q (q (w 0x4bc29b4be783b2 0x10dc2a24be988a2 0x36406d8be2886f 0x11a4277854697d7) (w 0x2fbe172862097db 0xa3c146803701bd 0xf402084ae97e3 0x184c285863c97e7)) (q (w 0x2fde0a2812297eb 0xec25fcc80b0c7d 0x14343404bfb8dc6 0x16541eb4bfd8a16) (w 0x195c34f818c97ff 0x1e5c2c487989803 0x27a411786809807 0x30162fb873c845f))) (q (q (w 0x197a603cb7707f1 0x195c34b4c098c92 0x1a740c54c0b82be 0x1434321418b8d4e) (w 0x303e2838642981b 0x175a569c54d15a5 0x22ea608c5ad08ca 0xc7451f4c138842)) (q (w 0xf5a60ac35906ba 0x20ea60bc4490742 0x20ee1a68739107a 0x1b3c3a38a0b0a61) (w 0x19244d284ff0a76 0x22242db83ad0c8e 0x2f7c4d58a530b02 0x17ec13f87450166)))) (q (q (q (w 0x60c095854d0b1a 0x1d0c24783e69417 0x1d041b489a50baa 0x2224505839f075a) (w 0x2db42ae8a530b02 0x5340ab827f0166 0x1cf43a281831762 0x17c42fe85fb0e9a)) (q (w 0x20ec3a5858d0a9a 0x16744188a6d0bf2 0x25d43a483070c56 0xca446549a5860e) (w 0x169c2f04a0b830e 0x45408f811694db 0x2f1e2098bc6823f 0x45a60cc15504dd))) (q (q (w 0x161a0fec1fd03f6 0x646054c1b920e 0x129a605c26b04da 0x1b9a60ec50d0742) (w 0x307e1d283a716ee 0x30860e781d3062d 0x9e2611c15904d5 0x2945f14c25853a)) (q (w 0x141428086e8984f 0x30ae10285be9853 0x22ea616c0bf1259 0x2f405b8c2f86e2) (w 0xe8423a8815090a 0xa740694c31874e 0x30ce28387fa81a7 0xec261ac0410789))))) (q (q (q (q (w 0xa3261bc6e90dba 0x60c1464c398aee 0x183428382869877 0x30f60c181b4850f) (w 0x22ea61dc2571875 0x310606c8c3f81b6 0x2fea621c18311b5 0x1ab451b4c458cb6)) (q (w 0x159c5b88564988f 0x312e06c84a89893 0x2be01580af001d 0xa4a626c9250519) (w 0x31464c48c4f894a 0x157a0aec01902b9 0x1fd2629c1e103d2 0x16346214c559006))) (q (q (w 0x96412d89a89887 0x60c4f9889e98af 0x212e326884a98b3 0x1524aac3a512a9) (w 0x36c4b64c099812 0x60c4aa496d875a 0x317634986a698b7 0x27ce0c189f30519)) (q (w 0x193a62fc4ff1899 0x313c6264c618172 0x313e0c1832318b2 0xf1a631c4b9131d) (w 0x53413540438086 0x3196306861e878f 0x14ba633c15504d5 0x11d42424c698a0e)))) (q (q (q (w 0x55c1bd856098d7 0x31be1bb848898db 0x18f2638c25904d5 0x150a639c5090b72) (w 0x31d6275851d0962 0x129a63bc3771495 0x31e61d2847b0a16 0x31ee0a8822b036d)) (q (w 0x24c2377c6ef08ad 0xdfc2b0493181c2 0xeb44c44c7d82ae 0x12d449f4c7f830a) (w 0x1a9c0c08650927f 0x184416c861e9903 0x32162ad826a9907 0x321e192831f0d55))) (q (q (w 0x32262f4863b094d 0x6d406d80150ca1 0x2f82645cbdf0362 0x53c6434c8d88ea) (w 0x8c40288357036e 0x32462788af6991f 0x15fa649c3a513e5 0x60c5ef4c958bc6)) (q (w 0x32662808680992f 0x25b264dc0db0ca1 0x83c2bf4c9d8312 0x6941354c9f840e) (w 0x328612b83571196 0x2eda4d8c9b117e1 0x20d25dbc1550a9a 0x2c3241ac8c506ee))))))) (q (q (q (q (q (q (w 0x17b446f4ca38266 0x3043284ca59122 0xd401d81b4994f 0xb8c6434ca98762) (w 0xe46134cab86ba 0x32b623a87fd094e 0x30c65480a50c95 0xfe437486770dba)) (q (w 0x32c600e81b6995f 0x32ce1ad810506ad 0x12aa65ac4270955 0xe0c5254cb7875a) (w 0x192a65cc6d707f2 0x6141d681b50062 0x32f61be84849977 0x261c4c484290b81))) (q (q (w 0x1c7c4f68bb1034a 0x2a0a4f6ca010e2a 0x14342538a018852 0x110403e83c8997f) (w 0x130a220c3eb013e 0x33061f683eb08da 0x28a2661cb83094d 0x1a9c643850d1856)) (q (w 0xc4c27880249857 0xfe463b83b0804b 0x5040124cc58dc6 0x331e2d0861e804b) (w 0x33260c18bdf1175 0x63a665c5210801 0x33360d981b70402 0x333e26f84ef0801)))) (q (q (q (w 0xa643b48305052d 0x266214bc29b0bfa 0xec0d94cd18636 0x5242788bca99a7) (w 0x5840e486a899ab 0x1c3c3088b9499af 0x336e308861e99b3 0x5840da81c7031d)) (q (w 0x14da0c7cccd17ce 0xc8c31f4cdd880a 0x1a6c34b818e99bf 0x3112670c64d0cae) (w 0x604671c3f906e2 0x142c1918c4f0526 0x339623a84ab084e 0x60c61e8be70365))) (q (q (w 0x339e32b8c450d2e 0x33a60d98be70369 0x28fc655ccab06b5 0x1afc1794ceb942a) (w 0x183464683f88d7f 0x2be2676c50b0a1a 0xc341b44cef89e2 0xb740ac827099e3)) (q (w 0x33d60238cc099e7 0x1c761d886e10e39 0x6c2663c2e5198d 0x21fc3a74cf782a2) (w 0x21fe39d87470e6e 0xf9a67cc5fd0e79 0x9743554cfb88da 0x17bc0a885bb19fb))))) (q (q (q (q (w 0x33fe2a68bb11356 0x1002680c8310e9d 0x1a840c74d038a2e 0x34162a786e70d1e) (w 0x336a683c1610361 0xe8445d4cdb85aa 0x5fc3404d0986f2 0x33dc3534d0b8756)) (q (w 0x178c0d2855e99ef 0xd5412e82c5051a 0x17ba686ca3f06a6 0x15543558357057a) (w 0x6dc0bd828b0512 0x31ec2d28d0d036a 0x32c600b8cb09a1b 0x1cec3a789a50ea1))) (q (q (w 0x287a687c73f134b 0x34461458a1f8026 0x6da689c0bd0c9d 0x37268ac0130032) (w 0x33ac51f81051606 0x33ae052873f142a 0x191268bc0390c9d 0x34661fb86130b7e)) (q (w 0x31141fc861319fd 0x6cc462837d0ab6 0x1a5c32d848519d2 0xdc41fc4cff8cae) (w 0x60c68c8ce29a37 0x34760bd828b19c7 0x195c326867b19d5 0x121400d8c27014a)))) (q (q (q (w 0x1ff423a84a70072 0x1a9a675c263102a 0x1fec4eb82ef041e 0x1cf268fc8991506) (w 0x34046754a099412 0x89c3534d018c36 0xf3c02a825d044f 0x19442428cff051a)) (q (w 0x338a67fc64d0cc2 0x207c0eb8cff02f6 0x121411183690636 0x9fa671c65b0e3e) (w 0x338c68e81b1029a 0x13b426e8401083e 0x1c7c3a381471a02 0xe4242801b0cb6))) (q (q (w 0x1ff40528475094e 0x2cc6758a09060e 0x1d3a671c263102a 0xa2c68c4ceb9a3e) (w 0xe946748d0902f6 0x196c38f837706e2 0x129c01c86570d2e 0x33aa67fc7fd08ea)) (q (w 0xe4613865119c6 0x29424284a70036 0x98c40a84750ffa 0x6dc1a7892499c7) (w 0x5c00e826f04e2 0x31860608c6099d7 0x11d42538039090e 0x346639d8d018ffa)))))) (q (q (q (q (q (w 0x1a9c51f82dd1605 0x122268ec6510cae 0x5ec68e80c119d6 0x285468c80d911ba) (w 0xe4671873b0e7e 0x33ae3fe8475094e 0x2e8268cc1df036d 0xddc1b88d09183e)) (q (w 0x338268ec0b908ea 0x16fa670c01b06ee 0x19140c18d1f8852 0xc9c12e8615051a) (w 0xf3c67f46458396 0x1cea67fc475094e 0x33d46664d2199c6 0x5544628bb10e82))) (q (q (w 0x158c1b784810c0e 0xc3442b874902aa 0x304326869b09e2 0x1cdc648859d0172) (w 0x207c1b34563817e 0x158c14182b319eb 0x324418684f103fa 0x2cc05f87370292)) (q (w 0xe7c24f8607102a 0x1ff423a84a70072 0xf3c1d28ccc83fb 0x25604a8c088ac7) (w 0x76c0f38ccd836e 0x1ec0a7826b03cf 0x30ec19483270d4e 0xe0c1f98405188a)))) (q (q (q (w 0x19b45bb86d71a3a 0x95c05c80c10ca2 0x95c0a788069a47 0x33ac67181fc9a4b) (w 0x55469241fd9a42 0x7f60fe874699c7 0x1fec17583290d4d 0x11603e804499d7)) (q (w 0x338c1358ceb0e9d 0x2ddc328871f0c8a 0x95c06c88150182 0xe40fe8d211a02) (w 0x7f623a87fd094e 0x1212689c0a51a25 0x34966568d218036 0x11d425380391a26))) (q (q (w 0x101422a4d138ffa 0x14bc0978cff0842 0x196c29986f5090a 0x11d42538039184e) (w 0x348468987fd014a 0x7f60fe8475102a 0x33fe30a82b90c81 0xa2c17981db0361)) (q (w 0x5ec68f4d138646 0x344c61d88cb0c86 0x1914671826b19d6 0x2ddc328871f0d7a) (w 0x95c06c88150182 0xe40fe88df1a02 0x7f63fe8475094e 0x1bb2322c4690801))))) (q (q (q (q (w 0x8b41134d138d6e 0x1f6c2788760844f 0x349e2d3856c9a3f 0x89c1008c090365) (w 0x31c2694c6510d4e 0xf3c6704c7185b2 0xb6c3114ce1874a 0x24411a4d2b8c22)) (q (w 0x6d211ac4530123 0x34a40d84095812a 0x15e40d84d2d9352 0xbcc38181db0bde) (w 0x194435e8d2d05d6 0x34c6052864e9a5f 0x11d4699c4a70072 0x11d440a8d210ffa))) (q (q (w 0x6ae0d580909a6b 0x6c469bc17b0d4d 0x5ec10482109a73 0x185c5be8a3f0642) (w 0x12142f783711a12 0xe942de8815183e 0x1c7c32b84750742 0x53c0aa82570cb6)) (q (w 0x34f60c18b649a77 0x1c0a69fc3f317b9 0x5ec0d84d41857a 0x3040a988549a87) (w 0x36406d8d3b1a8b 0xb4451f8d389a77 0x351e12b826b05ba 0x351432b86511a76)))) (q (q (q (w 0x232a69dc0d901b6 0x80c0da4d49834e 0x185c5be817b1196 0x12141e7837107f2) (w 0xe8412b8475029e 0x76c1e781b69a97 0x9ac15e82f3090a 0x2fc12b84751a96)) (q (w 0x183c68d84849a97 0x95c60f85ef1a96 0x23141d086bd08ea 0x194432d84751a76) (w 0x36406d88151a8a 0x8d603682349a37 0x6aa69dc20d00f5 0x101420580951216))) (q (q (w 0x34f409c84851586 0x1ac43458257029e 0x311461d8d3b0306 0x19b423a80bf1a7e) (w 0xaec69441ab8ca2 0x6c41358d3b83b6 0x34fc62281830356 0x2420d5c47504ae)) (q (w 0xaec048cccd0352 0x79c03682f30396 0x2e0c09c837d0856 0x9ac6a38485188a) (w 0x95c0d581551776 0x196c371865708ea 0x1af4358868b0cd2 0x1a9a0d5c0bf0ca2))))))))) (q (q (q (q (q (q (q (q (w 0x17bc1ab82c10642 0x34f409b86ed0462 0x351c170814f182a 0x2526a5c68b04ae) (w 0x17bc03686111a6e 0x2e0c37683f30856 0x196c3718657188a 0x189269bc6510cd2)) (q (w 0x2f742428d4d8812 0x354610186a69a9f 0x354e23a82691a9d 0xbac6948d2d1a6d) (w 0x4e46a9826b05b2 0x195c23a82571a96 0x34de05f86510d16 0x4e42158d291999))) (q (q (w 0x31145c1806d05b2 0x2a841358d4716fe 0x6ac69b81551776 0x1a2c40a80bf1a36) (w 0x194432b86e30cd2 0x36412b8d450cb6 0x17e43f141ab81b6 0x6dc1e784848857)) (q (w 0x302409681088cd3 0xfcc1fa8ce701de 0x1a1423a84851586 0x3be06d80d90ca2) (w 0x1c7c62285c11355 0xb042f74d1b8cb6 0x34ac3534d37851a 0x6d40a8855b02f6)))) (q (q (q (w 0x33043a04d4b836e 0x12043038d4b008e 0x1944253839f093e 0xdbc3fe80db01b2) (w 0x352e23a8cad090a 0x17bc09d82c30211 0x24c145828906ae 0x12141e783cd19d2)) (q (w 0x7840f181c700f6 0x1a14336866902c2 0x195c34b86510d16 0x28fc30b8d088cd3) (w 0xdc467482890bde 0x19a434b8485079e 0xe8432b83a50dda 0x7f40d58815195a))) (q (q (w 0x1ff406c80db094e 0x4226a9c4751a6a 0x89c0ed81dd0276 0x17bc16186170d4e) (w 0x3424674817b0512 0x354c24283cf06e2 0xe841d286ed0cd2 0x129c0d58815195a)) (q (w 0x1a2c34281fd08ea 0x36432b86970ca2 0x4ee69a87fd01b6 0x1a9c20581e101dd) (w 0xc8418e8ac30362 0x11d465984850516 0x343c06d80d90ca2 0x1ff46568475094e))))) (q (q (q (q (w 0x302469f8ce681df 0x3bc06d80d90462 0x129c0d588150276 0x7f469a87fd08ea) (w 0xa3415f810881df 0x234113825d0576 0x311467381831812 0x194456183f30816)) (q (w 0x6ac0778d0e811b 0x7f43fe8475094e 0x183c08140ef9a6a 0x341a081c475147a) (w 0x32a46a7818305de 0x30c4561808d07e6 0x32b407784850206 0x11d425381ab102a))) (q (q (w 0x1a5c32d86e303fa 0x1ff406d80d90cae 0xc7467b408d9a6a 0x343c659828b0642) (w 0x2054656808d0ca2 0x11d425381fd0356 0x34d43fe80d901b6 0xd6407f8d0c81df)) (q (w 0x28fc604831d05a6 0x196c38a86570462 0x2345e1837d1a1e 0x7f40d58815195a) (w 0x36406d8475094e 0x12140778d350ffa 0x2f0c6a540ef88ea 0x4ee487828c8213)))) (q (q (q (w 0x34a40bd82030ab6 0x27e41138a3f13ce 0x3bc24289d70212 0x194432b808d1786) (w 0x205406d80d9195a 0x1ff423a84a70356 0x205469081fd1a6a 0x2e64242408d88ea)) (q (w 0x1002077c475094e 0x49427281098a56 0xda412480f30226 0x1f9c3b087a9061a) (w 0x2b0c202852e8357 0x121c24280a50182 0x1ff423a84a70072 0x32b2077c08d01de))) (q (q (w 0x1214299801b0262 0x6c69841dd88ea 0x4bc60442bf8072 0xfcc2028ce70a62) (w 0x32b415f8b991586 0x1214253801b0072 0x23423a87fd014a 0x3492077c0ef102a)) (q (w 0x351c32742c388ea 0x129c01c86570ca2 0x1da30bc7fd08ea 0x17e43a540778012) (w 0x100427289348cd3 0x13963348769175a 0x1a163f985f90fd5 0x14c4095873f09ca)))))) (q (q (q (q (q (w 0x31145c182cf083e 0x345c12b8bbb04d6 0x1b8c05988df03fa 0x30405c861716ee) (w 0x129c3fe8039090e 0x11d404688c502aa 0xb6451e44e581de 0x10845c18d2d07f2)) (q (w 0x268c462852f0b42 0x2e437184e51542 0xe424380c116ee 0x11d40aa87fd094e) (w 0x1eba272c0ef011a 0x14ba30bc77f1422 0xe432d86e31706 0x129c462848506fe))) (q (q (w 0x2340778815014a 0x185a3d7c7fd08ea 0x6c40ff814d134a 0x1fdc4f681831a36) (w 0x2cc0fe8d170f5e 0xdf404681dd118a 0x3bc242837f0cb6 0x29423a84a70072)) (q (w 0x77627288150ffa 0x14bc1bf81031825 0x77455084850586 0x1ff405284a70072) (w 0x2054077808d08ea 0x17f43cb408d89ca 0xdc41d38d0881df 0x7f62d3856483bb)))) (q (q (q (w 0x111c4be44e586de 0x1ebe01a8cd28c2f 0x12ac01b80310365 0x33e43a847af8f5e) (w 0x9a46478456934b 0x77402587af07ba 0x1ad44618b770de2 0x30423a83f90d6e)) (q (w 0x8c409b44578172 0x9a4643835706b2 0x50459246f1829e 0x1d1c39b874109e2) (w 0x2fc22b89ed86e2 0x28460a08bca88af 0x121c27f84570909 0x234283850b0a1a))) (q (q (w 0x115e3a78475134a 0x196c592ccbd07f1 0x20543d780c10172 0x142c286845702aa) (w 0x115e0468475134a 0x11d407784e50909 0x2bda272c7510e9e 0x1e9c3af8b998b4e)) (q (w 0x33bc39b475f8fb6 0x1eba3afc75f0e7e 0x169c1fc8b77168e 0x2fc23a875f1a3e) (w 0x11d424289ed06de 0x1434243874f017e 0x11d427285070a16 0x143459244e589fe))))) (q (q (q (q (w 0x121c5bb89a50a16 0x115c27281550f5e 0x1e3222bc08d08ea 0xba413844e58bfa) (w 0x96c32d475f829e 0x1e9e12c8d2c8f1b 0xf724f6c0d90955 0x108c69f831d1a92)) (q (w 0x1c042888703084e 0x1b9c2f786f1099e 0x2fc6a3814f1a7a 0x1a24328865716ee) (w 0x2e0440a80b90c92 0x1bc66a2847504ae 0x2d1e14881831889 0x30ec2c1820f0b81))) (q (q (w 0x307c3768bbb8306 0xfd42678cb90bde 0x1c7c23a825707ee 0x17bc16087028ddb) (w 0x95c46585830dce 0x9ac6a085ee9813 0x30240c181a70dce 0x108c2168d3f07ba)) (q (w 0x1c0412b8511084e 0x2e432b8b770dda 0x18541624c1388ea 0x53c1348807064e) (w 0x18ec2c1480784ae 0x79a618c1831876 0xaf417981c700f6 0x9ac61886e70bde)))) (q (q (q (w 0xfe41b88405100e 0x348c285850d01da 0x11d412b81391826 0x1ae43448b77017e) (w 0x19ac00386870c92 0x1bc424280b90c9a 0x2e046a2808d102a 0x3b622b847504ae)) (q (w 0x302414581a506ad 0x34f41d885bd0956 0x195c6a3814f04d2 0x1404283871f0dc6) (w 0x2ddc282848506e2 0x205405c86511852 0x11d412b8b811a8a 0x16f62528b4685e7))) (q (q (w 0x6aa35ccd270f51 0x349c3f389af067a 0x24c34280d70d72 0x232c0a681a7034a) (w 0xaf4160807b04d6 0x1b9c2f787030396 0x16f42558bbb04ae 0xdc4202840b05e6)) (q (w 0x30a4201848506de 0x3b428285070a02 0x1934328871f0cd6 0x2cc05f80b916ee) (w 0x2e046a2808d102a 0x3b622b847504ae 0x1b466681a90469 0x1abc333845303ce))))))) (q (q (q (q (q (q (w 0x5540bd807b0c92 0xddc1be864d0cd6 0x69e32486890272 0x6a60aa8d3b11b5) (w 0xddc0d486f5034d 0x79c0368090834f 0x5ec0d38423085e 0xddc1be81390352)) (q (w 0x199c5bb80bf02aa 0x2e432486af0d12 0x30a2036c475090a 0x19446a3806d197a) (w 0x215413580b90cae 0x35145c080ed02aa 0x23423a845704ae 0x12c51f8a5a80db))) (q (q (w 0x24646186b70d02 0x6d438782250ca9 0x12ac01880370b46 0x12aa048c091084e) (w 0x1024561864f0ac6 0x1a6c13285e70c46 0x11d413387af0c9a 0x11d424280b90182)) (q (w 0x10242d140ed902a 0x2dfc0d3c6250273 0x17ba0d4c71505c2 0x77460f81ab899e) (w 0x2e4060864f0956 0x34bc62241e788ea 0x353c255826905b2 0xe0c1f983f50c9e)))) (q (q (q (w 0x1b5c67681a903ce 0x2e406088df16ee 0x3b640a847501da 0x28f431284090121) (w 0x1892048c47513fa 0x1b5438981e78b46 0x12ac01883dd0706 0x3045ed84270846)) (q (w 0x11d43d78269029e 0x9a444c8a3d1a9a 0x205423a80ed0f5e 0x28ca11ac08d00da) (w 0x141428086250812 0x1ebc0a78269046a 0x234036881501da 0x37425540ed88ea))) (q (q (w 0x1c1fc867f084e 0x2e4060847516ee 0x11d40768484800f 0x17bc2d087a681bb) (w 0x12ac622854d1762 0x193c46283f7099e 0x205406080b9000e 0x3740aa89fb0f5e)) (q (w 0x1e036808d08ea 0x1bb206ec1830b05 0x33b46a280b90cae 0x95c5c0881516ee) (w 0x350c35540ed88ea 0x4d413482d9044e 0x102429b8b7f0c4a 0x95c1fc8511080a))))) (q (q (q (q (w 0x53c0f342358e02 0x79e1f9825704d6 0x5ec46582030361 0x79c13482eb0d56) (w 0x37437385ef0c22 0x3b411a8427085a 0x33b434484850352 0x192432b86510e2a)) (q (w 0x23440a80b916ee 0x2e046a2806d11be 0x3b6003847504ae 0x5ec46d82031195) (w 0xb6417586570d56 0x55442a826b0172 0x95c6a28b8101da 0x1e23a806d000e))) (q (q (w 0x12ac4bb83cf031d 0x3b65e5874680db 0x32aa0c7c69719ad 0x1a5a0d4c231025a) (w 0xf7467483830daa 0x108c2558031006e 0x12aa0f3c001084e 0xe9c0258ce9006e)) (q (w 0x79c35b88c30d2e 0x1a7c03642358002 0x12aa036c0a50d2e 0x6c23a864f19c2) (w 0x992133cac304cb 0xdc411a86b700da 0x230c036c4750036 0x20ac3a442bd8036)))) (q (q (q (w 0xbce0fe87488583 0x1d3c229cc6b06de 0x158e2fe877c88af 0x141c2dec5fd0ea1) (w 0x19ae06c89b48ccf 0x6ca33fc5f90f55 0x2f7c32d801d002e 0x1abe01a8ce88d0b)) (q (w 0x1abc25546b98302 0x1a4432680db0302 0x1b640c183b08d5f 0x1a6436786b90d0a) (w 0x1ae61fa8cb90706 0x16dc2f588ab0c8d 0x1bb60c180dd0b02 0x339414981810cb5))) (q (q (w 0x30aa378c3230cd6 0x195c65982250456 0x1bc406d8beb0ca2 0x11d400d86af0e2e) (w 0x121462783230cd6 0x1c0e33487508deb 0x17ba3d3c25d1a6d 0x83c1464807941a)) (q (w 0x3742c085c10bd6 0x33741fc45eb8306 0x6c5f1865b0262 0x29c403866a9157) (w 0x6c342865b02f6 0x1b9411a88078d96 0x141c28283f91852 0x2fec25549af8a02)))))) (q (q (q (q (q (w 0x4145c08beb100e 0x189429b85e70bc6 0xdc4204874f191a 0x114c0038475080a) (w 0x68c04685070a0a 0x23423a89af0036 0x26ea4d7c1a3000e 0xbc40e389f903c2)) (q (w 0x1b6c37186bb0d42 0x1aee61384ab0762 0x26d6339869502c1 0x143d780c303c2) (w 0x14dc30881050d76 0x10142048c8d0c4a 0x26bc22b806d057a 0x1404282800708ea))) (q (q (w 0x1aee00d81a3011a 0x12124d7c1e502c1 0x1a9235dc4750d76 0x17bc06185a31a56) (w 0x7642a786750e2a 0x1a3c34b86990d2a 0x12ac01b8ce9036a 0x1ebc00283a70096)) (q (w 0x153c0c785ee8d4b 0x1a941c186cf0daa 0x63e3d780050036 0x79c0c784cf0579) (w 0x115c003808d08ea 0xf3c682418f8346 0x29405384ab0bde 0x68c003847504ca)))) (q (q (q (w 0x153c2f742658036 0x2f741c180a70d9e 0x11d415e84cf04ca 0x6c0d18007011a) (w 0x34c465a4265831e 0x6c046818f04ca 0x33a20c7c4750346 0x32a425580370062)) (q (w 0x12aa132c7af17ce 0x994698854f8762 0x1bdc37d86910dbe 0xdc420488f70a22) (w 0x11d40c783f307ea 0x68c22b8007011a 0xa6c39e418f8036 0x121435d818e8d4b))) (q (q (w 0xe9c35c46d588ea 0x11d406d82350956 0x26ee0d18007011a 0x168a506c67f0f61) (w 0x296e30e8a3d03d2 0x296a5a3c1471755 0xfe40d1808d099e 0x296e4dd865b0e2a)) (q (w 0x283439584c5168d 0xf2c5f280510e8e 0x296c28681e71586 0x11d424f8481016e) (w 0x23427f80070c0e 0x6c36a86bb0346 0x72415c8b94941b 0x1b943658711065a))))) (q (q (q (q (w 0x2f6c26785ef0dce 0x23dc0f48b6e94b7 0x5ec52d850b1132 0x2f8c0538bdf0cd6) (w 0x2fac25584271376 0x1c0468475141a 0x6c36a86bb0346 0x201a4ddc4530e9e)) (q (w 0x1a4437586df04ca 0x144437b86fb0e02 0x23dc3a742658036 0xdc420482650dbf) (w 0x11d44dd83f307ea 0x114c0d18007011a 0x11d424286d50d76 0x1aee30889d284cb))) (q (q (w 0x187431082ef0b45 0x25dc38789ff0bc6 0xfe446186b30cb6 0x14dc08286248dab) (w 0x2dc36a84050812 0x68c04685010a0a 0x1b5623a84850036 0x19dc4bb80a50185)) (q (w 0x1bae00d83f91186 0x1ebc65d869517cd 0x11d40618be30ce6 0x6c234ac1a3000e) (w 0xa041b1814d0446 0x1e7c0bc82968e03 0x26f435283330e02 0x1a5464b873b0e7e)))) (q (q (q (w 0x14dc312812b059e 0x1b5437584050812 0x1c23a84850036 0x141c28282650166) (w 0x1d3c0d1808d0a02 0x51c3a3429788a6 0x79c69884aa8dab 0xaf20f3c3f3084e)) (q (w 0x142c286860d191a 0x23423a8485134a 0x17aa380c1a3000e 0x14422f5c0dd085a) (w 0x17ac21383a50d72 0x1abc38b86f7052e 0x1214046865b19da 0x25b40d18007143e))) (q (q (w 0x1c04132818317be 0x2054229874f08ea 0x396072829884cb 0x1b6414bc17f1951) (w 0x12ac330865f0d46 0x6c40db8d3100aa 0xa5c0da44538f5e 0x1405280550956)) (q (w 0x195433286750186 0x58434786970db2 0x4cc172835508a6 0x102429b86250262) (w 0x1c15e806d080a 0x27f404685010a0a 0x121400d82650346 0x2b74048406d88ea)))))))) (q (q (q (q (q (q (q (w 0x2dc09882e71156 0x2342808505000e 0x121400d81a304ca 0x325c34a409188ea) (w 0xa4c0c088aa852f 0x26bc31242bd8cd6 0x28fc1e782e5036e 0x1adc46186810d26)) (q (w 0x27f428085051852 0x14dc1a88624879f 0xc841e784050812 0x2445f584ab057a) (w 0x1404242801b00da 0x1c04684750a0a 0x99a036c2650346 0x28f43128409046a))) (q (q (w 0x2dc05e82e7090a 0x68c003808d08ea 0x5fc0d8409184ca 0x189417286a302c2) (w 0x1bf42048691147e 0x63c2888bdb0dee 0x27f40368007011a 0x68c13284850036)) (q (w 0x26d4061423588ea 0x6c2133c0050f5e 0x1a6435689af044a 0x25dc2f78cb90af2) (w 0x2940538bef0956 0x1a541fa84cf14ea 0x1c046818f046a 0x6c4fe809100da)))) (q (q (q (w 0x11d40d18265090a 0x11d4242801b03ce 0x2460d18007011a 0x63e255842717b5) (w 0x26bc659828b0361 0x195c255868f147e 0x14445c084270c92 0x188431286f70bce)) (q (w 0x275c17386af147a 0x23423a80b7017a 0x1b413281a3000e 0x6ac28841e78122) (w 0x73435386fb0dca 0x2f8c0538bdf02f6 0x2fac255842704ce 0x18942048bda8357))) (q (q (w 0x1b40d582e5147a 0x12ac213829713fa 0x1c242801b17d6 0x11d4132809103ce) (w 0x1c02036c1a3011a 0x23423a806d0dea 0x121c13281a3000e 0xc84355406d88ea)) (q (w 0x1b603684568123 0x6ae0da80310955 0x33b447b8261136d 0x12144eb89a50c1a) (w 0x68c003808d08ea 0xbc20f3c0b700da 0x2ee4340423598a6 0x156c2d082619a16))))) (q (q (q (q (w 0x17bc30882350c4a 0x29c2558c370a9a 0x1b0c0618005014a 0xdf461483f90ce2) (w 0x1404242837f06ee 0x23400384750a0a 0x9960f3806d0346 0x12ac2138261186d)) (q (w 0x156c2d087af184e 0x28f431086250c22 0x27ec0d18007011a 0x11d4242837f118a) (w 0x184411a426180da 0x17bc0538be2846b 0x29d42ad85530f5e 0x8d430e4267899e))) (q (q (w 0x19d42aa855b0d82 0x29469880c30f5e 0x99c5ed84270956 0x68c046800704c2) (w 0xdfc4fd826503ce 0x8d60368475090a 0x154c06180a70bdd 0x183467688f70cee)) (q (w 0x11d4242837f046a 0x1b40d18007011a 0x79e23a848703ce 0x26620c7c0a5031d) (w 0x273a11ac20b040e 0x328c02a42658caa 0x5fc4c381b5041e 0x30c65786ad000a)))) (q (q (q (w 0x198c3388a3f05ca 0x23144fe837f04c2 0x205461483f90d6e 0x11d42828501090a) (w 0x1b44fd8007011a 0x5f40d540558346 0x1acc32a8a3f084e 0x30c5f1866f0cea)) (q (w 0x18344db88f682fb 0x99c0be80a7031e 0x27f4130837f05ca 0x23423a8815090a) (w 0x68c03689fb000e 0x5f60f3805580aa 0x32cc0d882070d4d 0x16843d78d290ca2))) (q (q (w 0x189405b80bd0ab6 0x275c40a88c5090a 0x1b423a817d05ce 0xae4311417d83ce) (w 0x1b2c403832d0aa6 0x30dc66284cf0a16 0x2f7c335817b0306 0x231424389fb000a)) (q (w 0x11d4036817d090a 0x63e0d1808d084e 0xa4c0a88d510369 0x6043d7803504ba) (w 0x30c5f186711702 0xdfc5f584ab031e 0x1c23a8487090a 0x63e036817d0346)))))) (q (q (q (q (q (w 0x34e20d5cb6f17b5 0x168435d81e79a52 0x79a130c6510aa6 0xbbc31141e78ca2) (w 0x34ac2af81e70bc6 0x1ba20f3c7af04c2 0x19444fd855b14ea 0x121c05b80bd03ce)) (q (w 0x11d40c788c5090a 0x4ea130c17d00da 0x41408380950406 0x984211842f0c4a) (w 0x23432886a702f6 0x156c2aa86bb02a2 0x121c05b80bd03ce 0x11d424281a3118a))) (q (q (w 0x256036817d031e 0x156c04a890f1701 0x121405b80bd03ce 0x11d40c78487118a) (w 0x79a04ac06d02fa 0x2dc05e82e7144a 0x121c462848500aa 0x254036817d08ea)) (q (w 0x1cec504874e80ab 0x1540d180070e7e 0x25623a84870166 0x1406c8cc90a9d) (w 0x32a410186aa8277 0x12ac12e829302a2 0x2e040c087af18fe 0x1b7409d865101b6)))) (q (q (q (w 0x14142808c290d6e 0x5f605b887e8277 0x68c00380551a1d 0x5441948bfc831f) (w 0x6043d7825d0526 0x1ba432880db1702 0x5f40c7850b0a1a 0x12141bf837d0276)) (q (w 0x11d404a8487118a 0x1b40d18007011a 0x1543a7409580aa 0x23428389a482fb) (w 0xdf409d418f8346 0x11d4462848506fe 0x63c0d1806d011a 0x9042e3896a8277))) (q (q (w 0x1d2c13f88bf0336 0x1cac3d78c7f029a 0x1cdc05b81a90ca2 0x1cec3a3873d004a) (w 0x1adc374837f0aa2 0x142c242837d0a1a 0x121c05989a50e9e 0x4ec0368475012a)) (q (w 0x68c046800700aa 0x1560a28af0804b 0x17e42db89ab0e95 0x2aec13f413b8c8e) (w 0xd241a188bf03aa 0x1c39d87510276 0x94036808d09fe 0x11d424380b302fa))))) (q (q (q (q (w 0x30fc37840078346 0x142c036837f06fa 0xc8c335808d0a1a 0x940d18095000e) (w 0x1ce4003c475090a 0x20ec2e58912804b 0x1cfc3a8833d0c8e 0x2132036c4ff000e)) (q (w 0xcf41b5836705ee 0x20f439f87510daa 0x2fc2198736811b 0x1c39d8837102a) (w 0x301a04ac06d09fe 0x205412b837d1702 0x4ee23a873b090a 0x1cfa0bec5010a0a))) (q (q (w 0x256036817d012a 0x2fb42e484df0801 0x237c39b874701da 0x1cec36a833d0c8e) (w 0x181c23a849f0902 0x1d4404a806d09fe 0x95c5c0406d8e7e 0x26420becb77012b)) (q (w 0x1d220c7c24f0606 0x9405982a70e46 0x1b623a848700da 0x191c4ee85cb1299) (w 0x2fc39b833d049e 0x1d4427f80250e76 0x1b623a848700da 0x2d420cdcb7f1815)))) (q (q (q (w 0xc41ee41a982ca 0x1b6036873e83cf 0xdb41b3832f1099 0x265c426833484c3) (w 0x2baa130c26105f6 0xa5e45f82678692 0x11d40be42bd84f6 0x194406d89f482fb)) (q (w 0xbde190866b06b6 0x66a197cadd0d55 0xb8404a80b904ae 0x1cf43a7813b0e76) (w 0x20542808505000e 0x27f4197413b88ea 0x179c1e3856c8337 0x66a197c6210b3a))) (q (q (w 0x36c455419b85ee 0x189217bc4ab014a 0x1bac2f786190b42 0xd440c685790d56) (w 0x19ac5ef8321063a 0x1a74061800504be 0x141461486b70ce2 0xcd6098801b0a02)) (q (w 0x18921e3cbeb0956 0x1df43ce83cf85c2 0x18941a8880a885f 0x4c41e34433991a) (w 0x1adc3a7873d0336 0x6c28085051852 0x10ca1e3c475090a 0x10ce23a84850812))))))) (q (q (q (q (q (q (w 0x1d3a229c5e704d5 0x10ca22bc73b11d2 0x1d3c39e813117d6 0x98c1e384050a6e) (w 0x11d4242801b000e 0x1b409d806d102a 0xf1e14e80248277 0x19a209dc5bd0275)) (q (w 0xb9c31085e30afa 0xc84149454f97d6 0x2f8c337803b0caa 0x1ab437345558186) (w 0x17bc19085530af2 0x17ae053866b17be 0x10cc37c86fd0335 0x18941738beb0a22))) (q (q (w 0x10241fa83f30036 0x12aa0cdc475090a 0x1b4213842d0a9e 0x205423a84850036) (w 0x12ac2f585548867 0x28f45f782e717d6 0x10cc5ed84cf14ea 0x6c131813b0e7a)) (q (w 0x27f440a8475090a 0x9fa219c75100da 0x18943b68169059e 0xdf4204819b0f2e) (w 0x4ec03680070866 0x121440a80b304c6 0x1e5a09dc74f08ea 0x9ac0a6855b0ada)))) (q (q (q (w 0xb842ce86210bce 0x12141b7877d085e 0x66e23a806d0276 0x2dfc135855b1815) (w 0x25412b83cf05c2 0x11d424284870172 0x4ec003819b0e76 0x7641ab413b80da)) (q (w 0x1aaa0cdc26b1816 0x1d3a217c2d105ba 0x321209dc5bd0276 0x1cec2f383cf05c2) (w 0x114c310443388ae 0xf9a267c55b08a7 0xe7c19a8537088e 0x130c17b836f04c6))) (q (q (w 0x127c29685050a02 0xaf217bc2630c0e 0x4ec3a880b309fe 0x19a219ac475090e) (w 0x1446213842d1042 0x205c2ef85cb117d 0x11b4660854f8376 0x181c24f8481073e)) (q (w 0x12141b780b3004a 0x11d424388c50e82 0x2d4c4c445558e8e 0x1c642fc874b1042) (w 0x155425580db0ca2 0x21fc05b83350a22 0x186c003848105ee 0x6c3a8813b04c6))))) (q (q (q (q (w 0x1d04242837d090e 0x1cf423a806d118a 0x12141b78d2680db 0x11d43a482f782d2) (w 0x16f403680250276 0xcd61d384aa80db 0xbca10fc349043d 0x1cec0be83f906fa)) (q (w 0x12141b785050a02 0xbce23a84870e7a 0x144639b80bf0e75 0x181c24f84811421) (w 0x1d1c28884f109fe 0x11d4036848705e6 0x36c19a406d8276 0x21ac43d86308277))) (q (q (w 0x1d442fe806c85e7 0xa5e14b862c80db 0x3b63a3814101d9 0x26219ac1690ad1) (w 0x2334316455580fe 0x8ec12281d48bd7 0x752311c1bf0c33 0x45c089807101e6)) (q (w 0x5a46124113919a 0xd1419f81d48cc7 0x19962a68b74867f 0x1d0233ac1691a4d) (w 0x14bc22383cd07ce 0x1204303849f0986 0x12141b7839f0a5a 0x1b423a84a708ea)))) (q (q (q (w 0x130e2d78628879b 0x18ac2f08217117d 0x1a562d684651822 0x1772084c5270211) (w 0xbfc45f86190b96 0x16b4314862b081e 0x129c01c8c6085ff 0x45c11c88cc8d5f)) (q (w 0x119e23380730142 0x1106030839d0881 0x1c012808d0e75 0x235c39b408d879a) (w 0x1b0630784d48d73 0x102437483ab0cd1 0xb9c08186510c4a 0x121c24282c3017a))) (q (q (w 0x36c06c8475094e 0x1b40468cf90ffa 0x121c05982bc811b 0x2343a7852308ea) (w 0x40e1e687470e76 0xfaa15ec05d07d5 0x10043a0845f0a9e 0xa5c38184dd074a)) (q (w 0xdbc1cf852305fe 0x11d424384850166 0x2343a7873b004a 0x1b43a38475094e) (w 0xa5a046c103079a 0xf343a341038a46 0x153e16e8c2285ff 0x1b2e60582d10d55)))))) (q (q (q (q (w 0x2534079884d06d1 0x3cc288848681e7 0xcf42918125043e 0x1cfc3fe80d70daa) (w 0x98c1e6806d08ea 0x3ce01282ff011a 0xf3c0ee84090705 0x98c23a84850866)) (q (w 0x7761708a3d0c36 0xf36046806d1a01 0x3045bb86d703b9 0x36423a84a70072) (w 0x23407987fd079a 0x87c2f541dd80da 0x35c0ee874f09e2 0x224439b81410a46))) (q (q (w 0x3cc3fe82ff04ae 0x121c03683cd011a 0x24c09b406d88ea 0x1b60368750811b) (w 0x7fc466897103a9 0x4de103818c81e7 0x22620eecbdf0cd6 0x14cc161821f820a)) (q (w 0x26743a742c38a0e 0x1cec39f883d0586 0xb0e03680070166 0x121a17fc14d1711) (w 0x63a161c4750586 0xb0c01287470daa 0x20f2161c73b0e7e 0xb0e161873b000e)))) (q (q (w 0xf361278b6b12f5 0x21b2072c19701c9 0x982219c8bf067e 0x82c0c646d9828e) (w 0x6343508a368dcf 0x15ec105803b0dd7 0x11d42558bf90526 0x1c03683230a1a)) (q (w 0x1bd61bc8c2e8de3 0x10a42bd820b0dd5 0x1c1918643189a 0x1ff423a84a70072) (w 0x2b3c21946eb80da 0x10ce4048b571242 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,544992735355641897),(15,515044718053547161499015979150),(18,756671264831758421),(19,564567156693426008650593599645),(33,1035941177416278183),(34,7305658333200229924999),(42,123709958094993),(48,62871559003799854209179781),(54,567520080482197589),(59,918828891648401543),(69,68010157747887788702957702),(70,5841571674519511303467430418939912),(72,14905261980171605827628),(74,391858251249393671),(87,108312298430598),(88,118207835963539),(105,959367338091946117),(110,4058752127206894788649),(114,855785096552456327),(118,74961592161385315866746976),(119,140203034181686),(121,76472675432724834878128175),(129,1148557008301686965),(132,17114587340),(137,76472675441732034132869265),(143,8228238752157111845004),(155,10847144917140509089798),(156,1639370194458026028),(157,391858252457369607),(174,10773132750418941878293),(182,828761848849604741),(190,15089828512194930057237),(197,17531416839961858464342022),(199,8301904129064598577312),(205,2028401911310838193864330094723078),(211,13429792690594187280428),(212,125907236135081),(213,237713202851774116047855476780),(230,220455974060076),(232,8412562077158187901096),(238,88859811269309687924940806),(243,3837283095438648598535),(248,76472970675218802156044448),(250,1013428127551529110),(254,16980418756),(260,30239925592079),(269,1035950524204638342),(271,572025874367619093),(275,1783457341564592145),(279,1825617434191872281639170223775790),(282,69827377356839),(286,106115355779217),(291,7121289990348714803263),(292,12953534641),(293,139102180974737),(304,9334921797192467685536),(306,19345063877848428137775132),(307,17114579119),(323,38388006895679902000422967),(331,1148557008100360373),(335,136901613240372),(349,33539064520742),(350,7674750867053080813703),(351,319793510318530581),(352,16980344932),(353,4464580488033418608692),(357,981889732597473426),(377,1139540461922779293),(378,37478951172067865758367772),(379,9335083925128845369426),(380,106115221397649),(383,1067443828376248418),(385,869295895300382880),(407,8449491560012731351093),(409,1148524020201070752),(410,125907236200617),(415,12819292332),(421,628940642424331266672850813070),(458,125908376912005),(477,968384434159108228),(479,127008023109777),(480,999917878962151559),(483,55919571480725637013626965),(486,4665511347147453021144332090482857),(487,68726725025845),(508,224306412503116),(518,118761551700173),(520,15973589168),(523,990910129817329812),(533,140203034198116),(535,1819489987679658030),(536,38387453479846891496267846),(537,9334881264245931319444),(539,1013430876934627488),(544,2564896070910802830282478929205634608638599304),(553,68723503702052),(555,138550545694785),(563,42041298004426938713237873677122543752),(609,16980345005),(614,52232909922324),(615,4612176966316739493941),(617,101712879157288),(626,140200617967670),(648,98966516178965),(679,454899300049502253),(682,6494042131851214160008),(689,140199812579380),(693,1031432077814243388),(728,139103590523076),(734,1499262),(737,140203236507838),(757,139102986289309),(779,7711207437308577259537),(780,12483698857),(785,837762450564874376),(802,123709689569486),(804,213856219611140),(805,47834460635158),(806,216055242866692),(807,243207025469734916),(808,218254266122244),(809,5704671252),(810,213858904293420),(811,222652312633348),(812,3318039),(813,224851335888900),(814,9999917124),(817,1031427681043259561),(818,727940178971597763232290635782),(819,100611824279639),(820,2089062),(821,47832917008403),(824,3252501),(826,1139536612960936105),(827,3350805),(828,3186967),(830,3252503),(831,140200618278976),(832,3320765255823988736044),(833,3350807),(834,1012666387416795292665098059782),(838,3318049),(840,3219749),(841,3252517),(842,139101979877557),(844,3350821),(846,3252519),(848,3350823),(849,216057927548972),(850,106115288703030),(851,217707194990636),(852,14905230450026009223186),(853,222105241501740),(854,224854020571180),(855,232759024658543927256024277013),(857,213861052039244),(858,216060075294796),(859,222657145061452),(860,99515802632220),(861,563003834994483255),(863,37479061866046405432672284),(864,563001636575395866),(865,3350845),(867,4648867771589467684908),(869,67128042189046841967775577988491526150),(870,1139531116745236680),(872,3219781),(873,3252549),(874,12953329760),(876,9335065917328413089961),(878,3252551),(879,16912474220),(880,3318087),(882,218259904036963),(883,10847185470977632165894),(884,217709342736460),(885,36573843389496063555018807),(886,77077211823232327721869353),(887,3542180230654153293840),(888,299612925083645240790133170198),(889,3318097),(890,27203967239142594794635270),(894,3318111),(895,3984965149811403989012),(898,3837377668281373466665),(899,140202833862860),(900,959377234770149510),(901,1026930674324283433),(909,18135842856281024290144260),(910,33551454981417354465230854),(912,1031448024021803144),(913,1031425481885687956),(914,32946549349750620708782124),(915,2109620692289712716710386317246500),(916,14647138180724011745284),(919,8486529173794392449040),(920,454893802491289620),(921,8154420226473410658320),(943,238715522013962260),(966,1842001388075270148),(979,441397847418920998),(983,3837314625581896466439),(1018,463922444504809545),(1019,463924093772251215),(1020,6936804533563372576901),(1021,69827377741886),(1022,51682885672982),(1023,8255086660),(1024,68726725189700),(1025,69825297276990),(1026,463922444504735766),(1030,123710025089228),(1031,51682885394454),(1032,959353042293014660),(1033,34088551882774),(1034,5839167508),(1036,869294245496037512),(1037,972894630990479493),(1038,968391031363379333),(1039,12953575596),(1040,495453140528439366),(1041,119305065365576),(1042,119305065463880),(1043,51682885673030),(1044,9408695258289840373902),(1045,16980418780),(1046,192970331111500),(1047,1013431976714764489),(1048,139102986444981),(1049,140200551858348),(1050,468429892288585764),(1051,101709120978984),(1052,572017632124526614),(1054,101716972797992),(1055,1013428677710029001),(1056,999917878962102407),(1057,572008834085085206),(1058,136903694655657),(1059,8412724170455587283040),(1060,32989040255012),(1061,387322213545590788),(1063,8117540287063462060180),(1064,869298094323605664),(1065,1013430876934578336),(1066,30240126828564),(1067,139103590645948),(1068,959370087072440467),(1069,959366236432547972),(1070,572008835561603134),(1071,468429891147554852),(1072,139102919237789),(1073,1139529467276009620),(1074,121510330744989),(1075,972890232944377992),(1076,139102986543292),(1078,7010591510958125162646),(1079,869295894495002760),(1080,139102985756733),(1081,47834460618772),(1082,69825498669118),(1083,139104194699472),(1084,9335065933273479381197),(1086,382843355748802580),(1088,1144045712428294318),(1089,130855844028613),(1090,8302007725051375820960),(1091,130855843930281),(1092,463926292795432998),(1093,139102180974761),(1094,572008835561537558),(1095,869295894495019144),(1096,382841706011574301),(1097,69827377405981),(1098,117110136283270),(1099,32989040254996),(1100,8523849788),(1101,17046675516),(1102,571992890495336480),(1103,571992890495352870),(1104,69827377504309),(1105,125908377215140),(1106,972894631259349128),(1107,8389099571),(1108,45633759518740),(1110,572010484829143110),(1111,4095636601008770613294),(1112,887266306565939270),(1113,38387195238940657437827113),(1114,292763116058705949),(1115,436900845800923153),(1116,109960826789897),(1117,3320765255821304053764),(1118,2140029502323630850052),(1119,139100905971886),(1120,1067421839351357493),(1121,30226466255621554296102916),(1122,55531042127945),(1123,572010484829167686),(1124,139102919516317),(1125,34088551882790),(1126,139100905914525),(1127,139103053660317),(1128,3837386693623106936873),(1129,486445941139349572),(1130,103916332499109),(1132,846777897163399315),(1133,3837377660034230853670),(1134,571992890495377446),(1135,46734747541533),(1136,130855843389565),(1137,69822679752751),(1138,16912433260),(1139,97311141625888),(1141,869295895434494109),(1142,12953329692),(1143,15973613741),(1144,1135037963283595468),(1145,106115221553309),(1146,14026547232),(1147,8523849836),(1148,55531042054164),(1149,46732801245204),(1150,1135037963283333292),(1151,8191210155471317213334),(1152,67103352950434537419497510),(1153,201764276387884),(1154,68727664648261),(1155,1040433780048076967),(1156,53331213156369),(1157,3837386668333064380454),(1158,68726725189652),(1159,8389492787),(1160,563007134804615245),(1161,106115557138606),(1162,103915996954781),(1163,8389287996),(1164,68725181546556),(1165,122060556427421),(1166,140202498285725),(1167,16980418724),(1168,101167217877140),(1169,108307600261140),(1170,69825297104947),(1171,30240126844950),(1172,391851654179504150),(1173,69825498636320),(1174,68723503702036),(1175,7674624745369370738828),(1176,117110270566547),(1177,47834460495901),(1178,8117553784115428565140),(1179,562996686222671901),(1180,292766963879641105),(1181,4649007398023202455628),(1182,67626274054214),(1183,8302025743298780012704),(1184,486445941139071012),(1185,1013431976714764495),(1186,4058752127208035762198),(1187,1139516820946346144),(1188,7674638264415596716168),(1189,106115691372716),(1190,106115557081245),(1191,12684599418),(1192,9335065929974206242976),(1193,38387490413869084560539692),(1194,3837386689776091471910),(1195,1013428676904648840),(1196,136904298799288),(1197,106115557138609),(1198,16980082797),(1199,106115490054304),(1200,1013431976446255264),(1201,1013428677844271264),(1202,1013428677844263072),(1203,8302021240249377882269),(1204,106115490054289),(1207,104466222637213),(1208,8117414171977224265876),(1209,1035937876733272169),(1210,16980418748),(1211,463918595878494230),(1212,1031445275242733716),(1213,130856984846512),(1214,3837283095438514528273),(1215,106115154485408),(1216,4058752127208035786790),(1217,8191210148874247389329),(1218,7674750854956036792455),(1219,495453140528439334),(1220,544992186539229222),(1221,1148541614803321039),(1222,8781650092015966797969),(1223,1013428676904665224),(1224,1013416031379914924),(1225,1139534415078695060),(1226,15369609417),(1227,139101174472878),(1228,69827377872958),(1229,8523409190730717003911),(1231,120960574455877),(1232,9335079425378516115624),(1233,563009334029361188),(1234,1032246),(1235,56826302738915410263580740),(1236,31131979875570177766735876),(1237,495452590638030889),(1238,118209647976595),(1240,25994192765705135744663556),(1241,59929088598036),(1244,69825498669088),(1247,45633893752854),(1248,3837386691973973729321),(1249,3837386693623241170985),(1250,990910679572979869),(1251,1139529467276402889),(1252,122609976590540),(1253,247725470047715335),(1254,1148524020469465248),(1256,4648867771589669011500),(1258,8389099579),(1259,8389091357),(1260,69827176046639),(1261,129756332163183),(1262,1148524020469465245),(1263,4575283472122610548780),(1264,4575283472122811891756),(1265,4575283472122610548785),(1266,167679415926828),(1267,2361444477154332344336),(1268,3320778767723590647824),(1269,69822948237350),(1270,391858252256043027),(1271,25390246441303524251942918),(1272,959372835784401053),(1273,3837386676580274069545),(1275,247725470584791078),(1276,8389009453),(1277,563007134804648013),(1278,8389140539),(1279,468430992672219143),(1280,572025878461669447),(1281,486445941273698340),(1282,3837386691975651647561),(1283,3837386691975785865248),(1285,572013781216305199),(1287,486445941273698372),(1289,139104127295679),(1290,69825297129531),(1291,544992186538844167),(1292,905332389907144840),(1293,572024229194244175),(1294,3837359659931050475552),(1296,468429892288651341),(1297,1783486482179801134),(1299,572024229395554366),(1300,69826370846779),(1301,76170591758970140203647124),(1302,139100704645294),(1303,16980025517),(1304,68725181653069),(1305,4021840617514677665836),(1306,4021840617514677665853),(1308,2535603283518743661385304829476870),(1309,1139521219596877969),(1310,8389353532),(1311,1819489987478298665),(1312,571992890025566240),(1313,53331481927712),(1314,12684615805),(1315,292764215503298592),(1316,562985691509088288),(1317,6107603012),(1318,468430992873914404),(1319,68727664681037),(1320,106115624304785),(1321,463926292258414633),(1322,14631444681),(1323,572025878461554743),(1324,1067410293070143556),(1326,68727664549917),(1327,1824027674583752780),(1328,1783495277937418316),(1329,572024777003687974),(1330,436900846203641888),(1331,69827377504285),(1332,139101979713693),(1333,53331481591825),(1334,139103590547632),(1335,55617265986634759698817092),(1336,981902929958609095),(1337,562985691710226461),(1338,8389492827),(1339,118207634522244),(1340,972891882211819653),(1341,68916741666351189388239046),(1342,972894630655205523),(1343,3837386668332997222436),(1344,16979435581),(1345,69827377872990),(1346,1148556458747240655),(1347,66498484090639526938181777),(1348,16980287693),(1349,936844940499099788),(1350,562985690770808864),(1351,490950090522533970),(1352,31435871794158843363450912),(1353,4612154448320548937801),(1354,1067478469435760772),(1355,3837386682078973206596),(1356,12027664488512367419431),(1357,32946918275626545650696196),(1358,269901154846019095143719149629),(1359,490950090522583125),(1360,68726255427661),(1361,569507430690105025281710424198),(1362,463906499438460975),(1363,463901001544548359),(1364,468430992672694351),(1365,1765480330611507246),(1366,7674638256168252850309),(1367,10773389459995748507652),(1368,4021840609816753848364),(1369,136903493492920),(1370,53332622712861),(1371,8302034751047723458720),(1372,1013428677307343008),(1374,125908041703600),(1375,1067410293204492356),(1376,4464575992129231691817),(1377,30225949719762040749342724),(1378,62870636653085369849487496),(1379,3732416484562157569832648654241855),(1380,15369412781),(1381,10219933115482406223945),(1382,463922444504834121),(1384,4575283472122610548773),(1385,3837386693624247951396),(1386,1031445275444158665),(1387,1031448024491663561),(1388,1013430876867567764),(1389,129757473218736),(1390,68723839180832),(1391,1013431976446206112),(1392,1013431976379097248),(1393,4686035998557220560949),(1394,120960776315013),(1395,463901001544704022),(1396,572010484829003805),(1397,140202632265903),(1398,1013431976714756297),(1399,8117540287063193264261),(1400,1013431976714305681),(1401,549493036112338997),(1402,1031432078888337540),(1403,1139540462862344349),(1404,139102986444957),(1405,1031443076219478164),(1406,140203706294462),(1407,17114456254),(1408,626466576952123676612821041328),(1409,571992890830938160),(1410,1121502422705283220),(1411,571992890830938144),(1412,1139547610023633044),(1413,118761551667348),(1414,292768063391268881),(1415,8302034753246813757597),(1416,1148541614534819985),(1417,1013430876934611104),(1418,1013431976714764445),(1419,1139540463466258613),(1420,4686035998007800373303),(1421,1139528917520589001),(1422,562980193548083220),(1423,10805321822),(1424,14026547294),(1425,123709488177287),(1426,15052998077193086713934),(1427,129756332302505),(1428,1139516820744904864),(1429,292766964349378577),(1430,8302025743848535875744),(1431,1139534415481462938),(1432,1148541614803345562),(1433,140201759989950),(1434,8302034751047790600349),(1435,571992890495352854),(1436,1787976332609732614),(1437,7563957791726800871560),(1438,139103590326429),(1439,140201625723056),(1440,2597141),(1441,81917643251765),(1442,1031442526463713481),(1444,129756265054383),(1445,8523368653936427344008),(1446,436884902144081949),(1447,9408911464059450671280),(1450,1139534415280120004),(1451,846777347407683732),(1452,1031424932129874068),(1453,1031443625974988949),(1454,562985691710398496),(1455,423386197419933718),(1456,1148517422460141725),(1457,1148517422661345425),(1458,2089249138005804045390101610545156),(1459,1031430430090764457),(1460,1040432680737775752),(1462,125359158239381),(1463,38386715538020300621275180),(1464,887308094182588581),(1465,1062975418825867432),(1467,1842018980395655174),(1468,139102986428590),(1469,68727664451629),(1470,16617114660564635238629881849370001412),(1471,68723033915437),(1472,391858251249369095),(1473,12027736547755672788998),(1474,4685909891719199383574),(1475,572010484829167638),(1477,1031442526463664276),(1478,4021858626415561875526),(1479,140200484135007),(1480,1067469673342738564),(1481,572025879535558743),(1483,55617265986644105547653193),(1484,1139536614571647133),(1485,1148524019664003133),(1486,139102516641949),(1487,7674633757517434462344),(1488,572011034853392434),(1489,1013430876733251744),(1490,139103590580424),(1491,139103322087600),(1492,139103590424733),(1494,139101979811997),(1495,544996034964398118),(1496,544994935452770340),(1497,1035953266741813289),(1498,139102516584605),(1499,31435871794153345201283110),(1502,463926290647785513),(1503,1783494729120989230),(1504,454892702778163205),(1505,55531176370249),(1506,2990417),(1507,139101979844796),(1508,3800484190580187258921),(1510,4058752127208774099017),(1511,4058752127208975425609),(1512,66498779058369929702613062),(1513,139102986346669),(1514,139103322218702),(1515,1013431976714739913),(1516,1013427027637182621),(1519,47832447107091),(1520,563017029335531597),(1521,1918587496001439842308),(1524,53331213131793),(1525,26296165952668867930267652),(1526,1013431975707672733),(1527,68727664549933),(1528,10256777048639016419346),(1529,999917878961578119),(1530,69826371084375),(1531,8302034716959037333646),(1534,38386900045993434027507756),(1535,4464566973385440542788),(1536,30829305680793252013326340),(1537,8486529194685113376822),(1538,2039862),(1541,247606143699950350403966746630),(1542,572017631654699070),(1543,572017632325853246),(1546,14905261978522136944672),(1547,3837359664329499680836),(1548,454892702778335252),(1549,8781690619463803961513),(1550,572004986935435337),(1552,864795044384989340),(1555,1918587497101152796676),(1556,1783478785128718412),(1558,562996686692458525),(1561,572025878663061566),(1562,963883583378350217),(1563,30830929165428868883472390),(1564,4095641109555126394930),(1565,463904850171043881),(1566,3837386668332997222408),(1568,27204041026120537960800260),(1569,3800484172986658979881),(1570,30830486416546749686530052),(1571,4095636594410358423596),(1572,1062975418221822120),(1573,423386199232012307),(1574,572008833883758630),(1575,38387232159450402621153321),(1576,299612623073587295913683378214),(1577,468429893160902701),(1578,4685936917166730846270),(1579,31131795439656287464644612),(1580,38387232159441056772317225),(1581,31435871762645741338026025),(1582,161082346160172),(1583,1004372540053184550),(1585,1013427027637223560),(1586,69827377856572),(1587,454896551270432809),(1588,69825498636368),(1589,5839167556),(1590,3837377684774920200197),(1591,454910297112125460),(1592,68723436593188),(1593,572024229798355023),(1594,8302003224201131196573),(1595,55531444805705),(1596,572013783632502857),(1597,3837377666631099293704),(1598,3837377684775725506565),(1599,4464575992130506661895),(1600,143617668984422448746939432964),(1601,68726724976693),(1603,1819524072808636460),(1604,4685972948712528855103),(1605,982955826473883111824445194263),(1606,563017029469773901),(1608,1139540463197888669),(1609,31435871731112846626840617),(1610,554003234286264358),(1612,240189082819664412155060797484),(1613,14647106637931078631428),(1614,468430991934283783),(1615,468430992672546863),(1616,2398355985748178935849),(1617,436884902143926289),(1618,46733606690845),(1619,14647097629632178044934),(1624,468412297619251205),(1625,292768063861006357),(1627,463918595878076423),(1631,572025877991931983),(1633,807167736690847856388574085126),(1635,563017030409134125),(1637,123710025187532),(1639,123709890871453),(1640,105011884302446),(1642,626472621581253276056335949981),(1644,117270416639039205540323372),(1645,68726725025851),(1647,572024230267854903),(1649,2576009637333004807194080471728132),(1653,980486899120903332527761449013),(1654,15053115190025522962517),(1656,9334921800490532733085),(1657,454899300049461268),(1658,869298094524956832),(1660,2089014),(1661,1013428676904665284),(1662,1819484489450373164),(1663,69825297096763),(1665,1148541615004565708),(1671,69277554573364),(1672,31434395847454166983286789),(1673,3763586205431351590988),(1674,468400752277233669),(1676,4021858607171692167176),(1678,21103259213192929372145870189560504326),(1679,9335079443514820132892),(1680,46734747279365),(1683,139103590449316),(1686,17282053211673979174780475922614108164),(1688,243207025671061508),(1689,28412966863737468869582852),(1698,382836208453361669),(1703,2535548814157015136179504292085764)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751536,get4 s2751536 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751536 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c2f780a70d51 0x6c46189fd11ee 0x2aba354c6b70c1a 0x15342b0855d0032) (w 0x11d435487490e96 0x3234286850b000e 0xb0c67686990c1a 0x943008b5900da)) (q (w 0x1d2a354c73d102a 0x1cf430086a912ee 0x38400746a988ea 0x10ce219874e81c3) (w 0x94354873d078e 0x1d2c50b86648d53 0x1c67686a10e92 0x18045ac84a500da))) (q (q (w 0x10cc012873d0d52 0x1996012873d078e 0x33b432d84751a41 0x1bc406d83230cd6) (w 0x205403682c30cca 0xdf433a87488d43 0xdbc00d865b07f2 0x142c0128475090a)) (q (w 0x36c191866b0a1a 0x1bc4350874f00da 0x199640a86650586 0x199633280b31029) (w 0x18343fd83251471 0x11d42538039142a 0x16fa33ac06d0ffa 0x29433a46a1841e)))) (q (q (q (w 0x19d63fe84750912 0x11d424480b30865 0x19d4012873d078e 0x129a1e3c2c30cca) (w 0xf1c3fe8475057e 0x199437588150cca 0x144215fc73b0586 0x3b6131848101da)) (q (w 0x2662161c1e504d5 0x117c2a343c7990e 0xcfc47f81d48867 0x19d612788f28ccb) (w 0x50447546a98e6e 0x115c3a387370e7e 0x183430d850704c6 0x11d415f806d11be))) (q (q (w 0xa8422b873e8de3 0x1b430d860d0de2 0x3b222bc2bf04c6 0x127c40a851109e2) (w 0x1d1c27f82630c0e 0xafc3a7806d0a0e 0x96012873d08ae 0x1ff2076c2c10e9d)) (q (w 0x11d424380250d5e 0x116c2e74025857e 0x824046835a88af 0x1b2a046c32311c6) (w 0x190a0cdc19b05ba 0x1442357c8cb0dce 0x66a373c48119aa 0x23612b8323011a))))) (q (q (q (q (w 0x1d1c39f86e70e9d 0xdf42058405011a 0x33b437a83f900ae 0x13fc283850b0a1a) (w 0x98c0038607093e 0x5f405f848500da 0x197c328868b0cae 0x2e404a80c10c92)) (q (w 0xafc0128475090e 0x22641938cea800f 0x106c200408d8ff6 0xc342908519023e) (w 0x1d3c37384f11922 0x2cc3a3873f0a22 0xfe42a68ba0823f 0x10842028b830706))) (q (q (w 0x3474046811f0a5e 0x1b8c00388270dd6 0x3040be86510dae 0x127c24284870172) (w 0x25412b82630c0e 0x9415f806d08ea 0x9619386a6800f 0x1b61538147031d)) (q (w 0x992046c0070e99 0x5f6107811f83d2 0x24220c7c5f70119 0x1484219419b8266) (w 0x102e46287bc857f 0x100220dc5cd0bb9 0x149c323468b8a4e 0x1bae20383d68dcf)))) (q (q (q (w 0x1fd2378c2150251 0x2e442b346f789fe 0x1d0423a8c6e8df3 0x1bee13e80b30e92) (w 0x3112380cad30e95 0x53438047038076 0x23437d87410be6 0xac5c846fb8e92)) (q (w 0x1c8c015c5690ace 0x201e240870182d2 0x1bea015c02b04f9 0x2344ac86fb900e) (w 0x177c1f28818900f 0x1cfc127884511fa 0x141c5c985b714ae 0x63c39e808d0df6))) (q (q (w 0x63e40387470e9e 0x63c404c5f10ea1 0xc4c13d418f811a 0x202e0598ae90e6e) (w 0x1ae41db845b0579 0x218413d839d0802 0x1cdc18987f914d2 0x214215ec48115d2)) (q (w 0xaf439f8307163e 0x1d1c0c788090a0e 0x63e403808d0df6 0x121a15ec2ff0c55) (w 0x63c23a87230166 0x7cc1b6418f8e76 0x1d3217fc1471322 0x63e003818f0556)))))) (q (q (q (q (q (w 0x1cea35cc4f11629 0x1434253418f831e 0x8ec4bd46fb8756 0xe242b647238b96) (w 0xd0c30c47f98b52 0x1c061558700900f 0x205e1b28a130c55 0xaac39f824f060e)) (q (w 0xc242e588fc9033 0xf8c2b24309929a 0x95c59b43e38bc2 0xfc421a83c8904f) (w 0x16dc2c343ed87da 0x20ee1d388ba886b 0x1152426c01d10f9 0x109c38148618266))) (q (q (w 0x11d425587fd0522 0x1c0e28387f48957 0x2742123c2cf048d 0x330c297486b840e) (w 0x21f6450873e90f7 0x12fc429487f831e 0x21fe43f875090a7 0x21fe43f85f10119)) (q (w 0xfaa455c4bf15bd 0x1d3a45dc047073e 0x3d4088487f90fe 0x23a634e8c2891af) (w 0x95c49b88f30e6d 0x93c15685f70e7a 0x1d3c046887f031e 0x23ae0c488bc90ff)))) (q (q (q (w 0x27a21ac39f0869 0x1bec35748ff8102 0x63c0d1847507f2 0x1abe635837d10ea) (w 0x1aba37dcc5d02bd 0x195c34f8b770646 0x1abe0c780b90182 0x242233c4f908cd)) (q (w 0x18645a44091863a 0x169c4ba8301119a 0x13e615086d88603 0x1cf235fc1e10d7d) (w 0x1da36cc5f7104e 0x18b40458111062a 0xafc578840101ea 0x1d1c39b84f10282))) (q (q (w 0x36c5bb83f90806 0x2fc05986d901ae 0x1cf4285850d09fe 0x63c283887f0bee) (w 0x2b343a54077811a 0x22e04680770be6 0x50404588530e81 0x21fc3a3873709e2)) (q (w 0x22e0c780bf011a 0x44618088cf1055 0x2e1c06d86af0e92 0x21fc39b85f70e7a) (w 0x1dc0c780bf011a 0x2e9c1ce40778116 0xf9c0dc81bb123e 0x22e236898f14f2))))) (q (q (q (q (w 0x17c43a880771029 0x237c39b41b9811a 0x19d40c786af88ea 0x181c0d184d30e7e) (w 0x54e0a98ce2831f 0x2ef42888ba90e91 0x19d61318739102a 0x19d236cc0db196d)) (q (w 0x17cc3a54675831e 0x19d639f867510a7 0x301243fc45112f9 0x5542af46758cea) (w 0xb3c4ba49098a9a 0xc1c4ba89a092d7 0x19d40c7873b0552 0x265c51d418f8e7e))) (q (q (w 0x25b640f83688ceb 0x15942b3830b16e1 0x1bfa4cec5a712ea 0x161a37fc27110e2) (w 0x1945cf48718b8a 0x11d446f86a89343 0x163430384d30e72 0x1cea354c18f10a6)) (q (w 0x163439c86a91032 0x1d220c7c18f10a6 0xaa415686a9933a 0xc2c1838b709033) (w 0x169c4ba85650ace 0xf8a4cec1a30e92 0x13043a485a7049e 0x182c296849f0902)))) (q (q (q (w 0x63c40c899d0e72 0x13061e58ba487c7 0x1d2440c860b104a 0x181c240818f07c6) (w 0x17142ef418f8e7e 0xe5c1858bc687c7 0x15942b3802d16e2 0x63c04648198b4e)) (q (w 0x267606d84a8811b 0x15a20c7c18f0e99 0xe5a1c7c38f02e2 0x26d60b889af978e) (w 0x1aa24dbc5c50801 0x1762354c7390b2e 0x207c32185af0b6e 0xc3409f83690636))) (q (q (w 0x11d428388df0e6e 0x207c4cb83689377 0x11b44bd888b0b8e 0x93c4dd87470daa) (w 0x26f6185881e9377 0x1d2c3a089bb0d51 0x1aa6046818f04c6 0x1aa44ddc5f90ea1)) (q (w 0x2ddc37146a98e96 0x21ee23a848710f6 0x273e3b985970fb5 0x25d44e8c5970e91) (w 0x165c3b549d38e72 0x274c04649f58f0a 0x171c2ec49d3831e 0x27d44cb85a70492))))))) (q (q (q (q (q (q (w 0x2344e982fb060e 0x20c24e9c6a9031e 0x25ec2e2840109ba 0x1d044958747174e) (w 0x1cec12788510256 0x1cea428c9d30d52 0x1aa442889d3860e 0x186c3548d0f0e96)) (q (w 0x159418389b48d53 0x1dd42d388190ace 0x5ac4d785649033 0x12043a4891f0b4e) (w 0xf2c2cc85951032 0x169c3a4416b8902 0x93c4cb85c70bb2 0x165440c816b0e96))) (q (q (w 0x120435483cb0b32 0x1d22046c18f011a 0x1c2c4816b92ea 0x225a046c08d031e) (w 0xc34357418f817e 0x234183873b011a 0x1aa62368a6c811b 0x1c42a855910e5)) (q (w 0x1abe2e3897a8ab3 0x20662ec85c7132d 0x159c62481f312e9 0x165c3d481f38b4e) (w 0x23439f48518346 0x21c61da8870811b 0xf8a2d8c3890b61 0x17cc3a643e388b6)))) (q (q (q (w 0x26be1a181d490e7 0x26d62d781ef0bb1 0x24224a4c2411291 0x163450149098b1a) (w 0x280e1918c3a93eb 0x175a504c73d0e96 0x28240464a0d8b9a 0x1cec43985f71012)) (q (w 0x7b42f048738e9a 0x10020f6cc490ace 0x5e421a4a09941a 0x21ce4398738886b) (w 0x4a2419c3431065 0x237c3b04a0d867e 0x284e29085409423 0x112c29a4a1f88b2))) (q (q (w 0x28de32b842e944b 0x9aa51cc2c7062d 0x12c0da4a3b829e 0x23462c688d094b7) (w 0x30f2534c14118e9 0xa841304a6d8b22 0x2abe2cb81b084c3 0x242a354c6a91601)) (q (w 0x140ee490b830e 0x28a61938a2883bb 0x2362233c06508cd 0x34413d48d98626) (w 0x12ec3054abb8626 0x2b3e2c58bce959b 0xc22569c2ed1859 0xd0c5164309861a))))) (q (q (q (q (w 0x287c406854095bf 0x13743138a08943f 0x169c58b4a09943e 0x13742a04a1f92b2) (w 0x22cc4294b018a32 0x5a448f4b158e8e 0xa96152873c962f 0x1ae421b89511019)) (q (w 0x282259bc4f10282 0x25643a34a0988da 0x201c3234b478e82 0x17aa403c5c9167e) (w 0x263412a4b5184ce 0x9561da83e311de 0x199619f89830cc9 0xb32477c8330c8d))) (q (q (w 0x84c0ce42cd81f2 0x1cda0cec87107c6 0x2ba439b48718262 0x2ba60988b069307) (w 0x1ce43a88b150e79 0x17c43a685f7011a 0x135c3234b158e9a 0x1a542ec84fb042a)) (q (w 0x172c59e882b0b4e 0x1d2227dc975117e 0xaf413f4b53918a 0xaf450488be857b) (w 0x2f0c3a088250d2a 0x1d243a5858d0a9a 0x205405987390be6 0xaf64398b150a5a)))) (q (q (q (w 0x1d0234ac1410a8d 0x2c5424084c1143e 0x1e0215ec2bd10e6 0x1d8a260c75b017e) (w 0xd2a439c787017e 0xaf43a6434b8de2 0x1bc623889a0857b 0x11024d0c13306b1)) (q (w 0x11c409e806508ce 0x88c4d0872b0883 0x15bc552842f1606 0x2cc240849f0b36) (w 0x1dc19185110346 0x2ddc3868257057a 0x36c39d80c10cae 0x1cf40468b87014a))) (q (q (w 0x1d1c40485f7102a 0x162c42940778e82 0x1d2403b81b908cf 0xaf4088808d057a) (w 0x2cda03bc8150a22 0x1d02088c511097e 0x2340dc811108ce 0xb0440a8077057a)) (q (w 0x2054288807709e2 0x1d1c405875080ef 0x2342f888150556 0x2d1a088c2bd00ee) (w 0x44403b82ab0a5a 0x162c0dc42c1857a 0x1c04046874b0e92 0x4442f989590902)))))) (q (q (q (q (q (w 0xb0415e80770556 0x22fc13d40778e9a 0x6e638587708223 0x2ecc3ba85890eed) (w 0xb062c8874a857b 0x274439c44678e72 0x6e42ca87748b37 0x166c00341b98e16)) (q (w 0xe443d459b80ee 0x141c45684750952 0x10d4321470188ea 0x1c2e28388ad189a) (w 0x175a386cb010801 0x25d423688bf0b96 0x151227dc5a709f6 0x2cb2405c4dd0a32))) (q (q (w 0xc8c385445988b2 0x15941b78c6a90f7 0x166e2cd89a18b4e 0x13624e8c5a716e5) (w 0x16243f64a0981f2 0x16243c34a1f8fce 0x9442204b018f0a 0xd6c09984418e5e)) (q (w 0x2444658c010402 0x2e4060854f0cae 0x25412b80b310e6 0x1e643dd87dd0ab2) (w 0x120424f85950b12 0x2c042cd81a308ea 0x1cbe03b808d000e 0x78c20280930881)))) (q (q (q (w 0x9ac02b8ac303b2 0x10bc32f848500f6 0x195c324866d0d96 0x2cc05c80c10ca2) (w 0x95c3dc8815154a 0x28442c787f7012a 0x1cbc3f187db0f2e 0x11d4240849f0bfa)) (q (w 0x2c0450f859b0346 0x1dc04680071376 0x1ee42387dc80af 0x1c049c5890e95) (w 0x1a543b041e380ee 0x1ee4499846d1a3e 0x148c0f187e30b1e 0x2c0402b852d143e))) (q (q (w 0x15e03b80071376 0x82c5fa8c0d1649 0x19ac0608b771802 0xc8c46e8559012a) (w 0x15bc23a87010f2a 0x1e0a0f1c0070b2a 0x1e5a217c77d10f6 0x10bc0f187db10f6)) (q (w 0x166c0d1860108ea 0x78e03b808d00ae 0x3004278814101e5 0x19ac05980c10a22) (w 0xc8c46e8559012a 0x166c0d184750e7a 0x11b44458077011a 0x78c2b787410b36))))) (q (q (q (q (w 0x15c30080070b2a 0x24c3a4873b00ee 0x26843a48077000e 0x88c47a85e080af) (w 0x15c4253409586ba 0x24e049874881e7 0x78e03b80071376 0x1d1c23a887b0e79)) (q (w 0x78e300808d03c6 0x78c03b8093000d 0x15c23a82f683c7 0x18b20f1c59b03c6) (w 0x180404942f7917e 0x1eea217c077000e 0x1f8a220c5950b12 0x110622087b90b1e))) (q (q (w 0x156617b823b0d5d 0x1cdc1f182231965 0x137427684f10802 0xc8c2ca87410ab2) (w 0x20544dd873d0e92 0x78c02b859b000e 0x24c03b842f011a 0x306a046c077000e)) (q (w 0x74c2e38b69186a 0x15c58b808c83c7 0x55437f40578b36 0x9c40ad871a811b) (w 0x2dcc42b442f99e6 0x13cc20045718b4e 0x324431459b89c2 0x19b627b8af68cbf)))) (q (q (q (w 0x1d42357c5c70bbd 0x2e7439b46cb9256 0x1c0633385328dff 0x2902397c6010e79) (w 0x8540ea4797844a 0xc941a8842e842b 0xb4c17186aa885f 0x11ec30984d48f77)) (q (w 0xba435548478a16 0xdec42f485785ae 0x1caa42fc15b1782 0x1cda439caf1025a) (w 0x964136488b85be 0x10d621a88389267 0x10024d0c2fb0491 0x202c2a58437081a))) (q (q (w 0x10de167862c881b 0x202e16f873709ee 0xc8c283880310f5 0x1cfc16f86fe9423) (w 0x225c02b8743059e 0x225a37fc73b0e5e 0x100250fc73b086e 0x13a450f495192a2)) (q (w 0x287e39780570e86 0x100422385c5110d 0x18b427084f30a5e 0x1d1c28380570e86) (w 0x1d04228852e910f 0x25a43a4872b1146 0x221c39c82b30e62 0x15c3a182830a0e)))))))) (q (q (q (q (q (q (q (w 0xb3c42a814d0dfe 0x1cec50f8747112e 0x1c2a37fc9bb0e5e 0x12b2385c5071006) (w 0x287e06d82910076 0x17aa37fc5f30dfd 0x30d42c345eb89ee 0x10cc2ea85d1037e)) (q (w 0x8c40db4ac38a8e 0x2c061c8840095ef 0xf7c1ee83731075 0x2c564cf83da9077) (w 0x20e439484291445 0x13dc57c4a23895a 0x12a41078802964b 0x246a41cca231072))) (q (q (w 0xe9c58a491b89ee 0x1ba432d87290062 0x1464200840307f2 0x12a2394c4ff0a42) (w 0x4ac4394a2388f6 0x11ec699883890e7 0x179450d48398a16 0x14341d08c1d17a2)) (q (w 0x238c0d2818c8743 0x31416f8cb304d6 0x1924326866f0d36 0x63646e832304ae) (w 0x63400c880b04d5 0x95c41380db01b2 0x1bfc2b786010e7a 0x63639d80570e86)))) (q (q (q (w 0x151c45c84471075 0x1d0c274872915e2 0x20e41d083cb00ae 0x2ec05a85990e92) (w 0x13e439b87390ae2 0x2cc2b78283164a 0x1d0c274873b0dfe 0x2b0a1d0c14700ae)) (q (w 0xdac01682b3120e 0xc2c2ea8a95103e 0x18a4415849b01f2 0x11a420084d90c5a) (w 0x13a40a382bf0a8e 0x10042d68628805b 0xe8401685190ae3 0x63439f8147057e))) (q (q (w 0x1bfc059849f0796 0x1d3402b874309d2 0xb44c98740805b 0x1d1c3a886ff0166) (w 0x312016c0570e86 0x9aa0c6c6490cde 0x1d221d0c18d0032 0x19be0a681551146)) (q (w 0x44a394c47d1895 0x218c39b4113827a 0x1ba241cc7430166 0x3fc2268449108e) (w 0x2ec32885330a5e 0x127c1e584c71072 0x287c394852d00ae 0x188a41cc2570a0e))))) (q (q (q (q (w 0x5342ef858707c2 0x265c13589070b8e 0x221c167830b05f6 0x2c7c1b34623849e) (w 0xacc337826b059e 0xc8c39f86230e72 0x20e43a0870b0636 0x141c300873d04ae)) (q (w 0x1d0c37f802d0a5a 0xb639d875100ae 0x634698847d0951 0xb62f9802c8c47) (w 0x19be194817b1195 0xb237fcb4d0e6d 0x1f404d470b8bf2 0x20e606d89ca8137))) (q (q (w 0x267a41dc94118cd 0x23604687050166 0x218e05a80bb0cad 0x215a443c39916a9) (w 0x95c633486390c6 0x250605d8bc091bb 0x20a24e5c4e10929 0x95c573482980fe)) (q (w 0x1004270862c9437 0x2b0e2e585c9132e 0xcf456181090c8d 0x13842004ac39512) (w 0x18b407c831695cf 0x138418bc4d90986 0x99c2f58aff0802 0x18aa58aca890212)))) (q (q (q (w 0x10042d785c9136a 0x2de41a184e103aa 0x2b0c0848267162a 0x2ec258fca8904c6) (w 0x17a42534b2d82aa 0x1704342871e966f 0x2d1e2c98c5a8d0b 0xc1c12782a7102d)) (q (w 0x2d665618750902f 0x10041a1c34315fd 0xd0c0ea4b69945a 0x42414b82670b36) (w 0x2dae5448343945e 0x12525b8c34916f1 0x2a563148ae5152a 0x1a9c4f3804d0ca1))) (q (q (w 0x20e433781df064e 0x242446581b317be 0x95c0c18c430b1a 0x1144298404d82aa) (w 0x214a298c72b025e 0xd343a88749009a 0x1360f98c050e72 0x95c4848a8118cd)) (q (w 0x1f0644487c09503 0x169c415848d0ac9 0x18263048a94891b 0x182a19fcbd3067d) (w 0x123c5824a958552 0x1cfc1838a950c5a 0x1f6c59687dc891f 0x1f7e3c187df0ee6)))))) (q (q (q (q (q (w 0x23254ac4370119 0x236274843709d2 0x103627483610819 0xbec4cb82490835) (w 0x10de04687488837 0x99a582c4e91055 0x1b5415f4b2d8a56 0x2dd6274883096e7)) (q (w 0x40e27481030ea1 0x18b25bcc1a50e4d 0x11ec3fa4b87932e 0x2e4619e8afe9713) (w 0x2d261278b49132d 0xf1430281950b0d 0x2cc24d83990012 0xff431682cf04da))) (q (q (w 0x11a42ee419589d2 0x25ec0ca84010b5a 0x2b3c3a04195849e 0x171c30243998e96) (w 0x2e1c24f8257032a 0x1cec141863309d2 0x15c20cac4f90e7a 0x99c0ea43c58d9a)) (q (w 0x100428b8b310592 0x1d44544862d0986 0x2dc432342c989d2 0xff63a885c90a3e) (w 0x2b9444344f989d2 0x13a418b457189d2 0x221e5c78944862f 0x15025c3c0ad01a9)))) (q (q (q (w 0x18b2231c4b908c6 0xaba206c4e9081a 0x2e561a68acd0506 0x18225cfc59d13e9) (w 0x6da5d0cacd09d2 0x117c5094ba59172 0xf1627483c51427 0x277a5aacb0116a9)) (q (w 0x319c5d8837318a6 0x15342ca815511a2 0x2eae22f841a9753 0x11125d9c183176d) (w 0x6760ce83b5010e 0x195c222c3270d55 0x82c5028bbe976f 0x194456788890fea))) (q (q (w 0x17b4053801b13de 0x29e1678c6704e2 0x98c4288bb309c9 0x2b0c33f876f0f52) (w 0x189c4cf855c90a3 0x28e459946278b3a 0x18a42eb84f70b36 0x26d444b80b30c4e)) (q (w 0x26ba313c263059e 0x166c4cfcaff165a 0x189c315862d0b5e 0x2a043b88acf0b6e) (w 0x189e2b789730a9a 0x3744aa831b171d 0x1dd41d281831876 0x25cc56186270f72))))) (q (q (q (q (w 0x29c31546278ade 0x2b045d884090b3a 0x18cc02b815518fe 0x17f43b640a78a9a) (w 0x15bc4b980a70edb 0x1d8a313c62701de 0xb3c16f862d09ee 0x10ac2fc877718ce)) (q (w 0x17f43cc442b84ae 0x28fc3d786568eeb 0x17b412c825b0036 0x554633870504e2) (w 0x17e43ba47058b2e 0x189e42886270856 0x1dbc2728bc90cfd 0x139656187a90f42))) (q (q (w 0x1c5c35a85011711 0x4c45038a430b82 0x2b3c5da81870ea6 0x15343b8876b1112) (w 0x191c1338ade8cff 0x1dbe08485b70ea7 0x19fc5e489ab0f02 0x19fe54486330b12)) (q (w 0xa5c13384e116d1 0x2a241a187868ee3 0x19fc3bbc5f90eeb 0x19fc1a187848cff) (w 0x4243a943439512 0x1e3c1a082cc8213 0x2b3c51688bf0802 0x4242db85cb0b92)))) (q (q (q (w 0x1d1c1a18a890ac6 0x189c3bb84e50c4e 0x1d1c272834301de 0xa2c40140ef8c4e) (w 0x4264aa88050fea 0x17b423d85b91751 0x1d04166c7f5159e 0x1ce430d87510a0e)) (q (w 0x98c016874a8683 0x1e345d443418682 0x10241bd850b07f2 0x1f7c5608c7f059a) (w 0x1f84385841f0fba 0x273c3db8a950b36 0x181c30d83410ee6 0xb363a4826301de))) (q (q (w 0xb3c16f8b9d0ed1 0xd0612b877b18ce 0x62e2f6854f0315 0x4c416f87051169) (w 0x13965ac87b08687 0x1e1a313cbc90e81 0x16bc00f467f805a 0x171412980810bba)) (q (w 0x1d2c3a9c4010e56 0x14cc22384510256 0x141c41884f30a5e 0x131c39f86cd176a) (w 0x189c303849f0cfe 0xb3407784e50e72 0x1a940f8467f8e82 0x1cfc299812b0f0b))))))) (q (q (q (q (q (q (w 0x1394283867f0e76 0x19fe3a380ef059a 0x291c3c6c7bb1829 0x2ed44c187508f5f) (w 0x3bc166867f0e76 0x1a8c0278c7a81df 0x82c2df87170c9a 0x200c3218c4d183a)) (q (w 0x210c191872901b6 0x2bda166ca151792 0x3bc3a3467f80a2 0x1c2c3a540ef8e92) (w 0x1f7e56187aa8f6f 0x18a4167859d1075 0x1f7a3f0c1550c5a 0x1d442cb80a70bf2))) (q (q (w 0x1394561877e814f 0x29e39c80a70fbf 0x29c272cb6b09c9 0x94c4ed8bf4814f) (w 0x111c097872b13d2 0x10242978aa90e6e 0x153456089f50b3a 0x18cc592802d0e96)) (q (w 0x14cc0aa82630b2e 0x20ee39f83cb0a0e 0x29440c1831b1899 0x4bc3a9872b0e96) (w 0x14bc223812b0e6e 0xc1c31684e109e6 0x141c495873b176a 0x1d4e39c883b0e7e)))) (q (q (q (w 0x210e39d80d10e6d 0x24ac09587850e75 0x1cfc3a987391076 0x1d1c3a480ef014e) (w 0x16245d98738814f 0x1dea1a0c3410856 0x17f43ab442b8eda 0xd0c3f084f70ed2)) (q (w 0x29c1a0842b0b2e 0x2bfc5968ade8683 0x1dec5b5876a8ea7 0x10042db86e68ed7) (w 0x2dc43c38aff1356 0x1b9e3c58a890bf2 0x26ac52986850ab9 0x1dd42a68c7f0306))) (q (q (w 0x1bfc2cb83210bf2 0x18a4316859d059e 0x1dac3a886e7176a 0xc6c0c18c508d0b) (w 0x4c457f87870a66 0x1e2c3aa84010bf2 0x1bfe3a9859a8dcf 0xc8422786b70f19)) (q (w 0x12944c682930e6a 0x26ac4c485b7073e 0x13fc20f81310306 0x26dc0ce444f8a02) (w 0x14dc27f844f0fda 0x1004098845b0a66 0x13cc37386ff0ed2 0x1dac34284f709c2))))) (q (q (q (q (w 0x1dbc4c3419d8506 0x17e43ba89f5034a 0x18a42ce859706ba 0x2a243168563059e) (w 0x113e2b18bb510e2 0x17f43be87530801 0x113e544844f09c2 0x27d40d2c1a5175d)) (q (w 0x158c35787ec8ac7 0x8c44f1873508e2 0x1eec2e0835d0446 0x7fc35a86b70e2e) (w 0x153430087ec8ac7 0x14dc20284070aba 0x2ad428285010ac6 0x1eea2b1c1310b2e))) (q (q (w 0x8c4651835d193e 0x1a1609886b713d2 0x1a1420284070ab9 0x9522aec5970a9a) (w 0x111c2ae87ed136e 0x100427f85050a02 0x138427985330a6e 0x1da4098856305ee)) (q (w 0x113c3cf878b176a 0x186c1a0819d0856 0x29c1a680ef0796 0x82c214871c833b) (w 0x249414688ad0af6 0xc8c06d88030c86 0x1c1212ac507170a 0x3454311434186aa)))) (q (q (q (w 0x306421789248853 0x236c0db80330852 0x5541a185330682 0x141c02b87390b2e) (w 0x1cea1a0c3cb04aa 0x4c439b8343976a 0x6741a0892b0853 0x1d1c3a480a701de)) (q (w 0x18ec0d28726814f 0x15341ae8359063e 0x1f7c58f875081df 0x106c2cd419d89ca) (w 0x7a0d2c5a712ea 0x1cfa04ec09d03f2 0x20ac2978447034a 0x676053819d0a0e))) (q (q (w 0x169c315826313a1 0x88c18d8b4e834b 0x10042e4835d06b2 0x7e616785a70f16) (w 0x17721a0c5cd117d 0xd041ae822311ea 0x13842d381f90802 0x20ac0d282cf09e6)) (q (w 0x1da437f875483f3 0x25d21a0c4f70262 0x694415834103f2 0x1184120809c83f3) (w 0x166c39988bf0112 0x4ac09881330eaa 0x13cc27b861b1256 0x20ac0d281f912ea)))))) (q (q (q (q (q (w 0x2263a380a7033a 0x27639b812f0e55 0x2b3a053c7290319 0x141c3a8419d8b6e) (w 0x7e62968088834b 0x906171822b06b9 0x30da171c6a10c79 0xd0625384a90072)) (q (w 0x2c521d0c3a1112d 0x640c680fd1472 0x18b4167889704d6 0x95c13180570986) (w 0xb7c05d88968837 0x10be06c8c9a8857 0x222435a820b1555 0xb3c04a444f959e))) (q (q (w 0xe1204ac5a712ea 0xe161ee83d7002e 0x20aa261c47d13d9 0x130c32644e589ee) (w 0xf7400b80530cc2 0x14e1d28c9d07ae 0x1cfa261c45d1695 0x327445e455d9586)) (q (w 0x2d4190831d03b2 0x225c1ac826b0e96 0x4c445a842b05be 0x117447f442b84ae) (w 0x158e27f8b5088bb 0x1d2c64e834d0835 0x1c2c215873709ee 0xe8220dc55d04c6)))) (q (q (q (w 0x1ca420d43a184ae 0x10ac39b84f70ac6 0x106e2ae82630e16 0x14cc27f8a890ee1) (w 0x106c214841b0e76 0x10a6365841b8aba 0x19d2215c8170e75 0x4ac592809d0de2)) (q (w 0x1d2c08487410abb 0x141c0fc8263005a 0x7e4215841b0ea2 0x1a7a016c73f0852) (w 0x21ec3a541098dc2 0x200c32184a70af6 0x1d442838323189a 0x1cf2016c02d0836))) (q (q (w 0x251a20dc02d0e02 0x20dc39f841b0256 0xb439e81f90346 0x10ae0168cf88853) (w 0x21b40cb885b0221 0x446069829d0532 0xa7408880e501c1 0x6431140d381a6)) (q (w 0x3861a8826d04d6 0x203c256888d075a 0xfbc248811281cb 0x194378847107d6) (w 0x13dc1cf83a50e82 0x200c4ff80e08223 0x38607285ed0bd2 0x1d440708111094d))))) (q (q (q (q (w 0x1c2c39d874b0856 0x4ac01681f900ae 0x4c439b81330e56 0x2aea070c4290836) (w 0x199c07040e5853a 0x106c098873701ca 0xb40fc873d0852 0x3b42328ae6805b)) (q (w 0x5ac2d38b271692 0x15bc30d80930e82 0x7e4016858f0b12 0x24a070c7b70e7e) (w 0x15bc070802d012a 0xf4442e40958f6e 0x141c12a83230a6a 0x1d22070c7990fda))) (q (q (w 0xe2c69340e5962e 0x7e43a481690e82 0x3b6016858f0b12 0x1e82088c8170f51) (w 0x5a4693838b102e 0x163c2c481f90222 0x3b404a4111805a 0x7e440b873e81db)) (q (w 0x205c3d54113812a 0x9561318776832f 0x9540708a110ea1 0x44c0768095005a) (w 0x16243d440958e7a 0x24c01640e18f56 0x44e2c7874081db 0x157439f4255805a)))) (q (q (q (w 0x7e43db825506a3 0x954088819684ab 0x1d02088c09503f2 0x1c2c072859506a2) (w 0x44404a802d03f2 0x4c4272873681cb 0x39401680950126 0x1d44508873c812b)) (q (w 0x25607280950bf2 0x39617b823b0d5d 0x4463c3858f0f01 0xb4089c1130e95) (w 0xb41c58564805b 0x25430080ed0b4e 0x1d24046873a805b 0x2dd439f408d8e72))) (q (q (w 0x1f6c5d98782812b 0x3b63ee87730f2a 0x65e3a58bc90e91 0x7e63a087390e7a) (w 0x2e8c12ac1470e7d 0xd460fc808909d2 0xaf4016808d01d9 0x177c2e5860481db)) (q (w 0x18b416788e708da 0x13a45d182f70256 0x7e41a880ed0112 0x13a44158607093e) (w 0x19142a340898112 0x201423e864e81db 0xb43a341f98fea 0x13a4415808c857b))))))))) (q (q (q (q (q (q (q (q (w 0x254046c2bd12e6 0x21cc0774351857a 0x2de2077c4ff0a16 0x3bc439835b05a6) (w 0x7e427f850b0c76 0x22240ff85b918da 0xbdc2a68c7f0732 0x1d2c3a489a50e6e)) (q (w 0xd4427482830e82 0xaf4044808d176a 0x13a4415873912e6 0x12e44e34089857a) (w 0x234509870c811b 0x224046c4b908da 0xf9a044c2bd09d2 0x191a077c3f10082))) (q (q (w 0x1d44544833d1a06 0x6520fcc4e907fa 0xb430381f916e6 0x2b3c2db806d09d2) (w 0xb63a4873f0e82 0xb4036c1471745 0xaf427480890e7e 0x656274808c805b)) (q (w 0x7e6567863b1009 0x315431a84a10bdd 0x25da1a8c54d159e 0xa241a84399937e) (w 0x2a9a144c8890732 0x2443538657085e 0x13e4164431d863a 0x23604687408593)))) (q (q (q (w 0xb24191882706a2 0xd463a484e904ae 0x40c19182890119 0x1d2427483510e76) (w 0x1cea046c02d057a 0x34c50b87f50316 0xc6c18f81f90c76 0x16ec444873d0346)) (q (w 0x7e648d83168317 0xd62076c2bf01d9 0x3b409581411116 0x13a41a6826303f2) (w 0x34e19f80d281db 0x3b20c5c18b159d 0x1d040c58c5509fe 0x13a4069873b032a))) (q (q (w 0x22416487490e7a 0xb604682bd005a 0x2264a2828b0b05 0xaf2046c5e31799) (w 0xb63a5802d160a 0x25415e40d38e16 0x13fc439409581a6 0x1d243a08737059a)) (q (w 0x3b619183590e72 0xb3c07681030579 0xaf45da84e90c5a 0xb4397809501a6) (w 0x2540ca82bc812b 0x3b60e982f6812b 0x78c61a8273037d 0x18642e3845f0b0e))))) (q (q (q (q (w 0x241c31682f701ca 0x127c2748bd301da 0x39606982bd005a 0x13a42ac40ed812a) (w 0xb4069809501da 0x3940dc4095857a 0xef444a4095812a 0x264c2ef82130b0e)) (q (w 0x13a423682f70b8e 0xb415e809501a6 0x256052818c805b 0xaf4274882b0059) (w 0x1de45e487e8805b 0x34e01687bd0fca 0x278a072c32318a9 0x1c0c20f835d08f6))) (q (q (w 0x13439f40ed8262 0x1ce40cb8740809b 0xb42fe879a8207 0x40e081818b8be2) (w 0x1340cac02d0e99 0x34a026c73b0206 0x1f043a440d38be2 0x1ce43a581831166)) (q (w 0x62c02680d30e8e 0x40e4f2823281a7 0x1cdc20082df01d9 0x18a427b84e109e6) (w 0x27d42b0859d06e6 0x1d243a8854d02aa 0x1ce43a585930c36 0x1d0402680d30e8e)))) (q (q (q (w 0x2e843bc404d8e76 0x164c21b40d3805a 0x1fa2069c04d01a6 0x13401680d31742) (w 0x34c5d087bc81a7 0xa7a069c04d005a 0x2b34206877f172a 0x13406987890976)) (q (w 0x22cc602404d805a 0x123c3a3880901a7 0x1d2c0268739032a 0x65425d83c4809b) (w 0x98c385404d809a 0x6542f9804c81db 0x185419386408317 0x39628380e4832f))) (q (q (w 0x24e20e9c5910af9 0x22a424341e38266 0x84e00a81b083f3 0x150a139c17b1901) (w 0x2cda144c51909b6 0x261a15ecaa90846 0x256c4c842c9830e 0x1b32166c30312be)) (q (w 0x137441742f788da 0xbde17b87ca862f 0x1fa41bb858b157d 0x20ac2ff87e50c52) (w 0x15c3eb83170f7a 0xbde26e854105ee 0xcfe1bb858b141d 0x17d43da87d50fa6)))))) (q (q (q (q (q (w 0x18a42ce85f31056 0x1b343e1435189ba 0xd4623683510bea 0x1dc23686cd0e85) (w 0x13742a082f706a2 0xbde016874280ef 0x8840ea435180ae 0xffc25785ff0086)) (q (w 0xc5c2ea85d10e8a 0x3e408c811d0236 0x15042a2807706a2 0x1374314862d03f6) (w 0x10c59787448087 0x1d12021c07706a2 0x12c43a1407785ee 0x1d0a03bc04300ee))) (q (q (w 0x146403b4119959a 0x46e301874480ef 0x7c2110c0570e89 0x1320f8c2610536) (w 0x251a026c4e91746 0x13417b87cb0546 0x13613081f10e16 0x2f544ba85a71755)) (q (w 0x51c026882b009a 0x7c61838974809b 0x283a026c04d0235 0x884026426186ee) (w 0xa6e2fa874c809b 0x1cea026c6030099 0xba40af41f183e2 0x12d428d8ab6862f)))) (q (q (q (w 0x10e28a8042875b 0xef628e814715c1 0x2a321e2c4e31239 0xb545fe43d18456) (w 0xbac51d43eb85ca 0x29e053862287df 0x27a21cac1710729 0x34456c43fd8452)) (q (w 0x106e18d8c54881b 0x5342f388c10ad9 0x10a6170827104da 0x10ae02b802d0f89) (w 0x10de1d786dd0d4d 0x5444fa81df0361 0x13961708848891f 0x2a5a27cc82d0a1d))) (q (q (w 0x3044d8450f9552 0x1a0229ac2570172 0x2e46534543884e 0x6241d485828ab3) (w 0x2e423c84868abb 0x158e48b84868ac3 0x15f62bf8a990af9 0x15122bfc2ad12b1)) (q (w 0x136c2a2440f881e 0x1036275840c8a8b 0x43a2c3c0e90cc9 0xcec18c410f80e2) (w 0x2a4218cc2c7039e 0x26a19dc54d193e 0x229c633409b80b6 0x77447487288b8f))))) (q (q (q (q (w 0x28421d80988b9b 0xfc652a83f08133 0x2c4a21dc5130a5d 0x77c1ae451389ce) (w 0xb6413945d183d2 0x14cc21184548c0b 0xb842e346198a6e 0x7460e882488c47)) (q (w 0x6f231ac2e71655 0x125a321c2a7049e 0x32c24b464589c6 0x19961738b068cc3) (w 0x13f2333ca310a6d 0x2bf227ec3fb07fe 0x8740ea46758b6e 0x1a7e2358a8a8d0b))) (q (q (w 0x1a1206ac00901a9 0xb1c2f085df03f6 0x175c11f85ce83f7 0x1a160a1836a8baf) (w 0x9ca350c94d06d1 0xca413246b584ba 0x16dc54146cd864e 0x175e2eb85e08dc3)) (q (w 0x2532373c39f1201 0x23cc09f895f047e 0x1bfe2328abc8de3 0x1c0611f899712e9) (w 0x1c0e58085a90ac9 0x17b423c82730521 0x1b3619186cc8e0b 0x230a385c9ff154d)))) (q (q (q (w 0x11bc588470d8036 0xde400c848888df 0xdc4242437982c2 0xb8e17186408913) (w 0x14ba2c3c13d0b0d 0x2a0a38ec5090892 0x226415c861d02fa 0x18fa0bec60d0ff6)) (q (w 0x3406a4727993e 0x125405784d881ab 0x1cce27188d6815f 0x2c20edc1db06b5) (w 0xc8c65140b181ee 0xaf621082bc81ef 0x7be16381ef0429 0xb8c67f820f1205))) (q (q (w 0x18342858bf50ff6 0xe0600b8380842b 0xc460b7831104fd 0x1d0a317c4f30c5d) (w 0x24dc3ad47358442 0x1b023a9c7b30f7e 0x139c20046c188ee 0x8c431a475589b6)) (q (w 0x80c20386808c6b 0x27f41ae83590c4a 0xae408f435d95ba 0xd40198928823f) (w 0xec408481368067 0xec62f6813a8213 0x4de14781370521 0x195c47b83750dd5))))))) (q (q (q (q (q (q (w 0xdd62dd89530d56 0xb941ab81df0c3d 0x97461c86ba83bf 0xe6428583750942) (w 0x32741d287fb0cd6 0x1fd423d83748733 0xe64193863b0e52 0xf5a1bac3a5193a)) (q (w 0x1adc21285a306f6 0x23dc2038b8c8733 0x10940f386508dd7 0x11ec23e86810732) (w 0x1c5454184ad094e 0x1aac35686a717fa 0xe661078a8283cf 0x139c23144a78ff6))) (q (q (w 0x1dae25c883e88c7 0x7ea3b6c2ad10dd 0xec08441ef83de 0x4262c6848e8077) (w 0x1e620fdc3fd045d 0x1d3a117c78f0b1e 0x2f46a743fd80ae 0xcbc1e7448f85ce)) (q (w 0x190a197c2e106de 0x2b240b48b67120e 0x121438684868c87 0x1dbe2ce85648e1b) (w 0x32fc2b7834114ea 0x142c386477188ea 0x31ac1b787710ee7 0x183464685510796)))) (q (q (q (w 0x1dca3b8c475197e 0x1dc43a7477388ea 0x2a74525477180ae 0x11d41fa8a3d14ea) (w 0x1dc63b889ba87eb 0x1a5626f85190d29 0x18346468cbf0e19 0xf2c23a80570e9e)) (q (w 0x1dd63a884cb0aa2 0x1cea3bbc4df161d 0x16ac46f81d516ce 0x1ce4391824f0bc2) (w 0x1ddc3a587370b22 0x123a391c51708da 0x11d424380b70db2 0x123c34a8736891f))) (q (q (w 0x15443a5846d0796 0x1dc43ba87230e7e 0x15c3a7800708ea 0x17f43ba448f8e7a) (w 0xfac66c448f891e 0xf1c2dd86b312a6 0x3cc54143c78d6e 0x1cec272873e81e7)) (q (w 0x5a40a6824f0e7a 0x2cfc20046958ff2 0x123c37f86d98ea2 0x100428f88068dff) (w 0x123c37f86950ea2 0x25ea247c73907fa 0xf2c12787730dc2 0xc8c0ef83c68d2b))))) (q (q (q (q (w 0x1ce434a873f14ae 0x323465f873d0e96 0x11d4247860d07ea 0xff43b885510796) (w 0x16f43b880070582 0x1dcc0798340878f 0x18341fa8c8d197e 0xf2c23a8007078e)) (q (w 0xfd21e3c3fd0aa2 0xfd60038a75153e 0x123e00383c70125 0x17e43a88a8f11ed) (w 0x11d402b874f0e92 0xf1e24783c7000e 0x682247c88311e1 0x8c0df81c5052a))) (q (q (w 0x178423483970012 0x9142d581a902ca 0x73c2fc89730882 0x6a429188ee8353) (w 0xa5600383c70902 0x1a563ad858f0ec5 0x2cc426f8855017e 0x5340b4811101f2)) (q (w 0x17f4117844112e6 0x172420085cb03aa 0x12040d485f9052a 0x2a8a07cc007078e) (w 0xe5c01185d30012 0x17f407c85690ace 0x12042fc844112e6 0xa542e583c7000e)))) (q (q (q (w 0x181c26285408047 0x148c0118469093e 0x215207cc3c70902 0x5340b48111017e) (w 0x13bc20986950ada 0x8bc01185a901f2 0x17f42fc89730882 0x17ba011c3c7000e)) (q (w 0x5a437c40f99a26 0x142c1fc4111866a 0x1d220d4c71f05c6 0xf1c3a0422f8b2a) (w 0x23dc5bd85a2852b 0xcd63068b770e2a 0x8be003822f0529 0x1d0423a813b0e5d))) (q (q (w 0x8c3a84295878e 0x196c00881108047 0x6a4450866b0e76 0x15bc240873f0646) (w 0x18346468475197e 0x1cbc00385990e72 0x205419a873a8223 0x183464685510c86)) (q (w 0xf1c11782950222 0x1c2cc87390046 0x15c3a783c70e82 0x1d04003858f0e96) (w 0x7944244023878e 0x1002088c2eb18ca 0x15c3e341a988be 0x2c0068068845f)))))) (q (q (q (q (q (w 0xa564fb81b08017 0x254c1078425188d 0xcd63fd8a830a5e 0x12aa1cbc12d1619) (w 0x103c4b144418ae6 0xb43e4440f8a3a 0x146c4a144ab80ae 0x17262198400898b)) (q (w 0x2a0a2e9c4271401 0x160a212c4250846 0x15122c1c207041e 0x104c53d45458a32) (w 0x137c26c441387ce 0x136c56b44d981ea 0xec24485cc8c87 0x2f7c335864b0ae6))) (q (q (w 0xee003847501b2 0x11d44ce8b771831 0x2a9418e448984ae 0xce0188032863b) (w 0x15ce424886310a9 0x31522e6ca5507d1 0x1a561d28507158e 0x121c23b84790de9)) (q (w 0x162450746e18916 0x2dbc3418bf08df3 0x17b423b847907f2 0x16846298c648dff) (w 0x2264080817c8e47 0x5f628388470a66 0x18723b8c507094d 0x24441ef47738b3e)))) (q (q (q (w 0x183466f477586e6 0x168c53a47778b6e 0x31923bcc71507f2 0x47c31045d18ba2) (w 0x24ba08fc60d11ee 0xaf41fc407180e2 0xd761ae8536857b 0x26123bdca4f0a5d)) (q (w 0x1de23bec25308e2 0x297c541477f8d5a 0x40608086c08f03 0x31623c1c7ff0c7d) (w 0xc8c0c185910dce 0x68601f81a08dcf 0x33423c2c5b711c1 0x256c1b547878b6e))) (q (q (w 0x1c040e8478986ce 0xa520e8c24f060e 0x147c219429582f6 0x10ce489873a860f) (w 0x7aa1e6c46d0799 0x314c0a8822d00d6 0x298c31f406b8b42 0x20e20f5c3230306)) (q (w 0x2d6c140422d8762 0x8be016822e8763 0x107228fc4e31269 0x100220ec46b0b5a) (w 0x97c35a47038e06 0x1e2e572800e8d6b 0x1e2221bc4371381 0x1cec1548303103e))))) (q (q (q (q (w 0x1db410c88d48607 0xb1c0f783e5111e 0x93c305836b06da 0x4e424541ef855a) (w 0x228c0148af48273 0x86625e838b15f6 0x17642f0821d08ad 0xb3c1b4821d86be)) (q (w 0x310c46e859d0446 0x17cc2f8874b1212 0x1cf430581ef0e72 0x248c57a42ad8bee) (w 0x1a9c21780110182 0x282c254832707de 0x183428384750c82 0x1d2c3a887450e9e))) (q (q (w 0x17cc2f885f503e6 0x1cf412b873904c6 0x156440a40118bee 0x168a0f9c475133a) (w 0x7cc388861d191a 0x95c306850707de 0xc0c008874883e7 0x1d0a008c74103de)) (q (w 0x98c3a480110432 0x463a081ef0606 0x1d0430388230559 0x1d3c2a68ae283df) (w 0x1cd43a5875108ea 0x17d42f985f10e8a 0xc9c69642c78902 0x1cc43208bdf0182)))) (q (q (q (w 0xd7e0aa81830b1a 0x7bc2fb82c70e79 0x231c5c18c6883df 0xfbc4ce86e306be) (w 0x183423a82570912 0x7bc00842c78a0e 0x24dc39b40118606 0x10f420084ef03df)) (q (w 0x152c26b85510826 0xd7e3a1825708da 0x16a41b6cab90801 0x1d3c1af874903da) (w 0x152c26b82630e6a 0x1d220f6c8ab08da 0xab613182ad0432 0x17cc20084190bad))) (q (q (w 0x1cf431981ed075a 0x11b42a584d70bee 0x20242bf82ad1156 0x181c3a38741104a) (w 0x86c020895683db 0x7b2020c46d110a 0x311a008c3030022 0x17c436541ed92a6)) (q (w 0x17d43a382ad8e8a 0x2092181c12b0afe 0x181c30584b7055a 0x7cc3a342ad8e82) (w 0x7be0a481ee83e7 0x7bc3a382c703e5 0x1cf440482570e72 0x4ac18182ad0546)))))))) (q (q (q (q (q (q (q (w 0x23b20f7c0110e82 0x8643a488dd05da 0x1ce413181ef0e86 0xc0c15682a30e7a) (w 0x7be00887410256 0x25d43a4895d1211 0x98c0f7874f0f6e 0xc0c15683610e72)) (q (w 0x7be008812b0e82 0x7bc0f9c5f50e89 0x1cec15482ac83df 0x46008812b03de) (w 0x2dba0f7c51909b1 0x183408887fb0ef6 0x61c48582108433 0xa8e19482090b76))) (q (q (w 0x16ec0c388e30421 0x2752104c3290412 0x102454d421185b2 0x114c312855b055b) (w 0x1794060848516fe 0xb1e12b8621125a 0x122c00e855b1535 0x23aa181c855121a)) (q (w 0x95c4098291040e 0xd7e273884e840f 0x18621b0c3b707cd 0xbb439b43b78cce) (w 0x10661768c6487cb 0xf1e3a183c70e89 0x139c0364453877a 0xed467d445388a6)))) (q (q (q (w 0x115e4bf873a876b 0x10040a384b91571 0x136c0364489878e 0x1b61de83c70912) (w 0x1f221afc4b906bd 0x1b2244c7d50046 0x28ca036c74108a6 0x121c245890508ee)) (q (w 0x188447d81e902aa 0x1cea229c60d121a 0x28b439d44a993e2 0x12f61868a50896f) (w 0x9c2195c6c50655 0x135e1758c6503ca 0x8fc124894d12e1 0x2f142d1423f827e))) (q (q (w 0xcd2203c40708aa 0xbbc16d817d0ef6 0x22620bec60d1132 0x3a123c7fb048e) (w 0x12ac3ea43358042 0x10ae21587d088ab 0x180c1a8c3510e89 0xcae351832a8957)) (q (w 0x1ae226cc2e50d59 0x17d439a44ef8a3a 0x163617088968a97 0x4522ebc5011445) (w 0x13d403a8117023a 0x36c1d384ac80eb 0x47658c873e822b 0x195a1d3c5ff0e89))))) (q (q (q (q (w 0x153c04880db0032 0xa445ef826b04da 0x14d206dc2571196 0x95c147828d006e) (w 0x153e0f784008a6b 0x190614786b50525 0x311c45784d10589 0xbac30242c5885a)) (q (w 0x18164d3873a89a3 0x29da35ac1551069 0xd2409346b994f2 0x2454087412780fe) (w 0x31c078812716c2 0x1e94173875c818f 0x43e21684f881e3 0x49e3d180570f49))) (q (q (w 0x2dba1a4c147081d 0xb0c30f44f986e2 0xaac39d42c385d6 0x25ec29085ce8557) (w 0x308410d8c630376 0x18b45d1810d01aa 0xe72086c4e9092e 0x18a441589570b5a)) (q (w 0xf2429d800900ba 0x434045843d0082 0x21144ac85f30bea 0x85c4404009897e) (w 0xe2420a848f0bc2 0x1744ab898f101a 0x2423684bf0be6 0x2032004c5f10022)))) (q (q (q (w 0xf9c0dd8adb082a 0x17cc004821b131e 0x12fc2fa895908da 0x263c0dd897a8013) (w 0x2564004843d0886 0x16d456d4009897e 0x23c44408217039e 0x1d02020c46d14f6)) (q (w 0x22843a740098012 0x1cda086c54b0117 0x13a4275874f0cca 0xa942a0873b021a) (w 0x182c23688450256 0x15fc004873f1156 0x17c43a88741097e 0x43627b8aee8013))) (q (q (w 0x1cea0ddc3050e75 0xd3426942178552 0x2c0424a42a58c0e 0xc14198896e8553) (w 0x302c2cf86e8860b 0x2d405d8b810ca2 0x225c31285e50c1e 0x95c1768b7f0c42)) (q (w 0x1884210893c8713 0x1c321cec2ed0712 0x11d4646861d0aae 0x179c22082908843) (w 0xec325801b0842 0xee0038c6b102a 0x2bca210c24913b9 0x2104007443d88f6)))))) (q (q (q (q (q (w 0xdac4d083668883 0x11ee41e873a8887 0x14ba29dc55b0915 0x1a22a0c4250a12) (w 0x23da034c09f155a 0x18343758621146a 0x321a2a5c5090a06 0x1ccc20045578ba2)) (q (w 0x2194037849b0726 0x103439d4393827a 0x346068873a881b 0xb0a234c46910f1) (w 0x15ec45642c38bda 0x1cea2bfcc0f1006 0x58c39d430f861e 0x9e613c873a82c7))) (q (q (w 0x1cea13ec27d0e75 0x9ec39d416d82da 0x9fe13f873a84f7 0x1cea140c2810e75) (w 0x32c39d40cd819a 0x9d613a873a8197 0x1cea13bc2770e75 0x59c39d42a7854e)) (q (w 0xa7614e873a82cf 0x1cea17ec2fd0e75 0x5bc39d416982d2 0x5c60b8873a82df) (w 0xaba159c2630565 0x98c15842af84c6 0x5ce13181728563 0x1cea0bbc26302ed)))) (q (q (q (w 0x245439d43138626 0x173e490873a8b6b 0x1cea2e8c9ad0e75 0x9c39d45e5945e) (w 0x183e44a873a804f 0x1cea199c3330e75 0x2cf439d461f9062 0x192e40e873a8c53)) (q (w 0x1cea365cb630e75 0x2e5c39d470d96ae 0x1a96352873a8e23 0x144214bc2970e75) (w 0x2d8439d451184c6 0x198e331873a8e67 0x1cea3aecb290e75 0x2aec39d402b8056))) (q (q (w 0x1e2646c873a8edb 0x1cea260c2630981 0x13ec39d438f871e 0x1e3613187b689f7) (w 0x1cea1cac3950e75 0x98c5c342cd859a 0x1986330873a8f1f 0x1cea3caca7d0e75)) (q (w 0xc4439d479990b2 0x35613180d48623 0x1cea131c3b10e75 0x2dd439d41d183a2) (w 0x1e6e564873a8763 0x1cea3cfca6f0e75 0x271439d40c7818e 0xc16182873a8f57))))) (q (q (q (q (w 0x1cee3e585f30f91 0x183431f810f0ff5 0xb360a382cc821f 0x1ece21285d307b9) (w 0x1ed6060884d04e1 0x54a138c14f04e1 0x18243054153864e 0x14141ce852e8c13)) (q (w 0x15c3ea43898712 0xbf413f439d8e76 0xaa625882a88e77 0x195a26cc2d509b1) (w 0x118a3dbc27314b6 0x2bc20044638a3a 0x12d4572878f03ea 0x7d4200851508c6))) (q (q (w 0x12d40068661015a 0x12d43c5400d88c6 0x29a2006c00d1646 0x12d424b800d08da) (w 0x2b644c874e801b 0x136c20080e303e9 0xcd2057c00d09ce 0x38e24983e917e6)) (q (w 0xecc071881b001d 0x2bc00684b51646 0x139c200851b08da 0x29c2006c00d09b6) (w 0x2272057c4dd09da 0x5045f640e38462 0x2d7c21a84ac83eb 0x1fec0ef8bfc866b)))) (q (q (q (w 0x2dbc4cc43e98c1a 0x118e026873c886b 0xc0e48689b30605 0x11e4148870b1095) (w 0x53c68c44938bda 0x122c20486fe892f 0x7dc0b944ad890e 0x15a42b284990052)) (q (w 0x110c4de895e8053 0xb84197891882e7 0x82c10788ca83ef 0xcbe4ba87d2841f) (w 0x3c6078896b0fb1 0xe4221c25f01bd 0x16444f9889f0526 0x1a9c623867d0306))) (q (q (w 0xbb449644db8646 0x1d1c04e85368cc3 0x111c23684710f17 0x1d5a3c7c38b07ce) (w 0x180442a879d0cc2 0x228c0a68afb0166 0x127c01684fd0792 0x19823abc52d0f1e)) (q (w 0x272c20046618166 0x1e765a2838b1636 0x2e2c39b86610e9e 0x10aa330c7570e8a) (w 0x19843a3475789d2 0x2bec01080668f7b 0x86c1e685490296 0x19e390846d0716))))))) (q (q (q (q (q (q (w 0x1cfa010c02115f5 0x2cc1da80670852 0x139c57d84010e9e 0xe2c3ab87bd0c86) (w 0x1d1a033c6610f1e 0x19e3308067001a 0x1fbc3b288930fe1 0x19c3ce85f50bf6)) (q (w 0x19e033874c8297 0xe2c1e580090051 0x2443b84fc8013 0xfb41e483e1087e) (w 0x1e3c0a580670be6 0x35457d40098716 0x261c584950012 0xa6200845b06c1))) (q (q (w 0x138c014881115f5 0xe2c0048ad509ea 0x19c01083f080cf 0xe2c0048ad509c6) (w 0x240688afa8013 0x243ca800e8043 0x119407740678716 0xe2c03380298052)) (q (w 0x1e2a033c009071e 0x11c43218021088e 0x1e541c7800f01de 0x26033838b0012) (w 0x2741e28c690ea1 0x12cc29b87450802 0x111c232845b08e2 0xb43a240218012)))) (q (q (q (w 0x16742d386de80cf 0x19e033874e81ab 0x2425c80210e8d 0x2425c87468043) (w 0x2425987448297 0xe2c06a85648437 0x6cc45d858081ab 0x1ce43a584670306)) (q (w 0x2392010c0210716 0x842f185650b3a 0x228a010c02d0716 0x3544dd8021029a) (w 0x13940b440218436 0x138c36c4361829a 0x1cdc059824f12f2 0xd841c488550e7e))) (q (q (w 0x26540a681690e9e 0x68c10d802d1146 0x860a580d50042 0x356299812b048d) (w 0x1d443a7876f11ed 0x1cf42fe838b03fa 0xf2c41140218042 0x2600480210902)) (q (w 0xd620a5c50702f9 0xd432d417d8aae 0x86e0b7827e83fb 0x195452f839910e9) (w 0x1c7438787131466 0x83c31f43618b46 0xe2e27a8a86841f 0xd821c7c2d11265))))) (q (q (q (q (w 0x23dc3bd82b903d2 0xd8630687fb0c42 0x33603780cd022d 0xd6208bc1d91091) (w 0x80464a41d983b6 0x16ec4cc41db93b2 0xed664386ab0733 0xde46580371025)) (q (w 0x1dba1e6c5e716fd 0x156437043e186de 0xd6c47187ba87db 0x10a658c83fc87e3) (w 0x246221fc65d04fd 0x133e17083cf099e 0x2fac3fe85050075 0xa3201dc3fd102a))) (q (q (w 0x138e026873d0ca6 0x21a2273c59914b5 0x443a644fd89da 0xf2c3a28735005a) (w 0x10c1d689508aaf 0x14b42ab86d5096a 0x51c27482be875b 0x14b436a8172857f)) (q (w 0x155e14186070566 0x167447c8c910a21 0xafc2fd87348acb 0x9862b282608b47) (w 0x1a3c0af80010dc1 0x215416b82e90caa 0xc0439b8511031e 0x95c15182610e92)))) (q (q (q (w 0x1d442ab81a3083e 0x1d0415f87430b46 0x14442454261875a 0x17fc3a5430186ee) (w 0xafc39a82610aaf 0x9842c7855684c3 0xafc1d687410e6a 0xafc14d873484c3)) (q (w 0x20ac0c5426184c2 0xeb43a28bd50e6a 0x134c08c418b84c2 0x62c0d1834d0e9a) (w 0x46614d874500ae 0x225c0c5c5110e85 0x16b45d68631059e 0x1dc20042bf89da))) (q (q (w 0x1d2457c830080ef 0x1d0420084dd1056 0xafc03b8261075a 0x15c203bc11904c2) (w 0x12c40218b550692 0x46403b802d0e8a 0xec403bc261075a 0x1dc30f41198e86)) (q (w 0xafe4b2840084c3 0x9842768043028e 0xc061bb874884c3 0xd2603b81470eb9) (w 0xfec00f808303a9 0x20e4e9862a803f 0x2c01e80fb17ed 0x20411e809f00d2)))))) (q (q (q (w 0x27841ef400b8662 0x1d241bb88d31496 0x22e440f81d70e82 0x137439c861b0016) (w 0x98429e85390a7e 0xd240dc84f1083e 0x2e1d681190536 0xa3401ec1830aad)) (q (w 0x122a034cb530bda 0x1edc35540fb8602 0x1d240a888348603 0x345419483270602) (w 0x1a423c80fb0ea2 0xda4111874116a6 0x274c0dc800b0bf6 0xd2439c83ad00ee))) (w 0x98429f81190536 0x14fc4b687010017 0x75c03b89d304c2 0xd3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,66527433515093),(4,15369674953),(5,626466576952150699860255318071),(6,123709488275657),(8,16711688264),(15,515045625116864774940935815313),(16,125908377215097),(17,123703179010133),(18,14610393298168948572204),(19,564567156693426008649184288820),(20,981903479513055367),(21,8449563658843489337396),(22,139102516093015),(25,47832446869511),(27,34088551882759),(29,164712784304815400009048508664720407101444),(30,118201191309351),(32,5152356030628971475908617729310921),(33,1139534415481471191),(34,7305658333200229924999),(38,139103321989303),(41,257522661221307970811783872528),(42,123709958094993),(43,16979255381),(48,62871559003799854209179781),(51,117662039375993),(52,626465670110185010301946486829),(53,309516445619338729477898477585),(54,123708011126856),(56,7674624745370176069774),(58,64382863919840119001161876),(59,1139534413735321653),(61,8486529217774857560160),(65,139104060186676),(68,33249297426088228964261943),(69,138546988458037),(70,4538394495273078022217),(72,1819489987813892140),(73,126459139006569),(74,3099179117818564100100),(76,7637744768020833730696),(77,7674750846158937096327),(78,85771571437601),(83,28412966872730374338822148),(86,16912474172),(87,9335065932723656401095),(88,120410952859795),(99,77077212075463598836686900),(101,117107988783156),(102,66497856775238581174181940),(104,117108525670452),(105,75260318207929482123681833),(106,58337459990928344589541470),(109,30528586971505176942649382),(110,4058752127206894788649),(112,8486529200182671515712),(113,4685765758937326682129),(114,38387195238940657974779959),(118,139103723774005),(119,972891882211803271),(120,8449572661642817880125),(121,38388006931717495716503634),(123,4685909879623900274705),(124,302088200883787143912926838834),(128,37782400260717318534078493),(129,2140043014223769698320),(132,463926289976598566),(134,9335025395928023670917),(135,38388006891177951707627582),(136,572025875844210733),(137,126457259958377),(138,423386198628032519),(139,270246217769164845),(140,1139534413735559223),(141,1499222),(142,7084121750183130882103),(143,38388006747047917942849564),(147,1139528367697559616),(155,88859811125191751070040070),(156,13429720633001222963220),(157,391858252457369607),(165,38388006895679900590964765),(169,314455812589526081664652034054),(174,10773132750418941878293),(177,95119098552372),(179,92919806599220),(180,125905424130100),(181,16980082788),(182,828757449729155124),(183,125905692565556),(184,125905155432500),(185,139101174431904),(187,1026915284114505781),(190,14905541237433833062432),(197,116558701961237),(198,3099179116718851145732),(199,382838957366747165),(202,139104865656919),(203,69825297080375),(205,53331213426705),(206,1076416942569087049),(208,1035927981531652233),(210,139644487065687),(211,13429792690594187280428),(212,123709689569484),(213,237713202851774116047855476780),(221,106115556941876),(230,220455974060076),(232,1139516820946296884),(233,4464607518428148318249),(236,35738289020960),(237,4685968447862754123823),(238,10847144930335655264275),(239,563017027993190445),(241,436884902009708561),(243,172884213794311043373052668386732539232300),(245,4685968447310448222249),(246,314470320990746151607964385324),(247,15101288605),(248,139103590424628),(249,2039894),(250,123709957972125),(251,1031393039849365557),(252,46733271146516),(253,222853690697250034379781521457),(254,1842011281465352196),(259,255033179546553311831286497284),(260,572013781216280623),(263,4686022467965317193775),(264,8389091381),(265,3837138962656239099909),(266,314474552673895213422917165100),(267,136902151184436),(268,314474552489441285133971152949),(269,1031427680371900468),(270,76775497444670171669586105),(271,572025874367619093),(272,16980295765),(275,1783457341564592145),(278,391853303446970375),(279,1139536058171293783),(282,69827377356839),(286,106115355779217),(287,990898032773144724),(288,292758717542432797),(291,58337459990946486665846878),(292,12953534641),(293,139102180974737),(298,15100813376),(304,9335065929974877265975),(305,69219010019235597269631028),(306,19345063877848428137775132),(307,17114579119),(312,270245117720600596),(313,17531453724441157293981700),(314,103916265185332),(315,101715899752500),(316,103366442385460),(317,103366442254388),(318,101166076821556),(319,103365100077108),(320,846777896022474804),(323,38388006895679902000422967),(324,8302021240249244057760),(330,3837170492802037260324),(331,1148557008100360244),(333,1761400),(334,101717107875892),(335,136901613240372),(337,4685941425712012869679),(338,136902151184424),(339,106115288604724),(340,69219305198682468769243342),(341,136901614182452),(342,4021840607618468773892),(343,864792845495894069),(344,1116998273120780341),(345,1116994424628641845),(349,33539064520742),(350,123314270987379752888311884),(351,8302016736649750872224),(352,126451958226985),(353,563017029201076269),(354,20272978535754455203817894705942085676),(355,4612068863982159978549),(356,4058752127208975163439),(357,981889732597473426),(358,123708011642932),(369,13503588686185123004494),(377,1139540461922779293),(378,37478951172067865758367772),(379,139096341798996),(380,106115221397649),(382,103916399468596),(383,1013416031379914917),(385,37782068133739105630912532),(386,106115422724148),(387,1148541614803247264),(388,9408866404422468894877),(391,103915459944500),(392,1139536611417161780),(393,139100905775156),(395,722987208338893936035987955716),(396,9408974489714014150812),(398,2089303610390326816050881071562756),(405,2361467000100808409132),(407,1139528366086193238),(409,1148524020200898612),(410,8522967770889374326806),(413,3837386693622905561120),(415,486445391383535689),(416,252568181091784311385539313736),(417,139102516387892),(420,1139534413736255543),(421,628940642424331268322118254734),(424,16980295801),(430,37782510936674313141977120),(431,1013427027905683604),(432,4686035999657739141193),(438,8302016736649012650144),(442,2576175538225112369901912153579564),(444,722987209224468274106188791845),(448,11953868503918762827785),(450,802216581217963559589350285382),(452,37782510923150869070675997),(453,64382863906313925882445969),(455,35738087759892),(457,7859240803245103390853),(458,125908376657972),(459,292768063391244305),(460,572025879065509935),(462,9335088446873300566118),(464,25389656068923176257732614),(467,1892438),(470,139103322054849),(474,122106193817078851504128044),(475,101554380970543175994441744),(477,968384434159108228),(478,123709488177345),(479,127008023109777),(480,999917878962151559),(482,140202431127709),(483,1013427578131259513),(486,68727731560493),(487,68726725025845),(488,562985690569449504),(496,15368822853),(497,127007486189744),(498,85770296074293),(500,314474552120425325121518387246),(501,314474552415622775944287592494),(502,14647097643379563339782),(503,562979093835259945),(504,1000293937535716012892723871773),(506,4612231004015917965384),(508,224306412503116),(510,8322211925),(515,32946918298147842523758608),(517,9150485846462888058962),(518,1013428127953821748),(519,1013428677844246688),(520,15973589168),(521,68916926151808524284928198),(523,990910129817329812),(524,572025879400980509),(525,7047228249940882546761),(526,9335043405928150999180),(528,1148524020469547165),(530,69827377635407),(532,4685909891720541642807),(533,1139533865389334624),(535,1787976884513071108),(536,38387453479846891496267846),(537,106115557081140),(538,314474552969038610054706028588),(539,1159778962943551258738346680586494669800939526),(541,105785658232685275244003406),(542,4501446956782230888501),(543,846766895603941428),(544,8191327264457543008388),(545,10256777044790457065478),(546,14905541203348301398060),(551,311992023466418580665611681865),(553,38388006841631756521906196),(554,1139537163924217958),(555,106115154313268),(556,8302025743848468717728),(558,7637857366808617689224),(561,139103321989174),(563,126455112474729),(564,1139534415682797773),(567,1148541614534762641),(573,101709120962600),(580,8486515701484524347494),(582,139103590621397),(583,1135037963283595461),(585,2109625644049722315817837926858756),(587,4021858611570007154696),(595,69827377741871),(596,959372835784204340),(597,16980041849),(598,314469716380293918000402497556),(603,139100704587828),(606,1139516821348786321),(608,7379400237759766896661),(609,8523368653386268418184),(610,1013430876934693071),(614,52232909922324),(615,563005484463300661),(616,309503447969474753250602401796),(617,101712879157288),(619,572025875709927444),(620,1842040971433844782),(621,172883549220833401560516293576421726847017),(625,76472859994699926086139924),(626,562985691240636452),(627,4464440855001540378631),(631,1139534415280136349),(636,2576088874563385199977861585756204),(637,9408979014205906165812),(638,139103322087612),(647,3837386691974577856580),(648,85767611654165),(649,1013428677710028960),(655,8080633274370245238932),(664,648571678964129821),(666,3173222820734921252885),(669,490947890425143316),(672,69827377766479),(673,28715308972093318854197292),(674,1013430327178862752),(677,314474552747722727613100793926),(679,123708884222109),(682,6494042131851214160008),(683,1761382),(684,1787975784867209222),(686,4058752127207096115207),(688,5704687635),(689,68725181480980),(693,1031432077814243388),(696,76472970819351584565723336),(697,2029380564179484909574),(702,807170154911494033511581073480),(703,38387195238944507204976679),(705,468430990793498671),(707,8191322743263783526545),(710,562985691240636436),(717,139103053717710),(728,139103590523081),(730,103915527053364),(734,1499262),(737,140203236507838),(739,563005482785480745),(740,8302034753247484936352),(742,8043753304171084284040),(743,101166680801332),(744,118208037281844),(745,69827377619015),(747,53332421566486),(754,16979959860),(757,139102516527261),(770,56826302392136588614729780),(772,76473745596115678473658568),(775,117107988676660),(779,7711207437308577259537),(780,12396648908482947579920),(783,139102986444852),(785,563005483121025065),(787,7379161555776615931945),(788,139103590129716),(791,1139540462392680636),(794,562985690300915729),(800,2287643987311497232388),(802,986407079945412756),(804,213856219611140),(805,968391031362986036),(806,216055242866692),(807,243207025469734916),(808,218254266122244),(810,213858904293420),(811,222652312633348),(812,3318039),(815,1139529467276009619),(817,1031427681043161140),(818,4686035980413466574877),(819,563003285440143392),(820,2089062),(821,47832917008403),(822,1139540462392582301),(823,571987392802971689),(824,3252501),(826,140202833592431),(827,3350805),(828,3186967),(830,3252503),(831,3837251565841264443409),(832,3320765255823988736044),(833,3350807),(834,869299194036617361),(837,140202699505868),(838,3318049),(840,3219749),(841,3252517),(842,455617247499208736162452267081),(844,3350821),(846,3252519),(847,923334141616988300),(848,7121298993149788815517),(849,216057927548972),(850,106115287662644),(851,217707194990636),(852,76472860093848946206097584),(853,222105241501740),(854,224854020571180),(855,127007553093807),(857,213861052039244),(858,3837377677628094717993),(859,222657145061452),(860,65289927296000907241775238),(861,563003834994483255),(863,37479061866046405432614940),(864,563001636575420442),(865,3350845),(867,4648867771589467684908),(869,1148515222295814196),(870,38385719337267581029810204),(872,3219781),(873,3252549),(874,12953329760),(878,3252551),(880,382848854179086342),(882,218259904036963),(883,4503229787092090940668270696914985),(884,217709342736460),(885,4686036001855420047430),(886,77077211823232327721869353),(887,3542180230654153293840),(888,12953518237),(889,3318097),(890,27203967239142594794635270),(891,1004359347591594057),(892,544994935452770372),(893,30225285519868054475153412),(894,3318111),(895,314462765019928638537383469100),(896,139103590424753),(897,125908712857806),(898,210474894029341685010047090692),(899,140202833862860),(900,959377234770149510),(901,3837386691972967055367),(902,846777346602205236),(904,55615199933282455378272308),(909,18135842856281024290144260),(910,69825498570825),(913,4686036001857030864941),(914,32946549349750620708782124),(915,38387896273771601955930159),(916,51682885427219),(919,1892406),(920,454893802491289620),(921,1148513574035103796),(922,16980295892),(925,842263300809064500),(937,76170148956014583069712434),(938,123709890928846),(943,238715522013962260),(949,123709353992393),(950,1139527816062410804),(952,572025878663061551),(953,68727664844877),(954,4612154448319139618824),(955,1076430138319052855),(956,15053106169081231933484),(957,563017030140936269),(958,905329638712156295),(959,37782621563094459889336364),(960,14942434725584272367692),(961,572017631520391230),(962,114357733138543),(963,131404458352765),(964,1139511871331786804),(966,139095066730549),(971,571992889958408224),(972,959370087072161844),(973,15369347124),(975,55615199856721261712932916),(979,441397847418920998),(981,990910679572783156),(983,14905261975772418277405),(985,4686036001855554265096),(986,46733271146501),(987,67294276837966923028887300281303449604),(1018,463922444504809545),(1019,463924093772251215),(1020,125907840344228),(1021,69827377741886),(1024,68726725189700),(1026,463922444504735766),(1028,2039934),(1029,1139527808075669557),(1034,5839167508),(1036,9335115477815639122096),(1039,12953575596),(1040,495453140528439366),(1041,119305065365576),(1042,119305065463880),(1043,571992890495377430),(1044,9408695258289840373905),(1045,16980418780),(1049,17114325164),(1050,468429892288585764),(1051,101709120978984),(1052,391843407506776071),(1056,999917878962102407),(1057,117107988004892),(1060,32989040255012),(1061,387322213545590788),(1065,2039910),(1066,30240126828564),(1067,1819487788119474205),(1071,3837377671029682503685),(1072,831925025839625061987854589985),(1073,2250741493063529701382),(1074,121510330744989),(1075,972890232944377992),(1077,4648867771589668995111),(1080,85768417058849),(1082,69825498669118),(1086,105561640116277),(1087,3837359656632179826705),(1091,631406847849362325410199158806),(1092,463926292795432998),(1096,382841706011574301),(1097,69827377405981),(1099,32989040254996),(1100,8523849788),(1101,17046675516),(1103,571992890495352870),(1104,69827377504309),(1105,125908377215140),(1106,972894631259349128),(1110,572010484829143110),(1111,4095636601008770613294),(1112,887266306565939270),(1113,38387195238940657437827113),(1115,436900845800923153),(1116,109960826789897),(1121,30226466255621554296102916),(1122,55531042127945),(1124,139102919516317),(1125,34088551882790),(1126,139100905914525),(1127,139103053660317),(1128,463926291520200745),(1129,486445941139349572),(1133,3837377660034230853670),(1134,454896551404675113),(1135,46734747541533),(1136,130855843389565),(1137,69822679752751),(1144,1135037963283595468),(1145,106115221553309),(1147,8523849836),(1148,55531042054164),(1149,46732801245204),(1150,1135037963283333292),(1154,68727664648261),(1157,468430989786751023),(1158,68726725189652),(1159,8389492787),(1163,8389287996),(1164,68725181546556),(1167,16980418724),(1170,69825297104947),(1171,30240126844950),(1176,117110270566547),(1177,32989308690452),(1181,4649007398023202455628),(1183,8302025743298780012704),(1184,454892702778236933),(1187,1139516820946346144),(1188,936844940499099784),(1189,106115691372716),(1190,106115557081245),(1191,12684599418),(1193,38387490413869084560539692),(1195,1013428676904648840),(1196,136904298799288),(1200,1013431976446255264),(1201,1013428677844271264),(1202,1013428677844263072),(1203,8302021240249377882269),(1204,106115490054289),(1205,16980418621),(1207,104466222637213),(1210,16980418748),(1211,463918595878494230),(1214,3837283095438514528273),(1216,4058752127208035786790),(1220,544992186539229222),(1221,1148541614803321039),(1224,1013416031379914924),(1226,15369609417),(1227,139101174472878),(1228,69827377872958),(1229,8523409190730717003911),(1231,17114456236),(1233,563009334029361188),(1236,31131979875570177766735876),(1237,495452590638030889),(1240,25994192765705135744663556),(1244,69825498669088),(1245,1892478),(1246,139101174489277),(1249,3837386693623241170985),(1252,122609976590540),(1254,1148524020469465248),(1257,139101174472756),(1259,8389091357),(1260,69827176046639),(1261,129756332163183),(1262,1148524020469465245),(1263,4575283472122610548780),(1267,2361444477154332344336),(1269,69822948237350),(1273,3837386676580274069545),(1274,486445391383175204),(1276,8389009453),(1277,563007134804648013),(1278,8389140539),(1279,468430992672219143),(1281,4685936901221664596009),(1283,3837386691975785865248),(1284,122060556427451),(1285,572013781216305199),(1286,8191178622027588354190),(1288,8522967772538641850423),(1291,544992186538844167),(1292,905332389907144840),(1293,463901001746030614),(1294,3837359659931050475552),(1295,423386197420032007),(1296,468429892288651341),(1298,436900846203306001),(1299,572024229395554366),(1300,69826370822199),(1301,76170591758970140203647124),(1304,68725181653069),(1305,4021840617514677665836),(1307,19647295310230786880356356),(1310,8389353532),(1312,571992890025566240),(1313,53331481927712),(1314,12684615805),(1316,562985691509088288),(1317,6107603012),(1318,468430992873914404),(1320,106115624304785),(1321,463926292258414633),(1323,572025878461554743),(1324,1067410293070143556),(1326,68727664549917),(1327,1824027674583752780),(1328,1783495277937418316),(1330,436900846203641888),(1331,69827377504285),(1333,53331481591825),(1334,4464575966839121977352),(1336,981902929958609095),(1337,562985691710226461),(1338,8389492827),(1339,118207634522244),(1341,68916741666351189388239046),(1343,3837386668332997222436),(1345,69827377872990),(1346,1148556458747240655),(1348,16980287693),(1353,4612154448320548937801),(1360,68726255427661),(1362,463906499438460975),(1366,7674638256168252850309),(1367,4464566955791106752548),(1368,4021840609816753848364),(1369,136903493492920),(1370,53332622712861),(1378,62870636653085369849487496),(1381,10219933115482406223945),(1383,495452590638293065),(1384,4575283472122610548773),(1385,68725181423645),(1390,68723839180832),(1396,4685909879624235933725),(1397,140202632265903),(1398,1013431976714756297),(1399,8117540287063193264261),(1400,1013431976714305681),(1406,140203706294462),(1409,571992890830938160),(1410,139103590686933),(1411,571992890830938144),(1412,1139547610023633044),(1413,118761551667348),(1420,4686035998007800373303),(1421,1139528917520589001),(1422,562980193548083220),(1424,14026547294),(1425,123709488177287),(1426,139102516682909),(1434,8302034751047790600349),(1436,1787976332609732614),(1437,7563957791726800871560),(1439,140201625723056),(1440,2597141),(1441,81917643251765),(1443,3800452665382795665449),(1446,436884902144081949),(1454,562985691710398496),(1458,2089249138005804045390101610545156),(1462,125359158239381),(1463,38386715538020300621275180),(1467,1842018980395655174),(1469,68727664451629),(1470,16617114660564635238629881849370001412),(1471,68723033915437),(1476,463922444773285961),(1480,17114456257),(1481,572025879535558743),(1484,1139536614571647133),(1485,1148524019664003133),(1487,1067409743313969188),(1490,7379346205007988203556),(1491,139103322087600),(1494,139101979811997),(1495,544996034964398118),(1496,544994935452770340),(1499,314455812589494558115252715524),(1502,463926290647785513),(1508,3800484190580187258921),(1510,4058752127208774099017),(1514,139103322218702),(1515,1013431976714739913),(1516,1013427027637182621),(1519,47832447107091),(1520,563017029335531597),(1521,1918587496001439842308),(1524,53331213131793),(1527,68727664549933),(1528,10256777048639016419346),(1534,38386900045993434027507756),(1535,4464566973385440542788),(1537,8486529194685113376822),(1538,2039862),(1541,247606143699950350403966746630),(1547,3837359664329499680836),(1548,454892702778335252),(1555,1918587497101152796676),(1558,562996686692458525),(1561,572025878663061566),(1565,463904850171043881),(1568,27204041026120537960800260),(1571,4095636594410358423596),(1574,572008833883758630),(1575,38387232159450402621153321),(1578,4685936917166730846270),(1579,31131795439656287464644612),(1580,38387232159441056772317225),(1583,1004372540053184550),(1586,69827377856572),(1587,454896551270432809),(1588,69825498636368),(1589,5839167556),(1592,68723436593188),(1593,572024229798355023),(1595,55531444805705),(1596,572013783632502857),(1598,3837377684775725506565),(1599,4464575992130506661895),(1601,68726724976693),(1603,1819524072808636460),(1604,4685972948712528855103),(1605,982955826473883111824445194263),(1609,31435871731112846626840617),(1610,554003234286264358),(1612,240189082819664412155060797484),(1614,468430991934283783),(1615,468430992672546863),(1616,2398355985748178935849),(1617,436884902143926289),(1618,46733606690845),(1624,468412297619251205),(1631,572025877991931983),(1635,563017030409134125),(1637,123710025187532),(1639,123709890871453),(1645,68726725025851),(1647,572024230267854903),(1656,9334921800490532733085),(1658,869298094524956832),(1660,2089014),(1662,1819484489450373164),(1672,31434395847454166983286789),(1674,468400752277233669),(1686,17282053211673979174780475922614108164),(1698,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751536 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138a07dc18109cd 0x1ce408c86e10302 0x2dc39b41b98692 0x7a002c0050dc2) (w 0x20c15b85b3047a 0x6dc0d888b904e6 0x1a3c07d8648803f 0x14fc034801f02c2)) (q (w 0x2c2a882610a7a 0xd2439c8599000a 0x1dc14d84f1083e 0x22e2002c119075a) (w 0x6cc03c80470142 0x9fc188814d02e2 0xc6c0dc80b3007a 0x13b4002822306d2))) (q (q (w 0x2c130853d0a7e 0xd2439c859913a6 0x1dc14d84f1083e 0x2f439b4005875a) (w 0x13c400280010dc2 0xeb43a08119083e 0x187c27684dd0802 0x1608c822100ee)) (q (w 0x1822005c02d0e69 0x1d3427483cb0976 0x11f44bb401f8e6a 0x8ca01ec31d0516) (w 0x7a023c6b1025a 0xe9406e401f86a2 0x1de194820e80d3 0xe4a03cc28707f9)))) (q (q (q (w 0x299c39b40a1819e 0x8941a783e8819f 0x136436b40dd85aa 0x6dc0d8838102fe) (w 0x1ce4526890501ba 0x34413f870d029a 0x183416782e70e6e 0x1d2404980ad0902)) (q (w 0x1d3c39f83cb0042 0x3745d240218e96 0x9fc386814d0e72 0xe943758899059e) (w 0x1d2c3a0858f0e7e 0x79c53a40fb8c02 0x107c0d886b702fe 0x53439c840101ba))) (q (q (w 0x1c3428f838b076a 0xb3c16a82e504fe 0x4f406883a50dd6 0x3ec44c873f0b1e) (w 0x1d04300874b01a2 0x1bbc369838481bb 0x143421840fb8dd2 0x33a08cc4250b72)) (q (w 0x180439f802101ba 0x253c33140218e9e 0x1d0c00384670126 0x1d3c30686010042) (w 0x2e24f800b0ea2 0x163c010c0090e81 0x2c08d40dd8126 0x79e01183a68373))))) (q (q (q (q (w 0x1cfc31082e10371 0x6e63068633066e 0x1d0206ec56f01b9 0x1ce2107c7490b2a) (w 0xd1c3a842218cc6 0x4c0fe41b98372 0x2f8a0fec3df07ae 0xf7c1eb8013006a)) (q (w 0xca40888444806b 0x8f611e86848467 0x986002804d0f25 0x5f426c89d91481) (w 0x29ac4dc86b707f2 0x1ce20bec60d0266 0x6ec14041c5838a 0xade5f0877e850f))) (q (q (w 0x1ce2127c24f0e71 0x150437f416982d2 0xc4600c81ae8603 0x25243658ac50e65) (w 0xcc62c88006863b 0xa21a3c507168d 0x1ce2014c4e116da 0x10b462341c18382)) (q (w 0x179c4928cdf0693 0x25600c8094869f 0x21c43a34351806e 0x17f41a6800a8727) (w 0x1d1a005c6030e8a 0x17dc3a643ad8266 0x241437c400b8016 0xdc37043b18b3e)))) (q (q (q (w 0xb3c21f43b58a6a 0x14a41e043e99232 0xe7622a839c8783 0x1df21d6c3ad0e55) (w 0x2427d441f8286 0x10c600686a8885b 0xff2164c5bb0591 0x8140ed43f587ea)) (q (w 0x4661d5811883b7 0x1dd21bac58f06e9 0xfdc10a43ab8b2a 0x90e1218738842b) (w 0x1ce2122c2450e71 0x8dc39c416382c6 0x9361268738846f 0x1ce2150c2a10e71))) (q (q (w 0x94439c42a7854e 0x8ee11d873884a3 0x1ce211cc2390e71 0x17c39c406580ca) (w 0x16602c873880bf 0x1ce202ec05d0e71 0xa7439c416782ce 0x6460c88738853b)) (q (w 0x1ce20c9c1930e71 0x59439c41998332 0x18e031873882cb 0x1ce2155c2ab0e71) (w 0x70c39c41bd837a 0x6fe0df87388387 0x5d20cfc1a3033d 0x68c15a41758346)))))) (q (q (q (q (q (w 0xace0d182b2856b 0x31920d1c1a3055d 0x2862157c2eb092e 0x16ec39343f780ca) (w 0x30c5658034887f 0x24640ab80a905ce 0x20d463b88f9118a 0x253201acaa106ee)) (q (w 0xcdc14c83630322 0xdaa222c2a101d2 0xd3a233c24f0542 0xa3c149825d0416) (w 0x108c51e835c8417 0x23dc49d434f8a6e 0xd3c299435d94ea 0x337c663820a869f))) (q (q (w 0xd92105c60d0646 0x9140e2447d854e 0x91411d81d4892f 0x16a41c8856c89b3) (w 0x138e12785e089bb 0x1d3a143c0d1050d 0x640af42f785ee 0xb6412c8c7104da)) (q (w 0x2bba0afc6910d46 0xe4424e425990ca 0xb7c616426d89ea 0x127653b84ae8723) (w 0xff2276cc5f0dcd 0x165c46d44f59142 0x7400d885489f7 0x14f616c89328a73)))) (q (q (q (w 0xe6201ec2850079 0x327c2a14285864a 0x254c31f88211506 0x157a192c60d0a9a) (w 0x279a1ccc5a102b2 0x236c0d9853f8092 0xb5c2b980b504e6 0x55460c829505d2)) (q (w 0x150612b894111ba 0x150e127833d08f9 0x157e0aa80bf11f5 0xcfc526850f15a1) (w 0x13fc5a3433f8a9a 0x25d2287c3a50dda 0x15022b2c5a71032 0x1c042b245418b2e))) (q (q (w 0x7e4167862a8acb 0x157c05f87e70b4e 0x274c15382788b47 0x1402687908b53) (w 0x5a448f404d8f46 0x16ac12285e08b5b 0x16ce0a486a0848b 0x1a63a580690e81)) (q (w 0xafe2078545057d 0xafa304c4b1028e 0x151466542bf8962 0x5942d585668c3f) (w 0x144c30f85488c63 0x1c2fd87448c87 0x196e005873c8ca7 0x243c1f483d3080d))))) (q (q (q (q (w 0xd6c1148201051a 0x108c3bc86ad0642 0x14cc3338add0a6e 0x44c329420193fa) (w 0xdc455842298e86 0xfa6040840087a7 0x22618d86750111 0xc0a203c4630e9d)) (q (w 0x24fa181c25716fe 0x1c3a2446388da 0x1fdc20488c28cbb 0x11d41fa8c6b079e) (w 0xcbc3a7466187fa 0xcbe16782e107fa 0x1ed41e586610e89 0x1f8a197c589065e))) (q (q (w 0xe743f584cf03ee 0x8a432e8747065e 0x8c3a2432f8bf6 0x1d0c39f85fb065e) (w 0xe760b18496865f 0xeb423880650639 0x125e2ce8566863b 0x15ae48c836f0ad5)) (q (w 0x18a432ec5890fa5 0xc72314c05708aa 0x1d1c39e82010256 0xea18ec55102d2) (w 0xfd463588150036 0xec32e87d48077 0xc7401dc07b1806 0x1d3c2fe80fd0796)))) (q (q (q (w 0x194c19782290c52 0x10b432e431d8bf6 0x1cf202bc05708aa 0x5a41c987470402) (w 0xd3a100c74f0aa2 0xec1a7c2e70262 0x1d3c1e5820100f6 0x8a418e80570016)) (q (w 0x1cfc2fd8653065e 0x1ccc078856a8077 0x1d3c3fc870704ce 0x11b402b8169048a) (w 0x8c24485890fa6 0x8a432985fb0076 0x1d3a01dc743065e 0x1bea02bc73715a6))) (q (q (w 0x225c42a853d05d6 0x1cdc5cd82c680f7 0x1d141fe873d15a6 0x93c11483cb0bf6) (w 0x3c63a185fd0076 0x172c57584110d15 0x274c59f84330632 0x93c2a182018376)) (q (w 0xee114803b01e2 0xea078c53511f1 0x18c007403b8bf2 0x39c022405d80ba) (w 0x1161e1819900b2 0x66634e81dd0ca1 0x158432882110d4d 0x86e187821a8453))))))) (q (q (q (q (q (q (w 0x99e12f84790bdd 0xc3e12b82950ae5 0xa4c148825d0d8d 0x84e10981b48633) (w 0x2ac2145c28b1915 0xf3c48c83ef0812 0xc761708257099e 0x212a0d3c1a71231)) (q (w 0x15846a2832f8062 0xb1c13483028787 0xf0c0da81af0b32 0x15841f78273124e) (w 0xb1e6a282570422 0x195434c83790529 0x18443878715055a 0x189448b8d150bce))) (q (q (w 0x158c3108919034e 0x4e609c890c86f3 0x1edc33380490c31 0x4e405b81050c92) (w 0x1bcc38a86bd05e2 0x1a3c34b86990d26 0x21ac0d881b502c2 0x122a1bcc3790572)) (q (w 0x1b1a1e1ccb11a2a 0x179c308855b052a 0xa5631089190c4a 0xa421e7c53b1219) (w 0x30a208c25f014a 0x292a216c2f11682 0x108c1ae893b0ab6 0x10b408285330a6e)))) (q (q (q (w 0x21ac0d883cf0822 0xde44fd82950572 0x14da14ac3c3058e 0xd761ea8051026a) (w 0x19343468383016e 0xcb436286c90da2 0x7940d881b70302 0x158c48c86250812)) (q (w 0x2de0e381c90786 0xe0c1f98a310875 0x1b4434686fd06ba 0x200419686c50d92) (w 0xbbc0f481b714ea 0x7241e180b703c2 0x16844d140b7838e 0x2de14a80b702a2))) (q (q (w 0x2464312801b0559 0x23c1db41518ac6 0x4e41788107020a 0x1a4c37987150d7a) (w 0x6b40b086970d32 0x122a047c5970b32 0x243a082c90d055a 0x1c141488485055a)) (q (w 0x6bc0828411065e 0x21ac363820d011e 0x165c0a882b9058e 0x4e2047c0b70b32) (w 0x1954132870f017a 0x7400b81ae817b 0x122c0098310802f 0x23c05e817b002e))))) (q (q (q (q (w 0x166416381510572 0x246200bc0b70b2e 0x9ca00dc5630036 0x7646582110ac2) (w 0x1bd2047c5c30e95 0x95c1f740b78096 0x18840f4861c817b 0x17e4160803a820b)) (q (w 0x11243bc403b8ca6 0xd5433385370c32 0x1ab4379870f034e 0x41e4fe86ab0caa) (w 0x74101831d0d8d 0x4e64fc8d450422 0x27e41188225020d 0x30c0528640820f))) (q (q (w 0x4c41aa85630036 0x1bcc01a861906a6 0x1a9c3558aa10ce2 0x8c4112810713fa) (w 0x11bc395401b93f2 0xee01d8742806b 0x175c35b85051449 0xc8404886a70516)) (q (w 0x78c6518a6b05aa 0x24609983d10462 0x105444b82cf0c5d 0x13cc58584950166) (w 0x5460b481be820f 0x26602f806f0131 0x69e0e48a331905 0x1cfc0d6c34f0e6d)))) (q (q (q (w 0x1f3c6528768835f 0x132c20041b78f62 0x7262fd8750838f 0x1cf20f0c3230769) (w 0x9960f082038c06 0x1d3a145c509093e 0xed418d823319e2 0x93c09f84450e7a)) (q (w 0x142452f828b0e7e 0xa2e0e48a43093e 0xa4642a86bf112d 0x27a145c28b0a65) (w 0xa2c3a1409f87d2 0x4f459d809e8517 0xa2e1458740813f 0x23e447d831703f1))) (q (q (w 0xfb40008737017e 0x290c35b8a610d2e 0xa2c0e485030a12 0xa2e3a087430a66) (w 0x27c14ac4610801 0x99204fc2511676 0x9960e4849f0e3a 0xdc41bb848301f1)) (q (w 0x95c5bb81fd0aba 0xb3c18680ac81f3 0xed418d836883fb 0x93c156c71d0256) (w 0x99439f81fd0406 0x7f6145849f0392 0x19ec24585390c99 0x95c01b8bf10a6a)))))) (q (q (q (q (q (w 0x7f43a042658ac2 0x6444cb41fd8e86 0x15c4a3873e8573 0x4ac43888370e7a) (w 0x992160c28b03fa 0xd340db83118646 0xb040fe85fb093e 0x11dc17484f8836f)) (q (w 0x237c0c783b50916 0x1e843ac871d017e 0xc761b886fe862f 0x225c12682cf0559) (w 0xc5c3a08511013a 0x7f4145849f0392 0x6de3a181b70582 0x1a020fec31b04c9))) (q (q (w 0xf742668427041a 0x25c13482d105ba 0x14422888b71486 0x8c40f18ca30cfe) (w 0x1a7c20040978266 0x161c09085290216 0x233418a834500fe 0x1fe464813d01d2)) (q (w 0x20403885291419 0x1c609e80e908c2 0x2de1eb80b707b9 0x16e41d185e303a5) (w 0x6140d9410b98e6 0x2e6439f404b8096 0xbca090c74f0e92 0x1d242d3807100fe)))) (q (q (q (w 0x228404b872b0e9e 0x1cac19b84bc80e3 0x1fe228874f0e7e 0x12bc1cf854b016e) (w 0x158427f850301d2 0x14ba04bc6b50e3a 0x1c404b836100fe 0x72439e84c90d6a)) (q (w 0x1d040db852d0c0e 0x2b4c2d187f280e3 0x5ac02b407f8ed2 0x1ad428881f9059e) (w 0x1efa04bc1b700e2 0x2b4c0fc87b912d6 0x25c3ad84c10abe 0x782038c1b700e2))) (q (q (w 0x25e24f81c90e3a 0x181c3f982b302e5 0x7205bc7b10506 0x2dc05e8139002e) (w 0x17ec24f87b1027e 0x60415d40179a8a 0x7644b82910dc2 0x18ec31c80f907f1)) (q (w 0x2de38e852f0a06 0x8a42688039124d 0x226408883610a96 0x1cfc17c872a81f3) (w 0xdc405b41398566 0x4e405bc87f08a2 0x127c303801d0a6a 0x19bc38e85610506))))) (q (q (q (q (w 0x351407c80fd002e 0x5c33786b50ac2 0x5e03881b7012e 0xc8c6508037146d) (w 0x1024180401d8cde 0x121c14884d7121a 0x158400e866f0916 0x5c3a040979a8a)) (q (w 0x237c18e848a802f 0x2fe38e80bf0ebe 0x53c0a989e709cd 0xb3c3b188490306) (w 0x1d643378a510aca 0x3e639683270636 0x1d9c08889e7058d 0xc9c04b80b701f2))) (q (q (w 0x7405f86b50ec2 0xed43378d450ac2 0x17ec24f807f0e3a 0x7600b81b700e2) (w 0x157c0c7896b0f71 0x5c00e875b0ea6 0x5e0db807104ae 0x311a00ec13d013d)) (q (w 0x214c3a64071840a 0x5040fa85c880ff 0x16400740978a3a 0xc1c0fa8400813f) (w 0x131420040b78282 0x147405fc4690086 0x4e6152860a81f3 0x9c20a9c2390aa9)))) (q (q (q (w 0xce41b4416b85d6 0x4fc2224173827e 0x145428d82a88303 0xa6415c8364830b) (w 0xa840748337031f 0x63e150818e83a7 0x78616c82eb0d4d 0xe341ff83b30b99)) (q (w 0x2fa031c25900c6 0x61625884e9030a 0x3e20f1c4f11055 0x10c207cc4b109d2) (w 0x12d40218ba714e2 0x2be057841283eb 0x95c05a80bb1361 0x4c416f8b06840b))) (q (q (w 0x4fc1218cf4841b 0x76c0da423191e6 0xf04007423982fe 0x6f40d081c48487) (w 0x96630487468343 0x1d44138ca030405 0x3c619180f08517 0xa4609f894d06c5)) (q (w 0xa6623684b90c85 0x2da154c6af0b65 0x253205bc4eb078a 0x8c64798231046e) (w 0xd9c1b58237132d 0x2e44432823e846f 0x54c0ea423f939a 0x25604a884882a7)))))))) (q (q (q (q (q (q (q (w 0x11d42428c790de9 0xae60968664855b 0x9ae135886304dd 0xa9411b89bd12d1) (w 0x1d44332873c846f 0x26440e781a084df 0x8da160c28305fe 0xa9437842378286)) (q (w 0xb1e02f809e854b 0x8ec0c98177037d 0x17ac02e800f039e 0x436004810d0cbe) (w 0x151430f89610801 0x5040bbc4bb0a26 0xbe6246860a85e7 0x1cdc28382370a61))) (q (q (w 0x93c06a874f054a 0x134c3a885070e7e 0x35614d87450e9a 0x1d442fb80e50e79) (w 0x1d1406a807f0e9a 0x2d1c39e407f8536 0x1d4428388530bee 0x1fc14d87450e9a)) (q (w 0x34e069874a80ff 0x16ac22388b10ad9 0x3561d2824502ca 0x1fe3a685f100fd) (w 0x3962808505089d 0x1d340b2c0110e7d 0xa6c0d28744846f 0x1d040048748834b)))) (q (q (q (w 0x8340868736848b 0x8dc3a787410ea2 0x1d42086c74d180a 0x694086823714ae) (w 0x1d34602807f1046 0x4363a685f10e86 0x4430585f70345 0x43403f88230e9a)) (q (w 0x1d3c582801e80ff 0xbcc09587370cca 0x17dc3a8873d02ee 0x12ec09c873f0be2) (w 0x7e3a6829b0e8e 0x4363a6825502ed 0xd343a681a30c15 0x1d3425d8283021a))) (q (q (w 0x434602874c821b 0x7e03f8747003e 0x2c22086c19d15f9 0x22c3a6880b1686) (w 0x443a3873f0ea2 0x17c400f807f0e9a 0x1d0c3a68c050e9a 0x1e4404874c803f)) (q (w 0x301400f829b0e8a 0xb04602407f8e9a 0x1d1c269873f049e 0x1fe3a685f300fe) (w 0x4e63a684f51011 0xa6c3a2801f00fe 0xab428687f480ff 0x1d344298a1b01b2))))) (q (q (q (q (w 0x1d1400f84750276 0x1d34404807f0536 0x14ba03fc74d180a 0x1cfa09dc53310c2) (w 0x1d3403f80110272 0x7e14d8745003e 0x1fe1f380ef0791 0x8f2077c6eb14bd)) (q (w 0x25a417d830b103e 0x7c00b87428273 0xe944438804802f 0x68e13087a4833b) (w 0x1f62026c04d0f99 0xd244cc41a38346 0x1d3a0d2c32b0ff6 0xf6a002c407000a))) (q (q (w 0x542f781370946 0x1ec37280010a72 0x78434e885504ae 0xa541254237912e) (w 0x2944316881f09c2 0x25e4648096847b 0x3192125c42505c5 0xb8a12ac2eb0b42)) (q (w 0xaa2130c71914c2 0x277214ac5df0f0e 0x166c41542a58612 0x169c2ec85e10872) (w 0x63e4a5818e8553 0x2fe25884e9017d 0xafa156c47f0649 0x299435b42c18292)))) (q (q (q (w 0xbce52189b914be 0xbca17dc3a70e95 0x27417942ff8262 0xb7408b8b02860f) (w 0x143428381aa822f 0xcc08a80370756 0x56c35382150332 0x215429e8897046e)) (q (w 0xce00f860d00ee 0x311c0c68539182d 0x2e4c3948197143e 0x95c00385070712) (w 0x45600f860d00ee 0x2b617d878d0159 0xa5428f80750351 0xbb41b48737103e))) (q (q (w 0x1d1c36a80ad059e 0x1d2c01980b3022a 0x1d0c127878d0e9e 0xce17d801f000e) (w 0x128c250824b07b1 0x14e400a85ef026e 0x1a9c5be86e50002 0x1c5c12b88550a7a)) (q (w 0x1dc0af869b03ba 0x4c1ec40758c1a 0x10bc2e984250a72 0x65c19a82e30d4e) (w 0xda2056c60d00ee 0x266418d824f148a 0x143428385bf0daa 0x57c38b8075015a)))))) (q (q (q (q (q (w 0x1834019859500ee 0x1cbc39f878d0e9e 0x44400f82fb0e96 0x1d2c39786690ea2) (w 0xce17d878d0e9e 0xbec019878d0115 0x48a019c74b1376 0xa3c294808101ae)) (q (w 0x138418d84010596 0x28c316836909e6 0xbcc32b812b013a 0x1d44592873710ae) (w 0x1c2c16782570bf6 0x247c3a4854d10be 0x93c42a8897029a 0xf2c3a380170e9e))) (q (q (w 0x14019858f0412 0x7c2fd87510e7e 0xaa43a4407584ae 0x2ec5db82048117) (w 0x1d445928737016a 0x153438587450bf6 0x95c10480750116 0x1d1c00b874f049e)) (q (w 0x14019858f0796 0x1d142fd87510e7e 0x74c39e4075803e 0x93c3a2874f00ea) (w 0x11343c040758e7e 0xf6c1ef89270af6 0x14e400a808b81be 0x7c2c780030002)))) (q (q (q (w 0x17bc1568656802b 0x1ec2a6870b1526 0x1a8c355867b002a 0x282c12b88550a7a) (w 0x5600f858f0c1a 0xc29c80130115 0x2a0a009c01f0b1e 0x17bc2bb857901de)) (q (w 0x95c30684110152 0x4a03dc01f0b1e 0x19cc03d80c50002 0x224c50581cd0d56) (w 0x31c41a8828e8003 0x2009c257064e 0x5400986a30cf6 0xf2c00b88930902))) (q (q (w 0x1d142fd87511416 0x4e00f80330b1e 0x266401b85b907d9 0x5241b487430636) (w 0x1a9c39b82cf0582 0x282c29e8b1d112e 0x1de200ac5fb0ea2 0x157450b86eb0b72)) (q (w 0x3042ac82070752 0x1ab430487430172 0x17ec3a88a0b0d4e 0x54108801f0b1e) (w 0x93c3a280130e8e 0x4e01980750e7e 0x1d4444981810e6d 0x1cf439f824f0bf6))))) (q (q (q (q (w 0x4e3a280750026 0xc052880b0e35 0x2a94351867b17e2 0xc8c01b882704ae) (w 0x1d142fd87510066 0x2541c740038026 0x209c106800305a2 0x17ec3a88323006e)) (q (w 0xe24080130e8a 0x61425881070ae1 0x540018746802b 0x1d22001c7450796) (w 0x1d1c39b81e301e2 0xc3a181b71122 0x17ec3a883cb04ae 0x1caa001c0130e8a))) (q (q (w 0xc10140158336 0x4c45087450e9e 0xe3a285fb0ea2 0x5340ac891f0e91) (w 0xaa45d887488027 0x7c019884903d2 0x3a40c740378006 0x5c00980370e7a)) (q (w 0xf2c3a780050e8e 0x7c3a280330b1e 0x1cfc127800303ae 0xde2a683988027) (w 0x1d4400981110405 0x4e00187450bf6 0x4c00181170405 0xe3a285fb0ea2)))) (q (q (q (w 0x1bac08c83750869 0x7c2c78c79074a 0x1a5436a84668027 0x4c39e8837066e) (w 0x163c001800705ee 0x4e39f801f0066 0x1d639b8b9b0741 0xe24605810d0e8d)) (q (w 0x67406c807505da 0xbdc12b8c9d067a 0xcc2c78003000e 0x1d4467c824f003e) (w 0x138a009c73f0026 0x16743678385088e 0x1bac63c8c650d66 0x1cfc1d2811904aa))) (q (q (w 0x1c17b801305d6 0xc00f80330b1e 0x33e412b8b7e80eb 0x4c03a807b8ea2) (w 0xcc2c7800705ee 0x11a009c003003e 0x2d741ab83a10ca2 0x645b2803d0cd6)) (q (w 0x3274552858d09ca 0x7c2c7800704ae 0x22842de401985c2 0x1c17b80190e7a) (w 0x7c019858f0006 0xb0c45640198026 0x228403d403d8c1a 0x1c17b80130032))))))) (q (q (q (q (q (q (w 0x7c019858f0006 0x276411a84fa8007 0x1bc2009c60d003e 0x15c30382830566) (w 0x6600f861b0006 0x1aaa019c3e50b8d 0xacc1938139060e 0x181c1418c3b0cde)) (q (w 0x7c00185fb0ea2 0x19b410187450aae 0x1d141e580170b4e 0x11e00f80030b32) (w 0x192421f825b04d5 0x19b438786130e6e 0xdec2ce85a513be 0x153402589f506e6))) (q (q (w 0x11c3a4815511a2 0x143a380170216 0x16642fd87510796 0x1d142ab801f0006) (w 0x9c42ab40478e9e 0x1cfc00185fb0ea2 0x29b2023c745008e 0xd8c11182531172)) (q (w 0x4fc0008897059e 0xc6c19382330cb2 0x181c1418c3b0566 0x224c39b85570796) (w 0x17ec3a88003008e 0x1d14101801f0e8a 0x1d1424082590e7e 0x6410140018e7e)))) (q (q (q (w 0x1d1439f80010e86 0x1d4402388a1008e 0x80a000c7450bf6 0x40a7804b061e) (w 0x1d1400f80030b32 0x19b45cf81208033 0x5c00c873709ee 0xf2c39f80050e8e)) (q (w 0x53c00f85990e8a 0x1d2c3a780030002 0x17ec1454017874e 0x1d2c00b80030e8a) (w 0x2f41014017874e 0xc3a28001002e 0x16740a685668003 0x150420c830f0e92))) (q (q (w 0x8b415986f10e6e 0x1c17b86070506 0x7c00185990002 0x5e3a5872f0e7e) (w 0x1d4200ccb210bb9 0x5e3a585f9002e 0x5c17086691135 0x1664000800705ee)) (q (w 0x1aaa00bc01f0006 0x1a02023c7710422 0x3ec0d380510472 0x15e00f85990dd6) (w 0x15c0aa8c710649 0x46437586b7008e 0x7c2cc800718f2 0x29d415e4047874a))))) (q (q (q (q (w 0x7c0038ab1070a 0x15e35686d7074a 0x16dc2f486f70c8d 0x1d61d289810b02) (w 0xcf403a818319f1 0x7c00185990002 0x14407d4075802e 0x11c01b82af007a)) (q (w 0x1c63c81190dd6 0xde1d2801f0b32 0xf6112858306ad 0x1c7c31085c10119) (w 0x84402b86ad07e6 0x11e01b801f0b32 0x2224633837b18ad 0x25da023c04711a2))) (q (q (w 0x17b412d8d150c9e 0x2f41f7822b0096 0xf4023814f02d6 0x1d4403a873f05c2) (w 0xbdc00b83a5006e 0xc2cc8001000e 0x68c3e84001803e 0x5e032801c8007)) (q (w 0x18c32f82430801 0xde4648b1b0966 0xc011802d0099 0x16e41d740038856) (w 0x1740c881c2807b 0xa8419b89310522 0x5fc64a863c808f 0x93c023404b8b76)))) (q (q (q (w 0x13601d87ce808f 0xa6202bc3cd16f5 0x11642a74063828e 0x1d627584b906be) (w 0x1fc28b83870801 0x1d60a0807480f7 0x1d52045c523016d 0x2360048bd7150a)) (q (w 0x21d439240958a46 0xcac63988d113ea 0x4c12a8c71034a 0x1082009c60d02aa) (w 0xe4439b40a992de 0xef439f800d0e86 0x12ba056c0010e82 0x118c26f8a710d72))) (q (q (w 0x2c8c0568141166a 0x1d0423684b50a3a 0x17ec44d40ad8002 0x119422d81c68167) (w 0x16742cf85db064a 0x1b742be861d0b6e 0xb242a681e118e6 0x17fc39e874b0126)) (q (w 0x17ec3a8860d0c06 0xb64175801f0e8a 0x914170873f049e 0x1d1c00087410012) (w 0x4d422581ec816f 0x14cc2978a830d82 0x195434486ab14be 0x62401c8584817b)))))) (q (q (q (q (q (w 0x18ec2ff874b040e 0x2f45f0877b0bd2 0x8a40e6868701d6 0x30405c807704ca) (w 0x4301873d0606 0xbac2fd87510c1a 0x1d0c17682e105b2 0x2b43a380b3016e)) (q (w 0x225c10140398e8a 0x12d400684ef0316 0x100203bc0010e82 0x13c446684c509fa) (w 0xb7c03b40ad8086 0x1cfc11d80ad0e6e 0x1d0400284b503ea 0x1cf203bc74f0002))) (q (q (w 0x1d44056c603160e 0x62c0fc40b38bf6 0xe4c05940b78e86 0x5c1d680ac8167) (w 0x17ec3a880b31192 0x1dc3a780010e82 0x9203bc7450072 0xa8c328820502b2)) (q (w 0x2ec05a870b1092 0x1d2c049854d112e 0x1d4412280090bfe 0x1d0400f87450bf6) (w 0x1cdc05b82570002 0xe43a784ab0e7a 0x16bc10e4025803e 0x10041b483e3103e)))) (q (q (q (w 0xc34464813f0462 0x1d142fd8025175a 0x1cfc12780010e82 0x9601c874f00ee) (w 0x5e45d7803d1311 0x1944051805d037e 0x1a8c353814d0db6 0x1c2c4a082a304d6)) (q (w 0x17fc3a580930a9a 0x7c3a285fb0ea2 0x1d2412780010e82 0x25d417482d704ae) (w 0x1cfc255873d059e 0x1d3c012873705be 0x80a01ec01f0072 0x17ec3a887430622))) (q (q (w 0x1d043a7803d006e 0x1de3a280390002 0x4fc39e81fd06d1 0x1dc39f824f0956) (w 0xdc3a18025059e 0x43a0874f007a 0x9600f87450072 0x29c429483c10939)) (q (w 0x1264270859b071a 0x100201bc4b3082e 0x266c38440398b62 0xf625c805d12ae) (w 0x19426188a50801 0xae4095872b0512 0x12e4236863304de 0x127c1e386010e7a))))) (q (q (q (q (w 0x3b43a780010e82 0xa62032c01f004a 0x32403a40778daa 0x1dc39f80650e6e) (w 0x127c00f83c7007a 0x43a08747004a 0x311c2128c68807b 0x180439e8111032e)) (q (w 0xf428387711726 0x94076874f0ade 0x1b443e403d9376 0x7c01182f70002) (w 0x2a1403d40658e8e 0x240328751011a 0xf1c23684b9005a 0x9424f801f0e8e))) (q (q (w 0x19601e80010e82 0x1cdc45080470e7d 0x1d0424082f71126 0x11e012801f0002) (w 0xff4003847501e5 0x1cf421e821880db 0x11c30681190a9a 0x1b43a182f7048a)) (q (w 0xf43a580010a0e 0x11e00f802500ca 0x1740e0406d8b7a 0x36c0a680a302f2) (w 0xac417084e50742 0x9143a086070e7e 0x120417b83890002 0x194036873d193a)))) (q (q (q (w 0x1d4401d80dd004a 0xf43a5801f008e 0xf412782a4807b 0x1b439e83890e6e) (w 0xec240800905ee 0x1d0403280470ea2 0x9600f80250002 0x155a01ec3fd05ed)) (q (w 0xef439f4047977a 0x1d042ff874b1406 0x17ec3a880250002 0x1963a386030e7a) (w 0x188c39f8bd90065 0x1d1401e8025048a 0x1d0400f8065078e 0x4a019c7470002))) (q (q (w 0x11c39e40139142 0x1d143a480250c06 0x6cc0ed853e808f 0x30469689a90362) (w 0x1644639845304d2 0x1834310821103ee 0x1d44012856100ae 0x1d0c01987450bf6)) (q (w 0x43a080470012 0x15e3a28557003e 0x15c3a784ab003d 0x94501855680cb) (w 0x2da036c5fb0ea2 0x1cfc4ba82cf061a 0x1d3c032873d00da 0x1d14023800900ae))))))))) (q (q (q (q (q (q (q (q (w 0xca023c0010e82 0x11c01e80250026 0x2a43a84013803e 0xb3c14181b90026) (w 0xbb439b86230e7e 0x11c01e80250b8e 0x34440534013803e 0x1c2838c33066a)) (q (w 0x2ef4398874b1376 0x4c39e82571072 0xf42cb85c705da 0x7c01280470066) (w 0x32fc5f083408027 0x11d4283860d0b22 0x1d0c3a883f5000e 0xf400982450076))) (q (q (w 0x7c0128001008e 0x10945ff40018066 0x15fc62640138ba6 0x962788096803f) (w 0x1eca019cb1b006d 0xe2c2004037809e 0x31e44a940478a3e 0x60c2764057959e)) (q (w 0x84c32640658646 0x37c26d867b0456 0xa4c1d4825d0156 0x60c62c85bb113e) (w 0xc8c2cc81eb0b72 0x1d3c00085ac80db 0x64c02c815080ef 0x228a03dc0010476)))) (q (q (q (w 0x1cfa046c00102d2 0x1d2c036809783e2 0x17ec3a8802d0bfe 0x843a782030002) (w 0x16a2016c06700ee 0xb414d40678002 0xb6016874c8147 0x29e00082ab05f1)) (q (w 0xa7c10b88b30e7d 0x1d2c58282f90e8e 0x1d1400080a70be6 0x2024051874f005a) (w 0xb3c023402d805a 0x4f42ce846118ca 0x136439585d90bbe 0x16e4068873b02fa))) (q (q (w 0x29744cc87370b6e 0x17fc000860d0e96 0xc8c0008169005a 0x1d1c20680ce808f) (w 0x11c0008745005a 0x9e2023c7450e7e 0xb4051c899059e 0x5a402382a70002)) (q (w 0x1cec0ea40478002 0x311c39b81ff01a2 0x16746328cdb05ce 0xdd428685670c62) (w 0x9144cc81df0ff6 0xb40b4860d0aa2 0x1d3439f80010646 0x40a540a7808e))))) (q (q (q (q (w 0x2b600082cc8153 0xa1c39b80a90e8e 0x11c053834d054e 0x11e000802d02d2) (w 0x5ec0d8814d04fd 0xb3c16a8071188e 0x2664627889903be 0x1c600083230c1a)) (q (w 0x29e3a2806d0aad 0x1c2059c551048a 0x226428682e71086 0x154412285990ff6) (w 0x40598323005a 0x2ce023874d0e7e 0x4a4007808503a9 0x9fc40f8171060a))) (q (q (w 0xa4c27f80d70436 0x6ec068802d0ff6 0x40c185d1027e 0xb4194811e810b) (w 0x155a05ac00101fa 0x2161a680b5010a 0xea40558b390d4d 0x27cc149828d0b76)) (q (w 0x2ae0c185991332 0x6c4349804f02c1 0xca44f386a714da 0x42cc81830156) (w 0x4144eb8557009f 0x1d1c042873717d2 0x9143a2834d0c1a 0x1d14304802d0aa2)))) (q (q (q (w 0x27cc6448580810b 0x1d2c03483a50306 0x1dc408f40698b32 0x2d60008c330296) (w 0x151c1b786170e55 0x1563aa849b00aa 0x15422f85c511c1 0x146438140558b32)) (q (w 0x12442a440b78a42 0xda42b385690baa 0x2dc02a827504ee 0x2d43a386d5015a) (w 0x914034879b103e 0xd3401685510012 0x2cc3a68001010a 0x183c13e4047808e))) (q (q (w 0x93c0de81c5007e 0x27a01fc00102d2 0x2040638461155a 0x66c395801d027a) (w 0x1cec1e2874709b2 0x4295816901a2 0x3441e2826d0802 0x131c016834f0e6e)) (q (w 0x17ec3a380210796 0x15600080470ea2 0xfe39f847b007d 0x75202ac00100aa) (w 0x2bac3aa84011412 0x354419899f0a46 0x13742fc874b0226 0x1d1401083cb02d2)))))) (q (q (q (q (q (w 0x1543a880010bf6 0x1d2a02ac74d008e 0x1a63a285f90a1e 0xa4c147817b19f9) (w 0x842cc80688103 0x1d343a885fb00aa 0x32c13e4021808e 0x80c3a240478002)) (q (w 0x8439e40558042 0x12a432d873e80d3 0x52c2de40858002 0x1d1c0428737069e) (w 0xb402a802100d2 0x400540218002 0x1cfc36a84568017 0x84000852d0016))) (q (q (w 0x1d142fa802180d2 0x1744121886480ab 0x182a034c0010f56 0x21600080210556) (w 0x1cdc395807b0b69 0xc8c2838b4d116e 0xb3c1ca8047001e 0x1d04155816904c6)) (q (w 0x8425d8747011a 0x15439e88090002 0x1caa023c021010a 0x5dc095814501c6) (w 0x11c02a8b190e8e 0x82016c021005a 0xb639e802d1012 0x202201fc001007d)))) (q (q (q (w 0x243a0803f068e 0x84016885300aa 0x182c10b873e8013 0x401087470976) (w 0x2639e802d0012 0x2600485f70041 0x1d3c010c49711ed 0x1d3401d8751123e)) (q (w 0xb600081690012 0x29fa01fc03b0e99 0x1a0c37140478b22 0x97c4ff83af01be) (w 0x227c14985b90aea 0x60c0f5806d18b2 0x1e144cc40558646 0x14a41a5407b8e9e))) (q (q (w 0x39c03e805b08ba 0x232409e800f0072 0x1e0a01cc0010f12 0x142452f84db080a) (w 0x1ebc12082d30a6e 0x1cdc1ac87970a66 0xe202dc32310e2 0x11c403d891f02e2)) (q (w 0x1d4439e8323069a 0x43a680090076 0x132403285568073 0x3dc395805b0072) (w 0x1d1415a803b0ea2 0x243a6873d0e86 0xb61a6802d0a5a 0x11ec0b480a30e9d))))) (q (q (q (q (w 0x1d4400080970002 0x100201cc0090076 0x4a420180f5010e 0x39c27f8a33024a) (w 0x3c3fd8a2710ea 0x3f409f85d10d9a 0x1ee00081e90c1a 0x242c10f86671561)) (q (w 0x7a46398047095a 0x183431082db11ee 0x1cdc2ff874b0b22 0x5bc0b8881f00f6) (w 0x23dc2ce8567029a 0x18343a1873f0c42 0xec3a885510e9e 0x404b80010012))) (q (q (w 0x325431b828c808f 0x11c01c407b8bce 0x1d3401687450e7a 0x12141f088f6805b) (w 0xec3a8803d08ea 0x1d3401680090e86 0xe60008304805b 0x2722023c0090e85)) (q (w 0x10a440440858782 0x1cf439f85f50e8a 0xb402383cb0022 0x1cf403c81f2810f) (w 0x1d0c0438741005a 0xb601688090012 0x1e600082fd04f1 0x9f2043c3fd0e89)))) (q (q (q (w 0x40b6408d8002 0x27e000827a812f 0xa02051c001042d 0x406840b38002) (w 0x2e600080ca816f 0x30a05dc00104e9 0x417840bd8002 0x30e00089d28183)) (q (w 0x11ea062c0010625 0x414f40c78002 0x32e00084328193 0x1742068c0010b9d) (w 0x430240d58002 0x36600085e481af 0x12da013c001004d 0x417a40db8002))) (q (q (w 0x37e000833281bb 0x1b2a071c0010c95 0x41a140e98002 0x3b60008c2681d7) (w 0x1a92077c0010e21 0x414b40f18002 0xae000802a81e7 0x1b3207dc0010819)) (q (w 0x43cc41078002 0x436000860e8217 0x742088c001023d 0x43b641138002) (w 0x45e000879e822b 0x33208cc0010375 0x415540cd8002 0x4860008168823f))))))) (q (q (q (q (q (q (w 0x59a092c001054d 0x414e41298002 0x4d600081628257 0x11f209bc0010441) (w 0x410041398002 0x52e000839c8293 0x20a0a7c00102b9 0x400d40838002)) (q (w 0x12d403687408003 0x17d439f874d00ca 0x243a38735000a 0x11c1fe874f005a) (w 0x72439a401b80ee 0x6e00d874f0012 0x2401d80210ea1 0x6c2fa874d0242))) (q (q (w 0x47c4ac802a8043 0x843a280230e9a 0xb400481210e8e 0x164c6494021808e) (w 0x17b412e82b68057 0x227c14285d303be 0x18340c18c590646 0x275c1e940778b22)) (q (w 0x23dc082897d0472 0x259c39588b90e6e 0x10043a0844708e6 0x25941de8963081e) (w 0x1d4430685510daa 0x1d342c880090076 0x2aa0a8c7470bea 0x60c146825d020a)))) (q (q (q (w 0x88c0da41558c1a 0xb3c027836900a2 0xc9c36a8899020a 0x12d43a081550636) (w 0x183403b873f02a2 0x1d3401d85910ea2 0x242a8849f0bea 0x1d1c0c180470036)) (q (w 0xdb2004c021005a 0x265406781ef0282 0xac3a0404f8ea2 0x1d4439f8323009e) (w 0x1d3430585f10146 0xe9462c402b8046 0x28c056404f8b26 0x17c43a8804f0e7e))) (q (q (w 0x8c3a6802b104a 0x843a380090e8a 0x2600d8047005a 0xd2200dc02d0e8d) (w 0x1fec4cc82d505ca 0x79c3a640219132 0x24023874b0be6 0x47c4ac40098036)) (q (w 0xae09280ac8037 0x27a004c0090e79 0x1343e5402d8232 0x1460058008809b) (w 0x93c06581910379 0x4dc090873f0256 0x1d32028c0510012 0x24300874b0662))))) (q (q (q (q (w 0x2408d804700a2 0x1102004c0090bee 0x72023c0e30966 0x1f402c812301ea) (w 0x282028c13d01ce 0x4f4028800f0132 0x13fc0be872b04a2 0x1cdc06a8a57144e)) (q (w 0x1d3c306832314ba 0x2140234059856a 0x12cc58d80b9021a 0xfc45a640338066) (w 0x1cdc438807785fe 0x4f400a407d8646 0x1f427b80c5004e 0x2402c80330e82))) (q (q (w 0xcc03e8740802b 0x12cc0344059822a 0x1e40a9406981c6 0x4a404b805f00de) (w 0x1cac09e8051001e 0x29c27f850902fa 0x35403487410ff6 0x1d3c3068a5d0e6e)) (q (w 0x1cf4191801500b2 0xc8c0988076802b 0x1d3400a874280a3 0x180c3a3873f0e8a) (w 0x22bc51440158e8a 0x28840fd405981ba 0x2ad429b835b0a12 0xcfc02c405f85a6)))) (q (q (q (w 0x7645218a1d11c6 0xc8c43a835b06b2 0x17a02cc37700a2 0x21d40988ae900a2) (w 0x29405e40518646 0x1214105867706fe 0x12b4180895307f2 0x27f44cc8aa1144e)) (q (w 0x1d3c3068bef0c3a 0x1d24028832310ea 0xdf44ef405f8012 0x1d2c0a68a4d1762) (w 0x289c0bc85ff037e 0x238c06e86150576 0xd6c1ac81d90446 0x21d402e8017075a))) (q (q (w 0x14439b80d50646 0x72037c0090e92 0x1d0402c83ad058e 0x17c30d88c900de) (w 0x1d24028873701aa 0x7639e8009002a 0xa4c0da803101d9 0x289c256817b1a2a)) (q (w 0x2fbc30e80010042 0x154191860d069e 0x3c04d839a8003 0x11ac03980cd083a) (w 0x4f41df8401119e 0x1d2c06a80c51192 0x43a7805b0e56 0x5424080f700aa)))))) (q (q (q (q (q (w 0x639e8009003a 0x400ac5ff0125 0x19e434740018012 0x11e40f2814f17e2) (w 0x122c46988350bda 0x43a00ec377090a 0x1d1a010cc771542 0x142451240018002)) (q (w 0x1cfc000874c8063 0x14600487488003 0x63a286030001 0x46409f881f06c5) (w 0x49405b802c80ab 0x30c1278138805b 0x16409a881e80b3 0x4a4059405980ce))) (q (q (w 0x16e085810d001e 0x100202fc0590e9d 0x11c1e0852510ce 0x42c02d805d0776) (w 0x2c4515404781c6 0x11a007c10d001e 0xc92023c4b3148a 0x91c3a5859f0a06)) (q (w 0x50c12680450c3a 0xbbc16d872b00b6 0x1d0444c8be9059e 0x17c3068047041e) (w 0x1d0c3a4802d0e6e 0x682022c009024a 0x1140004047826a 0x60c45740458e8e)))) (q (q (q (w 0x1b0c06081cb0576 0x167c43a863f07f2 0x23dc082871d020e 0x183403487411132) (w 0x1d2439b80eb0e9e 0x1caa02dc009069a 0x207c29b8a5108a2 0x1d0406180830b5e)) (q (w 0x18b4279823c80bf 0xcc061805f013a 0x10da019c05b01fa 0x1d2c529854d0096) (w 0xbc42085ff09fe 0xf2c07184b3001e 0x18ec00c400f8b2e 0x1d2c4d580ab0b6e))) (q (q (w 0x183430e85a10b3a 0xca462340198e82 0x110a017c7fb1506 0x5ec4ec828d09ce) (w 0x297c3408b6f0102 0x98433e802f0a06 0x1cac12980190ade 0x3c3a08be90e3a)) (q (w 0x18744eb85a10b3e 0x3f4019874f0c1a 0x24000874900b6 0x1d1c02287430406) (w 0x93c0a58054801f 0x6609280d500ba 0xce4dc85030201 0x2dbc22389db1331))))) (q (q (q (q (w 0x1cac04e80310a6e 0xc943a583b907ee 0xdbc127859d0066 0xb6c55081170c3a) (w 0x1d24092889905de 0x5400487370c1a 0x164004874f0032 0x35a00cc001001e)) (q (w 0xddc077874f0186 0x1d2400c820f0e82 0x240008125001e 0x194200cc7470406) (w 0x238c4f382270092 0x1aec1398aaf0366 0xdfc2ad855304ce 0x23dc0828301090a))) (q (q (w 0x165c3a7860d1542 0xc6004834d0e92 0x30c124817301b5 0x18aa019c0310072) (w 0x254a01cc37d14b2 0x4242a684930f4e 0x1352022c1831356 0x1144dc850301fe)) (q (w 0x1ec37f8c7d090e 0x60c52981090a9a 0x165c01c85570b2e 0xcc39b80310186) (w 0x1d1c10180090e92 0x1d1400780190002 0x1d3a000c1f30e9a 0x1f943d4822f1632)))) (q (q (q (w 0xc8c00f400f8012 0x4283849f024e 0x66000874f032a 0x44200fcb190001) (w 0x3843fd80a90592 0x15bc00085070f5a 0x3c00c801f0012 0x28443e4400f8002)) (q (w 0x654000849f024e 0x41fe874f001e 0x1d32007c001023a 0xc60008019807a) (w 0x321c02b86f30275 0xc7c2dc87230ef6 0x16242a687fb1506 0x243a4860d0a0e))) (q (q (w 0xcc397874a8067 0x4018874d0e7e 0x47c305400f801e 0x208c62a874a8067) (w 0x141c39f80330646 0x21c00086070be6 0x3014000849f001e 0x7c39f4039801e)) (q (w 0x2c39e401f8072 0x5d200fc01f0e7e 0xa4316403981a2 0x240868ab30176) (w 0x7c06980008053 0x3e39f800f0be6 0xc4000834d0169 0x106c1b2401f801e)))))))) (q (q (q (q (q (q (w 0x28c28380c30226 0x73c023403190a6 0x16dc5e4824f11fa 0xa0c018874f1726) (w 0x1d2442980a30be6 0x7c0088c050012 0x63a38001001e 0x12d423680af15d9)) (q (w 0x333a007c009017e 0x2cd42318a7b0766 0x2423684b50282 0x7e05b80748023) (w 0x1d12018c0f90e89 0x1d3c533873701f6 0x1d02018c0010062 0x1d0c28e800f003a))) (q (q (w 0x1d3c01880510002 0x3e00480150646 0x1cdc1df83970e55 0x13bc234874b0802) (w 0x147419180650086 0x2f5457840158002 0xe5c3958145077e 0x1b43a580250e6e)) (q (w 0x147400a84b50e82 0x1d143a78323001e 0x3e3a282030002 0x13fc00880210e81) (w 0x4296832314ae 0x14406787430e8a 0x1d141018031001e 0x3c14d8744801f)))) (q (q (q (w 0x462cf88f6801f 0x31dc009810516dd 0x1d0c3a083770042 0x4436a82bf077a) (w 0x183402887450a5a 0x4007873f000a 0x1d1414d87450406 0x13ac08c8026800b)) (q (w 0x9a007c009028e 0x50400f8899059e 0x4011874309d6 0x31c0678009007a) (w 0x27a009c005007a 0x1d0c05b8899059e 0x33c01e80010046 0x4e0028013007a))) (q (q (w 0x4009802b0e7d 0xc3a740138e9a 0x12001c49f0a5a 0x14340384015807a) (w 0x14028859714ae 0x2c06780b70e7a 0x8c3a18013002a 0x2005c0050002)) (q (w 0xe00580050006 0x55c0d983811499 0x1ab435586d70cae 0x60c3918bdf13d6) (w 0x2f2463f82c90762 0x165c00080230a9a 0x56306800500a2 0x400f800f0e7d))))) (q (q (q (q (w 0xad40318740801f 0xbc01b8656803b 0x165c3558bfd0e52 0xb12010c00500a2) (w 0x9740cb8a2905b6 0x443068021064e 0x55c620402180a2 0xa4c557850d0a16)) (q (w 0xca40bd89d9094e 0x54306822d0042 0x4602880050022 0x5600e80ad0e7d) (w 0x41400780110e6d 0x4c000873d002a 0xe00580030c1a 0xa0c39f80f10159))) (q (q (w 0x1d0c00580010006 0x1d3400280010046 0x2401c808c8007 0x3e3fd83fc8017) (w 0x1dcc00783eb0c41 0xac39f83230592 0x1cf41fe858b0c1a 0x1443a587430e82)) (q (w 0x12ec00d85f3000a 0xc00085f70066 0x12ec0148b08801f 0x1d3c3bb88f08023) (w 0x11b4064876b0022 0x24000800312b2 0x1d2c5e4873c8023 0x1402880110e82)))) (q (q (q (w 0x4600780030be6 0x337c03f85b7091d 0xff4020860d07f6 0x11b406487430e6a) (w 0x127c3198959097e 0x400185f3000a 0x13c3a540018012 0x43a085f3000a)) (q (w 0x4439e800f0006 0x189c1e581648003 0x14400088530e7a 0x60078003000a) (w 0x600085f70005 0xe00081c90e89 0x149c07940058032 0x3644cf859b0802))) (q (q (w 0x262c3a8400f9512 0x4e00087508023 0x29ac2998add1931 0x1534524833b140e) (w 0x1cac1d680158b12 0x4c29683c5002e 0x19140088400802f 0x1d1c25c84eb06be)) (q (w 0x13405b8005002e 0xc0288589000e 0x4cc00a40118002 0x460088740802b) (w 0x112422780e51711 0x1534549801500a6 0x1d4200ac0010b12 0x4400a87470116)))))) (q (q (q (q (w 0xc003804d000a 0x4600080510b12 0x430d80950ea1 0x4b44eb8102802b) (w 0x20cc539835703ae 0x148c17386470112 0x61c2db87510e6e 0x1d041d28889179a)) (q (w 0x440d68747002a 0x1c02680050a9a 0x402885890006 0x16f2002c74d0e7a) (w 0x19a400280078002 0x17c400940058026 0x1cfc002c0050023 0x52419e8138802b))) (q (q (w 0x6e1278741002f 0x5200bc24f002d 0x1caa00dc0130036 0x1cdc06f8be90286) (w 0x4c00a8125005a 0x6e000804d0036 0x6c00a802b0e8d 0x6e2fd8012802b)) (q (w 0x120401d80170f59 0x102c0098005002a 0x120401d84750fca 0x1f5c00480150026) (w 0x54240803b0036 0x1d3a002c0110026 0xc62007c013001e 0x40c18293193e)))) (q (q (w 0x1840054001800a 0x1cac0748471027a 0x1d043a285970122 0x1443a6873f056a) (w 0x143a185fb016e 0x1ac25280008017 0x6002854d1386 0x1d0c007800b035d)) (w 0x8fa005c7470026 0x5608c80b7027e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,20771297059784267262852904207354404881),(1,86),(2,40),(3,183),(4,229),(5,74961665822243220361904183),(6,123709488275657),(7,1745020),(8,249),(9,254),(10,140202028310685),(12,16644014167),(15,123709353959581),(26,1148541614534762512),(31,17114792148),(49,123709353959617),(71,140202632265830),(101,12953559214),(207,1035927981061619753),(527,110513871790215),(794,562985690300915729),(820,2089062),(1044,9408695258289840373905),(1320,106115624304785),(1508,3800484190580187258921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751536 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x14cc27f8001011d 0xd343a48597025e 0x600480050006 0x32c2fc819f1051) (w 0x1cac1298a51083e 0xcf400a87370002 0x3c005874d0e82 0x143a380130e86)) (q (w 0x17f400985f10e7a 0x18d401a40018026 0x18c39f4003800a 0x6400f87370006) (w 0x12e42f8800d0e8a 0x1d0c00080130e82 0x1d145e486688003 0x143a4873d0bf6))) (q (w 0x1c00980010012 0xfc00940018902 0x110002 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h44 h46 h58 h59 h64 h76 h79 h116 h120 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2751536 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1130 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u123 (R u121 Z3040 121) 123)⟩,⟨(R u79 Z335 79),(R Z1340 u122 122),Z2117,Z3428⟩,⟨Z674,Z1536,Z2383,Z3757⟩,⟨Z944,(R Z1734 u33 33),(R (R Z2618 u59 59) u179 179),Z4038⟩⟩,⟨⟨(R u65 Z63 65),Z1180,(R u37 Z1959 37),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z405,Z1425,Z2183,Z3506⟩,⟨(R u79 Z771 79),Z1558,(R u79 Z2417 79),Z3854⟩,⟨(R Z988 u81 81),Z1770,Z2771,Z4067⟩⟩,⟨⟨(R u65 Z118 65),(R u120 Z1218 120),(R u101 Z1997 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z479,(R u21 Z1462 21),(R Z2271 u76 76),Z3603⟩,⟨(R u79 Z807 79),Z1592,(R Z2482 u128 128),(R (R Z3928 u12 12) u76 76)⟩,⟨(R Z1039 u116 116),Z1809,(R (R Z2830 u53 53) u56 56),Z4113⟩⟩,⟨⟨Z180,(R Z1256 u17 17),(R u120 Z2047 120),Z3352⟩,⟨(R u79 Z550 79),Z1513,Z2361,Z3649⟩,⟨(R Z908 u17 17),Z1644,(R (R Z2565 u58 58) u178 178),Z3953⟩,⟨(R u21 Z1081 21),Z1851,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1141 21),(R u37 Z1911 37),(R u123 Z3088 123)⟩,⟨(R u79 Z346 79),Z1355,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3469⟩,⟨(R (R Z695 u46 46) u142 142),Z1540,Z2390,Z3773⟩,⟨Z956,Z1750,Z2649,Z4047⟩⟩,⟨⟨(R u65 Z69 65),Z1190,(R u37 Z1970 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z415 1),Z1433,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3522⟩,⟨(R u79 Z775 79),Z1571,(R u79 Z2426 79),Z3872⟩,⟨Z995,Z1775,(R u120 Z2791 120),Z4071⟩⟩,⟨⟨Z147,(R u120 Z1223 120),Z2016,Z3317⟩,⟨Z492,(R u85 Z1481 85),(R Z2275 u76 76),Z3611⟩,⟨Z819,(R u79 Z1599 79),(R Z2486 u128 128),(R (R Z3932 u12 12) u76 76)⟩,⟨(R u21 Z1046 21),(R Z1817 u97 97),(R u120 Z2840 120),Z4117⟩⟩,⟨⟨(R Z191 u76 76),Z1305,(R u120 Z2051 120),Z3375⟩,⟨(R u79 Z557 79),Z1517,Z2367,Z3665⟩,⟨Z924,(R Z1656 u128 128),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3960⟩,⟨(R u21 Z1085 21),Z1866,(R u57 Z2926 57),Z4151⟩⟩⟩,⟨⟨⟨Z35,(R Z1154 u151 151),(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨(R Z375 u136 136),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2158,Z3489⟩,⟨Z719,Z1544,(R Z2406 u15 15),Z3813⟩,⟨Z967,Z1755,Z2656,Z4054⟩⟩,⟨⟨(R u1 Z90 1),Z1199,(R u37 Z1974 37),(R (R Z3210 u122 122) u128 128)⟩,⟨(R (R Z455 u89 89) u105 105),(R Z1443 u76 76),Z2250,Z3547⟩,⟨Z793,(R u79 Z1582 79),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3911⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z1788 u33 33),Z2796,Z4078⟩⟩,⟨⟨Z160,(R u120 Z1227 120),Z2029,Z3321⟩,⟨Z504,Z1501,(R u37 Z2291 37),Z3633⟩,⟨Z896,Z1609,Z2541,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u85 Z1062 85),Z1824,(R u120 Z2888 120),Z4124⟩⟩,⟨⟨Z287,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u120 Z2056 120),Z3415⟩,⟨(R u79 Z645 79),Z1521,Z2371,Z3690⟩,⟨Z929,Z1723,Z2600,Z4022⟩,⟨(R u85 Z1106 85),(R Z1870 u116 116),(R u123 (R u121 Z3026 121) 123),Z4166⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1166 85),(R u101 Z1939 101),(R Z3129 u53 53)⟩,⟨Z400,(R Z1388 u89 89),(R (R Z2167 u105 105) u122 122),Z3496⟩,⟨(R u79 Z751 79),Z1550,(R u79 Z2412 79),Z3821⟩,⟨Z972,(R Z1761 u97 97),Z2667,Z4058⟩⟩,⟨⟨(R u1 Z103 1),Z1214,(R u101 Z1987 101),Z3227⟩,⟨Z469,(R u21 Z1449 21),Z2260,Z3598⟩,⟨(R (R Z800 u12 12) u15 15),(R u79 Z1587 79),Z2462,(R (R Z3922 u12 12) u76 76)⟩,⟨Z1029,Z1799,Z2823,Z4106⟩⟩,⟨⟨Z173,(R u57 Z1242 57),Z2042,Z3326⟩,⟨Z528,Z1507,(R (R Z2325 u105 105) u125 125),Z3642⟩,⟨Z901,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2557,Z3946⟩,⟨(R u21 Z1077 21),(R (R Z1840 u44 44) u164 164),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z4131⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1336 u89 89) u122 122),(R u57 Z2074 57),Z3422⟩,⟨(R u79 Z660 79),Z1529,Z2375,Z3753⟩,⟨Z936,Z1727,Z2610,Z4031⟩,⟨(R u85 Z1110 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u123 (R u121 Z3036 121) 123),(R u85 Z1110 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1131 21),Z1905,(R u123 (R u121 Z3041 121) 123)⟩,⟨Z336,Z1341,Z2126,Z3430⟩,⟨Z677,Z1537,Z2385,Z3765⟩,⟨Z945,(R Z1735 u33 33),(R (R Z2619 u59 59) u179 179),Z4041⟩⟩,⟨⟨(R u65 Z65 65),Z1182,(R u37 Z1960 37),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z406,Z1427,Z2185,Z3517⟩,⟨(R u79 Z772 79),Z1560,(R u79 Z2418 79),Z3866⟩,⟨Z989,Z1771,(R (R Z2776 u53 53) u56 56),Z4068⟩⟩,⟨⟨(R u65 Z130 65),Z1219,(R u101 Z1998 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z480 u12 12),(R u21 Z1467 21),(R Z2272 u76 76),Z3604⟩,⟨(R u79 Z811 79),(R u79 Z1595 79),Z2483,(R (R Z3929 u12 12) u76 76)⟩,⟨(R Z1040 u116 116),Z1811,(R u120 Z2837 120),Z4114⟩⟩,⟨⟨Z183,Z1288,Z2048,Z3353⟩,⟨(R u79 Z551 79),Z1514,Z2362,Z3651⟩,⟨Z920,Z1653,(R (R Z2567 u58 58) u178 178),Z3954⟩,⟨(R u21 Z1082 21),Z1855,(R u57 Z2923 57),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1142 21),(R u37 Z1912 37),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨(R Z349 u69 69),Z1358,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3471⟩,⟨Z705,Z1541,Z2394,Z3774⟩,⟨(R Z957 u17 17),Z1752,Z2650,Z4049⟩⟩,⟨⟨(R u65 Z70 65),Z1193,(R u37 Z1971 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨(R u1 Z420 1),Z1435,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3524⟩,⟨Z777,(R Z1574 u15 15),(R u79 Z2428 79),(R (R Z3895 u12 12) u76 76)⟩,⟨Z1001,Z1782,(R u120 Z2792 120),Z4072⟩⟩,⟨⟨Z151,(R u120 Z1224 120),Z2020,Z3318⟩,⟨Z495,(R u85 Z1487 85),Z2276,Z3612⟩,⟨Z823,Z1601,(R Z2487 u128 128),(R (R Z3933 u12 12) u76 76)⟩,⟨(R u21 Z1050 21),Z1818,(R u120 Z2841 120),Z4121⟩⟩,⟨⟨Z261,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u120 Z2053 120),Z3384⟩,⟨(R (R Z639 u5 5) u15 15),Z1518,Z2368,Z3668⟩,⟨Z925,(R Z1657 u128 128),(R (R Z2592 u113 113) u122 122),Z4017⟩,⟨(R Z1102 u150 150),(R Z1867 u116 116),(R u57 Z2927 57),Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1156 85),(R u101 Z1936 101),(R u57 Z3117 57)⟩,⟨(R Z376 u136 136),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2161,Z3491⟩,⟨Z720,Z1545,(R Z2408 u15 15),Z3816⟩,⟨Z968,Z1756,Z2657,Z4055⟩⟩,⟨⟨(R u1 Z91 1),(R Z1205 u56 56),(R Z1983 u167 167),Z3211⟩,⟨Z459,(R Z1444 u76 76),Z2251,Z3559⟩,⟨Z797,Z1583,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3916⟩,⟨(R (R Z1013 u28 28) u148 148),Z1796,Z2797,Z4103⟩⟩,⟨⟨(R Z162 u12 12),(R u120 Z1228 120),(R Z2032 u56 56),Z3322⟩,⟨Z505,Z1503,(R u37 Z2296 37),Z3635⟩,⟨Z897,Z1614,Z2547,Z3943⟩,⟨(R u85 Z1066 85),Z1830,(R u120 Z2889 120),Z4125⟩⟩,⟨⟨Z288,Z1325,(R u120 Z2057 120),Z3417⟩,⟨(R u79 Z647 79),Z1524,Z2372,Z3694⟩,⟨(R Z930 u81 81),Z1724,Z2604,Z4025⟩,⟨(R u85 Z1107 85),(R u37 Z1873 37),(R u123 (R u121 Z3027 121) 123),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1169 85),(R u101 Z1941 101),Z3158⟩,⟨Z401,Z1421,(R (R Z2168 u105 105) u122 122),Z3500⟩,⟨(R u79 Z752 79),Z1553,Z2413,Z3823⟩,⟨Z980,(R Z1762 u97 97),(R Z2672 u56 56),Z4062⟩⟩,⟨⟨(R u1 Z104 1),(R u120 Z1215 120),(R u101 Z1988 101),Z3231⟩,⟨Z476,(R u21 Z1452 21),Z2261,Z3599⟩,⟨(R (R Z802 u12 12) u15 15),Z1588,Z2465,(R (R Z3923 u12 12) u76 76)⟩,⟨Z1032,Z1800,Z2824,Z4107⟩⟩,⟨⟨Z174,(R u57 Z1245 57),(R u120 Z2043 120),Z3327⟩,⟨Z532,Z1510,Z2356,Z3644⟩,⟨Z903,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2560,Z3949⟩,⟨(R u21 Z1078 21),(R (R Z1842 u44 44) u164 164),(R u120 (R Z2908 u116 116) 120),Z4133⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1337 u89 89) u122 122),(R u57 Z2076 57),Z3424⟩,⟨(R Z669 u69 69),Z1530,Z2377,Z3754⟩,⟨Z941,Z1728,Z2613,Z4033⟩,⟨(R u85 Z1111 85),(R u101 Z1889 101),(R u123 (R u121 Z3037 121) 123),(R u85 Z1111 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u21 Z1133 21),(R u37 Z1906 37),(R u123 Z3050 123)⟩,⟨(R u79 Z343 79),Z1352,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3445⟩,⟨Z683,Z1538,Z2387,Z3767⟩,⟨Z946,(R Z1737 u33 33),(R (R Z2620 u59 59) u179 179),Z4042⟩⟩,⟨⟨(R u65 Z67 65),Z1187,(R u37 Z1961 37),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u1 Z408 1),Z1429,Z2188,Z3519⟩,⟨(R u79 Z773 79),Z1562,(R u79 Z2421 79),Z3868⟩,⟨Z990,Z1773,(R (R Z2777 u53 53) u56 56),Z4069⟩⟩,⟨⟨Z139,(R u120 Z1221 120),Z2009,(R (R Z3237 u59 59) u191 191)⟩,⟨(R Z481 u12 12),(R Z1470 u157 157),(R Z2273 u76 76),Z3608⟩,⟨(R u79 Z812 79),(R u79 Z1596 79),(R Z2484 u128 128),(R (R Z3930 u12 12) u76 76)⟩,⟨(R Z1041 u116 116),(R Z1813 u97 97),(R u120 Z2838 120),Z4115⟩⟩,⟨⟨Z186,Z1294,(R u120 Z2049 120),Z3357⟩,⟨(R u79 Z555 79),Z1515,Z2365,Z3661⟩,⟨Z922,(R Z1654 u128 128),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3958⟩,⟨(R u21 Z1083 21),Z1862,(R u57 Z2924 57),Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1143 21),(R u101 Z1932 101),(R u57 Z3106 57)⟩,⟨Z370,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2154,Z3473⟩,⟨Z709,Z1542,Z2399,Z3800⟩,⟨(R Z959 u17 17),Z1753,Z2651,Z4050⟩⟩,⟨⟨(R u65 Z71 65),Z1194,(R u37 Z1972 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨(R u65 Z434 65),Z1438,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3525⟩,⟨Z791,(R Z1577 u15 15),Z2435,Z3896⟩,⟨Z1005,Z1785,(R u120 Z2793 120),Z4076⟩⟩,⟨⟨Z153,Z1225,Z2022,Z3319⟩,⟨Z502,(R (R Z1496 u89 89) u125 125),(R u37 Z2287 37),Z3613⟩,⟨Z883,Z1606,(R u57 Z2490 57),(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1819,(R u120 Z2842 120),Z4122⟩⟩,⟨⟨(R Z272 u5 5),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u120 Z2054 120),Z3385⟩,⟨(R (R Z640 u5 5) u15 15),Z1519,Z2369,Z3670⟩,⟨Z926,(R Z1658 u128 128),(R (R Z2593 u116 116) u122 122),Z4018⟩,⟨(R u85 Z1103 85),(R Z1868 u116 116),(R u57 Z2928 57),Z4153⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1157 85),(R u101 Z1937 101),(R u57 Z3118 57)⟩,⟨(R Z377 u136 136),(R u123 Z1376 123),(R (R Z2164 u105 105) u122 122),Z3493⟩,⟨Z722,Z1546,Z2409,Z3817⟩,⟨Z969,Z1758,Z2661,Z4056⟩⟩,⟨⟨(R u1 Z92 1),(R Z1206 u56 56),(R u101 Z1985 101),Z3225⟩,⟨Z465,(R Z1445 u76 76),Z2254,Z3560⟩,⟨(R (R Z798 u12 12) u15 15),Z1584,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3917⟩,⟨(R (R Z1014 u28 28) u148 148),Z1797,(R Z2804 u117 117),Z4104⟩⟩,⟨⟨(R Z163 u12 12),Z1229,(R Z2034 u56 56),Z3323⟩,⟨(R Z506 u76 76),Z1504,(R (R Z2299 u46 46) u173 173),Z3639⟩,⟨Z898,Z1620,Z2551,Z3944⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1831,(R u120 Z2901 120),Z4126⟩⟩,⟨⟨Z293,Z1326,(R u57 Z2067 57),Z3418⟩,⟨(R u79 Z648 79),Z1525,Z2373,Z3696⟩,⟨(R Z932 u81 81),Z1725,Z2606,Z4026⟩,⟨(R u85 Z1108 85),(R u37 Z1875 37),(R u123 (R u121 Z3028 121) 123),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1170 85),Z1957,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z403,Z1422,(R Z2169 u122 122),Z3501⟩,⟨(R u79 Z753 79),Z1554,(R u79 Z2415 79),Z3824⟩,⟨(R Z983 u81 81),(R Z1763 u97 97),Z2753,Z4063⟩⟩,⟨⟨(R u65 Z116 65),Z1216,(R u101 Z1995 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z477,(R u21 Z1456 21),Z2263,Z3601⟩,⟨(R u79 Z805 79),(R u79 Z1589 79),Z2472,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z1037 u116 116),Z1801,(R (R Z2827 u53 53) u56 56),Z4111⟩⟩,⟨⟨Z177,(R u57 Z1248 57),Z2044,Z3328⟩,⟨(R (R Z533 u12 12) u15 15),Z1511,Z2358,Z3645⟩,⟨(R Z904 u17 17),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3951⟩,⟨(R u21 Z1079 21),(R (R Z1843 u44 44) u164 164),(R (R u120 Z2909 120) u128 128),Z4134⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1338 u89 89) u122 122),(R u57 Z2080 57),Z3425⟩,⟨Z671,Z1532,Z2379,Z3755⟩,⟨Z942,Z1729,(R (R Z2615 u59 59) u179 179),Z4034⟩,⟨(R u85 Z1112 85),(R u101 Z1891 101),(R u123 (R u121 Z3038 121) 123),(R u85 Z1112 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1140 21),(R u37 Z1908 37),Z3052⟩,⟨(R u79 Z344 79),Z1353,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3446⟩,⟨Z688,Z1539,Z2388,Z3769⟩,⟨Z954,Z1749,(R (R Z2643 u113 113) u116 116),Z4043⟩⟩,⟨⟨(R u65 Z68 65),Z1188,(R u37 Z1969 37),Z3204⟩,⟨(R u1 Z414 1),Z1431,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3521⟩,⟨(R u79 Z774 79),Z1566,(R u79 Z2424 79),Z3871⟩,⟨Z992,Z1774,(R u120 Z2790 120),Z4070⟩⟩,⟨⟨Z141,Z1222,Z2011,(R (R Z3261 u125 125) u128 128)⟩,⟨Z491,(R u85 Z1475 85),(R Z2274 u76 76),Z3610⟩,⟨(R u79 Z813 79),(R u79 Z1598 79),(R Z2485 u128 128),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u21 Z1044 21),(R Z1814 u97 97),(R u120 Z2839 120),Z4116⟩⟩,⟨⟨(R Z188 u76 76),Z1296,Z2050,Z3372⟩,⟨(R u79 Z556 79),Z1516,Z2366,Z3663⟩,⟨Z923,(R Z1655 u128 128),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3959⟩,⟨(R u21 Z1084 21),(R Z1865 u116 116),(R u57 Z2925 57),Z4147⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1144 21),(R u101 Z1933 101),(R u57 Z3111 57)⟩,⟨(R Z374 u136 136),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2156,Z3488⟩,⟨Z718,Z1543,(R Z2404 u15 15),Z3810⟩,⟨(R Z962 u17 17),Z1754,Z2655,Z4053⟩⟩,⟨⟨Z88,Z1196,(R u37 Z1973 37),(R (R Z3209 u122 122) u125 125)⟩,⟨(R u65 Z437 65),(R Z1441 u76 76),(R Z2218 u105 105),Z3545⟩,⟨Z792,Z1580,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3910⟩,⟨(R (R Z1010 u28 28) u148 148),(R Z1787 u33 33),(R u120 Z2794 120),Z4077⟩⟩,⟨⟨Z157,(R u120 Z1226 120),Z2026,Z3320⟩,⟨Z503,Z1500,(R u37 Z2290 37),Z3632⟩,⟨Z894,Z1608,(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u85 Z1060 85),Z1822,(R Z2858 u117 117),Z4123⟩⟩,⟨⟨Z284,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2055,Z3412⟩,⟨(R (R Z644 u5 5) u15 15),Z1520,Z2370,Z3689⟩,⟨Z927,Z1712,Z2594,Z4019⟩,⟨(R u85 Z1104 85),(R Z1869 u116 116),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1159 85),(R u101 Z1938 101),(R u57 Z3124 57)⟩,⟨(R Z378 u136 136),(R u123 Z1377 123),(R (R Z2166 u105 105) u122 122),Z3495⟩,⟨Z723,Z1547,Z2411,Z3820⟩,⟨Z970,(R Z1760 u97 97),Z2662,Z4057⟩⟩,⟨⟨(R u1 Z102 1),Z1213,(R u101 Z1986 101),Z3226⟩,⟨Z466,Z1447,Z2257,Z3561⟩,⟨(R (R Z799 u12 12) u15 15),(R u79 Z1585 79),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),(R (R Z3918 u12 12) u76 76)⟩,⟨(R (R Z1015 u28 28) u148 148),Z1798,Z2806,Z4105⟩⟩,⟨⟨(R Z165 u12 12),(R u57 Z1239 57),(R Z2035 u56 56),Z3325⟩,⟨Z512,Z1506,(R u101 Z2304 101),Z3641⟩,⟨Z899,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2553,Z3945⟩,⟨Z1076,(R (R Z1839 u44 44) u164 164),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z4130⟩⟩,⟨⟨(R Z296 u69 69),Z1328,(R u57 Z2070 57),Z3420⟩,⟨(R u79 Z657 79),Z1527,Z2374,Z3752⟩,⟨(R Z934 u81 81),Z1726,Z2607,Z4027⟩,⟨(R u85 Z1109 85),(R u37 Z1879 37),(R u123 (R u121 Z3029 121) 123),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u85 Z1171 85),Z1958,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z404,Z1424,Z2170,Z3505⟩,⟨(R u79 Z754 79),Z1557,Z2416,Z3825⟩,⟨(R Z986 u81 81),Z1765,Z2770,Z4064⟩⟩,⟨⟨(R u65 Z117 65),(R u120 Z1217 120),(R u101 Z1996 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z478,(R u21 Z1461 21),Z2266,Z3602⟩,⟨(R u79 Z806 79),(R u79 Z1591 79),Z2474,(R (R Z3925 u12 12) u76 76)⟩,⟨(R Z1038 u116 116),Z1808,(R (R Z2829 u53 53) u56 56),Z4112⟩⟩,⟨⟨Z179,(R u57 Z1251 57),(R u120 Z2045 120),Z3351⟩,⟨(R (R Z534 u12 12) u15 15),Z1512,Z2359,Z3647⟩,⟨(R Z906 u17 17),Z1637,(R (R Z2563 u58 58) u178 178),Z3952⟩,⟨(R u21 Z1080 21),(R (R Z1844 u44 44) u164 164),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z4138⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z1339 u89 89) u122 122),(R u57 Z2083 57),Z3427⟩,⟨Z672,Z1533,Z2382,Z3756⟩,⟨Z943,Z1732,(R (R Z2616 u59 59) u179 179),Z4035⟩,⟨Z1129,(R u101 Z1895 101),(R u123 (R u121 Z3039 121) 123),Z1129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
