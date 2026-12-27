import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2756114 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 16040452239) (lf 1810525) (lf 3211615)) (node (lf 936845489248239752) (lf 12819325083) (lf 128108608413863) (lf 138548666662936)) (node (lf 87421711769747) (lf 565315) (lf 2056419) (lf 15772057652)) (node (lf 88858040197222780681601030) (lf 6375989319) (lf 3277083) (lf 16912466044))) (node (node (lf 11074183301) (lf 106114751733905) (lf 139103053717661) (lf 3309933)) (node (lf 117108257235077) (lf 103916399665309) (lf 1908965) (lf 10603487262)) (node (lf 86441664369572064459407374) (lf 125908377182341) (lf 8523849851) (lf 116561118134336)) (node (lf 10920940888539839889416) (lf 14027448465) (lf 3260715) (lf 10920940888539839889416))) (node (node (lf 22541666164743) (lf 837769598330101906) (lf 14967087321) (lf 3383707)) (node (lf 47832447000599) (lf 35738356211759) (lf 16980484325) (lf 12214255651)) (node (lf 417827) (lf 7046995977) (lf 139105000063164) (lf 1925187)) (node (lf 1532077) (lf 990910679573217476) (lf 3277119) (lf 1532077))) (node (node (lf 756683911430455428) (lf 1396146124410372118) (lf 130307766132933) (lf 9664708624)) (node (lf 153933775577110) (lf 105015911309471) (lf 15906709681) (lf 117659019165736)) (node (lf 125905424130181) (lf 1925339) (lf 3326211) (lf 15772336214)) (node (lf 1433647) (lf 14564384981) (lf 3293521) (lf 1433647)))) (node (node (node (lf 1204359) (lf 35737416572945) (lf 51132995575837) (lf 3375461)) (node (lf 10403111059) (lf 35738222026805) (lf 9076843046387410583718) (lf 92369446043676)) (node (lf 981886983952629915) (lf 1630403) (lf 1728691) (lf 12214362166)) (node (lf 127005338443943) (lf 16040730831) (lf 3490079) (lf 127005338443943))) (node (node (lf 4764803079) (lf 7084346957107568115856) (lf 69825364451415) (lf 3359091)) (node (lf 117110136348821) (lf 106115557138589) (lf 893035) (lf 105563719991326)) (node (lf 18144022470681) (lf 5839118407) (lf 8523833403) (lf 12885778496)) (node (lf 128104984289447) (lf 14430150867) (lf 3375413) (lf 128104984289447))) (node (node (lf 1677795333) (lf 169328347856932) (lf 14899970256) (lf 9663963152)) (node (lf 47832447049751) (lf 69823350956063) (lf 16980484269) (lf 14362001443)) (node (lf 55528357437477) (lf 1477237857751449608) (lf 8523735103) (lf 1032259)) (node (lf 128655344124076) (lf 990910679573102740) (lf 3375433) (lf 128655344124076))) (node (node (lf 95118293082253) (lf 855784546461073558) (lf 1062977070778040484) (lf 92369177608216)) (node (lf 84122707067016) (lf 1581121) (lf 1071986469257216176) (lf 15771959336)) (node (lf 810742502202318980) (lf 7315497029) (lf 3514795) (lf 15301697636)) (node (lf 4228243495) (lf 14564384921) (lf 3473749) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 106114751783057) (lf 16980353243) (lf 3506533)) (node (lf 99516071190675) (lf 68723839311925) (lf 57731273498665) (lf 10469531676)) (node (lf 10478164998020239958042) (lf 5704884293) (lf 2023607) (lf 125356540198966)) (node (lf 819750800968704134) (lf 16040714383) (lf 3309863) (lf 819750800968704134))) (node (node (lf 10134560903) (lf 3557187603) (lf 12913288357382577569822) (lf 3252619)) (node (lf 7822230220957683957892) (lf 139101174472861) (lf 1941739) (lf 125354929586206)) (node (lf 35736342749209) (lf 6912794631) (lf 2072701) (lf 14227767363)) (node (lf 792726454291169416) (lf 8043744303020015894674) (lf 3506485) (lf 792726454291169416))) (node (node (lf 2751602697) (lf 103366241173652) (lf 106993846205060452603936802) (lf 9664225296)) (node (lf 118208171548823) (lf 69823216672799) (lf 69826438291535) (lf 16912449571)) (node (lf 55528894341157) (lf 1695949) (lf 14093884496544365527102) (lf 126458065109076)) (node (lf 11879686309) (lf 188022797295638) (lf 3539273) (lf 11879686309))) (node (node (lf 96217938927759) (lf 1107989974220062870) (lf 1892455) (lf 10201096216)) (node (lf 118757524668552) (lf 11806208975238779502624) (lf 1007715) (lf 105565196386356)) (node (lf 1368103) (lf 14027432077) (lf 3391763) (lf 15435915366)) (node (lf 11879702695) (lf 1777817) (lf 3408215) (lf 11879702695)))) (node (node (node (lf 11074084997) (lf 11879686313) (lf 14832803997) (lf 3457383)) (node (lf 86321931657349) (lf 68723570745373) (lf 15638257893) (lf 126454307012636)) (node (lf 990895282651824268) (lf 6778560517) (lf 2015448) (lf 138550679928886)) (node (lf 1384489) (lf 5436448785) (lf 3457321) (lf 1384489))) (node (node (lf 11208417415) (lf 12282405043) (lf 14967038111) (lf 3416479)) (node (lf 30238650343447) (lf 139100905906333) (lf 1941613) (lf 138549069316126)) (node (lf 35736342700049) (lf 1035941177349128326) (lf 8389369917) (lf 15301640259)) (node (lf 1044931881915941000) (lf 22817767509) (lf 3473719) (lf 1044931881915941000))) (node (node (lf 92919001325703) (lf 1499191) (lf 13134568226422340206660) (lf 125353990062096)) (node (lf 7896026205551422750854) (lf 106115691405471) (lf 16040911023) (lf 105564391079976)) (node (lf 99517413531813) (lf 1695939) (lf 3227907) (lf 14228111444)) (node (lf 11611185293) (lf 9076798002144061571270) (lf 3260747) (lf 11611185293))) (node (node (lf 927837191354310790) (lf 94905178124558541550665754) (lf 13208364209916567371846) (lf 125354526933016)) (node (lf 50029859676187) (lf 106115624304816) (lf 2056439) (lf 117659824472116)) (node (lf 56628540153895) (lf 15906611405) (lf 3473689) (lf 16912449643)) (node (lf 12819226791) (lf 14832853147) (lf 3539287) (lf 12819226791))))) (node (node (node (node (lf 1106053) (lf 8781505959783715618958) (lf 68725718605909) (lf 3318163)) (node (lf 1234013787435221011) (lf 12550824091) (lf 9076870068535266394310) (lf 10201579544)) (node (lf 120407194837147) (lf 581699) (lf 2056403) (lf 138550545711156)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 3440925) (lf 88859811084653856798556166))) (node (node (lf 13221666949) (lf 12953460905) (lf 139103053652125) (lf 3244399)) (node (lf 117110136316053) (lf 139100906021045) (lf 15638241449) (lf 92369580261406)) (node (lf 122606218076311) (lf 954875284410613892) (lf 8389615707) (lf 117660629778496)) (node (lf 10920940892388331929608) (lf 1712333) (lf 3309867) (lf 10920940892388331929608))) (node (node (lf 1677795335) (lf 1482805) (lf 14832836817) (lf 3441023)) (node (lf 47830836371475) (lf 35738356211743) (lf 15906676941) (lf 12885426211)) (node (lf 811043) (lf 1477237857751449668) (lf 139104999932092) (lf 1925315)) (node (lf 1925293) (lf 990910679573217428) (lf 3440961) (lf 1925293))) (node (node (lf 1155085) (lf 1396149973036613654) (lf 130307766132901) (lf 85772107743256)) (node (lf 153933305790472) (lf 105015642808479) (lf 15638077617) (lf 125355600674856)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 3350935) (lf 138552827412566)) (node (lf 3288719399) (lf 14564384981) (lf 3375445) (lf 3288719399)))) (node (node (node (lf 1597575) (lf 11215908654132681342992) (lf 68725718556701) (lf 3391845)) (node (lf 14161207443) (lf 68723570860085) (lf 9076870068535266164902) (lf 98966515908636)) (node (lf 981886983818403986) (lf 1728707) (lf 1126035161941164210) (lf 13087719478)) (node (lf 100617059360903) (lf 16040714439) (lf 3244321) (lf 100617059360903))) (node (node (lf 2617434119) (lf 1466419) (lf 52232909938719) (lf 3391859)) (node (lf 117110136283269) (lf 139101174472885) (lf 909419) (lf 10603749406)) (node (lf 18144022470673) (lf 6912860231) (lf 8255135803) (lf 15772155968)) (node (lf 128104984289445) (lf 14698586323) (lf 3391797) (lf 128104984289445))) (node (node (lf 2751537157) (lf 1387141674136125476) (lf 14899937488) (lf 92368640737296)) (node (lf 47832446984199) (lf 34638576148511) (lf 139104127590573) (lf 15301640227)) (node (lf 29139809902597) (lf 1477237857751433224) (lf 8523604031) (lf 1597566)) (node (lf 7315267629) (lf 1761367) (lf 3408201) (lf 7315267629))) (node (node (lf 112710479126669) (lf 1107989974220161190) (lf 1044961022799544484) (lf 98966247473176)) (node (lf 972861642219094152) (lf 35738356260897) (lf 130857723101360) (lf 138549740404776)) (node (lf 1026915284316102788) (lf 14027432133) (lf 3547567) (lf 15772450916)) (node (lf 7449468967) (lf 1777877) (lf 3490133) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 12953460911) (lf 14832853149) (lf 3539301)) (node (lf 117108257235091) (lf 33538661785629) (lf 7047274537) (lf 116558702215196)) (node (lf 10478164998020239958028) (lf 6778626117) (lf 16577781943) (lf 126456051843126)) (node (lf 1035927981531660455) (lf 8781650092566125265038) (lf 3375401) (lf 1035927981531660455))) (node (node (lf 11208302727) (lf 3959873587) (lf 14967070935) (lf 3449251)) (node (lf 1237015) (lf 103915996946589) (lf 1958123) (lf 126454441230366)) (node (lf 18143888220177) (lf 56630687948871) (lf 8389615709) (lf 14228676692)) (node (lf 1044931881915957412) (lf 1744981) (lf 3522869) (lf 1044931881915957412))) (node (node (lf 2751668233) (lf 99517749035156) (lf 15504023779) (lf 13087408144)) (node (lf 118209782161559) (lf 69823216607263) (lf 69826438291503) (lf 1032227)) (node (lf 55528894275589) (lf 1679555) (lf 8523849793) (lf 14227955796)) (node (lf 12685025453) (lf 188022327394326) (lf 3162443) (lf 12685025453))) (node (node (lf 113810124972175) (lf 9076653868811560468630) (lf 57731273482279) (lf 13087473688)) (node (lf 1269787) (lf 106115691421873) (lf 1007667) (lf 12080144436)) (node (lf 30239724216359) (lf 14832738501) (lf 3522835) (lf 15772467302)) (node (lf 12819243183) (lf 1794139) (lf 3424599) (lf 12819243183)))) (node (node (node (lf 13221568645) (lf 106114751766673) (lf 16980353229) (lf 3506535)) (node (lf 99516339658901) (lf 106115557187765) (lf 1908967) (lf 10469859356)) (node (lf 1302559) (lf 55531042086981) (lf 16510681304) (lf 12214845494)) (node (lf 22542605918217) (lf 1513254010252525584) (lf 3522857) (lf 22542605918217))) (node (node (lf 13355901063) (lf 12550840499) (lf 14966972575) (lf 3441021)) (node (lf 47830836387863) (lf 7084401006900703232156) (lf 68726792429645) (lf 10604232734)) (node (lf 10625612834976808796176) (lf 1035945575395639430) (lf 14020088513050138345532) (lf 15302418532)) (node (lf 483375) (lf 22817710148) (lf 3506487) (lf 483375))) (node (node (lf 84122371432581) (lf 34638307581975) (lf 13134568226422340206628) (lf 126453501706256)) (node (lf 1253401) (lf 106115691372719) (lf 16040714415) (lf 11274838056)) (node (lf 125905692598437) (lf 1794255) (lf 3252619) (lf 125358687682646)) (node (lf 15906218149) (lf 8191327264458147414166) (lf 3293515) (lf 15906218149))) (node (node (lf 792713258540826760) (lf 12819341499) (lf 13208364209916567371814) (lf 126454038577176)) (node (lf 10404369013426501156891) (lf 12953567408) (lf 2023651) (lf 125356405981236)) (node (lf 56627600613383) (lf 1695823) (lf 3490073) (lf 16913358972)) (node (lf 16040452263) (lf 14967070875) (lf 3178845) (lf 16040452263))))) (node (node (node (node (lf 1204357) (lf 1450033) (lf 51133398294557) (lf 3514795)) (node (lf 10134659219) (lf 16845856923) (lf 9076870068535266394278) (lf 86871887822876)) (node (lf 120407194820755) (lf 811075) (lf 2056371) (lf 12080627764)) (node (lf 100617059377319) (lf 14027448519) (lf 3490077) (lf 100617059377319))) (node (node (lf 13221798021) (lf 11879653521) (lf 9298154428528259072156) (lf 3285391)) (node (lf 99516339626117) (lf 139100906021021) (lf 15638241449) (lf 98966650126366)) (node (lf 999886538786652302) (lf 1026932878448541828) (lf 8389615675) (lf 125357211287616)) (node (lf 10920940892388331913224) (lf 14027432081) (lf 3326251) (lf 10920940892388331913224))) (node (node (lf 2751537159) (lf 1387141674136125476) (lf 122060556402896) (lf 3506559)) (node (lf 47832446984211) (lf 69823350956087) (lf 15906676909) (lf 1597475)) (node (lf 1351717) (lf 1477224662940811272) (lf 139104060407996) (lf 16912449603)) (node (lf 1925295) (lf 972894631594852500) (lf 3522881) (lf 1925295))) (node (node (lf 24740957921293) (lf 11437260579116744491030) (lf 128108474179749) (lf 86871619387416)) (node (lf 1261025489527685128) (lf 864796144299327662) (lf 130857723298000) (lf 126455112319016)) (node (lf 125906229502117) (lf 7315529805) (lf 3416479) (lf 14362329174)) (node (lf 4228259887) (lf 1777879) (lf 3391829) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 106114751783081) (lf 12839492372788972978204) (lf 3424613)) (node (lf 12013756563) (lf 35738221977645) (lf 1908841) (lf 100066027552796)) (node (lf 981886983952621714) (lf 1859779) (lf 2023655) (lf 116560447045686)) (node (lf 127005875364007) (lf 16040845519) (lf 3178789) (lf 127005875364007))) (node (node (lf 4764917767) (lf 3691421747) (lf 69825364418639) (lf 3506547)) (node (lf 6641530511650192507012) (lf 106115557073053) (lf 876643) (lf 116558836432926)) (node (lf 35736342749213) (lf 6912925767) (lf 16980599003) (lf 138551351017536)) (node (lf 128104447385737) (lf 14295916691) (lf 3424565) (lf 128104447385737))) (node (node (lf 22541666230281) (lf 169328817643556) (lf 14765719760) (lf 98965710602256)) (node (lf 87421443301523) (lf 69823216705591) (lf 9298226494919463764140) (lf 15435874339)) (node (lf 55528894308389) (lf 647245) (lf 69827243532351) (lf 117661971955796)) (node (lf 7315234853) (lf 52232641372183) (lf 3457353) (lf 7315234853))) (node (node (lf 918828892453707908) (lf 1107989974220161174) (lf 1062975421309026468) (lf 100065759117336)) (node (lf 118757524684948) (lf 4362592317) (lf 130857454665904) (lf 11275321384)) (node (lf 1026919682362613892) (lf 14832771277) (lf 3383707) (lf 138553766936676)) (node (lf 7449600047) (lf 14564368537) (lf 3539285) (lf 7449600047)))) (node (node (node (lf 9463472261) (lf 11879702673) (lf 14832804045) (lf 3359079)) (node (lf 99516339626131) (lf 68723570810925) (lf 7047258153) (lf 117658213859356)) (node (lf 103914386137229) (lf 6778691653) (lf 16510681304) (lf 12214689846)) (node (lf 1035923583082487942) (lf 1712209) (lf 3408169) (lf 1035923583082487942))) (node (node (lf 11208351879) (lf 3691405331) (lf 14967070879) (lf 3187075)) (node (lf 30238247673875) (lf 139100905971885) (lf 1925347) (lf 10604077086)) (node (lf 35736342732825) (lf 56630687883271) (lf 8389615677) (lf 14362001475)) (node (lf 1044928033423917192) (lf 186923151433796) (lf 3359031) (lf 1044928033423917192))) (node (node (lf 79790579942186610048679940) (lf 846776247694688404) (lf 1876069) (lf 116557896908816)) (node (lf 100615985488019) (lf 96114251527134608856825886) (lf 13503516619794991923246) (lf 98967321215016)) (node (lf 88253503491431971867082756) (lf 1794253) (lf 3162371) (lf 15772319828)) (node (lf 15906250925) (lf 1540282755446259734) (lf 3195211) (lf 15906250925))) (node (node (lf 113810124955783) (lf 1531963) (lf 61029942616103) (lf 116558433779736)) (node (lf 17044376608787) (lf 106115624304816) (lf 811059) (lf 13087703092)) (node (lf 56628003282983) (lf 15906480325) (lf 3375385) (lf 138553901154406)) (node (lf 11879702671) (lf 6241869851) (lf 3473751) (lf 11879702671)))) (node (node (node (lf 11074117765) (lf 12953460909) (lf 14832738461) (lf 3539303)) (node (lf 117108525703317) (lf 106115557187741) (lf 15638257833) (lf 15771861020)) (node (lf 52231030448159) (lf 55531042021381) (lf 1900760) (lf 12885450816)) (node (lf 10920940892388331929636) (lf 1712335) (lf 3162411) (lf 10920940892388331929636))) (node (node (lf 13356032135) (lf 12148170899) (lf 122610245099679) (lf 3506557)) (node (lf 30238247673863) (lf 1564735) (lf 68726792429613) (lf 11274616867)) (node (lf 303139) (lf 4765294601) (lf 139104127525053) (lf 15435874371)) (node (lf 10994736881380318609442) (lf 186923151433796) (lf 3522871) (lf 10994736881380318609442))) (node (node (lf 92919001325701) (lf 1396149973036711974) (lf 13134550210374361710628) (lf 15771762704)) (node (lf 18143619768329) (lf 106115691372703) (lf 1076488969238724782) (lf 13087604776)) (node (lf 99517145063557) (lf 1925327) (lf 3260675) (lf 126458199326806)) (node (lf 12684992653) (lf 9076798002144061571222) (lf 3342667) (lf 12684992653))) (node (node (lf 936845489248256140) (lf 12685107355) (lf 13208337187768711561254) (lf 10201423896)) (node (lf 10404369013426366930962) (lf 12953551024) (lf 2023635) (lf 126455917625396)) (node (lf 56628540203047) (lf 5436465223) (lf 3522841) (lf 1032299)) (node (lf 12819226767) (lf 14698569883) (lf 3277149) (lf 12819226767))))) (node (node (node (node (lf 1597573) (lf 35737416605737) (lf 68725718556749) (lf 3342691)) (node (lf 10403094675) (lf 1548349) (lf 8781695141208057757862) (lf 10469269532)) (node (lf 981871590655615122) (lf 1614019) (lf 1859763) (lf 105565330604086)) (node (lf 96218610196615) (lf 14966989007) (lf 3522845) (lf 96218610196615))) (node (node (lf 1105927) (lf 12953460881) (lf 1826911) (lf 3482023)) (node (lf 117108525670533) (lf 106115557138605) (lf 1908905) (lf 100066161770526)) (node (lf 999903581552427150) (lf 1630279) (lf 8523833435) (lf 126456722931776)) (node (lf 128104447402149) (lf 1712273) (lf 3178801) (lf 128104447402149))) (node (node (lf 22541666164741) (lf 169328817643570) (lf 14899970264) (lf 3539327)) (node (lf 47830836371463) (lf 69823350956079) (lf 16980484301) (lf 14227767331)) (node (lf 29140078370853) (lf 1477237857080344584) (lf 8523735135) (lf 16913031292)) (node (lf 1925307) (lf 990909030104334484) (lf 3547567) (lf 1925307))) (node (node (lf 42333143965709) (lf 135802505322647) (lf 1062977070778040516) (lf 10200834072)) (node (lf 153933775577096) (lf 860289795624386718) (lf 130857723297968) (lf 11275165736)) (node (lf 125906229436549) (lf 6241755205) (lf 3482023) (lf 126459138850916)) (node (lf 7449485359) (lf 14564384921) (lf 3424597) (lf 7449485359)))) (node (node (node (lf 106662426886276) (lf 11879702697) (lf 14832853205) (lf 3457381)) (node (lf 14161240211) (lf 35738221977629) (lf 7047274597) (lf 105563585773596)) (node (lf 51129505521691) (lf 1613893) (lf 2023639) (lf 117659958689846)) (node (lf 127005338427527) (lf 14966972559) (lf 3309861) (lf 127005338427527))) (node (node (lf 9597689991) (lf 3959857203) (lf 69825364418591) (lf 3539315)) (node (lf 7822122132367603810436) (lf 139101174472877) (lf 1007723) (lf 117658348077086)) (node (lf 18144022437905) (lf 5839052807) (lf 16980598971) (lf 12885934144)) (node (lf 128104984289417) (lf 14698602707) (lf 3473717) (lf 128104984289417))) (node (node (lf 1677860873) (lf 103366241173668) (lf 6913040483) (lf 100065222246416)) (node (lf 87421443301511) (lf 69823216672815) (lf 1957999) (lf 1925155)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 69826438225983) (lf 125358553464916)) (node (lf 7315365933) (lf 188022797295686) (lf 3490121) (lf 7315365933))) (node (node (lf 87420906365063) (lf 1107986125593821334) (lf 1062977070777794724) (lf 105563317338136)) (node (lf 118757524684936) (lf 4362477601) (lf 129757943038128) (lf 100067638165556)) (node (lf 1026919682631049348) (lf 15906513101) (lf 3178761) (lf 15301853284)) (node (lf 7449468943) (lf 14564368537) (lf 3359063) (lf 7449468943)))) (node (node (node (lf 10000343173) (lf 106114751766697) (lf 16980353237) (lf 3408231)) (node (lf 117110136283283) (lf 68723570810909) (lf 15638257893) (lf 125354795368476)) (node (lf 990878240020267148) (lf 5704818693) (lf 2015464) (lf 15772074038)) (node (lf 1035927981531652230) (lf 5436465169) (lf 3424553) (lf 1035927981531652230))) (node (node (lf 13355835527) (lf 3959840787) (lf 14967038159) (lf 3219847)) (node (lf 47830433718291) (lf 139100905971869) (lf 2056427) (lf 15771877406)) (node (lf 35736342732817) (lf 963883583311200390) (lf 8389501021) (lf 14362894422)) (node (lf 1044931881915957384) (lf 186923151433796) (lf 3408183) (lf 1044931881915957384))) (node (node (lf 84122371432583) (lf 103366241058964) (lf 59930162520101) (lf 117657408552976)) (node (lf 100615985488007) (lf 106115691405495) (lf 16040911055) (lf 100066832859176)) (node (lf 88255274378863047984037892) (lf 1925325) (lf 3187075) (lf 138552693194836)) (node (lf 12684992677) (lf 1540282755446259734) (lf 3244363) (lf 12684992677))) (node (node (lf 113811198828687) (lf 4228358203) (lf 61029808365607) (lf 117657945423896)) (node (lf 32437673631771) (lf 12953567420) (lf 203417839222834) (lf 116560312827956)) (node (lf 30239321546759) (lf 13758931085) (lf 3408153) (lf 15436071014)) (node (lf 16040468655) (lf 14967087323) (lf 3490135) (lf 16040468655)))) (node (node (node (lf 13221601413) (lf 11879686289) (lf 16980353181) (lf 3178861)) (node (lf 99516071190661) (lf 139101174472891) (lf 15638257833) (lf 10470015004)) (node (lf 86441664369572614550798358) (lf 125908377247941) (lf 2056315) (lf 13087801408)) (node (lf 89464347790445215167578120) (lf 14027448465) (lf 3244331) (lf 89464347790445215167578120))) (node (node (lf 1122313) (lf 12550856883) (lf 1004422578034032798) (lf 3359103)) (node (lf 47830433718279) (lf 69823350956091) (lf 13429788191944845393964) (lf 12080021539)) (node (lf 319523) (lf 7047012361) (lf 139105000063196) (lf 15436636262)) (node (lf 1433773) (lf 186923151433796) (lf 3506491) (lf 1433773))) (node (node (lf 684626317392527492) (lf 1396149973036711958) (lf 13134568226422339960868) (lf 138548129792016)) (node (lf 1261025489527685128) (lf 106115691307167) (lf 15906709713) (lf 116559507521576)) (node (lf 125906229469349) (lf 1794243) (lf 3293443) (lf 14362173526)) (node (lf 15906349229) (lf 9076798002144061472918) (lf 3178833) (lf 15906349229))) (node (node (lf 936845489248256136) (lf 16845873339) (lf 13208364209916567142438) (lf 15771828248)) (node (lf 10404369013426501148690) (lf 1597507) (lf 2023603) (lf 12080472116)) (node (lf 56628540137479) (lf 6376005711) (lf 3244315) (lf 1925246)) (node (lf 16040583343) (lf 9224371956933029675162) (lf 3342685) (lf 16040583343))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c23c1c32d079d 0x95a134c26909fe 0x58e05281630566 0x182a138c23904d9) (w 0x17bc1ea460b8c72 0x1e1607285750ada 0x9423c3c22d048d 0x19042f747898552)) (q (w 0x9823c6c5c90f17 0x18642dd847d09ea 0x17d42fb85670ad2 0xcb4249817907aa) (w 0x1e3e32085b48acf 0x38412f87918aea 0x5cc12e4793845a 0x167c0ab81bd059e))) (q (q (w 0x15642ab855b0b1a 0x3822c6c0010aaa 0x9f408647958182 0x15d208bc1170232) (w 0x1e661e887978f16 0xd8a3cdc04f01ca 0xf0a3cec43b086a 0x97a3cfc53f0a06)) (q (w 0x18fa3d0c0c9045a 0x3241e9463f8c82 0xf6c27e83de8f47 0x1c0c26086fa87b7) (w 0x1e9627c853e87bf 0x1e9e16c82df0391 0xf0a3d4c44f08f1 0x19042f147ab8146)))) (q (q (q (w 0xede1db87ad8bde 0x16b62d686330b05 0xf3c3d7c7ad0775 0x15b431484f68f63) (w 0x186431385f48c53 0x1ed63c785a88f67 0x1c923dbc6390bc9 0x9223dcc6d9094a)) (q (w 0x179a3ddc5650b56 0xef42c185e78c66 0x10e41ee45838226 0x57c3b581c88f7b) (w 0x28c34947bf82b2 0x85c0e447c18d16 0x1f1611182fc8f87 0x9223e3c5b504b9))) (q (q (w 0x143c3b247c9845a 0x1f3626085448f97 0x1c0a2b4c5690b09 0x1d622c2c7570146) (w 0x176a3e7c7050146 0x6f41a785a30c06 0x1f4628785188bb7 0x150a3e9c5110a31)) (q (w 0xa1c2a147d58556 0x16923ecc4010faf 0x11722d2c1bd0ac6 0xadc2a147db89ea) (w 0x1f7e29781c88fbb 0x1f0404d809d0ded 0x1f860e881c88f83 0x15123f1c6390b55))))) (q (q (q (q (w 0x16c2211c423098e 0x9243f2c5eb0c0a 0x1fa611687e78776 0x1fae30786270bd1) (w 0x17aa3f6c45d0776 0x12e42a247ef8c0a 0x1fce0ea81c88fe3 0xf6a16cc2df05b2)) (q (w 0x190430a42df8872 0x13923fac60907b7 0x168c0de47f78982 0x1fe620f87dc8b47) (w 0xbea3fdc41f0cc5 0x13e42a147fd8446 0x200615882fc8fff 0x972401c6330c75))) (q (q (w 0x18cc2e14805858a 0x18cc2f945978b2e 0x143428a45c38c86 0x18ce0f884ec8be7) (w 0x42cf86310ab1 0xa8c15a81c88c63 0x201e11682448c87 0x145a404c23904a5)) (q (w 0x1206240880b8a1a 0x20362f286390b95 0x722407c22d04b9 0x1172152c2a50572) (w 0xa041724811829a 0x1582172c127024a 0x17941da45618ac6 0x75c0e445638aca)))) (q (q (q (w 0x94c12882e10acb 0x17da409c23904e2 0x205e2dd88158c0a 0x203a40cc14d0339) (w 0x125422e481b858a 0xb5c17b481d829a 0x208618a8724903f 0x208e27681d509c9)) (q (w 0xf52412c3e30a29 0x205c1304827902e 0x20ae30285ce9053 0x39c2bec56b0af9) (w 0xbec15687a6905b 0xa7417b482f85fa 0x20bc10b81c90f4e 0x20ce18a83b49063))) (q (q (w 0x22f3c5e70c75 0x1f1a2acc55b0ab2 0x15dc073455b8ada 0x18ee1ca84e48adb) (w 0x139c276836f0999 0x14c24a8346899b 0x20d618a86fa8f8f 0x93a41bc3150e21)) (q (w 0x15ac2cd48398472 0x16f62b585bc8b37 0x6f22b5c56b0b65 0x3741a345b38c62) (w 0x18c60b2883881bb 0xd1a2cfc59f0379 0x175c1a7483b80a6 0x20f614d81c88baf)))))) (q (q (q (q (q (w 0x20fe15982a10391 0x11a2420c03f01cd 0x18e42bb48438982 0x182c2e545ab8b56) (w 0x211e3058594908b 0x942424c02104a1 0xb443c9484b83ae 0x189c2e6484d8172)) (q (w 0x902427c5790b9b 0x20341dd4241811a 0x14c027864a90a3 0x2156265846890a7) (w 0x39242bc0b904c5 0x1edc2bb48598f22 0x155c2aa800090b7 0x155e16888568aab))) (q (q (w 0x166242ec78b0b51 0x217e2bc85998c4e 0x1e54430c79707a5 0x20a41e948638182) (w 0x219e2b5824890cb 0x21a61dc885b01c1 0x922435c85b0771 0x1c92436c13d0282)) (q (w 0x21be0a2814d08d6 0x922438c0bb0d4d 0x12540d048738b56 0x213c0724875829a) (w 0x21de0598126909f 0x164a2e4c6410b91 0x16d62da88798c82 0xf4a43dc03f0691)))) (q (q (q (w 0x20f2132c265102e 0x22c1d84817854e 0x20f61f8851c8117 0x218a43ec7b5048d) (w 0x1904304487f826a 0x92427a845a8c83 0xb4406482649103 0x2e442c88569107)) (q (w 0x221e42f80e6910b 0x1542444c0530345 0x142a445c47909e2 0xd8425a87430116) (w 0x10bc1ea408b896e 0x84440b488d865a 0xee2447c2fb05ee 0x118c12748918816))) (q (q (w 0x146427c84ff0a82 0x21405748938a3a 0x225e2508516912b 0x112244cc3e50fa1) (w 0x744127489b8802 0x22760ea85410a0a 0x176a44fc21305f5 0x37a07bc0f701f2)) (q (w 0x170c2a840f990b6 0xfac28c45c387a2 0x228e24d85169143 0x114c24448a58a1a) (w 0xbda453c50d0932 0xd2a454c2fb03a6 0x3e41dd480d901a 0x200c30640f98252))))) (q (q (q (q (w 0x67e2cd819e8c1b 0x200e11c88491071 0x21261d7843307b1 0xee2455c3150775) (w 0x722456c3d10f5a 0x72214ec29d055a 0x87417e42ad843a 0x22c641083ba915f)) (q (w 0x93a459c7b307a5 0x70411d88b582d6 0x22de31c86168383 0x176a422c845068d) (w 0x5aa269c4d109a6 0x126c28e48b9804a 0x1e363c683469177 0xcee18483e50675))) (q (q (w 0xcb41dc87ad07a5 0x3c400c8252917b 0x17d41eb48bf813e 0x181430d847c9183) (w 0xef22fbc5f709ea 0xb6c14e48c38816 0x207a462c2fb05fa 0x87410981c9053a)) (q (w 0x84c40b481f918a 0xf4c2fb8264918f 0x22be15388ae8bef 0x2306064842f1181) (w 0xef42f3c5e70a75 0x14ec306845a9193 0x1162306c4bd0292 0x12e42a048cb8fd6)))) (q (q (q (w 0x233e2508710919b 0x1bd4380879d0d49 0xbf410e87a68f3b 0x189c30c48d185ee) (w 0x234e20588bc8c33 0xeea2f2c8b70bc9 0xe7422548b7906a 0x235e21c844a91ab)) (q (w 0x112a14cc2990c19 0x1852306c39d086e 0x102c1db487990f2 0x230e2f488c2876f) (w 0x23660b880b304dd 0x3b246dc6270c1d 0x145246ec0ef002e 0x22ea46fc50d0932))) (q (q (w 0x7c417d48e187e2 0xa9c40b87a711c7 0xbf410d87a691cb 0x1c410148e785ee) (w 0x205c47287a70422 0xab2472c8e7054e 0xbdc17e82d705b6 0x13d42d8824a855b)) (q (w 0x183c2f5881d0c0a 0x230c2058627076a 0x7222f5c14d062a 0x6412b460f85ae) (w 0x13042a04627802e 0x17be32085ee903b 0xcb418a83d308ba 0x7cc3f04641889e))))))) (q (q (q (q (q (q (w 0x94412b823b0fc3 0x109c09348c385fa 0x18142e7834891d3 0x23ae05183c48b9f) (w 0x2476c36f0899 0x19407b45618ac2 0x19609581110226 0x23be14382bd05ed)) (q (w 0xbf417d82db102d 0x23ce19685f691e3 0x9ba47ac5e30775 0x23de11c827103f2) (w 0x94a23dc44f08f5 0xc06c484b9096 0x21441a340d9800a 0x17162e385c491f3))) (q (q (w 0x46247dc1f104d1 0x113c23e401d803a 0x14f427548fd865a 0xcc01a807a91ff) (w 0x24063d382fa806b 0x172630a85c9068d 0x18560048003015d 0xf0a481c03904d5)) (q (w 0xb6c44f4905882e 0x227e157829f0392 0x722483c427088d 0xbea484c2af053e) (w 0xf1247dc2db11f6 0x13f405080f10036 0x243620089069217 0x132426088b904a5)))) (q (q (q (w 0x1eac1e4879f0a12 0x1e7e05183ed082e 0x1eae35c80c90e31 0x22e647888c70559) (w 0x11b629f850108d9 0x230c28284b10a81 0x230e15582f704a2 0x231e35980c90e25)) (q (w 0x1372478c3150ed9 0xc2419c44dd8966 0xc2618483368673 0xc8a19bc30b0761) (w 0xc1c1924323860e 0xec62888270864b 0x902412c50f1049 0x144428b42418506))) (q (q (w 0x1e2604d8788921f 0x60225fc4a9097d 0x4fc0c14181827e 0x55609e81548307) (w 0x114226ac4ab09a9 0x4f40ab4451895a 0x23f624788fc82af 0x2272446c0bb1119)) (q (w 0x12ac269489d856a 0x204e47b881289a7 0x22c6c13d0b19 0x1574000455f8abe) (w 0x15762b880828003 0x6f2041c5730105 0x16840de45718b3a 0x9e62df8278837b))))) (q (q (q (q (w 0xd3a2b9c5d3069d 0x17641a7459d8baa 0xd3e2ee834e8b43 0x13da228c60708a1) (w 0x18bc27b45bf8c56 0x13de31684f68ba7 0x16fa2aec6390ab9 0x18142bd45bf8c72)) (q (w 0x162630285888af7 0x20a2c3c5c70b0d 0x18d42b840838b8e 0x15ce31a85728ae3) (w 0x22cec6370b39 0x18940de40018c4a 0x168631285a0837b 0x157a2e3c6030bc1))) (q (q (w 0x1d0c007455f8c06 0xd661ac800e8bab 0x3a185c30b001d 0x1b140074307860e) (w 0xbfe17f800e8bb3 0x3a186c30d001d 0xd7c007435386a6 0x177636e800e86bf)) (q (w 0x3a2f0c73b001d 0x1c7c00746038e66 0x181e3a3800e8c0b 0x3a312c74b001d) (w 0x1c2c007462b8e6e 0x18be39f800e8c5b 0x3a31ac673001d 0x194c00746378dea)))) (q (q (q (w 0x360068362801f 0xd8a003c00706c5 0x50c228400b8016 0x114614b85ea86c7) (w 0x22022f5c48f0c81 0x1f6c1224639829a 0x8bc2d94641829a 0x91c0a586538462)) (q (w 0x640b54673849a 0x1902362c2531096 0x97a320c7e30c16 0x97a36ec2c30192) (w 0x86415d46f58b7a 0x151429f84ef0a5e 0x1e8215dc4a30982 0x8f4129470b85a2))) (q (q (w 0xda42ed423d82be 0x116c22e84a90396 0x1cce19686fc8e3f 0x1c6a39bc3150edd) (w 0x1e82164c2c90586 0x116a39dc22d10fa 0x183a39fc5af11b6 0xbf417b82110436)) (q (w 0x84416d82fa8c1f 0x1ea3a1c60f1212 0x93a03dc1f303fa 0x70411d87478042) (w 0xbdc44e81f30392 0xefa0e0c8c305fa 0x1f6e073874b90b6 0x1f7a440c7b70775)))))) (q (q (q (q (q (w 0x7562a2854303aa 0x1f7e28783e30a31 0x16ce0ba817b0b65 0x5aa0e0c2ab0381) (w 0x93c128802103b6 0x230e2a285430a0a 0x84610d82110391 0x11ea10dc0b50ab1)) (q (w 0x4f40ce491182f2 0x8d412f4913827e 0x1aea05ac0b5122b 0xee248bc71b05ba) (w 0x2e443449198f6e 0x246e05c80e490d3 0xbfa48ec17908f9 0x181248fc0970156))) (q (q (w 0x2486003800b001a 0x248e02983150695 0x1dfc003800b0c49 0x2f605e821a924b) (w 0x170210dc0b904bd 0x9de13b82d5037a 0xc9216ac2bd05f1 0x4641e38377003e)) (q (w 0xc041da43778152 0x15cc30f84be8b83 0x15c42d349278952 0x15cc2ef420b8416) (w 0x177e0e584be8b4f 0x116a494c23904a1 0x13d423e492b895a 0x7960f2825c925b)))) (q (q (q (w 0x24be09f813d0341 0x11ea016c02d08f9 0x24a20f1c1e703c6 0xac01649318556) (w 0xb622784588057 0x20e2499c0530341 0x12e429f49358556 0x24e60298348926f)) (q (w 0xc1a495c4a91255 0x13240b5493b804a 0x3400585e0927b 0x217c0d2493f800e) (w 0x84c0e4485f81ce 0x248639589209283 0x250e25484ad08b1 0x1f24a2c0b904c1))) (q (q (w 0x12121d0c0730742 0x18aa4a3c4d9031a 0x1d8400680070016 0x252e43c81a29293) (w 0x5e422e88470341 0x5e40d0494d889e 0x254642c8262929f 0x1244488838308f9)) (q (w 0x7221c1c179089e 0x14bc244848303f6 0x15142a184c90a02 0xf141b9832492a7) (w 0x14bc2a049558786 0x20e4401816a92af 0x256e26c848a92b3 0xc924aec00b1275))))) (q (q (q (q (w 0x16f430e495f800e 0x156e2ad859292c3 0x165e0d1859705e1 0x50c497884708b9) (w 0x344924963827a 0xb0c44249258efe 0x5e44a5847c910b 0x205a4a5c491089e)) (q (w 0x239c472888f03fe 0x87610e894091cb 0xbf24a0c60b08b1 0x7ec0c84965844e) (w 0x9420c8c4890906 0x2cc13147478e8e 0x233614388cc92cf 0x1c610a807100f9))) (q (q (w 0x93a10ac0b90d5d 0x13fc2a08747127a 0x12ec22c493d89f2 0x170439849698626) (w 0x18443f783b492d7 0xb040be825c92db 0x2f40bf82608583 0x25be2d1859f0abe)) (q (w 0x1462240c4810909 0x1b8a4b8c50f07d2 0xcdc28549738942 0x142e1f887d2866f) (w 0x14fa4bac4170791 0x2403049778982 0x227c15640618162 0xab626f853e8163)))) (q (q (q (w 0x1462362c6c501e1 0x13c4464489f87e2 0x25b64b684589193 0x3443de49799192) (w 0x126c28d497b87ce 0xbdc16c85408a37 0x3ba16cc82f0562 0x14724bec057019e)) (q (w 0x3241e8497f8942 0x94232816a9303 0x3b401880f09307 0x94c425816a8063) (w 0x261e26086e2930b 0x120a4c4c78b07a1 0x240c1d844818902 0x23f2481c2390a22))) (q (q (w 0xe54275498b87b6 0xe42ee498d8972 0x263e136826b010a 0x14344c8c4990a2d) (w 0x2dc05f85609327 0x11e24cac34f07a2 0x225a4cbc3d50f66 0x11f24ccc4c10f4a)) (q (w 0x212c4c1499b8f66 0x260e18a87ec9097 0xf4a4cec44f091e 0xb5c3f0499f8f16) (w 0x268e250816a9343 0x1f4a4d0c9a11071 0x105c2a249a587d6 0x232e46583ba934f)))))))) (q (q (q (q (q (q (q (w 0x972159c2b30c61 0xf4a318c13f0282 0xa043f049a98182 0xf0a4d5c2fd05ee) (w 0x3824d6c3c10046 0x8f4192474b8e96 0xe542244005800a 0x26be18083ba847b)) (q (w 0xc0c4d485f10f6e 0x26ce24685169363 0x1cc24dac9b10e61 0x111c4dbc3eb0776) (w 0xc0c4d485f10f6e 0x1cd41fc83fb0602 0x26ee04382fe9373 0xff41f783c3135a))) (q (q (w 0xfc433849bd87f2 0x146438488991372 0x26fe18189a89373 0x19c44e0c3f1088d) (w 0x94c002893a9387 0x1bcc36d891f078e 0x97c131822d02f2 0xbfc1f589ac800b)) (q (w 0x1416886ab020a 0x3044d485f90b7a 0xd5418189bd0ce2 0x143439e83f907fa) (w 0x1702002c4ff0e92 0x26c44e141058816 0x1cd44dc80050e62 0xfe41fd87091132)))) (q (q (q (w 0xd563f28246800b 0x21a21e3c0a11375 0x1f5c3c343fd8252 0x26a439a45c18ad6) (w 0x21a61d384488faf 0x45a48fc32112bd 0x7e17f8107003e 0x45e006800705fd)) (q (w 0x1d041b6893b873a 0x26c614082f692bf 0x95a4dcc10b04fa 0xac42a249ab9356) (w 0x200611188009377 0x247618283031239 0x97a49dc3a31275 0x29c17f49bd857a))) (q (q (w 0x1bd42fc40a7810e 0x10ec1b7891e8deb 0x29c223844d12ea 0x14fc13e810d0216) (w 0x105c4d685030a86 0x29e17f874107d6 0x247e18283011021 0x236c48f84a10e71)) (q (w 0x123418083b50bd2 0xc1428f8628923f 0x46400a80ea92eb 0xdbc00340158132) (w 0x2704075c44d0876 0x1fbc1dd436f87e2 0x1bcc18087870b62 0xa1c13e810b056e))))) (q (q (q (q (w 0x3ae07584469387 0x1cd44e2c7af137d 0xdbc33880eb07ca 0x15142a1852f021a) (w 0x270c1808741083e 0x30409a874a81d7 0xf941f887350ce2 0x257c225436f8602)) (q (w 0x10041b7843b12bf 0xa142a1841b000e 0x3ac348810b020e 0x1d0405387311386) (w 0x1c7417f80050e12 0x90405289aa814f 0x247c28b40eb8562 0x20c416c86db09f2))) (q (q (w 0xbdc14081f3021a 0x1004210873105fa 0x752120c2b10e82 0x43441782f703e6) (w 0x1d0412085430a5e 0x25d447a42418562 0xa16398822d0602 0x3ac3a382410de5)) (q (w 0xbfc00287410562 0xe7c22540eb814e 0xb662b586128483 0x26e21cfc4fd0789) (w 0x29e00280a701d6 0x1fca075c3f101d9 0x1d0417b82fd03e6 0x1fce18183d28843)))) (q (q (q (w 0x10862a089b10841 0xde62a183790a81 0x1aac328843b0481 0x442120c12d026e) (w 0x8b414782470b5a 0x1a4412082510de6 0x2340798401083e 0x1a42120c543010e)) (q (w 0x1cc4200841f06de 0x3412083eb0a86 0x1d04210871d06f2 0x18a42d482468483) (w 0xde61f8844c86df 0xa12210c3eb0509 0x9443798421120a 0x10861f287bc850b))) (q (q (w 0x21c046808f0509 0x86e116821a811b 0x3aa046c08d0481 0x422120c089010e) (w 0x16c2142c50f0842 0x4c43c3811f0b12 0x1aac37982c30172 0x109c1428101056e)) (q (w 0x22404780f307ba 0xf94287827d050e 0xadc43f869081e7 0x17e42b587870de6) (w 0x1cd41438303137e 0xfac48240f381e6 0x47e4e287308203 0x1082080c3010202)))))) (q (q (q (q (q (w 0x42408087350a1e 0x19c4079871d0562 0x224046827d0482 0x1c240538087011e) (w 0xdcc1e24089800a 0x8940db408d8786 0x3ce1f78518814f 0x24ea080c4931239)) (q (w 0x2cc00a41098e82 0x16dc1da825f0802 0x8b431485bf0bc6 0xa0c13e82510de6) (w 0x90417f810d0132 0x14841f883050602 0x7a00ac6ab05a2 0x10641e183c9011e))) (q (q (w 0xfc400a8731078e 0x541208106802b 0x21c46e82fe802b 0xfc400a812301d6) (w 0x7e2e68346802b 0x541f8895f1381 0xbea00ac7450e92 0x543844087857a)) (q (w 0x1f1a00ac089000a 0x2474044c61b1056 0x129c25086db0e72 0x16fa047c3010606) (w 0x1ec4398410d845a 0x14741f283eb0e6a 0x109c1808303011e 0x23c452873c811f)))) (q (q (q (w 0x48e44d896a811f 0x1cd44d485f10f6e 0x90618183e507d6 0x1b6c48e80530b91) (w 0x147445d84a70e7a 0x23c18083030482 0x3041eb408f8212 0x9f61f287d68483)) (q (w 0x543388005011d 0xc0c13e408f8e12 0x906181824084fb 0x1cd210dc2d10435) (w 0x9f412085150a1e 0x1edc4db851c8483 0xc0421382410be2 0x4240914241891a))) (q (q (w 0x1edc246851d07d6 0x1472091c2410be2 0x23c091827d091a 0x1c2400a8671000a) (w 0xfac08f8734800b 0xf7200ac30107ca 0x19c2047c3d90076 0x20ac3e883e91076)) (q (w 0xc0c36d891d0c36 0x1cf4253848d0602 0x145a08fc7090936 0x47e08f81238a1e) (w 0x19c2120c3a30899 0x19c200ac3f1002a 0x1cd418083f1138a 0x47c45d83eb0e62))))) (q (q (q (q (w 0xfac4da427d8e12 0x2a141c3f10ce2 0x11341fd83870746 0x1640774285888e) (w 0x40433880b30db6 0x1e2c1ed89bf0fe6 0xa0c1d9896b0bc6 0xf1e21d88d48787)) (q (w 0x105420c800b020e 0x10041fc83c30e62 0xa1414180090e82 0x1cd439e82830e82) (w 0x1c24002811f04fa 0x41e14b8246800b 0x1f1208fc8ed0a89 0x7dc272427d8556))) (q (q (w 0x426005810883ef 0xbea08bc00b022d 0xa0e10781b303f2 0x422142c4c112ad) (w 0xdb4084c39d0e82 0x1aac06483d68787 0xc0c306843b0e6a 0x1d0408b43d9884e)) (q (w 0x45c1ec844a822f 0xd541dd43c38786 0x10cc21b811687b3 0xfee253851c87f3) (w 0x1cd41e787ad0209 0x1cc43a286911132 0xc0c20a841b083a 0x1086226844b084e)))) (q (q (q (w 0x10de24d81010e79 0xf0a2d6c2c504bd 0x1aac225844d086a 0x226439a87491182) (w 0x40430d8619102a 0x1cf428e84a70db6 0x108438483031176 0x185c3db81048787)) (q (w 0x104c39886910202 0x14341ff873d081e 0x1438484f909fa 0x4061e181090a32) (w 0xab2082c4110211 0x145408281090a5a 0xab608087450786 0x41400283ff0211))) (q (q (w 0x1d1415684f909fa 0x1452002c3c30202 0x5e439e850d086e 0x17d42de861904c6) (w 0x32416883d70bf2 0x45c21a87490d56 0x109c1fc83870e6a 0xf0c3848303000a)) (q (w 0x141fd86da800b 0x1c22002c3c30746 0x145a002c005002a 0x216c0714015894e) (w 0x41628780148203 0x139a084c1450371 0xebc1ee411789b6 0xf0e2888896855b))))))) (q (q (q (q (q (q (w 0x24da11ec4270479 0x142c00243dd8802 0x108620b83c087f3 0x3ca21bc0a304a5) (w 0x128428a45c98a22 0x1a4610482f08ca3 0x180a355c4c508d1 0x1d540058007001a)) (q (w 0x24404f86028de7 0x1cf610687c28e13 0xa9426c820f09cd 0x66c1a347418a8a) (w 0x176a3a2c8fd065a 0x14523d8c2cd059e 0x14bc2b247bd87d6 0xc8c1b9853f0f9a))) (q (q (w 0x119c23481fb004a 0x114c45384c10906 0x159624d850d0f7a 0x75c3e1c02502d1) (w 0x14043e8c46908ce 0x1f5e26087cd0a7e 0x11e423e81eb0301 0x2c00686348303)) (q (w 0x42a3f9c67f000e 0x3041e8410b8502 0x194c12342818f16 0x42e08581248ca7) (w 0x13f41f780930789 0x20c640a89a8824b 0xcb41f885bb0cce 0x143436986cd100a)))) (q (q (q (w 0xf42476c141027e 0x1e8406485bb102a 0x241644c86c891eb 0xcb447e87b307a9) (w 0x1b0c4d082fc923b 0x14c443892e923f 0x14c18a8962910f 0x127c24c86bd0d96)) (q (w 0x22cc23e492f891a 0x24bc366832d1167 0x228424686c90d8e 0x50c09f890f1132) (w 0x52497c0b30a22 0x1234443493b8a22 0x24ec35e8517110f 0x20fc3618687026a))) (q (q (w 0x144447b86cf102e 0x76401a4957925e 0x2540e487e10bb2 0x1a84343864905c2) (w 0x1b3c09881350272 0x69c44386bc806b 0x93c13780350a2e 0x8e44ab82511006)) (q (w 0x24bc1d8851111ee 0x24bc1d88957123e 0x142c33340358d9e 0xcb423e4035806a) (w 0x24ca04ac143027e 0x11720d3c13d027e 0x50c09e83b1862a 0x4fc40286d28bb3))))) (q (q (q (q (w 0x123404a46498282 0x1b2c2ec86c68d0f 0x123425384a10f3e 0x1b3434386170c16) (w 0x1b2428c851d0a1a 0x992350c3f112e2 0x30417b82bd065a 0x143c28686c90d9a)) (q (w 0x50409f82ab0a2e 0x1a8433380350d82 0x145c47686c88d9f 0x1b0c3cfc8990a3a) (w 0x1b0424686cf8d9e 0x1b3c3604887806a 0x30413046cf806a 0x1e3c44c86c911db))) (q (q (w 0x4fc02981a10b26 0xd4360813d0282 0x221e44386a10cce 0x23f419688310c35) (w 0x1b2c36686c91063 0x1af4252849f1132 0x1a8433386cf110e 0x1a8601a86c1027e)) (q (w 0x210a367c82907a1 0x126c091482982be 0x247e1ba8322910f 0x14842df85f11351) (w 0x50441e86670da6 0x1b4401a86c10286 0x2294366832d0d42 0xbea350c8990d92)))) (q (q (q (w 0x18c448982bd040a 0x1af430e85bd0b36 0x1a8424684a7012a 0xd436088a50d9a) (w 0x1b02350c8990d92 0x1a8436180350c92 0x126c34386cc8da7 0x1b4c2dc86190f3e)) (q (w 0xd436086a10d86 0x23b201ac8990d92 0x256a343c141027e 0x4cc07341898312) (w 0x1b261f5851c8d43 0x16fa369c4190899 0x9123cfc1430282 0x1afc09e81410a6a))) (q (q (w 0x14d63f1879f006a 0x185c04a88a50d99 0x243c36040958a6a 0x123429a85b70d0e) (w 0xfbc28e4535812a 0x123429a86670f3f 0x176204ac6c7012a 0x1b2c36688fd0fea)) (q (w 0x123409f84a10936 0x1a1a2ecc83d0a6b 0x1afc09e87c90f6a 0x14cc1dc47b5806a) (w 0x16a42d886290fde 0x50c0a0809510da 0x1fc204ac0350d7e 0x1fac4194143850e)))))) (q (q (q (q (q (w 0x14d629a85168a67 0x199a3f5c41f0a85 0x14d22ecc7b50bb2 0x14d62ec86c10a22) (w 0x1e3c343883d0ccd 0x1b04143824d0b52 0x1ef427c85110a86 0xd435f813d082e)) (q (w 0x25436885350d8e 0x14d407986c6812b 0x128404a45358a22 0x1a1e3dd85948bb3) (w 0x1b340d3887911f9 0x4fc2ec86cb0936 0x14d43338095091a 0x23f4433861c834f))) (q (q (w 0x129424f86cb0d9a 0x1afc09e8141027e 0x1af209fc095006a 0x3ca0d3c13f034e) (w 0xbec361439f873e 0x244c15e82050c92 0x16bc3c785990c62 0x4f40a082490b52)) (q (w 0x69c360813f0d7a 0xd435f8095091a 0x111c1c3844c806b 0x4f63f283b8812b) (w 0x241209fc4a71049 0xe2426e4035806a 0xc8a0a0c4e709de 0xe8c27741a7804a)))) (q (q (q (w 0x106c08f4387898e 0xe261d3844a823f 0xbf229ac41b0481 0xfe433845d9850e) (w 0xc16182836287f3 0x12021b1c0a30e11 0x12740c444818a1a 0x18c624a89228313)) (q (w 0x1d02324c4911299 0x13ec245449d893a 0x12444884487890e 0x199e25087d68917) (w 0x2572338c44f1021 0x8b443346bd801a 0x7b42ad819c8d7f 0x122c0bc849103c6))) (q (q (w 0x534116868683c7 0x177c29185d283db 0x117422d871f06d2 0x7b40ce86bf0c26) (w 0x96400285710c3e 0x113c0bc84910706 0x12ac0a6822d03c6 0x174a0f1c0350916)) (q (w 0x14942e941ed8a56 0x78c0f68369124e 0x184c22e845b0396 0xe0c12c80050d7e) (w 0x113c0bc8491033a 0x7b618286288397 0xc541b4c80d0769 0xee43f2824c8707))))) (q (q (q (q (w 0x14fc2a08401050e 0x149627f86c48a47 0x1f3427c80151185 0x11a2295c2b70fba) (w 0x14aa2adc81d0a02 0x171c310452b883e 0xd940a484bf0736 0x4cc318845d08b2)) (q (w 0x17a43ed85cd11b6 0x23f22e3c83300a6 0x5e41dc85df8bca 0x142c4b887070e46) (w 0x14c41bd85c70cde 0x1b64246852b0d1e 0x126c393844f094e 0x128439287211042))) (q (q (w 0x1d1422e45c78802 0x17a41ed85cd11b6 0x179622788330bc6 0x249c1f9841b1241) (w 0x11641b2837d0292 0x236c31887c708ba 0x19bc41985e90b9a 0x171c2f2872312e2)) (q (w 0x1234298871d0802 0x1c9c22784a70db2 0x1c9439088210936 0x8dc27b45c78942) (w 0x190c2aa81e10ae2 0x14fc2a2861f0a3e 0x53c0a484b9097e 0x117422c83650662)))) (q (q (q (w 0x173446d86310f8e 0x19bc41985e90fde 0x1cac2f2872312e2 0x113c298871d0e52) (w 0x134423c4237806a 0x524493832b0e5e 0x236c30c845d08b2 0xcae22785310e3a)) (q (w 0x102419585e91161 0x20842e38237080a 0x1234295868f0e42 0x126c39384a70db2) (w 0x151211bc4a10e4a 0x1f7c391432b86ea 0x12fe1ca83488663 0x186c213882b088a))) (q (q (w 0x5e406088fd0ace 0x1c1a27bc053065a 0xfac20b84f70fa6 0x8dc1988725091a) (w 0x1b6424d87270942 0x10da198c66f094e 0x13f427f88eb1096 0x10de1f780a30a32)) (q (w 0x8de25382370662 0x20a445843318d92 0xcb44d485f10f6e 0x143428787270e46) (w 0x243c383851709f6 0x19bc1988721046e 0x38c3cb89a889ef 0x147e0608053065a))))))))) (q (q (q (q (q (q (q (q (w 0x243c38384f70db2 0x1592295c66f046e 0x1e2c45889a9064e 0x38c2bb85750f6e) (w 0x304295872700a6 0xcc439087070e56 0x243c27b86d90cde 0x48c3914331846e)) (q (w 0x69a198c2370662 0x2664233846906e6 0x20f419844f78982 0x2dc1e94237846e) (w 0x8144c64331865a 0x92416c845c8a57 0x15963cc80e085b3 0xc922b3c0c11179))) (q (q (w 0x11e2232c02508ca 0x15c62278479865a 0x24fa2e3c0c101c5 0x2dc1e8461f8ed6) (w 0x167430084308c43 0x167619683d28863 0x180647e896104c1 0x2c003800d001d)) (q (w 0xf84210400f8cba 0xb44064826287c3 0x2ec21583d08c63 0x10a421685da8857) (w 0x8bc12346bf806a 0x2ec09880e48d83 0x3de01a80f68d87 0x134a032c03500c9)))) (q (q (q (w 0xd433944d3806a 0x16ce01a85b28ce7 0x22aac0350aa9 0xd42b04001806a) (w 0x156601a85588ac3 0x168a2afc0350abd 0xd42d245a3806a 0x167e01a859e8b4b)) (q (w 0x176a0dec0350379 0xd410545db806a 0x9de01a82768417 0x25ba05ec0350179) (w 0xd44ca46c7806a 0x1b3601a87b08d97 0x13ba01ac0350ca5 0x12943b34653872a))) (q (q (w 0x24ec33646d1893e 0x157c2c881828e13 0x1c7e487866c8307 0x1b82063c0c707a1) (w 0x13a23a0c75b029a 0x157c2c744e989ba 0x1e5e487871a8e8b 0x1dda3ccc44f1305)) (q (w 0x3042b247b18a1a 0x1eee2b0834e8f6b 0x23223ebc29d05f9 0x115e27a824b08ae) (w 0x922195c3730655 0x640d947dd829a 0x141429f480d836e 0x20a6094884c9023))))) (q (q (q (q (w 0x1592415c84508b1 0x91a422c1310176 0xc443dd484b851e 0x8b4060825e909b) (w 0x10bc05d83d090cf 0xb743bf86b710db 0x16f43c588670e2e 0x232615e85ed0bc6)) (q (w 0x12d4259849b0901 0x23ae11186e88903 0x23b625884b70a81 0xd5c23381a708d1) (w 0x120a482c4b50962 0x12d42598485007a 0x24462f58754807b 0x8ac38b81790c01))) (q (q (w 0x57437487471252 0xd5c1b081670c3e 0x57604f825706ba 0x252406880d305cd) (w 0x27c07480b302ba 0xd5c0e381c50c4e 0x17da069c36106ba 0x6ac4d140e98192)) (q (w 0x147428c84ff049e 0x22943b980d30386 0x3c2069c3f105e6 0x68a0aec0ef010a) (w 0x1ba40bc880f0b6a 0x1234102803f035e 0x175406782e682cf 0x9640b380ef02ba)))) (q (q (q (w 0x1dcc15e81c7038a 0x14740698701114a 0x5743e9871682bb 0x2374133851882bb) (w 0x41c3bd41ab82ba 0x3c404c869d11da 0x97c2db87e302ce 0x147446e80b3045a)) (q (w 0xaf40ae81ab0e2e 0x1c04452877305e6 0x5e440740d381a6 0x34e1f880d282bb) (w 0x25420b3c17910ad 0x1d1c45a41ab82f2 0x9740ae822b0e02 0x5e40d185930f1e))) (q (q (w 0x1d520d7c6e90386 0x223418a89490fbe 0x164c305878b0ce2 0x1c040a681a50b2a) (w 0x1c5c16e89590d6e 0xd5c0e1877f035e 0x115415e836106ba 0x88c00786e9009a)) (q (w 0x34c3f98205044e 0x1dcc1ab835d06c2 0x23aa069c2f3114a 0x22943b980d30922) (w 0x14741f5890481a7 0x34c0d7c76b0942 0x99e2be80e281a7 0x9aa179c4f508f1)))))) (q (q (q (q (q (w 0x73c0f145d5832a 0x8b40ae8245059a 0x164c1ed878f0fc6 0x5342ca860b08b6) (w 0x25220e7c491089e 0xd5c1ae83611132 0x240c11c85d483c7 0xc542f245d58a22)) (q (w 0x1094271844c8c4f 0x10dc3c482f70556 0x13fc28e836106ae 0x252a35bc0d30a32) (w 0x1adc3f9832d00a6 0x78c1b0835d06ae 0x34c23885d50e2e 0x6bc10286e9038a))) (q (q (w 0x98c2a7847a8d6f 0x164c3c783db1312 0x1244060804d0346 0xfc433f447b82f2) (w 0x89c00786b708f6 0x71410285d50e2e 0x34c1b0835d06ae 0x1dfc0d786e908e2)) (q (w 0x2284488447183c6 0x11ee0598511029a 0x3c30e8051033d 0xd5c102822711fa) (w 0x6bc248836106ba 0x9a40b881e30dd2 0x5340f180d308f6 0x6bc37484710e02)))) (q (q (q (w 0x34e0e7819c801f 0x534007871702f2 0x124410284710e02 0x88c3bf86e9035e) (w 0x67e1938486801f 0x3e00784810ee5 0x6be23487c308cd 0xb920e7c3a709c9)) (q (w 0x73a01bc03b006e 0x70c11484b10966 0x126c01dc00f038a 0x1dac3df84688387) (w 0x12d425881c7038a 0x22ec1f28308838f 0x143424f803d0906 0x70c25a835d0966))) (q (q (w 0x70e1d483e0807b 0x144411c808b04dd 0xc5431d83428117 0x219c38081c7091e) (w 0x17e42fa85bd0b9a 0x243c38b82c51352 0x1d5433f8761065a 0x12cc1f583f107ca)) (q (w 0x1dfc007872b0962 0x71e28e803d0ee6 0x12440bc814d01a5 0x8bc11885b281a7) (w 0xee0e3803a839f 0x972114c3150ce1 0x16f41ed825d925a 0xf3c2f7822886af))))) (q (q (q (q (w 0x22843aa808b0e02 0x1e121aec761065a 0x17921f0c1310176 0x109c3aa83151136) (w 0xf2c288835d1142 0xfc44b380ee86bb 0x14c30e867f0b7a 0xb144a588fd007e)) (q (w 0x8141ae871702f2 0x1ba43bf848d0e56 0xcb4250876b09c6 0xf43b9803b001e) (w 0x3e01d84a703c6 0x71a01dc4ff049d 0x20620d4c00f0352 0x12843b58229108e))) (q (q (w 0xf43b98205091a 0x6a4374800f02e2 0xd7624985e4838f 0x1c0411c8971066d) (w 0x12dc0798755038e 0x65400484b506c2 0x7140d481930a22 0x78a0e3c03d001e)) (q (w 0x22242c983db11fa 0x12843b581c70cfe 0x5c43b98205091a 0x6a401e800f0dd2) (w 0x6a40c985110a2e 0x3e0e2803d001e 0x139a01ec32d10fd 0x64e00784b10966)))) (q (q (q (w 0x16420d4c78b0b39 0x9320e2c1810abe 0x23241dc41c7828a 0xf943aa876105f6) (w 0x14641f8867f07d6 0x12c429f8401001e 0x23b41558701096e 0x4f609e824683c7)) (q (w 0xa1c20084170eaa 0x8b425b84b10a7e 0x1c040f185110e2e 0x1c020f1c8ed0556) (w 0xa1c34e86410552 0x1f1c17e840b0b96 0x3c25386e90bca 0xfc433f8193091a))) (q (q (w 0xcb44508755062a 0x78c3bd84810ee6 0x78e28c88990ec2 0x11f402885cf0c35) (w 0xe541d381790cba 0x129c275832d0dd2 0x123400784b10966 0x1c5c3b0844f0326)) (q (w 0x1434288850f0ee6 0x12843b541e383c6 0x1ba20f1c19303c6 0x1c0219bc193094e) (w 0x68c11481710116 0x17442e5859b0c16 0x22843aa83150686 0x8244a587170a22))))))) (q (q (q (q (q (q (w 0xcb41d3865d00a2 0x78c395848d0ec2 0x1dac24d8773066e 0x13ac1ca81930942) (w 0x226400784b10966 0x22e0a68244801f 0x42205ec0bd0b3d 0x4261a5845d007e)) (q (w 0x6920c9c3151101 0xe6a0f1c149040e 0xc7422e42078b4e 0x14c1a54337829e) (w 0x167c0bb85588697 0x2dc05f856086c3 0xb1c15f85a28737 0xb1e16e82fa857f))) (q (q (w 0x13aa238c41f1375 0x32c2ac447b874e 0x120e00d83228903 0x168a258c4a302dd) (w 0x2fc07141498292 0x17f420640418082 0xe9c22644b38b42 0x104c20e8920896b)) (q (w 0x12de15582fc883b 0x38a271c78b0f05 0xcf4071459f80a6 0x9322d0c3bb07a6) (w 0x9322d3c14d051e 0x1eea2d9c28d02a2 0x7222e7c3170652 0x3c13682d705b6)))) (q (q (q (w 0x51c146824c8ba3 0x8b40a3858c8bab 0xca42b945ef829a 0x15ce1b3840d0bf6) (w 0x175e20384030bad 0x1a322fec41f0d2d 0xaac40e4641883e 0xa1c0e3846c8cbb)) (q (w 0x173a0e3c4c10f9a 0x932236c311065e 0x11fa149c1470526 0x153e0bc815d0a9e) (w 0x97c0bc854d03d9 0x5e423f41ed84c2 0x173e28084668a9b 0x72233fc0c51229))) (q (q (w 0x3c3d341c9801e 0x1ade00788128d3b 0x1332374c00f105d 0x3c15244cd801e) (w 0x1c06007883e854b 0xa7238bc00f102d 0x3c462429d801e 0x1d5600788d08e57)) (q (w 0x1f823b0c00f1171 0x3c473476b801e 0x1dee00789008ee7 0x190a3bfc00f1211) (w 0x3c4474643801e 0x1e00780068f4f 0x183a0e0c00f0381 0x3c0ea460f801e))))) (q (q (q (q (w 0x846007821083ab 0x32005c00f0015 0x3c4a9400d801e 0x1efe00788e48f77) (w 0x2c210ec00f0439 0x3c40f40b1801e 0x1d0e00787428f87 0x127239ec00f0e79)) (q (w 0x3c35e449d801e 0x3e00787d68d7b 0x1f1e065832f07a5 0x18da3ebc2a905ed) (w 0xb2c2184637800e 0x1afa165c6cd0bb6 0x1dfc17b4431859e 0x1f8616e86cd91f6))) (q (q (w 0x204e003800d0c59 0x181a40bc8690c9d 0x157c0a44819801a 0x34005862e8293) (w 0x88c163481f800e 0x20e07a8082905f 0xa7207ac2a90f89 0x22bc3bd47c5841a)) (q (w 0x1eb42ce483f8446 0x3400586368f5b 0x128c0ad86aa8c6f 0x211e48b82f68d57) (w 0x177242bc29f0e79 0x1cf22eec007001a 0x21fe17e82f705ae 0x49a447c44f08b5)))) (q (q (q (w 0x1d606780750216 0xf4a015c02b0301 0x2c40c40298052 0xa342d1410b800e) (w 0x113c22e48198512 0x21ee1ca887a9137 0x22d610782190391 0xb8617182e10391)) (q (w 0x20a42bc857058d 0x2c2ee40838462 0xb5e16b81c88bbb 0x21fa271c4e30c11) (w 0x85c34e485790ae 0x1dea45cc2f705fa 0x1cf6157829f0e7a 0xb6c16b48c59172))) (q (q (w 0x6c425881b685af 0xb6e18b884c8363 0x12c621a843b0c6d 0x213639388570ee9) (w 0x1ba242bc39d0891 0x1e341e748c98446 0x13042e748d1865a 0x1ae22e7c9770946)) (q (w 0x1f14395482f905e 0xa5c2f347c590fe 0x3c22f3c8910816 0x1ecc47e41ad835a) (w 0x172c1a3487f8b3a 0x239e1b384b291cb 0x2032475c2db0775 0x23aa476c4a7041e)))))) (q (q (q (q (q (w 0x177c45b48eb8f6e 0x127c40549018df6 0x21560ad8854893f 0x240e12781450fd9) (w 0xeea482c4d90909 0xfc1a341018202 0x1e52488c5cd1213 0x26a2489c3bb10b6)) (q (w 0xc6c25949159336 0x12ce21d88568637 0x16823d6c7ad1065 0x16ec3db857b102a) (w 0x128c23448578b6e 0xdcc19149238982 0xdce1f883fa8647 0x181a493c4a70f2d))) (q (q (w 0x6d202cc05d00b2 0x16f44de492982e2 0xd0c267863a925b 0x17e231dc32d0ae2) (w 0x15f4420426784ce 0x5142f681350372 0x1e641dd8707116a 0x240c34682ab0546)) (q (w 0x5427c84ff0ff2 0x113c3368315094e 0x244a420c49f0e26 0x13e400a4903826a) (w 0x94c27f8014925f 0x8c48f493382be 0x94c011c46b08d2 0x17da48fc4fb09fe)))) (q (q (q (w 0xbf249fc33502fe 0x25363bd81d783ae 0x1bf4399878d0b39 0x21fc0a289288f1b) (w 0x58419145eb8bd6 0x225c27d892308ce 0x115429883df1332 0x17341a44323894a)) (q (w 0x4d420f868a90ff 0xc9c45387329253 0x1e2c13189a902e2 0x3042f685e30b7a) (w 0x1864322888a92a3 0x13441e785f5102a 0x1c224a9c333085a 0x6a42ba470986e6))) (q (q (w 0x255e2a989268353 0x22f405d883f0d4d 0x1c1c07a868d0816 0x127c49d871312ae) (w 0x57c48f851692af 0x2104388895b894a 0x36c4ab893b0e32 0x2502420c3b30e12)) (q (w 0x12e44b649418a6e 0xf6c18a844f0c76 0x20cc2f485cd0bc6 0x23c448485ea92af) (w 0x17d42e6832d0eda 0x8c49949098b3a 0x13ec484802382be 0x1dd400a80c1094e))))) (q (q (q (q (w 0x127c1d985530d02 0x14dc22c493386e6 0x1dbc39b8833089e 0x17c43db860b0046) (w 0x1a0c3c080c10b3a 0xecc28b84fb0f62 0x11664a085f08047 0xdcc49984a70045)) (q (w 0x1ebe3d7859c9267 0x17d24a0c3150cf6 0xcb42ce85eb1222 0xc544a089030d32) (w 0x100449b88ca9207 0x30433d844f12ae 0x129c24f83151206 0x240e00a84f90ff2))) (q (q (w 0x19e43b3803d0d2d 0x127c3fc8903007b 0x248a481c01509f2 0x5427d890302be) (w 0x240e420893306e6 0x22b4217883f0d65 0x30407a86990816 0x20fe33d87750e4e)) (q (w 0x19bc20580f50cc5 0x116448449118d02 0x255c48880c11352 0xc5441f832d089e) (w 0x304469869688b3 0x1c9433c876701ea 0xecc4ad84590eda 0xdcc01184a7093e)))) (q (q (q (w 0x8e4818841094e 0x240c011827d046d 0x3d602780f88047 0x1bf43c6803f0bd5) (w 0x13b207cc8350df6 0x7e447681b110f6 0x3c17d81bf03fe 0x1edc2e688910d16)) (q (w 0x1ccc2ce85f10bea 0x1bbc060849f0dfa 0x129c41e866b1276 0x1c142a986f10446) (w 0x3e222cc0230e06 0xdcc33583230182 0x1bbc25383b3093e 0xbcc12f40f99276))) (q (q (w 0x17e42fa85bd0c32 0x3e422c42f38b3a 0x106c31b40238046 0x132c34e40f98822) (w 0x1cf4191c54105ee 0x132e18a87ae88b3 0x265a2f5c1530fd1 0xb6a199c42d0666)) (q (w 0x1fbc2d0473d885a 0x16a42d8878b0af6 0xf3a3c6c7870b43 0x3043c6483f91d2) (w 0x210627d846a8f1b 0x23423f2c7e51095 0x16f443348d1807e 0x101c20185da91a7)))))))) (q (q (q (q (q (q (q (w 0x17b42a588d28bb7 0x1a0a2a5c3b9115a 0x154c33748e98aa6 0x219c21883d091db) (w 0x16f43c5828b052a 0x20842f685e307b2 0x10c6060822d1162 0x1afc0da830f11a1)) (q (w 0x51416781711082 0x984393828b052a 0x127c3c387c910ce 0x10c42d08857002a) (w 0x304011822d094e 0x10c4203854a8863 0x142a987070182 0x24ec1b988ed0046))) (q (q (w 0x152e148878c8863 0x10c4341872f0e36 0x10c61b980231276 0x1c6a35fc13101c1) (w 0x20b42f648d18aa6 0x18ec25c88ca905b 0x215c43348ed889e 0x1c6406082c51207)) (q (w 0xdcc34087811276 0x10c6218872d0046 0x244c2f682eb11a5 0x234e18a878d0776) (w 0x1e4e09882c30f25 0x145a31dc4a70c75 0x7fc2664909894a 0x3bc01f88f89223)))) (q (q (q (w 0x102c331493387e2 0x194e25c8652926f 0x1ec428b41098212 0x179c22b81089283) (w 0x17b42b5840b052e 0xeec2f488db0b9a 0x1f1434c4109862a 0x6fc4884457893e)) (q (w 0x1a623e2c00f05f6 0x88c2908109093e 0x127c3bb4109894e 0x1f1447681091223) (w 0xf6c22a84a70446 0xeec2f485cd0bc6 0x4260118431062a 0x21fa3e2c3730cf1))) (q (q (w 0x13b42fa803f072a 0x7fc3d188ed836e 0x3c17d866503f2 0x92a4abc2231192) (w 0x12e42b58469028a 0x224414b85e70bda 0x8b419689570cc6 0x24ec1b9866d0cf6)) (q (w 0x129c28b84fb093e 0x148441e868292af 0x8c25387c512ae 0x19e23e2c1090862) (w 0x129428e4957907a 0x1e34477825e92bb 0x257e11680c110ae 0x22324b1c93b0e22))))) (q (q (q (q (w 0x1a9c0fc81ff11da 0x88c464800f05f6 0x253435348ed865a 0x22f425c80bb08d2) (w 0x23b4346840b0bce 0x179e11185210e26 0x215c14382d510cd 0x179c16ac0c10f1a)) (q (w 0x145c27d80230446 0x258c252893b093e 0x8c3e281090862 0x12944af87968bcf) (w 0x10c401185e70ede 0x1a02084c7c50212 0x20ba2f3c10906e6 0x1f1624f8775111a))) (q (q (w 0x1c6443388ef0f0d 0x16f42b5878b0f8a 0x9223e2c5ed0bc6 0x8b406081450b42) (w 0x24ec28b87191082 0xeec18788f1094a 0x179c08484310f8a 0x42608487810046)) (q (w 0x17342c68011068d 0x17a414682890b7a 0x1fa41dd83d90bda 0xa340ab4289845a) (w 0xee20abc2470492 0x1edc42583bb0636 0x15cc1e9428d8fc6 0x205442583bb0772)))) (q (q (q (w 0x16dc2dd87e30f6e 0x17aa18dc22d04be 0x1bd41e84431863a 0x17c401480e28ae7) (w 0x2192014c0bf0aee 0x16b20bfc17f066a 0xc541ec458d845a 0x179e26481c88b5b)) (q (w 0xb1418d45eb8a8a 0x10042e7431b8852 0x248a37ac7ef0772 0x21123e2c9770a02) (w 0x13c2b647e9885e 0x15b609a83151102 0x141c11f89050391 0x141e28982e104e6))) (q (q (w 0x14b41ce83a30d79 0x25dc3e282bb0b9e 0x17e42b587868577 0x1ed41e8857305d6) (w 0x1e5235ec0c1045a 0x8b409a884b0b56 0x1ed6060831a8f2b 0x19b207ec0fd0241)) (q (w 0xa943dd412186e6 0x20be28587128f8b 0x1c4a422c3f10895 0x152476c4a7121e) (w 0xd3c1a383430732 0x15542b085cb0ade 0xb6c1448431051a 0xf3402ac22d07f2)))))) (q (q (q (q (q (w 0x10a418d80cb018a 0x14c40118199085a 0x206a144c3f90212 0x19142df855108ee) (w 0x17c440a85270b7a 0x254c1e780550bf2 0xa24090428d865a 0x190440b42899276)) (q (w 0x38c070804f026a 0x20dc20081c68733 0x1edc1dd83b9061e 0x1bc40941c78fc6) (w 0x1fc1c3841109ae 0x193c112886909da 0xd1c1ca803f009e 0x2dc1e682db0686))) (q (q (w 0x15dc2e580290732 0x243c00286a7038e 0x109c08484a711da 0xa24214842d085e) (w 0x4d447343998046 0x1edc07089af0776 0x22f42fc85f10afa 0x113c0ab456f8b3a)) (q (w 0x163c2c8818109ea 0x17341a380490abe 0x178c2f4856b07b6 0x55e16d83bb0bda) (w 0x55a0c0c93b0009 0xcb42b780b7017e 0x14c401181990732 0x10a421681090302)))) (q (q (q (w 0x8c14487b50512 0x55e08481810a62 0xa1c14787fb0f75 0x15416d832707b2) (w 0xc1202ac22d0a62 0xdbc18b83150ac2 0x12cc3f9428987b2 0xa3c331841f0846)) (q (w 0xfcc2938289050e 0x4c2aa85fa8513 0x9241dd83b9081a 0x17c42b587b71096) (w 0xd3419483cf0bf2 0x19ec286828900aa 0x129c08485310332 0x8b42b980c50196))) (q (q (w 0x8c16288f50cca 0x15cc06580c5051a 0x24ec090822d058a 0x60429880230332) (w 0x4e0ab83730212 0xa1c346841f0f75 0x17b42b583d91096 0x107c3e240558776)) (q (w 0x102407f81108243 0x161c02a822f0d96 0xc9c23683bb0bda 0x160414783cf0652) (w 0x4d407380490002 0xf4405b80290aee 0x635e81c70be2 0x101419e80630b05))))) (q (q (q (q (w 0x8941d380810002 0x39c01f804f0c9e 0x484346828f026a 0x17c41e783270312) (w 0x243c28681c70aee 0x1af40c084a711da 0x17c449d81c68003 0x1fa4000832d079e)) (q (w 0x8c0ab80130d7a 0x164401540018212 0x2dc05f855f0c2e 0x113c26581531102) (w 0x4e1968799062a 0x249a015c0bb0d7d 0xdcc34140558002 0x185c25c863a80c7))) (q (q (w 0xc5444088cb0b96 0x403140ff889e 0x11ac187891280c7 0x150c0a282eb0a02) (w 0xa1c25287c910ce 0x1e343b785a110ae 0x1e5434f841f11a6 0x402a80630182)) (q (w 0xbda000c1090046 0x20c47540558d3a 0x254c2fc85f1080a 0xb443d188bd127e) (w 0x13e422c86650192 0x198c07f86791212 0x19ec19683f90046 0x19bc4008683093e)))) (q (q (q (w 0x22c2031c3730e12 0x5140da82f7094a 0x1f240b8803f050e 0x1edc13080e30f0e) (w 0xaf42de857d0ad6 0xf442b985f90be2 0x1c6a041c0c1045a 0x17042fc41098fa6)) (q (w 0x44645683d10802 0x2422090c95f0045 0x1c9420082870ffe 0x48407f85670f1a) (w 0x1dda07fc02300c6 0xa1c45c86b3085e 0x20c07f87270f1a 0x20e24f802300c6))) (q (q (w 0x1c4207fc93b0d4d 0xee4200893b1332 0xcb41e785f10f6e 0xcb41e785f10326) (w 0x10bc46280fe8243 0x1ee207fc0830242 0x1c1c38e890f0026 0x8c041819901fe)) (q (w 0xc5407a40ff80c6 0x1acc368865b0176 0x213422b890f0e86 0x127c29887270e26) (w 0x3d407f892681eb 0x72a031c0630106 0x52c2f7408387b6 0x3fe065817e81eb))))))) (q (q (q (q (q (q (w 0x132c18a80b31265 0x8440304121865a 0xabc14f82b10ef6 0x20f4090897282af) (w 0x153c1e741218cd2 0x5fe3c7878b07b6 0xbf417b81f303a9 0xee414384010303)) (q (w 0x16a42f18189848e 0x18c196812102fe 0x23843344121845a 0x1dcc03041b58dca) (w 0x237446381570fd6 0x3ac27c850d01de 0x186059889f07e2 0x3ae0a683150fcd))) (q (q (w 0x1fbc1e8890d0771 0x55e2d485b10f16 0xa1c2f6892d05ed 0x1840ab82470312) (w 0x96412183b307e2 0x264c33d4061845a 0x8b407580610cf2 0x1860908063036a)) (q (w 0x4860bb832f10c9 0x24820abc8e10e4d 0x47c2238095086a 0x91c1dc82870802) (w 0x220c2d485e30d52 0x5e41f8832d02fe 0x18433786d902ae 0x19ea030c063045a)))) (q (q (q (w 0x47e28885170936 0x19e20abc14d0f31 0x144408f8157112e 0x1c4a08fc6690cda) (w 0x5de28b880b0a22 0x62624d84a10ecd 0x47c0bb849b105d 0x20f20dac06300c2)) (q (w 0x142c36b8157119e 0x184031811f036a 0x47e285870680c3 0x184c304859b0105) (w 0x8b4227814d08b6 0x55c44b876e8107 0x145c376849b0eee 0x7d441f41b580c6))) (q (q (w 0x1a742d482fb0f16 0xa1c157877f048e 0x2cc06486bb0646 0x8b40bc876f10ca) (w 0x1bb438d832d02ae 0x6d427c85110f62 0x184397806100c6 0x13e440e893c80c3)) (q (w 0x1bec41a85e482af 0x11541ef81ae836b 0x227434e41af8942 0x7020eac4b705ee) (w 0xaac0ab81f5912e 0x179437e41578cd6 0x24f437d88350daa 0x13e42a18401103a))))) (q (q (q (q (w 0x2402117c89f0a1a 0x1bf43778179035e 0x8bc15782ab0daa 0x227c27d850d0a22) (w 0x184031853102ae 0x6be11b86f082af 0xbe2030c06102ae 0x21413741578422)) (q (w 0x13d43f64085832a 0x304481421181d6 0x3ae11680ea845f 0x1f242be819b01c5) (w 0xf442d086cf0bf2 0xf4211bc0c1045a 0x7b42ba428984ce 0x51c0cd85a501c6))) (q (q (w 0xb3416782610f92 0x8b411788570b42 0xc5410841ed8182 0x7b411b4211829a) (w 0xf3c0e385f083db 0x99c2ce41c7865a 0x71e0f681c684cf 0x71c216842905b5)) (q (w 0x99c05f80b711f2 0x1c4c0e3c32d00a6 0x14451821103da 0x14bc15e8156851b) (w 0x13c2a188670c96 0x99c200828710ae 0x1b5c06085670f1a 0x55e451828d0dca)))) (q (q (q (w 0x2ec146c42f0511 0xbae18082da853f 0x20c20abc0b102ad 0xbe637e86ef02f2) (w 0x1bba182c05304cd 0x7d4197c6fd0a3e 0x1b5219ec157114a 0x7d60ab833d03ea)) (q (w 0x99c16e80b30d99 0x225219ec6fd0d4a 0x59423185d108e2 0x24c449a81c11006) (w 0xa7c19e82ab0472 0x36c1d98053114a 0x59416b433d8a2e 0x24d40e08803131e))) (q (q (w 0x1b5415582391262 0x18c0ab81f5067a 0x3ac0f6415780c2 0x9343ec83b881d7) (w 0x184c308856b0fde 0x113c29184b908b6 0x3ac3898711029a 0x10bc094856481d7)) (q (w 0x140e341658176 0x3ac22a81ed0e26 0x55c288850d09f2 0x30426540eb80c2) (w 0x1e341438322838f 0x10bc35181c70dc6 0x1b5c37280c10222 0x13e4030806301d6)))))) (q (q (q (q (q (w 0x3ae0ab85110a1a 0x1bea088c2ab1279 0x1444286811105f2 0x10bc168857283eb) (w 0x7d432e832e85f3 0x18c288850d09f2 0x7d6075815700c2 0x1a2419181650d45)) (q (w 0x1b5415587f90222 0x55c27c80eb03ea 0x19ca075c06100c6 0x8443b741578526) (w 0x474193886283eb 0x5cc3bb8277114e 0x9840a3817102f2 0x8dc2d088570f92))) (q (q (w 0x8b411781f50f1a 0x47603080eb0182 0xabc3bf81f10ef5 0x245c42386bb04d2) (w 0x1ddc13380b30176 0x1c6c28b849900a6 0x3ac030811d03ea 0x225c0e08704823b)) (q (w 0x47608e80eb00c6 0x304116885704c1 0x8be28f871a83eb 0x47428882378f62) (w 0x3ac37680eb00c2 0x50c31c40eb80c6 0x84436c411d849a 0xa220a1c0eb00c6)))) (q (q (q (w 0x8c4124426980a6 0xf4c187846d10de 0x1e2c24c84530776 0x15dc2ba87270f6e) (w 0x9a421480e304ce 0x14c392871d0b42 0xcb44c8872684ef 0xee42f1878b079e)) (q (w 0x1c9412186670802 0xa4e07580630286 0x10a41e682db11f1 0x2fc05b8293085a) (w 0x1b640a1805304ee 0x3ac03180610e3a 0x3ac0d780eb0e5e 0x5e40fa81ae8287))) (q (q (w 0x143428887270e0e 0x18407586d90286 0xc54465406180c6 0x1dc2075c76900c7) (w 0x242424c86e7060a 0x12a428b80630ed2 0x50e44f867d095a 0x2ec38a87e10d69)) (q (w 0x227c33e80b30182 0x50e03087290286 0x12bc086861708f1 0x7020d7c4ad0956) (w 0xaac1f8827d1126 0x10bc16885c283eb 0x19f406080550d6a 0xec2a081db03ea))))) (q (q (q (w 0x1c540d786ff0556 0x1434288877d0ee2 0x12ac394814309f2 0x26cc01dc061095e) (w 0x38c19f89a880ab 0x17b42f1857d0f16 0x38a030c3150776 0xabc0b741438b56)) (q (w 0x123c41e867a835f 0x154286803b091a 0x9dc27b895684ef 0x13ec01d848d0766) (w 0x304030427780aa 0x1444286803b0e26 0xec247827700aa 0xecc27b876680c3))) (q (w 0x124c28684fb091a 0x257c27b87108527 0x123428884fb0766 0xec02a827700c2) (w 0x4ef 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6235476935654773530689),(2,1491011),(3,119860593524869),(5,119860593524871),(6,119860593524883),(7,106114684666013),(9,17282053283483267678270351861101166617),(10,2015401),(14,8117414159882394960005),(15,1914087020935282696),(17,761165517469425716),(20,228704257253383),(21,1261055728781877273),(22,13134568226422474448964),(24,118757524668551),(26,6247244621162532862840330510188548),(27,67102725657544451289243783),(29,1139467886168547392),(30,569521332599061713438716207159),(32,1261055727171215367),(42,1139545951494119488),(44,9297920205609078169724),(48,1139466236901105728),(49,486445941139456085),(50,386578382959305069783817540949021254983697),(56,936844940431990924),(58,549711271537546043973914738823),(61,860283745827127432),(65,32644834516288609951588393),(66,4990042270231306271195706896310406),(67,12953452607),(68,13245217146973293191193),(69,11363649245956354228265),(70,972894631594926228),(71,9076798002144061571207),(74,14765719759),(83,1044928033423761544),(88,16980123831),(90,1396149973036507155),(94,2150098843603716468584700197396484),(99,1540282755445940231),(105,38387195256937462955900969),(108,963870386419851397),(110,99135754446456283438718999),(116,257522661221262928768196198431),(117,8412201745202163761237),(121,16510525593),(122,421971238626495623837783361260723659489286),(123,2150128559605231334346751075393563),(124,1139532215585505332),(126,389329884951174371177438964367626783047694),(127,463918594066366471),(128,382843353399738376),(130,1761449),(131,1387177408264028189),(132,14496546870),(133,1135026966690889852),(134,1878068121399910453),(136,9335165015762272690344),(139,1062977069301235887),(142,7221300466436869591622176962060324),(143,105563384447030),(144,3209981194295509696519),(145,1900759),(146,1112506219103461523),(158,414377898989232178),(159,14430150825),(160,1062977070844739758),(161,169876224393224),(164,17614319630945720442027993338986151940),(170,10773132750418941878276),(171,6247244621162532862840330309050374),(174,11437445230550093045801),(177,99517413433477),(178,572004983512473625),(179,93695551328666361425813529),(187,15570092086),(191,8376949634513990102791236048298025),(192,139102986444988),(193,252559716987521837668862312452),(196,15637200996),(200,609136625549358428175966994566),(201,27985223765),(207,1071984270166507591),(211,116561924366501),(212,154488296628246),(213,255034388472318876668064350216),(214,8597155608787969843348),(215,76472970675221550867980420),(216,54408155911284314405404804),(218,4624835079482595347197479866499113),(222,1806001728584532012),(224,1139536063003795624),(225,139102651064516),(226,487301631484059930168359232224634370834436),(227,3800484190580992565273),(228,12483674284),(229,7261835529744121302002566739337252),(231,2150190453584401461496005454520324),(234,1139516821214765215),(235,106114684657829),(241,89464348029149190027550728),(242,11437229051170506792998),(246,2576128493178446251130342810656793),(250,139101174407321),(251,1062977069368352943),(259,32039854998555396720312336),(261,32038895664264827462058000),(264,468429892288421929),(266,7895918079571503816727),(269,11437553313092724842521),(270,12953534641),(276,107598235332395620796637225),(279,6715182353014013108249),(283,9113511296819771285529),(286,14764728401),(288,14765719757),(302,886458763716739087169086742566),(306,26296719400041920709574678),(307,463918592052871176),(308,423386196480303126),(312,1107989974220185750),(315,9334921743859576209461),(316,129359563983575473029791770),(318,139101174407337),(320,1860038328989442073),(321,1044941228167471268),(322,139103590383803),(324,423386195406536712),(326,4685864824933915475976),(329,9335164948136065671209),(332,2535603289261842429467073706270749),(334,106115557081245),(335,572004983512440840),(338,139100905914525),(342,9076798003793396162710),(345,1031424932129906845),(349,76473007690308537493561500),(351,14905541226988472623148),(352,11437445232199360462895),(355,106115154444447),(356,100059920719903),(357,17614197995915266153719024705901805612),(362,58337164442179703958577177),(363,106115691372716),(364,31435797993673398306619428),(367,972895730300870806),(368,105015642783903),(370,67102467358087024028598414),(373,32039855016569794759639046),(377,33249297426088228427325462),(380,4685864838129732804630),(383,80273342496835),(386,463918593126637590),(387,108311694327940),(388,117661570228358),(389,116008275722372),(390,124804368744580),(397,172884047579942058527238417159440466092054),(401,9335178527110910673055),(402,125358017388676),(405,139101979844796),(408,1540287703248216083),(409,314470019275912684101796749334),(411,107598235323386772274356229),(412,126457663250566),(413,126458401448070),(421,12101532530699741241369),(423,15053020595190753755202),(425,112709740839044),(426,187470759501874),(427,1072180899449401205105204060198),(428,113809252466820),(430,31133566511758590756814889),(431,120406322233476),(432,17613609726801645310645872814238875652),(433,815235655193903188),(436,3837337145231918268424),(441,1384601),(443,68916889244808477129744541),(444,14765654169),(449,3837377681477190942728),(451,139103791849648),(452,14899937425),(461,15089828501747556081668),(463,972894630654976148),(464,932341890560434316),(472,13134550210374361849892),(475,1544803397369626653),(481,1876151),(483,14497210527),(492,382843355748802610),(493,3383655),(494,139104999022685),(495,1067452076055625780),(496,28412966809700321191993352),(508,548888),(509,1769641),(510,3394583745769534365721),(526,995408780232728640),(528,1139529467276443844),(533,1540281106178498585),(536,454910295300022277),(539,1049455823313764505),(552,4612140928722553610269),(562,128106796458149),(566,262470492369558261266127536146),(572,13208364209916567371863),(573,130857722839185),(576,119989097627488584571437060),(577,116561924366473),(579,1071984270166769830),(581,13208364209366676987945),(590,9335115477817450897565),(591,1892521),(600,1004414879170551860),(601,14765645983),(602,14765719697),(607,1477295583722520584),(613,463926292795531286),(614,9298230997419579277484),(617,314470321470415540720478142508),(618,1648378493358686254),(622,131407076245678),(625,196269738541143),(628,71335183682455599869984942),(635,1139538264443338964),(643,70126220757663846895968406),(645,1499289),(653,16510673112),(655,463918594066292761),(658,74659582049377999683526804),(661,130849199235121),(665,196269604307029),(666,16980312269),(677,37782141979267693317365785),(678,108202919607636518030991401),(683,11437553313091718209561),(684,1787965337157812228),(685,9335115478367810846884),(686,1878028534149201939),(687,1823994134176776196),(688,1842008532686258180),(689,229254349103172),(691,3800443658184346230809),(692,3514653),(693,3547445),(694,3726625144593730183185),(696,13208364209916567396439),(701,3514649),(702,3547417),(706,9297848145814540156980),(708,3514655),(710,11437553318590417379350),(715,2109531549725444853037173026586632),(716,3481897),(717,3547433),(718,188023401275414),(719,153934379556886),(721,1819512527466643500),(723,11363649248705133223965),(725,2531609),(726,454910295635566642),(729,1387164214929825837),(730,2548009),(734,3547447),(735,229256362475570),(738,3547457),(739,1261055728110739464),(740,14295687321),(742,3481929),(743,1139536614571671721),(744,9076667379610442629270),(745,237502699683890),(746,1387144422915153961),(747,119688268305299409180672066),(748,12953452605),(749,2535563671855448907461402672087084),(750,981897982156013608),(751,1535784104560877606),(752,1026900988382969956),(755,139104127238318),(757,1139531664621781166),(761,15571149016),(763,257522661221262928768196198422),(766,1139536064882180124),(768,31133566489222998084861974),(769,954843394345042004),(770,864771401797632064),(771,1134987379439861884),(773,3416421),(774,14497276111),(775,106115490046097),(778,954848893111279751),(780,3481959),(783,1026940575633997924),(784,1540282755445891091),(786,80273342496894),(787,31435871794173688448458793),(788,227057339220018),(789,963850593599782998),(790,819735405523927094),(791,1035908187637710950),(792,11437553330685045162015),(793,1071984268623077543),(794,684627416702812184),(795,981897982156111924),(799,3383679),(801,139100905971886),(804,31133566403654604560826376),(808,16510656728),(809,127555160875089),(814,1139548160047718581),(824,107598235332395619655786537),(825,6247244621162532862840330510475270),(831,1396163717401862163),(835,163281033904164),(840,96716463925156081215733777),(848,1261023840260202504),(853,125909249401001),(859,9076622342513382047892),(862,3468379734762796261401),(864,169328817692725),(865,10330568530181138620424),(866,68916741526723105849024660),(867,3456759802610970293228846808983953707041439748),(868,1900757),(873,118761551691933),(878,11437373174605322534943),(884,106114684543133),(889,981901280825409620),(890,15828445951855756124245),(896,103915996954781),(901,11437553330685045284895),(907,106115557138606),(911,127553549811736),(917,106115154444445),(921,1035926876180766772),(923,125352781979717),(925,3210012724991399206943),(926,21103644603739338064692769609220243462),(927,11400574283493642354724),(928,8412679160296561352741),(930,1319590975911280644),(931,103366241173637),(933,3394583752916427022358),(938,12953551007),(944,12953510069),(949,105015844151461),(953,106115489849489),(957,106114684649631),(961,188023401332823),(962,28412966809682178847457288),(963,169328817659957),(964,869294245831483545),(965,3383639),(967,3383607),(968,2547993),(969,2398324456700885803030),(971,15570288694),(973,3468379716618840883217),(974,1004414879169675294),(975,15571001497),(976,11437373172956055117855),(978,139104798736604),(979,106115624247441),(980,13208364209916567396422),(981,9297978755151536250903),(982,3800484193329906098198),(983,463918596079779862),(984,16576921702),(985,2941271),(987,3416405),(989,76473634933671682308096188),(990,16510681301),(991,106115020087441),(992,689132662241525788),(993,12953510045),(995,188022327271431),(997,16576921686),(998,139103590645948),(999,689132665060360244),(1000,71335183677961894706446504),(1001,1769655),(1002,1139548159443738805),(1003,106115624247453),(1005,3394583752916427022344),(1006,1387164214124494889),(1007,1761493),(1009,3416373),(1010,1535763210618421277),(1011,382843355279015972),(1012,572004985794191385),(1014,3837377684775725727780),(1015,3514709),(1016,139102986403949),(1018,2941285),(1019,1139541563179573456),(1020,139104999612573),(1022,12953567401),(1025,103366375415941),(1026,11437553318590417354790),(1027,1387141674270367780),(1028,100617461989524),(1030,1044931881915957381),(1031,1396149973036736550),(1032,139104060407987),(1034,3514711),(1036,14905446628856040955950),(1037,11437553318590417379366),(1038,139105000005820),(1039,1035947774888738918),(1040,1026926273861558336),(1041,130857454665901),(1042,15571017941),(1043,1400671166997774358),(1044,4685720721840870236185),(1045,32644834507279762436161544),(1046,187468880224264),(1047,126454105686070),(1049,186923755470933),(1050,1026919676791791668),(1051,1026920776303419446),(1052,103366375415972),(1053,12101532525202183102489),(1054,1900697),(1056,1112516666678870180),(1057,1139538264443338916),(1058,14899871897),(1060,1108005919353659590),(1061,1387144422915194909),(1063,1481701871268839432),(1064,22079512644),(1065,92368640614409),(1066,9335097462319832473769),(1068,1400637077976170504),(1069,2793753),(1070,2810165),(1071,31433842382078812738494472),(1072,154487222747158),(1073,391851654179455001),(1074,3210048751039303434262),(1075,11437373172956055117849),(1076,14899970193),(1077,18858344533),(1078,1540300897387798553),(1080,6715326459403781218327),(1081,154484940881956),(1082,10920927384338228887560),(1083,999903581552361495),(1084,2941225),(1085,1477295585937391686),(1086,170978085085234),(1087,1914087021606387720),(1088,27985092676),(1089,38386604821515515600355359),(1090,19647073881740212246355976),(1091,1892567),(1092,10920940892388331929625),(1093,7748766872050519959116362566647870),(1094,12618144960200696913945),(1095,13134568226422474448932),(1096,186925366026269),(1099,2015461),(1100,215),(1101,13134550211474074664996),(1103,2015385),(1104,2015445),(1105,2015463),(1106,231),(1107,127008962560166),(1108,12953567405),(1109,22817841237),(1110,423388948346871830),(1111,12953493677),(1112,1531349230517133376),(1113,31435871780660139646042134),(1114,12483698857),(1115,1531349229711826996),(1116,106115489931423),(1117,1892568),(1118,463921344993206294),(1119,972877037260972165),(1120,15643410979491829702687),(1121,9335079442970970595496),(1122,139101174309023),(1123,8486322015906839584791),(1124,106114214781085),(1126,139104999022653),(1127,128105319268406),(1128,100063947268150),(1129,30528587061579918269128729),(1130,14899937487),(1131,118761685909663),(1132,1107986125592780823),(1133,3481957),(1134,118757524684933),(1135,15504023768),(1136,1892505),(1137,106115624198311),(1138,1873554624288948232),(1140,83571272851480),(1143,12952526909),(1144,1135032458745126981),(1145,31435871731106798842986518),(1147,1107986125795221654),(1148,468421095188889608),(1149,106115154436246),(1150,1612345298226176038),(1151,9335124479518342357168),(1152,68915413009818994476482598),(1154,9076843046387410395302),(1155,14765719647),(1156,16510656681),(1157,1112507869511753861),(1159,1900727),(1160,11342430310),(1162,257522661627167863981518143513),(1163,869299739899117598),(1164,27985150037),(1165,10330424396851120906248),(1166,3800484194429417340950),(1167,9113736533434378395812),(1170,119860593524862),(1172,76472712362189545466503193),(1173,1603340298196131876),(1175,2056361),(1179,5756068766866458976280),(1180,12101532530699875459097),(1181,1499305),(1182,9335165015761937146024),(1183,31435871731106798842855431),(1184,15570288742),(1185,1603340298196131908),(1186,11437229051169768464409),(1187,9076843046387410460847),(1188,981902380337037398),(1189,31133566412661804285370376),(1190,106114684592287),(1191,89464348038150891455676424),(1192,844344324437021998793026338841),(1193,4685941425714160590910),(1194,8412688192243149996164),(1196,8412562074958963245224),(1197,125908309942441),(1198,15369699497),(1200,2941239),(1202,12953550993),(1204,13134644787616005505101),(1208,1761433),(1211,139105000005852),(1212,309517654655852345189688967228),(1213,1108003719927292057),(1214,972864940955279495),(1215,1876184),(1216,1540282755446136863),(1217,468429893161099300),(1218,8412530547011919970436),(1219,1139541009127735336),(1221,1860043277731553318),(1225,1892581),(1227,272378244514564324466885181462),(1228,16980418780),(1230,56631627522084),(1231,227054990180374),(1233,1049433282452955268),(1234,1745079),(1235,139104060350652),(1236,1540278906014588953),(1238,990910679573217413)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756114,get4 s2756114 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756114 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e4371865d0da9 0x13dc13e86fa855f 0xec24683b3055e 0x184149827709f6) (w 0x13da030c0550076 0xecc2478725091a 0x143439384fb0076 0x139201dc05500c2)) (q (w 0x32417c405589ae 0x122213bc22d00c3 0x18640e540398072 0x8b40a685b90b32) (w 0x44c03380648527 0x44e08686fe80cf 0x842157c5ab0499 0xc540804211892a))) (q (q (w 0x9a216dc0c100a6 0x89427742698182 0xcbe26384ee85f3 0x140429789470bd5) (w 0x35c184433d8a86 0x63425984870a0e 0x7c4273434d854a 0x9cc0fd863283e3)) (q (w 0x5721b7c1c905c2 0x124444742938526 0x102626d84e48733 0x20720f8c1fb03e1) (w 0x130427c84fb0fa2 0x108e44b81fb8942 0x1a5a22bc2110edd 0x19ea22cc6990c4e)))) (q (q (q (w 0x251c0e4445b905e 0x20b2231c5010a5e 0x17f4238c3b9026a 0x99a243c03b0802) (w 0x118c3b3836f0166 0xcea1b7c52f0a0a 0x1114101849b0316 0x1dc1c9836f09c2)) (q (w 0xb841ce843b09b6 0x1324263861f0392 0x150c2a2852d0a5e 0x1fa402986b1090e) (w 0x115c108850b0cf2 0xa9203bc5110076 0x4d4339869703c2 0x15ac01480e70baa))) (q (q (w 0xa1c2f687b70afa 0xd320c5c7390ed2 0x80e15282b909b2 0xf4c1e780bf0e79) (w 0x1e2c123823108da 0x39c2bb85750fc6 0x7da15cc135080a 0x187c26383870746)) (q (w 0xe6c2ff840d07e6 0xf2c101876704ce 0x12cc15287390a62 0x204413641f78d2e) (w 0x10341f9861f098e 0x99c059839b0bfe 0xb8c25981f70312 0xc5c15c8697054a))))) (q (q (q (q (w 0x62c1dc83bb06ce 0x1fa402986b1090e 0x1ce4285876f0cf2 0x1dc14382110ed2) (w 0x1de01d85310a22 0x62e200841f08b1 0x212c1e785fd120d 0x5fc2dd85a9102a)) (q (w 0x6240bfc32d02ba 0x1dbc162822d091a 0x124c0bf41f78076 0xfc40fb85f30ece) (w 0x1dbc0f682c50cf2 0x8443b48711045a 0x1a2a03bc03b00ee 0x24a4073417f826a))) (q (q (w 0x17b4193857d0f76 0x20d401d88b711f2 0x142c33585110936 0x10043f8882a83db) (w 0x1bf439981b5089e 0x1bec24a883503da 0x6d6285866b00a6 0x14f4221805501f1)) (q (w 0x80c0bf80e680ab 0xa7c2f686a50afa 0x15401d83cb116e 0x142c335849b0be6) (w 0x3e439988f881f3 0x19ac0298705036a 0x1bec24a88350a16 0x1bf40bc890081f3)))) (q (q (q (w 0x1dc07c86ef114a 0x11a419581a680ef 0x130440e850108ce 0x108c03b40f98942) (w 0xb84039887680ef 0x4d4411864b01c2 0x177434484d70ada 0x104420f84430882)) (q (w 0x79c2a8417f8836 0x21a415f842705e2 0x54c325855f006a 0x15b409a84f30462) (w 0xa1c34483d9049a 0xf2c0bf833d0406 0x18fc2e286db0dce 0x1a8c2b585b30bc6))) (q (q (w 0x15f401586ed0052 0xeec3db803b0bda 0x123c0094029862a 0x126c01485f28027) (w 0x142c33480130dca 0x4e36d82590a22 0xf3c1ca84271089 0x64c2e585f10686)) (q (w 0x2294372848f065a 0x4c36b88d30cd2 0x4e36a803b062a 0x1dc00984230dc5) (w 0x12e439f82448027 0x4e442f4029850e 0x157c40c402b809a 0x5fe140857480ef)))))) (q (q (q (q (q (w 0x68a0dac1470489 0x32c0904045808a 0x79e24886708243 0x11b20f6c4950451) (w 0x2403a41f78606 0x8a605c879280eb 0x13da065c0cb127d 0x124404142458942)) (q (w 0x72e0a681ca8107 0x147423089ad0649 0xfac27e83c106ea 0x228427c84170a7e) (w 0xa7e247857084db 0x1d215cc31506b9 0x14c42f407586b6 0x14c2e342bf826a))) (q (q (w 0xcae05988f685c7 0x23e42f1819b1315 0x1dbc39b88ab133a 0x91219dc493065a) (w 0xcec122c89709f6 0xcee1d987770dda 0x3a21a6c5df1155 0x229419d40e98586)) (q (w 0xadc20f88c28587 0x6fc00480848677 0x200c1288959015e 0x165a004c2390a22) (w 0x402042c1370412 0x62418a86430656 0x190a057c90f0a22 0x2bc13380b311ee)))) (q (q (q (w 0x2294122833b0012 0x2be06d83b30a22 0x914195c83711f1 0x2294389832d0926) (w 0x2be02983b3015e 0x7dc3b488a70ee1 0x26a40b883bb064e 0x1e2c45582630cfe)) (q (w 0x15d421487b70f1e 0xb8c28f82890aee 0x14c05782c50182 0x66c1a640af8076) (w 0xcb447c41f7933a 0x19e422d831503ee 0x12341d98245114a 0xd76057850b121e))) (q (q (w 0x91446781f70655 0x1c4c196848d0766 0x227c1f8850d0a3a 0x7de057835d0cda) (w 0xcdc3f681730291 0x13cc2788529100a 0x13d40cd88048293 0xd3c1b2806308be)) (q (w 0x23e41a1804b0ac2 0x17b42de8495062a 0x22ac2f488db0b9a 0xcae0bc834c8337) (w 0x196a19bc67b0cf2 0x1a64317813712fa 0xd763c183d1118e 0xa7c32d81370315))))) (q (q (q (q (w 0x109c2a38389088e 0x5ac129809106ba 0xcec01d82f1117e 0xe9c47f84b48317) (w 0x1e0c2a8865b099e 0x66c196865a86bb 0x109c214842d0712 0x62c102820906ba)) (q (w 0x19fc3e389430292 0x1e2c1ed863f11b6 0x178c2f485c50b7a 0x96418a88ab0bda) (w 0xad4143803b058a 0x25f404286588293 0x22fc01f80910bc2 0x1ac405980ef01da))) (q (q (w 0x5e419680e90bee 0x12340a481890d2e 0x13fc49e851d050e 0xcdc44f83f10676) (w 0x229401d82c507f2 0xecc12280af03ee 0xad4170826a810b 0xcec1a6800902e2)) (q (w 0x8e428883b30dc6 0x1a8c122850b0dca 0x229428586690fd2 0x21401d83b30dae) (w 0x22ac4c38544815f 0x1a243db82b7083e 0x218c4d481350be2 0x1b94196803b015e)))) (q (q (q (w 0x552074c085114a 0x16f40e6867f0e8a 0x23e42f6801100c6 0xc54455899d089e) (w 0x1b8a008c0cb065a 0x14742468011048a 0x1b94074866907e2 0x1b6c05782c5114a)) (q (w 0x4c12182c3010a 0x179a008c03b0766 0xa942a185450a5e 0x12bc25685d28027) (w 0x1af4433831b0b7a 0x96400282c5045a 0x12b407540638182 0x2042c0010952))) (q (q (w 0x26a419f80af9286 0x178c2f4878b11b6 0x30418a88ab0202 0x244424780008197) (w 0x3a6008803b0efa 0x3a41d982450edd 0x4e402780e681d3 0x406247817681d7)) (q (w 0xbe20a4c03b0002 0x9143884155874e 0x5261d98149121e 0x5260a4890f0e29) (w 0x21624684a50109 0x17cc02a849d0575 0x99c1a083ba80ab 0x15407c418b8182))))))) (q (q (q (q (q (q (w 0x1bf437d853107be 0x8c37d89510316 0x52403180cb058a 0x21417483b30a62) (w 0x21408040558076 0x24ec38840638076 0x40603183b3048a 0x404000893b0e29)) (q (w 0x107c00941018076 0x212c0c1866303c2 0x1f1c1168431018a 0x1e2c335858d1036) (w 0x178c41e85bd0ad6 0x664455848f0bda 0x1541fc803b010a 0xc3c37a41498202))) (q (q (w 0xa1c12383d90b62 0x19ac33c822d01f2 0x19f400081490766 0x3a402a8101107a) (w 0x15601d8011010a 0x18c24780cb0cf5 0x17a446d80af0076 0x18e01d83151156)) (q (w 0x1fe4031803d0e21 0x243c41e849f09f2 0x21402a895b0a2e 0x461d9803b0022) (w 0xee1ed85990395 0xf627c850504e5 0x1562f683570bc5 0x722031c13501c1)))) (q (q (q (w 0x13d4432408589b6 0x1462057c0c1122a 0x23ca065c3f10a4a 0x972074c1790926) (w 0x17e42fa85bd0c32 0x1b5424a86fa81f3 0x107c101833c8203 0x52628986ad0d26)) (q (w 0x144c09881350f7a 0x1f8c305811c8307 0x1a4c2ca841f029a 0x53402982bf034a) (w 0x62e01083c8823b 0x1ce21d8073024d 0x6cc40681db02dd 0x5be0f981c8824f))) (q (q (w 0x1a4a0cdc87f0af1 0xc920e5c417083e 0x3418341cd86d6 0x7ce190831f0016) (w 0x6020c6c18d0025 0x4cc32641818562 0x1e1426c819e8267 0x4c0c680bb085e)) (q (w 0x60c0e5814900a6 0x52600886930796 0x15620c1c0c110e1 0x5cc40740c7818e) (w 0xc94210418d859e 0x7de21b851c833f 0x1e1a101c3ab0781 0x1e82070c0e10b56))))) (q (q (q (q (w 0x97616880c9104e 0x1992152c0c901d1 0x39a158c0c90182 0x2334045419b8336) (w 0x22a15ac22d0106 0x16f42b5815d05da 0xa42a142b7845a 0x9cc01e822b1022)) (q (w 0x23f443c88748053 0x9ce15780e6807b 0x6bc2a042af851e 0x49e09381b3101a) (w 0xd220d7c3ef07f5 0x14b40f942bb909e 0x7da0f9c9770b9e 0x1ec445141f787de))) (q (q (w 0x5e447e42bf8eee 0x53c18c845c8587 0xf5446c88fc829f 0xbb6196878b07b6) (w 0x72217cc0c101c1 0x14bc42a88b5022e 0x45e25184c10a02 0x67a12ec42f04b9)) (q (w 0x3920cfc417135a 0x45c0f9431b90c2 0xcb4057411792ee 0x21f443341f382f2) (w 0xa042ba86c2863f 0xadc30e82c28643 0xa7c2a383d4856f 0x20542dc8619065a)))) (q (q (q (w 0x21cc17143378b76 0x4d40a682ae867b 0xcfe30c88c0855f 0x13e43de43498586) (w 0xd3620b84a112ee 0xb0c30e856b0569 0x44438687510dee 0x1d3c27c85110a1a)) (q (w 0x44613680110dbe 0x1d4215ac0b10e19 0x19d40f98357914a 0x227c1368011092a) (w 0x4436f874f0222 0xadc1ab411184da 0x9b400887210dbe 0xa1c09b8690856f))) (q (q (w 0x1f044be893d0caa 0x32c1b1889f0d5a 0x19d42e288c107e2 0xb0c0f9861d0c32) (w 0xb1436f8495065a 0x44439082b70dee 0x32e008826d0e9e 0xd5a088c42f0641)) (q (w 0x9b400887590196 0x4413682b50197 0xade21783e0826f 0x8f63c2823d0575) (w 0x2cc11e82ef0239 0xadc35682e10052 0xcb4227803d02e2 0x1d640a68511092a)))))) (q (q (q (q (q (w 0x1a4c0e58013037e 0x1c8436f8053055e 0x1c342858675026e 0x44136874f0196) (w 0x1d4424d81488027 0x14c15787590026 0x19d409b87210dbe 0x1d3c065870d0a16)) (q (w 0xc6a009c01104da 0xcb432188f70166 0x4d445287510012 0x4c37b833b0d26) (w 0x19d402981370e42 0x32c386850b0a22 0x26008826d0dbe 0x88c00a84f9024d))) (q (q (w 0xcdc2c64013894e 0x18040b880130e42 0x1c3411682430e9e 0xd5c13680111276) (w 0x1c3433a80c10eb2 0x44136893b06e6 0xfc05386548027 0xbcc2a387850f36)) (q (w 0x9f439082c5026a 0x2bc3fc81710d26 0x19d43ac84f90182 0x24ec1b980150e1a) (w 0x1d44196848f094e 0x1bdc1368011093e 0x44136874f0026 0x2613682450012)))) (q (q (q (w 0x31a009c303079d 0x1202014c3d10186 0xcb441d40a7818a 0x31e3e786828187) (w 0x32e19683310389 0x11fa08bc417022d 0x4761ed899f04b6 0x32e3c583db0195)) (q (w 0x49e0a684951305 0x5343d487f51255 0xd8209bc4ab0922 0xdfc1e7414982e6) (w 0x8f62178980838b 0x1dec10ec29b0439 0x224212dc8af0eaa 0xc5c3f3429b86aa))) (q (q (w 0x7e447142bb8296 0xbbe208844683f3 0x1be2179c0090e99 0xb2181c6f70022) (w 0x44379402d862a 0xe8c31b431b9292 0x70e18381c28643 0xb2177c43305dd)) (q (w 0xa540da433789c6 0xd561628624836b 0xd7638780110e19 0x78c045814f039d) (w 0x113c2c985a90c12 0x6a40724361891e 0xd9e14e82f686c7 0x24e41cc84cf0a55))))) (q (q (q (q (w 0x173446d829f034a 0x16a42d783db0b32 0x14c0a68297049a 0x1bda1b7c32d092a) (w 0x1d3c349836f0ec2 0x1d5c45287510cea 0x2c63e1850b0162 0xd3c1b7c4290f05)) (q (w 0xa7c189856109a2 0xf6c0f3814f0662 0x16542c9860b0f16 0x1da0f3c44f092a) (w 0x1e2c04580778662 0x184c30481cf0ad6 0x125441583990632 0x5ec0a6832d089e))) (q (q (w 0xc4e029803d02ea 0x20541b0814f00ed 0x185c30d83db0c16 0x12e427584cf053e) (w 0x82432a83a70626 0x79c0f181a5040a 0x53401e817b02ea 0x125402987530e62)) (q (w 0x58c3014077889e 0x9bc17080d701aa 0x1c206ac23904d6 0x20e408a8701074e) (w 0x8240a286551012 0x19d402988890342 0x144406a81710a16 0x5c447e861d0b36)))) (q (q (q (w 0x35624a851101aa 0xf6c1768547053d 0x1a4c09a80e70aea 0x1dc37b823901aa) (w 0x2c439082b70d5a 0x14c4528751065a 0x142c33a874f0a22 0x24ec36f40778eb2)) (q (w 0xdac274407780ee 0x8b418f40b186a2 0x18e0d4806281ab 0x20d436a81010695) (w 0x258416140d78dee 0x16a401d85ae822b 0x21744d4403b845a 0x58e20c83c8829f))) (q (q (w 0x111a0bdc36d088d 0x34416f41a5881e 0x1dac17e41a987ce 0x10641e041e385ee) (w 0xa7e42d88aa83cf 0x1d20b1c3ed02c5 0x10cc04740758876 0x24404f862a811f)) (q (w 0x16c02b862a856f 0x16e0a7878680af 0x23604684650789 0x13b20a7c2970535) (w 0x6bc0fb429b8936 0x32a0d7c7050eb2 0x1d62065c0490086 0x1dda16fc3fb07d6)))))))) (q (q (q (q (q (q (q (w 0x145424688bb03e6 0x7440ed814083e7 0x1ec428d4141837e 0x147c3d842ed8eee) (w 0x228411b87648627 0x8de37688990fa6 0x2341d481f30ec9 0xc4e18987ca83e7)) (q (w 0x1a0c16f83eb046d 0x1ef20d7c759035e 0x1bb418983eb03e6 0x5e434381a083e7) (w 0x840b684990eee 0xc4c3de81f3091a 0x14c1218145045a 0x1a0c1f581090dda))) (q (q (w 0x426116833c8043 0x502012c0250315 0x7440eb418b8942 0x13f404680a102d2) (w 0xfbc12180f30f3e 0xfbc46f818a8343 0x5b6121816902da 0x62e0bc832d10c9)) (q (w 0x105c012c02502d9 0xfbc012416d87de 0x10ec1ce8844804b 0x9420a840f124a) (w 0x16a43c786dd0d76 0x5b43c08291100e 0x6843978145045a 0x7462e4871a804b)))) (q (q (q (w 0xb243c7815d05d9 0x25ec40386bb0b52 0x1d943e582910752 0x9640b680250f02) (w 0xfbc0d0872f03a2 0x860a286ed0042 0xfea012c2211299 0x6bc010816d87d6)) (q (w 0x8fc0e440218eb2 0x14c4a741a18ba2 0xe601c8190835f 0x22a0e8c4150481) (w 0x58a045c22d0076 0x9b43c04163813a 0x3e41eb41d78eb2 0x10bc37581790926))) (q (q (w 0x1c620f9c32d0192 0x25fc3b642218fa6 0x14343ba8179007a 0x161402c86eb0a32) (w 0x3bc076803f0126 0x1661d9826d07e2 0xdcc0f9c2d103e5 0x1643ba80cf0d72)) (q (w 0x25c428c87630a1a 0x181c1d981d707e2 0x24e13680a10126 0x33425281f30d71) (w 0x1dd4018830712aa 0x14340498059078a 0x1d8c38c890b09fa 0x25c43e9883d0a32))))) (q (q (q (q (w 0xfc41d9826d03ae 0xe7420786368063 0x7442588845088e 0xe8c3ce405987e2) (w 0xe0a049c447089a 0x1bdc4bf86fb0202 0x46c049840100b2 0x1934028839507e2)) (q (w 0x3361b986d5074e 0x1bec067c2b90df9 0x235c37c897f11c2 0x1b5437b8401019a) (w 0xfc41b980590126 0x154c38240598236 0x336250883c8127 0x33a03cc20100f1))) (q (q (w 0x45431840cf8936 0x1f4c377870502f2 0x238437e89710df2 0x1b5406686fb07e2) (w 0x16602c86a506e6 0x1372080c1ff0391 0xe9419741158742 0x124c044847c8237)) (q (w 0xe741904089889e 0xecc44c830283af 0x9b437b41f38e06 0x246a0f9c70303e6) (w 0x143c32842018252 0x1f0c377423787ca 0x1bdc20580ce847f 0x14443e188a10d16)))) (q (q (q (w 0x1b5437d851f0dde 0x19ac0f984a70942 0x226437c86fd00b2 0x8d401382ea819f) (w 0x220c1a2805f07e6 0x13441ca83a703ae 0x1544276803f08ea 0x10bc0ff81610362)) (q (w 0x6fc14181f905a2 0x232400786a505f6 0x191411188910d16 0x205437d87b70b9a) (w 0x26a424785f10bea 0x1bbc1f586f70046 0x1bfc48787330a3a 0x19ac0f985210dfa))) (q (q (w 0x33c44c86f900b2 0x17e48786ee804f 0x33c01386d50a3e 0x16433588990df2) (w 0x77c08040278dfa 0x33e13d84ef09da 0x4ca080c5b50aad 0x84c14e4133874e)) (q (w 0x1a2a0b0c6e90eaa 0x17c43db88910dd2 0x126c3de86f707a2 0x1c14013850d03e6) (w 0x30416386ee8363 0x6c602c866b0362 0xe54229849f01ad 0x5c4267829b090a)))))) (q (q (q (q (q (w 0x8fc16885570aa2 0x20542de85cd0c8a 0x1a2c1e885f90bea 0x6c435281650176) (w 0x1ef402c866b0a42 0x9c28681f30936 0x30414440d78e0a 0x19ac113864d009a)) (q (w 0x35c11186d500b2 0x1c14013849b00be 0x1c144438026809b 0xd1c1e680e280bf) (w 0x17b42f4857d0b9a 0x14c37d84951066 0xb6c11f40d78cd6 0x7cc06b840b0d16))) (q (q (w 0x20d437d80590cd6 0x1bdc02f86f9009a 0x9c286849b0f7a 0x4cc3a540d78e0a) (w 0x1a2c06780c10816 0xb1c46482fb0dde 0x35c36a88b90446 0x16433581f3106a)) (q (w 0x1be4026842f0d4a 0x126c3de86f700be 0x13638280270a1a 0x13202cc86b05c5) (w 0x1c14013850d112e 0x1361c88078804f 0x10e02480430ab1 0x143c1f480d10559)))) (q (q (q (w 0x1e6113847a80bf 0x5ba067c37d0389 0x38a068c27b03a6 0x125c48740d790a6) (w 0x19d400886768267 0x1b7c00886e082df 0x103c20a85dc8363 0x74e15581d4838b)) (q (w 0x23a02fc43d00bd 0xfac0f3408f875e 0x60620f818083ab 0xcca061c4930185) (w 0xdd405841d789a2 0x6be24981ae8163 0xa2015c2090055 0x14c06540138026))) (q (q (w 0x19e09580668053 0x12bc25681130e29 0x104c21a84488197 0x4ae1a884248227) (w 0x79e3ad80110e9d 0x6720ffc2d704d5 0x7a4165419d83ca 0x219c13083d10702)) (q (w 0x8b43c7878b1352 0x175c1dc41e58182 0x8d602380e283d3 0x5ee21c817b11ad) (w 0x207a11fc0090eb9 0x107c22680950746 0x90611f83e505de 0x8b412f88ef048d))))) (q (q (q (q (w 0x69621a81a484bf 0x1dd2135c39d0215 0xdcc375427b9176 0x111c1b6844a8507) (w 0x30448787188513 0x129c3b182830d02 0xd04071429b8dd6 0x17e42be86810f5e)) (q (w 0x1cb2156c7570b3a 0xab4000802304be 0x16742fc85bd0ad6 0x24ec45287190eea) (w 0x1bac3bc87570506 0x1bac0b6829b0ec6 0x1d5a000c6eb020a 0x3a413d40238062))) (q (q (w 0x1e2c3c1827a8063 0x25fc47883bb0bc6 0x8e01183f1084e 0x109c01182690d01) (w 0xcb44a540238002 0x143425087750eda 0x14410485190a3a 0x197a074c3f10002)) (q (w 0x8c1f880e90712 0x41620c844681d3 0x5b6000851f04f5 0x3a60b680e90d01) (w 0x229c037818f05c9 0xc9c32f81910072 0x205407289a90272 0x30417482590af6)))) (q (q (q (w 0xe624c84530a1a 0xe2c1848905006d 0x98c0b888a7090a 0x114c24c80390b76) (w 0xb1417482590796 0x44435c850d0182 0xe616d876c806f 0x147c0298775006e)) (q (w 0xfc41f586810eae 0x8c000819901d2 0x49c27a87e68047 0x235c1c2810a806f) (w 0xfc40d4805f02f6 0x1be1d1826a80bf 0x1444bf83830ed9 0x3961ca80010cbe))) (q (q (w 0x1c0c143822d0279 0x123407287bf0ee6 0x1e04011851d0e5a 0x6943ab805f0ec6) (w 0x1bc21a84470802 0x8e1f8822107e2 0x1e2c3c1849b0ee9 0x100421383b90bc6)) (q (w 0x17c28e87630eae 0x10d421d810b082a 0xfc4011844d108a 0xfdc095843e8047) (w 0x17e1f88845089a 0x1c643d582d10061 0x22643b1850b0d72 0xfc401187810002))))))) (q (q (q (q (q (q (w 0x147c44c87628047 0xc600080230d02 0x264c01c406f84f6 0xf941f587630eae) (w 0x4018877500de 0x1dd2018c0230d02 0x17a42e680c3114a 0x43b688f11156)) (q (w 0xf943b180230d02 0x185201cc3eb0eae 0x65435b82e10566 0x9c447b826f0d72) (w 0x8e434080b30176 0x4cc3ba82670266 0x14440cc81f30072 0x402980310e32))) (q (q (w 0xf943b180230d02 0x2144061402387d6 0x1be21682ea8073 0x39601883c30e31) (w 0xda037c42900dd 0x3943b688f1029a 0x41f587570046 0x401882208003)) (q (w 0x8e1d386d28003 0xc6081841307fd 0x6dc17e81f90539 0x18443f788aa806f) (w 0x3a62a9872281cb 0x18a4115824f0552 0x148422788ab0bc6 0x39a081c2110df2)))) (q (q (q (w 0x1c8c09a810b853e 0x14c22a87630382 0x4460cc82110df2 0x4a4391825b0d5d) (w 0x44420587db026a 0x84437c8053062a 0x51408187648223 0x39418a84951136)) (q (w 0x1d8a081c8a50eba 0x1be422a81030676 0x1a52081c1990422 0x7ca081c1030222) (w 0x9e01386f10126 0x1b2019c033032d 0x7f403d807f06e2 0x259438b82a701a2))) (q (q (w 0x26c04f809100ae 0x87417d40578f4e 0x166c0ce406d85ee 0x9a03dc1730b7a) (w 0x106c4a440918e2e 0xaac01340938822 0x346081874c813f 0x34c10285d90115)) (q (w 0x8b401d87dc81a7 0x40e452875c8077 0xc2088c40b0d19 0x89c03f4031886a) (w 0x49e004875a80ff 0x1d62095c3e505dd 0x107c2a241338aa6 0x4f604d86c4826b))))) (q (q (q (q (w 0x5b634980110d29 0x1d320b9c5530001 0x100c0f2407780ee 0x1642ba8147080e) (w 0x964002859f0212 0x16606080110002 0x9a084c83d0ced 0x49c3b6417b84a2)) (q (w 0x63e0608214824f 0x1d6a0c8c0070615 0x4439140d181a2 0x2c0c841958e42) (w 0x16543f187dc8323 0x65e029822d10ea 0x2e410d87910b3d 0x50e0a181068173))) (q (q (w 0x2070c12901c1 0x80a0cec0110a96 0x224400041a9881e 0x143c42441b78022) (w 0x1b640b086a28383 0x4376855304ba 0x2294372832d0022 0x79428586d683cb)) (q (w 0x13fc4bf813c83cb 0xfc40f280270a32 0x23ec45481a083cb 0x1b5c059851105ba) (w 0x9a0d0c567117a 0xf1c2ee41f38552 0x7e635181a503a2 0x1e1401f807f10a5)))) (q (q (q (w 0xa5c39d407f8252 0x1fc33481f7004e 0x112c20c838f0d12 0xcb4168839d012a) (w 0x1bb421788a50dca 0x1b5c3ef86e10192 0x1bac1f581f9134a 0x7341e0407f84da)) (q (w 0x1fc0e2844d135a 0xfac4bf88a109fa 0x71644c86e080ff 0x16fc2ed82330dad) (w 0x265c0eb81eb0f86 0x1a2425e85f10f5a 0x223405d891d0a42 0x42178165066e))) (q (q (w 0x226437081b1065a 0x123437686e70db6 0x2294372844f0a3a 0x1fc36f897f0dc6) (w 0x1a241db8782839b 0x4400081e5085e 0x75e18a88a50dca 0x1bb40e68669038a)) (q (w 0x1fc36f897f0dc6 0x1b5c11685ac838b 0x9c3aa82870a16 0x1b8c0e286a304b6) (w 0x73603f86df12fe 0x40d0c40b0341 0x19a444c86e10362 0x1a8c0b08689039a)))))) (q (q (q (q (q (w 0x1b7c45286e5038a 0x68434441c580fe 0x19a445286e502c2 0x6c4370800107e2) (w 0x1fc36f81c507ca 0xaa44b280d680ff 0x15f436b8277004e 0x2ec34485f90f86)) (q (w 0x22943728165111a 0x1b841f886690dda 0x1a8a06bc1c507ca 0x9a03fc0d700fe) (w 0x54c16c40d783ee 0x1d1c0134153863a 0x12602480e28343 0x9a021c043097d))) (q (q (w 0x14d42ee40a98152 0x4ae09583e50c1a 0x6c637585530dd9 0x4ae03f86d90256) (w 0x1b6437080090361 0x9a03fc12b00fe 0x3240c5409b8136 0x5660ac80268257)) (q (w 0x9a0d8c789004d 0x94c01341c5849e 0x7961538026839b 0x9a051c0a3004d) (w 0x95c01341eb84aa 0x2b612180ac83ef 0x9a052c0a5004d 0x2ac0134097812e)))) (q (q (q (w 0x7e611c80268157 0x9a0fec23b004d 0xa8c01342038542 0x57e0af8026842b) (w 0x9a0b4c24302d1 0x22bc013421d9072 0x89e32180268443 0x9a115c377004d)) (q (w 0x1f540134239927a 0x93e13e80268477 0x9a128c91f004d 0x7d4013425392b6) (w 0x7ee12181fa83eb 0x9a12ac25b004d 0x74c0134257930a 0x32e12180ca83a7))) (q (q (w 0x9a121c7d7004d 0xadc013406d80da 0x15e02b802684b7 0x932013c13d004d) (w 0x13c350413d828e 0x9840c680bc84bf 0xb3407a40bd845a 0x203c16680bc81eb)) (q (w 0x1aba05ec14b028e 0x41c34a81610172 0x225c3b281fb0ec6 0x2e60cc822d0e82) (w 0x1d8c3ad81fb112d 0x58434a81070fba 0x164c3c789450d5e 0x5e40cc822d035e))))) (q (q (q (q (w 0x2e605c88a50eba 0x12e420085330059 0x1aba0c6c5410a86 0x2f40d741fb9052) (w 0x16a42d7878f0b32 0x98e0bc80b9017b 0x22943ae87350ebe 0x203c15e87fc84cf)) (q (w 0x16a43c782670dc2 0x9432b42698f96 0x15ec0b8825f0366 0x129c11185b104d2) (w 0x963e582670dc2 0x9408388c50ec5 0x1f2c13386e1045a 0x1f2c34a81fb0d2a))) (q (q (w 0x38c01f8036804b 0x63c10d85bb0af6 0x58425382230d5e 0x1f2c13380250dc2) (w 0x1ab400886ae804b 0xd5c008875c806f 0x524022855e81c7 0x41e0e18606808b)) (q (w 0xbca0a4c5530ee9 0x4400041c392e2 0x73627f81cc83f7 0xd441ad84250129) (w 0x9a60e6851884cf 0xa1c14b83230ec5 0x9842db87e3048e 0x146437084f902f2)))) (q (q (q (w 0x8b4452875d12ba 0xec1b986e084c3 0x22943ae82610eb6 0x1a54285870f07e2) (w 0x2cc06c809904b6 0x1c8c28588dd01e2 0x3c201dc00307e2 0x4d43b140d987e2)) (q (w 0xa1c14782910d2a 0x16bc46d81ec826b 0x1d34066875b0b4e 0x264050825b0d2a) (w 0xec1b986e101b2 0xe00188a50eba 0x1d343a083150c91 0x142c387839f04d2))) (q (q (w 0xfc1f888a50eba 0x1b8400d8019002e 0xc066875b00ba 0x12e409a808a8007) (w 0x142c38740178106 0x1d7437080170037 0x5e1b9875b114a 0xee1f884ff0a31)) (q (w 0x182c1de83dd0059 0x154c30b87630f6e 0x17618a84910916 0x1714102812d05e1) (w 0x1d42f684eb0d5e 0x100404983bd073a 0x113204cc6950a7e 0xa1c04c84df0a7a))))))))) (q (q (q (q (q (q (q (q (w 0x133c18a82c50472 0x1d6c37084f900ba 0x1742a9876280bb 0x95c12d851d0a32) (w 0x35c3a6803b004e 0xfc4452875d06e6 0x5c00d87650006 0x122c2b18616802f)) (q (w 0x8cc2b482788037 0x134426980f700ce 0x78425d83f30036 0x2444bc82991292) (w 0x102c1d18657050e 0x17c02b81c5062a 0x5ac15e874d04ce 0x1b8406b82570d5e))) (q (q (w 0xdcc12a822100da 0x13fc29081b10d2a 0x1d7c0fa85190ec6 0x113c00183f10e6a) (w 0x1c3c452875d0eb6 0x36c084848d0a16 0xdcc06986e08007 0x1d6c452875d0006)) (q (w 0x5c391850b0e1e 0x232001c0cd0eca 0x78a00bc26909fa 0x2284068401b83fa) (w 0x1c62013c6e1112e 0x1c3a01dc68d052e 0x64202bc183031e 0x89a02ec3ad0756)))) (q (q (q (w 0x5d40ab405f8812 0x704047833880cf 0x7ea046c50f07ca 0xd6c046408f8aa6) (w 0x94013408d914a 0x9e00480030cee 0xc33b80250029 0x9644c8009004e)) (q (w 0x2264179402783ea 0x1f341f5819e8133 0x140c04f89a7098e 0x26401284170476) (w 0x1402285a28133 0x14c0d5404584b2 0x94c3b2807f05a2 0x96402b88a50eba))) (q (q (w 0x5bc0c0816d0252 0x940e98037004e 0x226404c83b30022 0x344127807e806f) (w 0x4444c816f006e 0x9401380990766 0xde1628764804f 0x2294071848f0319)) (q (w 0x9b4004874d125e 0x6ca04cc26d03ce 0x51445a84a703e2 0x39401683b10972) (w 0x1d743a6848f089e 0x1d6c11388a504da 0xb604c82150012 0x252204cc26d0329))))) (q (q (q (q (w 0x21a408d84b3086a 0x3ac13a8657116a 0x15dc16080b50d8e 0x96400288810b6e) (w 0x1abc22781530ebe 0xc543f381510452 0x1a5204fc48f045a 0x100420f83bf0fca)) (q (w 0x1d3418a8037013e 0xdcc253816f0012 0x9b40f388a501c6 0xb411680270132) (w 0x229428f80e2805b 0x1fc136816f01a2 0x240014037805a 0x153201bc0370133))) (q (q (w 0x1e7c33d409f865a 0x156a050c8a5094e 0x79a05ac4c10942 0x17a069c293048a) (w 0x12844cc8093073a 0x34c01b84c1016a 0xda05ac8a50eba 0xa1404240d78942)) (q (w 0xe7402f81410fee 0x105c04980d3016a 0xb1401b84c11332 0x1d74013872301ae) (w 0x195a02fc765114a 0x16c42bd80eb02aa 0x45c12981350f0e 0x17c03f802d0982)))) (q (q (q (w 0x19dc01380d70e46 0x243c387402d8006 0x9b4068405f805a 0x24ec03f805f0942) (w 0xc33b802d0e1e 0x11e0238272805b 0xa02fc1b900fd 0x88c03f40859132)) (q (w 0x2d60af807e8127 0x5ea069c21305f9 0x268a00dc1f70036 0xfc407882690032) (w 0x6600d81e5107a 0x20f41f881ad04d1 0xae43b740198032 0xdcc4bf840b00fe))) (q (q (w 0x7ec04d869f07e2 0x6e04280190f9e 0x22f446780c90d61 0xa9434240d78572) (w 0x35e06b840b0d1a 0x1c3435683490e9d 0x25fc15e807f01ae 0xcb412a806d07f6)) (q (w 0x142c41e83f10002 0x28c04d808503ea 0x1aca00dc01b0032 0x1c4c3bb823d04aa) (w 0x6dc2f1878b0a16 0x229434c80a30ea2 0x21400d80190136 0x6e253807e8033)))))) (q (q (q (q (q (w 0x1b6116818b00fd 0x1a3206bc37300fd 0x7b40eb40d98a16 0x17c430588cf06e6) (w 0x2294389842f0f06 0x38c0b086a681c7 0x1f0c41e80190e36 0x21ec07740d981b2)) (q (w 0x20f41f88845091a 0x22f43c180b3084e 0x114403f40e3865a 0x38c41e83730312) (w 0x178c2f4878b0b9a 0x38e2058019036e 0xdcc03640d981b2 0x1a7c0b086bb0192))) (q (q (w 0x229400c877701c6 0x11cc44540c981b2 0x43430c864508ee 0x38e2f885f5102a) (w 0x1e3c12480f502b9 0x16542c987e30196 0x314077803f0346 0xfe40bc806d0166)) (q (w 0x12341f8825901b6 0x641168121107a 0x1540f4403f80fe 0x81417d82bd12a6) (w 0x1b4196803f014e 0x1a6434d803f82f2 0x32445280db07f2 0xaec41e848d029e)))) (q (q (q (w 0x3641b9822d00fe 0x1ad401f406d8032 0xaec03681610d66 0x1fc45280db07f2) (w 0x64116837300c2 0x20f424680d90192 0x7ec042403f810a 0x26201fc03f00c3)) (q (w 0x112036c00112e2 0xa2c2cd807b0416 0x1874062804b00a2 0xb0c300803d0116) (w 0x5340bc848f045a 0x1fc01ec083097a 0x1b400c82e906e6 0x142c38683570ea6))) (q (q (w 0x1d3a022c03f010a 0xfe01f8045019a 0x16a4359878f0e15 0x207c31787dd00ea) (w 0xc940b181a9024a 0x28403f81d11216 0x3cc3ef800301b6 0x8b43cf81890942)) (q (w 0xfc1f787d30e26 0x2552022c019114a 0x13f41f7809d1216 0xfc3cf84a101e6) (w 0x1a3404586968097 0x18b404585e080a3 0x193c045865880f7 0x69403a800a8107))))) (q (q (q (q (w 0xb4439d407583a2 0x20a04cc8cf0d62 0x5d425c806500f2 0x15a447e839912d2) (w 0x16bc2d883db11b6 0x4dc353824d0b52 0x264227808b029a 0xdec1ce8845071a)) (q (w 0x1ec20080750016 0xc940d481250782 0xfe402881d11216 0x1f4c00c806d01b6) (w 0xfbc1fd807f0096 0x128424680f309fa 0x1f7c001832d0f3e 0xf2028c045007e))) (q (q (w 0xa5c01d86970d36 0x1fc00184a100a2 0xfec02587df0f3e 0x14c400c82e90fa6) (w 0x11401f83ef00da 0x12e19f88fc808b 0x1fc250803d0edd 0x1f4c1fd879f0e36)) (q (w 0x1df4036801905d2 0xfbc45280450eee 0x81a01ec085007e 0x14ec1a1825f06ca) (w 0x10a4216852105d6 0x2dc05d8783122e 0x1e2c2e6863d017e 0x17a43f788bd0afa)))) (q (q (q (w 0x224420585ed0bc6 0x1c54002868d0076 0x1fa01dc001065a 0x10a417588c90186) (w 0x17a43c585cd0f06 0x229438987150bc6 0xbaa01fc0b7017e 0xfc1dc83bb0806)) (q (w 0xfe38a80bf016e 0xfc18288c900fd 0xaf4353891712a6 0x10a01fc8a50e26) (w 0x92c11184ed0462 0x222c29c85d7099e 0x1e5c0a2842f12a6 0x173430c86451082))) (q (q (w 0x20dc25289090ad6 0x17e42fa8815061e 0x167445e87af00fe 0xec01f80bb060a) (w 0xcb415e8715000a 0xee00088a50e26 0x133c32783a709d9 0x191406f8551025e)) (q (w 0x17e440a83410afa 0x15c217888d0f5e 0x1aac290877b0d4e 0x2424111879709f6) (w 0x123c249871100fe 0x1c34000803b091a 0x1c4c336870f06ba 0x22941f883e507d6))))))) (q (q (q (q (q (q (w 0x4fc03f403b857a 0x10e0048606807f 0x10e02181070c55 0xc6a00ac01500fd) (w 0xd4c1af80431132 0xb2021c60706b2 0x7e40ff40098012 0x12e196804a808b)) (q (w 0x1fa028c21700fd 0x56403f40658432 0x1d6106807e80db 0x1fa03dc4a500fd) (w 0x83c03f4083844a 0x22e0c2807e810b 0x1fa04cc18700fd 0x6cc03f409d82b6))) (q (q (w 0x2860cc816a80ff 0x11aa061c19902d1 0x76c06140c9816a 0x322061c46708d6) (w 0x154c02140c980f6 0x32e312803d0c0a 0x1782061c4a10185 0x48a06cc211046e)) (q (w 0x180a06cc0d90036 0x65a01fc0d9007e 0x17843e9862d02f2 0xf8c317803f0186) (w 0x18d41868307114a 0xfe06c86030196 0x74404a805d03a9 0x6a02ec3070832)))) (q (q (q (w 0x13f431685150a3e 0x22941e289a50c5e 0x2b40658635060e 0xfc31580cb00ba) (w 0x176402d405d87d6 0x24c196890f0c5a 0x32c31a803f0c56 0x2b6452862f0036)) (q (w 0xfc315835501a9 0x10c06586350522 0x178c01488e48087 0x113c18a8193065a) (w 0x225c2f0848f1156 0x1814021862d0a22 0xbfc452862f015a 0xfc315805d0c06))) (q (q (w 0x178201fc0cb0c6a 0x180c01f80c30422 0xfe186830700ba 0x132c021c8d90111) (w 0x144444b85e1062a 0xfc28f862d03f2 0x18bc19680cb0c6a 0x71c316405d914a)) (q (w 0x6c064890f0bc2 0x18d4186830700ba 0x2294317803f0196 0x13340ed807e807f) (w 0x176267817109ce 0x147c044c01b0a39 0x18bc065863507d6 0x2b601f8603114a))))) (q (q (q (q (w 0x180c05689a50c59 0x2264315403f807e 0xf4393403f807e 0x722056c8a50cf6) (w 0x25e2042c065010a 0xfa061c40b062a 0x1e006800b000e 0xf94144860d011a)) (q (w 0x204017807c8017 0x28c00b851c801b 0x1ec28b40178a32 0x20614586c0805f) (w 0x2fc19a88610081 0x24404580448083 0xe1c0d3404583ca 0x140404284671086))) (q (q (w 0x13043e6897704fe 0x9c15a408580f6 0x147c38c40278e42 0x27c33d408b8eea) (w 0x87403682d6811b 0x1b6049804505ea 0x2460d2843b000d 0x1d617d807506cd)) (q (w 0x71204fc3a3000d 0x740f540a383fa 0x64336401d814a 0x8b40da40198e0e) (w 0x1c426e84e4814b 0x1ae1d2806b0986 0x4f2038c1790179 0x14416b40bd852a)))) (q (q (q (w 0x24dc33a40518e56 0x32e0e781a28193 0x3403e804d00f1 0xb7416b81dd03be) (w 0x361d3860f05f6 0x1dda026c05100e9 0x2c424140518292 0x131404e805f08de)) (q (w 0x1a5a032c1bf00ca 0x17a03cc6b102c2 0x1d42019c07f0066 0x1d6202fc7670422) (w 0xabc34c407d88ae 0x11f204ec7670482 0x13d430b856b00ce 0x6dc0a789190bda))) (q (q (w 0x19e0fd82970816 0x3f2058c29701c1 0x188c26a81bb03de 0x18842a880130afe) (w 0x205432380490856 0x16ec2de85750b12 0xb4410d83290502 0x148405d825d0162)) (q (w 0xb4c01a4013885e 0x20426985510a72 0x15ac3228235017a 0x100c2fc88150afa) (w 0x10bc456886d080e 0xd602080bb0a42 0x157408783f501f5 0x6f42d185810abe)))))) (q (q (q (q (q (w 0x8b40bc88648093 0xed41b782ea8163 0x156196805501f2 0x229405680c10e25) (w 0x36e029819a81b3 0x1ca2023c14b008d 0x1a0a06fc67d007a 0x1c92070c72f007a)) (q (w 0x1c82072c679007a 0x19da077c675007a 0xb43b140038006 0x3ce116812a81e3) (w 0x1c8c05c80710ec9 0x229444c875f0eba 0x1dda038c259000a 0x269438740b98a3e))) (q (q (w 0xac401e86a881eb 0x3de116818b01e6 0x3e6354803d0cc9 0x3ee01e89a50cd9) (w 0x3c207ec3eb0111 0x3f43a641078aa6 0x1c407a41099132 0x41c08488990e9a)) (q (w 0x1c644c87651132 0x25343bd81bf0065 0x1e3c10d86af01eb 0x229412c87870b52) (w 0x1c8c04987650036 0x24c38785d91132 0xda2083c8990e46 0x30c205804f0ca6)))) (q (q (q (w 0x195c18a848f052e 0x134006875b0d2a 0x1c8c04981070786 0x226407888a50eba) (w 0x3c42a9801b00e2 0x3644c87651132 0x3441e182630e1d 0x1d7c39a87230eca)) (q (w 0xecc44c88a50eba 0x1a006c00d00e2 0x154c006404d80d6 0x91a006c89901e2) (w 0x51c3f185990196 0xac02385770af2 0x124c09c820901d6 0x343b2402b80a6))) (q (q (w 0x2264004400d9132 0x176404380d4808f 0x1da035c00d0126 0x1ac38640718786) (w 0x226404483eb00e2 0x1ac364872080d7 0x1d4088406b8036 0x60c217803b115a)) (q (w 0x6c45280f50d4e 0x24c16a808903f6 0xee00d890f001a 0xec48782d50e35) (w 0xee006801b0126 0xa2c14a817d0091 0x218c43285f1062e 0x159c2ce87af00b6))))) (q (q (q (q (w 0x3fc06081fb065a 0x2294393871d045a 0x12600687070e52 0x1c1c02482770e5d) (w 0x126035803b001a 0x17a41968029003d 0x22c4227848f0bc6 0x144401787251042)) (q (w 0x1c74393804904b2 0x3403588a50076 0x1ef420b87a4803f 0x21403181ca8077) (w 0xdc260803b047e 0x7c00d88a51132 0x198201dc00d0182 0x106417c8139096a))) (q (q (w 0x154c3d880630d3e 0x30400d83eb0f7a 0x4cc00f8291001a 0xee00f803b0002) (w 0x2264004c0090001 0x11e02381728093 0xec38d805b803e 0x1c6a01dc01b121e)) (q (w 0x7c006805b033a 0xa42f1401f8076 0x113c455848f0216 0x22943a487770ede) (w 0x3401d805b04b2 0xa600f8511005e 0x132c24785cb01b9 0x1dbc39b832d0326)))) (q (q (q (w 0xa402d88a50eee 0xec00f8511005e 0x94389401f801a 0xd72012c8a50e4e) (w 0x2264012851f04da 0x412012c01f001a 0x1a641f581d10122 0x4c0a187510d66)) (q (w 0x1c4c06c822d00b2 0x9404580530ee2 0x4e00f88a5001a 0x69404888d5000d) (w 0x175a003c3eb03a2 0x1edc3c583b9019e 0xc5c2bb85750ab2 0x1c3401c80e70336))) (q (q (w 0x2dc05f8057000e 0x14c0028899060a 0x147c38a832d0926 0x193a014c00d003e) (w 0x4a4097868d0046 0x8e1f580070d4e 0xee449c83970bad 0x17c42fa87b70b9a)) (q (w 0x4ec03787830077 0xc5c03385590b16 0xe401a8041016e 0xa4011870d060a) (w 0x124c28f832d0e2a 0x7c012808b0026 0x16452800d000a 0x52404e826d0489)))))))) (q (q (q (q (q (q (w 0x229400f800500a6 0x4136870c8027 0x147c2a9802583f6 0x7c002800d0026) (w 0x3411782bf000b 0x1e12002c005003e 0x26940024013885e 0x1a408a84e68053)) (q (w 0xd60df821f098a 0x7c45283c300bd 0x440134059800a 0xd3c25684788023) (w 0x2f41b780cf09a6 0x1f8c3c583db0102 0x36c07385770aea 0x9e196849300a6))) (q (q (w 0x19c3c1803b0275 0x2ec196849300de 0x158401385590b16 0xc1405b8041062e) (w 0x1da2013c0390622 0xc04013403b8786 0x1c410880390076 0x4002801f00b2)) (q (w 0xa444c800d0022 0x9e15f8011808e 0x16e39783c300f1 0x1c202fc0110e91) (w 0xa600288990052 0x10403380bb00b5 0xec249832d060a 0x7c02f821100b2)))) (q (q (q (w 0x341d98011000a 0x102c238403b8052 0xb84039804c8083 0x19841d380350226) (w 0x1a7c35d802b0942 0x14452877d00fa 0x7ec14883b30022 0xc1405d80b30076)) (q (w 0x7c00680390602 0xa40fd8041004e 0xec00f800d00a6 0x364528050800b) (w 0xc056800701ed 0x1aea008c899000a 0x340798553000e 0x226400280030022))) (q (q (w 0x1724337400d8a62 0x3ec47480118e0e 0x142c468401f800a 0x3407d8011003e) (w 0x3600280fd0092 0x19d40e181330001 0x36002800d01de 0xb4411e80e304c9)) (q (w 0x1994158822d085e 0x3843bd866d0a42 0x7ec1d980650786 0x19ec196801b001a) (w 0x19bc0498003114a 0x46002889901ae 0x1c7c12c80f50561 0x24c00886790996))))) (q (q (q (q (w 0x6c00680030cde 0x229444c80d70cf6 0x23c3414011800a 0xc006801101ae) (w 0x232008c899000a 0x10b426887830f66 0x152408e401f8926 0xb3c2d180a50b52)) (q (w 0x7c2eb8055059a 0x5e406f81fb114a 0x2c4062855f014e 0xaec0568493065a) (w 0x34116812107f2 0x4444c80050006 0x27a00fc00501c2 0x9e1f88379012a))) (q (q (w 0xc401383c70839 0x1a3c28a84f909fa 0x53c00f803d07e2 0x340fd822d01ee) (w 0x2b444c80110006 0x19b200fc4a1000a 0xf408f40278786 0x7e002801f004e)) (q (w 0x3400f821101c9 0x7ec2a980050022 0x1444c8003001a 0x160028683003f) (w 0x1400f80cd0edd 0x1600680110422 0xda003c00701f1 0x20c03f400d869a)))) (q (q (q (w 0x802008c1710cc2 0x1b2200fc42f02fe 0x13d445940278942 0xa619681790316) (w 0xae00282030145 0x19d2018c1fb01e1 0x7aa01ac027019a 0x140544039800a)) (q (w 0x10600280968077 0x7e2024c0050155 0x140fe404d800a 0x156002821c80a3) (w 0x8aa02cc0050441 0x140d0405b800a 0x18e002825080bf 0x90a032c005018d))) (q (q (w 0x1404d4067800a 0x1ae00281f280d3 0x9a2037c00504a9 0x140e64071800a) (w 0x1d600280b480e7 0x1b200bc005002d 0x14022406d800a 0x660028018808b)) (q (w 0xd2002c0050039 0x8dc0b7401d80c2 0x760008027003a 0x1d403d8063005d) (w 0x1bc337402f804e 0xac434180358aa6 0x8dc33b84930052 0x7600e802f019a)))))) (q (q (q (q (q (w 0x7406688a50cf5 0x8dc2a98008803b 0x229405c87648013 0x7411b8009005e) (w 0xa628f802e8013 0x40435740618e46 0x147c0a2806f035e 0x5e4250851700c6)) (q (w 0x8dc0138061005e 0x1c9a030c01d0012 0xa343594063914a 0x1d7403780530182) (w 0x184031802f114a 0x2600e8009046e 0x243b280290039 0x12844a0401d846e))) (q (q (w 0xa32004c009003a 0x1bc02986a700ae 0xbc33685530e0e 0xd743878719019a) (w 0x1c6c0048027046e 0x282004c3c30012 0x12401f401d80be 0x7401540278082)) (q (w 0x265a00ec00900a2 0x113c247891d00ba 0x49a014c009065a 0x22643ad402b8012) (w 0xf2c015402f8012 0x154c072402b805e 0x154c015403f8012 0xbf428f80928083)))) (q (q (q (w 0x1a5c3e1806b0e22 0x1c9403786b102ca 0xbc015803f0082 0xae00488a50ece) (w 0xa017c06901d9 0x34c00740039132 0x2162007c09300d6 0xb201fc16700a6)) (q (w 0x154c016c0011132 0x12620583fc8083 0x34c02c801d05cd 0x1c8c035800f00ce) (w 0x6a00ec8990082 0x144448788a101a2 0x1bc07440418012 0x104016801d00a3))) (q (q (w 0x1d3200ec0031132 0x222024c3eb0092 0x4a41688049007e 0x40c01686af00ae) (w 0x1a5400180410e1e 0xb40288899003a 0x76405040039132 0xec08c80050072)) (q (w 0x106402d85090012 0xac2002c00900d6 0x19b426581fb006a 0xc015867b0cea) (w 0x2241f580d7114a 0x200ec01b121e 0x243c1e58025006e 0x1c32000c0090036))))) (q (q (q (w 0x9648781770996 0xd5c39080930051 0x1c9c00786988053 0x178c01484cb036e) (w 0x132c359400f8502 0x10bc00740298d5a 0x60c01285530052 0x2241f588a50056)) (q (w 0x14c400e801b121e 0x2007c0030002 0x1c1a000c0030aa6 0x40318721038e) (w 0xfac00e800f00de 0xac00d8089121e 0x340b940018006 0xf2c1f580170cda))) (w 0xd8006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040424),(1,1040470),(2,117110941655081),(3,117102283571224),(4,229),(5,1818839),(6,959366784711401496),(8,8560027909812037935120),(9,314463066697751510560448626696),(10,2015272),(12,100059853537304),(13,1908776),(15,38386604753948325640871944),(16,11073994836),(17,959366779812192281),(19,14295408774),(21,1040484),(23,118757793144982),(24,14362312789),(25,70126183859674299409661992),(27,139103523487799),(30,1581209),(33,40877472992081418899487696265335218199),(34,1107991623890296872),(35,1040449),(37,38387195256955055276081183),(38,1499315),(42,12617965732),(43,963870386418819095),(50,81922072674328),(54,135252883726376),(55,1581215),(56,14496858260),(57,16577233044),(59,1026938377013223508),(63,1044931881714614312),(73,12953460776),(76,96218475716648),(86,6845628440),(87,31435871731111196889497625),(92,8486069775291889557529),(100,7822122132365992763416),(107,1253416),(112,8456241176),(119,116553870213144),(178,572004983512473625),(185,16912474177),(193,819741999438700567),(227,3800484190580992565273),(253,8322211925),(310,2072789),(348,3800484193329906098217),(365,3726634162789846163481),(393,1112458380884385817),(405,3800484190580992565289),(427,14227914836),(430,1139528367697477686),(433,3800421109945612812296),(613,463926292795531286),(645,1499289),(655,463918594066292761),(923,125352781979717),(993,12953510045),(1001,1769655),(1042,15571017941),(1045,32644834507279762436161544),(1090,19647073881740212246355976),(1100,215),(1104,2015445),(1106,231),(1159,1900727),(1208,1761433),(1234,1745079)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756114 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x5cc004803706b9 0xc1e5800d001f 0xac0258006801b 0x405681790006) (w 0x1c19580ee800f 0xac00680ad0032 0x5ca003c0010006 0xc1e5800f04da)) (q (w 0x1a6400f86b2801b 0x147c393800500de 0x1a9a002c053114a 0xcb403781830026) (w 0x1438380230e26 0x4452800300a6 0xd5a002c00d000e 0xac000851f05b6))) (q (q (w 0x3e0038003000a 0x1c4c265806f00ad 0x1400787070e1a 0xf2c0158007001a) (w 0x322002c8a50006 0x19ec33782b90f86 0x14dc415400783f6 0x7ec227832d0572)) (q (w 0x14c01583150006 0x1a640b286b2801b 0x3439387c300de 0x123403b8047000e) (w 0x1444487850b1142 0xac4528001000a 0x600480030796 0xd8a001c01b121d)))) (q (q (q (w 0x1a0a002c139009e 0x42003c00101ae 0x123c19680af000a 0x6c41287650182) (w 0x1c6c3b788a50eee 0x43ac8021000e 0x243b740058012 0x71c3b2400d8002)) (q (w 0x445287771132 0x3e000871b001a 0x1cbc0018007000a 0x26401340038002) (w 0x24c039803300fe 0xc452801b002a 0x1600087590042 0x14288804500a9))) (q (q (w 0x1600080030042 0xc007851100d9 0x1c2001c005000e 0x84341806507da) (w 0x382002c0010eb2 0x4c444240078002 0x1c6c18988a0801f 0x400180050eb2)) (q (w 0x144d28758800b 0x3c35d40058002 0x1c6c0bc800b0872 0x25c434187d300a6) (w 0x4452877707ca 0x2e000872f0006 0x1a7a007c0010eca 0xae4059840b005e))))) (q (q (q (w 0x2c01883f10996 0x2e00180050002 0x34001832b0009 0x44528777001e) (w 0x3400586828023 0x10a005c001001e 0x13428884cb065a 0x14001871b0e6e)) (q (w 0x2c002c0090002 0x2e0078011001a 0x1600080050d05 0x4452800b0eed) (w 0x2a006c2e90017 0x22643b2400b807a 0x34003400f8002 0x1c05c800e800f))) (q (w 0xe0008003114a 0x1d943b780050eed 0x445280030016 0x8990012) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h28 h36 h41 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h124 h127
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2756114 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1171 85),Z2329,Z3752⟩,⟨(R Z405 u80 80),(R u85 Z1487 85),Z2630,Z3938⟩,⟨Z645,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),Z4045⟩,⟨Z957,(R u37 Z1969 37),Z3446,(R Z4167 u127 127)⟩⟩,⟨⟨(R u65 Z69 65),Z1225,Z2374,Z3816⟩,⟨Z500,Z1532,(R u124 (R u120 Z2684 120) 124),Z3961⟩,⟨Z750,Z1758,(R u57 Z3106 57),Z4068⟩,⟨(R Z1013 u28 28),(R u120 Z2047 120),Z3522,(R Z1013 u28 28)⟩⟩,⟨⟨Z149,(R Z1282 u81 81),(R u112 Z2462 112),Z3881⟩,⟨Z522,Z1558,(R u120 Z2790 120),Z3985⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1834 36),(R (R Z3206 u122 122) u128 128),Z4092⟩,⟨(R u85 Z1062 85),(R Z2164 u122 122),Z3610,(R u85 Z1062 85)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z1365 u28 28) u59 59),Z2579,(R Z3917 u127 127)⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1591,(R u120 Z2898 120),Z4024⟩,⟨Z925,(R u101 Z1901 101),Z3327,Z4128⟩,⟨Z1129,(R u112 Z2250 112),Z3694,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1199,Z2347,Z3775⟩,⟨(R u65 Z443 65),Z1501,Z2644,Z3943⟩,⟨(R Z668 u69 69),(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z4051⟩,⟨Z969,(R u101 Z1987 101),Z3465,Z969⟩⟩,⟨⟨(R u1 Z92 1),Z1229,Z2394,Z3833⟩,⟨Z504,Z1538,(R u37 (R u21 Z2710 21) 37),Z3966⟩,⟨Z778,(R u36 Z1770 36),(R u57 Z3118 57),Z4073⟩,⟨Z1022,(R u121 Z2093 121),Z3563,Z1022⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3898⟩,⟨Z531,Z1563,(R u120 Z2794 120),Z3997⟩,⟨Z896,(R (R u36 Z1843 36) u44 44),(R u64 Z3220 64),(R Z4101 u127 127)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R Z2169 u122 122),Z3652,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨Z287,(R Z1388 u92 92),(R Z2589 u122 122),Z3922⟩,⟨(R (R Z612 u80 80) u92 92),Z1606,(R u120 Z2908 120),Z4029⟩,⟨(R Z930 u81 81),(R u37 Z1911 37),Z3337,Z4142⟩,⟨(R u21 Z1140 21),(R u124 Z2259 124),Z3712,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1216,(R u112 Z2358 112),Z3782⟩,⟨Z488,Z1513,Z2651,Z3947⟩,⟨(R Z694 u10 10),(R u36 Z1723 36),(R u124 (R u121 Z3029 121) 124),Z4057⟩,⟨(R Z983 u81 81),(R u101 Z2000 101),Z3505,(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z116 65),(R u57 Z1245 57),(R Z2406 u48 48),Z3854⟩,⟨Z510,Z1542,(R u101 (R u85 Z2736 85) 101),Z3973⟩,⟨Z783,(R u36 Z1775 36),Z3158,Z4081⟩,⟨(R Z1036 u92 92),Z2112,Z3569,(R Z1036 u92 92)⟩⟩,⟨⟨(R u36 Z160 36),(R (R Z1337 u92 92) u122 122),Z2511,Z3904⟩,⟨Z545,Z1572,Z2823,Z4013⟩,⟨Z901,(R u101 Z1889 101),(R Z3237 u59 59),Z4117⟩,⟨(R u85 Z1103 85),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3660,(R u85 Z1103 85)⟩⟩,⟨⟨Z334,(R Z1392 u92 92),Z2594,Z3926⟩,⟨(R (R Z617 u80 80) u92 92),(R Z1627 u28 28),(R u57 Z2923 57),Z4035⟩,⟨Z936,(R u101 Z1935 101),Z3403,Z4148⟩,⟨(R u85 Z1156 85),(R u124 (R u112 Z2268 112) 124),Z3718,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u120 Z1221 120),(R u112 Z2368 112),Z3789⟩,⟨Z496,Z1520,(R u124 Z2675 124),Z3954⟩,⟨(R Z723 u80 80),(R u36 Z1728 36),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z4063⟩,⟨Z989,(R u36 Z2024 36),Z3512,Z989⟩⟩,⟨⟨(R u65 Z128 65),(R u121 Z1265 121),(R u112 Z2415 112),Z3875⟩,⟨Z518,Z1546,Z2753,Z3979⟩,⟨Z794,(R Z1814 u100 100),(R u64 Z3174 64),Z4087⟩,⟨(R Z1041 u92 92),(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3577,(R Z1041 u92 92)⟩⟩,⟨⟨Z175,Z1341,(R Z2562 u58 58),Z3910⟩,⟨Z564,Z1582,(R u120 Z2839 120),Z4019⟩,⟨Z920,(R u101 Z1894 101),Z3321,(R Z4123 u127 127)⟩,⟨(R u85 Z1108 85),Z2217,Z3666,(R u85 Z1108 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1470,(R Z2615 u59 59),Z3932⟩,⟨Z622,(R (R Z1656 u80 80) u128 128),(R u121 Z2935 121),Z4040⟩,⟨Z945,(R u101 Z1939 101),Z3436,Z4158⟩,⟨(R u85 Z1166 85),(R u101 Z2311 101),Z3724,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1180,Z2335,Z3756⟩,⟨(R (R Z429 u10 10) u41 41),(R u85 Z1490 85),Z2641,(R Z3939 u127 127)⟩,⟨Z648,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),Z4048⟩,⟨Z959,(R u37 Z1970 37),Z3454,Z959⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1226 120),Z2375,Z3821⟩,⟨Z501,Z1533,(R u120 Z2686 120),Z3963⟩,⟨Z763,(R Z1760 u100 100),(R u57 Z3111 57),Z4069⟩,⟨(R Z1014 u28 28),(R u120 (R u112 Z2051 112) 120),Z3524,(R Z1014 u28 28)⟩⟩,⟨⟨(R u36 Z150 36),Z1288,(R u112 Z2472 112),Z3883⟩,⟨Z525,Z1559,(R u120 Z2791 120),Z3987⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u36 Z1839 36) u44 44),(R (R Z3207 u122 122) u128 128),Z4094⟩,⟨(R u85 Z1064 85),(R Z2166 u122 122),Z3616,(R u85 Z1064 85)⟩⟩,⟨⟨Z247,(R (R Z1366 u28 28) u59 59),Z2580,Z3918⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1596,(R u120 Z2904 120),Z4026⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),Z3328,Z4131⟩,⟨(R u21 Z1130 21),(R u124 Z2252 124),Z3707,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1206 u56 56),Z2348,Z3776⟩,⟨(R u65 Z447 65),Z1507,Z2645,Z3944⟩,⟨(R Z669 u69 69),(R u101 (R u65 Z1703 65) 101),(R (R u121 Z2945 121) u122 122),Z4052⟩,⟨Z979,(R u101 Z1996 101),Z3471,Z979⟩⟩,⟨⟨(R u1 Z102 1),Z1235,Z2395,Z3835⟩,⟨Z505,Z1539,(R u37 (R u21 Z2716 21) 37),Z3967⟩,⟨Z779,(R u36 Z1771 36),(R u57 Z3124 57),Z4074⟩,⟨Z1028,(R u121 Z2096 121),Z3564,Z1028⟩⟩,⟨⟨(R u36 Z157 36),(R (R Z1313 u10 10) u58 58),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z3900⟩,⟨Z532,Z1565,Z2797,Z4001⟩,⟨Z897,(R (R u36 Z1844 36) u44 44),(R u64 Z3221 64),(R Z4102 u127 127)⟩,⟨(R u21 Z1080 21),Z2170,Z3653,(R u21 Z1080 21)⟩⟩,⟨⟨Z288,(R Z1389 u92 92),(R Z2591 u122 122),Z3923⟩,⟨(R Z613 u80 80),Z1609,(R (R u120 Z2909 120) u128 128),Z4032⟩,⟨(R Z932 u81 81),(R u101 Z1932 101),Z3339,Z4143⟩,⟨(R u21 Z1142 21),(R u124 (R u112 Z2261 112) 124),Z3713,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u120 Z1217 120),(R u112 Z2359 112),Z3783⟩,⟨Z489,Z1517,(R u36 Z2657 36),Z3950⟩,⟨(R Z697 u10 10),(R u36 Z1724 36),(R u121 Z3040 121),Z4058⟩,⟨(R Z984 u81 81),Z2009,Z3508,(R Z984 u81 81)⟩⟩,⟨⟨(R u65 Z117 65),(R u57 Z1248 57),(R u112 Z2409 112),Z3861⟩,⟨Z512,Z1543,(R u101 (R u85 Z2742 85) 101),Z3974⟩,⟨Z788,Z1782,(R u64 Z3161 64),Z4082⟩,⟨(R Z1037 u92 92),Z2117,Z3570,(R Z1037 u92 92)⟩⟩,⟨⟨(R u36 Z161 36),(R (R Z1338 u92 92) u122 122),(R u121 Z2516 121),Z3905⟩,⟨Z548,Z1573,Z2824,(R Z4015 u127 127)⟩,⟨Z903,(R u101 Z1890 101),(R u64 Z3268 64),Z4118⟩,⟨(R u85 Z1104 85),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3661,(R u85 Z1104 85)⟩⟩,⟨⟨Z335,Z1393,Z2598,Z3927⟩,⟨Z618,Z1634,(R u57 Z2925 57),Z4036⟩,⟨Z941,(R u101 Z1936 101),Z3410,Z4149⟩,⟨(R u85 Z1157 85),Z2276,Z3719,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1222,(R u112 Z2369 112),Z3791⟩,⟨Z497,Z1527,(R u124 (R u120 Z2678 120) 124),Z3955⟩,⟨Z724,Z1729,(R u124 (R (R Z3102 u92 92) u122 122) 124),(R Z4064 u127 127)⟩,⟨Z992,(R (R Z2035 u48 48) u56 56),Z3515,Z992⟩⟩,⟨⟨(R u65 Z129 65),(R u121 Z1268 121),(R u112 Z2417 112),Z3876⟩,⟨Z519,Z1547,Z2770,(R Z3980 u127 127)⟩,⟨(R Z801 u48 48),(R Z1815 u100 100),(R Z3183 u58 58),Z4088⟩,⟨(R u21 Z1050 21),(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3578,(R u21 Z1050 21)⟩⟩,⟨⟨Z178,Z1358,(R Z2563 u58 58),Z3911⟩,⟨Z565,Z1584,(R u120 Z2842 120),Z4020⟩,⟨Z922,(R u101 Z1895 101),Z3322,Z4125⟩,⟨(R u85 Z1109 85),Z2218,Z3668,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z400 u80 80),(R u85 Z1475 85),(R Z2616 u59 59),Z3933⟩,⟨(R Z642 u5 5),(R (R (R Z1657 u80 80) u92 92) u128 128),(R u121 Z2936 121),Z4042⟩,⟨Z946,Z1958,Z3437,Z4159⟩,⟨(R u85 Z1168 85),(R u101 Z2317 101),Z3742,(R u85 Z1168 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1182,Z2336,Z3763⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),Z2642,Z3940⟩,⟨Z657,(R u37 (R u1 Z1678 1) 37),(R u121 Z2941 121),(R Z4049 u127 127)⟩,⟨Z967,(R u101 Z1985 101),Z3456,Z967⟩⟩,⟨⟨(R u65 Z71 65),(R u120 Z1227 120),Z2380,Z3823⟩,⟨Z502,Z1536,(R u124 Z2688 124),Z3964⟩,⟨(R Z772 u80 80),(R Z1761 u100 100),(R u57 Z3112 57),Z4071⟩,⟨(R Z1015 u28 28),(R u120 Z2053 120),Z3525,(R Z1015 u28 28)⟩⟩,⟨⟨(R u36 Z151 36),(R (R Z1310 u28 28) u58 58),(R (R u112 Z2482 112) u128 128),Z3885⟩,⟨Z528,Z1560,(R u120 Z2792 120),Z3990⟩,⟨Z883,(R (R u36 Z1840 36) u44 44),(R (R Z3210 u122 122) u128 128),Z4099⟩,⟨(R u85 Z1068 85),(R Z2167 u122 122),Z3619,(R u85 Z1068 85)⟩⟩,⟨⟨Z261,(R Z1367 u59 59),Z2583,Z3919⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1601 u127 127),(R (R u120 Z2906 120) u128 128),Z4027⟩,⟨Z927,(R u37 Z1908 37),Z3331,(R Z4132 u127 127)⟩,⟨(R u21 Z1131 21),(R u124 (R u112 Z2255 112) 124),Z3708,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1213,(R Z2353 u48 48),Z3778⟩,⟨(R u65 Z449 65),Z1511,Z2647,Z3945⟩,⟨(R Z670 u69 69),(R u101 (R u65 Z1704 65) 101),(R u124 (R u121 Z3027 121) 124),Z4054⟩,⟨Z980,(R u101 Z1998 101),Z3488,Z980⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1239 57),Z2399,Z3840⟩,⟨Z506,Z1540,(R u37 (R u21 Z2719 21) 37),Z3970⟩,⟨Z780,(R u36 Z1773 36),(R u121 Z3137 121),Z4077⟩,⟨Z1031,(R u121 Z2100 121),Z3566,Z1031⟩⟩,⟨⟨Z158,(R (R (R Z1314 u10 10) u28 28) u58 58),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3901⟩,⟨Z539,Z1566,Z2804,Z4003⟩,⟨Z898,(R u37 Z1873 37),Z3227,Z4114⟩,⟨(R u21 Z1083 21),Z2188,Z3656,(R u21 Z1083 21)⟩⟩,⟨⟨(R Z298 u69 69),(R Z1390 u92 92),(R Z2592 u122 122),Z3924⟩,⟨(R (R Z614 u80 80) u92 92),(R u64 Z1610 64),(R (R u120 Z2910 120) u128 128),(R Z4033 u127 127)⟩,⟨(R Z933 u81 81),(R u101 Z1933 101),Z3341,Z4146⟩,⟨(R u21 Z1144 21),(R u112 Z2262 112),Z3715,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u120 Z1218 120),(R u112 Z2366 112),Z3784⟩,⟨Z491,Z1518,(R u36 Z2663 36),Z3951⟩,⟨Z714,(R u36 Z1726 36),(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4059⟩,⟨(R Z985 u81 81),Z2011,Z3509,(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1251 57),(R u112 Z2412 112),Z3866⟩,⟨Z515,Z1544,(R u101 (R u85 Z2745 85) 101),Z3975⟩,⟨Z789,Z1785,(R u64 Z3162 64),Z4083⟩,⟨(R Z1039 u92 92),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3572,(R Z1039 u92 92)⟩⟩,⟨⟨Z162,(R Z1339 u122 122),Z2541,Z3907⟩,⟨Z550,Z1577,(R Z2829 u56 56),Z4017⟩,⟨Z904,(R u101 Z1891 101),Z3317,Z4119⟩,⟨(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3663,(R u85 Z1106 85)⟩⟩,⟨⟨Z344,Z1447,Z2601,Z3929⟩,⟨Z619,(R (R Z1654 u92 92) u128 128),(R u57 Z2927 57),Z4037⟩,⟨Z943,(R u101 Z1937 101),Z3432,Z4152⟩,⟨(R u85 Z1158 85),(R u37 Z2285 37),Z3721,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u120 Z1223 120),(R u112 Z2370 112),Z3792⟩,⟨Z498,Z1529,(R u120 Z2680 120),Z3956⟩,⟨Z734,Z1732,(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z4065⟩,⟨(R Z1011 u28 28),(R u120 (R u112 Z2045 112) 120),Z3517,(R Z1011 u28 28)⟩⟩,⟨⟨(R u65 Z130 65),(R u121 Z1271 121),Z2421,Z3878⟩,⟨Z520,Z1553,Z2771,Z3981⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1822 36),Z3204,Z4089⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R Z2142 u10 10) u41 41) u58 58),Z3579,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z181,(R (R Z1363 u28 28) u59 59),(R Z2565 u58 58),Z3913⟩,⟨Z570,Z1585,(R Z2858 u127 127),Z4021⟩,⟨Z923,(R u101 Z1896 101),Z3323,Z4126⟩,⟨(R u85 Z1110 85),Z2219,Z3670,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z403 u80 80),(R u85 Z1481 85),(R Z2618 u59 59),Z3934⟩,⟨(R Z643 u5 5),(R (R (R Z1658 u80 80) u92 92) u128 128),(R u121 Z2937 121),Z4043⟩,⟨Z954,(R u37 Z1959 37),Z3439,(R Z4160 u127 127)⟩,⟨(R u85 Z1169 85),(R u101 Z2320 101),Z3746,(R u85 Z1169 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1193,Z2346,Z3774⟩,⟨(R u65 Z437 65),Z1500,Z2643,Z3941⟩,⟨(R Z666 u69 69),(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),Z4050⟩,⟨Z968,(R u101 Z1986 101),Z3458,Z968⟩⟩,⟨⟨Z88,(R u120 Z1228 120),Z2382,Z3830⟩,⟨Z503,Z1537,(R u124 (R u120 Z2691 120) 124),Z3965⟩,⟨(R Z775 u80 80),Z1765,(R u57 Z3117 57),Z4072⟩,⟨Z1019,(R u120 (R u112 Z2057 112) 120),Z3545,Z1019⟩⟩,⟨⟨Z155,(R (R (R Z1311 u10 10) u28 28) u58 58),(R (R u112 (R Z2484 u80 80) 112) u128 128),Z3886⟩,⟨Z530,Z1562,(R u120 Z2793 120),Z3995⟩,⟨Z894,(R (R u36 Z1842 36) u44 44),(R u64 Z3219 64),Z4100⟩,⟨(R u85 Z1073 85),(R Z2168 u122 122),Z3620,(R u85 Z1073 85)⟩⟩,⟨⟨Z262,Z1386,(R Z2588 u122 122),Z3920⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),(R Z1605 u127 127),(R (R u120 Z2907 120) u128 128),Z4028⟩,⟨Z929,(R u37 Z1910 37),Z3335,Z4141⟩,⟨(R u21 Z1133 21),(R u112 Z2256 112),Z3710,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u120 Z1215 120),(R u112 Z2356 112),Z3780⟩,⟨(R u65 Z450 65),Z1512,(R u36 Z2650 36),Z3946⟩,⟨Z675,Z1712,(R u124 (R u121 Z3028 121) 124),Z4055⟩,⟨Z981,(R u101 Z1999 101),Z3495,Z981⟩⟩,⟨⟨(R u65 Z115 65),(R u57 Z1242 57),Z2401,Z3841⟩,⟨Z507,Z1541,(R u37 (R u21 Z2720 21) 37),Z3971⟩,⟨Z782,(R u36 Z1774 36),(R u121 Z3138 121),(R Z4078 u127 127)⟩,⟨Z1034,(R u121 Z2102 121),Z3568,Z1034⟩⟩,⟨⟨(R u36 Z159 36),(R (R Z1336 u92 92) u122 122),(R u57 Z2490 57),Z3902⟩,⟨Z543,Z1571,Z2806,Z4006⟩,⟨Z899,(R u37 (R Z1888 u5 5) 37),Z3231,Z4116⟩,⟨(R u21 Z1085 21),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3658,(R u21 Z1085 21)⟩⟩,⟨⟨Z331,(R Z1391 u92 92),(R Z2593 u122 122),Z3925⟩,⟨(R (R Z616 u80 80) u92 92),(R u64 Z1626 64),(R (R u120 Z2911 120) u128 128),Z4034⟩,⟨(R Z934 u81 81),(R u101 Z1934 101),Z3351,(R Z4147 u127 127)⟩,⟨(R u21 Z1145 21),(R u124 Z2265 124),Z3716,(R u21 Z1145 21)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1219,(R u112 Z2367 112),Z3786⟩,⟨Z495,Z1519,(R u120 Z2674 120),Z3953⟩,⟨(R Z719 u80 80),(R u36 Z1727 36),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z4060⟩,⟨(R Z988 u81 81),(R u36 Z2018 36),Z3510,(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1254 57),(R u112 Z2413 112),Z3868⟩,⟨Z516,Z1545,(R u101 (R u85 Z2746 85) 101),Z3976⟩,⟨Z791,(R Z1813 u100 100),(R u64 Z3172 64),Z4084⟩,⟨(R Z1040 u92 92),(R (R (R Z2139 u10 10) u41 41) u44 44),Z3574,(R Z1040 u92 92)⟩⟩,⟨⟨Z172,(R (R Z1340 u92 92) u122 122),Z2548,Z3908⟩,⟨Z555,Z1580,(R u120 Z2838 120),Z4018⟩,⟨Z906,(R u101 Z1892 101),Z3318,Z4122⟩,⟨(R u85 Z1107 85),(R (R Z2196 u41 41) u59 59),Z3665,(R u85 Z1107 85)⟩⟩,⟨⟨Z346,(R u21 Z1449 21),Z2607,Z3930⟩,⟨Z621,(R (R (R Z1655 u80 80) u92 92) u128 128),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4039⟩,⟨Z944,(R u101 Z1938 101),Z3433,(R Z4153 u127 127)⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3722,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u120 Z1224 120),(R u112 Z2371 112),Z3810⟩,⟨Z499,Z1530,(R u124 Z2682 124),(R Z3960 u127 127)⟩,⟨Z747,Z1755,Z3105,Z4066⟩,⟨Z1012,(R u112 Z2046 112),Z3521,Z1012⟩⟩,⟨⟨Z141,(R u121 Z1274 121),(R Z2434 u127 127),Z3880⟩,⟨Z521,Z1557,(R Z2777 u56 56),Z3983⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1828 36),(R (R Z3205 u122 122) u128 128),Z4090⟩,⟨(R u85 Z1060 85),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3595,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z1364 u28 28) u59 59),(R Z2567 u58 58),Z3916⟩,⟨(R (R Z587 u10 10) u44 44),Z1587,(R u120 Z2897 120),Z4023⟩,⟨Z924,(R u101 Z1898 101),Z3325,Z4127⟩,⟨(R u85 Z1111 85),Z2221,Z3689,(R u85 Z1111 85)⟩⟩,⟨⟨(R Z404 u80 80),(R u85 Z1482 85),(R Z2619 u59 59),Z3935⟩,⟨(R Z644 u5 5),Z1659,(R u121 Z2938 121),Z4044⟩,⟨Z956,(R u37 Z1960 37),Z3445,(R Z4161 u127 127)⟩,⟨(R u85 Z1170 85),Z2325,Z3749,(R u85 Z1170 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
