import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277179) (lf 57349) (lf 57349)) (lf 1351717) (lf 56630687883271) (lf 876643)) (node (node (lf 110511187370119) (lf 117658348077086) (lf 110511187370119) (lf 110511187370119)) (lf 1532079) (lf 15906480269) (lf 16980484317)) (node (node (lf 46732801155093) (lf 126456722931776) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 188022327492678) (lf 3309863)) (node (lf 50029859659795) (lf 34638307647519) (lf 6376087583) (lf 3424597))) (node (node (node (lf 2483200005) (lf 116557896908816) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 40136939708425) (lf 139104127590605)) (node (node (lf 112710479126669) (lf 1925155) (lf 112710479126669) (lf 112710479126669)) (lf 1433647) (lf 16040845519) (lf 3195139)) (node (node (lf 117110136316053) (lf 1925187) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 136903762043081) (lf 3260721)) (node (lf 8117288054694580748428) (lf 12819292335) (lf 761937) (lf 3318163))) (node (node (node (lf 4764852231) (lf 116558433779736) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 745551) (lf 1941713)) (node (node (lf 927837191354310790) (lf 138549740404776) (lf 927837191354310790) (lf 927837191354310790)) (lf 16040583343) (lf 1728595) (lf 3244301)) (node (node (lf 100615985488019) (lf 14227955796) (lf 100615985488019) (lf 100615985488019)) (lf 8254906427) (lf 14832853203) (lf 3326271)) (node (lf 1318945) (lf 1630403) (lf 15369543845) (lf 3359079))) (node (node (node (lf 40133315338247) (lf 116558702215196) (lf 40133315338247) (lf 40133315338247)) (lf 1333091880732508196) (lf 5436448837) (lf 137454121795762)) (node (node (lf 10109185075051814354963) (lf 13087719478) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 11879702673) (lf 51132995510293) (lf 3244315)) (node (node (lf 88520954929301) (lf 15772467302) (lf 88520954929301) (lf 88520954929301)) (lf 16980123829) (lf 6241755165) (lf 3424585)) (node (lf 4362346521) (lf 125908377215173) (lf 2040039) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (lf 55528894308389) (lf 118211393167559) (lf 1925347)) (node (node (lf 110511187370117) (lf 136350046027806) (lf 110511187370117) (lf 110511187370117)) (lf 1417261) (lf 6376005711) (lf 16040845503)) (node (node (lf 46732801122309) (lf 138551351017536) (lf 46732801122309) (lf 46732801122309)) (lf 12282388627) (lf 122610110881943) (lf 3457321)) (node (lf 10404369013426501148690) (lf 106115691405471) (lf 52232909938719) (lf 3359063))) (node (node (node (lf 10000343173) (lf 136349106503696) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 12101424440460528091144) (lf 1648378493627121710)) (node (node (lf 25840603766799) (lf 100066832859176) (lf 25840603766799) (lf 25840603766799)) (lf 7449485359) (lf 5436465225) (lf 3326211)) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (lf 170427993702438) (lf 119311307448473) (lf 3424565)) (node (lf 10551960966121102983182) (lf 1581121) (lf 1859683) (lf 3473761))) (node (node (node (lf 10134560903) (lf 10201423896) (lf 10134560903) (lf 10134560903)) (lf 127005875364007) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 26940249612297) (lf 13087703092) (lf 26940249612297) (lf 26940249612297)) (lf 35737416622121) (lf 6107619411) (lf 3457297)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 1532083) (lf 14967070875) (lf 3522881)) (node (lf 2214846493) (lf 46734412161093) (lf 1612349146651181126) (lf 3539303))) (node (node (node (lf 22541666164741) (lf 15771861020) (lf 22541666164741) (lf 22541666164741)) (lf 1333091880732491784) (lf 7315497029) (lf 2056315)) (node (node (lf 1220629) (lf 125356540198966) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 12544200348022960848916) (lf 3440925)) (node (node (lf 119307817394325) (lf 16644923512) (lf 119307817394325) (lf 119307817394325)) (lf 12148121757) (lf 105181121517887267174711324) (lf 3162443)) (node (lf 106113677910169) (lf 125908377182341) (lf 15503794345) (lf 3539315)))) (node (node (node (node (lf 1597587) (lf 3211649) (lf 1597587) (lf 1597587)) (lf 88253503491431971867082756) (lf 127007486173319) (lf 68726792429613)) (node (node (lf 7379454313395251101828) (lf 12214255651) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7315234829) (lf 7449731143) (lf 15973728446)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 999917878962176198) (lf 3195179)) (node (lf 981886983952629915) (lf 12953575607) (lf 14967038159) (lf 3539287))) (node (node (node (lf 13221601413) (lf 10200834072) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 13490512069) (lf 1958063)) (node (node (lf 9961593105864873598982) (lf 109962437656616) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 12396576851988690042896) (lf 3482023)) (node (node (lf 100615582834835) (lf 126457259802696) (lf 100615582834835) (lf 100615582834835)) (lf 105015642742935) (lf 977398781112287384) (lf 3359031)) (node (lf 10551960982613777399822) (lf 12953575585) (lf 1876069) (lf 3195235))) (node (node (node (lf 11208351879) (lf 86871887822876) (lf 11208351879) (lf 11208351879)) (lf 1035923583082487942) (lf 1925325) (lf 679987)) (node (node (lf 7674638247921714299016) (lf 125356405981236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 14698586323) (lf 3522835)) (node (node (lf 7896026202252887867526) (lf 136353804124246) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953542837) (lf 6241869909) (lf 3227973)) (node (lf 2214846481) (lf 55530236715013) (lf 1612349146650951718) (lf 3309933))) (node (node (node (lf 40134926016521) (lf 92369580261406) (lf 40134926016521) (lf 40134926016521)) (lf 385069) (lf 14027432133) (lf 13946297033705294348346)) (node (node (lf 29139004465171) (lf 136351656640566) (lf 29139004465171) (lf 29139004465171)) (lf 12953460881) (lf 990910679573217428) (lf 3408159)) (node (lf 972861642219094152) (lf 864793395117523100) (lf 139103053717709) (lf 3293515)) (node (lf 106113677893777) (lf 47834058006599) (lf 16711983305) (lf 3424633)))) (node (node (node (node (lf 1409359877) (lf 92368640737296) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 8486430125394151096454) (lf 15906676941)) (node (node (lf 24740957921293) (lf 14227767331) (lf 24740957921293) (lf 24740957921293)) (lf 11611185293) (lf 16040730831) (lf 991297)) (node (node (lf 99516339658901) (lf 15302418532) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 999917328870719638) (lf 3391789)) (node (lf 85837127537679366701088780) (lf 105015911309471) (lf 778333) (lf 3244381))) (node (node (node (lf 7231862348606289805445) (lf 105563317338136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88859811084653856798556166) (lf 630851) (lf 16040714415)) (node (node (lf 113811198713999) (lf 126455112319016) (lf 113811198713999) (lf 113811198713999)) (lf 12819226791) (lf 114912724066449) (lf 3490055)) (node (node (lf 118208171548823) (lf 138551887888456) (lf 118208171548823) (lf 118208171548823)) (lf 104465886920854) (lf 6376087635) (lf 3522871)) (node (lf 122606218043535) (lf 581699) (lf 13134568224772871192612) (lf 3424613))) (node (node (node (lf 13356032135) (lf 100066027552796) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 1794243) (lf 2056371)) (node (node (lf 1204243) (lf 136351522422836) (lf 1204243) (lf 1204243)) (lf 106114751783081) (lf 14698569875) (lf 3424537)) (node (node (lf 153933775577108) (lf 15772450916) (lf 153933775577108) (lf 153933775577108)) (lf 16980074677) (lf 6241820749) (lf 3227975)) (node (lf 2214830105) (lf 97926681079912863791333380) (lf 1071983720075411622) (lf 3244399))) (node (node (node (lf 84122371432583) (lf 10603749406) (lf 84122371432583) (lf 84122371432583)) (lf 876591) (lf 15906480325) (lf 2056379)) (node (node (lf 29139004497941) (lf 109964048269376) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 1761367) (lf 3195173)) (node (lf 32437673631771) (lf 35738356244535) (lf 995415378645057692) (lf 3244369)) (node (lf 303139) (lf 47833655336967) (lf 1646761) (lf 3539321))))) (node (node (node (node (node (lf 155655) (lf 3309947) (lf 155655) (lf 155655)) (lf 29140078370853) (lf 98530627489893313900199942) (lf 1007723)) (node (node (lf 92918464454789) (lf 125354929586206) (lf 92918464454789) (lf 92918464454789)) (lf 1925295) (lf 8707854109071898083468) (lf 139105000063196)) (node (node (lf 29139004465157) (lf 12885778496) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 188022797295686) (lf 3375401)) (node (lf 50031738740763) (lf 11732417495893935570990) (lf 6376054863) (lf 3473749))) (node (node (node (lf 4630683653) (lf 117657408552976) (lf 4630683653) (lf 4630683653)) (lf 810742502202318980) (lf 44535120453641) (lf 130307497500845)) (node (node (lf 774704907479523460) (lf 16643981347) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288719399) (lf 14966972559) (lf 3227907)) (node (node (lf 99516339626117) (lf 16643981379) (lf 99516339626117) (lf 99516339626117)) (lf 34638307680295) (lf 119311441666201) (lf 3326257)) (node (lf 1302559) (lf 12819292319) (lf 761889) (lf 3375457))) (node (node (node (lf 4765048839) (lf 117657945423896) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 876623) (lf 1941681)) (node (node (lf 1187857) (lf 100067638165556) (lf 1187857) (lf 1187857)) (lf 16040452239) (lf 5839167571) (lf 3326221)) (node (node (lf 118209782145171) (lf 15772319828) (lf 118209782145171) (lf 118209782145171)) (lf 3959840795) (lf 16846135515) (lf 3350935)) (node (lf 18144022470681) (lf 1728707) (lf 1062975421309026468) (lf 3408231))) (node (node (node (lf 22541666164743) (lf 117658213859356) (lf 22541666164743) (lf 22541666164743)) (lf 10920688686960707141640) (lf 7315529805) (lf 2039929)) (node (node (lf 10134659219) (lf 109963377180726) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 1531274456545771588) (lf 3277083)) (node (node (lf 119307280507029) (lf 136354877866086) (lf 119307280507029) (lf 119307280507029)) (lf 12953428125) (lf 8389369885) (lf 3457353)) (node (lf 88521357631641) (lf 117111478853765) (lf 1892553) (lf 3359091)))) (node (node (node (node (lf 1597573) (lf 3473789) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 127008023060679) (lf 2056427)) (node (node (lf 92919001391241) (lf 138549069316126) (lf 92919001391241) (lf 92919001391241)) (lf 3288703013) (lf 7449747535) (lf 16779165918)) (node (node (lf 83417800140907063963435012) (lf 13422362691) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 837769598330101906) (lf 119311441649815) (lf 3506473)) (node (lf 87421711769747) (lf 12953575611) (lf 12913148743045081579550) (lf 3408215))) (node (node (node (lf 11074084997) (lf 138548129792016) (lf 11074084997) (lf 11074084997)) (lf 30239724216359) (lf 1477220814650114056) (lf 1958119)) (node (node (lf 43432789811215) (lf 105564391079976) (lf 43432789811215) (lf 43432789811215)) (lf 4228243495) (lf 5436448841) (lf 3350935)) (node (node (lf 6641530511650192507012) (lf 116561655005256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 170428463505446) (lf 136903762026649) (lf 3473717)) (node (lf 10551960982613844549658) (lf 4362592305) (lf 6913040483) (lf 3490145))) (node (node (node (lf 11208302727) (lf 15771828248) (lf 11208302727) (lf 11208302727)) (lf 127005338427527) (lf 1695949) (lf 1007667)) (node (node (lf 82209907429036952849072140) (lf 109963242962996) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941189333009) (lf 5839151123) (lf 3522833)) (node (node (lf 118209782145159) (lf 126458199326806) (lf 118209782145159) (lf 118209782145159)) (lf 1532059) (lf 14698569883) (lf 3547567)) (node (lf 18144022437905) (lf 55530505183301) (lf 1612349146651181094) (lf 3178861))) (node (node (node (lf 40133852209157) (lf 136349911810076) (lf 40133852209157) (lf 40133852209157)) (lf 11342766245) (lf 5167947789) (lf 8389615707)) (node (node (lf 15944596496403) (lf 126456051843126) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 1531274456545656852) (lf 3490077)) (node (node (lf 119307817394313) (lf 16912449643) (lf 119307817394313) (lf 119307817394313)) (lf 16980025517) (lf 139103053766869) (lf 3195211)) (node (lf 106113677910161) (lf 7822338331541218279556) (lf 2040037) (lf 3252619)))) (node (node (node (node (lf 106662426886276) (lf 3309953) (lf 106662426886276) (lf 106662426886276)) (lf 88255274378863047984037892) (lf 127008023044231) (lf 13429720636300764741676)) (node (node (lf 7379454317793297612932) (lf 12885426211) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11068532859376786243596) (lf 5302181903) (lf 137454927200446)) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (lf 169328347856932) (lf 999917878962176150) (lf 3244331)) (node (lf 981886983818403986) (lf 106115691307167) (lf 14967038111) (lf 3359067))) (node (node (node (lf 11074183301) (lf 92369177608216) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 14564335817) (lf 16040714415)) (node (node (lf 87420906365063) (lf 116559507521576) (lf 87420906365063) (lf 87420906365063)) (lf 11879702695) (lf 14027448521) (lf 3514795)) (node (node (lf 118207768879251) (lf 13422649416) (lf 118207768879251) (lf 118207768879251)) (lf 104465887019174) (lf 1117012018962432152) (lf 3408183)) (node (lf 122606352326807) (lf 12953460897) (lf 59930162274341) (lf 3309923))) (node (node (node (lf 13355835527) (lf 10469269532) (lf 13355835527) (lf 13355835527)) (lf 1035927981128999046) (lf 1695939) (lf 1666398938913718322)) (node (node (lf 7674638256168252850316) (lf 126455917625396) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215908654132681343016) (lf 14295916691) (lf 3178773)) (node (node (lf 7896026205551422750854) (lf 138552827412566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953542813) (lf 8389369947) (lf 3293509)) (node (lf 4362346527) (lf 55531042086981) (lf 16040911047) (lf 3342701))) (node (node (node (lf 40134926082057) (lf 98966650126366) (lf 40134926082057) (lf 40134926082057)) (lf 483373) (lf 14832771277) (lf 2072827)) (node (node (lf 46731190509587) (lf 138550679928886) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 972894631594852500) (lf 3490079)) (node (lf 972865490711134344) (lf 1135012671697289372) (lf 121510330736797) (lf 3342667)) (node (lf 106113677861009) (lf 56630151028807) (lf 15369576617) (lf 3449251)))) (node (node (node (node (lf 2483101701) (lf 98965710602256) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 8486466154191170060422) (lf 16980484301)) (node (node (lf 9887797121270329483268) (lf 14362001443) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417357) (lf 14966972615) (lf 211114555015232)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 169328347742228) (lf 119311441764553) (lf 3178801)) (node (lf 10478164982626875818004) (lf 12819325111) (lf 6376103969) (lf 3277149))) (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 88859811120685952352403462) (lf 745549) (lf 1958125)) (node (node (lf 113811198697607) (lf 11275165736) (lf 113811198697607) (lf 113811198697607)) (lf 11745419407) (lf 14027432081) (lf 3522823)) (node (node (lf 100615582834823) (lf 117661971955796) (lf 100615582834823) (lf 100615582834823)) (lf 855784546461073558) (lf 6376087579) (lf 3211583)) (node (lf 8191210140627843104918) (lf 680003) (lf 1603336999258325028) (lf 3457381))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 22542605918217) (lf 1925339) (lf 1859795)) (node (node (lf 1812111379) (lf 138550545711156) (lf 1812111379) (lf 1812111379)) (lf 11879702697) (lf 8043744303020015894674) (lf 3473689)) (node (node (lf 153933305774088) (lf 136354743648356) (lf 153933305774088) (lf 153933305774088)) (lf 16980074653) (lf 8389369941) (lf 3342663)) (node (lf 2214830097) (lf 97926681115943859833552900) (lf 1892581) (lf 3285391))) (node (node (node (lf 92918464454791) (lf 13087522846) (lf 92918464454791) (lf 92918464454791)) (lf 10994736881380318609442) (lf 13758931085) (lf 2072701)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 52232641470535) (lf 3227941)) (node (lf 50029859676187) (lf 35738356211759) (lf 1135028616763637916) (lf 3342673)) (node (lf 319523) (lf 56629748359175) (lf 1117019166727536808) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528357437477) (lf 98531217785703672605851654) (lf 1941739)) (node (node (lf 110510650499205) (lf 126454441230366) (lf 110510650499205) (lf 110510650499205)) (lf 1925307) (lf 1695823) (lf 16846282975)) (node (node (lf 46731190509573) (lf 15772155968) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 122610110882003) (lf 3408169)) (node (lf 10404369013426501156891) (lf 11732417495893935505438) (lf 6376054815) (lf 3490133))) (node (node (node (lf 4630814725) (lf 125353990062096) (lf 4630814725) (lf 4630814725)) (lf 1026915284316102788) (lf 44535120437257) (lf 9298226494919463764140)) (node (node (lf 918828892453732493) (lf 16912449571) (lf 918828892453732493) (lf 918828892453732493)) (lf 4228259887) (lf 16040714383) (lf 3252619)) (node (node (lf 117108525670533) (lf 16644595832) (lf 117108525670533) (lf 117108525670533)) (lf 1396149973036711974) (lf 136903762043033) (lf 3375413)) (node (lf 52231030431771) (lf 12819226783) (lf 663585) (lf 3408225))) (node (node (node (lf 9666409167489381498887) (lf 125354526933016) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 127005875314855) (lf 745539) (lf 130857723101360)) (node (node (lf 26939175854089) (lf 105565196386356) (lf 26939175854089) (lf 26939175854089)) (lf 8781505959783715618958) (lf 6107603027) (lf 3211535)) (node (node (lf 100615985488007) (lf 136353669906516) (lf 100615985488007) (lf 100615985488007)) (lf 8254873627) (lf 14832853147) (lf 3375425)) (node (lf 18144022470673) (lf 1859779) (lf 1892455) (lf 3457383))) (node (node (node (lf 40133852209159) (lf 125354795368476) (lf 40133852209159) (lf 40133852209159)) (lf 1333088032240467976) (lf 5436448781) (lf 3080313)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (lf 11879686313) (lf 1531274456545771540) (lf 3293467)) (node (node (lf 88520954929289) (lf 138553901154406) (lf 88520954929289) (lf 88520954929289)) (lf 16980123821) (lf 68725718556749) (lf 3490121)) (node (lf 106113677910173) (lf 125908377247941) (lf 1892521) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 118210990497927) (lf 1941613)) (node (node (lf 110512261177481) (lf 11274616867) (lf 110512261177481) (lf 110512261177481)) (lf 7315267629) (lf 5436465167) (lf 16779165886)) (node (node (lf 86321931657363) (lf 13423370312) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 122609976631447) (lf 3522857)) (node (lf 120407194837147) (lf 106115691372719) (lf 14967070935) (lf 3473751))) (node (node (node (lf 13221568645) (lf 85772107743256) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 1477224663142154248) (lf 16040911023)) (node (node (lf 43432789794823) (lf 11274838056) (lf 43432789794823) (lf 43432789794823)) (lf 7449468967) (lf 5436448785) (lf 3416479)) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1396149973036711974) (lf 136903761928345) (lf 3506485)) (node (lf 86441664369572614550798350) (lf 1441187619047604256) (lf 106993846205060452603936802) (lf 3514795))) (node (node (node (lf 13355786375) (lf 136349643374616) (lf 13355786375) (lf 13355786375)) (lf 127005875298439) (lf 1679555) (lf 811091)) (node (node (lf 82209907429036952849072136) (lf 116560312827956) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 35737416605737) (lf 6107586579) (lf 3358995)) (node (node (lf 6715326495144419672198) (lf 14362173526) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325107) (lf 9224371956933029675162) (lf 3178821)) (node (lf 35736342749209) (lf 55531042054213) (lf 13208364209366475784230) (lf 3195245))) (node (node (node (lf 22541666230281) (lf 138548935098396) (lf 22541666230281) (lf 22541666230281)) (lf 11342749833) (lf 7315628109) (lf 8389615675)) (node (node (lf 29138736029715) (lf 12214689846) (lf 29138736029715) (lf 29138736029715)) (lf 12953460905) (lf 121510599237843) (lf 3522845)) (node (node (lf 720660063086346376) (lf 16913358972) (lf 720660063086346376) (lf 720660063086346376)) (lf 16980025501) (lf 121510733455517) (lf 3244363)) (node (lf 88521223381137) (lf 8412634141899923931268) (lf 1876169) (lf 3375481)))) (node (node (node (node (lf 1089541) (lf 3342721) (lf 1089541) (lf 1089541)) (lf 88255274414894044026257412) (lf 8486466157489772093634) (lf 13429788191944845393964)) (node (node (lf 1155085) (lf 1597475) (lf 1155085) (lf 1155085)) (lf 1450157) (lf 7449862223) (lf 1024121)) (node (node (lf 117110136283283) (lf 14362894422) (lf 117110136283283) (lf 117110136283283)) (lf 169328347856916) (lf 972895731106496662) (lf 3309867)) (node (lf 981886983952621714) (lf 12953575599) (lf 14966972575) (lf 3391835))) (node (node (node (lf 13221666949) (lf 98966247473176) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 7969930299079227113608) (lf 16040911055)) (node (node (lf 96216999387271) (lf 117659019165736) (lf 96216999387271) (lf 96216999387271)) (lf 12819243183) (lf 14027448465) (lf 3547567)) (node (node (lf 87421443301511) (lf 15772221512) (lf 87421443301511) (lf 87421443301511)) (lf 104465887019158) (lf 1117012018828214424) (lf 3473719)) (node (lf 122606352326799) (lf 106115624206496) (lf 1603340847750594628) (lf 3375461))) (node (node (node (lf 11208417415) (lf 92369446043676) (lf 11208417415) (lf 11208417415)) (lf 1035927981531652230) (lf 1794255) (lf 2056419)) (node (node (lf 7674638256168252850312) (lf 12080472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215841098488869093392) (lf 14698602707) (lf 3375385)) (node (node (lf 1253401) (lf 126459138850916) (lf 1253401) (lf 1253401)) (lf 16980123835) (lf 6241869853) (lf 3342661)) (node (lf 18143888220177) (lf 55531042021381) (lf 16040911015) (lf 3162479))) (node (node (node (lf 79791760533807327459983364) (lf 100066161770526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 385059) (lf 14027432077) (lf 16980599003)) (node (node (lf 46732801122323) (lf 12885450816) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 990909030104334484) (lf 3522847)) (node (lf 972865490711117960) (lf 1135009372759752860) (lf 139103053717661) (lf 3178833)) (node (lf 725166411895472272) (lf 43435608825863) (lf 2040009) (lf 3473785)))) (node (node (node (node (lf 4630585349) (lf 100065222246416) (lf 4630585349) (lf 4630585349)) (lf 99517413499013) (lf 8486466157489704943750) (lf 16980484269)) (node (node (lf 86321394720901) (lf 15301640227) (lf 86321394720901) (lf 86321394720901)) (lf 1941677) (lf 16040714439) (lf 3162371)) (node (node (lf 99516071190661) (lf 15436636262) (lf 99516071190661) (lf 99516071190661)) (lf 12148170917) (lf 136903762043093) (lf 3211569)) (node (lf 10478164982626875817996) (lf 12819325087) (lf 778321) (lf 3162463))) (node (node (node (lf 2617319431) (lf 13087473688) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 876621) (lf 1958097)) (node (node (lf 927828394321764486) (lf 15771959336) (lf 927828394321764486) (lf 927828394321764486)) (lf 16040452263) (lf 14027399313) (lf 3178761)) (node (node (lf 118207768879239) (lf 125358553464916) (lf 118207768879239) (lf 118207768879239)) (lf 1531963) (lf 104576584825608357357961242) (lf 3244351)) (node (lf 8191210140627843072142) (lf 811075) (lf 1603340847750348836) (lf 3506533))) (node (node (node (lf 1122313) (lf 13087506460) (lf 1122313) (lf 1122313)) (lf 26940786663433) (lf 1053962173398220994) (lf 1859763)) (node (node (lf 3422724115) (lf 105565330604086) (lf 3422724115) (lf 3422724115)) (lf 106114751783057) (lf 1744981) (lf 3490073)) (node (node (lf 153933775577096) (lf 138553766936676) (lf 153933775577096) (lf 153933775577096)) (lf 12953493677) (lf 6241820701) (lf 3375433)) (node (lf 4362346525) (lf 117111747322053) (lf 16711999717) (lf 3309935))) (node (node (node (lf 110510650499207) (lf 109961766567966) (lf 110510650499207) (lf 110510650499207)) (lf 1433773) (lf 15906611405) (lf 8389501021)) (node (node (lf 29138736029701) (lf 117660629778496) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 1540282755446358086) (lf 3309861)) (node (lf 50029725442067) (lf 35738356211743) (lf 1826911) (lf 3375445)) (node (lf 417827) (lf 56630687948871) (lf 893035) (lf 3195259))))) (node (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 98531217821735768159698950) (lf 1958123)) (node (node (lf 92919001325701) (lf 10604077086) (lf 92919001325701) (lf 92919001325701)) (lf 128655344124076) (lf 5436465223) (lf 16846151871)) (node (node (lf 46732801187861) (lf 136352327729216) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 122610110881991) (lf 3424553)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 6375989279) (lf 3539285))) (node (node (node (lf 9463472261) (lf 126453501706256) (lf 9463472261) (lf 9463472261)) (lf 1026919682631049348) (lf 1477224663142154308) (lf 1957999)) (node (node (lf 918828892453707908) (lf 98967321215016) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719375) (lf 1712209) (lf 3293443)) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (lf 170428463505458) (lf 136903762026697) (lf 3391797)) (node (lf 52231030431759) (lf 7084410014100092207262) (lf 1585318752055590944) (lf 3440993))) (node (node (node (lf 9597689991) (lf 126454038577176) (lf 9597689991) (lf 9597689991)) (lf 100617059360903) (lf 876635) (lf 1007715)) (node (node (lf 44531361882121) (lf 12080144436) (lf 44531361882121) (lf 44531361882121)) (lf 1450033) (lf 5704933395) (lf 3293455)) (node (node (lf 118208171532423) (lf 138552693194836) (lf 118208171532423) (lf 118208171532423)) (lf 1564859) (lf 14967070931) (lf 3440961)) (node (lf 35736342749213) (lf 1613893) (lf 56631493189671) (lf 3506535))) (node (node (node (lf 40134925950983) (lf 126454307012636) (lf 40134925950983) (lf 40134925950983)) (lf 1333091880732508168) (lf 6241755205) (lf 2040024)) (node (node (lf 7748434236364146507923) (lf 117659958689846) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751766673) (lf 1531270608053633044) (lf 3391773)) (node (node (lf 119307817394327) (lf 16643981419) (lf 119307817394327) (lf 119307817394327)) (lf 16980123805) (lf 68725718556701) (lf 3539273)) (node (lf 88521357598865) (lf 117111747289221) (lf 16711999689) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3178881) (lf 1597575) (lf 1597575)) (lf 55528894275589) (lf 127008023109831) (lf 68726792429645)) (node (node (lf 110512261243017) (lf 12080021539) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 6375989319) (lf 16779034814)) (node (node (lf 99516071190675) (lf 14227767363) (lf 99516071190675) (lf 99516071190675)) (lf 29140480991253) (lf 122609976533143) (lf 3162411)) (node (lf 120407060603027) (lf 106115691372703) (lf 14967070879) (lf 3490135))) (node (node (node (lf 11074117765) (lf 86871619387416) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 1477224663142137864) (lf 1958095)) (node (node (lf 9961593105863934074886) (lf 13087604776) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228243471) (lf 5436416017) (lf 3449251)) (node (node (lf 87421443301523) (lf 125357748158536) (lf 87421443301523) (lf 87421443301523)) (lf 105015642841255) (lf 1117012018962530504) (lf 3522869)) (node (lf 10551960982613844549646) (lf 12953575601) (lf 1053968771944571074) (lf 3539297))) (node (node (node (lf 10134610055) (lf 138548666662936) (lf 10134610055) (lf 10134610055)) (lf 819750800968704134) (lf 1794253) (lf 811059)) (node (node (lf 6493974569610265067656) (lf 117659824472116) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 14430150867) (lf 3391763)) (node (node (lf 7895918115861830975622) (lf 15772336214) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12819325083) (lf 1810525) (lf 3195205)) (node (lf 2214846489) (lf 46734143692805) (lf 1612345298024710182) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 792726454291169416) (lf 7315496973) (lf 8255135803)) (node (node (lf 46730922074131) (lf 15772074038) (lf 46730922074131) (lf 46730922074131)) (lf 11879653521) (lf 990910679573217476) (lf 3359007)) (node (node (lf 972865490711134356) (lf 138555109113976) (lf 972865490711134356) (lf 972865490711134356)) (lf 16979959965) (lf 139103053766813) (lf 3260747)) (node (lf 106113677893785) (lf 1630279) (lf 1876137) (lf 3408249)))) (node (node (node (node (lf 872488965) (lf 83572547584016) (lf 872488965) (lf 872488965)) (lf 99517413531813) (lf 7896134315035445444742) (lf 16980484325)) (node (node (lf 15944059559941) (lf 13422362659) (lf 15944059559941) (lf 15944059559941)) (lf 1417381) (lf 14966989007) (lf 1024065)) (node (node (lf 86321931657349) (lf 15301640259) (lf 86321931657349) (lf 86321931657349)) (lf 1387137825643986964) (lf 999917878962077846) (lf 3326251)) (node (lf 1286173) (lf 12953575583) (lf 1004422578034032798) (lf 3490139))) (node (node (node (lf 13221798021) (lf 100065759117336) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 647245) (lf 16040911023)) (node (node (lf 96217938927759) (lf 125355600674856) (lf 96217938927759) (lf 96217938927759)) (lf 16040468655) (lf 14027432137) (lf 3383707)) (node (node (lf 100615985504407) (lf 136352864600136) (lf 100615985504407) (lf 100615985504407)) (lf 100617260679318) (lf 1794139) (lf 3506487)) (node (lf 122606218076311) (lf 565315) (lf 1603340847750594596) (lf 3391845))) (node (node (node (lf 13355901063) (lf 98966515908636) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 1925327) (lf 2056403)) (node (node (lf 7674638256168252833928) (lf 15772057652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11215908654132681342992) (lf 14430134419) (lf 3408153)) (node (node (lf 1261025489527668744) (lf 15301697636) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12550840477) (lf 68725718605853) (lf 3211591)) (node (lf 35736342732825) (lf 97926090784102505085681668) (lf 131407143297191) (lf 3211631))) (node (node (node (lf 79791760605864921497911300) (lf 105563719991326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 483375) (lf 14832738501) (lf 2056411)) (node (node (lf 15944596496389) (lf 13087801408) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 990910679573102740) (lf 3178789)) (node (lf 17044376608787) (lf 1564735) (lf 139103053652125) (lf 3211601)) (node (lf 864779649745649816) (lf 56630687899719) (lf 2039977) (lf 3506553)))) (node (node (node (node (lf 2483134469) (lf 109960827043856) (lf 2483134469) (lf 2483134469)) (lf 125906229502117) (lf 1646665) (lf 15906480301)) (node (node (lf 112709673787525) (lf 15435874339) (lf 112709673787525) (lf 112709673787525)) (lf 15906218125) (lf 13893165199) (lf 3187075)) (node (node (lf 117108257235077) (lf 876611) (lf 117108257235077) (lf 117108257235077)) (lf 99517749035156) (lf 119311441764505) (lf 3244337)) (node (lf 10478164982626875768844) (lf 105015642808479) (lf 778273) (lf 3277151))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (lf 96218610196615) (lf 647235) (lf 1958065)) (node (node (lf 927837190414786694) (lf 136350717116456) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819226767) (lf 941365585509941392) (lf 3178765)) (node (node (lf 118209782161559) (lf 126458065109076) (lf 118209782161559) (lf 118209782161559)) (lf 4228341787) (lf 14967087323) (lf 3309887)) (node (lf 8191210140077751713934) (lf 1614019) (lf 15906676901) (lf 3539301))) (node (node (node (lf 22541129293831) (lf 109961632350236) (lf 22541129293831) (lf 22541129293831)) (lf 26940786647049) (lf 1679437) (lf 1728691)) (node (node (lf 5570207763) (lf 12214362166) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 51132995624981) (lf 3522841)) (node (node (lf 1261025489527668744) (lf 15435915366) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12953493661) (lf 8389369933) (lf 3408201)) (node (lf 2214797329) (lf 112713432342661) (lf 15504023753) (lf 3342703))) (node (node (node (lf 92919001325703) (lf 116558836432926) (lf 92919001325703) (lf 92919001325703)) (lf 1532077) (lf 14832738445) (lf 1711436586065690716)) (node (node (lf 46730922074117) (lf 125357211287616) (lf 46730922074117) (lf 46730922074117)) (lf 3959840787) (lf 188022797295698) (lf 3211559)) (node (lf 32437673615379) (lf 34638576148511) (lf 6376087639) (lf 3391829)) (node (lf 811043) (lf 56630151012359) (lf 909419) (lf 3219847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13f2338c6030ce1 0x160c27e497187ee 0xc0419a497387fa 0x25de26184fe92eb) (w 0xe2e1c58395050d 0x140a4bcc8070f6d 0x25ee36a86b70f12 0x25fe2c2897d82ba)) (q (w 0xc524c0c5850a05 0x14424c1c2f50202 0x20343c449858b22 0x140c4c4c75d130f) (w 0x26361fb842b1317 0x263e2e7864f0651 0x1ac435987c50e6e 0x8c4281878d0f1e))) (q (q (w 0x203439846b187ee 0xc9c4c9c6d51323 0x265608082f502b2 0x2fa402c8071009) (w 0x195c34540bf8586 0x185c01a83ec932f 0x19d434184ef09e2 0x261c36a499989a2)) (q (w 0x13fa4cec4ff1337 0xbd4193499f8ca2 0x268e33986829343 0x144a4d2c4c309c9) (w 0xf8c27941398272 0x3e418a49a78252 0x236a4d5c6511353 0xe4c14349ad9346)))) (q (q (q (w 0x16ac2e443898712 0x232c29388cc8727 0x14b449549af91b2 0x14a44a249b18a56) (w 0x21024d9c9b1126e 0x26cc426883f0a4e 0x1b9e40386e6936b 0x1df24dbc12109e1)) (q (w 0x1ba24dcc789101a 0xc440cf87290fe6 0x1ca631882c48623 0x268a4ddc2870716) (w 0x242447f89bd8c2e 0x1adc3f18652937f 0x27061cb868e8fc7 0x1f843c649c38b26))) (q (q (w 0x264439249c58f8a 0x2726315868c938f 0x221444586730722 0xe8c19c49cb90ea) (w 0x273e32685ba939b 0x1dfa4e8c3a30669 0x27563d289d3900e 0x20fc42285f11099)) (q (w 0x27663d185a693af 0x22ac47c85f311fd 0x23e429488fa8be7 0x1eae3d687aa93b7) (w 0x27763568727062d 0x1ba44efc7f30f01 0x169a4f0c19f09d2 0x278e27589d593aa))))) (q (q (q (q (w 0x1d124f2c1ef10a1 0xb8c14349e79322 0x27a630d89a285c7 0xc924f5c3dd09ed) (w 0xbd418b49ed8e62 0x2364090894493df 0x1ace35986ea93e3 0x112438a87a10ee1)) (q (w 0x18c414346eb84f6 0x199c49b49f38c0e 0x27de206801293eb 0x1ba4357878109d5) (w 0xed20ccc55d0332 0x1c5a357c1e9072e 0x13c2374c27b0d56 0x193c2dd4717899e))) (q (q (w 0x4e62c981388f03 0x1c9a4fcc57509e1 0x249400949fb900e 0x1e143d6872c924b) (w 0xbd4273831713fb 0x148c296895093ff 0x24dc292892c9403 0x1f843c14a019402)) (q (w 0x16ec2738a038f76 0xe6e1cd8286940b 0x281e18c865109d1 0x213a504c7ad0f09) (w 0xf044fb4a0b8ab6 0x1fc63f987f093ef 0x1f02506c9d30fdd 0x28463da8a0f901a)))) (q (q (q (w 0x173a509c65f066d 0x19442734a159422 0x1c5638a827a942f 0x63e26c818f0a99) (w 0x5d226cc2ed0769 0x4a50cc1ef0232 0x158c0cf487b90f6 0x28763f988089437)) (q (w 0x5d24f5c57313d5 0x194418a4117822e 0x28860e9882e943f 0x1e9c3b0c7f30ec1) (w 0x2896339868a9447 0x1a8a513c071102d 0x143898a298fd6 0x28b61b582869457))) (q (q (w 0x28b2383c7f30e0d 0x28a43b64a2d86b2 0x992514c449000a 0xbd41894a2f804a) (w 0x28ce3f5876c9463 0x1d7a51ac301063d 0xc9251bc77f100e 0xdbc1434a3985ea)) (q (w 0x8242dd4a3b86b6 0x1aa635586a8947b 0x1da2355c30501cd 0x1afe22486bf0ff6) (w 0x1edc271864d0b69 0x1e3a356c6ad0efe 0x1ede39b877f8f5a 0xa1a51fc20904c1)))))) (q (q (q (q (q (w 0x19d43304a41860e 0x157408384e49487 0x23fc1e688f8948b 0x29263db8502948f) (w 0x23ea525c6770b2d 0x19e41434a4d8d2e 0x29463db8328949f 0x1d92529c2f50a06)) (q (w 0x1ad436f4a558f5a 0xed41b183888dbf 0xf342714a5783ca 0x296e07d885694b3) (w 0x12404c9df1011 0x27b2351c6a50d46 0x1b5c0af46a58d6e 0xc5c32884e493bf))) (q (q (w 0x2976036815c93db 0x234252fc0730855 0x1f7a530c8cb079a 0xf344714a638dd2) (w 0x1cc42f4a6591d2 0x290419a4a6790aa 0x12bc40d4a698492 0x1c3635a870c94d7)) (q (w 0x1cba39cc6b50e71 0x28ac13d46b58d6a 0x1c4e389827a8e5f 0xa1a3b6c76d0891) (w 0xd5c1434a2b86a2 0x241442d835786d2 0x163c0c6854c94db 0x201c36b418d8cee)))) (q (q (q (w 0x25e43af47278e4e 0x29c64bc870494df 0x1d8a539c101062d 0x29d636d87638fc2) (w 0x206252dc10114b5 0x216a53bc07300de 0x57253cc1e103b2 0x274c36b4a7b9326)) (q (w 0x1a7c34e800494fb 0x21b42ae84e48d3b 0x1c263f087088d3f 0x15f43484a7f8db6) (w 0x5644cd85009503 0x29442804a838986 0x2a1e1c8868c950b 0x293a544c6b514e5))) (q (q (w 0x29f40ac4a4f8c16 0x29f42724a8b89ca 0x7e40fe8a72951b 0x25fe0e7897e94e7) (w 0xcaa36cc7f30db1 0x19cc34647f386fa 0x2a463938316951f 0xbd41944a9382be)) (q (w 0x2a5e039815c952b 0x99254cc0fd02bd 0x1cc41944a9b8412 0x1cc4be46b78d6e) (w 0x2a7653a815c8e63 0x21c254fc2f30669 0x2a6a550c87d00e6 0xc243304aa380e6))))) (q (q (q (q (w 0x62c0734aa589a6 0x20343814aa78226 0x2aae26785129553 0xcb619687b70a01) (w 0x28aa3dbc75d084d 0xa5c1b94a2b86ba 0x2abe3868260955b 0x1ed2558c4cf09e5)) (q (w 0x4dc19a4ab3901a 0xc5c32785b6956b 0x2ae615d80c0956f 0x2aee280864d0b91) (w 0x2af61da82dd1455 0x269255fc0fb10b1 0x2b0e07d8ac18ace 0x55a562c65d0b85))) (q (q (w 0xb7c1da4ac79336 0x2b2e05b80d49593 0x1baa566c56709c9 0x55a567c17902f6) (w 0x1c0a74ad194fa 0xa5c1124ad38012 0x18dc1434ad595a6 0x2b6614a83b495af)) (q (w 0x1ee251bca37085d 0x50c49247b9943a 0x139256dc055143b 0x207a56ec9771372) (w 0x28aa56fc07300da 0x1f1a570c36112da 0xd8c1434ae38f5a 0x2a340ab4ae586a6)))) (q (q (q (w 0x1d3e3ff874e951b 0x1d92573c9c50a01 0x29d40ab476595c6 0x16419b4ae3885a) (w 0x19342e74ae980ae 0x2bb64c4842a95d7 0xfdc4d289b90a01 0xac18f4aef8986)) (q (w 0x173a578c11d02ea 0x1e3c32787ad0f8e 0x41c2b38a068f1f 0xed41c68ae4940f) (w 0x2bcc16f8ae495e7 0x2bde16f8a2a95eb 0xcb6280878f0659 0x1e3e27488090cfd))) (q (q (w 0x1ef2404c5f51269 0x280c2da4af98f5a 0x2bee2f588e89407 0x1f023e2c7e10f89) (w 0x17d449547c19552 0x2bf60548ace9553 0xcca57fc3ef0bb1 0x2c061c8868d0baa)) (q (w 0x281e3c1872b140d 0x5ba581c7e10f75 0x13da582c1730052 0xd1c5564b078a9e) (w 0xacc1da4aad863e 0xd7451583891613 0xb7405b82c49617 0xd745158b0b0712))))))) (q (q (q (q (q (q (w 0x193c39683189617 0x1eec3c28a3d0f5a 0x159c08387e109c6 0x1e1610483cd140e) (w 0x1fb23ddcaeb0a01 0xcca586c503130e 0xf1c2dd4b0f8722 0xcc402a824e9623)) (q (w 0x2acc3c4424f8572 0xfdc1e685010b76 0x48427947898b56 0x176432a868c9567) (w 0x2b261c58ac89627 0x2aca58ac62b0d15 0x1aa40024b17899e 0x2c6611889628d53))) (q (q (w 0xcca58dc071085d 0x28aa58ec38d1612 0x174258fc3b5071a 0x2cc06a4b2187ee) (w 0x2c9631582509647 0xdca1cdc3a10735 0x88418f4b278502 0x2cae313868c9653)) (q (w 0x1a34596c2bd0665 0xcda597c6730742 0x2cc618089750572 0xc7a599c5ab0b95) (w 0x1c0a94b35852e 0x1d2c3a441538012 0x2cde15983388e93 0x173a59cc39b12e9)))) (q (q (q (w 0x2cf61fb8b3b8b56 0x28b259fc39112e9 0x1a325a0c301165e 0xf841124b43949e) (w 0x2d1e18f84f3168b 0x13aa57ccaf90db9 0xe241da4b4995a2 0x2d3602a83329697)) (q (w 0xa1a5a7c2b7149d 0x2b325a8c36506aa 0xa041ba4b53820e 0x1964346437584fa) (w 0xe3459b83b496ab 0x2b762618adc966f 0x2d425abc9890859 0xb42794b5985be))) (q (q (w 0x1bd63a586f496b7 0x1a443478631149d 0x1124519875096bb 0x4dc4e84a3387b2) (w 0x2c7a5b0c30116bf 0x19542e14af795ee 0xa1c1ce868e96c7 0xf344ae4b65949e)) (q (w 0xa641124b679272 0x129405f4299805e 0x2ae60288ab8817f 0x105220ec3c10839) (w 0xf0420c44158782 0x16be1e285ae8833 0x136a20bc3c1082d 0xefc1f544db8786))))) (q (q (q (q (w 0xfb61df83ec87d7 0x189220dc3c10835 0x147c58b46258c0a 0x18562fe8614962f) (w 0x8ea309c5fd0c25 0x7ec11c423b83f6 0xf6e1db83da8473 0x100a1ecc3b707b1)) (q (w 0xee420344038772 0x10161dc8404880f 0x18a2108c1f90421 0xedc1eb46298bfe) (w 0x16b630085ac87af 0x852109c1f90425 0x11644cc421583f2 0x2c2e0f58b0a9333))) (q (q (w 0x12353c6a70009 0x1ae402240058d42 0x11635d80448d43 0x38235cc6cd01c1) (w 0x1b4407046bb8d9e 0x1b36387827a81c3 0xa4a13dc71104f5 0x1da422442938e32)) (q (w 0x1b463b584488d9f 0x1122387c76f0891 0x1dcc22447118ee2 0x1c663c9853c8893) (w 0x14f23b4c7950a79 0x1ec42d6453d8f2e 0x16b63d985ac8ed7 0x194a3b7c7e50ca5)))) (q (q (q (w 0x1f9c32947718fd2 0x1dce40086708ca7 0x19c23c9c7fd0ce1 0x203437746719006) (w 0x1ae640686b88ddf 0x1aea38cc80d0e31 0x201c14946bb900e 0x1da640387688527)) (q (w 0x1b223b7c8070edd 0x1eb436e46c98fc2 0x1bce3d686f28dbb 0x14f2350c7ad0d41) (w 0x1d2c376453d8f5a 0x1b2e3a586ca8ddb 0x382022c74b0089 0x1fec3ce40e18e96))) (q (q (w 0x1e563fd87d48e97 0x1b3a366c7fb0d99 0x1ffc37c46cf8ff6 0x1e5e3ff87cc8df3) (w 0x9ea002c7ff0009 0x1ffc368427b8ffe 0x1dae3ff876a8da3 0x1bea3c9c7ff0f25)) (q (w 0x1fac3a846fb8fd6 0x1d663f587588ea3 0x1c3a390c7db0e41 0x1e84363470f8fb6) (w 0x1b963d086e48d8f 0x1a9a3a9c7a10ea5 0x1e8438846a78f42 0x1d063a187408e23)))))) (q (q (q (q (q (w 0x1c8a361c7430d85 0x114c00947238e86 0xf0e1e1801288a7 0x4a1dfc3bf0025) (w 0xf040094743912a 0xf161e280128783 0x4a226c44d0025 0x22bc009445988b2)) (q (w 0x1e8648c80128f3b 0x4a3d6c90d0025 0x23dc00947b19222 0x1f3649480128f67) (w 0x4a3eac9150025 0x247400947db91c2 0x1f9641e80128fc3 0x4a3f3c8c90025))) (q (q (w 0x4422e401390ba 0x2e005845c8023 0x16b2007c00f08b9 0x7fc3b5445d83fe) (w 0x1dae53483388b5b 0x2ada3f4c44f1331 0x279c1d647eb8412 0x1ff610485bc8ff7)) (q (w 0x1e0610487810625 0xc7c59a802b0449 0x27ec4bc87808fff 0x3c00889248f03) (w 0xefa400c9690016 0x2492401c13b0262 0xc9a403c13b0262 0x1ce4193480d86fa)))) (q (q (q (w 0x19e459a8372907b 0xc1418f485d8cb2 0xe6c19a48958436 0x23261e384f2915f) (w 0x17f414684690dd5 0xe9a470c5b70b76 0x19cc512868f0582 0x132c1fc86a291ef)) (q (w 0xc7a486c4ff0a06 0xdf447149118432 0x2bf40d7491590fa 0x24660d780ab0356) (w 0x1a3c3488295169d 0x24762c98397076a 0x24a63958b030b6d 0x2d445ac83950769))) (q (q (w 0xad415f80ce9333 0x29a63a683d693cf 0x2ade26384c51451 0x13aa57ec0fb09d5) (w 0x3ec5a44a7d94fa 0x285c18a4b4f8aba 0x199a50bc9fb13a6 0x8cc3974b598a3a)) (q (w 0x19cc3474b69845a 0xb9c16e828696d7 0x2db632b851485cf 0x2cca5b7c0f702bd) (w 0x15f43454b718462 0x7e41304b738c4e 0x1b7c0ae4b7583f6 0x2de6077815896ef))))) (q (q (q (q (w 0x57403480630d51 0xbf41934b7b96f2 0x5241c7833496fb 0x22245c0c30116ff) (w 0x15442714b8391e2 0x2e1e2c98b6a970b 0x2e261c8839710e9 0x12845c5c58d1001)) (q (w 0xc9a5c6ca8f16d6 0x26442728b8f8ca2 0x56436b86d513a6 0x164c1cb8b6a9723) (w 0x11ee23d80a69727 0x2e562068115077d 0x16d42db820b07ad 0x2e660748158972f))) (q (q (w 0x5625cdc1290f65 0x8c42e74b9d81d6 0x15d409384f0973f 0x2e8e20489849743) (w 0x1eca5d2c0eb0d4d 0x2e9e005800f0022 0x2ea60fd81fd0651 0x2eae03983cd085d)) (q (w 0x2c8a5d6c22f0651 0x2e0442c407d80fa 0x572591c1d914f2 0x16dc44e4baf80c6) (w 0x21425d8c1f903fe 0x2c8e0ec81cf1646 0xd7c43680fb02b1 0x2ed628d84f09767)))) (q (q (q (w 0x133c42d88f9024e 0x28760a58a1c976f 0x2ee61dd83b709c5 0x2eba5ddc0e902bd) (w 0xe8c5b54bbd8dbe 0x2f065c0888a977f 0xb5c30a87970e39 0x2f1614684631787)) (q (w 0x2f1e36787cb0c29 0xf5c151806904c9 0x1f44391875305ae 0x16cc23486150fa6) (w 0x17f45e345b3851a 0x2f1e10082648e47 0x2f2616b86cd0e35 0x1dd25e5c0230b79))) (q (q (w 0x2e5a5e6c4b10d9e 0x1ddc3a786d1077a 0xa3430a474f8962 0xf5c35487548eef) (w 0x28925cbc3b70046 0x2f464758bcf8c56 0x1ce40ae825d0651 0xedc52f4bd38dbe)) (q (w 0x18042db4bd58772 0x198431585ae97af 0x133c3398a250602 0x2f6647d890511ba) (w 0x189c3158b711201 0xd745ae4bdb944a 0x1f325efc39117bb 0xcaa5f0c14b0286)))))))) (q (q (q (q (q (q (q (w 0xc925f1c2a50546 0x7e41324be5854a 0x29642584be783f6 0xf4c3564be9898a) (w 0x2a5c2584beb8c1e 0x21da3bac6cf0eea 0x2f444794bed8b26 0x2fc65c089ca97df)) (q (w 0x2fce2db825f02b9 0x2fc44848bbf10ed 0xa8c5994bf597de 0xbec5e94bf78552) (w 0x2f6c4844bf99792 0x1a407f815e97b7 0x2ff65f18bf897f7 0x19942db8b030fe9))) (q (q (w 0xbfc35d4bff8b56 0x1426380ef02fe 0x5fe16b8bc90e3a 0x139427583d3156d) (w 0xd845d942ff9772 0x2ece3fc86df0d77 0xbfc5d980fb14d9 0x2ee45fd817f0542)) (q (w 0x1b7c5d787ef13a6 0x2f7c476417f8ff2 0x5fc33242ff9206 0x3bc514417f85fe) (w 0x2ee427184e507a6 0x1b7c4e98bfb175e 0x5fa514c7f90fde 0x9e4470417f8afa)))) (q (q (q (w 0xbec5dc825f1452 0x25e40ae864f0ca2 0x1fbc36f8bd313a6 0x238213cc6650ff2) (w 0x28a44bc83bb0c9a 0x9c414586650fde 0x9e417f817f04e6 0xd84449417f8afa)) (q (w 0x9645ff4271914a 0x18a421d8b330eee 0x1fb45078bf70b16 0x12542e442598cca) (w 0x1e5412c848f04f3 0x1c7438d87970e96 0x1fb45078bf705ae 0xb5a12cc5ab0cca))) (q (q (w 0x162c3cf872117c6 0x2f8a17fc7f90e72 0x162e33287f90e72 0xbfc2c5844717f1) (w 0x2ff217fc6650ff2 0x1fe439c82ff0886 0x9c412c8bf50cca 0x193c5e942598afa)) (q (w 0x1fe43f789790b6e 0xa2c5ff8bf50cca 0x9662be8259051a 0x21b217fcbd91211) (w 0x3ac221c36106be 0x9c416b871d000a 0x162e5ef8bee888f 0x574034844717ee))))) (q (q (q (q (w 0x1b7c5078baf02b2 0x111e33287f90fda 0x162a38dcbdf11bd 0x111c146828b17fe) (w 0x16da17fc2ff0e36 0x1cc12f85bb0b66 0x2f4c4bc815d0c9e 0x1fe43f786df0e1a)) (q (w 0x161c0bf82ff0cca 0x9c42cf82590b02 0x5fe34c86950afa 0x9663328b770ff1) (w 0x1fbc33242ff80da 0x162e3fc8664888f 0x16ce36e87f70cc9 0x5fe2cf82ff02fd))) (q (q (w 0x19cc1d185930d1d 0x242443b88dd0b3f 0x1c861af8b228e37 0x2fdc2d38bc517e5) (w 0x1b7c4bc8a0f0f56 0x1fe43f787ed0fee 0x2fd43a5c5ab0cca 0x272a3cbc71b0e42)) (q (w 0x1c843cb874b0b26 0x1c6c39082ff0e36 0x24241b68a7885ff 0x16da390c1d90886) (w 0x2f8c12f864f178a 0x1b7c39c815d17a6 0x1e5e3158a8e8e97 0xf5a3cfc5931115)))) (q (q (q (w 0x118c3bb49cb88c2 0x1f3c3aa89cb0b7a 0x1d2a514c6a30d52 0x1fe43f789790e42) (w 0x29b634c86950cca 0x9d613a8bc51761 0x16d2591c3410709 0x29745364bb18b56)) (q (w 0x1b7c3d587210b4e 0xbfc33287f90fee 0x6b217fc6950d32 0x11042468383030e) (w 0xf3416b84b104e6 0xe0e5e286ad08c2 0x61c220843b17d1 0x9dc15282a7035a))) (q (q (w 0x1b8438f87790706 0x3bc07d86a30e7a 0x2ee45fd8baf02b2 0x1cc132427793a6) (w 0xa2c5ff8a290476 0x1438f86ff05ae 0x2f2a1c1cbc50d46 0x1c643ba471f8416)) (q (w 0x16f4323860108c2 0x6a412f848d0b6e 0xe0c06f80db02ba 0x2f140ac871f175e) (w 0x11145ea874e81b7 0x36c21f891f0872 0xa9c0d740db978a 0x9dc06d81a9854a)))))) (q (q (q (q (q (w 0x29543d585a704ea 0x1b7c38686f512f2 0x1fe43f787ed0fee 0x12c206dc1cf0cca) (w 0x237213ac4410876 0xa9e479827786c2 0x99438487f50cc9 0x1b40e782588707)) (q (w 0x1b43a540db81b6 0x25e43d5815d0b4e 0x1fe43f787f70dbe 0xbfc0e780db0cca) (w 0x36e34c869502fe 0x5fe233846d0b79 0x1e6c07780eb0ad1 0xbfe3b6870f0d46))) (q (q (w 0xcca21cc28d1785 0x133c5da443b8602 0x1ddc37487d2887f 0xd8448144458bfa) (w 0x2e5a38fc96b08cf 0xbec194472189c2 0x36a3a5cbc90e7b 0x2edc47d474f8b46)) (q (w 0xa9c5f8871a8eeb 0x247e23685b48f37 0x1e7c514c62b0d21 0x189c5b84a6d92ca) (w 0xe5c53686911767 0x962536c88b0f3e 0x110c3ba425f84be 0x153c2a885550eeb)))) (q (q (q (w 0x15642b08774976b 0x1a40318bb505fe 0x153c0ae815900e6 0x1c6c1b08bc085ff) (w 0x1d443cc8568976b 0x138439083d701d6 0x6a421c85bc8ad3 0x1fe43f786f512f2)) (q (w 0x24e421f89468873 0x15a421c86648f33 0x1b421b8441176a 0xbfc039806900c6) (w 0x1c7c2d9815d02b2 0x2e2419a42ff854e 0xbfa21cc3010e36 0x16ea17fc59904be))) (q (q (w 0x193c17e80730e42 0x1b7c5e9815d02b2 0x1fbc4bc817f177a 0x97c17f86650ff2) (w 0x23d206dc0db0e9e 0x9c406d892706c2 0x97e26784f481b7 0x1a0a138c59310e9)) (q (w 0x1a6406d42ff8c1a 0x15a6039842c81b7 0x10b2390c5fd17ad 0x1cc0af474f8952) (w 0x239421f88e2976b 0x2ede257842e887f 0x99206dc69501b5 0x3c3d04bbd8042))))) (q (q (q (q (w 0x25725e0c00b0022 0x23fc5e1c69506c2 0x1a4a06dc0db0d32 0xf1c12f4bc58c56) (w 0x82c03482689797 0x2f5e36e815897a7 0x13c42778b950a29 0x23e4267851b134e)) (q (w 0xd844794b9591f6 0x97a5cacb9512ea 0x1ecc47d88f907c6 0x1e640a5814306c2) (w 0x2e6c47d443f887e 0x2f6609487cc9737 0x52c5cd8361128e 0x2e5421f80e3054e))) (q (q (w 0x1c24133443f80e6 0xccc0ae82290db6 0xdb442d4b958602 0x110c5f4c9091737) (w 0x2fc652a87f697df 0x2fce4828b411211 0x2fd638586dd02b9 0x2b825f9c69517e5)) (q (w 0x10fe21f8bf9871a 0x2fcc21f8bf91729 0x1a5415386950a9e 0x1dd221fc69901b6) (w 0x13c23bac15d00e6 0x2e56267851b1732 0x57c21780e91795 0x2e5447c80730952)))) (q (q (q (w 0x240c47d86a30eda 0x1e625cacbaf11ea 0x1b7c5cc879986c2 0x249a5ccc6650ff2) (w 0xd844a34bcb86c2 0x2e540398b9897e7 0x1fdc3fc86df14aa 0x12a42034bf98cca)) (q (w 0x1e641e3842f0856 0x99c074823104be 0x1d5c5f98bf902be 0x2e745ca8bcb000a) (w 0x1a543ba85550ac2 0x29545d78b7517a6 0x1fe43fb86df0e1a 0x153c06d843f0cca))) (q (q (w 0xdb448440db8d32 0x155616f8286887f 0x36c2ad855d17dd 0x2fa206dc5a30d32) (w 0x24145d345618d2a 0x16442c689e90eeb 0x24245168631144a 0x1e6634c89050d2a)) (q (w 0x19943fc86df02b1 0x2e5634a8b9896eb 0x57a5ccc301161d 0x1cc12c4ba78b66) (w 0x1e663cc8b951797 0xddc1cd8b9111b9 0xdac5168631151e 0x242421f885b01f6))))))) (q (q (q (q (q (q (w 0x36c34c8695120a 0x242221fc79901b7 0x1aea5cac6990d2a 0x1e7c4e046bb8b66) (w 0x1a5435d49c19116 0x10fe21f87990d77 0x15823ccc6950885 0x7643cc81d903c2)) (q (w 0x1b0c3bd443f887e 0x1dee232809b0962 0x2fce2fe86010b69 0x15ac512862f0ee9) (w 0x146c5d1877497f3 0x23e426785710ad6 0x2ff634c8b9511f6 0x146c288843109e5))) (q (q (w 0xd844a38939099e 0x13cc23b857a8863 0x133c28d81971803 0xd844a389390886) (w 0x56407484310a7e 0x2ff433287f90dbe 0x18bc51244318d2a 0x942601c59117fb)) (q (w 0x10ec445814b165e 0x17141808b810872 0xa9e3cd82a71712 0x10c621f8bcb0861) (w 0x10e633287c50fe9 0x10ee38d8bed17b6 0x10c221fc6311459 0xd8453640db81b6)))) (q (q (q (w 0x1c6e33287ed141e 0x36a3cdc0fb0885 0x10ea06dc4310d76 0x36c0e781e10d2a) (w 0x1a5438d82a68863 0x36c0e781e104ae 0x441e040db8862 0x36c34c88fe854f)) (q (w 0x1c443e886128863 0x101c3ac876c8877 0x36c5e184308d77 0x10c621f8a2481b7) (w 0x10fe16482cd0e29 0x36c38dc69911f9 0x2c00787d48feb 0x2d72536c94f0022))) (q (q (w 0xd844a94b2f8716 0x36c3fa86951787 0x36c34b890681b7 0x45459a8b468feb) (w 0x14525a3c9a7060a 0x10d25edc40d0296 0x12440084b707ba 0x2e8c28885150b1a)) (q (w 0x1a3a602c40d099e 0x301e339836b0736 0x1a0a604c4cf0a31 0x200430d864508e6) (w 0x1a342c68591056a 0x19cc5168631144a 0x2512605c96f12d2 0x15bc4004c0d879a))))) (q (q (q (q (w 0x1fd46054c0f8aee 0x17ea3fac0db12a2 0xc045878a2b0492 0x176458c4c0b92d2) (w 0x19541bb824f0656 0x93e12b868b0d22 0x93c3158b7112c5 0x1b4428c87d70c52)) (q (w 0x10bc21683cb07de 0x2644507876317c6 0x161c0ae86d50db6 0x1cc49189670b02) (w 0x18ac2fd424f8afa 0x93c44483970d22 0x24dc4ad84cf0b3a 0x15f412b8c0b11e2))) (q (q (w 0x57453a8baa849f 0x256c12789450b3a 0x1aea127c93700e6 0x10b4118822f0796) (w 0x1c243b18267085e 0x16042c3815d0db6 0x1f04133458780e6 0x258c1188b710d77)) (q (w 0x161a53ac6270c56 0x1a441cb88890b3a 0x248c4b3824f14ea 0x23c449b807312b6) (w 0x25442be82571816 0x21aa127c0db0fea 0x19fa2c3c56306be 0xa3414585b70c8e)))) (q (q (q (w 0x1b4258cc80512f2 0xdfc38e81ab0306 0x12ac58c8bc905ae 0x6a42d384af0952) (w 0x1b5436c86ef0f4e 0x2cba0c1c15d0dae 0x22242c981a986ba 0x259c45185870306)) (q (w 0x256c1d4892312d2 0x302c478893700e6 0xe2c5a1418384ae 0x176216bc2e905be) (w 0x195433b8801081e 0x25a4597868b0c3e 0x13bc606842a8ddf 0x2c4c283865707de))) (q (q (w 0x11e423e838b0d1a 0x16342c888010c3e 0x129c4b186450dde 0x99c2d382290462) (w 0x1b6438487630f4e 0x25a453a82d70db6 0x256c0c1858702ba 0x302c478893700e6)) (q (w 0xd844b7418384ae 0x36c4a8824f0306 0xf4421541838fea 0x16ec5388264849f) (w 0x9922c3c5ab0462 0x15f40d4461f8462 0x25a40d446ef92d2 0x29ee53d832a94eb)))))) (q (q (q (q (q (w 0x1bbe3fa80db0ddd 0x12dc21a80290ffd 0x143c56d880107be 0x2c3c2c685910a12) (w 0xa61808bdf167e 0x16ac5b884910b9d 0xe0439744918462 0xca419582fb05fa)) (q (w 0x2b6e1bb8a7a8e5f 0x814130828d0b6d 0x1ce438689790e5e 0x194a397c7c90f86) (w 0x19ac2a981810a7a 0x1b444b782fd099a 0x19143ab861b000a 0x173c24886270806))) (q (q (w 0x259c451872f16e2 0x8c42d5845f1246 0xbc42f189630303 0x1a4031806d1052) (w 0x1a8229ec4b7083e 0x82c0c080ad07fe 0x1c341338265058e 0x8c424887c90f8e)) (q (w 0x18a41028a62815b 0x2dc413282fb0702 0x283c38483290656 0x8c436a86db1322) (w 0x258c0ae80ad0303 0x200425b853d0bc6 0x16342c985911112 0x95c01488f114ea)))) (q (q (q (w 0x25444ad89671146 0x60c20f87f501b6 0x12dc40040298dde 0xd7c48340ad8966) (w 0xa40ec81e110d6 0xe845ae402981b6 0x24e206dc35706d2 0x24d447c8697180e)) (q (w 0x28b21ffc0730307 0x24e433385091662 0x24d41ff88f90d2e 0x5244e843ff80e6) (w 0x13cc23b83ec8a7b 0x2408a865389e2 0x8c43978b708d43 0x189c31589310b56))) (q (q (w 0x242c4998897144a 0x95c55086971272 0x1cc471806300d2 0x28941608b648ddf) (w 0x24e43fac36b16d6 0x24d449786ef0d2e 0x2e7400246ef80e6 0x1cdc20186dd0eae)) (q (w 0x1cbc19585cf0922 0x178449885ab0462 0x1a5c49c8ba114ce 0x1a412b84cf0a3a) (w 0x242c499889700c6 0xdb45334a6380e6 0x299a53ac55d14cf 0x24e453a8b9101f6))))) (q (q (q (q (w 0x2454531892b0d2e 0x1cc47182571542 0xa41ff86ef0b26 0xffe03988f9125e) (w 0x14f2377c6971271 0x19cc33049158602 0x178428285af14c7 0x60c34b89390cce)) (q (w 0x23e449a88e30602 0x299e34b89468307 0x2be40af4a75980e 0x21b44b680da9543) (w 0x28943038c0681b7 0x250c53a40db81b6 0x1a5c06d4a7596b2 0x36e53a83cd169e))) (q (q (w 0x2564603869712b9 0x15c0a640db81b6 0x147435085130a22 0x10c44794a75899e) (w 0xa406d88ef0d2e 0x2de45fd86a281b7 0x36c0c14af9975e 0x10aa06dc02907fe)) (q (w 0x4a43b184f3078e 0xfbc0ae83c10db6 0x1a842898511028e 0x28d20c1c4cf0a3a) (w 0x1b6c0918709178e 0x50c114815d0f66 0xc044ba83330296 0x3a459a839a96f3)))) (q (q (q (w 0xc04482855b1692 0x2e4460389089723 0x2d3c42d8b79120a 0x23745ac88fb148e) (w 0x36e01483ff01b6 0x16bc4ba86870cc1 0x199c2f085050a12 0x141433046878602)) (q (w 0x1a1c333860b0c12 0x2c1f645058602 0x1a1e27884f308ee 0x216434b836d11e5) (w 0x2d644728a65169e 0xa406d850511ba 0x60c49840db87fe 0x1a441bb832b0462))) (q (q (w 0x14442f084190c5e 0x5541908a75028e 0x144c0ae86d51322 0x24fa5bcc4cf0a3a) (w 0xcac1188b918bc2 0xdf40ae86d51322 0x2e8639c87c8973b 0x299a5e3c3a516b9)) (q (w 0x2e7443f89430fea 0x29d25bcc02916f2 0x2de447c88fb0306 0xc841ff802902aa) (w 0x2dac377418381b6 0x24c41188a7b06ee 0x13145c24a758bc2 0x12a4255871116f3))))))))) (q (q (q (q (q (q (q (q (w 0x1d8c1338bab087e 0x1b5c36d89d30e12 0x2e161bc815d079a 0x2dde5f98b770f7d) (w 0x7e42c385e1113d 0x246c31385cc973b 0x1d742f08691141e 0x2e141dc83bd17aa)) (q (w 0xf341bb8b77173a 0x1a9635287028b9b 0x16ea2e6c5cd14f5 0x7e40ff8be714e2) (w 0x25944b0843094e3 0x173411886970bc2 0x2b6c5b5443194ea 0x25522e6c69712ba))) (q (q (w 0x173453ac2310bc2 0x2d72218c0290862 0x2b6c5a7885b06d2 0x17362f0890086d3) (w 0x10c452383690462 0x36c1ff80290306 0xda62c9887e8307 0x10c6267851d09e1)) (q (w 0xeac5bbcbf504cd 0x2fee2c9887c973b 0x220a5cecb9d14f5 0x2e42605c37d0b26) (w 0xa45ce823116b2 0x283c2488180973b 0x2e745ac88fa981b 0x2e7606d83ff0052)))) (q (q (q (w 0x29ea608c593110d 0x164c43c4c1386fa 0xf345388b8490f3 0x30563848264970b) (w 0x169a5c2cb8514f5 0x2ada60bc5590956 0x12a45a484e301fe 0x10bc60b8c198b42)) (q (w 0x1b644e987630f4e 0x8bc0ae86d70db6 0x21e41e68a71170a 0x21e62be8bfb1822) (w 0x10ba538c5e11261 0x2f5460b8bf31832 0x1d8c3d38a71079a 0x8c411789d312f2))) (q (q (w 0x1b5c36d86d903f6 0x21e41be815d14f6 0x29d453d46d98afa 0x1b6601486d91816) (w 0x10bc24381810b99 0x57436d87630856 0x291c481889317da 0x2e7436c88ff11f2)) (q (w 0xffc01480db0306 0x8c435d85ce81b7 0xb0451541838b56 0xffe0f58b0b157a) (w 0x1a2a2aac2e90aa9 0x6a42e6c6070c16 0x1b5235dc0db0353 0x2dec17e86d98d6e))))) (q (q (q (q (w 0x100c3ab875b000a 0x18c39784910b9e 0x100e11885ab00d2 0x1cbe0ae8c0d0da9) (w 0x2fec28288e30806 0x24cc4858aa91262 0x100e2f0892f112e 0x2ce243cc50511c9)) (q (w 0xd7c1ae885910d2 0x29d603983cd169e 0x21e453a850511d1 0x21e6333850916b2) (w 0x250449f872f06d1 0xe2a1b4c93d1132 0x196418f472f86d6 0x1a3410080e914eb))) (q (q (w 0xe2c2c386311692 0x219c43482870ab6 0xd7c1a8835d0886 0x2c2e03983cd169e) (w 0x1ba41f987df0c51 0x193c14585cf0b96 0x1c24194826504ce 0xe041bf8991141e)) (q (w 0x57453d86d50db6 0x255411885931106 0xda45858957113a 0x2d64201807310f2) (w 0x1aec01480db0bc2 0xda62ad88f281b7 0x1d2a201c7a50b4d 0x283c1338b710552)))) (q (q (q (w 0x1d9c3ae87390e1a 0x8c410285a51756 0xf340ef81e10b0e 0x245446e42a980e6) (w 0x224c2f089010552 0x73c0f088771206 0x161e4bc85b48553 0x23fc47c82a911f5)) (q (w 0x207a154cb5903c2 0x1aee49a887d07fe 0x70448e835f10a1 0x36c15481cf03b2) (w 0x103415340db8052 0x133c4d342a78812 0x16be30485ae8553 0x10d2304c11509e5))) (q (q (w 0x12e604283df0972 0x1ba62ae836d10b1 0x36e01485f501b5 0x254a3a5c6310d19) (w 0x15c44d148798d2e 0x2b5445749158c36 0x24761808a35166a 0x2c2e17080b701a5)) (q (w 0x2dee31883a50d19 0x2e1606d887911f9 0x28b25cec63b0d19 0x8c4609888116f6) (w 0x2e143398b4111ce 0x7844a785e11296 0x36c47e892d00e6 0x1a5c47e4b858052)))))) (q (q (q (q (q (w 0xa42fa8b8497ab 0x247408a814e970b 0x2cfc58781b300aa 0x2bdc333853117be) (w 0x253c12b81550602 0x36c0148b850bea 0x2fce1af8862923b 0x7645f94bfb8ac6)) (q (w 0x1b7c5dd831e97e7 0x169c00387af044a 0x208c4dd84af04a6 0xed45fd83ff036a) (w 0x2cbc2be83510aaa 0x18c4346865906ba 0x2b6c4a782571456 0x1cc2f0894b0462))) (q (q (w 0x239c5f985f5125a 0x36c0148b85123a 0x12140c0815c87ff 0x19dc1ff88810b2e) (w 0x28ac59786310d1a 0x239c1188adb06ba 0x24b44a58073123a 0x226c4a785f50bc2)) (q (w 0x2e145f98949129a 0x14c2014c02901b6 0xa45e141818bea 0x2eda014cb8501b6) (w 0xfcc13c40db80de 0xffe30785b484f3 0x11e41f6491d8796 0x2b6e31485c89377)))) (q (q (q (w 0x2e163de8a0909c5 0xc925dbc37d035d 0xca25ddc37b046a 0x1c543538bc3846e) (w 0x122c24385c897e7 0x2fee3eb86288917 0x219a605c23d0665 0x16342884c0d8b56)) (q (w 0x84614782109823 0x199a609c49d0831 0x9c0534c178a4a 0x302013c0d301aa) (w 0x5d2027c4a3009e 0x1a0a251c089023a 0x19343c74c198c2e 0x2824274478f8c8e))) (q (q (w 0x16d432487bd09d3 0x5ba3c7c78f0cfe 0x18ac16b4c1b827e 0x307e35a8318983b) (w 0x2d42610c13f0a25 0x942611ca8f0c62 0x309602c82bd0bae 0x284e09f8a130a29)) (q (w 0x144c613c49b0831 0x5bc02481749853 0x25c45b985c89857 0xf8c5a24c2d87ee) (w 0x1a743a683d8968b 0x2fe05f869287b3 0xc7c617cb350449 0x2fe32c80be9863))))) (q (q (q (q (w 0x25c2619c2e90d5d 0x41c56e4aeb95d6 0x25c44dc8a58986b 0x2cb61608b2c986f) (w 0x25d261cc4cf0a29 0x308a5a6c301169a 0x1240684c3b8722 0x14240fa804f029e)) (q (w 0x1cbc6114c3d8366 0x30fe25386448e5f 0x140a57ec3cd15f9 0x2d545874c4187ee) (w 0x311612486371887 0x1c8a623c05504a1 0x24343b6428f851e 0x140c4e285c89893))) (q (q (w 0x1a4415b8ae49897 0x293a15bca57072e 0xe6c348868f165a 0x313e01780ce989b) (w 0x19645968b25161d 0x2aea592c68f0d22 0x10b255dc987141e 0x15f44bb4c518eba)) (q (w 0x48e0918b2898a7 0x13aa62ac14b1871 0x6dc0d04c57879a 0x26443f641b78366) (w 0x316e17a831498b3 0xc545ebcbd70e59 0x317e07c81d718bb 0x3186277803509e1)))) (q (q (q (w 0x5625a7c1d9169d 0x7642ae8a7d94fa 0x21c08b4c6381f6 0x319e2ad8bb898cb) (w 0x562634c5310ccd 0x7840ac4c6b81f2 0x246c5cf88ac98db 0xef41dc85e10bee)) (q (w 0xee42804c6f8f8a 0x27f418a4c718776 0x41c63aca4518e7 0x31e6318869098ef) (w 0x261c63dc7ed0cc9 0x4941f184f698fb 0x133c28f813898ff 0x320e08383149903))) (q (q (w 0x1992642c695124d 0x25e42234bf197e2 0x32260478170990f 0x2e7a31ac6350bb1) (w 0x1c5a645c3bd0772 0xd2c0c847178a3e 0x32361f084f28697 0x323e31785950d21)) (q (w 0x1e42063c0c70ef5 0x2abc3df477b907a 0x2abe3398b7a907b 0x1452648c6b50f7d) (w 0x144a649c5130936 0x3ec5414c958a3a 0x79c045816c9507 0x13c423b84f2992f))))))) (q (q (q (q (q (q (w 0x300660084f09933 0x261264dc52b0ccd 0x18bc348440f881e 0x144402b8512930b) (w 0x20ec52f890a993b 0x295433385250a42 0xee44568c8b0f8e 0x178448d85f7076e)) (q (w 0x147464e4c8b91be 0x15428a4c9f899e 0x328e037815c9943 0x244c6388c6f0f19) (w 0x27e246fc8df1916 0x133c28f8c6f8236 0x322e32b8c9c98e3 0x43c18284d701cd))) (q (q (w 0xad432240e78266 0x329e2698c8c994b 0x1a42506ca0d0cc9 0x327224cc4970932) (w 0x23c3ff4c9d89aa 0x32ae05080d69953 0x18bc5474cad8976 0x3e40ec8c5c995f)) (q (w 0x17ea659c2f51963 0x106428845fb84ae 0x15ec22a853f196b 0x12643224cb79932) (w 0x237c64289229973 0x32ee1ca874a990b 0x1a6447a867316a2 0x321446f89231242)))) (q (q (q (w 0x3216339874a91bf 0x144a38bc1210e2d 0x30ec4934cbd89aa 0x248434c869511ea) (w 0x444653492191be 0x32fe1568628994f 0xe8c4e886590d1d 0x24842f589229983)) (q (w 0x16d42a782fe9987 0x249c3398bb905ff 0xedc64d890f18ce 0x2ee63da877d077a) (w 0x1402187c30f0edd 0xeec1dc8bb9130e 0x330c48b89211246 0x319e1c883389773))) (q (q (w 0x244c4908c171245 0x48418f49139772 0x12c0268a129243 0x86c087831e9427) (w 0x32a665481709773 0x562661c3a30675 0x267c1944cc58202 0x2c00887b0998f)) (q (w 0x1ec2664c943001e 0xb8a665c10f023a 0x96c21542e385b2 0xc7a666cb3d07ee) (w 0x2882667c301024e 0x4243544a2183c2 0x443f24cd181ea 0x334e425800b001e))))) (q (q (q (q (w 0x335626981150d55 0xc9a66bc39b151d 0x261c4c88cd9933e 0xa741a3828699b7) (w 0x70c6354cdd8d06 0x304626a8c1099bf 0x3386047852902e9 0x84a311c6230b85)) (q (w 0x1c4c35386fb175a 0x10c28042138e2a 0x1fb439c89870652 0x1dfc4bb4ce38ff2) (w 0x339e4d08ce58e6e 0x2ca410c80291119 0x226c0a581430e86 0x1e22674c301146a))) (q (q (w 0x271428147898986 0x2ca2675c3f7167a 0x22845a04ced823a 0x33bc34b88a499df) (w 0x2b9e57385ce99e3 0x33ce0398bf517cd 0x2b5459281b3163d 0x28ac15980550662)) (q (w 0x2b5627c8a351142 0x225a58fca7f17cd 0x25fa2f8c5f119e6 0x17c25f3c07307ee) (w 0x1d0c0a0886f0386 0x5546748ad50442 0xd7c429805504ae 0x17c651a8cf11126)))) (q (q (q (w 0x21be45085091899 0x159c56e857d1649 0x226c437866695ab 0x1d0c094889915aa) (w 0x214c2f880e901c6 0x2294180835f06ba 0x95c678889319de 0xc0458780550662)) (q (w 0x302a2f8ccf11126 0x17c44468a2b071a 0xc044508cf11126 0x1cc58f815e8be3) (w 0x17dc44685f5112e 0x214c55681d701d2 0x228451583571126 0x25d41808b3119de))) (q (q (w 0x59c57b45f18be2 0x199c34b8893167e 0x20c467788a51142 0xfdc2e745f18be2) (w 0x2aca3a1c1ff03f6 0x4fc28a48538a56 0x2446094891090df 0x228a154c51b0551)) (q (w 0x16ea2f8c5f10d2a 0x7fc0fc8ad5879a 0x2c7e34c889283ff 0x17c62f88cef1149) (w 0x22924d3c529134d 0x28342724b258d2a 0x33a6036815e9817 0x31ea677ca1302e5)))))) (q (q (q (q (q (w 0x197c18f4c7b9322 0x199462c832899e3 0x294652884fe99e7 0x17d444f8743112d) (w 0x1cd43e287438bc2 0x22440fe81fb0652 0x17ac01441fb8be2 0x17dc4468c171062)) (q (w 0x32320fdc1fb1136 0x2c7a2f8c4cf0a36 0x22360fd88a306c2 0xca244fc6271501) (w 0x2c7e3e48a818e72 0x2c92646c55b1349 0x7ee0fd88a3111a 0x28aa446c4d3168d))) (q (q (w 0x1362564c35d1592 0x1fc0b64b258722 0x7e41894b478276 0x7f40fd888f13f6) (w 0x33de1f084f499eb 0x1d0e67a87c30e85 0xcca67ac6951146 0x1ad41894cf9860e)) (q (w 0x14ba67dc6650ff2 0x23e0b7816d011e 0x223c0fc81fd0625 0x27ec2234cfd83f6) (w 0x1ccc4fd8312888f 0x223c0fc81fd1752 0x30ec44941f983f6 0x33d445288a10d32)))) (q (q (q (w 0x1d0c45181f91122 0x7f660b883083f3 0x223a3a1cb591131 0x1ad40fe81fb14e6) (w 0x227444b81ff0f7e 0x7e444d85eb0bea 0x7e60fc889b0e86 0x33f20fdc0e91191)) (q (w 0x7e60fc88a3088e 0x1c920fec11f1801 0x244c41d41ff8d6e 0x11761de845c8e87) (w 0x13a1dec3bd0b59 0x133c64a404f8372 0x16b60908cca8373 0x1fa2418c529194d))) (q (q (w 0x19cc42e47e98ad6 0x21760e68bb69077 0x2bd2447c51b1809 0xc145dc489183de) (w 0x1a8626986a09127 0x31122b2c56517d5 0x59c61e48978742 0x15442ac84489133)) (q (w 0x22762d58a3c9137 0x22860fc80f71749 0x228e56f8a27107d 0x139a452cc871139) (w 0x1e043f7430f861e 0x285c3f748c98cca 0xbd454049138cca 0x1a941304a278462))))) (q (q (q (q (w 0x2dc41188bf70562 0x1ade35b87028d4b 0x1dc2539c23105ea 0x1a9c1eb866b098e) (w 0x7421084690eee 0x1efc2dd85b711c2 0x994130803f144e 0x1b343a987cb14e6)) (q (w 0x124419088df0e2a 0x1a942d582310b9e 0x2dc42ff820905ea 0x13343b8475383f2) (w 0x2adc3b844cd8cde 0x1c8c3a8866d07ae 0x1d460fc84690eda 0x1dc434e84c514d1))) (q (q (w 0x1d4c3a8866f099a 0x16dc2108469051a 0x237c51387bf0b76 0x2dc42ff84910642) (w 0x173c132803f04c2 0x12460fc85ab0462 0xc5a266c7d90c51 0x18c132466f841e)) (q (w 0x7e41ec47518466 0x13944fe831a87b3 0x21da534c6830a9e 0x24142be85850fea) (w 0x2a062d7866094e7 0x1d8c5818ccd0b75 0x29643be8783141e 0x66256fc5ab0986)))) (q (q (q (w 0x5f453c80db0136 0x1f2c3e9869d0d86 0x82c10287230c2a 0x16d4231848707f6) (w 0x2c0c5d58a5f0b76 0x2bf407d87830ec6 0x2b7c47e8c171072 0x216c33d88f50a9e)) (q (w 0x23e42fb88ab06da 0x291c2f089010b56 0x17ac47f88fb0bea 0x18344d1417d83f2) (w 0x2bf43c18b030b6a 0x2b7c47e8c171072 0x291c0be855d0b56 0x22ac1b6885b11f6))) (q (q (w 0x23fc2f089010bee 0x5f62fa88f90bd6 0x25f20cccb5911f9 0xfdc1b68a7914e6) (w 0x1784480817d0332 0x22ac2fa88f900e6 0x5f464d88390bee 0x26444c38cc682fb)) (q (w 0x139c668889a8333 0x1402231c1f914b2 0x29ce1fb86c38996 0x2e9618b8c910b75) (w 0x5644cdc99b12ed 0xdc2e083ec9753 0x2ede0908ab31932 0xac3ff807f0785)))))))) (q (q (q (q (q (q (q (w 0xfdc2e44bb98cbe 0x2f125f5c5ab0b93 0x25645e04bc58ce6 0x23cc5b0888a9783) (w 0xc9a602c8db109e 0x140261dc66518b2 0x2c7c59e4c3d87ee 0x311626a8518963f)) (q (w 0x42a62cc2fd0651 0x321e0fc869d0da6 0x1fb210ac28b0429 0x25da64ac6650332) (w 0x30bc4904c7d98fa 0x90465b4c2f8242 0x116c0a9826f1456 0x5c460081e90766))) (q (q (w 0x21c003817518c2 0x8641af83610602 0x244432f89a70242 0x329e15e868c934f) (w 0x329c51586070d19 0x21c1d883b304de 0x329e48882190cb2 0x28ac17182bd04dd)) (q (w 0xe5c26c4cb78c0e 0x5b4488830102a6 0x21c4d3851f194e 0x15ec27a41538242) (w 0x113422c83bf134f 0x331e176826e994f 0x25a2665c3ed09e9 0x25a45644ccd8d2a)))) (q (q (q (w 0x33f64b68ac899eb 0xd842958cf50d2a 0x33345704cf582ce 0xecc137823f1456) (w 0x197c653807f02da 0x484449821b063e 0xd7c1b0852b02a6 0x12fc322489399ea)) (q (w 0x28ac22884570c0a 0x7cc1d9826f047e 0x329c03f816d196e 0x48418f865f060a) (w 0xd441b0852902a6 0xec43464cb786be 0x13d42698bb902da 0x114422d83ed0af6))) (q (q (w 0x14a4090860b0c0e 0x105267fc35f06c2 0xb0c02d85d3093a 0x195c1e1823f0d1a) (w 0x18cc20a805a893b 0x14fc66544158586 0x1a442e9c597089e 0x8fc20a82c50176)) (q (w 0x14a424e8ca70bca 0x28ac1af83610a3e 0xd440a98cff05c6 0xec40f48893196e) (w 0x2ee0908cf502da 0x64422785451995 0x2ec20ac4d319aa 0x54c090816d03d2))))) (q (q (q (q (w 0x33d41af83510a52 0x2ee465340bb9126 0xfb44d3449d8242 0x12745a584148a8b) (w 0xb8c05d816b00fe 0x33d44498cb719fe 0xd741b0835106be 0x2ee29481530242)) (q (w 0x105622584550a89 0x1a3c26886390b2d 0x174a24ec6610d1a 0x196c24e4415882a) (w 0xd845ee84150cae 0x9ba20aca2b06be 0x133c24e4545847e 0x17e45db86570cb6))) (q (q (w 0xec464d8969050e 0x484136817503d2 0x2ec18e835106ba 0xb8c2a28286893b) (w 0x3004653845b00fe 0xc7c2a2c65f060a 0xd841a8835f093a 0x2ec0a9812106ba)) (q (w 0xd441af8544893b 0x48418f835d06c2 0x329a2a2c0bb02a6 0x25b420a45d38786) (w 0x54c09e85f90d2a 0x86c24e8361063a 0x5c40ba83b103d2 0x2ec090854504da)))) (q (q (q (w 0x174c2fc86a084db 0x86c1b0835f04da 0x4840a980bb0a8a 0x17643038ad68177) (w 0x9b61228b0e82a7 0x105608a88950d41 0x127602a80590a2d 0x1516024804d0a2d)) (q (w 0x10122e9c58909fd 0x7340ae46398eb6 0x22560fc8ace9127 0x23824d3c1f916d1) (w 0x7e434e48e183f2 0x160fc80048d3b 0x1aa255bc1f9156d 0x7e435146a983f2))) (q (q (w 0x1a9e0fc86a68d47 0x246238ac1f90e29 0x7e4389491983f2 0x1b360fc86cc8e27) (w 0x243213dc1f904f5 0x7e4375490d83f2 0x10fe0fc843e8dd7 0x2be2567c1f91791)) (q (w 0x7e45cb4ad783f2 0x11160fc844495f3 0x31225a5c1f917e5 0x7e46684b6983f2) (w 0x7e60fc8212972f 0x2542109c53f0b2d 0x210a5dbc84d0a3e 0x2ede5db851d0a56)))))) (q (q (q (q (q (w 0x2ee649d85251081 0x8e635387010471 0x1f62380c6a70e29 0x2edc5dc4bc98d46) (w 0x82445a4bb98cc6 0x12bc4154bf39292 0x2e5c2244c499272 0x32de2348614994f)) (q (w 0x1dc35ec69d0d79 0x249403f817280ef 0x1122632cc65100e 0xfc42134ccb8d52) (w 0x193c2e54cd18952 0x1fb439c8a0f0652 0x82418b4cf58ff2 0x340632c868299ff))) (q (q (w 0x340e08080f910c1 0x396072854b0325 0x152e32f813f0669 0x2ea2555c13f1555) (w 0xa041b84d05839a 0x15fc3b64d0784fa 0x8f45204d098b06 0x1a4a520c339066a)) (q (w 0xf246654d0b8736 0x47c29484f69a1b 0x8a457f4d0f87c6 0x1ad44e989ec95ff) (w 0x27b633287f90fde 0x9a2688cc7b1341 0x1d642024d138412 0x4fc19b4d158eda)))) (q (q (q (w 0x17341cb85969a2f 0x5d22e6c45b08ae 0x28e268cc17301c6 0x8c41954d1b8462) (w 0x347e0e5815c9a3b 0x1a32690c10102b5 0xebe1d786070c16 0x32d664f84cf1969)) (q (w 0x3252691c64f0b91 0x8c41334d258462 0xccc62383349a4f 0x20f641e85b6988f) (w 0x2cf4694c9c512e1 0x14b44a189350986 0x2b7a695c6671936 0xfdc3984d2d879a))) (q (q (w 0x34be1418ae08e63 0x18e2698c3f7084d 0x182c34146398d52 0x4440b74d338c0a) (w 0x4cc08881709a6b 0x34e634c89689a6f 0xebc69dc6991209 0x34fe2f089691a7b)) (q (w 0x140269dcd3b12d1 0x261c3fc8739171e 0x2c4427a4b8f8fda 0x1bae1bd86ea9623) (w 0x269a699cd3312d9 0x22726a0c2f705f2 0xfdc5754d43879a 0x1d635e807495d7))))) (q (q (q (q (w 0x34ca35ec4010f75 0x253a3ddc54f0ab6 0xe9c118859315d6 0xebc142828311de) (w 0x261c69f89610afa 0x305c2cb4d33941e 0x1a3422d84570746 0x3516303860b0d16)) (q (w 0x8c42c98d2b129d 0xa146a288ef074e 0x25643468d3f12c2 0x15f414183af0bd6) (w 0xa0e303860b0d16 0x165c104850511ad 0x34cc38383a304d2 0x116c22b87450e8e))) (q (q (w 0xeb40398959058e 0xebc48282c703c2 0xa0c425428586ee 0x17ac346868b050a) (w 0x241469c86070c16 0x202469c4283875e 0xa0e1d789050506 0x22f469e85f712d1)) (q (w 0xddc34642838506 0x2d22142c6070c16 0xa403988d70202 0xe9e4ac83cd03c2) (w 0x9a21d7c13f0671 0x164650470780e6 0x261c5078aea8e8f 0x34ae02c84189943)))) (q (q (q (w 0x34ce51f87c11665 0x1df44c38a0f1859 0x24d43dd84c314b2 0x326c296894f1286) (w 0x199c2d5860b182e 0x182c2e6868c985b 0x350a2e6c4f90c0e 0xa43af88d712f2)) (q (w 0x191445e84a71756 0x147449a89430bee 0x212c2e6894f0bea 0x18143038667185a) (w 0x17844b085b10506 0x17342f589588b9b 0x24d626184e28b9b 0x109a5d5c101142d))) (q (q (w 0x22f2537c5b514de 0x19444b84c2d8bee 0x1f1c39c877f064a 0x23bc1188b3d0f92) (w 0xddc2be85970746 0x181c305868d0d16 0x2024616845b08ae 0x25844a785eb12b2)) (q (w 0x305c425445b8bc2 0x13e440487bb074e 0x250c2e68905185a 0xe9e2f5845b16b2) (w 0x2c1a03cc07902e5 0x1736074845b878e 0x10623ddc2090625 0x764635480980a6))))))) (q (q (q (q (q (q (w 0x1b7c4b6836710d2 0x34bc46b86650ff2 0x139a434c3a712d2 0xe9c6664943879a) (w 0x182c543486990d2 0x21a4482460b8c0e 0x8442da484b9096 0x3b466542118b76)) (q (w 0x21a617b83128b6b 0x173a482c75507b5 0x1a9c21f494f934e 0x814166826892db) (w 0xc240a08aa6950f 0xf542dd4aa789a6 0x100459d4b078416 0x1a644254c2d8466))) (q (q (w 0x244a425c3a712d2 0x8bc35149138202 0xe3c1da4c6b8e26 0x34e6038842c999b) (w 0x34f62c2899f1019 0x34ba69dc3a71a75 0x8dc35e4d2f8d2a 0xaac15885ca9a7f)) (q (w 0xe9c69789689a8b 0x351e043826e9a5f 0x2562697cd2f1a75 0xc4c4b082090bb6) (w 0xbd439c86b51a36 0x34ec30588ef0b16 0x25a469788d7050a 0x9ba2c5c8bd074e)))) (q (q (q (w 0x28e418982290402 0x19943fc87390d6a 0xbd42fc84bf0116 0x162c30588ef0c8a) (w 0x34ec1428d2f11ae 0x181422b84510c0e 0x212c1d389690506 0xa163e786148507)) (q (w 0x273a113c5ef044d 0x114652c83a7879a 0x274c64186511489 0x42435144578d6a) (w 0xfc02182668b17 0x123c2804605880a 0x1aa420085008c0f 0xf4c48f84e28c17))) (q (q (w 0x22f64c389769097 0x2dc462c85ff1995 0xd845cd48d78462 0x247e2ad890891df) (w 0x99413482a30475 0x258602a8b0e92b3 0x130c272859b16e9 0x166e33287ef13a6)) (q (w 0x15824b4c04304c9 0x31f434c859b01f6 0x31f42cd80fb0f32 0x9ec39d83848ac3) (w 0x273e1cb8bc48f33 0x1f8a51cc35f10a9 0x8541324b9b8ce2 0x18e437e82311a4e))))) (q (q (q (q (w 0x8541334bc58d4e 0xac41c2421584ca 0x7421083d89a4f 0x34ee34a88c09a5f) (w 0x236a6a4c2090635 0x1a6446283670d2a 0x158463e859b14b6 0x1584080859a8ac3)) (q (w 0x83418d456198fa 0x35361418b389a97 0xf626a7c0810f99 0x34bc1fb8231145e) (w 0xf3c1f88cca945f 0x20d41b0884e9a5f 0x354e1c883349aa3 0xa1a6aacb3f11e5))) (q (q (w 0xa0c19a8387071a 0x2ef600c8bbc9aaf 0x180e30186010fc5 0x1c4a4acc6ff12b1) (w 0x80c18d4d598596 0x32e06580749ab7 0x2312464c3cd1191 0x1c4422e4be997d2)) (q (w 0x2e6a22ec3f107ee 0x2e6e1f8845d0e22 0x357642c836711b9 0xe6a66bc28319ad) (w 0xb3c6ac439b8506 0x1d0c06582669ab3 0x357e34085c28197 0x3586084820713dd)))) (q (q (q (w 0x2dc2058c2af0161 0xd043f142af8c52 0x23526b1c3250683 0xcfc0ce471f8e3e) (w 0x3246ac82fb064a 0x18e45e2823100ea 0x13841ec843708d6 0x1c4a064c7430d46)) (q (w 0xd9c42b43d9840a 0x23a45df8882978b 0x9426b3c9bd1acb 0x18c4315833b00a2) (w 0x14634786910cb2 0x34be1e483f91a5d 0x35a643e8bbf11c5 0x30f469785db12bd))) (q (q (w 0x130c2f68d690a02 0x6f26b4c57d0e86 0x14609b83a300a2 0x25a6280803f12d1) (w 0x2f426b5cbcf1109 0x1a8c6168d6b177e 0x15f43c083d31a12 0x82439087ed141e)) (q (w 0x161433287ef12f2 0x2f4607a81090e86 0x23cc44581e900a1 0x16146b38909109e) (w 0x15f426184e50a9e 0x153c6b484e29ad7 0x15f42618d671aca 0x222c0f780509acb)))))) (q (q (q (q (q (w 0x242442788f310da 0x3d42c2857f1aca 0x261c2be8d6b020e 0x359e35187ce9acb) (w 0x1446b4c5851115 0x213c479886d03de 0x41c2be8bd11212 0x1fb434c8d651a92)) (q (w 0x1ad43f789d318fa 0x1462b086650ff2 0x172a5e8c39116d5 0x359617c82f7134e) (w 0x19943fc86b518b5 0xca411886389ad7 0x226c27183c90a02 0x2e5c35185831a12))) (q (q (w 0x15843a18d6b01ea 0x1fbc4e9873918fa 0x1fe435a8d61130e 0xbd467187ed0c06) (w 0x14602884c30cca 0x1a3a6b0c55b09c9 0x10142804d6b8722 0x14634a80509adb)) (q (w 0x35be1fc80670855 0x66a6b8c2310ba1 0xfe428043438686 0x43038a331ae7) (w 0x230c5e888c48003 0x28ce09d87cc8c0f 0x2ca459a8b390262 0x213c4ae88f30602)))) (q (q (q (w 0x23b259cc28311b6 0x21ca603c283180e 0x16142be88c3177e 0x20e45b088769aeb) (w 0x1a6413bc27706c2 0x161460285851aea 0x2d860288c7d0ac2 0x1aa4012801d04c9)) (q (w 0x34bc31c4d7598b2 0x176c4b24d778046 0x8526bdc2311af3 0x35fe1178d7d807e) (w 0x141178d7d0a01 0x8c420246f98df2 0x36061bb8b6a9afb 0xa1a1c5c2830715))) (q (q (w 0xa0c1c442878506 0x1dae141876a8713 0x28ea52bc28314ad 0xa0c1ab4a3b8506) (w 0x28ae1418a2a86af 0x2bca572c28315c9 0xa0c57b4af38506 0x2d461418b5095ef)) (q (w 0x2d92516c2831459 0xa0c5a04b658506 0x2af61418abc9683 0x2a457c283115d) (w 0xa0c173400b8506 0x3e141800e85cf 0x1fd2008c2830021 0xa0c16b47f58506))))) (q (q (q (q (w 0x1a1e141868685af 0x1cba597c283165d 0xa0c611472f8506 0x155614185549847) (w 0x3072564c2831591 0xa0c4cc4c1d8506 0x2bd61418af49333 0x3132153c283054d)) (q (w 0xa0c15b4c4d8506 0x22461418890856f 0xb8a66ec28319b9 0xa0c52042e38506) (w 0xa0e1418d0a9483 0x2f8c6ac828b159d 0x35fc30282fb0df6 0x35dc6978ce312d2))) (q (q (w 0x1ce426186f90eae 0x1fb44c387f90e1a 0xbec3f146fb8046 0x342e17d8d6297c7) (w 0x14426186fb0a01 0x1fb44c385610e86 0x160c33d8b610cca 0x119c12b8c7d0afe)) (q (w 0x23144e788d28df7 0x2c8c3f149cf90e6 0x1d5c3ad83bd0e82 0x11741a08b9a877b) (w 0x8ac1de84050792 0x31645be85010c06 0x273c37d800301ba 0x15843a180510986)))) (q (q (q (w 0x261c3fc87390afa 0x19ec5b086650fda 0x31f42bf85830b0a 0xac419240dd84ae) (w 0x35c42e786290c9e 0x2c406543418462 0x76c1a080c90656 0x11841e4846b00ea)) (q (w 0x161436586ed0892 0x321c63e857f0b06 0x1be43628d750fbe 0x1a7437b82150986) (w 0x1fb44c38a0f0d7a 0x15843a1873918b2 0x1c34011823100a2 0x19ec5b086650ff2))) (q (q (w 0x28bc6b8407584ae 0x1af403a843d0bfe 0x1d0c06e823118b2 0x1fe438687390ac2) (w 0x19943f68a0f130e 0x1d612b867b16c2 0x2c662c8bbd0215 0x32611888ef139d)) (q (w 0x1c7c36786d30162 0x1d4271855d0ab2 0x15843a180510986 0x1fe438687390afa) (w 0x2d8433287ef13a6 0x15fc2c185850cf6 0x35d203ac25718fa 0x1c7c000889b0192)))))))))) (q (q (q (q (w 0x1394273855d0ab2 0x1d0c02884c300ea 0x1c3439c857d0ac2 0x261c3f789d30ff2) (w 0x19ec5b086650fda 0x31f42bf85830b0a 0x2f3c4af400184ae 0x634c800080eb)) (q (w 0x222c058c1e91591 0x1a5446d884f1212 0x1614000856100a2 0x25aa064c25718fa) (w 0xe5c51440cb8d2a 0x42e09787cc81bb 0x1f9a097c66d17c5 0xea45ca41db8016))) (q (q (w 0x3012000c0010192 0x3265f48b8916d6 0x161460282770c0d 0x15840288c7d0afa) (w 0x35b210ac69504ae 0x1c52001c00311ae 0xcac1028605054a 0x25a4616850105f6)) (q (w 0xc3518ce3045e 0x15fc68487110eb2 0x1fe438687390b06 0x19943f68a0f130e) (w 0x9de4e788da8007 0x8c46858d270655 0xa9650785ab16e2 0xf4c3a183d50005)))) (q (q (w 0x1fbc4e98a5909c6 0x85400086650986 0x322001c56118fa 0xc2be85850aba) (w 0x158463e80510d2a 0x2fbc13b40c984ae 0x157444d8741054a 0x14426185850b06)) (q (w 0x1a542be85610e86 0x1fb412b8c7d0006 0x32433287f90e72 0x1f6a001c6990002) (w 0x1f32064c00b0022 0x3c3f042158022 0x13bc00b0022 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544990536332386345),(1,544993834867269673),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(19,515044718053547161499015979150),(20,1026920226614485017),(34,15975195640698048151559),(39,122607224676495),(40,6198650992155781668905),(58,139103119958118),(59,178283314408939000453610389508),(60,7969714099905612619911),(62,62871559003799854343397511),(71,614082944839078682571887001748),(86,1117012568382709880),(88,106115020087449),(93,959372835650085017),(95,8191210151072196845702),(99,24483625863555102776827908),(100,8043708269823003770934),(101,16912425067),(109,1477220814515544081),(110,127008492757151),(112,15975249690491451768851),(114,116010960257179),(115,968373436022988947),(133,76168193389470842753155196),(139,7969714102104837128325),(145,1031423832416821381),(151,15237573608719084118071),(156,972895731106177177),(169,8523413684433733386406),(190,1139547607808778304),(191,1603336998922854436),(192,1121515618589900952),(193,31133566412661804285370376),(198,990912328638914717),(199,9224371956933029240979),(204,1860038328989442086),(212,14899749045),(219,67405731727066671241920652),(220,1121518367436087446),(237,65894058146388948185825332),(252,3456759802112509794809503356645026060241616900),(253,972894631593811989),(254,623987674226953477861527462021),(255,169878237888550),(264,881501563282706316697627066372),(265,1004424227301474462),(266,76170370343991457789018236),(275,810742502269427844),(284,252559716987521837668862312452),(285,10847144912193109417990),(295,12101519016052702380037),(300,66522601168904),(303,990910129817288852),(310,1040437629077045417),(312,1004420926617862174),(314,1513259508011958288),(315,1035947774888738918),(316,13208332681420103868489),(317,1769972931565568044),(321,1126030763625996460),(322,1783493629475127340),(323,12483674284),(327,37480722203628425615786021),(329,15385070972624821321740),(332,125355601207437),(339,8043748802220925706372),(340,968391031363379333),(343,906280311418238056168472035369),(347,122058743996573),(363,15973490865),(369,106115355779241),(371,106115355779217),(383,107603733124158732339224644),(391,8458606640825314068308624958464037),(392,227796987340456418969676578828),(406,31133049957879183223218214),(417,85837127659288651670724628),(421,119857371906203),(427,12148129949),(436,1135007167897313334),(442,138550546129052),(449,544958097450631176),(452,106115691282591),(453,12953575596),(457,1612349146651205702),(461,12819292332),(467,13134536690778379984932),(471,968378385771577497),(479,108311694327940),(480,109411205955716),(481,116008275722372),(482,124804368744580),(491,11953868503918762827780),(492,119687567306487366009823269),(493,11953940565911115702276),(501,954875284611965060),(502,1026932878649892996),(511,13134644785966536564804),(513,1873549128207302688),(515,12027736550504854511622),(519,1040450275608510671),(522,7969952816526467080339),(523,963883583378350214),(524,1035941177416278150),(525,1035945575462789254),(526,1035945575865442438),(536,1121517267924459668),(540,2941049),(541,269902968788186869195566759980),(543,14905446628855839596585),(545,106115019800604),(546,37480722140567033904218156),(547,2531449),(548,15053020595190753755202),(550,112709740839044),(552,107606942186586264648097828),(553,113809252466820),(555,1950287892530503709),(556,120406322233476),(557,972894627433259077),(561,462801633332154305006859991991716107689990),(563,139100368494656),(573,887303695062114436),(581,1612345298024800335),(584,59488956659663841706005026728650768388),(588,14027448510),(590,999917878961823879),(593,7969898762884168753285),(604,7969916788280344584325),(614,217710752022574),(620,106115624149152),(621,981902380739747986),(628,15827720793143261036564),(642,9187505492032373579957),(670,118209782366367),(674,999917878961578119),(677,968389931113570457),(682,12953534641),(690,1878069770868924493),(692,12101424440460527869977),(707,1878060425020194884),(709,119989023840511190087385094),(717,4464539955636771954708),(719,139102650818719),(726,815235655193903188),(727,15436906723),(729,2302073),(730,17614096554156082120614521895129235460),(740,13208364209366475923529),(742,972894623742074901),(745,1540281106178916383),(760,1031442526463664276),(761,864746108868886568),(765,1117019166727536681),(769,227056332455986),(770,807226369888206533188024401961),(772,7969952822025031950483),(773,1012738319093439253098075930628),(777,1639370194458083372),(778,1639378441399271468),(783,10920936392636995239944),(785,8449626711987856973988),(786,1135037413527748780),(788,201218077605934),(794,1040455772629680294),(796,252563344724350999821138575364),(809,68916741670855888258367620),(823,11363649242107861958661),(824,1819522427433730106),(835,564566552341255224669725327508),(846,1751936540138848260),(847,102767992528886346759684116),(848,8412688192242479177875),(849,1787965337157812228),(850,886396201694677381888801579044),(851,1823994134176776196),(852,1842008532686258180),(853,7748447747163028619411),(854,15385071001765033975876),(855,106114684543129),(856,3800452665382795665449),(857,3514653),(858,3547445),(859,163281168121894),(860,15237379927543069704211),(861,7379566923722537549840),(863,9924825742699498405954),(865,188022327394323),(867,3318031),(868,3481873),(870,1751958533056086060),(871,14352044320389790793794),(872,14499618272979467206722),(876,154485075099686),(878,3514649),(879,3547417),(882,3318043),(883,3416349),(884,9334872255941258682422),(885,17614096554156082120668585983862038572),(886,3547421),(887,138551887462465),(889,3514655),(890,3547423),(896,262463237744553761983627837444),(899,10920801280799883427865),(900,3481897),(902,3547433),(903,14794766178158820032578),(904,14942340130748496445506),(905,1783483730447679532),(906,1819512527466643500),(907,990910129817165977),(908,124826092304153396034289690),(909,117660630065238),(912,195720251220004),(913,37480722203628425615786028),(915,2531609),(916,855780697969049742),(919,16980123829),(920,31133308234815861151760409),(924,3547447),(926,170428262178854),(929,548888),(931,972895731106242695),(932,3547457),(933,16778772655),(935,1477224113386340360),(936,10920936384940078211079),(937,886396201694690895436865437737),(940,3252551),(944,3449161),(945,3481929),(946,2941257),(948,126035018123768025208995866),(949,1040435979809554582),(950,14610298737421724516418),(951,1878068121400131634),(952,1945622115810689074),(953,1801508028924248122),(954,981897982156210240),(955,1639378441399271473),(957,188570405363762),(959,3514711),(960,1878056574514536489),(962,309515538334606165947242061853),(964,3800484190580992712740),(967,940872212773703600151911235604),(969,1769982831532654650),(970,3187055),(971,16980435134),(972,32038895686787773401235486),(973,7121258432159866363925),(974,756685010740740136),(975,1135029716073283614),(976,1026900988382969956),(981,3514721),(982,900800198816596040),(984,954843394345042004),(985,864771401797632064),(987,1855527031841275972),(988,3121509),(989,1387164214124494889),(992,2941225),(994,3481959),(998,1134987379439861884),(1002,963850593599782998),(1005,819735405523927094),(1008,1035908187637710950),(1010,684627416702812184),(1012,1139531116745236680),(1013,107605761626495690282967060),(1016,3449209),(1017,1396151622304055327),(1018,139103120564383),(1021,1400655222401269792),(1022,13134568224770857803817),(1023,8412530547011919970441),(1024,1117012568181407864),(1025,887309742174822532),(1026,3416445),(1027,9150409303414520447096),(1028,1035941177416278159),(1030,1396151622304153631),(1048,1031441426146336915),(1053,1130509071734243476),(1054,32644723813277031559643172),(1061,107606942186589563183054925),(1065,9187437930889862357145),(1070,86441664383096057816621070),(1076,169328750534692),(1079,7969961829224420925593),(1084,138552827101249),(1085,711649014467035166),(1094,7969952817076222886035),(1095,9150553451591300604024),(1096,106115154288793),(1097,1261043631872221192),(1098,2150128559605231334346751075393563),(1099,127006546518191),(1100,37056632180424777868648959363538632844),(1101,15053020596840490975298),(1102,13134545706772720951337),(1103,12751593567),(1104,14942159953224739758086),(1105,900803498021822473),(1106,4464575992129231691817),(1111,100617260728470),(1118,227055460081749),(1124,4464566976134219472937),(1135,1491011),(1136,59152694578462176571797440854736879652),(1143,139100368142364),(1147,9335052405979909374110),(1154,15052993570294320373764),(1158,119998505593084561551015940),(1160,959366238378991749),(1161,544982288719847449),(1162,16980287693),(1164,389300641935232441916208542080817074249745),(1166,13134644785966536564809),(1167,1135012665455452224),(1168,959366238378950809),(1170,1116972980930379896),(1172,1391671665264181284),(1178,1531274456680013892),(1185,12544240880419607224340),(1191,487301963791058876397327476192998517260292),(1196,970634455073768626038872539142),(1200,869295345343062151),(1206,2150098845719447346883892655210500),(1208,12618036868861838114889),(1209,1540287703248683087),(1210,104465887043734),(1211,188022797295701),(1212,3416421),(1213,154487692648518),(1214,3468379737510031597576),(1215,391851652568784904),(1216,188022327394335),(1217,1387155418165714969),(1218,14899863742),(1219,3383639),(1220,2810185),(1221,180875971715142),(1222,3800452665382795771912),(1223,13209264929290070712358),(1224,3383607),(1225,2547993),(1226,3136225745947647541273),(1227,15973728467),(1228,16980123808),(1229,154487692648533),(1230,154487692648530),(1231,188022797295667),(1232,170428463505461),(1233,16980476124),(1234,1531274456680013844),(1235,2150190453584585897409895756611588),(1236,1387137825643929625),(1237,1387154318519672857),(1238,1062970470419103796),(1239,8006697641899207491636),(1240,1121515614495211592),(1241,977365239832674376),(1242,977347095474798616),(1243,8117540287063797440665),(1244,2810197),(1245,1067478469435760772),(1246,16980418780),(1247,990897479460094016),(1248,9298285031266909650974),(1249,137453383458975),(1250,2941271),(1251,2548021),(1252,16779108542),(1253,11953868506667541897220),(1254,100616455315606),(1256,100617260621974),(1257,3416405),(1258,1535779156154515488),(1259,684613120769458200),(1260,1855534729697820704),(1261,8006751703236677795904),(1262,1878030185027371028),(1263,1873515038850056200),(1264,227806659927749071908561387532),(1265,28413151344703301518360596),(1266,7121168378863580069916),(1267,7047444454062500708488),(1268,16980345037),(1269,7969952819276588228756),(1270,4464526443736230821908),(1271,1387138925356941332),(1272,9150274193224595308596),(1273,16040542380),(1274,118760678555720),(1275,968384434159108228),(1276,9335025395928627650708),(1277,3416373),(1278,2793781),(1279,25692699239113973116993556),(1280,977365239832690760),(1281,1535786853340037188),(1282,30528992889958886600376340),(1283,128150748948012475185659933),(1284,3514709),(1285,1134990675222896664),(1286,2793593),(1287,3383655),(1288,2941285),(1289,7969961814377993674887),(1290,1607841698397339686),(1291,1878047778421514260),(1292,7969862734086948462728),(1293,10478313601414578995212),(1294,9150553435095270719608),(1295,169330361147412),(1296,86871619674145),(1297,2892105),(1298,16980492510),(1299,1950115267191676969),(1300,15503966398),(1301,12953493678),(1302,16980025518),(1304,169328482099236),(1305,76169078833186381616939132),(1306,100617461989524),(1307,1535771458297954312),(1308,869294245159436316),(1309,16979968157),(1310,13134536697924198768681),(1311,10920927384338698674214),(1312,855784546058444950),(1313,1139534965237235890),(1314,1531270608053510173),(1315,8412616123095850721344),(1316,170980367065158),(1317,1130526116379476126),(1318,116561118470228),(1319,16845750444),(1320,3468379744108645072934),(1321,3468379737511575330854),(1322,3514697),(1323,106114684543133),(1324,12544240884268099321929),(1325,810733700538114069),(1326,1261030437799796753),(1327,12101392913613734617113),(1328,8412616116498780954676),(1329,139103389237426),(1330,8412616117598292582454),(1331,138552692867137),(1332,626473226449374387265144651796),(1333,810727103200305204),(1334,981902380337037398),(1335,32644723813294625893433412),(1336,136902620266568),(1337,1540287703248609299),(1338,138000857333908),(1339,756683907134595081),(1340,105563585519641),(1341,2287643984012358393864),(1342,3394583752916427022356),(1343,2433305),(1344,1126026365982359730),(1345,3210116313278843166745),(1346,3210102802481504731174),(1347,10920927390935567114248),(1348,15975263202941212065817),(1349,3394583760613008416788),(1350,27808430166941764950327304),(1351,16980492478),(1352,1265540635704983572),(1353,16020111946448387969286152),(1354,170427993727014),(1355,1261048030589878297),(1356,10330415389651463372805),(1357,10920927384338228887560),(1358,180871810457608),(1359,104465886789683),(1360,1607802660835196936),(1361,89464237222577360865640473),(1362,1126024165952250003),(1363,959367336615452819),(1364,136903425425480),(1365,8191327264458348617881),(1366,76169411045732989051043988),(1367,16979976351),(1368,972895731307806868),(1369,7969952822025031950489),(1370,855784546461016217),(1371,262468981064678267941168398340),(1372,113260906135695),(1373,1860047126156468294),(1374,869299193835159697),(1375,6715317451105014849557),(1376,12544348967910376710164),(1377,12544348967910376710169),(1378,1062975419295621284),(1379,1544752266052009992),(1380,12953493664),(1381,62870636662092569238446216),(1382,12544348966810663755796),(1383,32038895664264827462058000),(1384,1535745066797269000),(1385,963857191877664901),(1386,13134536697925339783204),(1387,119996218156275477900427289),(1388,106115624181920),(1389,110629920827419988448559150),(1390,423388948346871828),(1391,255046176864326375480163336233),(1392,106115020210300),(1393,24181209932196912868524040),(1394,12953436317),(1395,3800470679781909250086),(1396,109413689344135),(1397,108211478892378172974243878),(1398,1544774809060671496),(1399,3800443658184346378260),(1400,7969808689242353901701),(1401,869295345208918173),(1402,106115154313373),(1403,106115154485408),(1404,25390246441303524251942918),(1405,136901412290614),(1406,102762421323924269040902169),(1407,1071983720074371111),(1408,1126026913389142194),(1409,3481957),(1410,972865490711134341),(1411,13134536697925339521029),(1412,869299193432563872),(1413,7674633752569565028492),(1414,207264250781766),(1415,106115154460838),(1416,881479806750528373025441333284),(1417,1071983718196297894),(1418,16779108574),(1419,968391031027835033),(1420,15385147562958698979373),(1421,12101424440460393652241),(1422,869295345343258784),(1423,31133566489232894025154598),(1424,13208364209365737611302),(1426,106115154387104),(1427,1135012670959091868),(1428,1031423832416747653),(1429,16778772591),(1430,131403921899695),(1431,14899749036),(1432,100617462079638),(1433,1612349146651205670),(1434,99517749108884),(1435,869295345141809302),(1436,76167787430468789033402392),(1437,1612345298226036774),(1438,13208332683068834390054),(1439,106115154485398),(1440,16980041909),(1441,130854635815084),(1442,7859218307238809895077),(1443,6752269527285920596103),(1444,27808430103891370167140360),(1445,421967749342159459622661963987299036446724),(1446,104465887043719),(1447,382843353668198408),(1448,16980123822),(1449,12544348966810663952413),(1450,15973466291),(1451,1544778657552711688),(1452,16711868629),(1453,7969952822021810364549),(1454,14899724460),(1455,100617260621977),(1457,1130533264211607716),(1458,122057469034655),(1459,9298185943824139460677),(1460,56826646987983072070380302455825514500),(1461,16980361406),(1462,1130522268155822230),(1463,10330320812410021150725),(1464,13208364209366676987945),(1465,16778125407),(1466,66522601168916),(1467,1771072099553707761672),(1468,186923084324932),(1469,16778649759),(1470,170428463505427),(1471,968380035039117471),(1472,968380035039142047),(1473,74961333785352945877303326),(1474,1607835650211070020),(1475,139102650876063),(1476,106115690315806),(1477,9150589481488167305336),(1478,9335169512215812751480),(1479,1697904892972613687),(1480,136903425572948),(1481,139102650900639),(1482,16913006713),(1483,15089819494550180372486),(1484,106115154485414),(1486,16779157694),(1487,13208332681418425950249),(1488,2941239),(1489,972895731106570441),(1490,30528992813381748808515604),(1491,544953148775759880),(1492,3468379745756368805908),(1493,1878047778421514265),(1494,1396146124410396679),(1495,1261030437799796743),(1496,1603340847884836932),(1497,13208945173718607781929),(1498,10330505466592283009044),(1499,977398225181523992),(1500,1121515609998917656),(1501,11437445232199360462895),(1502,1333088032240345093),(1503,139103120580767),(1504,1026940575633997924),(1505,1396172513025081351),(1506,1139516820676837404),(1507,122057536143519),(1508,1652857348336697348),(1509,544975689837969433),(1510,262470492148165809933201719312),(1512,139103120662711),(1513,10920927381589449711621),(1514,117660630098006),(1515,169876694179860),(1516,76170185763930494244798588),(1517,7969961829224622252167),(1518,122058744250549),(1519,122058744193205),(1520,9298127387684947132540),(1522,11437229051170506792998),(1523,3800421132486674997273),(1525,13208364209366677250121),(1526,1004420927289032734),(1528,2695289),(1529,8412679160296561352741),(1530,163279624413192),(1531,1612345298225864751),(1532,76472749440406651670102080),(1533,215511728767022),(1534,16980361423),(1535,544994935452770340),(1536,76170370389032406965518484),(1537,16980304079),(1539,1139532763662999606),(1540,999917329072046230),(1541,544986138151632916),(1542,1035913682980986908),(1543,9335169515514481582200),(1544,120411020517574),(1545,1076486768202145926),(1546,1914052384171261960),(1547,16711868569),(1548,139105000005852),(1549,7969961814378463568020),(1550,15503728817),(1551,1950087779065298964),(1552,8191327264458147291289),(1553,16980123838),(1554,131404995559591),(1555,1035950523265114246),(1556,569517707998579934010404946054),(1557,972865490711117959),(1558,13208332683068834127879),(1559,68916630846258663591714948),(1560,8412530547011919970436),(1561,106114483216537),(1562,3468402264857574285341),(1563,255046176938135870873455444041),(1564,972895731307823254),(1565,66524614680626),(1566,1540287703248683081),(1567,130857722839121),(1568,1540287703718486089),(1569,1071962826938441894),(1570,999919528229519510),(1571,8486358058452854882472),(1572,1135017066924834897),(1573,4058747620860099223622),(1574,122058073063596),(1575,53198824209243672341971077),(1576,1855527031841275912),(1577,188031454339157),(1578,7969961830873688367239),(1579,12544240884268099248148),(1580,170427993604115),(1581,169328482099220),(1582,238718270189019156),(1583,292763116192899097),(1584,990910679573217413),(1585,46733807820825),(1586,5030572427117177516946135622762616),(1587,106115154362518),(1588,1121513969188143256),(1589,17613609726801645310645872814238875652),(1590,153935990169620),(1591,9335025395928627650713),(1592,1139528917520195737),(1593,187470289715220),(1594,3136315816840481972244),(1595,382851051860410397),(1596,14899724463),(1597,2547833),(1598,66526762426453),(1599,8117540287063193264261),(1600,118211795476633),(1601,1387155418031472669),(1602,16980099247),(1604,7969898756286629200020),(1605,1130525566757953671),(1606,1531292598621872148),(1607,13893091487),(1608,2924853),(1609,972895731106570390),(1610,544987237797257254),(1611,6235715653377287422097),(1612,972894631594926228),(1613,16711852185),(1614,999919528296767623),(1615,1121518367436087431),(1616,15237474527328594370598),(1617,1261048029985841169),(1618,1071986467646464175),(1619,2150158272886700134584118252052486),(1620,564565947324798962360032346260),(1621,62871706577752443885592712),(1622,7563957791726800871560),(1623,16980238526),(1624,29140413816857),(1625,30240126771225),(1626,616563660990074482535658275016),(1627,1639378441399214124),(1628,1071986467579347120),(1629,16778797231),(1630,999919528296767638),(1631,201218077605927),(1632,122058072907926),(1633,824256599485046934),(1634,1261054628464951321),(1635,869287647956467848),(1636,981901280825409620),(1637,262470492037476332790507159556),(1638,869295345208918175),(1639,959367338091905181),(1640,1477228511835529284),(1641,981897982155882520),(1642,959366236768223379),(1643,139104194322604),(1644,12618969113984703643703),(1645,1860038328989499447),(1646,1139548159443722414),(1647,1261037034802487321),(1648,7859218291844841676948),(1649,13909236889828251287559),(1650,170980367065173),(1651,3468379745758382317621),(1652,10330361346455935025169),(1653,3800484194429417627686),(1654,1031423832416788613),(1655,65289927183388373549236359),(1656,116010624778388),(1657,66524144877606),(1658,1697917539570868262),(1659,8449599694789079015572),(1660,104466155495590),(1661,66524010659876),(1662,1135013221117460604),(1663,11363649242107862130708),(1664,139104060407987),(1665,954848886466486293),(1666,28412966877254315602550804),(1667,105565197295772),(1668,14610298740171107565634),(1669,124833028297934009629335590),(1670,17614096571487847391846150224063021060),(1671,990909029500002437),(1672,66524614680629),(1673,10920927384338698674184),(1674,2150187984958800258232302042628102),(1675,968374537145335961),(1676,972865490711109768),(1677,11437445230550093045801),(1678,1396172513494884393),(1679,1261024939771830280),(1680,1261054628464893960),(1681,13208364209365737611315),(1682,4464575988282216079401),(1684,13245226167367962869833),(1685,1035941177416278183),(1686,31133566511758590756855849),(1688,12101528030949210136644),(1689,33249260523574189116170278),(1690,7969952794534355320979),(1691,7969961830870668173448),(1692,12101424440460527869969),(1693,138549740380200),(1694,12618969110134936494111),(1695,13209409044479287418887),(1696,2150190453584401461496005454520324),(1697,107598198429891477224464425),(1698,1612345298024652847),(1699,6494015113553259995269),(1700,1387164214124421140),(1701,1387164214124453908),(1702,100617462055062),(1703,76169742915970285777748092),(1704,869278299288141848),(1705,106115154460822),(1706,9298028307393566179382),(1707,869295345343234198),(1708,14610298719827592028177),(1709,1387137825308483604),(1710,1139510765578272796),(1711,9335083949871347564708),(1712,1531292598487629844),(1714,487302628465916385529092507959373980835844),(1715,1643850149081956356),(1716,1134993975838236759),(1717,137453853221047),(1719,12101455965657785245703),(1720,13208364209364596613161),(1721,1540278906820042759),(1722,8296273140180946738597408807370758),(1724,138553834045542),(1725,9298190405637694103591),(1726,807160482324201356930176049158),(1728,16980361279)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x283c03a8b71180d 0x31f42be86650fda 0x14446a85ff0002 0x1a54001896b04ae) (w 0xe180826c8003 0xb8a028c6951115 0xd74626407586a2 0x296c15b887284db)) (q (w 0x40460542a58202 0x21c21a0c8c51072 0xbd467140b18162 0x123c2448426877b) (w 0x10f61ae838a880b 0xed422ec3630715 0x30f22b0c2ed08d7 0x1e6c42746079372))) (q (q (w 0x166c427466d8d2a 0x28aa336c66d0d2a 0xadc41646bd847a 0x20d4362c82f020e) (w 0xa962be8585054a 0x76e008800f03b5 0x130c605866d0549 0x42c280b0854b)) (q (w 0xadc2c288708163 0x229c08388550afa 0x274c27280b10cdb 0x426186650fde) (w 0x161402840b1854a 0xa9405882ed0d5e 0x2c609b8cc080a3 0x2d72028c0511729)))) (q (q (q (w 0x2fc0de42a58736 0x4dc1d189d1192e 0x1b146a840bf968e 0x6f62c2857d0cf6) (w 0x3ec08083611789 0x1442618c0b037a 0x1abc1aa82e2837b 0x1e72365c8730d8b)) (q (w 0xed2369c00b0022 0xd941aa838b05c6 0x13941b0866c8def 0x130c33287ef13a6) (w 0x7a44f2466d8002 0x283452246f98dee 0x19b41b086cb0df2 0x1440de84c30b0a))) (q (q (w 0x20e407d88ee837b 0x20e42cd84c30682 0x2d921a0c051037a 0xe9463c459b96f6) (w 0xf4c1e485f28cdb 0x274c5cb84e30892 0x237433287ef077a 0x41c42d81e3017e)) (q (w 0x130c07487f5118a 0x2fe00088ab11ea 0x302a0f1c5ab0b6d 0x15fc43b84c3017e) (w 0x1442be85850b06 0x23da028c341037a 0x27cc34940bf8606 0x1420dec6590606))))) (q (q (q (q (w 0x3c10a40518d32 0xe7414342158016 0xef63188a2c8683 0x17ce1c98cbf1675) (w 0x20d2365c5ab0b75 0x1be652d882d020e 0x14237dc6270d21 0x2dc06740518b32)) (q (w 0xb6c1728286819f 0x1d060e18b748e3f 0x1d5e2be82b710e1 0xe661cf8399050d) (w 0x308a1cfcd511071 0x14463e479b8722 0x1e766aa88da80a3 0x2dac54784a10b2d))) (q (q (w 0x1f9e1cd8a408fc7 0x268a46bc56f0ee9 0x16543ba48ef8c3a 0x3c00949698b1e) (w 0x20da009c00b0022 0x19ac3b449b9957e 0x1da651988f28cd7 0x1b4a4e7c20d0625)) (q (w 0x3c06446d3801e 0xe341c382868193 0x8fc03f826e870f 0x89e113826e93cb) (w 0x212a4f9c3cf1a19 0x28be4bc89d30b56 0x8a412285cb12bd 0x267a519c6010bfe)))) (q (q (q (w 0x1a642334a41930e 0x14446a869512d6 0x199430187ec88cf 0x10e4519460385ea) (w 0x180c4768903161e 0x1a644818d6b0cb2 0x23b400088bb0afa 0x14426184670c06)) (q (w 0x504492400198fa 0x271459e4051828a 0x3ec4264467987a 0xf7c21a460390d6) (w 0x296e4038d4c9467 0x2b7255fc5e111a5 0x16144bb4b238aba 0xb6c31986449677))) (q (q (w 0x2002319ca2d0d02 0xdb44354b478b1e 0x181c52c4b618aba 0x77c41446078986) (w 0x21c03f87cc9737 0x2f3e2618c3c978b 0x2faa5c2cb850b75 0x10c31c49c5938a)) (q (w 0x2fa6399832697c7 0x2fbe20082370659 0x138a602c55b1515 0xbfc2714a039406) (w 0x35cc1fc8aec85ff 0x28941608cdc95db 0x2f1c5b24c0796d6 0x302e5578a3a978f)))))) (q (q (q (q (q (w 0x29622c3c67d0b0d 0x2c544b1467d9412 0x24da643c57d18fb 0x17944b14c978bf2) (w 0x44ad8607197f 0x42ad85ef192e 0x181c64389769983 0x130c52c877d130e)) (q (w 0x2d1e2ca8b46990f 0x256c64b8001190d 0x25bc3398b610bde 0x15e2660c0011982) (w 0x161c3c545798a7e 0x33062fb8cc08b0f 0x2362501c3cd1405 0x46608ce38bee))) (q (q (w 0x181c2c38c3c9983 0xc9a2c3c4c30b56 0x1e3439c87c51a46 0xddc3138c3d0f22) (w 0xc3a686cb6b144a 0x30f43c4878b13a6 0xc3e2d583cd0986 0x2f8a085c1350215)) (q (w 0x14044bb8329091e 0x25c209ac2f50986 0x2ba41e049c5938a 0x30de2618c3697c7) (w 0xfe4576803d1509 0x33444c48976807b 0x2e5c351889b1a12 0x26262ac80f50212)))) (q (q (q (w 0xc9c66883790dd5 0x1e0c10687390ec6 0x262427389ff0f0e 0xf3401e85590aa2) (w 0x31da01ec4c305ea 0x5143e646eb85ea 0xdf467341418282 0x261c5e749ff8b0a)) (q (w 0x1a5c4b74aed8efa 0x44838001179f 0x291425789d498ef 0x7bc0f9886b1052) (w 0x30d443549d58382 0x27541da839515ca 0x156c35788890b0a 0xbb4000884d0986))) (q (q (w 0x348e0f48ccc93ab 0x330400089d5192d 0x275663b800112de 0x21ac2b381c31515) (w 0x33344c188f09a4f 0x1bc0ab4ccd85da 0x33340e081eb1052 0x13943c386b50dbe)) (q (w 0x33042ad84c30202 0x108c2d34ccd8002 0x16140e78981151a 0x261c3d28ccd1112) (w 0x156c272877d13a6 0x330408080010986 0x31dc000896f192e 0x7340ac49d593aa))))) (q (q (q (q (w 0x7341be899498ef 0x27562fb89d4839b 0x23aa666c5851a09 0x17844234d058bc2) (w 0x15860f785609a5f 0x353620083fd1995 0xc526b1c2370e01 0x1dcc1bc8bef172e)) (q (w 0x28bc3b784490e1e 0x275433d84c313f6 0x1dce2d58cc105ea 0x2fbe2c28ce51019) (w 0x330417a877317d1 0x1dee3bd89768ee7 0xc625f4c1e11751 0xc9a18cca050c9e))) (q (q (w 0x1e1c39c8ce59b02 0x27f418c4d6d89ce 0xf4643431989ce 0x2efc47886731246) (w 0x15f42c2888913aa 0x2a1201eccc10002 0x31f44fec2370802 0x130c44d8b97190f)) (q (w 0x23c417a86731246 0xdec3804d73977e 0x273c09a8d3f06f2 0x1ad44c38a0f064e) (w 0x138c3c3877d0e72 0x23c417a89231ae6 0x426189d5177e 0x4d6660810901ea)))) (q (q (q (w 0xf4c6848c870d45 0x3d4084803d026a 0xbd433985831246 0x22244ea8bbf11e2) (w 0x130c660857d0b0a 0x130c6b6403d8002 0x22245df88f105ea 0x33044ea857d0b0a)) (q (w 0x3843b841358002 0xde43518671030a 0x130c2d5877313fa 0x330417a89d50cf6) (w 0x1c4438786e318fa 0x4d41e983d51a12 0x248c26186eb007a 0x23c4339857f0b06))) (q (q (w 0x161444489d5177e 0xf666080010afa 0x38642686c5120d 0x258c1c98bbb0c51) (w 0xf40704135962a 0x44ea85851112 0x139c45e877c807b 0x14ba273c4c3079a)) (q (w 0x23c0988c650bf2 0x21ac07484f909ba 0x23e0008cc1020e 0x2624217803f084d) (w 0x130c1e68a59095e 0x19c65cb889a8a5f 0x274c3b1852f192d 0x248c4bb878b0f1a))))))) (q (q (q (q (q (q (w 0x21ac04781ed1052 0x23e0008cc1020e 0x23c00084e7192d 0x27f43cb8962811f) (w 0x130c07a81090d4e 0x1c5418a82f51246 0xde41bd86b5139e 0x25dc3bd879106ee)) (q (w 0x404788f105ea 0x2c8a047c9d51982 0x241c2b0886b020e 0x44268cc1011e) (w 0xe94547403d807a 0x17bc4ad408f8c6e 0xf6000803d06f7 0x27a2273c58515b9))) (q (q (w 0x27545df8b470aee 0x31a297c00111e2 0x13f42d384870846 0x352c0cf857d002e) (w 0x261c3d28bbf02be 0x274c36f86b50dda 0x29142ae87870efa 0x2754261852f10d6)) (q (w 0x23c40f08cc10202 0x2222063c03d0002 0xf408080c7199a 0x2efa063c0011982) (w 0x31c1bd452f8afa 0x27ec4c140c78002 0x4040638c6d0dae 0x2222063ccc1007a)))) (q (q (q (w 0x2a2a1bdc5850a5e 0x21aa297c55d03b2 0x241c29786c586ce 0x130c01e8101018e) (w 0xf64ea8cc10002 0x562297c4af0859 0x25e417f46e38daa 0xc3c3c5866913a6)) (q (w 0x16ac1e684c3187a 0x163c2ca80c885ff 0xc3e5bd8a3a8193 0x1242387c57711ad) (w 0x28245224771941e 0xfe454247738e5a 0x14c20b422f845e 0x22f62578b1a882f))) (q (q (w 0x235e2f085eb12a9 0x1efc3da870d0ee1 0xbd42d582090b6e 0x26262fa883e8ee3) (w 0x31a24eac3650715 0x18fc16b49fd883e 0x31962f088b89777 0x308e1b2838b1845)) (q (w 0x31f61e682090631 0x339a643c9911a15 0xe9446e88770b0a 0x28ec64283770736) (w 0x325e083885b06de 0x23fa1a6c34d0cc1 0x17d42f588f918fa 0x130c61188ab192e))))) (q (q (q (q (w 0x298456f4c978bee 0x35c256fc41f11a2 0x2dac313857d1a52 0x33061fb86730d1a) (w 0x308c673c17d1189 0x77c52e4c97992e 0x33a60ef8ce894bb 0x13e426e81810ccd)) (q (w 0x27ce1db89f28303 0x1faa233c23108cd 0x1e1c3c186b51606 0x291460685b68fd7) (w 0x183439587eb1606 0x30361048a690636 0x335a685c2bd0671 0xdbe51d836f0c62))) (q (q (w 0xc6a694c3a51459 0x1c9c0ad47738ee6 0x20cc29688b09adb 0x2a3c31b8b509ae7) (w 0x21aa5a8c3650716 0x2c1c2484d778aba 0x1cd44bc87090f8a 0xbd410485ab0e66)) (q (w 0xbd411883291aff 0x7a409b8b369b03 0x130c17a8c749b07 0x15f45914c75820e) (w 0x41c63a88f117a2 0xd8446c836710d6 0x3c3d64b23992e 0xc6a5e8c0110016)))) (q (q (q (w 0x459147278e4e 0x325c00089069647 0x178c49b4b239646 0xb845654c758bc2) (w 0x325e2fa88ca9597 0x30326c2cd7f1a35 0x19cc1b7885f020e 0x303626185f5125e)) (q (w 0x30326c3cb0303c5 0x302c43e4c0d98ea 0x35fc375880d10be 0x24bc49888e305ea) (w 0x303459184c30bea 0x2efa606cc9718ea 0x18ec66b4d89968e 0x21ac08387728c77))) (q (q (w 0x256c10484c306de 0x23c23b9cc0d11b2 0x256c4b187731b02 0x1dce63a8c0d11b2) (w 0xdbc4354c0d8bd6 0x30342f689369b17 0x17d445847738ee6 0x18ea3b9c773117e)) (q (w 0xbdc4a7463b8c3a 0x283c18a864f05f2 0x26943c3877d0d6a 0x29a42a78203040e) (w 0xfdc339863b0d06 0x31f44ab891711ae 0x34b4432494f8986 0x1a0c2a7836f10ce)))))) (q (q (q (q (q (w 0x253c08386730c76 0x18ec4d6494f8bc2 0x253c4698adf0a9e 0x253e3b9867b0bc2) (w 0x27fc432830f1105 0x31f447486730dd6 0x23b2187cb230986 0x35bc189846305ea)) (q (w 0x1d7c35a8a0919a2 0x16f43c087bf0f7a 0x237c2618209079a 0x28ec55788828b7b) (w 0x1bae474886513fe 0x2e144d2c64f0625 0x1aa43c3889b0d6a 0x1d7c6688d6f08c6))) (q (q (w 0xf342de87810bfa 0x42446f84c30412 0x41c59186eb01ea 0x119c469430f861e) (w 0x178446888c30986 0x17ac3b9894f061e 0x178417f88b8861f 0x17ac45b42ff914e)) (q (w 0x1dcc18782ff08cf 0x33446b7846285ff 0xf342618a551412 0x118e4d28a3c861f) (w 0xc3c39683cd0f7a 0xc3e10489671246 0x1e2c4e98a451b15 0x258c261837b12e2)))) (q (q (q (w 0x22fc187895b0bb6 0x16f63b982ff11b2 0x23c417a82311509 0x176c4b183f70b7a) (w 0x22fc187895b0986 0xbfe3b982ff11b2 0xdc2187c58f04ed 0xbd464145bd868e)) (q (w 0x61629d81848dd7 0xe6414383071569 0x120e05084828733 0x65229dc2030625) (w 0xc423d41958a92 0x11ee2c68c448063 0x33b22a4c51f1555 0x147c69b47738602))) (q (q (w 0x26961dd8ab6929f 0x11124ffc5930fe9 0x13242e94445851a 0x29a628e8cb48ba7) (w 0x345231cc3b90c71 0xc0405f4aab8772 0x2ad61dc8d4c817f 0x124255bc0f90e81)) (q (w 0x71448c44918412 0x33742a78a8a838b 0x2a2e039815a9233 0x166a56fcb4105fd) (w 0xb0448c40c98192 0x7842be8a2516d6 0x19cc59184c317d2 0x189c6948a8e9233))))) (q (q (q (q (w 0x283c69e8b71105e 0x1e1c3be8739130e 0x15741b6882c970b 0x130c5c284e4981b) (w 0x238a5c2cc0d1646 0x2e144eb4c0d8bea 0x24666068919108e 0x33342be87f510e1)) (q (w 0x24644198b2317d2 0x246617f85e115be 0x21f44ebcb7b1459 0x19cc3c387390fe6) (w 0xdb442f4b858462 0x2e142724be98aba 0x2fa44988b230986 0x199c2968d7311c6))) (q (q (w 0x178456f891902aa 0x34b457d491985fe 0x22125c2c8eb0dd2 0x1ce44c38d3d13ae) (w 0x25544a187870efa 0x17ac3398b230986 0x33041bb832c93af 0x275c11883f70986)) (q (w 0xcb61be832c93af 0x250a4ebc9d71709 0x22e423384c315da 0x178456f891913ae) (w 0x8a4650446785fe 0x119e2fb84669233 0x346a4ebcd870e55 0x1c2424849c7938e)))) (q (q (q (w 0x1d141d64aed941e 0x119c4b380c6970b 0xcea063c2ff1646 0x2e842e74be98cb2) (w 0xef61de8cd69743 0x119c0638b6115b9 0x28b45a3866c96c3 0x23e0478a2c988b)) (q (w 0x2d842be87f5018d 0x31c2c28888818f 0xc5a063c46716c2 0xddc0e24467840e) (w 0x2b9c3278a84838b 0x23a43748d2c96c3 0x31a2374c8e311d6 0x2d9443d4c7d89f2))) (q (q (w 0x18c40058011001e 0x15f42c28a250c5e 0x136e00484da96cb 0x32d643e8aaf1459) (w 0x1984112854709b5 0xddc3bd82f3063e 0x18c447b868d0afa 0x1ba42d78a2d155e)) (q (w 0x137427c836b0bc2 0x14b459183a90ce6 0xd640748b410cce 0xbfc06381810bd6) (w 0x3ec1b688548303 0x60417f80c71066 0x34f4557887089b7 0x1e1c3be8739130e)))))))) (q (q (q (q (q (q (q (w 0xdb442a855d14b2 0x2d0445b88a9145a 0x35cc2f58b230986 0x60426d81550cce) (w 0xdb417f418185fe 0x25cc2668b7089b7 0x9843818987141e 0xde45c246e98462)) (q (w 0xf643744379990e 0x100402f818287b3 0x20a41bc83d90d46 0x186c32282c705c2) (w 0x34b45a38937096e 0x258c34882310b56 0x2c8c261808f074a 0x18c4150892312ce))) (q (q (w 0xf4c246889480bf 0x6bc27185a7059a 0x274c3d183ad0356 0x1e2c4c387490dea) (w 0x16141be899f0f22 0xa8402f888917de 0x248c4b384c3145a 0x77406380f3020a)) (q (w 0x136c435855d1646 0xbfc4ad8adf11e2 0x222202fc181117e 0x24dc1fb832d155e) (w 0x176c4b182310bda 0x130c5a088f1145a 0x2cd452d408f9646 0x17a063c3010ee6)))) (q (q (q (w 0xbfc0c088bf011e 0x217c08388ca80bf 0x4160e387fa811f 0x17a0c0c5f700bd) (w 0x17e0c08967007a 0x2c8a01ec9670079 0xcd202fc05f0d32 0x267463b41818cba)) (q (w 0x1cc1048a928307 0xbe45eb8316838f 0xb864bd8158859b 0x200217fc1f115e5) (w 0xa1a196c56b0ae2 0x15c40094379856a 0x44c49240138ad6 0x3c00883be87b3))) (q (q (w 0x25f2246c3e907ca 0x18e21fcc06507f2 0x144ac44db807e 0x1ba626084fe8c73) (w 0x7e23b9c4610855 0x237c17a82090406 0x160c26d41f98642 0x14ca26dc4ff0a02)) (q (w 0x1654512477b87c6 0x112c22785968ff7 0x256626584fe889f 0x1daa4bdc6510625) (w 0xbd43dd476b870e 0x296e5a38690933b 0x183410489d70f75 0x275e4de89a312b6))))) (q (q (q (q (w 0x18a2549c5f9117d 0x134400746a58d4a 0x268c27789250c42 0x20c4657832d1a1e) (w 0x2be21f0c9d507c2 0x13ba4eac31b05f2 0x268a56fc56b09a2 0x2b7c3f146218c42)) (q (w 0x1e343b18427078e 0x2d1c19686209647 0x8c40cc46218b2a 0x23bc1c58b22970b) (w 0x261c3d185a70a9e 0xfdc4148503095e 0x2a4c37b893703e6 0x7242c284f904ae))) (q (q (w 0x1bde1b3886b1112 0xff410486a516e1 0x1dfc1f0850312b6 0x1cd439b89370f8a) (w 0x22fc11883290d62 0x16144b182f50dee 0x40c24843e19112 0x27ec38487c519fe)) (q (w 0x1a9617a87330e6a 0x2e9439587091ae9 0x316400281030cde 0x8242d586a5175a) (w 0xcb2337c23105ea 0x256c4de8621130a 0x3841cb88bf0cde 0x5543cd88f107c2)))) (q (q (q (w 0x21ac1d489631246 0xbd462e40e186ce 0x7643cd88f107c3 0x1e54070884d01f2) (w 0x21ac408880f102a 0x19ec1d483670d36 0x21ac26089f881c3 0x31dc66f84ff01d2)) (q (w 0x336c39b86d50efe 0xbd42c2837d101a 0x19be17a8c5e8c43 0x18c41d2861b14b5) (w 0x21ac2ba8a3b1346 0x188631088890cde 0x60c36b89fb1355 0x3820c1c0f919be))) (q (q (w 0x60c43540e196a2 0xdec6c4836f1112 0x241c48a862111e2 0x17b4248895a86f7) (w 0xc4c2fc8021117e 0x140c1fb8937062a 0x27ec38487c50efe 0x203439987350e6e)) (q (w 0x109a010c2f50b0a 0x1ad43b0831503f6 0x129c2d387af0f4e 0xa1c2a7861d0c8a) (w 0xe941ce8cdd0e3e 0xfdc3178691132e 0x17e43f489371002 0x22245a382f50ce6)))))) (q (q (q (q (q (w 0x33920fdc9150042 0xbd418a87251322 0x34fc5e481348c43 0x1d7439c8987141e) (w 0xf1c1fb84270ece 0x265c05684f3126e 0xcb430e862f0c8a 0x337438f82870ad6)) (q (w 0x40c5b583a5073a 0x256c31080e901e2 0x7ec2ce85830bde 0x2d1c17a89230ce6) (w 0x24544b180211112 0x2b6070890703ba 0xb4432284b51051 0x18743a283ad052a))) (q (q (w 0xe7468d82871322 0x18bc3488377074a 0x2b445f89d7065a 0x22245a382f503ba) (w 0x38448389630042 0x18c44cb40ad922a 0x2b44358c6f1476 0x24540108889168e)) (q (w 0xdec4268963120e 0x125c322402181c2 0x2894172861d015b 0x20043f1862f0736) (w 0x24546c485f90fd2 0x31844018a9e81e3 0x15ac2688adf13ae 0x24546c489630fc6)))) (q (q (q (w 0x18bc0568a248207 0x337430e8295065a 0x40c09ac6730736 0xdbc68380f1117e) (w 0xdec426802111e2 0x86070830d09f2 0x256c10485e5117d 0x1ccc4fd85db0626)) (q (w 0x1e5c1bb82f51342 0x23c41d0813481c3 0x84070c79701c2 0x1b5c4fd8c5a8043) (w 0x40e07c83e081e3 0x7ee17a823119e5 0x27e21bdc0b70e51 0x216c07489870dd2))) (q (q (w 0x199455b8b750fda 0x23e21d2c585039e 0x140c1fb859d8bf2 0x161433287ed130e) (w 0x1fb45c288aa8c43 0x18862c286650c42 0x19cc48a89690d1d 0x12cc69888f88dd3)) (q (w 0xa5432283c7094e 0x295462d80e909e6 0x19943fc87f70d6a 0x1dd430e862f132e) (w 0x33741ce856b050e 0x21dc4b4866d0dd2 0x19cc61189010c42 0x30fc2d34621922a))))) (q (q (q (q (w 0x165a37bc54f0d02 0x8245ff47299972 0x200c3f347958c1a 0x134456f88ef18c2) (w 0xa5405647e78ad6 0x33741cd8a250d02 0x19cc3ba87e30c5e 0xf1c45288aa815b)) (q (w 0x15ac56f87e7137e 0xe8405646818cf6 0xe9441c86810fc6 0x240448a84f910ee) (w 0xe963108c2311ba 0x23741d283a30dd1 0x34421d2c6211846 0xe943cb862186ee))) (q (q (w 0x2b62b580ac8d03 0x23741cd83a111de 0x2c545a889690d02 0x8434c83a50f2e) (w 0x8627c8673122a 0x27ec4c3899f0629 0xe960ac86d70daa 0xe92340cbf70889)) (q (w 0x197c19947e781f2 0x203e0f983b48fd3 0x140c5c283f71161 0x8c46504811930e) (w 0x26165868664902b 0x26ae260864d1621 0x1eec68380ad137d 0x25c446e865106de)))) (q (q (q (w 0xc3427c867b1022 0x22ac43b8585122a 0xa2414240ad930e 0xf441cd85b7121a) (w 0x1e0446e864f0796 0x23fc68887bb0412 0x24043cb85db06ee 0x19ec29489db015a)) (q (w 0x21dc2c288f500be 0x1fbc4bc87f90d6a 0x22ac33287ed130e 0x15d467b88fe815b) (w 0x216c26080e90f76 0x1f9c27f8159133e 0x2b441c8533039e 0x1fb436f86b5130e))) (q (q (w 0x13e445586650ff2 0x298a056c8770b0a 0x16bc1b882858692 0x15ac26889bd11de) (w 0x24041fb89849023 0x1614056859d0bca 0x2fe466e40ad90ee 0x2b44b486e90cda)) (q (w 0x19cc0108699122a 0x292440640ad9846 0xa14143459d85ea 0x13444de88ef0b5e) (w 0x341c09a87e30ad6 0xfdc2ce88f106de 0x241c18684f912c6 0x31416a41359112))))))) (q (q (q (q (q (q (w 0x224c4e7871d10ba 0x1c9400286f3075a 0x100439b87450daa 0x16744d0877119b6) (w 0x256c30682f506fa 0x26f44d188f10542 0x21ac2ba836f1476 0xe940c180ed01fa)) (q (w 0x3844b18135136a 0x2224483892300be 0x241c444858503a6 0x3866508724818b) (w 0x4d63398cdd16d5 0x19b409a8bfd0659 0x2b40628915168e 0x28b2010c0211846))) (q (q (w 0x261c66c40ad990a 0x19943fc87ed0e72 0x16140568377018b 0x237209ac8c510ee) (w 0x23141b58135077a 0x4d634c80211846 0x76c143858f0cd9 0x323c1b0836506aa)) (q (w 0x19920c1c915072e 0x840c1428599ea 0x25a43fa4183826a 0x4d40c188c5122a) (w 0x10fa09ac0210d32 0x124c02080af0d8e 0x6ac0d7850302f2 0xeb4379877f05a2)))) (q (q (q (w 0x2e143f987450e6e 0x34f2020c37d0462 0x342057c991130e 0x26ec01681838c82) (w 0x26dc27a85290062 0xbc0c141af8242 0x197c61789210ffe 0xdac1b68121035e)) (q (w 0x1e5c15f82b50bb6 0x12f449b41839346 0x7dc0ae802700e6 0xb444148183109a) (w 0xad415f83ad0dee 0x18c402089630f2e 0x16144b38a2d0542 0x24541b6886b0392))) (q (q (w 0x1b543a2837d06d6 0x241c45f80af0f46 0x23644448b4111e2 0x13d429489ba8083) (w 0x60e09089b71222 0x6be27885f90a65 0x26da056c0ad11b1 0x140c26083f71366)) (q (w 0x351c4dd42d189fe 0x13d40c18529063a 0x332a0c1c121136e 0x16e449b83cb07a2) (w 0x80401d84850bf2 0x248448889251002 0x60c32f84d309a2 0x25e40d5817702f6))))) (q (q (q (q (w 0xb443c8878b0dea 0x248c02f89a30c1a 0x24541b6886b12ce 0x256c2d583590e3e) (w 0x24da0c1c8d90bde 0x1e8c25989871882 0x161419686f70c66 0x1c7c1b6886b0392)) (q (w 0x1bc49b42d186b2 0x9c2fc82d59052 0x13444cb8801092e 0x31dc0ae80e9035e) (w 0x21340fb8cdb0daa 0x72427c82d10306 0xdac48a836d10d6 0x1c7c5a088f106fa))) (q (q (w 0xafc15c863106b2 0x16144838041015a 0x32fc46c8a2d1112 0x8446c83610082) (w 0x24546224027826a 0x9c010813511b2 0x9e26886608043 0x3c47b83c30699)) (q (w 0x19cc2cb80110016 0xfdc2ce40418fc6 0x1eea056c8711162 0x26ec27a41358e4a) (w 0xc2c1b880090226 0x23bc4d186610692 0x16bc020856b09a2 0x19cc2f085f50bd6)))) (q (q (q (w 0x20443f14041922a 0x16141d241138f2e 0x334c0ee887b01f2 0x1dd4008800b001e) (w 0x44c66e856b0026 0x13e4020836f1a0e 0x4e33989151936 0x1912020c3490cc1)) (q (w 0x22aa0c1c61d052a 0x2bac49740ad815a 0x27ec3e2877f0f76 0x346c39987350e6e) (w 0x2b617a80ad0462 0x22e446b80af0269 0xbd40568901110a 0x2b62fa85e10bee))) (q (q (w 0x22a44718a210e61 0x2b468288dd106e 0xdbc1bb85f70bea 0x60c1b88575137a) (w 0x15f46578c9b068e 0x4c3178a25092e 0x44a009c0211846 0x2b654786311476)) (q (w 0x44e51284970305 0x33742b581db0c5e 0x24543398d0706e2 0x1ac455f4135868e) (w 0x6be4538c971186 0x4d61d08a3b0269 0x2b409a85f7035d 0x308c00988730b0a)))))) (q (q (q (q (q (w 0x102009c02109f2 0x2c00782870786 0x323c2c785af0022 0x2abc3398b6b0f2e) (w 0x19cc4de88ef19ba 0x1eb2020caaf122a 0x283c2e480ad8bea 0x189c2d587bb0e4a)) (q (w 0x4d42f58bc0826b 0xf0c1e2866105e6 0x2c00782770da6 0x1e5c6478a8f0022) (w 0x1042b589150ce6 0x6be31787fa826b 0x7de1ce83a30615 0x19840fb85f70269))) (q (q (w 0x2c00783c50786 0x15ac0d780110ce6 0x6bc0ed89150082 0x8448a80410ad6) (w 0x2ef467f40138026 0x78c3df870d0d6a 0x8c417a82090ee2 0xccc1148cea826b)) (q (w 0xb4652086d483ef 0xc2e43a8be711c5 0x3e40ec8bd719fd 0xd5635a87ba869b) (w 0x1cc0f083f712f9 0x2cf43e08a9a86cb 0xe76393815e86e3 0x66437143bd81f2)))) (q (q (q (w 0x167654e842c8797 0x2a14194864d1741 0x15f43288d0c8b73 0xfdc11886b10b72) (w 0x1b1e64d88328c67 0x1040d7856b19a5 0x34ba020c915105e 0x17d441f86c70d62)) (q (w 0x10664d80410b0a 0x326c0208b41106d 0xbcc01386d28083 0xddc3148327090a) (w 0x228439c8a8f0fba 0x33ac3c88627055a 0xfe42818c4b05c2 0xfdc19088df0ce6))) (q (q (w 0x22dc2d585c50b5e 0x16142cd8870804f 0x17ac013459b8afa 0x19cc31988550b36) (w 0xdb453c836b122a 0x10fa013c0410e5e 0x228408281ab02f2 0x1cdc0318c6d0de6)) (q (w 0x2bc3f98a7b0daa 0x8c465a858506fa 0x9c458893310be 0x5f41b68a790bea) (w 0xc84020872f11be 0x32bc1878884804f 0x2a02082cb6b0f2e 0x2d9417985e109a2))))) (q (q (q (q (w 0x4141bb8cdb064e 0x57436a8991015e 0x24543398c6500e6 0x5f41b68a7906d6) (w 0x9c2fa8a710e5e 0xc2a013c5eb0082 0x19cc5a088a90192 0x2d0468240af86d6)) (q (w 0x24542fa8027015e 0x19442dc40278082 0x9c009404196c2 0x4e01085f70042) (w 0x335a010cc910635 0x33ea013c62f0226 0xdbc47840af85ea 0x4161188b3c8193))) (q (q (w 0x16ea089c5950cd9 0x323a0bec20b07a2 0xbec38041ab872e 0xc2e11880408417) (w 0xc3e11883f70081 0x1bea02dc0b500b5 0x1fb45c78abb06ee 0x166e071812a816b)) (q (w 0xef2363ca911515 0x140a371c1d70412 0x308c47d46e98afa 0x1bce02f80130d32) (w 0x17c00986331165 0x19441aa87c88c67 0x289431389c517d6 0x13e443f85850426)))) (q (q (q (w 0x8a407046f780be 0x4dc17989cd0f76 0xd9442040e196be 0x1bdc5df857d01c2) (w 0x18ec4668683004e 0x24fc31988e51682 0x19cc459892b127a 0x4c02f8c2311f6)) (q (w 0x4c37989450bc2 0x17dc4a240e180be 0x17c00986f306cb 0x194461e40e181c2) (w 0x25142f580e08c67 0x38602f80130de6 0x1fb405a89870dd1 0x1a645548944816b))) (q (q (w 0x38420f8c2311f6 0x1fe2009c01300be 0x271c4ce40e186aa 0x323c08983408dd3) (w 0xd061bb889e8227 0x1bce43381d9108d 0x13f2380c1d902b1 0x357a1dcc3b90776)) (q (w 0x2c2468011078a 0xeee2b8856b001e 0x1e0227ec12109e9 0x1c7e10487bb13aa) (w 0x2a62393c06916dd 0x2be467f473180d2 0x1dc632887ba8e8b 0x5c23cbc1c10769))))))))) (q (q (q (q (q (q (q (q (w 0x32223e0c4f71006 0x2fac4af47e38a52 0xab45fd47fb8bfe 0x1fec5f58b3d0da2) (w 0x2d61fb80b4855b 0x1fee07e80ed0d51 0x632401c3f714bd 0x51419d418d89a2)) (q (w 0x203607c8b7489a3 0x12ce25984b70015 0x140a127c06b049d 0x70c0ae48118802) (w 0x134612684d090bb 0x224e11083e90b85 0xf345d286511409 0x4a459448ef8412))) (q (q (w 0x1a643cd89029223 0x25a647680cb1243 0x23bc4cbc5eb12ad 0x148449985f71176) (w 0x2d644a081010cce 0x142413645218c02 0x1a5c481839112ea 0xc043338b4112d6)) (q (w 0x25a44b3852111aa 0x9b6424894d11da 0x305c4b3892111d9 0x32c33389668a43) (w 0x149434a89668197 0x9b4290896b0196 0x287c27240cb929a 0xe4c508872084db)))) (q (q (q (w 0x31aa290c5ff0412 0x11bc04d45ff8456 0x180609f833a8137 0x3b407e85ff0651) (w 0xd442aa472185ea 0x41c6398b529093 0x248615c8b0891db 0x233a4a0c0590675)) (q (w 0x9a24a6c8cd00be 0x8240398a9b0546 0x25a61e68bb08547 0x33fa4dfc06f174d) (w 0x1b468f49299252 0x29b402f8cc8938f 0x275663d832a939f 0x106a0c6c56d0319))) (q (q (w 0x640ac441b8a16 0x1004020450b82ba 0x15042bd49d7846e 0x14424edc4f709e6) (w 0x447e49f98cbe 0x28460098a66940b 0x2cd250fcc171275 0xccc19b839b02c6)) (q (w 0xe6c5a141638602 0x9242ea85ad166a 0x23ea124c301049a 0x24f450881f70722) (w 0x58c124893f0bd6 0xc045af887f0b0a 0x55433189b5143e 0x175434641638cce))))) (q (q (q (q (w 0x2c02124c659065e 0xa541438a4f0692 0xcbe1c88897076a 0x22cc34180270ded) (w 0x19cc2fb89b50c76 0x24f434b89470cce 0x24fc0aa86630bd6 0x4fc49d81370bc2)) (q (w 0x1552013c163119a 0x16b662383b5060e 0x17561c88375164a 0x19ec2ea81670ccd) (w 0x23ec44885e102c6 0x59c4cc463b804e 0x23ec31d89470cce 0x4c5dc4027804e))) (q (q (w 0x18ee0aa89470cce 0x2b641cc46f78d2e 0x23ec6c181e9071e 0x12bc62843998dee) (w 0x8a44108ca100e2 0xe442ea833903e6 0x19ec01381631122 0x178449f83f70c76)) (q (w 0x29341cc887f0b0a 0x17dc45940278c76 0x9e50f8aa9004e 0x261c55d8b730a05) (w 0x30f429c82ac82c7 0x25e44c38a0f123a 0x167436b86d50912 0x16ac2e2897d02ba)))) (q (q (q (w 0x38c0a7439987ee 0x14e60138c688913 0x250a2eac0291169 0x76a31dc8ef0c9a) (w 0x145237bc5910b1a 0x133c09f8549184e 0xfcc21345498a3e 0xfb2508c48b1043)) (q (w 0x3a43294a1f9932 0x162e07a858a9443 0x174611b83fb0ba1 0x195c31784190a31) (w 0x18ea520c68f0d22 0x1d541eb463b8202 0x1c94576872a9493 0xc045314a4d85ea))) (q (q (w 0x3bc07f86a6949f 0x296e28e84f281df 0x25ba52fc0731a41 0xe541b94a638026) (w 0x280a533c34704fa 0x2cfa323c6490c8e 0x12324c30112c2 0x4041d2496181da)) (q (w 0x3b410482cc874b 0x25e41d384e29407 0x287c42943a793a6 0x2fd413448538a56) (w 0x160c1f8897c943f 0x8c42d5883c94db 0xef60eb83bc907b 0x1b1a538c2311529)))))) (q (q (q (q (q (w 0xb7457246c785ea 0x8c41fb85b885bb 0x8dc36c815c9503 0xcc52d46d980ca) (w 0xa1a019c4cf006e 0x27ba52dcd57060e 0x1cc30f4a85888e 0x1cc5fa8a9a8c3f)) (q (w 0x15cc2b6800a9523 0x20360ec880c9527 0x191254cc073174d 0x16ac5d2447188e2) (w 0x2a7e07c831a953b 0x2aaa304c4d30c11 0x76412c4aab891e 0xf6e23083da956f))) (q (q (w 0x285254ec2091539 0x28562d5889d0462 0x1eec50a83d11499 0x115c3d243d185ea) (w 0x11542bd44578f5e 0x10240054a158896 0x34b446942a7854e 0xb0c060440991a2)) (q (w 0x233c00988da95bf 0x1cc5a74aeb96b2 0x1bdc5fe81da95db 0x20d20edc5770ade) (w 0x215c580caed182e 0x17d40ed88cb14c2 0x2534466867319ba 0x229c2f588db15d6)))) (q (q (q (w 0x186c4d641db8bee 0x23dc37b8d070aee 0x76c1408aaf0742 0x308c46d8aeb129a) (w 0x308c46d41db91b6 0x25a41478ad4935b 0x5ec55f84a90b56 0x2c0c3d2819b0b4e)) (q (w 0x1e1c3c189d30dda 0x215c37c855d15fa 0x232c41a86311476 0x234446385f5182e) (w 0x15f454788cd0bd6 0x74c5b586f708be 0x2e1c43989ad118a 0x236c575894d03b6))) (q (q (w 0x1bde003812a83b7 0x94455c804b01a1 0x18f414d88990672 0x1a3433382870942) (w 0x196418383090d1e 0xed41ba81eb188e 0xe442f082f105fe 0x7dc28488ce8943)) (q (w 0x15f433386591aae 0xd8c31882a50d1a 0x234c2f588d115ca 0x1e8a468c3910bc2) (w 0x169c46783391232 0x1a3c2be85930366 0x7d42b18c470cb2 0xed4468885706ea))))) (q (q (q (q (w 0x77c1c885e111a6 0x76c33d84a11036 0x288c58d481b906a 0x2f9c43949198b4e) (w 0x232c45388d314ae 0x17d42fb85e11776 0x2eec1da494d91b2 0xe544a6883503de)) (q (w 0x17fa4a6c8cf15ca 0x164c15b49ad85f6 0xfec01286a69447 0x2b3c2e7871501b6) (w 0x99c32782fd0516 0x1c243b183290c3e 0xdfc1c08991141e 0x2a5c53d86d50db6))) (q (q (w 0x8c42fa88cb00e6 0x234c1d488d5118e 0x288c43981cf0bc2 0x232a012c8d9129a) (w 0x9446185f511a2 0x17dc453402591b2 0x11aa012c8d9004a 0x20d4133c1ef1776)) (q (w 0x7bc2354025804a 0x17ac5308b0088d7 0x338c453802510ae 0x23645ac88cd083e) (w 0x102241ac8d9192e 0x17dc45385eb0bc2 0x23640ed85671196 0x233c466802510ae)))) (q (q (q (w 0x9646c85f5106a 0x230c40d84a114d5 0x2eec46988a7061e 0x326c4d785e10bee) (w 0x76c33d802509ba 0x199c41a88cf11b2 0x96c2dd402591b2 0x295c16f8ae48813)) (q (w 0x20d611882849037 0x215e6088c9d0831 0x2b7a439c1490a31 0x19435144a5894a) (w 0x308c46248a780d6 0x148c61048c38d32 0x14742678510918f 0x233634b81da9197))) (q (q (w 0xa3a153c2a70a2d 0x25e456a8969145e 0x234e3398c0691a3 0x19ec0ed88c311b1) (w 0x10bc01f84069187 0x104c28a48d5884e 0xc240a18336929b 0x28be08f8b5a935f)) (q (w 0x295e0f982f101ad 0x327c0dc80e30781 0x3437b40e39196 0x232e0ef8ca28def) (w 0x34a530c4bb01a5 0x38c21840b38166 0x29ae267851d18c2 0x13c255fc5070d25))))))) (q (q (q (q (q (q (w 0x3f44b04ad5976e 0xd1c14a837892c3 0x210c07c8862868f 0xab62e282ac86f3) (w 0x290a1ebc01d07ad 0x330c4444a4389aa 0x54e33c815295bf 0x22ba10fc21f0c45)) (q (w 0x2542311c301166a 0x18d2575c94500be 0x1a8a208c24d0822 0x145231ac727175e) (w 0xa4404d47278832 0x106e02b841a8137 0x33ba580c38d1455 0x19540a94b098276))) (q (q (w 0x124617a849082a7 0xe9a429c12110a5 0xee448643a7879a 0xb3607682cc8773) (w 0x2f7238fc9fb0e3d 0x40446d490d8afa 0xe6c67c4b0d909e 0x2c8e13e8b269623)) (q (w 0xf041e1886f0fb5 0x21be14585b68783 0x982592c3870665 0x2aac27f4b2797ca) (w 0x174c3b64aab8a02 0x159436e877f15ae 0x320a5a1c7330e6e 0x4c4a54b478d6a)))) (q (q (q (w 0xca457c8408969f 0x2aac328864d01be 0x10aa06fc07300c6 0x2c3a1edc42d07b6) (w 0x4ec1978b1d04a2 0x13a632684e88813 0x27ec67f80fd0921 0x1cd43e287090e66)) (q (w 0x193c54444918652 0x82431d88ef0f0e 0x283c4c7463b8202 0x19943fc87ed0e72) (w 0x77c415498f8462 0x23602e808d02ba 0xd7c46d896113dd 0x1428581d910da))) (q (q (w 0xea41c2873b124e 0x1e4c2e3876e93df 0xe14265873b0a02 0xea411a832313de) (w 0x26845ee88da8647 0x3143fc857d0e72 0xc8a2e3c3970cca 0x2572191c57f0b0a)) (q (w 0x169c2a7817f19ee 0x3a403b8ab5095a 0x24e45ba82590a16 0x130426483f7039e) (w 0x256427f850313de 0x251c493896b0646 0x1ad411a89d70002 0x261c3f789790ff2))))) (q (q (q (q (w 0x19943fb87ab0fda 0x16dc65b86ca80ef 0x9bc10d895d0b56 0x964450805d0fa2) (w 0xd7c43681d90e02 0x25e41718a3111b6 0x1fbc19e82730d6a 0x8a433280770ff2)) (q (w 0x1de46089d7124e 0x31642c282fb13dd 0x1ce435a81990652 0xac433287f90fda) (w 0x1de4eb8077050a 0x1dc2e38d690189 0x5fe1188d3280ef 0xb8e08e810f0f99))) (q (q (w 0x25ba191cb9512dd 0x12b62f0833d8002 0x25922e3c3d51499 0x81441e44ad895a) (w 0x16dc3bb82608e77 0xcac6a28715040a 0xbec39c87c50d4e 0x29443c8878d05fa)) (q (w 0x8c4493896b12ee 0x130c3be884b0e06 0x16ac46087b5160e 0x46434f4261895a) (w 0x2246a7469f81d2 0x32a40b883050e07 0x98417e8d668f27 0x8c4261892714a2)))) (q (q (q (w 0x16ac46087b5160e 0x2b9a130c4ad12ba 0x66413044018802 0x8c44ae85ab0802) (w 0x98626184ad1182 0x98613085eb0679 0x1f0a3e8c5f50679 0x25742d58b3d11a2)) (q (w 0x249c3e889390bd6 0x230425682310986 0x9842bf8583067a 0x2cfc0b3840884c3) (w 0x24e2204c6670602 0x8043c444ad8bea 0x15744368119146a 0x259449c85311a5a))) (q (q (w 0x199c2f0895d0bea 0x230426e84f90bd6 0xcf413088f303b6 0x19dc2c7868e83b7) (w 0x283c4b982ac84c3 0x1ed42a88559130e 0x25944ae8d431a5a 0x1f4449c85e10bd6)) (q (w 0xcf4261892703b6 0x17dc19e41db9182 0x17dc19141db83b6 0x2ee0ed89470176) (w 0x23cc358862d12c9 0x11c19c8939058a 0x222c2c2804b0102 0x1f3441880908647)))))) (q (q (q (q (q (w 0x2b841d983b10646 0x76c4a387ff1222 0x7a40f981711182 0x312448c432382de) (w 0xf1c2a780811272 0x28bc55989b70f9a 0x1614191865f060a 0x7cc0f4882b1116)) (q (w 0x251c0b781710382 0x1992191c8c103b6 0xcf62d387a70fe2 0x13f41e38bf11179) (w 0x251c32f833d0a9e 0x13f6445858503b6 0x1d7465082311671 0x35e4358c3f7085a))) (q (q (w 0xc3427e8c310b62 0x1c462481c102aa 0x24e446081f31056 0x76c4a383230a52) (w 0x13f60f4888b0b0a 0x261c13483b91ab1 0x1fe43f6837f0e1a 0x1dac4798665018a)) (q (w 0x222c4b58201043a 0x2d5210ec01500e2 0x2b8418f83b10c5a 0x23040f9882b043a) (w 0x2ec19185291272 0x222c2c281db128e 0x4143ce421d83d2 0x1ac4216875d141e)))) (q (q (q (w 0x87427e410587ee 0x1c42c2810512ca 0x7a44158c491116 0x23040aa830d03e6) (w 0x251c19185291272 0x41667e80bb03b6 0x41410ecc9b12dd 0x1a3a082c1db128e)) (q (w 0x26dc600853f0a86 0x1072134c1db128e 0x11cc21a80570bc6 0x2d144ed84f70896) (w 0xec4134865f063e 0x59c0b284f906ba 0x76c4a380bb020a 0x2c6c22d85a684d3))) (q (q (w 0x1e344c387630f46 0xf1c2a789188647 0x13fc2608ab3136e 0x9a449c8c490646) (w 0x7a4415888b0b0a 0x251c0e0816703e6 0x41405d88c103b6 0x197c57840bb99fa)) (q (w 0x30ac3e64269945e 0xc8e294888d0946 0x107609e81330f99 0x1774429865f185d) (w 0x10545e2445b8bce 0x128e0908ce102ea 0x13f6484835f0175 0x259422d896f0d32))))) (q (q (q (q (w 0x222c2c283c7131a 0x1f3408589530c12 0x1741348939083a 0x5bc61581750646) (w 0x10d2085c4a30242 0x223438142698966 0xc8e09081710fc6 0x3004048853f0a89)) (q (w 0x1c5c58b84cf005a 0x7cc0f7810512a6 0xb609081710216 0xb4048cb950439) (w 0x2f140b8402d8646 0xc8c0168121082a 0x4161d8868e805b 0x133c60085430a7e))) (q (q (w 0x286405d89530e2e 0xb40b281210122 0x1a644b7402d8216 0x48427e802d0a56) (w 0xb6016851f12a6 0x1d2a048ccfd1729 0x2445ca8ae10762 0x16341a540bb94ea)) (q (w 0x2e540f481ef165e 0x135c20e86ab042e 0x254c05d82190f9a 0x244016894703b6) (w 0x15f41d384028177 0x85c10d8b2f12ba 0x2794570410b8402 0x3124436855d0216)))) (q (q (q (w 0x2e540f981ef05da 0x4f403f816d0382 0x251c0ed89530176 0x2ee2fc8939005a) (w 0x2ee05d85f712dd 0x12745b3857d13c5 0x3124085826f0bde 0x15745ca81f305da)) (q (w 0x21b407481db12a6 0x43c3e68bc50232 0x25bc05d8169023a 0x17e449c81c10bee) (w 0x27ca085c02d128e 0x25ba10dc4c5098e 0x42c0b985250122 0x474087841d178a))) (q (q (w 0x251c0ed89530176 0x86c27240bb805a 0xac3e6410b89d6 0x86e60b896e821f) (w 0x251c0ed89530122 0x43c6784091805a 0x43e289854509ae 0x251c0ed821b12a5)) (q (w 0x8765ca821b805a 0x169c62485ed0f25 0x7040b8810f0afa 0x7bc436855d03e6) (w 0x1fdc3d581db12a6 0x251c048821d0cca 0x169a087c21b005a 0x14542be840d1892)))))))) (q (q (q (q (q (q (w 0xb8c34f84c10a26 0x21b42ae81f30382 0x274c0ed895303de 0x19943fb87ab0fde) (w 0xb44a38091043a 0x3122087c10f0436 0x169c10a84a71466 0x15f4287858d0b22)) (q (w 0xfbc4fc8b2885c7 0x1c445e842d16ce 0x76c4a989391892 0x7cc41580bb1182) (w 0xb44a38091043a 0x144432b81048647 0x102c4c78964820b 0xb8c191810507de))) (q (q (w 0x19943fb8a550f56 0x10740b0816511e6 0x76c4a9810f027e 0x7cc05d81c11182) (w 0x7bc436855d0436 0x24410e802d128e 0x2cbc32f8b34820b 0x169c1f7857d0a32)) (q (w 0x1fdc52a87ab085a 0x24e462480710cca 0x414291816902ce 0x70446081db12a6) (w 0x86c0f9882b0176 0x251c0f7886d0aba 0xb6048821d005a 0x13ac4a1846d1349)))) (q (q (q (w 0xa44674091879a 0x2afa082c5b10c76 0x1204312410f984a 0x1dcc216421b853e) (w 0x1f5c3ec86d1114e 0x2be40ac421d8c52 0xfc43a7429f975e 0xc8e1f384f685c7)) (q (w 0x5321a5cb2d188d 0x233446244038012 0x194a012c663004a 0x24d2071c4cf01c6) (w 0x175c349440b8ab6 0x12bc69c440d8a32 0x308432c810e882b 0x152c6a98c670a32))) (q (q (w 0x1f2087c391027e 0x236a03ec2f1097a 0x9446c86951186 0x1bc0e58258804b) (w 0x72e24f880880df 0x279c06a8475014d 0x28ac1ae8347057e 0x116e42483b4814f)) (q (w 0x2c9a236c5f712a1 0x11d611587390e1a 0x92240cac90049 0x289c3fc449d9456) (w 0x131639780248947 0xa4a263c3510049 0x184410282cf0132 0x308c34a89528527))))) (q (q (q (q (w 0x24ea292c71b09fb 0x1a544a34105820a 0x1d413745298026 0x1b7c03b808d0402) (w 0x213c12b86650ff2 0x2c9203ac0130176 0x2e64479407786ba 0x4c4b28075011b)) (q (w 0x1254264821c80eb 0x2954281850114e6 0x1fb43fb89871576 0x23cc0208665046a) (w 0x1d449c83f71732 0x213c493896b12ca 0x28aa020c0130176 0x1ac0ad40758482))) (q (q (w 0x110c2f480f71272 0x6644ac80430472 0x171412b89270a06 0x2ee4c3802d109e) (w 0x54c24f85e9082d 0xe5431b8693058a 0xa8416c80bb0afa 0x1fb436f8a2b04fa)) (q (w 0xc47986650ff2 0xe00984f900ea 0x19943f6890d0331 0xc02082b90452) (w 0x1af447940759456 0x4c001804100ea 0x5040f58c4e8007 0x313450a82128083)))) (q (q (q (w 0x53c61884d319ee 0xd7c6aa804115a6 0x24e402e82bb09f2 0x994036882b00e6) (w 0xacc33287f90e1a 0x9f40468229048e 0x3a418f82011456 0xb442788f30602)) (q (w 0x70449040759182 0x99438586dd02be 0x4545ec40bb8452 0xaec0208b3e81ef) (w 0x1b4415805d0566 0x3dc18f82010176 0xb44278301048e 0x1d0444540419182))) (q (q (w 0x28ac04680750082 0xd7c436802d109e 0x17ac618404191e6 0xb427c830115a6) (w 0x6cc1da407581ee 0x91c1598075189a 0xc0413e838d1662 0x10403b8a2b12de)) (q (w 0xa2020c8f30602 0xb44278be11222 0x10459f89530602 0x2a62020c8c111e6) (w 0x7645ba407583b2 0x3a4016884f00ef 0x29a046c12710da 0x20ac02e89e7005e)))))) (q (q (q (q (q (w 0xd7c2d989c702ba 0x110c0e183b115c2 0xe24445802d109e 0x234460831f166a) (w 0xbcc1bb8c3a814f 0xa2053c041014e 0xb442780bb89f2 0x21418e80388283)) (q (w 0x32641f3809f0a66 0x87632f8663005a 0xcfc30289810311 0x21401c8095033a) (w 0x7642798533083e 0x2a5c1f18938812b 0x1b843ad8437012a 0x1a8c354825d01be))) (q (q (w 0x15ec07582590a6e 0xd7c18e870103b2 0x25ac26e854f0886 0x1c3400a8663124e) (w 0x261c3f789790dda 0x8c45d683270fda 0x20ac17987390652 0x19943fc86df14ba)) (q (w 0xb442789530cbe 0x31843bd84f4812b 0x2974415821d012a 0x1b7c331895d0282) (w 0xc143e686650ff2 0xb442780f70cbe 0x2545ce8892812b 0x196432e83050f9a)))) (q (q (q (w 0x213c05d8532812b 0x15ea05dc663005a 0x50621a80df88e6 0x96444581c10375) (w 0x50449c807310ba 0x140427f83ef0afa 0x1fe43f686df130e 0x3944a981510cca)) (q (w 0x1304267854109da 0xa7a072c84f0642 0x5062dd85b708d2 0x50432685ab09b5) (w 0x1c040ec80eb04b2 0x2ec20f851b12a6 0x1fb436f8979130e 0x13cc33287f90fde))) (q (q (w 0xac01b895d01ca 0x137400480151222 0xd44221802d109e 0x25418f820106be) (w 0x1cf41c2403781ee 0x136c2c2823113aa 0x13ec05dc06909fe 0x1ce44c381990e7e)) (q (w 0x1fe43f680e59142 0xc2c332825916ea 0x177c4b2823113ae 0x107c2f8895303b2) (w 0xb442788c1124e 0x35ec1c140d981b2 0x24e4039831f0402 0x30c406c802d109e))))) (q (q (q (q (w 0x110c1d480370f9a 0x29c04a8ae10542 0xde07b88c10082 0x20ac44582e7019d) (w 0x33e0e081d50386 0x1f3426985c109e9 0x29c04a831f1222 0xdc07b88c10082)) (q (w 0xa64067825881b3 0xb442780d90ffe 0x2b841a88443063e 0x230402080a7012a) (w 0x1cfc05d40cf81ee 0x3ac4508739130e 0x19945ba87f90fda 0x97c0ec84c112a6))) (q (q (w 0x18c49c8b4509ea 0x249c1d480cf00e6 0x2cd418f802d109e 0x25457082a10886) (w 0x3dc4608041014e 0x2adc2214037806e 0x2342f8893900e6 0x213c46084f90052)) (q (w 0x3ac072408d805a 0x2dd415887f90fda 0x2754142866504b2 0x2f2c49382310616) (w 0x96c0a0409583b2 0x136c179864d0652 0x1b7c4bc89871862 0x1a407480eb0e72)))) (q (w 0x2dd43fc87ef0fda 0x177c4ae866504b2 0x2f2c49c809512ca 0xb442788c103b2) (w 0xec00383a909ba 0x1040468953006e 0x378886 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,7121258456901496021079),(2,1769950938648330244),(5,119860593524869),(7,119860593524871),(8,119860593524883),(9,2072663),(16,196266382622740),(18,1474612),(19,1121512867729973332),(20,1026920226614485017),(22,138550613057660),(24,108313439338637),(25,1121514519010779269),(27,76170185817991283435602041),(30,1116985624374206549),(34,15975195640698048151559),(39,122607224676495),(40,9150409306713055330424),(45,59848285179029953738506375),(47,16979255381),(55,544975689166823441),(58,4464440851152444268564),(59,66522399842324),(60,7969714099905612619911),(62,7416460400330923974791),(71,7379508363184359145493),(72,56494400865979539472231711412655800324),(77,1207024624592855044),(86,1121476580557750344),(87,66524144902180),(88,122058072907929),(89,62870636594538024132509831),(90,1697913690206576695),(95,9335052405979573805214),(98,544987237797314615),(99,74961850249151015686406264),(100,1139547055703654454),(101,7181353014),(109,1477220814515544081),(110,127008492757151),(111,1135028616763678876),(112,1697912588413059113),(113,616563056527164675221070872708),(115,968373436022988947),(119,14942245541958624911366),(120,154485075124244),(123,9298118379386046562428),(129,247727118711234585),(130,64685353223780759960363033),(133,841831266642862133021270769670),(135,8191322748762079953049),(137,13892944031),(139,7969714102104837128325),(145,1031423832416821381),(151,15237573608719084118071),(154,3984960646211910934569),(156,972895731106177177),(160,484608615524034875634014449303705276850194),(169,1130530513351966886),(177,1860124091970412614),(190,13134536697924534214661),(191,33249260523575288963399721),(192,124807321936022),(193,139104194527405),(194,10404391531424638009371),(198,120410818732189),(199,9224371956933029240979),(202,1004404982089474194),(204,1860038328989442086),(212,14899749045),(213,13893116063),(215,16980238495),(219,67405731727066671241920652),(220,1121518367436087446),(222,999903583029059756),(226,47523775052016740814825999364832600081),(227,250085952787434856848778534932),(229,126457260597391),(230,3136239256746529644569),(237,138546787311701),(241,1603340847884836900),(251,470472529852196690280275697737),(252,51509734915701146394773334972493348868),(253,544992183452082217),(254,623987674226953477861527462021),(255,169878237888550),(261,2150098842696874529921138170052612),(264,881501563282706316697627066372),(265,1004424227301474462),(266,1135026966690889852),(269,138554371768461),(271,8449626711987857039533),(275,54408155911284314405404804),(279,26297162171439285639913479),(285,10847144912193109417990),(292,127005875396775),(295,12101519016052702519301),(300,66522601168904),(303,990910129817288852),(304,14698397855),(307,12953297049),(308,65894427067769522454855813),(310,12545173129390964776980),(312,1004420926617862174),(314,1513259508011958288),(315,1035947774888738918),(316,13208332681420103868489),(317,1769972931565568044),(321,1126030763625996460),(323,12483674284),(327,37480722203628425615786021),(329,126035128835731822978768913),(337,89464237222577361268318233),(338,14899667116),(339,67103426741923787264565398),(340,968391031363379333),(342,7261357684284088551168453196193858),(343,906280311418238056168472035369),(347,122058743996573),(358,238710573607624723),(360,154487692648499),(362,9150485859658302169097),(363,15973490865),(366,106114751635601),(368,3468379737510031597588),(369,1477228511835529224),(383,869295345208893585),(389,463918595073040425),(391,463918595274367017),(392,227796987340456418969676578828),(396,30528513261094473681895444),(401,8117540287063461625989),(406,9335169515514951745656),(407,127006546518176),(414,544987238133006368),(416,7449862207),(417,85837127659288651670724628),(419,1564849),(421,8818579599613347905704),(422,3726481021160122458137),(426,1950114167545806889),(427,12148129949),(434,116559574925396),(436,1135007167897313334),(439,16980041885),(440,255046176679795866753950859272),(442,138550546129052),(444,7895909108658213396501),(445,7010555477762455625873),(451,106115691372716),(453,12953575596),(457,1612349146651205702),(460,2535556246633138598867306583105544),(461,12819292332),(462,1955517018993661739016),(463,684615317376630808),(466,3468379745757778149401),(467,15385039471619370197028),(471,968378385771577497),(476,14648255077280830267396),(477,9335083947122031706276),(478,2398315440155648008200),(479,108311694327940),(480,65289927048272686871511094),(481,116008275722372),(482,124804368744580),(485,28412966742131483441569812),(488,31133566426180849974550569),(491,11953868503918762827785),(492,74961259836229473207877752),(493,812186592452325402544458235908),(496,247727118711201812),(501,954875284611965060),(502,1026932878649892996),(508,3468379739159299039239),(511,13134644785966536564804),(512,3800470679781908987911),(513,6715326495144419573893),(514,1477232909882040388),(515,12027736550504854511622),(516,9187347844052901232793),(517,1531292598621872196),(518,619039843300095640392799936662),(519,1040450275608510671),(520,1040455772629557383),(522,1477220814649892881),(524,1035941177416278150),(525,1035947224730230935),(526,9298127371192272715900),(536,1121517267924459668),(540,2941049),(541,269902968788186869195566759980),(542,12953575605),(543,14905446628855839596585),(545,106115019800604),(546,4575283464424686755886),(547,2531449),(548,15053020595190753755202),(550,112709740839044),(551,122609909473438),(552,107606942186586264648097828),(553,113809252466820),(555,194069506990109),(556,120406322233476),(557,106115624247456),(558,12953575581),(561,107605761594952350949515300),(563,11363433067675876753413),(565,106114684526745),(566,117659086553174),(568,1071986467445186736),(570,15975128093302922223652),(573,120410953269398),(576,12953321524),(577,71334740861516989099909265),(580,7895918115861831000198),(581,1612345298024800335),(582,1031444175731146949),(584,255046175499114172394724704281),(588,14027448510),(590,12953436212),(592,76171513983565690840613009),(593,1697913688058929193),(594,131402243891334),(598,138555176222792),(601,119860794826885),(604,7969916788280344584325),(610,16980123700),(611,12953542708),(614,217710752022574),(616,8523251546600273862791),(620,106115624149152),(627,414379000178401300),(628,15827752322189144653844),(638,117660697174102),(642,9187505492032373579957),(645,153933775577093),(656,3948067158065498464297),(658,14362288214),(660,116556353429588),(663,1477220814649696264),(668,9187442435589269807188),(669,1387137825644060713),(670,118209782366367),(676,69521167687169556727668870),(677,968389931113570457),(682,12953534641),(688,106114214764697),(690,1878069770868924493),(692,12101424440460527869977),(700,1004424227167240348),(707,37782732347147742702280772),(709,14647097636781151133702),(717,6641530511650326749316),(718,2951807853051380965384),(719,139102650818719),(726,69520355926838175625183392),(727,15436906723),(730,17614096554156082120614521895129235460),(732,3800421130838347235366),(734,864796143896592540),(739,765078077844845233383405953065),(740,13208364209366475923529),(742,972894623742074901),(744,13208364209364797939719),(745,188022595969055),(746,8412679167448890130457),(761,13504629007253617885254),(765,1117019166727536681),(767,2150098843603716459575852614696964),(768,7932955736241568268441),(769,9150287705672744869909),(771,3800484193329906098249),(773,1012738319093439253098075930628),(777,1639370194458083372),(778,1639378441399271468),(783,89464311009554755215458329),(784,105011481075765),(785,100617461874836),(786,1135037413527748780),(788,201218077605934),(793,1540287703248609331),(794,983009018435119845220649476114),(796,49183504813245866964854251157456994308),(797,3726625148993387438105),(803,4538385486423817625673),(804,106115154485383),(809,68916741670855888258367620),(821,126035128804232467466305562),(822,14899601567),(823,292764215905853465),(824,262471398990104467995925585926),(830,15827761329388399509577),(832,886402548850594464692928200753),(835,564566552341255224669725327508),(846,1751936540138848260),(848,8412688192242479177875),(849,1787965337157812228),(850,93997782959210404992327709),(851,1823994134176776196),(852,1842008532686258180),(854,15385071001765033975876),(855,106114684543129),(857,3514653),(858,3547445),(859,163281168121894),(860,15237379927543069704211),(861,7379566923722537549840),(863,9924825742699498405954),(865,188022327394323),(866,1139547058119573532),(867,22064925588528413144195092),(868,3481873),(869,1603338098971279396),(870,1751958533056086060),(871,14352044320389790793794),(873,981897982156013608),(876,31132533327436932286980103),(878,3514649),(879,3547417),(881,30527775260712291088408584),(882,3318043),(883,3416349),(884,3800484176835083935785),(885,1387155418165714973),(886,3547421),(887,138551887462465),(889,1035913686403563553),(890,3547423),(891,810733705035423879),(892,810733705034899477),(893,14899724399),(899,10920801280799883427865),(900,3481897),(902,3547433),(903,9335047910077265846336),(904,14942340130748496445506),(905,1783483730447679532),(906,1819512527466643500),(908,124826092304153396034289690),(911,1032472521240347736193391468550),(912,51509734935509093791522633484526100501),(913,37480722203628425615786028),(915,569517707998579937309006938246),(916,589330793551428033227013882014),(919,16980123829),(920,10330415394599735599109),(924,3547447),(925,32644797613767974040477737),(929,548888),(930,419244659253953566905695262797196106547206),(931,972895731106242695),(932,3547457),(933,16778772655),(936,10920936384940078211079),(937,886396201694690895436865437737),(939,7121199903507323617310),(940,3252551),(944,3449161),(945,3481929),(946,2941257),(948,76167972019532010070442038),(949,1040437629076996246),(950,14610298737421724516418),(951,1878068121400131634),(952,1387164216137785385),(954,981897982156210240),(955,1639378441399271473),(959,3514711),(960,1878056574514536489),(962,309515538334606165947242061853),(967,940872212773703600151911235604),(970,8744301683124866555945),(971,106115624206369),(972,32038895686787773401235486),(973,16980123831),(975,1135029716073283614),(976,1026900988382969956),(981,3514721),(982,900800198816596040),(984,954843394345042004),(985,864771401797632064),(987,1855527031841275972),(988,3121509),(989,1387164214124494889),(992,544758907138963729185699332228),(994,3481959),(998,1134987379439861884),(1002,963850593599782998),(1005,819735405523927094),(1008,1035908187637710950),(1010,684627416702812184),(1011,3468379728164182794265),(1012,116011228913830),(1013,12581165902558564524052),(1017,1396151622304055327),(1018,139103120564383),(1021,15089733919008555704326),(1022,13134568224770857803817),(1024,1117012568181407864),(1025,99135717629532080812924953),(1026,3416445),(1027,9150409303414520447096),(1030,66524010487833),(1031,869299193499558033),(1032,1540287703718486023),(1034,124825391327875845084078121),(1037,12953313437),(1040,12101528027100852330564),(1050,544996034964021289),(1053,1130509071734243476),(1067,69521425968616984666554568),(1070,1261024940040331272),(1076,169328750534692),(1079,13134568224772871036973),(1081,8191322758108935544991),(1084,138552827101249),(1085,711649014467035166),(1095,9150553451591300604024),(1096,106115154288793),(1098,2150128559605231334346751075393563),(1099,127006546518191),(1100,37056632180424777868648959363538632844),(1101,15053020596840490975298),(1102,13134545706772720951337),(1103,12751593567),(1104,14942159953224739758086),(1105,900803498021822473),(1106,4464575992129231691817),(1107,14647043593583743614985),(1111,100617260728470),(1118,1477220814515675153),(1123,8191322758109136871577),(1124,4464566976134219472937),(1125,153936527040529),(1129,16980361436),(1130,812187196989031197201966637124),(1131,16710942820),(1135,1491011),(1136,59152694578462176571797440854736879652),(1142,4612068869479248314397),(1143,30528992889953937791459348),(1147,9335052405979909374110),(1154,15052993570294320373764),(1160,1031441424804364421),(1161,544982288719847449),(1162,16980287693),(1166,13134644785966536564809),(1167,1135012665455452224),(1170,1116972980930379896),(1172,267425577478387965482737369108),(1184,7342659925882862485639),(1190,8523368657784918950023),(1191,968391028141875336),(1196,188022797295635),(1200,14499438108649850052614),(1204,13134568225872584286281),(1206,2150098845719447346883892655210500),(1208,12618036868861838114889),(1210,104465887043734),(1211,188022797295701),(1212,3416421),(1213,169330361147428),(1214,3468379737510031597576),(1215,391851652568784904),(1216,188022327394335),(1217,1387155418165714969),(1218,66526762426438),(1219,3383639),(1220,136899398795288),(1221,180875971715142),(1224,3383607),(1225,2547993),(1226,3136225745947647541273),(1227,16710983780),(1228,16980123808),(1229,154487692648533),(1230,1387164214258737193),(1231,188022797295667),(1232,170428463505461),(1233,16980476124),(1234,32039670540121858879045636),(1235,2150190453584585897409895756611588),(1236,1387137825643929625),(1237,107602515472442520020607012),(1238,2150098842696874520912291057254404),(1239,118209782268051),(1240,1121515614495211592),(1241,977365239832674376),(1242,977347095474798616),(1243,8117540287063797440665),(1244,6715317487940734992405),(1245,1067478469435760772),(1246,16980418780),(1247,4464440846204373467153),(1248,9298285031266909650974),(1249,137453383458975),(1250,33249260523596731722121289),(1251,1261030437732687889),(1252,16779108542),(1253,11953868506667541897220),(1254,100616455315606),(1255,9335034403677772824780),(1256,100617260621974),(1257,3416405),(1259,56630687752199),(1260,1855534729697820704),(1262,1878030185027371028),(1263,1873515038850056200),(1264,227806659927749071908561387532),(1268,16980345037),(1269,7969952819276588228756),(1270,4464526443736230821908),(1272,9150274193224595308596),(1274,118760678555720),(1275,968384434159108228),(1277,3416373),(1278,1121513969187749961),(1279,139102650802335),(1280,977365239832690760),(1281,3726481016211716120595),(1282,963875881494421568),(1283,128150748948012475185659933),(1284,3514709),(1285,1134990675222896664),(1286,2793593),(1287,3383655),(1288,108210962383546307593183300),(1289,7969961814377993674887),(1291,1878047778421514260),(1293,10478313601414578995212),(1294,9150553435095270719608),(1295,1771072098454196133896),(1296,68916741670855888258236437),(1297,118210453299357),(1298,16980492510),(1299,1950115267191676969),(1300,15503966398),(1301,12953493678),(1302,16980025518),(1304,169328482099236),(1306,100617461989524),(1307,1535771458297954312),(1308,869294245159436316),(1309,16979968157),(1310,13134536697924198768681),(1311,10920927384338698674214),(1312,69521425950593788385869958),(1313,1139534965237276850),(1314,1531270608053510173),(1315,8412616123095850721344),(1316,15052921508301967499268),(1317,1130526116379476126),(1318,93393320049403090404974596),(1319,1139534964633034933),(1321,3468379737511575330854),(1322,3514697),(1323,7674714813513627435144),(1324,12544240884268099321929),(1325,869295345074798742),(1326,153934379556881),(1327,10330559527381406916633),(1328,7563957791725995540620),(1329,136347764326487),(1330,8412616117598292582454),(1331,138551284326556),(1332,75264118773201901591314632),(1333,1121518367771648213),(1334,3210089293330346352648),(1335,32644723813294625893433412),(1336,1396172513025105961),(1337,1540287703248609299),(1338,138000857333908),(1339,756683907134595081),(1340,105563585519641),(1341,2287643984012358393864),(1342,3394583752916427022356),(1343,2433305),(1344,3800421132487614677033),(1345,3210116313278843166745),(1346,544965795038658580),(1347,10920927390935567114248),(1349,1261048030589820948),(1350,27808430166941764950327304),(1351,16980492478),(1352,30528070408617471045271577),(1353,995412629462950021),(1354,170427993727014),(1355,1261048030589878297),(1357,10920927384338228887560),(1358,31133566403653505653219348),(1359,1387137824704405529),(1360,1607802660835196936),(1361,89464237222577360865640473),(1362,1126024165952250003),(1363,959367336615452819),(1364,136903425425480),(1366,76169411045732989051043988),(1367,16979976351),(1368,972895731307806868),(1370,262474421489161483201370275844),(1372,113260906135695),(1373,1860047126156468294),(1374,869299193835159697),(1376,12544348967910376710164),(1377,12544348967910376710169),(1378,1062975419295621284),(1379,1544752266052009992),(1380,12953493664),(1381,7674633752569565028488),(1382,12544348966810663755796),(1383,32038895664264827462058000),(1384,1535745066797269000),(1385,963857191877664901),(1386,66498779337617298539855896),(1387,119996218156275477900427289),(1388,106115624181920),(1389,110629920827419988448559150),(1390,423388948346871828),(1391,74960153126169989732040734),(1392,106115020210300),(1393,24181209932196912868524040),(1394,12953436317),(1396,109413689344135),(1397,1139547059529613432),(1398,3136275292689568866329),(1399,3800443658184346378260),(1401,869295345208918173),(1402,106115154313373),(1403,106115154485408),(1404,25390246441303524251942918),(1405,136901412290614),(1406,102762421323924269040902169),(1407,1071983720074371111),(1408,106115691372725),(1409,3481957),(1410,972865490711134341),(1412,7969961814378463568007),(1413,7674633752569565028492),(1414,9297969744653746610197),(1415,106115154460838),(1416,102816619528358),(1417,1071983718196297894),(1418,16779108574),(1420,15385147562958698979373),(1421,12101424440460393652241),(1422,869295345343258784),(1423,31133566489232894025154598),(1424,13208364209365737611302),(1425,138551351435420),(1426,869295345343234214),(1428,1031423832416747653),(1429,16778772591),(1431,14899749036),(1433,1612349146651205670),(1434,99517749108884),(1435,869295345141809302),(1437,188022327517215),(1439,106115154485398),(1440,16980041909),(1441,3467936037169292050687899400701112638022869017),(1443,1950105371452784669),(1444,27808430103891370167140360),(1445,421967749342159459622661963987299036446724),(1446,104465887043719),(1447,139103657705574),(1450,15973466291),(1451,1544778657552711688),(1452,16711868629),(1454,14899724460),(1457,1130533264211607716),(1459,9298185943824139460677),(1460,56826646987983072070380302455825514500),(1461,16980361406),(1462,1130522268155822230),(1464,13208364209366676987945),(1466,66522601168916),(1467,1771072099553707761672),(1468,186923084324932),(1469,16778649759),(1470,170428463505427),(1471,968380035039117471),(1472,968380035039142047),(1473,74961333785352945877303326),(1474,15237474527328594223145),(1475,139102650876063),(1476,106115690315806),(1477,9150589481488167305336),(1478,9335169512215812751480),(1480,136903425572948),(1481,139102650900639),(1482,16913006713),(1483,15089819494550180372486),(1485,1116971880478416921),(1487,13208332681418425950249),(1489,972895731106570441),(1490,30528992813381748808515604),(1491,544953148775759880),(1492,3468379745756368805908),(1493,1878047778421514265),(1494,1396146124410396679),(1495,1261030437799796743),(1496,1603340847884836932),(1497,13208945173718607781929),(1498,10330505466592283009044),(1499,977398225181523992),(1500,1121515609998917656),(1501,1581233),(1505,1396172513025081351),(1507,14899576991),(1509,544975689837969433),(1510,262470492148165809933201719312),(1511,138555109081153),(1512,981897982156275784),(1513,10920927381589449711621),(1514,117660630098006),(1515,169876694179860),(1517,7969961829224622252167),(1519,122058744193205),(1521,896316943107244164),(1523,3800421132486674997273),(1524,1130507972356915350),(1525,13208364209366677250121),(1526,1004420927289032734),(1528,2695289),(1529,8412679160296561352741),(1531,1612345298225864751),(1533,215511728767022),(1535,544994935452770340),(1536,76170370389032406965518484),(1537,16980304079),(1538,4612068869477838823444),(1540,999917329072046230),(1541,16979845277),(1542,136901412061238),(1543,9335169515514481582200),(1544,120411020517574),(1545,1076486768202145926),(1546,1914052384171261960),(1547,16711868569),(1548,139105000005852),(1549,7969961814378463568020),(1550,15503728817),(1551,1950087779065298964),(1553,2072769),(1556,569517707998579934010404946054),(1558,13208332683068834127879),(1560,8412530547011919970436),(1561,106114483216537),(1562,3468402264857574285341),(1563,31133566520768538924982345),(1564,972895731307823254),(1568,1540287703718486089),(1569,1071962826938441894),(1572,1135017066924834897),(1573,4058747620860099223622),(1574,122058073063596),(1577,188031454339157),(1578,7969961830873688367239),(1579,12544240884268099248148),(1580,170427993604115),(1581,169328482099220),(1584,990910679573217413),(1585,46733807820825),(1587,106115154362518),(1588,1121513969188143256),(1592,1139528917520195737),(1594,15503130696),(1596,14899724463),(1598,1121512868870815831),(1599,8117540287063193264261),(1600,118211795476633),(1601,1387155418031472669),(1605,1130525566757953671),(1606,1531292598621872148),(1607,13893091487),(1609,972895731106570390),(1610,544987237797257254),(1612,972894631594926228),(1613,16711852185),(1615,1121518367436087431),(1616,15237474527328594370598),(1618,1071986467646464175),(1619,2150158272886700134584118252052486),(1621,62871706577752443885592712),(1622,7563957791726800871560),(1624,29140413816857),(1625,30240126771225),(1629,16778797231),(1630,999919528296767638),(1634,1261054628464951321),(1635,869287647956467848),(1636,981901280825409620),(1637,262470492037476332790507159556),(1639,959367338091905181),(1642,959366236768223379),(1645,1860038328989499447),(1647,1261037034802487321),(1651,1139547607807819828),(1652,1261030437329993745),(1653,3800484194429417627686),(1656,116010624778388),(1663,11363649242107862130708),(1664,139104060407987),(1665,954848886466486293),(1667,105565197295772),(1668,14610298740171107565634),(1669,1076464776828543126),(1671,990909029500002437),(1673,10920927384338698674184),(1675,968374537145335961),(1676,972865490711109768),(1677,11437445230550093045801),(1678,1396172513494884393),(1681,869295345208909977),(1682,4464575988282216079401),(1683,5030423856781230768170589231456276),(1685,1035941177416278183),(1686,31133566511758590756855849),(1690,7969952794534355320979),(1693,138549740380200),(1696,2150190453584401461496005454520324),(1697,107598198429891477224464425),(1698,1612345298024652847),(1700,1387164214124421140),(1701,1387164214124453908),(1704,869278299288141848),(1705,106115154460822),(1707,869295345343234198),(1708,14610298719827592028177),(1709,1387137825308483604),(1710,1139510765578272796),(1712,1531292598487629844),(1713,17614360195764928077432756408097587204),(1714,487302628465916385529092507959373980835844),(1717,137453853221047),(1718,169876224376840),(1720,13208364209364596613161),(1721,9187455922190305001496),(1723,1116978477548675157),(1726,807160482324201356930176049158),(1727,93997782959226897801060393),(1728,3800484189479467655209),(1729,869295345141801113),(1730,31133566480219647456485417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb2020c55d128d 0x23627884f50a4e 0x253204ac5911715 0x20ec01240a7827a) (w 0x33e17e89ac8177 0x941a68ae510cd 0xbcc18088d70c62 0xe442f0834b1172)) (q (w 0x17ac250882481b3 0x16ac36a88cb1846 0xd2c1808c4b02c6 0xe4406c85c507ee) (w 0x36634286270afa 0x21f2072c5f510f9 0x15f42c28b5d1866 0xb7c572808e82a3))) (q (q (w 0x58e0f483b508b6 0xbb416b8bb31ae5 0x22543358ab48313 0x16ac2458b9f0526) (w 0x169c40f8d730542 0x7cc07985f71456 0xed442f808f0382 0x24bc1e9818908d6)) (q (w 0x261c3e287a30bd6 0x5543a184ff0f1a 0x161427180231266 0x274c272816301ca) (w 0x130c02f81db0ab6 0x198c500852d1362 0x116c0b389748047 0x8c4718891011e)))) (q (q (q (w 0x130c29689d309ca 0x280402f81db0ab6 0x1022011c9b10cc6 0x22444d8808f0bee) (w 0x5444bb40f38a5a 0x13943be89870722 0x156c29684c301e6 0x198c500805f03b6)) (q (w 0x189c0bf40f39362 0x11ac49882c705ae 0x217c2f5892f0bc2 0x76c0aa8d7311da) (w 0x198c50084c300be 0x54617a852d1362 0x1abc04784e701c9 0x940a882ed08d6))) (q (q (w 0x17c0ed855b0a5a 0x23e3318a011362 0x8c2b282930389 0x13fc3c8878b0dea) (w 0x207c072885f0b0a 0x1d0c0f981e903de 0x17c0ed84c31266 0x35cc3318a011362)) (q (w 0x178449881550bee 0x2b2429685eb125e 0x3cc4714023811e 0x8e333852d0046) (w 0x17dc2f580291161 0x23e41f853109f2 0x3964a981db128d 0xbd467f85c71539))))) (q (q (q (q (w 0x546118849081e7 0x16b20b1c6511ac1 0x26642f083750722 0x6261868af50bee) (w 0x6760cc86d514b9 0x24c20ddc5eb125d 0x1a42f087bb149a 0x8c460a41c385ea)) (q (w 0x17843dd89310e56 0x6ec0e1820905ea 0x17d40c488e31162 0x24e20c4c5f70902) (w 0x6244c441bb9846 0x82454f41898046 0x174c47041c39162 0x27ec4bc898710d2))) (q (q (w 0x1b5c36a83fd0596 0x228c52e897f143e 0x7940f8887d103e 0x8242d5890b0382) (w 0x2c0c36e8140838b 0x217c0e1872b0e5a 0x16ac1048a03038a 0x24b449885eb125e)) (q (w 0x70426e8b590bc2 0x207a0a0c5f71162 0x33a40798a650942 0x2c0c36e8931113a) (w 0x70c395872d0bc2 0x22c418685eb125e 0x24ac080867b0bee 0x58c67f41c38282)))) (q (q (q (w 0x1b5c49789fb13a6 0x7c440f8ce90bd6 0x24ac08081c310be 0x6242fb88b10282) (w 0x5062fa81bb0046 0x301436b865113b9 0x213a0b1c101198a 0x5044c441bb8026)) (q (w 0x8c41e541418046 0x53c08a8c308387 0xc0459f864915a6 0x183c2308bb0838b) (w 0x169c3bc8275179a 0x158c06180eb0c6a 0x242c0e0885f03ea 0x75643e85851266))) (q (q (w 0x75452e81f1103d 0xff436a87a30f6a 0x8c418581990386 0x21f42c281c511c6) (w 0x22c449c85e11262 0x17dc29885eb125e 0x13e40e089890e5e 0x8c0c485f50cce)) (q (w 0x6720e1c141004a 0x25d416288e30452 0x18c42be81b3036a 0x1aec1ae8a2b165e) (w 0x22c40e181a3072e 0x26242fa85f71776 0x8c0c48141004a 0x17ac2828bde8313)))))) (q (q (q (q (q (w 0x27d45ac808e833b 0x6242fa8663125a 0x23e0118141004a 0x27da0a0c2f502a1) (w 0x54633b858d031e 0x268419482ab1ac5 0x163465e418985ea 0x70e23e8624831f)) (q (w 0xce20eacaf70049 0x113210ec04b0092 0x2f7c01242398286 0x97634a893884b7) (w 0x9213ac3910769 0x28b4012428586be 0x9763cd825c8527 0x254c0728003006d))) (q (q (w 0xde016884e8007 0xa662ad856310c1 0x8e214fc6950059 0x1894068844f010a) (w 0x12f432285ed0436 0x2cfc0d9829f03ea 0xd741af8ac917be 0xaec12383510aaa)) (q (w 0xc045878a2b057a 0x941b0802504ba 0x1b2c23483d6810b 0x3f42da423997fe) (w 0x9760808c8c848f 0x23e214fcb03140d 0xac647f88fb0c76 0x1142159c67d0e59)))) (q (q (q (w 0x28243958b030ab6 0x18ec43242b98e5a 0x18ec4ae42bb90be 0xa601480248597) (w 0x222c16bc1cf152d 0x193418c42d99272 0xac441c42e791de 0x1cb42748a3c8563)) (q (w 0x41c503831b1606 0xb9a17ec5670412 0x3322173c3cd0412 0x24ba19fc56f0aee) (w 0x2a4c63043518bea 0x17c64681da86bf 0x14ec23a871286c3 0x296415c88690f0e))) (q (q (w 0x23a1c1c2f50412 0x8245d24385883e 0x1474277438985ea 0x1ad44d4438d899e) (w 0xd7e1af865287a7 0xc8e0058a930645 0x237c19380cf0655 0xbd41aa40cf8642)) (q (w 0x8bc2c5838286ab 0xbd419088df05ce 0x1d7a117c55b0986 0x2af21c1c8bd074e) (w 0xf3445943d7887a 0xb9c49d43e39162 0x1c2451f43ed925a 0x41608289488813))))) (q (q (q (q (w 0xb8a20bc3ef1625 0xfc62c183f11316 0x56a21ac6971181 0x33fa21ec7370dba) (w 0x23c47c44519ada 0x1146039845088b7 0xf8c080855b14f9 0x27ec4ce44619166)) (q (w 0x11d60e78a970dae 0x132c35c81a50309 0x1b1c10381f90772 0x1c4c38a87210dca) (w 0x26844c3832111be 0xbd44c883290456 0x61617a89a90a76 0x69602f8ac103b5))) (q (q (w 0x14ba0fccad914b5 0xed2115c81914ee 0x318c42a43b983d6 0x29a415b88b307c6) (w 0x17d42f085930356 0x215223ec5eb116e 0x23c1e68c6306c6 0x122e59785eb116e)) (q (w 0x6e40718c9f0805 0xc8424588b30a3a 0x11f42fa85eb02aa 0x229c24284cc81c7) (w 0x25f442a859701d6 0x7040f881eb05c2 0x22b434683b50cee 0x23c45a83f70afa)))) (q (q (q (w 0x6e631385e11172 0x2df419382890415 0x8ac0dc83770716 0x1e3439c8763049e) (w 0x275c11a85030f22 0x22d467583f71896 0x23c45d88ad16b2 0x22e42f588b70b56)) (q (w 0x6e62be8bbb0bc2 0x22d40fb80d916a9 0x22a433383910a3a 0x178445c857d0372) (w 0x3662f588b7011e 0x1a342be865903ed 0x21520dcc3910d22 0x2b943e4802507a6))) (q (q (w 0x18c42e482f30602 0x23c0dc86270696 0x17841c888b90b56 0x40453b8b488373) (w 0xf8c01284a10ab6 0x22d45ac819d1166 0xed446081c10372 0x23c2fa83911846)) (q (w 0x6765dd85eb116e 0x11846318a390049 0x22dc06c88b307c6 0x305c41981cf0bd6) (w 0x308c460808f083e 0x140a105c59310e2 0x292a115c9810eae 0xb1434680b70172))))))) (q (q (q (q (q (q (w 0xd8c5728b2f0c62 0x268419483770452 0x9205cc2f105ea 0x20640f880b907ae) (w 0x1e4439c86df1196 0x178445c83f70456 0x6a205cc8b5011e 0x76454188b301b2)) (q (w 0x178445c808f07ee 0x364081802481b3 0x22d405c885503b2 0x17ac0dc88b68173) (w 0x2e645a80b91152 0x160c2bf891d0559 0x1e0c61b8a0f1606 0xf8c205855b0efa))) (q (q (w 0x230445988b70b56 0x20cc6118c9b0bd6 0x22e445688b50172 0x2e6047841f0bc2) (w 0x20cc0ce80e31151 0x2e605c8c170416 0x36632b86771801 0x2e445f8c231a75)) (q (w 0x40e653810a81c7 0x6760f882f11955 0x6a603580fd02b5 0x22aa093c1270049) (w 0x1a32071c69901c6 0x16f20dcc631194a 0x60e339868d0306 0x320c4b483430d01)))) (q (q (q (w 0x1bb45078b03075a 0x1df43c187490d6a 0x17ac45b8c570f0e 0x19ec2f088b906ee) (w 0x153c22f85f51162 0x28b4012810703ba 0x22cc33984730372 0x268c2bb8855122a)) (q (w 0x22fc05c88ab0c36 0x5ec391420b81c6 0x2c0c6a5819b12d2 0x1e1c3c186b50dda) (w 0x22dc08381dd18ae 0x21c42d384a90bd6 0x82c5b58b870afa 0x6e4516802508ae))) (q (q (w 0x15dc239885503ba 0x186c45989a30a9e 0x22e4456845f122a 0x22c4339867b0bc2) (w 0x22fc05c88ab0bea 0x82e00988b501c6 0x290c3c382f3168d 0x22c445b85af18ae)) (q (w 0x29a445981070a9e 0x21542f085f51806 0x22d42c688d30ade 0x17ac07188bf0026) (w 0x2dac1608a2d004a 0x300c369858d144a 0x38c45f8013116a 0x2e445584350416))))) (q (q (q (q (w 0x2f1a05cc0e3117e 0x46401240e38b26 0x11542c688568233 0x8ae18280248417) (w 0x92127c3a304c1 0xc7c0124217842e 0xb861ae80248583 0x4aa090c1210049)) (q (w 0xc34096412b861a 0x45608a8024825b 0x9208ec11d0049 0x86401241298252) (w 0xc0618080248433 0x92182c31d0049 0x88401243038606 0x88e18682228443))) (q (q (w 0x9218ec36d0049 0xd5c012431f936e 0xd5e51a80248687 0x921aecb3f0049) (w 0x2ab4012436d966a 0xf5e5a0802487a7 0xdd21f1cb290049 0x2e0c0124375861a)) (q (w 0xdae1b580248807 0x92205c9ff0049 0x1a84012443595c2 0x11f65c0802488c3) (w 0x92242c5050049 0x2d3401244438886 0x39e07380248917 0x92091c1230049)))) (q (q (q (w 0xaa4012449199aa 0x125666780248553 0x9224fc30d1a0d 0x6f401240bf817e) (w 0x12863fa8024837b 0x89a260c30d0df1 0x31c0124227861a 0xd661ac8024818f)) (q (w 0x92266c30d0b35 0x192401244d39862 0x139e527802489b7 0x2c32274cb010049) (w 0x188c01244ed861a 0x87e10f802489e3 0x9227dc30d0ded 0xb401245059222))) (q (q (w 0x149e53a8024805b 0x92295ccf10049 0xc0124037806e 0x3de07b80248007) (w 0x920e2c1c50049 0xc340c140258baa 0xc3629289508307 0x2b92296cb911289)) (q (w 0x10f4194452f966e 0x119e07e8466887b 0x14de12b85eb17e5 0xbd404786b70c3d) (w 0x14dc2f0894b0462 0x19e418186608a6f 0x299c1d982c48607 0x24da140c28106e6)))))) (q (q (q (q (q (w 0x11cc40042c5976a 0x31fc1ec43738a7e 0x2ec43dc878e8767 0x133c28d8ba287b3) (w 0x15060098bce8a77 0x283c192864f173d 0x150e3fc87ed0e72 0x1202146c28d10dd)) (q (w 0x1634345454583e6 0x161467545658cee 0x24fc0a080288aef 0x166e2d884f90bc2) (w 0x166e2cd8c171081 0x24f22d6c66306c9 0x22cc2cd85b38bd6 0x17c0ed459b8b5a))) (q (q (w 0x76e2ed802880bf 0x35c22a1c2310a85 0x150c50783770df6 0x3a416045438fda) (w 0x16d62ed89628b5b 0x21ac44b87850939 0x20a4178896305fe 0x29643c18763117a)) (q (w 0xf3402f855b0986 0x16d44ad803d117e 0x180c12e828485ff 0x21aa2dbc05f109a) (w 0x16dc06381071122 0x1e2c4e98c8d01d2 0xbfc696897112b6 0x16142ad803d117e)))) (q (q (q (w 0x4478805f0986 0x31e1848d52807b 0x42a17fc13f124a 0x274c3b0842d07e6) (w 0x169c4b187a50f4e 0x43c633857d049a 0xec09f88bf00e2 0x7cc41484af0382)) (q (w 0x7bc435855d020e 0x42c1218c668217 0x12c633410b827e 0x13740cb812d02da) (w 0x2bd4435410f801a 0x4fc17f810b021e 0x296c4cc83748217 0x43c14a8274821f))) (q (q (w 0x256a087c13f0a5e 0x1e942f789d318ae 0x15f431585a704a2 0xce432c8d6b0d1a) (w 0x1c13e83b1066a 0x7cc41484af0382 0x7bc435855d020e 0xce415e8b54825b)) (q (w 0x4b41c38a5b1aae 0x42e09f810b021e 0x43e4fd89d304d9 0xf4478810b12a1) (w 0xf3417e403d92ce 0x4b658186ca8217 0x24b20b6c5eb12a1 0x2542126c9510bea))))) (q (q (q (q (w 0xc742bc426d8cce 0xbc06842959346 0xbcc41184d30582 0x1ce452a8325117a) (w 0x19044b487bf0f7a 0xad415f82950c1a 0xa4c2278631151e 0xdf4374835911ee)) (q (w 0x22d40d188e70462 0xf3447e85e11296 0x208a15ac5eb1292 0x218c52a81ed117a) (w 0xfb46a181070f7a 0x25241e682b507ae 0x2edc0b4816b0bd6 0x107c0aa826d1772))) (q (q (w 0x11b445a8953049a 0x308c4a885e11296 0xec40de416b92a6 0x3a4160857d05c2) (w 0x315c6a182010b4e 0x274c4bc83a70f52 0xf3458d875f0ec6 0x17ac0478949095e)) (q (w 0xa640e085e11296 0x7cc64d88231276 0x254423688b503de 0x5ae0b581bd97aa) (w 0x1d7c4bc8d430525 0x25245dc83cd117a 0x17ac557824d0cce 0x25442f0894b02aa)))) (q (q (q (w 0x79c411846d116a 0x6f44a9816b1102 0x6f61b7886282d7 0x17ac4a482e7020e) (w 0xeac204872a83cf 0x7b611886e9133a 0x239c33381e71771 0x9340b6894903da)) (q (w 0x25442f0894b02aa 0x5b643c846d116a 0xe9c62b82010b59 0x1ce419541e793a6) (w 0xa5430689690f7e 0x2a3c5128377089e 0x239c3188b7b0462 0x252433983d70526))) (q (q (w 0x17d449d892d0bd6 0x17844a589531936 0x25440b6846d116a 0x5ac240416d8d2e) (w 0x199a0b5c16d11fa 0x7b64a881551772 0x2fcc6a183cd053d 0x308c2f589531292)) (q (w 0x23c45a85e11296 0x23f4236816b03da 0x23f20b5c95102da 0x5ac431816d04ce) (w 0x1a420b6c52502d7 0xde40e341ed8716 0xd2c24e8ae505e6 0xe4445a88430c62)))))))) (q (q (q (q (q (q (q (w 0x6cc54881c4838f 0x196458783350452 0x7040e3868d0d22 0x25242f08391076a) (w 0x17dc45a81051776 0x92082c8430bd6 0x22d408288e70a6e 0x254404785eb0bee)) (q (w 0x23f40b688430a4a 0x8c40ff8c5a804b 0xe6c346410585ea 0x15e02b8940838b) (w 0xb020e3c1fb12c9 0x8c42da41ff822a 0x99e142886a849b 0x1fea136c01312a1))) (q (q (w 0x1aa214ac159175e 0x12ac213403f807e 0x6e451d429f8792 0x26a15ac4b70c36) (w 0x31044a842bf8d82 0x130442042fd926e 0x1aa452442ff9a06 0xd2e1bf89a0864b)) (q (w 0x315c1e6812d0f05 0x109c00c803e825b 0xda4472403f885e 0xa64020886c86b3) (w 0x252437181bc8083 0xa42fa892d00e6 0x198c0b588430bd6 0xda65268a30837b)))) (q (q (q (w 0x3f41b481bd11cd 0x24b403981e1073a 0xa412b8bf30bea 0x5ac42185eb1292) (w 0x6f62f0894b0cc6 0x1a607e80690739 0x6f41b4c5f70171 0x10c21541bd804a)) (q (w 0xe1e08787ee86f3 0x30e21d5c4fd02d5 0x149c34643b1809a 0x102617680b887db) (w 0x1202236c13f06b9 0x131401644d382d2 0x4f449244fd8d2a 0xf341c1452f8266))) (q (q (w 0x14de1708b2e8707 0x72c026828102e5 0x195c5b6874713ee 0x14bc22686310d1a) (w 0xb841c584c5093a 0x6440738c17012a 0x163426382850b26 0x14ac393404d8a6e)) (q (w 0x1c0b8802b0112 0x594240452b823a 0x15e6293874a82cb 0x16bc33086850501) (w 0x864110830504a6 0x5d40f980bd0af2 0x474295850d02ca 0x164c2c8804d000e))))) (q (q (q (q (w 0x131424e846d0a6e 0x136170838b050a 0x2e44ad838318e9 0x9041f189450402) (w 0x2c4c32c80d90a4e 0x5d40f988290d1a 0x21ac2b182e10716 0x18dc262802d050a)) (q (w 0x47460b849d009a 0xfb205ec50f02ca 0x47405e81710056 0x13431b82e10716) (w 0x195c346402b893a 0xac297844d129a 0x163404a819101ce 0xe2c26382850b26))) (q (q (w 0x1274026863705c2 0xae1708b2f182e 0x269421d88950e31 0x10b416783cf07e6) (w 0x8c403882631636 0x17bc2ed80b912c6 0x79c3b0867f12b6 0x1e8c3d3870d100a)) (q (w 0x8042d387af0f4a 0x5a44148527095e 0x196433484810a8a 0x158c4b381550e86) (w 0xec0e4845f0afa 0x2e2026c2a10e96 0x80410c895b0706 0x20a432c852707c6)))) (q (q (q (w 0x249408e85450e96 0x22240c880e7009a 0x14dc2c9858d012a 0xac28f8a01128a) (w 0xb4435838b0ac6 0xa1417084c7093a 0x305c23688f1098a 0x1e2015c4fd0756)) (q (w 0x1a544a2404d83e6 0x261c25789d880f3 0x7cc2c28b3b1052 0x1abc1da88890382) (w 0x12741c582df0056 0xb8414289370532 0x426e84c5005a 0xb7c24e40bd8056))) (q (q (w 0x19dc312872881b3 0x31e4318874b089e 0x36435780e78bd6 0x1274262802b09f2) (w 0x2f617080bd0716 0x129c32285ed0c49 0x2cec4c387a30b4e 0x7042be844f1112)) (q (w 0x12043188c790d5e 0xa6424e838b0aaa 0xb84142802b09f2 0x1374262802d098e) (w 0x2f406cc0010bea 0xc7c03c40bd8056 0x165c25f85470866 0x1e622784990426)))))) (q (q (q (q (q (w 0x191431285bf07d9 0x31e4073844f00f2 0x12741c585450c62 0xb4170802b09f2) (w 0x155435780bd098a 0x17b44ad402d898e 0x22240f4848080f3 0x36606c802a817b)) (q (w 0x364073c52913e1 0xb4090802b0046 0x48407340d9883e 0x199a073c02b005a) (w 0xb4073811d89a6 0x48608e802c81cf 0x3640158001126d 0x2f206cc12101ce))) (q (q (w 0x261c4b885850002 0xb407483610efa 0x48401580e70986 0x401540bd81b2) (w 0x1fe03f80b88003 0x30743578b3b1111 0x258c0d2877d130e 0x464074800110d6)) (q (w 0x39c01580bd005a 0x2212000c02d023a 0x2e417686af1676 0x17842f589550f0a) (w 0x130c566877d130e 0x23aa015c001020e 0x17ac57a8955045e 0x219c0f785610172)))) (q (q (q (w 0x17844af80010056 0x2a0405c402b8046 0xac00085f705ea 0x2244432402d8046) (w 0x2f62f5860711d2 0xb405e810715dd 0x8c01580010ab6 0xb610483828057)) (q (w 0xac05ecc1702d5 0x17c05e402b8cc6 0xd94015c6630056 0xbd458f40d98cc6) (w 0x198c05e40e78462 0x36407380b8817b 0x2394331852d0002 0xac05e8023004e))) (q (q (w 0x8e64d802b0b66 0x23c434a891511e5 0x1d1c649800f18ce 0xf0409e8023031e) (w 0x331c05c402b929e 0x257454282010412 0x9ba05ec0010d2a 0x2e41768227052e)) (q (w 0x258c000895b07a2 0x2e206cc023126e 0x406c85ef020a 0x29c4b1817101d2) (w 0xfbc09e80230056 0x36609e8c3900b2 0x2f2073c13d0a25 0x3c24684791346))))) (q (q (q (q (w 0x3a4015818f0b22 0x13bc06c813d02e2 0xcf2015c74701ce 0x3c2b886951892) (w 0xac2a7853f0b22 0x5cc0e0804d0afa 0x3a015c0d9027a 0x144a026c5710ad6)) (q (w 0x30e2015c13d0056 0x253c09e802b13ee 0x2f626c80b88057 0x2e206cc14b0671) (w 0x2a4c0db40e79192 0x15f40fb41058b2a 0x7740e988508233 0x2e40098028823b))) (q (q (w 0x2222090c5f70bd6 0x48644581210d32 0x1eb20b2c575067d 0x4c3ea852301ce) (w 0x360413b41698f42 0xf040738bd10bc6 0x114c00987d502d2 0x2e43d0844d08b2)) (q (w 0x13cc0748a8481cf 0x39c3d8851f0782 0xf0c00987d50412 0x39e05c87a1077e) (w 0x39c00086990f65 0x1f52073c5f5124a 0x2444b441698026 0x5c661187cc8123)))) (q (q (q (w 0x24920bac0290171 0x1ecc60b81a58d32 0x5a63e6816902e2 0x4aa0dbc0130f99) (w 0x5d427984ef0aea 0x69428e85eb0bee 0x1ecc1e181690fca 0x1f543e683bf02e2)) (q (w 0x17e4073412b836e 0x2e2073c7cd0bda 0x73c5ba41698bf2 0x1a643d98b9310f6) (w 0x249407387e50202 0x11644e78bd10bea 0x1ec43e68453089a 0x308c3d940e78256))) (q (q (w 0x1b5a0bac7cd0d32 0x7841e68cc51756 0x1f9431d8368834b 0x20042f587a1182e) (w 0x273c3d880e702ea 0x11343e684590256 0x17c01440e788a6 0x2e460b87e50f62)) (q (w 0x116409589cf0bee 0x1f340738453089a 0x79e00981bc836f 0x17a113c0011aa1) (w 0x125c1b9422f9586 0x1f60f5807c8483 0xc8a12ec25d00bd 0x12ec0ce4263824a))))))) (q (q (q (q (q (q (w 0x9de1808b24833b 0x10ea14cc2370801 0x49408242cf8bfa 0xa0613e8280820b) (w 0xbb61e6858700bd 0x2e2172c2e50171 0xbac05c4217842e 0xc162f780b885d7)) (q (w 0x2e218fc5e50171 0xb6c05c42ef85de 0x22e04580b885b7 0x2e2043c0870171) (w 0x1ec05c40838106 0x86610c80b880f7 0x2e211ec23d0171 0x91405c423f847e))) (q (q (w 0x9ae13580b8848b 0x2e2121c2430171 0x95c12940b984de 0x94612b825084a7) (w 0x88a112c2570449 0x95c049422384ae 0x6dc0ba89248127 0x6de27387da82eb)) (q (w 0x8c43f9840b10f5 0x11342298459139e 0x1ecc33287f90e72 0x176c3f0830502e2) (w 0x1f342f589250256 0xf140db817501ce 0x39e3e683c301ce 0x1a5c3d9412b8d2a)))) (q (q (q (w 0x5d62f5892482e3 0x1eca0dbc0e70d2a 0x310a12bc8dd0486 0x2d54199426f8722) (w 0xcf6204846a8647 0xab219fc06712d9 0x1a5c0734361853e 0x249401187b306cb)) (q (w 0x23c0b843738256 0x2b4332892482e3 0x18ec18d89fb0fde 0xdcc3f281010412) (w 0xeac0db87a08757 0x6de095892506d2 0x6de0db8b590f61 0x6de0db812b1249))) (q (q (w 0xba411186430b85 0x15ec04643ab8812 0x1fa4226881b099a 0xdc412782290672) (w 0x21ec3d087db1712 0x2f9c2f58073061e 0x178404787e106d2 0x19ec3d9812b124a)) (q (w 0x1f541b987e501ce 0x2360738697036e 0x17ac3d0863b02e1 0x1ec4095892506d2) (w 0xdcc3f280e7011a 0xda418780ac811b 0x53a056c5e10fc2 0xd7412d812b8366))))) (q (q (q (q (w 0x13e41b287b303aa 0xdcc05687db011a 0xda449240ad924a 0xdcc01487e4829f) (w 0x5d40a780ad011a 0xe5c5148a40815b 0x39c34a80ac829f 0x132430587de81cf)) (q (w 0xfdc50782ad0be6 0xcaa0b8c98714e6 0x8c45b88d250682 0x5740e081d482eb) (w 0xc1048168836f 0x2e5411c85ed12ba 0x20444ac86a90eaa 0x161412c8b750032))) (q (q (w 0x257402f8927039e 0x1fb44c387ef12f2 0x13e449c85ed0cca 0x25742f689388473) (w 0x2461f980908683 0xbae0f882eb15e5 0x1ad418e89830191 0x32430181588193)) (q (w 0x2782064c1550dbe 0x7400b83110ca2 0x17844af40178036 0x1934494401b92ce) (w 0x8243f584e50ca2 0x211c0118900803b 0xb6c14343118bc2 0xcfc51f42db85ca)))) (q (q (q (w 0xde413242e59536 0x19e3af870500ce 0x269444d82b30625 0x10fc255848705ee) (w 0xf34689842f0856 0x4243538b970412 0x1852132c2e701ea 0x350c3fe8407086e)) (q (w 0xc4c39582b91606 0x8241e6827305ee 0x17643168a3a84e7 0x2c0c4b78a3d0b52) (w 0x8241e6872b0572 0xaac0d88ade8567 0x23c411d82f3027e 0x258c159899d0626))) (q (q (w 0xfcc2028493030e 0x41c435816b0882 0x1bfc370875f0de2 0xb9411483ef000a) (w 0x1f3c5cb875b04e6 0xf3410480670b16 0xb9c07a81090e0a 0x160aa874312ce)) (q (w 0x1e0c395897b14b1 0x226c46a889d1606 0x2e5c3ad8423000a 0x824033826505ce) (w 0x259c382875f079a 0x118a002c1550e86 0x1e1c3c186b51606 0x12a44d2889b09c6)))))) (q (q (q (q (q (w 0x2e5c0028427053e 0x5543a1875f00ce 0x42410483cd12ce 0x2804153400585ce) (w 0x115422584f9126e 0xf9c09284f48213 0x189c0f64187899e 0xfdc2818abb0afa)) (q (w 0xb7405941b1930e 0x5cc09d80e68167 0x4c469a413b9a32 0x4ec10e80e683db) (w 0x2c2408680e68277 0x4fc0f78c1b160a 0x8ee03f802a843b 0x39a06cc24301b1))) (q (q (w 0x2f4c19242658222 0xbe418b42738e0e 0x2a4c63f429f81da 0x30442b68150854f) (w 0x9420a8c53b054e 0xa9e4d783350742 0x8a432c8b2b1665 0xaae1c88c671aa6)) (q (w 0x19dc6a981611801 0xcca0b0c6570cb2 0x12ec06842b384a2 0xb766148c388573) (w 0xaa172c3e91561 0xc4e26780071426 0x8ee00384cf0475 0xc5e10480211a85)))) (q (q (q (w 0xc765f18c550159 0xce094803306ad 0xec216ec4cf05b9 0x50c15343258092) (w 0x8f414342a78612 0x22bc1cd83070672 0x5840b38d52867f 0x140424784fe86af)) (q (w 0xdce0b3816086cb 0x31a1bcc4090d5d 0x124407340c78262 0xc6e6b6831a8263) (w 0xb8424e823d04ed 0xa4c23981b884ef 0xec6339861b0d06 0xefe2c6856f11a5))) (q (q (w 0xa4c3ba86310ac9 0xf066118c030762 0x41c1c3c3870cc9 0x15ac1e2c8fb0787) (w 0x26f4387885b0a9e 0xf461e08c231806 0xf443ba89150789 0x26f4387885b0a9e)) (q (w 0xf161e08c231806 0x106429a813308f5 0x3ec5ba43d18416 0x144a1f4ca7907cf) (w 0xfa441c85230266 0x16342b588fb07a2 0x1c3c42d84d70cc6 0x283462b43d18b8a))))) (q (q (q (q (w 0x23ec083816911f2 0xf443ba89150762 0x216c2a783c511fe 0x24021f4cc030e1e) (w 0xfa607383e9063e 0x27a43ba858d11a5 0x27b21f4cc0307d2 0x234a1f6c1070aba)) (q (w 0x163458a890107a2 0xfb21e8cc030ce6 0x111c4ce43ed8412 0xfb442d836f1aba) (w 0x1dd448a83b111f6 0x300c47f83e907a2 0x1c8a1e8c0e7078a 0x29545bc820d1422))) (q (q (w 0x274c1d386ad141e 0x16ac3f787ed0fee 0x308c1e843e9879a 0x10063108b6a87a3) (w 0x5341ef808904d1 0x164c28785090016 0x2460184010b1a 0x28443388090829b)) (q (w 0x16ac1c9823707d2 0x240447d88f9148e 0x2454611890311fe 0x1634313800b08be) (w 0x2a541bb8b6b151e 0x25e45078a55064e 0x1fb43fb873913a6 0x53433287f90fde)))) (q (q (q (w 0xbd446f80151806 0x4c29286950d32 0x73c0808b74802b 0x21dc47d88390123) (w 0x164c00589151846 0x5362008c030b1a 0x308c47f86e91201 0x23e211bcb6b06ee)) (q (w 0x23fc48088fb07d2 0x117c4698c230a9e 0x302423d800b0cca 0x8dc0b48c030832) (w 0x361447d423791be 0x19145dd88ff1202 0x219a193c3770d12 0x24fc4aa836707da))) (q (q (w 0x189c21c8d711202 0x9a41f78327151e 0x148c25983df02d2 0x2c30d89150112) (w 0xa3a044cc030b1a 0x16ac4b486cb1422 0x291c5bc890104d3 0x308c47f88fb11f2)) (q (w 0x274c4bc8a0f14aa 0x19943f787ed0fee 0x2c22f89150112 0x540a682370b1a) (w 0x14941e883c51806 0x237c34c86950026 0x5461188dc802b 0x106423d40158d32))))))))) (q (q (q (q (q (q (q (q (w 0x163426a88c7027e 0x23ec2b588d28113 0x21dc04488390122 0x19cc2c6824f1ad6) (w 0x15741e140919806 0x245447d836f10b6 0x308c60180910016 0x4c29283d1002a)) (q (w 0x2cbc05f40158d32 0xec4005858d1486 0x16bc00a840b06d6 0x14941e883c51806) (w 0xc7a00ac6990026 0xec41b7885b07da 0x1992048c91511f6 0x237417a831f01c2))) (q (q (w 0x308c1d888ff0122 0x18ac2b2800b0123 0xf1460183d1002a 0x5634c80130a4a) (w 0x18ac2b28091001d 0x1344d140919806 0x216c38789a281c3 0x183407088fb07da)) (q (w 0xe1a070c20917fe 0x345c42d84c10aba 0x3446e825706de 0x291c5d8414d800e) (w 0x6e422f84b70c2a 0x1f3c1df8a3b001e 0x1bac106858b10b6 0x1ad44bc8a3118b6)))) (q (q (q (w 0x53433287f90fde 0x23d401d86731a02 0x23fc048890101c2 0xd3c2a640919806) (w 0x16345b582a511ee 0x186c071800f09aa 0x300c33980910c3a 0x1c3c1e1885a8123)) (q (w 0x300c1e280910a9e 0x234c2c6800e8123 0x1366018915009a 0x13447d80910781) (w 0x4c29280151846 0x2dd200ac6950d32 0x54a048c84f09da 0x1912070c24b0826))) (q (q (w 0x5a44b2895d0f2a 0x3c2f185ed096e 0x11c42e1414d8aca 0x54e11185fb0c32) (w 0x11ac5b38913109d 0x5340708153060a 0x159432a8591001e 0xe543188cbb18f2)) (q (w 0x2b94221836305be 0x1c5ca8663032e 0x1a5400a84dd01ca 0x3661c880d881c3) (w 0x25741f68029006d 0x3ec03a414d80be 0xdc07d807680eb 0x384020886d0786))))) (q (q (q (q (w 0x1de00a869509ba 0x6fa070c5850331 0x19e4604819300a6 0xe5c5118261028e) (w 0x3444589c10f3e 0xdfc106818880a7 0x249c4d080af01da 0x9e42d340fb92d6)) (q (w 0x108427a85f30a9e 0x1f7410883c7084a 0x7c443688a10dfa 0x283c3d580fb0902) (w 0x1fb43fb873912f2 0x6441587f90fde 0x1bc332825901d2 0x251c49381cf16ea))) (q (q (w 0x147c11d40198b56 0x3644798019109e 0x664a3803b099e 0x941fb85851309) (w 0x5a449c801900df 0x26fc415401992ba 0x21b40e081eb01f2 0x206c00183b5109e)) (q (w 0x222c02983970d5e 0x24e420483050032 0x1a645ca894702d2 0xc7c4b240198d2a) (w 0x23ca00cc6950032 0x3161bb8391018a 0x2c4c47982291929 0x19dc2cb849b0822)))) (q (q (q (w 0x3143468a290caa 0x68c31580250b0a 0xa40e78a90818b 0x8a43a3851f109e) (w 0x51e26784f912ba 0x1ce44bc817d019d 0xa2433287f90fde 0xddc1c8838b11e6)) (q (w 0x51c2ec8b130b52 0x18ac4b580c50826 0x178c49c85db12ba 0x51e4ce8226818b) (w 0x55454585331441 0x1fe436f86b5028e 0x196426888f30cca 0x14c1cb868d0cae))) (q (q (w 0x178c49c80c51116 0x198c31585db12ba 0x5d2062c947000e 0x1fe43f68739141e) (w 0x283c15541538cca 0x5140bac6650fda 0x24120c4c15311e6 0x200c2d282950e62)) (q (w 0x7e20cbc3f70ad2 0x65c0dd81e91b06 0x1fdc22f86df14aa 0x514332800f0ff2) (w 0x6ac34a84db049e 0x15f440a4145872e 0x19943f681e98a86 0x24e41fb814511e6)))))) (q (q (q (q (q (w 0x940c4895d0bda 0x2e5434c888b00a6 0x6434a8947124e 0x5160e78bca80a7) (w 0xeac32241899272 0x16a4313811b01be 0x35c430c8c9909de 0x3c24683ef173e)) (q (w 0x324c28a8a0f11e6 0x4f43f683130416 0x89c42786650a3e 0x24e403784cf0312) (w 0x251c003895d0bda 0x23ca06fc0c512ca 0x213c28f831303f6 0x1f4c3bb413d844e))) (q (q (w 0x1cc414f86a904e6 0x1b7c38686b508d2 0x199410487f917fe 0x4f401481cf114a) (w 0x251c01d892709f2 0x1da40ba403b8b62 0x8e40a981bb11e6 0x37c01d802500de)) (q (w 0x64062896500a6 0x1a64006800700ee 0x6600a8b950d2a 0x1fe435a899f0f75) (w 0xee33287ed130e 0x25742f68c411271 0x1fb44c385850076 0x944633403b8cca)))) (q (q (q (w 0x7a2029c1371b06 0xd02037c7ed07ee 0x14c479806f02a6 0x1714332803b1116) (w 0x14e35a81468077 0xed423583730669 0xe44137868d0492 0x25743fc805311e6)) (q (w 0x18ac60e85db0cca 0x6ec113803b12ca 0xd7c600403b928e 0x2a2c16c80e90356) (w 0x107c34686570cee 0xe5c16c40538c56 0x19943fc86df00a6 0x198c20f85330bb6))) (q (q (w 0xb8c0b8405382aa 0x1fdc4bc8a5502fa 0x19942d587ef0fda 0x1be039892712ba) (w 0x1b7c52a8197036d 0x199403987f90fee 0x85422f806f0b62 0x222c5c481ab04c2)) (q (w 0x25941878be711e6 0xec4a3892700a6 0x2e5400c8699004a 0x33fa029c695002a) (w 0x2be45fb844505ee 0x117c5ff829f04e6 0x21410a8209114a 0x222c47981ab049e))))) (q (q (q (q (w 0x249c11c8153185a 0x283c3fc86b50e1a 0x17b44ae86650fda 0x178c4b2406f9272) (w 0xec029893900de 0x645ca8699004a 0x1c7a01dc695002a 0x1fbc234870d0ea2)) (q (w 0x19944528bff0ff2 0x257427c80290412 0x23cc09f82aa80a7 0x19943f684a3141e) (w 0x25940298227109e 0x24e42f6895d0bc6 0x1fe451388f280a7 0x89c42786650a92))) (q (q (w 0x53a037c965083e 0xb6203bc88b0f3e 0xb8407140c58346 0x1b7c0fd80c51116) (w 0x1bc4b2841f0ff2 0xca44c980c481bf 0x37c33240c59116 0x16342848c0081bf)) (q (w 0x68c0a48076827b 0x19943fc86df05b2 0x107c03780df11e6 0x1a3432c8d5280df) (w 0x2a4203bc62b0722 0x76c0e780df8452 0x4fc287884f1626 0x28a44ae879f00ee)))) (q (q (q (w 0x18ac27c83910bb6 0x222c3cf80dc80ef 0x176c1aa895c828f 0x51411386650ff2) (w 0x1bc03b88f3028e 0x1a5401d894700a6 0xee00c8015172a 0x32ec346862b04a1)) (q (w 0xebc09f8d530cb2 0x2d9c3c040538722 0x19942ed87ef12ba 0x23cc0e382270bc6) (w 0x394113884f00a6 0x20d44b2406f89ba 0xa203bc6270c56 0x24e42f68b7509da))) (q (q (w 0x1a443cf8145039e 0x1374072805f00ee 0x265424e407782aa 0xe5c1ca888b039e) (w 0x24203bc07706ee 0x21b4511888b039e 0x107c04285ed029a 0x2160aa84dd01ca)) (q (w 0x73c4368a231115 0x3940808ba700ea 0x110a048c07309ba 0x21449c809100ea) (w 0xec037807711e6 0x6400a8b950d2a 0x7c41f3886c8077 0x7045f880db1056))))))) (q (q (q (q (q (q (w 0x2d9c48989390902 0x2dd2037c30502d2 0x1fe439c81cf01f6 0x1d6057820f0cca) (w 0x288c03bc80d10d9 0x2d429280751116 0x1a5449c8665172a 0x18c411e832280eb)) (q (w 0x2145728076810b 0x259403a88f30722 0xc1418f816912ba 0x5401d8b950d2a) (w 0x864284813080eb 0x16342938c010322 0x10d40718b2f1976 0x133c263828505c2))) (q (q (w 0x251c03a80f70006 0xec00c869500de 0xb72001c015172a 0xfdc292851f083a) (w 0x19943fb8a55085a 0x174043808b1892 0x1be34a893912ca 0xfdc1e38ca10f6d)) (q (w 0x9408f80390b0a 0x203c2a480e71892 0x8a412a8391018e 0x259449c806f0172) (w 0x222c34c831f02d2 0x102423583750d5e 0xa6c01ccb950d2a 0x13dc0b3833e80eb)))) (q (q (q (w 0x28c05c811f04aa 0x1bc052803108fe 0x7cc18f81690072 0xdd403a838b076a) (w 0xc65ca840908d6 0x9ac58880af11e5 0xc414b82870402 0x213c23583750032)) (q (w 0xc113803b0812 0x6600a8b950d2a 0x102423583c310d9 0x11ac00c89470082) (w 0x10240018227109e 0x1a5400a8b950076 0x19142fd82da8007 0x7c35f809a802b))) (q (q (w 0x660cd819f02f6 0x213a00fc17d16d1 0x23ca018c9470596 0x61201cc965061e) (w 0x2c073403b8696 0xaca005c011001e 0x10242aa8007060e 0x3e0f683b50276)) (q (w 0x1944264846716d1 0x21c046401192e2 0x281447d406f80fe 0x3d4270803e80eb) (w 0x322c6098510807f 0x1de34786910cae 0x2a03fcb7904d1 0x21457240878c36))))) (q (q (q (q (w 0x7bc08b40858722 0xefc15a800a8123 0x2e2051c6731806 0x2a052c331068e) (w 0x159400540af8b1a 0x2e660183b1016b 0x9f41d08d0b0505 0x3d62c0810281b7)) (q (w 0x1a4c19d82bd04a1 0x103202bc65f00ae 0x52432c89cd0cbe 0x73c41c40f78a7a) (w 0xe0438940fb97da 0x145a067c0cf06fe 0x15e09f88c700ae 0xcac19482fb0f31))) (q (q (w 0x45e1c8880e8207 0x4c646e8001106d 0x21d413882b710b1 0xec4057413b91ba) (w 0x2112057cb6b1806 0x18c414941458002 0x51447f41478172 0x1cc1718010828b)) (q (w 0x14c2a58bda8023 0x62c046414d8722 0x28403d80830342 0x2361778cad0ae6) (w 0x15669580550a31 0x10640df800d0325 0x3420a7c1cb0836 0x288c0a741538106)))) (q (q (q (w 0x19dc597827f10e6 0x18bc51480771ad6 0x94203bc3910d22 0x196402c80db01ee) (w 0x524439853d139a 0x123412f40598746 0x3de0f080fa81b7 0x21da07dc11b1931)) (q (w 0x47608e885b0392 0x53e40b863b1049 0x256a0b3c209074d 0x2c0c1344171860a) (w 0x285c395875f0f86 0x17420bac3cd062a 0x18a45cb803f0eca 0x154444d87110fba))) (q (q (w 0xd14222403f8ab2 0x1bd43b783ad035a 0x29bc3b3875f0e92 0xfc1f980ab084e) (w 0xdf4414817509be 0x258c44484bb0b56 0xa8418f8aaf0372 0xbd41e6861b1476)) (q (w 0x23c44ad8801126e 0x26f460180a3077e 0x259c491867306de 0x16642d185a106d2) (w 0x15642a8867b0a9e 0x234c48a8094807f 0x25140bac54f0157 0x251201fc369007e)))))) (q (q (q (q (q (w 0x29c056417d8156 0x5f2053c4cf0222 0xfc2a7886b0aba 0x234c2c68086807f) (w 0xfa043cc031346 0x200201fcbcf06d2 0x2e8c0a883b313d6 0x5f6267851b111e)) (q (w 0xfa0c2c3f30ed9 0x164c02c403f86d2 0x824010889c80b3 0x195c02a8be88043) (w 0x524647868f1482 0x25ba0a4c5e10746 0x256a0c4c69702ea 0x24dc31d818b8bb6))) (q (q (w 0x25bc01f89630146 0x25142ae886b0d2e 0x3cc4ad41918312 0x6441b789bd11e2) (w 0x25142ae810110d6 0x25bc01f854f0312 0x13407341898d2e 0x2edc56a8c610222)) (q (w 0x153c27c8945099e 0x624426869712de 0xf343c08004809b 0x26f4051895b126e) (w 0x25bc01f854f09f2 0x21ac0c4884d0d2e 0x2592026c04d0aba 0x178434b854f010e)))) (q (q (q (w 0x21c4a34189809a 0x1a5c026854f16b2 0x64e2a780868323 0x25720a4c5930291) (w 0xc620cbc1930bd6 0x6b61048a9d0ca2 0x16c40c980310959 0x6120cbc4dd032e)) (q (w 0x19c2d084270b16 0x6b43de897914aa 0x1d0c5b38939113a 0x2574104896b02aa) (w 0x17ac2fa85510ab2 0x6240c881970326 0xfe01f8697009a 0x362f0800d054d))) (q (q (w 0x23ea026c63b12b5 0x156c49f4067923e 0x282c420418592ca 0x22740398aa08313) (w 0x23fc1ee88f906d2 0xf1c074848d0016 0x10c407b858d0b22 0x24040338a6b071a)) (q (w 0x22ba033c5e10a9e 0x32ec32c86670a12 0xe44572836316ba 0x156c06240f78082) (w 0xbd41188a230b36 0x23c20f80f706b2 0x1062f081850082 0x3161f983fb048d))))) (q (q (q (q (w 0x19c1b48b590081 0x1045ac81888083 0x5d4020c03f0326 0x3de2ae86c480cf) (w 0xfc4838067128a 0x28405940678082 0x682059c1e50976 0x7c404e8353032a)) (q (w 0x2cba004c1250012 0x61c04a409d86c6 0x25142b1886b013a 0x153c033896f0ab6) (w 0x496020803f120e 0x5d622487fb07c1 0x61602e819d05a9 0x5d41f984a90b39))) (q (q (w 0x5d60e782f50db2 0x5d44788a1d067d 0xd8c5978095030a 0x157c4918967024a) (w 0x288c444884d0aa6 0x158c435817d126e 0x19c4b7855b128a 0x241c18f89630a9e)) (q (w 0x3592092c041007e 0x1a342d483150c4e 0x170c5b189fb141e 0x81c36b86d50722) (w 0x57c47882010406 0x258c0748175073a 0xf9430c85db01b6 0x154c2af892312ce)))) (q (q (q (w 0x25140be893700e6 0x22240e7854f0ab6 0x21ac01f89071446 0x1c2431c40db8ac6) (w 0x167436d8043018a 0x8240398a971522 0x11d41ce80ed01fa 0x259c06d895b0412)) (q (w 0x1cc2a9855f1246 0x156c4a2817d126e 0x288c44481cf0a9e 0x158c435803f120e) (w 0x34c0238092818b 0xbc4004819d0142 0x129c257882903e2 0x2542c68591018a))) (q (q (w 0xfc4838a23013a 0x2134092817d126e 0x156c4a2856310d6 0x1042a7806712de) (w 0x10624188288013 0x2b54630823b04c9 0x13e44a284cf176e 0x153c1b38d7702aa)) (q (w 0x12342978c92808f 0x25145db8c6109de 0x195c33a886b0aba 0x153c27c8c1906ce) (w 0x23c2033c90702aa 0x258c18985ab0712 0x44405380ad078e 0x2b5463084ef01d2)))))))) (q (q (q (q (q (q (w 0x13e44a284cf176e 0x241c00481550a9e 0x19c4ad80f7007e 0x241c004896f008e) (w 0x46c56a403f807e 0x158c4a2886b099e 0x153c27c803f0ab6 0x2460b800902aa)) (q (w 0xbd4658886a8013 0x11e2c98076807f 0x19e5bf865f02d2 0x2b425d80c102a5) (w 0xc2414d80950b22 0x1de19a833f1482 0x13c25d809f01a1 0xae4400404f812a))) (q (q (w 0x19dc14d862f094a 0x13c6b58b2f0d22 0x7d403b8a1d0106 0x3641c8837502d2) (w 0x308c204806704ea 0xc7c426803f11e2 0x169a027ca23007f 0xb5425780cd034e)) (q (w 0x1de41481cf126e 0x14ec0a885730015 0xf82041c51b02fa 0xa2c5184093839e) (w 0x268403b838105a6 0x27ec4c886c90f5e 0x1b5c36a86db0dbe 0x1de49b88291196)))) (q (q (q (w 0x1dc22e81f10179 0x24dc36c89610e3a 0x24c08089450106 0xbd41d489230012) (w 0x222418f8963039e 0x13e01f884d009e 0xfc027808511e1 0x300c19680aa807f)) (q (w 0x1de34b896f009f 0x1b5c6624085920e 0x214049c945021e 0x784004886b01f2) (w 0x216426803f120e 0x315a04fc5750155 0x4044ad80c90f0e 0x27c6078945137a))) (q (q (w 0x2434b896f1806 0x21449b890703c2 0x24a042c03f109a 0x24e34b896f009e) (w 0x241c0f0800901f2 0x1a5c051896e814f 0x214053886b0147 0xfe01f8907109a)) (q (w 0x24027810f1289 0x764039815f0dae 0xfd434e408581f2 0x35043e582cf0b9e) (w 0x22244b1861302f6 0x133c02385db08de 0x2514478867f12b6 0x193c17c8209040e))))) (q (q (q (q (w 0x316c0cd819f0c96 0x25bc4d48a9f021e 0x20145078d5b010a 0x1b5c36a86e713f6) (w 0x2449b807302be 0x3e40ec892312ce 0x8245eb8a9e808f 0x11c07c85ed12b6)) (q (w 0x21ac0ec803f120e 0x7640048093109a 0x11e426886b01f2 0x11a042c90706ce) (w 0x12bc0204093813a 0x15cc30c83e5094e 0x24c2be80950b4e 0x22240e789370012))) (q (q (w 0x1ebc42680471446 0x8241ce40418dbe 0x57c020895b0127 0x73c01f893700e6) (w 0x21340238a231112 0xfc0208a96814f 0x288c44481cf126e 0x10b2020c84d008e)) (q (w 0x1c4c25786a30086 0x344c5518b19159e 0x1c243b188690546 0x1cc36b86db13f6) (w 0x256c54b80438412 0x29c07e80ed0082 0x25bc5118889039e 0x248c4b38009010a)))) (q (q (q (w 0x213449b8047007e 0x43c36b4041920e 0x288c44481cf058a 0x241c02089450202) (w 0x213401f80470012 0x25144de804c8083 0x25bc601804f181e 0x213449b80410d2e)) (q (w 0x58a020c047007e 0x73c2f6895b0412 0x2144b78a231112 0x21344838083128a) (w 0x28c0208047007e 0x21aa01fc0470082 0x7f429740419036 0x2edc26782dd0416))) (q (q (w 0xb92023c4f902aa 0x1644084404d823e 0x4e432b8056810b 0x15e29185930746) (w 0x2f0c2e783f31349 0x29141e783c90c9a 0x1f0c3968a0909d6 0xbd408786eb0e66)) (q (w 0x8ec02340a7820e 0x13e40aa8bb7120e 0xaa055c03f009e 0x133c0268047064a) (w 0x13c27c8155176e 0x1a94538402b807e 0x21ac055802b12b6 0xae4788963120e)))))) (q (q (q (w 0x8d41fd80610089 0x225400c86a90152 0x28440bd81770892 0x283c3b1860f0336) (w 0x1df43c183d90dda 0xf34107820d0f0e 0x256c09685ab18ae 0x724611896f060a)) (q (w 0x2420486af1112 0x258c01f892312ce 0x21ac083890711e2 0x11e11880a6808b) (w 0x258c0158945008a 0x24dc43589670012 0x13c4a2402b91e2 0x176c173895a808b))) (q (w 0x24dc4358045020e 0x26404b85fe808b 0xe2a026c0711536 0x12ec1da8645053a) (w 0x5e4026882903e6 0x259c50d819b02ee 0x1acc39587091246 0x1360e4899d0e5a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953264180),(1,121),(2,566271067727816741091799599011405798744105),(4,118205553811509),(5,14631420108),(6,1121514516997365801),(7,4665489063319276675262625850065049),(8,31243255239406099305660260479749271350616248360985),(9,2072663),(10,614090199279714842849350058170),(11,227806658857675784396950544389),(12,25942869597531857995722190437812007971596433260560),(13,8053940326),(14,32644723786275775565864980),(15,32522225002338045732422784296418543331418613235753),(16,3800484180133484503060),(17,16711688345),(18,14362001472),(19,1121512867729973332),(20,1026867997530464281),(21,5030607099110827861722076019163189),(22,30528771529025053276839953),(24,623990696393653794982947364905),(25,9187446939737511731252),(27,138546787024920),(28,76170812957718852141654057),(29,562197983985471634641442914174964418732057),(30,5030515472806618623608389731000351),(31,1117010915289399349),(32,1116998821131255836),(33,25669016446495397608985696659664795289927712653316),(34,5132063717806757249377229922017321),(35,2150190461443599979697052422840349),(38,102033235412409730187829974826970918357508218424927567195450613780),(39,1139547059596730488),(40,9150409306713055330424),(41,7932969247038772396073),(42,569519521387309359252769136775),(43,69521167633117013739773993),(44,968389380887797801),(45,59848285179029953738506375),(47,8322211925),(51,968380035038961704),(52,1955539539191291650053),(55,689131016530862120),(58,963886881375723584),(59,1117010919383040065),(60,136352931709028),(61,79723788034088),(62,905329638645047431),(63,3992318009126319716956051071810429828068835394),(65,9150553451591300784248),(66,74961333848387949511508040),(67,16980345047),(68,69521315270132644193706118),(69,84122371432488),(70,4320660849356812362560594879356968),(71,16711688264),(72,7969862720892540354693),(73,30527332484806378459922440),(74,1117015317564457080),(77,1207024624592855044),(78,14899749021),(79,9335169512216416460920),(81,9150553444991277924417),(82,7047480485058945548328),(87,139102650875956),(88,122058072907929),(89,7564034352370710356103),(90,130856313798860),(92,139104194584628),(93,1130509070056456244),(95,9335052405979439415348),(99,106115154256019),(101,7181353014),(103,980542206775998777279083962372),(110,127008492757151),(111,50476379540005569981317145),(112,1860034478551121951),(113,14429814943),(114,138552828133500),(115,9798992004),(119,14942245541958624911366),(120,154485075124244),(121,31133566480215799031472148),(122,3791270979260229054072376057826514779534254086),(125,7969952822025635733657),(129,767554863252586522816635256862),(130,67405473472649639308132485),(133,37782658488106155097006109),(135,1878051627853062164),(137,13892944031),(138,117107988783156),(139,869295345208860817),(140,552178688250021325833803325513),(142,105563720744993),(144,5829729609383630061593),(145,1031422181739896884),(147,117108525670452),(148,117107988668468),(149,67405510375142237202956422),(150,31133566511757490439618580),(151,15237573608719084118071),(152,819690320177823768),(154,3984960646211910934569),(157,7932919642015284838428),(158,623989185347334508000576725140),(160,3800484172986658922521),(162,1026875694917255192),(163,16980303924),(164,1121514518138511519),(166,65289927264471310797053993),(167,564546602408323900595048357904),(176,5111788731309795649193426589810841),(178,1139532215585316948),(179,126034243351505880654192681),(180,1646632),(181,117658012811350),(182,14362550358),(184,136347495727144),(191,33249260523575288963399721),(192,124807321936022),(193,9335124472370442764341),(194,614080224313370776626788507657),(196,1135023664531218456),(197,136354944974948),(198,120410818732189),(199,120411020517526),(204,1860038328989442086),(210,3726625148994192842777),(212,1261048031395127301),(213,13893116063),(215,16980238495),(216,15237879894177085055049),(220,137454792868015),(222,139104932773974),(225,1135037413527888044),(226,137454926880940),(230,3136239256746529644569),(234,106115154313268),(241,1603340847884836900),(243,16980582614),(251,470472529852196690280275697737),(255,959364588171845684),(265,1004424227301474462),(267,95118829191208),(268,90718635196456),(269,138554371768461),(270,7969961819877565243545),(271,8449626711987856973876),(272,125905155432500),(274,1026915284114505769),(275,106111194005528),(277,12013690932),(279,1531271707766267929),(286,100617059360808),(287,96218475716648),(288,1117015317967151224),(289,100616522227752),(290,127005875298344),(292,127005875396775),(294,9150616450848994435111),(295,14698340511),(296,1035923583015108649),(297,1035927981061619753),(301,122058744193076),(302,1531271707766464537),(303,990910129817288852),(304,14698397855),(305,8043753310768690602117),(307,1116998818513453084),(310,139104865665144),(311,130854837215398),(315,106115153428520),(317,1769972931565568044),(320,76171108074121928813805710),(322,12953296948),(323,12483674284),(326,1603336999258169389),(332,3800470679781909127175),(338,14899667116),(340,968391031362986036),(342,7261357684284088551168453196193858),(343,906280311418238056168472035369),(344,564564738362135384879714967593),(347,122058743996573),(349,564561109960881122918252380185),(351,1783485376896278532),(352,97867541938228),(354,693321382779867144933582512148),(358,238710573607624723),(360,154487692648499),(362,9150485859658302169097),(363,1261048030589870105),(368,12953428020),(369,1477228511835529224),(373,869295343933726760),(374,463926292795531337),(382,103372308125991633848950878),(383,954848893110493205),(384,12282388532),(385,124258908332084),(386,1876008),(389,463918595073040425),(390,16644751446),(391,463918595274367017),(392,136896043286552),(393,65289927318514506325500039),(395,31133566480225694636122132),(397,238710573137821704),(398,534855084593225797072973758584),(399,1892392),(407,127006546518176),(414,106113409425448),(415,100616857894952),(417,11678228532),(421,1396148323769294879),(422,3726481021160122458137),(424,136904499298376),(427,5111788730402363369680761273942169),(428,1135023666544484406),(430,106115154231348),(432,487338849867949341498440252060696150851650),(434,188022327492687),(436,2039848),(437,16979959860),(438,97868145918004),(439,16980041885),(440,255046176679795866753950859272),(442,138550210428981),(444,106113543643176),(445,7010555477762455625873),(449,30528771529025052471492625),(450,16711753921),(453,12953575596),(460,2535556246633138598867306583105544),(461,12819292332),(462,1955517018993661739016),(463,684615317376630808),(466,3468379745757778149401),(472,16980222004),(476,869299193499607185),(477,9335083947122031706276),(478,2398315440155648008200),(479,139102919516317),(485,28412966742131483441569812),(489,76169411045731338307141684),(491,16980041780),(493,812186592452325402544458235908),(497,1031422181135917108),(501,954875284611965060),(504,47834058006536),(508,3468379739159299039239),(511,13134644785966536564804),(513,74961333785319406343454750),(516,12953460776),(517,139102650622004),(519,1040450275608510671),(522,1477220814649892881),(523,1071983717659230279),(542,2029367048981818015752),(552,30528070408622419048865812),(555,194069506990109),(557,136902620020800),(560,8412688192242478899252),(565,106114684526745),(573,120410953269398),(574,968380035038961716),(576,12953321524),(578,9187505492032373579828),(580,7895918115861831000198),(581,104465886666804),(582,1031444175731146949),(586,959367336950997044),(590,12953436212),(591,105564861595701),(592,139103120384052),(604,7969916788280344584325),(608,702645110458195989),(621,106115154108468),(628,106115691372596),(632,100615381483572),(637,702645114753835061),(642,1031441424602669108),(645,153933775577093),(656,3948067158065498464297),(659,137999716352052),(662,116556286443604),(663,9150553418602596302968),(668,9187442435589269807188),(672,136347495620673),(676,69521167687169556727668870),(677,968389931113570457),(682,12953534641),(690,15973703895),(692,12101424440460527869977),(699,3800484190580187119647),(719,139102650818719),(727,15436906723),(730,136354810757222),(732,3800421130838347235366),(742,972894623742074901),(768,7932955736241568268441),(769,9150287705672744869909),(773,1012738319093439253098075930628),(778,1639378441399271468),(783,89464311009554755215458329),(788,201218077605934),(793,1540287703248609331),(794,983009018435119845220649476114),(796,49183504813245866964854251157456994308),(797,3726625148993387438105),(803,4538385486423817625673),(821,126035128804232467466305562),(822,14899601567),(823,292764215905853465),(835,564566552341255224669725327508),(849,1787965337157812228),(850,93997782959210404992327709),(852,1842008532686258180),(855,106114684543129),(857,3514653),(858,3547445),(865,188022327394323),(870,1751958533056086060),(871,14352044320389790793794),(878,3514649),(879,3547417),(881,30527775260712291088408584),(885,1387155418165714973),(886,3547421),(887,138551887462465),(889,1035913686403563553),(900,3481897),(902,3547433),(911,1032472521240347736193391468550),(913,37480722203628425615786028),(924,3547447),(925,32644797613767974040477737),(929,548888),(930,419244659253953566905695262797196106547206),(937,886396201694690895436865437737),(940,3252551),(944,3449161),(945,3481929),(949,1040437629076996246),(952,1387164216137785385),(959,3514711),(960,1878056574514536489),(971,106115624206369),(981,3514721),(989,1387164214124494889),(992,544758907138963729185699332228),(994,3481959),(1011,3468379728164182794265),(1024,1117012568181407864),(1025,99135717629532080812924953),(1027,9150409303414520447096),(1032,1540287703718486023),(1037,12953313437),(1040,12101528027100852330564),(1070,1261024940040331272),(1096,106115154288793),(1100,37056632180424777868648959363538632844),(1102,13134545706772720951337),(1103,12751593567),(1104,14942159953224739758086),(1105,900803498021822473),(1111,100617260728470),(1118,1477220814515675153),(1131,16710942820),(1135,1491011),(1147,9335052405979909374110),(1162,16980287693),(1166,13134644785966536564809),(1167,1135012665455452224),(1170,1116972980930379896),(1200,14499438108649850052614),(1204,13134568225872584286281),(1212,3416421),(1214,3468379737510031597576),(1215,391851652568784904),(1216,188022327394335),(1219,3383639),(1224,3383607),(1227,16710983780),(1229,154487692648533),(1230,1387164214258737193),(1231,188022797295667),(1232,170428463505461),(1235,2150190453584585897409895756611588),(1237,107602515472442520020607012),(1241,977365239832674376),(1242,977347095474798616),(1244,6715317487940734992405),(1245,1067478469435760772),(1246,16980418780),(1249,137453383458975),(1250,33249260523596731722121289),(1251,1261030437732687889),(1252,16779108542),(1253,11953868506667541897220),(1256,100617260621974),(1257,3416405),(1263,1873515038850056200),(1277,3416373),(1278,1121513969187749961),(1284,3514709),(1287,3383655),(1288,108210962383546307593183300),(1293,10478313601414578995212),(1294,9150553435095270719608),(1297,118210453299357),(1299,1950115267191676969),(1300,15503966398),(1304,169328482099236),(1307,1535771458297954312),(1309,16979968157),(1311,10920927384338698674214),(1313,1139534965237276850),(1321,3468379737511575330854),(1322,3514697),(1323,7674714813513627435144),(1324,12544240884268099321929),(1326,153934379556881),(1327,10330559527381406916633),(1328,7563957791725995540620),(1329,136347764326487),(1334,3210089293330346352648),(1336,1396172513025105961),(1337,1540287703248609299),(1341,2287643984012358393864),(1342,3394583752916427022356),(1343,2433305),(1344,3800421132487614677033),(1347,10920927390935567114248),(1350,27808430166941764950327304),(1355,1261048030589878297),(1359,1387137824704405529),(1362,1126024165952250003),(1363,959367336615452819),(1364,136903425425480),(1372,113260906135695),(1373,1860047126156468294),(1378,1062975419295621284),(1379,1544752266052009992),(1381,7674633752569565028488),(1382,12544348966810663755796),(1384,1535745066797269000),(1385,963857191877664901),(1387,119996218156275477900427289),(1389,110629920827419988448559150),(1390,423388948346871828),(1393,24181209932196912868524040),(1394,12953436317),(1396,109413689344135),(1397,1139547059529613432),(1398,3136275292689568866329),(1399,3800443658184346378260),(1401,869295345208918173),(1402,106115154313373),(1405,136901412290614),(1406,102762421323924269040902169),(1407,1071983720074371111),(1409,3481957),(1413,7674633752569565028492),(1415,106115154460838),(1417,1071983718196297894),(1422,869295345343258784),(1424,13208364209365737611302),(1425,138551351435420),(1431,14899749036),(1433,1612349146651205670),(1437,188022327517215),(1441,3467936037169292050687899400701112638022869017),(1444,27808430103891370167140360),(1445,421967749342159459622661963987299036446724),(1447,139103657705574),(1451,1544778657552711688),(1452,16711868629),(1457,1130533264211607716),(1467,1771072099553707761672),(1474,15237474527328594223145),(1475,139102650876063),(1476,106115690315806),(1478,9335169512215812751480),(1485,1116971880478416921),(1487,13208332681418425950249),(1492,3468379745756368805908),(1494,1396146124410396679),(1495,1261030437799796743),(1496,1603340847884836932),(1499,977398225181523992),(1500,1121515609998917656),(1501,1581233),(1511,138555109081153),(1523,3800421132486674997273),(1525,13208364209366677250121),(1533,215511728767022),(1536,76170370389032406965518484),(1537,16980304079),(1541,16979845277),(1542,136901412061238),(1543,9335169515514481582200),(1547,16711868569),(1550,15503728817),(1551,1950087779065298964),(1553,2072769),(1562,3468402264857574285341),(1563,31133566520768538924982345),(1574,122058073063596),(1577,188031454339157),(1579,12544240884268099248148),(1580,170427993604115),(1587,106115154362518),(1588,1121513969188143256),(1592,1139528917520195737),(1594,15503130696),(1596,14899724463),(1598,1121512868870815831),(1600,118211795476633),(1607,13893091487),(1613,16711852185),(1616,15237474527328594370598),(1625,30240126771225),(1629,16778797231),(1637,262470492037476332790507159556),(1645,1860038328989499447),(1647,1261037034802487321),(1651,1139547607807819828),(1668,14610298740171107565634),(1671,990909029500002437),(1677,11437445230550093045801),(1678,1396172513494884393),(1681,869295345208909977),(1683,5030423856781230768170589231456276),(1686,31133566511758590756855849),(1696,2150190453584401461496005454520324),(1697,107598198429891477224464425),(1698,1612345298024652847),(1700,1387164214124421140),(1705,106115154460822),(1707,869295345343234198),(1708,14610298719827592028177),(1717,137453853221047),(1726,807160482324201356930176049158),(1727,93997782959226897801060393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2c02680e91801 0x320420785651112 0x176c4ad862b183a 0x2427c84cf176e) (w 0x25bc435803f02aa 0x2514085818a809b 0xc7c022896f009a 0x24dc43588f10056)) (q (w 0xc4c2a4402b920e 0x1360aa84f9176e 0xc8401e80671111 0xe3c2a58059007e) (w 0x1344a2803d1112 0x13601f8321126e 0x13e45db831300a5 0xfc026831f02aa))) (q (q (w 0xf4691888880a7 0x1dac1748053128a 0xac190813f009a 0xae4838937007e) (w 0x1cb45048c5702e1 0x41c00489370dd6 0x21ac0158077128a 0x2403b8945008e)) (q (w 0xac435893712ce 0x1dc015404792c6 0x1c8c2548820809b 0x67c5d8817b08de) (w 0x1bb43b18b030336 0x315c1e687870f06 0x167c444830512b6 0xa2449b89230cf6)))) (q (q (q (w 0x258c5e7813f067e 0x1344a2810703ba 0x21ac015804711e2 0x342029c009007e) (w 0x944414804b0c7e 0x169c30084af1572 0x15f4120830708fe 0xa940e28287171a)) (q (w 0x19cc01f80090736 0x12e4de859f1806 0x1c57483eb1589 0x4fc400808908f6) (w 0x1a2402a825080b3 0x197432d8181066e 0x11dc23985c30306 0x127c025829700b2))) (q (q (w 0xea46018617137a 0x11c478813f03ba 0xc5c4ad8457007e 0xac49b805312c6) (w 0x21ac0268945020e 0xc7c023c02b179e 0x12c02280468097 0x5a4015c02b179e)) (q (w 0xdfc3e18752808b 0x184468d8bad0e3e 0x25bc09a86a50c1e 0x3204027895b1112) (w 0x21ac01f84dd0bda 0x11e17a802b083e 0x1bac392899114e1 0x5344788047128a))))) (q (q (q (q (w 0x148c4358907008a 0x11e4b1803f0056 0x251408380f300f1 0x12e015886b00ee) (w 0x269c36682c9147d 0x18540bc81770f96 0x78c0cd819f0522 0xf543848b030d66)) (q (w 0x3524010872b0e5a 0x19ec2f6895b0412 0x41c22f89671246 0x200403b8945179e) (w 0x15c042818f1112 0x11402588f1027e 0x244b1804703ba 0xac291841f10d6))) (q (q (w 0x8601585e3007e 0x5cc0b7810d00dd 0x14bc03780908057 0x840f7802b0266) (w 0xcf401f402b807e 0x3d2022c9070042 0x169c1e483fb07e6 0x1d8c3d588bd085a)) (q (w 0x1ccc39a873713a6 0x29c40e884af00e2 0x20a4178846a808f 0x147c023c945008e) (w 0x22244b389230012 0x7bc57a88f11446 0x272025c021007e 0x11c26780fb012a)))) (q (q (q (w 0x222457a88f10096 0x241c0f780451446 0xfc4b389230012 0x11649b89630042) (w 0x1fa023cc0b179d 0x274c4bc8a0f0ec2 0x169c3d287a30f4e 0x6e447b84a70afa)) (q (w 0x186c1e68a3b06b6 0x26f4400895b08be 0x300c1b78c0f077e 0x1a5c491896f0ce6) (w 0x11e02380208097 0x844a2809f179d 0x22240e9804b008a 0x258c0108009008e))) (q (q (w 0x11602283a9126e 0x1e2015c02b120d 0x20c4a28a711afe 0x241c015821d11e2) (w 0x11429189630042 0x28c010402b807e 0xc7c015c02b008a 0x13e40b38004808b)) (q (w 0x24dc022803f0012 0xac60e846a800b 0x116483803f0042 0x8401f8c71179d) (w 0x140c54021808a 0x1140158021128a 0x13aa002c02b0bc6 0x43c4ef4021946e)))))) (q (q (q (q (q (w 0x2392015c10103ae 0x206c4324027804e 0xda4002403f9106 0x255431d893e808b) (w 0x12023c5e10622 0x1cc049404b96b2 0x14e31d88e8809b 0x13202acb590561)) (q (w 0x40449e4057839e 0xbd41188141087a 0x23a202cc08f00e6 0x52409d88e50216) (w 0x14c47240618346 0x24f402b887e80a7 0x1b5c0e7815e80af 0x15c31d810f1106))) (q (q (w 0x10c16b406780e6 0x3b4487893d10fe 0x184033810101fa 0x11c01880590196) (w 0x308c04784f90bd6 0x7c457988368087 0x53c2608a2705e2 0x350c016812d0f7e)) (q (w 0x21042f588450412 0x240258043108e 0x1404780450bc2 0xb42f58054805b) (w 0x2592016c005008a 0xf3453e40438d2e 0x24c44aa893f0202 0x19bc430404583c2)))) (q (q (q (w 0x220a023c8e502ca 0x12e0e6887d034a 0x11a02ac09b033d 0x238a023c0871806) (w 0x43c03987331a36 0x2e1c15d83770056 0x238a02cc1011816 0x11c02c804b00a6)) (q (w 0xda45ac85e1008a 0x14004802d0bd6 0x11e02b892a808b 0x1cb436086b300a9) (w 0x24bc00e8d4915ae 0x1b403986d71216 0xaec0158017021e 0x5241b782ff008e))) (q (q (w 0xda45ac81e1008a 0x24002802d0bd6 0x1bbc34b8030802f 0x2d641b485eb002e) (w 0x213a00bc005005a 0x1dc452c401d8d2e 0x1efc3de86b51412 0xda42f588451a86)) (q (w 0x210441f85e1108e 0x14004801716b2 0x1460b80050bea 0x57453f8638800b) (w 0x2542004c07307f2 0xae002801794c6 0x56a016c1e10fcd 0x32cc426403181e2))))) (q (q (q (q (w 0x25f40468b9a808b 0x19b4018857d01d2 0x6344008ae5030a 0xc3c022886b03ca) (w 0x144a883f7109a 0x2b8a018c1ab126e 0xfdc41482d5095e 0x1160ec893712a2)) (q (w 0x1402282f10771 0x11642680f9072e 0x24944be80b31735 0xadc0c282630afa) (w 0x14cc022886b154e 0xc4478824f1002 0x25444b183f70356 0x21340028937120e))) (q (q (w 0x23c465980408063 0xb440ad4045909a 0x1cc34380e908a2 0x256c18f857d0cae) (w 0x18ac51482610d1a 0x1141c785db0356 0x24dc48389510a66 0xc6018884d000a)) (q (w 0x258c36f8a5f063d 0x156c12e8aef0f0e 0x254402f884d0202 0x24dc0188945000a) (w 0x286a022c1690063 0x1b40f18635057e 0x1a458186dd0d66 0x2a7c395872d073a)))) (q (q (q (w 0x8240ec82cd01f2 0x258c42689230056 0x17b44ad8041008a 0x107c63a8031120e) (w 0x12a466540318062 0x169c0bd817708ca 0x25bc2b1819b033e 0x55c032806b0026)) (q (w 0x73c4b3892301f2 0xc44448585109a 0x5c2020c00512a2 0x3b45a58a31041a) (w 0x294c0ac81a9046a 0x259c49182f50696 0x22242c2884d039e 0x144a883f70062))) (q (q (w 0x169c2e68428808b 0x20a416a84af02ae 0xbac4784047926e 0x241c020886b008a) (w 0x9744a2804717ce 0x1bb44e987630f46 0x261c39c86df0d6a 0xbf43c8878b0f1a)) (q (w 0x21340e7896307ee 0x254401888890b0a 0x1060028533126e 0x264401d4045863e) (w 0x2c4c06f895a8077 0x23c42ed862b0722 0x1b541f789fb0076 0x1cc54b897f0dae))))))) (q (q (q (q (q (q (w 0x259c49b8041008a 0x222442681cf120e 0xee00289510062 0xb4466f404182d2) (w 0x1d12022c585069a 0x78c408899f0c1e 0x27ec4bc8987113a 0x11e10486d70daa)) (q (w 0xbc432282c315c9 0x7c406b80d50436 0x17441484bd05e2 0x25bc023815d138e) (w 0xb34022886b06ce 0xe942f6895b0412 0x21340e7890712c6 0x254401888890b0a))) (q (q (w 0x10401d841f000a 0xc601d841f18ea 0x140188697002d 0x261c3198314802f) (w 0x56c36b86d513f6 0xbd411885b88063 0x1061bc80168077 0x295c1da829b0715)) (q (w 0x129c257882903e6 0xbf44c387a30b4e 0x24dc204831f12c6 0x11e18f8962808b) (w 0x169c3d1898705fa 0x1140458829095e 0x24dc00b85630392 0x254402088890b0a)))) (q (q (q (w 0xcf44354041800a 0x241c0b480170082 0xec47840418056 0x12e2be80dc808b) (w 0x140c1148377082d 0x26444c381991342 0x18ac4ad87bb0e4a 0xbd454089630bb6)) (q (w 0x14e49b800512a2 0x258c1fb80b10089 0x144a8857d0096 0x2d5c17e4045802e) (w 0x258c03884af07ee 0x1abc1788c1d1052 0x254449b8017008a 0xbc408b4045800a))) (q (q (w 0x15420a882880ab 0xec3c688f10ec6 0x24dc00b83f705fa 0xd5a01dc00512a2) (w 0x9bc4a289c90492 0x23c401e8391065e 0x18ac60e846b00a6 0x22242c2803b12c6)) (q (w 0x24dc33d8017008a 0x1e201dc00512a2 0x1abc47882c702fe 0x1a444b186270162) (w 0x161444483970096 0x5c00289510afa 0x267403c403d8076 0x144a88b850e4a))))) (q (q (q (q (w 0x29c43528078808b 0x23c409b88ae80a7 0x1554174834900a6 0x258c40d86af10d6) (w 0x14e01d80170bc6 0x2ccc0748c1f0f91 0x20417982290f82 0x201c4928d5318ce)) (q (w 0x189c31782131a1e 0x584104868d0d1e 0x26cc2f6800f12b6 0x144b1841f128a) (w 0xdd400b80c70722 0x19ec4358563186a 0x114478800512a2 0xec01e805312c6))) (q (q (w 0x258c02288f11122 0x31d401d803d002e 0xac020803b083e 0x144a88541120e) (w 0x16240bd866a801f 0xae6598846802f 0x242201dc20700d1 0x23fa01ec84f0046)) (q (w 0x23ea020c8450046 0x210a022c8410046 0x6f44a9405382d6 0x15e0118c6880ab) (w 0x23e202cc75d0ad1 0x2a02030c83f0046 0x8c417406585ea 0x9c420402390ee)))) (q (q (q (w 0x1a5c0028024804f 0x19e007800500aa 0x17840028b4f12c9 0xda40074069801e) (w 0x3c00281e680d7 0x1c62fa88f880df 0x267446b4077811e 0x23ac03586d713f6)) (q (w 0x298203cc00f0bc2 0x2b9400580b70142 0x22140d5839704c2 0x209c0e081cf05e2) (w 0x219c03c8a5d152e 0x178448088eb0056 0xae0358155001e 0x178401c891500ad))) (q (q (w 0xe6457d4057883e 0x2c02b807311be 0x21d40d58b8904c2 0x19c035830f17ce) (w 0x4202bc005001e 0x1f1c35a8a550efe 0x2c2c57240118f92 0x207442c80a10976)) (q (w 0x15c0e081df03b2 0x2e240d582610016 0xc3c5f388dd10ea 0xae03580670056) (w 0x15e015869700d1 0x302c034c6970071 0x17ac47486e310b2 0x15c1878be710ea)))))) (q (q (q (q (q (w 0x1cc033800f0bc2 0x24c2015c06b0056 0x3c01585e10bea 0x1e62f5835080af) (w 0xac03c81411819 0xae02b806b001e 0x27202bc5eb001d 0x3b400488670afa)) (q (w 0xc6c0e080fd01f2 0x25545dd8209076a 0x178448083910bd6 0x3c015832100ce) (w 0x182a004c06b00e6 0x1d343aa86cf0992 0x261c3b18a7307b6 0x1b5436d84ab0952))) (q (q (w 0x13401d815f15c6 0xfdc03980f903b2 0x2424605885a8077 0x1cc018407990ee) (w 0x2572018c06700d6 0x2aec392407f9846 0x1f5c1f887bb0c52 0x8cc199896105e6)) (q (w 0x1fc1b88229045a 0x1e42f58b890062 0x1cc01583210076 0x1ac0048be707ee) (w 0xfa03cc00f00ce 0x17ac47f403f8bd6 0x15543cb403f807e 0x2e2419983070732)))) (q (q (q (w 0xfc4314407f8642 0x117c684801117d6 0x93c1d18c8f0016 0x1a8c3eb807f10ee) (w 0x8a4116823312c2 0x3f4076803f06e2 0xac039803b0062 0x1ac0048be7001e)) (q (w 0x265a008c07900ce 0x241fb80110a42 0x260358067001e 0x17ac3af8781122d) (w 0x17841db891b1006 0x24007806b00ce 0x27f2004c00f00ee 0x13740aa800f000a))) (q (q (w 0x3c03b80090023 0x178402b89548013 0xdbc0214031801e 0x178401886e310ce) (w 0x1ac039802b001e 0x6bc1dd40318012 0x8044438957137a 0x1a5c1de803b12d6)) (q (w 0xc45f380730012 0x219201dc06700d6 0xac02b895d06de 0x14e400486970076) (w 0x107c015800f000a 0x2a1c6a087ba8077 0x2b6a01fc70d0d6a 0xfc3b387c905c6))))) (q (q (q (q (w 0x8cc07e86a90fbe 0x148402682cd045a 0xec10485ab06e2 0x1ac00481e100e6) (w 0xee033803107ee 0x200c3b386df152d 0x784018803b076e 0x44004806b00ce)) (q (w 0x2c48a86ee8023 0x241d1824f191e 0x44007802b0bea 0x217c1b786ee8063) (w 0xc443e8585005a 0x19c01580110bea 0x392008c00f0012 0x44037802b8d2e))) (q (q (w 0xc42004c009000a 0x14029800f00ca 0x227c2d340118012 0x1d8c50787a917d6) (w 0x158c257842d0eba 0x7ac41688a3102e 0x7041fb841f1036 0x94427d89aa805b)) (q (w 0x22643e1833912f2 0xa6c5f589c50426 0x2b94313862f0c7a 0x35ac65d868d050e) (w 0x7dc32c83070612 0xed401680230b0a 0x1045dd803d0412 0x20dc1c885eb1846)))) (q (q (q (w 0x178441c80110cce 0x3c188800500a6 0x240228c9b0012 0x72008c06b001e) (w 0x4464d800900de 0x79c015401d801e 0x140078011003a 0x26d4333800e8023)) (q (w 0x20e2008c0090022 0x1d8c1b0401d9936 0x1e0c2bf8583141e 0xfdc52c8c370efa) (w 0x130c3a183110082 0x17ac34b805f0ab6 0x24029805f001e 0x182011c011000a))) (q (q (w 0x3c00480230bea 0x14c008805f0d2e 0xcca002c0050012 0xc0024009847a) (w 0x50c1848d56800b 0x2c8444f8ca0801f 0x140a34011941e 0xc2f5896e8047)) (q (w 0x36006831c8057 0x25bc13680230055 0xc62f580030057 0x213201dc16d1085) (w 0xc483403d8006 0x10634b8030807f 0xc0028001120e 0x155c00b4043807a)))))))) (q (q (q (q (q (q (q (w 0x8ac0ff40178992 0x1360028284808b 0x35f2022c0050089 0x132c62c86c306ca) (w 0xc8446f87590d46 0x186002826680af 0x1960018041120e 0x2c2468655043d)) (q (w 0x6ac4e180e304c2 0x2fea033c005072e 0x2e7c2e5827b07e6 0xca430f864f0516) (w 0xdfc4c88a0f0e12 0x2ddc36a86db0702 0x19c444885d14f6 0x259c0188697120e))) (q (q (w 0x10c03281d900e6 0xc2f689370462 0xc4a885b5060a 0xc1418785b48063) (w 0xc2f68031126e 0x355c2828a1c8063 0x2544020890705c2 0xc400188f10602)) (q (w 0x6c436a4065800a 0xd74028888910ba 0xa14170886b0a0a 0x1cc0328041120e) (w 0xc042f68937060a 0xc447885db12c6 0x17ac00280430006 0x198c28e800c8063)))) (q (q (q (w 0xda006c0050602 0x1401d80230d2e 0x213400089068077 0x1401d80658006) (w 0x1403280030a82 0x25bc0a389508077 0x134483869700be 0xc0028031128a)) (q (w 0xae34b802a80cb 0x274c56686510879 0xb14039824d0dae 0x24dc611896f060a) (w 0x76401589070bda 0x554032886b0c06 0x23c401889450076 0x152015c5eb0006))) (q (q (w 0xc4a2403b80be 0x19600282c080ab 0x49a033c00505c1 0x1408a406b800a) (w 0x1de002812880df 0x88203cc0050601 0x1424e407f800a 0x20e002835c8103)) (q (w 0xdb2042c00503a9 0x141e94087800a 0x22e00283d68113 0x100a046c00507c5) (w 0x1405d4091800a 0x25e002836a8127 0x118204cc0050815 0x14242409b800a))))) (q (q (q (q (w 0x27e002825a813b 0xd0a014c0050051 0x1424540a1800a 0x29e00284808147) (w 0xaa2054c0050245 0x1424a40ab800a 0x2c60028ce6815b 0x2fa059c005044d)) (q (w 0x1425040b7800a 0x2f6002839e8177 0x13a205fc00509b5 0x1427840c1800a) (w 0x31e0028526818b 0x11f201bc005006d 0x1418140c9800a 0x600280008197))) (q (q (w 0x862066c0050241 0x1410b40d1800a 0x35600283b081a7 0xca06bc00504ed) (w 0x140574033800a 0x3660028144815f 0x4c205cc0050171 0xc3c49b4005800a)) (q (w 0xec57540db92a2 0x8c4b740dd81ca 0x942011c6970006 0x1d448340df9646) (w 0x396000803c80eb 0x32ec04a861916c5 0xc142ed8251013e 0xd403f80c10666)))) (q (q (q (w 0x20c0a580e7011a 0xac03c8067001e 0x104186803f0006 0x1343018d26801f) (w 0x130c00189071112 0xc402a800f00be 0xd602181550082 0x13e4020803100e9)) (q (w 0x15f46264041801e 0x180c435856715ba 0x3744e880510152 0x1040338003128a) (w 0x55401a800f09f2 0xac03c80310086 0x1dc073400f8bd6 0x344032402b80de))) (q (q (w 0x1a5c01b403180ee 0x1060438224806b 0x2b1a021cc9b107d 0xc4ad405181d2) (w 0x159c1e68b4880df 0x21ac0aa89450c06 0x20bc000887680eb 0x3c020806480ef)) (q (w 0x1964cd815c8083 0x1945d4806301dd 0x241c000884c80c7 0x28c06f833280cb) (w 0x1ba03fc0790bc2 0x13c029406f801e 0xdc0098003010f 0x2c05b8a42811b)))))) (q (q (q (q (q (w 0x2bc60180d50d12 0x163c05d40a38172 0x245404b81130016 0x25e04c80a28017) (w 0x24e07380931549 0x2603c83a10011 0x292049c02b0125 0xccc024839b01a6)) (q (w 0x2840498243066e 0x2600480790062 0x1504001802312a1 0x12405240238006) (w 0x8a022c04501ce 0x5a449b402386d2 0x19c07140498006 0x1ec11f805a8127))) (q (q (w 0x13bc01585070a12 0x544dd81c304be 0x196404a80310976 0x19c3188cbb165e) (w 0x13404981f50102 0x13c18f85af0196 0x29c0328155099e 0x560078023120e)) (q (w 0x256c20f82d50731 0x12a4156404f801e 0x1f143d1891d0b4e 0x1e344c38979002e) (w 0x22242c289810f16 0x16ac1fb804f03d6 0x3c2b181c112b6 0x21ac611896f008e)))) (q (q (q (w 0x29c00a8951009a 0x8c0018065120e 0x154024841f11be 0xe6c0698044802b) (w 0xc41228333066e 0x35c004403180f2 0x15400a80310b5e 0x247400c4009801e)) (q (w 0x1d8c5818a111762 0x1df43c186ed141e 0x315c09680c30f0e 0x134301886b03ea) (w 0x258c444855b0b56 0xc7c049896f0382 0x248c4b38c23014e 0x8c032890702aa))) (q (q (w 0x24001895b079a 0xc0b48937001e 0x24dc1768046802b 0x24001895b02d2) (w 0xc00a8951001e 0x804063400986d2 0x2342fa8042802b 0x8e55480548033)) (q (w 0x8c41958d450205 0x1a5c01f40318012 0x6607280230032 0x6433189b50ccd) (w 0x7ac56580808033 0x240078028807f 0x10c2fa85408087 0x178c4b140458032))))) (q (q (q (q (w 0x78c5c287b4808f 0x184410285e312c6 0x126007800912b6 0x272c24383ff0961) (w 0x140c27f85a70c9a 0x1cdc4bc877f0f56 0x161402480cf0e66 0x244ad877912ce)) (q (w 0xfc4444049801e 0x1d5434d85630092 0x12f431a86a91026 0x20a407588a100ba) (w 0x2ebc285815902ba 0x13443581d914ba 0x2400c85f5120e 0x16145c28046807f))) (q (q (w 0x184439d40498012 0x258c2d58031051a 0x4c4b780490bc6 0x1b544bc8991141e) (w 0x237c022803f0dae 0x256c4b380190086 0x23c400780090bea 0x25ba018c0030bea)) (q (w 0xc34b85f50116 0x2ac569403f8062 0x29c01581b30082 0x241c04180bf013e) (w 0xfc00480790bea 0x640aa80310006 0x2400980288063 0x116c3778013801e)))) (q (q (q (w 0xc400189370032 0xbc0828ad28033 0x10406283a118f2 0x1e4056806b0142) (w 0x64011402f8012 0x150404380348033 0x25c01a40239936 0x211c118857700a6)) (q (w 0x20bc42685e10b5e 0xea40118845106e 0xd2011c00f0012 0x6400180230016) (w 0x8c04580348047 0x242a080288047 0x17840344031801e 0x3c00c80290062))) (q (q (w 0x8c00180130012 0x3345f389648027 0xa401885e10d2e 0xfe045800f0012) (w 0x13e4018802f00fd 0x22c0aa83a90052 0x3c004803f0746 0x6401180130006)) (q (w 0x1dc1cb802c8027 0x29c3338bb90aee 0xc4405e88390462 0x36400180651936) (w 0x240098019000a 0xddc5894023801e 0x1b540708cdb0452 0x25fc315815d07de))))))) (q (q (q (q (q (q (w 0x22244b181cf0b0a 0x2427c88f101b6 0xc3c0268900805b 0x23aa018c0090bc2) (w 0xc401fc87517ce 0x7a018c0090bc2 0x13fc2d3864d0956 0x25e400b89870f5e)) (q (w 0x29b436b86d50dbe 0x1bcc2c2885d0ac6 0x6c4aa888510ce 0x240398155061e) (w 0x2446f803f001e 0x1cc01680310bc2 0x2c200bc009083e 0x178400b80391846))) (q (q (w 0x24039841f005a 0x25f457f83ca802f 0x195c60081d901d2 0x2724130886b0caa) (w 0xe5c026862b0096 0x36c483853312c6 0x10c27c815511e2 0x240200dc0090016)) (q (w 0x7e00488dd061e 0xfdc00884af00b1 0x3a41e588eb103a 0x8a412980070082) (w 0x19642be81b50502 0x2043188cbb0cda 0xe5c02681c103d6 0x6c2f0801f014e)))) (q (q (q (w 0x107c02180170016 0x8c004800300e6 0x27a003c0130032 0x745dc83910232) (w 0xc03283110cce 0x1e4009801901b2 0x4f2005c00f000e 0x20c05f809f0056)) (q (w 0x32008c4cf009a 0x4448380090066 0x26c095400d8116 0x20c05f809f010a) (w 0x3c00689070a66 0x22402889808023 0x240403f811d07ee 0x1784039807910ee))) (q (q (w 0xac02040178012 0x5c04180bf15a6 0x5e004807902aa 0x1fc04f81b3014d) (w 0x2403c83a313a2 0x94008802f002e 0x554001808b001a 0x107c00980070016)) (q (w 0xc3c5dc40078032 0xc29680550cce 0xc3c014400b8012 0x14b4005800f0012) (w 0x13e4014400b8006 0x23940138539001b 0x107c00380550016 0x1e004800f0032))))) (q (q (q (q (w 0x2e47c8001107d 0x16ba008c4dd000d 0xdc04b80b90c56 0x241c4a880430d2e) (w 0x241c2a0800f0006 0xff45a140138006 0x24003830b1a3a 0x13e40148034802f)) (q (w 0x16bc04b800f0012 0x6600780130bc2 0x13e40148c171071 0x2400780190026) (w 0x6434b803a8033 0xaba00dc0070026 0x18c1c087c50fba 0x16140e780170f1a))) (q (q (w 0x2418583fd1676 0x3fc02b4017800e 0x26444c3812f1ab2 0x77c36a8b77151a) (w 0x242618a5d00da 0x34b4038401d800e 0x23fc01d867b123e 0x23f400985e11202)) (q (w 0x24003801b0032 0xbb40034013801e 0x6e1d480128033 0xf2000c0010025) (w 0x4c20f808f0086 0xdec040401f8002 0x1f41cb82f104a6 0x5c00e88891052)))) (q (q (q (w 0x171419088df0ab6 0x17c00189670462 0x1bc2d584c30532 0x107c047803d003e) (w 0x400380090026 0x5c0018046802f 0x5e009841f011e 0x12ec25a863d0169)) (q (w 0x4c3188080803b 0x2c0c405867e803f 0x8e00389690c8e 0xe0c4e180e90029) (w 0x228c40b81f50042 0x183432284a7003a 0x1345dd801f0046 0xf3400c80a7004a))) (q (q (w 0xf400581890622 0x5c06c80b31846 0x400480070026 0x2e007801b0022) (w 0x24dc1e68aed00c1 0xc005801700de 0x5600480070026 0x14c200cc04d0025)) (q (w 0x2c00a8667001a 0x240078001002e 0x1224020400b8022 0x313428481b315a6) (w 0x2c3c128827d163a 0x1e404180bf0cce 0x2401e80050bc2 0x6c00580130002)))))) (q (q (q (w 0xc611896e800b 0x12e40fa400d8026 0x29c04a85090a1e 0x20c50e80c9013e) (w 0x400c800311e2 0xc4a8800b0026 0x1cc0268074802b 0x73c0068015126e)) (q (w 0xc03789510122 0x2400280110026 0x314c04f400d8016 0x34117877d130e) (w 0xc00c886b11e2 0x2c0028013000e 0x3c04e809e8007 0x2bf2006c0130006))) (q (q (w 0xd6442c89b915a2 0x70400c800d11d2 0x9403980a71846 0x240028013011e) (w 0x4400080070016 0x31f4001801b001e 0xe1400880030002 0x130006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h48 h58 h59 h64 h81 h92 h94 h112 h116 h120 h122 h123 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3870,(R u1 Z3 1),(R u1 Z3 1)⟩,Z883,Z1785,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z176,Z3971,Z176,Z176⟩,(R u85 Z1066 85),(R u101 Z1941 101),(R u94 Z3204 94)⟩,⟨⟨Z475,Z4072,Z475,Z475⟩,(R u121 Z1265 121),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3505⟩,⟨Z631,Z1570,(R u48 Z2386 48),Z3710⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3907,(R u1 Z43 1),(R u1 Z43 1)⟩,Z929,Z1822,Z2796⟩,⟨⟨Z288,Z4006,Z288,Z288⟩,Z1129,(R u101 Z1998 101),Z3319⟩,⟨⟨Z501,Z4092,Z501,Z501⟩,Z1341,Z2257,Z3548⟩,⟨Z719,(R u127 Z1597 127),(R u64 (R u48 Z2449 48) 64),Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3929,(R u1 Z101 1),(R u1 Z101 1)⟩,Z969,(R u37 Z1879 37),(R u120 (R u116 Z2897 116) 120)⟩,⟨⟨(R Z352 u69 69),Z4032,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1170 85),Z2064,Z3375⟩,⟨⟨Z550,Z4118,Z550,Z550⟩,(R u21 Z1462 21),(R u101 Z2307 101),Z3612⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R u116 Z2583 116),Z3784⟩⟩,⟨⟨⟨Z148,Z3950,Z148,Z148⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1906 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z429 u11 11),Z4052,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u120 Z1218 120),Z2135,Z3445⟩,⟨⟨Z592,Z4149,Z592,Z592⟩,(R u94 Z1539 94),(R u48 Z2344 48),Z3654⟩,⟨(R u48 Z796 48),Z1752,(R u120 (R u116 Z2678 116) 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1796,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z182,Z3978,Z182,Z182⟩,Z1076,(R u37 Z1960 37),(R u127 Z3257 127)⟩,⟨⟨Z479,Z4077,Z479,Z479⟩,(R u121 Z1277 121),Z2203,Z3512⟩,⟨(R Z644 u5 5),Z1582,Z2395,Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3915,(R u65 Z63 65),(R u65 Z63 65)⟩,Z936,(R Z1840 u44 44),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z308,Z4018,Z308,Z308⟩,(R u21 Z1133 21),(R u48 Z2016 48),Z3327⟩,⟨⟨Z505,Z4100,Z505,Z505⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),Z2264,Z3566⟩,⟨(R Z746 u11 11),Z1606,Z2488,Z3761⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3934,(R u65 Z116 65),(R u65 Z116 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨Z370,Z4037,Z370,Z370⟩,Z1187,(R u57 Z2076 57),Z3395⟩,⟨⟨Z557,Z4125,Z557,Z557⟩,(R u94 (R u85 Z1478 85) 94),(R u101 Z2317 101),Z3619⟩,⟨(R u48 Z781 48),Z1723,(R (R Z2615 u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨Z155,Z3956,Z155,Z155⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1911 37),Z3105⟩,⟨⟨Z459,Z4057,Z459,Z459⟩,(R u120 Z1223 120),(R Z2142 u58 58),Z3454⟩,⟨⟨Z604,Z4157,Z604,Z604⟩,(R u94 Z1543 94),Z2354,Z3661⟩,⟨Z809,Z1758,(R u116 Z2683 116),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3888,(R u65 Z32 65),(R u65 Z32 65)⟩,Z904,Z1810,Z2771⟩,⟨⟨Z190,Z3985,Z190,Z190⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨Z489,Z4082,Z489,Z489⟩,(R (R Z1309 u28 28) u30 30),(R Z2217 u123 123),Z3519⟩,⟨(R Z668 u69 69),(R u127 Z1586 127),(R u127 Z2425 127),Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3920,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R u116 Z1847 116),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨(R Z326 u5 5),Z4022,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),(R Z2034 u56 56),Z3335⟩,⟨⟨Z541,Z4107,Z541,Z541⟩,Z1384,(R Z2271 u112 112),Z3572⟩,⟨(R Z750 u11 11),(R u94 Z1635 94),Z2541,Z3767⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3940,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z985 u81 81),(R u101 Z1892 101),(R u57 Z2928 57)⟩,⟨⟨Z402,Z4042,Z402,Z402⟩,Z1199,(R u121 Z2096 121),Z3410⟩,⟨⟨Z562,Z4130,Z562,Z562⟩,(R u94 Z1527 94),(R u48 Z2330 48),Z3635⟩,⟨(R u48 Z786 48),Z1728,(R (R Z2619 u52 52) u59 59),Z3816⟩⟩,⟨⟨⟨Z160,Z3963,Z160,Z160⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R Z3129 u63 63)⟩,⟨⟨Z465,Z4062,Z465,Z465⟩,(R u120 Z1228 120),(R Z2166 u122 122),Z3462⟩,⟨(R Z615 u92 92),(R u94 Z1547 94),Z2372,Z3668⟩,⟨Z817,Z1770,(R u116 Z2687 116),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3900,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1814,(R u120 Z2791 120)⟩,⟨⟨Z261,Z3995,Z261,Z261⟩,(R u85 Z1108 85),(R u101 Z1987 101),(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨Z497,Z4088,Z497,Z497⟩,(R (R Z1313 u30 30) u58 58),(R Z2222 u123 123),Z3528⟩,⟨Z693,Z1591,(R u64 (R u48 Z2438 48) 64),Z3745⟩⟩,⟨⟨⟨Z87,Z3925,Z87,Z87⟩,Z959,(R u37 Z1874 37),(R u127 Z2852 127)⟩,⟨⟨Z336,Z4027,Z336,Z336⟩,(R u85 Z1166 85),Z2050,Z3347⟩,⟨⟨Z545,Z4112,Z545,Z545⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2287 37),Z3579⟩,⟨Z768,(R u37 (R u1 Z1672 1) 37),(R Z2564 u52 52),Z3778⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z406,Z4047,Z406,Z406⟩,Z1213,(R u121 Z2109 121),Z3434⟩,⟨⟨(R (R (R Z588 u11 11) u28 28) u44 44),Z4143,(R (R (R Z588 u11 11) u28 28) u44 44),(R (R (R Z588 u11 11) u28 28) u44 44)⟩,(R u94 Z1533 94),(R u48 Z2340 48),Z3645⟩,⟨(R u48 Z790 48),Z1735,(R Z2646 u123 123),Z3821⟩⟩,⟨⟨⟨Z172,Z3967,Z172,Z172⟩,(R u21 Z1052 21),(R u101 Z1937 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z471,Z4067,Z471,Z471⟩,(R u57 Z1245 57),Z2170,Z3489⟩,⟨Z621,Z1554,(R Z2377 u112 112),Z3691⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,(R u120 (R u116 Z2692 116) 120),Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3871,(R u1 Z9 1),(R u1 Z9 1)⟩,Z894,Z1787,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z179,Z3973,Z179,Z179⟩,(R u85 Z1068 85),Z1957,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z476,Z4073,Z476,Z476⟩,(R u121 Z1268 121),(R (R (R Z2195 u11 11) u44 44) u59 59),Z3508⟩,⟨Z634,(R Z1575 u63 63),(R u48 Z2387 48),Z3712⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3908,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z930 u81 81),Z1825,Z2798⟩,⟨⟨(R Z294 u69 69),Z4011,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1130 21),(R u101 Z1999 101),Z3321⟩,⟨⟨Z502,Z4097,Z502,Z502⟩,Z1352,Z2258,Z3551⟩,⟨Z724,(R u127 Z1598 127),(R u64 (R u48 Z2451 48) 64),Z3758⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3930,(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u37 Z1880 37),(R u120 (R u116 Z2898 116) 120)⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,(R u85 Z1171 85),(R u57 Z2067 57),Z3380⟩,⟨⟨Z554,Z4119,Z554,Z554⟩,(R u21 Z1464 21),(R u101 Z2310 101),Z3613⟩,⟨Z778,(R u101 (R u65 Z1703 65) 101),(R Z2592 u122 122),Z3786⟩⟩,⟨⟨⟨Z149,Z3951,Z149,Z149⟩,(R Z1012 u52 52),(R u37 Z1908 37),Z3052⟩,⟨⟨(R u65 Z434 65),Z4053,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1219,(R (R Z2138 u44 44) u58 58),Z3446⟩,⟨⟨Z595,Z4151,Z595,Z595⟩,(R u94 Z1540 94),(R u48 Z2345 48),Z3656⟩,⟨Z804,Z1753,(R u120 (R u116 Z2679 116) 120),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3877,(R u65 Z23 65),(R u65 Z23 65)⟩,Z899,Z1799,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z184,Z3979,Z184,Z184⟩,(R u21 Z1077 21),(R u37 Z1961 37),(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z480,Z4079,Z480,Z480⟩,(R Z1282 u81 81),Z2205,Z3514⟩,⟨Z645,(R u127 Z1583 127),(R Z2408 u63 63),Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3916,(R u65 Z64 65),(R u65 Z64 65)⟩,Z941,(R (R Z1842 u44 44) u52 52),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨Z309,Z4019,Z309,Z309⟩,(R u21 Z1140 21),(R u48 Z2022 48),Z3328⟩,⟨⟨Z506,Z4103,Z506,Z506⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),Z2265,Z3568⟩,⟨(R Z747 u11 11),(R u64 Z1615 64),(R u57 Z2490 57),Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3935,(R u65 Z117 65),(R u65 Z117 65)⟩,Z981,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨Z377,Z4038,Z377,Z377⟩,Z1188,(R u57 Z2080 57),Z3399⟩,⟨⟨Z558,Z4126,Z558,Z558⟩,(R u94 (R u85 Z1481 85) 94),(R u101 Z2320 101),Z3620⟩,⟨Z782,Z1724,(R (R Z2616 u52 52) u59 59),Z3810⟩⟩,⟨⟨⟨Z156,Z3958,Z156,Z156⟩,(R u116 Z1019 116),(R u37 Z1912 37),(R u57 Z3111 57)⟩,⟨⟨Z460,Z4058,Z460,Z460⟩,Z1225,(R (R Z2143 u44 44) u58 58),Z3456⟩,⟨⟨Z609,Z4158,Z609,Z609⟩,(R u94 Z1544 94),Z2361,Z3663⟩,⟨Z811,Z1760,(R u120 (R u116 Z2684 116) 120),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3891,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z906,Z1811,(R Z2776 u56 56)⟩,⟨⟨Z191,Z3987,Z191,Z191⟩,(R Z1102 u30 30),(R u37 Z1971 37),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨Z492,Z4083,Z492,Z492⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2219 u123 123),Z3521⟩,⟨(R Z669 u69 69),Z1587,(R u127 Z2427 127),Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,(R u116 Z1861 116),(R u120 Z2842 120)⟩,⟨⟨Z331,Z4023,Z331,Z331⟩,(R u85 Z1156 85),(R u120 Z2043 120),Z3337⟩,⟨⟨Z542,Z4108,Z542,Z542⟩,(R (R Z1389 u92 92) u123 123),(R Z2274 u112 112),Z3574⟩,⟨Z757,(R u94 Z1646 94),Z2560,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3941,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z986 u81 81),(R u101 Z1894 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z403,Z4043,Z403,Z403⟩,(R Z1204 u56 56),(R u121 Z2100 121),Z3412⟩,⟨⟨Z564,Z4131,Z564,Z564⟩,(R u94 Z1529 94),(R u48 Z2332 48),Z3639⟩,⟨(R u48 Z787 48),Z1729,(R u116 Z2626 116),Z3817⟩⟩,⟨⟨⟨Z161,Z3964,Z161,Z161⟩,(R u21 Z1046 21),(R u101 Z1933 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z466,Z4063,Z466,Z466⟩,Z1235,(R Z2167 u122 122),Z3465⟩,⟨(R Z616 u92 92),(R u94 Z1550 94),Z2373,Z3670⟩,⟨Z820,Z1771,(R u116 Z2689 116),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3901,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,Z1815,(R u120 Z2793 120)⟩,⟨⟨(R Z270 u5 5),Z3997,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u94 (R u85 Z1110 85) 94),(R u101 Z1995 101),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z498,Z4089,Z498,Z498⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2251,Z3545⟩,⟨(R Z694 u30 30),(R u127 Z1592 127),(R u48 Z2439 48),Z3746⟩⟩,⟨⟨⟨Z88,Z3926,Z88,Z88⟩,Z962,(R u37 Z1875 37),(R u120 (R u116 Z2886 116) 120)⟩,⟨⟨Z345,Z4028,Z345,Z345⟩,(R u85 Z1167 85),(R u120 Z2053 120),Z3349⟩,⟨⟨Z546,Z4114,Z546,Z546⟩,(R Z1393 u123 123),(R u37 Z2291 37),Z3608⟩,⟨Z773,(R u37 (R u1 Z1677 1) 37),(R (R Z2565 u52 52) u58 58),Z3780⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,Z992,(R u101 Z1901 101),(R u121 Z2942 121)⟩,⟨⟨(R u1 Z411 1),Z4048,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u120 Z1215 120),Z2112,Z3436⟩,⟨⟨(R (R (R Z589 u11 11) u28 28) u44 44),Z4145,(R (R (R Z589 u11 11) u28 28) u44 44),(R (R (R Z589 u11 11) u28 28) u44 44)⟩,(R u94 Z1536 94),(R u48 Z2341 48),Z3651⟩,⟨(R u48 Z792 48),Z1737,(R u120 (R u116 Z2674 116) 120),Z3823⟩⟩,⟨⟨⟨Z173,Z3968,Z173,Z173⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),Z3158⟩,⟨⟨Z472,Z4068,Z472,Z472⟩,(R u57 Z1248 57),Z2181,Z3491⟩,⟨Z622,Z1558,(R Z2379 u112 112),Z3696⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,(R u116 Z2697 116),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3874,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z896,Z1788,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z180,Z3974,Z180,Z180⟩,(R u85 Z1073 85),Z1958,(R u127 Z3251 127)⟩,⟨⟨Z477,Z4074,Z477,Z477⟩,(R u121 Z1271 121),Z2197,Z3509⟩,⟨(R Z642 u5 5),(R Z1577 u63 63),(R u48 Z2389 48),Z3713⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z932 u81 81),Z1831,Z2804⟩,⟨⟨(R Z297 u69 69),Z4013,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u21 Z1131 21),(R u101 Z2000 101),Z3322⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,(R (R Z1363 u28 28) u59 59),Z2259,Z3563⟩,⟨Z740,(R u127 Z1599 127),(R u64 (R u48 Z2455 48) 64),Z3759⟩⟩,⟨⟨⟨(R Z113 u11 11),Z3932,(R Z113 u11 11),(R Z113 u11 11)⟩,Z971,(R u37 Z1882 37),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z359,Z4035,Z359,Z359⟩,Z1180,(R u57 Z2070 57),Z3384⟩,⟨⟨Z555,Z4121,Z555,Z555⟩,(R u21 Z1467 21),(R u101 Z2311 101),Z3614⟩,⟨Z779,(R u101 (R u65 Z1704 65) 101),Z2594,Z3789⟩⟩,⟨⟨⟨Z150,Z3953,Z150,Z150⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1909 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z450 65),Z4054,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u120 Z1221 120),(R (R Z2140 u44 44) u58 58),Z3447⟩,⟨⟨Z596,Z4152,Z596,Z596⟩,(R u94 Z1541 94),Z2346,Z3658⟩,⟨Z806,Z1755,(R u120 (R u116 Z2680 116) 120),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,Z1800,Z2753⟩,⟨⟨Z186,Z3981,Z186,Z186⟩,(R u21 Z1080 21),(R u37 Z1962 37),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z486,Z4080,Z486,Z486⟩,Z1288,Z2209,Z3515⟩,⟨Z648,Z1584,(R u127 Z2420 127),Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3918,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,(R (R Z1843 u44 44) u52 52),(R u120 Z2839 120)⟩,⟨⟨Z318,Z4020,Z318,Z318⟩,(R u21 Z1142 21),(R u48 Z2026 48),Z3331⟩,⟨⟨Z510,Z4104,Z510,Z510⟩,(R (R Z1367 u11 11) u59 59),Z2269,Z3569⟩,⟨Z748,(R (R Z1627 u28 28) u30 30),Z2511,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3937,(R u65 Z118 65),(R u65 Z118 65)⟩,Z982,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨Z378,Z4039,Z378,Z378⟩,Z1193,(R u57 Z2083 57),Z3401⟩,⟨⟨Z559,Z4127,Z559,Z559⟩,(R u85 Z1484 85),Z2325,Z3632⟩,⟨Z783,Z1726,(R Z2617 u52 52),Z3811⟩⟩,⟨⟨⟨Z158,Z3959,Z158,Z158⟩,(R u116 Z1031 116),(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨Z462,Z4059,Z462,Z462⟩,(R u120 Z1226 120),Z2144,Z3458⟩,⟨⟨(R Z612 u92 92),Z4159,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u94 Z1545 94),Z2362,Z3665⟩,⟨Z814,Z1761,(R u120 (R u116 Z2685 116) 120),Z3858⟩⟩⟩,⟨⟨⟨⟨Z35,Z3892,Z35,Z35⟩,Z908,Z1812,(R Z2777 u56 56)⟩,⟨⟨Z247,Z3990,Z247,Z247⟩,(R u94 (R u85 Z1104 85) 94),(R u37 Z1972 37),(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨Z495,Z4084,Z495,Z495⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2220 u123 123),Z3524⟩,⟨(R Z670 u69 69),(R u127 Z1588 127),(R u127 Z2428 127),Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3923,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,Z1866,(R u127 Z2849 127)⟩,⟨⟨Z332,Z4024,Z332,Z332⟩,(R u85 Z1157 85),(R u120 Z2047 120),Z3339⟩,⟨⟨Z543,Z4109,Z543,Z543⟩,(R (R Z1390 u92 92) u123 123),(R Z2275 u112 112),Z3577⟩,⟨Z759,(R (R Z1657 u92 92) u128 128),(R (R Z2562 u52 52) u58 58),Z3775⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3943,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z988 u81 81),(R u101 Z1895 101),(R u121 Z2939 121)⟩,⟨⟨Z404,Z4044,Z404,Z404⟩,(R Z1205 u56 56),(R u121 Z2102 121),Z3432⟩,⟨⟨Z565,Z4141,Z565,Z565⟩,(R u94 Z1530 94),(R u48 Z2333 48),Z3641⟩,⟨Z788,Z1732,(R u116 Z2627 116),Z3818⟩⟩,⟨⟨⟨Z163,Z3965,Z163,Z163⟩,(R u21 Z1049 21),(R u101 Z1935 101),(R u121 Z3137 121)⟩,⟨⟨Z469,Z4065,Z469,Z469⟩,(R u57 Z1239 57),(R Z2168 u122 122),Z3467⟩,⟨(R Z617 u92 92),(R u94 Z1551 94),Z2374,Z3689⟩,⟨(R Z825 u112 112),Z1772,(R u120 (R u116 Z2690 116) 120),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3902,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z1817,(R u120 Z2794 120)⟩,⟨⟨Z284,Z4001,Z284,Z284⟩,(R u94 (R u85 Z1111 85) 94),(R u101 Z1996 101),Z3317⟩,⟨⟨Z499,Z4090,Z499,Z499⟩,(R u94 Z1319 94),Z2252,Z3546⟩,⟨(R Z695 u30 30),(R u127 Z1595 127),(R u64 (R u48 Z2443 48) 64),Z3750⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3927,(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u37 Z1876 37),(R u120 (R u116 Z2891 116) 120)⟩,⟨⟨(R Z348 u69 69),Z4029,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u85 Z1168 85),(R u120 Z2056 120),Z3351⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,Z1447,Z2299,Z3609⟩,⟨Z775,(R u37 (R u1 Z1678 1) 37),(R (R Z2567 u52 52) u58 58),Z3782⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,Z995,(R u101 (R Z1904 u69 69) 101),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z414 1),Z4050,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1216,Z2117,Z3437⟩,⟨⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z4146,(R (R (R Z590 u11 11) u28 28) u44 44),(R (R (R Z590 u11 11) u28 28) u44 44)⟩,(R u94 Z1537 94),(R u48 Z2342 48),Z3652⟩,⟨(R u48 Z793 48),Z1749,(R u116 Z2675 116),Z3824⟩⟩,⟨⟨⟨Z174,Z3969,Z174,Z174⟩,(R u85 Z1060 85),(R u101 Z1939 101),(R u64 Z3172 64)⟩,⟨⟨Z473,Z4069,Z473,Z473⟩,(R u57 Z1251 57),(R (R Z2191 u44 44) u59 59),Z3495⟩,⟨Z625,Z1559,Z2382,Z3707⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R u37 (R u21 Z2710 21) 37),Z3867⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,Z897,Z1791,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z181,Z3975,Z181,Z181⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1959 37),(R u127 Z3253 127)⟩,⟨⟨Z478,Z4076,Z478,Z478⟩,(R u121 Z1274 121),Z2201,Z3510⟩,⟨(R Z643 u5 5),Z1580,(R u48 Z2391 48),Z3715⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3911,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z934 u81 81),(R (R Z1839 u44 44) u52 52),Z2806⟩,⟨⟨(R Z298 u69 69),Z4017,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1132 21),Z2011,Z3325⟩,⟨⟨Z504,Z4099,Z504,Z504⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),Z2263,Z3564⟩,⟨Z744,Z1600,(R u48 (R Z2457 u44 44) 48),Z3760⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3933,(R u65 Z115 65),(R u65 Z115 65)⟩,Z979,(R u37 Z1885 37),(R u57 Z2923 57)⟩,⟨⟨Z366,Z4036,Z366,Z366⟩,Z1182,(R u57 Z2074 57),Z3388⟩,⟨⟨Z556,Z4122,Z556,Z556⟩,(R u94 (R u85 Z1475 85) 94),(R u101 Z2313 101),Z3616⟩,⟨Z780,Z1712,Z2610,Z3791⟩⟩,⟨⟨⟨Z151,Z3954,Z151,Z151⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1910 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z455,Z4055,Z455,Z455⟩,Z1222,(R (R Z2141 u44 44) u58 58),Z3452⟩,⟨⟨Z598,Z4156,Z598,Z598⟩,(R u94 Z1542 94),Z2348,Z3660⟩,⟨Z808,Z1756,(R u116 Z2681 116),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3887,(R u65 Z27 65),(R u65 Z27 65)⟩,Z903,Z1808,Z2770⟩,⟨⟨Z187,Z3983,Z187,Z187⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨Z488,Z4081,Z488,Z488⟩,Z1296,Z2214,Z3517⟩,⟨Z651,Z1585,(R u127 Z2424 127),Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3919,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,(R (R Z1844 u44 44) u52 52),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z323 u5 5),Z4021,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1143 21),(R u48 Z2029 48),Z3333⟩,⟨⟨Z539,Z4106,Z539,Z539⟩,Z1378,(R Z2270 u112 112),Z3570⟩,⟨(R Z749 u11 11),(R u94 Z1634 94),(R Z2537 u81 81),Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3938,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z983 u81 81),(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z400,Z4040,Z400,Z400⟩,Z1194,(R u121 Z2093 121),Z3403⟩,⟨⟨Z560,Z4128,Z560,Z560⟩,(R u85 Z1487 85),Z2329,Z3633⟩,⟨(R u48 Z784 48),Z1727,(R (R Z2618 u52 52) u59 59),Z3813⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R Z1036 u92 92),(R u37 Z1915 37),(R u57 Z3124 57)⟩,⟨⟨Z463,Z4060,Z463,Z463⟩,(R u120 Z1227 120),(R Z2164 u122 122),Z3460⟩,⟨⟨(R Z614 u92 92),Z4165,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u94 Z1546 94),Z2365,Z3666⟩,⟨Z815,Z1765,(R u120 (R u116 Z2686 116) 120),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3895,(R u1 Z36 1),(R u1 Z36 1)⟩,Z920,Z1813,(R u120 Z2790 120)⟩,⟨⟨Z258,Z3993,Z258,Z258⟩,(R u94 (R u85 Z1107 85) 94),(R u101 Z1986 101),(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨Z496,Z4087,Z496,Z496⟩,(R (R Z1312 u28 28) u58 58),(R Z2221 u123 123),Z3525⟩,⟨Z671,(R u127 Z1589 127),(R Z2430 u112 112),Z3739⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3924,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R u37 Z1873 37),(R u127 Z2850 127)⟩,⟨⟨Z334,Z4026,Z334,Z334⟩,(R u85 Z1159 85),(R u120 Z2049 120),Z3341⟩,⟨⟨Z544,Z4111,Z544,Z544⟩,(R (R Z1391 u92 92) u123 123),Z2276,Z3578⟩,⟨Z763,(R u37 (R u1 Z1666 1) 37),(R (R Z2563 u52 52) u58 58),Z3776⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨Z405,Z4045,Z405,Z405⟩,(R Z1206 u56 56),(R u121 Z2106 121),Z3433⟩,⟨⟨(R (R Z587 u11 11) u44 44),Z4142,(R (R Z587 u11 11) u44 44),(R (R Z587 u11 11) u44 44)⟩,(R u94 Z1532 94),Z2339,Z3644⟩,⟨Z789,Z1734,Z2639,Z3820⟩⟩,⟨⟨⟨Z164,Z3966,Z164,Z164⟩,(R u21 Z1050 21),(R u101 Z1936 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z470,Z4066,Z470,Z470⟩,(R u57 Z1242 57),(R Z2169 u122 122),Z3488⟩,⟨Z619,Z1553,Z2375,Z3690⟩,⟨(R Z826 u112 112),Z1773,(R u120 (R u116 Z2691 116) 120),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3906,(R u1 Z41 1),(R u1 Z41 1)⟩,Z927,Z1818,(R u120 Z2795 120)⟩,⟨⟨Z286,Z4003,Z286,Z286⟩,(R u85 Z1112 85),(R u101 Z1997 101),Z3318⟩,⟨⟨Z500,Z4091,Z500,Z500⟩,(R (R Z1338 u92 92) u122 122),Z2253,Z3547⟩,⟨(R Z697 u30 30),Z1596,(R u64 (R u48 Z2445 48) 64),Z3754⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3928,(R u1 Z92 1),(R u1 Z92 1)⟩,Z968,(R u37 Z1878 37),(R u120 (R u116 Z2892 116) 120)⟩,⟨⟨(R Z349 u69 69),Z4031,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1169 85),(R Z2059 u112 112),Z3372⟩,⟨⟨Z548,Z4117,Z548,Z548⟩,(R u21 Z1461 21),(R u101 Z2304 101),Z3611⟩,⟨Z776,(R u101 (R u65 Z1692 65) 101),(R u116 Z2580 116),Z3783⟩⟩,⟨⟨⟨Z147,Z3949,Z147,Z147⟩,Z1001,Z1905,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z415 1),Z4051,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u120 Z1217 120),Z2124,Z3439⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4148,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u94 Z1538 94),(R u48 Z2343 48),Z3653⟩,⟨(R u48 Z795 48),Z1751,(R u116 Z2676 116),Z3825⟩⟩,⟨⟨⟨Z175,Z3970,Z175,Z175⟩,(R u85 Z1062 85),(R u101 Z1940 101),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z474,Z4071,Z474,Z474⟩,(R u57 Z1254 57),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3500⟩,⟨Z630,Z1565,(R u48 Z2383 48),Z3708⟩,⟨(R u21 (R u1 Z849 1) 21),Z1784,(R u37 (R u21 Z2716 21) 37),Z3868⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
