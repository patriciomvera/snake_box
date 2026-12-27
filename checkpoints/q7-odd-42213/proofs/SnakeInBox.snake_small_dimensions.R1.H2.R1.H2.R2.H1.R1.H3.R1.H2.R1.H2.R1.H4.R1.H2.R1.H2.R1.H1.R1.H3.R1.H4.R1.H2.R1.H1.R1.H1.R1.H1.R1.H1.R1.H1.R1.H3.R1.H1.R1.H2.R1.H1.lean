import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126453501706256) (lf 155653) (lf 155653)) (lf 1417261) (lf 1080987069898670284) (lf 679987)) (node (node (lf 114910844559503) (lf 126458199326806) (lf 114910844559503) (lf 114910844559503)) (lf 3691421747) (lf 15101272217) (lf 141304224686305)) (node (lf 118209782145159) (lf 68723839311925) (lf 53332689952801) (lf 3424565)) (node (lf 15101075617) (lf 127008023109831) (lf 62129722662989) (lf 3473761))) (node (node (node (lf 13221568645) (lf 105564391079976) (lf 13221568645) (lf 13221568645)) (lf 8707709976289488437388) (lf 14430134419) (lf 16577781975)) (node (lf 14161240211) (lf 1387137825643986964) (lf 53332555817045) (lf 3350935)) (node (lf 14563942553) (lf 16980091053) (lf 9445746397715736690848) (lf 3375425)) (node (lf 125906229502117) (lf 7315529805) (lf 139104127590573) (lf 3506535))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 990910679573217476) (lf 16980599003)) (node (lf 14295408787) (lf 12282388647) (lf 14832853205) (lf 3375385)) (node (lf 990895282853200020) (lf 864796144299327662) (lf 1062977070778040484) (lf 3342663)) (node (lf 10847144907794660253702) (lf 5436465223) (lf 132507192058031) (lf 3539313))) (node (node (node (lf 92918464454789) (lf 138551351017536) (lf 92918464454789) (lf 92918464454789)) (lf 91882494582086001678942224) (lf 122609976533143) (lf 141304224653501)) (node (lf 47832446984211) (lf 4228358203) (lf 6510338135) (lf 3408169)) (node (lf 53328528744465) (lf 55531042021381) (lf 9076843046387410583718) (lf 3539285)) (node (lf 26940786647049) (lf 16040714383) (lf 132507192107185) (lf 3359103)))) (node (node (node (node (lf 1204357) (lf 98966247473176) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 1080987069898653840) (lf 2023635)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3691405331) (lf 6376087635) (lf 17248952513)) (node (lf 13745439023113) (lf 11658900734477227950124) (lf 1585320401457250336) (lf 3359031)) (node (lf 29140078370853) (lf 126457663250566) (lf 68726792429645) (lf 3309923))) (node (node (node (lf 13221666949) (lf 123156577386536) (lf 13221666949) (lf 13221666949)) (lf 7449485359) (lf 46734814781461) (lf 2023641)) (node (lf 46730922074131) (lf 12685058213) (lf 68725987057749) (lf 3514795)) (node (lf 1269907) (lf 4362592315) (lf 15504023779) (lf 3506497)) (node (lf 1026919682631073957) (lf 7315628109) (lf 1135039063399170220) (lf 3342701))) (node (node (node (lf 11208417415) (lf 123157516910646) (lf 11208417415) (lf 11208417415)) (lf 62125695688745) (lf 990910679573102740) (lf 2072701)) (node (lf 14295441557) (lf 1499317) (lf 15101305045) (lf 3490073)) (node (lf 14966595739) (lf 11806208975238779502624) (lf 61029808136231) (lf 3260747)) (node (lf 127005875314855) (lf 7449731143) (lf 131407076245678) (lf 3539315))) (node (node (node (lf 9731940485) (lf 1867876) (lf 9731940485) (lf 9731940485)) (lf 106114751783057) (lf 9076770979996205891734) (lf 1139548160517701820)) (node (lf 10256777044238822162438) (lf 12685107355) (lf 12913153249393756520526) (lf 3522857)) (node (lf 1319057) (lf 117111747289221) (lf 15638257893) (lf 3473751)) (node (lf 1333091880732508168) (lf 53331750412305) (lf 141303419347153) (lf 3473791)))) (node (node (node (node (lf 1409359877) (lf 116558433779736) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 5704933395) (lf 2056371)) (node (node (lf 5570224147) (lf 138553766936676) (lf 5570224147) (lf 5570224147)) (lf 12282388627) (lf 16846135515) (lf 3187075)) (node (lf 1261021641035644936) (lf 139100906021045) (lf 141302345490593) (lf 3506487)) (node (lf 55528088969221) (lf 181425459019852) (lf 13429788191944442740780) (lf 3424613))) (node (node (node (lf 1543577607) (lf 100067638165556) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 1531270608053633044) (lf 140753999036632)) (node (lf 46732801155093) (lf 1499191) (lf 12839492374438441861204) (lf 3178761)) (node (lf 12550627475) (lf 4228341815) (lf 59930162274341) (lf 3227973)) (node (lf 56628003282983) (lf 14027432077) (lf 62129856897103) (lf 3309935))) (node (node (node (lf 22541666164743) (lf 138550679928886) (lf 22541666164743) (lf 22541666164743)) (lf 26941055115281) (lf 1540282755446358038) (lf 1711436586065690684)) (node (lf 14295670933) (lf 1581237) (lf 139103053717709) (lf 3277083)) (node (lf 855771900466610318) (lf 1441187618913386528) (lf 1612349146650951718) (lf 3211601)) (node (lf 127005338427527) (lf 14966989007) (lf 62129856716849) (lf 3219847))) (node (node (node (lf 112711552868493) (lf 117661971955796) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833321) (lf 14564384981) (lf 210014909087838)) (node (lf 14429659287) (lf 12550824091) (lf 15101321431) (lf 3309867)) (node (lf 15100813465) (lf 125358017388676) (lf 15638257833) (lf 3277149)) (node (lf 8560081976655523119240) (lf 12396716465226540220432) (lf 8892402629997261095088) (lf 92368640737296)))) (node (node (node (node (lf 4630683653) (lf 126454038577176) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 14430150867) (lf 1126035161941164210)) (node (lf 12013707411) (lf 33538661834773) (lf 14698569883) (lf 3260675)) (node (lf 10805780631) (lf 139101174472877) (lf 9445746397716005191888) (lf 3178813)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 139104396091597) (lf 3359079))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 11745419407) (lf 121510330785989) (lf 8389615675)) (node (lf 10182981059645083369476) (lf 1396149973036711974) (lf 123709890978005) (lf 3178773)) (node (lf 14832328845) (lf 12953575607) (lf 1603340847750348836) (lf 3162439)) (node (lf 30239724199943) (lf 15906611405) (lf 7449927759) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 123158187999296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416572945) (lf 122610110881991) (lf 141304224768237)) (node (lf 47830433718291) (lf 1581209) (lf 1826911) (lf 3211559)) (node (lf 999903581619536014) (lf 17248559265) (lf 131407143297191) (lf 3391829)) (node (lf 1384489) (lf 16040714439) (lf 1657386792661942320) (lf 3441021))) (node (node (node (lf 13892722831) (lf 131955623329876) (lf 13892722831) (lf 13892722831)) (lf 132503030800529) (lf 14564384921) (lf 1720442135247568958)) (node (lf 118209782145171) (lf 35738222026805) (lf 1008928926708973774) (lf 3227955)) (node (lf 10805780625) (lf 47834057990151) (lf 16175145129) (lf 3318163)) (node (lf 1433773) (lf 132506252353741) (lf 1007699) (lf 116557896908816))))) (node (node (node (node (node (lf 155655) (lf 131951059927056) (lf 155655) (lf 155655)) (lf 3288703013) (lf 1008921229322190992) (lf 1666398938913718322)) (node (node (lf 6493974569610265067656) (lf 131955757547606) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3959857203) (lf 1008925627905638552) (lf 141304224686273)) (node (lf 7896026202252887867526) (lf 68723839311917) (lf 53332555735073) (lf 3473717)) (node (lf 123708011454617) (lf 127007486173319) (lf 62129722662957) (lf 3490145))) (node (node (node (lf 11074117765) (lf 1376296) (lf 11074117765) (lf 11074117765)) (lf 1433647) (lf 14698569875) (lf 16577781943)) (node (lf 7748434236364146507923) (lf 1387141674136010772) (lf 68725987057755) (lf 3416479)) (node (lf 7969714099905612644488) (lf 9298023808194401697964) (lf 9445746396616225063072) (lf 3408193)) (node (lf 125905692565637) (lf 5436448781) (lf 130307497500845) (lf 3539303))) (node (node (node (lf 13355786375) (lf 1490998) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 990910679573217428) (lf 16980598971)) (node (lf 117110136283283) (lf 12819292327) (lf 16980353243) (lf 3408153)) (node (lf 990895282853200012) (lf 1581121) (lf 1044961022799544484) (lf 3162443)) (node (lf 10847144912193109417990) (lf 6376005711) (lf 132507191861423) (lf 3359091))) (node (node (node (lf 756688309476966532) (lf 1736788) (lf 756688309476966532) (lf 756688309476966532)) (lf 91882494649641645491191824) (lf 9076798002144061571270) (lf 1153060609606910172)) (node (lf 47832446984199) (lf 4094124083) (lf 6510338127) (lf 3424553)) (node (lf 53330676293657) (lf 1459212463857246212) (lf 9076870068535266164902) (lf 3359063)) (node (lf 10920688686960707141640) (lf 8781650092566125265038) (lf 141303419363537) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 7315234853) (lf 1728595) (lf 2023603)) (node (node (lf 7674638256168252850312) (lf 131956428636256) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11289668611578937106450) (lf 6376087579) (lf 17248821441)) (node (lf 18143619768329) (lf 12953559227) (lf 1585320401323032608) (lf 3408183)) (node (lf 55528357437477) (lf 647245) (lf 68726792429613) (lf 3342691))) (node (node (node (lf 13221798021) (lf 125355600674856) (lf 13221798021) (lf 13221798021)) (lf 4228243495) (lf 51132995510293) (lf 2105577)) (node (lf 46732801122323) (lf 12685058197) (lf 68725987057741) (lf 3547567)) (node (lf 1532059) (lf 35738356211759) (lf 1876069) (lf 3522881)) (node (lf 1026915284316102788) (lf 14027432133) (lf 1135037413527748780) (lf 3162479))) (node (node (node (lf 13355901063) (lf 125356540198966) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 1761367) (lf 68727732019293)) (node (lf 117108257235077) (lf 1581239) (lf 139103322218701) (lf 3522841)) (node (lf 10805764239) (lf 1441187619047702576) (lf 1612349146651181126) (lf 3293515)) (node (lf 127004935774343) (lf 7449862223) (lf 1974385) (lf 3252619))) (node (node (node (lf 112709673787525) (lf 1884262) (lf 112709673787525) (lf 112709673787525)) (lf 132504104607919) (lf 9076798002144061472918) (lf 1153060608667254972)) (node (lf 10268893331) (lf 16845873339) (lf 123710025195735) (lf 3162411)) (node (lf 1581217) (lf 125907840311429) (lf 128108608659625) (lf 3490135)) (node (lf 1333091880732491784) (lf 62128917192781) (lf 141303419347121) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 117657945423896) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 6107619411) (lf 1859795)) (node (node (lf 82814444134824463330082835) (lf 131956831289446) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 837769598330101906) (lf 14967070931) (lf 3195139)) (node (lf 1261025489527685128) (lf 16980091067) (lf 123709890961617) (lf 3522871)) (node (lf 29140078338053) (lf 1695949) (lf 139104396091621) (lf 3457381))) (node (node (node (lf 2617319431) (lf 105565196386356) (lf 2617319431) (lf 2617319431)) (lf 11879702671) (lf 1531274456545656852) (lf 2056315)) (node (lf 46732801122309) (lf 34638307680295) (lf 12839492374438441861196) (lf 3293449)) (node (lf 10805797013) (lf 4228309039) (lf 1603340847750594628) (lf 3260741)) (node (lf 30239321546759) (lf 14832738501) (lf 62129856897071) (lf 3342703))) (node (node (node (lf 22541666164741) (lf 1572928) (lf 22541666164741) (lf 22541666164741)) (lf 62125695672361) (lf 1540278906820018198) (lf 1711436586065559612)) (node (lf 117110136283269) (lf 1482921) (lf 14832804045) (lf 3178789)) (node (lf 999887088542466190) (lf 12953575601) (lf 128108608413863) (lf 3293521)) (node (lf 127005875298439) (lf 16040730831) (lf 1657386792662171728) (lf 3375485))) (node (node (node (lf 918828891648401540) (lf 123159530176596) (lf 918828891648401540) (lf 918828891648401540)) (lf 106114751766673) (lf 119311441764505) (lf 210014909087806)) (node (lf 118207768879239) (lf 16845856923) (lf 15101321423) (lf 3326251)) (node (lf 12953329809) (lf 125358554259588) (lf 16175145189) (lf 3293533)) (node (lf 385069) (lf 132506252353743) (lf 9445818464106941382832) (lf 100065222246416)))) (node (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 14698586323) (lf 2023655)) (node (lf 10403111059) (lf 33538661720085) (lf 16846119067) (lf 3293443)) (node (lf 10268893321) (lf 16980123837) (lf 8302034753247350751392) (lf 3309885)) (node (lf 125905692598437) (lf 1679437) (lf 139104396091565) (lf 3408231))) (node (node (node (lf 4765048839) (lf 123157382692916) (lf 4765048839) (lf 4765048839)) (lf 16040452263) (lf 117112149942421) (lf 1007707)) (node (lf 10268876947) (lf 1396149973036711958) (lf 139103322218715) (lf 3277077)) (node (lf 12684894357) (lf 12953575599) (lf 130307766132933) (lf 3211591)) (node (lf 56628540203047) (lf 15906480269) (lf 7449927727) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 125357211287616) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446953) (lf 119311441649815) (lf 141304224768221)) (node (lf 30238247673863) (lf 1384601) (lf 53332690034775) (lf 3309863)) (node (lf 999903581216882830) (lf 9445602264933595480224) (lf 9076870068535266394310) (lf 3424597)) (node (lf 26940786663461) (lf 13893165199) (lf 1657386792527724592) (lf 3473789))) (node (node (node (lf 11745222791) (lf 138552693194836) (lf 11745222791) (lf 11745222791)) (lf 132504104607889) (lf 15101272277) (lf 17249050865)) (node (lf 12282159239) (lf 68723839311931) (lf 1843297) (lf 3277107)) (node (lf 15100813465) (lf 56630687883271) (lf 1080992019110461608) (lf 3375457)) (node (lf 1532077) (lf 123709085556881) (lf 1007667) (lf 117657408552976))))) (node (node (node (node (node (lf 141838207991812) (lf 138548129792016) (lf 141838207991812) (lf 141838207991812)) (lf 4094042157) (lf 1080978823360118928) (lf 2056439)) (node (node (lf 7674566190327676371080) (lf 138552827412566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3557187603) (lf 1794139) (lf 141304224555201)) (node (lf 1253401) (lf 68723570810925) (lf 1585320401457348688) (lf 3506485)) (node (lf 123708011454609) (lf 127008023044231) (lf 68727060930637) (lf 3514795))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 3288719399) (lf 981902380739747986) (lf 16577650871)) (node (lf 1220629) (lf 12148170917) (lf 68725718605909) (lf 3449251)) (node (lf 155037179535378) (lf 1564735) (lf 6913040483) (lf 3440961)) (node (lf 125906229436549) (lf 6241755205) (lf 139104127393965) (lf 3178861))) (node (node (node (lf 11208351879) (lf 116560447045686) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 972894631594852500) (lf 16846119099)) (node (lf 10268876933) (lf 12282290327) (lf 123709890928845) (lf 3424537)) (node (lf 990895282450497676) (lf 35738356260913) (lf 1892455) (lf 3195211)) (node (lf 96218610196615) (lf 7449747535) (lf 131407143362735) (lf 3391859))) (node (node (node (lf 756688309946753158) (lf 1753174) (lf 756688309946753158) (lf 756688309946753158)) (lf 97318524493969) (lf 8191327264458147414166) (lf 1153060609606910140)) (node (lf 10256632912558071889926) (lf 4228341811) (lf 6376087639) (lf 3457321)) (node (lf 53330676293649) (lf 1459221259950268420) (lf 9076870067985174806694) (lf 3408215)) (node (lf 1333091880732508196) (lf 1712209) (lf 132507057856721) (lf 3408255)))) (node (node (node (node (lf 9798992004) (lf 105563317338136) (lf 9798992004) (lf 9798992004)) (lf 7315365933) (lf 5839167571) (lf 2056419)) (node (node (lf 7674638256168252833928) (lf 126459138850916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 14967087323) (lf 1157563658807279808)) (node (lf 18143619751945) (lf 139101174472891) (lf 123710025212121) (lf 3424567)) (node (lf 29139809902597) (lf 745549) (lf 13429734148748914294828) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 131952670539816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449468967) (lf 1531274456545771588) (lf 2105561)) (node (lf 29138736029701) (lf 12148056213) (lf 68725718556749) (lf 3358983)) (node (lf 1794203) (lf 4362592311) (lf 59930162520101) (lf 3547567)) (node (lf 1368103) (lf 14832771277) (lf 1957999) (lf 3211631))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 52232641372183) (lf 68726792364093)) (node (lf 12147925125) (lf 1499305) (lf 15101305037) (lf 3162395)) (node (lf 10403111055) (lf 1441187619047702560) (lf 1612349146651181094) (lf 3342667)) (node (lf 100617059360903) (lf 6375989263) (lf 62129856946257) (lf 3449251))) (node (node (node (lf 11611021453) (lf 1966192) (lf 11611021453) (lf 11611021453)) (lf 132503030849681) (lf 9076798001593970114710) (lf 8255168575)) (node (lf 118207768879251) (lf 12819325107) (lf 15101321435) (lf 3195179)) (node (lf 1843361) (lf 125908377182341) (lf 16175145191) (lf 3539287)) (node (lf 11342766245) (lf 62128917192721) (lf 9445818464107210014928) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 123155503644696) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 5839151123) (lf 1859763)) (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 16846151899) (lf 3227907)) (node (lf 1261025489527668744) (lf 139101174472885) (lf 123709890961569) (lf 3359035)) (node (lf 55528894341157) (lf 1794253) (lf 132507057823949) (lf 3506533))) (node (node (node (lf 4764803079) (lf 1474612) (lf 4764803079) (lf 4764803079)) (lf 16040468655) (lf 121510599237843) (lf 1024123)) (node (lf 10182836929063844724740) (lf 34638307680279) (lf 12839492372788973043788) (lf 3293453)) (node (lf 10805797005) (lf 11732417495893935570990) (lf 1603340847750594596) (lf 3293509)) (node (lf 56628540153895) (lf 15906480325) (lf 7584211023) (lf 3375473))) (node (node (node (lf 22541666230281) (lf 116561118134336) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605713) (lf 1540282755446259734) (lf 14020088513050138345532)) (node (lf 1237015) (lf 1482905) (lf 16980353237) (lf 3227941)) (node (lf 999903581619568790) (lf 12953559217) (lf 131407143526599) (lf 3342673)) (node (lf 819750800968704134) (lf 14027448463) (lf 1657386792662171696) (lf 3391869))) (node (node (node (lf 9731956871) (lf 125358553464916) (lf 9731956871) (lf 9731956871)) (lf 132504104607917) (lf 15101272279) (lf 210014908956734)) (node (lf 12282159251) (lf 9224227824150620029082) (lf 14967070935) (lf 3178801)) (node (lf 15100813457) (lf 1630279) (lf 132506789388457) (lf 3342685)) (node (lf 483375) (lf 123709085573265) (lf 9445818463007429755056) (lf 105562780467216)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138548666662936) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 15906349229) (lf 14295916691) (lf 2023639)) (node (lf 12013723795) (lf 1387141674136125476) (lf 9224371956933029675162) (lf 3318163)) (node (lf 14563877015) (lf 12685058221) (lf 9445746397716005191840) (lf 3211583)) (node (lf 99517145063557) (lf 5436448837) (lf 132507057627309) (lf 3424615))) (node (node (node (lf 79187223900077411688054791) (lf 125356405981236) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 16040583343) (lf 121510599237829) (lf 1007675)) (node (lf 117108257235091) (lf 1396146124410372118) (lf 15101305051) (lf 3277079)) (node (lf 846764701211852940) (lf 12819325111) (lf 130307497435301) (lf 3227975)) (node (lf 56628540137479) (lf 8707854109071898083468) (lf 13503521126143398363182) (lf 3482023))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 62125695639569) (lf 122609976631495) (lf 139105067180253)) (node (lf 47830433718279) (lf 864791196094234776) (lf 6510338139) (lf 3326247)) (node (lf 1318945) (lf 1613893) (lf 9076870068535266394278) (lf 3473749)) (node (lf 22542605918217) (lf 16040845519) (lf 141303419363565) (lf 3506557))) (node (node (node (lf 13892968591) (lf 123159664394326) (lf 13892968591) (lf 13892968591)) (lf 8855301943827497320616) (lf 123709622493337) (lf 17249050849)) (node (lf 14429642887) (lf 68723570860085) (lf 53332690051153) (lf 3375413)) (node (lf 12953329809) (lf 1468220762757849094) (lf 1941613) (lf 3408225)) (node (lf 1532079) (lf 132505178579089) (lf 811091) (lf 123154966773776))))) (node (node (node (node (node (lf 1106053) (lf 92369177608216) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1080987069898670224) (lf 2023651)) (node (node (lf 7674638247921714299016) (lf 125359358771296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959873587) (lf 6376104027) (lf 17248952545)) (node (lf 18143619768341) (lf 11658630518499585720364) (lf 1585320401457348640) (lf 3522869)) (node (lf 1351717) (lf 117661570228358) (lf 68727060930605) (lf 3539297))) (node (node (node (lf 11074183301) (lf 117659019165736) (lf 11074183301) (lf 11074183301)) (lf 4228259887) (lf 1744981) (lf 2105591)) (node (lf 29138736029715) (lf 12148170901) (lf 53332555767885) (lf 3457285)) (node (lf 155037179789339) (lf 35738356244535) (lf 194620404039779) (lf 3473729)) (node (lf 810742502202318980) (lf 7315497029) (lf 1080994217999302828) (lf 3309933))) (node (node (node (lf 13355835527) (lf 117659958689846) (lf 13355835527) (lf 13355835527)) (lf 26941189333009) (lf 990909030104334484) (lf 138555311210682)) (node (lf 12147957909) (lf 9076653868811560468630) (lf 139103322218709) (lf 3473689)) (node (lf 990895282853150860) (lf 35738356260897) (lf 61029808365639) (lf 3244363)) (node (lf 127005338443943) (lf 6375989319) (lf 131957436039342) (lf 3506547))) (node (node (node (lf 1207006484530069517) (lf 1835104) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 132503030849705) (lf 9076798002144061571222) (lf 1153060609606779068)) (node (lf 10256777027746147745798) (lf 94905178124558541550665754) (lf 6376054863) (lf 3506473)) (node (lf 1319065) (lf 125908377247941) (lf 132506789404901) (lf 3424599)) (node (lf 1333088032240467976) (lf 62128917192783) (lf 132507057856689) (lf 3441023)))) (node (node (node (node (lf 1089541) (lf 1245208) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 6107603027) (lf 2056403)) (node (node (lf 1543675923) (lf 131956697071716) (lf 1543675923) (lf 1543675923)) (lf 12550856883) (lf 14832853203) (lf 3162371)) (node (lf 1261025489527685140) (lf 12685107381) (lf 123710025212065) (lf 3473719)) (node (lf 55528894308389) (lf 745551) (lf 13429788193594314162220) (lf 3391845))) (node (node (node (lf 1105927) (lf 138549740404776) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 1531274456545771540) (lf 1908953)) (node (lf 46730922074117) (lf 846776247694688404) (lf 12839366271999406669900) (lf 3383707)) (node (lf 14698111123) (lf 4362592303) (lf 55531981545509) (lf 3178821)) (node (lf 30239724216359) (lf 15906513101) (lf 7584211047) (lf 3285391))) (node (node (node (lf 1122313) (lf 131953610063926) (lf 1122313) (lf 1122313)) (lf 35737416605737) (lf 1540282755446358086) (lf 1711436586065690716)) (node (lf 14295408773) (lf 1499289) (lf 16980386013) (lf 3195163)) (node (lf 14966546575) (lf 1441187619047604256) (lf 1612345298024710182) (lf 3178833)) (node (lf 127005875364007) (lf 14027448519) (lf 62129856946225) (lf 3187075))) (node (node (node (lf 13758505101) (lf 2064508) (lf 13758505101) (lf 13758505101)) (lf 97318390276241) (lf 123709622509781) (lf 7449862207)) (node (lf 10268893319) (lf 12819325083) (lf 123710025162959) (lf 3244331)) (node (lf 10805780625) (lf 116561924366468) (lf 132506789404841) (lf 3178845)) (node (lf 11879653543) (lf 12396644407632502292496) (lf 9445818464107210014896) (lf 83572547584016)))) (node (node (node (node (lf 2483200005) (lf 125354526933016) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 6107586579) (lf 1728691)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 33538661834789) (lf 14967070875) (lf 3252619)) (node (lf 10268893333) (lf 12953559213) (lf 123709622460577) (lf 3391803)) (node (lf 55528894275589) (lf 1794255) (lf 132507057823917) (lf 3539301))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 12819226791) (lf 119311307530437) (lf 8389615707)) (node (lf 10182981044251920580612) (lf 34638307581975) (lf 12839492374438441812044) (lf 3391763)) (node (lf 12684845197) (lf 12953575611) (lf 1603336999258325028) (lf 3342661)) (node (lf 56627600613383) (lf 13758931085) (lf 7584210991) (lf 3408241))) (node (node (node (lf 9739988966106397196292) (lf 117660629778496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 62126769446957) (lf 119311441748167) (lf 1711436585126035516)) (node (lf 30238247673875) (lf 1581225) (lf 16980353229) (lf 3309861)) (node (lf 999903581619568782) (lf 12953559201) (lf 127008828350631) (lf 3375445)) (node (lf 1035923583082487942) (lf 14966972615) (lf 13577312605488510795824) (lf 3416479))) (node (node (node (lf 11745239183) (lf 126458065109076) (lf 11745239183) (lf 11745239183)) (lf 132503030833297) (lf 123709622509721) (lf 210014103650366)) (node (lf 14429642899) (lf 1548349) (lf 14967038159) (lf 3211569)) (node (lf 15101075617) (lf 56630687948871) (lf 15638241449) (lf 3211615)) (node (lf 163831125229612) (lf 132505178595473) (lf 1007715) (lf 1179664)))) (node (node (node (node (lf 11074084997) (lf 100066832859176) (lf 11074084997) (lf 11074084997)) (lf 15906218125) (lf 14698602707) (lf 2023607)) (node (lf 12013756563) (lf 1387141674136125460) (lf 1810525) (lf 3326211)) (node (lf 10805780629) (lf 16980091061) (lf 9445746397716005126304) (lf 3350935)) (node (lf 125905424130181) (lf 6241787981) (lf 139104127590605) (lf 3457383))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 119311307415701) (lf 8255135803)) (node (lf 12147925139) (lf 1396149973036613654) (lf 139103053766869) (lf 3293463)) (node (lf 990879889287708812) (lf 12819292335) (lf 1062977070778040516) (lf 3293511)) (node (lf 10846928735012546469894) (lf 1695823) (lf 132507192058063) (lf 3506545))) (node (node (node (lf 84122371432581) (lf 131954281152576) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446929) (lf 118211661586583) (lf 141304224653533)) (node (lf 47832447000599) (lf 1531963) (lf 53332690001999) (lf 3375401)) (node (lf 35736342700049) (lf 55531042086981) (lf 8781695141208057757862) (lf 3490133)) (node (lf 26940786663433) (lf 14966972559) (lf 132507192107217) (lf 3539325))) (node (node (node (lf 927837190414786694) (lf 125358687682646) (lf 927837190414786694) (lf 927837190414786694)) (lf 1466419) (lf 14564368537) (lf 17249050817)) (node (lf 14429905047) (lf 35738221977645) (lf 53332690051105) (lf 3391797)) (node (lf 15100813457) (lf 1468229558850871302) (lf 68727060930661) (lf 3440993)) (node (lf 12483674284) (lf 132506252353681) (lf 811059) (lf 125353990062096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22661bb84df089d 0x3244dc4d50cd1 0x1dfa44ec05b00be 0x141c44fc6c50f9a) (w 0x228605884a9021e 0x1142451c6350ce9 0x17e433a48a5881a 0x22a63eb878e914f)) (q (w 0x1d8c22a48ab8f6e 0x22b608986c10d5e 0xa04457c0b1053d 0x22ce3f187629163) (w 0x1b0445ac7e30e11 0xa0408782bb116f 0x1f5245dc0b11173 0x22fe3be88bd8fae))) (q (q (w 0x230e28388c18c9e 0x512462c5890956 0x12463c3b70766 0xae2464c05100a6) (w 0x6640fb8333035e 0x1a4434b86d30dde 0x232e002868f0d2a 0x233630586150ab9)) (q (w 0x19ca467c0df021d 0xa41b848d18b5e 0x198c22084430b26 0x1b02469c41b0c82) (w 0x235e22888d59166 0x1c4433a85fb0575 0x1dac35286a90fce 0x13b41cc48d98ece)))) (q (q (q (w 0x180422848db89e6 0x237e060800c91bb 0x238622084430052 0x238e331860f0885) (w 0x10ba472c2810575 0x18841c448e7881a 0x1f82474c46508ce 0x23b63e988eb8fc6)) (q (w 0x3be07580ef0019 0x11aa477c8d908a1 0x1eda232c4650c12 0x174c327846b917a) (w 0x19e62fb867891e3 0x21d2479c2db1041 0x23d643c887b0b26 0x198a47bc7e50ced))) (q (q (w 0xcec0ff48f98c0a 0x14942a548fb866e 0x203c23f886291fb 0x2406240886691ff) (w 0x1f8c3ab4903901e 0x19e42a549058ec6 0x241e3eb87228cf3 0x1d12479c2d911e5)) (q (w 0x1f8c3bd49098fa2 0x1424486c7e11217 0x1abc3e18602921f 0x1abc3f086748f87) (w 0x1f3438049118e42 0x24563bd85089227 0x245e3cf87bd0ed1 0x1d6248cc8b50df9))))) (q (q (q (q (w 0x24763be891b8fae 0x113c485c90b0ec5 0x248635786fc923f 0x1ca4491c7850f05) (w 0x1bfa493c509124b 0x18d43384929920e 0x24b600882a09257 0xa82497c7cd0eb5)) (q (w 0x24c63af86a90e0a 0x19c2499c4f108cd 0x1f3c38c49358bf2 0x24e635487ea926f) (w 0x1d64351877d0a15 0x24f631a86729277 0x19d249fc72306a1 0x250e31a8941865a))) (q (q (w 0x1b3a4a2c7e30e41 0x1c841a746cf8fa2 0x1c824a3c7e10d5e 0x252e15c8949916a) (w 0x59c0a8494d869e 0x1c9448982a2929f 0xd3a1a4c34912a3 0x1c2415c4953865a)) (q (w 0x255e14082a092ab 0x1e644acc7e30f69 0x25762c9866a92b7 0x1d2a35fc69d0d7d) (w 0x7dc1c886f10ef2 0x2586061800c92bf 0x1bce0fb86a10de5 0x113a4b1c4190885)))) (q (q (q (w 0x17fc29b4965914e 0x25a618f866692cf 0x19da4b5c64303fd 0x1354221496d8b5e) (w 0x25c6269839892df 0x1f5c37f49738982 0x135c2cc866a92eb 0x1d7c3c2870492ef)) (q (w 0x25ee498843092f3 0x11e4432497d8502 0x1e4c3de875c92ff 0x260e29b84311303) (w 0x19da4a2c9450fc1 0x24a41a84947928e 0x24ee49d8432930b 0x11a24c3c7850ebd))) (q (q (w 0x144433349898c2e 0x262e2be866a8a23 0x1e624c6c4f108c9 0x18ec33a498f8fc6) (w 0x264e2fd86749323 0xe624cac4cb0a31 0x180421849978986 0x266e37881f69333)) (q (w 0x17644acc9590fc1 0x2564339499d8cee 0x26862678968933f 0x12724d1c3b30731) (w 0x19da097c423025e 0x17ec15049a58b5a 0x1a8c3f086ff0cea 0x269e39087230d5e)))))) (q (q (q (q (q (w 0x21924d4c8a708a1 0x7f414949ab8702 0x26b616b82d103aa 0x1f624d7c9490699) (w 0x25cc47049139226 0x26ce3e687d89363 0xa8c4dac9130ca5 0x25860698960936f)) (q (w 0x63c12d89850545 0x26ee196834c9373 0xa7c37f86a30e46 0x24a414f49bd8502) (w 0xcb412d894c937f 0x21fa4a6c67b1106 0x61c0c7857d0a82 0x1bfc3ea829d0cae))) (q (q (w 0xc044dd87230d46 0xa044a688850952 0x270e31a86529383 0x1fec045811b02b1) (w 0x191a08dc15d02ca 0x271e0fe89c5892a 0x1f4a4e4c8ed0ca1 0x194c15c89cb916a)) (q (w 0x26c24e6c635065a 0xb2440549cf8832 0xb5441849d19012 0x25024e8c9d1059e) (w 0x3542fd88e909b2 0x1c243f082bf0572 0xcb41a787210d5e 0x275619682b893a7)))) (q (q (q (w 0x1bf44ebc6af0e12 0xcb44d782b893b3 0x241e48387d4935f 0x1f5c37049db869a) (w 0xa740f289dd8dfe 0x1c924efc18f04b6 0x13e24f0c6e30f9a 0x5441eb89e3892e)) (q (w 0x196c22149e582b2 0x275c39049e78c32 0xd424f4c95313af 0x191430c49bf937e) (w 0x27b635587de93d7 0x1d8c4f7c4e1089d 0x25400649f18d5e 0xe4448487ac93e7))) (q (q (w 0x27de19789f58b7a 0x27e602689cf070d 0x1aa43f3876b12c9 0xae438687110d4a) (w 0x1d9a4fdc32d09c2 0x113c3f389fd8f9a 0x17ec300894113ff 0x5624fdc4e113f6)) (q (w 0x27b43284a0182d2 0x1f3438649ed8e26 0xae4502c7e71407 0x1f2c34a4a078cea) (w 0x282e0b581589413 0x14fc2a1821b0b51 0x283e3e686e2941b 0x28243a34a118f72))))) (q (q (q (q (w 0x16f2504c391000a 0x18d44518671065e 0x12ac46085049427 0x1f5432948c18b0a) (w 0x22fc3294a158d46 0x28661b68a0c942f 0x1d1a50dc2810539 0x17dc29a4a1d8f96)) (q (w 0x27c64f88756943f 0x2552510c4c30939 0x4b451049558d5e 0x288e2cf85409443) (w 0xae2512c5ff0571 0x1bc0424a278502 0xc4c19081fe9453 0x265e26b89968627))) (q (q (w 0x342d280290779 0x4ac04b839903fe 0xc4c0a38143025a 0x19040974a2b932e) (w 0x1bc0348399001a 0x5a4097c9971456 0x340138220945b 0x50c321809703fe)) (q (w 0xec40408669028e 0xc4c0978401075e 0x2064cb823900fe 0x19d204bc18f0a6d) (w 0xbbc1a0412f921a 0x1a7a110c15902a6 0x180415c42ef8d42 0x17f42994341885a)))) (q (q (q (w 0x1a8c3ac878f085a 0x33405f800c8763 0xac418089d08d3f 0x1e3e14786188d43) (w 0x1a943f385bd0ce5 0x281c15c84e30e1a 0x13ec1a1868c8e1b 0x186424d8646945f)) (q (w 0x28ce49185049463 0x1e143b54a358fd6 0xb7251cc711146f 0x40a51dc2a50582) (w 0x63c0f2409b8136 0x194c1a388a28207 0x1dec3e987e70a0e 0x1d8c3b386af0d4a))) (q (q (w 0x12a431a840d089e 0x28fe31a864e947b 0x281a520c32d144d 0x190430c4a43865a) (w 0x13e627c8493148b 0x190c1cc85a503fd 0xc4c33586670c82 0x120c3184a47932e)) (q (w 0x292e0c785389493 0xd3245fc8bf0a15 0x141a526c507124a 0x1034227491f923e) (w 0xa7c494834c949f 0xa040b1830114a3 0x294e41e885b0162 0x1f4c3578709144d))))))) (q (q (q (q (q (q (w 0x15045294a55906a 0x2954327857d0afe 0x16741cc4a538952 0x29562f985ef079e) (w 0x17b250bca170a0d 0x18c252bc5f3042a 0x96c1a74a5988e2 0x8c40f781d494b7)) (q (w 0x297e483865094bb 0x298e1808a6186a2 0x58c532c301135d 0x28e415e4a678502) (w 0x37c140845514d3 0xdd4270884314d7 0x13845354a6d906a 0xb2c1688a6c94df))) (q (q (w 0x27ec4214a71835a 0x6b41ba885314e7 0x19442e6850894eb 0x1f843ea87830ce2) (w 0x1ca435786a30d52 0x1e0e31a87210e46 0x1e0c1a8825b1045 0x19423c1c8350602)) (q (w 0x58c3c14a778b0e 0x5744f2478389c2 0x1e0e3c1885294f3 0x56a53cc4fb14f1) (w 0xf5c52b81ff0256 0x217c1c383db079e 0x90c2be8a6094f7 0xf3c43685f30bda)))) (q (q (q (w 0xc041c385590aa6 0x29ec0b1804d106a 0xb0c16282c90f06 0x13431a8a75039e) (w 0x154c2ac886514e2 0x298645e86c28f07 0x29c64208a6b1065 0x29ee2708a7394e6)) (q (w 0x1e0c0e482d305ae 0x1e0e0d6837510ca 0x218a365c6ab0d95 0x186c3c18a7d94b2) (w 0x44a3c1c80f0aa6 0xfb42844a7f81aa 0x15fc2f7883e9503 0xf942854a838afa))) (q (q (w 0x20fc35185f30efa 0x294e3278a530faa 0x2a0c31a8163065a 0x7b40f788311066) (w 0x154c0d682d305ae 0x72425485570ab2 0xcb42be8a529507 0x7bc419854102c6)) (q (w 0x20f431a82d703da 0x15642a981ad1062 0x2a0c0e484a90aae 0x20f649787d89063) (w 0x15f41ae864f0866 0x214a529c5410a86 0x10ba533c1ad14ce 0x1f643af86530bf2))))) (q (q (q (q (w 0x1c0438286a50d52 0xb4c53388308e03 0x1d7e0e4884305ae 0x1a5c418c6ef03ed) (w 0x12533c0050d2a 0x22c2541c6970d2a 0x1d6c2174a8585ee 0xa7c3ec86010d4a)) (q (w 0x452543c7010ca6 0x14fc43f4a898d86 0x21fa545c57d0afe 0x2a360c3818f14a6) (w 0x27c620689f1085d 0xa84547c601085d 0x79a548c6ff0eb2 0x8c41ad4a93835a))) (q (q (w 0xb2c0ea4a95846e 0x214c3fb817d152a 0x1a8c3708a9300aa 0xc0417b804d1522) (w 0x2c42548635150e 0x2a4e3c1880f0ebe 0x61c0c78a5310d1 0x12a42ab85531526)) (q (w 0x18d43c1880f0162 0x203c3c1875f1046 0x2a5624d80a29527 0x69430c800d0c8e) (w 0x2a5e0fe82a5055a 0x1864323849b02b5 0xb740d38009135a 0x7f411c8237152e)))) (q (q (q (w 0x2a6632481d503f2 0x17bc2f983af0b55 0x2a760fd86469537 0xdbc30c81a7072a) (w 0x2a6401582c10592 0x193c2be85410a7e 0x1f5454cc6490c6a 0x55254fc4a9084e)) (q (w 0x2a2c4414aa18256 0x109c27d84829517 0x21a42bf886c9547 0x7e41188a9b154b) (w 0x2a4c41a82c903aa 0x13440787830ebe 0x2a9e2a985590c92 0x21b40b1832d14b5))) (q (q (w 0x2aa641188531086 0x27ec1968a5b104d 0x1c8c5544a5b82c6 0x2a9c32787d50d46) (w 0x7540fc82311536 0x18d441a82c905a2 0x12a43248559009a 0x203c3c1875f1526)) (q (w 0x17ec15e4aa78aa6 0x2ab602a81129557 0x1c2c1ae875b0681 0x1f6435185430d4a) (w 0x2a6454f8a97065a 0x116c22b88531086 0xb440ea8aa308b2 0x18c455388350592)))))) (q (q (q (q (q (w 0x109c254875f1526 0x1340d6861b0f06 0x192440785570aa6 0x1d7e20f89ea8683) (w 0xac0d347838732 0x2c41808a869527 0x2a662548835152f 0xbec3d9c6f30f65)) (q (w 0x26bc3868303153f 0x2a8e31a881f065a 0x2a9e1f2857d0be1 0x1f64557c50b0c9e) (w 0x1d6c35186a50efa 0x2a7a3adc4a90eb2 0x274c4d7870d049e 0x18045518843065a))) (q (q (w 0x172c254842d0816 0x1c3631a81630eb6 0x119c36080d5021d 0x281c38484d90d5e) (w 0x10a4421832d0572 0x2aba214c40b0c02 0x2a7e254877b0fa6 0x143d687d10d25)) (q (w 0x19cc06d84e30b7a 0x210c19682bf1282 0x2a7c35787090fc2 0x10a421780a9015e) (w 0x88c118875b0e1a 0x151454c82c903aa 0x154c02681ad0c36 0x12a41c086350ab2)))) (q (q (q (w 0x1a342e5880f02c6 0x18b427d86490686 0xb4c41a44298682 0x18d454b84290e1b) (w 0x193a214c80f0952 0x90c1a74a99874e 0xdca54fc721153e 0x1aac37443738056)) (q (w 0x2a8e35587128dd3 0x7fa4abc0b112ad 0x1aac3834aaf8256 0x2ace1b088689563) (w 0x255a55ac68910a5 0x15fc0c7864f1226 0x1a2416b886d1046 0x20d4254884310a6))) (q (q (w 0x2ade40783410c6a 0x2adc55cc2cb10a5 0x51a55bc42910d2 0x8c29f8a0d0772) (w 0x7e40d3802b004e 0x1a241ac82cb03aa 0xbdc42981ed0c92 0x18d40588a8714a6)) (q (w 0x154c0268ab7106a 0x12a41a0880f0aae 0xed41b743598852 0x2aee16481d4956f) (w 0x150a55ec0b11521 0x2af4219818706ba 0xa7a55fc0b10eb2 0x2c4380c5fb0e02))))) (q (q (q (q (w 0x10ba54bca970602 0x193a560c64f107a 0x1d5c3e9842f0bf2 0x17ec3008ac09587) (w 0x2b1e2fb8532958b 0x1a32564c7470721 0x10a41ac8ab505a2 0xd661a0864909f6)) (q (w 0xc3e18e830f03fd 0x194a18ec9070cad 0x1d643ea842d0bf2 0x1ef43dd44298d46) (w 0x176c565c7810f77 0x190c3c74acd8a16 0x8c40f781ff03aa 0xaba0f7c5f314ae))) (q (q (w 0x1b0a52bc9690c22 0xdba567c6ff0fae 0x85c0d34ad18056 0xdbc1d9866b0552) (w 0x28ea569c53f0056 0x167c5694a3b83da 0xaa410b81a895ab 0x6a40fc81d495af)) (q (w 0x2b660f682d10596 0x28ec0d380091359 0x26b60f682c1054a 0x96c0f289e11551) (w 0x73c56c886d10a6 0xe640ff8ad50b32 0x26b430c86410c86 0x208c0c381ad0436)))) (q (q (q (w 0x19aa4d6c61b03da 0x26b45698ad7132e 0x186c318845703da 0x109c2ab8553009a) (w 0x40a4d6c80f0702 0x20d44348ad384b6 0x1b8c56ac82310da 0x58c284877f0d4a)) (q (w 0xef41f2885315b3 0xa821b9c42706e6 0x2b6e37f87591332 0x1543fb81690119) (w 0x2b6c35186c3022a 0xeac41188350162 0x68c29f806306ba 0x83c10c84d906e6))) (q (q (w 0xb2416281ff11d2 0x155c2a9804d039e 0x61c0f6885302c6 0xe041cc880f035a) (w 0x210c12d89d28347 0x58c1b9c82310da 0x5a404149d390a6 0x190c0d189d295bb)) (q (w 0x186c30c865b0c82 0x18b41c08557009a 0x19fc33d81ed1476 0x68e40781ad135a) (w 0x14fc56b89970cd1 0x183c210800d0056 0x155c2a9804d0346 0x1f020d1c1ed0702)))))))) (q (q (q (q (q (q (q (w 0xfb439585db0d56 0x208c3fb8aa904b6 0x8e4118808710da 0xebc0d482c903aa) (w 0xe6400f80230b3e 0x1864210841f001a 0x68c2be86590436 0x186c0f68a3b10a6)) (q (w 0x203c1c08557009a 0x68e4d6867b0cfe 0x214c42189d71551 0xa044ec89568353) (w 0x6b44298843106a 0x26b605882a08cb7 0x1364333862d08cd 0x18442858509093e))) (q (q (w 0x19ec43649d38c2e 0xe040e38a4713af 0x57404082209477 0xbb40ad4ad789f6) (w 0xbb6321861905e2 0x20d204fc09f0525 0x58c421832d1176 0x2b7e47480d510a6)) (q (w 0x2b8634886b100b1 0x454571c0050d1e 0x1c2412f86af0d82 0x289c4f480d701b6) (w 0xcb405882811176 0x2b5c0d6883515cb 0x134006800f0b96 0x108422f884310a6)))) (q (q (q (w 0x7641c0804d15be 0x2b9256bc1c70392 0x20d44348163032e 0x17ec4a04adf90a6) (w 0x1c243f089d515cb 0x2b7c4214ae78d5e 0x1fda32dc1ad0cb6 0x125c0a24adf87da)) (q (w 0xdbc01283990052 0x150c51186610cbe 0x18b456b865b0a82 0xe04213855705a6) (w 0xb5c0e481d90346 0x291c4078a3b0aa6 0xd3a24bc381038e 0x5740ac465b8e4a))) (q (q (w 0x8e411b8a0a8cc3 0x116422d82cb03aa 0x282e026867f0c62 0x7a434b86951191) (w 0x137427183910e8e 0x1b8c1cc86750736 0x1abc35286410fc2 0xa2439087250c32)) (q (w 0x2aa4196827f0bf6 0x96c2e588430352 0x15020d4c82310a6 0xb40064a3b8b42) (w 0x4a4099835d00ca 0x1a8c56d8169026a 0x21a456a818f0dc2 0xb2441a8a3b0162))))) (q (q (q (q (w 0xbb40d481cf03fe 0x214c2e581ad0c36 0xb60ad81591046 0xbdc33485a5155d) (w 0x20d405889b9132e 0x58c02681d50592 0xaba032c8691046 0x73c16e831f0266)) (q (w 0x107c1cc8a2300ca 0x56c016860f0c2e 0xe042ab804d02b2 0x125c50588530346) (w 0xb630d8553101e 0x8e403f81690101 0xe0402684fb005a 0x3fc1b9402d8b96))) (q (q (w 0x1340d6845b08be 0x8dc16181d480cb 0x5a4515407f809a 0xfb40ff87f700e2) (w 0x186456c864307ca 0xb040e782c91446 0x117427a83730732 0x1fc01684d908b2)) (q (w 0x155c02681ad00ca 0x58c2e581a30702 0x154c4078a0b10a6 0x1e1a016c4970c36) (w 0xbdc38989d30d56 0x19613f89af13aa 0x214c168809f02b5 0xe64320861900ca)))) (q (q (q (w 0x8c433085ef0b32 0x210c0fe8239046e 0x7bc1f281ad03aa 0x84433540658cf6) (w 0x7fc2cc83ad14aa 0x186432086430732 0x7bc03281cf0582 0x18c422c845b08ae)) (q (w 0x13430d886d0cf6 0xe042ab85590aa6 0x289c45b811480cb 0x264c4ea40718162) (w 0xafc45b811280ff 0x125c01680648103 0x19648d86c2805b 0x4d6348868f0009))) (q (q (w 0xb61ac802d10dd 0x1b0c3518759085d 0x6a63de86e48347 0x24e433842ed8d8e) (w 0x27bc1e283598ed6 0x137c4d685090bf6 0x1d1c1b28391031e 0x1a5434886970e5e)) (q (w 0x14c06c80050d1e 0x454087843100a2 0x1b0437e87570ef6 0x129c0b180b1081a) (w 0x10344f743738942 0x125e534845288af 0x12a4330c0b113e1 0x1b962708a3c8d57)))))) (q (q (q (q (q (w 0x20ca389c0d508a9 0x24dc3d549398dca 0xf142e685bd060e 0x19c410682e1045e) (w 0x1414329864f1146 0x1a943bd87d30fce 0x27bc3b187670d5e 0xdd431a84e10dca)) (q (w 0x1aac20684a90a8a 0xb2c42b46ab86ea 0xb435584a9152e 0x1c2c15e47ab901e) (w 0x279455e80d50d46 0x209c11c8237151a 0x2c402681ad03aa 0xb5c42382810c6a))) (q (q (w 0x2a5c42b87ab02d6 0x12a42ab855309f6 0x1eae407802d0d56 0xcb44ea88b5153d) (w 0x58c42b84fb0d1a 0xb4c41c493790ae 0xb443786ab0f56 0xad41a749d3901e)) (q (w 0x1b0c391825b021e 0x1d643ad86a31106 0x12a42fd8601085e 0x18d449b42b582c6) (w 0x8c41688857056a 0x211c4e981d5104e 0x15642a9804d035a 0xd0435587ab1072)))) (q (q (q (w 0xb24407802d10de 0x21bc35587ab1072 0x75215ac80f005a 0x1f544e1475b85a6) (w 0x1c8c4e9c6a3126f 0xd742164a0b9376 0x17c41c88a8b081e 0x28ae1f2857d0742)) (q (w 0xf345158aab0c9d 0x1dfc01e85070a16 0x1abc35286ad0e12 0x36c08986c10d8a) (w 0x1a543a588c9000a 0x1bbc37886970d3a 0x24dc18182fb03ee 0x58c25487590faa))) (q (q (w 0xf3606d8112807b 0x1a5c34a88c9000a 0xc0c17d81f70dde 0x1a8c36187231376) (w 0xb4442b8163007a 0x88c11881c7104e 0x2bc16488470eb6 0x1eac41c82b50152)) (q (w 0x1340d683750d56 0x203c2ab85590aa6 0x1d6a01ec86f005a 0x7a441042b5809a) (w 0x141408681c70ba2 0x1b7c4f88507056a 0x29c43b186af0ef6 0x37c15e85fb0ce2))))) (q (q (q (q (w 0x1dac3548711035a 0x1a943f384e11082 0xdd420689ef0ece 0x29e404d8140856b) (w 0x44408980a502ba 0x208434a82391192 0x1d1c169869703aa 0x129c2508391063e)) (q (w 0x19c42da82b5093e 0xaf419285fb0512 0x210453880df11b2 0x217c407804d035a) (w 0x1abc36084e10cf6 0x1d9c35287e70ec6 0x27bc3b586a90e22 0x19fc0168857081a))) (q (q (w 0x216a04dc375007a 0xad60c3818f0a86 0x1d143e8871d0669 0x19d42da85b70722) (w 0x26b42fd82830ce2 0x2c4218835d056a 0x129c25082c91066 0x1bf427085570aa6)) (q (w 0x1f9c3b186af0eae 0x10344f787670d4a 0x72441082b106ea 0xb243308832856b) (w 0x215c42f809b056a 0x19fc407802d06ea 0x21fa04dc03d0cf6 0x2c455f8a91031e)))) (q (q (q (w 0xf9451687fa856b 0x141c285805509b2 0x1a8c361877d022a 0x73c41389ab056a) (w 0x155c2a9804d0392 0x2b8215ac0b102c6 0x7dc54886eb0026 0xbfc12f824d0d46)) (q (w 0x27a438580db05f2 0x275403888bb135e 0x211c19682811382 0xdd44f88883056a) (w 0x19ec2ab8553035a 0xe42038c0b102c6 0x1d1c1b9805907d2 0x1a5434886970d62))) (q (q (w 0x37400a80050d1e 0x454218850901b2 0x1b043ab877b021e 0x13844f787630d5e) (w 0x2c40b18375081a 0x1c603884a1094e 0x1b1215ac12d0731 0xdce39283358f9a)) (q (w 0x1c443243e9821e 0x27940278a7e80e3 0xfb43f981690116 0x1b043bd850907ca) (w 0x27bc42787630d5e 0x13ec1ba84e113f6 0x8e411b823102c6 0x6b416482d303aa))))))) (q (q (q (q (q (q (w 0x26c0388835009a 0x203c016803d0cf6 0x138448f4661881a 0x1540c381e28d1f) (w 0x5a409987fb055e 0xafc06a815902b6 0x1a9427c87090dc6 0x1c944d5827f0d5e)) (q (w 0x253411c82370e42 0x209c0ea8a5b04b6 0xc7c42382d3065a 0x20d433088830592) (w 0x19ec04d816300e2 0x6b427d861b06ea 0xb401e8557009a 0x109c0168a49101e))) (q (q (w 0xb62a984fb0c36 0x1344d58a7d070d 0x29d42a9861b005a 0xc4c333403d839e) (w 0x1eca04dc43500e3 0x19d411785bd0652 0x17cc43641e38ce2 0x1342258387079e)) (q (w 0x1fda21ac5590aa6 0x13e61ed83d71402 0x1dec28483ed070e 0x1340ea82c3058a) (w 0x45456782a08cc3 0x1446480ad031a 0x7dc37786970d2a 0x8044118163106a)))) (q (q (q (w 0xca4197864303fe 0x105445380dd0c32 0x113c22a840b0c02 0x198435787630fc2) (w 0x112c2ab837509c2 0x1340ea82c10592 0x10d440781630c36 0x19aa21ac853007a)) (q (w 0x84410a866189aa 0x183c04d469184fa 0xe1c1e7869103de 0x13422584fb0906) (w 0x154c01e86310aae 0xf621a861b0ab2 0x724169837514f5 0xf640781ad007a))) (q (q (w 0x218c04dc47110c9 0x18c4016803d03df 0xaf201ec5530c36 0x29b443244358502) (w 0xb2c431863108e2 0x6b430d803d05a2 0xf6016880f0aa6 0x2192016c02d10c5)) (q (w 0x127c221469189c2 0x12fc1cc4695814a 0x111422183b30d2f 0x1a5e26886968d3b) (w 0x25400680290882 0x11c420c84670d3a 0x1a44026861b0702 0x106447446a589b2))))) (q (q (q (q (w 0x13416288650702 0xc941f684f88d53 0x1c843bd834f0a12 0x1aae33f885289f3) (w 0x279a356c62d0079 0x102c0ac815b0266 0x13e4357876313de 0xf5c1ed837504b6)) (q (w 0x112c1c3882302c6 0x27e2099c86d10a6 0x13409986a907ae 0x1a9433d867f0aae) (w 0x724407803d005a 0x1ab416082c3058a 0x174428441338c36 0x238420c88648393))) (q (q (w 0xdd4539804d09aa 0x4cc01686a5035a 0xb0e407803d0cfe 0xdd442189fb10c9) (w 0x20cc537885689f3 0xb0c23884f91082 0x203c0d683750266 0x4ce016803d0cfe)) (q (w 0xe1c23884190d39 0x1abc3908aa88587 0x110c20589ef0ec6 0x1344b082c909aa) (w 0x18b41ba81d910ca 0x19ec33f82c30702 0xb4099804d12c2 0x208a01ec80f007a)))) (q (q (q (w 0xf6099803d05a6 0x150a099c381139d 0x29d443242c386da 0x114a2e8c1cf05a2) (w 0x11c44e7469d8c02 0x1342e886a58702 0x1a9602686a48ba3 0x44a354c02b0019)) (q (w 0x174455d46ad86e6 0x141a2e8c04d05a6 0x174401646c589c2 0x1b8e05681148ba3) (w 0x14243288243154d 0x1c843bd87d306a2 0x1abc38482bc8ddf 0x11c402689b08d5f))) (q (q (w 0x1a9401646f18832 0x1c7602683868d4b 0x1c723a3c1290281 0x203c3528a6f1356) (w 0x1a964218375035a 0xa7c3acc5fb0ca5 0x1a8e35186ff0faa 0x1c72366c7cf0d99)) (q (w 0x242c28446f18de2 0xb2c35246ff88aa 0xdb422446a590a6 0x1d6e01e886e8e3b) (w 0x209a3d5c0a30019 0x13844d547d589c2 0x58c3be85070ff7 0x1d6c18089d3101e)))))) (q (q (q (q (q (w 0x107414886189193 0x1eb43f08a1291c3 0x1d1437787d10fc6 0x15143fd83910c6a) (w 0x128c51785cb077e 0x1d6c18088c90956 0x58c01e85590aa6 0x4a405146ef901e)) (q (w 0x1bbc41a475b8182 0x1a9441a46ef8ba2 0x20ca2e8c5d10dde 0xd0443746a593f6) (w 0xe1a01ec03d0ba2 0xf4378434194b2 0x1dec362402d805a 0x174631a8654807b))) (q (q (w 0xb432ac2d51069 0x1bbe0bc808a8d8b 0xb5416c86a51071 0x109430c46a593a2) (w 0x1eb6167802c8de3 0xa5430c809f02a1 0x210c1408a428ff7 0x6b43fd863310a6)) (q (w 0x2a4c29f47fb89b2 0x23262cf8a231073 0x240d3836f0a85 0xe6432086190526) (w 0x11843fd490b9192 0x8dc11c81fd08ba 0xe623fdc04d03aa 0x2326464890b083e)))) (q (q (q (w 0x562474c0f111d1 0x8dc3fd88e908be 0xb6402681d50472 0x117e0b3847905b6) (w 0x1c243fdc7e30dbd 0x186c1c0845e8e13 0x1eb4362802d0aae 0x1b1633d85f288bf)) (q (w 0x117c3d681ad09f1 0x48408e815889f3 0x75411b86ab0c62 0xe1c1ed83d703b2) (w 0x186c27c88f3009a 0x117c3d6802d0aa6 0x294217411d90de 0x13e62bf864e8243))) (q (q (w 0x8e411b816702b1 0x1eb602682db03aa 0x271c30c809f129d 0x8e411b87ad08ba) (w 0x13416d81d503fa 0xe1a22ec2950c92 0x11743d688e987ae 0x1ecc2de445d809a)) (q (w 0xbf41e2822f0f5b 0x19c4451820d0b9a 0x1f9c32786530a0a 0x1f8c3e687d30ef6) (w 0x18d422b87630ece 0xb3c22e45cd8952 0x47401685570c36 0x1d9e20c846688bb))))) (q (q (q (q (w 0x1f4c224849f0c9d 0x1d8c07787e306da 0x18d41ba84e108aa 0xa0453240ef81aa) (w 0x3bc42388570236 0xf3c2f8857d0b56 0x19240d683870726 0x4cc08b804d14ba)) (q (w 0x1a340fc8239046e 0xb3c16d82d903aa 0x15642a9804d08fe 0x474324802d09f6) (w 0x191c37840ef88ba 0x3ac0ab8293025a 0x7f411c823701e2 0xb3c16d811903aa))) (q (q (w 0x1862075c2950c92 0x173208bc2f305e2 0x3bc075411989c2 0xb42ab804d0c36) (w 0x23a2075c45d023a 0x1174075804d08c2 0x161c182865081d7 0xe44484877681df)) (q (w 0x4ce17483228237 0x114a174c25906a1 0x6b435242f39472 0x3ac016810506ea) (w 0xc5c0ff40eb88be 0x25642ea430b8616 0x11fc31843238ce2 0x24e222fc86308bb)))) (q (q (q (w 0xb5416c897f0232 0x117c31883750a8a 0x186c2a9802d01d6 0x246414f402d823a) (w 0xd3c4a482be81d7 0x5541ed82b4823b 0x150222fc8db02b2 0xd742244461876a)) (q (w 0x155e1e7851a8aa7 0x7a22acc83d0859 0xfa41a845cd9422 0x1bc620c84448d4b) (w 0xcf407a813102b5 0x1dde2ff85348263 0x1c1c3c887b38542 0x1f7c3ec872d0f9a))) (q (q (w 0x20f61c084828e0f 0x152a46dc99f0ba9 0x16bc33848e98bfa 0x24263e687e691e7) (w 0x186c2b485290ac1 0x247e4d987909217 0x13bc23149378ca2 0x107c27584629273)) (q (w 0x3e607c800c929b 0x1d8a4a7c5f70c9d 0x241421747638ff6 0x1543fb4905914a) (w 0x15443c287a092c3 0xf642e3476b8ed6 0x26c610c8146933f 0x26ce2dc85bb12bd))))))))) (q (q (q (q (q (q (q (q (w 0x15724ddc5fd0a9d 0x1f343dc49c18a52 0x15fc2a6879d0baa 0x17523dcc5250b5e) (w 0x16bc2a548ab9156 0x273e2d785d4938f 0x1dae2d7876b089d 0x1e424e8c5f70a95)) (q (w 0x260429947918f9a 0x1f8649087e09303 0x1e72490c57d0cc9 0x1ef43cf49099212) (w 0x274e27885208f3f 0x279e1f984ef0a41 0x14724fcc4cd0a45 0x1e62500c4eb097a))) (q (q (w 0x15fc32847998ff6 0x1e4e3de87928ff7 0x114a120c0770481 0x133c33349bb9376) (w 0x28ae09582f49427 0x19923b3c46f0ecd 0x16bc43b4a2d8b26 0x10344404a2f90f2)) (q (w 0x10c2b04a3990ee 0x193c23585da947b 0x291e1d785229487 0x290a177c2ef0009) (w 0x1dc0ac4a438c6a 0x2956292854c9493 0x296e12d82591005 0x51a395c72d0e55)))) (q (q (q (w 0x83c13e472d8046 0x1fe412e887894cb 0x21b412e87f694db 0x1e763e6879c94df) (w 0x14723e6c4c70885 0xc340ff4a7189b2 0x14a42ad430d8632 0x2416206890494e7)) (q (w 0x29d63fa825d10bd 0x198a4e4c9c91145 0x28743984a798a76 0x161450ec3650722) (w 0x25ac3334a7b8afe 0x8c10c81aa94fb 0x296630e8a5894ff 0x117a04fc2f1013d))) (q (q (w 0x1a6c00242f182da 0x1a4e349800488bf 0x72002c6990009 0x1adc049401d8d4e) (w 0x1a6637581f68127 0xa2a0fbc6ed03ed 0x1bec145469b8df2 0x1a9e38a82e68517)) (q (w 0xe42173c71705cd 0x1d141c846b78e86 0x1bb63a483908dd7 0xe4237cc74b0721) (w 0x1e2c29343918e9a 0x149e3c485268df7 0x180a38ac7c50c05 0x1f1c30147178f92))))) (q (q (q (q (w 0x1a9e3f186a68c07 0xb9a049c7d70125 0x1f5c38a42e78fae 0x763de801c8e2b) (w 0x1ce2364c7850d91 0x1f3c34c47398f9e 0x1ade3e786b68d33 0x7da349c7d10d25)) (q (w 0x1f4437541f78fa2 0x1b563e586d48dd7 0x1cf2398c7cb0e61 0x1f2c34d473d8f96) (w 0x1cce3d787328d37 0x1bb2002c7af0009 0x1de435946ed8f5e 0x1ad63bc86b48d67))) (q (q (w 0x1cfa39ac7790e69 0x1de43a9473f8ef2 0x1d163bc87728e87 0x1be222fc77908bd) (w 0x1c7c36e46f98ef2 0x1c7e1ca88d28dbb 0xa723a4c18f0f65 0x299a3a5c18f12ce)) (q (w 0x6343a6c2850506 0x1d2a3a9c2a3053e 0xa723a5c9751152 0x2ac43c887738eee) (w 0x15fc32887df0fb2 0x2a8c15d4777831e 0x199a3c2c7ed0ef3 0x183c3c4c5a7043a)))) (q (q (q (w 0x238c2218449076a 0x257a3d7c4c70f17 0x14d429b8207074e 0x1e263c486628f67) (w 0x176a3dec8d91149 0x1e4c29a47c59422 0x17dc3e4c7030f8f 0x15fc0c78777053a)) (q (w 0x1f3e1ae84468f97 0x1dde3bb85fb0f95 0x6443e5c72f06c5 0xf9c29a85330d6e) (w 0x17dc31b84a90956 0x1eec3fd86570bb6 0x1c8c39388a9117a 0x1f4612d857f06a2))) (q (q (w 0x22a445e894f0a69 0x10442078a088faf 0x45403284328fc7 0x234e10d85a680cb) (w 0xa7a4a7c1630fa1 0x259e4ba891b1332 0x19ac333821512d5 0x1c063808a869333)) (q (w 0x28460d881b714cd 0x2a1e139826903fd 0x266a545c0d71505 0xadc19881e50316) (w 0x13744c84a8d8666 0xf9c1f583909323 0x138c2c083909523 0x264454885090bb6)))))) (q (q (q (q (q (w 0x35c177845f151a 0x454087805300a2 0x2a7e3078468951b 0x2952553c1df057d) (w 0xa1c5334aab836a 0x2aee0f382b90322 0xc2634c87190611 0x288255ec25b06a1)) (q (w 0x288632084f5083e 0x28a55fc6cb0f81 0xa34051c42101ee 0x3405fc0bf0252) (w 0xa3600286bc8253 0x1f8c2164ad581d2 0x2a406d82ee95af 0x2b6608a8113015e))) (q (q (w 0x2b6e06b80a9021d 0x2b86029805105dd 0xe4256dcadb15b2 0x142c28484a709c6) (w 0x141a574cadb1522 0x13744c88aeb921a 0x16d41c84aed8942 0x1eec2ed85d90b02)) (q (w 0x2b6c5748a910f02 0xa1c06b82ba95d3 0x6cc0d786f305de 0x7ac0f481910316) (w 0x2bc614482ba95df 0x2b845774af381ae 0x12842164ae195e6 0x128426e850695df)))) (q (q (q (w 0x2bde24f898a95eb 0x246c47588a7085d 0x2be6283877d0ef6 0x2bee0528187055d) (w 0x2bb4392833515d1 0x45457d81ea95d3 0x1aea57dca0f066a 0x5a43fa46bb800a)) (q (w 0x2bfe0da854e95fb 0x2c0655186e915c1 0x1354581c0d10885 0x2c1e0698442960b) (w 0x2c2627b84f50731 0xae24e3c525138d 0x6cc15e4b0b8bf6 0x2c3e0368082961b))) (q (q (w 0x2a2a588c3eb0a15 0x2a9c0894a8b81b6 0x2c562bf85329627 0x21d458bc6350ff5) (w 0x1c641834b1990f6 0x1bcc54847198d32 0x2c7605284429637 0xdc258fc32506b5)) (q (w 0x51c22383b7004a 0x13dc2324b2181a2 0x2c9631c86529647 0x32593c57f147d) (w 0x3e2594c0f701fa 0x8a433940f98202 0x1bac3a84b2b844e 0x1adc3d2858e965b))))) (q (q (q (q (w 0x2cc60c381e6965f 0x89c1128b0b1655 0x98c34c86f49617 0x1bd600c853884c7) (w 0x163a596cb2d07e1 0xbbc39b4b33840e 0x90259ac01906c6 0x1a6c4184241867e)) (q (w 0xd7c1d8469b85ca 0xbec5924b378b12 0x2e635d80b8964b 0x295235dc0390a9d) (w 0x45259cc229044a 0x1f8a59dc053015e 0x2cf6217843306be 0x2cfe1e383cb0a95))) (q (q (w 0x454089808f05dd 0x1aea5a0c1e10322 0x149429946bb806e 0x1bd60c886f49687) (w 0x2d161c7838d07e1 0x2d1e1d283a90a71 0x2a0c3b880a90969 0xb1a25acac90dda)) (q (w 0x1bcc3d44b4981fe 0x18f433a4b4b9666 0x2cd25a7c329169b 0xea42994b518856) (w 0x2d562be866296a7 0x138c28483c50ce1 0x2d66194834c96af 0x2e2563cac70ca1)))) (q (q (q (w 0x5a459040b9811e 0xf32590c419063e 0x5c0f343cd80a2 0x2d76029845e96b7) (w 0x10ba590c4d51641 0x7aa048c0a90122 0x43a5afc19100a6 0xbb40f54b618d92)) (q (w 0x17dc5ab4b63822a 0x2d9e0b1885296cb 0xec25b4c1870a71 0x19d21d8c39d0742) (w 0x18f43394b6b89c6 0x54c09c808896db 0x1d41cc84f707ee 0xfdc0444b6f81fa))) (q (q (w 0x1a41cc8b7180f2 0xf8a5b7cb6f001a 0x1e41fb85bf0702 0x1e9c2c64b7389ee) (w 0xbec5ac4b758df2 0x914127899a96b3 0x17040e7855c96ef 0xcc4199871896f3)) (q (w 0x2c944838b5896f7 0xd3c4f081e896fb 0x2dfe0d7832b13c3 0x64402986f50039) (w 0x142c541839d0746 0x1e444918af3079a 0x1f6c3ee8aa30d96 0x162432787df0fb2))))))) (q (q (q (q (q (q (w 0x914127883112be 0x2b842c483908747 0x22d445e8a0f0c9e 0xd3c39087230e4a) (w 0x18d427184dd0746 0xd321d1cb7d065a 0x1fb433a46f59222 0x2b865a7895e9223)) (q (w 0x45219ec33d03fd 0x190c3344b4f86e6 0x2e0622f8b7696fb 0x22d44758ae50575) (w 0x2e0e1a7872115cb 0x14ca5c2c79903cd 0x16241ce864f123e 0x6445c2854e8a67))) (q (q (w 0x35c06d82ef06fa 0x2aaa2c4c1b50a4a 0x22d44c782bf0cde 0x247e0da81130d82) (w 0x2b241c8873d0b11 0x80c3378aba8b13 0x2bec0f38aab1616 0x2a8c374898f11d6)) (q (w 0x142c3c3877b0efe 0x247c06d80d7036a 0x9ec0b9835a8cdf 0x2aac1e4854e923f) (w 0x19c257dc1b50a4a 0x1d041be4b0b8b5a 0x263c56d8afb0a9e 0x14943c3877b0d96)))) (q (q (q (w 0x1e6c2a74b85836a 0x1494596837d0762 0xec63aa8b450e82 0x2a4361891b1679) (w 0xec61d882ef15b6 0x52e046814b010d 0x15842ad823b03fd 0x199c2cd860d0c86)) (q (w 0x1a404447558cd6 0x11141d98370968b 0x240618b878886 0xfdc0b480849713) (w 0x276c4e14b8b80f2 0x2e2c260839893b7 0x2e3e3218664971b 0x11141d980251719))) (q (q (w 0x2e2400680d30886 0x11c423384630096 0x228a5c6c61d0832 0xcb41d18aeb95d6) (w 0x6d41d84b918952 0x22de45b8af28763 0x2b241c88a8315b6 0x2e4e510839895b7)) (q (w 0x21ac5c283b10a15 0xe6c2538b9316e6 0x172c27184dd15b6 0x258402a805100a6) (w 0x16645c94b85865a 0x2b6c18f83bf0cd6 0x144029849f094e 0x2a8c553834e95b7))))) (q (q (q (q (w 0x141c08487870e56 0x2a9e5768adb15f2 0x21bc33d832d170a 0x13c5c688631722) (w 0x2b6e421886912c2 0x2d641a78af31701 0x228c3f6872b1546 0x11c45824b81865a)) (q (w 0x1445c0886f0832 0x2a9c4314b8580a6 0x2e04437867b170a 0x210c56d84d9065a) (w 0x214c02880530592 0x2b6e1648842954f 0xd3a5c2c5c10ac5 0x18d450b4b4f969e))) (q (q (w 0x2e460688444971b 0xe6406883b30885 0x268c2224b919722 0x2d5c3d949a38886) (w 0x17fc14381af03b6 0xafc4c8834f0bf6 0x1b0c454832d0576 0x1c9436088eb116a)) (q (w 0x35408983350efe 0x106430e847108ce 0x2a8c3d1477f90d2 0x297e52f834c972b) (w 0x2e5e27184dd0df1 0x2c041e68b4103cd 0x2dfa580c6cb0dd2 0x13745644b41848a)))) (q (q (q (w 0x1fb43394b7f89c6 0xe443d88b010b7a 0x16f626e84e3172e 0x22a429b818b1575) (w 0x1f942ff8aa30dd2 0x1ec633a8a070fda 0x2a2c54188b70225 0x214c3bf8862916f)) (q (w 0x281a3bfcadb154e 0x2dfc418863d050e 0x36c1b0835f116e 0x12a41d148b78102) (w 0x162431e85bc8747 0x1626271808112be 0x184443583b10cdd 0x1943338b73015e))) (q (q (w 0xe6c2538b6f1726 0x19ec510831f0b12 0x172c27183a310de 0x90c04080db15da) (w 0x93c45b8169017e 0x278412c87f71682 0xc244d74065865a 0x1ec42fd86350c7a)) (q (w 0x278412788b700ca 0x36c06b82951682 0x158a032c32d0102 0x2e02040c5bf1356) (w 0xe8c184caf9015e 0x2e4a1d1c32d0952 0xec633d831f12ee 0x2041d883a310dd)))))) (q (q (q (q (q (w 0x6d40d9886b0ada 0x19630e8065035a 0x1b7a1d1c40f15dd 0x184c236458992aa) (w 0x214c03288688b7b 0x19656d8aa70efe 0x1fe45a88eb00fd 0x19be20c84710885)) (q (w 0x106427a84f71721 0x1fb433b477f88e2 0x1943bf88628f63 0x22de49285068eff) (w 0xec643784f70761 0x1fc3bd85070952 0xc2203fc4d9065a 0x136419683b10952))) (q (q (w 0x25da03fc07f0366 0x214a184c67b063e 0x2b6c032877f00fe 0x4f40a6808480cb) (w 0x2b3417b83e502d2 0x96c437857f129e 0x19bc012849f1642 0x12c00680d3088a)) (q (w 0x13c30e846308ce 0x10645c4886912c2 0x248c546407f88e2 0x23ac19a8a0f0f76) (w 0x1c943938729014a 0x13dc55489a30e42 0x96c15881d909ea 0x1064434886d10a6)))) (q (q (q (w 0x21b4431847100fe 0x2ba4554407f90a6 0x96c15881d9065a 0x1fc0a6c86d10a6) (w 0x2d7c05c407f90d2 0x283c0898115029a 0x278439281b3066a 0x21b412d832d1552)) (q (w 0x76414a886910a6 0x19456d807f0562 0x1fe254850680cb 0x7fa032c2d100c9) (w 0x142205cc27504d6 0x184c2b0414d913e 0x12a4428427588da 0x1941688b668763))) (q (q (w 0x1c8445a82ba80cb 0xc7618e83508eff 0xd42492c3030b0e 0xcb4572494f920e) (w 0x156c11d81d492ab 0xcd432d49ab8ac2 0x27861968b828cb7 0x2a36283891d085d)) (q (w 0x191a490c2f71241 0x76c2ea4aa78922 0x2aa63dd853514aa 0x19c255dc4210019) (w 0x222486c507121a 0x2192566c26d00ee 0xefc1cc406580ca 0x2986530864e95cb))))) (q (q (q (q (w 0x32574c3d30b8d 0xed41b84aef80d2 0x2c8659f85089603 0xae259fc03b06f9) (w 0xaf25a0c32b0376 0x20c422f8a8b037a 0xf042a54b679336 0x2c865908b6f878a)) (q (w 0x17602e80610019 0x1861b080af0865 0xe625c0c3010ca1 0x2e462628b838972) (w 0x2e6634c87a50b19 0x39600286bd01c9 0x1af62d7863511e1 0xc8a5cdc7150fc9))) (q (q (w 0x236a5cec5af0c6a 0x144246dc57f0c6a 0x1a04331450f8a1e 0x2e7e26384488a23) (w 0x1e225d0c5930cc5 0x1fac33b4ba38a76 0x2e9e3dd85d8974b 0x114251ec0411479)) (q (w 0x11425d4c77b1166 0x2ea42834bab8bf2 0x18d450a87e49753 0x119c1eb8388942b) (w 0x18742108469175b 0x1764565850a975f 0x4d439783649763 0x22fe45f86569767)))) (q (q (q (w 0x2ed62cb81a10a81 0x2ede2ad802d0ab9 0x15025d2ca371749 0x14a429f4bb98a52) (w 0x2ef62be8bbb8ad2 0x2efe07a80fb0019 0x242a5e0c41908d1 0x4bc2834bc383a6)) (q (w 0x15a42948bb6825f 0x245c2a54bc58c36 0x149458a4bc788aa 0x245e48b854e962b) (w 0x23cc4acc9590ba5 0x11bc4b14bc98b5e 0x2f2e263866a92c7 0x14d25e6c1011781))) (q (q (w 0x12242174bcf8a4a 0x37c2294489890e 0x2f4e294861897a3 0xaea5eac281053d) (w 0x2d843824bd7865a 0x2f66180877696c3 0x110a5edc68b0a39 0x153a5eec4410052)) (q (w 0x43a5efc70f0f3e 0xcb446c4be182c6 0x24bc2164be389c2 0x2f9e0bf851a97cb) (w 0x5622abc4ef0aad 0x188423443d587aa 0x2fae10d81a697d3 0x111a5f6c31b0cd5)))))))) (q (q (q (q (q (q (q (w 0x1de43b64bef8a7a 0x268633e89a097e3 0x1e5a5f9c3f50a41 0xf5c2344bf59562) (w 0x11c42334bf788ce 0x5740a34bf98c3a 0x1f0c37e829e97f7 0x24ce23a893297fb)) (q (w 0x18c25ffc7150e15 0x11ec3e64c018c36 0x110c1d984449807 0x301e3ef89c2980b) (w 0xd3a604c77f0699 0x15b43184c0b84b2 0x15a46004c0d8c36 0x304655882a0981f))) (q (q (w 0x304e231804b08cd 0x304a602c0c91809 0x305630e841908e2 0x156c0e883dd0b8d) (w 0x1a1c3184c178ac2 0x305c60cc61d08ea 0x1584024847508ca 0x150260dc61d070a)) (q (w 0x1242344c1d8b26 0x30862d181a6983f 0x1502611c16d0a39 0x14ec3184c258552) (w 0x309e4718b9f0c12 0x30a62c9859906e1 0x27ea615caa313a9 0x28dc4f749fb836a)))) (q (q (q (w 0x13844a147a18f42 0x30be0b08a80985b 0x11cc618c0c912dd 0x291c33544738832) (w 0x30ce0bd8522948f 0x2e3a61ac41d0885 0x87c2d44b8f8b26 0x11043078662986f)) (q (w 0x50a61cc3ab075e 0xc0c53b414380de 0x30ee0b6851a94ef 0xa045eb4c3d899a) (w 0x16a2620c0df187f 0x12f424e4c43843a 0x311612d85d8893b 0x1ec2623c7bb0bad))) (q (q (w 0x243c33b47b19546 0x312e064866e9893 0x1102626c31f12b9 0x170c2f74c4f89aa) (w 0x314e19282c698a3 0xb1a62ac41f08cd 0x131c2204c578c4a 0x316e10c81a698b3)) (q (w 0xaf262ec3010699 0xe1455d4c5f91ba 0x2aee310846508ce 0xaf4193808f14cd) (w 0x281a630c2b91682 0x18d44d789cd09fe 0x8d42e349af865a 0x31961bb845698c7))))) (q (q (q (q (w 0xc4c2e082670bdd 0x18841c34c678cd6 0xe42634c55d0abe 0x1e3a635c3a9090e) (w 0xccc4af478f8c46 0x11ec3184c6d8662 0x14fc10b8a9298df 0x1834638c5411527)) (q (w 0x19ec2c9895d0cc6 0x12a431a890c98e7 0x7fc1898b7c98eb 0x2ac05982ee96fb) (w 0x31e6254842898ef 0x22d406f88dd0575 0x2a8c3b04c7b9166 0x5c1778c6a98fb))) (q (q (w 0xa74329829f0ca2 0x32063a6829e98ff 0x662641c3050ca5 0x117c36a80e3161a) (w 0xdfa36ac99b1062 0x13844d44c858782 0x9645a74c87865a 0x73c4e04b4f80aa)) (q (w 0x32262be85349383 0x45249ac93508a1 0x6941b74c8b80aa 0x29a65348450991b) (w 0x11b2647c1a11475 0x171a2aac6190aaa 0x28143394c9187c2 0x23ca64ac32d1927)))) (q (q (q (w 0x13843384c9789b2 0x12a44734c998c6a 0x326e2ca836e91cf 0xe1a5c2c1c71709) (w 0x41c22a4c9d87b2 0x3286558829c993f 0x169a651c2f71315 0x2c42652c3bb043e)) (q (w 0x13543334b11894e 0x32a621e8bba994f 0x148a2a9c0a50aa5 0x188c4e04cab87a2) (w 0xea41cf85da9383 0x28ae1478a2a995b 0x30c2657c979085d 0x12a43804cb18832))) (q (q (w 0x17d41e985c89967 0xffc4e94cb58bde 0x14fc26b8ad0996f 0x28b4306866b0a82) (w 0x291e2658a469973 0x1f3620c846f0f99 0x28c265dc31b12ed 0x23ca04fc117013e)) (q (w 0xeec61b4a319212 0x2fe620c8bf8986f 0x2eda65dc6831975 0xeb461c4bb78c36) (w 0x24ce30e89329873 0x2f3265ec61b17a5 0x15bc5c24bcd8c4a 0x1c7e25f871e970b)))))) (q (q (q (q (q (w 0x2eba59bc4ad166d 0xe7c2994baf8016 0x2d3e0af8b4e8a67 0x1552492c2571249) (w 0x15bc63345558c42 0x10241c9840698cf 0x157c3038562880f 0x157e20e8b888813)) (q (w 0xe422b1c57318e5 0x25a5c4c4a1094e 0x133c62640978a4a 0x295c3078bee989b) (w 0xc7c26a86670cd6 0xac5804bef81a2 0x295c335860f088e 0x1354068831f12d2))) (q (q (w 0x32fe4b0880e98e7 0x19ac652cca5028d 0x23c35d8a669983 0xa8414e822705c2) (w 0x2ac451382bd03ca 0x6d41408aa30dd2 0x794102829c9987 0xa043748ab11986)) (q (w 0x16240f24205836a 0x2aac0da8b39045e 0x1aec047845e8b13 0xa8429b82bd0032) (w 0x1b7c4ba88a9116a 0x63c29282810dc2 0x24b41024b39836a 0x1c5a102c2811562)))) (q (q (q (w 0x117c1b186370822 0x541d385cf1666 0x1e5c29b85350f66 0x79c0f28035040a) (w 0x1a6439a87a51672 0x6d42a78afb1336 0x63c14085890a4a 0x105c38b45899556)) (q (w 0x1f8c38b44178c7e 0x2cbc398863906c6 0x1f2a398c3a71592 0x105c38b8135081e) (w 0x81c2c487310c7e 0x14dc29a83a70b9e 0x2aac57d82050f2e 0x153c0f3803503ca))) (q (q (w 0x1f0a102c525036a 0x65c15044178df6 0x6dc02881e68df7 0x166c13b85f48e2f) (w 0x1e964bc82a28e63 0x199424f82f7085e 0x5b40a347b38cc6 0x130c4b447cb94fe)) (q (w 0x164c65c492d8c82 0xed433549698cf6 0x22d44598c5e92f3 0x2aae1d98ad094ff) (w 0x2fd429b4ad18a82 0x23544524afb8542 0xb8c15c48d5821e 0x28942a642e385c2))))) (q (q (q (q (w 0x44c0478b34944b 0x3642284b33822a 0x32e61bb8a089673 0x330e452844f01b2) (w 0x2ecc1c884a50859 0xa2415e4cc585de 0x2a642164cc781c2 0x332645e891b095a)) (q (w 0x2d609a86b90169 0x21b250fca1f0ff5 0xc044d74ccb87da 0x32ac28e49af8502) (w 0x38407180b49957 0x133428f40b581be 0x8b42ec4ccd87f2 0x11bc62c4ccf844a))) (q (q (w 0x334e454874899a3 0xa043bfc77f0695 0xdc0734cd5865a 0x1192073c2bb0572) (w 0x2aea01fc03f0086 0x335e00484f101ee 0x14d41d3858312bd 0x13943384cd98a6e)) (q (w 0x5d40a94cdb8c76 0x33763a0837e82a7 0x337e27284e712bd 0x33863ef872b0695) (w 0xe62671c283115d 0x339e1fd8ce587ea 0x141a674c613088d 0x18c2675c509073e)))) (q (q (q (w 0x204a676c61d0cf6 0x2042677c47108fe 0x224a678c87108f2 0x702679c5b50b72) (w 0x257a67ac45f0db6 0x33c212acb2d04aa 0x2c45284cef99de 0x14d41d3858e99e3)) (q (w 0x33de0c78525012e 0x2b8a358c1350d61 0x2b8e15086fb031e 0x1b5e0cc845f0dad) (w 0x26b457181e10026 0x139c33b41e18162 0x136c2508a8c95c7 0x33ee270867699f3))) (q (q (w 0x282267ec0df11a9 0xd7c04780390782 0x113c45285050032 0x27f4491842f085a) (w 0x1f943f387eb1236 0x2dda67fc4e1081a 0x34061a68351064e 0x289a681c5ff0a99)) (q (w 0x16ec1998c939926 0x5240a34d058376 0xecc4bc4149828a 0x341e0c782a092f3) (w 0x198a684c793012d 0x8740a34d0b8c22 0xfc0914d0d843e 0x1dbc257403f81e6))))))) (q (q (q (q (q (q (w 0x5c36b44af8d6e 0x158235bc29d053e 0x1b5e31081cb070a 0xbd6306861505e9) (w 0x1dbe14080df0575 0xe1a687c4c90a39 0x1342ad4d118086 0x1cf41bf4d138aba)) (q (w 0xe1c2b24d159592 0x345e0da8a268acb 0x236a68cc63511a1 0x1b2c0884d1b8b5e) (w 0x347e2c3895e9a3b 0x1622519ca330f7d 0x345c14e8331041a 0x263c45a89750502))) (q (q (w 0x1b8445485350dbe 0x7942c4c525031e 0x7ac4ee829c9a43 0x29fa691c18f0502) (w 0x37c22a4d2581be 0x33761778cdc9a4f 0x1c4e16383750e25 0x1752694c02906dd)) (q (w 0x18045e84d2b8afe 0x20e42a04d2d857a 0x34be07084509073 0x2d2698c3ff0bd9) (w 0x2782699c42d0032 0x2786270816301be 0x34d62708be308a9 0x334269bc475070d)))) (q (q (q (w 0x10645ee4cd18832 0x23ac4b24d39898e 0xbfc37949659166 0x24a41a54d3b85f2) (w 0x16e463b8c6a9253 0xa7c32889c3037a 0x22f451386731282 0x1c8c45a88eb12ea)) (q (w 0xcb4140834b0e42 0x348269ec3010c6a 0x2842690c1b5031e 0x2a5a69fc283050a) (w 0x1ac402b4d418952 0xdec07189ba80af 0x26ee0b1834e8d63 0x350e31b84a50c9d))) (q (q (w 0x392650cca10fd9 0x13460f4d458156 0xa6e14d8350983f 0x29526a3c0df19a9) (w 0x30c23ccc1030f32 0x1e1433b4d498c12 0x37c1968be311ba 0xd846614d4b89c2)) (q (w 0x35360da89ae9987 0xa7c15d808f0d6d 0x1fec0de82811a2e 0x18d41808a4114ee) (w 0x22f43f68ab11546 0x353e1968d190fca 0x34d446e8549140d 0xcb46a584e117c6))))) (q (q (q (q (w 0x76c2a64d5181be 0x354e454879d179e 0x1f6c4c787911551 0x2aa629287d30fb2) (w 0x1fec2ea834511a1 0x1e7c45e87b50fd2 0x16bc2bf879b131e 0x3242224d558c6a)) (q (w 0x22de45b83509aaf 0x35662c1858112bd 0x1e1646c88dd0f09 0x236619680df1286) (w 0x271a46ec9ff11e5 0x63c14e49ff9aaa 0x357667087fa9ab7 0x357e68c89450695))) (q (q (w 0x5646b0c0470711 0x2a2c4184d6388ca 0xd6c17b829e9acb 0x349e2708d269acf) (w 0x19c26b4c2830539 0x7aa6b5c4e30b72 0x1d6a0c5c18b049e 0x1d6e20e829101ea)) (q (w 0x35b60c883610a6d 0x2b526b7c32916d9 0x16d42ec4ad58122 0x2a0a1e1c3c31ae3) (w 0xd2a6b9c8310366 0x128c5484d7584b6 0xbba6bbc5070a12 0x19426bcc0d901ba)))) (q (q (q (w 0x20c26bdc63905fa 0x23ca6beca8b0b6e 0x95c1a54d7f8c6a 0x2a442844d818606) (w 0x31760b18c5c9b07 0x361637687710965 0xcc6964d87874a 0x1b62696c0df006a)) (q (w 0x266a6c4c1c103ee 0x33226c5c32f0652 0x241b74cc9881a 0x1c76067871c9b1b) (w 0x15326c7c1ad0aa1 0x16bc4798d918bee 0x36560718a829b27 0xa72358c1bd0d61))) (q (q (w 0x2ac41a58a2703b6 0x39a0edc72b1546 0x59460540e7851a 0x302e24f850a851b) (w 0x365e02880dd0221 0xdfc01a803b03d1 0x366e22f8d8a9b33 0x35e4177837b08a5)) (q (w 0xd7c5a9842c9b3b 0x113c1e4892a96a7 0x13cc1cc4d9f89ce 0x368e0ba85229b43) (w 0x51a642cc85089d 0x162c3284da5899a 0x133626683989b4f 0x1540f54da9897a)))))) (q (q (q (q (q (w 0x36b66bc8b889b57 0x19c26d7c03b03cd 0x31326d8c6690c66 0x18e43284c4d8d02) (w 0x36d60d98cdc9b67 0x7aa6dbc32d0ce5 0xe945d94db98412 0x36f600a8bb29b77)) (q (w 0x4441e380151439 0x4ac0a84dbf88a6 0x22942448dbe9b83 0x10342178431074a) (w 0x36fe2a486768913 0x139c31a8cc90721 0x6541514dc389ca 0xd1c4c94dc585fe))) (q (q (w 0x37260c58d8a9b8f 0x36ca6d3c3031b4d 0x6c44af4dcb85f6 0xf2468a4dcd86ee) (w 0x37460e985609b9f 0x19ac52b857d16d1 0x2d6e0088b5a96d3 0x374e1e083c90ba5)) (q (w 0xa8a123c2471061 0x35126eac18905fe 0x18ec1c84d458166 0x375e33b86750792) (w 0x23ea19ec33f0679 0x8342c74dd99a1a 0x163e0c787490546 0x232a5a6c3311699)))) (q (q (q (w 0x232e0c782810312 0x376e31e82e10ce9 0x14221e4c3c919b9 0x1ccc1b24ddd8782) (w 0x1cce1d284b30ee2 0x2b223b8c31b1081 0x91a6efc4ad094a 0x133c433424784a2)) (q (w 0x89402b81e684a3 0x91e5418831048e 0x7926b4c2fd1ad1 0x1f0a123ca11048e) (w 0x10c231fc8310c7e 0x193a6ddc42f1b76 0xadc1a54de18bf6 0x36be01a8dae9bc7))) (q (q (w 0x114c01b803103cd 0x361c2184daf9b5e 0x19041cc4d87885e 0x32b66568d849bcb) (w 0x32b2011c02318b5 0xd2a62dc3c3090e 0xa5c3e14cad85fe 0x6d43368416852f)) (q (w 0x12ca20bc2bd0576 0x1542259cb47090e 0x6450e4551836a 0x2d1e306853e8cdb) (w 0x2bc26f3c5670a7d 0x16840d34af181c2 0x379e2948de69bd3 0x34526f5c08f01c9))))) (q (q (q (q (w 0x96c2ed4ded878e 0x37c6195899a9bdf 0x9026f9c1b51bd9 0x9060e7826d0b82) (w 0x202a57ec16b15f9 0xc0432b4df58162 0x37de01a84528caf 0xd2a6fcc5fb0539)) (q (w 0x1ade14e86b70406 0x37ee17c82ff1335 0x37f640a80b11075 0x20fa6fccdf90ca5) (w 0x14e241fc81b0162 0x9c40ff45398afe 0x1b4557427184ce 0x1b618981470282))) (q (q (w 0xa72557c01b1b75 0x28226ffc2ff032a 0x16cc2ec4e0186c2 0x35e41e083909c07) (w 0x2bc2848af519d6 0x702702c4e1020e 0x2bc1774e07845a 0x16dc3394e098152)) (q (w 0x246c2928b529c17 0x18ec6c24b539152 0xa72706c37711e6 0x2c4407420b8416) (w 0x1a041f9851e9c1f 0xcf455081fe9c23 0x2cae595834a9543 0x2d1a709c5b70ba9)))) (q (q (q (w 0x2d1e5d085750b26 0x19da0dfc22b037d 0xd6a703ca271c0e 0x267c2ae4e158172) (w 0x386656585d89c2f 0x248c4528e05089d 0x1c62702c40d146e 0x1fac6c9420d841a)) (q (w 0x386e3b48a370f3e 0x28ea509c67d1425 0x11ac3fd4e1d8336 0x1fee2e0855c88d7) (w 0xe6270fc4bd0731 0x245c5e84e2187f6 0x36161af8d84922f 0x2292708c4f31c21))) (q (q (w 0x37c711c4e117c6 0x1b2451b84889c4b 0x389e38587111236 0x2742714c6811741) (w 0x16840ff49d18b5e 0xe4435882ee9c57 0xebc6194e2d9132 0x1f02717c7890cc6)) (q (w 0x16b42ae4e318e56 0x17fc3bc4e338ce6 0x38d601d8cdc8ef3 0x1db271bc70b0575) (w 0x36dc4294d1d9a3a 0x15040148ab69c73 0x2e6c5b640298a86 0x153255bc63d050e)))))))))) (q (q (q (w 0x347a5cdc5b30376 0x26042164d1f8b0a 0x1ce1fa80729303 0x44a71dcd2d0221) (w 0xdbc5064e3d8cb6 0x39062678c229c7f 0x28dc3cf87eb0cf1 0x139c2dc844f0ed2)) (q (w 0x65c4be467986ee 0x139c01a8d149c87 0x1d9408888a508a6 0x2caa01ac40d0d86) (w 0x37140cb8c81065e 0x1f943b08ab10546 0x2cae21889670e46 0x1d5a722c5ad0811))) (q (q (w 0xa5e2188983052e 0x391e2738377178d 0x1ada724c5cf1701 0x31da35bc72b1562) (w 0x1be414f85270d62 0x1c54664879f146e 0x139c27289751b86 0x1ef4385870f0e22)) (w 0x103431a832d0576 0x293c2810602 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(14,128450877253388956818538501),(17,98967322140813),(20,8560320698774942154901),(22,127006949040225),(26,8437734962091150171583869295443988),(30,1855536378965319712),(31,67103352950413652806238343),(43,885524789128048197636),(46,92918531629193),(48,12544240884268098854917),(50,8412530502476195242009),(54,9335043388883304874129),(56,1153060609606779054),(57,68009789024702986265403524),(63,12987070831177568526368),(64,74357830281905343284166742),(72,12544200348019135275027),(73,126033542186047456325828627),(75,13134545706772720951337),(77,14564368470),(79,76171403451734879827820699),(81,968371786755506323),(90,3209981195393813356548),(92,132504104681649),(95,14429888659),(114,1992356458997280194564),(115,6287759921559154487898967522721796),(117,1400652473018236948),(119,14020088513050473570349),(124,118209782145156),(129,10920927384338698674214),(139,1108009767241474203),(140,37782695435645196773670965),(141,192970331111500),(142,19647332212727234408218646),(144,1531305793096949842),(148,118209647788164),(151,4501442454832206561312),(152,999901933895573646),(153,9298023808193998979227),(154,213856219611140),(161,8117490733720645353617),(164,1004423675800354956),(165,7674638251220450508936),(166,1265564827913945120),(169,8302034716959037333646),(197,10920927390935567114248),(209,1265562078530912276),(212,3481897),(223,10846969271807239315462),(228,106389641590200916993515552),(237,1072075721353374567144484126761),(240,419242000169142919526458906160229339176966),(241,945823066384058867567972327468),(247,14563328084),(251,216057927548972),(258,59488956659663841706005026728650768388),(261,11363685274753373192237),(262,4021678471983831351342),(272,67102467358087024095707278),(288,1085494516071653521),(291,49183525075845407673409557432591499268),(296,16980353120),(298,2271852729299684337512623165022254),(305,33852284393686771224117264),(312,132503634845865),(314,609136625549340423124380074134),(325,14757656497436332810258),(326,11806353092076256960529),(331,2474704065155258334920596617863188),(333,96716463884617087231197205),(346,13826097307),(353,8560320698775009263749),(369,1396149423549374502),(371,126035017979635242799349786),(372,11806208974137992675345),(374,2433305),(375,224851335888900),(376,1013422079700615318),(377,1400667318371532822),(378,1022421581635739802),(388,139104395829429),(389,12953559214),(390,139101174472878),(391,12685058222),(393,16980091054),(398,37782916774043986845630496),(401,4501514521223411515440),(410,3449113),(414,12819292332),(416,77380329298372757644959878),(420,160950945671151468505186172948),(428,188574432346206),(441,2629913),(456,224306412503116),(465,1531277205727518788),(472,9297978721614351212598),(481,1657386791655301168),(484,4095636590559383044100),(486,10330424401798990340103),(490,8191295734861366821014),(500,1445673074249875476),(515,131956429430928),(516,1071984270166769830),(523,68629671273067622827868845546506887190),(532,15385147558010427047996),(538,1396146124611698710),(555,1540284404713824326),(558,1153056760108064921),(559,222652312633348),(560,8560320698774472663204),(562,999917878962077846),(565,13614260143428863828028),(569,139102651064473),(580,6937425968304082457275573987360788),(587,26297162157928486757777430),(590,9224385468831423414426),(599,3542193746401240399948),(601,881518489092744675091643342884),(602,2515249074903823188992562502352900),(614,123709890969806),(636,14020088513050473963612),(647,9335178524913900683425),(648,9335178533710866424028),(659,309515236176951744985756508182),(665,4612235513113841639501),(668,13134644792563807584292),(680,13208364209364596613161),(681,990910679572062229),(682,619042261483807790925434208406),(683,68010194893611054185111712),(684,1715922041267961924),(687,1026939476591943827),(689,9335137994716076212392),(690,609138438938087858917432672390),(708,10957829906074121445417),(711,60487095108641117244522027164792856596),(734,9076820523440733208726),(742,1661854653530554376),(744,1711436585126035516),(769,1927607717301207090),(799,1022658159721837666451467911212),(810,1253428),(811,14020088505352482988085),(813,1265547233580154912),(816,1153060608667197628),(822,3689754181594427990037),(823,120960709206164),(828,463918595878543422),(839,3579082729299630407712),(840,14362091615),(841,216055242866692),(842,972894631594008597),(843,139103053717710),(844,213858904293420),(845,19042574141505591390339090),(846,1540278906014556182),(847,12147925126),(848,824227455648112664),(849,15385147558008749203476),(850,19647258394216945212899348),(851,124826092160020613624643610),(852,108312969494662),(853,17249050688),(854,1445673074249875464),(855,1860016886029533206),(857,3318025),(858,3318029),(859,71946493673769882459112421467768373254),(861,1612345298024325127),(862,4612194984565821636688),(863,3318039),(866,9335137999664684073136),(868,3514649),(869,3547417),(870,3186971),(871,3219739),(874,421966752096624259329823143097241952206852),(875,8560329705974398263431),(878,3350823),(881,10330415389651463372805),(882,4612122915425703477313),(884,3547433),(885,216060075294796),(886,220458121805900),(887,7674638252319962153096),(888,972895731307806868),(889,224854020571180),(890,4501428928088392564768),(892,222657145061452),(893,11363649242107861958661),(895,29319919505397767626555414),(896,4612100396326377136148),(899,14056905428455328612372),(900,2548009),(902,1384500),(905,6937193211099269804917620864696407),(906,1878068121400131634),(907,10920936384940078211079),(908,2361457992901419450412),(910,1031445275444158597),(911,9445872508950864920789),(917,3547457),(918,8117414159882596286597),(920,77380587593332631719485585),(921,37480390189264943884836868),(922,3318085),(924,3187015),(926,3252551),(927,3318087),(929,3318097),(930,3318109),(931,990895282853150867),(932,107605761626495690282967060),(933,15385039458423552778281),(934,1955584580685928644612),(937,762589200042650530363560067078),(938,5192923330552536312854939442921660),(940,1711436584052031539),(941,14295687315),(943,9076816018191838306482),(945,2810153),(947,9076811516241478590614),(949,34155954856778657585217574),(951,11437373172956055117849),(952,1139514621787897910),(953,107605761626495690752827428),(955,4612194980714644938793),(956,1950113068638199830),(959,19647332235249081641205782),(961,74357276803008194235818162),(962,14130629346659406372886),(964,77380587633869427754893516),(965,633901773527669423100053332116),(967,9224412492627606724791),(968,3449189),(969,3481957),(972,33249260523574189116170278),(974,3449191),(975,3481959),(976,1616845598379098182),(978,1535760461839237140),(981,63475173264295088192798852),(982,33854018585804027250196524),(983,633901773527669425848832401556),(984,170981440864318),(985,5192923331761277002917761473871892),(988,4612194981816907989030),(989,3481969),(990,3468379745758382317590),(993,1860053722890649650),(994,1337631218984419376),(995,1914089222039158820),(996,1391671665264181284),(997,68917073743762315646640276),(998,1139534415213011092),(999,990909030103941189),(1000,309519165702428369790305640480),(1002,963862685744357416),(1003,15385147566807594008612),(1008,3137845),(1009,3136320334185749331972),(1021,74357830281905344559308966),(1048,217707194990636),(1052,71335183677961894102401192),(1054,69823731201487537983512728),(1055,8855247886883912065045),(1100,12618036870511105556559),(1101,1139548160517644476),(1102,84122438606985),(1103,2892057),(1104,309514329740841444447195701270),(1105,210015110283326),(1106,1540282755446382614),(1107,210013029818430),(1108,3416421),(1109,1607847196761096240),(1110,28412966809682178847457288),(1111,11363577188362316300313),(1112,11363577188362450542617),(1113,3383639),(1114,3383607),(1115,29319919527907518755242016),(1116,18740379584583234373206036),(1117,25691961310803128658108438),(1118,3416445),(1119,37782916796576829731733536),(1120,37783433377471237355864141),(1121,37783433354953239219109920),(1122,37783433323428041827393568),(1123,923346238124015764),(1124,23112737947774411899109361344386833404154432815272),(1125,6287690594801260494776427457069060),(1126,1071984270166614182),(1127,10330568524683647590420),(1128,1720442135448969278),(1129,1080994217999302821),(1130,28412966877236173258014740),(1131,1265563178176757782),(1132,4612109404625479065625),(1133,4612194985665198800944),(1134,36876406926329292692013126),(1135,117107988676740),(1136,9224480046622218576019),(1137,77380587570808037050065044),(1138,1396149973036736534),(1139,12544348973408069525524),(1140,1612349146651058246),(1141,3383679),(1142,3137917),(1143,3468379744109114875926),(1144,37783433377478385121067088),(1145,1720442135448969310),(1146,8744711522236567945300),(1147,228705801322558),(1148,1153060609405583580),(1149,12953575596),(1150,1612349146651205702),(1151,14563311640),(1152,14563876960),(1153,14563409944),(1154,3468402264857574031380),(1155,3121473),(1156,3137895),(1157,127008962560166),(1158,4501501003276764282912),(1159,1724931989905735712),(1160,237502699651134),(1161,3121461),(1162,1855536379099480096),(1163,255045269985471697525504524313),(1164,2548021),(1165,3416405),(1166,2892117),(1167,9445818439365111021713),(1168,1153060609605869629),(1169,3514721),(1170,4612194975767178092576),(1171,1445708813008764960),(1172,1391648023146627120),(1173,210015110414430),(1174,140754468692149),(1175,3449173),(1176,1535756613347213332),(1177,123709488251030),(1178,14094852763866106617878),(1179,1607853794636169276),(1180,74357239914028594649227462),(1181,29319845709414273399390228),(1182,210015110414398),(1183,1873533183140954144),(1184,1720442134173589559),(1185,1720443783441031223),(1186,3137857),(1187,4058707070319363227680),(1188,2629943),(1189,1445689568937787430),(1190,9076811514592278274246),(1191,1715907196182986784),(1192,1445688469291827220),(1193,1441187618577842208),(1194,1860038327513047062),(1195,11363577185613537116185),(1196,1724940787072729168),(1197,3023207),(1198,9445872508951536042172),(1199,3320765255823988736044),(1200,79167588868105),(1201,1013430876867567764),(1202,1860038328989564990),(1203,15384967400829514850324),(1204,9335137996365947895996),(1205,139105066664108),(1206,1720437186975481918),(1207,1139529467276443796),(1208,121510666346702),(1209,14832804046),(1210,3416373),(1211,1153060609002676412),(1212,1153060606586691772),(1213,25692699239112873404039188),(1214,25692699239113973116993556),(1215,14563876950),(1216,32644723813301223768604740),(1217,30528992889958886600376340),(1218,1391648023012311072),(1219,3514709),(1220,9076770979995400429718),(1221,1153060607593250925),(1222,1013428677844189334),(1223,3383655),(1224,210013231210558),(1225,210013029646387),(1226,77380587521269540660576461),(1227,16980353230),(1228,9445872497403912134830),(1229,222105241501740),(1230,4169459608299785142320),(1231,131957435981998),(1232,139104999973045),(1233,8043753310768959438996),(1234,210022760693822),(1235,11843233067774922489876),(1236,14094852755069543628822),(1237,609136625549358428175966994566),(1238,11363577184513824161817),(1239,4612122903329062166566),(1240,8117414164280978440340),(1241,4095641104608263618604),(1242,1391681012522254396),(1243,37783433282875301464145940),(1244,279804976653788186213557207060),(1245,11806353092076257017881),(1246,2398346975800010735636),(1247,19647258416744840497987604),(1248,8781695141208258961583),(1249,208915598639164),(1250,138555311251642),(1251,1612350795918647366),(1252,4612235516961863745596),(1253,3121463),(1254,37782326356633689086378022),(1255,1657386792527913008),(1256,1612356294147891270),(1257,9445746394417134698656),(1258,1396151622304153638),(1259,17249050736),(1260,1391648022676783142),(1261,4612100385331395133472),(1262,2531625),(1263,279804976653788186214161260582),(1264,3579060199205053530137),(1265,1008928926440472731),(1266,67707742001203571661652110),(1267,77380144799408473029337248),(1268,2398324455052759318560),(1269,9076816018191502762162),(1270,1400688211777126460),(1271,1540284404713799750),(1272,3579082729299831734292),(1273,83023128215684),(1274,33854018585810625662386222),(1275,277332120254960645426268086335),(1276,9445746394416664912032),(1277,31133418915278655752429609),(1278,3449175),(1279,4612194981816908169281),(1280,9445746396066469306528),(1281,3449143),(1282,3137847),(1283,4501428926438655279142),(1284,3320765255821304053764),(1285,4612100385331260874784),(1286,76171182117838041390874820),(1287,3449129),(1288,31131979875570177766735876),(1289,139104999973052),(1290,210564866080828),(1291,37783433305411993916112928),(1292,623994323909329235074650570885),(1293,1387141674270367780),(1294,3689754181594427990020),(1295,940942028867029695485570416676),(1296,16980336855),(1297,9335097462319832735908),(1298,108210298332287599078989862),(1299,1396149973036736550),(1300,7674768860557446594696),(1301,1126004373065261239),(1302,9445872513900143747260),(1303,1080990368634101844),(1304,1616859344019447902),(1305,1661881595122647120),(1306,1724931989905834064),(1307,3514711),(1308,1035945576267300947),(1309,9335097462319832473764),(1310,9076843046387410083975),(1311,208915598770268),(1312,1396151622304178214),(1313,4612194984565083340848),(1314,9335160511064878760114),(1315,77380587521266241387331744),(1316,8191210148874247389329),(1317,13134568224770857803817),(1318,29319919527907518889558048),(1319,1540282755446382662),(1320,19647332235247982129446932),(1321,4706086072895540145821421006397460),(1322,1612349146651205670),(1323,77380587498732848476881044),(1324,140753059373269),(1325,1080943079768596521),(1326,100067437764742),(1327,37783433354935644885319712),(1328,1265580222956011612),(1329,37783433354935644281241632),(1330,8855301943827497287845),(1331,2140029502323630850052),(1332,28412966863738020437475350),(1333,28412966809694825110355993),(1334,8855391997672062066729),(1335,131951059410985),(1336,9445746396616224669791),(1337,9076870068535266418886),(1338,8855301925678172479529),(1339,14020088513050473668653),(1340,77380587633865579531305157),(1341,37783101318059662709923844),(1342,9445872497403912110252),(1343,15237433991081509568534),(1344,12987016787982039646225),(1345,218254266122244),(1346,11364045576467592421401),(1347,106115355779217),(1348,1873515038850056200),(1349,1787959290313760772),(1350,29319919527918515347783700),(1351,1531274456545517588),(1352,1837530776884428881),(1353,584377824689863841435209760933),(1354,75868175800576053846638739),(1355,4612100396326712680473),(1356,14020088513049064480837),(1357,633901471333153050184327233708),(1358,138555311210669),(1359,9261373529272213880982),(1360,8191178623127905370262),(1361,3547447),(1362,131956697178221),(1363,138555311235258),(1364,115154353777909426801123369),(1365,121510263562405),(1366,10330361346455935041553),(1367,6896266878942124263804720187064326),(1368,3547445),(1369,125350030385157),(1370,17248952384),(1371,4058725094063721635895),(1372,1499200),(1373,8523395679932774531204),(1374,11806425149670160670752),(1375,3023129),(1376,37783433354950489835978772),(1377,15200680126069894455316),(1378,4612172457770383466516),(1379,114861087508179586625601596),(1380,217709342736460),(1381,3023201),(1382,8892267488468502978700),(1383,2531609),(1384,71335183677961896854192325),(1385,89464680070542517336350758),(1386,6896247072203837765527830072967172),(1387,841827035144207538489986695172),(1388,123622995615113317506555912),(1389,1482806),(1390,792713258540826760),(1391,79172421296209),(1392,945814603091556729632995000364),(1393,1720435536634175550),(1394,14631403599),(1395,1860038327513047078),(1396,131957436063918),(1397,4612122919274463871008),(1398,436899197338763296),(1399,80274080768134),(1400,1396163717401862163),(1401,1396149973036507155),(1402,1585320401255964704),(1403,1153060605445120093),(1404,29319919527918514005606420),(1405,30528992813381748808515604),(1406,10805051408),(1407,13208332681418425950249),(1408,130307430326404),(1409,990910679573217461),(1410,1139529467276443829),(1411,8117540287063797440645),(1412,14967038156),(1413,210022760923230),(1414,11437229051169969717255),(1415,6494033124651959435400),(1416,12987016787981436035104),(1417,6288240242294397210951375544066070),(1418,13134644792563942072388),(1419,1711436585461653564),(1420,114857251049340192068108348),(1421,34155733477832074415423532),(1422,990910679573217301),(1423,9445602263833278414911),(1424,108211847827261846859669536),(1425,972895730905170070),(1426,1711436584052072507),(1427,1711436585461653596),(1428,14429642884),(1429,20272775669564528047362583961771606022),(1430,4132476041012858945552),(1431,37480832969667857997201452),(1432,1333156202162733064),(1433,693271812246240726328182636550),(1434,3099395315889445421062),(1435,1878069770868924493),(1436,12617996332616565071891),(1437,10330559509787811454981),(1438,841829755485587614731245502468),(1439,1468220762757849127),(1440,11437445232199360462895),(1441,1603340847884836932),(1442,7674638256168252850309),(1443,77380587593330983257538729),(1444,9076766462650871070886),(1445,307042983687456031321362907180),(1446,210013029621815),(1447,2398355975300804935697),(1448,3431436709216217350150),(1449,15385048483766427336781),(1450,1153060609606778989),(1451,14094897806459651350560),(1452,1441220604597854240),(1453,1333088032240345093),(1454,14942047361034562379782),(1455,10920927381589449711621),(1456,1391629878721429524),(1457,14508622630536774728974344),(1458,14094897793815267631136),(1459,51509674068472335329081600336944316420),(1460,7221171720672784290419942993207364),(1461,1720442134375030846),(1462,210014103388219),(1463,1612345298024800335),(1464,8892262985418631422092),(1465,1085494518219399313),(1466,33853944789827131569438764),(1467,1819489987478298665),(1468,74357830281905344559374511),(1469,2361467001750143008812),(1470,1139540462862188716),(1471,217709812637772),(1472,14020088513050138124341),(1473,1013431426489106636),(1474,9076883578782177681577),(1475,8412688192243149996164),(1476,1837521980522930254),(1477,1085481319381696648),(1478,4612122919274463854624),(1479,9445872508951535780027),(1480,123709890928846),(1481,139102651007180),(1482,2941239),(1483,222657614962764),(1484,33853944789819433645621292),(1485,13208377720165357772847),(1486,4612194984565821653040),(1487,9335065929974743072916),(1488,9445872513900143747292),(1489,5192923331761425261500518847054021),(1490,188573626908734),(1491,1914091971422060592),(1492,29319919527919614859411478),(1493,1540298698834763798),(1494,609136020532996765652402487430),(1495,1035946675980648595),(1496,34156213124709237045723168),(1497,3689691126247949647876),(1498,8892375604550803300525),(1499,1071984270166999137),(1500,1062977070912282788),(1501,129757876101316),(1502,127008962543725),(1503,12282159236),(1504,9076770979996407218326),(1505,1040457421293019271),(1506,130857387728993),(1507,33249260510085932839911446),(1508,4501514520123564343376),(1509,9445872506202488479932),(1510,7969961830873688367239),(1511,1603340847884836900),(1512,12617964804669589348377),(1513,9224480049372071608498),(1514,1387141674270367764),(1515,1396151622304153622),(1516,4612194980714980483113),(1517,8302034753247350628512),(1518,990910679573217413),(1519,1400676115538296870),(1520,10330613566177009647636),(1521,12654903331561725681686),(1522,1896066026362781764),(1523,8302034753247350751377),(1524,8523368657784919343254),(1525,1067452079008948356),(1526,1153060608667254977),(1527,1153060608197435573),(1528,1544768760739938326),(1529,77379554490087314904318097),(1530,2924853),(1531,9076770979996205965462),(1532,122060220833942),(1533,990895282047778849),(1534,36875853429412795251048468),(1535,1400686560898859058),(1536,140753059504344),(1537,1139534415078768788),(1538,972894631594926233),(1539,237502900961340),(1540,19647332235249081641074710),(1541,1585388571379499040),(1542,140753663484120),(1543,140752992379096),(1544,1950087779065298964),(1545,9076798002144061571207),(1546,122060220833927),(1547,609139043437913678975786860679),(1548,132506722246871),(1549,8560329705975069728903),(1550,9335137996365948010660),(1551,9076770979996205637767),(1552,71637304344289428509073540),(1553,1153045214564942040),(1554,8707908163813707849909),(1555,5192923325414011229630964409458836),(1556,1139543212782297220),(1557,1950094376470724646),(1558,14093875475599671697463),(1559,12987016787982039588881),(1560,1139529467276443801),(1561,9445746396616225063065),(1562,990910679572709523),(1563,138554573168781),(1564,9445872495206566863053),(1565,1013431976714764496),(1566,1013431976446263501),(1567,1396151622304178198),(1568,11437373174605322559513),(1569,1135039063399170237),(1570,13577312605486631624745),(1571,15680241429891399680048),(1572,4058720597062372016160),(1573,120960709206169),(1574,1139543212245655733),(1575,1139529467276443844),(1576,77380144848956864486310063),(1577,9076622340864584368191),(1578,9076798003793396162710),(1579,7932955736241568268438),(1580,9335065929974743187652),(1581,111225750706035704868872240),(1582,96718677692073663508422681),(1583,103374594981762691779313686),(1584,51509674085803495879067913687473897476),(1585,131957436039345),(1586,12618036870511105581135),(1587,77380587593334832286630057),(1588,71939646596776409689276550),(1589,1837528577726980174),(1590,3320765255824324354092),(1591,1153056760108163285),(1592,71335183677961894706446504),(1593,1153060608130326709),(1594,4612181467719021535264),(1595,1842018980395655174),(1596,15385147560759206117436),(1597,15237433991081979469849),(1598,2793783),(1599,517280375533267470266346813816649917022214),(1600,762589200042650530362150666244),(1601,14020088513049064284205),(1602,846849518089057877544720277510),(1603,115465033783040500491018262),(1604,1603411766250586148),(1605,10330361346455935025169),(1606,8449563661043385147557),(1607,9335097462319832539309),(1608,131957435777167),(1609,4501500984032693231654),(1610,1400686561704026167),(1611,1720497661390233703),(1612,1720443784515035223),(1613,8892398122548000759940),(1614,131406002446470),(1615,103366625956788304536084501),(1616,1724911646188912676),(1617,1153060607592603709),(1618,72544293960510362747142292),(1619,1153060609606721724),(1620,8707903660213745164501),(1621,9445746396616225054880),(1622,11806208975238309740589),(1623,1391662868097286164),(1624,1139529467410686105),(1625,4612122914324513988628),(1626,77380144848956866029813934),(1627,77380144799408473028952209),(1628,255042852133805447216663412740),(1629,139104395829441),(1630,1126026915805282482),(1631,83572547723273),(1632,633901773527669423098173849748),(1633,3813567642067318199992365231652444036218953734),(1634,56494725369673081613575009960063975428),(1635,1396163716931960851),(1636,15385147574503235821645),(1637,131947905556497),(1638,9445818456959444689056),(1639,1657386790648406055),(1640,1139534415213011140),(1641,126041880375618785197236244),(1642,2398346975800010866710),(1643,1040455223477985427),(1644,7220817623877866079342033702862884),(1645,210014103625815),(1646,3763487110841554223108),(1647,3505273228957730586668),(1648,1715907196317302832),(1649,11363577188362718978073),(1650,1013429776953213073),(1651,123709689569425),(1652,1022438075987951764),(1653,1585320401457225760),(1654,1139543212446908631),(1655,119302783664152),(1656,210469454010749894714980565017),(1657,131956831281231),(1658,30829305680793252013326340),(1659,7383678546518012167724833513504809),(1660,29319808824936074953621524),(1661,1720435537305329726),(1662,28412966877248818111520788),(1663,115758373907303380237869141),(1664,122113313990051685577596960),(1665,1612349146650796070),(1666,549495783079452719),(1667,11363649242107862130708),(1668,15680196388944639074345),(1669,1153060608667254963),(1670,1067474069577007252),(1671,9445746397715736731808),(1672,117661570228361),(1673,9076870068535266394247),(1674,3763541157889266212870),(1675,11437445230550093045801),(1676,1720443784716410942),(1677,4612194981816908103728),(1678,1544748417559986184),(1679,37783101318059662709833774),(1680,3800484172986658979881),(1681,30527590802285351592599560),(1682,15237433991081509568537),(1683,12618009843414642122777),(1684,116561924366485),(1685,13577366650333441073200),(1686,103374594950219900188172295),(1687,12617996332616565317651),(1688,77380144857966264442429585),(1689,6896247072506069346548771553730581),(1690,3579060201954503745558),(1691,1013429226996031622),(1692,9335065929974877429893),(1693,1842007985816510510),(1694,37782732275078052023017520),(1695,31131795439656287464644612),(1696,4612122914324849532953),(1697,1711436585126027349),(1698,25691666153874806527926278),(1699,26296534923593984560726041),(1700,1139546509908025497),(1701,4058720593213074628633),(1702,37782732329121247551463465),(1703,4612194981814492127285),(1704,36876037964422370969444377),(1705,8539926918379562255679575762018345),(1706,13245325257006199382081),(1707,972894631594852505),(1708,34156176249234388490338350),(1709,11363649245956354228265),(1710,309521886228262374873621823536),(1711,37783101291024319976538160),(1712,126457663250575),(1713,569519521424225365397653946518),(1714,17531453733450004876681220),(1715,6247616041562509957151867961491476),(1716,1387177408666705956),(1717,1720442134777831503),(1718,13134536697925339521029),(1719,210014103412795),(1720,1657386790648668208),(1721,143617668984422448746939432964),(1722,11806425149670295044137),(1723,123323420671532149682978848),(1724,1842020078028251140),(1725,1711436585125765173),(1726,279807998710060282807547256836),(1727,1720443784716410974),(1728,11806479219254303899693),(1729,123323420617480157860151328),(1730,307039658661913323962951647301),(1731,841836706956646873289265365012),(1732,30829748429675369062522886),(1733,222105711403052),(1734,116561924366483),(1735,1612380483202375750),(1736,1612356293946564646),(1737,14094924823110016024614),(1738,14647106637931078631428),(1739,10330568516986596392967),(1740,98538375230493961503506473),(1741,2398360480549229871108),(1742,1012738319093439253095324467204),(1743,14094852772111974023247),(1744,123710025187532),(1745,9445746396616225063057),(1746,8301958174457740820620),(1747,14020088513049668362285),(1748,15101305038),(1749,10920688686960572833809),(1750,240188478356786131135161884676),(1751,103374078441400680801665031),(1752,115461750888668854173417566),(1753,1711436585125773371),(1754,252563344687385440337195581444),(1755,1720442135247331383),(1756,10920747237604623458312),(1757,841829452995864751357164568580),(1758,3689691126247949672454),(1759,14093776394757528338471),(1760,855786744276238478),(1762,11363649248705133256724),(1763,14093735846417292222497),(1764,122112428708468483420397576),(1765,1711436585125814331),(1766,2089311044680134223620899460161575),(1767,4095636601008636354566),(1768,74357498236005667501957255),(1769,1657386792527716423),(1770,11363487112520941248532),(1771,15054263590886797008958),(1772,8744747588972040159380),(1773,210013029638203),(1774,12986944728737727963168),(1775,1783494178157273166),(1776,1711436585126035507),(1777,96716463916146133651742743),(1778,139105066926284),(1779,1085497268072390852),(1780,76473302878739515617616004),(1781,1992356458997481521156),(1782,3763563682484472832006),(1783,13577312604387119996969),(1784,14905261980171605827628),(1785,235235811099388466403981189126),(1786,6715299436706505596949),(1787,12617964804666367746055),(1788,114859316620739711664037924),(1789,1819489987679658030),(1790,8264952076524132671509),(1791,11363649248705133297709),(1792,250091091902885959773685170182),(1793,13577312601638340788271),(1794,129660873245405478073344021),(1795,63476925073646439125459124735344705542),(1796,1842018978516606982),(1797,1720442135448633391),(1798,63473152097326167998838627066333200455),(1799,83568588398613),(1800,9335137992517053178016),(1801,1657386792527462447),(1802,77380144655278989490208928),(1803,609139043437913678974176051366),(1804,1589832798251384880),(1805,1544796801508032550),(1806,9335097462319832473769),(1807,123709890871500),(1808,1013429776953229457),(1809,3579060210200840953878),(1810,3579060210200840953881),(1811,93997672215712058747043860),(1812,9335178533710396661980),(1813,1139541013222080686),(1814,487341176016932061580903537168952846336004),(1815,5192923331761425220963724154306713),(1816,3023169),(1817,945860547512266535688284880958),(1818,3763487110842963607556),(1819,1873531533537984534),(1820,1720480618959978551),(1821,6937351691901245574964989965533191),(1822,19647332181193240051105800),(1823,623994323909329235074583462020),(1824,1153060607929073880),(1825,250089580634885929502739955717),(1826,1044962120431878255),(1827,4058747620859629395990),(1828,940872213290266487855325290545)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22cc36489870911 0x442244c6fd0e0a 0xf1c71a46b18d86 0x103422988a5057a) (w 0xa7429686509b87 0x14b64ba88bd0e2a 0x16a271ac489053d 0x109465e4e4b842a)) (q (w 0xf9412185d89c9b 0x39462da895e9c9f 0x394e25684a512bd 0x142a5dec35d1779) (w 0x1c2a72ac16107da 0x103429382bb0a5a 0xcb414086350602 0x14b61fc836e8a4f))) (q (q (w 0x395e4e188ed1859 0xb1a642cc850a09 0x24742824e59867e 0xfe4291491d885e) (w 0x149e06f85269cb7 0x1c3440788531086 0x397643782cd05b6 0x203a72fc2db1039)) (q (w 0xb5c72e4e6185b6 0x32e61bd8cb89cbb 0x3912731c90912d9 0x65466c4e4586ea) (w 0x1be431e8b9b1336 0x128445487150f3e 0x391c3b28769094e 0x138420688a5120a)))) (q (q (q (w 0x391e2d785250502 0x1e7437d863b1c59 0x2ac45a9871513fa 0x25b43f687e50fce) (w 0x149414084e1081a 0x10c2716ce4701c2 0x246c1508dbb0036 0x97c1a74e4792ea)) (q (w 0x1b343694e6582ca 0xbe40cc84a1024e 0x4070809305fe 0x391c14f82a1085e) (w 0x103414089751236 0x1fa43dd8cce8333 0xcb45208e0719ea 0x10ba369c6930db2))) (q (q (w 0x333e48d84311b0a 0x1cca6c2c35f1c01 0xa84218842f0036 0xaec38589751236) (w 0x390a399c281081a 0x129c6eb4e0186c2 0x28dc3f6842d08ae 0x1c2c3888aa31236)) (q (w 0x2fc44524e43881a 0x5944938e6497e3 0x14940dd863e924f 0x1df415c8dff190a) (w 0x246c5518ab11166 0x18fe14087610eae 0x381a493c3ed124d 0x23ac22b86770a92))))) (q (q (q (q (w 0x1a4c52086d91166 0x1d843ab81971546 0xcb4206843112fa 0x25f671180e101c6) (w 0x360a31fc63f085d 0xbfc1a386f319f2 0xa5c5954c85881a 0xa146c285ff0bf6)) (q (w 0x1d946fb8110852f 0x36b2595c0dd0d86 0x1034218842f06c2 0x37de12685da9b0b) (w 0x1df437d8dad0a0d 0x36143b0891b1562 0x266a6d6c1630162 0x117c17c85311bee))) (q (q (w 0x1bec14f89ad0862 0x2ac448d87bb1b8a 0x14243c3877d0f02 0x2c42068dad07ce) (w 0x36b606e80d902c6 0x36f606e80d91b79 0x13941968ccf1c6d 0x333e140840d09ce)) (q (w 0x37de0de837b092d 0x16d45718a050da5 0x7642508b891522 0x1b4e177832d0e1a) (w 0x1cca571c3271be1 0x19c2399c4e5065a 0xa5c2da83e7121e 0x103467c8dad0bf6)))) (q (q (q (w 0x58c27088d501ba 0x1fec0ff490f8162 0xcf41638615051e 0x2abc1514dad8c46) (w 0x2abe4ba891b12ce 0x22c26f8c3510e46 0x2fc41a3876d1562 0xa040588cfd114a)) (q (w 0x19f4433434781be 0x1cca67ece5d17e3 0x33f2399c0df199e 0x5945404ccf89c2) (w 0x275e4eb8e5c9503 0x2a02732c2cd1085 0x399e1f6825f1c32 0x25b47168e470fc9))) (q (q (w 0x38b61968281081a 0x391c5e287e51349 0x6fc4b649a5902e 0xf9c36e8d151b26) (w 0x115c2848ceb1522 0x22cc4c788eb0efa 0x32120dfc7571236 0x1e1c17c8993065e)) (q (w 0x1b2c5578e4711d6 0x5408a86c30d82 0x243c0df84311b76 0x103467c834703b2) (w 0x235406c80dd13ae 0x333c73080b102c6 0x39720dfc70d19fa 0x1d520dfc1bf0d56)))))) (q (q (q (q (q (w 0x30fa22bcb850626 0x2c473046dd9546 0x136472049d78e1a 0x39943998346970b) (w 0x275c324870d1cc2 0xb6c40d47339cba 0xe3c24f8cfe999f 0xdd466e8dd708ae)) (q (w 0x381a67ec2ef09c2 0x1db451b8aa30fd6 0xd7c36d8cfd13de 0x2694700897d08be) (w 0x1034435861b05b6 0x13841a3828103b2 0x388c07080e3065a 0x18fc1c84cfd8af2))) (q (q (w 0x2a0c1af873b1712 0x38044be869305de 0x38c19684e1081a 0x293a31fce2301c2) (w 0x1d943f28a411b7e 0x19e431f81990e16 0x13844eb81d9081a 0x1ccc71180e3065a)) (q (w 0x333a0ccce650e1a 0x39941a3819919fa 0x3974386873309c2 0x375a0ccc9d7037e) (w 0xe3c4f881bf99fe 0x18fc36982ef06be 0xb6c4d28e0112fa 0x38c0708e2d10d6)))) (q (q (q (w 0x1ccc2708e23068e 0x6647328281065a 0x1c340ec840d13ae 0x174c56585088333) (w 0x199c5588a84868f 0x2414228849f0eda 0x2eda31fc0b1081a 0xb5c42946799616)) (q (w 0x1cce4c782048da7 0xa8457d86fd06c2 0xa040c785250b12 0x232e0c688ca92fb) (w 0x10ba4d2c0e31bed 0x15f452549319262 0x275e24f842b0cd6 0x147a527c2d9101d))) (q (q (w 0x1412542c3d7079e 0x882565cbb3073a 0x8862e283dd07c2 0x8f411f89e51215) (w 0x214a585c5c70476 0x18ec65c4bb3949e 0x2f1c3b28b530e2a 0x2f1e292840d114a)) (q (w 0x1cca31ec63d1b99 0x14d43cb878d0dd2 0x1cce1408525031e 0x2c2a667c2d11069) (w 0x32744d54b0b8442 0x33f64cf8bc2993b 0x20aa556c1611559 0x255c21881dd0a5e))))) (q (q (q (q (w 0x1b2c558891b0222 0x1db43b28a370c06 0x18fc4528a690c66 0x2c420680df0502) (w 0x322a31fc8430a5f 0x17fc4c14cff82c2 0xd41af84309b7f 0x255c3828975130e)) (q (w 0x25d40c78956806b 0x37c3b7870b1c4e 0x63c01a4dcd8162 0xd606f80b1081a) (w 0x37de42184e510d2 0x255c36581dd0221 0x22942448a690eda 0x2c420680df0502))) (q (q (w 0x347668e88a49c0f 0x18fc2958e071085 0x105c360463f8cfe 0x6240ee86f30222) (w 0xcc419982bd12ae 0xa046e68e270912 0x105e058840d01be 0x18fc6fb852b1086)) (q (w 0x122616588230a8a 0xd220bc4171c0d 0x21aa01ac0b112fa 0x210a31fc84312fa) (w 0x1224058863f082e 0x1b4c66782cb1046 0x139401a44899766 0x1d2201ac4170a5e)))) (q (q (q (w 0x1d843ae8ab10f26 0x22a42be87488a5f 0x1db43b2866b1562 0x10344828451093e) (w 0x3736297842e8c7f 0x49a244c48910a5 0x2ac415146cd8d9a 0x229417b876d1bef)) (q (w 0x284231fc18f0c7e 0x1f0c2c18a550506 0x14943ab852f131e 0xa8c65187489c0f) (w 0x1441f384b49c5b 0x2ea42848b1115ea 0x1b2c057840d0226 0x2294459877b0eda))) (q (q (w 0x1b3439744b589c2 0x1cbe46582a08d9b 0x1bea72ecacf0221 0x2792657c0b3195e) (w 0x6cc5344e69847e 0x374c68a4e6b81c6 0xd846df8cae9ba7 0xe3c0df4e6d8166)) (q (w 0x2cc63b8cdd0716 0x14fc6f48542837f 0xe3e02485608717 0x6a43cf8d6d0409) (w 0x1494385870f1152 0x364a6b6c281031e 0x18cc5034de98fda 0x263c4758d929cdf))))))) (q (q (q (q (q (q (w 0x10bc57b87489b27 0x1d264ba891b1152 0x158257bce170ac1 0xb0446681ff1cd2) (w 0x1e746814e69851e 0x6b43f287e71c8e 0x184431982c70ce2 0x23ec70a4d038c0a)) (q (w 0x2b3e56782a29c2b 0x17d25c7cb8f0171 0x375c4f74e718b32 0x39d626186669ce7) (w 0x190c5db85c103fd 0x7fa73bc59b0c1a 0x2de43358e798b36 0x39ee333860d0c86))) (q (q (w 0x120c16e84fb04a2 0xd0c2258427020a 0x376c4cd4e7d8912 0x290414e8dff035e) (w 0x28dc5518ab10fd6 0x24c40df89ef0eda 0xcb40c78caf08be 0x103414084e11cd6)) (q (w 0x199a0dfce2301c2 0x6fc24f866b1cee 0x203c48182cf1086 0x20d430d8c011cfa) (w 0x3612657c5450912 0x261c49189ef1bba 0x235437e87051166 0x10340c780b10546)))) (q (q (q (w 0x17041894d8589c2 0x36160b18d849bb7 0x8462cd82110bdd 0x10246d680fb070d) (w 0xc4c0b681cf1c22 0x13ec12883211bb6 0x112c21382cf0906 0x373c33b4ddb9802)) (q (w 0x128445988eb13de 0x6fc37e8e6b094e 0xcb4480829d09c2 0x376c42182dd0502) (w 0x30040c78caf05ee 0xd0c206883510d2 0x6fe2b685450912 0x1bf445988eb1ce5))) (q (q (w 0x103470082a105de 0xcb43de80e10502 0x19ec0df4caf89c2 0x373e11885ee837f) (w 0xb72515ca2b03fd 0x58c54649019202 0x1ea42c74ddb8162 0xa1455887931b3a)) (q (w 0x10bc49887610eba 0x14944c1835f06c2 0x163e058840d031e 0x2ac43e18dd50e99) (w 0x7fc3cb878d0446 0x166c31986430a6a 0x199c59583610afa 0x9443a489830cd6))))) (q (q (q (q (w 0x3806167880e8e9b 0x1224270840d1bb6 0x2e2463b82969c23 0x22cc3e18daf1132) (w 0x14d43cb878d0dd2 0x19ac333857d0c66 0x1034708849f0942 0x21ac292818f0912)) (q (w 0x203c058874c852f 0x63c2928297059e 0x6fc206886910d6 0x345a14bc4890cf6) (w 0x210c3a6c32d1ada 0x35b6434886b0f87 0x345a480c9010c61 0xa5c6b649199232))) (q (q (w 0x375a14bc1bf0912 0x117c37488eb1b92 0x2a406e8d790212 0xd841af87870ef6) (w 0x141c5468ba90d1e 0x199c2be849f1302 0x58c270840d0cca 0xb9414549818912)) (q (w 0x1c5447580051bae 0x2bc06e8d7916a6 0x1a3c3be877b0152 0x10342838a8d1752) (w 0x20d2002c4e10a4a 0x1e4c5e7428b852e 0xa8c3d987030afa 0x36bc0724297831e)))) (q (q (q (w 0xd8414288b30352 0x260c5fe86fd0e06 0x138420682a30c7e 0xb962448d85031e) (w 0x38026e4c23b1b9d 0x21a417b84891b0a 0xb1c19283489b0b 0x12cc31f80d50216)) (q (w 0x2ddc0f581e5035a 0x163c6ce845f0eea 0x1e4c59582850506 0xd845fe88b30352) (w 0x18cc37e870312ea 0xa5c15189830c22 0x1924206818f0a4a 0x203c058848905ee))) (q (q (w 0x3614167886910d6 0x19ec0df85cb0c3e 0x6fc2448d6d0516 0xa2e4a28992837f) (w 0x330a0dfc1bf1069 0x33e406e84a70eca 0x23546ed87491306 0x122420680b102c6)) (q (w 0x2f3a1a4c525031e 0x1c0c2508793165e 0x91c14282a11262 0xd7c1b082ff05f2) (w 0x91e292818f1306 0x1e4c24f898b179d 0xa8c2fd87031262 0x1aec44c824705ca)))))) (q (q (q (q (q (w 0x18fc37087650f36 0x63c324840d0e92 0x138424483490a4a 0xe43d086ba848f) (w 0x83c2fa42e59bd6 0x14a45688bba8693 0x31c451644b38ae6 0x19ec2c986050c0e)) (q (w 0x9dc550458f8ae6 0x17d43f785c307ba 0x5740b289970bda 0x376c28380d507ca) (w 0x122427088a50a0a 0xb3c2b9867b0b26 0x246c3be87571166 0x158c24f840d085e))) (q (q (w 0x383c0df856304a2 0xc9c36a4277859e 0x2a8c68b8b41198e 0x24c43b08189031a) (w 0x6d4140840d085e 0x390c4918aca8c0f 0xcb452084e10e22 0x181c05980ab18ee)) (q (w 0x210c14081b5134a 0x103413b890110d6 0x127c29584890686 0x109c2c985630966) (w 0x6fc2b9867b0b1e 0x9de00381a6837f 0x15020dfc1bf1069 0x15021a4c8390692)))) (q (q (q (w 0x39122c7c839041e 0x6fc4114607835a 0x1aee1678482837f 0x26ca3bac61f0c62) (w 0x1e8633a86710652 0x25a2480c8eb1281 0x37543a949698ae6 0x2ee2565cab11317)) (q (w 0x10346e64ad18ace 0x13846e38a8c965f 0x1034217875711d6 0xa8c49888671773) (w 0x10bc3b08ab1031e 0x31c64348489081a 0x2b4c0f5803300ad 0x1a3c3b681650dd2))) (q (q (w 0x96c270818f089e 0x40c3b184509987 0x330c66e803b0072 0x219c081c4e104b6) (w 0xe641df886910da 0x103405880b30156 0x31c663885450912 0x2ac41518bb91261)) (q (w 0x2ee6206842f0ec2 0x23cc6c98cdb0c79 0x223c44685af07d6 0x13842828bb9031e) (w 0x1df43ab88eb13e2 0x1d845588dd51236 0x18f6244840d085e 0x16bc2fd82851c0d))))) (q (q (q (q (w 0x22240c78e6d1262 0x10bc31e888b110e 0x1d8c0f5463d881a 0xdec1728057114a) (w 0x96c2d78cc31cce 0x21ac292874d10da 0x2ac059840d09c2 0x2122172c18f0162)) (q (w 0x22246fe874d059e 0x1224172c2e50e9b 0x135c638863d10d2 0x130e0df849f0986) (w 0x63c5978ca30545 0x10bc3b08ab110d2 0x374c4f7463d881a 0x1b843b287b71b5e))) (q (q (w 0x129c250886d0e92 0x15f40c78545081a 0x35c23b1c66b10ce 0x96c4dc8d150a06) (w 0x27bc452886d0072 0x151420684e10942 0x261c218835f10ce 0x1c0c38288b30f76)) (q (w 0x1d8c17b82a30dfa 0x1d8e244840d031e 0x1b2c48d8b3b1b75 0x19e2498c7ed0fca) (w 0x21a233cc60d0c66 0x130c0df863d0ec6 0x1d8e17b8df68c7b 0x91e449897d048d)))) (q (q (q (w 0x36bc4f788f31ba5 0x1b843b287b70fca 0x129c25082470e92 0x91e0c7840d09c2) (w 0x1d24638c7b70ba9 0x222c444825b0b5e 0x15f43198b2f048e 0x1224206866b0cce)) (q (w 0x17646798d58848f 0x140c194832f1bde 0x21b412d89b90696 0x1c8c38187bb0942) (w 0x1c144c3842f12ea 0x2cbe206818f0546 0x96c4e38c5b1c19 0xd7c597888b1112))) (q (q (w 0x1eec4c3842f0862 0x1c0c382898f11d6 0x91c17b82a30dfa 0x1224324840d031e) (w 0x15f43198322848f 0x1d4a191c66b0cce 0x1d840c480391562 0x10bc5dc89f1120a)) (q (w 0x2872597c4e1081a 0x22cc0f5801b18ca 0x1ed402786e912ce 0x175404287c10f6e) (w 0x1e242be83bb075e 0x399c3ff825b0cc6 0x223c27084890b5e 0x1fb41bd8aca98cb)))))))) (q (q (q (q (q (q (q (w 0x3194319867111ba 0x1dc59784a70942 0xc8c17b83130446 0x16bc73387ff02d2) (w 0x221c446825b09c2 0x103431e8247111e 0x91e2618489037e 0x31dc37488b31b5d)) (q (w 0x275c5c487970f1a 0x138419185b50206 0x2c405580b3081a 0x18f6244825b031e) (w 0xf9c2da8a330bb1 0x40e270825b0206 0x36bc452832d1a89 0x1c8c37087650696))) (q (q (w 0xbdc081842b0e96 0x96c43384e10c7a 0x1514434886d031e 0x2cc0588489081a) (w 0x16bc19145d98156 0x122412d863d0647 0x2a0402b463d89c2 0x1d943be8daf03d6)) (q (w 0x18f417b874b0dc2 0x2ac059840d09c2 0x122412d818f0162 0xb94215886d0e9a) (w 0x91c2ec88690912 0xa7202bc1bf0986 0x91e17b857d0f92 0x16d436d874307dd)))) (q (q (q (w 0x70c217839f00aa 0x37bc56981eb0baa 0x1edc595852f1c26 0x19ac3a4857d0dc2) (w 0x63c244825b081a 0x42c62d863e85cb 0x1eec4c381eb085e 0xa8c38187050352)) (q (w 0xd417282f71372 0x122412d8649081a 0x1f841504035831e 0x18cc26c82811282) (w 0xb3c717851d1086 0xd4481880f02f6 0x15144368869031e 0xd626784fb0912))) (q (q (w 0x19ac3a4857d18e1 0x271c66d8cb885cb 0x2ff44c788eb050a 0xa5c15186330dfa) (w 0xd841af82e505ee 0x103429285af1306 0x21ac244825b031e 0xd443484cf10da)) (q (w 0x250201ac057037e 0xbdc26c82811942 0x330428e88430c66 0x63c0bd82cf1c5e) (w 0x2c40528869101e 0x22ac5e74297899e 0x12240df829685cb 0x13ec01a80b11206))))) (q (q (q (q (w 0x13cc28c403580ae 0xd601a882280af 0x234042823304f9 0xcf430a8e68811b) (w 0x21b44878868852f 0x39ac657439f8912 0x129c270840d0502 0x210a261c18f1772)) (q (w 0x18f640785d9859e 0x21a4244839f0986 0x1540af8b62873f 0x19f41cf88668987) (w 0x289a1cfc035037e 0xcac0d78ad30e12 0x1c8c6f188a48c7f 0x277c37e89751166))) (q (q (w 0x39ac22f8dfb053a 0xa040c7825b081a 0x2e9c3b446db8c7e 0x2e2454884510b6a) (w 0x2c42068c771a8a 0x36ba384c4a109c2 0x36ba3a1c6e10eca 0x1fb43f386e913fa)) (q (w 0x1d362db8e508e93 0xbe42fb87490ce2 0x22a43a5853705fe 0x129c25087090e86) (w 0x1b6c12d840d0856 0x2cc05584e1031e 0x2f1c141899a8a6f 0x117c6a281b10b06)))) (q (q (q (w 0x16bc1bd879905ca 0x1b6c29b81031986 0x2ac059840d09c2 0x40e12d818f0162) (w 0x14de3a587230695 0x1224436810317e1 0xd40df839f10d2 0x190c71540359046)) (q (w 0x37406c8df08207 0x28aa1cfc40d0d4a 0x1a9633485a1067a 0x1df41a7832b1909) (w 0xd9236dc2f90e46 0x407080930d9a 0x1b6c48d8e470862 0x129c67c828105f2))) (q (q (w 0xa044df840d151a 0x167c26b86628d9b 0x19e43d088928db7 0xbdc17f86670c66) (w 0x2b846ee89ee8e13 0x91412787650efa 0x24c4384839f155e 0x376c253849f19f2)) (q (w 0x235406c80dd081a 0x1c26270848902c6 0x19d467986f91b15 0x58c49886790ce2) (w 0xbdc17f86670c66 0x37406c825b073e 0x1c2467c849f094e 0x10340b18ddb11aa)))))) (q (q (q (q (q (w 0x39233ac48909c2 0x63401c8aa31196 0x2ee44f889050ec2 0xbe4333849f085e) (w 0x1224270840d05ee 0xbdc191886a81cb 0x19d41cf849f0ad2 0x14ac20681631bb6)) (q (w 0x1224436825b09c2 0x250431980e48647 0x391c39187e50696 0xcb471180e301c2) (w 0x1224270840d0502 0x96c191880f0bb2 0x14ac244882310da 0xd3c59d8d9a81cb))) (q (q (w 0xc8e365872b04b6 0x19d606e80511a39 0x1c2614280d91c69 0xd2c6ea832f0ea5) (w 0x246c3958ab11656 0x34723a1cd870ec2 0x5641fa80d5197e 0xcf4279807d0a3e)) (q (w 0x167c2d0839903fe 0x284c33586410c86 0x41417b825102da 0x14a4435474990ce) (w 0xe940078e0d0716 0x10bc2188dbb06ba 0xcbc4c58705130e 0x1d943f2834b089e)))) (q (q (q (w 0x19242068aaf0e46 0x1f86244825b0a56 0x16bc2ea8d0316a9 0x2294435832501aa) (w 0x1d943db85690696 0x1c2455787e10e46 0x103433a874904a2 0x14ac20b884304b6)) (q (w 0x1eec6f744178912 0x19ac3ae83e50afa 0x9446c3816d0a3e 0x1d0c433864905ee) (w 0x105c26c84e709ca 0x1924206886d04b6 0x1daa20bc0e50912 0x284a0dbc1b706f6))) (q (q (w 0xd2c4a082f70c66 0x38472387230fca 0xa0420687bd1cd6 0x210c5c28489065a) (w 0x219c407825b059e 0x122420b890310da 0x6fc01a80e50a56 0x362c5d240e59046)) (q (w 0x10346a2845f08a2 0x138405880ab0166 0xdfa0dbc5af036e 0x345c4f786770b6a) (w 0x1d0445a88b311d6 0x39ac1a58c770e42 0x21aa20bc281065a 0xac43ba8569036e))))) (q (q (q (q (w 0x13ec206844b084e 0x281452041b789c2 0x37ec2db81af0cee 0x210c1968e6b08be) (w 0x103414c82ff036e 0x6de27080ab0166 0x210a14cc0b11c01 0x96c0db8299082e)) (q (w 0x1224270840d10da 0x28144b641b79046 0x13644ce44179a2e 0x210c28e83e5065a) (w 0xb3c0bd85230b5e 0x203c128886b04b6 0x303c411886d10ce 0x39405881b71206))) (q (q (w 0x39601a81bf0912 0x36ec6de818d16c5 0xbfc19187610862 0x23541cf84a701b2) (w 0x10340b18ddb0cea 0x2f120dbc25b09c2 0x1bcc6c143239616 0x21b40db8e00873f)) (q (w 0x21aa0dbc4890a56 0x105c06a815d0646 0xcb47118e6b0d9a 0x96c0db88430502) (w 0x112c270882310da 0x14ac2448343081a 0x6de33e88670cfa 0x35443581670645)))) (q (q (q (w 0x210c1968e23082e 0xd0c2258299101e 0x1384058867d0912 0x219c0db886d1046) (w 0x6fc01a80e50cfa 0x3960288112806b 0xd4422f8db91b15 0x1b9c06e8109069e)) (q (w 0x2a405784b50e52 0x96c32481631c0a 0x20d20dbc4e10912 0x1c64e4035806a) (w 0xa661d78788837f 0x19aa191c4811865 0x40e18986670206 0x396214cc2990cc5))) (q (q (w 0xdbc1c544b5839e 0xe2a33ac0070717 0x9346fd46cd8012 0x1c2626781028dcf) (w 0x29423a1c1890539 0x188c25a428b8516 0x28424c8424896b 0x25d44c9829e8143)) (q (w 0xd2c390872311d6 0xcb4494829e8933 0x8fc2b247498502 0x34e203dc07d00f6) (w 0xe945a8407d88de 0x1dae3118b788acb 0x9d23bac2071695 0x8e403d42758c42))))))) (q (q (q (q (q (q (w 0x1f861988ab680f7 0x115a102c18f0409 0x1f8c66244578ade 0x22ae5f78c728adf) (w 0xd2352c3130d49 0x309451648d58592 0xebc67249038b26 0x1ef43fb84d90a3e)) (q (w 0x24b40b6866b169e 0x19f41968251063e 0x122406f8e2310ce 0xb5440747bd9086) (w 0xd446a87bd120b 0x190c73c47bd9046 0x235618986670cd6 0x1ef63de81990911))) (q (q (w 0x243e4c781a90409 0xb1a2a7ccb90a9d 0x3372308c6050c22 0x2a82498c5b50b5e) (w 0xd324b6c33d1492 0x18cc4c0428b8516 0x21345c48525000a 0x2d46bc881f1096)) (q (w 0x162448163015e 0x1e5424f842b16d1 0x212c2708e051752 0x12240b180a5081a) (w 0x213a002c0051c46 0x125a05ac81f036e 0x6de06f89170bfe 0x38f205ace250169)))) (q (q (q (w 0x12215c05502be 0x24b41cc83bf181a 0x109c33d830912d2 0x2d42448295063e) (w 0x120c164880f0912 0xd4433844b084e 0xb5401a40058f7a 0x17c0914005800a)) (q (w 0xc7c3e58a5680bf 0x1ef4052867d099e 0x147a05ac035000a 0xfd428f430982da) (w 0x51c039851e87eb 0x167c1cc816d09e6 0x295c33581a1034a 0x19f4267831f125a))) (q (q (w 0xd400287bd014a 0xcb420b4005816a 0x1ce2db8946806b 0x44a05acd9111a1) (w 0x22d445983351a5a 0x2d0220bc7210e4a 0x1e5619685bb0f62 0x123d8c67b1819)) (q (w 0x1bca002c4890332 0x3812244c257049a 0x13b428e47bd89c2 0x2a4c56847cb8976) (w 0xc9433b48d18a52 0x102430a85ad058e 0x11441ba80d50ac2 0x188c45988eb13de))))) (q (q (q (q (w 0xc7c53e491789c2 0x26063068666925b 0x30424c5c0b11031 0x14224cec787031e) (w 0x2d5c67f8ceb165a 0x1c1447586c91246 0x1bf24dfc2a10dfa 0xbdc0e782a3122e)) (q (w 0x188c26a8e7b11aa 0x277e002886313af 0x18042fc8413137d 0x208c434818f13be) (w 0x13840b185cb106a 0x19c45ab89f6937f 0x1e1c3f68ceb114e 0x19ec4df49df8bf2))) (q (q (w 0x218c6378866937f 0x135412088d493e3 0x188c00289f08483 0x38b24dfc9bf0cf6) (w 0x27de0c789751152 0x20424dfc56d137d 0x275e0c7800513ae 0x104c1508ab113bd)) (q (w 0x172c2a289d70c02 0x1fba4ebc4e1031e 0x20544eb81650482 0x20442b6867b18de) (w 0x26fc4048807102e 0xd0c16e80050c46 0x235e46b810e9013 0xa824d3c9a71375)))) (q (q (q (w 0x26fe14280d916c2 0x17ec0f1cb5703c5 0x23ac3c38dd50542 0x1b0c36086cb12ea) (w 0x362c4d349d7831e 0x63c17c82ff16ee 0x25d45bb893e9427 0x284c14582a30652)) (q (w 0x4546cb805308be 0x63c4df84e113ae 0x1445ae493f82c6 0x96c4dc8b631426) (w 0x58c0c789bf127e 0x26146ea493f89c2 0x117c1978d8b1bf6 0x13840b189bf134e))) (q (q (w 0x266a4c2c05300a2 0x235a039cd8b00e6 0x126246bc41501b2 0x117c6c5807305f2) (w 0x14402989850312 0x58c27088d704b6 0xbe417f80728933 0x25d466940738dce)) (q (w 0x1c844988964930b 0x13840b189bb128e 0x208c49f886892cb 0x24c249fc8350a8a) (w 0x11542288935082a 0x269e33e8c6e9263 0x275e433867d13e1 0x11ec33e8a7100e5)))))) (q (q (q (q (q (w 0x944433845f02fe 0x2d8c0288053197e 0x21b412d89b9137e 0x37943c44a13831e) (w 0x131c2918cab1872 0x219c23d867d1457 0x144318a1302ba 0x28b652383989427)) (q (w 0x24fe49f8a1310d1 0x32ac61c87cb0731 0x24fc41147cb8a46 0x70a404c809106a) (w 0x8ac0fb86d90066 0x203a019c2f905fe 0x336c1cf41c39012 0x25d447587871baa))) (q (q (w 0xcbc36186c10d96 0x12644a381150652 0x32a4241422b89c2 0xe7e3d885930ac6) (w 0x8ae12d81630455 0x2f142d6839f10da 0x12ca24cc44b09f6 0x164c2b1839f18de)) (q (w 0xe7e2b4861b0cf6 0x186c002849913ad 0x20d441181c30ad2 0x386428441c3901e) (w 0x30420e896e8933 0x1fd433d82408967 0x9060b0885f1082 0x214c404c2cb1085)))) (q (q (q (w 0x2a220e1c1c3127f 0x13545f64a1393ee 0x292601384489467 0x266252bc36d0586) (w 0x218a134c35b04d2 0x1b9c1a74999800a 0x29c66c586e7869a 0x1a603480cf028d)) (q (w 0x29f6279807902b1 0x1e40ac83d10115 0x70e16681c29503 0x275a1acc359089d) (w 0x70c4214a898ae2 0x186c2b889a68387 0x2abe12b8d8a9527 0x2ade294819f0585))) (q (q (w 0x16b420488cd0e25 0x17e44538671064a 0x22cc31184e1122e 0x2abc1a8471391d6) (w 0xeac1b848a7869a 0x229c0f98dfa922f 0x29c622f88a794e2 0x349c53f86071269)) (q (w 0x4ac0a185a68c0f 0x9bc13281ff16fa 0x9be06087468287 0x242a2d3ca9310a9) (w 0x50c29487479c2e 0x15c430d81f104ca 0x340e581f104f2 0xbdc0c3806904de))))) (q (q (q (q (w 0x13542b8829f0542 0xa8c10183508287 0x186c54441cb85fe 0x70c06f8be1000a) (w 0x1b0445a8c3e84f3 0x9e60e180df04f2 0x37c45988eb0c0d 0x50c3fa460789c2)) (q (w 0x43c027815d02c2 0x181c36086fd0222 0x21542d3857110b2 0xa0400280df04f2) (w 0x2a8c48841438386 0x50e16b814284f3 0x20ec5f086070d81 0x15c416b89a71066))) (q (q (w 0x37c0a188370c36 0xb720a1c0050386 0x169e0a181c30562 0xcc422884150e5d) (w 0xa0415e81b309c2 0x131c0bb87ca8e5f 0x19fc41287cb88f6 0x1f2e33f87ca9067)) (q (w 0x15741ec8c631acd 0x14a42b4839f1216 0x1f2c0bb8d0710ea 0x186c002844b1066) (w 0x1b0c4ba85a70cfe 0xaf40d6876f064a 0x37c0a186c1116a 0x24c21cfc1c30502)))) (q (q (q (w 0x27dc26c87650fca 0x131c434886d17b6 0x14c2b4856d08f6 0x208c4f888631b2e) (w 0xe7c088810f02ba 0x50c00281c301be 0x13ec2d3867f0c36 0x1d410f8082873f)) (q (w 0x1a41a9800d11f6 0x1354519826f04d2 0x13c33f89610636 0x444087815d10c6) (w 0x31ea034c0df000a 0x25d445a88b30e5e 0x138403486c30d82 0x50c411886701be))) (q (q (w 0x20d41cf85a70386 0xbfc12b874880d3 0x1a6034880e8287 0x38ca038c4d500e1) (w 0x70e302860d0c66 0x1e2a10fc3cf0731 0x63c3b9426f89aa 0x169e1b38398873f)) (q (w 0x1cbe30786db0731 0x29c23b9c1cf11a9 0x29c056810d00a2 0x3740838a708f17) (w 0x36b23e5c0a7015a 0x1441e448338642 0xf260898455126a 0x321a072c0dd01c9))))))))) (q (q (q (q (q (q (q (q (w 0x62436a483781be 0x1c1a046d5831e 0x1b1467483cf06e2 0x99c3fd85990b26) (w 0x11ec60787ae9077 0xa6c0f549118cfa 0x1b240d487290537 0x219a363c1130d8e)) (q (w 0x24c603480a51222 0x1ec44f8c47b10cd 0x96c3634a719262 0x1b2c39489df0f16) (w 0x2b40b183c90d92 0x114420988eb014e 0x208c42988b309c2 0x283c0c543c98a8a))) (q (q (w 0x117c6c5872513bf 0x15a44b288690f96 0x42406e80a7015a 0x277c4344a8984b6) (w 0x13543528d8b0e4a 0x73c4b287cb08be 0x96c54487130cf2 0x138447580a7015a)) (q (w 0x214c436810901ba 0x208a1e4c3c91046 0x58c089886d0f16 0xf2442986c10e42) (w 0xa5c317896e8d4b 0x1b40fc84b50c2e 0x1b630d880302d2 0x332c03687cb10a5)))) (q (q (q (w 0x41c2838509093e 0x1c843bd86a501aa 0x13ec052844b0792 0x3994034884309c2) (w 0x73c038406d94e2 0x138447587130cf2 0x170413685f280e3 0xf94411896111aa)) (q (w 0x141c2848113093e 0x58c120429789c2 0x39ec3b988328483 0x141c14b849f01aa) (w 0x1c4360877b0482 0x172c33d856d05ba 0x186c53884e100da 0x1b64cc88091cca))) (q (q (w 0x30fc5f18a051351 0x1b4c038c4e1065a 0x36d4693424181be 0x138406f88b314fe) (w 0x5f46ec8268852f 0xa5c3608aad0fee 0x111c4bc8399077e 0x28cc333860f0c82)) (q (w 0x19fc41184d50636 0x24c4038824110a6 0x29c05680a50a8a 0x90603680df00d2) (w 0x319c22b81c71075 0x23542e0856d0c36 0x37920e3c67b09aa 0x199c3aa85f3079e))))) (q (q (q (q (w 0xb7465d831b04d6 0x135446a85c1038e 0x9042b6867b0c36 0x1b41588069014a) (w 0x1ec448840699332 0x1a441a406d88f6 0xd341948b7680d3 0xa0436a41c786a2)) (q (w 0x1cac374829a8483 0x940108084852f 0x1a4407429b86e2 0x4d435c80b68793) (w 0x2dc00b829c816f 0x115e20a8d2e826b 0x289a33cc08f016d 0x1fc2352c333035e))) (q (q (w 0x184235cc25b04be 0x1d404246d5867e 0x1c4e1e98398810b 0x38c58647558756) (w 0x1f2e1fc83988f17 0x131c2918cab0e3e 0x20ce0bd868108fa 0x27dc3a580a50f9d)) (q (w 0x1d2c2a982a28f9f 0x4d609a8bd48aa7 0x19ac321859b1c29 0x164c568474b8cce) (w 0x24461b88c589077 0x148c7178c390c1e 0x19f4065811f0ad2 0x186c03689a7098e)))) (q (q (q (w 0xa8a065c47f0f62 0xe6208fc1eb13ba 0x24a46ad49319956 0x12fc20d84409253) (w 0x25be3648cfe92cb 0x164c468c56711a1 0x13540b5874a9353 0x5444f181588e97)) (q (w 0x1d2a4eec0771502 0x37c556474b8636 0x2f74580844093bf 0x2d6c68346638cc6) (w 0x2f3c3cb86e91562 0x6d4140818f0e66 0x278e18d8ca68e67 0x17ba538c60113dd))) (q (q (w 0x356a389c5f50e26 0x248614087331242 0x9fc68582470ccd 0x452123c2c70c22) (w 0x10f429f4a81959e 0x182431486629513 0x19042d346298c0a 0x2e82331cba1168e)) (q (w 0x16fc21e85a70c82 0x1ec42c98bc51776 0xaf42fe8bde9527 0x6de0db8601092e) (w 0x111c24bc35d1495 0x1442223c60f0afa 0x356c30785ff1912 0x63c45484c70f9e)))))) (q (q (q (q (q (w 0x2f2c22386668bff 0x27dc05285ff05ee 0x1102223c8a9098e 0x2fd415145ff8c1e) (w 0x111e4ba8446955f 0x38741388c5103fd 0x15d42c9860d0c86 0x238c2cc839884e3)) (q (w 0x2f7448845758e3e 0x9c43314643898e 0x6d406f81b684e3 0x198e32089e2836f) (w 0xe62075c0eb0edd 0x183461246638cc6 0x164c5d0895d0ac6 0x183c32145638ae6))) (q (q (w 0x2f2c33385990e3f 0x148a488c4c70636 0x199c14c835786ae 0x30e41ab89789597) (w 0x2b2c30786430882 0x31621abc4c71222 0x199c58089118c1e 0xaac0698acb9796)) (q (w 0x208c3998834959f 0x1c0c1ae8d089617 0x34fc0f34b0d8882 0x2ac465f829d0316) (w 0xbdc1ef8797010e 0x2f3c0078021004a 0x179c58086670a32 0x2e7c30783f30afa)))) (q (q (q (w 0x18c4601857511c6 0x63c23d84c70c52 0x143a223c4470dc2 0x148c3cb860f0ec6) (w 0x17945e786430a32 0x63c263857d0b32 0x183c58682a28a1f 0x143c5e5851105ee)) (q (w 0x208c0c78447014a 0x41426386290c62 0x11ec3d8886b08f6 0x296c65f81ea888f) (w 0x15e1f980568a1f 0x1c7a288c4c7159d 0x15d626382991872 0x300a2f2c605134d))) (q (q (w 0x179e23d84c7184e 0x190e3208a7912c9 0x2f2c333853b1221 0x1cbc62c4763898e) (w 0x1d8c2f2472f8b4e 0x179623d84c70cce 0x20d23b1c9191241 0x9141a749119156)) (q (w 0xc5441c4919865e 0x2e844ae860d0632 0x22ac1e443158b26 0x257605282a29243) (w 0x2c7a2ffc5ff0ccd 0x183c5aa49658486 0xe7e45487cf073e 0x1f3e26a8ca51135))))) (q (q (q (q (w 0x1b8a53cc0531af1 0x27f44f746e380a6 0x14245ab83c10fce 0x16bc66d49ef89c2) (w 0x2cae0708d94961b 0x2cbe05680a705dd 0x2d1e1d783ab0a7d 0x1a0c5194b4b8802)) (q (w 0xca45084b5190a6 0x2d6e07d82c696ab 0x2d7606e837b08a9 0x38a259cc4151671) (w 0x9c634084c704e2 0x36aa5b0c0d11069 0x234c1574b6984ba 0x74c5ad48d38cd2))) (q (q (w 0x2de629e82ae96b7 0x21a25bec2d910a5 0x1172585c86b1616 0x1d8a5c2c47f1a92) (w 0x21a44118835065a 0x138401a476390d6 0x219c411883510da 0x2e1401ac67b10d6)) (q (w 0x2d425c2c5d916fa 0x2e142bd8b0b0afa 0xb3c3a5884096a3 0x2e142bd8b510cf6) (w 0xcb42708e6e8e97 0x20d43b181b50502 0x19ec43588671046 0x210c3a58b850af6)))) (q (q (q (w 0x15f4519474b859e 0x24fc35588531616 0x1d8c3198d509617 0x2c2c4358867101e) (w 0xd658580350e96 0xe7e3708975073d 0x93c36188a919ed 0x79a363c6c70226)) (q (w 0x35412381ad073e 0x1ea46fd833f0d8e 0x29c05682ef08be 0x58c0c785250c92) (w 0x2354509822309aa 0x91e2e5816309aa 0x20c07a80fb15dd 0xcfc0b4807713ba))) (q (q (w 0x32fc26a88d504da 0x187c2258247009e 0x22b2041c867101e 0x20c06e805106f6) (w 0x219c407816309c2 0x2b42c18b548107 0xb944a38799014e 0x96c27085af0456)) (q (w 0x210c041822b90da 0x208c435818f006a 0x1d2c407816310d2 0x8aa01acb0b10ce) (w 0x63c0b180350cf6 0x219c4348823101e 0x20d43a58b0b10d6 0x20cc223880e806b))))))) (q (q (q (q (q (q (w 0xd5c4d388530af6 0x21a433e847b0c52 0xd641a8035098e 0x2f8c5d540839156) (w 0x8ae27080df1aa2 0x278456d42479086 0x21b416a825b101e 0x208c04186ab0cf6)) (q (w 0x20a01ac03510ce 0x248201ac0350cfa 0xd42b6861b08ba 0x32413740838cf6) (w 0x9b645583c908fe 0x207a137c0350106 0xed4469439f865a 0x112430786171136))) (q (q (w 0x34418f862d160a 0xd41e4844789aa 0xbdc0ae87ce8d8f 0x16b41968537128e) (w 0x18ac1678bb71086 0x21b412d84e110d2 0xd7461886130c1e 0x11fc06484d50892)) (q (w 0x1b1c16a8823106a 0xd4041826f10ce 0x20e01a826d0d56 0x22ac2b6845d0791) (w 0xd4041861b0cf6 0x144406583c88107 0xd433e847b00da 0xbe414e40358106)))) (q (q (q (w 0x33d436c819703ee 0xaec0718dff0382 0x2a8c5588a2715e2 0x5fc28f406d8502) (w 0x32e2df8a728107 0x2a4a071c18117b5 0x2c408741c18cf6 0xa1c68f865084db)) (q (w 0x14460d78d7284df 0x2de5418ddf016d 0x23ac3ef8e490ce5 0xa7c3a486fd1562) (w 0x146a28fc6350502 0x7521eac4f307aa 0x14de2ae855b009a 0x308a355ce310bad))) (q (q (w 0x1443246c78976 0xc6618c866a8db3 0x20e23a5c8a91685 0x341a3b1c5410432) (w 0x32fc41147c98f92 0x32ac18d8a2c8f9f 0x60c23b851d09d6 0x2fca0c1c4cf0d0a)) (q (w 0x13ac363481f89de 0x226e2788e409067 0x19da455c605153d 0x10ca456c4e30b6a) (w 0x1b2c0578115002a 0x234e3be891b0f0e 0x24860898011021d 0x277618182fb19bd))))) (q (q (q (q (w 0xcd4579892105dd 0x24863908725116a 0x2cf23bfcae30efd 0x18408781150062) (w 0x150c01081f09427 0x15a42ad4a73833e 0x1f9a549c61b0a52 0x16bc5ce87e51aa6)) (q (w 0x2a7e2bf85251afe 0xe642d384c50881 0x1d0e182874295df 0x10bc01880150fc5) (w 0x2c2e08781150866 0x92e125824d1659 0x118a4b1c0d112c5 0x32da305c60b0c2e))) (q (q (w 0x18d46ae4b2d82ea 0x144224b43865a 0x1ea42c84847908e 0x15a42a145918de6) (w 0x2d46180834a8f53 0xba25aac25b1abd 0x13644954b8582be 0x3ae14080ea973f)) (q (w 0x30325d2c065104d 0x2fac29f4bab8d0e 0x33d22a1c5730a86 0x2ee601b808f002e) (w 0x30f23a3c5690e8d 0x13242204bc787f6 0x12be1d484ae97b7 0x2d0a08dc11b09d1)))) (q (q (q (w 0x127c2e844e984b6 0x14c61ae85310892 0xa0405580b301cd 0x2db61988b6c81cf) (w 0x2cfe2a68b3f0a95 0x2d8a3e3c5f70f8d 0x1c0a5efc16304b6 0x243e14086fd121e)) (q (w 0x11225f5c68d1801 0x5dc4e94bed8992 0x1d1e30d874697df 0x17525f9c3ad0a39) (w 0x15fc2d7863508d6 0x1cbc09d8caa88d7 0x148c09d8aca8e5f 0x15d626387af0aea))) (q (q (w 0x1472565c3930b8d 0x57c1a84c038972 0x57c6454c2584be 0x258e2648962984f) (w 0x15d2542ca85070d 0x3fc4b6457588de 0x11dc078898c9863 0x26361818ae288ef)) (q (w 0x30ce14083011811 0x117a61ec5850c9d 0x171a628c0a9015e 0x31662b0855b0476) (w 0x2cfa62dc4710889 0x1e7c6f44c658e7a 0x1d72633c70f1546 0x1f1e2178ac10f8e)))))) (q (q (q (q (q (w 0x2f6a4d8c2171361 0x11fc6ab4bdb88f6 0x11f623e8bec98e3 0x2af25f6c4eb1825) (w 0x1d646ad4907920e 0xba23acc975117a 0x22f46fc42e982ca 0x63c4df4c1392ea)) (q (w 0x179c3d74c73814e 0x2e8c31847af88f6 0x238c304860f076a 0x142a471c4430892) (w 0xe040654ba38956 0x10d60da843498ef 0xac5244c7b81be 0x15cc2ca853e9493))) (q (q (w 0x321e12d81e4990b 0x2d42644c4f518a9 0x106462d4b5184b6 0xac0138c5a9917) (w 0x131410f4c5b8832 0x12e628e85210972 0x11a424683d70b4d 0x123631084191576)) (q (w 0x18842ad83dd08c5 0xf641ee84649943 0xe3e1c789aa994b 0x24e631083811271) (w 0x396a654c52515f5 0xbf42884caf898a 0x114c1e18d98996f 0x4cc0a343c388a2)))) (q (q (q (w 0x63c6544133827e 0xd5e342835688a7 0x1462654c4eb18a9 0x1ea265dc3f30d0e) (w 0x130422147a98a52 0x11f6064847c9983 0x30e20e80c30885 0x2e3220ec2451375)) (q (w 0xcb46af4b8d89c2 0x290e1f28a429987 0x16d417d83031ca5 0xcb412d88db1686) (w 0x332e2da8e52998b 0x334e07980ed0019 0xa24663841517fd 0x18c423c82dc882b))) (q (q (w 0x2dfc31d88f297ff 0x18ee39d873d0dd6 0x6b41ba8989058d 0x20c2375c54d0a96) (w 0x319c62f473b98ca 0x2b324c4c1b51c36 0xff47384c5f87fa 0x319e5948aba98cb)) (q (w 0x11045ee8b011465 0x19fc238841909aa 0x2a8c3ce8a249603 0x33961f987ca944b) (w 0x15d633e807d0ae9 0x33a623a867d1135 0x6460c880af16c5 0x279c6668e1f0a39))))) (q (q (q (q (w 0x148c2758ce4999b 0x13ac2664ce58a3a 0x13364f38ccd19ca 0x1d9e31280ff0ecd) (w 0x2e0a679c3db1ac1 0x11bc67289e7195e 0x2e0e1e3811a93cf 0x2a32672c3851799)) (q (w 0x53267ac4a9081a 0x5360b08aad07da 0x1442050c0a1022d 0x28943f34cf7850e) (w 0x2cfa512c6730fda 0x263c475863b8c76 0xc5c2e08a9a99f3 0x1e1445143178616))) (q (q (w 0x2a6e27080df0f0b 0x2a4c2ae804d1509 0x2a1630d85690a52 0x156c2ae804d14b9) (w 0xafc1008cf694bb 0x340e19288fb0576 0x2e3a684c99f0a6d 0x30b2135c26b061a)) (q (w 0x125430c430d91d6 0x25604a809908ce 0x1244246809d0c31 0x106404a8443088a) (w 0x31da04ac5290c42 0x16546f340998c42 0x12462698440891b 0x125607f862508d9)))) (q (q (q (w 0x2dea5c7c0f118a9 0x11e45c74b7b865a 0x10642314b8f8c3a 0x257a63bc61d08e2) (w 0x1a0c13548999132 0x118c1ba854a84d7 0x2622a5c40b0bfa 0x16c04240998ace)) (q (w 0x30c60b48c3080b7 0x1b5e294856b0dad 0x2fa256bc0af15ad 0x1d2c3db4be9870a) (w 0x174e4ad85d28e97 0x237a47ecd5511f9 0x27cc5fc48df819e 0x305446f495b982a))) (q (q (w 0x34761b38b0893e7 0x1064696c0fd17d1 0x34e626283989a5f 0x19ba6a2ca8b1591) (w 0x10642388bdd12b6 0xa36196828c92b7 0x2b1e45488bd158d 0x1d2e2d7874b0ba9)) (q (w 0x3526294856b1c39 0x354601283b706dd 0xfbc1be87390e9d 0x2e7401d83c104be) (w 0x35542a688fd1792 0x15fc31a85250b5e 0xdf672f882e8077 0x15740f885dd1c95)))))))) (q (q (q (q (q (q (q (w 0x362c1d486f88e73 0x19cc328865309ce 0x23ac3ef8cdb1256 0x23f631a86fd1562) (w 0x5a454383371b81 0x1f3e3e78110866f 0x185c1ba8d8f1691 0x2d2607f846708ca)) (q (w 0xef25e4c01506c5 0x2bea035c36900d6 0x10c430083bd8bfa 0x12dc1c684b099b7) (w 0x108e21189ea8963 0x73c4e0823d058d 0xab401444b78c46 0x150410e82ae9383))) (q (q (w 0x58c63a421d8342 0x694161800c93d7 0xe146e842c3801a 0x107c5224d538c46) (w 0x1ab63568abc948b 0x54e09684ed02a5 0x20b442f8b851005 0x191c1cb85c69007)) (q (w 0x188e3118b5a9aaf 0x209a5adc6d910c5 0x29d26acc825000a 0x29d665f81e914b6) (w 0x12426aec5a70a7d 0x30843d444918c2e 0x15a429485a71aba 0xeec1db8bba9843)))) (q (q (q (w 0x267c0fe86468777 0x836170820c9ac3 0xc620c2c185103d 0x2aac41d42e18b4a) (w 0x303a18cc5931bce 0xffc04145a58d0e 0x2b5c2194083893e 0xd2c10386509077)) (q (w 0x8bc4954aab8606 0x1e942184ad79146 0x37c17982be8f4b 0x4ac0ab42f3881a) (w 0x15ae2b58ab682af 0x2e3a3b3c4f10ecd 0x5d453e4ab789ea 0x179e33e85e694fb))) (q (q (w 0x32a2f2c67d0bc9 0x107c5f640cb8ace 0x1ebe33e87ae971f 0x3282321c4bf0c85) (w 0xa041024bed8702 0x25b60b4896c840b 0xc52313c6270c51 0x14a43a343158d06)) (q (w 0x130e12c84c28c53 0x26fa215c2590855 0x4143e74683814e 0x64602981908e8f) (w 0x1baa125c24b04a9 0x85c0a342558c4a 0x4ca10bc0230266 0x10ba375cc371a1a))))) (q (q (q (q (w 0x14da336c42d0cda 0x8c62f8855d0462 0xc2625e84ed0611 0x194a2f8c2c91069) (w 0x21d23e7c637090e 0x324dfc87f000a 0xe0c0654ca181e6 0x186c2948c850732)) (q (w 0x540088afa9a1b 0x162450d81e7121e 0x63c2928281036a 0x243e3408bca8023) (w 0x306257dc0c11869 0x12946f94bcb8ae6 0xaf45e88451095a 0x22d4459842f0f16))) (q (q (w 0x103436186c11236 0x30d6058828101be 0x21a44c38ddf1679 0xdfc48587050e7a) (w 0xdd41e3886b12ae 0x11440d681b503ba 0x22d445982bd17a2 0x14c6cb8281081a)) (q (w 0x144378c350222 0x331a1bfc0b101be 0x341c6dd81dd1c4e 0xdfc37e875712ae) (w 0x30d46cb811100a6 0x37c20682810162 0x11421bfc00510de 0x2cf606f8bd11bda)))) (q (q (q (w 0xb4461ac32d10a5 0x35b616888529acf 0x20d406f8d670575 0xcb43694d6786fe) (w 0x37c15d8d671046 0x359c140870c9acf 0x14c05786b09acf 0x1ac668a8cdd1992)) (q (w 0x22f46648aab12bd 0x2f443b687650e56 0x6bc0da81b30d62 0x236415f84e709ca) (w 0x1ac606f840d065a 0x2ddc680898d069d 0x1cac07288cf18a2 0x2bc08848cf8d96))) (q (q (w 0x2aac288498d80a6 0xa2414385fb0566 0x208c1bf8cce9ae3 0x2fcc4e94d7390a6) (w 0x33145934bf389e2 0x207c7108522998b 0xbdc4bb481f9402 0xaec6b882be9b07)) (q (w 0x13b46014d71865a 0x36162bc8c189807 0x361e0af825f12a5 0x363e2ae85ad1b6d) (w 0x274e5f9821f13a5 0x28926cac6471979 0x8126cbc1b50b5e 0x1c2c4ba8d07015a)))))) (q (q (q (q (q (w 0x3666387879f0352 0x25ea6cdc38718b1 0x4b424e4dab9b7e 0x1276395828c825b) (w 0x184c30485691355 0xe1c02589e49b5f 0x267c1ec807b047a 0xe4c0038e3e80f7)) (q (w 0x8f62948c591356 0x26aa4f2c63f1bf5 0x138422b4db5870e 0x36ee28889d49b73) (w 0x262606f84e11311 0x4ca6dec18d05dd 0x2eec2a08d510336 0xe3a0cdc5290dd6))) (q (q (w 0x188427a846d092a 0xf7462c4621883e 0x43c53c81149b7f 0xc0c2c5831c94f3) (w 0x2a445d1431d849e 0x35dc26f84db0722 0x2b5e2708ad69747 0xbec1948ce11b65)) (q (w 0x29e439b8bc899c3 0x2cce0728b351666 0x15362d981b10a99 0x30222d9c4e111b1) (w 0x2e8a5e4c2fb050e 0x6e4490c9231242 0x9344dd811d0e52 0x1ca208ec16301be)))) (q (q (q (w 0x105a0dcc0df1242 0x1a7415d441781be 0x112234ec8b51166 0x394c61e436986d2) (w 0x228c17d89dd0b6a 0x36041a58e0b0ce6 0x18d439287d90fce 0x27e60b689f89243)) (q (w 0x27c3ec840b17c9 0x310c24f813d0c9e 0xd746a8836b0afa 0xa43d485410336) (w 0x19240b68c67033e 0x11d42bb82cd0c3a 0x227409140298a52 0x66e24e87ec813f))) (q (q (w 0x24646d38d9f15c1 0x1cac45e88b311d6 0x18d43c3877d0ef6 0x93c4a78da6893b) (w 0x251456b489d8606 0x28f44d5494f9232 0x1a346074ad79a22 0x66e0cd8c2c95c3)) (q (w 0x28fc106c20d0ca5 0x17e062805e97cb 0x12ac28283a10c9d 0x12b425289f4987b) (w 0x2f9a0fac1f5164a 0xe9454c4c438992 0x2d9e06b8b669533 0x159e29485671769))))) (q (q (q (q (w 0x257a340c6811329 0x2dac219822d1532 0x23ac4c387df0ce6 0x18d437e87051562) (w 0xf2c2e78b74932b 0x228c339834b1702 0x2ac447587230fbe 0x55a5b5c6fd12ea)) (q (w 0x9ce543827311f6 0x23ca543cbe90019 0x13141b448f393a2 0x3ce0798be886d3) (w 0x208a262c28919ed 0x152469349d180ca 0x15602a82628a93 0x2722131c4a9085d))) (q (q (w 0x2c465949c98c6a 0x1a9417180549967 0x366400881e7040e 0x63c3998d210b12) (w 0x193a02ac1b50502 0x2c44be41e78e0e 0xa046cc8d1685c7 0x320c2718c6c8b13)) (q (w 0x19cc495840f06be 0x16b413184330c6a 0x2edc47589870fbe 0x1bf43828ab10ada) (w 0x2c44be895710d6 0x32d2383c18f0952 0xd4c47d833b0b2e 0x29fc36089de86a7)))) (q (q (q (w 0x33fa495c4e101be 0x218c05884a914c2 0x15f4495886514b2 0x1fdc09582f50b1e) (w 0xa541ad891f0172 0x210c31a88230d12 0x2dd24efc5730596 0x104c3288743187a)) (q (w 0x1f4c37e877b06ee 0x37c53f8a6b14d2 0x218c52c886509c2 0x6d431a82811966) (w 0xbdc1a989de94c3 0x154434857314c2 0x1a241a1886b036a 0x333c43682cb1086))) (q (q (w 0xc9464943539046 0x16b42e0830b13be 0xb2c4218635178a 0x298652c886293bf) (w 0x13844ba886512ae 0xa045138a070e16 0x21943838a6094d7 0x1fdc095892b05ea)) (q (w 0xc941ad891f0172 0x1a2431a818f14d6 0xc5e1aa8316923f 0x19244ef8869123e) (w 0x1a2416588431046 0x23ac4c843558ada 0xc1417e86fd132a 0x2c465984a912ae))))))) (q (q (q (w 0x296454d8864923f 0x219248fc91f10c6 0x1c1c303886314b2 0x4ac55682f50d82) (w 0xd6c13d80b90fee 0xc5c48f8325056e 0x1924344852b031e 0x17842c740b98ada)) (q (w 0x2bcc6bd88ca8257 0x2b4455188bd0afa 0x19cc0c387ed0fca 0x4ac1ad8325123e) (w 0x14a42d685c10616 0x6cc05c8869178a 0x18d41a9856d06aa 0xb2c4218689052a))) (q (q (w 0xb5c4118ccf10da 0x12fc26887128173 0x15cc18a826b0b26 0x1a241bf8863006a) (w 0xc6c4b4426b9046 0x9ac432868914b2 0x31945b98b92856f 0x1c143648cff0fee)) (q (w 0x21a402a8d0710d6 0x296443180b1056e 0x208c14086890686 0x21bc16b826b10ca) (w 0x21b416588430172 0x2f5999e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16979255381),(8,3800484175735572308009),(14,128450877253388956818538501),(17,98967322140813),(20,21925100607770011200216513465297643836660180271189),(22,127006949040225),(25,252559415383350816358554460169),(26,1139536064345866327),(29,2535581006038903828712371236995137),(30,1855536378965319712),(31,67103352950413652806238343),(42,277329702366310821784260517913),(43,9445818456959310561487),(45,7674566194725924208775),(46,92918531629193),(47,7969714099905612619909),(48,12544240884268098854917),(50,8412530502476195242009),(52,9335092931777203462169),(53,71334740884036637108084869),(54,71946534327728328561881216470743367720),(56,3579060199205053571094),(57,122105677168612308198793248),(61,4990067045959009042495797848498336),(62,1139534415213011077),(63,12987070831177568526368),(64,74357830281905343284166742),(65,9445818456959444197469),(66,7674566190327542120583),(70,4868293345967529398097962876371080),(72,12544200348019135275027),(73,126033542186047456325828627),(74,571997517233665424539738333316),(75,13134545706772720951337),(76,1085494519158989007),(77,14564368470),(79,65287897906426778783727761),(80,9076816015442857910427),(81,968371786755506323),(90,115465624150921100168511526),(91,309513120224451282288920018948),(92,7121163857119259926553),(95,14429888659),(97,990910679572979859),(101,9076883578784258318534),(113,1013431976714764481),(114,10330568516987066195975),(115,6287759928510736227634058669236230),(117,26296424243129542303227924),(119,14020088513050473570349),(121,8523368657784918974599),(124,118209782145156),(129,1153060608197492910),(139,1108009767241474203),(140,37782695435645196773670965),(141,3542202753600629358668),(142,2535581004224998450827180892348441),(143,18135842865286575351300104),(144,1531305793096949842),(148,118209647788164),(149,596759340813595965367361347752),(150,1126023616800710866),(151,4501442454832206561312),(152,999901933895573646),(153,623988277804270929959900577932),(154,6247190149987231109247751772323846),(161,4169256924874264649748),(164,1004423675800354956),(165,7674638251220450508936),(166,34155733495824480477560849),(169,1013430322749120654),(171,999903583431557262),(193,1139534415212847257),(194,77379554463065167384551569),(197,10920927390935567114248),(200,30528513107957241534947333),(204,92914571714625),(205,37782510923156366763040785),(209,1265562078530912276),(212,3481897),(219,3800421130838347161625),(220,53337808911873974398702570825924681734),(223,4990064567963310287404147288637573),(224,9335137995816192090209),(225,14094443003379419758654),(227,14906410399176231034912),(228,106389641590200916993515552),(229,96725429056282854917668884),(237,1072075721353374567144484126761),(240,419242000169142919526458906160229339176966),(241,63477776509001441591300705135129624608),(243,309521886043794948979329105940),(247,14563328084),(250,7707625168251474691976557152968763),(251,216057927548972),(258,886454532439467932373360123908),(261,11363685274753373192237),(262,7707625171273715408989293098991662),(264,77380587593335931865112749),(267,623988277804270927761212965012),(270,70126147164347284642439316),(271,119860794851527),(272,72241841050086835198623894),(277,3800466176181140906009),(280,40878649520431437027892218338399928488),(286,41875671934268693385341596796362080424),(288,51509349549918677013035279974718914564),(291,6715078766924048900121),(293,277325772619590373231521382449),(296,16980353120),(298,7261637493191042687327402715832418),(305,12544348973407935283220),(308,633901772789642017670159401105),(309,626470504780234065528465301529),(310,10330559516384881221654),(311,63140865403075485482535976146993307694),(312,9335137994716412027049),(313,8191223660772641087630),(314,70126220933327874010955926),(315,810742502202318983),(316,170982246170686),(325,28412155116929533650141204),(326,11806353092075787198481),(331,1072075721021279122924192833544),(332,77380587633869427754893521),(333,68916446482411162749247630),(346,13826097307),(347,5132046386948955186272497811496985),(353,70126147164364877029589126),(368,9445872497405053116589),(369,31133566480215799031472153),(370,34156213174254881670037540),(371,126035017979635242799349786),(372,11806353092076122742801),(374,2433305),(375,224851335888900),(376,1013422079700615318),(377,26297272838396777641328665),(378,70124818773582446884298777),(388,140752589643984),(390,15237573608169663897655),(391,12685058222),(393,16980091054),(396,9335137995816192155860),(398,37782658519626953905217568),(401,1153045214430625945),(410,3449113),(411,869292044929081486),(414,12819292332),(416,77380329298372757644959878),(419,34156213174251582665654304),(420,5192893616968946859784893688610984),(427,9335079445721628975297),(428,4501501001627026997318),(436,8302007727800557142149),(441,2629913),(446,138546786926616),(447,3210116305033915342873),(453,5132024103121443089840328007811204),(455,609136625549358428175966994583),(456,224306412503116),(463,819747495520755752),(465,1531277205727518788),(472,9297978721614351212598),(477,127008962617485),(478,30528439411059537521967124),(481,500952475217239648821273494983495706288150),(484,1139537711398584407),(486,10330424401798990340103),(490,68010194893606654997430422),(500,1445673074249875476),(506,77379554490089513927573649),(515,131956429430928),(516,1071984270166769830),(522,4501446954581060010003),(523,11843201538727830822919),(526,96717644530288697423503385),(529,9076816018189959184531),(532,15385147558010427047996),(533,2398355975300804952081),(538,11437445226701668032534),(547,9482765996549132165301),(553,31133566403653505653219348),(555,1540282755446136851),(558,1153056760108064921),(559,222652312633348),(560,8560320698774472663204),(562,999917878962077846),(565,4612194981816908087344),(569,139102651064473),(571,123709488152729),(574,123709353918617),(580,1842034374364053553),(582,1085494519158907076),(584,972894631259308211),(586,999917328870719671),(587,13134969048988199067689),(588,34156213124710336557350944),(590,480499473328555379621044476124264151719968),(599,4021822604766240997454),(600,1567320846489067604),(601,139102718173331),(602,1040432131183337622),(603,70126220964835477874401430),(604,77379554490087315307290784),(609,2398261396959851085841),(610,2029371555881054167044),(614,9445818456959042117792),(628,37783101282017120587538473),(636,14020088513050473963612),(647,89469365773264252072960036),(648,17531453724441157293981700),(655,309519164374105167747145441300),(659,37782141979267693317365785),(662,8892344070006422151300),(663,12581165902558564524052),(664,7707850503865366739109016880250917),(665,4612235513113841639501),(667,609138438975003871658447847592),(668,13134644792563807584292),(673,72846230258488446756913284),(676,846784538363160590171068751897),(677,886439425257565840973453123667),(678,13208377720165357707305),(679,7261357683377394186456379252948996),(680,13208364209364596613161),(681,69292256807205571728195901653097193508),(682,619042261483807790925434208406),(683,68010194893611054185111712),(684,1715922041267961924),(687,1026939476591943827),(689,9445872508951536042152),(690,418872699906048006),(691,1085494519158710445),(693,1040457422299537541),(695,6896328780477671077391603794493444),(698,9335133490567028859093),(708,31133566376633007601950745),(711,71335183677961894102442152),(712,37480722248663321169739820),(722,1085494519159070936),(723,1031444175731146949),(729,4612122915424361177113),(734,9076820523440733208726),(742,1661854653530554376),(744,1711436585126035516),(745,1616854396015837264),(748,1253430),(754,1139536614907355324),(755,1139536614907355284),(760,1499188),(767,77380587498748243787415740),(769,1927607717301207090),(771,124830151204845509595815961),(773,999917878962077875),(776,1130507972356915350),(784,70126220951344472684806312),(785,1040435979809603719),(787,1139546510713389269),(788,1080990919531282598),(797,63477898181175538368174589953589231692),(798,442392),(799,34155880939180379420876841),(801,77380587557302186171629781),(810,1253428),(811,14020088505352482988085),(813,1265547233580154912),(816,1153060608667197628),(817,9445872493556829618369),(822,841829453254155232924540715084),(823,120960709206164),(826,5132024103121443089840328007811207),(828,3099161103420054618116),(832,76473450434700799750308045),(833,3209972179399069605907),(839,3579082729299630407712),(840,14362091615),(841,216055242866692),(842,972894631594008597),(843,139103053717710),(844,213858904293420),(845,19042574141505591390339090),(846,15237402456538739040278),(847,12147925126),(848,824227455648112664),(849,15385147558008749203476),(850,1396146124611772457),(851,124826092160020613624643610),(852,108312969494662),(853,11843318662559812943920),(854,279794096136858633875023380488),(855,1860016886029533206),(856,421970906644067232909510087869576480235538),(857,3318025),(858,3318029),(859,71946493673769882459112421467768373254),(860,756683909819277361),(861,1008925627905638583),(862,4612194984565821636688),(863,3318039),(866,9335137999664684073136),(867,9445872500154973249752),(868,3514649),(869,3547417),(870,5132024103121443089840328007811219),(871,3219739),(873,1384512),(874,1130504123529347222),(875,1040457422433755271),(876,16980295765),(877,1153060609606852813),(878,1950094376470749206),(881,10330415394599735599109),(882,4612122915425703477313),(883,122113314206227216940310560),(884,3547433),(885,623994324093756124721187127444),(886,220458121805900),(887,7674638252319962153096),(888,972895731307806868),(889,224854020571180),(890,4501428928088392564768),(892,222657145061452),(893,11363649242107861958661),(895,29319919505397767626555414),(896,4612100396326377136148),(900,1153060608197533870),(902,1384500),(906,1878068121400131634),(907,10920936384940078211079),(908,2361457992901419450412),(910,1031445275444158597),(911,76473819383094722090934476),(917,3547457),(918,8117414159882596286597),(919,42540427881791579993145869290943520917),(920,77380587593332631719485585),(921,3984960646211910934569),(922,3318085),(924,2865988803515609755594741450668489226658807944),(925,7261375016049396599701194888560684),(926,3252551),(927,3318087),(929,11363757328498919055401),(930,3318109),(931,10330933365181262250004),(932,2398346975800010866708),(933,4169450606049742061616),(934,4169464109700120789036),(937,762589200042650530363560067078),(938,131406270963909),(940,126035128835757662777286697),(941,14295687315),(943,9076816018191838306482),(945,71335183677961894102368397),(947,123709488275639),(949,8892375605650314944687),(951,11437373172956055117849),(952,1139514621787897910),(953,77380587593332082769060007),(954,37480832969660160073408558),(955,4612194980714644938793),(956,1950113068638199830),(959,1000275199001013014158245199894),(961,74357276803008194235818162),(962,4612109404625277739030),(964,77380587633869427754893516),(965,11437373169107428777991),(967,9224412492627606724791),(968,3449189),(969,3481957),(970,3800452653286959759407),(972,33249260523574189116170278),(974,3449191),(975,3481959),(976,945823066051981443245023961132),(978,25692699239116721896062996),(980,127008962543780),(981,63475173264295088192798852),(982,33854018585804027250196524),(983,1139542662221308052),(984,139104396042456),(985,5192923331761277002917761473871892),(988,4612194981816907989030),(989,3481969),(990,15827743312241110491157),(993,55009925276655107587874857),(994,1337631218984419376),(995,309517654545131344502293037076),(996,267425577478387965482737369108),(997,1085491219885859022),(998,1139534415213011092),(999,1711436584253612092),(1000,309519165702428369790305640480),(1002,963862685744357416),(1003,15385147566807594008612),(1008,495449840583925815),(1009,3136320334185749331972),(1021,74357830281905344559308966),(1025,792354167776126661900141821977),(1028,1581110),(1039,77379554481080116186448017),(1048,217707194990636),(1049,9445872500154771898583),(1051,115465033783040500491018265),(1052,71335183677961894102401192),(1053,841827035144207538489986850822),(1054,69823731201487537983512728),(1055,8855247886883912065045),(1059,1139528367697477686),(1100,56826586148181901351099326660969087020),(1101,1153060607929024727),(1102,37783433323410446352719904),(1103,2892057),(1104,309514329740841444447195701270),(1105,210015110283326),(1106,1540282755446382614),(1107,14906410425564845744160),(1108,3416421),(1109,1130522268155822230),(1110,1720437186572705854),(1111,11363577188362316300313),(1112,11363577188362450542617),(1113,3383639),(1114,3383607),(1115,29319919527907518755242016),(1116,18740379584583234373206036),(1117,25691961310803128658108438),(1118,3416445),(1119,37782916796576829731733536),(1120,37783433377471237355864141),(1121,37783433354953239219109920),(1122,37783433323428041827393568),(1123,923346238124015764),(1124,23112737947774411899109361344386833404154432815272),(1126,1071984270166614182),(1127,71947000788486286987382497846445211673),(1128,72846488535441619373424808),(1129,13023815693936053395461),(1130,1153060609002799278),(1131,3468379716618840866835),(1132,4612109404625479065625),(1133,4612194985665198800944),(1134,36876406926329292692013126),(1135,14295408774),(1136,9224480046622218576019),(1137,77380587588822435559547028),(1138,1396149973036736534),(1139,12544348973408069525524),(1140,1612349146651058246),(1141,3383679),(1142,3137917),(1143,3468379744109114875926),(1144,37783433377478385121067088),(1145,14094924823110016024646),(1146,8744711522236567945300),(1147,228705801322558),(1148,1153060609405583580),(1149,12953575596),(1150,93394131746692323263086636),(1151,14563311640),(1152,1860053722622074935),(1153,633901773896662857967342469301),(1154,1482776),(1155,14056927926662725967904),(1156,3137895),(1157,127008962560166),(1158,4501501003276764282912),(1159,9335137998564702724284),(1160,140754468642868),(1161,3121461),(1162,1855536379099480096),(1163,125358352932996),(1164,1441187618040913952),(1165,3416405),(1166,29319919527918515348176916),(1168,1039907416100938408636520579120),(1169,3514721),(1170,4612194975767178092576),(1171,4169401061503622692881),(1172,250083535267882063511752671273),(1174,9445872497403442348204),(1175,3449173),(1176,77379554481081215765545120),(1177,123709488251030),(1178,14094852763866106617878),(1179,1607853794636169276),(1180,8523409190731657134287),(1181,29319845709414273399390228),(1182,210015110414398),(1183,524342),(1184,1720442134173589559),(1185,1720443783441031223),(1186,3137857),(1187,4058707070319363227680),(1188,2629943),(1189,1445689568937787430),(1190,9076811514592278274246),(1191,37782510923156366226169888),(1192,1445688469291827220),(1193,1441187618577842208),(1194,1860038327513047062),(1195,11363577185613537116185),(1196,1724940787072729168),(1197,122060556394709),(1198,1387190602873348132),(1199,3320765255823988736044),(1200,79167588868105),(1201,123709488275637),(1202,9445602263832203878449),(1203,15384967400829514850324),(1204,1139543212245549244),(1205,139105066664108),(1206,999899734134145169),(1207,15827743286948316479505),(1208,121510666346702),(1209,14832804046),(1210,3416373),(1211,1153060609002676412),(1212,1153060606586691772),(1213,25692699239112873404039188),(1214,31133566480215799031472148),(1215,14563876950),(1216,1153060608063275196),(1217,30528992889958886600376340),(1218,15385071001762416369684),(1219,3514709),(1220,34155954870289454655152153),(1221,8486186877130551762965),(1222,10330559509787341668357),(1223,3383655),(1224,210013231210558),(1225,210013029646387),(1227,16980353230),(1228,16980279383),(1229,222105241501740),(1230,13023856208741721776148),(1231,131957435981998),(1232,139104999973045),(1233,8043753310768959438996),(1234,3800421137435417001991),(1235,1139545961226051797),(1236,76473450461726243993059496),(1237,609136625549358428175966994566),(1238,11363577184513824161817),(1239,4612122903329062166566),(1240,990887036851585172),(1241,4095641104608263618604),(1242,1391681012522254396),(1243,37783433282875301464145940),(1244,279804976653788186213557207060),(1245,11806353092076257017881),(1246,2398346975800010735636),(1247,1139536064413335652),(1248,8560320698774942294165),(1249,208915598639164),(1250,138555311251642),(1251,1612350795918647366),(1252,563009333357953084),(1253,3121463),(1254,37782326356633689086378022),(1255,1657386792527913008),(1256,8412530541509596594201),(1257,77379554472072916932026528),(1258,1396151622304153638),(1259,1139545961224994900),(1260,1391648022676783142),(1261,4612100385331395133472),(1262,37782437136186119910039598),(1264,3579060199205053530137),(1265,1153060609606721729),(1266,1000289707623526445796582400041),(1267,9445818456958974992544),(1268,2398324455052759318560),(1269,37782990583554224417153049),(1270,1400688211777126460),(1271,106389973568538350619058208),(1272,14564368480),(1273,122060220833941),(1274,33854018585810625662386222),(1275,1032519373351505834276999733268),(1276,1153045214162190541),(1277,31133418915278655752429609),(1278,3449175),(1279,4612194981816908169281),(1280,9445746396066469306528),(1281,3449143),(1282,3137847),(1283,4501428926438655279142),(1284,3320765255821304053764),(1285,4612100385331260874784),(1286,76171182117838041390874820),(1287,3449129),(1288,31131979875570177766735876),(1289,6896712542192339286123809593303060),(1290,210564866080828),(1291,37783433305411993916112928),(1292,623994323909329235074650570885),(1293,1387141674270367780),(1294,3689754181594427990020),(1295,940942028867029695485570416676),(1296,16980336855),(1297,9335097462319832735908),(1298,4501501006573151379494),(1299,1396149973036736550),(1300,7674768860557446594696),(1301,633901773527669425848832401568),(1302,633901772974222062692798529696),(1303,1080990368634101844),(1304,1616859344019447902),(1305,1153060608667197633),(1306,1724931989905834064),(1307,3514711),(1308,1035945576267300947),(1309,9335097462319832473764),(1310,9076843046387410083975),(1311,208915598770268),(1312,1396151622304178214),(1313,7711302034893669367856),(1314,9335160511064878801074),(1315,77380587521266241387331744),(1316,990910679572848773),(1317,13134568224770857803817),(1318,29319919527907518889558048),(1319,1581080),(1320,19647332235247982129446932),(1321,4706086072895540145821421006397460),(1322,1612349146651205670),(1323,70126147164368727669645445),(1324,140753059373269),(1325,1080943079768596521),(1326,74357719601440902302056625),(1327,37783433354935644885319712),(1329,37783433354935644281241632),(1330,8855301943827497287845),(1331,2140029502323630850052),(1332,28412966863738020437475350),(1334,8855391997672062066729),(1335,131951059410985),(1336,1540284404713701427),(1337,70126147164344535259332741),(1338,89469365953412640515891238),(1339,14020088513050473668653),(1340,123622995624112820179902484),(1341,37783101318059662709923844),(1342,1013423728363749521),(1343,15237433991081509568534),(1344,18135842811238431282331656),(1345,218254266122244),(1346,633897239723808981262551138464),(1347,69823436044574056038678660),(1348,71335183677961896854233301),(1349,1787959290313760772),(1350,29319919527918515347783700),(1351,1531274456545517588),(1352,1837530776884428881),(1353,130857387729094),(1354,75868175800576053846638739),(1355,4612100396326712680473),(1356,1711436586065436741),(1357,4612122915424159850521),(1358,138555311210669),(1359,4612194981816908365865),(1360,8191178623127905370262),(1361,3547447),(1362,131956697178221),(1363,138555311235258),(1364,115154353777909426801123369),(1365,114859759342613973703311405),(1366,10330613552982870114321),(1367,1607818055877165076),(1368,3547445),(1369,125350030385157),(1370,17248952384),(1371,14698602649),(1372,1499200),(1373,8523395679932774531204),(1374,11806425149670160670752),(1375,3023129),(1376,37783433354950489835978772),(1377,15200680126069894455316),(1378,4612172457770383466516),(1379,15385147566807593812028),(1380,217709342736460),(1381,131957436031150),(1382,8892267488468502978700),(1383,5192923325111779774727307115536533),(1384,1085497268072390820),(1385,89464680070542517336350758),(1386,6896247072203837765527830072967172),(1387,4990047236500344315688310736748681),(1388,123622995615113317506555912),(1389,1482806),(1390,792713258540826760),(1391,79172421296209),(1392,76171182113334441629384896),(1393,1819489987813892140),(1394,14631403599),(1395,1860038327513047078),(1396,131957436063918),(1397,4612122919274463871008),(1398,436899197338763296),(1399,69219305189674169868632270),(1400,1396163717401862163),(1401,1396149973036507155),(1402,1585320401255964704),(1403,74357793388417197140197542),(1404,29319919527918514005606420),(1405,120960776315027),(1406,10805051408),(1407,13208332681418425950249),(1408,1139536064480452801),(1409,990910679573217461),(1410,1139529467276443829),(1411,8117540287063797440645),(1412,14967038156),(1413,6896712539471997906047565113270292),(1414,1720437186975457367),(1415,6494033124651959435400),(1416,12987016787981436035104),(1417,6288240242294397210951375544066070),(1418,13134644792563942072388),(1419,1711436585461653564),(1420,114857251049340192068108348),(1421,34155733477832074415423532),(1422,990910679573217301),(1423,9445602263833278414911),(1424,108211847827261846859669536),(1425,972895730905170070),(1426,1711436584052072507),(1427,1711436585461653596),(1428,14429642884),(1429,1787976884513071108),(1430,9445818456959042117777),(1431,1842001386330562566),(1432,1333156202162733064),(1433,5679290115979549802650395752996882),(1434,3099395315889445421062),(1435,1878069770868924493),(1436,1540282755445891091),(1437,10330559509787811454981),(1438,6936836651420926546700975831457798),(1439,108210888628097960200814670),(1440,11437445232199360462895),(1441,37783101282017120587538480),(1442,7674638256168252850309),(1443,1044961022799651021),(1444,7261711771709979369298513823121511),(1445,72544109497576526230200526),(1446,210013029621815),(1447,2398355975300804935697),(1448,96718677764131257546350633),(1449,15385048483766427336781),(1450,37783101291024319976538153),(1451,14094897806459651350560),(1452,1441220604597854240),(1453,16980295892),(1454,12618036868861837647879),(1455,10920927381589449711621),(1456,14295408692),(1457,14508622630536774728974344),(1458,14094897793815267631136),(1459,51509674068472335329081600336944357380),(1460,10920981420936351916049),(1461,420609777176415667008241143743951820726316),(1462,210014103363639),(1463,1612345298024800335),(1464,8892262985418631422092),(1466,33853944789827131569438764),(1467,1819489987478298665),(1468,71637304308265030409142420),(1469,283760315320401964),(1470,1253440),(1471,217709812637772),(1472,14020088513050138124341),(1473,3542202753600629342279),(1474,11806208974137992618001),(1475,8412688192243149996164),(1476,1837521980522930254),(1477,1085481319381696648),(1478,4612122918174616682528),(1479,9076811514592278274183),(1480,123709890928846),(1481,139102651007180),(1482,2941239),(1483,222657614962764),(1484,33853944789819433645621292),(1485,13208377720165357772847),(1486,4612194984565821653040),(1487,210021687205998),(1488,9445872513900143747292),(1489,123323420671532149682921504),(1490,68916667739741308687400985),(1491,1914091971422060592),(1492,29319919527919614859411478),(1493,132506655138008),(1494,609136020532996765652402487430),(1495,1035946675980648595),(1496,34156213124709237045723168),(1497,524312),(1498,8892375604550803300525),(1499,1071984270166999137),(1500,30829305680793253288534037),(1501,129757876101316),(1502,127008961830981),(1503,12282159236),(1504,9076770979996407218326),(1505,1040457421293019271),(1506,130857387728993),(1507,1013431976446238865),(1508,37781330218942360132517910),(1509,132506520920279),(1510,7969961830873688367239),(1511,1603340847884836900),(1512,12617964804669589348377),(1513,9224480049372071608498),(1514,1387141674270367764),(1515,1396151622304153622),(1516,4612194980714980483113),(1517,123709354033348),(1518,990910679573217413),(1519,279803767727882993844539785224),(1520,10330613566177009647636),(1521,12654903331561725681686),(1522,940872213290171886424493031470),(1523,8302034753247350751377),(1524,8523368657784918950023),(1525,76171182117839140768383168),(1526,70126220951342823417462991),(1527,9445746394417134698689),(1528,17249050720),(1529,9445746394417134674080),(1530,2924853),(1531,9076770979996205965462),(1532,122060220833942),(1533,990895282047778849),(1534,36875853429412795251048468),(1535,633899657612278630129044193448),(1536,140753059504344),(1537,9445746396066469290144),(1538,972894631594926233),(1539,237502900961340),(1540,19647332235249081641074710),(1541,1585388571379499040),(1542,140753663484120),(1543,140752992379096),(1544,1950087779065298964),(1545,15385147558008749203492),(1546,122060220833927),(1547,609139043437913678975786860679),(1548,132506722246871),(1549,8560329705975069728903),(1550,9335137996365948010660),(1551,9076770979996205637767),(1552,4685803660875844981924644397580420),(1553,1153045214564942040),(1554,11806425149670160539665),(1555,10330469437794794242065),(1556,1139543212782297220),(1557,1950094376470724646),(1558,14093875475599671697463),(1559,12987016787982039588881),(1560,999917327058567313),(1561,37781330218940160975044630),(1562,12885418039),(1563,138554573168781),(1564,9445872495206566863053),(1565,1013431976714764496),(1566,114860939934234693262360653),(1567,1396151622304178198),(1568,11437373174605322559513),(1569,8302034751048126169233),(1570,13577312605486631624745),(1571,15680241429891399680048),(1572,4058720597062372016160),(1573,120960709206169),(1574,1139543212245655733),(1575,1139529467276443844),(1576,1824004580007124998),(1577,9076622340864584368191),(1578,9076798003793396162710),(1579,7932955736241568268438),(1580,74357793388417197140459718),(1581,118211795525765),(1582,96718677692073663508422681),(1583,8892253977669620867212),(1584,51509674085803495879067913687473897476),(1585,131957436039345),(1586,77380587593332631518183569),(1587,1040453574210543748),(1588,71939646596776409689276550),(1589,1837528577726980174),(1591,1153056760108163285),(1592,117112082825369),(1593,30528586917451534510006291),(1594,4612181467719021535264),(1595,122060220833990),(1596,15385147560759206117436),(1597,93695551441256352915464217),(1598,2793783),(1599,517280375533267470266346813816649917022214),(1600,762589200042650530362150666244),(1602,1085493419445952708),(1603,10920981434130827100196),(1604,1108005919353659542),(1605,118211795779732),(1606,8449563661043385147557),(1607,9335097462319832539309),(1608,131957435777167),(1610,1400686561704026167),(1611,1720497661390233703),(1612,1720443784515035223),(1613,8892398122548000759940),(1614,4990064567963310287404147288637574),(1615,103366625956788304536084501),(1616,968358042658816132),(1617,1153060607592603709),(1618,1076479072627450006),(1619,1153060609606721724),(1620,9076811514592278274198),(1621,9445746396616225054880),(1622,11806208975238309740589),(1623,77380144799408472895103136),(1624,1139529467410686105),(1625,4612122914324513988633),(1627,2535452245765937192140834678652932),(1628,31133160660864922755940356),(1629,8892344075504718643407),(1630,1126026915805282482),(1631,83572547723273),(1632,986407079945846932),(1633,37783101291024319842279472),(1634,7707625168553337135426549930377257),(1635,1396163716931960851),(1636,15385147574503235821645),(1637,309519166071345247860969291820),(1638,77380144799411771631394976),(1639,1581108),(1640,1139534415213011140),(1641,118207768879236),(1642,2398346975800010866710),(1643,1040455223477985427),(1644,7220817623877866079342033702862884),(1645,102762421292389724458352660),(1646,3763487110841554223108),(1647,3505273228957730586668),(1648,563009331411771440),(1649,11363577188362718978073),(1650,8523368657785120546951),(1651,123709689569425),(1652,16980386007),(1653,1585320401457225760),(1654,1139543212446908631),(1655,119302783664152),(1656,210469454010749894714980565017),(1657,15436669071),(1658,37782510954693660795731988),(1660,8376914974006278891119924023509068),(1661,1720435537305329726),(1662,72544367761002403934355591),(1663,10330613552982870097937),(1664,122113313990051685577596960),(1665,767581162074636132973155598340),(1666,549495783079452719),(1667,11363649242107862130708),(1668,4990067043843388858156450749726888),(1669,1153060608667254963),(1670,8892371100950639181959),(1671,9445746397715736731808),(1673,9076870068535266394247),(1674,3763541157889266212870),(1675,11437445230550093045801),(1676,1720443784716410942),(1677,4612194981816908103728),(1678,1031446924644491461),(1679,37783101318059662709833774),(1681,30527590802285351592599560),(1682,15237433991081509568537),(1683,12618009843414642122777),(1684,116561924366485),(1685,13577366650333441073200),(1686,1040450275608510599),(1687,1040450275608535175),(1688,77380144857966264442429585),(1689,6896247072506069346548771553730581),(1690,3579060201954503745558),(1691,1013429226996031622),(1692,1013431426824708302),(1693,1842007985816510510),(1694,37782732275078052023017520),(1695,31131795439656287464644612),(1696,4612122914324849532953),(1697,1711436585126027349),(1698,27203708975708465048772612),(1699,26296534923593984560726041),(1700,1139537714687090857),(1701,4058720593213074628633),(1702,37782732329121247551463465),(1703,4612194981814492127285),(1704,14228693133),(1705,8560329705974398378119),(1706,13245325257006199382081),(1707,9298289548613519884462),(1708,1139528367697362984),(1709,11363649245956354228265),(1710,71335183677961896652873934),(1711,37783101291024319976538160),(1712,9298289548613520146631),(1713,569519521424225365397653946518),(1714,17531453733450004876681220),(1715,11437742481871408128025),(1716,1387177408666705956),(1717,1720442134777831503),(1718,1482816),(1719,210014103412795),(1720,7708108024709140403392294456311812),(1721,6198497868667530174489),(1722,11806425149670295044137),(1724,1842020078028251140),(1726,279807998710060282807547256836),(1727,1720443784716410974),(1728,11806479219254303899693),(1729,1153060609002676285),(1730,132506252402857),(1731,11806425149669824995345),(1732,30829748429675369062522886),(1733,222105711403052),(1734,116561924366483),(1735,7748489605220487460358429744832567),(1736,1612356293946564646),(1737,1860048775423967270),(1738,76170850062927867348992178),(1739,4501514517372033490985),(1741,609139043437913678975182946438),(1742,1012738319093439253095324467204),(1743,14094852772111974023247),(1744,123710025187532),(1745,9445746396616225063057),(1746,8301958174457740820620),(1747,14020088513049668362285),(1748,15101305038),(1749,30528513261094473681895444),(1750,72846340961463739788607638),(1751,69823915641898979055435910),(1752,115461750888668854173417566),(1754,4990047236500344315688310736748678),(1755,1720442135247331383),(1756,1540284404713578515),(1757,6287707926868578682323789244678148),(1758,15089675365617135403014),(1759,609139043696172602356328554694),(1761,56830784619348350871457587738250985476),(1762,11363649248705133256724),(1764,9445818463007429484711),(1765,1711436585125814331),(1770,11363487112520941248532),(1775,1783494178157273166),(1776,1711436585126035507),(1778,139105066926284),(1783,13577312604387119996969),(1786,6715299436706505596949),(1789,1819489987679658030),(1790,8264952076524132671509),(1791,11363649248705133297709),(1793,13577312601638340788271),(1796,1842018978516606982),(1797,1720442135448633391),(1799,83568588398613),(1809,3579060210200840953878),(1810,3579060210200840953881),(1811,93997672215712058747043860),(1819,1873531533537984534),(1820,1720480618959978551),(1821,6937351691901245574964989965533191),(1823,623994323909329235074583462020),(1824,1153060607929073880),(1830,619039843558363570424115511442),(1831,1657439573716639854),(1833,37782363340203724858834988),(1834,12987016787981905371153),(1835,37782510945686460199043127),(1838,1391626030229389320),(1840,1384472),(1841,1616854395545960510),(1842,1384502),(1845,28412966863738020437499911),(1850,1153060609606770876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15cc435805510d1 0x25bc382430b8ada 0x9ec0588d070fee 0xadc17a886310d2) (w 0x9ac432830b14b2 0x2e443782d71046 0xd0c16588430502 0x203c4368689199e)) (q (w 0xb5c6b940b985b2 0x11ec23a886310ca 0x13b4577426b8686 0x21a426480e31956) (w 0x2eac304886b00aa 0x1a246b9886318de 0x9ac16b88230616 0xb6405c880f10ce))) (q (q (w 0x9ee1a18ccf10da 0x9ac13d84cd10c9 0xb64436880f0d12 0x5ac40480b910ce) (w 0x9ae2708cf48173 0xbf4117803914cd 0x2ac059812f060a 0x18d45c68c751752)) (q (w 0x1034270826b0d1e 0x17e4097422f8952 0x4b213dc4e11752 0x604687412d89da) (w 0x193424b8448856f 0xf7c0a842f5893e 0xee42d5430b82aa 0x18c07d830a862b)))) (q (q (q (w 0x2dc40458b450272 0x3262031c3f700f2 0x1a242e3413991d6 0x15041b385a88617) (w 0xc5e2b485290f52 0xaa40a34353834e 0xee41da87a9055a 0x2fa21aacc370b52)) (q (w 0x321efc385071e 0x7e441c449799ae 0xc642b144bf8b8e 0x133652e85f28633) (w 0x1332268c02b0a59 0x69441c45178a2e 0x28342d4836f0a82 0x7e40e883870726))) (q (q (w 0x14a429b855d0ab6 0x239c09c87568a5b 0x16ae35583508273 0x2ac44fe8a710539) (w 0x178664c87ed0fce 0x171a2f9c169042d 0xe4c1d5830b0bea 0x20e401581f906de)) (q (w 0xc62326c53f0b1e 0xbe467143198382 0x24646fd81c68d1f 0x10dc54a88e0838f) (w 0x3d41b78399087e 0x17d401586a90756 0x4ac2df861b0a82 0x14a45db82c9059a))))) (q (q (q (q (w 0x108c1cc40f58ad2 0xe643af84828847 0x7fc211800d06da 0x186c07a85970b2a) (w 0x2edc2df876b09f6 0x3d608285690a52 0x15f446887630289 0x2f4c319849b14be)) (q (w 0x10fc21e84370b4e 0x12c1638483064a 0x3d40e98d531786 0xc042df84fb0c36) (w 0x15a42948bb7059a 0xb2441a8163020a 0x326443840f58c5a 0x18643e9841b11d6))) (q (q (w 0x18d43af86451702 0x15f42cb839903fe 0x186c07a8bbb190a 0x2edc2df876b0b5a) (w 0x20d46a085690a52 0x11c56e40f58592 0x1aa41d58403147a 0x14fc2a085f50ec6)) (q (w 0xb040ff890b0b2e 0x18b407a8291051e 0x16fc3b584fb0c36 0x14a45db82cd0256) (w 0x85a07ac2c90ad2 0x5a429f8541087e 0x194c3f7857d093e 0x1cac45e82e91702)))) (q (q (q (w 0x18d464c87ed0fca 0xc041a1847f100e 0x5166778863106a 0x2edc2d68a151931) (w 0x20d418085290ad2 0x203a174c4a90592 0xba44bf886f01ea 0x16b416680f5028a)) (q (w 0x21bc2948569176e 0x2e7c63340f58592 0x304c3f28c991026 0x23f415142e98602) (w 0x110c6a980a51026 0x35743ad841b0d52 0xba424f84a91022 0x61c16488350602))) (q (q (w 0xba629485410056 0x194428483c116e9 0x128c25588bd1246 0x17845c687e50fd6) (w 0x108e31a8c9909c2 0x108465e89c508cd 0x354c07c86a90522 0xba40b1842310ca)) (q (w 0x61c01581fb0402 0x177429f85411072 0x3d416682cf181e 0x172c2df886f0602) (w 0xb2441a852b0c36 0x15a42948bb70b5a 0xba61b6886281eb 0x28641b683b91775)))))) (q (q (q (q (q (w 0xee62b4852914ae 0x14a430d88e1001a 0xd0c27d8ae08847 0x109c0a2449b81ea) (w 0x14a45db85ad0592 0x13ec35d849b0ad2 0x516166886f0936 0x14a430d8d5711c1)) (q (w 0xb241a981fb03f2 0x1aac67e800c8d57 0x414241835303f2 0x13ec16482cd028a) (w 0x3d42b48529176e 0x16a441c41458936 0x141c609877c8b53 0x12dc5658e3e8d57))) (q (q (w 0x354c07c800d0522 0x14a45db814508e2 0x51624d80f50ad2 0x12de44b8d4110f1) (w 0x58c35dc63514c5 0x203c25b86b910de 0x171c631823f010e 0x126c5db847908e2)) (q (w 0x13ec1c98b4b0776 0x15f407a85290ad2 0x1ea40cf801f1776 0xb2441a814506d6) (w 0x14a430d83931b36 0x51400380f50ad2 0x14a46488bb6847f 0xf4c20044b78ad2)))) (q (q (q (w 0x100425b80868803 0x13ec2b48529176e 0x21bc6a082e8896f 0x14a411f8a0d101e) (w 0x20d40a280f50ad2 0x103443242e98592 0x195c3ec892f085a 0x11e443788630952)) (q (w 0x1aa42a0857d05d2 0x8fc5068a1906ba 0x15a429482c9106a 0x1c004849b01ea) (w 0x302c33340f5828a 0x1efc49185ab05ee 0x57455041458bae 0x12dc35c8adf028a))) (q (q (w 0x8c00f8a65028b 0x2eec3d4857d0b42 0xe2c1a18bb70b5a 0x15a407a82cd0592) (w 0x9f40a2423f8a52 0x942a08a3b0afa 0x108411f86a90042 0x11b41c5862d0c1e)) (q (w 0xb141c98ca507ba 0x186c2b08c59039e 0x3d41a18bb70b5a 0x14a46a982c9059a) (w 0x167c5c940258ad2 0xe044cf81f91072 0x15a42948bb7004a 0x219416482cd01ea))))) (q (q (q (q (w 0x9616480f50792 0x21b20a2c2c51949 0x210c1678843004a 0x238452b800c804b) (w 0x7e441c86590cbe 0x354c20c8bed0b8e 0xb24166847114b2 0x8fe30d85290ad2)) (q (w 0x3d4174c3c910c9 0x94167823f0592 0x3d42b48529176e 0xb3418c40259086) (w 0x210c07a80250cf6 0xb344d48968804b 0x108465e40f58592 0x14a46a986a90522))) (q (q (w 0x94429423f8ad2 0x11a2012c8430596 0x1c6cd4319858a 0x283410d81a70726) (w 0x14a430d8bbb0f52 0x11d4433449b8ad2 0xa8c4898650896f 0x20fc18085a18c6a)) (q (w 0x16ae41a885f10f2 0x168618080b10b41 0x21bc2ebc85310c6 0x2342874707906a) (w 0x298c3ef815d0dd2 0x1a8412d86350ca2 0xebc0118707101a 0x21bc2d58529141a)))) (q (q (q (w 0x86c0d38c5b003e 0x2eec2be87a9030e 0xb242b482cf106a 0x20842d08824811b) (w 0xb3c437808d100e 0x61c2be88350596 0x2eec10d81a718b6 0x20ca046c7a90592)) (q (w 0x219c1d7c67d08ea 0xe045dd859f0732 0x2c4261408d811a 0x216440a88730ffa) (w 0x21c0a284751052 0x299462c8ae907c2 0x2342b0855b039e 0x86c0d38c5b003e))) (q (q (w 0x2eec3d481870046 0xb2441a85290c36 0x2362b482cf0596 0x5165228ca90d19) (w 0x191a10dc36b0731 0x186441c81fb17e2 0x341b78421076a 0xb040a285a70436)) (q (w 0xb241658d53181e 0xe042ae80ff011a 0x14a42b4861b0ab6 0x267c4554145896e) (w 0x150441c823f03f2 0x130e16485690a52 0x130c1da8c890731 0x3fc0a284b7194a))))))) (q (q (q (q (q (q (w 0x210c012861b011a 0x10940048e3e811b 0xe5c0a2c4230c32 0x171c6ab8bc30582) (w 0x7e40fd899f0c52 0x14a430d867d0b52 0x130e60782c90ad2 0x168643e83c90d19)) (q (w 0x38fa261c3b50985 0x355c5e183930846 0x7e40fd899f0b8e 0x130c2a088390056) (w 0x303c29485a10cfa 0xb241658569059e 0x15f42fd8b808847 0x2ac43ee8541053e))) (q (q (w 0x1e943b08987030e 0xc04058840d0862 0x1686164849a8987 0x16ae1e4867d10f9) (w 0x16a40fd86470289 0xb041c38393072e 0x108c2ae855b03a6 0xb3c60785ab0b42)) (q (w 0xb242b485290c36 0x191c1608618828b 0x16a400481fb084a 0x126c1c9839706de) (w 0x156c164847b1a6e 0x186c2b4855d03a6 0x2a7465e44238a52 0xe4c1cb84370b52)))) (q (q (q (w 0x14a430d83410936 0x1a3416084830ad2 0xb2416581450846 0x15a42ae81d30ab6) (w 0x32f21a0c5290c36 0x246ab84250582 0xe5c2d48e3f03f6 0x158462c81cf0726)) (q (w 0xb242b485290c36 0xed42d4442388f6 0x108c4cf81f91072 0xb242b485290936) (w 0x16a41da849a8847 0x14a44cf81f91072 0x10dc30c449b8ad2 0x7ec2618d5710e6))) (q (q (w 0xe4c50685a906ba 0x158462c81cf0582 0x108c42c88150936 0x15a4294861b0682) (w 0x20d4165886f028a 0x210c012808d0592 0x210c167808d10ca 0x218c002887c828b)) (q (w 0x51416782e8839f 0x23642182c9011a 0x1ec42b18a8901e9 0x15a4294867b0b26) (w 0x16fc2f9840281eb 0x163c2f785410692 0x74c3d541458a52 0x7fc6d6828f022e))))) (q (q (q (q (w 0x18b40a241178ed6 0xdb45df81170b2e 0xd9c21f843d086e 0x15a407a85290c36) (w 0x45e23d82c90596 0x5a40998b8b12e5 0x1f7c3958b850ffa 0x8c013801f1702)) (q (w 0x1ea42a1857d0b2e 0xc0431a81171776 0x11ec4148859102a 0xb2c1648835059e) (w 0x45e07a886f0a52 0x2ac415182cf1bf9 0xc0431a8b810fbe 0x51641a885910e6))) (q (q (w 0x55c1cc83db0195 0x32e28a850d097a 0xcf4065816d0265 0x8c01381ff028a) (w 0x32142be8597030e 0x186c5dd87a90a86 0x15a43b582cb0592 0x45c07a886f0a52)) (q (w 0x15042688348804f 0x5b416481328197 0x16546948d5101ea 0xb2434380cb0b2e) (w 0x32f2099c5290ad2 0x4f20a2c645091e 0x514212878f05d6 0x2405081330a2a)))) (q (q (q (w 0x7fc694836f051e 0x354406585970b2a 0xb2430d84750d0e 0x219c29485690ed6) (w 0x261658117004e 0x8fc07c89c51575 0x165c29f85410056 0x9e294856903f6)) (q (w 0x7fc2ca828f0f05 0x186c04c80271072 0x14a42b4876b0592 0x25b2013c00901ea) (w 0x32e322878f0926 0x56c0068a570141 0xe641eb83db0262 0x1cac5c287fd0196))) (q (q (w 0x156c31187df058a 0x17741478b810aba 0x7fc19e857d0b2a 0x20a4294876b1072) (w 0xb2441a88590602 0x110c47e895c8197 0xe642ae841b0b5a 0x340e98bc30706)) (q (w 0x130c439836715f6 0x15041ae81870056 0x32c10085970a7e 0x21f431a8c0f0c36) (w 0xc042948815004e 0xb3c07a886f10b2 0xb2441a82cb0ad2 0x1862065c0091756)))))) (q (q (q (q (q (w 0xa74439827f0872 0x15041ae81870986 0x7ec2cb8aa70a7e 0x127c4e187df1562) (w 0x18a08bc86f0602 0xa3c0a2839902d2 0x7fc19e85950bd6 0x2e143fe81171072)) (q (w 0x127c4e187df0e56 0xc04013887d0196 0x2eac40a882910b2 0x21bc00482cf181e) (w 0xb2c046876b01ea 0x20d42b485290c36 0xb3401288430592 0xfa44dd40099086))) (q (q (w 0x9e5cb88a6804b 0x2da2031c0d10891 0xbd2046c25d0f8a 0x22a43eb8985014a) (w 0xfec29140cb831e 0x1194309838e81eb 0x45e1c084ef1272 0x4c631b84db1185)) (q (w 0x4ce16782cb1019 0x208a09ecbd91045 0x4f443441579cca 0x17c40048e65127e) (w 0x339c291413d9086 0xebc370850f02fe 0x214c43289f708ea 0x63c33e84fb04a2)))) (q (q (q (w 0x74e058886282b7 0xf2441a82cb02b6 0x11d444d415b859e 0xf2433e815b10fe) (w 0x244078823059e 0x21bc42182cf1cca 0x56e42182c9027a 0x56c01a857510c9)) (q (w 0x3994004813d10de 0x63c4ba8552827b 0x56c24f875882b7 0x4f609e886c847f) (w 0x12cc5ee80f9150d 0xa3e238841909aa 0xb064378bd910d1 0x21b4429883505d2))) (q (q (w 0x210c16482cb059e 0xbae73288230012 0xd3c569803303d5 0x63c39186e1157a) (w 0x1354337403384b6 0xcf627b846c85eb 0x117c5418b7f00e5 0x218c0c88bdf00a2)) (q (w 0x58c4dc818f04b6 0x341c2c082850683 0x15140198975130a 0x21b442182c9106a) (w 0x24434863d02c6 0x20d40e98e651046 0x18f449f88430592 0xce42182eb051e))))) (q (q (q (q (w 0x1f1a0e9c2c110a5 0x74a0f3c1e70bf2 0xb2441a886d0012 0x208c42182cb0066) (w 0x19441a40339cca 0xa3e004886883a7 0xa0c17c83291251 0x22a445e8a1e8583)) (q (w 0x4f443342eb8afe 0x25445c240338066 0x16b4698413d8162 0x15f42c588fd0fee) (w 0x63c2eb82a3027a 0xc044118865051e 0xba442980b110de 0x186c63782cf10c6))) (q (q (w 0x219c34382c9106a 0xb3416580330ada 0xcc2b688671832 0x4f642182cf101e) (w 0x215a147c49d13dd 0x4e66a080b10272 0x4f430d802d0631 0x184c19e43199086)) (q (w 0xe040408bb7058a 0x210c225861b0b7e 0xb1609e80330ada 0x2a3428386011339) (w 0x19942aa8210867b 0x12540168dad0b36 0x15b430686150c26 0x210c07f813d0066)))) (q (q (q (w 0x2d3c39887f68423 0x18441cc8325075a 0x166c18986650c82 0xd2607f80b11b5a) (w 0x102c1cc85990f65 0xb424a86210c1e 0x1364108876b0692 0x58c058849f067a)) (q (w 0x21a4411818f101e 0x3034238885310c6 0x20d416782cb1cca 0xcc2b688430592) (w 0x846162813d0012 0x1854204845b0969 0x1dcc46a876b0b82 0x30342b6886f0422))) (q (q (w 0x21ba108c8430066 0xb3c16482c585d2 0x218a108c8430422 0x219423888531a82) (w 0x8441658c0d027a 0xcc42182c9106a 0xba642182cf101e 0x367c228803919b9)) (q (w 0x1d943f284e10232 0x1c0460980ab0166 0xc0447f84a9081a 0x201c40b8133031e) (w 0x20d409e80090a8a 0xb3c6068e650592 0xba410888430066 0x1df43f281e28073)))))))) (q (q (q (q (q (q (q (w 0x2b41bc845e8233 0x35a4151899b12be 0x2314251811912ea 0x31cc50b889d129e) (w 0x138431a830102c6 0xa3a099c835031e 0x35a46ad87ad0c02 0x2274462811912ea)) (q (w 0x253c0c781330bc2 0xc040b18a170946 0x46627088350c6a 0x242a2885310d2) (w 0x84417480390b96 0x4f442182c90596 0x2f7201cc1570066 0xe04204413392e6))) (q (q (w 0x2ad401c41e38b7e 0x35040e942118066 0x1764732880f1046 0xa3e108813d0012) (w 0x127c00685e300d5 0x270c14888cd0fee 0x1c8c3ef8c57170a 0xa2c4ba8ab1064a)) (q (w 0x13642ce80a50546 0x32245fc83991346 0xc040c780ff1b5a 0x339441a88230102) (w 0x11c416482cd0632 0x219443181630832 0x2430d880f10d2 0x210c09e80330ada)))) (q (q (q (w 0xb3c14782110072 0x19ec437406b9086 0x1ac01cc0330072 0x399408c882280d7) (w 0x151414a88690c7a 0xcc09e85cb0012 0x2601c806b0422 0x24019cadb1069)) (q (w 0x31744a288a28013 0x1b2471d8b3c8073 0x12b425288b51166 0x22c454b86fd0e0a) (w 0xc0420680df0162 0x3232035c00510de 0x14fc2a080a1118e 0x17042ee81ff061e))) (q (q (w 0x206294861b176a 0x19d208cc25b1a55 0x267c2e389ab0726 0x19f4600413d8a52) (w 0xa3e2678da28423 0x14e2148c6891819 0xb260c78d0717ea 0x1102174cae31811)) (q (w 0x47218cc41908e2 0x58c5d186f30656 0x6e44918327023b 0x6e60b18729082e) (w 0x1b219ec3271791 0x2bea036c34b044a 0x33c006434992e2 0x363a067c2f50966))))) (q (q (q (q (w 0x27343e981ad11d6 0x127c1bcc6351386 0xf26196851e875b 0xa8401bc03701cd) (w 0x2a8c5588c3f1482 0x1d32073c281065a 0x34cc47343db85fe 0x1f94180891b1c46)) (q (w 0x12a42068c2d1cae 0x2a8c4598dc287d3 0x30fa201c7df0fa6 0x136406a8677140a) (w 0x105e196846308d2 0x30fa073c0e70fd9 0x270c3ef8aa3006e 0x108e180832d135e))) (q (q (w 0xa0415d80370571 0x3540d68274806f 0x19da21bcc3f1482 0x39e55d84d901ce) (w 0x186c26685131509 0x15a429480090562 0x2b3c16e4439981e 0x19f426387af181e)) (q (w 0x11ec5d580090562 0xab46d28e3e887b 0x2eec2a08d51034a 0x342221fc5690a52) (w 0x8f421f835503f2 0x14a400482b10c36 0x2ef42e843558ad2 0x3312214c8bd0852)))) (q (q (q (w 0x96c19688db0b6e 0xafa231c8bd087f 0x22236c2bb098a 0x76a247ca4f186a) (w 0x24a42c641db8502 0x27d43d381f3048a 0x121c1d483cb0df2 0x270c32889430ce6)) (q (w 0x7ce0ed87df0fda 0x28b2243c6b90695 0x25043f681db05ee 0x136414c86330c82) (w 0x133c655851d0a46 0x303c3d8817b1046 0x24240867d0caa 0xa0431a81f28533))) (q (q (w 0x122c35341f38602 0x122e1e587ad13ea 0x21bc004854503e5 0x203c24788670532) (w 0x2eac41644939cc2 0x203c43384810926 0x328455d44819cc2 0x203c24086548927)) (q (w 0x16d40d98c7e8903 0x25d44a18db71482 0x1f7c3f6808f116a 0x76c66a87210e46) (w 0xa0431a825b16a2 0x85a24dc3010a3e 0x14a42b4854102f6 0x2c5c2be849f1056)))))) (q (q (q (q (q (w 0xc0431a8b810ca6 0x85e43782d5106a 0x290414e8e0b1771 0x2a8c55888eb187e) (w 0x126c10b87df0fa6 0xa04180851f014a 0x151431a82d5106a 0xa6443784810012)) (q (w 0x293c407848f10ce 0x85e52788531cc2 0x2f7405e80f30019 0x32da05ec4190cde) (w 0x2aea079c29d060a 0x2c8a14cc49301da 0x124e1c0848181e2 0x12761c084f718ed))) (q (q (w 0xac430d85c50279 0xd4a25ac5690012 0xfdc36244bd83f2 0x133620d8cc08987) (w 0x15fc563853105d5 0x5bc02d42eb917a 0x134664e8bc480b7 0x134210ac2150b1d)) (q (w 0xac430d85290ad2 0x21a410b8e610012 0x7ca268c80f00b6 0x143e41a850d865a) (w 0x84c13e82d50255 0x28f403a808b046a 0x14a42b48bc5193a 0x398400482b10c36)))) (q (q (q (w 0x5bc5d98343042e 0x22e40784d110d2 0x1174095c5dd0d19 0x186c3d4854106de) (w 0x14a45d9834309f6 0x84e10b8bc50ad2 0xc0414e830d0df9 0x240d088350502)) (q (w 0x9f60c382171766 0x9f414ec2d5034d 0x9f63248e610426 0x365214ece610539) (w 0x6841498d5d084a 0xac414e81fb0b46 0x2c2b485290012 0x1ea20fdc3950726))) (q (q (w 0x9f40fd829d88c2 0x24158861b193a 0x14a440786491cc2 0x7ee10b8bc50ad2) (w 0x14a42b48bc5037e 0x398400482b10c36 0x66c3ff427d842e 0x24045827d1056)) (q (w 0x22e5d982171cc2 0x2eec2a0802b03f5 0x2f142b485290bbe 0x2f141e98b4b042e) (w 0x22c43485290ad2 0x22e432821709f6 0x21b20cdc32d0011 0x398441141fb97b2))))) (q (q (q (q (w 0x20d40458bd904fb 0xc365d9880f05aa 0x1b222ec4a910c5 0x26bc0f987ed0e56) (w 0x242a28301185a 0x21940458bb3042e 0x203c32a848f061a 0x22e2bf882a80db)) (q (w 0xcb44e48c0f0936 0x13ec14c84d90d1a 0x247308343042e 0x11e45d983010c92) (w 0x57402f430d80da 0x1ea2230c06d08f2 0x1ffc0918021003e 0x11843f88bd9018a))) (q (q (w 0x398423c80f1061a 0x85c0b2815d00da 0x241441a880f1766 0xb540f98834803f) (w 0x7c40d882d065a 0x2ecc73080090a8a 0x242a2850e803f 0xc36730882d1766)) (q (w 0x303c24d808b14bd 0xc04346832d0c6a 0x13ec16a8835061a 0x19240048e610686) (w 0x1b423c8bb3042e 0xeb200fc80f003e 0x2ec051813f0c2a 0x16c044800d029e)))) (q (q (q (w 0x17c1fe806f1576 0x11e455b80f10732 0x6b440387f103c6 0x186c2a289af03e6) (w 0xa042b685cb00da 0x90c1a6816502ba 0x20d418082170696 0x2ecc00f848f120a)) (q (w 0x122a02fc0091cc2 0x19cc6ff839b045a 0x23ac4ba83991146 0x1c8439181e3156e) (w 0x7cc02f81ad100e 0xa041808635135e 0x39842a28905106a 0x1b45d982170012))) (q (q (w 0x7c247856d0b96 0x12a46ae882480bf 0x303c55b83790bba 0x20ac0f18529178a) (w 0xc044d781f3035a 0x11e416a88350502 0x24730861b0a8a 0x172c0368bb3042e)) (q (w 0x17c00f848f0ada 0xd443a401f901e 0x25fc633886480bf 0x1c0ae894709c2) (w 0x15a41c789ab0442 0x186c12d88690a52 0xcb473083430562 0x203c10b8bb30012))))))) (q (q (q (q (q (q (w 0x1b61ec83dd0b5a 0x1f54044c4790901 0x5740b786b9128e 0x2ecc19683430442) (w 0xe3c2d6880f042e 0x186c00482b10a52 0x3984415856907b2 0x1bbc52d406d80da)) (q (w 0x224441408b8486 0x8840ae894709c2 0xe3c4d580410116 0x223c29485691216) (w 0xf641e9806d105a 0x186c2d685bf07c2 0xcb473083430562 0x203c10b8bb30012))) (q (q (w 0x11e423f89be8083 0x17e002805e80db 0x1b402f849310fd 0x39840208bc51122) (w 0x1064078217003e 0x1b62d3841918e1 0x167c044c7b1097d 0xb54036839910f6)) (q (w 0x203c00f8e6108f2 0x2f142b485290082 0x1fe2036c21710d2 0xeac395805b051a) (w 0x167c67d8bbb0fda 0x7c43788711ab2 0x16b44078bb3065a 0x15a46da8217178a)))) (q (q (q (w 0xac40208e610a52 0x28e1dd861b0012 0xe6405182d51841 0x186c0368db5000e) (w 0x203c73080090562 0x21a42b485290082 0x14a416a808880db 0x1b6443740898ad2)) (q (w 0x2ee036801f0147 0x39a09fc59f0111 0xdac2a08cd3030e 0x4fc346848d0bba) (w 0xcb41a184fb1cc2 0x16b42948bb30012 0x303c2258217178a 0x203c16a883508f2))) (q (q (w 0x1b405d83990ad2 0x2adc020c04110d2 0x17c43f406d901e 0x7c730889100da) (w 0x7f41498cbc80bf 0x19041c585c70836 0xe5c00482b10f62 0x1b62b48529072a)) (q (w 0x1cac146805b1009 0x33ec2f180230fda 0x2214417868d0426 0x13ec60782d500da) (w 0x2ecc196801f0686 0x2f142d68395101e 0x36d4003800b042e 0xe5c02f85290ad2))))) (q (q (q (q (w 0x241588e610082 0x1a444a340238c36 0x16c0ae807a80b7 0x316420080470116) (w 0x35641b78bbb0b26 0x1c011847f10de 0xac430d8db515ae 0xcb400f8e6109f6)) (q (w 0xe5c4078bb30012 0x15a42948041072a 0x85c02f8bc50b5a 0x2f436682928047) (w 0x29142e3865f03fa 0xe5c30d87b10112 0x2f142948041072a 0x398400482b1042e))) (q (q (w 0x11e4607856905aa 0x16e02f880f0046 0xac354809506dd 0x1a342ee85411776) (w 0x107c60783df00b6 0x15a45e2802308f2 0x1041ca805f0a52 0x24158861b101e)) (q (w 0xd0c10b84fb1cc2 0x7c43740239766 0x1043d8886c8083 0x2ac0598dba80b7) (w 0x1b7c4ba88b51a0e 0x7ac17f82f90dc2 0x218c12d818f1a46 0x13c140805b1046)))) (q (q (q (w 0x59c16a8123106a 0x247308bb301e2 0x17e0208cb10046 0x22b44a085f719b1) (w 0x1c0c47587931322 0x18fc68384d90dfa 0xa64140818f0582 0xcb406380c5106a)) (q (w 0x85c02f80a50012 0x16c5d9825b0046 0x10202dce611046 0x17e02d88651332) (w 0x16c02f803510c9 0x8c2958e610082 0x21bc4cc897f0047 0x203c00f802308fe))) (q (q (w 0xccc2548be4803f 0x181c3c288550fa6 0x37c31a85b309c2 0x1063c3811c8047) (w 0x16e5518d7d08d9 0x22f415d8e0b04dd 0x1c8439188b511d6 0x17e19686350696)) (q (w 0x2a8c036c98d1ae1 0x1db439087d30d82 0xcb406f8bd10d3a 0xcb413d407b881a) (w 0x181c01e408982c6 0x106c3aa855a807b 0x22e22184490c26 0x216c42f82eb10c1)))))) (q (q (q (q (q (w 0x37c6938d350eca 0x15b431588e3174a 0xb441ec8867176e 0xabc1c3836d05ee) (w 0x185c30984190892 0x3458380d31492 0xb4c00f800906ea 0x2c5c43040bb8186)) (q (w 0x2f8c45e885b10be 0x37c27084510eca 0x21ba05ec82300ca 0x20a4443888b09d2) (w 0x18ac47180bd10b2 0x26ac17b82d10ada 0x102c3098daf055e 0x2c1c0698a490c2e))) (q (q (w 0x7c00482b10c36 0x30c00680bb05a6 0x11445f188528177 0x2f603280df09c2) (w 0xe7c3ea80df11dd 0x219c05e8821104e 0x7c158840b0832 0x24168856905a6)) (q (w 0x2f40688b86817b 0x3162b480bb000e 0xdc41db8a3d0109 0x2e1c224808b0c26) (w 0x1ff400380d102d2 0x216406f832d0856 0x7c004882910fa 0x186c16880bb05a6)))) (q (q (q (w 0x16cc4374085818a 0x2e9401a808b90a6 0xb4c00f8009010a 0x21605d8d2f05a2) (w 0x32f42a086590255 0x300422182a7055a 0x3432063c52905a2 0x2de2073c5bf0b4e)) (q (w 0x1ea208ec6170876 0x19a2091c449055a 0x7fc3468311023a 0x39c091843b043a) (w 0x31c30786170836 0x14a4549890b03a2 0x31460082d1010a 0x169c09140858176))) (q (q (w 0x44c4b08822818b 0x6ac107815d010e 0x31e06f82af028e 0x31c18787fb0d19) (w 0x10c023861b1802 0xedc1d58613009a 0x185c21d82d10732 0x1db43658035000e)) (q (w 0x3144338ba517a2 0x2ec1c283830836 0xb4c205808506ea 0x18c05e801f0012) (w 0xab418b40439606 0x18a420d81f90886 0xb0c1c1804d0b4e 0x48c5d580c30a52))))) (q (q (q (q (w 0x30ea031c5690422 0x31645498c1707a6 0x14a42b482c300c6 0x10c5d580c30c36) (w 0x1cac243880280c7 0x214c6db832d0fda 0x21c0d582af05ee 0x2bdc2d68c6303f2)) (q (w 0x3164023804d0aba 0x2430d862b147a 0x27e400382d1003e 0xdc41c983ab076e) (w 0x2e1c22486170c26 0x18d40318bab01a2 0x414168843d10de 0x1c02182d3003e))) (q (q (w 0x18ac6114047906a 0xf3c1e883d30ab6 0x347c4fa404d8c36 0x297c3e78db70752) (w 0x1c8c4758955117a 0xd34505833d0e42 0x146a042c32d0c6a 0x88c042815d09e6)) (q (w 0x37c1df82f7061e 0x21bc00f80090a8a 0x21fc2748882810b 0xb4c0048085104e) (w 0x214c17b886f1756 0xda41578399009a 0x185c309841b0832 0x3458380d31492)))) (q (q (q (w 0x10f403180c3008e 0xb4c00f810505a2 0x17a021c8350086 0x2e9443e404784b6) (w 0x7fc1528144809b 0x17042ee8ad11aba 0x17e2b385290ada 0xe0409784d918ed)) (q (w 0x19441783990c6a 0x58c196803d009a 0xa6a031c009003e 0x1fd422283f700f2) (w 0x2edc0ae81610c26 0xe6403285bf007a 0xb4c00f80631042 0x3201ec56d0012))) (q (q (w 0x184c52e8d13168a 0xfdc03c829b088a 0xac40ae815f0ffa 0x8c2031c5bf10b2) (w 0x14dc1e781f9062a 0x1112042c5bf0ab6 0x184c1578b870056 0x282c17b80850c2a)) (q (w 0x2164437839900c6 0x132424f855f007a 0xac4169801f05a2 0xf630d856d0012) (w 0x219c5e285bf00bd 0xf62648c0d007a 0x219c42980df0111 0x127400f8009009a))))))))) (q (q (q (q (q (q (q (w 0x134c01e8ae10732 0xb4426a80d10982 0xb4c021849f0992 0x112c4e8403d906a) (w 0x2744433404390ce 0xb4c2b4844b106a 0x10202fc01f106a 0x1f4419e8303119e)) (q (w 0x218c0b1800510de 0x37c429886910da 0x17c026882310ce 0x20d4169801f0012) (w 0x2d7a020c569007a 0x1b8202fc98d05da 0x100c6e5406388c6 0x2cf2042c4c50a22))) (q (q (w 0x22f459b88b31a86 0x2a408886c30d82 0x62c0f481b3010a 0x21606f805f081a) (w 0x24841818a0308d9 0x21bc02f832d1686 0x21b4431825b000a 0xf406f885310d2)) (q (w 0x21e2b48009003e 0x1f7a044ca8b08d9 0x338446d830300b6 0x96c1968b43087e) (w 0x1f7c3748b5e80b7 0x24552843f00b6 0x96c4318869003e 0x5b4523405b90da)))) (q (q (q (w 0x268430789390732 0x21bc1d7867d063e 0x3d202dc86500b6 0x5fc40f40bb82fe) (w 0x30e1fd8be6817b 0x21c429856900b5 0x208c0208835007a 0x38fa020c83505a6)) (q (w 0x21e294852d037e 0x218a062c04117d5 0x73c42988651c4a 0xf4004801f018a) (w 0x2d7c181846c818b 0x283c501804710d2 0x248427384e5047a 0x96c06f878506ea))) (q (q (w 0x2194431832d00f6 0x844437885310da 0xf430d8823018a 0x2415882d3003e) (w 0x219a023c8350082 0x208c00f806500b6 0x86c3d4405b85a6 0x5741aa4065834a)) (q (w 0x96c6ba834f05ee 0xbc2062c009065a 0xafc53a80d50186 0x31a429b81ad046e) (w 0x283c27886730b5a 0x1c8439288b511d6 0x18d41968da9018a 0x2fac08b8c1b047a))))) (q (q (q (q (w 0x21b4437861b020a 0x214c02d85291046 0xac4169801f0896 0xf402080470012) (w 0x16d462440c3906a 0x214a062cb7f1592 0x11c225803d00b6 0x2c445044047906a)) (q (w 0x138c5798b3b079a 0x251c45a83351246 0x16b439087250e52 0x96c5e28aed1376) (w 0x218c433832d02c6 0x7c429882310da 0xe3c652405b8012 0x16c02340c78702))) (q (q (w 0x10460080c30cfa 0xb4401e883505a6 0x8c4334041906a 0x8e41a886f009a) (w 0x8a023c3cb0235 0x1ec45d5803d0086 0xb4c00f856d05a2 0x8e00488350082)) (q (w 0x177456881a518cd 0x10e26c8c0d178a 0x3540a5842b0ff9 0x17a42f58d510042) (w 0x1942a087a918aa 0x2642948c67034a 0x2164196882909b2 0xb4400f8bab0086)))) (q (q (q (w 0x24169861b0ada 0xaa40a44043981a 0x12341d98ad1055a 0xe6463385950776) (w 0x1b406a8c8900ca 0x1cac55186cb117a 0x21644a187ed0fca 0x2eac43788731052)) (q (w 0x7c30d82d10f62 0x10c04c800905a6 0x2aec06a8b12809b 0x1fb455186cb0292) (w 0xcb40b18677128e 0x21845fd8c7480cb 0xecc6a8806510aa 0x27ac417406586de))) (q (q (w 0xaa40328821104a 0x2eec56881a5055a 0x1345e285ad0bba 0x7c16887b10086) (w 0x10e0048c0d05a6 0x177456882ad0101 0x10c2b68c0d178a 0x10401e88350046)) (q (w 0x2a4c4e08080809b 0x20a442c807b06ea 0x21bc026887d10e6 0x303401185290086) (w 0x15b41688bab0f62 0x24169803d0082 0x502011c835003e 0x7fc0508da902da)))))) (q (q (q (q (q (w 0x159c30d85bf0b82 0x7c08284831382 0x20d429485690046 0x186c28b8438807b) (w 0x15a429480090562 0x326c3d440418d0e 0xf400382a90a82 0x186c1698041193a)) (q (w 0x14a441a80090562 0x7c08284830ad2 0x14a414e403d8046 0x358411e40418ad2) (w 0x109402082a5197a 0x32740058087072a 0xac42b4852905a6 0x19aa021c61b0012))) (q (q (w 0x288c2cf84cb0552 0x199c2e28de4809b 0x19747264065925a 0xa9415480650976) (w 0x1341b787a91776 0x2c0038043191e 0x14a400482b1193a 0x2e16985690c36)) (q (w 0x14b40b684cf1509 0x414241862d0016 0x15a41698023003e 0x186c41a80090562) (w 0x2e01184b7007a 0x2bcc1e68b3b14cd 0x2a8c3658b591232 0x8a01ec32d0e56)))) (q (q (q (w 0x1f041e14043896e 0x1d0419e88cf0eda 0x103406f8e09021a 0x24a026c05104b6) (w 0x1b443b28289024e 0x377c3768b3d1506 0x103406f84ad094a 0x2b140ee86ae80cb)) (q (w 0x192036c7c71586 0x4646f783c51b96 0x1d943b488bd0f76 0x1b425684a5167a) (w 0x17c0428051009a 0x37c2bf825b00c6 0x2bcc358404d881a 0x36dc3f087ed1546))) (q (q (w 0x17e1968635081a 0x337c017822303a9 0x1c840fa8aab1a2a 0x1c2c45a88bd1992) (w 0x16b420481ad057e 0xcb431a82b10a8a 0x18e1ba84e509ce 0x36dc02f87790fd9)) (q (w 0x13e202fc07b00c6 0x18e256835f0ab2 0x372c7058da712bd 0x18d419684e709ca) (w 0x2a8c45e8b370fda 0x1344118d670e16 0x7c46c886d154a 0x17a026c5450012))))) (q (q (q (q (w 0xb4c4118635065a 0x236402685cb0ada 0x7c00480df106a 0x21a4051886510a6) (w 0x27c443180430016 0x2e41a82d10046 0x219404581c10069 0x2c004886308e2)) (q (w 0x2e4436870d003e 0x274400f40358046 0x25aa021c00b106a 0x2f142b389030b82) (w 0x19ec16980430a52 0x20d4002886d0ada 0x1fb2026c0350016 0x282c3398303007a))) (q (q (w 0x2202fc32d0c6a 0x2c01a801f1c4a 0x2f142d6805e80cb 0x2425480431046) (w 0x134437801f02c6 0xb4c032800b006a 0xd605c8853106a 0x16cc026cd6d1069)) (q (w 0x17e004801f0016 0x19b41e68b3b0fc5 0x2b8c4dd8725066a 0x1e02032c1630df2) (w 0x2c441f58585188e 0x1d8439589ba80db 0x1b437c806515c6 0x214c0b1825b124a)))) (q (q (q (w 0x7c01a8823199e 0x2f142d6852b0012 0x17c005870d0086 0xe64598804080cb) (w 0x1440d989ab07b2 0x24158861b005e 0x10c5e285690a52 0x121402f870d1046)) (q (w 0x2c00f86e100ca 0x120c1c2812880db 0x2a4057856e80f7 0x1072042c2630103) (w 0x1c6c4cd83070656 0x6bc12481e4810f 0x117c06b8be10e32 0x2db4004408b810e))) (q (q (w 0x14c00e40938b5a 0x21c35a80670116 0x31440c3838d1caa 0x15041ae8093010e) (w 0x194c2be85871776 0x1d744c387dd1a86 0x1df43f2806d010a 0xd439186c30dc2)) (q (w 0x14a42958009003e 0x2c0218bc50ad2 0xe3402f870d1046 0x760328637081e) (w 0x22f41d18bbd1a85 0x2c032801d1236 0x7602f870d0086 0xac4017807b1355))))))) (q (q (q (q (q (q (w 0x252a017c4fb020a 0x266c04383070656 0x242a032c71b0a22 0xb7c0ff823b00f6) (w 0x2bc0178c5100ca 0x10b421986010822 0x15041ae802b0342 0x186c2be85871776)) (q (w 0x26c27d8835020a 0x15a42948009003e 0x10a448d8823178a 0xd402f870d0086) (w 0x22f451f80230016 0x1df42718504805f 0xd400e83e7005e 0x17c0f784a90016))) (q (q (w 0x16a00ec00b0046 0x2c27d8043199e 0x21bc00280350b96 0x214a00ec01d084e) (w 0x1dec0e4402f9a96 0x214c4aa816313c2 0xbe06f84e1005e 0x24017801d03dd)) (q (w 0x2c01a8023003e 0x2e41a82d3199e 0x16fc27b85bd176d 0x28844bb8399107a) (w 0x22ec52880d505ee 0x19ec42981630336 0x186c2e5856d0172 0x7bc058809b0502)))) (q (q (q (w 0x7c082829500d2 0x11d443380090016 0x97c0f08114803b 0x1c444f489750d92) (w 0x10dc0d680238e16 0x2c40a1828104ea 0x22ec06d80d701aa 0x36244ea402f865a)) (q (w 0x2bdc3f682231546 0x135c33389810386 0xbc016883d0732 0x186c2a28bff03b2) (w 0x2c40a1809b0562 0x22ec06d82f905ee 0xa040b18cf11442 0x219c00e886d065a))) (q (q (w 0x1a40f7885308ea 0x7c082800b052a 0x64422f402f8012 0x208c434825b13ca) (w 0x2400585710ad2 0x21a201ac1ef003e 0x26c411805b0682 0x22ec06b886d0162)) (q (w 0x219c4298163065a 0x2400f81ef0016 0xd4316802e8087 0x33c445d80d701b6) (w 0xa044298163065a 0x2c14a806903de 0x21b4004801f020a 0xbe23a8867003a))))) (q (q (q (q (w 0x12d40fc81fd1191 0x14a42b48bc5027a 0xa5400482b10c36 0x26446a240358016) (w 0x9cc1ad83251a06 0x5cc1df80790636 0xb8447d826880b7 0x288418d839909ae)) (q (w 0x2c7c579405f82e6 0x16e03c805b04e6 0xd7c0b9831b00be 0x2da466d87f71566) (w 0x22d447581a9130e 0x63c37e87030e0a 0x208c01a88691a0e 0xa0401782d70cfe))) (q (q (w 0x1a40f780b10136 0x2c00f8105052a 0x219c00e886d0012 0x13dc02f402f88ea) (w 0x336c1af80430cfe 0x7bc0588823031e 0x7c082829500d2 0xbc00e84750016)) (q (w 0xf9c37c8072806b 0x2bd4588850914a2 0xb5c4298163065a 0xa0461787f7006a) (w 0x1a40f780b10012 0x2c00f8105052a 0x11d4433801d10da 0x362201ac02f09b2)))) (q (q (q (w 0x2b9c4a980db044a 0x214c0b18be10087 0x2d34104882305ae 0x23ac45889ad1a0e) (w 0x1dec032c72b1562 0xa042a280350f0e 0x1a40f780b10012 0x2c00f8105052a)) (q (w 0xbc26c847510ce 0x58c0218954806b 0x82441182d710a6 0x22c44d68d07169a) (w 0x1b244ba88eb0e52 0xa042a286c30d82 0x2c00f80b10012 0x1d8403287568087))) (q (q (w 0xa042a28043006a 0x1a40f780b10012 0x2c00f8105052a 0xbc26c847510ce) (w 0x15a46df8bc4806b 0x116401a88690a52 0x11d4433801d005e 0xa5432482c50c36)) (q (w 0x7600f81050016 0x242c0f6827703a9 0x2415883d90b8a 0x10c2017c00b052a) (w 0xef44bd403598fa 0x19672e8d068087 0x2f74033cd2d0019 0x1a4432801d0832)))))) (q (q (q (q (q (w 0x7c082800b052a 0x1b626a801d0966 0xac4600857105b9 0xa5400f81050012) (w 0x294203dc01d0016 0x1b4431408585f2 0xaf41ae803480db 0x102c06a87a9035a)) (q (w 0x2fb4652802f1216 0x1b405882810702 0xb746a485690a52 0x241588c0f0cfe) (w 0x41400e800b052a 0x23ac71c402f803e 0x25ec4ab85f90dfa 0xd746c68041030e))) (q (q (w 0x16b405884270502 0xb46318a73001a 0x1b45e2802f18b2 0x1b5c29485690c36) (w 0xac4607867f05ba 0x41400582950012 0xd600e87b1003e 0xe6465e809d1911)) (q (w 0xd45dd859f0cb2 0xb4539800d0842 0x1b5c0178c5918c6 0x2f1429487b10c36) (w 0x303c33f82dd0ad2 0x2c14a80090562 0xb600f8105003a 0x6b46c4822315ed)))) (q (q (q (w 0x8c513402f8a8a 0xbe406b80db005e 0xcb40a18cf11176 0xb4441885702c6) (w 0x303c33f82dd03b2 0xac430d85290ad2 0xa5403480090502 0x2c400e87b1020a)) (q (w 0x8e00f806d0016 0x2c14a806910c9 0x312016c01f020a 0xd7c54582ef1522) (w 0x36c06b8aed1566 0x13642fc8900805f 0x1bec633897b0dfa 0x3e140800f032e))) (q (q (w 0x2a4406284a71275 0xbc0078a8b05de 0x35c57680b110d2 0x58c19688bb01b6) (w 0x1ec4005800910da 0x8c00f806d003a 0x13dc02d400f805a 0x1fdc57e805f0636)) (q (w 0x22d447581a916d2 0x1bf43818ab306be 0x208c0c78d070086 0x214c43482d70cfe) (w 0xb401180b10502 0x7c005806d001e 0x743d8886d0012 0x127c0d18746801f))))) (q (q (q (q (w 0x102c232878901aa 0xe0427781850c1e 0x20cc05883991272 0xbe0bb8bf28047) (w 0x303c01688670046 0x7c00582d70cfe 0x3c036801d0f62 0x745f8807a803b)) (q (w 0x325461f400f801e 0xcb4604401d8c6a 0x2b402980648047 0x2ac407982bc805b) (w 0x214a01ac2811546 0x2e444ad40438172 0x4ca02dc4191272 0x17e20c8471093a))) (q (q (w 0x214a032c00f10dd 0x194005801f1a82 0x2e1c060806680d3 0x11c402f80678832) (w 0x3404a834880db 0x2fb416e86d700f7 0x17c03685290ad2 0xac442a84710832)) (q (w 0xa5400f81050012 0x1ea043c0690016 0x127c505407b97da 0x66c52880a50cde) (w 0x21c0b1830110c6 0x7c004828100d2 0xc2a034c00b00ca 0x303c1dc80c7097a)))) (q (q (q (w 0x186c2948569178a 0x2c14a80090562 0x11c416b8291001e 0x21c2388066810f) (w 0x63c0f3406780be 0x218c41180b10952 0x7c00580b90afe 0x227c72a408790d2)) (q (w 0xb5c043408b99fe 0x1502043c06700ca 0x14a400582950c9a 0x30443ef40938ad2) (w 0x15f4529864f030e 0x2414080930c6a 0x2c45e285690a52 0xb5c254800b003e))) (q (q (w 0x1a4033808710c6 0x36a405e406780ca 0x1b845b487f7030a 0x2a94434818f130a) (w 0xb5c2e58c0f1046 0x219c05c84750d16 0x3c437801f0016 0x1a600f800b0162)) (w 0x21e23a868b181d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,16979255381),(4,1892406),(5,1892404),(7,2072807),(8,3800484175735572308009),(14,4612181450124217982998),(15,1892376),(17,2398346975799809409046),(18,240180014953544966570481205268),(19,792315780876143723259682529312),(20,21925100607770011200216513465297643836660180271189),(22,30527332525343722908598277),(23,9445746394417134674113),(25,442420),(26,8782592860015680197878226360614916),(27,767548819398283230912360677397),(28,37782510954681564624494617),(29,2535581006038903828712371236995137),(30,8782592869083066629900508305031193),(31,67103352950413652806238343),(32,127008962617508),(33,917568),(35,4095609582160590848076),(38,524340),(42,277329702366310821784260517913),(43,9445818456959310561487),(45,8523409194030259167445),(46,92918531629193),(47,127008023158917),(48,12544240884268098854917),(49,37783433377473435775156301),(50,1892476),(51,15503908961),(52,1040449724375367765),(53,30830818516483575562805273),(54,127008895590613),(56,3579060199205053571094),(57,122105677168612308198793248),(61,38552297681425854121552559889840128132),(62,1139534415213011077),(63,12987070831177568526368),(64,6896328780477671077391604264378374),(65,9445818456959444197469),(66,19647332230744382502076436),(67,1040457423105220801),(68,983018085231256059342441619460),(69,34155733486817281222803473),(70,34156139261143708042731537),(72,12544200348019135275027),(75,13134545706772720951337),(79,65287897906426778783727761),(81,14362312789),(90,115465624150921100168511526),(91,309513120224451282288920018948),(92,1581168),(93,9445746396616225038481),(95,14429888659),(101,8458299659199629918006480336232489),(103,1139529467410686086),(113,1013431976714764481),(114,10330568516987066195975),(117,26296424243129542303227924),(119,14020088513050473570349),(124,118209782145156),(129,1153060608197492910),(143,18135842865286575351300104),(144,1531305793096949842),(150,137454054760658),(152,37782916796576830470152224),(154,6247190149987231109247751772323846),(156,529896369865665727575628357657),(161,4169256924874264649748),(166,34155733495824480477560849),(169,1013430322749120654),(171,442408),(173,1032508491654038715962998825001),(193,1139534415212847257),(194,77379554463065167384551569),(200,30528513107957241534947333),(204,92914571714625),(212,3481897),(219,3800421130838347161625),(220,6510963001937741015468271682813977),(227,14906410399175761272864),(229,96725429056282854917668884),(233,8412152194057900466201),(237,130868618329269356340879401),(247,14563328084),(251,216057927548972),(253,8855000160863705800745),(258,886454532439467932373360123908),(261,11363685274753373192237),(262,7707625171273715408989293098991662),(266,70126147164346734819516584),(271,119860794851527),(277,3800466176181140906009),(279,4612122915425703338016),(287,1032507282617142320124358205481),(288,51509349549918677013035279974718914564),(291,6715078766924048900121),(293,277325772619590373231521382449),(296,16980353120),(298,7261637493191042687327402715832418),(305,12544348973407935283220),(308,633901772789642017670159401105),(309,4612122915425703165972),(310,10330559516384881221654),(312,9335137994716412027049),(313,8191223660772641087630),(316,170982246170686),(318,327704),(325,28412155116929533650141204),(326,11806353092075787198481),(327,9445872500154570506385),(331,1072075721021279122924192833544),(346,13826097307),(347,9445746397715736731841),(356,309519165702297758803371040788),(369,31133566480215799031472153),(370,34156213174254881670037540),(371,126035017979635242799349786),(372,1000275199001013014157976666134),(377,26297272838396777641328665),(378,139102651064468),(388,140752589643984),(393,16980091054),(396,120960709206212),(398,37782658519626953905217568),(401,1153045214430625945),(410,3449113),(411,869292044929081486),(419,34156213174251582665654304),(425,5111761501162993580262940938141828),(427,9335079445721628975297),(428,4501501001627026997318),(441,2629913),(444,40878466961410817350084721748946116658),(446,138546786926616),(447,3210116305033915342873),(456,224306412503116),(471,139103322202327),(472,9297978721614351212598),(484,37783101119884784887570452),(490,68010194893606654997430422),(493,279807999890746490664421638197),(495,40878466961410820707946165641032302727),(500,4612122915425703436343),(506,77379554490089513927573649),(515,131956429430928),(522,4501446954581060010003),(523,4990007617582793537140260111573045),(529,20771155055677826996024050055479754773),(533,2398355975300804952081),(538,11437445226701668032534),(547,9482765996549132165301),(553,31133566403653505653219348),(555,1540282755446136851),(558,116556621946973),(559,222652312633348),(562,999917878962077846),(565,4612194981816908087344),(569,139102651064473),(571,123709488152729),(574,123709353918617),(580,1842034374364053553),(584,972894631259308211),(586,999917328870719671),(587,8523409190731656511620),(588,34156213124710336557350944),(599,4021822604766240997454),(600,1567320846489067604),(601,139102718173331),(603,14564384864),(604,77379554490087315307290784),(609,76473450493253091860021393),(614,120411020501140),(636,14020088513050473963612),(646,37783064393032572460245033),(648,17531453724441157293981700),(655,309519164374105167747145441300),(659,37782141979267693317365785),(663,12581165902558564524052),(665,4612235513113841639501),(676,846784538363160590171068751897),(677,886439425257565840973453123667),(678,13208377720165357707305),(679,7261357683377394186456379252948996),(680,13208364209364596613161),(683,68010194893611054185111712),(690,418872699906048006),(693,1040457422299537541),(698,9335133490567028859093),(708,31133566376633007601950745),(712,37480722248663321169739820),(722,1085494519159070936),(723,1031444175731146949),(729,4612122915424361177113),(742,1661854653530554376),(744,1711436585126035516),(745,1616854396015837264),(748,1253430),(752,309518258860444672981253660708),(754,1139536614907355324),(755,1139536614907355284),(760,1499188),(767,77380587498748243787415740),(769,1927607717301207090),(773,999917878962077875),(787,1139546510713389269),(797,63477898181175538368174589953589231692),(798,442392),(801,77380587557302186171629781),(810,1253428),(811,14020088505352482988085),(813,1265547233580154912),(816,1153060608667197628),(817,9445872493556829618369),(823,120960709206164),(828,3099161103420054618116),(832,76473450434700799750308045),(833,3209972179399069605907),(839,11363577191111498047513),(841,216055242866692),(842,972894631594008597),(843,139103053717710),(844,213858904293420),(845,19042574141505591390339090),(847,12147925126),(849,15385147558008749203476),(850,1396146124611772457),(853,309514329740872973494287368224),(854,279794096136858633875023380488),(857,3318025),(859,71946493673769882459112421467768373254),(861,4612172442924828983328),(862,4612194984565821636688),(863,3318039),(867,9445872500154973249752),(868,3514649),(869,3547417),(871,3219739),(873,1384512),(874,1130504123529347222),(875,1040457422433755271),(876,16980295765),(877,1153060609606852813),(878,1950094376470749206),(881,10330415394599735599109),(882,4612122915425703477313),(883,122113314206227216940310560),(884,3547433),(885,623994324093756124721187127444),(888,972895731307806868),(889,224854020571180),(890,4501428928088392564768),(892,222657145061452),(893,11363649242107861958661),(895,29319919505397767626555414),(896,4612100396326377136148),(900,1153060608197533870),(902,1384500),(906,1878068121400131634),(907,10920936384940078211079),(910,1031445275444158597),(911,76473819383094722090934476),(917,3547457),(918,8117414159882596286597),(919,42540427881791579993145869290943520917),(921,3984960646211910934569),(922,3318085),(924,2865988803515609755594741450668489226658807944),(925,7261375016049396599701194888560684),(926,3252551),(927,3318087),(929,11363757328498919055401),(930,3318109),(932,2398346975800010866708),(933,4169450606049742061616),(937,762589200042650530363560067078),(947,123709488275639),(951,11437373172956055117849),(952,1139514621787897910),(954,37480832969660160073408558),(955,4612194980714644938793),(959,1000275199001013014158245199894),(962,4612109404625277739030),(965,11437373169107428777991),(968,3449189),(969,3481957),(970,3800452653286959759407),(972,33249260523574189116170278),(974,3449191),(975,3481959),(976,945823066051981443245023961132),(980,127008962543780),(983,1139542662221308052),(988,4612194981816907989030),(989,3481969),(990,15827743312241110491157),(993,55009925276655107587874857),(996,267425577478387965482737369108),(997,1085491219885859022),(998,1139534415213011092),(1003,15385147566807594008612),(1009,3136320334185749331972),(1028,1581110),(1048,217707194990636),(1049,9445872500154771898583),(1051,115465033783040500491018265),(1053,841827035144207538489986850822),(1059,1139528367697477686),(1100,56826586148181901351099326660969087020),(1104,309514329740841444447195701270),(1105,210015110283326),(1106,1540282755446382614),(1107,14906410425564845744160),(1108,3416421),(1111,11363577188362316300313),(1112,11363577188362450542617),(1113,3383639),(1114,3383607),(1115,29319919527907518755242016),(1116,18740379584583234373206036),(1117,25691961310803128658108438),(1118,3416445),(1119,37782916796576829731733536),(1120,37783433377471237355864141),(1122,37783433323428041827393568),(1129,13023815693936053395461),(1130,1153060609002799278),(1131,3468379716618840866835),(1132,4612109404625479065625),(1133,4612194985665198800944),(1134,36876406926329292692013126),(1135,14295408774),(1138,1396149973036736534),(1140,1612349146651058246),(1141,3383679),(1142,3137917),(1144,37783433377478385121067088),(1145,14094924823110016024646),(1146,8744711522236567945300),(1147,228705801322558),(1148,1153060609405583580),(1150,93394131746692323263086636),(1151,14563311640),(1155,14056927926662725967904),(1156,3137895),(1158,4501501003276764282912),(1159,9335137998564702724284),(1160,140754468642868),(1162,1855536379099480096),(1163,125358352932996),(1164,1441187618040913952),(1165,3416405),(1166,29319919527918515348176916),(1169,3514721),(1171,4169401061503622692881),(1176,77379554481081215765545120),(1177,123709488251030),(1178,14094852763866106617878),(1179,1607853794636169276),(1182,210015110414398),(1183,524342),(1184,1720442134173589559),(1185,1720443783441031223),(1187,4058707070319363227680),(1188,2629943),(1190,9076811514592278274246),(1195,11363577185613537116185),(1196,1724940787072729168),(1197,122060556394709),(1199,3320765255823988736044),(1201,123709488275637),(1202,9445602263832203878449),(1203,15384967400829514850324),(1204,1139543212245549244),(1210,3416373),(1211,1153060609002676412),(1212,1153060606586691772),(1213,25692699239112873404039188),(1214,31133566480215799031472148),(1217,30528992889958886600376340),(1218,15385071001762416369684),(1219,3514709),(1220,34155954870289454655152153),(1221,8486186877130551762965),(1223,3383655),(1225,210013029646387),(1227,16980353230),(1229,222105241501740),(1234,3800421137435417001991),(1235,1139545961226051797),(1238,11363577184513824161817),(1239,4612122903329062166566),(1240,990887036851585172),(1241,4095641104608263618604),(1242,1391681012522254396),(1243,37783433282875301464145940),(1246,2398346975800010735636),(1249,208915598639164),(1251,1612350795918647366),(1253,3121463),(1255,1657386792527913008),(1257,77379554472072916932026528),(1258,1396151622304153638),(1259,1139545961224994900),(1260,1391648022676783142),(1261,4612100385331395133472),(1262,37782437136186119910039598),(1265,1153060609606721729),(1267,9445818456958974992544),(1268,2398324455052759318560),(1270,1400688211777126460),(1273,122060220833941),(1275,1032519373351505834276999733268),(1276,1153045214162190541),(1277,31133418915278655752429609),(1278,3449175),(1279,4612194981816908169281),(1280,9445746396066469306528),(1282,3137847),(1283,4501428926438655279142),(1285,4612100385331260874784),(1288,31131979875570177766735876),(1289,6896712542192339286123809593303060),(1291,37783433305411993916112928),(1293,1387141674270367780),(1294,3689754181594427990020),(1296,16980336855),(1298,4501501006573151379494),(1299,1396149973036736550),(1300,7674768860557446594696),(1301,633901773527669425848832401568),(1303,1080990368634101844),(1304,1616859344019447902),(1305,1153060608667197633),(1306,1724931989905834064),(1307,3514711),(1308,1035945576267300947),(1310,9076843046387410083975),(1312,1396151622304178214),(1313,7711302034893669367856),(1315,77380587521266241387331744),(1317,13134568224770857803817),(1318,29319919527907518889558048),(1322,1612349146651205670),(1324,140753059373269),(1325,1080943079768596521),(1327,37783433354935644885319712),(1329,37783433354935644281241632),(1332,28412966863738020437475350),(1334,8855391997672062066729),(1335,131951059410985),(1339,14020088513050473668653),(1340,123622995624112820179902484),(1341,37783101318059662709923844),(1342,1013423728363749521),(1343,15237433991081509568534),(1344,18135842811238431282331656),(1349,1787959290313760772),(1350,29319919527918515347783700),(1351,1531274456545517588),(1352,1837530776884428881),(1355,4612100396326712680473),(1356,1711436586065436741),(1357,4612122915424159850521),(1359,4612194981816908365865),(1361,3547447),(1364,115154353777909426801123369),(1365,114859759342613973703311405),(1366,10330613552982870114321),(1367,1607818055877165076),(1368,3547445),(1371,14698602649),(1372,1499200),(1374,11806425149670160670752),(1375,3023129),(1376,37783433354950489835978772),(1380,217709342736460),(1382,8892267488468502978700),(1386,6896247072203837765527830072967172),(1388,123622995615113317506555912),(1394,14631403599),(1397,4612122919274463871008),(1398,436899197338763296),(1400,1396163717401862163),(1402,1585320401255964704),(1403,74357793388417197140197542),(1404,29319919527918514005606420),(1405,120960776315027),(1407,13208332681418425950249),(1408,1139536064480452801),(1409,990910679573217461),(1410,1139529467276443829),(1412,14967038156),(1413,6896712539471997906047565113270292),(1414,1720437186975457367),(1415,6494033124651959435400),(1416,12987016787981436035104),(1418,13134644792563942072388),(1419,1711436585461653564),(1420,114857251049340192068108348),(1421,34155733477832074415423532),(1422,990910679573217301),(1424,108211847827261846859669536),(1426,1711436584052072507),(1427,1711436585461653596),(1428,14429642884),(1429,1787976884513071108),(1430,9445818456959042117777),(1431,1842001386330562566),(1433,5679290115979549802650395752996882),(1434,3099395315889445421062),(1436,1540282755445891091),(1439,108210888628097960200814670),(1440,11437445232199360462895),(1441,37783101282017120587538480),(1443,1044961022799651021),(1444,7261711771709979369298513823121511),(1446,210013029621815),(1449,15385048483766427336781),(1450,37783101291024319976538153),(1451,14094897806459651350560),(1452,1441220604597854240),(1453,16980295892),(1454,12618036868861837647879),(1455,10920927381589449711621),(1456,14295408692),(1457,14508622630536774728974344),(1458,14094897793815267631136),(1459,51509674068472335329081600336944357380),(1461,420609777176415667008241143743951820726316),(1463,1612345298024800335),(1466,33853944789827131569438764),(1467,1819489987478298665),(1469,283760315320401964),(1470,1253440),(1473,3542202753600629342279),(1474,11806208974137992618001),(1476,1837521980522930254),(1478,4612122918174616682528),(1479,9076811514592278274183),(1481,139102651007180),(1482,2941239),(1483,222657614962764),(1484,33853944789819433645621292),(1485,13208377720165357772847),(1486,4612194984565821653040),(1488,9445872513900143747292),(1489,123323420671532149682921504),(1491,1914091971422060592),(1493,132506655138008),(1494,609136020532996765652402487430),(1495,1035946675980648595),(1496,34156213124709237045723168),(1497,524312),(1504,9076770979996407218326),(1506,130857387728993),(1507,1013431976446238865),(1509,132506520920279),(1510,7969961830873688367239),(1511,1603340847884836900),(1514,1387141674270367764),(1515,1396151622304153622),(1516,4612194980714980483113),(1517,123709354033348),(1518,990910679573217413),(1519,279803767727882993844539785224),(1520,10330613566177009647636),(1527,9445746394417134698689),(1531,9076770979996205965462),(1532,122060220833942),(1534,36875853429412795251048468),(1537,9445746396066469290144),(1538,972894631594926233),(1539,237502900961340),(1543,140752992379096),(1545,15385147558008749203492),(1546,122060220833927),(1548,132506722246871),(1549,8560329705975069728903),(1550,9335137996365948010660),(1551,9076770979996205637767),(1554,11806425149670160539665),(1555,10330469437794794242065),(1556,1139543212782297220),(1557,1950094376470724646),(1560,999917327058567313),(1561,37781330218940160975044630),(1564,9445872495206566863053),(1566,114860939934234693262360653),(1567,1396151622304178198),(1568,11437373174605322559513),(1569,8302034751048126169233),(1570,13577312605486631624745),(1572,4058720597062372016160),(1573,120960709206169),(1574,1139543212245655733),(1575,1139529467276443844),(1577,9076622340864584368191),(1579,7932955736241568268438),(1582,96718677692073663508422681),(1583,8892253977669620867212),(1584,51509674085803495879067913687473897476),(1586,77380587593332631518183569),(1589,1837528577726980174),(1591,1153056760108163285),(1593,30528586917451534510006291),(1594,4612181467719021535264),(1595,122060220833990),(1596,15385147560759206117436),(1597,93695551441256352915464217),(1600,762589200042650530362150666244),(1603,10920981434130827100196),(1604,1108005919353659542),(1605,118211795779732),(1611,1720497661390233703),(1614,4990064567963310287404147288637574),(1615,103366625956788304536084501),(1617,1153060607592603709),(1619,1153060609606721724),(1620,9076811514592278274198),(1621,9445746396616225054880),(1622,11806208975238309740589),(1623,77380144799408472895103136),(1625,4612122914324513988633),(1628,31133160660864922755940356),(1629,8892344075504718643407),(1631,83572547723273),(1633,37783101291024319842279472),(1635,1396163716931960851),(1636,15385147574503235821645),(1637,309519166071345247860969291820),(1638,77380144799411771631394976),(1639,1581108),(1640,1139534415213011140),(1642,2398346975800010866710),(1647,3505273228957730586668),(1648,563009331411771440),(1651,123709689569425),(1652,16980386007),(1653,1585320401457225760),(1654,1139543212446908631),(1655,119302783664152),(1656,210469454010749894714980565017),(1657,15436669071),(1660,8376914974006278891119924023509068),(1663,10330613552982870097937),(1664,122113313990051685577596960),(1666,549495783079452719),(1667,11363649242107862130708),(1669,1153060608667254963),(1675,11437445230550093045801),(1676,1720443784716410942),(1677,4612194981816908103728),(1678,1031446924644491461),(1679,37783101318059662709833774),(1682,15237433991081509568537),(1692,1013431426824708302),(1693,1842007985816510510),(1694,37782732275078052023017520),(1695,31131795439656287464644612),(1696,4612122914324849532953),(1699,26296534923593984560726041),(1702,37782732329121247551463465),(1703,4612194981814492127285),(1706,13245325257006199382081),(1711,37783101291024319976538160),(1713,569519521424225365397653946518),(1714,17531453733450004876681220),(1716,1387177408666705956),(1717,1720442134777831503),(1719,210014103412795),(1724,1842020078028251140),(1727,1720443784716410974),(1728,11806479219254303899693),(1729,1153060609002676285),(1730,132506252402857),(1731,11806425149669824995345),(1733,222105711403052),(1736,1612356293946564646),(1737,1860048775423967270),(1739,4501514517372033490985),(1742,1012738319093439253095324467204),(1744,123710025187532),(1748,15101305038),(1749,30528513261094473681895444),(1752,115461750888668854173417566),(1755,1720442135247331383),(1756,1540284404713578515),(1758,15089675365617135403014),(1762,11363649248705133256724),(1764,9445818463007429484711),(1765,1711436585125814331),(1770,11363487112520941248532),(1775,1783494178157273166),(1776,1711436585126035507),(1786,6715299436706505596949),(1789,1819489987679658030),(1793,13577312601638340788271),(1799,83568588398613),(1811,93997672215712058747043860),(1819,1873531533537984534),(1824,1153060607929073880),(1831,1657439573716639854),(1833,37782363340203724858834988),(1834,12987016787981905371153),(1840,1384472),(1841,1616854395545960510),(1845,28412966863738020437499911),(1850,1153060609606770876)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c16b83df00f5 0x21c43984710832 0xac430d85290ad2 0x21ca03dc0690012) (w 0x1b603d806900da 0x2f6c02f89170a45 0x21e23a84190992 0x148c3fc83e50119)) (q (w 0x7c1cc8da90176 0x209434581811402 0x23643c847505ae 0x1484536849f1485) (w 0x23427781851956 0x1a2c5d588790afe 0xb5c412818f0302 0x21c43a800b08ea))) (q (q (w 0x1ec036868b0302 0x1a6007886f00d2 0x21b2036c4751755 0xcb418080b10a3e) (w 0x1f7c08386dc80f7 0x15fc28f8b1914be 0xcb403d887510f2 0x18d403688530602)) (q (w 0x3c437801f0012 0xf22036c0690016 0x13c402d407b8602 0x16e433847500da) (w 0x2dac39187df1555 0x12b425289751562 0xcb431a83011162 0xb7436b800c80db)))) (q (q (q (w 0x21cc238805f15f6 0xc041bc849f00da 0x414158861b10b2 0x7c0048281052a) (w 0x1a4005800f10de 0x16c2b485290a56 0x15ac57d800c80bf 0x14a460d849680db)) (q (w 0x1f7a043c56908ea 0x1ce432881ad1856 0x1042a080210afa 0xc04043819f0f52) (w 0x3c00482810c36 0x11d460785290016 0xa2010c5690c6a 0x11d416e85a509e2))) (q (q (w 0x2c14a80090562 0x215431a801f020a 0xa4264806c8053 0x11d460d82dd0042) (w 0x16c294856900be 0xac4033886f00d2 0xa5400f81050012 0x86432800f0016)) (q (w 0xb5c42983010045 0x8406f800b0502 0x2cca011c009003e 0x292c3eb86c90956) (w 0xaf43cb870b0e22 0xb46398511006a 0xa60c780df0502 0x1edc2ed89650edd))))) (q (q (q (q (w 0x148c06583e50e16 0x604264847b0d16 0xc1417e802910ce 0x1ddc431885305ee) (w 0x8c411837f17b2 0x7c004800b0afe 0x1a2c16e40298042 0x24158861b18de)) (q (w 0x2c14a801f020a 0x6e455e40358ad2 0x7e457b40418602 0xa54007800706a6) (w 0x112c2b48c9d0016 0xac430d85290042 0x5f4587405b8012 0x1c443648aad0fee))) (q (q (w 0x16c0d68045057a 0x80410a804110a6 0x32740038a3d06a6 0x218c01a8867178a) (w 0xac430d81d906fe 0x3c0058281052a 0x7c01080df0896 0x15a429485cb0012)) (q (w 0x208a014c02910d2 0x27b2011c0290046 0x3354620801d0b9e 0xa631a80df0602) (w 0x136415e84570a21 0x32c15b870b0eca 0xbf4182868b08f6 0xa0401080df005a)))) (q (q (q (w 0x10600f800b0012 0x1d9415e8db90a21 0x17e06f82810e16 0x13fc2b285fd1cd5) (w 0x1f5c5258535014e 0x219c02f88a9130a 0x37c140802d0082 0x7c010837f10c6)) (q (w 0xc14429818f0012 0x2f643bb800b05fa 0xb600580230afe 0x1241a98337161d) (w 0x16c0038a3d00ea 0x2f1442987f7193a 0xd4433816302c2 0xb443485290ad2))) (q (q (w 0x186c0ec837f10c6 0x2400582950562 0x84225800f003e 0x8e011815d0b96) (w 0x2416b802910a5 0x208c010800b003e 0x3e007886f0046 0x842d988530172)) (q (w 0x8e004801f00ca 0xa6182820b0ca1 0x1a1c637806b10c5 0x21b443388530ada) (w 0x186c2a280230172 0x84005801f0012 0x23b458b4009801e 0x21fa007cd7f0017)))))) (q (q (q (q (q (w 0x13c4432401f89e2 0x1fb45518c410043 0x20d4429832d0cee 0xb4c16b8843101e) (w 0x21b42d782cd05b6 0x8e26c800910d6 0x21bc26382710c4d 0x30fc55187ed1286)) (q (w 0x210c16980df106a 0x31bc52c82cd10ca 0x203c343857909b2 0x172c05c885305b6) (w 0x664010402d8046 0x8c2e580b910a6 0x214a010c02d10c6 0x66443140238332))) (q (q (w 0x11ec432802d8da6 0xb5c011403588ea 0x1cfc1018d8a8047 0x2cfc68c8bcf0baa) (w 0x2dbc47587910f76 0x23c43e987d90fb6 0x16bc6aa8525164e 0x377a020c6350afe)) (q (w 0xec1e38b3f0e7a 0x27fc2d78041095a 0x214c436886f1aaa 0x13ec34586870cfa) (w 0xee004886b0a4a 0x12942568b83001d 0x21b402089ff0602 0x104720886e8083)))) (q (q (q (w 0x24435802109f6 0x1b4c01a803b0e1a 0x21946c28863005a 0x353c437402d805a) (w 0x2f2c318886d0cfa 0x20d442988650c3a 0x210c16982d70046 0xb44348577059a)) (q (w 0xd4004886b10c6 0x182458e80ea8047 0x361431888650992 0xc0443685790d0e) (w 0xd4004886b1a9e 0xcb416988350046 0xb3442182d710a6 0x21b43908d86805b))) (q (q (w 0x1fdc62083f3116a 0x30e467388650732 0x131c363851912b6 0x214c016886f0cfa) (w 0xb4c16b8843106a 0x8c01a8021059a 0x8e3b388428043 0x2bea010c0211cc1)) (q (w 0xcb4619402d8992 0xee33e8630806b 0x23c43e983eb19f1 0x14942d7857f09f2) (w 0x394c59340418c6a 0x174c31d4049917a 0x35ac02084ab09fa 0x15fc31a85251afe))))) (q (q (q (q (w 0x2c6c62440418b5e 0x16e19685af0f2a 0x95c2c1819505c9 0x1960da8c8680bf) (w 0x1102033c61d1299 0x12e463b40698b4e 0x28d46bf406b88ea 0x21e269831880db)) (q (w 0x10602088ed164d 0x20d2046c5f91219 0x13bc65d409392c6 0x2661fc8680812b) (w 0x180414182271131 0x72c2518c5d06a2 0x1a8c4598729053e 0x1b0c36086c912ea))) (q (q (w 0x1c0204dc1630602 0x12ac351409d8602 0x22fa04dc6c30136 0x285a050c3eb0b0a) (w 0x282a05dc6370946 0x2f1c15a40bd8602 0x20d2060ca7d02aa 0x33441a40c3855e)) (q (w 0x31e1558834818b 0xb72065c19d1069 0xa540d340cd852a 0x34e18f883481a3) (w 0x20d2073cb051069 0x313441a40bf817e 0x3d634f883481e7 0x1baa086c4471069)))) (q (q (q (w 0x2c0c41a4111852a 0x10c430089ac8227 0x21da009c0150026 0x11c45140158012) (w 0x3592023c6350ce6 0xcc414082bd0d4a 0x45e0c68189144e 0x4660dd824d13d1)) (q (w 0x2e5c5c488d31621 0x34ec22f805b09c6 0x36c0a18dfb05f2 0x2bb40588cf101ae) (w 0x1cac013405b9176 0x1a14523893081af 0x5400288808237 0x11bc20c8068823b))) (q (q (w 0x28625580a08247 0x3342093c3a506c5 0x1f6487807d1852 0x3462002c00510dd) (w 0x1e7c6c8400b8016 0x16bc094c70f144a 0x2892095c32d1482 0x272097c1b5065a)) (q (w 0x81204ec4a90846 0xa0468380970032 0x6d40948d168033 0x4ce1248e028253) (w 0xfb42ed8abf19fd 0x394597413d84ba 0x5065d1813f94f2 0x22cc4c788e9089d))))))) (q (q (q (q (q (q (w 0x50e26f85b106ee 0x23ac27085af1269 0x138449a41459166 0x1b020a4c8eb1166) (w 0xa820a5c10f028a 0xe620a7c1dd1a7e 0x1f7c0774155995e 0x59e31a8ab111fa)) (q (w 0x17ec17b88af01a5 0xda0b7c6711b62 0x2e3c1c440378162 0x19e30e847500ce) (w 0x19a0bbc6251691 0x25a2033c009072e 0xfa400240d381a6 0x17e464b854a82fb))) (q (q (w 0x604655417f8b5e 0xfd20c5c4c70d0a 0x11ec0c5419789e6 0x62c0c18b5a8317) (w 0x62c5ad4183901e 0x45e08b89568333 0x1b8436f8975116a 0x6d44318a6f03d2)) (q (w 0xb5c0c28823197e 0x62c34284751796 0x21a40cc8183020a 0x666004886a830b) (w 0xb8c4354185830a 0x2443180211046 0x60c0c581850043 0x25e423d85fe8307)))) (q (q (q (w 0x198c18d8685098e 0xe620c2c1830d0a 0x1a1423a83af005e 0x61443186d90306) (w 0xc6c0c0811a805f 0x10ba08dc6851066 0x133c08d417f82fe 0xbe0178cce8237)) (q (w 0x17fc33389790e3d 0x28c44e34183898e 0x1b8c22f81c68317 0x17602e88228337) (w 0x4040e6833f18ad 0x263c47580b4833b 0x1a5432940b58b5e 0x6861d88844833f))) (q (q (w 0x2a020d1c3ff051d 0x66a0d2c0ad00a6 0x1cac36586e90e2e 0x26cc52a8364834f) (w 0x77c39a84a712f6 0x2442088329049e 0xd440e38af5050a 0x1440d2819b069a)) (q (w 0x261c37e898f1502 0x43c4ba87231246 0x58c15187050d92 0x6ce33d8910835f) (w 0x311424c80d70f81 0x6240d740d784b6 0x1be44a38d8b00e6 0x128406b83e709fa))))) (q (q (q (q (w 0x16bc0b1825b094e 0x23454640d78162 0x246c19a8b0a811b 0x23401387230e4a) (w 0x2365d883eb07ce 0x16a0dcc9590ce5 0x58c1408119065a 0x4665ca8afe80b7)) (q (w 0x16bc6bf89090aa1 0x240768bae8377 0x67c5ea40ed88f2 0x1bca0cfc975117a) (w 0xd341a88329049e 0x1af20dfc9191a76 0x19e20e0c5850956 0x9e44724017802e))) (q (q (w 0x11e47580468387 0x71e3f781630ff9 0x5960af81651029 0x314a0e4c5c90bd9) (w 0x5940e341cd8c4a 0x71e372800482cb 0x65a0e7c26b0009 0x1fc002419782ea)) (q (w 0x746664800480ff 0x9ca086c10d1221 0x8bc00241d582d6 0x4c6251813083bb) (w 0x90204fc179013d 0x58c0124179831a 0x4e0578012804b 0x208a057c2810efd)))) (q (q (q (w 0x15e441141df85b6 0x78e2bb882283c3 0x208a0f2c2cd1045 0x99c41141e785ae) (w 0x7ce132882283db 0x208a065c0cb1045 0x1c3441141c5838a 0x7c60f8882283eb)) (q (w 0x6aa0ebc1d903ad 0x76406841ab83b2 0x7f60ec857a81a3 0x26a066c1d90199) (w 0x3940cd409b8602 0x2b620ecc7230d86 0x39d20ffc32b0cb6 0x1f22100c6410636))) (q (q (w 0x14bc21786010bfa 0xb6442e4203831e 0x195a102c0091032 0xc045ea42098952) (w 0x83e0f08c188417 0x84623a86871999 0x21c204ac4750129 0xb2c405421389e2)) (q (w 0x1541968588842b 0x1be459580ae80ab 0x18dc2c280af9592 0x85e18086530ba2) (w 0x11220bcc32702f1 0x19210dc4d306ce 0xae46638b4102f2 0x1bf438188b50352)))))) (q (q (q (q (q (w 0x2f02032c1b50502 0xdd40dd4179975a 0x305407e84d908d2 0x1bc20ddc4190c3a) (w 0xd9c043421d86da 0x46468b40879612 0x7a636f81e88233 0xdd426c8e63138d)) (q (w 0x88630e8bc117f2 0x89667680cd03c1 0xed446a8d0b0339 0x1c62783710766) (w 0x19ec67685730832 0x5e620c8178800f 0x12e02584171091 0x2da0cecd9303d1))) (q (q (w 0x2ae4d280b30156 0xe42059c5af02cd 0x347c2c28d691b7a 0xcbc2dd893c816f) (w 0xc0538c8082cf 0xa1469f854e8007 0x162c252864b17fa 0x1e4c4c38bcf085e)) (q (w 0x1bf43818705131e 0x260c151835f06c2 0x142068525031e 0x14c0c6811e83d3) (w 0x2d46b78a10823f 0x362c1a5872111d6 0x66a05ac5af04b6 0x1b2439181eb0216)))) (q (q (q (w 0x1c0c38289750352 0x117c05a81891baa 0x4aa05ac25b023e 0x65429a410b836a) (w 0xc142c589370b16 0x4ae2708b5c823f 0x215401782cb1089 0xae01580d0832b)) (q (w 0x8b66578c031b41 0x30a117c4890721 0x3d4006827f0196 0x2fc06a80fd0576) (w 0x32e0e58b66817f 0x49431c828705cd 0x98437b86cf03ee 0x72e11c81d6824b))) (q (q (w 0x316062872d0185 0x2e62022c0450395 0xa043a141cb874e 0x31e459281ca83af) (w 0xc0445e84a90412 0x76e18081da8397 0xa045a080cb17c1 0x7344c940cb82c6)) (q (w 0x317c1cc41cd84fe 0x30c40a884f7026e 0xc4c190833f00ee 0x1de510816901fe) (w 0x138c27f81bf1711 0x2161418084826f 0x31244a383e7045d 0x8bc5d3872682a3))))) (q (q (q (q (w 0x9e27184fd004e 0x21414583db02a1 0x25d448d801282a3 0x940ff87231516) (w 0x2b24117895f0dce 0x129c2508b890df2 0x33c417f80b1010a 0x542012c28102c6)) (q (w 0x129c2508085004e 0x2ac4475816e804f 0xd1c3c3877b0afa 0x16bc27183e70a12) (w 0x7de00d8a1c82df 0x1c8c4ba89670546 0x257c69d88a700be 0xcbc0b78b890df2))) (q (q (w 0x21342d780270652 0x2c425384a1093e 0x542013c00902c6 0x129c250802509c6) (w 0x9c19681630162 0x9643681e504fa 0xbfc4bb8ae512bd 0x9e333864105ee)) (q (w 0x88c04289bd05ee 0xda0a8c32d11aa 0xde196834d1292 0x88c17b82f9004d) (w 0xdc0a8402791aa 0x170c2614027804e 0x9c0b28c650732 0x11e427d844b1442)))) (q (q (q (w 0x210c33d88d519da 0x19ec46a81e503da 0x1284253802503c2 0x37140fb4025893e) (w 0x9e4ba89670546 0x1e8c3f68b651641 0xdc4de41518f0e 0x170c5a38398806f)) (q (w 0x5be2fa85ef0c1a 0x19ec0f081ef0c61 0x7de30e80250896 0x55a012c02510c5) (w 0x21ac4348221065a 0x11c4004836701fa 0x105c1eb8b9283ff 0x79443588430b5e))) (q (q (w 0x106430e800903fe 0x11c4067886d08e2 0x7dc012895b0632 0x7846764025893e) (w 0x58c4de884283ef 0x1f920ffc1e5014a 0x202c104c941033e 0x13640f281df03fe)) (q (w 0x10644ad84710cde 0x127c43186350602 0x96012886f0952 0x7fe0c78aaf012d) (w 0x8fc08f87e50f41 0x21ac43486350a4a 0x136427b84f50b4e 0xc044ad831908e2)))))))) (q (q (q (q (q (q (q (w 0x12ac25188630012 0x88e24f80250952 0x218a118c0c91031 0x8de24f80a50cde) (w 0x21a422985fb0315 0xd0c0668bcd06ea 0xd7426c8d1d08e2 0x11cc46f886d0473)) (q (w 0x21bc4ad83190cde 0x212a11dc863093e 0x8dc11d423d859e 0x8ee0cc8223004a) (w 0x19dc4d9824f1959 0x1c843f68137169a 0xcb452088b51546 0x35c4074137836a))) (q (q (w 0x257a06bc10b0bb2 0x53c0d88ab102a2 0x63c0c88b630f32 0x261447b414f9366) (w 0x2ddc3ba8345172e 0xbe44d9814f048a 0x63c0b181af05fe 0x8ec06b886c829f)) (q (w 0x14fa06bc199004a 0x2e843068c1d0056 0x1e3447581cc8057 0x114c04b8101183e) (w 0x13641ae800d10a2 0x11c45ee8afb00aa 0x207420c895b0632 0x892080c61d10f6)))) (q (q (q (w 0x114a0a8c0cf000e 0x66c3718285024e 0x58c38b81bf0e6e 0x1b843618723031e) (w 0x8dc080867b13ee 0x88c0cc80d70b96 0x33a093c49f004a 0x5444084007800e)) (q (w 0x404093844b19de 0x8dc24f83430b96 0x664012822301ae 0x40462588628203) (w 0x347418c4101893e 0x127c43d889112b6 0x1e2388006824f 0x2e846e480ff0da9))) (q (q (w 0x1c43a88f50ae6 0x49c33d88d5019a 0x9411180d70b96 0x1e080849f0686) (w 0x21ec43a857319d9 0x40400384791896 0x1e06b8223093e 0x19ec2b985930055)) (q (w 0x23540fc88690057 0x406437849f0cf6 0x1284707814f101d 0x36aa093c5cb094e) (w 0x6460c784530c02 0x21a2080c1270201 0x33b416785730f86 0x682093c10108f2))))) (q (q (q (q (w 0x128421382cf026e 0x1c0938101094e 0x94111819901ae 0x279c09d807c800f) (w 0x9644388750f9a 0xdc40528d8303fd 0x11c43378bdd06ba 0x7e401584190632)) (q (w 0x26203ec67b11aa 0x11d404a83990426 0x112c03e887300ce 0x23540fc802b004a) (w 0x306443940258cf6 0x19ec01281e114b2 0x221a012c00910d6 0x15d4443407d9a3a))) (q (q (w 0x88407c804a8133 0x222c2d7805f1b16 0x237c68e85750132 0xc64238866f17ba) (w 0x21ac30e841912b6 0x1d1401288630012 0x1c24f86490962 0x1f45e5801e804b)) (q (w 0x7fc435401f8896 0x19bc1ae80a5003e 0xc04004895b0632 0xe641fc89f8803f) (w 0x12e04a868700ce 0x266439805f88ea 0x19c3e5401f803e 0x25604a86870646)))) (q (q (q (w 0x79442486350411 0x256c23884d91832 0x2640f083010832 0x3c03e401f803e) (w 0xc0400488891116 0xc6427884d910de 0xf546b1407d92b6 0x84c192816d01fe)) (q (w 0x112c6a78b55108a 0x21e423a83010012 0x353c0f288448133 0x5443c88730132) (w 0x94437801f00fa 0x219a00fc007093e 0x844214025800e 0x1f667480248043))) (q (q (w 0x26661383731709 0x1bc2ca8acd0391 0x1bf2037c16907fa 0x127c0254047808e) (w 0x18ac5a3404b88ea 0x32a42328613043e 0x147430e80ff1266 0x35e27884750a36)) (q (w 0x202c6fa80990fe5 0x34f44c5874881f3 0x19c6738a5b01f2 0x146c180800901ae) (w 0x5da06bc4f108ea 0xc9442587b5131e 0x16bc5aa8cc3188a 0x35c447888d04b6)))))) (q (q (q (q (q (w 0x146c1f283010012 0x5b40fd84f108ea 0x1f4437849f0096 0x210a025c025003e) (w 0xfc52d80a50e92 0x146c2ab838919ce 0x242788477156e 0x5ec16784750602)) (q (w 0x21bc025849f012a 0x22c201fc02500fa 0x206c427832d008e 0x353c42140478602) (w 0x79402f844b008e 0x2134058807a808f 0x79402388191126 0xfc0ef805f0012))) (q (q (w 0x21bc25284ad004a 0x1c24f801f00fa 0x7e2e58043000f 0x2182012c5cb0085) (w 0xfe42a88590952 0x11e5d0859302dd 0x28cc52c853b1601 0x127c18c88530cfe)) (q (w 0x4f43fb404b800e 0x19ac19d857d04d2 0x127c18d810302d6 0x17e058886d0cfe) (w 0x13dc0ac845b07c5 0xe641198235080e 0xcec2cf835b04d2 0x804081816b0cd6)))) (q (q (q (w 0x17c431407b8636 0x1c00f804b10a6 0x17e003885303ce 0x21143998ca30021) (w 0x21a2008c01510ea 0x1f6435884312fa 0x127c16580110162 0x6e2008c67f0012)) (q (w 0x440f340958b5e 0x1c025885300be 0x214a008c867101e 0x2a7c425404b800e) (w 0x154427405f90a2 0x224202ac893111e 0x17c14084530376 0xa04164405f88e2))) (q (q (w 0x17c44a888d109a 0x241658d1d00aa 0xc641ae895b09b2 0x127c33788df014a) (w 0x7c008804b101e 0x21ba00fc04b03ce 0x112c0f7404b88ba 0x7c025886680ab)) (q (w 0x13bc09140118022 0x16dc665401f89d6 0x11d427880e28097 0x1c4298011093e) (w 0x1cea003c00716fa 0x26d45ea40119736 0x141c4698a8a80bf 0x20c44cd8b971142))))) (q (q (q (q (w 0x2c445cb850681af 0x1b2c3948787114e 0x1df472a40f98d92 0x404880591236) (w 0xc435986bf01d2 0x246c0098ad48003 0x4453872312ea 0x3e408a826d0062)) (q (w 0x1f8a000c0b102c6 0x10cc285801b073a 0x246c3c38957085e 0x2c436186cb12ea) (w 0x246c5478d068027 0x11462b403192ea 0x11667984950c2e 0x2fdc644869700d1))) (q (q (w 0x1140ac40598832 0x1a604b8590808b 0x2048c1e710a5 0x203c435800180b6) (w 0x15443680090896 0x24423a8867000e 0xbf418280d680ab 0x16e31a805f1a0a)) (q (w 0x4cc12481b10b99 0x13dc03c81d481af 0x1ec192899706b6 0xb2c421807d0252) (w 0x21ac23a867f0636 0x23203cc1690012 0x1ee058816304b6 0x2c404580790fed)))) (q (q (q (w 0x21ac2d7807b10a6 0x242388863101e 0x246c53d883a80f3 0x35c3db805100a6) (w 0x138c26e895f0266 0x14603681c10d7a 0x210c19c80ff0089 0x2c463a805b09b2)) (q (w 0x15344af404590d6 0x10bc2fe840f00b7 0x1f943f3891b0f3a 0xfac02285011afe) (w 0xbf4182805107ce 0x5cc03c886f1966 0x22c3fb807b10a6 0x203c43580b10b5e))) (q (q (w 0x21b423888630012 0x2a8c0da811680db 0x1b443340799562 0x156003805508ea) (w 0x16606780fd00b1 0x162036c1e30c61 0x3f411040598c3a 0xcb402c80cf10d2)) (q (w 0x214c436800910d6 0x1f60f2884303ce 0x218c0f3800110a5 0x154003844b00fa) (w 0x21b4004886b101e 0x1b40f3868c8003 0x4437804110d2 0x15430e80070896))))))) (q (q (q (q (q (q (w 0x21b4004886b09f6 0x16602a80588003 0x27cc05282390881 0x214c17a80cf09aa) (w 0x1640fe86310cfe 0x21ac02a861d0832 0x16643680010012 0x1d843d187ed02fd)) (q (w 0x214c165884300f2 0x164431807b0162 0x15430e80070b5e 0x4436886b101e) (w 0x87400640598012 0x6ec0bc88df01ee 0x21b4004886b0c3a 0x270a03dc80910de))) (q (q (w 0x1f60b18301120e 0x3fc19c85fd04a9 0x246c3ce884304c6 0x1fb43f287e700f2) (w 0xfac02285011afe 0xbf4182816b00a2 0x1ec43180b11966 0x104434807d10a6)) (q (w 0x24435844b0b5e 0x164437886d101e 0x602a80070002 0x187401d81e30ae9) (w 0x67c0838e368083 0x18d405e832d00be 0x55a022c3010502 0x21bc028c8531a9e)))) (q (q (q (w 0x24435804103ce 0x84434404190da 0x8601d81e303ca 0x2443581e700a1) (w 0x104010886f00a3 0x219c436880f0c3a 0x7a010c00100aa 0x1aa00fc4ef1a72)) (q (w 0x31bc0fe801f0302 0x19c30e80090d16 0x214c0858022803f 0x21ac4368867003e) (w 0x393c1ad401f8012 0x194c19282f717de 0x1f7c31a81810252 0x46c03c886f0f82))) (q (q (w 0x203c34582cb1086 0x24435886d0b5e 0x467488668047 0xc9427881768083) (w 0xc043518d5f0f36 0x96c421804110de 0x2c401188530216 0x21b42d7801f10c6)) (q (w 0x1c407886710d6 0x24010800100aa 0x11da00fc1df0003 0x76c603402193a6) (w 0x82011c32d0602 0x42c2ec402182e2 0xb64429800910d6 0x6000801f10da))))) (q (q (q (q (w 0xe9c3be8af5029d 0x7e10181910062 0x322c5948d1d17f1 0x27ca018c471043a) (w 0x2018c031010e 0x1144214041804a 0x114424405590de 0x79402a404590de)) (q (w 0x15620c847103ee 0x79417b80371085 0x218c6a0886f12d2 0x219c02a844b02c6) (w 0x23c10540599796 0x1c2c55886b7187e 0x270c0de819f0fbe 0x26bc31a8281065a))) (q (q (w 0x7941be880b0602 0x14ac20c847103ee 0x2f2c40a80091032 0x17d41fb899680bf) (w 0xdc0f6804702ca 0x25a42c982f70626 0x27440e8a210cf6 0x2f2c40a85730896)) (q (w 0x79440540379022 0xde02c805f006e 0x33407f808717f1 0x1fda023c0370686) (w 0x33417b809900ee 0x3504058886f12d2 0x11c01b834310c6 0xdc5e58866806f)))) (q (q (q (w 0x1bec0654037901e 0x1d843958aa31562 0x36c27180131426 0xcb445c808515f2) (w 0x218c42180b10502 0x58c004886b10d2 0x4e0f2803700aa 0x11e4318d4110dd)) (q (w 0x7dc60c81e50089 0x1160f0841908e2 0x15600984b703ed 0x21bc54b820f10e5) (w 0x203c009804500aa 0x41a181508027 0x117a022c04108e2 0x29c6c586e10e2e))) (q (q (w 0x26dc4ed8c13015a 0x63c18e83010c6a 0x114435886910de 0x400980370012) (w 0x1160208163000e 0x21a443180b1003d 0x172c004864910d6 0x1c0008013006e)) (q (w 0x11c020804502c6 0x33200fc0450082 0x4c1a188670ece 0x7c02080070002) (w 0x11d433d81a2808b 0x1b8412889f6808f 0x32fc3fb825903d6 0x218c0c780b1008e)))))) (q (q (q (q (q (w 0x4c01b886710d2 0x1a1c59640378cf6 0x2e1443387f708ea 0xc044e187df0e56) (w 0x7c022803710de 0x10400380010026 0x30141cc4013901e 0x11e430e841917ee)) (q (w 0x281a00fcab701e2 0x13641ba81190bee 0x6d4140846708d2 0x1ffc090809e806f) (w 0x102c00c828d10ea 0x22a40d4879f0e42 0x22d401b89751236 0x21ac68b870b0e1e))) (q (q (w 0x18740048843065a 0x2df42b980ed08f2 0x6600f80f103be 0x21ba00fc50d1129) (w 0x33b4421801f1a9a 0x11e42e580090032 0x661678b7d03be 0x2adc23c86870041)) (q (w 0x4009801910ce 0x139c46e4001800e 0x139c0c5400786ee 0x3672009c63506ee) (w 0x362c01381930eca 0xa8c11782851abe 0xc04059868f053e 0xe4437c840d0162)))) (q (q (q (w 0x8604d810e8033 0x9e0a183e71229 0xd2010c1630041 0x81c379403781be) (w 0x59c5ac835118d6 0x23ac39489c30ca2 0x1b0c36086c9117a 0xa409240418c6a)) (q (w 0x8a44ba88bd014e 0x335400e870b01d6 0xa0406f8c41065a 0x194200ec6350602) (w 0xa631a89c3095e 0x4ac6758b35012d 0x69c3b687870f2e 0x58c05380b1031e))) (q (q (w 0x286c00b82e8808b 0x25d43c581d70416 0x34043908723116a 0x72a023c3010502) (w 0x1df4113824f031e 0x1fc52688b70d56 0x15600283010952 0x16658b89cb17ad)) (q (w 0x2410280df1099 0x19e0c681a480bf 0x1ae40882d910a9 0x117c029818d17bd) (w 0x235c06e80b500e6 0x35fa029c4e10296 0x61410a4073940a 0x23ca03bc86f05b2))))) (q (q (q (q (w 0x16144c788eb19be 0x2af453187210b0e 0xcbc194863504b6 0x9a43fb407996aa) (w 0x17c0e1814d064a 0x13840b582cb109a 0x135433f89e30c66 0x222444a82050636)) (q (w 0x24400088650012 0x219c4c4884280bf 0x24400088650596 0x214c16c880f00be) (w 0x2624165884680bf 0x21540358009023a 0x24402f887b10e6 0x21b40008865000a))) (q (q (w 0x219c115815680bf 0x7cc0f8406b8332 0x17a03dc1e30206 0x9f4000886500d6) (w 0x2cd417f806880d7 0xca455e80e5139e 0x1ed405383eb065e 0x251c39086c10f1a)) (q (w 0x13840a2814b0932 0x58c12d80050b5e 0x1fb458640698332 0x42459782971522) (w 0x16bc24c80dd00a6 0x1a412d84e102c6 0x1ac00088650332 0x2132029c86700be)))) (q (q (q (w 0x1a60048071059e 0x1fdc426832d124d 0x1a406a809f059e 0x8c423f84b309c2) (w 0x1a643380091032 0x1ac034810b0c79 0x14c000886500be 0x2194002886310de)) (q (w 0x1443140538002 0x21b2034c86500bf 0xbc066405380a6 0x17941ab402f8562) (w 0x11ec55c88410ee2 0x414048802f10de 0x28aa017c05310de 0x1ea035c1830276))) (q (q (w 0x2f6c202853d00ba 0x23e465585230db6 0x4ec0e286050c12 0x1ac2f2870900da) (w 0x11ec259867d099e 0x1cba02ec7af11be 0x19f426785e50c86 0x187c4d381fd08f6)) (q (w 0xbc1a1806b819a 0x1743d781050012 0x14431805310de 0x1aa017c00110ca) (w 0x1ebc02e80770192 0xbc431886f0012 0x4432800500a6 0x14e0008864805f))))))))) (q (q (q (q (q (q (q (w 0x144017405d89c2 0x4fa035c86d00a3 0x1b63928391066a 0x2dc3a98377193d) (w 0x50425185030266 0x19443298b3916ba 0x27f43dd892301de 0x1fac3658ab1117a)) (q (w 0x1fb43f287e70fd2 0x1de27086351afe 0x104c3cf8c3d00b5 0x1f4c3bd85f90bfa) (w 0x10d46928a690e1e 0x210c14080df036a 0xbf427083770596 0x202202dc077060a))) (q (q (w 0x1b202dc05b036e 0x2af401380a10176 0x16c429830102c6 0x14c017819909c2) (w 0x9e436886700d6 0x16e013842711fd 0x1ae5be8027101d 0xc0405086f9008d)) (q (w 0x2a8c3c58c60808f 0x11c27f82170fbe 0x75c1058a1b031a 0x18f414081b500ca) (w 0x96c180842709b6 0x39ac00b8a68808f 0x2bc1f588c0802f 0x63400b85f90826)))) (q (q (q (w 0x1940eb820b1436 0xb3c4218281036a 0x86c1cc83bf008e 0x2f6412d830110d2) (w 0x66440780c9099a 0x219c035802f10ca 0x16c21380270002 0x214a00bc86d00a2)) (q (w 0x5c264847b01c6 0x46a78880804f 0xa2023c02f0012 0x13942738c411396) (w 0x109c18084fb11b2 0xbc0488017008e 0x353c40c405182ae 0x14413e405b8012))) (q (q (w 0x6640398c7a80a3 0xbc01384d900a6 0x351c023402780a2 0xbc013830104b6) (w 0x11e49f802780a2 0x169c0d68491058d 0x1364276819d0732 0x161c5088d9280cb)) (q (w 0x19c39080a7089a 0x26403c86bb0d5a 0x1fdc65f815f184a 0x2d54194825b020a) (w 0x13c514406b8602 0x54c0328ce70732 0x3ec1ea80750182 0xc94035816d0992))))) (q (q (q (q (w 0x21a412d830116aa 0x187c38e800d17b2 0x14c0cc884310d2 0xbc013804717b2) (w 0x5c23d802d0992 0x26c4068400d80a2 0x169c655862b0a82 0x110c30984cd0e3a)) (q (w 0x2232013c47b0992 0x11f408880270216 0x192402d80c902f6 0x2ecc5ec83430992) (w 0x444013402d8012 0x3240bd847d047a 0x2f64016880f0992 0x1440068bb30686))) (q (q (w 0x3600b802f0c92 0xd4272815f0039 0x21b200bc0df11b2 0x210a006c863001a) (w 0x34048805306fe 0x6200ecbb31572 0x1c54b84a5095a 0x340cc840d0c6a)) (q (w 0x1e029802f003a 0x1c0cc8d4f0c79 0x1e436802f003a 0xa040da89d90415) (w 0x5242a48a7e801b 0x1a00cc4e11166 0x2e84313401d804a 0x9663784c70c0a)))) (q (q (q (w 0x9e264822d0a39 0x219a016c47b02da 0x2a8c51b87ed106e 0x14c00e8c410e22) (w 0x784012402f9086 0xbc431886f000e 0x7400385cb002e 0x15c0aa402580a6)) (q (w 0x1824264816d025a 0x211423d8c6f0c0a 0x1c0f0802f004a 0x5c424402583ca) (w 0x210c2938004802f 0x794012801d00a6 0x21bc01b8842804b 0x14c00380250cf6))) (q (q (w 0x58c00b402f803a 0x742e5886f005e 0x1c01286870cf6 0x35ac125401780a6) (w 0x28dc39587eb06a2 0x32e437f84550eda 0x18d401080ad014e 0xc045c684ab0176)) (q (w 0x8627080390652 0x9a00bc1e5002d 0xd0c066402588f6 0x9e0828017003a) (w 0x135433083210055 0x21a400385930cf6 0x16e42f0402b802e 0x266c65c83910312)))))) (q (q (q (q (q (w 0xca42558d7908be 0x19c06c80dd065e 0x8401c8b8d0176 0x13840b1886f0602) (w 0x1a0c4fb81d88043 0xac0c7804509aa 0x58c0cc80070cf6 0x14c00b801d09c2)) (q (w 0x5c00385cb0042 0x8600e80530332 0x2e143fb81750049 0x60c17b815b0e46) (w 0x15cc31784c710d2 0x1c33d89d710ce 0x109c013861f002e 0xa015c021003a))) (q (q (w 0x24641a8819b049e 0xa43ef872b1562 0x1394273804101ca 0x31ba001c30100ce) (w 0xa62b988670d0e 0x2d7422f402f90d2 0x1bd40d38d8b0eda 0xc0403380030d06)) (q (w 0x1a1c01240038c6a 0x109c001815d10ce 0x7408f818f00a6 0x187c0178525002e) (w 0x18d40cc8007004e 0xe010802b10de 0xbf418286990e9d 0x16e465983a107e2)))) (q (q (q (w 0x2b0448e81610b76 0x77425481390c6a 0x2154002840d0162 0xc004800110ba) (w 0x172c05c805309c2 0x1544314021800e 0x172c270802102c6 0xc0298017000e)) (q (w 0x1bc18483988043 0xe0018862804f 0x65c1ff8573004d 0x219c3fb88690d0e) (w 0xddc1ac40278012 0x9a015c4e70b72 0x264010800703d2 0x2c41808701093e))) (q (q (w 0x1400e8199002e 0xb2001c0530006 0xa0409a40178d0e 0x9e001827c8043) (w 0x329a016c003101d 0x18cc4ba802105ee 0xdec50380e10e16 0x27ec196807113aa)) (q (w 0x400188650502 0x1c33d8027036a 0x21bc02e801d0332 0xbe2ec802c8043) (w 0x2400f40218042 0x746a680070b96 0x9c010802f0c92 0x5c4012401f90c6))))) (q (q (q (q (w 0x219c003802d0d0e 0x8a003c863003e 0x77c140800d0156 0x74206802b005a) (w 0x219400380050c6a 0xb42ec80010006 0x65443d40018332 0x432a400390e6)) (q (w 0x3600085f0800f 0x1c407401d9086 0x7e00081f4800f 0x21bc20c847101cd) (w 0x31c2f240218002 0x219a011c0010bce 0x6ca012c86b048e 0x262443640278002))) (q (q (w 0x2443580010066 0x7c013802310ce 0x21bc0108865000e 0x8e2d7812e8043) (w 0x2dd2016cce71885 0x8c40d402f8742 0x2192019c80b1032 0x132408940318062)) (q (w 0xa430480358002 0x1c54d8009004a 0xa619680310042 0xa423d802511fd) (w 0xa60188009084e 0x7c00486550065 0x401480210c6a 0x1fb468c886c8067)))) (q (q (q (w 0x37c0da82bf1546 0x133401640378042 0x10ac26c880116c2 0x2401b888911b2) (w 0xcb40108a9b01be 0x11ec01240218002 0x2401480330042 0x86421801f0062)) (q (w 0x132012c001199d 0x42f880010042 0xba014c8630043 0x2d5c283850b09ba) (w 0x1e1c3ef87ed0c9e 0x18d45058303007a 0x5f45d9402d82c6 0x84069886e805f))) (q (q (w 0x12a401640318002 0x1f4c1068de0805b 0x2a6c00c8a690666 0x406f863509c2) (w 0xcbc34d86028033 0x2a43de83030a8e 0x2e340e38aeb18ea 0x58c31a84e1039e)) (q (w 0x7a019c001081a 0x10c2958029005a 0x21b442180070062 0x8c2fd89e8805b) (w 0x58c00f81b504b6 0x210c0cc8007005a 0xc60128852805b 0x4061402d805a))))))) (q (q (q (q (q (q (w 0xe60008b60806f 0x74a01ec001018d 0x407940418002 0x11e00080f4808b) (w 0x432026c0010125 0x45bd404f8002 0x14e00080be80a3 0x219a000c0010189)) (q (w 0x114437402d805a 0x1565e5802c808b 0x389c48d81d10101 0xbcc15f837b0e16) (w 0x103401581b501be 0x84295886310ca 0x21ac31a832d000e 0x154022801f0012))) (q (q (w 0x210c4368043005a 0xb4674886e8043 0x18d4011886a8057 0x2400f80210056) (w 0x8c0cc402b8062 0x7c01480a30c6a 0x210c01880210056 0xa64348021801a)) (q (w 0x58c19684a915d5 0x8442d88751122 0x7c02080068057 0x11c01b402d8042) (w 0xc6232860b01fa 0x142016c02d10cd 0x6d46cb87b904a6 0x15fc5548b170c6a)))) (q (q (q (w 0xbc43140418b5e 0xacc00c4045805a 0x22943b287150f0a 0x215401f8525081a) (w 0x37c2d9802b10ba 0x18d4324802d09c2 0x6840194019808a 0xae3248845109a)) (q (w 0x9e437802710d9 0x1c00685b31085 0x9e4298027005a 0xb42d9800d0055) (w 0xbc31e402b8012 0xb402f802b10c6 0xb2013c043004e 0x2e4013402b80be))) (q (q (w 0x172c027886e804f 0x8ba017c021004e 0x3c0098b9d05f6 0x4c4435857f09c2) (w 0x15fc4298163118a 0x18d400484e10052 0xb4013802f000e 0x62013c02b001f)) (q (w 0x74013800f0012 0x134007c867004a 0x13c40b682108033 0x764368865001e) (w 0x401b82190355 0x185c0108039028e 0x2d4c0308cb88003 0x105415f870b1236))))) (q (q (q (q (w 0x37c29281b7036a 0x5c0074027881a 0x1fdc0418026802f 0x236421584d909ca) (w 0x1a1c004886310d6 0xa431a801f001e 0x1c196801d01be 0x74225801700d2)) (q (w 0x21b400680431086 0x7601e8182802f 0x29dc5938dcb0095 0x1c8c47588bd127a) (w 0x5c2bf86350e42 0x7c0fe803a804f 0x2400b85cb10de 0x8400784750c3a))) (q (q (w 0x2541e080108057 0x16bc29289ff1aaa 0x4600b857f0c6a 0xbdc2328aa300a5) (w 0x346400583750fda 0x5c00a821313fe 0xcb4015800f08ea 0x2c17d8010802b)) (q (w 0x3604435832d002e 0x5c1968015004e 0xa4421802b0012 0x8c446400b8032) (w 0x4601080171096 0x1c2c3708b5f0111 0x16d451788310092 0x236c181804d0b6e)))) (q (q (q (w 0x172c007832d1686 0x5c12d857f19c2 0xbdc0c38030802b 0x11ac27882e506ea) (w 0x5442685af13fe 0x2c12d80110afe 0x3c23a8009002e 0x34003802b0c6a)) (q (w 0x2e012885310ca 0x1a4a008c041002d 0x2c5429a87510036 0x2a8c45483ef15e2) (w 0x1fb43f2825f0a66 0xcb46db8d1b012a 0x15fc31a800f09f6 0xdec29285af0026))) (q (q (w 0x4e005801713fe 0x11ec3d7867d0039 0x8400780170b96 0xbdc0b68000802b) (w 0x96c5a184c9006a 0x3c23d886f002e 0x153454c89dc8003 0x1d2c54f846b1552)) (q (w 0x21342d785251aaa 0x15fc31a80090002 0x96c00a886f0052 0x600f800b002e) (w 0x236a00cc05f0015 0xbec4ee822f0b6e 0x1394273832d002e 0x8ba00dc00b11b2)))))) (q (q (w 0x6c5a18059050e 0x236403184e709ca 0xa400988771472 0x5c005844b01be) (w 0x1c42186350012 0xa000c0010032 0x13ec002886f002a 0xe000800b001e)) (w 0x442d801110b9 0x840048003003e 0x944204003804a 0x680010006)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h52 h58 h59 h63 h64 h78 h92 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3911,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1076,(R Z2058 u100 100),(R u57 Z2928 57)⟩,⟨⟨Z389,Z4126,Z389,Z389⟩,(R u57 Z1239 57),(R u124 Z2268 124),Z3304⟩,⟨Z558,Z1513,Z2444,Z3566⟩,⟨(R u78 Z819 78),Z1808,Z2765,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4019,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1128,(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨(R u65 Z450 65),(R (R Z1312 u28 28) u58 58),Z2330,Z3328⟩,⟨(R u92 Z610 92),(R u78 Z1546 78),Z2486,Z3614⟩,⟨Z927,(R u37 Z1908 37),Z2797,Z3791⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨(R u78 Z492 78),(R u92 Z1369 92),(R u78 Z2362 78),Z3432⟩,⟨(R u78 Z720 78),(R Z1601 u127 127),(R Z2589 u122 122),Z3651⟩,⟨(R Z959 u17 17),(R u37 Z1959 37),Z2839,Z3832⟩⟩,⟨⟨⟨Z179,Z4077,Z179,Z179⟩,Z1205,Z2214,Z3199⟩,⟨Z528,(R u21 Z1449 21),(R u63 Z2388 63),Z3509⟩,⟨Z795,Z1732,Z2644,Z3715⟩,⟨Z1001,(R u101 Z2000 101),Z2889,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1081 21),(R Z2063 u100 100),(R u121 Z2937 121)⟩,⟨⟨Z403,Z4134,Z403,Z403⟩,(R u57 Z1251 57),(R u37 Z2287 37),(R u124 Z3308 124)⟩,⟨Z567,(R Z1525 u14 14),(R (R Z2460 u44 44) u64 64),Z3572⟩,⟨Z894,(R (R Z1814 u97 97) u100 100),Z2770,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4025,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1133 21),Z2126,(R u124 (R u92 Z3088 92) 124)⟩,⟨Z463,(R u92 Z1325 92),Z2341,Z3337⟩,⟨(R u79 (R u78 Z645 78) 79),(R u63 Z1557 63),(R u121 Z2516 121),Z3618⟩,⟨(R Z931 u81 81),(R u37 Z1913 37),(R Z2803 u117 117),Z3817⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1189,(R Z2169 u122 122),Z3158⟩,⟨(R u78 Z498 78),(R u124 (R u92 Z1424 92) 124),(R u78 Z2368 78),Z3437⟩,⟨(R u79 Z754 79),(R Z1627 u28 28),Z2613,Z3666⟩,⟨Z971,(R u37 Z1970 37),(R (R Z2858 u117 117) u127 127),Z3841⟩⟩,⟨⟨⟨(R u78 Z284 78),(R (R Z4106 u36 36) u100 100),(R u78 Z284 78),(R u78 Z284 78)⟩,Z1216,Z2220,(R Z3209 u122 122)⟩,⟨(R Z538 u15 15),(R u85 Z1481 85),(R Z2404 u15 15),Z3515⟩,⟨(R u79 (R u78 Z805 78) 79),Z1756,(R u124 Z2675 124),Z3721⟩,⟨(R (R Z1014 u28 28) u52 52),Z2020,Z2899,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3929,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u57 Z2074 57),(R u121 Z2941 121)⟩,⟨⟨(R u1 Z421 1),Z4146,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 Z1277 121),(R u101 Z2310 101),Z3318⟩,⟨(R (R Z589 u28 28) u44 44),Z1533,Z2471,Z3578⟩,⟨Z899,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2778 u53 53),Z3778⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4034,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),(R u124 (R Z3099 u122 122) 124)⟩,⟨Z475,Z1341,(R Z2352 u14 14),Z3351⟩,⟨(R u79 Z656 79),(R u63 Z1566 63),Z2560,Z3635⟩,⟨Z943,(R u101 Z1935 101),Z2812,Z3824⟩⟩,⟨⟨⟨Z149,Z4063,Z149,Z149⟩,Z1194,(R (R Z2193 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u78 Z504 78),(R u124 (R u92 Z1433 92) 124),Z2372,Z3446⟩,⟨(R u79 Z771 79),(R (R Z1632 u28 28) u64 64),(R (R Z2619 u52 52) u59 59),Z3690⟩,⟨Z981,(R u101 Z1986 101),Z2869,Z3868⟩⟩,⟨⟨⟨Z289,Z4114,Z289,Z289⟩,Z1221,(R u124 Z2252 124),(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u79 Z545 79),(R u85 Z1490 85),(R u79 Z2415 79),Z3524⟩,⟨(R u79 Z810 79),(R (R Z1761 u97 97) u100 100),(R u124 Z2682 124),Z3746⟩,⟨Z1038,(R Z2034 u36 36),Z2908,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3933,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),(R u121 Z2093 121),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z440 65),Z1294,(R u101 Z2320 101),Z3323⟩,⟨(R u92 Z597 92),Z1541,Z2482,Z3598⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2793,Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1167 85),Z2148,(R u57 Z3112 57)⟩,⟨(R Z484 u14 14),(R (R Z1363 u28 28) u59 59),Z2356,Z3412⟩,⟨(R u78 Z706 78),(R u79 Z1585 79),(R (R Z2567 u52 52) u58 58),Z3642⟩,⟨Z953,(R u101 Z1939 101),(R u63 Z2823 63),Z3828⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4070,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1199,Z2201,Z3186⟩,⟨Z516,(R u124 (R u92 Z1439 92) 124),Z2382,Z3500⟩,⟨(R u79 Z775 79),(R u92 Z1651 92),Z2639,Z3708⟩,⟨Z989,(R u101 Z1996 101),(R (R Z2884 u52 52) u64 64),Z3876⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4120,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1227,(R u124 Z2259 124),(R u63 (R Z3237 u59 59) 63)⟩,⟨Z554,Z1501,(R Z2429 u127 127),Z3557⟩,⟨(R u78 Z814 78),Z1783,(R u124 Z2691 124),Z3756⟩,⟨(R u85 Z1060 85),Z2051,(R u57 Z2924 57),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3914,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1077 21),(R Z2059 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z400,Z4129,Z400,Z400⟩,(R u57 Z1242 57),(R Z2271 u100 100),Z3305⟩,⟨Z562,Z1515,Z2450,Z3568⟩,⟨Z822,Z1810,Z2766,Z3762⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4022 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1129,(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨Z455,(R (R Z1314 u28 28) u58 58),Z2332,Z3331⟩,⟨Z613,Z1548,Z2487,Z3615⟩,⟨Z928,(R u37 Z1909 37),Z2798,Z3792⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4053 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨Z495,(R u92 Z1372 92),(R u78 Z2365 78),Z3433⟩,⟨(R u78 Z721 78),Z1606,(R Z2591 u122 122),Z3661⟩,⟨(R Z962 u17 17),(R u37 Z1960 37),Z2842,Z3833⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R Z4103 u36 36) u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,Z1206,Z2217,(R Z3205 u122 122)⟩,⟨Z532,(R u21 Z1452 21),(R u63 Z2390 63),Z3510⟩,⟨Z796,(R (R Z1734 u33 33) u36 36),Z2645,Z3716⟩,⟨(R Z1010 u28 28),Z2009,Z2893,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1083 21),Z2064,(R u121 Z2938 121)⟩,⟨⟨Z404,Z4137,Z404,Z404⟩,(R Z1256 u17 17),(R u37 Z2291 37),(R u124 Z3309 124)⟩,⟨Z570,(R u78 Z1529 78),(R (R Z2461 u44 44) u64 64),Z3574⟩,⟨Z896,(R u37 Z1873 37),Z2771,Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4026,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1140 21),Z2135,(R u124 (R u92 Z3096 92) 124)⟩,⟨Z469,(R u92 Z1326 92),Z2343,Z3339⟩,⟨(R u79 (R u78 Z647 78) 79),Z1558,Z2541,Z3619⟩,⟨(R Z932 u81 81),(R u101 Z1932 101),(R Z2804 u117 117),Z3818⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,Z2170,Z3166⟩,⟨Z500,(R u124 (R u92 Z1427 92) 124),Z2369,Z3439⟩,⟨(R u79 Z755 79),(R (R Z1628 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3668⟩,⟨Z972,(R u37 Z1972 37),Z2859,Z3854⟩⟩,⟨⟨⟨Z286,(R (R Z4107 u36 36) u100 100),Z286,Z286⟩,Z1217,Z2221,(R Z3210 u122 122)⟩,⟨(R u79 Z539 79),(R u85 Z1482 85),Z2409,Z3517⟩,⟨(R u79 (R u78 Z806 78) 79),Z1757,Z2677,Z3722⟩,⟨(R (R Z1015 u28 28) u52 52),Z2025,Z2900,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3930,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z429,Z4150,Z429,Z429⟩,(R Z1282 u81 81),(R u101 Z2313 101),Z3319⟩,⟨(R (R Z590 u28 28) u44 44),(R u78 Z1536 78),Z2472,Z3579⟩,⟨Z900,(R u101 Z1889 101),Z2790,Z3780⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4035,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1158 85),(R (R Z2143 u44 44) u58 58),Z3105⟩,⟨Z479,Z1352,(R Z2353 u14 14),Z3357⟩,⟨(R u78 Z698 78),(R u63 Z1571 63),(R (R Z2562 u52 52) u58 58),Z3637⟩,⟨Z944,(R u101 Z1936 101),Z2813,Z3825⟩⟩,⟨⟨⟨Z155,(R (R Z4067 u36 36) u100 100),Z155,Z155⟩,Z1195,(R (R Z2194 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨Z505,(R u124 (R u92 Z1435 92) 124),(R u78 Z2373 78),Z3488⟩,⟨(R u79 Z772 79),(R u92 Z1637 92),Z2630,Z3694⟩,⟨Z982,(R u101 Z1987 101),(R (R Z2880 u52 52) u64 64),Z3873⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4115,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1222,Z2253,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z547,(R u85 Z1493 85),(R u79 Z2417 79),Z3525⟩,⟨(R u79 Z811 79),(R (R Z1762 u97 97) u100 100),(R u124 Z2684 124),Z3747⟩,⟨(R u21 Z1044 21),Z2045,Z2910,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3936,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u124 (R u121 Z3027 121) 124)⟩,⟨(R u65 Z443 65),Z1305,(R u101 Z2322 101),Z3325⟩,⟨(R u92 Z599 92),(R u78 Z1542 78),Z2483,Z3603⟩,⟨Z922,Z1905,Z2794,Z3786⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1168 85),Z2152,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u78 Z486 78),(R (R Z1364 u28 28) u59 59),Z2358,Z3417⟩,⟨(R u78 Z709 78),(R u79 Z1587 79),Z2579,Z3644⟩,⟨Z954,(R u101 Z1941 101),(R u63 Z2824 63),Z3829⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,Z1200,Z2205,Z3187⟩,⟨Z520,(R u124 (R u92 Z1440 92) 124),Z2383,Z3505⟩,⟨(R u79 Z776 79),Z1656,Z2641,Z3710⟩,⟨Z990,(R u101 Z1997 101),(R (R Z2885 u52 52) u64 64),Z3877⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4122,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1228,(R u124 Z2261 124),(R u124 Z3301 124)⟩,⟨(R u79 Z555 79),Z1504,Z2435,Z3559⟩,⟨(R u78 Z816 78),Z1785,(R Z2696 u100 100),Z3758⟩,⟨(R u85 Z1062 85),Z2052,(R u57 Z2925 57),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3916,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1078 21),(R Z2060 u100 100),(R u121 Z2935 121)⟩,⟨⟨Z401,Z4131,Z401,Z401⟩,(R u57 Z1245 57),Z2276,Z3306⟩,⟨Z565,Z1518,(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z823,Z1811,Z2767,Z3763⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1130 21),(R Z2112 u97 97),(R u121 Z3041 121)⟩,⟨Z459,(R u92 Z1316 92),Z2335,Z3333⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1553,(R u57 Z2490 57),Z3616⟩,⟨Z929,(R u37 Z1910 37),Z2799,Z3810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4054,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R Z2167 u122 122),(R u121 Z3150 121)⟩,⟨(R u78 Z496 78),(R u92 Z1375 92),Z2366,Z3434⟩,⟨(R u78 Z722 78),Z1608,Z2594,Z3663⟩,⟨Z968,(R u37 Z1961 37),Z2851,Z3835⟩⟩,⟨⟨⟨(R Z192 u100 100),(R (R Z4104 u36 36) u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,Z1214,Z2218,(R Z3206 u122 122)⟩,⟨(R Z533 u15 15),(R u21 Z1458 21),(R u63 Z2394 63),Z3512⟩,⟨Z797,(R (R Z1735 u33 33) u36 36),Z2646,Z3718⟩,⟨(R (R Z1011 u28 28) u52 52),Z2011,Z2897,Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3925,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u21 Z1085 21),(R u57 Z2067 57),(R u121 Z2939 121)⟩,⟨⟨Z405,Z4141,Z405,Z405⟩,(R u121 Z1271 121),(R u101 Z2304 101),(R Z3314 u127 127)⟩,⟨Z576,Z1530,Z2462,Z3575⟩,⟨Z897,(R u37 Z1875 37),(R Z2776 u53 53),Z3775⟩⟩,⟨⟨⟨Z87,Z4030,Z87,Z87⟩,(R u21 Z1142 21),(R (R Z2138 u44 44) u58 58),(R u124 (R u92 Z3097 92) 124)⟩,⟨Z473,(R u92 Z1328 92),Z2346,Z3340⟩,⟨(R u79 (R u78 Z648 78) 79),(R u63 Z1560 63),Z2548,Z3620⟩,⟨Z936,(R u101 Z1933 101),Z2806,Z3820⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,Z2188,Z3178⟩,⟨(R u78 Z502 78),(R u124 (R u92 Z1429 92) 124),(R u78 Z2370 78),Z3441⟩,⟨(R u79 Z761 79),(R (R Z1629 u28 28) u64 64),(R (R Z2616 u52 52) u59 59),Z3670⟩,⟨Z979,(R u37 Z1973 37),Z2862,Z3861⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z4110 u36 36) u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,Z1218,Z2222,(R u63 Z3227 63)⟩,⟨Z542,(R u85 Z1484 85),(R u79 Z2412 79),Z3519⟩,⟨(R u79 (R u78 Z807 78) 79),Z1758,(R u124 Z2678 124),Z3724⟩,⟨(R u92 Z1017 92),Z2031,Z2906,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3931,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z434 65),Z4152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u101 Z2316 101),Z3321⟩,⟨(R (R Z591 u28 28) u44 44),Z1539,Z2474,Z3589⟩,⟨Z901,(R u101 Z1891 101),Z2791,Z3782⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4038 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1159 85),Z2144,(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z480 u14 14),Z1353,(R Z2354 u14 14),Z3378⟩,⟨(R u78 Z699 78),(R Z1574 u15 15),(R (R Z2563 u52 52) u58 58),Z3639⟩,⟨Z945,(R u101 Z1937 101),(R u63 Z2814 63),Z3826⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,Z1196,(R (R Z2195 u44 44) u59 59),(R Z3182 u64 64)⟩,⟨Z512,(R u124 (R u92 Z1436 92) 124),(R u78 Z2374 78),Z3491⟩,⟨(R u79 Z773 79),(R u92 Z1643 92),Z2632,Z3696⟩,⟨(R Z983 u81 81),(R u101 Z1988 101),(R (R Z2881 u52 52) u64 64),Z3874⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4116,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1223,(R u124 Z2255 124),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u79 Z550 79),Z1496,(R u79 Z2421 79),Z3545⟩,⟨(R u79 Z812 79),Z1765,Z2686,Z3749⟩,⟨(R u21 Z1050 21),Z2046,Z2911,Z3903⟩⟩⟩,⟨⟨⟨⟨Z61,Z3938,Z61,Z61⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R u124 (R u121 Z3028 121) 124)⟩,⟨(R u65 Z446 65),(R (R Z1310 u28 28) u58 58),Z2325,Z3326⟩,⟨(R u92 Z601 92),(R u78 Z1543 78),Z2484,Z3608⟩,⟨Z923,(R u37 Z1906 37),Z2795,Z3787⟩⟩,⟨⟨⟨Z113,Z4042,Z113,Z113⟩,(R u85 Z1170 85),Z2154,(R u63 (R u57 Z3118 57) 63)⟩,⟨Z489,(R (R Z1365 u28 28) u59 59),(R u78 Z2359 78),Z3427⟩,⟨(R u78 Z718 78),(R u79 Z1591 79),Z2586,Z3645⟩,⟨Z956,Z1957,(R Z2829 u53 53),Z3830⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,Z1201,Z2207,Z3192⟩,⟨Z521,(R u92 Z1441 92),(R u63 Z2385 63),Z3506⟩,⟨Z777,Z1712,Z2642,Z3712⟩,⟨Z992,(R u101 Z1998 101),Z2887,Z3878⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4124,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1230,Z2262,(R u124 Z3302 124)⟩,⟨(R u79 Z556 79),Z1507,Z2437,Z3563⟩,⟨(R u78 Z817 78),(R (R Z1787 u33 33) u36 36),Z2753,Z3759⟩,⟨(R u85 Z1066 85),Z2053,(R u57 Z2926 57),Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),(R Z2062 u100 100),(R u121 Z2936 121)⟩,⟨⟨Z402,Z4133,Z402,Z402⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u124 Z3307 124)⟩,⟨Z566,(R Z1521 u14 14),(R (R Z2458 u44 44) u64 64),Z3570⟩,⟨Z883,(R (R Z1813 u97 97) u100 100),Z2768,Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4024,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1131 21),Z2117,(R u124 (R u92 Z3085 92) 124)⟩,⟨Z462,(R u92 Z1317 92),Z2340,Z3334⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1554,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3617⟩,⟨(R Z930 u81 81),(R u37 Z1911 37),(R Z2802 u117 117),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4055,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1188,(R Z2168 u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u78 Z497 78),Z1393,Z2367,Z3436⟩,⟨(R u78 Z723 78),Z1609,Z2606,Z3665⟩,⟨Z969,(R u37 Z1969 37),(R (R Z2856 u117 117) u127 127),Z3840⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R (R Z4105 u36 36) u100 100),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1215,Z2219,(R Z3207 u122 122)⟩,⟨(R Z534 u15 15),Z1470,(R u63 Z2399 63),Z3514⟩,⟨(R u79 (R u78 Z804 78) 79),Z1755,Z2674,Z3719⟩,⟨(R (R Z1013 u28 28) u52 52),Z2019,Z2898,Z3883⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3928 u36 36) u100 100),Z35,Z35⟩,(R u85 Z1103 85),(R u57 Z2070 57),(R u121 Z2940 121)⟩,⟨⟨(R u1 Z408 1),Z4144,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1274 121),(R u101 Z2307 101),Z3317⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1532 78),Z2465,Z3577⟩,⟨Z898,(R u37 Z1879 37),(R Z2777 u53 53),Z3776⟩⟩,⟨⟨⟨Z88,Z4032,Z88,Z88⟩,(R u21 Z1144 21),(R (R Z2140 u44 44) u58 58),(R u124 (R u92 Z3098 92) 124)⟩,⟨Z474,(R Z1339 u122 122),(R Z2351 u14 14),Z3341⟩,⟨(R u78 Z651 78),(R u63 Z1562 63),Z2551,Z3632⟩,⟨Z941,(R u101 Z1934 101),(R u63 Z2811 63),Z3823⟩⟩,⟨⟨⟨Z141,Z4061,Z141,Z141⟩,Z1193,(R (R Z2191 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u78 Z503 78),(R u124 (R u92 Z1430 92) 124),(R u78 Z2371 78),Z3443⟩,⟨(R u79 Z765 79),(R (R Z1631 u28 28) u64 64),(R (R Z2618 u52 52) u59 59),Z3689⟩,⟨Z980,(R u101 Z1985 101),Z2863,Z3866⟩⟩,⟨⟨⟨(R u78 Z288 78),(R (R Z4112 u36 36) u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,Z1220,Z2250,(R u63 Z3231 63)⟩,⟨(R u79 Z543 79),(R u85 Z1487 85),Z2413,Z3521⟩,⟨(R u79 Z808 79),(R (R Z1760 u97 97) u100 100),Z2680,Z3742⟩,⟨(R u92 Z1020 92),(R Z2033 u36 36),Z2907,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3932,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z437 65),Z4163,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1293,(R u101 Z2317 101),Z3322⟩,⟨(R u92 Z594 92),(R u78 Z1540 78),Z2479,Z3591⟩,⟨Z903,(R u101 Z1895 101),Z2792,Z3783⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1166 85),Z2145,(R u57 Z3111 57)⟩,⟨(R Z481 u14 14),Z1358,(R Z2355 u14 14),Z3403⟩,⟨(R u78 Z705 78),(R u79 Z1582 79),(R (R Z2565 u52 52) u58 58),Z3641⟩,⟨Z946,(R u101 Z1938 101),(R u63 Z2815 63),Z3827⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4069,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1197,Z2198,(R (R Z3184 u58 58) u64 64)⟩,⟨Z515,(R u124 (R u92 Z1438 92) 124),(R u78 Z2375 78),Z3495⟩,⟨(R u79 Z774 79),(R u92 Z1644 92),Z2636,Z3707⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),(R Z2883 u64 64),Z3875⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4117,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1224,Z2256,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u79 Z551 79),Z1500,(R u79 Z2426 79),Z3546⟩,⟨(R u79 Z813 79),Z1782,(R u124 Z2688 124),Z3752⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2047,(R u57 Z2923 57),(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4018,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R u124 (R u121 Z3029 121) 124)⟩,⟨(R u65 Z449 65),(R (R Z1311 u28 28) u58 58),Z2329,Z3327⟩,⟨(R u92 Z603 92),(R u78 Z1545 78),Z2485,Z3613⟩,⟨Z925,(R u37 Z1907 37),Z2796,Z3789⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),Z2158,(R u57 Z3124 57)⟩,⟨(R u78 Z491 78),(R (R Z1366 u28 28) u59 59),Z2361,Z3428⟩,⟨(R u78 Z719 78),(R u79 Z1596 79),(R Z2588 u122 122),Z3649⟩,⟨(R Z957 u17 17),Z1958,Z2838,Z3831⟩⟩,⟨⟨⟨Z178,Z4075,Z178,Z178⟩,Z1202,Z2211,Z3198⟩,⟨Z522,Z1447,Z2387,Z3508⟩,⟨Z794,Z1729,Z2643,Z3713⟩,⟨Z995,(R u101 Z1999 101),Z2888,Z3879⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4125,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1235,(R u124 Z2265 124),(R u124 Z3303 124)⟩,⟨(R u79 Z557 79),Z1511,Z2439,Z3564⟩,⟨(R u78 Z818 78),(R (R Z1788 u33 33) u36 36),Z2764,Z3760⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2057,(R u57 Z2927 57),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
