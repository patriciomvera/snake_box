import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2695528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454441230366) (lf 57349) (lf 57349)) (lf 7449485359) (lf 1531274456545771540) (lf 17249018073)) (node (node (lf 113811198713999) (lf 138553498501216) (lf 113811198713999) (lf 113811198713999)) (lf 12148170917) (lf 68725987057749) (lf 3547567)) (node (lf 100615985488007) (lf 139101174472877) (lf 194620404039779) (lf 3424567)) (node (lf 1026915284316102788) (lf 7315496973) (lf 139104127393965) (lf 3424615))) (node (node (node (lf 4630814725) (lf 117659824472116) (lf 4630814725) (lf 4630814725)) (lf 62126769446959) (lf 1761367) (lf 1711436586065690716)) (node (lf 1812127763) (lf 12819292327) (lf 139103053717709) (lf 3326231)) (node (lf 102815008776339) (lf 175926223011888) (lf 1062975421309026468) (lf 3342661)) (node (lf 100617059360903) (lf 7449731143) (lf 132507191861423) (lf 3482023))) (node (node (node (lf 1543626759) (lf 117660629778496) (lf 1543626759) (lf 1543626759)) (lf 132504104607919) (lf 123709622509781) (lf 1153060609606779068)) (node (lf 172037) (lf 136352328220840) (lf 6375989279) (lf 3178789)) (node (lf 1288081172555055126) (lf 125908377182341) (lf 132506789404901) (lf 3375445)) (node (lf 11879653543) (lf 62128917192781) (lf 141303419363537) (lf 3375485))) (node (node (node (lf 2751537157) (lf 123159530176596) (lf 2751537157) (lf 2751537157)) (lf 3691405331) (lf 14832853203) (lf 141303956119745)) (node (lf 2080563219) (lf 4094124085) (lf 193520556818512) (lf 3195179)) (node (lf 29140078370853) (lf 745549) (lf 62129722662957) (lf 3375457)) (node (lf 7315234853) (lf 6107603027) (lf 679987) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 100066832859176) (lf 1106053) (lf 1106053)) (lf 11879702695) (lf 121510599237843) (lf 1024123)) (node (node (lf 26939175837705) (lf 136354877866086) (lf 26939175837705) (lf 26939175837705)) (lf 12685058197) (lf 8389402717) (lf 3227913)) (node (lf 819742003734659206) (lf 1135012671898681516) (lf 59930162274341) (lf 3350935)) (node (lf 30239321546759) (lf 14832738501) (lf 1957999) (lf 3195245))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 62125695672361) (lf 1540278906820018198) (lf 14020088513050138345532)) (node (lf 12013707411) (lf 12282405033) (lf 1826911) (lf 3473689)) (node (lf 119857371898002) (lf 12953559217) (lf 1612349146651181126) (lf 3342663)) (node (lf 819750800968704134) (lf 16040730831) (lf 1974385) (lf 3391859))) (node (node (node (lf 10134560903) (lf 131954281152576) (lf 10134560903) (lf 10134560903)) (lf 132504104607917) (lf 123159866687700) (lf 25636585582)) (node (lf 5704425477) (lf 12819341499) (lf 123710025162959) (lf 3326245)) (node (lf 8191075032088930599054) (lf 1630279) (lf 132506789404841) (lf 3490133)) (node (lf 483373) (lf 12396716465226540220432) (lf 132507057660081) (lf 3506557))) (node (node (node (lf 92368641532038) (lf 136353669906516) (lf 92368641532038) (lf 92368641532038)) (lf 12550856883) (lf 16846151899) (lf 3187075)) (node (lf 3691241495) (lf 4362575925) (lf 123710025179297) (lf 3457327)) (node (lf 55528088969221) (lf 1794253) (lf 68726792429613) (lf 3490145)) (node (lf 12685025453) (lf 6107586579) (lf 2056371) (lf 131951059927056)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 11745419407) (lf 121510599237829) (lf 1007675)) (node (lf 10035389073414974177288) (lf 1499191) (lf 8389369933) (lf 3244301)) (node (lf 153933104447496) (lf 106115691372703) (lf 1603340847750348836) (lf 3473729)) (node (lf 56628540203047) (lf 14832738445) (lf 7584211023) (lf 3211631))) (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 62125695639569) (lf 119311441649815) (lf 141304224768189)) (node (lf 14161240211) (lf 16711606441) (lf 6510338135) (lf 3277083)) (node (lf 6241296397) (lf 1613893) (lf 128108608413863) (lf 3293515)) (node (lf 22542605918217) (lf 16040845519) (lf 62129722499121) (lf 3408249))) (node (node (node (lf 13355835527) (lf 1753174) (lf 13355835527) (lf 13355835527)) (lf 7084346957107568115856) (lf 6376104027) (lf 141304224751857)) (node (lf 46732801122309) (lf 16845889723) (lf 122609976598687) (lf 3309863)) (node (lf 106113677910161) (lf 1468229558850871302) (lf 136905372803241) (lf 3424599)) (node (lf 1532077) (lf 132506252353741) (lf 9445818464107209818288) (lf 3408255))) (node (node (node (lf 112161729937549) (lf 126458199326806) (lf 112161729937549) (lf 112161729937549)) (lf 1482805) (lf 1810525) (lf 3260675)) (node (lf 5838921751) (lf 8389140541) (lf 123709622460577) (lf 3375413)) (node (lf 10773348927599370608644) (lf 5436448837) (lf 139104396091621) (lf 3195235)) (node (lf 11611185293) (lf 14295916691) (lf 137454121795762) (lf 98966650126366)))) (node (node (node (node (lf 4630585349) (lf 100067638165556) (lf 4630585349) (lf 4630585349)) (lf 8781505959783715618958) (lf 990910679573217428) (lf 16846119099)) (node (lf 7674638256168252850316) (lf 170427993604118) (lf 139103053766869) (lf 3211543)) (node (lf 2080595987) (lf 1581121) (lf 130307497435301) (lf 3178821)) (node (lf 10847144912193109417990) (lf 5436465223) (lf 7449731119) (lf 3342703))) (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (lf 91882494649641645491191824) (lf 999917878962176150) (lf 141304224522429)) (node (lf 3556941843) (lf 16711688361) (lf 6376087639) (lf 3440925)) (node (lf 1279072875734843412) (lf 1459212463857246212) (lf 1071984270166999206) (lf 3293521)) (node (lf 1333088032240467976) (lf 1712209) (lf 1657386792661942320) (lf 3506553))) (node (node (node (lf 1122313) (lf 1966192) (lf 1122313) (lf 1122313)) (lf 3691421747) (lf 8255168603) (lf 141304224686273)) (node (lf 116558232961156) (lf 1548349) (lf 1585320401457348688) (lf 3424553)) (node (lf 105563922088080) (lf 127008023044231) (lf 1117024664621449384) (lf 3211615)) (node (lf 3288703013) (lf 1080987069898670284) (lf 1007699) (lf 3539327))) (node (node (node (lf 96216999387271) (lf 125359358771296) (lf 96216999387271) (lf 96216999387271)) (lf 1387141674136125476) (lf 68725718605909) (lf 3350935)) (node (lf 84023517546408279781031942) (lf 8389107757) (lf 9445746397715736690848) (lf 3506485)) (node (lf 125906229502117) (lf 6241755205) (lf 139104396091565) (lf 3424613)) (node (lf 15906218125) (lf 1744981) (lf 3080313) (lf 116558836432926))))) (node (node (node (node (node (lf 155653) (lf 131951999451166) (lf 155653) (lf 155653)) (lf 3154436111) (lf 1531270608053633044) (lf 16712016089)) (node (node (lf 96217938911367) (lf 126459138850916) (lf 96217938911367) (lf 96217938911367)) (lf 12148170901) (lf 6510321749) (lf 3383707)) (node (lf 118208171532423) (lf 139100905971885) (lf 15504023779) (lf 3473719)) (node (lf 1368103) (lf 14027432133) (lf 1080994217999302828) (lf 3457383))) (node (node (node (lf 9463472261) (lf 123157382692916) (lf 9463472261) (lf 9463472261)) (lf 62125695688721) (lf 52232641372183) (lf 1711436586065690684)) (node (lf 5570224147) (lf 12282290327) (lf 1008927827197329612) (lf 3375385)) (node (lf 120409073901723) (lf 21475369008) (lf 1062977070777794724) (lf 3211591)) (node (lf 127005875364007) (lf 7449862223) (lf 131407143362735) (lf 3506545))) (node (node (node (lf 2617434119) (lf 123158187999296) (lf 2617434119) (lf 2617434119)) (lf 132503030849681) (lf 136903762043093) (lf 1139548160517701820)) (node (lf 434197) (lf 4094124083) (lf 105784551419033653416149022) (lf 3195173)) (node (lf 1288081172555055118) (lf 116561924366468) (lf 136904835916005) (lf 3391829)) (node (lf 15637749925) (lf 53331750395921) (lf 141303419363505) (lf 3391869))) (node (node (node (lf 2751602697) (lf 125358553464916) (lf 2751602697) (lf 2751602697)) (lf 12282405043) (lf 16846135515) (lf 141303419248833)) (node (lf 3691175955) (lf 68723570860085) (lf 193520556802128) (lf 3244331)) (node (lf 55528357437477) (lf 745551) (lf 68727060930637) (lf 3408225)) (node (lf 7315365933) (lf 5704933395) (lf 1666398938913718322) (lf 1179664)))) (node (node (node (node (lf 1204357) (lf 105564391079976) (lf 1204357) (lf 1204357)) (lf 11879702671) (lf 119311307530437) (lf 8389615707)) (node (node (lf 44531361882121) (lf 138553901154406) (lf 44531361882121) (lf 44531361882121)) (lf 12148056213) (lf 68725718556749) (lf 3326217)) (node (lf 1543675913) (lf 106115691405495) (lf 1603340847750594628) (lf 3375425)) (node (lf 56628540153895) (lf 15906480325) (lf 7584211047) (lf 3244397))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (lf 62126769446957) (lf 1540282755446259734) (lf 1711436585126035516)) (node (lf 10403111059) (lf 16711606453) (lf 53332690034775) (lf 3490073)) (node (lf 119859250946194) (lf 12953559201) (lf 1612349146651181094) (lf 3162443)) (node (lf 1035923583082487942) (lf 14966972615) (lf 62129856946257) (lf 3539315))) (node (node (node (lf 11208302727) (lf 136352327729216) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 136354006221012) (lf 25636585566)) (node (lf 5704687637) (lf 12685107355) (lf 123710025162911) (lf 3211559)) (node (lf 8191210140627843104910) (lf 56630687948871) (lf 136904835915945) (lf 3539285)) (node (lf 483375) (lf 132506252353743) (lf 9445818464107210014928) (lf 3539325))) (node (node (node (lf 92368641532036) (lf 138552693194836) (lf 92368641532036) (lf 92368641532036)) (lf 12282388627) (lf 14698569883) (lf 3195139)) (node (lf 5838725143) (lf 68723839311925) (lf 141302345490593) (lf 3178801)) (node (lf 55528357404677) (lf 1794255) (lf 13429734148748914294828) (lf 3514795)) (node (lf 11879686285) (lf 12470404365078758055954) (lf 1859795) (lf 136349106503696)))) (node (node (node (node (lf 872488965) (lf 123156577386536) (lf 872488965) (lf 872488965)) (lf 16040452263) (lf 121510599237781) (lf 8255135803)) (node (lf 6493974569610265067656) (lf 170427993702438) (lf 105181121531399715726983244) (lf 3293453)) (node (lf 18790662152) (lf 106115691307167) (lf 130307497681061) (lf 3506497)) (node (lf 56628540137479) (lf 15906480269) (lf 7584210991) (lf 3244399))) (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 62126769446929) (lf 122609976631495) (lf 139105067180253)) (node (lf 7748434236364146507923) (lf 12953493673) (lf 53332690001951) (lf 3326235)) (node (lf 6241624085) (lf 55531042086981) (lf 127008828350631) (lf 3342667)) (node (lf 26940786663433) (lf 14966972559) (lf 1657386792662171728) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (lf 8855301943827497320616) (lf 6241869907) (lf 141304224751841)) (node (lf 117110136283283) (lf 12550824091) (lf 1008928926708908190) (lf 3326247)) (node (lf 123705863954577) (lf 127008023109831) (lf 1080992019110461608) (lf 3490135)) (node (lf 1532079) (lf 123709085556881) (lf 9445818464106941382832) (lf 3441023))) (node (node (node (lf 112161729912964) (lf 131955757547606) (lf 112161729912964) (lf 112161729912964)) (lf 33538661834789) (lf 53332555817045) (lf 3293443)) (node (lf 47832446984211) (lf 4094074925) (lf 9445746397716005191888) (lf 3391797)) (node (lf 125905692598437) (lf 6241787981) (lf 132507057823949) (lf 3342691)) (node (lf 15906218149) (lf 14698602707) (lf 2039929) (lf 100066161770526)))) (node (node (node (node (lf 4630618117) (lf 105565196386356) (lf 4630618117) (lf 4630618117)) (lf 1450033) (lf 972894631594852500) (lf 138555311210682)) (node (lf 7674638256168252850312) (lf 1396146124410372118) (lf 123709890928845) (lf 3227927)) (node (lf 3959676955) (lf 175926223011888) (lf 1062977070778040516) (lf 3195205)) (node (lf 127005338443943) (lf 6376005711) (lf 13503521126143398363182) (lf 3375473))) (node (node (node (lf 1543577607) (lf 138550679928886) (lf 1543577607) (lf 1543577607)) (lf 106114751783081) (lf 972895731106496662) (lf 139104127525053)) (node (lf 5704425491) (lf 105565331554472) (lf 6376087583) (lf 3490077)) (node (lf 10478164998019837231116) (lf 1459221259950268420) (lf 1044962122311188646) (lf 3342673)) (node (lf 1333091880732508168) (lf 62128917192783) (lf 1657386792527724592) (lf 3539321))) (node (node (node (lf 1140924423) (lf 2031736) (lf 1140924423) (lf 1140924423)) (lf 3959857203) (lf 6376087579) (lf 141304224555201)) (node (lf 116560313360530) (lf 35738222026805) (lf 1585320401457348688) (lf 3457321)) (node (lf 123158188531870) (lf 117661570228358) (lf 1941613) (lf 3293535)) (node (lf 4094042157) (lf 1080978823360118928) (lf 1007667) (lf 86871082516496))) (node (node (node (lf 113809185431687) (lf 126458870415456) (lf 113809185431687) (lf 113809185431687)) (lf 1387141674136125460) (lf 6241869909) (lf 3416479)) (node (lf 100615985488019) (lf 139101174472891) (lf 9445746396616225063072) (lf 3522869)) (node (lf 125906229436549) (lf 7315497029) (lf 132507057627309) (lf 3457381)) (node (lf 8707709976289488437388) (lf 46734814781461) (lf 3080313) (lf 117658348077086))))) (node (node (node (node (node (lf 155655) (lf 136350046027806) (lf 155655) (lf 155655)) (lf 7449468967) (lf 12544200348022960848916) (lf 140754200363224)) (node (node (lf 113811198828687) (lf 136354743648356) (lf 113811198828687) (lf 113811198828687)) (lf 103915996995749) (lf 68725987057741) (lf 3178761)) (node (lf 118209782210711) (lf 864795044787683500) (lf 1876069) (lf 3506487)) (node (lf 30239724216359) (lf 14832771277) (lf 1135039063399170220) (lf 3539303))) (node (node (node (lf 10000343173) (lf 125356405981236) (lf 10000343173) (lf 10000343173)) (lf 35737416605737) (lf 1540282755446358086) (lf 1711436586065559612)) (node (lf 10134659219) (lf 855784546461073558) (lf 1135030266232520908) (lf 3408153)) (node (lf 120409073868947) (lf 175926223011888) (lf 1892455) (lf 3227975)) (node (lf 127005338427527) (lf 14027448519) (lf 131957436039342) (lf 3539313))) (node (node (node (lf 4764917767) (lf 125357211287616) (lf 4764917767) (lf 4764917767)) (lf 106114751766697) (lf 136904298930391) (lf 1153060608667254972)) (node (lf 696341) (lf 8254890043) (lf 123710025195735) (lf 3227941)) (node (lf 88521357615255) (lf 125358017388676) (lf 128108608659625) (lf 3424597)) (node (lf 8560081976655523119240) (lf 62128917192721) (lf 132507057856721) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 126458065109076) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12550840499) (lf 14832853147) (lf 1157563658807279808)) (node (lf 5838659603) (lf 8389107771) (lf 123710025212121) (lf 3309867)) (node (lf 29139809902597) (lf 181425459019852) (lf 68727060930605) (lf 3440993)) (node (lf 7315234829) (lf 6107619411) (lf 2056419) (lf 116557896908816)))) (node (node (node (node (lf 1204359) (lf 1376296) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 121510330785989) (lf 8389615675)) (node (node (lf 44533509398537) (lf 136355548954736) (lf 44533509398537) (lf 44533509398537)) (lf 103915996881045) (lf 6241820749) (lf 3178765)) (node (lf 153933104447496) (lf 106115691405471) (lf 1603340847750594596) (lf 3408193)) (node (lf 56627600613383) (lf 13758931085) (lf 62129856897103) (lf 3309933))) (node (node (node (lf 11074117765) (lf 1490998) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 119311441748167) (lf 141304224768237)) (node (lf 12013723795) (lf 12953510057) (lf 6510338139) (lf 3522841)) (node (lf 6241345557) (lf 12953460897) (lf 1612345298024710182) (lf 3195211)) (node (lf 1384489) (lf 16040714439) (lf 62129856946225) (lf 3252619))) (node (node (node (lf 13355786375) (lf 138551351017536) (lf 13355786375) (lf 13355786375)) (lf 132504104607913) (lf 136354476007638) (lf 25636487262)) (node (lf 3556941829) (lf 16845873339) (lf 123710025097375) (lf 3227943)) (node (lf 8191210140627843072142) (lf 56630687883271) (lf 136905372803301) (lf 3359063)) (node (lf 163831125229612) (lf 123709085573265) (lf 9445818464107210014896) (lf 3359103))) (node (node (node (lf 5167521805) (lf 123159664394326) (lf 5167521805) (lf 5167521805)) (lf 12550824083) (lf 16846119067) (lf 3227907)) (node (lf 3691175943) (lf 4362575917) (lf 123709890961617) (lf 3211569)) (node (lf 55528894275589) (lf 14631420108) (lf 13429788193594314162220) (lf 3539297)) (node (lf 15906250925) (lf 14430150867) (lf 1859763) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 131952670539816) (lf 1409359877) (lf 1409359877)) (lf 16040583343) (lf 119311307415701) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 170427993702422) (lf 123709890978005) (lf 3211535)) (node (lf 18790645768) (lf 105015911309471) (lf 130307766132933) (lf 3522881)) (node (lf 10846928735012546469894) (lf 8707854109071898083468) (lf 7449927759) (lf 3285391))) (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (lf 91880723694654925561987088) (lf 118211661586583) (lf 139105067180221)) (node (lf 1220629) (lf 16711688373) (lf 6510338127) (lf 3375389)) (node (lf 1279055281267048460) (lf 46734412128261) (lf 131407143297191) (lf 3211601)) (node (lf 26940786647049) (lf 16040714383) (lf 1657386792662171696) (lf 3449251))) (node (node (node (lf 13355901063) (lf 1867876) (lf 13355901063) (lf 13355901063)) (lf 8855234388183685070992) (lf 8255152219) (lf 141304224751809)) (node (lf 117110136283269) (lf 16845856923) (lf 1843297) (lf 3375401)) (node (lf 123708011454623) (lf 118211393151111) (lf 1117020816129425576) (lf 3539287)) (node (lf 12483674284) (lf 132505178579089) (lf 9445818463007429755056) (lf 3473791))) (node (node (node (lf 9961593105864873598982) (lf 136353804124246) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 33538661720085) (lf 68725987057755) (lf 3318163)) (node (lf 47832447049751) (lf 68723570810925) (lf 9445746397716005191840) (lf 3424565)) (node (lf 125906229469349) (lf 7315529805) (lf 132507057823917) (lf 3375461)) (node (lf 12684992653) (lf 14430134419) (lf 3080313) (lf 105563719991326)))) (node (node (node (node (lf 2483200005) (lf 1474612) (lf 2483200005) (lf 2483200005)) (lf 35737416622121) (lf 990909030104334484) (lf 2072701)) (node (lf 7674638256168252833928) (lf 12282388647) (lf 139103322218709) (lf 3277079)) (node (lf 6107160603) (lf 175926223011888) (lf 1062977070778040484) (lf 3227973)) (node (lf 127005875314855) (lf 7449747535) (lf 132507192058063) (lf 3408241))) (node (node (node (lf 2617319431) (lf 1572928) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 999917878962077846) (lf 1153060609606910172)) (node (lf 3556941843) (lf 136351657132200) (lf 6376054863) (lf 3522845)) (node (lf 1279072875734794252) (lf 125908377247941) (lf 1071984270166769830) (lf 3162451)) (node (lf 1333091880732491784) (lf 53331750412305) (lf 141303419363565) (lf 3187075))) (node (node (node (lf 2751537159) (lf 2064508) (lf 2751537159) (lf 2751537159)) (lf 3557187603) (lf 8255135771) (lf 141303956250849)) (node (lf 116560313360516) (lf 4362575931) (lf 193520556818524) (lf 3522857)) (node (lf 123158188531856) (lf 126457663250566) (lf 68727060930661) (lf 3318163)) (node (lf 7315267629) (lf 1728595) (lf 811091) (lf 92368640737296))) (node (node (node (lf 96217938927759) (lf 131956428636256) (lf 96217938927759) (lf 96217938927759)) (lf 1387137825643986964) (lf 8389369947) (lf 3449251)) (node (lf 118208171532435) (lf 139100906021045) (lf 1859683) (lf 3359031)) (node (lf 810742502202318980) (lf 5167947789) (lf 139104127590605) (lf 3539301)) (node (lf 1433647) (lf 51132995510293) (lf 3080313) (lf 123155906297886))))) (node (node (node (node (node (lf 141838207991812) (lf 98967321215016) (lf 141838207991812) (lf 141838207991812)) (lf 11142328842871013425166) (lf 1531274456545656852) (lf 2056315)) (node (node (lf 927837190414786694) (lf 138553766936676) (lf 927837190414786694) (lf 927837190414786694)) (lf 12685058213) (lf 6510321741) (lf 3211529)) (node (lf 118209782145159) (lf 1135012671898730676) (lf 59930162520101) (lf 3522871)) (node (lf 56628003282983) (lf 15906513101) (lf 1135037413527748780) (lf 3178861))) (node (node (node (lf 11074084997) (lf 131953475846196) (lf 11074084997) (lf 11074084997)) (lf 26941055115281) (lf 1540282755446358038) (lf 14020088513050138345532)) (node (lf 10403094675) (lf 12953510069) (lf 1135028616763703500) (lf 3424537)) (node (lf 102265185853586) (lf 12953575601) (lf 61029808136231) (lf 3293511)) (node (lf 127005875298439) (lf 14966989007) (lf 131407076245678) (lf 3359091))) (node (node (node (lf 4765048839) (lf 126456722931776) (lf 4765048839) (lf 4765048839)) (lf 106114751766673) (lf 136904298930389) (lf 210014909087838)) (node (lf 3556941829) (lf 8254873627) (lf 123710025195679) (lf 3309861)) (node (lf 122606352326799) (lf 125358554259588) (lf 136905372803303) (lf 3473749)) (node (lf 385069) (lf 12396644407632502292496) (lf 132507057856689) (lf 3441021))) (node (node (node (lf 92368171745412) (lf 131955623329876) (lf 92368171745412) (lf 92368171745412)) (lf 12148170899) (lf 14967070931) (lf 3162371)) (node (lf 2080563207) (lf 35738221977645) (lf 123710025212065) (lf 3326251)) (node (lf 55528894308389) (lf 1695949) (lf 68726792429645) (lf 3473761)) (node (lf 11879686309) (lf 5839151123) (lf 2056403) (lf 123154966773776)))) (node (node (node (node (lf 9798992004) (lf 116559507521576) (lf 9798992004) (lf 9798992004)) (lf 12819226791) (lf 117112149942421) (lf 1007707)) (node (node (lf 10035244958226898321416) (lf 138555109113976) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 846776247694688404) (lf 8389369941) (lf 3195149)) (node (lf 18790662164) (lf 106115691372719) (lf 1603336999258325028) (lf 3440961)) (node (lf 30239724199943) (lf 15906611405) (lf 62129856897071) (lf 3342701))) (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (lf 62126769446953) (lf 122610110881991) (lf 141304224768221)) (node (lf 12013756563) (lf 16711688375) (lf 53332690001999) (lf 3244315)) (node (lf 4093812749) (lf 9445602264933595480224) (lf 1612349146650951718) (lf 3244363)) (node (lf 26940786663461) (lf 13893165199) (lf 62129856716849) (lf 3375481))) (node (node (node (lf 11208351879) (lf 1736788) (lf 11208351879) (lf 11208351879)) (lf 132504104607889) (lf 136354476007636) (lf 210014909087838)) (node (lf 5704687637) (lf 12819325107) (lf 122610245099679) (lf 3260711)) (node (lf 8191210140077751713934) (lf 1468220762757849094) (lf 132506789388457) (lf 3408215)) (node (lf 1433773) (lf 132505178595473) (lf 8892402629997261095088) (lf 3383707))) (node (node (node (lf 9887797121270329483268) (lf 125358687682646) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 837769598330101906) (lf 9224371956933029675162) (lf 3252619)) (node (lf 5838659591) (lf 68723839311917) (lf 123709890961569) (lf 3326257)) (node (lf 10773348923201055662084) (lf 1679437) (lf 13429788191944442740780) (lf 3162467)) (node (lf 12684992677) (lf 14698586323) (lf 1728691) (lf 92369580261406)))) (node (node (node (node (lf 2483101701) (lf 138549740404776) (lf 2483101701) (lf 2483101701)) (lf 16040452239) (lf 990910679573217476) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 1396146124410372118) (lf 139103322218715) (lf 3522833)) (node (lf 1269787) (lf 105015642808479) (lf 128108474179749) (lf 3547567)) (node (lf 10847144907794660253702) (lf 1695823) (lf 7449927727) (lf 3309935))) (node (node (node (lf 7231862348606289805445) (lf 131953610063926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 91882494582086001678942224) (lf 999917878962176198) (lf 141304224653533)) (node (lf 172051) (lf 16711590057) (lf 6510338079) (lf 3391773)) (node (lf 1279072873453092876) (lf 55531042021381) (lf 1071984270166999238) (lf 3244369)) (node (lf 1333091880732508196) (lf 8781650092566125265038) (lf 13577312605488510795824) (lf 3473785))) (node (node (node (lf 13356032135) (lf 1884262) (lf 13356032135) (lf 13356032135)) (lf 1466419) (lf 6376087635) (lf 141304224686305)) (node (lf 98966046916740) (lf 9224227824150620029082) (lf 53332690051153) (lf 3408169)) (node (lf 123708011454609) (lf 127007486173319) (lf 1117024664621465768) (lf 3342685)) (node (lf 1417261) (lf 132506252353681) (lf 1007715) (lf 3506559))) (node (node (node (lf 87420906365063) (lf 138552827412566) (lf 87420906365063) (lf 87420906365063)) (lf 11363464594523139899412) (lf 6510321755) (lf 3326211)) (node (lf 47832446984199) (lf 8389107765) (lf 9445746397716005126304) (lf 3473717)) (node (lf 125905424130181) (lf 5436448781) (lf 139104396091597) (lf 3391845)) (node (lf 15906349229) (lf 981902380739747986) (lf 3080313) (lf 1294366)))) (node (node (node (node (lf 4630683653) (lf 116560312827956) (lf 4630683653) (lf 4630683653)) (lf 62125695688745) (lf 990910679573102740) (lf 68726792364093)) (node (lf 1543675923) (lf 12282388631) (lf 139103322218701) (lf 3293463)) (node (lf 10404369013426501148690) (lf 21475369020) (lf 1044961022799544484) (lf 3293509)) (node (lf 127004935774343) (lf 6375989319) (lf 132507192058031) (lf 3457393))) (node (node (node (lf 4764803079) (lf 116561118134336) (lf 4764803079) (lf 4764803079)) (lf 106114751783057) (lf 999917328870719638) (lf 1153060609606910140)) (node (lf 46732801122323) (lf 136352328237224) (lf 6376054815) (lf 3359007)) (node (lf 1302559) (lf 125907840311429) (lf 1071983720075411622) (lf 3277139)) (node (lf 11342766245) (lf 62127843434513) (lf 132507192107217) (lf 3219847))) (node (node (node (lf 1140924421) (lf 117661971955796) (lf 1140924421) (lf 1140924421)) (lf 3959873587) (lf 14967087323) (lf 141303956250817)) (node (lf 1237015) (lf 68723839311931) (lf 1585320401457348688) (lf 3162411)) (node (lf 1351717) (lf 647245) (lf 62129722662989) (lf 3342687)) (node (lf 4094009381) (lf 5839167571) (lf 811059) (lf 100065222246416))) (node (node (node (lf 113810124972175) (lf 136354475212896) (lf 113810124972175) (lf 113810124972175)) (lf 1387141674136010772) (lf 53332555767885) (lf 3514795)) (node (lf 118209782145171) (lf 139101174472885) (lf 6913040483) (lf 3408183)) (node (lf 1026919682631073957) (lf 7315628109) (lf 139104127590573) (lf 3359079)) (node (lf 3288719399) (lf 1531274456545771588) (lf 17249018089) (lf 125354929586206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224635387b50ec9 0x109a449c6090c95 0x17641ff489587be 0x176432548978c42) (w 0x226e3e287769133 0x1a8c341874d0855 0x10aa44fc113113b 0x32c13d44b38966)) (q (w 0x1d32451c2591143 0x1f3c37e48a58f9e 0xa54454c6a3114f 0x32c455c259021e) (w 0x22be25b8892915b 0x1d8c458c7c50f85 0x22d626e86211167 0x22de02e8061000d))) (q (q (w 0x5bc0e681850525 0x19a433786c10dc6 0x22e600386670cda 0x14e245dc217010d) (w 0x3c408748bd8bda 0x23062c58648917f 0xdb4039807b012d 0x15c4019834480f7)) (q (w 0x185431e84170832 0x29c09348c387de 0x231e45286a2918b 0x176c14a48c9884e) (w 0x1c14466c64b1197 0x1d4c33e867f0fa6 0x178421348cf8ea2 0x18f42f3841891a3)))) (q (q (q (w 0x235612c829491a7 0x1f0446bc7cf0f99 0x236e062810c91b3 0xba446ec0c304f5) (w 0x3ac25948df8bc2 0x1b3e3ca86ce8967 0x210a470c7d10c99 0x2132471c6550ca6)) (q (w 0x238e47188810cc2 0xc36186831303a9 0x1ada189c4ff0a51 0x1f3c3d746b78f8a) (w 0x17ea472c5f90f9a 0x1d94473c67d0f66 0x20140aa884a91d3 0x1ed435c48eb90fe))) (q (q (w 0x9dc09e88ed8dea 0x23be3e2870c84ef 0x1d82478c7bf0e59 0x1384479c7cd0f9e) (w 0x1a0c3d385e291eb 0x1a0c3e6864a8f4f 0x1bd247cc70b11ef 0x229c37848fb8f6a)) (q (w 0x23fe3e2874291fb 0x1dac3b449018ec6 0x1bca482c7131207 0x137a483c31b11de) (w 0x47a26fc7d71206 0x191a163c45d058e 0x1ed43a2445d8c12 0x4f420286b91213))))) (q (q (q (q (w 0x19fc37c827c880b 0x1764323490b8e92 0x243e33f87d6921b 0x1d0c33d876309c5) (w 0x244e3d885fa9223 0x245e3a189158cf6 0x192248cc3df0806 0x1f3c385491b8c12)) (q (w 0x239e473870e923b 0x1c2c191491f8646 0x248e3e686831243 0xa4c492c8a70e15) (w 0x9fa494c323124f 0xc6e18d870f11f6 0x1bca122c24503a9 0x245612c827d122a))) (q (q (w 0xa4a495c017002a 0x1bf414942038406 0x24be12c827c925b 0x19223cdc7cf0f35) (w 0x15c432249318bb6 0x19d633a869e9267 0x1cc234fc67f0d75 0x7341b286e50eba)) (q (w 0x24d6069800e8d77 0x1b9a49bc2ff0c81 0x1ec2373c1cd0cf2 0x109249cc6f30f8a) (w 0x177c287493b9132 0x24fe30b81d4927b 0x193234dc7ad0d35 0x19e435049418b16)))) (q (q (q (w 0x250e3e286f28d43 0x1be24a2c5770c89 0x100a4a3c7490ed6 0x1e843a3490b9216) (w 0x252628784030ef6 0x193248ec91d0f99 0x2444203494b9246 0x25363b587489223)) (q (w 0x1912275c4eb0c81 0x1ed43d9494f8ab6 0x23fc3d849518e1e 0x25563e7877e92a7) (w 0x192a4abc60f0c95 0x185423749598bb6 0x257624f84f292b7 0x7324afc5e10805))) (q (q (w 0x1e6c3e646e58dca 0xdb24b0c6490f37 0x176c13e49638712 0x1f3437989658c96) (w 0x1c2c38686830cf6 0x248c46049678646 0x25a644c84269247 0x9ba4b5c35310a1)) (q (w 0xae415a81a903a6 0x1a0c37e829892db 0xc7a4b7c27b0de2 0xbc414b8971924a) (w 0x95c056896d107a 0x1264231885d0be2 0x106420d838906da 0xa8c41680df0306)))))) (q (q (q (q (q (w 0x964174896e92e7 0x74c231861a92df 0x19544b681a90be2 0x20744b7883d0572) (w 0x3c01980d5082e 0x20b44b980b5014a 0x60c21c80df0546 0x1f1a4b7c60507da)) (q (w 0x189413d897391f6 0x25d6061848905ee 0x1f1a4bbc2590c12 0x25cc31249798f6a) (w 0x17c40b3860704fe 0x20b4158829d101a 0x24d24bdc2f712ee 0x25ec40e893581aa))) (q (q (w 0x146c20d8855016a 0x12841c7838910ba 0xfb4238845f06da 0x25ee244897a92fb) (w 0x25fe0b3822f0635 0x7040df81fb03a9 0xba44bf880d0336 0x185c318883d10b2)) (q (w 0x25ec42e86550ca2 0xcf41c5838d10aa 0x20742f8846906da 0xcc00780d30152) (w 0x25f420c8417016a 0x213c1f6860512de 0x14cc298805706b6 0x25be386831e8c63)))) (q (q (q (w 0x9ec4bdc6f30cf6 0x18924c0c25912fb 0x195442049838912 0x261617b82e910ee) (w 0x1944439822f1251 0x156c28e886e930f 0x9e4315815f02ce 0x1c3433d86f30f86)) (q (w 0x21dc24082eb063e 0x18924c3c259130e 0x86c19249898c12 0x263630486229317) (w 0x263e0e984690c35 0x10e44c8c4a90c95 0xa6414980df0bb6 0x1c2c34186fd0f9a))) (q (q (w 0x1a0c49649938646 0x2656385831e925b 0x9644cbc9710525 0x23bc3e1499985d2) (w 0x1bcc3e286d69337 0x1b643da870e933b 0x17c43178418933f 0x268e30c85f09343)) (q (w 0x1d344d2c4b10849 0x178413d49a78d06 0x26ae052800e9353 0x26b61b288f10f21) (w 0x1d4c49d49af8b36 0x1c1433e867f0fa6 0x26c625882930e02 0x1f4c3a8c7b50ea1))))) (q (q (q (q (w 0x176c2f0864b084a 0xc924d8c4b11362 0x1ed438049b385d2 0xa4c4dbc7d3136b) (w 0x1eb433649b98c96 0x147c0f985849377 0xc0c0ea49bd8a36 0x27063da86d8937f)) (q (w 0x1cba4dfc2fd137d 0x26ee1b280071376 0x26f2459c8b30c49 0x96413c49c38682) (w 0x271e3e18622938b 0x1d024e4c7ad0e5d 0x15f428e49a7934e 0x27362ef82929397))) (q (q (w 0x143a4e7c2590525 0x23cc32549d182ce 0x19de33c867693a7 0xa4a33cc2670165) (w 0x275e1ff89d58bc2 0x1ddc1ff85dd0a15 0x17c23bbc67b0e86 0x166c32449d984d2)) (q (w 0x1c0433e87d313b7 0x1c064dc8293096a 0x137e45784b709bd 0x1c144eec76b0ea5) (w 0xa0414e82ba93bf 0x278e25884dc93c3 0x13724f2c167036d 0x10943a686830ec2)))) (q (q (q (w 0x27a624083df13cf 0x100a4f5c6090c41 0x18542f849ed8bba 0x120c067840093df) (w 0x27ce0b3851093e3 0x27d626e8905063d 0x27de41a855d106d 0x32c12c82eb12f9)) (q (w 0x273a4fcc825108a 0x1f044fdc6830dfa 0x27e24ffc81d13fb 0x18842ad855d0a3a) (w 0xdb24fcc48113fe 0x174c2e683a50af6 0x22ce45984dc93ff 0x28062e981ed0b95))) (q (q (w 0xc8a501c4430c09 0x7040d44a05845e 0x266c3114a078412 0xbac505c3251413) (w 0x10ac4ef8296941b 0x12c441680f104b2 0xad4507c81d0692 0x20b2508c183055e)) (q (w 0x284e1a489b19362 0x16ac2704a158306 0x1f0c3b486470c46 0x1a0c33d867f0f9a) (w 0x1824385870d0e26 0xc94117880c8b57 0x12c440e82eb0b56 0x122426e45ab907a))))))) (q (q (q (q (q (q (w 0x282a50cc761142f 0x174c2e5821b0ab6 0x14d429883a510b2 0x271e33d89c69417) (w 0x20741758a0b06b5 0xaac2d5883d00ae 0x21445088609142a 0x16ac0ce89b08b57)) (q (w 0x16ae0c1834910a2 0x25d2356c6810d59 0x280c42749b184b2 0x16ae29885ab1417) (w 0x209a508c3c509c1 0x286e2ad855d0b9a 0x174c3b183b909c5 0x27e43e188270cf6))) (q (q (w 0x286c30488278c42 0xae40df81c11032 0x14d42988183056e 0x27e60ce84810a66) (w 0x70428e855b104d 0x209430482b9037e 0x14d429881831032 0x27e40ce84810a66)) (q (w 0x209648487c69033 0x1d2431285d90801 0x1be433e867f0f8e 0x1b8c0e646f58dea) (w 0x1c336866f0dc7 0x209e4fe882c8e93 0x27e6337866d000d 0x67441382f70c49)))) (q (q (q (w 0x206430484810306 0x1d142004819856e 0x9ec3e385e10cfa 0x1002413c6f50c4a) (w 0x10024d3c3df134e 0x286e13e89fd8bc2 0xcba50ec6f30e86 0x209a50fc20f0412)) (q (w 0x1204510c60905ee 0x28962d58a238196 0x2ca510c0cb1441 0x17c4007861b08da) (w 0x74c140828b02f6 0x1fc41dc84de944f 0x11b44de814f0ba6 0x25b42f8861b06d2))) (q (q (w 0xaec0be800b006a 0x8441078209144e 0x18740d481cf03a6 0x174c1c3858689bf) (w 0x74430d45878b9a 0x17c40be83690fe3 0xd414e82ab0686 0x156c28e851b09be)) (q (w 0x137e30e86090c42 0x28a624083f90f86 0x11224f3c4b113cd 0x2162515c3f909aa) (w 0x161c516c8550aba 0xaac0d481cf0412 0x16ac40c8a25103a 0x14c429a861d00ae))))) (q (q (q (q (w 0x20f45028858945f 0x19ec3868a31901a 0x161c51786210f86 0xad40d481cf0412) (w 0x15c304881d0556 0x2894240861d0a6a 0x161e29885ab1032 0x275a517c0630225)) (q (w 0x19f437f83310e8a 0x289c3e3867b0a3e 0x10b441684df1452 0x6a4515842f0862) (w 0x18142c3881d0556 0xfe42408819144a 0x14c402b81830b56 0x137e30e85330a6a))) (q (q (w 0x268a2c3c3830685 0xbac41345ab87e6 0x120440e88198196 0xb7c37387989347) (w 0x265c38082ef13af 0x173a512c6091012 0x138c31083b90ab6 0x19f43b187c7144f)) (q (w 0x12043a187450cf6 0x1c0411289d69453 0x28944168993132e 0x12041ff83dd0bc2) (w 0x1c063048a290b52 0x10e435180df021d 0x26e437e84a90d06 0x17841fd882d0526)))) (q (q (q (w 0x1f0451343fb87ba 0x19aa4ebc4810ec2 0x166c00387910f7e 0x192c32480ed096a) (w 0x1bf43e6882d0532 0x2ec06489d70d06 0x28a438083fb0802 0xaac0d481fd0412)) (q (w 0x15c0c185251346 0x120430485350a62 0x187418c86650b52 0xfee26f860109aa) (w 0xfec380c2b71039 0xfee24086091032 0xc8a4d1c37b0c41 0x275e38589d70436))) (q (q (w 0xc7a512c19d1019 0xd41a34a2785e2 0x28ae05a8406868f 0x1c1a36ec6810db9) (w 0x66c0ea4a338d02 0x28de065892e946b 0x215237dc6810df5 0x288440e4a39866e)) (q (w 0x31408a4a218902 0x28f62ad86209477 0x6a251fc38b0685 0x186c0e98a418556) (w 0xfd413383690be2 0x147401a800f0686 0x53a521c0570a36 0x197c45787f501fa)))))) (q (q (q (q (q (w 0x186c1b4846d137a 0x74c108820f131e 0x17c4155861d0352 0x5ec00783f504ce) (w 0x197c41e446d8a3e 0x6a40e78585115f 0x1f34236838b0556 0xadc31087c10d06)) (q (w 0x14cc29880570ab6 0x182426f84810c3a 0x290a236ca2107f6 0x2884236851d02ea) (w 0x18741fc85330a62 0x263e0658a1c88db 0x101c0af83310a3d 0x263e0658743131e))) (q (q (w 0x1bd62ed86f504f5 0x206640c82eb0196 0x288631088250801 0x1f0420085d90c41) (w 0x17845104a438e82 0x175c2854a218bb6 0x1f1c5168620948b 0x1204523c7450cfa)) (q (w 0x292e39783649493 0x16d433685910cde 0x143408a81b5116e 0x19f4352879d0ef2) (w 0x18843e187c70cf6 0x215442c8a2d0666 0xf8c1f085dd080e 0x12043048a490802)))) (q (q (q (w 0x3b414d479d901a 0x1cbc337866d000e 0xeec25683e306ca 0x1d1427184dd0802) (w 0x1bf433d867d0ec6 0x188434187c30f8e 0x28b41998a431442 0x60c51c885510b2)) (q (w 0x101a14dc6090902 0x674416829b148e 0x18241fd88af0f3a 0x31423684df0902) (w 0xffc2ec86248537 0xfee33d87430f86 0x1d9c236c7a10f3d 0x1e7627185bb0e8b))) (q (q (w 0x7540d4861713b1 0x174c50082090382 0x1bcc3e286a48383 0x28060f7817c8f3f) (w 0xd0c1c48645050e 0x2782510c51b006a 0x15f451049e1837e 0xa1c0f7817e9487)) (q (w 0x5fc0e781a8948f 0x29260df82b5055e 0x27840be800b12d9 0x25b60df829d0502) (w 0x8bc0db899f1461 0x292442c883d149b 0x18541b68a430aee 0x60c0f9896d0be2))))) (q (q (q (q (w 0x25b60df880d02be 0xe142e58a4d10b1 0x191441e86150946 0x28845238a490c7e) (w 0x10b40df880d12da 0x15c0c184d50c0a 0xfe429985350a62 0x2792251c15f06a6)) (q (w 0x216440e8855045e 0x1d9433e86d9101a 0xe541dc883d09c2 0x9f21a3c3f9068e) (w 0x1bcc3a1896d92be 0x19ec38689b29443 0x207411780cb1442 0x146c198880d10b2))) (q (q (w 0x10e40f884a9068e 0x68c15582a303aa 0x6fc41e85330a62 0xd4c1b6818302be) (w 0x20b41178992868f 0xd1c4c9c80d10b2 0x17c431786150c2e 0x20f44f086010a66)) (q (w 0x128c32a8651037e 0x31420043478306 0x6dc36b87c50e86 0x2164238880d045e) (w 0xd428d8a470c86 0xf742f383f5001e 0x14cc2988057068e 0x195432881bf107a)))) (q (q (q (w 0xd1e0c1815f0946 0x1c542dd86810f49 0x1f8c518822f078a 0x82404b8859101a) (w 0x5fc15581a90422 0x9c016857d070e 0xfd41f9800f06da 0x156c31681f30be2)) (q (w 0x6fc4f0883d068e 0x19541a9853300ae 0x28c20bfc4a30ca2 0x9f21a3c82d124e) (w 0x3a445644a38196 0x19043008438924f 0x138c27084710952 0x53a4f0c5ef0bd2))) (q (q (w 0x185c2f882d3059e 0x2886057826e859f 0x290e334868500c9 0xa4a523c0070cce) (w 0x1bf43e68a4992b2 0x1d84527c683149b 0xf143f14a5189c2 0x20b44cc881c94a7)) (q (w 0xae415b8183107a 0x22442714999833a 0x18c1e28483022a 0x1fdc0a681510fc6) (w 0x32c108820f124e 0xabc40e81a9105a 0x18142178431056a 0x224640680570caa)))))))) (q (q (q (q (q (q (q (w 0x6ec337866d116d 0x12b425a83650e5e 0x1b641b6864b06de 0x1a0c33e86150f9a) (w 0x984385870f0be2 0xd1c51882570bb6 0x20f411785a9105a 0x15fc28e466d901a)) (q (w 0x19f6174897e8cdf 0x1cbe06586d990aa 0x754155881d0cde 0x60c167866d0346) (w 0x19f2336c80d107a 0x6a4155881d0196 0x19f642a880d00ae 0x272c33e81d30255))) (q (q (w 0x19b41fa83f306da 0x5fc1a98533029e 0x14c44cc8891107a 0x1c343e2898e8cdb) (w 0xba44bf832510aa 0xaac40e80cb0906 0x15c33682110352 0x224441e822f0a66)) (q (w 0x19b64cc880d0a62 0x10c421a81051325 0xa840d444358306 0x207233ec057041e) (w 0xdb415589cb0e5e 0x10bc21984cf1326 0x60c21a867d0cda 0x16a40bf83530a66)))) (q (q (q (w 0x20342988891107a 0x3a414c417f9332 0x10d624184dc8867 0xc8c389867f0ed2) (w 0x8bc0bf87f7096e 0x14c44068891107a 0x1a043b6417f9332 0xa4c16c870713c2)) (q (w 0x1fda336c257132e 0x20745108927029e 0x17c4336883d056a 0x17342bb836d0c2a) (w 0x74c108820f0412 0xee40c181a9105a 0x1912107c6510382 0x15dc1c289ff03d2))) (q (q (w 0x185430b836d03aa 0x83c0d1829d0be2 0x10bc218842d0382 0x15c42c86510c0a) (w 0xd4c29985350a62 0x273c4548114841f 0x22a4089442d8196 0x5fc107466d8532)) (q (w 0x23fc352417f9332 0x19a43338006841f 0x19f624184068ccf 0x5fe14d817f10b9) (w 0xa6e33d87430801 0x120c20046818d4a 0x120c1a489a68e0f 0x5fc43b872f818a))))) (q (q (q (q (w 0x1b6e3d086da9123 0x231c21448b78d52 0x264e1ef80f1117e 0x1d4e3a9890f0c8d) (w 0x243e1a484b113d1 0x2666200820f021d 0x199414988a713ad 0x20824ebc84109aa)) (q (w 0x22444878a23056e 0x1c3450249e182fe 0x1d0c514867b10e6 0x12042ed85e10802) (w 0x27a430489d693d3 0x204410482b51082 0x60c41889e10352 0x208429a853100ae))) (q (q (w 0x224426f890f1446 0x288c41082ab02fe 0x137e0bf8891121e 0x1c3433d87c31311) (w 0x44a487c31f1123 0x31426f49d781da 0x1a0c3b0843489bf 0xf7c25889a50e9a)) (q (w 0x5fc1a4884113c3 0x21ba4f4c4df0caa 0x32c4c78a1d02ce 0x1c344c28324931f) (w 0x2044117898f0cf6 0x21cc2998531033a 0x5c521498f8ca2 0x19ec0e68a1d0dbe)))) (q (q (q (w 0xb6c17382330442 0x265c49486ff01da 0x261c149842d115a 0x21cc4c7883104b2) (w 0x14c40c18349134e 0x10b606586510a66 0x1c3c353c7b50d4d 0x263e1918987821e)) (q (w 0x2082216c4830859 0x43a4d3c34913c2 0xa6c38649e1816a 0x674408822f0646) (w 0x5fc397887313d2 0x31424184df0ca2 0xc8c2d784e28537 0x1d0c33d870d0ec6))) (q (q (w 0xa4c2ed84010c92 0x27a40c1829b1062 0x19440bf872f10e6 0x1bf4062848309be) (w 0xaac418429b8f9a 0x60c14d85e10526 0x1cbc4f4842d134e 0xa6e37e84df02fe)) (q (w 0x1a14032822f1241 0xf141b2872b0cd2 0x6425a84ad0782 0x101c26e84e30076) (w 0x1d043b0810f022a 0x31414d86830d46 0x1cbc43989e90906 0xa6e26f865102fe)))))) (q (q (q (q (q (w 0x1812216c8ef0e85 0x5fc298829b0892 0x1fca0bfc4d507f2 0x282c1ad429b81d6) (w 0x14c40bf805712d6 0xc1226fc1a3142a 0x30c08a466983ee 0xe942e988588d0b)) (q (w 0x14c402b842106b6 0x8bc4d9472f8a6a 0x1c2c40e8743901a 0x23be02b81a90556) (w 0x1a0c3a687cd1275 0x23be1a484b111de 0x1cbe41e84df0e5e 0x23be26f88ef1079))) (q (q (w 0x21540b380c30635 0x102432082d9103a 0x172c0e085710bce 0xc92490c21b10b2) (w 0x1d3416c86830e16 0x179c20489a50c82 0x248440a81c107ba 0xd24224835b074a)) (q (w 0x86c02b842109aa 0x6a415586050a66 0x14d4298805709be 0x70641e88ef0e5e) (w 0x60c0e0819d1425 0x102622188508383 0x5fc0e084df909e 0xa5a0e0c5310c0a)))) (q (q (q (w 0x283c428472f84b2 0xabc42786050886 0x14c40c181c1056a 0x5fc42741c182fe) (w 0x1f3444c89a48a63 0x4cc26e47cd8e9a 0x9644c289968267 0x60c42088211062)) (q (w 0x12641b648ef8962 0x106c20c83891243 0x248625089209277 0x2940078033082e) (w 0x110c1f684391276 0x1954477805706a6 0xfb421c48ef8952 0x269e1518851130b))) (q (q (w 0x12a425888ef0812 0x1d0e385874291df 0xd243a186830f99 0x20f23e6c19d103a) (w 0x1f3442c49b38caa 0x194422188511366 0x1f360e0853111de 0xb3c4d080a70255)) (q (w 0x26943fb83dd029e 0x1d0c341874d0966 0xebc1b58349103a 0x20f4210835b0756) (w 0xeac31842cf90b2 0x14cc02b82cf134e 0x14c4328865502fe 0xa84151819d0382))))) (q (q (q (q (w 0x13820cec7cd053a 0xba440e42cf8b5e 0x2934341870b063e 0x20f40c188ef105a) (w 0x7040ce85310caa 0x110c1f6893a833b 0x17841a344b386b6 0x6b4428847113ce)) (q (w 0x1c2c51843478692 0xf744d2874d0d06 0x24d415583470832 0x60c0d6885100ae) (w 0x12cc1a986010692 0x15c49a86510caa 0x7060e08531033a 0x6740e082b71019))) (q (q (w 0x7061a0851e833b 0xd1e0d18a1510a1 0xd4c299c4430c61 0xd4007463182fe) (w 0x290431883468e87 0x278a1a3c057056e 0x213a318c67f0ed2 0x18821a3c17f068e)) (q (w 0x31c08a467f8912 0x1a0c37e82968e9b 0x1bf625484388d07 0x9ec3b4c5db0c49) (w 0x19ee33d86f30f86 0x12244ba85e113cd 0x67442e46f38c12 0xd243798850833b)))) (q (q (q (w 0x20420cec19d06a6 0x9ac2f846f38962 0x67440e47c387e2 0x280c1ad419d868e) (w 0x1f36178890e868f 0x14cc1ad48ef8912 0x15c298819d02fe 0x6763b089e282ff)) (q (w 0x156c298c6090c4d 0x189e3e786d48a67 0x182424482f71165 0xb5416985f0926b) (w 0x159417a862285ab 0xd9447887589277 0x21e108808691e3 0xc224bac9df0851))) (q (q (w 0xc8a183c30703a2 0x249414c4309885a 0x22a4087442d8646 0x269e1c5851c9343) (w 0x264a4d9c331083d 0x261c1924993818a 0x277e1f6841a930f 0x192a4f3c2f10649)) (q (w 0x123c41349e9897e 0x177c28649ff85ee 0x1892507c27d1417 0x25842da4a13904a) (w 0x123c509840092c3 0x26a50ac6091427 0x162c3234a1d80fa 0x28a624784009447))))))) (q (q (q (q (q (q (w 0x14ea520c7b50fa5 0x1de2521c5430a06 0x132421b477992f2 0xfcc2628436949b) (w 0x295e07f800e94ab 0x142c52cc5d70c41 0x28560628a1494b7 0x1c6a52ec0630fc5)) (q (w 0x297e39a871b8f7e 0x1aea530c3ad0b49 0x14e2531c5950b2e 0x162c2944a658a06) (w 0x29a62c585b494cf 0x18a2535c5d70a51 0x29043c04825904a 0x1e0e3d087829483))) (q (q (w 0x13e2536c4cb09f1 0x1dfa537c3cb0992 0x157431146278c4e 0x1dee3d0877a8eff) (w 0x17d431289790f65 0x1eba4bcc6090f67 0x123c4bc4a71914a 0x29d61a4852c94e7)) (q (w 0xf7c2fa8a71084d 0x29e6472889294ef 0x10024c2c4411309 0x254e1ef85f512a6) (w 0x219253dc5710c7d 0x14ea53ec8670b16 0x29c42fa4a7f809a 0x2a061c384fa94e3)))) (q (q (q (w 0x1a1c9c39300e5 0x123c31246778cee 0x2a1627f852a9507 0x1fa2543c7af0be9) (w 0x17c23f4c22f045a 0x1c5c38a4a89859a 0xc863ec83210e2b 0x190a545c4ff0a59)) (q (w 0x79c1294a8d8c0e 0x216411887e2951f 0x2a4e520864c9523 0x10623c0c7b50f01) (w 0xbec0ea47b5893a 0x33c5144a958602 0x2a662818536952f 0x20ea54dc5150c79))) (q (q (w 0xbc44454a9d85e2 0x2a86178885c953f 0xcec1b289c90e39 0x2a8e2f285209393) (w 0x24fc3204aa58c7a 0x22ee1da88ba954f 0x2882043c04f010d 0x33c4ff4a2185a6)) (q (w 0x19ce339800693ff 0x1a335c66b000d 0x1b7c0e640078ce2 0x73637081cc8ce3) (w 0xd92103c6e9040d 0x1cb41b246df8e56 0x1ba639883648dc3 0xfaa1b2c73306c9))))) (q (q (q (q (w 0x1cf41f5472b8e7e 0x1cb63b9850087d7 0x1402398c7710a01 0x1ea42f145018ede) (w 0x178e3d585e28e67 0x1cca35fc7cf0d7d 0x1e8410347338f8a 0x1aae3b586aa840f)) (q (w 0x1a5a35ec7170d79 0x1ef433846978e2e 0x1b7e3de86de8ce3 0x14021f5c7bd07d5) (w 0x1efc34745018f7a 0x1b0e3df86c28d1f 0x19aa38bc7bf0f11 0x1efc0e6466b8f7e))) (q (q (w 0x1b863df86e0839b 0x1a22398c7bf0e61 0x1eb436246898f5a 0x1b363d686cc8d8b) (w 0x1c9238ec7ad0e39 0x1e5400347258f5a 0x1a4e3ae8692800f 0x1c9a38fc75d0e3d)) (q (w 0x1d7439c47278eba 0x1cf63ae875a8e73 0x1ba2339c75d0ce5 0x1c2436446e98eba) (w 0x1ace38486b28d93 0x1a2a369c7090da5 0x1c24377468b8e12 0x1c261b488c28ddf)))) (q (q (q (w 0x283a03dc00900f5 0x239c192473f82ce 0x59c49e82788eb7 0x97412d87488ebb) (w 0x9fc13d81650ed7 0x250c44d875c8edf 0x1dc633d870c8ebb 0x1f643b9ca330529)) (q (w 0x160c0fb86408f13 0x107c1c585e70f2b 0x1e8624e88d30832 0x1ea62fb893904f5) (w 0x254418f47ab84b2 0xdec35d47ad8bf2 0x1ef6286850f03ba 0x13ca3cac7950c79))) (q (q (w 0x1dec28647bf8796 0x11c426e47c58dee 0x230e198841c8f9f 0xc9249cc5890c91) (w 0x1c6419c493d85b2 0x142c36f816912a3 0x12141dd8a0f8a1a 0x16ec2eb860b0902)) (q (w 0x22c4236877f0c56 0xc9438687111136 0x1432554c22f0aba 0x296644d88b114b2) (w 0x2aae1f183e11375 0x101a556c2ff1079 0x120c0628115041e 0x157c1e0879c955f)))))) (q (q (q (q (q (w 0x2ac602e8aaa8f3b 0x250c47f895f04f5 0x19040f6893e9567 0x1bd441341ed8c8a) (w 0x61c0c687488deb 0x91c11f81d4904f 0x2ad607189f8848f 0xd924abc4ad12ad)) (q (w 0xd9255bc3bb0782 0x13842dd84b50abe 0x38c33b8957156e 0x454087806100ba) (w 0x2aee33b8ab69573 0x10ea55ec55f0b65 0x6cc14c4abf8bce 0x192430886e69583))) (q (q (w 0x16be4ab85af156e 0x27e4561c0c10229 0xa4c07680e30366 0x292c372825f052a) (w 0x2a12562c4870dd2 0x38c4dd4ac78316 0x2b2e07488cc9593 0x14e2566c6070c81)) (q (w 0x6bc28684fd0ab2 0x1d22567c1ad0306 0x6e4149816904be 0x16242d68ace95a3) (w 0x218c0c588650b52 0x2b440da850c959f 0xa4c07680e30bbe 0x218c2d68acf0532)))) (q (q (q (w 0xc92567c229043e 0x3f40594ad1845e 0x1c34e40b387ea 0x184558469d81f2) (w 0x31408a84011563 0x1e342b74ad38906 0xf842004ad58dd2 0x2b66076867695af)) (q (w 0x45408980c90176 0x38c05d810e95b7 0x18402e867695bb 0x2b6e56e8adb15bf) (w 0x138423f84b506c9 0x2b6c56ecab709c6 0x255c47984dc95c3 0xd92571c473095a))) (q (q (w 0x16ec2dc855f0b22 0x2b8455b876708da 0x38c14a476795b6 0x614373867704be) (w 0x6ec0b481630312 0x98414a4ae5837a 0x2b92574c0e315cf 0x1eda56fcae915be)) (q (w 0x12b426e4ae58db6 0x253a576c47315d7 0x3840874aef88e2 0x22642004af18176) (w 0x1d8c3b088ff11ae 0x178414a4af389ba 0x1c3c353876695eb 0x2bb456e476795c6))))) (q (q (q (q (w 0x1e7623f879c95bb 0x2adc575c47715d5 0x2be61c6807295ef 0x255c55b8adf10a9) (w 0x235c3dd86dd1466 0x4b426e4afb8f5e 0x19da57ec10f0282 0x6dc0de818900c2)) (q (w 0xd9456f8ad503c2 0x138423b84870746 0x2bec2dd85b909c6 0x1b74519861d15d2) (w 0x1ee448187b708da 0xce256fc5fd0f76 0x2bee285850d02d2 0x2b7e1538adf1059))) (q (q (w 0x20f257fc0b7026d 0x17f43dd87150646 0x10e430389909603 0x2b7e56f8b009607) (w 0x2c1607180b7021d 0x1932583c7150645 0x37c4664b09896e 0x2c2e21b843b0952)) (q (w 0x216a586c0d50831 0x2dc3394adf95be 0x299e27f8a66961f 0x120c56983bb09c5) (w 0x176c149479d8f3a 0x2c460c4829695a7 0x2ac2589c2a71059 0x45420083bb0782)))) (q (q (q (w 0x138a558c0c509c6 0x2c5e2418b158782 0x2c6602e80e70225 0x2c6e0a882a70fbd) (w 0x2bb43dd86ad15c1 0x2b862fe87b91206 0x20f255ac0ed1569 0x87c5624b1d845e)) (q (w 0x1eec3568a330452 0x138425a84e308a2 0x16bc2fe87b91206 0x1ebc46b8229043e) (w 0x2b040894ac58bfa 0x2c745628b12963f 0x3a414a4ac595be 0x44c0608ad895bf))) (q (q (w 0x233256cc115160a 0x1d8451988cd91ae 0x2b1442d4b1d8eda 0x2c8624089ea958b) (w 0x27de417883b13ee 0x27da591c55d0a15 0x16ca4fbc5a9054e 0x218c2ae85af159e)) (q (w 0x28cc4fb8ae110d6 0x235c45887bb0dba 0x226c3db846d0f5e 0x8a410f85fd0f62) (w 0x27de304877e8b5f 0x211441f855d1641 0x1ec445885af109a 0x2ada2d7c22f0bfa))))))))) (q (q (q (q (q (q (q (q (w 0x138c30582c50dce 0x16ba162c62b0c42 0xa9c41d45af958a 0x18ac56d8adc8c57) (w 0x1eec3dc89030d5a 0x1204558462b8bfa 0x23fc356862b1563 0x2b143d887b91206)) (q (w 0x283a315c5fd0f76 0xf0433f85d70c16 0x19fe2ae85bb0776 0x22c4315886b10c6) (w 0x16bc56287b11136 0x18ae2fe87b708da 0x23fc44386ad0f39 0x1eec3d887b91206))) (q (q (w 0x23fc3568ab10bfa 0x1eec3d887b91206 0xc8c41f479d8bfa 0x1c542d7862b0f3a) (w 0x16be56285fd0f76 0x122416285b109c5 0x22c410f822910ba 0x17f43d887b91206)) (q (w 0x226c33f42c5958a 0x1edc23687b11162 0x183431245b18bfa 0x215233fc2e50c57) (w 0xfe4162885d0b62 0x27aa162cac50b5e 0xb1442d45af9162 0x16c62ae89ea858b)))) (q (q (q (w 0x19223cec10714ad 0x8043264a0f8402 0x24e6303893894af 0x44c0dc80430ccd) (w 0x18c06480bb0a12 0xf841e4840107fe 0x1e1c3c686df0e72 0x13741ba839b0ada)) (q (w 0x1b7435681dd09c6 0x240c3d888ff0f76 0x1cd239cc5fd0f72 0x98c15f4ab18dc2) (w 0x10c0dc4ac5851e 0x1b74356805d0226 0x28ee0318a3a959f 0x28ec558cab10791))) (q (q (w 0xe6c57687bb0d5a 0x1ee448184e309ba 0xb1439c87770666 0x1bb239cc5fd0f62) (w 0xdd411c856d0e2e 0x1e1c2b6471783ba 0x7741ba86df8dbe 0x2b7603081b89477)) (q (w 0x15e4570c30d065d 0x2c960ee86de9643 0x2b4e0ff8ad3141d 0x175c27f859b0c8d) (w 0x7240ec87bd164f 0x1b8437687910472 0x2cae33886ea9653 0x7c2884b2d8472))))) (q (q (q (q (w 0x18fc49c85d0965f 0x1964197830d0af2 0x6bc1494939906e 0x2cc628585110bbe) (w 0x1eec5198ab106e2 0x2cd63d8889b1667 0x226c3dd8a331661 0x1c5c59a4b318f62)) (q (w 0x28cc10d893915a6 0xee43d788d70f76 0x1c5c5994b358632 0xa9c59a8b1b15a6) (w 0x1ec444d87bb1466 0xbfc18c87af11ae 0x2cd60ee856c9667 0x2cde19c86770e41))) (q (q (w 0x5a44dd4b39803e 0x3b436f8b390a22 0x12b404f87b11136 0x44c0d982969673) (w 0x4520d9c6ad1466 0x2c6c49c4b3b803e 0x1fda49cc2ff0fe6 0x12dc256839b1666)) (q (w 0x2ce44164b338bfa 0x89c1e181150226 0x1ab41538b3300c6 0x138c1cd85fd0f76) (w 0x17f43dc890309ba 0x18541a9836c9667 0x13f427f85f110ae 0xdc4131850b087e)))) (q (q (q (w 0x28ec1f6810506de 0x213c3fb8ab1105a 0x3e435083649673 0x2ce259ec7bb159e) (w 0x17f43d8889b058a 0x12b425b839b0952 0x28ec1b88b309673 0x17f41628b391562)) (q (w 0x20f2598c4ad0736 0x84c4df4b39845a 0x2ccc59c8b30967f 0x138c26e8739058a) (w 0x1ce62fe87b91206 0x14b2598c61113b5 0x1ce442e4b338bbe 0x1bbe37783648e73))) (q (q (w 0x1aea5a0c1ff0531 0x240c271839b05ca 0x235c50784ad0f72 0x159c4bc81db0f5e) (w 0x1ec445886090c42 0xccc3bb4b438bfa 0xb7c3154b458ace 0x19ac0378afe8c57)) (q (w 0x1741e487350d1e 0xdc452d468f80c2 0x297c1e44a5b8ace 0x13745a1873894bf) (w 0x1ce62fe87b91206 0x2a1257fc0450a59 0x4525a1c20103fe 0x1eda5a3c0610192)))))) (q (q (q (q (q (w 0x17ec2868b498ef6 0xccc5554b4b89fe 0x14a25a6c401080e 0x2cea5a7c39f0746) (w 0x27c33b4b3b80c2 0x6d40b481150226 0x2bfe0218afe96a3 0x44c5a9c6ad0f75)) (q (w 0x1c5c2864b558bf6 0x6cc5a081b50bbe 0x2d5e3568a330226 0x2cd25acc3710671) (w 0x2d642888b5b86ea 0x27e433b878b0e42 0x2d7627f850a8f17 0x2b72597c169165d))) (q (q (w 0x1e1c3c7866716a2 0x21344df828e95bb 0x45405a8263054e 0x20ac32c883696bf) (w 0x121c3704b619076 0x2d7c0fe82390dda 0x2d7e0af81d9036a 0x2d8e1bc837f0a21)) (q (w 0x2d9652580b713f1 0x175c3cb8a0f13b5 0x2c945a5850d0dd2 0x1eec3568b5f16c6) (w 0x1ebc46b87b11136 0x1e5e25a84510bfa 0x104048c1310121 0x4c604f81690d3a)))) (q (q (q (w 0x27c0988b631679 0x1e5c0318113022a 0x135c22884b7096a 0x226c3dd86970d5a) (w 0x192a098c5fd0f62 0x76459687978c22 0x2d6259ec8d714ae 0x2ca43c884730e36)) (q (w 0x2cec323839d0b36 0x2d2c28685110bae 0x1eec3568717167a 0x235c52b87b11136) (w 0x240c27083730f5e 0x2ce238dc5fd0f72 0x4c438d8b29854e 0x2ce6162873916c2))) (q (q (w 0x1bb407680e30cd5 0x6d40b482390226 0x2b240d9423983b2 0x143428885df1676) (w 0x1ab45678b63164a 0x1a5403a80908367 0x45407680e30cd6 0x6d40b482390226)) (q (w 0x114425b84b50366 0x24634b86ad09ae 0x191c3c9839d0b35 0x38c2eb8b3b13f2) (w 0x2d2c2868511159e 0x1ab438b823916ae 0x235c56987b11136 0x17f43dd8a330f5e))))) (q (q (q (q (w 0x2bec1fe850a8473 0x1c843cc8b5b164e 0x1ab40d78b5115ba 0x1ec444d87bb0dba) (w 0xdcc2fe87af11ae 0x135c4ab81b289af 0x45407680e30367 0x8e403183bd0226)) (q (w 0x2ce4569809109c2 0x1ab45198739058a 0x235c3d8889b0f76 0x17f43dc89030f5e) (w 0x2c6c59086448473 0x20ac41b87f305fe 0x11c410d81311076 0x2b4c04844d7896e))) (q (q (w 0x57c56740919466 0x17a4597828f0d3a 0x190405a809f0ab6 0xbfc08981150c8a) (w 0x135c41d882b00c6 0x11c425b80910262 0x1ec444d87bb0d5a 0x2462fe87af11ae)) (q (w 0xa3c098c5e90c81 0x20ac38bc2ff09af 0x45405a8b291076 0xff43c54ac980c6) (w 0x28ea1fecb2f0a22 0x57c56783fd12ae 0x27c1de84711592 0x1ab40318113022a)))) (q (q (q (w 0xff407681b287fb 0xef40898115013e 0x295c270871b00c6 0x1ab439c82c50122) (w 0x235c3d8889b0f76 0x17f43dc89030f5e 0xdfc59240918472 0x8e616c831e8367)) (q (w 0x6d408a80b5158a 0xc641fec1ad02be 0x1b843c889da8e37 0x2d8c2868b4b0bae) (w 0x1ebc46b87b11136 0x12d40d9871b0bfa 0x1c5439c82c508a2 0x8742fe87bb0d5a))) (q (q (w 0x1b9c3c7471b8122 0xff23c8cb350f17 0xc643dd86ad0e2a 0x255c0d943fd8bfa) (w 0x14342eb864a8367 0x235c3d8889b0366 0x19320d9c5fd0f5e 0x1ebc46b81b3073a)) (q (w 0x1c6c27083fd0bfa 0x1ee44818739058a 0x17f2048c0910bfa 0x13fc57f41b396a6) (w 0x1c6e1f6841c87fb 0x12d4270839d0c8d 0x28ee522862293b7 0x242564c2df063d))))))) (q (q (q (q (q (q (w 0xa92048c7390912 0x15e40c047398346 0x275e02e89d6959f 0x6e2048c09110a9) (w 0x1843394add803a 0x2ec051840095f7 0x2c6e25b84dc8147 0x2c860b480610379)) (q (w 0x29e2592c091123d 0x1aac0874b27896e 0x2c4e589883c9653 0x43a597c2a71079) (w 0x1b6c0dd41b38366 0x2b940de46a98d52 0x22dc0de4ae58bfa 0x2c945894b39822a))) (q (q (w 0x292c56689da9677 0x217417f88590cb2 0x2cf62eb89da959b 0x2c1441e89f91599) (w 0x2c842448477090e 0x1b7446b890313ae 0x1eec3d787b90d5a 0x2441628b3b0bf6)) (q (w 0xa92566cb2508e2 0x12a421e4b05820a 0x2c060488b00964b 0x144259dc4ad0dc1) (w 0xdd43bb4b5182be 0x1cdc1e4477786e2 0xf8c02e806313f2 0x1ddc0628401022a)))) (q (q (q (w 0x2d1c27184dd0736 0x1ee435688ff1206 0xb142fe87bb0f62 0x1dde1a48b248e6f) (w 0x23a39bcacd0e6d 0x116c347407580ea 0x1af44bc86e105f2 0x18c1e487350f76)) (q (w 0x1ec444d88b114b6 0x240c27184dd0736 0x297a047c5fd0f72 0x1d2347cb5906e2) (w 0x1cd407c83c9030a 0x4bc33586950d32 0x6ec021809f12f2 0x1ab40478113022a))) (q (q (w 0x1eec36e8b210d2e 0x138c52d84dd0736 0x226c45887b91206 0x137425b85fd0f62) (w 0x1d62fe87b91206 0xe6c1e48b3b0e69 0x177c0d88292811f 0x23c1ba850b0a22)) (q (w 0x18c347889b1466 0x23e36e8b210736 0x20dc3ef824f1271 0x1ebc46b808f1076) (w 0xa9c3d880630772 0x1922047c5fd0f76 0x2cc4371412f8c22 0x27c56c89f90f32))))) (q (q (q (q (w 0x62c0c28113022a 0x1ebc46b82a7105a 0x6ec08980431642 0x1b740de81630d5a) (w 0xe6c04785fd0f76 0x138c26e8075096e 0x2c042fe87b91206 0x1cdc5668091058a)) (q (w 0x16741a983b680eb 0x23e268807f079e 0x246374878d0ad5 0x188425681e306ea) (w 0xb1627184dd12f2 0x21521e4c7990b35 0x2bc43a4407580ea 0x2142288cb471632))) (q (q (w 0x894372407580ea 0x68c29c468f843a 0x267c0dd46958b3e 0xbc445946978646) (w 0x1d603a885a8d33 0x10e2370c1850d2d 0x1c5418f47378f3a 0x20de47c831e8f1b)) (q (w 0x1aea459c61105ba 0x1c3c18f48f98f2e 0x19cc34749398d4e 0xc7c57482dd133f) (w 0x2d343a587151466 0x296e062806100ba 0x2b1a52fc0c515e5 0x229c4664a939526)))) (q (q (q (w 0x2b36191870b119b 0x142a56cc61506d9 0x159c1b886210ef2 0x93c0a8832e8a17) (w 0x2b1c1d0852c8ef3 0xd12580c18b09fe 0x2c9620c841b0712 0x1292598c00b01a6)) (q (w 0x2a8448744a586d6 0x2d5e23887cc9677 0x26fc5acc6170c7d 0x92c12185c703aa) (w 0x280c03f83cf012e 0x2d5c42e86510966 0x35420c841b005e 0x1545988109001e))) (q (q (w 0xfb42218439086e 0x22a64548ae896b7 0x292c1b289f915b6 0x296c1848b4c95b7) (w 0x11fc02e8061018a 0x18425a84ad15b6 0x2b04191430980ba 0x42c3b687151466)) (q (w 0x296e2418af309ba 0x1d45ad884f0612 0x20b442a8a5d00b2 0xc8c574899e8613) (w 0x1f6438a8a331592 0x121c558499f9126 0x29d45854ac188ee 0x1d84519895511ae)))))) (q (q (q (q (q (w 0x165456084dd0eda 0x13fc0c58a9314a2 0x110c501854710ae 0x194403185a907da) (w 0x18402e899f10ba 0x267c52d884e933f 0xaac41683090952 0xc2641e885500ea)) (q (w 0x4224cfc2ab1059 0x294621c843700aa 0x2c645788b4713f1 0x29d64cf807494b7) (w 0x258e20c89630835 0x6140d789db0f79 0xc8c2ed85df04be 0x226c14a829912ae))) (q (q (w 0x1a8c46b88a70d4a 0x44c35387650e1e 0xfb4221843901be 0x28cc3c2476590aa) (w 0x282418f4a938526 0x12d425686e89413 0x1b8610e86e09583 0x12b625a84ad1495)) (q (w 0x2ad44fc88a90225 0xc7c09981149153 0x1d43b2884e8267 0x1d9653a8309107a) (w 0x1b8c308825f1371 0xcdc19988a9095a 0x894557866d01da 0x2b6a336c6e10d2e)))) (q (q (q (w 0x14f234bc3370666 0x2aba370c59d12d6 0x297a34bc4b50d2e 0x2b8c34b88a98906) (w 0x1b52336c66d0312 0x19b442a4697925a 0x29d41848765107a 0x1d9646b8a488cdb)) (q (w 0x24b61f684430831 0x1c2c35187610265 0x2172099c4a9149e 0x151c501865111de) (w 0x62c427807510ae 0x29d4184883d0266 0x241426e41338cda 0x4cc25488a88613))) (q (q (w 0x22dc08941338cda 0x2aa2454c1bb0cdb 0x14b2482c85d1542 0x2c1c27f818b0f0a) (w 0x2414259835310ae 0xd2402a800f01aa 0x215411784370872 0x12ce22183ed1662)) (q (w 0x1a9c23689031571 0x1c4438980b511ae 0x28c44b1870b0e1e 0x6b43fb84cf09a2) (w 0x215442c883d045e 0x240c57e490587da 0x1c3c38986bf0d4e 0x241407483230e16))))) (q (q (q (q (w 0x213c22184b30952 0x12ce41e8859045e 0x8bc0d687671461 0x21542598859107a) (w 0xad4099807514ea 0x9040ea407580ea 0xd6421d41338492 0x229c14a42498206)) (q (w 0x266c19244b38e16 0x14dc10981a88ecf 0x12dc4a549058a76 0x10b2518c58b12d7) (w 0x24042004a498316 0x248a527c4dd1203 0x6bc2da49238c12 0x3a52fc50d150a))) (q (q (w 0x23cc3234a7587ea 0x2abe2c588f389ba 0x1fea03ac07510a1 0x162c52f4ab981d2) (w 0xea42d24a5f89fe 0x2bf60628a2895b7 0xd12583cb430645 0x2d3c2704b0b8716)) (q (w 0x2d3e023834e9633 0xa5a5adc1910525 0x1b8c3398ab50326 0xe6429441938dca) (w 0x101a58ccb19073a 0x13725afc3370192 0xbac31148e991d2 0x2d8e24a836c96c3)))) (q (q (q (w 0x240c3dc4b678936 0x2dae3c3856a96d3 0x1ca45ac4891169 0x8e04c809b0046) (w 0x1ca04cc7330fa1 0x26c0f5802b0722 0x18244b0402b812a 0x139c27540738aba)) (q (w 0xe4632b863c83d7 0x18f2273c49d083d 0x14543ca44eb8ae2 0x12e0258a7e92c3) (w 0x29fe3b088a5084d 0x13725b6c5d9084d 0x12244744a7f94fe 0x84c29a81aa96df))) (q (q (w 0xeac1ae4b7180ae 0x1d142714b738872 0x145c0c047458b72 0x1c6419d4181806a) (w 0x5e428e45178cce 0x5fc29c47198aea 0x140c28e4b758a6e 0x150c281851a96ef)) (q (w 0x3ec080800e96f3 0x4061f6843a81f7 0x13725bdc1a71485 0x140c5ba49d393a6) (w 0x16443234b7d8a86 0x2c8e27f8b2296ff 0x19123cdc79b0b65 0x41c0804b81893a)))))))) (q (q (q (q (q (q (q (w 0x2e1627f850c9707 0x2e1e30488e50c91 0x2e2622884570801 0x17d25c5c0f10851) (w 0x229c3d74b499692 0xa545c7c5f9171b 0x2e4e28185f09723 0x1be25cac25904f5)) (q (w 0xcc20c4b979652 0x123c4874b99882e 0x30c0874b9b85e2 0x19f6062867c973b) (w 0x10d25cfc4b1119d 0x251c13d4ba18962 0x2e9616c88dc9747 0x1eb25d3c8ff0cf9))) (q (q (w 0xf5c27b4ba985b2 0x7cc0be4bab8cae 0x2ebe28c841c975b 0x1eb25d8c0c30f51) (w 0xf3427c4bb385e2 0x2ede37d877c976b 0x2ee621c83ab0875 0x9ea5ddc4430871)) (q (w 0x2b7a5dec7a70de2 0x2e9c3864bbf84b2 0x111c3da4ba7863e 0x12ce259831e9783) (w 0x18125e1c5470c09 0x15421c4bc58a86 0xd5421e4bc7886e 0x110c5e34bc98206)))) (q (q (q (w 0xec42d24bcb87da 0x2f3629d8537034a 0x18125e7c103087d 0x2f345e8c4450cba) (w 0x14ec0298445087a 0x15c428e405386b2 0x2f4e143851c979b 0x2f56004800d01ad)) (q (w 0x234c27385150c09 0x15c42bb834497af 0x2f6e519829297b3 0x10fa5c8c5db1721) (w 0x70c1474bdd86aa 0x49c16586408387 0x2f862f38bc697bf 0x289a540ca810c89))) (q (q (w 0x2f8e3dd8a278e2a 0x2d625f2c58b170d 0x140c28f4b598ae2 0x256e262895a97cf) (w 0x9ea5f4c65b126d 0x179c31e4beb9286 0xe0c1c3841717db 0x2fc6174897c97df)) (q (w 0x16125f9c0f111a9 0xbc450a4bf583ee 0x27fe30489fe942b 0x19325fbc22f0b71) (w 0x9645d848f591ea 0x2fe64818a169763 0x10e25fdc35d086d 0xbdc4bc4bfd87e6))))) (q (q (q (q (w 0x147c5d6851a97ff 0x195c4994bad8bd6 0x300e24e84169803 0x5f2602c36909a5) (w 0x31448c41f183e2 0x301e175831e9233 0x29d2604c8d1052d 0x29d621e843906b2)) (q (w 0x912605c20d0b49 0x11441b2423b8476 0x111c302424586fe 0x303e01a817c981b) (w 0x1474608c51b03de 0x15c4499863d0bca 0x18244794c138ca2 0xfcc4ad4c158902))) (q (q (w 0x234414a495b892e 0x305e45288a701e2 0x18f40fb82c903a9 0x28cc3a542c98c82) (w 0x306e3b5827a9833 0x260e30482f71305 0x29c421388e51131 0x122434c4a71897e)) (q (w 0x289e51387d88d33 0x1f5a49cc939021d 0x4525fcc89317f2 0x30762fc8b5396a6) (w 0x29c260fc0df0365 0x68c5324a7181d6 0x30862ad850c94cb 0x452486c90d084d)))) (q (q (q (w 0x2e3c1494c2380c6 0x17ec5c68296984b 0x30a6078842a984f 0x1692615c1790cdd) (w 0x12a45114c2d876a 0x18242588646985f 0x30ce1d6835a9863 0x2de24a7c2d9129d)) (q (w 0x2d44d94c358822 0x30de1d384fa9367 0x276c1cc85d91349 0x30ee1dc84e09873) (w 0x273a61ec2e904fd 0xd41a14c3f971e 0x15dc1e885d49883 0x2a0624f8a809887))) (q (q (w 0x31161f684410f69 0x2eea520ca411445 0xe145f74bbb87da 0x1c2624c870897df) (w 0x142a5a2c48b1689 0xd9c252450b86e6 0x1a4004806a894b 0x36c00580dc80d3)) (q (w 0x36e1f88b3080d7 0x274206ec54d1825 0x30458749d189fe 0x135c2f38bae961f) (w 0x2742598c6410c8a 0x2acc3d84b499692 0x28cc4e74baf8bf6 0x1a5c0db4c138316)))))) (q (q (q (q (q (w 0x19ca34bc18b1686 0xa5c00f8aff013e 0x226c453827d0a1e 0x96436b86d51286) (w 0x27e0c5816709fe 0xce430583e30bc5 0xdec2d68b350ce6 0x143c28687bd0032)) (q (w 0x6dc01f8c130efa 0x1c7c3c3809f0372 0x14b458086e50ce2 0x96434b84ff0316) (w 0x178a04fcac702ce 0x178a1f4c61307d2 0x1c7430683391556 0x1a5e1bd8a4b0dbe))) (q (q (w 0x178c33383e112a1 0x27c34b861307d2 0x14341bd85ad03ba 0x2c04609877d0a1e) (w 0x6e401f81b7158e 0x27e27f818b0a5a 0x9fa1f4c16d04f9 0xb6420085ad928e)) (q (w 0x178e31e863f08e2 0x3022309c38b0c89 0x310234bc8a7114a 0x1c7e28e86df8712) (w 0x1e1e1f380e50851 0x1ef613e8bb70a1d 0x231e08788c71129 0x14aa4a8c2c30525)))) (q (q (q (w 0x2b1e10089cd939a 0x191257fc0f10221 0x109a580c5790606 0x2da42714b3581ca) (w 0x11e41ff4b698bea 0x302633b851706ca 0x311e0798261052d 0x23fc24589a307fd)) (q (w 0x7640b84c499162 0x1fb624487ec9897 0x313607a84bf12d1 0x136261bcc3709e9) (w 0x16e226cc45308ae 0x2dfa627c1ff040a 0x11046014b7f8bb2 0x314e44d873e98a3))) (q (q (w 0x17ec3dd87b10df6 0x16e40ee8ad498ab 0x115c3954c578b66 0x183c25c86468e57) (w 0x5260a9814898b3 0x316e07584bf1219 0xd4262ecb910c91 0xcd42014c5f8e52)) (q (w 0x12e425e86ba866b 0x318e12d88a098c3 0x31961e983cd06d9 0x319e3ca857f0c79) (w 0x1372634c5eb0839 0x1812635c4e106e6 0x25644be4c6d8ca2 0x1b440cb4c6f896e))))) (q (q (q (q (w 0x10433b4c718ce6 0x4b405e81410286 0x31ac1ce8365019a 0x1c2c35f84dd09c2) (w 0x193418f87131206 0x10663784b712ae 0x1f62096c0cb12f9 0x10602081418f1a)) (q (w 0x2744286837b0ad9 0x291a0a1c16709fe 0x15b613e83e902ce 0x1afe0b786730d8d) (w 0x15b40da878d802e 0x6520dac0cb0946 0x19320cac6e30d9a 0x3c446344a3897a))) (q (q (w 0x14aa637c0c50adb 0x255414b8c738bbe 0x31d63dd87af1466 0x31de1fa80ff0871) (w 0x9f2309c3890c25 0x1dec4e84c7982ce 0x31f62f4863c98f7 0x31fe53a835d0879)) (q (w 0x1644323839b0b65 0x1edc23687af11ae 0x231e07588c69903 0x320e0e781d30609) (w 0x32160cf83590a75 0x321e25784ab1495 0x2282644c2010b35 0x3c414a48a185d2)))) (q (q (q (w 0x1bec47f8a1a9917 0x17d450dc7bb0f62 0x15c29b4c8d82ce 0x3c40d94c8f8a72) (w 0x292c39283509923 0x2f3e1ac8bce9927 0x45264ac18b139d 0x62c2194c9794ba)) (q (w 0x326e30488c09933 0x305264ec58b00e5 0x159435d4c9f8962 0x1b544538c948acb) (w 0x328e3558b9c9943 0x27e2652cca1036d 0x26740de4ca7808e 0x32ae0ab84fa9953))) (q (q (w 0x4aa656c3490a79 0x317a657c14b0156 0x303c28d4c5f8cee 0xf9c3994c0f8a3a) (w 0x32ce07984269963 0x2b3625880f11599 0x32d62588b9f0855 0x292a65bc39b1375)) (q (w 0x1d9265cc47b091a 0x1d963dd87af1466 0x2bd45c54cbb8bf2 0x1eec51980f1197b) (w 0xd6a65fc7af114a 0xfb46284cc1888a 0x12741f68b9898a3 0x331623889e29987))))))) (q (q (q (q (q (q (w 0x1432663c4230531 0x3292664c1df03c6 0x209a652c18b02ce 0x2062665c25b04ba) (w 0x2ccc1494ccd8902 0x25543dd8a330316 0x11e43104b338f5e 0x32fc2fc460b8c16)) (q (w 0x1d945198cc6999f 0x17f40c587bb1666 0x331e2c786ba8ecb 0x189e4f286271509) (w 0x19324f2c97117e5 0x3c45cf88d10f12 0x30c4be4a858962 0x334e33986d099a3))) (q (q (w 0x32d446885271371 0x3c454284b1173e 0x335e0af827e99ab 0x18243c187d51181) (w 0xc2618483248fab 0x1aea66cc2570525 0x1e2266dc5610abe 0x224c467878991a2)) (q (w 0x299a66fc0f119bb 0x59c13c4ce18faa 0x26de4db8c9a99c7 0x326a672c7670efd) (w 0x1441ae43218642 0x33a655a86e299cf 0x30a2675c03102f9 0x22c44c14c298962)))) (q (q (q (w 0x22e24c1c5f50f62 0x1d32676c0ed01c6 0x8940de4cef80c2 0xcdc2874cf182c6) (w 0xd345454cf382d2 0x2ad4087418d831a 0x2ebe0658bae99eb 0x33de1cc8b7f0849)) (q (w 0x33e61cd85910b71 0x27e257dcafb0229 0x2ada67dc6e30312 0x11d626e84e108ea) (w 0x33f607280ef0ced 0x33fe55a85930dc5 0xc72680c05506b5 0x1b92681c2ef0456))) (q (q (w 0x7343654d058442 0x18841b985b29a0f 0x11b43d888b10ac6 0x341c0cb43738f6e) (w 0x29ae53588c09a0f 0x1dba684c3df1891 0xd92685c27f02c2 0x60c14c4d0d8742)) (q (w 0x34462eb852a9a1f 0x1aea511c58b1446 0x2bdc2704d13873a 0x345e07b89f89a2b) (w 0x44268cc47109c5 0x6ca68dc05d01de 0xbc45414d1d81d6 0x347e117891e9507))))) (q (q (q (q (w 0x33f433b834d0851 0x348e22a87a69a43 0x1094692c3a108b9 0xe7c6924d27897a) (w 0x23fc1ef87069a4b 0x292a694c5fb0f62 0x31ac26e839908e6 0x11ce1ef84e1084a)) (q (w 0x662695c5690c45 0x7fe0dc81bd03fe 0x6f2696c0e50365 0x1740884d2f80c6) (w 0x183630686229a63 0x312e0dc8c4b0375 0x4441cf80191391 0x6408a4d338852))) (q (q (w 0x22545c48d329a6b 0xf7c200840306f2 0x317429382989a67 0x34e6347891e9a6f) (w 0x11ca69dc1671879 0x3bc69480c913f2 0x22943dc890301ca 0x12c453b85fb0f5e)) (q (w 0x193422a8d0c88e7 0x287c15244558c96 0x343632d832f03da 0x34aa694ccfd0365) (w 0xb7c3064d2b85de 0x115633b84549a7b 0x34fe1a581870d75 0x7526a0c1a70a75)))) (q (q (q (w 0x2d426a1c30b061e 0x135e32284d70ab6 0x6f256ec01515b9 0x9fa5a8c015003a) (w 0x34326a2c16105ce 0x15fc29041318262 0x122c23c8a4a9a1b 0x100c1bc85169a8f)) (q (w 0x335c5524d498802 0x15c449982d919af 0x195c32c88429a97 0xb601681f09a9b) (w 0x9fa0f8c8270a55 0x14ba6a7c16105e6 0x7840de452f8316 0x354e2a0851a9aa3))) (q (q (w 0x5f2573c0f315cd 0x62c1a84d558afe 0x354e2818d529aaf 0x2f9a6acc03f0851) (w 0xb9c3724be78a8a 0x32c4114d5b85b6 0x2f9e0ba8be69047 0x1fca049c07d0125)) (q (w 0xc540ea4d5d82aa 0x7bc3224315862e 0x35860108d489abf 0x20ca6b1c221123d) (w 0x32433b4d5d9aba 0x34d46944d658176 0x254c201837906ca 0x1eec35683df018a)))))) (q (q (q (q (q (w 0x12e42fa87b111fe 0x164c3244d29897a 0x11446b84549a6b 0x1ebc45283df084a) (w 0x11400c8b52808b 0x29dc062895306f2 0x39448c85f51a52 0xc72022cd2914ee)) (q (w 0x13da22ac6491912 0xc7248cc6570796 0x164c2da4953941e 0x2d4e0ef816e94ef) (w 0x2092644c133065d 0x209654b848f05ee 0x2402694ca610a71 0x24061ef8ba10906))) (q (q (w 0x284e30482f11425 0x284a5d0c04510b5 0x5cc3374a1387be 0xac415488289acf) (w 0xf7c50a4d69808a 0x35ae2cf8538942b 0x100c107c20f117d 0x83c5144d6d87be)) (q (w 0x2462107c3df018a 0xe1c27b4a29899a 0x2b9c65382989adf 0xcdc3518a4b114e) (w 0x31bc6b6810f073e 0x123423d80c51326 0x1742637c83901e2 0x3144cc4ca78b42)))) (q (q (q (w 0x12c45cf88949ae3 0x24e26bac0f11ae7 0x34ca6bbc2d9018a 0x1c1447f86ab13ba) (w 0x195c2754d338dfe 0xe261c483429af3 0x35ee28f8a3f0a39 0x29da6bec7150f49)) (q (w 0x177c3b94d7f941e 0x360646b86488ee7 0x35b2594c0f11651 0x1f5c4a04d6d818a) (w 0xcc51f49dd93ba 0x4ba51fc51f0a3a 0x266308825f0132 0x360e2c781910a55))) (q (q (w 0x19222b2c5630ac9 0x35a46374d85840a 0x35c415b8045110a 0x35a441c80f107be) (w 0x20e2637c045056e 0x361e02282b7041e 0xb6414780b50ad9 0x1c5414a8257063e)) (q (w 0x3c444a87551466 0x22341108322912b 0xbb460087130dce 0xe7c1b286ab05ba) (w 0x123408789391aee 0x31407884511326 0x11c4022888f10fe 0x3c41ef88951ae2))))) (q (q (q (q (w 0x31bc6c38d7302ea 0xadc425883901e2 0x20740228d690566 0x24e61a189bc912b) (w 0x31be24b849f06d9 0x22b26b4c5890a79 0x1a940884d7181e2 0x35de5cb827e9ae7)) (q (w 0x2e4a480c0cf1201 0x11e435d4d8787ee 0x1e2c2b54d898916 0x362e1e883428f17) (w 0x13ea509c0cb1425 0x18244124d8d87a2 0x35a26c7c3df104b 0x240443f4d698692))) (q (q (w 0x364e46b89409b23 0x4426cac2330645 0x3bc352874f1ab2 0x365e0658bf09ab3) (w 0x14fa6ccc5931295 0x12fc4634d9b86b6 0x36761e8836c918f 0x358413f4d9f8796)) (q (w 0x1c344a188ff1566 0x5c13f4d61864a 0x368e158882c9b43 0x35c65d088951ae2) (w 0x20f26d2c0eb021d 0x255404f4da78572 0xeac1d284f69b53 0x1dd436e8da89b57)))) (q (q (q (w 0x13fc0b3850d0efa 0x30cc4824da984b2 0x36be15a881c9b5b 0x28da6d8c5df1291) (w 0x1bfc699894302ce 0x36ce06580f117e6 0x36d61a481831485 0xabc4068db31059)) (q (w 0x1cfa6d3cda71b5e 0x1d2c3a386fb0ef6 0x36ce37d827e8e8f 0x253e13f894f0e7d) (w 0x4426d3cda71079 0x355428f4db78f3e 0x2a541974d558a36 0x1e0c679809e9b73))) (q (q (w 0x1bfc381889b0db6 0x36ee12c816709fe 0x288e4aa88d71445 0x1cfa6dec0631671) (w 0x23fc44d840115de 0x34a429d473f9286 0x2e866d38ba095df 0x228a6d3c30d1911)) (q (w 0x9fa5a9ca3716a6 0x7f46854dbf8f3e 0x370e5ac81329b83 0x10043a586fb1879) (w 0x15e40ea4c3d88e2 0x185c34a86451b8b 0x30f46e3c6410bca 0xc641ef80cb0576)))))))))) (q (w 0x20740b3881d1742 0x372e2a3885a9b93 0xdb26e6c2431439 0x54c5d58a29098e) (w 0x4541c88a5d0aee 0x373e18c83050c2e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(17,62871669684270893737582734),(21,66800826099900788803485832),(22,98967322140813),(32,436884902009806879),(34,8120885333),(37,1044962122310688903),(41,75264192600716641195188359),(52,11275468937),(53,14228553877),(57,563012083211083824),(58,1026920227353051177),(61,539804728798110070748749037703),(67,113260906021007),(71,8892371093253319286929),(72,33853944789827131569438764),(73,53199193144132843315757192),(76,495449840583925815),(79,59488956659663841706005026728650768388),(81,1531274456545288211),(89,7932901679850289528979),(109,1026939476591943827),(110,76473745654667421699965096),(125,100615985488004),(128,972895731307823254),(150,382841706481360946),(151,25636487227),(152,42540427871886547525338012640223690902),(153,132504104681649),(160,25703227452),(161,7383678546518012167724833513504809),(164,68010268423848631332905102),(191,1121523314164293729),(192,1049447026616762533),(198,13208332683068834127879),(201,6287802010311564371225781291073540),(202,17531416839961858464342022),(206,226505905635415),(217,8120352788),(218,51177001973772329043757186844962398214),(224,8560320698775009263749),(225,8597029514596345782420),(230,216057927548972),(245,9335178524913900683425),(246,9445872497403912134830),(248,7261375016049396473581712483434500),(255,732949363068065805943653335046),(257,1396146124410445839),(259,15680227885003563122702),(263,68725315903543),(284,21476384833),(285,106115355779241),(290,1837528577726980174),(291,106115355779217),(292,8523368657784919023751),(315,27807507699143586621849612),(333,819741999438938135),(354,63145469517485875874379903688447328334),(355,1270082716897075218),(356,9445872513898734149806),(359,12987016795678822875185),(362,124258908332187),(387,138551351550132),(388,3579091739246523285552),(390,106115691282591),(393,1612349146651205702),(394,105015642783903),(397,2398346974700163596308),(400,4612194981814492168240),(410,12544168821175965876229),(419,77380439978837199902269574),(434,224306412503116),(441,13909408048608216727629),(452,121510263562372),(456,9335178533710866424028),(457,130303671771268),(484,15053047628335000698926),(500,11363649242107861958661),(501,14351972260597132320786),(509,15385147558010427047996),(510,1612345298225651719),(514,27808430166961558508437516),(516,136903762026582),(534,292764215570382870),(537,170427993604127),(538,193520556818517),(554,7748786737422262079492633850814524),(558,210015110414430),(566,3481969),(569,66526963753045),(570,15054128499942889365598),(593,210014103593039),(594,138553499295951),(598,217709812637772),(601,292766964819312662),(619,7221171720672784290419942993207364),(620,1585320401255948368),(623,136903760986196),(627,9335065929974743072916),(629,9445872513900143747292),(640,213861857525859),(645,4612235513113841639501),(648,84627943580750642961260575),(651,3689691126247949647876),(663,13208364209364596613161),(664,1711436585126035516),(665,1711498158918041660),(690,37783101318059662709833774),(694,423386199433338900),(707,116562259910788),(725,1017933926738911410),(726,1535760461839237140),(727,229256563884124),(728,1711436585461653596),(753,5192923331761277002917761473871892),(773,1711436585126027349),(774,1711436585125773371),(777,1153060606586691772),(787,33249260523574189116170278),(789,1711436584052072507),(792,235851754471511),(819,213856219611140),(820,1067458677488173236),(821,216055242866692),(822,19931512840),(823,9335097462319832473764),(824,213858904293420),(825,222652312633348),(826,3318039),(827,224851335888900),(828,7748447747163028619411),(829,15385147558008749203476),(830,186923486978116),(831,208915598639163),(832,1265562078530912276),(833,1860016886029533206),(834,18790916104),(836,3252489),(837,3350793),(839,1819489987478298665),(841,3318029),(842,8892375605650314944687),(843,15237433991081509568534),(844,563017030140936257),(845,3252503),(846,25993897505195122300600324),(847,3514653),(848,3350807),(851,3449113),(852,1265537886321950728),(853,3514649),(854,3547417),(857,3350811),(859,3416349),(861,3320765255823988736044),(862,3547421),(863,30224768984008543076139012),(865,3219749),(866,3252517),(868,3350821),(870,3252519),(871,3285287),(873,3350823),(876,8412224240107133411348),(877,3481897),(878,3547433),(879,121510263562405),(880,8892375605649039736918),(881,217707194990636),(882,222105241501740),(883,224854020571180),(884,222657145061452),(887,167681563672652),(889,963862685744357416),(890,4612100396326377136148),(893,3547445),(894,972895731106103391),(896,16711491636),(899,1531277205324840980),(900,9445872508950864920789),(906,3547457),(907,77380587498735597255950484),(908,8892375604550803300525),(909,990910129817288852),(910,3252549),(911,71335183677961896854192325),(914,3252551),(915,3318087),(917,14757823148216879308818),(918,224307217989731),(919,1396146124611698710),(920,216060880781411),(921,1878068121400131634),(923,8191327264458147291268),(924,8523251546600273993878),(926,3318111),(927,69291202203601757821288934124799991828),(929,108312969494662),(930,4169459609949858037808),(931,12581165902558564524052),(932,2140029502323630850052),(934,153935184723973),(936,3449175),(937,188574432346206),(941,66524816048176),(942,15385039458423552778281),(946,544992185599582249),(947,209461327659056),(948,1711436584052031539),(949,1955584580685928644612),(951,762589200042650530363560067078),(952,11843372695856515293204),(953,238050911641622),(955,972895727079120967),(956,77380144655278989489987729),(957,3481957),(959,14020088513050473963580),(960,3449191),(961,3481959),(963,188022327394323),(964,14131746243216962674710),(965,33853944789819433645621292),(966,30224768984008543076163590),(968,307042983687456031321362907180),(970,77380587633869427754893516),(971,25636356155),(973,1724940787072729168),(974,118209782145156),(975,2531609),(976,633901773527669425848832401556),(979,1860053722890649650),(980,544968543817842708),(981,544968543952085012),(982,8120705084),(985,563017031751532604),(986,9335065929974743187604),(990,30528992813381748808515604),(991,77380144799411771899838671),(993,1126024165952250003),(994,1391671665264181284),(998,8389361729),(999,193528878342238),(1002,197370726719591),(1012,1080943079768596521),(1014,1134986277444886544),(1016,138555311210669),(1036,563000536660975669),(1041,1008905279020638229),(1042,563009332754137141),(1043,31131979875570177766735876),(1051,67076518060092),(1096,176480005619772),(1097,25636610142),(1098,92914571714612),(1099,114860497212369227316109380),(1100,25636356179),(1101,3416421),(1102,1265563178176659478),(1103,423386198426435592),(1104,1387155418836803634),(1105,1387155418501275701),(1106,3383639),(1107,3383607),(1108,216195324652470280),(1109,30240126713876),(1110,46732935602198),(1111,141303956250688),(1112,3416445),(1113,6308765755),(1114,563017030879158366),(1115,2433305),(1116,51509613221243524374061317447175159812),(1117,131401304367238),(1118,1071984270166614182),(1119,153937466810388),(1120,210014909112423),(1121,990909030103941189),(1122,102265185853589),(1123,47834460315668),(1124,1265563178176757782),(1125,170432557146134),(1126,227055459819542),(1127,188572552847382),(1128,1540282755446104086),(1129,77380587570808037050065044),(1130,170427993726998),(1131,3383679),(1132,3137917),(1133,153937332322312),(1134,169328817643570),(1135,169330361245749),(1136,27918188638),(1137,1157562001754161216),(1138,3137657),(1139,2629753),(1140,66526963810396),(1141,9150310206077084893214),(1142,2531613),(1143,8389402689),(1144,192970331111500),(1145,549499634189058140),(1146,60479649857616),(1147,27716960350),(1148,115455884166449796097622060),(1149,3449141),(1150,2548021),(1151,3416405),(1152,53332153114677),(1153,3514721),(1154,70126220951332925597876358),(1155,169878909059120),(1156,3449173),(1157,25692699239112873404039188),(1158,14094852763866106617878),(1159,68725651284028),(1160,3579082728199984545812),(1161,3407993),(1162,544965795038658580),(1163,2793593),(1164,76473450434700800018735264),(1165,25636610158),(1166,3137857),(1167,8120705072),(1168,139103053717710),(1169,563012082741026864),(1170,2629943),(1171,46732935602207),(1172,292764215704682534),(1173,544965795038437381),(1174,1121517267924459668),(1175,1387138925356941332),(1176,25636487219),(1177,9445872508951536042172),(1178,68725987065909),(1179,9445872513898734166197),(1180,623994323909329235074583462020),(1181,14020088513050473570349),(1182,175934544551984),(1183,139105066664108),(1184,210014305050718),(1185,3416373),(1186,9445872508950931939516),(1187,2793781),(1188,30528992889958886600376340),(1189,60479448293424),(1190,3514709),(1191,59156893428488453847937601113900220436),(1192,1396149423549374502),(1193,14094753691269427855407),(1194,3383655),(1195,25636380763),(1196,25636356147),(1197,1139534415481462938),(1198,77380587521269540660576461),(1199,1531270607113969684),(1200,5192923331761425261500518847054021),(1201,8043753310768959438996),(1202,14094699632679931117588),(1203,3468280648973454442516),(1204,1720563080452825110),(1205,495449289687171103),(1206,102770058244436240212721684),(1207,27917819964),(1208,20871389244),(1209,3121461),(1210,1400667318371532822),(1211,68725986746421),(1212,68727597662268),(1213,20737171516),(1214,292766964685094932),(1215,34155880939183128199897108),(1216,292766964819337236),(1217,68727597703221),(1218,1013431976379195542),(1219,292766964349321236),(1220,208915598639164),(1221,175933739245628),(1222,208915598770236),(1223,35737349308436),(1224,25637412986),(1225,47834460635191),(1226,27649384508),(1227,292766964819312678),(1228,414377900465373204),(1229,3121473),(1230,2531625),(1231,16711589942),(1232,20871036948),(1233,14020088513049064480837),(1234,1540284404713799750),(1235,8560320698774472663204),(1236,1387154318989631508),(1237,83023128215684),(1238,201766424133708),(1239,33854018585810625662386222),(1240,563017030140616757),(1241,990910679572062229),(1242,3449143),(1243,170982447652967),(1244,549490835277103142),(1245,3320765255821304053764),(1246,76171182117838041390874820),(1247,139100905971886),(1248,3449129),(1249,623994323909329235074650570885),(1250,1387141674270367780),(1251,1878069772278399036),(1252,3689754181594427990020),(1253,9335097462319832735908),(1254,13209264933140576002086),(1255,170427993727014),(1256,13134545706772720951337),(1257,67076719624284),(1258,170429872791590),(1259,153935319212039),(1260,1126024165750956215),(1261,1720568579890094159),(1262,188573828309086),(1263,972895731307806868),(1264,18791702550),(1265,193520556802135),(1266,391848905736118325),(1267,175930249584688),(1268,210014908899359),(1269,208915598770268),(1270,1531278304836354068),(1271,1139534965237235890),(1272,1531277205324841013),(1273,13134568224770857803817),(1274,436900847075991612),(1275,1711436585461653564),(1276,218254266122244),(1277,227052842557478),(1278,1531274456545517588),(1279,8389304373),(1280,851279296895164548),(1281,1153058409375523029),(1282,175929444278313),(1283,100067437764742),(1284,563017030878896188),(1285,1603340847750209572),(1286,4612235516959917514800),(1287,210014908588079),(1288,1585329197751713809),(1289,562997787881906229),(1290,68725315903553),(1291,193522435891294),(1292,226507784724574),(1293,13909259409475521249300),(1294,62870636662092569238446216),(1295,9445602263833211363488),(1296,100067639189659),(1297,1860048775423967270),(1298,127005875298344),(1299,25703718977),(1300,76473450434699699634307231),(1301,1531305793096949828),(1302,131956697178221),(1303,153934379532305),(1304,4169428084750654242847),(1305,3547447),(1306,1040433780048076967),(1307,1387155418165714980),(1308,125350030385157),(1309,114861087508179586625601596),(1310,1711498158918287452),(1311,8560320698774942154901),(1312,1616859344019447902),(1313,1121523316177813670),(1314,1603349094557589572),(1315,1475820599486753849348),(1316,3800322043399738040342),(1317,217709342736460),(1318,8302007728900404797638),(1319,3579091739247865643028),(1320,67103352950441142543171730),(1321,79172421296209),(1322,1013430327178879174),(1323,210013029539887),(1324,15385147566807594008612),(1325,1788082989398564895),(1326,9664012297),(1327,911232080909486138256526188585),(1328,131957435981998),(1329,4095641104608263618604),(1330,8781695141208258961583),(1331,1612350795918647366),(1332,1657386792527913008),(1333,14094924823110485860422),(1334,77379554463065167451390111),(1335,77380144799408473029337248),(1336,8120885279),(1337,68727597604924),(1338,8523395679932774531204),(1339,1657386792527462447),(1340,8389599326),(1341,9445872513900143747260),(1342,1080990368634101844),(1343,3579091739247999860758),(1344,77380587521266241387331744),(1345,1711436586065502273),(1346,60479649800247),(1347,3375225),(1348,1017928977191755954),(1349,1612345298226036774),(1350,1139540462862303355),(1351,8855301943827497287845),(1352,131951059410985),(1353,197366028582950),(1354,139101174472878),(1355,1531292598487629877),(1356,1071984270167023814),(1357,77380587633865579531305157),(1358,1135007166018068534),(1359,1135033556780195901),(1360,16911966269),(1361,1130533264211607716),(1362,77380587570812985120686244),(1363,9445872497403912110252),(1364,37783101282034713109168169),(1365,3136320334185749331972),(1366,139100905971776),(1367,4501514517374382620764),(1368,4132476041012858945552),(1369,15384967400829514850324),(1370,218256749289476),(1371,1837530776884428881),(1372,963857187447693335),(1373,34155733477832071730741252),(1374,13577312605488041033805),(1375,1130522268155822230),(1376,222657614962764),(1377,18790547461),(1378,74960485212607560323203220),(1379,108210298300736012535848998),(1380,175930249584699),(1381,1720545488266518559),(1382,436896996973273136),(1383,76473450488747290592059524),(1384,1441214007528095785),(1385,1720545485649223727),(1386,37480722248671019093557292),(1387,1531274456948449300),(1388,139105066926284),(1389,131957436063918),(1390,1333088032240345093),(1391,170427993702431),(1392,77378373745322217581052063),(1393,6510305365),(1394,544961945942654984),(1395,170430141227027),(1396,20804198419),(1397,23623114843),(1398,193520556793941),(1399,8855482117502895767718),(1400,153937332396051),(1401,436900847076155412),(1402,170429872791574),(1403,1837662169597747281),(1404,108313439215748),(1405,14943123730141731241990),(1406,186925366026322),(1407,1261055728110698504),(1408,9445872508950931742893),(1409,14094442994582253355158),(1410,7932955736241568268447),(1411,13209309965288424874031),(1412,210014103674911),(1413,130307430326404),(1414,8117540287063797440645),(1415,27179261958),(1416,11437229051169969717255),(1417,12147228726),(1418,1585329197751697485),(1419,1585329197751640141),(1420,13209454080476299665487),(1421,193520556802079),(1422,194070110986262),(1423,11438242363835444174870),(1424,1333121018260430853),(1425,13134644792563942072388),(1426,8412688192243149996164),(1427,68727597703199),(1428,235851083079700),(1429,167679415926828),(1430,33852284393686771224117264),(1431,12282404928),(1432,633901773121805020831254225044),(1433,1697913689065578537),(1434,1540282755446358035),(1435,3099395315889243996164),(1436,216195324518236168),(1437,138546854461505),(1438,1720568578346590287),(1439,1139542110049312935),(1440,1396146124343336982),(1441,1612345298225864751),(1442,1878069770868924493),(1443,153937332477957),(1444,4464575992129231691817),(1445,544994935452770340),(1446,841829755485587614731245502468),(1447,1468220762757849127),(1448,1333091880732368901),(1449,762659319474357768217977749508),(1450,8120352776),(1451,14832083009),(1452,9445872508951535780027),(1453,1396172513025081391),(1454,1603340847884836932),(1455,1531279404817883141),(1456,14020088513050138124341),(1457,1013431426489106636),(1458,3320765255821505380356),(1459,123709890928846),(1460,66526963794000),(1461,14315177864286972772396),(1462,1540298698834763798),(1463,68727597703262),(1464,131404995559591),(1465,69521204589670402033369222),(1466,9187550532977523703905),(1467,1062977070912282788),(1468,1121526065091354820),(1469,9187519006128649724039),(1470,1121527164602982497),(1471,1720437186371412047),(1472,9445872506202488479932),(1473,7969961830873688367239),(1474,1603340847884836900),(1475,8389599342),(1476,1531276106215890964),(1477,1540278906820018231),(1478,3088695),(1479,2547833),(1480,67628085731350),(1481,1126026915805282482),(1482,1387141674270367764),(1483,20736819220),(1484,990910679573217413),(1485,8389304385),(1486,18790916118),(1487,1544788004340949014),(1488,5839167552),(1489,1535760461839351828),(1490,169337474687026),(1491,436895897663053884),(1492,12684566593),(1493,76473450434700800018350225),(1494,70126147096801536703266948),(1495,544982288719904821),(1496,66524480462901),(1497,8389599297),(1498,77379554490087314904318097),(1499,2924853),(1500,972895731106570390),(1501,1121518367436087446),(1502,36875853429412795251048468),(1503,170427993727007),(1504,9335174021313602404500),(1505,1153058409979633880),(1506,1153058409308528856),(1507,999917878962176135),(1508,8191327264457945768071),(1509,1121518367436087431),(1510,9335137996365948010660),(1511,8523395679382683246727),(1512,1121528813937500375),(1513,8707908163813707849909),(1514,12080816263),(1515,5192923331458787924176897320853652),(1516,1139543212782297220),(1517,238047958810662),(1518,8191322758109539254407),(1519,77380587633858427940462738),(1520,1130525566757953671),(1521,25301065793),(1522,68727597834343),(1523,1040457421158785193),(1524,9335178524913699397813),(1525,1878034033519509524),(1526,1153060608667254995),(1527,9445872495206566863053),(1528,35737685082132),(1529,170430141227061),(1530,1135039063399170237),(1531,13577312605486631624745),(1532,8389402718),(1533,69521425955105635693084806),(1534,999919528296767638),(1535,68727597662261),(1536,9335137994716412084412),(1537,9335065929974743187652),(1538,1008928925903593630),(1539,175930249584693),(1540,56494725369673081613575009960063975428),(1541,131957436039345),(1542,1153058409375604949),(1543,71335183677961894102401192),(1544,584377824689863841435209760933),(1545,1950115267191676969),(1546,563010433071169621),(1547,227055460081719),(1548,2793783),(1549,762589200042650530362150666244),(1550,8120336392),(1551,10134429716),(1552,1603411766250586148),(1553,153934379515921),(1554,66524144877606),(1555,544965794837348374),(1556,1540284404713701431),(1557,9335097462319832539309),(1558,131957435777167),(1559,1720497661390233703),(1560,1720443784515035223),(1561,131406002446470),(1562,75264340174670879870623957),(1563,9445746396616225054880),(1564,115465403821309382422569039),(1565,193528073035870),(1566,66796287849531699655639060),(1567,66524144902182),(1568,116561924366501),(1569,77380587593332632860598448),(1570,1139534415213011092),(1571,1396163716931960851),(1572,15385147574503101579341),(1573,732948758531360015135107252228),(1574,1720563079982800927),(1575,1657386790648406055),(1576,1139534415213011140),(1577,126041880375618785197236244),(1578,4464598510126361813012),(1579,7464233777429770628539699872514124),(1580,210014103625815),(1581,1720563081526566943),(1582,1720441585491435542),(1583,3763487110841554223108),(1584,3505273228957730586668),(1585,1387155418501308469),(1586,123709689569425),(1587,77380587633869427217891501),(1588,1022438075987951764),(1589,193520556818509),(1590,1139547611097530584),(1591,139103322218702),(1592,30829305680793252013326340),(1593,1612349146650796070),(1594,13909340484164552802326),(1595,999917878961954963),(1596,11363649242107862130708),(1597,15680196388944639074345),(1598,1153060608667254963),(1599,67103352950438941372235908),(1600,1697924137312157775),(1601,105565801316527),(1602,8560329705974398263431),(1603,1783478785128718412),(1604,77380144655278989490208928),(1605,170430141227058),(1606,36573732700023320383660052),(1607,1071984270166999175),(1608,66526292402196),(1609,3763541157889266212870),(1610,1396172513025105961),(1611,153941291900948),(1612,1396172513025007647),(1613,210015110439015),(1614,563012082741321776),(1615,563010433071112277),(1616,1337625717869289513),(1617,28790136854),(1618,3800484172986658979881),(1619,77380144848943670346776751),(1620,1391638675888308232),(1621,77379554481080115716956305),(1622,1071984270166507591),(1623,549711270910478344857154936974),(1624,15385134050510213890067),(1625,12617996332616565317651),(1626,436896997308817430),(1627,28715308994614063085436932),(1628,217709544120398),(1629,66526762164262),(1630,12618969110135272038422),(1631,207263780880439),(1632,9187491977934352736390),(1633,9335065929974877429893),(1634,193528878342231),(1635,279808000370424894123485380652),(1636,1603336999258267693),(1637,31131795439656287464644612),(1638,563003285440045109),(1639,66526292525111),(1640,35738154868786),(1641,162179173105668),(1642,549495785898303543),(1643,51180470761046790885784469970549645332),(1644,170436315242534),(1645,34156176249234388490338350),(1646,563001636306739222),(1647,68725785681975),(1648,563012082741321798),(1649,11363649245956354228265),(1650,37783433377473434432798768),(1651,126457663250575),(1652,2140070035821533782020),(1653,810742502202318997),(1654,6287794582671328658943031914979332),(1655,153935184994309),(1656,10920927390935567114248),(1657,13134536697925339521029),(1658,1788082987385126916),(1659,115465033855101944296251471),(1660,1657386791655301168),(1661,143617668984422448746939432964),(1662,224855966539780),(1663,34156249842536655616139268),(1664,117661570228375),(1665,1441220607819128877),(1666,14905478154053231190060),(1667,30829748429675369062522886),(1668,15385147574503235821645),(1669,93089501958331363368271878),(1670,9335083949869669654692),(1671,170435509936150),(1672,1612356293946564646),(1673,33551012273072582468943916),(1674,1837662169597747294),(1675,14647106637931078631428),(1676,193528878342224),(1677,1261055727171174407),(1678,66526292205588),(1679,66528037314601),(1680,123625283092460846325055492),(1681,15237452008780970213426),(1682,210015110160455),(1683,14094852772111974023247),(1684,72544109506583723806933158),(1685,14020088513049668362285),(1686,66526292115475),(1687,1333091880732491793),(1688,1261030437128667143),(1689,11474325221644538396692),(1690,210014909112367),(1691,115463853299514970632282134),(1692,1819520774273712169),(1693,11363649248705133223956),(1694,1711436585125814331),(1695,2089311044680134223620899460161575),(1696,8560329705973257527431),(1697,106115691372716),(1698,11363487112520941248532),(1699,1783494178157273166),(1700,841829452995864751357164568580),(1701,6247616059698279057990599152410644),(1702,1157564208629153856),(1703,1387137825308483604),(1704,10920963410386737242120),(1705,1085497268072390852),(1706,626467786025566774630070681732),(1707,98530332310453589293457414),(1708,1873545279245025287),(1709,1819489987679658030),(1710,7121262956101197283358),(1711,9445872506202152607909),(1712,16617074155169572504502732592427188230),(1713,66528037314607),(1714,224855832305670),(1715,9335097462319832473769),(1716,1044962118283944007),(1717,8892375605650314879142),(1718,47834460618807),(1719,77379997225459182223335584),(1720,11342110805),(1721,228699895136264),(1722,53332153114679),(1723,270245117116465172),(1724,9335178533710396661980),(1725,8560320698774942154884),(1726,3023169),(1727,14094969864054763257903),(1728,27716960366),(1729,13208377720165357772847),(1730,210014908571687),(1731,619039843558363570424115511442),(1732,37782363340203724858834988),(1733,8892344070006422151300),(1734,77380144799410672119685280),(1735,563009332888379445),(1736,9150593932853005426741),(1737,227056735281246),(1738,175929444278289),(1739,46733606690866),(1740,508958439301840943),(1741,71939609680763667063554182),(1742,1085491219885859022),(1743,132506252427473),(1744,11363464594521126412293),(1745,16711491638),(1746,153937466613780),(1747,633898145016036473604085645471),(1748,32644797613767974375989252),(1749,9445746396615621009568),(1750,591805464999363113123472277638),(1751,16711688244),(1752,30528513261094473547677716),(1753,1950091627557322772),(1754,1121523316176773159),(1755,169876023050248),(1756,77380587377136757714043040),(1757,93997782959226897801060393),(1758,216195324518236177),(1759,1265544484197007380),(1760,93093744740997362247434246),(1761,77380587593330981445533873),(1762,1139543212782207150),(1763,633901773564580931693564100791),(1764,2854839791214943215875359037719356054058999849),(1765,132506789404792),(1766,72845455265533977341075592),(1767,3122448733597168689472183462492752653754638356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695528,get4 s2695528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a42ea83d7192d 0x1fdc3558dcf0af2 0x30f413f88c70df2 0x10841fc84490196) (w 0x2e8440e860507be 0x21540b38dc905b2 0x325e6e5885b103a 0x194432b8d911051)) (q (w 0x8242e64829992e 0x1e9c6a2876a992f 0x1df43ba81fd0df6 0x181c30b850d03aa) (w 0x356419b855b0af2 0x1cfc4a486450c82 0x215c0b384ff187a 0x19441ef80cb10aa))) (q (q (w 0x325239fc8291742 0x1cfc40e476b9b76 0x156c3bd8b848e7f 0x59c13f85e30dee) (w 0x1dd62d085ca8bc7 0xc123d3c213192d 0x34843c7814303ae 0x2ef4452877b04ba)) (q (w 0x185c37886f7066e 0x178c13f89490c0e 0x18741ef816709fe 0x32c5d082d90632) (w 0x20a42d4885710aa 0x25620a1c73f0ca2 0x265c18f81d7923a 0x50e0a1881c860b)))) (q (q (q (w 0x2e842f1c3190581 0x79c2ea41438286 0x140c38f8b7883cf 0x52452e471f8a9a) (w 0x7f42d383b501be 0x172c0878115022e 0x139417481391a16 0x346c42987f709da)) (q (w 0x1bec35e89011b4a 0xf7c200874b0d5a 0x15c406e871f08e2 0x1534328860507f2) (w 0x45e06281431742 0x20720a1c00902f9 0x79c28e4117822e 0x45c42d4149981e))) (q (q (w 0x79e0c18d68822f 0x75208bc1171019 0x172e2f286170d2a 0x146c28e86131881) (w 0x15c43288a7b0bca 0x15045bb471f8a9a 0x20a616c8db28e7f 0x45c36cc6d910b1)) (q (w 0x13ca480c0cf1742 0x24044064949899a 0x3bc0728d609203 0x303a4c3c3df130e) (w 0x2e824cbc63d0bca 0x8bc282898705d2 0x45c48088591742 0x2b5208bc0cf101a))))) (q (q (q (q (w 0x174089490186ea 0x2dde0728672930f 0x36b208bc1171039 0xe1c3ca4ba18012) (w 0x24045fb4bbd8c7a 0x30f61a18d549203 0x357c3374c418012 0x7bc2904c978afe)) (q (w 0x342e1108d5a83df 0x25f2663c58d198d 0x11ac1fb41d783ae 0x256413d40b18162) (w 0x1c2c38688d71286 0x2c416b446b863a 0x9ea4ecc26913b2 0x366a483c259120e))) (q (q (w 0x20e0428083042e 0x330a57cc02f15f1 0x195c6214cc38882 0x1e460ee87909887) (w 0x2b1a041c2110105 0x30c68e4ac78322 0x27e0b3809e9aab 0x302267bc39b19ed)) (q (w 0x3144634c099556 0x357e3298852918f 0x29ea08bc2ab022d 0x324a6b0c57117a6) (w 0x26640c5818906f2 0x12e445382991ada 0x22fc2b6839f0d46 0x20b41ef80f11326)))) (q (q (q (w 0x14da08bc80d022e 0x185c6e2456d874a 0x45a4c9c6410c8a 0x1b6c04f41179ae2) (w 0x17a41524d6992aa 0x16442c58c5e8bd3 0x35c60f185b49adb 0x1a8a08bc11710b5)) (q (w 0x75c18f46838d06 0x45e062811683af 0x23026c8c25f0dc5 0x19445e14d9b9a22) (w 0x45e02281169b4b 0x1cfa6d9c3710a2d 0x324a608c5031822 0x26fc5534dbb8732))) (q (q (w 0x37162f28640954f 0x23526e4c4bd18bd 0x2ac42704dcf81be 0x240c4ed8c2318d6) (w 0x1bc437c88d70d56 0x2bac6dd4dd184fa 0x35644d28c6b09c2 0x1be44a188a51206)) (q (w 0x1494174827f0de2 0xf946e84d598962 0x59c6ac85e10bb2 0x16a440e880d10aa) (w 0x30344294d598962 0x45c6ddc85b109e 0x194432b887e9ba3 0x253a6accd591ba2)))))) (q (q (q (q (q (w 0x253e0b389431136 0x43a6accdcb1ab1 0x2e5c13e48c99192 0x259a5cbc25d01ca) (w 0x366437249678962 0xf9c07288c89b33 0xfc44e810e9193 0x250c629489d81de)) (q (w 0x372e3298c0c98a7 0x36ee42986531b75 0x356440e86d91019 0x66601e81988db3) (w 0x35660de81cd0d96 0x252a6e8c6150f29 0x11226e9c22f0962 0x36942b880dd186a))) (q (q (w 0x30d46e98858986b 0x108426a8b7d0b12 0x1b642a181171b76 0x20b236cc80d10b6) (w 0x374e41e8c35855e 0x107a36cc85b0db2 0xd040e08dd58062 0xcbc11f81ec9baf)) (q (w 0x1b642f985e2847f 0x17e431887b88bc7 0x8fc50e8a948c63 0x1f8c188824f02a2) (w 0x13841dc88590fee 0x308c08a80590962 0x1eec3dc86ad1206 0xf9455d4a1d8bf2)))) (q (q (q (w 0x13841dd8c5f134a 0x18407289a58962 0x240c68d8115021e 0x1ebc3dc86ad114a) (w 0x149450e85fd0f76 0x178c3188471107a 0x178e40686d91a3a 0x18c616c8dc11529)) (q (w 0x1b642f985e30579 0x1ee44818cc48bc7 0x17cc1604a1d8bf2 0xba418f42c18db2) (w 0x2aee2fc87bb0e2a 0xd94662cc3909c1 0x11dc24386770962 0x43c03080e513c6))) (q (q (w 0x235c4818d1b022a 0x1ebc3dc86ad114a 0x25924f1c5f90f76 0x43c01d89a5002e) (w 0x229446b8903022a 0x1ebc3dc86ad0df6 0x205446485f90f76 0x19644f188070de6)) (q (w 0x178c29284210582 0x95c15245e38db2 0x25961d08c5e8de7 0x9ec6a181a30de5) (w 0x1bce16c8301152a 0xc8a4d2c1a303a9 0x7fa4f1c31f1a16 0x372421441ff82ca))))) (q (q (q (q (w 0x342e2f0825d11a2 0x213a6e0c07f0299 0xcf42904dc9822e 0x68c2f44dd98afa) (w 0x7b6197864103da 0x7b22f1c5e310a5 0x314c3ff41ed8de6 0x7545c0855b0afe)) (q (w 0xc44187830b152a 0x127406f80eb03da 0x127411f430b8cb6 0x15fc6a1430f8cb6) (w 0x2e0452e830f10aa 0x9f413d816705b2 0xc2c08880611a16 0x207468d865b0a4a))) (q (q (w 0x7b418887ee8617 0x201c08780df01d6 0x1bec35687b10616 0x17e43d788a50f76) (w 0x1f6a0f6c65b093a 0x43c07587ef00c6 0x7b40aa8157022a 0x1eec3568dc90bc6)) (q (w 0xaf416086d90bf2 0x75a075c6d90be6 0xac442584b105d2 0x1d4c21241ed81d6) (w 0x7b4158887e8583 0x7b6416881d01d6 0xc2e56d83a50a7d 0x372a187c2b110b5)))) (q (q (q (w 0xc3c41c882f0a96 0x7b6075811703da 0x7b418782b91071 0x11c447441ed81d6) (w 0x140c0bb81c0861f 0x178e1ab836c884b 0xc8a0f6cabb03d9 0xc7c16e82ed1a0a)) (q (w 0x1b92379c7150db3 0x20723a9c2dd05da 0xbcc37241ed83da 0xe0c1a247db85c2) (w 0xab40f6883c900f 0x9ea075c82d01d6 0x32b465f41ed84b6 0x235c62e85f90b12))) (q (q (w 0x3c44538d0f01e2 0x1eec5198bf291d3 0x79c4864cad8bf2 0x290a0f3cc290d2e) (w 0x76419246979a52 0x3aa614c2e704fe 0x229c46a4d05917e 0x3ac0788d050d46)) (q (w 0x229446b81e681d7 0x20720f3c4b101e2 0x8ac48340eb81d6 0xeb41b6490785ce) (w 0x28d419e853b0a72 0x179c30b8615083a 0x22f2682c5450a06 0xdb263ecc7d0b8a))))))) (q (q (q (q (q (q (w 0xdd42da4d0b867a 0x207406180ea9a1f 0x243402e896481d7 0x261a4b2c1130856) (w 0xf94558498781de 0x28bc213890d0742 0x20721d0c4b10856 0x2f143d04d298186)) (q (w 0x111c6d28653088e 0xbb416e8d989b93 0xa6a6ccc31f045e 0xf94213429b81e2) (w 0xf9c65943e58972 0x376e0c289ce9967 0x1f7611782330fb9 0x1fa63ee87e91029))) (q (q (w 0x190431e82690cd1 0x252334c5e9054a 0x3dc588407780ee 0x1d7405a88c2812b) (w 0x26cc13f40f7929e 0x1b9c1e4475d8eba 0x185c2bc8da68793 0x19ca4d9c6410c8a)) (q (w 0x300a05ec0bd019a 0x267413f4b11868a 0x2f43ed499d837a 0x265e1808996817b) (w 0x105a6d3c0cd07d1 0x377e24c8ddd87de 0x9640c58683021d 0x33404f4de181e2)))) (q (q (q (w 0x250c36d878318f2 0x2e5204fc6ff0e06 0x309a066c10f0f3e 0x9ea36dc2590316) (w 0x1a8c4a188a511a2 0x30c613cb9d0d4a 0x37963558c229bc7 0x30462b885411821)) (q (w 0x2fce5f98ca30e09 0x17ea651c0c31bc1 0x7a42e84c7598ea 0x15f41b641e98af2) (w 0x379e58584169bc3 0x1b7437d8add18f1 0x59c6d48b850efa 0x31e26d4c18b04b2))) (q (q (w 0x37a60618b9d0f3e 0xdb26f5c5e514f5 0x17362ea85cd0752 0xba40618dbf0229) (w 0x36fe208851a8bab 0x1044685861509d5 0x15c45be8b790b3a 0xad441e44119b4a)) (q (w 0x27ce19889f29bdb 0x37be2f3855b083a 0x179c2ef8c210721 0x226c24e80f719c6) (w 0x37bc32040f782ce 0x2d407b82d91702 0x3de44d849d129e 0x1eec3d886fb10aa))))) (q (q (q (q (w 0x1c246ce4c218bf6 0x127419584fb186e 0x37be2f384169b3b 0x352a5dbcbb704fd) (w 0x17426a5c41d016a 0x33ac20e4df18762 0x168454a4ceb8a42 0xbec09983cb0ba2)) (q (w 0x2a540998ca69be7 0x250c07b413385f6 0x1c5c0c0841c81ef 0x135a653c9370bce) (w 0x24dc2f382ff1186 0x35744d987f289af 0x135c05a8c911a3a 0xbfc2fd87b11136))) (q (q (w 0x264a461c49d054e 0x30c5ca4993952a 0xdb268ec2d91367 0x357638488d30aee) (w 0x2c4624e8b991621 0x5326fac0c3129d 0xd5c29f4caf995e 0x35a6fbc5a3034a)) (q (w 0x59c2ea40d7814a 0x3742f28bd28bab 0x15342b884eb1266 0x2f4e2f38b1081bb) (w 0x36745c086410aee 0xcac27d4d9d893a 0x37ee3208bbd1bf3 0x105c5f78df90c25)))) (q (q (q (w 0x36746fd85e71622 0x179c6014d9d893a 0x2e043208b0b1bf3 0x31ea6fdc28901aa) (w 0x31ee20b86f70662 0x9e46788ccb0371 0x1df404b86fb14ba 0xa401782d90766)) (q (w 0x19042798b850022 0xf2c2ad85c71616 0x357446984e70bce 0x111c24e86051782) (w 0x3de07b86d702ce 0x1df42f3882903d5 0x2e1458884f309f6 0x12742ad85770b8a))) (q (q (w 0x31ec13f41eb82ce 0x2e041c882d90bce 0x59c07b80b503d6 0x111c24e8605101a) (w 0x3de2238da510ae 0x25a0f5c3cb1291 0x13cc0ac80290766 0x7ac2e38b0b15f2)) (q (w 0x234c27383cb186e 0x37ea0f5c49d1aba 0x2c040f544e7893a 0x2ef45f78bd283d7) (w 0x12745eb477d893a 0x2a6c6ef4829888e 0x14546fc49498c2a 0x145624e8b810c82)))))) (q (q (q (q (q (w 0x342c6f08bed1805 0x14546e54a9b893a 0x2c045534515888e 0x215c13880ea9783) (w 0x2c646118ab097af 0x12c40618aeb09c2 0x25543dd86ad0b52 0x13fc3dc89030f5e)) (q (w 0x59c5a5837b0bf2 0x214c5eb880d1692 0x3040874b4990aa 0x179c06a8de697af) (w 0xbfc49b84d70c8a 0x207441e844d0f9e 0x1ec43dc889b1206 0x12c42f984210bee))) (q (q (w 0xc7a226c8531692 0x121c2714b498ea6 0x2fbe10e832297db 0x1ba469c4b499692) (w 0x30467e4c0395d6 0x138461c8c028183 0x12c4601c79718d6 0x1ebc46b88a5101a)) (q (w 0x11342fc87b91206 0x1d4c3ad444d90a6 0x1136226885498f7 0xd94558805f0ced) (w 0x30c08a88c9113a 0x12c42708c6b15d6 0x3060608c22913b 0x3d4467878912d1)))) (q (q (q (w 0x2c3c4648afa81eb 0x25a63478c7a8f13 0x40c680ef12c9 0x1e5c4b48789000a) (w 0x255445287bb0d5a 0x162fc87af11ae 0x2d2c21181b11515 0x2c3c2ad81b3022a)) (q (w 0x1eb416c87530c8a 0x25543dd86ad031a 0x1600285f90f5e 0x342c41e8c3b0265) (w 0x240c3dd86fb1a96 0x18542f385710f72 0x12c42fe84eb1266 0x63617f881c8267))) (q (q (w 0x1f3c099883d1266 0x12c42fe87b91206 0xc0417f8c0e8267 0x15c427589330bca) (w 0x4ce099844c8f13 0xa36552828d0839 0x86c4818c3b0ba1 0x16242fe875b0f72)) (q (w 0x17f43d788d70c8e 0xb6427586070ae2 0x4cc50e84b11266 0x752099c853089a) (w 0x6640db444d8486 0x1ec444d8a5e8333 0x1edc23687af12aa 0x1f3e078882c8c8f))))) (q (q (q (q (w 0x31ac6cc8aeb0dd1 0x138461c889c92cb 0x1ab445288d71206 0x17e43dd87af0f72) (w 0x25a66f78640913b 0x31d250ec18b1445 0x8bc3ad4a238316 0x1ee44818c0294bf)) (q (w 0x17f43d788d7114a 0x12fc07a4afb8962 0x12fe2c58a2281eb 0x2ac2511c3c117d9) (w 0x30e41b283a10182 0x12c45758c6b09c2 0xe860308cfc8183 0x6cc089805d16c9))) (q (q (w 0x1845614ab199fa 0xeec55b8ab11587 0xd2c1894ab188ee 0x229466243138b1a) (w 0x894192458d91ae 0x2ac40604b4b85da 0x1eec35684dd09c2 0x240c3d788d7114a)) (q (w 0x203425885fd0f72 0x3042588c6a8183 0x3062fe87b91206 0x13720fac1f503a9) (w 0x3162558c4ab08ee 0x1ba436c4c038b16 0x30ee154882c9873 0x30e2079c0f31a2d)))) (q (q (q (w 0x3c45ce4c759446 0x31c05c867698f7 0xe6423b8b64998b 0x138426e8c6b0856) (w 0x321c1e18bec96cb 0x19ac343806516ca 0xf0e00a80b713f2 0x12c42fe8c170f5d)) (q (w 0x1ebc6c9889c8d0f 0x364c543489d8bf6 0x227644e881c950f 0x227644e80eb10ad) (w 0x43c215803f0785 0x12c444e43c38226 0x30615480c0913b 0x20b25b2cd930f5d))) (q (q (w 0x30444e46878d0e 0x1a8c1e140c18d0e 0x12c40f38b1d119e 0x3bc35f43c381e2) (w 0x43c614827f04ba 0x1c5417480c304f6 0x17e43dd86fb0d5a 0x1a1c6d081148d0f)) (q (w 0x1bec35682e90186 0xaf2343c5f90f76 0x168456c46bf8be6 0x179c58884f10ba6) (w 0xdb244ec2411886 0xcbc10a85d30796 0x90430a8c43113a 0x20f424e82ff126e)))))))) (q (q (q (q (q (q (q (w 0x4cc24e86bf1782 0x214a099c0c11a9a 0x17cc15f46bf8182 0x20ca099c1330632) (w 0x30443d88130eca 0x20d4461882a9067 0x4ca060c6570182 0x206a099c5f30aaa)) (q (w 0x342a36dc8470db6 0xc040aa8ceb1452 0x3c440687f70db6 0x1ebc45288d7189a) (w 0x18542f28b810bfa 0x12742b883910bce 0x1b6e41986570266 0xc046f98d0b19d5))) (q (q (w 0x2e0436d882b1037 0x179c30a85e50cae 0x127409985710722 0x195c5c08aad1066) (w 0x1b6e41981330ae2 0x15c432b8ba91701 0x4ce36d88330266 0x203432b8c211039)) (q (w 0x195c40d46db8d7e 0x179c2f28c010ae2 0x20f424e8d790c2a 0x4cc59786bf0db6) (w 0xc9411687e29037 0x342c3fb8a2902a6 0x35e430a8c0105b2 0x7bc6754833893a)))) (q (q (q (w 0x181c4f4880d1066 0x30046bc85e50bce 0x1c5446b86db0ae2 0x12742fe87bb0f5e) (w 0x120f7c81b0d7e 0x215c42a8bc103fa 0x195c40d849d101a 0x1742002c6bf03de)) (q (w 0xc542f485a10412 0x2c043f780fb1782 0xd0468583cb1066 0x181c30a828d13d2) (w 0x15c46008d790bce 0x1ebc38a88d7000a 0x206c0f785fd0f76 0x1afc32b849d0266))) (q (q (w 0x20746fa8854800b 0x1afc2fb87b1093a 0x265c5c040fb901a 0x13dc1dc85b30ab6) (w 0x1fdc0aa8b650952 0x11b442c858b18b6 0x1ebc3db88a511ae 0x215c41e849d0bfa)) (q (w 0x17cc002855701f6 0x196c41e40fb8d7e 0x216207dc6bf01f6 0x1ebc46b86071182) (w 0x3ec24e8be90bfa 0x3ee42b80050d7e 0x20f2099c15309ed 0x4bc69f40fb81f6))))) (q (q (q (q (w 0x157c533852b18b2 0x191c4aa88d70ac2 0x13fc2c585f70f5e 0x14406885910aa) (w 0xa360f1832483df 0x2fdc1ba8cf715aa 0x235c2368c5914d2 0x1ebc3db8715114a)) (q (w 0x162c11785fd0f76 0x7bc282880d10b2 0x1607d80050c3a 0x215a07dcb0f0ea5) (w 0xebc04d4005800a 0x16864a7891283df 0x32b42f4c2ad1059 0x20744f084d68db7))) (q (q (w 0x1eec356849d01e2 0x196c2fa87b11136 0x1fbe153881c89af 0x1afc36d84d7105a) (w 0x1ab45ce44d790aa 0x1236dc5f50f76 0x32fa26bc83d09ae 0x1eec51980f11a6e)) (q (w 0x207240dc7af11ae 0x206c55d88339876 0x135e00284d70bfa 0x1a1a41ac3e71669) (w 0x20f2343c505035a 0x20722f4ccad0bd2 0x17a441e889d8566 0x1a1c26b45e9800a)))) (q (q (q (w 0x20ca26bc5e9000a 0x142fe84d71036 0x8c4697400590ae 0x17a6075800489af) (w 0x17f43d788e90009 0x1a1c653883c8d0f 0x1afc24e86571602 0x2cbc060481b8bd2)) (q (w 0x17a435f881b0183 0x17cc14882be9037 0x230e40d88c18632 0xd6c1e5898b0ba5) (w 0x31a416c8b0b0012 0x1a546e3853d0722 0x195c24e84210b96 0x19024c5c1a30b3e))) (q (q (w 0x8624cbc6571752 0xc5c04183250436 0x2b1416c81a30fee 0x17942f3841d0302) (w 0x167c538898b132e 0x1c542f984211782 0x1458085fd0f76 0x206c4618319105a)) (q (w 0x17a435f849d0cae 0x1ab445f80c08107 0x1afc2f485fd0f76 0x20c05a88c10183) (w 0x14fc2f1800e8303 0x19146e286150aee 0x167c0d182390c82 0x3040c0882d1782)))))) (q (q (q (q (q (w 0x20c05a80d301aa 0x17a424e80050cae 0x1afc2fe87bb0e2a 0x160c309841c8107) (w 0x2fa432281f30bce 0x127432d82ff0e2e 0x20c35f85e9107a 0x30405a8c908183)) (q (w 0x1a1a060c5e91626 0x6062f980830ab2 0xb6410ccad110b1 0x10762fe87bb0e2a) (w 0xb745f78d59036d 0x216410c822f05da 0x17f43dd86dd0e2a 0x203420e8ac502be))) (q (q (w 0x1429285f30302 0x30418c80830bd2 0x1bcc5618b768303 0x203468d8859021e) (w 0x20c0608181016a 0x20e2fe87bb0d5a 0x24f2060c8f70f5d 0x74c5e04181845e)) (q (w 0x17a4159883c883b 0x8ac2cd45838106 0x1b4c18e81cd0f32 0x70c0cb82d90d96) (w 0x11c12b825f040a 0xa6414a8c5d097a 0x3c447488cd199e 0x6b42f480050a4a)))) (q (q (q (w 0x1eec51987150106 0x160c2fe87af11ae 0x70e04185e91876 0x70c05a8c911875) (w 0x1a8a041c0830bd2 0xa3a0e1c8bf11d2 0x178e32185838a32 0x1482343c0f116a9)) (q (w 0x37dc55346d38682 0x15f42bf800f06da 0x191430a80d301aa 0x196c17f8be91662) (w 0x20c28185e9107a 0x1bce35f849d000a 0x15042b887a71ad5 0x1b4a38bc6570a06))) (q (q (w 0x239c10c46d382f6 0x203416c89bf0e2e 0x300468f88588433 0x1bcc2f4880d0432) (w 0x1afc24e8083000a 0x22f410681c48433 0x3c51a81d50096 0x2652379c26704ca)) (q (w 0x20cc2f188e905b2 0x20f421286f31a0a 0x5d424e82b304e2 0x2f9c2a28d670d7e) (w 0x20c28182190bd2 0x70c41645e3800a 0x17a42f180b50552 0x1404182190a8a))))) (q (q (q (q (w 0x20346518856800b 0x374c42d4083903a 0x75a041c083000a 0x2e5c10e86731ab6) (w 0x175403080c312ce 0x70e42984b102ce 0x3bc02e834d113d 0x215c42984b10386)) (q (w 0x20740418855101a 0x20f407b85528107 0x194c2238d9d1b96 0x20c002885b10aa) (w 0x3c465a4083903a 0x33545cf8b6c81ef 0x267c0e1c4b101e2 0x70e0e1882c8433))) (q (q (w 0x1442d82190105 0x216a10cc85710a6 0x7ac6e545e3800a 0x111c15a84e70f42) (w 0x86424e80830bc6 0x20c329885a8107 0x2e7a041c0050432 0xb743718cb301e6)) (q (w 0x2d2c5a4831f0ce6 0x2022079c4b117de 0x2b0c07941eb8786 0x1c2c3518113007e) (w 0x20b40f380f101ee 0x151c07582ab03d6 0x3ce2f188530106 0x21641178acd1059)))) (q (q (q (w 0x20c07582ab101a 0x3ce2f180f310a6 0x178c0798ded01d5 0x139c07540f38106) (w 0x20c32984471b92 0x10da041c5e301e6 0x1932079c3ed0882 0x247432441eb8952)) (q (w 0xf0e2ce8a988433 0x25aa273c8e508b9 0x26a420045e9845e 0x104632884108d7f) (w 0x24d2379c0cb021d 0xba402047178962 0x97c2b286228f33 0x1e9e244890e8acb))) (q (q (w 0x1ba404c18519f5 0x15c0d443818702 0x18a240dc5390a6e 0x33c247827b12e6) (w 0x2e8c54b462985ee 0xb2c0934833819e 0x227e32081450156 0xdac1ed85c518d9)) (q (w 0x185424b863d06d2 0x22f66be85b68b8b 0x54c27985c510b5 0x213a2e2c49709ea) (w 0x2142460c117000a 0x1714460814517fa 0x21420a2c49709ea 0x1714460814512b6))))))) (q (q (q (q (q (q (w 0x171607481b2828b 0x14e2461c6150c81 0x45c428491d8546 0x256c44f8bfc926b) (w 0x125c27a8615126a 0x20fc0028840913f 0x11bc16588c4927b 0x125c30a83ef0f6a)) (q (w 0x125c30a8641109e 0x21420a2c89f028a 0x1104427489f9182 0x307244fc145113e) (w 0x15c15248c180c6 0x259e30a8bde918b 0x1ce66a1873903a9 0x23063f188c11019))) (q (q (w 0x216c44f896b818a 0x5142228157055a 0x19124c5c65b098a 0x267e2bc89978602) (w 0x2bc21f835d0e72 0x259c00680ab024a 0xfcc1b4836b07b6 0x2bc39c835c8157)) (q (w 0x2be1b5800d024a 0x2bc09382cb0261 0xda42188c671a86 0x13dc0558bab0c2a) (w 0x125c32d895b028a 0x3fc5ef40ab898a 0x256c30a80ab087e 0x196c262849707e6)))) (q (q (q (w 0x1f41238db88157 0x22ec63e82a480fb 0xd7403e83db010e 0x4140a6843f00a2) (w 0xda41b581230622 0x13dc4ad80ab07e6 0x262c26284970cb6 0x207c08b882080a3)) (q (w 0x1f46aa87f880fb 0x214203ec117000a 0xabc42d408780a2 0x227c263807c8157) (w 0x24dc04381170156 0x196c30a8051092e 0x1f6223885a80a3 0x21e42782af0bc5))) (q (q (w 0x2be32d84411b39 0x21bc43a80c30b41 0x127405788211022 0x2462057c2af0cb6) (w 0x2bc42741238992 0x2a6a057c087054e 0x110466187370992 0x196c028885107da)) (q (w 0xab404380af109e 0x2be2be8644810f 0x1742092cd110c91 0x24d40434127875a) (w 0xb2e3e28c788263 0x20721edc8270375 0x203442a80c5191a 0x2ac1568087054e))))) (q (q (q (q (w 0x253c40e443188e2 0x10c415380c50f62 0x2ac2fa865b010e 0x10c6156880d10aa) (w 0x179c2d0cc1f087d 0x269429f47378c82 0x2eb42d047398a06 0x9fc198815f006e)) (q (w 0x1eec3d886fb1566 0x1c439c85570bf6 0x1cdc16c82fb0602 0xf341d483a500d2) (w 0xabc32d812309ee 0x3141fc806b0156 0x21c1568431054e 0xde09884c906ce))) (q (q (w 0x2302034ca5d1019 0x2ac01b806b82ae 0xde04382ad018a 0x1eec19886fb19ad) (w 0x191416c85fb175e 0x14432d80371bc2 0x21c21880c50156 0x1f6a01bc2a7103a)) (q (w 0x19cc12788591a6a 0xcbc60e805d14ba 0x17641f187a905b2 0x235c0b284010bc2) (w 0x1ec43d78a1b11fe 0x7bc21f40718bf6 0xc9c1b684c9079a 0xf7460e88c100b2)))) (q (q (q (w 0x17ec3d888ff0802 0x203432d8c1f00e2 0x4c4028849f0fde 0xab401b80c508e2) (w 0x31403580870156 0xde04380ab055a 0x14621b85eb0a7d 0x2ed2038c3a506d9)) (q (w 0x13140a240878992 0x4c655f863c8247 0x19320f7c0090211 0x101a17dc4b50b22) (w 0x1ab406481150032 0xc9e3b188ff0eda 0x1432218c2f71365 0xb7c630416b82d6))) (q (q (w 0x2f5c33b455785de 0x1c3c45386a715d2 0xec5a645a18e16 0x18f65af810f022a) (w 0x5dc28f80290389 0x26e0ab809a82ef 0x1cde28185430a6d 0x1ce60e881d304a9)) (q (w 0xdb4685849b082d 0x1f6e2f38b028f8b 0x100401d80191555 0x207e0878115080e) (w 0x44c01e803f0a59 0x2e345a0403f87fa 0x1d221fec91f0bf2 0x2f5c089825f007a)))))) (q (q (q (q (q (w 0x1ab41fe82950532 0x17e43dd8a3315d2 0x20864728ad287fb 0x3392413c5ef086d) (w 0x45c41748bb8c12 0x11442048e59062 0x227e263889e929f 0x15be373878f0add)) (q (w 0x147a4adc3c11579 0xbac02049678a86 0x262e175831c8083 0x269608b800510c1) (w 0x2f0a4d9c0751021 0x7740db49e18cba 0x1eec36e8163170a 0x1a5a0b1c7b11136))) (q (q (w 0x15c439f41b78a86 0x23c647884c28d2f 0x26324f4c22f1175 0x17d62fa87b11162) (w 0x1002514c59511e1 0x2fe05f8a3587c6 0x8d2538c3a506b9 0x2d3c2944a979656)) (q (w 0x16bc3d84a998a56 0x282c1f445af8bfa 0x2ab60b689431136 0x9643788d690ded) (w 0x2af633286049567 0x13d2562c15514d9 0x125427a4b03870a 0xd6a595c4c51627)))) (q (q (q (w 0xf40884b2f9b56 0x2cc62b18620807b 0x2cd605d80c90ce5 0x14ec29b82130b49) (w 0x2d06221841a8427 0x31525a7c7251531 0x35fc35d4b658aba 0x124423e82e505f2)) (q (w 0x13245e342e58efe 0x2db62628bc68eff 0x117667c859108b9 0x2dde33183d71955) (w 0xbe41138d510c45 0x27ac64082e4844f 0x1ec4458855d0c12 0x1edc23687af11ae))) (q (q (w 0x14c44cd8ad085cb 0x1da467142f985e2 0x20ca3b4c9431162 0x20a43d0483385ee) (w 0x258430247a1888e 0x107c46985e70716 0x19b40de49618832 0x2e3624284e28cdb)) (q (w 0x1cba5cbc3530785 0xd46ea4ba38316 0x2eb62b9851a9753 0x133c5fe4baf8a9a) (w 0x262e117898a976b 0xfb401a80311681 0x125424d80708063 0x342a5a0c4f509f2))))) (q (q (q (q (w 0x29d421d845f0756 0xec421b445f87da 0xec421e4bd78a6e 0xd4c5264bdf875a) (w 0x25c0a3809c949b 0x2f9e27f87bc828f 0x9fa5f6c49b1b19 0x324a60bc0c305ee)) (q (w 0x59c5f34c1f873e 0x308632d8d9c97cf 0x13ca61dc4c517f9 0x259a621c3cb0cba) (w 0x133c68549678a06 0xfc40698418989b 0x1741be851698b3 0x45409e84070146))) (q (q (w 0x1a7c4a6810f1586 0x334262dc0c50d56 0x31a61788c6784b2 0x362263ec2f11175) (w 0x22ec2c882df05de 0x3622640c22f00e6 0x2d3c3714c8d8b22 0x324607e800e969f)) (q (w 0x2732651ca750206 0x2ce23c0ca330f02 0xbe20b4c1690192 0x13146cf49cd891e) (w 0x2612653c4f509f6 0xebc6734985820a 0x29bc5f68b629957 0x2e125b1c441194e)))) (q (q (q (w 0x7662b08a6903b2 0xb525c1c3591705 0x97c40440b18162 0x3b40c48682994f) (w 0x14ba659c5e113ae 0x1e043e9452f8692 0x337a3c0c6490fb2 0x15c5974cb58962)) (q (w 0x150c28187370a72 0x14e402b8a06999f 0x2a546e14a078a6e 0x11a42f84cd18482) (w 0x2a605280a90872 0x118c22f80ad0be1 0xfb405484190836 0x15cc6a940a98a06))) (q (q (w 0x41421f40ad9a16 0x110c1f684368837 0x255446b8a6a88bf 0x2e4406044638b16) (w 0x18f2060c0e90bf2 0x11a62418435096a 0x29ae32185bd0c81 0x27225c8c65919a1)) (q (w 0xffc2008371003e 0x10dc1a48528803f 0x19221ffc3dd0bba 0x12dc06048cb9196) (w 0x27261b38c048183 0x2e5a522ca450c95 0x15146424b978a82 0x26ac5dd4c058a06))))))))) (q (q (q (q (q (q (q (q (w 0x27241a249ab9796 0x2f2e24d836c9393 0x2fb2059c1210165 0xb942fb41218cc6) (w 0x1eb40ed832285cb 0x1c54642c3fd17db 0x24b2668c5fd0f76 0xfb42218b991356)) (q (w 0x26a64d489f099ab 0x23fc3b686fb019e 0x22c451d4cd78ec6 0x8542d24ce39136) (w 0x2d0c01f874899cb 0x15146b3474989fe 0xe341a14b438a06 0x36043784ce7805e))) (q (q (w 0x1636258858c99d7 0x4423a6c92b0e99 0x39c4fc406980d2 0x32a469d492b81c2) (w 0x19e615186789953 0x33c628181791af5 0x68c53282150549 0x140c619853a99ef)) (q (w 0x35ea619c3f5001a 0x2c28189d9050e 0x33ee1fa83f10bce 0x33ec1508c330a71) (w 0x3fc1ad4c338a06 0x14e415283ad01ff 0x17c4168800d0a76 0x33ee28182631866)))) (q (q (q (w 0x19e4069828b147d 0x140c61982d519f6 0x30ce178883e8cf3 0x7dc14780d319e1) (w 0x68c0ea81790a3a 0x19e400582630a06 0x14742ba8ce499e3 0x33dc15281d50516)) (q (w 0xeb433c8263014a 0x140c67885390a76 0x14740fb828e99f7 0x3fc67b41f782f2) (w 0xeb467d81f703aa 0x19e4678853b0a72 0x3fe1318503001a 0xa3c0ea83f71511))) (q (q (w 0xd6c51f857506d6 0x19e6004817b0a3a 0x172c53583890a35 0x33dc2d289bf0ae2) (w 0x14ec29c805506ae 0x140c6158263034e 0x21821c4c0ff001e 0x1ebc46b8c31008a)) (q (w 0x327c43f45cb8bf2 0x21d22e5c5cb10d2 0x14ea2e5c5cb170e 0x68c53285a306b6) (w 0x5ec51f828f137e 0x98c28183890012 0x21dc23988808713 0x172c1c4888f10d6))))) (q (q (q (q (w 0x161417e81d488e7 0x28fc19f81f7051e 0x5ec33c851f0a3a 0x14dc53281a7001e) (w 0x3fc13185030a72 0x5e451f81f68b97 0x13ca33cc2630a06 0xd0c28d85bd0b7e)) (q (w 0xfdc233846106d2 0x112c23982d10be2 0x15453082ab054a 0x98c28181a70a76) (w 0x3c2e5858901fe 0x21fe33c81d501fe 0xdb4233846109e5 0x16742de85bf0be2))) (q (q (w 0x11cc2258585059a 0x28fc155833f051e 0x21fc0bd851f0a3a 0x1624131850303aa) (w 0xb3633c83890b96 0x168c67b8d010a75 0x98c28182cd0346 0x2eb41b642cd8b96)) (q (w 0xb442f883ef1a16 0x14d41ad8055054a 0x1a5438c81d504c6 0xe262ce82cd0a06) (w 0x69c225c17b001d 0x7060e0800e88cf 0x14ec233c1a708ce 0xb3428180ff0712)))) (q (q (q (w 0x3c0bd81c08713 0x140c23385388383 0x2982233c2cd01fe 0x69c29d805519ee) (w 0x3fc13185030382 0x119c1c48467059a 0x140c07f81c0859b 0x119e1ac8d408713)) (q (w 0xdb417e859d0b09 0x1d0c19f828f0a3a 0xce281800f0066 0x16ac019844b0a3d) (w 0x14dc0d1867903aa 0xe2407f82630a76 0xce28182cd08ce 0x68c6b586350b09))) (q (q (w 0x16ac1f981d50be2 0x28fc19f828f06da 0x3c0bd851f0a3a 0xe2407f82630cf2) (w 0xcc1a9850308ce 0x150442c4033859a 0x123c4f540ff8066 0xfcc4f742cd8ab6)) (q (w 0x203468f883c8713 0x15142a182a710b6 0x2142019c0ff0066 0xc0c14740ff808a) (w 0xdac2d2444b82f2 0x1442844738c36 0x1eec35688da8a6b 0x203c08b88108b97)))))) (q (q (q (q (q (w 0x3fe07f884e8c6b 0x146a33cc1791a19 0x45c43a451b9a16 0x74c30d487f90d2) (w 0x8b44f3488194c2 0x21e0ab808693df 0x1ce412a820b195d 0x9562c089968417)) (q (w 0x1606561898713f1 0x15c46a986df0d2d 0x1b7e2ed8c248d2f 0x188c22a837f1359) (w 0x1894228860912f2 0x22c43dd87150c12 0x17dc3d788d70f62 0x11565c38a790746))) (q (q (w 0xbbc18e81dd0c45 0x16b62d684028e73 0x224617888910639 0xf7c07889750531) (w 0x10962a2842492eb 0x26121c0c1e50701 0x9b405949858996 0x20a632988288167)) (q (w 0xf0a28ac6530a29 0xfcc5b643c38a82 0x1e8632987a087e7 0x25224c9c6591325) (w 0xd4c5eb49498932 0x26b62f98dba932f 0x6da3c4c6590f11 0x8b46de41b78a06)))) (q (q (q (w 0x5a6030816894cb 0x1ba63748d350dc9 0x173c29c82091035 0xfee1fd87b08b9f) (w 0x20b4535c0331039 0x2abe2588aae9513 0x212c4a7c94f107d 0x237617b88dc96db)) (q (w 0xf0a161c2c30529 0x140c5d7836d06ae 0x6400a87bc975b 0x32844e281b91566) (w 0x59c27f82590316 0x1ef632b8b80802b 0x173a0a0c1410c91 0x140c0bd81750b0e))) (q (q (w 0x161e2a08d530e7e 0x307a2e7c54d17a1 0x109c24584790316 0x100404a82971716) (w 0x1a8c47f88a7114a 0x96407883df0d4a 0x351c5a640958196 0x1be43928855129a)) (q (w 0x215c51b83511486 0x62c0d88349073e 0xa5c5c584270306 0x9641ef88a7114a) (w 0x25408880611a36 0x32c078811710ba 0x6c46998c469567 0x1d0451b8c791a92))))) (q (q (q (q (w 0x4440308ab30de2 0x96406580951a36 0x45c42e80f107be 0x322c12c8894812b) (w 0x1840648d72912b 0x2ace6498c5f1a12 0x22c468487390d75 0x2e2c3aa874f0e2a)) (q (w 0x6140c581891566 0x337c14c84bd0972 0xc8a3a7c0f107be 0x261c45f8b350d1e) (w 0x442559c6ad0e2a 0x20225d7c0610192 0x98412f85db0e72 0x132c5818a6c9013))) (q (q (w 0x16c664085b094db 0x2c0e08b800510c9 0x179c1b38be117f5 0xa54404829897af) (w 0x2c4e2638b129013 0x13e25fdc2e918cd 0x1e021c2c4f5070a 0x84a27cc18b0b16)) (q (w 0x36c44854c1f86b6 0x17ac2a189049863 0x1ab43b6858c98bf 0x2449c4c678d46) (w 0x140c109890506ce 0x271405e892e9903 0x27166438d14817b 0x19cc58780e30365)))) (q (q (q (w 0x1ab456187151692 0x31d25a4c5fd0f76 0x307402f823705f6 0x19c43398b0f0dd6) (w 0xc8c4ab88210ea6 0x1c5451988d71206 0xb7417680ed01c6 0x33443dd87af0f72)) (q (w 0x3b45a485fd0f5a 0xe8408a482199a2 0x2adc5c643a1821e 0x11d425784ab06ca) (w 0x15a4664898c88eb 0x1832255c8b11136 0x14aa2b4c2df0ece 0x12ca2c7c58f030e))) (q (q (w 0x11d2306c2df04be 0x1c4c0c789030b42 0x3c41108323085a 0x229c4528cbc8b43) (w 0x16446c48b308ecf 0x192444982df0aae 0x1f4c681831d1a6a 0x155e304870f0f8e)) (q (w 0x2242125c24b0899 0x26ac592444d891e 0x240c2c647c787da 0x1a62448c70b0e26) (w 0x2cc63048b0f8962 0x1e3c1b2856b0c15 0x7ee67381fa8ad7 0x15aa305c6591911))))))) (q (q (q (q (q (q (w 0x7e41c9456b8dce 0x122c23c89ae83f3 0x2a5a1c9c1cb0c56 0x18ae2d985b903ba) (w 0x31ac27081db1a25 0x2c2452b89570f2e 0x1c5446b8903063e 0x247c3dd87af0f72)) (q (w 0x6160c28bda8f1f 0x15524d7cb8f177d 0x24642e983ab0a7e 0x182c1b682150796) (w 0x15dc30a8241143e 0x24cc6e28bc1083a 0xbfc24e8b8117d2 0xe7c29442158566))) (q (q (w 0xace1bc89a28483 0xbfe0c586df0f01 0xdb20c9c0e30325 0x1c621d5c3f30efe) (w 0x2caa20ec5030a82 0x114431453f8882 0x195c4ae4541800a 0x12c446884b28c17)) (q (w 0x34d404846df973e 0x224c32483a30d76 0x3c4306811e8123 0x12441b288f10d66) (w 0x2ba4449845b0f9a 0xc7c38588a711ae 0x2b41b646b385e2 0x9861308ca6815b)))) (q (q (q (w 0x2cb238cc0751019 0x30c63c477f80c6 0x376c4a8877e91a3 0x27c00a81b903ba) (w 0x59c6d48ca51942 0x217200ac18b04b2 0x25dc416409f93fe 0x1a120dccdaf055e)) (q (w 0x17323bfc8dd0f3e 0x2e442b884990942 0x213c041854d0f12 0x256406865f012a) (w 0xb644518c5b0df1 0x14143c4871f08e2 0x197c501884f101a 0x12b22e6c09510a2))) (q (q (w 0x193c14a8789956a 0x101c20083330bb2 0x167c4c9847116be 0x12d426d479f8b12) (w 0x174c1dc84830c7a 0x1aac4a689030f3e 0x1bc437c88a711ae 0x215400a8c7910ae)) (q (w 0x280c42780cb0b9a 0x203412c865f0632 0x217415c809510a2 0x2164157882d0372) (w 0x5442a479f9b5e 0x562a3854d10ae 0x31e43f18de50df1 0x213c42a824f0196))))) (q (q (q (q (w 0x5450185cd0f3e 0xae4406809510a2 0x20b412c81b910ba 0x197c6d78319055e) (w 0x20cc42e41b990b2 0x213c428811707be 0x173612c8447088a 0x1bfc3cfc94311b9)) (q (w 0x215c42e818b052e 0x96407889e1012a 0x214c2e682b9101a 0x2566d788590372) (w 0x5404a8bd110a1 0x216418c82b9101a 0x30d40dc88531b5e 0x2564ff884e802b))) (q (q (w 0x36da0dcc8fd177d 0x297406188dd01d2 0x9640aa81570fee 0x9640dc88dc8b9b) (w 0x23f62f089988373 0x1a9248cc08310a1 0x2ca437c479f8f3e 0x254612c80c311ba)) (q (w 0x12c453f85d913a5 0x264e0c58c3e92bb 0x165c0c88ac7040d 0x1d3455a49998406) (w 0x1d34676810e9347 0x1ab4519825905c2 0x9d40ef85f90f76 0x81e569820684eb)))) (q (q (q (w 0x107a215cd250855 0x187e238861f13e6 0x2bd20c7c18f139d 0x12c450b49d39466) (w 0x27ce2fc87b91206 0x641b880ed196d 0x138c08a83e307c2 0x1c1c33e8435021e)) (q (w 0x1eec3568483018a 0x1ee448187b111fe 0x134420d44358bf2 0x199c1bf8b6a8e0f) (w 0x26246a7898d02ce 0x30c17b8c171a36 0x305c12e8165103a 0x974658437f91ba))) (q (q (w 0x156c17b85f4942f 0x26e127809a8beb 0x22c4156837f1019 0x1eec3d886ad0df6) (w 0x214401b885d0bf2 0x3a127c2a7103a 0xdb42628c771732 0xfb422083ab16ce)) (q (w 0x86c05b83da86ff 0x174408682270cfe 0x156c35686dd1162 0x17dc2d787bb0f62) (w 0x215c3f1880d14ba 0x17d440e42278c12 0x89c12682a90ba2 0x3c1d684710022)))))) (q (q (q (q (q (w 0x31dc07984f301be 0xf2c2648bb9149a 0xdc42e83ab06fe 0x2d8c0ab83ed0882) (w 0x12a453c40f38cc6 0x3cc1e8849b09e6 0x2164331824f0882 0x27a079c03710ba)) (q (w 0x3cc3f7884f006e 0xc4459387f6813f 0xc04187864481e7 0x3cc42e86590af2) (w 0x350c18887f7096e 0x1de46e68a9481e7 0x16415688c102a2 0x207432c80c3022a))) (q (q (w 0x138c3fb83b9054e 0x1ee435689031636 0x214c07985f90f76 0x21542ad8c5481e7) (w 0x18c440689330c8a 0xec1568659101a 0x1ab437d810f022a 0x207406185f90f76)) (q (w 0x3ce0798471054e 0xbd44c681e104fd 0x3cc4c1885c83c3 0x1fbc04f885310b2) (w 0x89e581887081e7 0x442126c9a510d9 0x1504437424f81f2 0x9c46948d76854f)))) (q (q (q (w 0x147419e858485eb 0xc062a1850312ce 0xe22187cc5b0e25 0x1a5c06e431184de) (w 0xf6e50385d286ff 0xf6a2a0c0351b15 0x5ec607457989e2 0x26f42c283430a3a)) (q (w 0x73c0d2835b06ce 0x140c40d85390a6e 0x17d645e83248b5f 0xc7a318c41106fd) (w 0x301a3bccbef1ab6 0x2dd42c486090432 0xcc40e85430a06 0xe3c5bc421990ba))) (q (q (w 0x140c6eb89c30682 0x1f0c007838f8a86 0x1614607481b8a06 0x140c6168b7490e3) (w 0xea41ec48bd8a86 0x230445e80969183 0x13542a1850316ea 0xb6468c8640917b)) (q (w 0x16dc3d189030bea 0x16de45e87dd14a6 0x156c0168027151e 0x2dd42c48b7912ce) (w 0xac40198c3d0632 0x17d628185430432 0x19bc2ad82530b6d 0x1d0c014802f0a3a))))) (q (q (q (q (w 0x18042f383f50bea 0x2f7c1d8843f187a 0x84c0d182a306ce 0xc645ba85890a76) (w 0x119c01982b10432 0x19a2017c5430a06 0x1fda232c14f08ca 0x11942dbc80d0bd2)) (q (w 0x10be18c8601085e 0xa7c2178bb50b6d 0x303c2be836d0712 0x298467281cf042e) (w 0x1624017835316e2 0x8642a1850316ea 0x3ac42880330562 0x2f7a017c0330432))) (q (q (w 0xbc42c42178546 0x375c007402f905a 0x303c31686370f86 0xfb44cb85a5039e) (w 0xac42218a0308ce 0x10be28185430066 0x864232c0eb10a1 0x2dd4017842f0066)) (q (w 0x20b410c85430a06 0x19441588630805f 0xbe4168219005e 0xcc1588c110e3d) (w 0x9ac1fa8b928433 0x150c28184670e86 0x10be151843a84d7 0xbe61a802f1079)))) (q (q (q (w 0x5f41b38009183d 0x2de44b389bd03e6 0x218221dc5430a06 0x111442945b793fe) (w 0x9fc4b986228bd3 0x17d617580cb0c12 0x207442e883d109e 0x57c0f9817d0062)) (q (w 0xcc5bc855b12ce 0x11140914631855e 0xdb442986698ca6 0x18c41a98b790afa) (w 0x1f9c0658a648c63 0x1114409884310c2 0x2b6c1da8097042e 0x14dc0d18a8f0426))) (q (q (w 0xc401386310a76 0x57c01681f302fa 0x20742818b7912ce 0x9e2a182af0066) (w 0xe2453081cf10e1 0xa8c521835306da 0xcc2a18503053e 0x140c3ce833f123a)) (q (w 0x1992016c0270a86 0xdb2018c3891876 0x357c30d417d867e 0xe2c2f88c0f03a2) (w 0x5f4007834307ea 0x2f1414e80311a16 0x9c01982af08ce 0x14dc1a98539005a)))))))) (q (q (q (q (q (q (q (w 0xc62f485030a86 0x9ac0e78a61157d 0x150c281851d181e 0x12a44a541f38066) (w 0x8bc1b68bfd042f 0x9ae409887d1086 0x21c410981cf14c1 0x7cc1c5826b0ca6)) (q (w 0x16242f48bc517be 0x140c013802d0062 0xbc15780330a86 0x176c5f54027905a) (w 0x8bc5688a0d0e1a 0x2094407402d85d6 0x7ce41288668063 0x7cc0168825107d))) (q (q (w 0xf7440e8d290062 0x2dec14e881b0be2 0x74453081b708e6 0x194c42e8871039e) (w 0x2f1401985430a06 0x3ac332402d8ab6 0xe2c016403190da 0xd9c40d8938805b)) (q (w 0x29842d2847316f6 0x303c01a81cf03a2 0xc4329802d0a3a 0xabc2a18bc50a06) (w 0x176c5b0402d8066 0x147413d855b0063 0x25340af86fb0f92 0xf7c20185ad0e96)))) (q (q (q (w 0x10ea01ac2eb0196 0x194c43641f38066 0x2c49c426b81d6 0x186c2f8881b07ee) (w 0xd9c1b5887103a2 0x14dc0d3829d06b6 0x9ac0f9802d0a72 0xcc2a18503178a)) (q (w 0x20742238094805b 0x1fc45c941f38066 0xdac2058871053f 0x140c1a3843b06ce) (w 0x199414e85b70a86 0x2074157802d03e6 0x14e40d385370066 0x20720d3c5030a86))) (q (q (w 0x156c5064095812a 0x140c53081cf181e 0x204c117881d0a86 0x2174304884310fa) (w 0x218420585f0867f 0xcc40e8803508e6 0xa741b389bd10e2 0xcfc29d82130346)) (q (w 0x140c0d381f31086 0xabc42e802d0a86 0xbc0138033103a 0xb60138851105a) (w 0xb201ac11710d9 0x20b4019802708ca 0x3746df8218804f 0x140c32885711b4a))))) (q (q (q (q (w 0x111c429402d8a86 0x1bec411827e81bb 0xbac3048b610f96 0x68e40e884310c2) (w 0x207441f8d8f1081 0x74630c89d8834f 0x69c42785f51039 0x156c0af81a3088a)) (q (w 0xabc0198b7912ce 0x68e06e802d10ba 0x52628e85410291 0x13b427885bf199d) (w 0x7420d3c65d088a 0xec429d836d0542 0x13dc6678b2f060e 0x2401985430a06))) (q (q (w 0x1fd4463884083a3 0x86c0a78a0d107e 0xebc29c85d30546 0xb440be83c30b3a) (w 0x20742a186070c32 0x5f628180b10066 0xa841b58cc11485 0x5f45c982d707ee)) (q (w 0xb40e884e9060e 0x2400582690ab6 0x2c40d385730686 0x19740a4857503aa) (w 0x11142a186950066 0x11845c940b18a06 0x2c4253817d8c32 0x15d42b981d504d2)))) (q (q (q (w 0x1a54019865d0292 0x16dc01685030a86 0xcc40e80dd0346 0xb6016885d055e) (w 0xb4019c9e110a5 0xac4017882d004e 0x2b044f14027905a 0x314c05a861e805b)) (q (w 0xbe0b3889b14b2 0x1b9a058c8350b01 0xc413d414985de 0x21544bf883c8063) (w 0x59c4a1875c8347 0x69c2388768834f 0x203417481a283a3 0x368c0138dd31a52))) (q (q (w 0xaac40e82af10b2 0x1d440e41a3905a 0x8663cc87f683e7 0xbe2134c4b117f1) (w 0x215441e855d0912 0xba4061897e853b 0x119404a885c8543 0x151c32e8c0d0556)) (q (w 0x214c5e888530346 0x25641681a30a8e 0x20b404a817f085d 0x1a744a680a28547) (w 0xbd401d80610df2 0x175424187991a76 0x59c42780cb05d2 0x110c41e880d10aa)))))) (q (q (q (q (q (w 0x207404a80270842 0xabc5e18da30556 0x2172168c82d0346 0xb4415582d788ca) (w 0x240c23442d1905a 0x213a17ac6ab129a 0x2144221883d199a 0xb441578bc3012a)) (q (w 0x68c41682ab103a 0xaac40e82d10e2e 0x22bc168c095105a 0x33340f942f98346) (w 0x2540138da3101a 0x2d40eb402785f2 0x2ed45dd89630952 0x10417587f7020a))) (q (q (w 0xaac151881d0dc2 0x214442783ed0886 0x20b404a81a30a8e 0x2172013c02705f2) (w 0x1060d182d10ca2 0x182404a8b0f004e 0xc42013c2f90082 0xd9c62040418016)) (q (w 0x140c53085a5120a 0x68e3298604812b 0x75e13380d3051d 0x105a151c65f1785) (w 0x1b9a168c3ed0886 0x2e4a17cc4750b42 0xd0a136c61704da 0x13b466743078016)))) (q (q (q (w 0x140c013829107b6 0x2182188cbc50a86 0x37ec15d4035806a 0x194c24e87a1178a) (w 0x111c4f080270522 0x1cc2c985b0867f 0x98414c4347845e 0x2ef42794261852a)) (q (w 0xd4c2f3836d093e 0x13ea1c4c43d0872 0x11321d7c49d0efa 0x134422f43b1845e) (w 0x168c04a43b586a6 0xf0e2a180270522 0x259a1edc5bd0cc9 0xa14321440b934e))) (q (q (w 0x185424c83ef1726 0x10be58e82ce850b 0x10ee25881e71431 0x98217cc76d05f1) (w 0x1592230ca3319fe 0x235c45882951a6a 0xc74385870d114e 0x2ebc404431d8c12)) (q (w 0x1c2c3e086a31466 0x3c45c587670eaa 0x3c455c446787be 0x11d63f4842c88e7) (w 0x210430482f10281 0x21743e688428283 0x13a61788816894f 0x26ca0cec1e70339))))) (q (q (q (q (w 0x107c1a0885301ee 0x3c58680d507da 0x316415b80270692 0x12c45cf842681ef) (w 0x79e406807501e2 0x21e443e89e910b9 0x25840f388431026 0xb6415a85470bfe)) (q (w 0x17ac62f828f120a 0x3545d485ef07ba 0xadc0138291161a 0x3de62c800f01ee) (w 0x2174406829d10b1 0x26ca14ec85303cf 0xb420f3c1e70106 0xfb422f82491392))) (q (q (w 0x79a29dc00909e3 0x150c2a382b7056a 0x150c07b853b10a6 0x14ee65a885c83cf) (w 0xadc01389b30106 0x24278854190a6 0x18b41ed44f181ee 0xa0c1458b930a3a)) (q (w 0x140c15a86050832 0x16746858bac87b7 0x17bc20785828acb 0x107c14589668ae7) (w 0xbf42b986428aeb 0x103c0fb81d50cca 0x17bc1f785650aea 0x290c0d283db0bce)))) (q (q (q (w 0xad427885030e6e 0x69607b81e70c0a 0xfbc2a08d0b0ae9 0x3dc0d2835906ae) (w 0x6941ac854083cf 0xf6c29c435981ee 0x79c1ac85030a86 0x3de07b81a500ae)) (q (w 0x73c20c828b0601 0x15c68581b707de 0x316428181c106ae 0x150c0d1857513c2) (w 0xa0c14f830080af 0x19b20d2c4190516 0x21243f08a5d0462 0x50407884751016))) (q (q (w 0x94c180815f00f6 0x6942f7840f03ee 0x37dc1d485890306 0x84c39b8a4306d6) (w 0x68c15a885d00ae 0x15d419e80530096 0x9c28185430382 0x3dc4f082b718b2)) (q (w 0x21545168ce280a7 0x15e178831f0e1a 0x217402989e1107a 0x3dc15b82b5067e) (w 0x8bc4f3407b903a 0x6de4f08056834b 0x162427985ff191d 0x289c44986490952))))))) (q (q (q (w 0xcc420b85eb107a 0xcfc42e860900f6 0x207407b82b7056a 0x11f400d89ba80f7) (w 0x1adc5748139026a 0xc7c385870d114e 0x56409f82f10d66 0x4d626a836f07a6)) (q (w 0x60c23a80f110a1 0xdb46fb830b079a 0x323c2ff84f5026a 0x377420f85eb016a) (w 0x162401c8331082e 0x1f1c30486490746 0x217451388930952 0x27840048027067e))) (q (q (w 0xcfc02b885c826b 0x1ec41e813513c2 0x3dc15b82b500a6 0x6dc42e4057903a) (w 0x35420f8331107a 0x14c62c8057001e 0x3dc15b82b5067e 0x8bc18e4053903a)) (q (w 0x1ee178883c80af 0x217207bc4e91015 0x20f203dc49d00f6 0x127442e8471121e) (w 0x21b203dc2b500f6 0x1359366 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139102516093015),(3,220453289377796),(10,16711688304),(15,841829453254155232924540739662),(17,62871669684270893737582734),(19,16711999542),(21,66800826099900788803485832),(22,96718234970232388093222965),(23,8458299659199629918006480336232489),(24,940927521757171778295085572116),(25,1121528813870317664),(26,1139533865390080096),(27,139103321989303),(30,1261029337617039367),(31,13209129821303330324487),(32,626465972267852926118792691845),(34,8120885333),(37,1044962122310688903),(40,71939609662750368669941926),(41,9187519001182055604276),(43,2535581002109046225107153553006614),(52,1261100264304328724),(53,8301904120267162984468),(56,119860794851527),(57,563012083211083824),(58,1026920227353051177),(59,62870046294216368882516103),(61,1121520017106182325),(62,123709622493304),(65,1139536064345866327),(67,77379554463065167384551569),(71,8892371093253319286929),(72,7748189990481018785880279144153132),(73,53199193144132843315757192),(74,344405637011933641776015511097486546944168),(76,495449840583925815),(77,72846082603469412171366536),(79,1013416031312355440),(81,1531274456545288211),(84,571997517233665424539738333316),(85,12953510008),(86,8892371100950639321294),(87,9445872502353862172860),(88,14648255179535881527337),(89,968376734893375635),(94,11363442076524734611462),(95,1531274456545533971),(96,66526963490847),(102,270246217768943636),(107,98966181159044),(109,1026939476591943827),(110,136903762026592),(117,139103724535895),(121,106115153993840),(122,5838921759),(123,1135012670488420392),(125,292767513970909190),(127,14363033721),(128,972895731307823254),(139,16979255381),(144,72846082639509208333557920),(145,9445872500154771898583),(146,1720571877619720230),(147,77380144848943670346965168),(150,382841706481360946),(151,25636487227),(152,633901773380059439514267467926),(153,77379554490089513994674321),(154,8412724221587978780758),(160,963875881763061846),(161,810742502202318983),(162,9445872500154973249752),(163,67405289081771194986889352),(164,15089999637986056552494),(177,13909308957866978517030),(180,454910294830161925),(181,13134568224772871004165),(187,70126147164344535259332741),(190,8523427207879213932722),(191,1121523314164293729),(192,1441255792191217705),(194,1950088878577016873),(198,139101174472756),(199,1396146124611772423),(201,6287802010311564371225781291114500),(202,17531416839961858464342022),(204,6004321182253595113821105285267465),(206,8560329635047643209783),(209,1139547610493493464),(210,1441220607819128873),(211,1032508491654038715962998825001),(217,8120352788),(218,51177001973772329043757186844962398214),(220,68723168157727),(225,100062471135319),(230,216057927548972),(232,1032507282617142320124358205481),(235,959370086870974611),(236,13578406981846893895725),(240,14020912673427523215380),(244,77380587593335930254500013),(245,25637412974),(246,1387141674538803220),(247,819742003734659205),(248,7261375016049396473581712483434500),(249,1026874047126208553),(250,103916332499085),(251,70126147164347284642439316),(252,15905955972),(253,71334445664062866655125668),(255,6004321182253595136336352428212229),(257,1396146124410445839),(259,1052364497245823182649096978446),(261,39881343108278774493727936438816989328),(263,68725315903543),(265,8855482117502896029894),(266,5192923331156999191127159221952672),(267,122602929004592),(268,86867928686645),(275,1139537163924217958),(284,21476384833),(285,106115355779241),(287,633901772789642017670159401105),(288,13208364209366475989071),(290,1837528577726980174),(291,106115355779217),(292,8523368657784919023751),(293,132503634845841),(294,1139533865389334624),(295,5679763009678207895331547306328070),(298,9445872497405053116589),(304,11437229047871434833924),(308,8389402711),(309,77682819084264536679022688),(310,9335092958719131476115),(314,4464562459339244609573),(315,27807507699143586621849612),(322,626468995025186888999564124325),(326,1441211808504741933),(333,100066162040855),(334,9298240002419542458536),(336,508962287592579113),(337,1121528813870317761),(339,1139536064412590180),(345,1711436586065436741),(352,4501501001627026997318),(353,1396149423549374486),(354,63145469517485875874379903688447328334),(355,1270082716897075218),(356,9445872513898734149806),(357,267425577478387965482737369108),(358,208923115102293),(359,12987016795678822875185),(360,1121517267924459716),(362,124258908332187),(363,127007955779708),(370,68727597834341),(378,1932099771989401620),(380,8762310467943076432526416776978476),(381,210014305001551),(383,544996034964021289),(386,423374103127711782),(387,116561924366483),(388,3579091739246523285552),(390,106115691282591),(391,11843260105867508809769),(392,5192913425520954070325312720912544),(393,13208377720165559361615),(394,105015642783903),(397,2398346974700163596308),(400,4612194981814492168240),(403,194069977014277),(410,12544168821175965876229),(419,114852565058370487919845417),(434,224306412503116),(441,13909408048608216727629),(447,633901773859769369270167437480),(448,1207024624592855044),(450,9445746397715736666272),(452,348491185430757986642600681128766515896470),(455,623997044287580282018370068613),(456,9335178533710866424028),(457,7707625168251474691976557152968763),(464,1842126185061228564),(469,8302007728900404772999),(471,633901773527669425848832401568),(472,563012081533067305),(474,9187518998433075159199),(481,42041886280972734444650170122310680744),(484,33854018585804027250196524),(498,188022595969046),(500,11363649242107861958661),(501,14351972260597132320786),(505,1013430327178879111),(509,13909408032113662918716),(510,544971292731080726),(511,108207052182773762571952211),(514,27808430166961558508437516),(516,136903762026582),(517,75264192600718290529656996),(520,76473745654668521815842913),(525,8191322758108935544991),(526,1085494519158710445),(530,1040457422299537541),(533,115465033909145139824680982),(534,292764215570382870),(535,34156250018198482298740758),(536,169333179736117),(537,170427993604127),(538,66526963736631),(541,8560329650441141542967),(549,9335083925129450070164),(550,68725181521968),(554,4612231015561796526140),(558,14094969865704030462000),(559,1121518367436087494),(560,1072090230270981854718257864708),(561,227056735281222),(562,139103724814516),(563,37782141979270442767540265),(564,106398017173120917380440084),(565,3468280652822080782356),(566,3481969),(569,117658347823127),(593,210014103593039),(594,138553499295951),(595,1135030264285364316),(597,1878069770869030957),(598,217709812637772),(601,292766964819312662),(607,4464621029224144510998),(619,1333127614860394513),(620,1585320401255948368),(623,136903760986196),(627,68727597809758),(629,9445872513900143747292),(636,549501283858833449),(640,213861857525859),(645,4612235513113841639501),(648,84627943580750642961260575),(650,9335174023513430991036),(651,3689691126247949647876),(653,71335183677961896652873934),(663,13208765033581937877033),(664,1711436585126035516),(665,1711498158918041660),(666,139102583955577),(669,138544975372343),(671,9445746396066402181280),(683,126941823254509083085512752),(692,563009331411771440),(693,63140865378312755503447191163391819820),(694,8781695141208057848015),(695,37480722248663321169739820),(700,42540184515161372906286355839867863201),(704,1788082989532782610),(707,596759038729724023150413791413),(710,1860180166660776015),(711,13208377720165357707305),(725,1017933926738911410),(727,41875550234859311318177533113709019304),(738,66524144721940),(741,207263646269448),(742,68009198521683606138953769),(743,1121528813736173783),(753,139104865656919),(756,136903762042976),(773,76473450434700799750308045),(774,562985691509088278),(777,1153060606586691772),(787,33249260523574189116170278),(788,4612235516961259692082),(789,7464206541841105018671076584259600),(794,1139528367697362984),(798,102769025298838902803120148),(803,13909353997715435724841),(819,213856219611140),(820,1139547610023682263),(821,216055242866692),(824,213858904293420),(825,222652312633348),(826,3318039),(827,224851335888900),(828,9335083949869669720237),(829,15385147558008749203476),(830,186923486978116),(831,208915598639163),(832,1265562078530912276),(833,1265541735216627734),(834,18790916104),(835,66526292402184),(836,3252489),(837,3350793),(839,1819489987478298665),(841,3318029),(843,9335137995816192155860),(844,563017030140936257),(845,3252503),(846,25993897505195122300600324),(847,3514653),(848,3350807),(851,3449113),(852,1265537886321950728),(853,3514649),(854,3547417),(859,3416349),(861,3320765255823988736044),(862,3547421),(863,102770058275970783923052564),(865,3219749),(866,3252517),(868,3350821),(870,3252519),(871,3285287),(873,8707894651364685815941),(876,222122824572993),(877,8120606742),(878,3547433),(879,3579060199205389131798),(881,217707194990636),(882,222105241501740),(883,224854020571180),(884,945823066420898303723635687468),(887,167681563672652),(889,153937332576278),(890,4612100396326377136148),(893,3547445),(894,972895731106103391),(896,16711491636),(899,7933045821429597528223),(900,9445872508950864920789),(906,3547457),(908,1026920232117870678),(909,990910129817288852),(910,3252549),(911,9335174030110769184956),(914,3252551),(915,3318087),(917,14757823148216879308818),(918,224307217989731),(919,1396146124611698710),(920,216060880781411),(921,1878068121400131634),(924,14020966716627682336813),(926,3318111),(927,1085497268072390820),(930,4169459609949858037808),(931,12581165902558564524052),(932,7261795915662864183342369423376388),(934,1261074419808641029),(935,51510120439949613392274180648141660178),(936,3449175),(937,222105711386670),(941,66524816048176),(946,544992185599582249),(949,3800484189479467655209),(951,762589200042650530363560067078),(952,11843372695856515293204),(953,238050911641622),(954,77380144848956864553672879),(955,972895727079120967),(956,1819630175680634921),(957,3481957),(959,68723033915400),(960,549499634591391782),(961,3481959),(963,188022327394323),(964,3579096234049386242052),(965,33853944789819433645621292),(966,30224768984008543076163590),(967,13909390020464536461343),(968,37480832969660160073408558),(970,77380587633869427754893516),(971,25636356155),(972,53330676457503),(973,1724940787072729168),(974,118209782145156),(975,154489772744754),(976,9335174029560744943764),(979,68725986828348),(980,544968543817842708),(981,544968543952085012),(982,8120705084),(985,563017031751532604),(986,9335065929974743187604),(990,9335137998564702724284),(991,77380144799411771899838671),(993,1126024165952250003),(994,69219305189674169868632270),(999,12214525975),(1002,197370726719591),(1005,1720513060862091414),(1006,756683909819277361),(1014,1134986277444886544),(1015,12953509940),(1027,125358352932996),(1036,563000536660975669),(1039,102769025258302657396310036),(1040,66526963572791),(1043,999917878962077875),(1044,9335174023513430990996),(1049,562996688168853554),(1051,67076518060092),(1087,1139547059529613432),(1088,9298289548613520146631),(1096,176478126530639),(1097,25636610142),(1098,1396208799056568375),(1099,114860497212369227316109380),(1100,25636356179),(1101,3416421),(1102,12953395252),(1103,77380587521267887567216724),(1104,1387155418836803634),(1105,1387155418501275701),(1106,3383639),(1107,3383607),(1108,216195324652470280),(1109,30240126713876),(1110,46732935602198),(1112,3416445),(1113,6308765755),(1114,563017030879158366),(1115,2433305),(1116,51509613221243524374061317447175159812),(1117,4612194980714980540464),(1119,153937466810388),(1121,1153060607593504956),(1122,7342659925882862485639),(1124,51682885140499),(1125,1720545489340260374),(1126,227055459819542),(1127,188572552847382),(1128,1387164214124494889),(1129,77380587570808037050065044),(1130,170427993726998),(1131,3383679),(1132,3137917),(1133,153937332322312),(1134,169333179719730),(1135,169330361245749),(1136,27918188638),(1137,1157562001754161216),(1138,1139528367697477686),(1139,2629753),(1140,15238055566999353483319),(1141,9150310206077084893214),(1142,2531613),(1143,8389402689),(1144,29017724957496355706208286),(1145,549499634189058140),(1146,60479649857616),(1147,27716960350),(1148,115455884166449796097622060),(1149,3449141),(1150,414377898384998420),(1151,3416405),(1152,500916249433740749382317311395753055584297),(1153,3514721),(1155,4169256924874264649748),(1156,3449173),(1157,25692699239112873404039188),(1158,14094852763866106617878),(1159,68725651284028),(1160,3579082728199984545812),(1161,3407993),(1162,544965795038658580),(1163,2793593),(1164,1139536064413343912),(1165,25636610158),(1167,8120705072),(1168,139103053717710),(1169,563012082741026864),(1170,2629943),(1171,46732935602207),(1172,292764215704682534),(1173,218255138676740),(1174,1121517267924459668),(1175,1387138925356941332),(1176,25636487219),(1177,9445872508951536042172),(1178,16980295765),(1179,9445872513898734166197),(1180,623994323909329235074583462020),(1181,14020088513050473570349),(1182,9335016377178527531072),(1183,139105066664108),(1184,210014305050718),(1185,3416373),(1186,9445872508950931939516),(1187,2793781),(1188,77380587557302186171629781),(1189,60479448293424),(1190,3514709),(1191,963886881375723584),(1192,68725315657781),(1193,14094753691269427855407),(1194,3383655),(1195,25636380763),(1196,25636356147),(1197,13577312605488041173069),(1198,53332488675350),(1199,1531270607113969684),(1201,8043753310768959438996),(1202,871606505891877945367455080489),(1203,1121523316177797284),(1204,77380587498748243787415740),(1205,92368641400917),(1206,102770058244436240212721684),(1207,27917819964),(1208,20871389244),(1210,391859901523484710),(1211,68725986746421),(1212,68727597662268),(1213,20737171516),(1214,292766964685094932),(1216,292766964819337236),(1217,68727597703221),(1218,1013428127954034847),(1219,153937466695687),(1220,208915598639164),(1221,11806479219254303825961),(1223,35737349308436),(1224,25637412986),(1225,544992183452082217),(1226,27649384508),(1227,70126220951342823417462991),(1228,128461577598983638876569647),(1229,3121473),(1230,18135842865286575351300104),(1231,9445872508950931841197),(1232,20871036948),(1233,14647975868945192624151),(1236,102770058298488782059905044),(1237,9187478466036428349572),(1238,1139547610492436564),(1239,66524144902175),(1240,563017030140616757),(1242,3449143),(1243,170982447652967),(1244,549490835277103142),(1245,3320765255821304053764),(1247,139100905971886),(1248,3449129),(1250,123325045007327751536566348),(1251,1878069772278399036),(1253,9335097462319832735908),(1254,4612194984564613455913),(1255,170427993727014),(1256,13134545706772720951337),(1257,238049837899798),(1258,170429872791590),(1259,153935319212039),(1261,1720568579890094159),(1262,188573828309086),(1263,972895731307806868),(1264,1121528813870391512),(1265,1819630178901958709),(1266,391848905736118325),(1267,175930249584688),(1269,208915598770268),(1270,1531278304836354068),(1271,1441220604597706769),(1272,1531277205324841013),(1273,68727597703255),(1274,436900847075991612),(1275,1711436585461653564),(1276,218254266122244),(1277,227052842557478),(1278,1531274456545517588),(1280,851279296895164548),(1282,175929444278313),(1284,563017030878896188),(1285,1603340847750209572),(1287,210014908588079),(1288,1585329197751713809),(1289,562997787881906229),(1290,68725315903553),(1291,15385134050510213914643),(1292,226507784724574),(1293,13909259409475521249300),(1294,15237519568273140015145),(1296,100067639189659),(1297,193521630584909),(1298,127005875298344),(1300,274853822103412251329483603998),(1301,1531305793096949828),(1302,131956697178221),(1303,153934379532305),(1304,4169428084750654242847),(1305,3547447),(1306,1531274456545263635),(1307,1387155418165714980),(1308,125350030385157),(1309,114861087508179586625601596),(1310,1711498158918287452),(1311,8560320698774942154901),(1312,1616859344019447902),(1313,1121523316177813670),(1314,14094915813161847996484),(1315,1475820599486753849348),(1316,3800322043399738040342),(1317,217709342736460),(1318,8523409190731657134287),(1319,3579091739247865643028),(1320,67103352950441142543171730),(1321,79172421296209),(1322,1013430327178879174),(1325,1788082989398564895),(1326,9664012297),(1327,544997681681367081),(1329,4095641104608263618604),(1331,1612350795918647366),(1332,1657386792527913008),(1333,127008962437172),(1334,77379554463065167250063519),(1335,77380144799408473029337248),(1336,126457864577158),(1337,68727597604924),(1338,8523395679932774531204),(1339,1657386792527462447),(1340,8389599326),(1341,9445872513900143747260),(1342,1080990368634101844),(1344,77380587521266241387331744),(1345,1711436586065502273),(1346,60479649800247),(1347,66528037625950),(1348,127008961380404),(1349,1612345298226036774),(1350,1139540462862303355),(1352,131951059410985),(1353,197366028582950),(1356,108210888628097960200814670),(1357,633901773121827541580049457358),(1358,1135007166018068534),(1359,1135033556780195901),(1360,16911966269),(1361,1130533264211607716),(1362,77380587570812985120686244),(1363,9445872497403442348204),(1364,37783101282034713109168169),(1365,3136320334185749331972),(1366,15385071001762416197637),(1367,4501514517374382604375),(1368,193520556793943),(1369,130869430089594139971084329),(1370,218256749289476),(1371,1837530776884428881),(1373,8120705077),(1374,76171514195261814315090112),(1376,222657614962764),(1377,18790817797),(1378,77379554463065167451660447),(1380,175930249584699),(1381,1720545488266518559),(1382,436896996973273136),(1383,76473450488747290592059524),(1384,1441214007528095785),(1385,1720545485649223727),(1386,37480722248671019093557292),(1387,1531274456948449300),(1388,139105066926284),(1390,1333088032240345093),(1391,170427993702431),(1392,77378373745322217581052063),(1393,6510305365),(1394,544961945942654984),(1395,170430141227027),(1396,20804198419),(1397,23623114843),(1398,193520556793941),(1399,8855482117502895767718),(1400,153937332396051),(1401,436900847076155412),(1403,1837662169597747281),(1404,13221855373),(1405,544988887064780841),(1406,186925366026322),(1407,1261055728110698504),(1408,9445872508950931742893),(1410,7932955736241568268447),(1411,13209309965288424874031),(1412,210014103674911),(1413,130307430326404),(1416,76472970819351584565772492),(1417,77379554476576516424859807),(1418,1585329197751697485),(1419,1585329197751640141),(1420,13209454080476299665487),(1422,194070110986262),(1423,11438242363835444174870),(1424,1333121018260430853),(1425,13134644792563942072388),(1426,8412688192243149996164),(1432,68725987008577),(1433,1697913689065578537),(1434,222656809050118),(1435,3099395315889243996164),(1436,216195324518236168),(1437,138546854461505),(1438,1720568578346590287),(1439,1139542110049312935),(1440,77379554490087315307290784),(1441,1139537714687090857),(1442,1878069770868924493),(1443,153937332477957),(1445,175926222889001),(1446,841829755485587614731245502468),(1447,7261375016049396599701194888560684),(1448,1333091880732368901),(1449,762659319474357768217977749508),(1450,8120352776),(1451,14832083009),(1452,9445872508951535780027),(1453,1396172513025081391),(1454,1603340847884836932),(1455,1531279404817883141),(1457,9445818456958974992544),(1458,37783396483985286208233492),(1459,123709890928846),(1460,66526963794000),(1462,1117010369560707136),(1463,68727597703262),(1465,69521204589670402033369222),(1467,8892344074404938391697),(1468,1121526065091354820),(1470,1121527164602982497),(1471,1720437186371412047),(1472,9445872506202488479932),(1473,8523368657785120546951),(1474,1603340847884836900),(1475,8389599342),(1476,1531276106215890964),(1477,1540278906820018231),(1480,1139543212245393585),(1481,1126026915805282482),(1482,1387141674270367764),(1483,1085494519158989007),(1484,990910679573217413),(1485,8389304385),(1486,18790916118),(1488,591805464999363113123472277637),(1489,11437445226701668032534),(1490,169337474687026),(1491,436895897663053884),(1493,76473450434700800018350225),(1495,1261054627659563013),(1496,66524480462901),(1497,8389599297),(1498,986407080079646870),(1499,1607818055877165076),(1500,972895731106570390),(1503,170427993727007),(1505,1153058409979633880),(1506,1153058409308528856),(1507,999917878962176135),(1508,8191327264457945768071),(1509,1013431426824708302),(1510,9335137996365948010660),(1511,8523395679382683246727),(1512,1121528813937500375),(1513,76473819383094722090934476),(1514,12080816263),(1515,9261301474976778084557),(1516,1139543212782297220),(1518,8191322758109539254407),(1519,1076479072627450006),(1520,1130525566757953671),(1521,25301065793),(1522,68727597834343),(1523,31133566403653505653219348),(1526,175929981149229),(1527,175926222905385),(1528,35737685082132),(1529,47832447229974),(1530,1135039063399170237),(1531,13577312605486631624745),(1533,4362526773),(1535,68727597662261),(1536,9335137994716412084412),(1537,1720437186975457367),(1538,1040457422433755271),(1540,6896328780477671077391603794493444),(1541,131957436039345),(1542,1153058409375604949),(1543,71335183677961894102401192),(1545,1950115267191676969),(1546,563010433071169621),(1547,169333179719716),(1548,2793783),(1549,762589200042650530362150666244),(1550,8120336392),(1552,9335079445721628975297),(1553,153934379515921),(1554,66524144877606),(1555,3468379732013882720276),(1556,11807303351597028188180),(1557,9335097462319832539309),(1559,1720497661390233703),(1560,30528513261094473681895444),(1561,954868682508107837),(1562,16711688246),(1563,9445746396616225054880),(1564,11806425163415264264257),(1565,1013430327178879126),(1566,5132024103121443089840328007811204),(1567,66524144902182),(1569,75264524615086170844102863),(1570,1139534415213011092),(1571,1396163716931960851),(1572,15385147574503101579341),(1573,732948758531360015135107252228),(1574,69219231389185426411004063),(1575,1657386790648406055),(1576,1139534415213011140),(1577,15385071001762416369684),(1579,7464233777429770628539699872514124),(1580,990910679572979859),(1582,1720441585491435542),(1584,3505273228957730586668),(1585,1387155418501308469),(1586,123709689569425),(1587,154487893975119),(1588,68723839262773),(1589,193520556818509),(1590,1139547611097530584),(1591,139103322218702),(1592,30829305680793252013326340),(1593,1612349146650796070),(1595,999917878961954963),(1596,11363649242107862130708),(1597,153937466810421),(1598,563012082606809136),(1599,67103352950438941372235908),(1600,5111761501465298894218081038942376),(1601,105565801316527),(1602,1441218405574565910),(1606,309519166071345247860969291820),(1608,968361341193601156),(1609,3763541157889266212870),(1610,1396172513025105961),(1611,77380587552798587014054061),(1612,1396172513025007647),(1613,210015110439015),(1614,563012082741321776),(1617,8523395679932774604932),(1620,250083534935786620391442776072),(1621,15436669071),(1622,66526292402229),(1625,45633423876103),(1626,68725987008567),(1628,217709544120398),(1629,66526762164262),(1631,207263780880439),(1633,1139534415213011077),(1634,224853684822022),(1635,34156250045217882449068076),(1637,31131795439656287464644612),(1638,563003285440045109),(1641,162179173105668),(1642,1121518367771648213),(1643,1589824000480477237),(1644,170436315242534),(1645,34156176249234388490338350),(1646,563001636306739222),(1647,68725785681975),(1648,563012082741321798),(1651,14228693133),(1652,2140070035821533782020),(1653,20737638510),(1655,153935184994309),(1657,13134536697925339521029),(1658,1788082987385126916),(1660,1657386791655301168),(1662,224855966539780),(1667,30829748429675369062522886),(1668,15385147574503235821645),(1669,1031444175731146949),(1671,13577312605486698831920),(1672,1612356293946564646),(1674,1837662169597747294),(1677,1261055727171174407),(1678,169337474703413),(1679,66528037314601),(1680,123625283092460846325055492),(1681,15237452008780970213426),(1682,210015110160455),(1683,14094852772111974023247),(1684,1474581),(1685,14020088513049668362285),(1686,66526292115475),(1688,1261030437128667143),(1689,11474325221644538396692),(1690,210014909112367),(1693,11363649248705133223956),(1694,1711436585125814331),(1698,11363487112520941248532),(1703,1387137825308483604),(1707,98530332310453589293457414),(1712,633901773896662857967342469301),(1713,66528037314607),(1714,224855832305670),(1718,4169464099250867585028),(1719,77379997225459182223335584),(1720,13577312605485356417069),(1722,53332153114679),(1729,13208377720165357772847),(1730,210014908571687),(1731,619039843558363570424115511442),(1732,37782363340203724858834988),(1736,1783455692431409196),(1737,227056735281246),(1738,175929444278289),(1739,46733606690866),(1741,14094924823110485860390),(1743,132506252427473),(1746,1139547611097522392),(1747,1387164214124494853),(1750,591805464999363113123472277638),(1751,16711688244),(1753,3689713644246086500356),(1754,1121523316176773159),(1760,67103020796430335752716433),(1762,1153060608063275196),(1767,170434436194357),(1768,77380587588826833874542796),(1772,9335083949870810767524),(1773,1396146124611772457),(1776,1139541013222342862),(1777,423386197755600918),(1780,454892702778335254),(1781,9445872508951536099516),(1784,77380144848951916751347888)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x202c40a87dd131d 0x43446686a2836f 0xac05a81b714ba 0x4240048049164a) (w 0xe9c1d984d102b6 0x2ee422f80df0952 0x4d41b683ed06a6 0xa7404184990942)) (q (w 0xadc15a807b01b6 0x2e4a084c0270522 0x2de428e840d0502 0x150c281862f0c6e) (w 0x1ec0848bc50cca 0xa040be4109856a 0x16f439f851b03aa 0x107428185470b3e))) (q (q (w 0x4345be84a6821b 0x243a086c4a508e2 0x1d4405881701ee 0x2f0c08684a7033a) (w 0x11c408485471b4a 0xadc02982b500f6 0x2572029c027103a 0x108438c407b81e2)) (q (w 0x203403a885281ef 0xadc2a18421103a 0x2acc17c4109903a 0x2174554860d05de) (w 0x215442c884f022e 0x203442980f1107a 0xadc0138109026a 0x4262a18053103a)))) (q (q (q (w 0x4365d788b71641 0x155c17789b504c1 0x45c42e810d1176 0x215442c884f045e) (w 0x9c02980f1107a 0x11843e5410d8a86 0xd1c2b4807305de 0x2c82039c22f1176)) (q (w 0xd1c03987cb0dba 0x213c42a8027145a 0x1fda039c859045e 0x12a4265895915be) (w 0x6c42b08a0a82b7 0x10b413088db052a 0x2c840ad838901be 0x235c44d89c10d4e))) (q (q (w 0x1c2c386870f114e 0x8bc42a80270646 0x2174334865310b2 0x1ce428884f00e6) (w 0x14c086883d0a86 0x207415b880d0212 0x16bc5d089388213 0x285442e410d8a06)) (q (w 0x18d4407881102b7 0x42455e417d9016 0x21446ba884e833b 0x14c013819d006a) (w 0x2c841778260806b 0x27044da805710aa 0x155c25e84b91902 0x8bc0788cdd0692))))) (q (q (q (q (w 0x2164428884f08ce 0xd40d1885d107a 0xa4415b805302fa 0xd640e8109004e) (w 0x203403a807310a5 0x11344274057856e 0x203442c822f10ba 0x207402982b7107a)) (q (w 0x292c2c888f480e7 0x15c41e4075895a 0x207401a842100a6 0x275c58b89ba806b) (w 0x240c25a8ae9168e 0x1c4c4a588a70d4e 0xc8c2c4870b0e1e 0x214c1178b7d15c6))) (q (q (w 0x20f44068859109e 0x194c01a8057804e 0xadc084860500e6 0x214a01ac053103a) (w 0xad401a407381ee 0x10ec4294035903a 0x1cc40e885d026a 0xadc2a38da513c2)) (q (w 0x1ce013881d006a 0x1cfc0bd8ca30fed 0x2f0c5be84b70b7a 0x3de4f088530952) (w 0x3c3f6804b028d 0x2c7a025c4d30166 0x13740258a7501be 0x8b451986ad1206)))) (q (q (q (w 0x19344a587d90fae 0x205a025cce7107a 0x16ac025880f182a 0x5ec145828103aa) (w 0x17042de8b790e7e 0x2df42c485c30b3e 0x27845cb80f70066 0xadc2a382b51b4a)) (q (w 0x107428180271786 0x2df42c481408067 0x151c01382b50876 0x2074039803310ba) (w 0x12e01a8da500a6 0x12c436820f10c1 0x3694039803310ba 0x9c029803513c2))) (q (q (w 0x36d45c54033903a 0x1f4c51987510532 0x9c07886490fb2 0xd44e987d8806b) (w 0x50401380f10c92 0xc4201ac6090b12 0x140c01382910af2 0x217401a865d0a86)) (q (w 0x207432e82b706fe 0x102a01ac0330892 0x3202025c5430a06 0x12c1408b931102) (w 0x34086836907ee 0x150c28182b71b5a 0x1912029c0270522 0x272c2be849f050e)))))) (q (q (q (q (q (w 0x19042d18ad880e7 0x18cc6c340b3954e 0xa0414380b3092e 0x1cc1a1896716f2) (w 0x3400480531856 0x140c01382911b5a 0x213a029c2b70a86 0x14c2d78073926a)) (q (w 0x9c14882b70c02 0xcc2248543103a 0xd601985e9006a 0x1d3a029c5e90065) (w 0x2643ec8a3315d2 0x26630483df0c92 0x318401c81fd0351 0x1c2c1c987391926))) (q (q (w 0x1bfc45388b11a12 0x162429e81830532 0x12f430482910a4a 0x1f6201cc3490972) (w 0xe432480990ee6 0x34ac35d403988ce 0x12f425c8d3d1a6a 0x22c45a287d90c12)) (q (w 0x203444a86ff1466 0x337c42c8a2d139a 0x182401c4099804e 0x16a42a382b7101a) (w 0x3c440e8cdf0132 0xe6428883d004e 0xe404cc93510b9 0x2ce08b815a8073)))) (q (q (q (w 0xd401c884510de 0xcc06e884f00a6 0x20a01ac81d056a 0x110c428853b0822) (w 0x1c0401a8027109e 0x207201cc03310b2 0x24fa029c0350e32 0x2df420e8d610b3e)) (q (w 0x194415b80530a06 0x207408b88590a8e 0x2cea06ec039006a 0xe406e885d0902) (w 0xe600a883d006a 0x37601a8cb5004d 0x8bc550830f13cd 0x20344278daf107a))) (q (q (w 0x14c28280390c3a 0x37420484890e02 0x33d206ec0350066 0x3de4eb8b471aca) (w 0x2ee05d80c91811 0x13540298daf00ad 0x45c01c85a9006a 0xadc06e83f910ba)) (q (w 0x1ec26f4053903a 0xd4019802700a6 0x2b343b082ce80a7 0x12c4542883d119a) (w 0x120c26f405781e2 0x15c02980350066 0xe401a80271b5e 0xcc13884648067))))) (q (q (q (q (w 0x545f8883c806b 0x137c06582590b52 0x9c019827101d6 0x14e0da81148073) (w 0x137c12c8d971079 0x9c019827101d6 0xdb40208c3c80af 0x73c0e98c0f0afa)) (q (w 0x150c5be80950786 0x9c401382910a06 0xbd437c40418066 0x2034020885518f2) (w 0x102412c80570572 0x9c407584df0196 0x214c01c80270066 0x9c430e82d7088a))) (q (q (w 0x50c0d440398066 0xeb42d18a43037e 0xcc13880270522 0xfbc30a8b928083) (w 0x15c6f0851a80af 0xfc4136405784de 0x25660c840280f7 0x32636b894311a1)) (q (w 0xa44302854b0575 0xe40198271004e 0x42616d897c81bb 0x33542548a5309c1) (w 0x19c4038329013a 0xd141c682b90492 0x9ec37c89030656 0xb44585864505b2)))) (q (q (q (w 0x195428283ed1732 0x24b405a802704b2 0xcc01c83b51242 0x3a46f4409d802a) (w 0x96404e87f7101a 0x214415c80270066 0x276019827101d6 0x4360138bfb0065)) (q (w 0x276427809d107a 0x21c6328c6f09f5 0x32426b413582ae 0x203c0b381350fca) (w 0x68c329854b01ba 0x217c43388610cd2 0x9c4075802704b2 0x27401c8da50066))) (q (q (w 0xe461088528193 0x28cc5df41358a0a 0x2fec47141418fb2 0x32409a80dd0287) (w 0x18740198027013a 0x3c0548d0a813b 0x301421280a985a2 0x150c4cb82bb1242)) (q (w 0x9ac43c83ed0a06 0x9c14880dd0ca6 0x32601c803304e2 0x19545e28c2110f1) (w 0x2152064c0390192 0x4d601c8655178a 0x43609a810d1089 0xd6c0e9800d00ad))))))) (q (q (q (q (q (q (w 0x3628182130b4a 0x7540cf807b001d 0xa4400685a315de 0x36940198271004e) (w 0x2d0c2a185030072 0x2484054400d884a 0x341f68997180a 0x150c5be82bb084a)) (q (w 0x32409a810d0a06 0xcc13880270522 0x3604e884f0072 0x60c14b83310129) (w 0x290c1ee80df12ce 0xd4c4cb8bdf0082 0x140c00680cb04b2 0x195415d8b430a86))) (q (q (w 0x9c40138291178a 0x33aa020c0390066 0x57c4858a370bb2 0x96419883070096) (w 0x3c2c480cb07f2 0x84c0bf8c0b02ee 0x150c0068b7d0082 0x195415d8c050a06)) (q (w 0x9c40138291178a 0x12e01c8da50066 0x1bc423788d703d5 0xdb45c98a371442) (w 0x15f431b862d02be 0xfd40258b7912ce 0x302c0bf8177001e 0x369460280410426)))) (q (q (q (w 0x2df42c48503001a 0x2f1432a82bb0a86 0xcc13880270522 0x7f457740418072) (w 0x12e29281831a0e 0x8cc4a186ab00a5 0x273c49486ff0e0a 0xb6c07180ed0096)) (q (w 0x2104483812d115a 0xaec0d6804110e6 0x140c2a18bc50caa 0x3ac01382590522) (w 0x32c01c8da504e2 0x1d2020c00d0066 0xccc55a8677156e 0x3b40718ae31472))) (q (q (w 0x12a42ec88f68097 0xfa4651890b0de2 0x4612c801102da 0x2adc03a847f1221) (w 0x12c0088ab50cee 0x249c06588550fee 0x22b407680e315c6 0x3694019802710b2)) (q (w 0xd4020800d0072 0x11c434080688023 0xf7421e879501be 0xd4c26480870bce) (w 0x48c065836d149a 0x12e0aa8a6c8083 0x14e07489a1177d 0x10402580cb0fee))))) (q (q (q (q (w 0x19545e2803510a6 0x369401380330572 0x36008800d0072 0x9c019861d0285) (w 0x3600680dd0022 0xca008cc691085 0xd630480271362 0x217201cc0151079)) (q (w 0xd442e4041801a 0x1dfc42e4035801a 0x9c0198259001a 0x18c63889ce80af) (w 0x1abc08f83810396 0x2ad409c813d0d22 0xbdc06180e901da 0x1be434f86f1114e))) (q (q (w 0x18a4087825911ba 0x17641f083e30032 0x14942478833080e 0x1be44a686ab0186) (w 0x9c019825911ba 0x3442e8057109e 0x29345b38cd480af 0x27dc3ff406987da)) (q (w 0x2efc20b8803067a 0x132c262836d0936 0x9c1f68a4d00d2 0x2102034c9e10066) (w 0x21bc5e2866118d2 0x1f2c034887313ee 0x237437888a70df6 0xcc17b802704b2)))) (q (q (q (w 0xb42034c05713c2 0x14c451d833108e2 0x1bdc3bd82f70aba 0x217446e86fb0f96) (w 0x9c0198259001a 0x328c267851a80eb 0x140c2a1838f0ab6 0x16a403a88790c46)) (q (w 0x182437d87cb05ee 0x229c5df87fd076a 0x3442e88dd0de2 0x1d6019802704b2) (w 0x1d443e82a30021 0xcc013806910da 0x36006885d00ae 0x34223844310d9))) (q (q (w 0x22aa006c03500ae 0x22fc01340118172 0xcc1388d29001a 0x9c01982590f3e) (w 0x132c437400d8082 0x2fec40e40278ffe 0x20b415c883d056e 0x194c0a240338562)) (q (w 0x1064db8bbe806b 0x2aba02bc2e913c9 0x52034c6090902 0x342c20b40758b52) (w 0x11145a0845e80f7 0x2761b48dd0812b 0x23ca054c1411611 0x24ac5ce40c98bb2)))))) (q (q (q (q (q (w 0x3ae25b878e81bb 0x232a086c0cb103d 0x1eec3d78a3311ae 0x4d62648c42825b) (w 0x1bd20a0c3d10c15 0x99c40e414385d6 0x51e175890e828b 0x20720abc659133d)) (q (w 0xa3c40e415b8556 0x34e069881c82ef 0x20720bec2891039 0xa2c40e40d581aa) (w 0x676154881c82ff 0x20720cfc2631039 0xbf440e41a984ca 0x5d60ba881c836b))) (q (q (w 0x20720bcc1791039 0x9c415e417b82f6 0x6fe13882ba836f 0x20720e0c2871039) (w 0x26fc40e41e78606 0x36e06d881c83d7 0x2072109cb3f1039 0x2c0440e4249926e)) (q (w 0x98e1388c8284a7 0x35a132c6d31039 0x316440e40d784e2 0x9ae1388a0084cf) (w 0x20720fbc1f71039 0x9c45ea426d8896 0xa0633c881c84df 0x2072141c5871039)))) (q (q (q (w 0x9c416b41d783ae 0x85610a881c84e3 0x2072143c41d1039 0x257c1f44285850a) (w 0x5c4b64289866e 0x11cc0d9428b8032 0x2192147c8751062 0x34c214bc869001a)) (q (w 0xe8c478429d81da 0xa7e30486491126 0x11b43d788d708b9 0x2ad408842a38f6e) (w 0x3440b289148553 0xad65c488f08557 0xa3e0aa80c3051d 0x196c5408c3706d9))) (q (q (w 0xaee3b88ad0856f 0xaf622083ed00f5 0x2c20a4c2df0291 0x1c2c38788a50d4e) (w 0x12c4525831f0163 0xc7a167c48708ee 0x23e2167c2cf1122 0x235c3b68aeb18d6)) (q (w 0x2d2c35186ad18ce 0x2dc46442d197de 0x2c41688580816f 0x22c401840b1816e) (w 0xbac3d640319286 0xb5e5cc80d685a3 0x1c5418c8c33063d 0x28a217ac5f90f76))))) (q (q (q (q (w 0x2f6462842f988fa 0x217217ec7bd1986 0xdc4164301822e 0x2ee461d8d0a8607) (w 0xc1e1f6844118a2 0xc2e4a188ff0d7d 0x2b92187c4c10791 0x2a4c688431180ba)) (q (w 0x1e0c688431d8bb6 0x162c194c7030f02 0xca464a433f939e 0x81461f43298316) (w 0xb841798ce8868f 0x2e5413a892e86af 0x1eec37d80c318f2 0x20c213ac2590bf2))) (q (q (w 0xdb214dc29b08e6 0x154462435987de 0x22c4299852280ab 0xdbe289817686b7) (w 0xdfe31c877503d5 0xaea1c0c0f51009 0x261c66242bb85d6 0x162c48643898742)) (q (w 0xe3e45288d70962 0xe4e0d88ccb04f9 0x9603f80250055 0x7b2015c0470329) (w 0xa342da419585b6 0xf5c099428d8456 0x1ae062806a8267 0x111452a83f306b9)))) (q (q (q (w 0x13cc5eb80708743 0xd92038c5e7086e 0x2a621d3c4bb0982 0x19240e685d70e46) (w 0xdac1d043ad825e 0xba44c043a1801a 0x273c02188d4876b 0x148c1988ba68087)) (q (w 0xf3651581768787 0x162c2ec8c2f07fd 0x5260a483a687a7 0x20b2068c0d10511) (w 0x18fa144c0370b8a 0xc342bf81791546 0x127c4a243db831a 0x2e00581ee87df))) (q (q (w 0x13240f7c29b1155 0x127461b81550522 0xa440f743f18cb6 0x35c21e41ef82aa) (w 0x13cc1d281ef1986 0x196c24e8c3707e2 0x30c06641ef816a 0xfb4320829b05b2)) (q (w 0x5540f784190bce 0x196c24e8291186e 0x110429a807d019b 0x1ce039807d819a) (w 0x2a440dd89fb0da9 0x21c4068a5d0316 0x196c22285cf0572 0x1ce42a807310b6)))))))) (q (q (q (q (q (q (q (w 0x216c066c00d10ad 0x215a039c0730377 0x213c019880d0ed6 0x1f4039885b001a) (w 0x22e465c8b4c8067 0xec14580e3156a 0x23fc1708c1d0db6 0x1ec40ef8a330df6)) (q (w 0x17ec3d489150f76 0x32c019839704b2 0x21a2019c07d109e 0x5442d4073924e) (w 0x19120f7c5a900fb 0x196c24f85771a3a 0x7bc2fd87bb0df6 0x227c5df87f88517))) (q (q (w 0x17143fb429b86da 0x7bc1fbc0cb07e3 0x102624b836c87ff 0x191427b85c915c1) (w 0x554265840902ae 0x196c45182d907fe 0x17ec3dd86fb0066 0xa2c14d893503de)) (q (w 0x196c2fd87bb1466 0xdb20abc1ef0066 0x196c220853f0242 0x1442882fd0656) (w 0x48601981ef02ae 0xdb430982d90f55 0x11043da8123016a 0xcc32d8c5107da)))) (q (q (q (w 0x8ec12a8ae082af 0x227c30b81b706da 0x2efc5d287fb0c82 0x1eec1478a330df6) (w 0x17cc00281570bee 0xcc12c865b0522 0x2b820abc49d07f2 0x3d411d880511d6)) (q (w 0x25a422388750106 0x1904309857d0c2e 0x55c18c84d51702 0x6de32d849d04aa) (w 0x216c2238a9b075d 0x484019865b0656 0x6de0db836902ae 0x309a0abc15710b5))) (q (q (w 0xcac58984a908e6 0x1e842238035016a 0x185432082d902ae 0x196c42881b706da) (w 0xd624e81210066 0x11040918a9b1841 0xd6019865b006a 0x181419580af0aa5)) (q (w 0x127c32d800d0572 0x55e03988ea815f 0x13540ab8445015d 0x55a057c1210632) (w 0x1354057836d0742 0x2012057c0330632 0x4c2039c03500e6 0x9ac004800b06ba))))) (q (q (q (q (w 0x15f427d8383154a 0xdb42a9849f1502 0x111433482b90c0a 0x196c1488073001a) (w 0xd405781210066 0x19a4025836c80e7 0x1cc42d865b088a 0x1d3445c404b8066)) (q (w 0xdb424b88c280e7 0x228c16c80330cb6 0x12c2fd87bb0df6 0x1ffc0aa84f6815f) (w 0x15f41c38bbf004e 0x196c057849f0c8a 0x228c16c8a330842 0x12c2fd87bb0df6))) (q (q (w 0x127c6b78644804f 0xdb424b809c815f 0x196c0aa84cb015e 0xb64013850507ee) (w 0x1bec09080331146 0x9e02585fb0f76 0x132c05782d91761 0xa6c5df87f902aa)) (q (w 0x17ec3dd8a33004e 0xd4019865b0096 0x9e01a884f126a 0x13dc11383a90ad9) (w 0x21cc2fb84cd0c8e 0x21bc2ac836d10ea 0x37142bf82550106 0x22744068b810ab6)))) (q (q (q (w 0x55415b84470882 0x12741248615031a 0x2462019c65b004e 0x82c266836d0afa) (w 0xcc186832f047e 0x6345c082b70882 0x196c24e82490c2a 0xce0138155113a)) (q (w 0x5540198daf0429 0x2272019c0270cb6 0x14541c0404b804e 0x12c42880050106) (w 0x213c0198027031a 0x99c1d5800e8067 0x314466184410c26 0x127412485e70066))) (q (q (w 0x9c0c6865b109e 0x216c06283f08067 0xcc15b81550107 0x9c6d78027031a) (w 0x31ba04ec65b0246 0x18fa057c09d0992 0x10da098ca7b159e 0xcb40988633024e)) (q (w 0xfd40c68177113a 0x29421c4145828a 0xf2c01383f5028a 0x127c057836d14de) (w 0x29632d8123013a 0x209c0bb889d0261 0x3640078be106aa 0xfe4013818d014a)))))) (q (q (q (q (q (w 0x127c057836d0066 0x29632d8123013a 0x17442b8889d0aa9 0x2f7c1a9832d0ba6) (w 0x29bc052800b087a 0xa44057836d0796 0x196c09180271b5e 0x31ba005c09d093e)) (q (w 0x196c005815514de 0x172c2fd400b813a 0x14444440a594ba 0x8c445481830316) (w 0x37c052888d0fd6 0xe94406843d14ba 0x36bc562889d0752 0x21c2648033004e))) (q (q (w 0x127c091800b06da 0x1002005c65b013a 0x2c041405187a6 0x2e01980271b5e) (w 0xd9c011808103a9 0x5e40fd82808047 0x179430b82470046 0x4a2011c18d0c7e)) (q (w 0xdac05380d9004a 0x9c6d7885a804b 0x2d7c14e8b4c8103 0x1ab447f8855018a) (w 0x20342fd87bb0f62 0x11c401980810096 0xdbc16a4083872e 0x52c12382d3004a)))) (q (q (q (w 0xf6c03f8023065e 0xa241ee87f712d6 0x11c420384010662 0x31427684e509de) (w 0x245c32d818d07f2 0x2c01980270106 0x125c1b680810096 0x264427b4023893e)) (q (w 0x235c035896b18ca 0x185430385fb0f5e 0x204011865b0492 0x214401980270096) (w 0x2f4a011c033022e 0x12744b486410c26 0x642af8b36804b 0x299a013c50f0a1a))) (q (q (w 0x36144e740339482 0x1de2025c8a711ae 0xa92035ccef0ce6 0x20608381a1062e) (w 0x162c4aa88d71b35 0x21e0ce880c8107 0x27607180ed0ccd 0x29647f88b1112d)) (q (w 0x1c7a053c97b04fd 0xdc41840af8382 0x32452740d98046 0x23fc353881e8193) (w 0x324016870d0e1e 0xb63a283c10776 0x192064c79b0c91 0x28a083c0f90006))))) (q (q (q (q (w 0xfec2fc40a388e2 0x4a6624856a822f 0x213a098c1751019 0x176c4e341458906) (w 0x52e18f84b30e1a 0xf220abc6fb125d 0x67632481758746 0x2b920d0c3750add)) (q (w 0x330c42941998332 0x6de1f68bc7001e 0x23920e0c65707dd 0x190a0f7c831000a) (w 0x13445e441fb9546 0x26e1eb809a8417 0xc210acd090601 0x18244a9403185d6))) (q (q (w 0x8ee31d837e8463 0x74201fc4ff007d 0x1544406402f805e 0x8fe2a7880c83a3) (w 0x2032123c5451019 0xac440642498a92 0x9ae15c880c84ab 0x2032144c2ad1019)) (q (w 0x8f4406428b913a 0x66e0cd880c847b 0x20320b9c1731019 0x714406428f8e02) (w 0x6ae0d681aa838b 0xafa128c1ad04a1 0x6b42a9429b835a 0x19e0d68066855b)))) (q (q (q (w 0x11a20d6c1ad037d 0x38c00841bf818a 0xac60ed83fc8023 0x147a15bc0e91909) (w 0x160452542b98262 0x44400b827c857f 0x28d433940c7818e 0x2d3428b4111966a)) (q (w 0x1c358811f06c6 0x1ba003c0a10076 0x12b40e484db077a 0x27c41be8aab000e) (w 0x1a3437c894d0cfa 0x1a7433389f91146 0xc2c35281150076 0x1e05080cb19ae))) (q (q (w 0x1a7409e88ed1145 0x1a9408a803b000e 0x1e05080cb0616 0x4c13b85e10809) (w 0x26a2009c0170032 0x4e435c890911f6 0x1a9408a8013000e 0x193a003c0cb0616)) (q (w 0x2d4c102863d096a 0x242447d8ddb139e 0x1ad435c88a711ae 0x166432740198196) (w 0x19f41be810d095a 0x1bfc51988ff0fb2 0x273c0c881ba8393 0xbcc37184350392))))))) (q (q (q (q (q (q (w 0x81432741c985c2 0x1d0451988d7139e 0xd8422d810d0e96 0x72409b811f06c6) (w 0x1b8c35780cb0032 0x136a00cc2e105e6 0x1a44256806f0116 0x4341bb84e2821b)) (q (w 0x23fc35e8763026e 0x176416384010e96 0xbcc06581150032 0x12b432740198d5e) (w 0x22e419985d9040a 0x9f433e89f1139e 0x250c47f88a711ae 0x1b0400c86a50d46))) (q (q (w 0x96455a809d0dc6 0xb8406580e301da 0x66074800705e6 0x10042f085dd0595) (w 0x2f42086c1670e8e 0xe841b641c983a2 0x111432e838514de 0x4d6222813484ef)) (q (w 0xba163c49113d5 0x97413e402f8aba 0xbc48942cb8172 0xb4e5b98100805f) (w 0x2b7a16ac34113bd 0x1ebc51988d71262 0x118a179c5f70f76 0xc5e46b89410eee)))) (q (q (q (w 0x742195c22f1491 0x2c92196cc6d035a 0x15341f6800904de 0xfb4169400998da) (w 0x124026810085a7 0x13617181ec8093 0x406214839f084d 0x26720f6c5971235)) (q (w 0x1aa0b2c06102ca 0x62c19f406b8e1a 0x49e1d2812685c7 0xcbe0938df1087d) (w 0x1efa19fc18d0c7d 0x9442e843558992 0xc0a0f4c5a703d2 0xdc41742518046))) (q (q (w 0x2f32181c83f0046 0x4c411d835d9bd6 0x29ac141423b847e 0x15ec2e843678ae2) (w 0x29bc1b6436987a2 0x11040aa8a6d1626 0x15fc0b9851c86d7 0x64e614819282e7)) (q (w 0x6ca1b7c4531a45 0x17e43dd86ad1346 0x1343c5803086ff 0xe061788a728063) (w 0x147419885ed0799 0xe162ad83838a46 0x45c3d8833106b5 0xb641c241178bf2))))) (q (q (q (q (w 0x156c19880a486b7 0xeec25784e0814b 0xe165588a231872 0x2452108c2110355) (w 0x6a42d543878362 0xea62428b14874b 0x27408586c11895 0x1c541c2409d95ba)) (q (w 0x17e43dd87b91206 0x13e02782108217 0x8460308b5115fd 0x1e2a19dc33b0805) (w 0xe1631286230916 0x78e3d981e30c41 0x1d6a154c2a90dc5 0x43a1d5c22505de))) (q (q (w 0x64e12c8b5b0326 0x1cba081c10317b9 0xd1c32643af956a 0x42612d8108877b) (w 0x1e143ec8b3d1631 0x74463643cd8eda 0x35c13782d283a3 0xfb4221892d1732)) (q (w 0x516006814501af 0x2742137c47110b6 0x31321e9c167176e 0x3406b43d789a2) (w 0x1bec1e686ba87b7 0x2ce43138393030e 0x5a6531816702d2 0x1e445608c5311c1)))) (q (q (q (w 0x298c0b4821d0d1e 0x59c05382e705b6 0x5a62a68c6c814f 0x179430b8c9703a9) (w 0x1c7c2a684eb04c6 0x87632883db10c6 0x3410e80d710d5 0x516238814481af)) (q (w 0x59c5f385e11861 0x229c6e78316843b 0xb9e3e8894085b7 0x1e9432087150301) (w 0x13cc1dc8bf700e2 0xe5430b81f480e3 0x704198839104c6 0xdb41e9857707a2))) (q (q (w 0x30c334813501ae 0x1c2c2548d9281af 0x219c53e8ad100e2 0x194c18c800d01ae) (w 0x11141ed82e90cd2 0x9541da882e81af 0xa5c43080c301ae 0x224a0c0c85d07b6)) (q (w 0x1bc427988d70952 0x218c1b68d3b07a2 0x173c09a865d0742 0x8bc49141f5888a) (w 0x20ba0fac1f510ce 0x30c0fa825518d2 0xf6c0c0829710c2 0x169c12583688303)))))) (q (q (q (q (q (w 0x98c0f4861703aa 0x15dc1e881c10722 0x194c006813506da 0x20416441358cd2) (w 0x179c2f78a7100aa 0x4142798439087a 0x194c222800d0996 0xc6409a88588383)) (q (w 0x85c03841e988e2 0x194c00684710b16 0x1c611784450cd2 0x5842ed88d70dd1) (w 0x4244be870b0982 0x1234174846b0636 0x1c4400832308f6 0x3140f4822f001a))) (q (q (w 0x11c418c81ad0382 0x1c6247885310ba 0x31417489811059 0x11c40c0807104aa) (w 0xdb2038c85b04de 0x195c0a0812306aa 0x60616b84188283 0x322049c23d0125)) (q (w 0x51442940c98b16 0x70611185b8828b 0xaf20a2c14510b5 0x32320f4c4c50992) (w 0x123c3fc41f58b26 0x219c020882e842f 0x85c157848f052e 0x111427a81550083)))) (q (q (q (w 0x94442e83db0cc2 0x5560a2885b08e2 0xf6c0aa84cb0081 0x216c238825110ba) (w 0x123c41f4041828a 0x20f20aac47107b6 0x1d4020c0710082 0x4d40e8421790b6)) (q (w 0x55442e4223888a 0x216c02082170446 0x1060388471028a 0xc9c3568019021d) (w 0x313c10340198eda 0x30c00c40718406 0x5166c18b4e8033 0x138c01083711555))) (q (q (w 0x1db451b8401080e 0x1a94356894311fe 0x32cc20041558196 0x3dc352815511fe) (w 0x138c25a84ad156e 0x6458b8aeb09ba 0x1a9437940198196 0x1e065830b000e)) (q (w 0x250c47f89fd18f1 0x17bc02782a481ef 0x7c2027ccab0836 0x274427f8a630036) (w 0x306c4a381108037 0x278c192822b0442 0x5020f8c30b0e1a 0x80e220849d03d2))))) (q (q (q (q (w 0x2ee45da892100f5 0x13c0a6407b87da 0xba416d8994829b 0x46c08c801a840f) (w 0x4e409e81e5023a 0x25543bd869f170a 0x1bc437b86f90666 0x59c067827f07a6)) (q (w 0x26244cd898a8037 0x9ac41e40cf85d6 0xba43cc80068233 0x4c0f84007909e) (w 0x1a9408781150076 0x218443e82e90616 0x464009c0c3000e 0x111422180410842))) (q (q (w 0x6461a411b90b6 0x4e4278013107a 0x66065822f0059 0x108422184450025) (w 0xb6082814c8027 0x1114429801310b1 0x4e42d80410236 0x2164006820710ad)) (q (w 0x46e42d826b107a 0x20b208ec1050431 0x4c42d82550236 0x1e0c297845e8237) (w 0x2e8c490870309a2 0x1fdc03d80df07b6 0x162c08d80130152 0x216442d800d10ae)))) (q (q (q (w 0x1fdc082807a8153 0xabc41e822f1462 0x215c00980a9105a 0x216c08d8859001a) (w 0x1954150883c8153 0x2a415688550c0a 0x216c08d800d0026 0x1f6402840a990b2)) (q (w 0x20b4609874b0f0a 0x64065883d055e 0x1042c580a9109e 0x46c42c88570026) (w 0x217200cc85b001a 0x33c41e8c3512ee 0x46c00c885d10b2 0x26aa00cc85b0082))) (q (q (w 0x146661849d03d2 0x2a62648bcb03d1 0x217405485cd0129 0x20b4606800b055a) (w 0xe8400682af0cc2 0x217463b81b68017 0x20b44a589230952 0x2c41e82e3045e)) (q (w 0x215c42c858b10a6 0xca4416400b801a 0x215c42c858b055e 0x163c2b74095801a) (w 0x2fdc2da83770bbe 0x4bc09e88a11a8a 0x235c35b894308da 0x1c2c386871112aa))))))))) (q (q (q (q (q (q (q (q (w 0x32c2c582e915a2 0x68c1568505045e 0x216400688570c3a 0x2c4278095107a) (w 0x4c08d801910a6 0xc82005c04110b6 0x8bc005885d05d6 0x215c42c8095107a)) (q (w 0x2e42d800d0236 0xdec3b18aed014d 0x4e086821d01ee 0x20f200cc2e90035) (w 0x216c005801b80ea 0x2560a3885c80eb 0x252053c44303a2 0x33e2a6844318da))) (q (q (w 0x1e0678421000d 0x1e00385cf10a5 0x28cc37d83e90325 0x55431e874b0e2a) (w 0x42457980ed096a 0x20b406582591156 0x3442b8855109e 0x33e12a8007014e)) (q (w 0x3de4278ccd10b9 0x42606785e903a1 0x217440c81c910c1 0x29e06780a70212) (w 0xcb4004811d05a5 0x110c0058319001a 0x10404a807510b6 0x32c009400980ea)))) (q (q (q (w 0x187442b8855109e 0x29c00385a9001a 0x24020885b0016 0x2403a80f700ea) (w 0x187424e80d68013 0x215c429809507f2 0x216c00580a7001a 0x4e00480750082)) (q (w 0x6453781530fed 0x194418c813518de 0x111442a800d10ae 0x1f8c1168ca88033) (w 0x59c065801914ba 0x1c4298855109e 0x240098095014e 0x1d4020885b0016))) (q (q (w 0xd2c25e8032800f 0xba46f140098c12 0x289412385388017 0x77437340138a06) (w 0x7b45648325048a 0x235c38989890c46 0x1a9435186ab1162 0x1f3c1c740198c12)) (q (w 0x10606180528067 0x45468a80171a41 0x1a8c3b0827f11be 0xb9c4ee8d931286) (w 0x2c07280c305d2 0x3442b88590962 0x1a8c63d400b907a 0x21641578033105a))))) (q (q (q (q (w 0x2144005800d10ae 0x2e429885b000e 0x39467e89f91389 0x2142019ca2301de) (w 0x46442d4007800e 0x6b401a882c80a7 0x1c180830300a6 0x20b201ac00b10ba)) (q (w 0xd6003803512a2 0xd601a80ab1079 0xd400380571059 0x300c4808a6880a7) (w 0x2a6c1cb822f0b16 0x213c42a84471292 0x11b46a28857135a 0x1c3438888d71286))) (q (q (w 0x9541508ad10e16 0x3442e83010ca6 0x216c06182e909aa 0x95442d4057800e) (w 0x332c6638c7280eb 0x250c6a288dd009a 0x1244385870d12aa 0xaec568816508fa)) (q (w 0x15c42b8075045e 0x30c174885b001a 0xd4005805310b2 0x6e42d801b0017) (w 0xd600380f117e5 0x14e27585e51799 0x216c12a80351059 0x15e5098300806b)))) (q (q (q (w 0x1dba03ac3d506d9 0xb3c4fa40958462 0x1c01a84b105d2 0x69c4b740a78036) (w 0x127442a802505b2 0x26b4429854d0c06 0x216c01a800b0ca2 0x2e053801b07f2)) (q (w 0x1244072867b00d5 0x261c17580c3021e 0x12f400c838906ca 0xbac41b82eb0972) (w 0xd400d80070c12 0x213c005885d0376 0x16541a582c08017 0x15c0054019897a))) (q (q (w 0xeba003c01b000e 0x23c2005c6e31a0e 0x116467c8a770abe 0x2c69a83bd15a6) (w 0x11b43d788d705c2 0x1eec5198bbf0f6e 0x2e0ef80070bf2 0x28cc12c834700e1)) (q (w 0x11b43d788d70f76 0x6e00385f90f6e 0xfaa01ac1db1ae1 0x1b04280873309b2) (w 0x2aec003405782de 0x1c6113888a80d7 0xaa2053c0d91081 0x2ae37d86ad009a)))))) (q (q (q (q (q (w 0x14aa067c30310d5 0x21da015c5290056 0x7fc4fc40a7814e 0x2f3c00740d78d9a) (w 0x330c3ce830681b3 0x7d456b86ba81df 0x1b9c1d384e70b22 0xd7207bc007009a)) (q (w 0x12740a04109847e 0x7bc41d410d8882 0x46e49e884c8233 0xb208ec993000d) (w 0x77c0ab41358996 0x1c2fb87ab0f76 0x4f61b784dc8273 0x284411a8af70b75))) (q (q (w 0x1ee4481856f1582 0x1c2fe87b708da 0x73437686e70dca 0x17f43dc89031446) (w 0x2b0409e4141800e 0x1b241e08501156e 0x5bc02b86c10d8e 0x9e413d801d0172)) (q (w 0x184412d86fb18c6 0x1ec43dd814105c2 0x17f43dc89030f5e 0x343c315401d800e) (w 0x1c061837e80af 0xdc44340b98dc6 0x183c324413d90f2 0x16d411a83bf0d76)))) (q (q (q (w 0x1ebc46b856f0b66 0x1c2fe87b708da 0x19320a0c1cd0dda 0xdc43d41478986) (w 0x20b409e80131116 0x17c11a8056827b 0x51c5ce8c1d1256 0x16240a0835f06c2)) (q (w 0x1bb405c80c3027a 0x1b9c0e686e30ebe 0x1ebc46b87bb0d5a 0x1c2fe87b708da) (w 0xf843954057803a 0x1cc439e87330986 0x65c36586d10d9e 0xe8c5748c3f0086))) (q (q (w 0x1ec43cb812f177e 0x1ebc46b87bb1466 0x184412d80070bfa 0x4f42c4812e8087) (w 0x235c00e80570086 0x7600385fd0f5e 0x12d42da83c115a9 0xef4569801b0c1e)) (q (w 0x235c3dd8a330096 0x17f43db846d0f5e 0x2152021c593000e 0x4e41688570026) (w 0x1a2434d83c5020d 0x16941cb8a4b18ae 0x307401d85a90026 0x30c36d8a2315d6))))) (q (q (q (q (w 0x1edc23687b91206 0x10c58480070bfa 0x1c2fe87af11ae 0x4e00e859303fa) (w 0x16d467c837511e1 0x28cc5698bbf0036 0x11b43d788d70f76 0x164c00385fd0f6e)) (q (w 0x407c80c68037 0x1b0c350816f0006 0x10e26187590ebe 0x384073878d1839) (w 0x30c13e8043173a 0x17f43dd86fb0d5a 0x4f42d28397000e 0x176c307864d0036))) (q (q (w 0x7f42c980131a6a 0x1ebc46b85a9003a 0x1eaa009c0070bfa 0x30c36d8da706ae) (w 0x1cca00ec259000e 0xb8413d40438a0e 0x2b0468a405784b6 0x288c02b86e70dca)) (q (w 0x1ee448180b98186 0x1c2fe87bb0df6 0x3b401e872e818f 0x369c48a87ab0016) (w 0x1bec3568a330186 0x96400385fd0f76 0x9c25d824e8017 0x3442ef895919b6)))) (q (q (q (w 0x41f48aad02da 0x1eec37d86ad0006 0x235c3d8889b11fe 0x600385fd0f5e) (w 0x1b6c09b80a113f1 0x16ec11a868500b6 0x1ab41bc837d06e2 0x1edc23687bb0d7a)) (q (w 0x291406180070bfa 0x226c35d8cdb0986 0x1d7c3d788d70f62 0x3740e686ed0dce) (w 0x1bec06180570dc6 0x1c2fe87bb0d5a 0x9e01d8c1c8007 0xf606180070db6))) (q (q (w 0x1bec3d8804304f9 0x9cc28740438f76 0x16ec09d80430bbe 0x1af41e3823500de) (w 0x11b43d8889b0f76 0x10c2dd406f8f6e 0x27e4044808b04ba 0x1bc342805b026e)) (q (w 0x115c228845b0672 0xd84307864b1712 0x1af435680010006 0x1ebc46b87b111fe) (w 0x1c8437187b708da 0x19d434986e70e76 0x15c0e686ed0dca 0x17f43dd86fb0186))))))) (q (q (q (q (q (q (w 0x9c0874001800e 0xe2fe87bb0d5a 0x2013c0a710d9 0x31c009800b0b22) (w 0x124c05081368087 0x22436d840313f2 0x16cc342850900b6 0xe6c6d3827d046a)) (q (w 0x19342ed85d919f2 0x1af437d86ad0c92 0x235c3d888ff0f76 0x17f43db846d0f5e) (w 0x1bb41b1835f000e 0x1b9c0e686e30eae 0x1eec37d800100ae 0x2182000c0070bfa))) (q (q (w 0x30c000405b819e 0x4c063800b0086 0x2e1e281c08003 0x176c34583e900c9) (w 0x1bec17d8d3506ca 0xf43d788d70f76 0x1ee44818aeb183a 0x11b42c9895b0016)) (q (w 0x30c00385fd0f6e 0x10e144882c8017 0x34d4307864d0036 0x4c00085930016) (w 0x1c2fe87af11ae 0x30743a68a468003 0x1c2fe87bb0d5a 0x1ac000883c8017)))) (q (q (q (w 0x1d3400888b88003 0x28cc00e8057007a 0x17f43dd86fb0d5a 0x46003891504b2) (w 0x47c243806d026d 0xdfc00586af095a 0x1eec5198bbf0d7a 0x183c57480070bfa)) (q (w 0x72c02583bd031e 0x28cc3d788d70022 0x30c00385fd0f76 0x46021883c8017) (w 0x846d9400b8016 0xf450d8b69017e 0x1ab40df84830cfa 0x240c3d888ff0f76))) (q (q (w 0x32c00385fd0f72 0x20f409088528027 0x2164005801110ba 0x20ba000c06b0002) (w 0x1c2005c83f01e6 0x4210801b84e2 0x30c09c4001800e 0x12c03580108097)) (q (w 0xc5458240018002 0x413a80068097 0x1b62688dc080cb 0xeec12e8c7915a9) (w 0x29dc58485b90d3a 0x2bac677821f0b26 0x2e7405c8a23007a 0x235c3dd86fb0d5a))))) (q (q (q (q (w 0x11b43dc89030f5e 0x1be00385f90f6e 0x214c00380f30842 0x4061882d006e) (w 0x1ac41e403780ca 0x144201bc0370113 0x184669408b97de 0x8a40de81990622)) (q (w 0x2860b081c7000e 0x20b405080f30111 0x1eec37d82cb0dba 0x40b080070bf2) (w 0x642e803700ca 0x1cbc356838715fd 0x17e43dd8a3301e2 0x6c0034037800e))) (q (q (w 0x33bc01940018002 0x240c3dd86ad173a 0x6e00385f90f72 0x2f409c80e300e5) (w 0x745ce803d00ae 0x1edc12c89990186 0x1eec37d86ad1466 0x1c2fc87af12aa)) (q (w 0x76000883d0086 0x1bec0618d4f00dd 0x474019c5f90f76 0x1c0028001003a) (w 0x20f4079882c807b 0x7408e803d0087 0x1a01ec0070002 0x47421080338066)))) (q (q (q (w 0x2a02bc001003a 0x47400380570026 0x2e000801d007a 0x3cc00d811d0065) (w 0x474005894f0232 0x4003801d007a 0xc04427400180d6 0x214a009c8510017)) (q (w 0x33a00dc83d04a2 0x9340138045000a 0x165c0c38124803b 0x19342eb8240804f) (w 0x6a019c649075a 0x2152000c00100d6 0xf6427882d01de 0x782000c00110b9))) (q (q (w 0x1ec445887bb0df6 0x97400b869c808b 0xec21888dd182e 0x1eec37d81b3183a) (w 0x30c00380010bf2 0x1fdc331836a802f 0x4201dc83d109e 0x20b202bc007195a)) (q (w 0x5a032c83d013e 0x2f94003401780ae 0xacc2b38b5c80af 0x1ce032885280df) (w 0x4600b80410021 0x5e00389af00c9 0x1a008c06b0021 0x1eac416404185a2)))))) (q (q (q (q (q (w 0x1ae00387f7130a 0x2e640f4818118fd 0x215c2388b83149a 0x15c4168bff10aa) (w 0x1ac00b81b9005e 0x110400380c305ee 0x44020885107da 0x8bc15140178002)) (q (w 0x8c40b380311b12 0x1bec46b819504fe 0x1ec43d780450e2a 0x17e40a1848b0f76) (w 0xbe17580070196 0x28cc05581b1139d 0x17424581108063 0x45437280f700c2))) (q (q (w 0x164426140419a6a 0x224c5c3873d1712 0xad202bc0070dca 0x164c15184e706e6) (w 0x18240398057043e 0x235c3d888ff008a 0x1eec37d804d0f5e 0xc451b4057800e)) (q (w 0x32c02282ab1bb6 0x17e43dd86fb1466 0x10402b4031800e 0x235c026803100e6) (w 0x1ebc35686fb11fe 0xbc02287bb0f62 0x5c42780cb0bf2 0x1824008800709aa)))) (q (q (q (w 0x260c42940178002 0x400b8007005f 0xc61758094802f 0x285c339806101ad) (w 0x1b9c3718c9b0e5a 0x346c02686dd0dca 0x1ec4458893b0d5a 0x1bec3d788d70c12)) (q (w 0x34d400385f90f76 0x1c2fc87af11ae 0x11401840418c12 0x1bec35687151a36) (w 0x17e43d788d70f76 0x2d940204031800e 0x2dfc6934041800e 0xc40324045897a))) (q (q (w 0x5c0618007006e 0x102018c0010022 0x5c01880c3006e 0x1c01780010022) (w 0x108c23140018002 0x11e414f4007950e 0x123415a40118916 0x41d240178802)) (q (w 0xac436f402f83aa 0x35b2018c0f1159a 0x32fc5748299008e 0x84451980f1025a) (w 0x1eec356822f0dba 0x414540378bfa 0x4b406f83168083 0x214a026c58b0f5e))))) (q (q (q (q (w 0x7a40db40579042 0x311424e844101a6 0x402b84d500cb 0x15c145883c80af) (w 0x21a02bc00110ba 0x21e416806b8002 0x15e42e853500ae 0x13440818c91087d)) (q (w 0x17944908265024e 0x2e440c6833f1266 0x1fdc410883d0cb2 0x80c2b888530182) (w 0x2872044c00107da 0x36204ac4bf0f12 0x27e1f6834107ae 0x2142d183b9076d))) (q (q (w 0x7545b4835309a2 0x6a438d84711242 0xf62042c00102ee 0x2f3c0a8807709a2) (w 0x3c0fc87e300b2 0x2d406a8c23183a 0x27c2908281010a 0x25442b85031bb2)) (q (w 0xfb40eb8a231586 0x1ee448187af09aa 0x1ab406087f7031a 0x1de00085fd0f76) (w 0xa1407e806d06d9 0x419e8519013e 0x1b45e78c90810b 0x5fc38d406d89a2)))) (q (q (q (w 0x215c042806d1242 0x5445118ac3012a 0x5ec26b830d0fc6 0x1fdc03b815f02f2) (w 0x1b74481883d0182 0x1ebc3dc88590d5a 0xfb42fe88210f76 0x214a036c0010112)) (q (w 0x15c42e806d00ca 0x25c0ae40658002 0x19c0d5820915f2 0xb4027805514e2) (w 0xfb41a083d70836 0x67c0258315020a 0x18bc3e1402d8002 0x82427e812b065e))) (q (q (w 0x6ac296814f03a6 0x40c1dc83491956 0x24845b4870709a2 0xb438d84710932) (w 0x9b418a804b0306 0x1ebc4aa819f07da 0x408285710bfa 0x10541eb8bc6805b)) (q (w 0x34c06a800f07da 0x104c105404b8002 0x34c06a800f1242 0x5fc0fd404f8002) (w 0x2040f5804b009e 0xb406980d5001e 0x10c07980eb0fee 0x215c42985a90ae2)))))))) (q (q (q (q (q (q (w 0xf42fe882d033e 0x19454483f90a0a 0xb6000885d00ae 0x29a41e080350add) (w 0x4bc5fb8bef14be 0x235c3dd8715045e 0x17f43db846d0f5e 0x1fbc41e404b8b16)) (q (w 0xb442c804b009f 0x2a24416885310ae 0xfe42828065007a 0xb6000805710ba) (w 0xb6016853510b9 0xb5201ec001051d 0xf442d404b81aa 0x311202bc02d00ab))) (q (q (w 0xb442d405180a2 0x20b406f832a805b 0x28c43fb815b00f6 0x20f442c8857045e) (w 0x42218169001a 0x194028885280cb 0x14602b885d005a 0x40288daf0059)) (q (w 0x195c11f805280a3 0x1452029c0010262 0x15e000882902fa 0x19642b81c310a5) (w 0x19e00081b516b1 0x15c006815b00c9 0xb402888510002 0x46d7402d90ba)))) (q (q (q (w 0x133426380ac80a3 0x1b6020883c80af 0x1b403bcbb30059 0x12e000804a80f7) (w 0x216a040cbe510ad 0x674449407b80f6 0x2163048bef1592 0x311c3c381011aad)) (q (w 0x3c439289f907ce 0x276c24482c48113 0x10cc01d8853012b 0xfe428288570316) (w 0x22c43dd8a330c12 0x240c3d788d70f62 0xb442c85f90f72 0x2563048094813f))) (q (q (w 0x3a45178b770fc5 0x214c01d844116ce 0x141404f8b97012a 0x1eec356883d07f2) (w 0x1ebc46b87b11162 0x21442fc87b91206 0x24204ac02d10b2 0x2bac4f581e30cfe)) (q (w 0x22c428283a90912 0x240c3d788d70f62 0xb430485fb0f72 0x20404a4091812a) (w 0xfcc0074081805a 0x12c5b387c504ce 0x2444298441149a 0x2144000808107da))))) (q (q (q (q (w 0x2d9a025c07b00ee 0x297404d813300fe 0x15c5aa866300b2 0x215c3fb8cb510a6) (w 0xb40788859107a 0xb1a02bc0f50eca 0x22452580598ac6 0x28cc343805d00c2)) (q (w 0xf943d888b10f76 0x229402b804501e2 0xb42fc87af11ae 0x216c025807700f6) (w 0x2f8c41e4045905a 0x17f401685a901e6 0xb40d288588097 0x17f402787bb0e2a))) (q (q (w 0x114000804b00d6 0x2a843d3404590b6 0x12e016861d10a6 0xe840548b5719a9) (w 0x12e022802d0096 0x2142027c03d0089 0x36bc41e404b8096 0x11403bc00100af)) (q (w 0x25c414c404b8096 0x215c078818b1542 0x34025861d00f7 0x20b4022802d009e) (w 0xb402b8044805b 0x4022815b0002 0x45c1ad89ea805b 0x62c18e40458002)))) (q (q (q (w 0x213a025c58b09f2 0x20b421a804f805a 0x22c451e838280af 0x1a0a03fc00111fe) (w 0x1472040c10f11fa 0x216a048c51f014a 0x1bfc66c405780ae 0x28fc000809102ee)) (q (w 0xb641e14091805a 0x217438f8571015e 0x13c000854d005a 0x15c0008daf107a) (w 0x2544778038812b 0x15a04ac85900ae 0x2540258001051e 0x15e4168057019a))) (q (q (w 0x1fba04ac60909f1 0x40bb409b8002 0x28600080d2813f 0x352052c00102f9) (w 0x40d440a78002 0x2ae00081708153 0x56a056c00103cd 0x40f540af8002)) (q (w 0x2e600080da816b 0x7ca05ec0010425 0x412940bf8002 0x30e00081f68183) (w 0xa0a063c00114d5 0x414340cb8002 0x33e00082b8819b 0xd9a068c0010261)))))) (q (q (q (q (w 0x411d40d38002 0x6000809c81ab 0x1ce42f0825f0251 0x2ccc14981ed1a4a) (w 0x28cc38a86090316 0x235c3d888b10f76 0x2a3204ec5f70f5e 0x16242cf8649016a)) (q (w 0xb42b880d30d2e 0x32c2cf81d481a7 0x5d2066c02d019a 0x29e45c382df05de) (w 0x15c42940d788aa 0xc7c4928c9881b3 0x31bc1e580d481b7 0x422029c65700a6))) (q (q (w 0x34442e86570472 0x223c2fc87bb0e2a 0x35606c85cf00a6 0x235c15b80110089) (w 0x1ebc38a88ff1162 0xbd42fc87bb0f62 0x21a2008c057005a 0xb400880459736)) (q (w 0x34406c85cf0842 0x213a008c0d5047e 0xa4c00085e1002e 0x1b7447f8c990532) (w 0x17f43dd87b11466 0x141417f85951976 0x62c2108057005a 0x217200bc5cf10b6)))) (q (q (w 0x1ebc46b885701a6 0x332069c0170bf2 0x223c2b8865700ce 0x173c00b80d31112) (w 0x1ce404e8084802f 0x1ebc38a88b111ae 0xbd42fc87bb0f62 0x5c304802d0a0a)) (w 0xb402280d90022 0x36400880170b9e 0x23 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,89464200248017822882652181),(1,8120336391),(2,139102516093015),(3,15237555602568321359895),(4,4612194981816908308559),(5,14228095063),(6,2040039),(8,72846230208941149710196791),(9,14363033724),(10,16711688304),(12,549495785227173967),(13,16979329088),(14,9335016339795132284992),(15,841829453254155232924540739662),(17,139103321989175),(18,77380587534781988810170556),(19,1720571877149499433),(21,7261375016049396473587210377330728),(22,1876181),(23,1017933926738804908),(24,544988887064780855),(25,115465624137406451854721068),(26,1657386792661786669),(27,4464621020428722692137),(28,16711024704),(29,8892344071647299895326),(30,2039848),(31,1612442605139566599),(32,1581096),(33,66527970197558),(34,1117009264210018369),(36,972895731307323527),(37,62129319632937),(38,13909817927301598076983),(39,1876052),(40,2040001),(41,1139543212245655592),(42,983080),(43,15369420897),(44,208915598811213),(45,954831297166606400),(50,126458871070807),(52,4612194981816639873109),(53,1499176),(54,524328),(55,114861087508187283341484109),(56,1035945570361876582),(57,544997134005960758),(58,1085487370991157393),(59,2039872),(61,9298194888897027563561),(62,12952993904),(63,8458339278118914870601858576777301),(64,3394583745770004070420),(65,227056735281190),(67,442408),(68,983027765787542158171166523396),(69,792366253086255658372862124063),(71,8892371093253319286929),(72,38552257109167519868346317207683653670),(73,52896408282395678191190056),(74,563012082740944937),(76,14362312789),(77,1581239),(79,103366039732372),(80,14295408787),(81,1531345375045279763),(82,1548437),(83,14295408773),(84,1532083),(85,1315106069726666756),(86,16980091053),(87,2039991),(88,14647151695372124430377),(89,5839167553),(90,16980091054),(91,6308945939),(92,125358822826131),(93,841837009335653207689404784646),(94,139104261480615),(95,125350835830825),(96,1153060609002799277),(97,8560320698772660527252),(99,15504023735),(100,549501284194771024),(101,72846562344937014544728246),(103,1044961022799544360),(104,15369281576),(107,4612231015561796526126),(108,15369765046),(109,3800322046148986871839),(125,292767513970909190),(127,14363033721),(128,1540278906820091926),(133,544997683829071937),(134,9335137992517187461333),(136,14943393974161281957892),(140,963870384137904182),(141,7896071222853985009728),(145,9445872500154771898583),(150,207265324261398),(151,25636487227),(153,77380144799411771899371665),(154,569520428081583985585034616873),(162,59485244996038140049791200065868980268),(164,37782437086640476426453023),(165,4612172442925298802710),(177,13909308957866978517030),(181,13134568224772871004165),(185,9335097462319832473640),(194,1950088878577016873),(205,127005338427432),(208,37480722248666069948809260),(209,1139547610493493464),(217,8120352788),(226,8560081975006121230376),(236,13578406981846893895725),(241,14020088513051010760749),(263,68725315903543),(266,1878068120661958733),(287,132506789388328),(291,128108608659496),(292,132506789404712),(304,11437229047871434833924),(308,8389402711),(315,9187564039927511048352),(326,13578244852260778025005),(333,136352328237097),(334,1261038134985129991),(335,115457027891610561595146270),(339,1139536064412590180),(342,1080992019110461481),(346,6896256978444272175831821391740948),(347,1441218405574565919),(351,84628128178813363584049170),(353,1396149423549374486),(355,208915598770253),(358,208923115102293),(359,3579087232898116845609),(370,68727597834341),(377,66527835906079),(380,2535576054278562215246385161797662),(382,9335137992516717682876),(384,8322211925),(386,423374103127711782),(388,3579091739246523285552),(391,277332120254983152427275223071),(392,544961945942654983),(393,13208377720165559361615),(394,105015642783903),(398,554003234218762278),(407,5192893616968319584908098972024982),(410,12544168821175965876229),(413,841897153395179037689869664260),(428,117112150016204),(448,68727597604929),(450,63140865403075183620047479161483542572),(469,563016478237237289),(472,563012081533067305),(484,33854018585804027250196524),(498,188022595969046),(510,544971292731080726),(533,115465033909145139824680982),(535,34156250018198482298740758),(537,170427993604127),(566,3481969),(593,210014103593039),(597,1878069770869030957),(645,4612235513113841639501),(710,1860180166660776015),(743,1121528813736173783),(753,139104865656919),(803,13909353997715435724841),(821,216055242866692),(824,213858904293420),(825,222652312633348),(827,224851335888900),(831,208915598639163),(835,66526292402184),(844,563017030140936257),(846,25993897505195122300600324),(851,3449113),(852,1265537886321950728),(853,3514649),(854,3547417),(861,3320765255823988736044),(866,3252517),(876,222122824572993),(878,3547433),(879,3579060199205389131798),(881,217707194990636),(882,222105241501740),(887,167681563672652),(894,972895731106103391),(900,9445872508950864920789),(906,3547457),(910,3252549),(915,3318087),(932,7261795915662864183342369423376388),(937,222105711386670),(960,549499634591391782),(963,188022327394323),(971,25636356155),(976,9335174029560744943764),(982,8120705084),(1002,197370726719591),(1005,1720513060862091414),(1040,66526963572791),(1051,67076518060092),(1087,1139547059529613432),(1096,176478126530639),(1100,25636356179),(1101,3416421),(1106,3383639),(1107,3383607),(1112,3416445),(1113,6308765755),(1114,563017030879158366),(1126,227055459819542),(1127,188572552847382),(1129,77380587570808037050065044),(1131,3383679),(1132,3137917),(1139,2629753),(1140,15238055566999353483319),(1144,29017724957496355706208286),(1151,3416405),(1153,3514721),(1159,68725651284028),(1167,8120705072),(1184,210014305050718),(1189,60479448293424),(1194,3383655),(1195,25636380763),(1201,8043753310768959438996),(1202,871606505891877945367455080489),(1210,391859901523484710),(1212,68727597662268),(1218,1013428127954034847),(1219,153937466695687),(1244,549490835277103142),(1258,170429872791590),(1270,1531278304836354068),(1271,1441220604597706769),(1273,68727597703255),(1282,175929444278313),(1284,563017030878896188),(1287,210014908588079),(1292,226507784724574),(1305,3547447),(1306,1531274456545263635),(1311,8560320698774942154901),(1317,217709342736460),(1318,8523409190731657134287),(1320,67103352950441142543171730),(1325,1788082989398564895),(1332,1657386792527913008),(1340,8389599326),(1341,9445872513900143747260),(1345,1711436586065502273),(1346,60479649800247),(1349,1612345298226036774),(1358,1135007166018068534),(1359,1135033556780195901),(1370,218256749289476),(1377,18790817797),(1380,175930249584699),(1381,1720545488266518559),(1382,436896996973273136),(1384,1441214007528095785),(1385,1720545485649223727),(1391,170427993702431),(1395,170430141227027),(1396,20804198419),(1398,193520556793941),(1399,8855482117502895767718),(1400,153937332396051),(1404,13221855373),(1405,544988887064780841),(1406,186925366026322),(1411,13209309965288424874031),(1416,76472970819351584565772492),(1422,194070110986262),(1425,13134644792563942072388),(1432,68725987008577),(1434,222656809050118),(1443,153937332477957),(1445,175926222889001),(1457,9445818456958974992544),(1462,1117010369560707136),(1463,68727597703262),(1475,8389599342),(1484,990910679573217413),(1485,8389304385),(1493,76473450434700800018350225),(1495,1261054627659563013),(1497,8389599297),(1511,8523395679382683246727),(1522,68727597834343),(1526,175929981149229),(1527,175926222905385),(1530,1135039063399170237),(1536,9335137994716412084412),(1537,1720437186975457367),(1540,6896328780477671077391603794493444),(1553,153934379515921),(1554,66524144877606),(1570,1139534415213011092),(1572,15385147574503101579341),(1576,1139534415213011140),(1582,1720441585491435542),(1589,193520556818509),(1591,139103322218702),(1592,30829305680793252013326340),(1598,563012082606809136),(1612,1396172513025007647),(1613,210015110439015),(1614,563012082741321776),(1617,8523395679932774604932),(1626,68725987008567),(1631,207263780880439),(1642,1121518367771648213),(1645,34156176249234388490338350),(1648,563012082741321798),(1651,14228693133),(1657,13134536697925339521029),(1667,30829748429675369062522886),(1679,66528037314601),(1685,14020088513049668362285),(1686,66526292115475),(1689,11474325221644538396692),(1690,210014909112367),(1713,66528037314607),(1714,224855832305670),(1736,1783455692431409196),(1737,227056735281246),(1738,175929444278289),(1743,132506252427473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xad200bc02d01fd 0x4400b40679892 0x2760168012810b 0x34cc47f82150175) (w 0x25d414c834d0dfe 0xf402240bb81e2 0x44042809d005a 0x640c580ba819b)) (q (w 0x1414427885107be 0x3442b8609005a 0x27401680cd008a 0x20fa008c011010a) (w 0x213200cc02d0082 0xb6403f40458082 0x344247860912f2 0x11400c87b1047e))) (q (q (w 0x36400880530bf2 0x64020884a8033 0x6606c85cf0022 0x36441e802310b9) (w 0x178403340458022 0xa6414985950002 0x23fc36e8b8714f2 0x62c21986090f62)) (q (w 0x13c2fc87bb1466 0x6421080570a0a 0xb340654001808a 0x22c45c38589005a) (w 0x13c42b85f90f62 0x173c42d80450002 0x123c040400181b2 0x3c401e818b018a)))) (q (q (q (w 0x20fc5b688410132 0x83c4344019805a 0x217400b801510ea 0x400c802d0046) (w 0x2db200cc0d90022 0x6403e8847001a 0x440008017005a 0x100a000c82d10b2)) (q (w 0x347c000401193aa 0xf7437e88988033 0xa340c88032808b 0x25543dd87150106) (w 0x1edc23687af11ae 0xce000858b0bfa 0x1d7c3358d650669 0xe7c47884c30eb2))) (q (q (w 0x175c2ec860f0a52 0x1924574894101da 0x23fc3dd8a3318ba 0x1ebc46b89550f62) (w 0x14e2c582f30bfa 0x15c00dc01b10b9 0x45f284210066 0xce01e885b10ae)) (q (w 0x19e0ea80a9013d 0x1fdc0a98093016a 0x1c546ca82b70fc6 0x21742fc81730f76) (w 0x28fc06c8001107a 0xe2c1a1802919ce 0xb406780d10a3a 0xcc28182470082))))) (q (q (q (q (w 0x66c017836c80fb 0xbe29b853906a6 0x19e05e819b00cd 0x19c577820d0389) (w 0x1f44478173005e 0xd0c0148a3f007a 0xb4068851d0716 0x91c06780010b52)) (q (w 0x522017c0330a06 0x1f6414f86231a6a 0x28cc24584791162 0xa4c04889b90dfe) (w 0x60c61288691096 0x73c0618aef04ae 0x1874304858517ea 0x33c2ad838b005e))) (q (q (w 0x91c51f80410a3a 0x34401e80330a06 0x42d48057005a 0x6600c802f8842) (w 0xbc000804b10ad 0x12e18e87808067 0xcc006801910b5 0xce02b801b0033)) (q (w 0x2e1c53c85910569 0x6246248c0880cf 0x2ba42608baf0bc2 0x29e40748adf0866) (w 0x19a03ec8ff0c12 0x108402b80c500b2 0x213c03e88b111fe 0x1eec51986ad005a)))) (q (q (q (w 0xbc01985fb0f62 0x1dc42d80010a0a 0x5e00b80198032 0x6404c820f10e9) (w 0xbe01e8017009e 0xbc02783b10131 0x216a000c0190002 0x20b400b800100ee)) (q (w 0x68200bc06b0003 0x4bc2dc8a69006a 0x235c2368ad117de 0x1eec3d787b70e2a) (w 0x162c00b822f0a0a 0x89416e808a8033 0x1c54356831f0646 0x5c02785f90f76))) (q (q (w 0x137425a801e805f 0xb64321847109c6 0x14143d680450fb6 0x1ebc46b87b111fe) (w 0x17e43dc890315da 0x113c42c8571009e 0xbc3fb8105005a 0x7e429885d0002)) (q (w 0xb603186a91845 0xcba00fc01f10b5 0x29ec63785e70796 0xce2b886571802) (w 0xc5409a81530fc5 0x86c1168033015a 0x40828017018e 0x1c5401787f70646)))))) (q (q (q (q (q (w 0x216442e85fd0f76 0x215a00fc85b003e 0x406385f70032 0xe1200cc01f10b6) (w 0xeac304850505e2 0x2fbc56487b11162 0x13c2fc87bb0e2a 0x122c19d401f802e)) (q (w 0x2cd4339811107c6 0x7c11783110a0a 0x1b94362871d0156 0x2b245f78b470dc6) (w 0xeac38a86ad11fe 0x14142fc87bb0f62 0x216c00c8017009e 0x25c1e78074802f))) (q (q (w 0x5c05780008033 0x20f402780b310a2 0x452000c0010136 0x1bac07d823700be) (w 0x1b8c33880ed156a 0x2b4c0ed82dd07fa 0x1ab446b8323063e 0x1eec3d787151466)) (q (w 0x216c410882c802f 0x5e00b85f8803f 0x7e429801f1079 0x3e05080a7001d) (w 0x400f80bf00d5 0xcdc008401f90a6 0x4616e86731a0e 0x1384191808d0225)))) (q (q (q (w 0x233458e870b0d46 0x1c545f6808a805f 0xce2fc87bb0d5a 0x6bc394834f1515) (w 0x13fc01f850f0cee 0x292c097859b0666 0xcc26084bb0f26 0x28141918af114b6)) (q (w 0x235c4aa87b11136 0x2fbc3568b470f5e 0xd62fc87bb0e2a 0x405f8041003d) (w 0x614372401f90a6 0x33ca01fc5e10ce6 0x2152022c33713da 0xf400f404f8002))) (q (q (w 0x15e2ae88b4803f 0x7e00080bf003d 0x12c182856705f1 0xbc4504890f01b6) (w 0x214a025c18b0c12 0xc408d401f803e 0x1bba018c3010842 0x8dc63583e5073a)) (q (w 0x80458e88cf09c2 0x2a1436f802f03b6 0x3c4258884b159a 0xbc65a8030805f) (w 0x1ac08c402f803e 0xbc42d84210063 0x27cc00f402f803e 0x1a644254059805e))))) (q (q (q (q (w 0x12c4017860900b2 0x7a017c03d003e 0x31ac15f40599662 0xbb4167830880bf) (w 0x17a031c4b1044a 0x235c353890312ae 0x1c2c38787131122 0x2dc45986e317de)) (q (w 0x12c405880630962 0x2132031c01f00bf 0x18c002c84b000a 0x20fa031c02f003e) (w 0xc04031886915f6 0x212a017c01f005e 0x7c258805916de 0x192017c02f00b3))) (q (q (w 0x20b2031c01f0522 0x340318065815e 0x46441c402f805e 0x7c2f1885c80c7) (w 0x19c134801e80cf 0x1de005801e80eb 0x1f600f826900ea 0x2a1200ac02f002a)) (q (w 0x12c40788acd085e 0x7c0028015003e 0x20fc0858868805f 0x7c1808015005e) (w 0x22141538886805f 0x1ac031407f8002 0x17c00f8421005e 0x1aa002c01f000a)))) (q (q (q (w 0x1c54481858d12ca 0x17f43dd87af0f72 0x18c002883f10d2 0x12c42108301005e) (w 0x1602c8015003e 0x162c4a5402f807a 0xbc41e822f10ae 0x3400a801f0962)) (q (w 0x1440334005800a 0x364c50c4005800a 0x15c00084b11106 0x143048075001a) (w 0x1600a801f0962 0x1a4441402f80ee 0x3402b800110c6 0x14017860900fa))) (q (q (w 0x214c00f84b1002a 0x1e1c0808350800b 0x564c380e507ce 0xca00fc22d0059) (w 0x12a4565402d8f2e 0x23c6378baa805f 0x1bc35d403382a6 0xe8c25d80d700af)) (q (w 0x247c5c38a79141e 0x2b243d788d71136 0x22c469587bb0e2a 0x13c30485f70f62) (w 0xfb405c8a5080b3 0xb0c187405f8002 0xc7c5658bef044a 0x1c54074891f05e6))))))) (q (q (q (q (q (q (w 0x1ebc46b87bb1466 0x1eec5198c990bee 0x132c3fb40638bee 0x19e002885d021a) (w 0xa640b18ab51b21 0x62c0138cf30526 0x226c3dd8a3309fe 0x1ebc46b89550f62)) (q (w 0x8b419140278bee 0x1f8c265803280d3 0x215c034885d0fee 0x18c033884f004e) (w 0x5c2fb87bb0e2a 0x5e5d9804f000a 0x432013c0350059 0xb641787f30996))) (q (q (w 0x213a019c017010d 0xb6442e82fd004e 0x1eec38a8005063e 0x13c2fb87af11ae) (w 0x261442740278066 0x217401680358fee 0x1a740518132805b 0x308c0d980030fc6)) (q (w 0x1fdc2658b47018a 0x9c42e8657005a 0x1ec435688ff0066 0x5c00285f70f76) (w 0x1401a882c804f 0x9c00b838100b2 0x28d40f1803e802f 0x2bf433f829d008a)))) (q (q (q (w 0x6a013c0c5091e 0x5c002801b89aa 0x12ac02b83c8805b 0x12ec10285df04be) (w 0x29e42198adf0982 0x226c3dd8a3305e6 0x13c2fb87b11162 0x5c002803b0c12)) (q (w 0x9c0364033805a 0x22c401686090066 0x1ec435688ff1136 0x5c02785f70f76) (w 0x9c00b8042804f 0x12544b1401790a2 0x328c526800f1732 0x11041f684cb179e))) (q (q (w 0x5e00b8858804f 0x12403c82430031 0x2d41c6800f02b2 0x31446228b631622) (w 0x195c09183ed05fa 0x982007c4410002 0x229c38980451696 0x1a8c35588ff1136)) (q (w 0x213c062810f0d4a 0x8c09f80e9001e 0x3e002885d00aa 0x215c3f1818b003d) (w 0x3413b8153018a 0x132c086884f10b6 0x13c02a800f0fee 0x20f4002801710ba))))) (q (q (q (q (w 0x3e002885d0046 0x5c007806510b5 0x5c42d400f90a2 0xe40258856803f) (w 0x34027800509aa 0xb6007801f007a 0x123c254805f105d 0x20ac54e890f106e)) (q (w 0x7c0288445015e 0x3c304861d000a 0x3354417401f805a 0x22c43128471091e) (w 0x2a743ef89ef0e1a 0x9dc05781531056 0x132c42d8051007a 0x5c002802d003e))) (q (q (w 0x214400786090c3a 0xab40d1400f90b2 0x1c412488e8802f 0x317414c8cbf0a4e) (w 0x28cc210811901e2 0x2ecc3d788d70f76 0x20f4035800f0bf2 0x7442e401f8082)) (q (w 0xb621084d5003b 0x1d2200fc01f10b5 0x2b0c16e80fb1a5a 0x1c543d68bed0646) (w 0x1ab44c387af12aa 0x1c545f785f70f76 0x3c02785f70f76 0x1c9c00a86728067)))) (q (q (q (w 0xcc56187ad0ea6 0x1ab44c387af114a 0x17dc3dd871517de 0x1200ac01f001e) (w 0x540078033805a 0xee2b382c6806b 0x22452584bd0855 0x1a1c01d805d00c2)) (q (w 0x1eec51980f107ca 0x235c45287b11162 0x3c02785f70f5e 0xd400284d500e6) (w 0x5642d801f002a 0x640ac401f807a 0x2be426683b30052 0x15dc2e38359068a))) (q (q (w 0x13cc4698419083e 0x3046cf80a509f6 0x127438480250c0a 0x6600084470cba) (w 0x64014c00d00f5 0x3c41680050632 0x5200cc01f002a 0x3c30e801f0052)) (q (w 0x3c21080190026 0xe400a400f905a 0x2bc00a400f801e 0x92007c859001e) (w 0x23645414013814a 0x3c44188631936 0x215a00ac0010c12 0x3c0028441009a)))))) (q (q (q (q (q (w 0x213c02988568033 0x3c00284d50032 0x17c01787f68033 0x7e0028441004e) (w 0xc6b18bed0021 0x3c062831f0db2 0x64292801f109e 0x1eec519871515d2)) (q (w 0x1ebc46b87b111fe 0x347c416804f0bee 0xaa001c85b001e 0x13fc58381d9025e) (w 0x25543d8889b0b16 0x1edc23687af11ae 0x1aa008c00f0bee 0x239c001800f140a))) (q (q (w 0x5c01e400390b6 0x3400785a910ba 0x5e0008005088a 0x1f5406483990289) (w 0x18242c584ff19c2 0x3442b800f0aba 0x157450482ef05be 0xc00b8609001e)) (q (w 0xc057804f105a 0x1400d800390a2 0x13c172800e802f 0x20f200bc0170033) (w 0x14442d40038006 0x3a001c0170006 0x1c3d74017812a 0x162c00185f7025a)))) (q (q (q (w 0x336c3234007801e 0x441898c03025e 0x1c544aa88d7160e 0x1fc2fb87bb0f5e) (w 0x1c007858b0be6 0x1401680030842 0x164425140078006 0x5aa008c003001e)) (q (w 0x97c6838c7119b6 0xa6402385930bbe 0x32fc1f2812d052a 0x1ec444d800701e2) (w 0x1eec5198ae7114a 0x17dc3d788d70022 0xc210807f001e 0x3c00180370be6))) (q (q (w 0x1426a8421003a 0xc21080310006 0x1c68f800e800f 0x1c0198002800f) (w 0x4602a80078032 0x143439a80210cd5 0x226c1e38ae71646 0x1f44119850b1466)) (q (w 0x192464e80c90fb2 0x1574304800509aa 0xd3427f858b0012 0x26001800f19c2) (w 0x3c40048a9f0295 0x3c42e855d0006 0x1e8432980128013 0x3c2d4829b088e))))) (q (q (q (w 0xc64000c001000a 0x31f442e40138022 0x13c008822f0026 0x2e6c42e400f801e) (w 0xc210887f10d2 0xa009c00f000e 0x2cc417400b8016 0x2c30e80150012)) (q (w 0x3c0018013001a 0x2e003885a8013 0x217402d80230001 0xc00284d50602) (w 0x211a000c0110012 0x40088009002e 0x2c028800b001a 0x20e4028882a8003))) (w 0x600380090002 0x80af0015 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h28 h31 h36 h44 h52 h58 h59 h63 h64 h92 h100 h122 h123
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2695528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3974,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),(R (R Z2140 u44 44) u58 58),(R u92 Z3097 92)⟩,⟨⟨Z336,Z4139,Z336,Z336⟩,(R u92 Z1316 92),Z2341,Z3339⟩,⟨Z555,Z1541,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3575⟩,⟨(R Z932 u81 81),(R u37 Z1915 37),Z2799,Z3787⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4040,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1191,Z2170,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u1 Z417 1),(R u92 Z1372 92),Z2372,Z3430⟩,⟨Z656,(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2592 u122 122),Z3641⟩,⟨Z979,(R u37 Z1970 37),Z2842,Z3830⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4069,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1217,Z2250,(R Z3207 u122 122)⟩,⟨(R u14 (R u12 Z470 12) 14),(R u92 (R Z1446 u76 76) 92),(R u63 Z2402 63),Z3488⟩,⟨(R (R Z747 u16 16) u31 31),Z1758,Z2674,Z3707⟩,⟨(R u92 Z1020 92),Z2025,Z2893,Z3873⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4115,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u57 Z1251 57),(R u101 Z2307 101),Z3309⟩,⟨(R u12 Z513 12),(R u14 Z1506 14),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3519⟩,⟨Z894,(R u37 Z1875 37),Z2766,Z3758⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),(R u57 Z2928 57),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4018,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1156 85),Z2144,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z365,Z4151,Z365,Z365⟩,(R u92 Z1326 92),(R u14 Z2345 14),Z3353⟩,⟨(R Z559 u76 76),(R Z1552 u78 78),Z2560,Z3613⟩,⟨Z944,(R u101 Z1936 101),Z2806,Z3811⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1195,(R (R Z2194 u44 44) u59 59),(R Z3183 u58 58)⟩,⟨(R u65 Z440 65),(R u92 Z1422 92),Z2382,Z3436⟩,⟨(R (R Z666 u69 69) u78 78),(R u92 Z1643 92),(R (R Z2615 u52 52) u59 59),Z3651⟩,⟨(R Z983 u81 81),(R u101 Z1987 101),Z2859,Z3835⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4075,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1223,(R (R Z2271 u76 76) u100 100),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64)⟩,⟨(R u12 Z474 12),(R u85 Z1475 85),Z2413,Z3496⟩,⟨Z772,Z1765,Z2680,Z3713⟩,⟨(R u21 Z1046 21),(R Z2034 u36 36),Z2901,Z3878⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4121,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3318⟩,⟨(R u12 Z518 12),(R u14 Z1512 14),Z2468,Z3540⟩,⟨Z899,(R u101 Z1891 101),Z2771,Z3762⟩,⟨(R u85 Z1104 85),(R u57 Z2083 57),(R u121 Z2941 121),Z3914⟩⟩⟩,⟨⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u85 Z1167 85),Z2154,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R Z375 u16 16),Z1341,(R u14 Z2349 14),Z3375⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1585,(R (R Z2567 u52 52) u58 58),Z3617⟩,⟨Z954,(R u101 Z1940 101),(R u63 Z2814 63),Z3820⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,Z2205,Z3188⟩,⟨(R u65 Z450 65),(R u92 Z1429 92),(R u63 Z2388 63),Z3446⟩,⟨(R u14 Z689 14),Z1712,Z2630,Z3668⟩,⟨Z992,(R u101 Z1998 101),Z2875,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4104 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1229,(R u37 Z2278 37),Z3301⟩,⟨Z479,(R u85 Z1488 85),Z2426,Z3505⟩,⟨Z811,(R (R Z1788 u33 33) u36 36),Z2691,Z3719⟩,⟨(R u85 Z1062 85),Z2051,Z2909,Z3882⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4126,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1288,Z2329,Z3323⟩,⟨(R u12 Z522 12),(R u14 Z1516 14),Z2479,Z3563⟩,⟨(R Z908 u17 17),(R u37 Z1906 37),Z2790,Z3767⟩,⟨(R u85 Z1108 85),(R u121 Z2100 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4034,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1180,(R Z2166 u122 122),(R u121 Z3150 121)⟩,⟨Z403,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2361,Z3424⟩,⟨(R u14 Z619 14),Z1606,Z2586,Z3632⟩,⟨(R Z962 u17 17),(R u37 Z1959 37),(R u63 Z2826 63),Z3825⟩⟩,⟨⟨⟨Z88,Z4062,Z88,Z88⟩,Z1206,(R Z2219 u123 123),Z3200⟩,⟨(R u12 Z462 12),(R u92 Z1438 92),(R u63 Z2394 63),Z3454⟩,⟨(R (R u14 Z694 14) u16 16),(R (R Z1734 u33 33) u36 36),(R Z2642 u123 123),Z3694⟩,⟨(R (R Z1013 u28 28) u52 52),Z2011,(R (R Z2884 u52 52) u64 64),Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z4110 u36 36) u100 100),Z141,Z141⟩,(R u57 Z1239 57),(R u37 Z2290 37),Z3305⟩,⟨(R (R Z507 u76 76) u78 78),Z1500,(R (R Z2456 u44 44) u64 64),Z3510⟩,⟨(R (R Z824 u76 76) u78 78),Z1811,(R Z2699 u100 100),Z3752⟩,⟨(R u21 Z1077 21),(R Z2058 u100 100),(R u57 Z2924 57),Z3886⟩⟩,⟨⟨⟨Z332,Z4133,Z332,Z332⟩,(R (R Z1310 u28 28) u58 58),Z2335,Z3328⟩,⟨Z538,(R u14 Z1520 14),Z2486,Z3569⟩,⟨Z927,(R u37 Z1910 37),Z2794,Z3778⟩,⟨(R u85 Z1112 85),Z2117,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3977,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1141 21),(R (R Z2141 u44 44) u58 58),(R u92 Z3098 92)⟩,⟨⟨Z343,Z4141,Z343,Z343⟩,(R u92 Z1317 92),(R u14 Z2342 14),Z3341⟩,⟨Z556,Z1544,(R u121 Z2516 121),Z3577⟩,⟨Z936,(R u101 Z1932 101),(R Z2802 u117 117),Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4041,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1192,Z2188,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u1 Z421 1),(R u92 Z1375 92),(R Z2377 u78 78),Z3432⟩,⟨Z660,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),(R Z2593 u122 122),Z3644⟩,⟨Z980,(R u37 Z1972 37),Z2851,Z3831⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4070,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1218,Z2252,(R Z3209 u122 122)⟩,⟨(R u14 (R u12 Z471 12) 14),(R u21 Z1452 21),Z2404,Z3489⟩,⟨(R (R Z748 u16 16) u31 31),(R (R Z1760 u97 97) u100 100),Z2675,Z3708⟩,⟨(R u92 Z1030 92),Z2026,Z2894,Z3874⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4116,(R u12 Z158 12),(R u12 Z158 12)⟩,(R u121 Z1265 121),(R u101 Z2310 101),Z3310⟩,⟨(R u12 Z515 12),Z1507,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3521⟩,⟨Z896,(R u37 Z1879 37),Z2767,Z3759⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4019,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1158 85),Z2145,(R u57 Z3111 57)⟩,⟨⟨Z366,Z4152,Z366,Z366⟩,(R u92 Z1328 92),Z2346,Z3359⟩,⟨(R u12 Z567 12),Z1580,(R (R Z2562 u52 52) u58 58),Z3614⟩,⟨Z945,(R u101 Z1937 101),(R u63 Z2811 63),Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4050,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1197,(R (R Z2195 u44 44) u59 59),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z443 65),(R u92 Z1424 92),Z2383,Z3437⟩,⟨(R (R Z669 u69 69) u78 78),(R u92 Z1644 92),(R (R Z2616 u52 52) u59 59),Z3661⟩,⟨(R Z985 u81 81),(R u101 Z1995 101),Z2862,Z3841⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4076,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,(R (R Z2273 u76 76) u100 100),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64)⟩,⟨(R u12 Z475 12),(R u85 Z1481 85),Z2415,Z3500⟩,⟨Z774,Z1782,Z2682,Z3715⟩,⟨(R u21 Z1050 21),Z2045,Z2906,Z3879⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z4122,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3319⟩,⟨(R u12 Z519 12),Z1513,Z2471,Z3545⟩,⟨Z902,(R u101 Z1895 101),(R Z2776 u53 53),Z3763⟩,⟨(R u85 Z1105 85),(R Z2086 u33 33),(R u121 Z2942 121),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4025,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1168 85),Z2156,(R u57 Z3124 57)⟩,⟨Z400,(R (R (R Z1363 u28 28) u31 31) u59 59),Z2350,Z3378⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1587,Z2574,Z3618⟩,⟨Z956,(R u101 Z1941 101),(R u63 Z2815 63),Z3821⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4056,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1202,Z2207,Z3192⟩,⟨Z455,(R u92 Z1431 92),Z2389,Z3449⟩,⟨(R u14 Z690 14),Z1729,Z2636,Z3670⟩,⟨Z995,(R u101 Z1999 101),(R (R Z2880 u52 52) u64 64),Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4105 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1230,(R u37 Z2281 37),Z3302⟩,⟨Z495,(R u85 Z1490 85),(R Z2432 u127 127),Z3506⟩,⟨Z812,Z1808,(R Z2696 u100 100),Z3722⟩,⟨(R u85 Z1066 85),Z2052,Z2910,Z3883⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4129,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1293,Z2330,Z3325⟩,⟨Z528,(R u14 Z1517 14),Z2482,Z3564⟩,⟨Z922,(R u37 Z1907 37),Z2791,Z3774⟩,⟨(R u85 Z1109 85),(R u121 Z2102 121),Z3052,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4035,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1182,(R Z2167 u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨Z404,(R (R Z1367 u31 31) u59 59),Z2366,Z3425⟩,⟨(R u14 Z621 14),(R (R (R Z1627 u16 16) u28 28) u31 31),(R Z2588 u122 122),Z3633⟩,⟨Z969,(R u37 Z1960 37),(R Z2829 u53 53),Z3826⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4063,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1213,(R Z2220 u123 123),Z3204⟩,⟨(R u12 Z463 12),(R u92 (R Z1441 u76 76) 92),(R u63 Z2398 63),Z3456⟩,⟨(R u14 Z696 14),(R (R Z1735 u33 33) u36 36),(R Z2644 u123 123),Z3696⟩,⟨(R (R Z1014 u28 28) u52 52),Z2019,(R (R Z2885 u52 52) u64 64),Z3864⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4111 u36 36) u100 100),(R u12 Z146 12),(R u12 Z146 12)⟩,(R u57 Z1242 57),(R u37 Z2291 37),Z3306⟩,⟨(R (R Z508 u76 76) u78 78),Z1501,(R (R Z2457 u16 16) u44 44),Z3512⟩,⟨(R (R Z826 u76 76) u78 78),(R (R Z1813 u97 97) u100 100),Z2753,Z3755⟩,⟨(R u21 Z1078 21),(R Z2060 u100 100),(R u57 Z2925 57),Z3897⟩⟩,⟨⟨⟨Z333,Z4134,Z333,Z333⟩,(R (R Z1311 u28 28) u58 58),(R u14 Z2336 14),Z3331⟩,⟨Z550,Z1530,Z2487,Z3570⟩,⟨Z929,(R u37 Z1911 37),Z2795,Z3780⟩,⟨Z1128,Z2126,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3978,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1142 21),(R Z2142 u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z346,Z4145,Z346,Z346⟩,Z1319,Z2343,Z3351⟩,⟨Z557,(R Z1547 u78 78),Z2541,Z3578⟩,⟨Z941,(R u101 Z1933 101),(R Z2803 u117 117),Z3792⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1193,(R (R Z2191 u44 44) u59 59),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u65 Z434 65),(R Z1393 u123 123),(R Z2379 u78 78),Z3433⟩,⟨Z663,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2594,Z3645⟩,⟨Z981,(R u101 Z1985 101),(R (R Z2856 u117 117) u127 127),Z3832⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4071,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1219,Z2255,(R Z3210 u122 122)⟩,⟨(R u14 (R u12 Z472 12) 14),(R u21 Z1456 21),Z2409,Z3491⟩,⟨Z751,(R (R Z1761 u97 97) u100 100),Z2677,Z3710⟩,⟨Z1038,Z2031,Z2897,Z3875⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4117,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u121 Z1268 121),(R u101 Z2311 101),(R Z3314 u127 127)⟩,⟨(R u12 Z516 12),(R u14 Z1510 14),Z2462,Z3524⟩,⟨Z897,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2768,Z3760⟩,⟨(R u21 Z1086 21),(R u57 Z2076 57),(R u121 Z2939 121),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4022 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1159 85),Z2148,(R u57 Z3112 57)⟩,⟨⟨Z372,Z4162,Z372,Z372⟩,Z1331,(R u14 Z2347 14),Z3372⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1582,(R (R Z2563 u52 52) u58 58),Z3615⟩,⟨Z946,(R u101 Z1938 101),Z2812,Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4053 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,Z2198,Z3186⟩,⟨(R u65 Z446 65),(R u92 Z1425 92),(R u63 Z2385 63),Z3439⟩,⟨(R u14 Z678 14),(R u92 Z1649 92),(R (R Z2618 u52 52) u59 59),Z3663⟩,⟨Z989,(R u101 Z1996 101),Z2863,Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4077,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1226,(R (R Z2274 u76 76) u100 100),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64)⟩,⟨(R u14 Z476 14),(R u85 Z1482 85),Z2417,Z3501⟩,⟨Z775,Z1785,Z2684,Z3716⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2046,Z2907,Z3880⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4124,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3321⟩,⟨(R u12 Z520 12),(R u14 Z1514 14),Z2472,Z3546⟩,⟨Z903,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2777 u53 53),Z3764⟩,⟨(R u85 Z1106 85),(R u121 Z2093 121),(R u121 Z2943 121),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4030,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1170 85),Z2158,(R u121 Z3137 121)⟩,⟨Z401,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2356,Z3384⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1591,Z2579,Z3619⟩,⟨(R Z957 u17 17),Z1957,(R u63 Z2823 63),Z3823⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4057,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1203,Z2211,Z3193⟩,⟨Z459,(R u92 Z1433 92),(R u63 Z2390 63),Z3451⟩,⟨(R (R u14 Z692 14) u16 16),Z1730,Z2639,Z3690⟩,⟨Z1001,(R u101 Z2000 101),(R (R Z2881 u52 52) u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4106 u36 36) u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1231,(R u37 Z2284 37),Z3303⟩,⟨Z505,(R u85 Z1493 85),Z2435,Z3508⟩,⟨Z813,Z1809,(R Z2697 u100 100),Z3724⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2053,Z2911,Z3884⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4130,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1305,Z2332,Z3326⟩,⟨Z531,Z1518,Z2484,Z3566⟩,⟨Z924,(R u37 Z1908 37),Z2792,Z3775⟩,⟨(R u85 Z1110 85),(R u121 Z2106 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4038 u36 36) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1187,(R Z2168 u122 122),Z3158⟩,⟨Z405,(R u92 Z1369 92),Z2367,Z3427⟩,⟨(R u14 Z622 14),(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z2589 u122 122),Z3635⟩,⟨Z971,(R u37 Z1961 37),Z2838,Z3827⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4067 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,(R Z2221 u123 123),(R Z3205 u122 122)⟩,⟨(R u14 Z465 14),(R u92 (R Z1444 u76 76) 92),(R u63 Z2399 63),Z3458⟩,⟨(R (R u14 Z697 14) u16 16),Z1755,(R Z2645 u123 123),Z3697⟩,⟨(R (R Z1015 u28 28) u52 52),Z2020,Z2887,Z3866⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4112 u36 36) u100 100),(R u12 Z149 12),(R u12 Z149 12)⟩,(R u57 Z1245 57),(R u37 Z2296 37),Z3307⟩,⟨(R (R Z511 u76 76) u78 78),(R u14 Z1503 14),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3515⟩,⟨(R (R Z829 u76 76) u78 78),(R (R Z1814 u97 97) u100 100),Z2764,Z3756⟩,⟨(R u21 Z1080 21),Z2064,(R u57 Z2926 57),Z3900⟩⟩,⟨⟨⟨Z334,Z4137,Z334,Z334⟩,(R (R Z1312 u28 28) u58 58),(R u14 Z2339 14),Z3333⟩,⟨Z551,Z1533,Z2488,Z3572⟩,⟨(R Z930 u81 81),(R u37 Z1912 37),Z2796,Z3783⟩,⟨Z1129,Z2135,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4017,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z1154 u31 31),(R (R Z2143 u44 44) u58 58),Z3105⟩,⟨⟨(R Z349 u69 69),Z4146,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1325 92),(R u14 Z2344 14),Z3352⟩,⟨Z558,(R Z1549 u78 78),Z2548,Z3579⟩,⟨Z943,(R u101 Z1934 101),(R Z2804 u117 117),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4046,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1194,(R (R Z2193 u44 44) u59 59),(R Z3182 u64 64)⟩,⟨(R u65 Z437 65),(R u92 Z1421 92),(R Z2380 u78 78),Z3434⟩,⟨(R (R Z665 u69 69) u78 78),(R u92 Z1637 92),Z2613,Z3649⟩,⟨Z982,(R u101 Z1986 101),(R (R Z2858 u117 117) u127 127),Z3833⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1222,Z2261,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u12 Z473 12),(R u21 Z1467 21),Z2412,Z3495⟩,⟨Z759,(R (R Z1762 u97 97) u100 100),Z2678,Z3712⟩,⟨(R u21 Z1044 21),(R Z2033 u36 36),Z2898,Z3876⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4120,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,(R u121 Z1271 121),(R u101 Z2313 101),Z3317⟩,⟨(R u12 Z517 12),Z1511,Z2465,Z3525⟩,⟨Z898,(R u101 Z1889 101),Z2770,Z3761⟩,⟨(R u85 Z1103 85),(R u57 Z2080 57),(R u121 Z2940 121),Z3909⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4023,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1166 85),Z2152,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R Z374 u16 16),Z4165,(R Z374 u16 16),(R Z374 u16 16)⟩,(R Z1339 u122 122),(R u14 Z2348 14),Z3373⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1584,(R (R Z2565 u52 52) u58 58),Z3616⟩,⟨Z953,(R u101 Z1939 101),Z2813,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4054,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,Z2201,Z3187⟩,⟨(R u65 Z449 65),(R u92 Z1427 92),Z2387,Z3445⟩,⟨(R u14 Z688 14),Z1656,(R (R Z2619 u52 52) u59 59),Z3665⟩,⟨Z990,(R u101 Z1997 101),Z2869,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4103 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1228,(R (R Z2275 u76 76) u100 100),(R u63 (R (R Z3237 u31 31) u59 59) 63)⟩,⟨(R u14 Z478 14),(R u85 Z1484 85),Z2421,Z3503⟩,⟨Z776,(R (R Z1787 u33 33) u36 36),Z2686,Z3718⟩,⟨(R u85 Z1060 85),Z2047,Z2908,Z3881⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4125,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1282 u81 81),Z2325,Z3322⟩,⟨(R u12 Z521 12),Z1515,Z2474,Z3551⟩,⟨(R Z906 u17 17),Z1905,(R Z2778 u53 53),Z3765⟩,⟨(R u85 Z1107 85),(R u121 Z2096 121),(R u121 Z2944 121),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4032,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1171 85),(R Z2164 u122 122),(R u121 Z3138 121)⟩,⟨Z402,(R (R Z1365 u28 28) u59 59),Z2358,Z3399⟩,⟨Z618,Z1596,Z2583,Z3620⟩,⟨(R Z959 u17 17),Z1958,(R u63 Z2824 63),Z3824⟩⟩,⟨⟨⟨Z87,Z4061,Z87,Z87⟩,Z1205,(R Z2217 u123 123),Z3198⟩,⟨(R u14 (R u12 Z460 12) 14),(R u92 Z1435 92),(R u63 Z2392 63),Z3452⟩,⟨(R (R u14 Z693 14) u16 16),Z1732,(R Z2641 u123 123),Z3691⟩,⟨(R (R Z1011 u28 28) u52 52),Z2009,(R Z2883 u64 64),Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4107 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1235,(R u37 Z2287 37),Z3304⟩,⟨(R (R Z506 u76 76) u78 78),Z1496,Z2437,Z3509⟩,⟨Z823,Z1810,(R Z2698 u100 100),Z3749⟩,⟨Z1076,Z2057,(R u57 Z2923 57),Z3885⟩⟩,⟨⟨⟨Z331,Z4131,Z331,Z331⟩,(R Z1309 u28 28),(R u14 Z2333 14),Z3327⟩,⟨Z532,(R u14 Z1519 14),Z2485,Z3568⟩,⟨Z925,(R u37 Z1909 37),Z2793,Z3776⟩,⟨(R u85 Z1111 85),(R Z2112 u97 97),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R Z3969 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4039,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1189,(R Z2169 u122 122),Z3178⟩,⟨(R u1 Z408 1),(R u92 Z1370 92),Z2369,Z3428⟩,⟨(R Z644 u5 5),(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R Z2591 u122 122),Z3639⟩,⟨Z972,(R u37 Z1969 37),Z2839,Z3829⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4068,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1216,(R Z2222 u123 123),(R Z3206 u122 122)⟩,⟨Z469,(R u92 (R Z1445 u76 76) 92),(R u63 Z2401 63),Z3460⟩,⟨Z724,Z1757,(R Z2646 u123 123),Z3703⟩,⟨(R u92 Z1017 92),Z2021,Z2888,Z3868⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4114,(R u12 Z152 12),(R u12 Z152 12)⟩,(R u57 Z1248 57),(R u101 Z2304 101),Z3308⟩,⟨Z512,Z1504,(R (R Z2459 u16 16) u64 64),Z3517⟩,⟨Z883,(R u37 Z1873 37),Z2765,Z3757⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),(R u57 Z2927 57),Z3902⟩⟩,⟨⟨⟨Z335,Z4138,Z335,Z335⟩,(R (R Z1314 u28 28) u58 58),Z2340,Z3337⟩,⟨Z554,Z1539,(R u57 Z2490 57),Z3574⟩,⟨(R Z931 u81 81),(R u37 Z1913 37),Z2797,Z3784⟩,⟨(R u21 Z1130 21),(R (R Z2138 u44 44) u58 58),(R u92 Z3096 92),Z3973⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
